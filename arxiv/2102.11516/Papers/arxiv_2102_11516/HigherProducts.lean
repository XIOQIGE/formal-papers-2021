module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11516.Defs

import all Papers.arxiv_2102_11516.Defs
import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.SegreSubalgebra.Basic
import PaperLib.RingTheory.SegreSubalgebra.Grading
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Counterexample on `P^2 × P^2` and Open Questions 1–2

This module formalizes the `P^2 × P^2` counterexample and Open Questions 1–2 from Section 2 of
Ralf Fröberg, *Hilbert series of generic ideals in products of projective spaces*
(`arXiv:2102.11516`), under standard Lean axioms:

1. **Ambient and expected Fröberg series on `P^2 × P^2`**: `coeff_multiHilbertSeries_p2p2` gives
   `Nat.multichoose 3 a * Nat.multichoose 3 b`, and `p2p2_frobergSeries_one_six_eq_zero` /
   `p2p2_frobergSeries_diag_ge_six` show the Fröberg series vanishes at `(d, d)` for `d ≥ 6`.
2. **True generic diagonal dimension `= 6` for `d ≥ 2`**: via the Segre subalgebra
   `A = MvPolynomial.segreSubalgebra k (Fin 3) (Fin 3)` and reduction mod five symmetric
   `(1, 1)`-forms, `A` is a free graded `k[T₀..T₄]`-module of rank `6`, `A_𝔪` is Cohen–Macaulay
   of dimension `5`, generic tuples form a weakly regular sequence of length `4`, yielding
   `p2p2_four_one_one_generic_diag` and `p2p2_four_one_one_generic_ne_froberg`.
3. **Open Questions 1–2**: `question_one_def`, `question_two_def`, `p1PowFrobergFormula_two_iff`,
   and the `P^2 × P^2` specialization in `prodProjWeights`.

## Main declarations

* `Papers.arxiv_2102_11516.finrank_p2p2_weightedHomogeneousSubmodule`,
  `Papers.arxiv_2102_11516.coeff_multiHilbertSeries_p2p2`,
  `Papers.arxiv_2102_11516.p2p2_frobergSeries_one_six_eq_zero`,
  `Papers.arxiv_2102_11516.p2p2_frobergSeries_diag_ge_six`: ambient and Fröberg series on
  `P^2 × P^2`.
* `Papers.arxiv_2102_11516.p2p2_four_one_one_generic_diag`,
  `Papers.arxiv_2102_11516.p2p2_four_one_one_generic_ne_froberg`: generic diagonal dimension `6`
  for `d ≥ 2` and counterexample to the naive Fröberg formula.
* `Papers.arxiv_2102_11516.question_one_def`, `Papers.arxiv_2102_11516.question_two_def`,
  `Papers.arxiv_2102_11516.p1PowFrobergFormula_two_iff`,
  `Papers.arxiv_2102_11516.prodProj_p2p2_four_one_one_generic_diag`,
  `Papers.arxiv_2102_11516.prodProj_p2p2_four_one_one_generic_ne_froberg`: Open Questions 1–2.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 2 (`lines 167–180`).

## Formalization notes

See `Papers/arxiv_2102_11516/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2102_11516

open AlgebraicGeometry GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra
open scoped Pointwise

/-! ### 1. Ambient bigraded dimensions and Fröberg series on `P^2 × P^2` -/

section FrobergSeriesP2P2

private theorem weight_p2p2_eq_bideg (e : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    Finsupp.weight p2p2Weights e = bideg (bihomLeftDeg e) (bihomRightDeg e) := by
  rw [eq_bideg (Finsupp.weight p2p2Weights e)]
  congr 1 <;> rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fintype.sum_sum_type] <;> simp [bihomLeftDeg_def, bihomRightDeg_def, p2p2Weights_def]

private theorem weightedHomogeneousSubmodule_p2p2_eq_bihomSubmodule
    (k : Type*) [Field k] (a b : ℕ) :
    weightedHomogeneousSubmodule k p2p2Weights (bideg a b) = bihomSubmodule k a b := by
  ext p; rw [mem_weightedHomogeneousSubmodule, mem_bihomSubmodule, isBihomogeneous_iff]
  refine ⟨fun hp e he ↦ ?_, fun hp e he ↦ ?_⟩ <;> have hw := hp he
  · rwa [weight_p2p2_eq_bideg, bideg_eq_iff] at hw
  · rwa [weight_p2p2_eq_bideg, bideg_eq_iff]

/-- Dimension of the bidegree-`(a, b)` piece of the coordinate ring of
$\mathbb{P}^2 \times \mathbb{P}^2$ is $\binom{a + 2}{2} \binom{b + 2}{2}$. -/
theorem finrank_p2p2_weightedHomogeneousSubmodule (k : Type*) [Field k] (a b : ℕ) :
    Module.finrank k (weightedHomogeneousSubmodule k p2p2Weights (bideg a b)) =
      Nat.multichoose 3 a * Nat.multichoose 3 b := by
  rw [weightedHomogeneousSubmodule_p2p2_eq_bihomSubmodule, finrank_bihomSubmodule]

/-- Coefficient `(a, b)` of the bigraded Hilbert series of $\mathbb{P}^2 \times \mathbb{P}^2$
is $\binom{a + 2}{2} \binom{b + 2}{2}$. -/
theorem coeff_multiHilbertSeries_p2p2 (k : Type*) [Field k] (a b : ℕ) :
    MvPowerSeries.coeff (bideg a b)
        (multiHilbertSeries k (weightedHomogeneousSubmodule k p2p2Weights)) =
      (Nat.multichoose 3 a * Nat.multichoose 3 b : ℤ) := by
  rw [coeff_multiHilbertSeries, finrank_p2p2_weightedHomogeneousSubmodule]; push_cast; rfl

private noncomputable def p2p2RawSeries (k : Type*) [Field k] (r : ℕ) :
    MvPowerSeries (Fin 2) ℤ :=
  multiHilbertSeries k (weightedHomogeneousSubmodule k p2p2Weights) *
    (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) ^ r

private def p2p2RawCoeff : ℕ → ℕ → ℕ → ℤ
  | 0, a, b => (Nat.multichoose 3 a * Nat.multichoose 3 b : ℤ)
  | r + 1, a, b =>
    if 1 ≤ a ∧ 1 ≤ b then p2p2RawCoeff r a b - p2p2RawCoeff r (a - 1) (b - 1)
    else p2p2RawCoeff r a b

private theorem coeff_p2p2RawSeries (k : Type*) [Field k] (r a b : ℕ) :
    MvPowerSeries.coeff (bideg a b) (p2p2RawSeries k r) = p2p2RawCoeff r a b := by
  induction r generalizing a b with
  | zero => rw [p2p2RawSeries, pow_zero, mul_one, coeff_multiHilbertSeries_p2p2]; rfl
  | succ r ih =>
    rw [show p2p2RawSeries k (r + 1) = (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) *
      p2p2RawSeries k r by simp only [p2p2RawSeries, pow_succ']; ring,
      sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul, p2p2RawCoeff]
    by_cases h : 1 ≤ a ∧ 1 ≤ b
    · rw [ite_eq_left_iff.mpr (fun hnp ↦ (hnp ((bideg_le_iff 1 1 a b).2 h)).elim),
        ite_eq_left_iff.mpr (fun hnp ↦ (hnp h).elim), one_mul, bideg_sub, ih a b,
        ih (a - 1) (b - 1)]
    · rw [ite_eq_right_iff.mpr (fun hle ↦ (h ((bideg_le_iff 1 1 a b).1 hle)).elim),
        ite_eq_right_iff.mpr (fun hle ↦ (h hle).elim), sub_zero, ih a b]

/-- For four `(1, 1)`-forms on $\mathbb{P}^2 \times \mathbb{P}^2$, the raw alternating product
vanishes at bidegree `(1, 6)`: $3 \cdot 28 - 4 \cdot 1 \cdot 21 = 0$. -/
theorem p2p2_frobergSeries_one_six_eq_zero (k : Type*) [Field k] :
    MvPowerSeries.coeff (bideg 1 6)
        (multiHilbertSeries k (weightedHomogeneousSubmodule k p2p2Weights) *
          (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) ^ 4) = 0 := by
  change MvPowerSeries.coeff (bideg 1 6) (p2p2RawSeries k 4) = 0
  rw [coeff_p2p2RawSeries]; simp only [p2p2RawCoeff, Nat.multichoose_eq]; decide

/-- For four `(1, 1)`-forms on $\mathbb{P}^2 \times \mathbb{P}^2$, the expected Fröberg series
has vanishing `(d, d)`-coefficient for all `d ≥ 6`. -/
theorem p2p2_frobergSeries_diag_ge_six (k : Type*) [Field k] {d : ℕ} (hd : 6 ≤ d) :
    MvPowerSeries.coeff (bideg d d)
        (frobergSeries k p2p2Weights (fun _ : Fin 4 ↦ bideg 1 1)) = 0 := by
  rw [frobergSeries_def, show multiHilbertSeries k (weightedHomogeneousSubmodule k p2p2Weights) *
    ∏ _ : Fin 4, (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) = p2p2RawSeries k 4 by
    simp [p2p2RawSeries, Finset.prod_const]]
  refine MvPowerSeries.coeff_posPrefix_eq_zero_of_le (β := bideg 1 6)
    (MvPowerSeries.coeff_posPrefix_of_notMem fun hmem ↦ ?_)
    ((bideg_le_iff 1 6 d d).2 ⟨by omega, hd⟩)
  rw [mem_posPrefixSupport_iff] at hmem; have hpos := hmem (bideg 1 6) le_rfl
  have h0 : MvPowerSeries.coeff (bideg 1 6) (p2p2RawSeries k 4) = 0 :=
    p2p2_frobergSeries_one_six_eq_zero k
  omega

end FrobergSeriesP2P2

/-! ### 2. Segre subalgebra correspondence and algebraic reduction mod `[h₀..h₄]` -/

section SegreReduction

private noncomputable abbrev segreA (k : Type*) [Field k] :=
  MvPolynomial.segreSubalgebra k (Fin 3) (Fin 3)

private noncomputable abbrev leftWeightVec : (Fin 3 ⊕ Fin 3) → ℕ :=
  Sum.elim (1 : Fin 3 → ℕ) (0 : Fin 3 → ℕ)

private noncomputable abbrev segreGr (k : Type*) [Field k] : ℕ → Submodule k (segreA k) :=
  (segreA k).grading (MvPolynomial.weightedHomogeneousSubmodule k leftWeightVec)

private theorem segreA_val_injective (k : Type*) [Field k] :
    Function.Injective (segreA k).val.toLinearMap := Subtype.val_injective

private theorem weightedHomogeneous_p2p2_diag_eq_diagonalSubmodule (k : Type*) [Field k]
    (d : ℕ) :
    weightedHomogeneousSubmodule k p2p2Weights (bideg d d) =
      SegreSubalgebra.diagonalSubmodule k (Fin 3) (Fin 3) d := by
  ext p; rw [mem_weightedHomogeneousSubmodule, SegreSubalgebra.mem_diagonalSubmodule_iff]
  refine ⟨fun hp e he ↦ ?_, fun hp e he ↦ ?_⟩ <;> have hw := hp he
  · rwa [weight_p2p2_eq_bideg, bideg_eq_iff, bihomLeftDeg_def, bihomRightDeg_def,
      ← degLeft_eq_sum, ← degRight_eq_sum] at hw
  · rwa [weight_p2p2_eq_bideg, bideg_eq_iff, bihomLeftDeg_def, bihomRightDeg_def,
      ← degLeft_eq_sum, ← degRight_eq_sum]

private theorem map_val_segreGr_eq_p2p2 (k : Type*) [Field k] (d : ℕ) :
    (segreGr k d).map (segreA k).val.toLinearMap =
      weightedHomogeneousSubmodule k p2p2Weights (bideg d d) := by
  rw [SegreSubalgebra.map_val_grading_weightedLeft,
    weightedHomogeneous_p2p2_diag_eq_diagonalSubmodule]

private theorem finrank_segreGr (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (segreGr k d) = Nat.multichoose 3 d * Nat.multichoose 3 d := by
  rw [← finrank_p2p2_weightedHomogeneousSubmodule k d d, ← map_val_segreGr_eq_p2p2,
    (Submodule.equivMapOfInjective (segreA k).val.toLinearMap
      (segreA_val_injective k) (segreGr k d)).finrank_eq]

private theorem moduleFinite_segreGr (k : Type*) [Field k] (d : ℕ) :
    Module.Finite k (segreGr k d) := by
  have _ : Module.Finite k (weightedHomogeneousSubmodule k p2p2Weights (bideg d d)) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p2p2Weights_ne_zero (bideg d d)
  exact Module.Finite.equiv ((Submodule.equivMapOfInjective (segreA k).val.toLinearMap
    (segreA_val_injective k) (segreGr k d)).trans
    (LinearEquiv.ofEq _ _ (map_val_segreGr_eq_p2p2 k d))).symm

private noncomputable def formToSegreA {k : Type*} [Field k]
    (g : weightedHomogeneousSubmodule k p2p2Weights (bideg 1 1)) : segreA k :=
  ⟨(g : MvPolynomial (Fin 3 ⊕ Fin 3) k),
    SegreSubalgebra.diagonalSubmodule_le_segreSubalgebra 1 (by
      rw [← weightedHomogeneous_p2p2_diag_eq_diagonalSubmodule]; exact g.2)⟩

private theorem formToSegreA_mem_segreGr {k : Type*} [Field k]
    (g : weightedHomogeneousSubmodule k p2p2Weights (bideg 1 1)) :
    formToSegreA g ∈ segreGr k 1 := by
  rw [Subalgebra.mem_grading_iff]
  have hg : (g : MvPolynomial (Fin 3 ⊕ Fin 3) k) ∈
      SegreSubalgebra.diagonalSubmodule k (Fin 3) (Fin 3) 1 := by
    rw [← weightedHomogeneous_p2p2_diag_eq_diagonalSubmodule]; exact g.2
  rw [SegreSubalgebra.diagonalSubmodule_eq_inf_weightedLeft] at hg; exact hg.2

private noncomputable def p2p2QuotientPieceEquivSegre {k : Type*} [Field k] {r : ℕ}
    (f : WeightedFormTuple k p2p2Weights (fun _ : Fin r ↦ bideg 1 1)) (d : ℕ) :
    quotientPiece (weightedHomogeneousSubmodule k p2p2Weights) (idealOfTuple f) (bideg d d) ≃ₗ[k]
      quotientPiece (segreGr k)
        (Ideal.span (Set.range fun l : Fin r ↦ formToSegreA (f l))) d := by
  let I_A : Ideal (segreA k) := Ideal.span (Set.range fun l : Fin r ↦ formToSegreA (f l))
  have hI_eq : idealOfTuple f = I_A.map (segreA k).val.toRingHom := by
    rw [idealOfTuple_def, Ideal.map_span]
    congr 1; ext p; simp [Set.mem_image, Set.mem_range, formToSegreA]
  let φ : segreA k →ₐ[k] MvPolynomial (Fin 3 ⊕ Fin 3) k ⧸ idealOfTuple f :=
    (Ideal.Quotient.mkₐ k (idealOfTuple f)).comp (segreA k).val
  let ι : (segreA k ⧸ I_A) →ₐ[k] MvPolynomial (Fin 3 ⊕ Fin 3) k ⧸ idealOfTuple f :=
    Ideal.Quotient.liftₐ I_A φ fun a ha ↦ by
      change Ideal.Quotient.mk (idealOfTuple f) a.1 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hI_eq]; exact Ideal.mem_map_of_mem _ ha
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (idealOfTuple f) a.1 = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hI_eq] at hx
    have hmem : a ∈ (I_A.map (segreA k).val.toRingHom).comap (segreA k).val.toRingHom := hx
    rw [SegreSubalgebra.comap_map_val_eq] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  have hmap_eq : (quotientPiece (segreGr k) I_A d).map ι.toLinearMap =
      quotientPiece (weightedHomogeneousSubmodule k p2p2Weights) (idealOfTuple f)
        (bideg d d) := by
    have hcomp : ι.toLinearMap.comp (Ideal.Quotient.mkₐ k I_A).toLinearMap =
        (Ideal.Quotient.mkₐ k (idealOfTuple f)).toLinearMap.comp (segreA k).val.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    rw [quotientPiece_def, quotientPiece_def, ← Submodule.map_comp, hcomp, Submodule.map_comp,
      map_val_segreGr_eq_p2p2]
  exact ((Submodule.equivMapOfInjective ι.toLinearMap hinj _).trans
    (LinearEquiv.ofEq _ _ hmap_eq)).symm

private noncomputable def sGen {k : Type*} [Field k] (i j : Fin 3) : segreA k :=
  SegreSubalgebra.gen i j

private theorem sGen_mem_segreGr_one {k : Type*} [Field k] (i j : Fin 3) :
    sGen (k := k) i j ∈ segreGr k 1 := by
  rw [Subalgebra.mem_grading_iff]; exact isWeightedHomogeneous_left_segreGen i j

private theorem sGen_swap {k : Type*} [Field k] (i j i' j' : Fin 3) :
    (sGen (k := k) i j) * sGen i' j' = sGen i j' * sGen i' j := by
  apply Subtype.ext; simp only [Subalgebra.coe_mul, sGen, SegreSubalgebra.coe_gen, segreGen_def]
  ring

private noncomputable def hElt {k : Type*} [Field k] : Fin 5 → segreA k
  | 0 => sGen 0 0 | 1 => sGen 2 2 | 2 => sGen 0 1 + sGen 1 0
  | 3 => sGen 1 2 + sGen 2 1 | 4 => sGen 0 2 + sGen 1 1 + sGen 2 0

private theorem hElt_mem_segreGr_one {k : Type*} [Field k] (i : Fin 5) :
    hElt (k := k) i ∈ segreGr k 1 := by
  fin_cases i
  · exact sGen_mem_segreGr_one 0 0
  · exact sGen_mem_segreGr_one 2 2
  · exact (segreGr k 1).add_mem (sGen_mem_segreGr_one 0 1) (sGen_mem_segreGr_one 1 0)
  · exact (segreGr k 1).add_mem (sGen_mem_segreGr_one 1 2) (sGen_mem_segreGr_one 2 1)
  · exact (segreGr k 1).add_mem ((segreGr k 1).add_mem (sGen_mem_segreGr_one 0 2)
      (sGen_mem_segreGr_one 1 1)) (sGen_mem_segreGr_one 2 0)

private noncomputable def hIdeal (k : Type*) [Field k] : Ideal (segreA k) :=
  Ideal.ofList [hElt 0, hElt 1, hElt 2, hElt 3, hElt 4]

private theorem hElt_mem_hIdeal {k : Type*} [Field k] (i : Fin 5) :
    hElt (k := k) i ∈ hIdeal k := by
  rw [hIdeal, Ideal.ofList]; apply Ideal.subset_span; fin_cases i <;> simp

private theorem segreGr_one_eq_span_sGen (k : Type*) [Field k] :
    segreGr k 1 = Submodule.span k (Set.range fun p : Fin 3 × Fin 3 ↦ sGen (k := k) p.1 p.2) := by
  apply Submodule.map_injective_of_injective (segreA_val_injective k)
  rw [SegreSubalgebra.map_val_grading_weightedLeft, SegreSubalgebra.diagonalSubmodule_one,
    Submodule.map_span]
  congr 1; ext x; simp [sGen, Set.mem_image, Set.mem_range]

private theorem segreGr_eq_pow_one (k : Type*) [Field k] (n : ℕ) :
    segreGr k n = segreGr k 1 ^ n := by
  apply Submodule.map_injective_of_injective (segreA_val_injective k)
  rw [SegreSubalgebra.map_val_grading_weightedLeft, SegreSubalgebra.diagonalSubmodule_eq_pow,
    ← SegreSubalgebra.map_val_grading_weightedLeft 1]
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.map_one]
  | succ n ih => rw [pow_succ, pow_succ, Submodule.map_mul, ih]

private theorem segreGr_add_eq_mul (k : Type*) [Field k] (m n : ℕ) :
    segreGr k (m + n) = segreGr k m * segreGr k n := by
  rw [segreGr_eq_pow_one k (m + n), segreGr_eq_pow_one k m, segreGr_eq_pow_one k n, pow_add]

private theorem q_sGen_relations (k : Type*) [Field k] :
    let mk := Ideal.Quotient.mkₐ k (hIdeal k)
    let u := mk (sGen 0 1); let v := mk (sGen 0 2)
    let w := mk (sGen 2 0); let z := mk (sGen 2 1)
    mk (sGen 0 0) = 0 ∧ mk (sGen 2 2) = 0 ∧ mk (sGen 1 0) = -u ∧
      mk (sGen 1 2) = -z ∧ mk (sGen 1 1) = -v - w := by
  intro mk u v w z
  have hm (i : Fin 5) : mk (hElt i) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hElt_mem_hIdeal i)
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  simp only [hElt, map_add] at h0 h1 h2 h3 h4
  refine ⟨h0, h1, eq_neg_of_add_eq_zero_right h2, eq_neg_of_add_eq_zero_left h3, ?_⟩
  rw [← sub_eq_zero]; linear_combination h4

private theorem q_quad_relations (k : Type*) [Field k] :
    let mk := Ideal.Quotient.mkₐ k (hIdeal k)
    let u := mk (sGen 0 1); let v := mk (sGen 0 2)
    let w := mk (sGen 2 0); let z := mk (sGen 2 1)
    u * u = 0 ∧ z * z = 0 ∧ u * v = 0 ∧ u * w = 0 ∧ v * w = 0 ∧
      v * z = 0 ∧ w * z = 0 ∧ v * v = u * z ∧ w * w = u * z := by
  intro mk u v w z
  obtain ⟨r00, r22, r10, r12, r11⟩ := q_sGen_relations k
  have sw (i j i' j' : Fin 3) :
      mk (sGen i j) * mk (sGen i' j') = mk (sGen i j') * mk (sGen i' j) := by
    rw [← map_mul, ← map_mul, sGen_swap]
  have huu : u * u = 0 := by
    have h := sw 0 1 1 0; change u * mk (sGen 1 0) = mk (sGen 0 0) * mk (sGen 1 1) at h
    rw [r10, r00, zero_mul, mul_neg, neg_eq_zero] at h; exact h
  have hzz : z * z = 0 := by
    have h := sw 2 1 1 2; change z * mk (sGen 1 2) = mk (sGen 2 2) * mk (sGen 1 1) at h
    rw [r12, r22, zero_mul, mul_neg, neg_eq_zero] at h; exact h
  have huv : u * v = 0 := by
    have h := sw 1 0 0 2; change mk (sGen 1 0) * v = mk (sGen 1 2) * mk (sGen 0 0) at h
    rw [r10, r00, mul_zero, neg_mul, neg_eq_zero] at h; exact h
  have huw : u * w = 0 := by
    have h := sw 0 1 2 0; change u * w = mk (sGen 0 0) * z at h; rwa [r00, zero_mul] at h
  have hvw : v * w = 0 := by
    have h := sw 0 2 2 0; change v * w = mk (sGen 0 0) * mk (sGen 2 2) at h
    rwa [r00, zero_mul] at h
  have hvz : v * z = 0 := by
    have h := sw 0 2 2 1; change v * z = u * mk (sGen 2 2) at h; rwa [r22, mul_zero] at h
  have hwz : w * z = 0 := by
    have h := sw 2 0 1 2; change w * mk (sGen 1 2) = mk (sGen 2 2) * mk (sGen 1 0) at h
    rw [r12, r22, zero_mul, mul_neg, neg_eq_zero] at h; exact h
  have hvv : v * v = u * z := by
    have h := sw 0 2 1 1; change v * mk (sGen 1 1) = u * mk (sGen 1 2) at h
    rw [r11, r12, mul_sub, mul_neg, mul_neg, hvw, sub_zero, neg_inj] at h; exact h
  have hww : w * w = u * z := by
    have h := sw 2 0 1 1; change w * mk (sGen 1 1) = z * mk (sGen 1 0) at h
    rw [r11, r10, mul_sub, mul_neg, mul_neg, mul_comm w v, hvw, neg_zero, zero_sub,
      mul_comm z u, neg_inj] at h; exact h
  exact ⟨huu, hzz, huv, huw, hvw, hvz, hwz, hvv, hww⟩

private theorem mk_sGen_mem_span (k : Type*) [Field k] (i j : Fin 3) :
    let mk := Ideal.Quotient.mkₐ k (hIdeal k)
    mk (sGen i j) ∈ Submodule.span k
      ({mk (sGen 0 1), mk (sGen 0 2), mk (sGen 2 0), mk (sGen 2 1)} :
        Set (segreA k ⧸ hIdeal k)) := by
  intro mk
  let B : Set (segreA k ⧸ hIdeal k) :=
    {mk (sGen 0 1), mk (sGen 0 2), mk (sGen 2 0), mk (sGen 2 1)}
  have h01 : mk (sGen 0 1) ∈ B := by simp [B]
  have h02 : mk (sGen 0 2) ∈ B := by simp [B]
  have h20 : mk (sGen 2 0) ∈ B := by simp [B]
  have h21 : mk (sGen 2 1) ∈ B := by simp [B]
  obtain ⟨r00, r22, r10, r12, r11⟩ := q_sGen_relations k
  fin_cases i <;> fin_cases j
  · change mk (sGen 0 0) ∈ _; rw [r00]; exact Submodule.zero_mem _
  · exact Submodule.subset_span h01
  · exact Submodule.subset_span h02
  · change mk (sGen 1 0) ∈ _; rw [r10]; exact Submodule.neg_mem _ (Submodule.subset_span h01)
  · change mk (sGen 1 1) ∈ _; rw [r11]; exact Submodule.sub_mem _
      (Submodule.neg_mem _ (Submodule.subset_span h02)) (Submodule.subset_span h20)
  · change mk (sGen 1 2) ∈ _; rw [r12]; exact Submodule.neg_mem _ (Submodule.subset_span h21)
  · exact Submodule.subset_span h20
  · exact Submodule.subset_span h21
  · change mk (sGen 2 2) ∈ _; rw [r22]; exact Submodule.zero_mem _

private theorem quad_span_aux {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {u v w z e5 : R} (he5 : u * z = e5) (huu : u * u = 0) (hzz : z * z = 0)
    (huv : u * v = 0) (huw : u * w = 0) (hvw : v * w = 0) (hvz : v * z = 0)
    (hwz : w * z = 0) (hvv : v * v = u * z) (hww : w * w = u * z) :
    ∀ x ∈ ({u, v, w, z} : Set R), ∀ y ∈ ({u, v, w, z} : Set R),
      x * y ∈ Submodule.span k {e5} := by
  intro x hx y hy
  have hvu := (mul_comm v u).trans huv; have hwu := (mul_comm w u).trans huw
  have hwv := (mul_comm w v).trans hvw; have hzu := (mul_comm z u).trans he5
  have hzv := (mul_comm z v).trans hvz; have hzw := (mul_comm z w).trans hwz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [huu, hzz, huv, huw, hvw, hvz, hwz, hvv, hww, he5, hvu, hwu, hwv, hzu, hzv, hzw,
      Submodule.zero_mem, Submodule.mem_span_singleton_self]

private theorem sGen_pair_mem_span (k : Type*) [Field k] (i₁ j₁ i₂ j₂ : Fin 3) :
    Ideal.Quotient.mkₐ k (hIdeal k) (sGen i₁ j₁ * sGen i₂ j₂) ∈
      Submodule.span k {Ideal.Quotient.mkₐ k (hIdeal k) (sGen 0 1 * sGen 2 1)} := by
  let mk := Ideal.Quotient.mkₐ k (hIdeal k); let e5 := mk (sGen 0 1 * sGen 2 1)
  let B : Set (segreA k ⧸ hIdeal k) :=
    {mk (sGen 0 1), mk (sGen 0 2), mk (sGen 2 0), mk (sGen 2 1)}
  obtain ⟨huu, hzz, huv, huw, hvw, hvz, hwz, hvv, hww⟩ := q_quad_relations k
  have hpair := quad_span_aux (k := k) (map_mul mk _ _).symm
    huu hzz huv huw hvw hvz hwz hvv hww
  have hmul_span : ∀ x ∈ Submodule.span k B, ∀ y ∈ Submodule.span k B,
      x * y ∈ Submodule.span k {e5} := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx => induction hy using Submodule.span_induction with
      | mem y hy => exact hpair x hx y hy
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁
  rw [map_mul]; exact hmul_span _ (mk_sGen_mem_span k i₁ j₁) _ (mk_sGen_mem_span k i₂ j₂)

private theorem segreGr_three_le_hIdeal (k : Type*) [Field k] :
    (segreGr k 3 : Submodule k (segreA k)) ≤ (hIdeal k).restrictScalars k := by
  let mk := Ideal.Quotient.mkₐ k (hIdeal k); let e5 := mk (sGen 0 1 * sGen 2 1)
  obtain ⟨huu, hzz, huv, huw, _, _, _, _, _⟩ := q_quad_relations k
  have huze : ∀ b ∈ ({mk (sGen 0 1), mk (sGen 0 2), mk (sGen 2 0), mk (sGen 2 1)} :
      Set (segreA k ⧸ hIdeal k)), b * e5 = 0 := fun b hb ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp only [e5, map_mul]
    · rw [← mul_assoc, huu, zero_mul]
    · rw [← mul_assoc, mul_comm (mk (sGen 0 2)), huv, zero_mul]
    · rw [← mul_assoc, mul_comm (mk (sGen 2 0)), huw, zero_mul]
    · rw [mul_left_comm, hzz, mul_zero]
  have hmul_e5 (i j : Fin 3) : mk (sGen i j) * e5 = 0 := by
    have hsp : ∀ x ∈ Submodule.span k ({mk (sGen 0 1), mk (sGen 0 2), mk (sGen 2 0),
        mk (sGen 2 1)} : Set (segreA k ⧸ hIdeal k)), x * e5 = 0 := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem b hb => exact huze b hb
      | zero => rw [zero_mul]
      | add _ _ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
      | smul c _ _ h₁ => rw [smul_mul_assoc, h₁, smul_zero]
    exact hsp _ (mk_sGen_mem_span k i j)
  have h12 (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) :
      sGen (k := k) i₁ j₁ * (sGen i₂ j₂ * sGen i₃ j₃) ∈ hIdeal k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k (hIdeal k)]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (sGen_pair_mem_span k i₂ j₂ i₃ j₃)
    change mk (sGen i₁ j₁ * (sGen i₂ j₂ * sGen i₃ j₃)) = 0
    rw [map_mul, ← hc, mul_smul_comm, hmul_e5, smul_zero]
  have h3 : segreGr k 3 = segreGr k 1 * (segreGr k 1 * segreGr k 1) := by
    rw [segreGr_add_eq_mul k 1 2, segreGr_add_eq_mul k 1 1]
  rw [h3, segreGr_one_eq_span_sGen, Submodule.mul_le]
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem _ hxa =>
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := hxa
    refine Submodule.mul_induction_on hb ?_ fun _ _ hx hy ↦ by
      rw [mul_add]; exact Ideal.add_mem _ hx hy
    intro x hx y hy; induction hx using Submodule.span_induction with
    | mem _ hxb =>
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := hxb
      induction hy using Submodule.span_induction with
      | mem _ hyb => obtain ⟨⟨i₃, j₃⟩, rfl⟩ := hyb; exact h12 i₁ j₁ i₂ j₂ i₃ j₃
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add, mul_add]; exact Ideal.add_mem _ h₁ h₂
      | smul c _ _ h₁ =>
        rw [mul_smul_comm, mul_smul_comm, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h₁
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul, mul_add]; exact Ideal.add_mem _ h₁ h₂
    | smul c _ _ h₁ =>
      rw [smul_mul_assoc, mul_smul_comm, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h₁
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Ideal.add_mem _ h₁ h₂
  | smul c _ _ h₁ => rw [smul_mul_assoc, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h₁

end SegreReduction

/-! ### 3. Graded free `k[T₀..T₄]`-module of rank 6 -/

section FreeModuleRankSix

private noncomputable def basisA {k : Type*} [Field k] : Fin 6 → segreA k
  | 0 => 1 | 1 => sGen 0 1 | 2 => sGen 0 2 | 3 => sGen 2 0 | 4 => sGen 2 1
  | 5 => sGen 0 1 * sGen 2 1

private def shiftDeg : Fin 6 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2

private theorem basisA_mem_segreGr {k : Type*} [Field k] (j : Fin 6) :
    basisA (k := k) j ∈ segreGr k (shiftDeg j) := by
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
  fin_cases j
  · exact SetLike.GradedOne.one_mem
  · exact sGen_mem_segreGr_one 0 1
  · exact sGen_mem_segreGr_one 0 2
  · exact sGen_mem_segreGr_one 2 0
  · exact sGen_mem_segreGr_one 2 1
  · exact SetLike.GradedMul.mul_mem (sGen_mem_segreGr_one 0 1) (sGen_mem_segreGr_one 2 1)

private noncomputable def hAlgHom (k : Type*) [Field k] :
    MvPolynomial (Fin 5) k →ₐ[k] segreA k :=
  MvPolynomial.aeval hElt

private theorem hAlgHom_mem_segreGr {k : Type*} [Field k] {m : ℕ}
    {p : MvPolynomial (Fin 5) k} (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 5) k m) :
    hAlgHom k p ∈ segreGr k m := by
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine (segreGr k m).sum_mem fun e he ↦ ?_
  have hdeg : e.degree = m := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.1 he)
  rw [hAlgHom, MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  have hprod : (e.prod fun i n ↦ hElt (k := k) i ^ n) ∈ segreGr k (e.sum fun _ n ↦ n) :=
    SetLike.prod_mem_graded (segreGr k) (fun i ↦ e i) (fun i ↦ hElt (k := k) i ^ e i)
      fun i _ ↦ by simpa [smul_eq_mul, mul_one] using
        SetLike.pow_mem_graded (e i) (hElt_mem_segreGr_one (k := k) i)
  exact (segreGr k m).smul_mem _ (hdeg ▸ hprod)

private noncomputable def psiMap (k : Type*) [Field k] :
    (Fin 6 → MvPolynomial (Fin 5) k) →ₗ[k] segreA k where
  toFun p := ∑ j : Fin 6, hAlgHom k (p j) * basisA j
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum,
    RingHom.id_apply]

private theorem psiMap_single {k : Type*} [Field k] (j : Fin 6) (q : MvPolynomial (Fin 5) k) :
    psiMap k (Pi.single j q) = hAlgHom k q * basisA j := by
  dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
    fun h ↦ (h (Finset.mem_univ _)).elim]; simp

private noncomputable def shiftedPiece (k : Type*) [Field k] (d s : ℕ) :
    Submodule k (MvPolynomial (Fin 5) k) :=
  if s ≤ d then MvPolynomial.homogeneousSubmodule (Fin 5) k (d - s) else ⊥

private theorem shiftedPiece_of_le {k : Type*} [Field k] {d s : ℕ} (h : s ≤ d) :
    shiftedPiece k d s = MvPolynomial.homogeneousSubmodule (Fin 5) k (d - s) :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private theorem shiftedPiece_of_not_le {k : Type*} [Field k] {d s : ℕ} (h : ¬ s ≤ d) :
    shiftedPiece k d s = ⊥ :=
  ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private noncomputable def srcPiece (k : Type*) [Field k] (d : ℕ) :
    Submodule k (Fin 6 → MvPolynomial (Fin 5) k) :=
  Submodule.pi Set.univ fun j ↦ shiftedPiece k d (shiftDeg j)

private theorem mem_srcPiece_iff {k : Type*} [Field k] {d : ℕ}
    {p : Fin 6 → MvPolynomial (Fin 5) k} :
    p ∈ srcPiece k d ↔ ∀ j : Fin 6, p j ∈ shiftedPiece k d (shiftDeg j) :=
  ⟨fun h j ↦ h j (Set.mem_univ j), fun h j _ ↦ h j⟩

private noncomputable def srcPieceEquiv (k : Type*) [Field k] (d : ℕ) :
    srcPiece k d ≃ₗ[k] ∀ j : Fin 6, shiftedPiece k d (shiftDeg j) where
  toFun p j := ⟨p.1 j, p.2 j (Set.mem_univ j)⟩
  invFun f := ⟨fun j ↦ (f j).1, fun j _ ↦ (f j).2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private theorem psiMap_mem_segreGr {k : Type*} [Field k] {d : ℕ}
    {p : Fin 6 → MvPolynomial (Fin 5) k} (hp : p ∈ srcPiece k d) :
    psiMap k p ∈ segreGr k d := by
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
  dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine (segreGr k d).sum_mem fun j _ ↦ ?_
  have hpj := mem_srcPiece_iff.1 hp j
  by_cases hsd : shiftDeg j ≤ d
  · rw [shiftedPiece_of_le hsd] at hpj
    have hmul := SetLike.GradedMul.mul_mem (hAlgHom_mem_segreGr hpj)
      (basisA_mem_segreGr (k := k) j)
    rwa [Nat.sub_add_cancel hsd] at hmul
  · rw [shiftedPiece_of_not_le hsd, Submodule.mem_bot] at hpj
    rw [hpj, map_zero, zero_mul]; exact (segreGr k d).zero_mem

private theorem finrank_shiftedPiece {k : Type*} [Field k] (d s : ℕ) :
    Module.finrank k (shiftedPiece k d s) = if s ≤ d then Nat.choose (d - s + 4) 4 else 0 := by
  by_cases hsd : s ≤ d
  · rw [shiftedPiece_of_le hsd, ite_eq_left_iff.mpr (fun hn ↦ (hn hsd).elim),
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, show 5 + (d - s) - 1 = d - s + 4 by omega, Nat.choose_symm_add]
  · rw [shiftedPiece_of_not_le hsd, ite_eq_right_iff.mpr (fun hp ↦ (hsd hp).elim), finrank_bot]

private theorem two_mul_choose_add_two (n : ℕ) :
    2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  simp only [Nat.factorial_succ, Nat.factorial_zero, mul_one, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, show n + 2 - 1 = n + 1 by omega] at hd; linarith

private theorem choose_sum_identity (d : ℕ) :
    Nat.choose (d + 4) 4 + 4 * Nat.choose (d + 3) 4 + Nat.choose (d + 2) 4 =
      Nat.multichoose 3 d * Nat.multichoose 3 d := by
  rw [Nat.multichoose_eq, show 3 + d - 1 = d + 2 by omega]
  rcases d with _ | _ | m <;> first | decide |
    (have h24_4 (n : ℕ) : 24 * Nat.choose (n + 4) 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
       have hd := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
       simp only [Nat.factorial_succ, Nat.factorial_zero, mul_one, Nat.descFactorial_succ,
         Nat.descFactorial_zero, Nat.sub_zero, show n + 4 - 1 = n + 3 by omega,
         show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega] at hd
       linarith
     have hL : 24 * (Nat.choose (m + 6) 4 + 4 * Nat.choose (m + 5) 4 + Nat.choose (m + 4) 4) =
         24 * (Nat.choose (m + 4) 2 * Nat.choose (m + 4) 2) := by
       calc 24 * (Nat.choose (m + 6) 4 + 4 * Nat.choose (m + 5) 4 + Nat.choose (m + 4) 4)
         _ = 24 * Nat.choose (m + 6) 4 + 4 * (24 * Nat.choose (m + 5) 4) +
               24 * Nat.choose (m + 4) 4 := by ring
         _ = 6 * (2 * Nat.choose (m + 4) 2) * (2 * Nat.choose (m + 4) 2) := by
               rw [h24_4 (m + 2), h24_4 (m + 1), h24_4 m, two_mul_choose_add_two (m + 2)]; ring
         _ = 24 * (Nat.choose (m + 4) 2 * Nat.choose (m + 4) 2) := by ring
     have hch : Nat.choose (m + 4) (m + 2) = Nat.choose (m + 4) 2 := by
       rw [show m + 4 = (m + 2) + 2 by omega, Nat.choose_symm_add]
     rw [show m + 1 + 1 = m + 2 by omega, show m + 2 + 4 = m + 6 by omega,
       show m + 2 + 3 = m + 5 by omega, show m + 2 + 2 = m + 4 by omega, hch]
     exact mul_left_cancel₀ (by decide : (24 : ℕ) ≠ 0) hL)

private theorem moduleFinite_shiftedPiece {k : Type*} [Field k] (d s : ℕ) :
    Module.Finite k (shiftedPiece k d s) := by
  by_cases hsd : s ≤ d <;> [rw [shiftedPiece_of_le hsd]; rw [shiftedPiece_of_not_le hsd]] <;>
    infer_instance

private theorem finrank_srcPiece_eq_segreGr (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (srcPiece k d) = Module.finrank k (segreGr k d) := by
  have _ (j : Fin 6) : Module.Finite k (shiftedPiece k d (shiftDeg j)) :=
    moduleFinite_shiftedPiece d (shiftDeg j)
  have h0 : Module.finrank k (shiftedPiece k d (shiftDeg 0)) = Nat.choose (d + 4) 4 := by
    rw [finrank_shiftedPiece, shiftDeg, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.zero_le d)).elim),
      Nat.sub_zero]
  have h1 (j : Fin 6) (hj : shiftDeg j = 1) :
      Module.finrank k (shiftedPiece k d (shiftDeg j)) = Nat.choose (d + 3) 4 := by
    rw [finrank_shiftedPiece, hj]; rcases d with _ | d' <;> simp
  have h5 : Module.finrank k (shiftedPiece k d (shiftDeg 5)) = Nat.choose (d + 2) 4 := by
    rw [finrank_shiftedPiece, show shiftDeg 5 = 2 from rfl]
    rcases d with _ | _ | m <;> first | decide |
      (rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim),
        show m + 2 - 2 + 4 = m + 2 + 2 by omega])
  rw [(srcPieceEquiv k d).finrank_eq, Module.finrank_pi_fintype, Fin.sum_univ_six, h0,
    h1 1 rfl, h1 2 rfl, h1 3 rfl, h1 4 rfl, h5, finrank_segreGr, ← choose_sum_identity d]; ring

private theorem X_smul_mem_srcPiece {k : Type*} [Field k] (i : Fin 5) {d : ℕ}
    {w : Fin 6 → MvPolynomial (Fin 5) k} (hw : w ∈ srcPiece k d) :
    (MvPolynomial.X i : MvPolynomial (Fin 5) k) • w ∈ srcPiece k (d + 1) := by
  rw [mem_srcPiece_iff]; intro j; have hwj := mem_srcPiece_iff.1 hw j
  by_cases h1 : shiftDeg j ≤ d
  · rw [shiftedPiece_of_le h1] at hwj
    rw [shiftedPiece_of_le (by omega), Pi.smul_apply, smul_eq_mul]
    have hmul := (isHomogeneous_X k i).mul hwj
    rwa [show 1 + (d - shiftDeg j) = d + 1 - shiftDeg j by omega] at hmul
  · rw [shiftedPiece_of_not_le h1, Submodule.mem_bot] at hwj
    simp only [Pi.smul_apply, hwj, smul_zero, Submodule.zero_mem]

private theorem hIdeal_inter_segreGr_succ_subset_image {k : Type*} [Field k] {d : ℕ}
    (ih : (segreGr k d : Submodule k (segreA k)) ≤ (srcPiece k d).map (psiMap k)) :
    ((hIdeal k).restrictScalars k ⊓ segreGr k (d + 1)) ≤
      (srcPiece k (d + 1)).map (psiMap k) := by
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
  intro r ⟨hrI, hrdeg⟩
  have hspan : hIdeal k = Ideal.span (Set.range (hElt (k := k))) := by
    rw [hIdeal, Ideal.ofList]; congr 1; ext x; simp [Fin.exists_fin_succ, eq_comm]
  obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun (R := segreA k)).1 (hspan ▸ hrI)
  have hdec : r = ∑ i : Fin 5,
      (DirectSum.decompose (segreGr k) (g i) d : segreA k) * hElt i := by
    have hcomp := congrArg (fun x ↦ (DirectSum.decompose (segreGr k) x (d + 1) : segreA k)) hg
    rw [DirectSum.decompose_of_mem_same (segreGr k) hrdeg, DirectSum.decompose_sum,
      DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum] at hcomp
    exact hcomp.symm.trans (Finset.sum_congr rfl fun i _ ↦
      DirectSum.coe_decompose_mul_add_of_right_mem (segreGr k) (i := d) (a := g i)
        (hElt_mem_segreGr_one i))
  rw [hdec]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨w, hw, hwi⟩ := ih (SetLike.coe_mem (DirectSum.decompose (segreGr k) (g i) d))
  refine ⟨(MvPolynomial.X i : MvPolynomial (Fin 5) k) • w, X_smul_mem_srcPiece i hw, ?_⟩
  rw [show psiMap k ((MvPolynomial.X i : MvPolynomial (Fin 5) k) • w) = hElt i * psiMap k w by
    dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hAlgHom, aeval_X, mul_assoc,
      ← Finset.mul_sum], hwi, mul_comm]

private theorem segreGr_subset_image_psiMap (k : Type*) [Field k] (d : ℕ) :
    (segreGr k d : Submodule k (segreA k)) ≤ (srcPiece k d).map (psiMap k) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | _ | m
    · intro x hx
      have hx' : x.1 ∈ SegreSubalgebra.diagonalSubmodule k (Fin 3) (Fin 3) 0 := by
        rw [SegreSubalgebra.diagonalSubmodule_eq_inf_weightedLeft]
        exact ⟨x.2, (Subalgebra.mem_grading_iff _ _).1 hx⟩
      rw [SegreSubalgebra.diagonalSubmodule_zero, Submodule.mem_one] at hx'; obtain ⟨c, hc⟩ := hx'
      refine ⟨Pi.single 0 (MvPolynomial.C c), mem_srcPiece_iff.2 fun j ↦ ?_, ?_⟩
      · fin_cases j <;> simp [shiftedPiece, shiftDeg]
      · rw [psiMap_single, basisA, mul_one, hAlgHom, aeval_C]; exact Subtype.ext hc
    · rw [segreGr_one_eq_span_sGen, Submodule.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
      have mem_h (l : Fin 5) : hElt (k := k) l ∈ (srcPiece k 1).map (psiMap k) := by
        refine ⟨Pi.single 0 (MvPolynomial.X l), mem_srcPiece_iff.2 fun u ↦ ?_, ?_⟩
        · fin_cases u <;> simp [shiftedPiece, shiftDeg, isHomogeneous_X]
        · rw [psiMap_single, basisA, mul_one, hAlgHom, aeval_X]
      have mem_b (b : Fin 6) (hb0 : b ≠ 0) (hb5 : b ≠ 5) :
          basisA (k := k) b ∈ (srcPiece k 1).map (psiMap k) := by
        refine ⟨Pi.single b 1, mem_srcPiece_iff.2 fun u ↦ ?_, ?_⟩
        · by_cases hu : u = b
          · subst hu
            have hsd : shiftDeg u = 1 := by fin_cases u <;> simp [shiftDeg] at hb0 hb5 ⊢
            rw [shiftedPiece_of_le (by omega), hsd, Nat.sub_self, Pi.single_eq_same]
            exact (MvPolynomial.mem_homogeneousSubmodule 0 1).2
              (MvPolynomial.isHomogeneous_one (Fin 5) k)
          · rw [Pi.single_eq_of_ne hu]; exact Submodule.zero_mem _
        · rw [psiMap_single, map_one, one_mul]
      have hb1 := mem_b 1 (by decide) (by decide); have hb2 := mem_b 2 (by decide) (by decide)
      have hb3 := mem_b 3 (by decide) (by decide); have hb4 := mem_b 4 (by decide) (by decide)
      fin_cases i <;> fin_cases j
      · exact mem_h 0
      · exact hb1
      · exact hb2
      · change sGen (k := k) 1 0 ∈ _
        rw [show sGen (k := k) 1 0 = hElt 2 - basisA 1 by simp [hElt, basisA]]
        exact Submodule.sub_mem _ (mem_h 2) hb1
      · change sGen (k := k) 1 1 ∈ _
        rw [show sGen (k := k) 1 1 = hElt 4 - basisA 2 - basisA 3 by simp [hElt, basisA]; ring]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (mem_h 4) hb2) hb3
      · change sGen (k := k) 1 2 ∈ _
        rw [show sGen (k := k) 1 2 = hElt 3 - basisA 4 by simp [hElt, basisA]]
        exact Submodule.sub_mem _ (mem_h 3) hb4
      · exact hb3
      · exact hb4
      · exact mem_h 1
    · have h2 : segreGr k (0 + 1 + 1) = segreGr k 1 * segreGr k 1 := segreGr_add_eq_mul k 1 1
      rw [h2, segreGr_one_eq_span_sGen, Submodule.mul_le]; intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem _ hx' =>
        obtain ⟨⟨i₁, j₁⟩, rfl⟩ := hx'
        induction hy using Submodule.span_induction with
        | mem _ hy' =>
          obtain ⟨⟨i₂, j₂⟩, rfl⟩ := hy'
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (sGen_pair_mem_span k i₁ j₁ i₂ j₂)
          have hc' : sGen (k := k) i₁ j₁ * sGen i₂ j₂ - c • basisA 5 ∈ hIdeal k := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k (hIdeal k),
              map_sub, map_smul, sub_eq_zero]; exact hc.symm
          have hrem_deg : sGen (k := k) i₁ j₁ * sGen i₂ j₂ - c • basisA 5 ∈ segreGr k 2 := by
            let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
            exact (segreGr k 2).sub_mem (SetLike.GradedMul.mul_mem
              (sGen_mem_segreGr_one i₁ j₁) (sGen_mem_segreGr_one i₂ j₂))
              ((segreGr k 2).smul_mem c (basisA_mem_segreGr 5))
          have hrem_im := hIdeal_inter_segreGr_succ_subset_image (ih 1 (by omega)) ⟨hc', hrem_deg⟩
          have he5_im : c • basisA (k := k) 5 ∈ (srcPiece k 2).map (psiMap k) := by
            refine ⟨Pi.single 5 (MvPolynomial.C c), mem_srcPiece_iff.2 fun u ↦ ?_, ?_⟩
            · fin_cases u <;> simp [shiftedPiece, shiftDeg]
            · rw [psiMap_single, hAlgHom, aeval_C, Algebra.smul_def]
          simpa using Submodule.add_mem _ hrem_im he5_im
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul c _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
      | smul c _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
    · have hle : (segreGr k (m + 3) : Submodule k (segreA k)) ≤ (hIdeal k).restrictScalars k := by
        rw [show m + 3 = 3 + m by omega, segreGr_add_eq_mul, Submodule.mul_le]
        intro a ha b _; exact Ideal.mul_mem_right b _ (segreGr_three_le_hIdeal k ha)
      exact fun _ hx ↦ hIdeal_inter_segreGr_succ_subset_image (ih (m + 2) (by omega)) ⟨hle hx, hx⟩

private theorem psiMap_bijective_on_piece (k : Type*) [Field k] (d : ℕ) :
    Function.Bijective (((psiMap k).domRestrict (srcPiece k d)).codRestrict (segreGr k d)
      (fun x ↦ psiMap_mem_segreGr x.2)) := by
  let _ : Module.Finite k (segreGr k d) := moduleFinite_segreGr k d
  have _ (j : Fin 6) : Module.Finite k (shiftedPiece k d (shiftDeg j)) :=
    moduleFinite_shiftedPiece d (shiftDeg j)
  have _ : Module.Finite k (srcPiece k d) := Module.Finite.equiv (srcPieceEquiv k d).symm
  have hsurj : Function.Surjective (((psiMap k).domRestrict (srcPiece k d)).codRestrict
      (segreGr k d) (fun x ↦ psiMap_mem_segreGr x.2)) := by
    rintro ⟨y, hy⟩; obtain ⟨w, hw, hwy⟩ := segreGr_subset_image_psiMap k d hy
    exact ⟨⟨w, hw⟩, Subtype.ext hwy⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_srcPiece_eq_segreGr k d)).2 hsurj, hsurj⟩

private theorem psiMap_bijective (k : Type*) [Field k] : Function.Bijective (psiMap k) := by
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
  constructor
  · intro x y hxy
    suffices h : ∀ z : Fin 6 → MvPolynomial (Fin 5) k, psiMap k z = 0 → z = 0 from
      sub_eq_zero.1 (h (x - y) (by rw [map_sub, hxy, sub_self]))
    intro z hz
    let D : ℕ := ∑ j : Fin 6, (z j).totalDegree
    let zComp : ℕ → Fin 6 → MvPolynomial (Fin 5) k := fun d j ↦
      if shiftDeg j ≤ d then MvPolynomial.homogeneousComponent (d - shiftDeg j) (z j) else 0
    have hzComp_mem (d : ℕ) : zComp d ∈ srcPiece k d := mem_srcPiece_iff.2 fun j ↦ by
      by_cases hsd : shiftDeg j ≤ d
      · rw [shiftedPiece_of_le hsd]
        simpa only [zComp, hsd, ↓reduceIte] using MvPolynomial.homogeneousComponent_mem _ (z j)
      · rw [shiftedPiece_of_not_le hsd]; simp [zComp, hsd]
    have hz_sum : ∑ d ∈ Finset.range (D + 3), zComp d = z := by
      funext j; rw [Finset.sum_apply]
      have hj_le : (z j).totalDegree ≤ D := Finset.single_le_sum
        (f := fun i ↦ (z i).totalDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hz_full (N : ℕ) (hN : (z j).totalDegree < N) :
          ∑ m ∈ Finset.range N, MvPolynomial.homogeneousComponent m (z j) = z j := by
        rw [← Finset.sum_subset (Finset.range_mono hN) (fun m _ hm2 ↦
          MvPolynomial.homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hm2; omega)),
          MvPolynomial.sum_homogeneousComponent]
      have hz_shift (s : ℕ) (hs : s ≤ 2) : ∑ d ∈ Finset.range (D + 3),
          (if s ≤ d then MvPolynomial.homogeneousComponent (d - s) (z j) else 0) = z j := by
        rcases s with _ | _ | _ | s <;> try omega
        · simpa using hz_full (D + 3) (by omega)
        · rw [Finset.sum_range_succ']; simpa using hz_full (D + 2) (by omega)
        · rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simpa using hz_full (D + 1) (by omega)
      exact hz_shift (shiftDeg j) (by fin_cases j <;> decide)
    let yDS : DirectSum ℕ (fun d ↦ segreGr k d) :=
      ∑ d ∈ Finset.range (D + 3),
        DirectSum.of _ d ⟨psiMap k (zComp d), psiMap_mem_segreGr (hzComp_mem d)⟩
    have hy0 : DirectSum.coeAddMonoidHom (segreGr k) yDS = 0 := by
      rw [map_sum]; simpa [yDS, ← map_sum, hz_sum] using hz
    have hy_eq : yDS = 0 := (SegreSubalgebra.isInternal_grading_left (R := k) (σ := Fin 3)
      (τ := Fin 3)).1 (by simpa using hy0)
    have hind (d : ℕ) (hd : d ∈ Finset.range (D + 3)) : psiMap k (zComp d) = 0 := by
      have hsum_d : (yDS d : segreA k) = psiMap k (zComp d) := by
        simp only [yDS, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
        rw [Finset.sum_eq_single d (fun b _ hbd ↦ by
          rw [DirectSum.of_eq_of_ne b d _ hbd.symm, ZeroMemClass.coe_zero]) fun h ↦ (h hd).elim]
        simp
      simpa [hsum_d] using congrArg
        (fun u : DirectSum ℕ (fun i ↦ segreGr k i) ↦ (u d : segreA k)) hy_eq
    rw [← hz_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    let F := ((psiMap k).domRestrict (srcPiece k d)).codRestrict (segreGr k d)
      (fun x ↦ psiMap_mem_segreGr x.2)
    have hF : F ⟨zComp d, hzComp_mem d⟩ = F 0 := by
      rw [map_zero]; apply Subtype.ext; rw [ZeroMemClass.coe_zero]; exact hind d hd
    exact (congrArg Subtype.val ((psiMap_bijective_on_piece k d).1 hF)).trans
      (ZeroMemClass.coe_zero _)
  · intro a
    have hmem : a ∈ ⨆ d : ℕ, segreGr k d := by
      rw [(SegreSubalgebra.isInternal_grading_left (R := k) (σ := Fin 3)
        (τ := Fin 3)).submodule_iSup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).1 hmem
    choose w hcw using fun d ↦ (psiMap_bijective_on_piece k d).2 ⟨c d, hc d⟩
    exact ⟨∑ d ∈ c.support, (w d).1,
      (map_sum (psiMap k) _ _).trans
        (Finset.sum_congr rfl fun d _ ↦ congrArg Subtype.val (hcw d))⟩

end FreeModuleRankSix

/-! ### 4. Cohen–Macaulayness of `A_𝔪`, open locus `U`, and generic diagonal dimension `6` -/

section CohenMacaulayAndGenericLocus

private theorem isWeaklyRegular_pi {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular (ι → M) rs := by
  induction rs generalizing M with
  | nil => exact RingTheory.Sequence.IsWeaklyRegular.nil R (ι → M)
  | cons r rs ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at h ⊢
    refine ⟨fun x y hxy ↦ funext fun i ↦ h.1 (congrFun hxy i), ?_⟩
    have hmem (f : ι → M) : f ∈ (r • (⊤ : Submodule R (ι → M))) ↔
        ∀ i, f i ∈ (r • (⊤ : Submodule R M)) := by
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      exact ⟨fun ⟨g, hg⟩ i ↦ ⟨g i, congrFun hg i⟩,
        fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec⟩⟩
    let π : (ι → M) →ₗ[R] (ι → QuotSMulTop r M) :=
      LinearMap.pi fun i ↦ (Submodule.mkQ (r • (⊤ : Submodule R M))).comp (LinearMap.proj i)
    let L : QuotSMulTop r (ι → M) →ₗ[R] (ι → QuotSMulTop r M) := Submodule.liftQ _ π fun f hf ↦
      funext fun i ↦ (Submodule.Quotient.mk_eq_zero (r • ⊤)).2 ((hmem f).1 hf i)
    have hker : LinearMap.ker π ≤ (r • (⊤ : Submodule R (ι → M))) := fun f hf ↦
        (hmem f).2 fun i ↦ by
      have hi : Submodule.Quotient.mk (f i) = (0 : QuotSMulTop r M) :=
        congrFun (LinearMap.mem_ker.1 hf) i
      exact (Submodule.Quotient.mk_eq_zero _).1 hi
    have hbij : Function.Bijective L := by
      refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker), fun g ↦ ?_⟩
      choose f hf using fun i ↦ Submodule.Quotient.mk_surjective _ (g i)
      exact ⟨Submodule.Quotient.mk f, funext hf⟩
    exact ((LinearEquiv.ofBijective L hbij).isWeaklyRegular_congr rs).2 (ih h.2)

private theorem segreA_krullDim_and_isWeaklyRegular_hElt (k : Type*) [Field k] :
    ringKrullDim (segreA k) = 5 ∧
      RingTheory.Sequence.IsWeaklyRegular (segreA k) ((List.finRange 5).map (hElt (k := k))) := by
  let _ : Algebra (MvPolynomial (Fin 5) k) (segreA k) := (hAlgHom k).toRingHom.toAlgebra
  have hinj : Function.Injective (hAlgHom k).toRingHom := fun p q hpq ↦ by
    have hpsi : psiMap k (Pi.single 0 p) = psiMap k (Pi.single 0 q) := by
      simpa [psiMap_single, basisA] using hpq
    simpa using congrArg (fun f : Fin 6 → MvPolynomial (Fin 5) k ↦ f 0)
      ((psiMap_bijective k).1 hpsi)
  let psiMod : (Fin 6 → MvPolynomial (Fin 5) k) →ₗ[MvPolynomial (Fin 5) k] segreA k :=
    { toFun := psiMap k, map_add' := (psiMap k).map_add'
      map_smul' := fun r p ↦ by
        dsimp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk]
        change (∑ j : Fin 6, hAlgHom k (r * p j) * basisA j) =
          hAlgHom k r * (∑ j : Fin 6, hAlgHom k (p j) * basisA j)
        simp only [map_mul, mul_assoc, ← Finset.mul_sum] }
  have _ : Module.Finite (MvPolynomial (Fin 5) k) (segreA k) :=
    Module.Finite.of_surjective psiMod (psiMap_bijective k).2
  have _ : Algebra.IsIntegral (MvPolynomial (Fin 5) k) (segreA k) :=
    Algebra.IsIntegral.of_finite (MvPolynomial (Fin 5) k) (segreA k)
  have hdim : ringKrullDim (segreA k) = 5 := by
    rw [TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial (hAlgHom k).toRingHom hinj
      (fun x ↦ Algebra.IsIntegral.isIntegral x), Nat.card_fin]; rfl
  have hsegre : RingTheory.Sequence.IsWeaklyRegular (segreA k)
      ((List.finRange 5).map MvPolynomial.X) :=
    ((LinearEquiv.ofBijective psiMod (psiMap_bijective k)).isWeaklyRegular_congr _).1
      (isWeaklyRegular_pi _ (MvPolynomial.isWeaklyRegular_map_X _ (List.nodup_finRange 5)))
  have hfor : List.Forall₂
      (fun (r : MvPolynomial (Fin 5) k) (s : segreA k) ↦
        ∀ x : segreA k, (AddEquiv.refl (segreA k)) (r • x) = s • (AddEquiv.refl (segreA k)) x)
      ((List.finRange 5).map MvPolynomial.X) ((List.finRange 5).map hElt) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _ x; change hAlgHom k (MvPolynomial.X i) * x = hElt i * x; simp [hAlgHom]
  exact ⟨hdim, (AddEquiv.isWeaklyRegular_congr hfor).1 hsegre⟩

private theorem mem_maxIdeal_of_mem_segreGr_one {k : Type*} [Field k] {a : segreA k}
    (ha : a ∈ segreGr k 1) : a ∈ SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3) := by
  rw [SegreSubalgebra.mem_maxIdeal_iff, MvPolynomial.constantCoeff_eq]
  rw [Subalgebra.mem_grading_iff, mem_weightedHomogeneousSubmodule] at ha
  by_contra hc; have hw := ha hc; rw [map_zero] at hw; exact zero_ne_one hw

private theorem isCohenMacaulay_segreA_localized (k : Type*) [Field k] :
    let 𝔪 := SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)
    have _ : 𝔪.IsPrime := SegreSubalgebra.isPrime_maxIdeal
    Module.IsCohenMacaulay (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪) ∧
      Module.supportDim (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪) = 5 := by
  let 𝔪 := SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)
  have _ : 𝔪.IsMaximal := SegreSubalgebra.isMaximal_maxIdeal
  have _ : 𝔪.IsPrime := SegreSubalgebra.isPrime_maxIdeal
  let A_𝔪 := Localization.AtPrime 𝔪
  have _ : IrreducibleSpace (PrimeSpectrum (segreA k)) := PrimeSpectrum.irreducibleSpace
  have hsupp : Module.supportDim A_𝔪 A_𝔪 = 5 := by
    rw [Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 A_𝔪,
      TauCeti.height_eq_ringKrullDim_of_isMaximal k 𝔪,
      (segreA_krullDim_and_isWeaklyRegular_hElt k).1]
  have hmem : ∀ r ∈ (List.finRange 5).map (hElt (k := k)), r ∈ 𝔪 := by
    rintro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
    exact mem_maxIdeal_of_mem_segreGr_one (hElt_mem_segreGr_one i)
  have hlen_depth : (5 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of (segreA k) (segreA k)) := by
    simpa using 𝔪.length_le_depth_of_isWeaklyRegular (ModuleCat.of (segreA k) (segreA k))
      ((List.finRange 5).map hElt) (segreA_krullDim_and_isWeaklyRegular_hElt k).2 hmem
  have hloc_depth : (5 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A_𝔪 A_𝔪) := by
    rw [← Ideal.depth_localizedModule_self 𝔪]
    exact (Ideal.le_depth_iff_forall_prime 𝔪 (ModuleCat.of (segreA k) (segreA k))).1
      hlen_depth 𝔪 le_rfl
  have _ : IsNoetherianRing A_𝔪 := IsLocalization.isNoetherianRing 𝔪.primeCompl A_𝔪 inferInstance
  exact ⟨Module.isCohenMacaulay_iff_supportDim_le_depth.2
    (hsupp ▸ WithBot.coe_le_coe.2 hloc_depth), hsupp⟩

private theorem continuous_add_const_zariski {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (c : V) :
    @Continuous V V (Module.zariskiTopology K V) (Module.zariskiTopology K V) (· + c) := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V; let n := Module.finrank K V
  let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
  let b := Module.finBasis K V
  rw [show (· + c) = (Module.zariskiHomeomorph b.equivFun).symm ∘
      (fun x : Fin n → K ↦ x + b.equivFun c) ∘ (Module.zariskiHomeomorph b.equivFun) from
    funext fun v ↦ by simp only [Function.comp_apply, Module.zariskiHomeomorph_apply,
      Module.zariskiHomeomorph_symm_apply, ← map_add, LinearEquiv.symm_apply_apply]]
  refine (Module.zariskiHomeomorph b.equivFun).symm.continuous.comp
    (Continuous.comp ?_ (Module.zariskiHomeomorph b.equivFun).continuous)
  rw [continuous_iff_isClosed]; intro S hS; obtain ⟨I, rfl⟩ := (isClosed_affineZariski_iff).1 hS
  let d := b.equivFun c
  let τ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C (d i)
  have heq : (fun x : Fin n → K ↦ x + d) ⁻¹' MvPolynomial.zeroLocus K I =
      MvPolynomial.zeroLocus K (I.map τ.toRingHom) := by
    ext x; simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
    change (I ≤ RingHom.ker (MvPolynomial.aeval (x + d)).toRingHom) ↔
      (I.map τ.toRingHom ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom)
    rw [Ideal.map_le_iff_le_comap]
    have hcomp_alg : (MvPolynomial.aeval x).comp τ = MvPolynomial.aeval (x + d) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [τ]
    have hker : (RingHom.ker (MvPolynomial.aeval x).toRingHom).comap τ.toRingHom =
        RingHom.ker (MvPolynomial.aeval (x + d)).toRingHom := by
      ext p
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact iff_of_eq (congrArg (· = 0) (AlgHom.congr_fun hcomp_alg p))
    rw [hker]
  rw [heq]; exact isClosed_affineZariski_zeroLocus _

private theorem mem_ideal_of_notMem_maxIdeal_mul_mem {k : Type*} [Field k]
    {I : Ideal (segreA k)}
    (hI : let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
      I.IsHomogeneous (segreGr k))
    {s x : segreA k} (hs : s ∉ SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)) (hsx : s * x ∈ I) :
    x ∈ I := by
  classical
  let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft; by_contra hx
  have hex : ∃ d : ℕ, (DirectSum.decompose (segreGr k) x d : segreA k) ∉ I := by
    by_contra hall; push Not at hall; exact hx (hI.mem_iff.2 hall)
  let d := Nat.find hex
  have hd_not : (DirectSum.decompose (segreGr k) x d : segreA k) ∉ I := Nat.find_spec hex
  have hd_min : ∀ m < d, (DirectSum.decompose (segreGr k) x m : segreA k) ∈ I := fun m hm ↦
    by_contra fun hn ↦ Nat.find_min hex hm hn
  have hsx_d : (DirectSum.decompose (segreGr k) (s * x) d : segreA k) ∈ I := hI.mem_iff.1 hsx d
  have hdec_sum : (DirectSum.decompose (segreGr k) (s * x) d : segreA k) =
      ∑ i ∈ (DirectSum.decompose (segreGr k) s).support,
        if i ≤ d then (DirectSum.decompose (segreGr k) s i : segreA k) *
          (DirectSum.decompose (segreGr k) x (d - i) : segreA k) else 0 := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (segreGr k) s, Finset.sum_mul,
      DirectSum.decompose_sum, DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦
      DirectSum.coe_decompose_mul_of_left_mem (segreGr k) d (SetLike.coe_mem _)
  have hs0 : (DirectSum.decompose (segreGr k) s 0 : segreA k) =
      algebraMap k (segreA k) (MvPolynomial.constantCoeff (R := k) s.1) := by
    apply Subtype.ext; rw [SegreSubalgebra.coe_decompose_grading_left]; ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, Subalgebra.coe_algebraMap,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    by_cases he : e = 0
    · subst he; simp [MvPolynomial.constantCoeff_eq]
    · simp only [show ¬(0 = e) from fun h ↦ he h.symm, ↓reduceIte]; split_ifs with hw
      · by_contra hcoeff
        have hL : degLeft e = 0 := by rwa [degLeft_apply_eq_weight]
        have hR : degRight e = 0 := by
          by_contra hR0
          exact hcoeff ((MvPolynomial.mem_segreSubalgebra_iff_coeff.1 s.2) e (by omega))
        exact he (eq_zero_iff_degLeft_eq_zero_and_degRight_eq_zero.2 ⟨hL, hR⟩)
      · rfl
  have hs0_mul : (DirectSum.decompose (segreGr k) s 0 : segreA k) *
      (DirectSum.decompose (segreGr k) x d : segreA k) ∈ I := by
    have hsum_rest : (∑ i ∈ (DirectSum.decompose (segreGr k) s).support.erase 0,
        if i ≤ d then (DirectSum.decompose (segreGr k) s i : segreA k) *
          (DirectSum.decompose (segreGr k) x (d - i) : segreA k) else 0) ∈ I :=
      I.sum_mem fun i hi ↦ by
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
        split_ifs with hid
        · exact I.mul_mem_left _ (hd_min (d - i) (by omega))
        · exact I.zero_mem
    by_cases h0 : 0 ∈ (DirectSum.decompose (segreGr k) s).support
    · rw [hdec_sum, ← Finset.add_sum_erase _ _ h0] at hsx_d; simpa using I.sub_mem hsx_d hsum_rest
    · have hs0z : DirectSum.decompose (segreGr k) s 0 = 0 := DFinsupp.notMem_support_iff.1 h0
      rw [hs0z, ZeroMemClass.coe_zero, zero_mul]; exact I.zero_mem
  have hx' := Ideal.mul_mem_left I (algebraMap k (segreA k)
    (MvPolynomial.constantCoeff (R := k) s.1)⁻¹) (hs0 ▸ hs0_mul)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mt SegreSubalgebra.mem_maxIdeal_iff.2 hs),
    map_one, one_mul] at hx'; exact hd_not hx'

private theorem ideal_smul_top {R : Type*} [CommRing R] (J : Ideal R) :
    J • (⊤ : Submodule R R) = J :=
  le_antisymm (Submodule.smul_le.2 fun _ ha _ _ ↦ J.mul_mem_right _ ha)
    fun _ hx ↦ by simpa using Submodule.smul_mem_smul hx (Submodule.mem_top : (1 : R) ∈ ⊤)

private theorem isSMulRegular_quot_iff {R : Type*} [CommRing R] {I : Ideal R}
    {P : Submodule R R} (hP : P = I) (g : R) :
    IsSMulRegular (R ⧸ P) g ↔ ∀ a b : R, g * (a - b) ∈ I → a - b ∈ I := by
  rw [hP]; let J : Submodule R R := I
  refine ⟨fun h a b hab ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h0 : (fun x ↦ g • x) (Submodule.Quotient.mk (a - b) : R ⧸ J) = (fun x ↦ g • x) 0 := by
      dsimp only
      rw [smul_zero, ← Submodule.Quotient.mk_smul J, smul_eq_mul g (a - b),
        Submodule.Quotient.mk_eq_zero J]; exact hab
    exact (Submodule.Quotient.mk_eq_zero J).1 (h h0)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective J y; dsimp only at hxy
    have hmul : g * (a - b) ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero J, ← smul_eq_mul g (a - b),
        Submodule.Quotient.mk_smul J, Submodule.Quotient.mk_sub J, smul_sub, hxy, sub_self]
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub J, Submodule.Quotient.mk_eq_zero J]
    exact h a b hmul

private theorem isWeaklyRegular_segreA_of_localized {k : Type*} [Field k]
    (gs : List (segreA k)) (hhom : ∀ g ∈ gs, g ∈ segreGr k 1)
    (hloc : let 𝔪 := SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)
      have _ : 𝔪.IsPrime := SegreSubalgebra.isPrime_maxIdeal
      RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime 𝔪)
        (gs.map (algebraMap (segreA k) (Localization.AtPrime 𝔪)))) :
    RingTheory.Sequence.IsWeaklyRegular (segreA k) gs := by
  let 𝔪 := SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)
  have _ : 𝔪.IsPrime := SegreSubalgebra.isPrime_maxIdeal
  let ιₘ := algebraMap (segreA k) (Localization.AtPrime 𝔪)
  have hloc' : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime 𝔪) (gs.map ιₘ) := hloc
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin] at hloc' ⊢
  intro i; have hloc_i := hloc' ⟨i.1, by simp⟩
  let I : Ideal (segreA k) := Ideal.ofList (List.take i.1 gs)
  have hI_hom : let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
      I.IsHomogeneous (segreGr k) := by
    let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
    dsimp only [I]; rw [Ideal.ofList]
    exact Ideal.homogeneous_span (segreGr k) _ fun g hg ↦ ⟨1, hhom g (List.mem_of_mem_take hg)⟩
  have hI_map : Ideal.ofList (List.take i.1 (gs.map ιₘ)) = I.map ιₘ := by
    dsimp only [I]; rw [← List.map_take, Ideal.ofList, Ideal.ofList, Ideal.map_span]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  rw [hI_map, isSMulRegular_quot_iff (ideal_smul_top (I.map ιₘ)) _] at hloc_i
  rw [isSMulRegular_quot_iff (ideal_smul_top (Ideal.ofList (List.take i.1 gs))) _]
  intro a b hab
  have hloc_ab := hloc_i (ιₘ a) (ιₘ b) (by
    change (gs.map ιₘ)[i.1] * (ιₘ a - ιₘ b) ∈ I.map ιₘ
    rw [List.getElem_map, ← map_sub, ← map_mul]; exact Ideal.mem_map_of_mem ιₘ hab)
  rw [← map_sub, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl] at hloc_ab
  obtain ⟨s, hs, hsab⟩ := hloc_ab
  exact mem_ideal_of_notMem_maxIdeal_mul_mem hI_hom hs hsab

private def cRec : ℕ → ℕ → ℤ
  | 0, d => (Nat.choose (d + 2) 2 * Nat.choose (d + 2) 2 : ℤ)
  | r + 1, d => if 1 ≤ d then cRec r d - cRec r (d - 1) else cRec r d

private theorem cRec_four_eq_six {d : ℕ} (hd : 2 ≤ d) : cRec 4 d = 6 := by
  have h0 (n : ℕ) : 4 * cRec 0 n = ((n + 2 : ℤ) * (n + 1)) ^ 2 := by
    have hc : 2 * (Nat.choose (n + 2) 2 : ℤ) = (n + 2 : ℤ) * (n + 1) := by
      exact_mod_cast two_mul_choose_add_two n
    calc 4 * cRec 0 n = (2 * (Nat.choose (n + 2) 2 : ℤ)) ^ 2 := by simp only [cRec]; ring
      _ = ((n + 2 : ℤ) * (n + 1)) ^ 2 := by rw [hc]
  rcases d with _ | _ | _ | _ | m <;> first | omega | decide |
    (change cRec 4 (m + 4) = 6
     have h4 : cRec 4 (m + 4) = cRec 0 (m + 4) - 4 * cRec 0 (m + 3) + 6 * cRec 0 (m + 2) -
         4 * cRec 0 (m + 1) + cRec 0 m := by simp [cRec]; ring
     have e4 := h0 (m + 4); have e3 := h0 (m + 3); have e2 := h0 (m + 2)
     have e1 := h0 (m + 1); have e0 := h0 m; push_cast at e4 e3 e2 e1 e0
     have hmul : 4 * cRec 4 (m + 4) = 24 := by
       rw [h4]; linear_combination e4 - 4 * e3 + 6 * e2 - 4 * e1 + e0
     omega)

private theorem coeff_segreA_quotient_of_isWeaklyRegular {k : Type*} [Field k]
    (fA : Fin 4 → segreA k) (hfA : ∀ l, fA l ∈ segreGr k 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (segreA k) ((List.finRange 4).map fA))
    {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank k (quotientPiece (segreGr k) (Ideal.span (Set.range fA)) d) = 6 := by
  let segreGrUnit : (Unit →₀ ℕ) → Submodule k (segreA k) := fun α ↦ segreGr k (α ())
  let eUnit : (Unit →₀ ℕ) ≃ ℕ := ⟨(· ()), Finsupp.single (),
    fun α ↦ Finsupp.ext fun u ↦ by cases u; simp, fun n ↦ by simp⟩
  have hInt : DirectSum.IsInternal segreGrUnit :=
    (SegreSubalgebra.isInternal_grading_left (R := k) (σ := Fin 3) (τ := Fin 3)).comp_equiv eUnit
  let eSum := AddEquiv.ofBijective (DirectSum.coeAddMonoidHom segreGrUnit) hInt
  let _ : SetLike.GradedMonoid segreGrUnit :=
    { one_mem := by
        change (1 : segreA k) ∈ segreGr k 0
        let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
        exact SetLike.GradedOne.one_mem
      mul_mem := fun {α β} {a b} ha hb ↦ by
        change a * b ∈ segreGr k (α () + β ())
        let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
        exact SetLike.GradedMul.mul_mem ha hb }
  let _ : DirectSum.Decomposition segreGrUnit :=
    DirectSum.Decomposition.mk eSum.symm eSum.right_inv eSum.left_inv
  let _ : GradedAlgebra segreGrUnit := GradedRing.mk
  have _ (α) : Module.Finite k (segreGrUnit α) := moduleFinite_segreGr k (α ())
  let fs : List (segreA k × (Unit →₀ ℕ)) :=
    (List.finRange 4).map fun l ↦ (fA l, Finsupp.single () 1)
  have hfst : fs.map Prod.fst = (List.finRange 4).map fA := by simp [fs]
  have hI : Ideal.ofList (fs.map Prod.fst) = Ideal.span (Set.range fA) := by
    rw [hfst, Ideal.ofList]; congr 1; ext x; simp [eq_comm]
  have hser := multiHilbertSeries_quotient_of_isWeaklyRegular segreGrUnit fs
    (fun p hp ↦ by obtain ⟨l, _, rfl⟩ := List.mem_map.1 hp; simpa [segreGrUnit] using hfA l)
    (by rwa [hfst])
  have hprod :
      (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries Unit ℤ)).prod =
        (1 - MvPowerSeries.monomial (Finsupp.single () 1) (1 : ℤ)) ^ 4 := by
    rw [show (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries Unit ℤ)) =
      List.replicate 4 (1 - MvPowerSeries.monomial (Finsupp.single () 1) (1 : ℤ)) by
        simp [fs, List.finRange_succ], List.prod_replicate]
  rw [hI, hprod] at hser
  have hcoeff_rec (r n : ℕ) : MvPowerSeries.coeff (Finsupp.single () n)
      (multiHilbertSeries k segreGrUnit *
        (1 - MvPowerSeries.monomial (Finsupp.single () 1) (1 : ℤ)) ^ r) = cRec r n := by
    induction r generalizing n with
    | zero =>
      rw [pow_zero, mul_one, coeff_multiHilbertSeries]
      have hsub : segreGrUnit (Finsupp.single () n) = segreGr k n := by simp [segreGrUnit]
      rw [(LinearEquiv.ofEq _ _ hsub).finrank_eq, finrank_segreGr, Nat.multichoose_eq,
        show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]; rfl
    | succ r ih =>
      rw [pow_succ', mul_left_comm, sub_mul, one_mul, map_sub,
        MvPowerSeries.coeff_monomial_mul, cRec]
      have hle : Finsupp.single () 1 ≤ Finsupp.single () n ↔ 1 ≤ n :=
        ⟨fun h ↦ by simpa using h (), fun h u ↦ by cases u; simpa using h⟩
      by_cases hn : 1 ≤ n
      · rw [ite_eq_left_iff.mpr (fun hnp ↦ (hnp (hle.2 hn)).elim),
          ite_eq_left_iff.mpr (fun hnp ↦ (hnp hn).elim), one_mul,
          show Finsupp.single () n - Finsupp.single () 1 = Finsupp.single () (n - 1) from
            Finsupp.ext fun u ↦ by cases u; simp, ih n, ih (n - 1)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hn (hle.1 h)).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), sub_zero, ih n]
  have hfin := congrArg (MvPowerSeries.coeff (Finsupp.single () d)) hser
  rw [coeff_multiHilbertSeries, hcoeff_rec 4 d, cRec_four_eq_six hd] at hfin
  have hpiece : quotientPiece segreGrUnit (Ideal.span (Set.range fA)) (Finsupp.single () d) =
      quotientPiece (segreGr k) (Ideal.span (Set.range fA)) d := by
    rw [quotientPiece_def, quotientPiece_def]; simp [segreGrUnit]
  rw [(LinearEquiv.ofEq _ _ hpiece).finrank_eq] at hfin; exact_mod_cast hfin

private theorem ideal_span_range_fin5_eq_ofList {R : Type*} [CommRing R] (g : Fin 5 → R) :
    Ideal.span (Set.range g) = Ideal.ofList [g 0, g 1, g 2, g 3, g 4] := by
  rw [Ideal.ofList]; congr 1; ext x
  simp only [Set.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]

private theorem submodule_eq_bot_of_equiv {R M₁ M₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module R M₂]
    {S₁ : Submodule R M₁} {S₂ : Submodule R M₂} (e : S₁ ≃ₗ[R] S₂) (h : S₂ = ⊥) : S₁ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hy : (e ⟨x, hx⟩).1 = 0 := by rw [← Submodule.mem_bot (R := R), ← h]; exact (e ⟨x, hx⟩).2
  exact congrArg Subtype.val (e.injective (Subtype.ext
    (hy.trans (congrArg Subtype.val (map_zero e)).symm)))

/-- Over any infinite field `k`, for four generic `(1, 1)`-forms on
$\mathbb{P}^2 \times \mathbb{P}^2$, the diagonal `(d, d)`-coefficient of the generic
bigraded Hilbert series equals `6` for all `d ≥ 2`. -/
theorem p2p2_four_one_one_generic_diag (k : Type*) [Field k] [Infinite k]
    {d : ℕ} (hd : 2 ≤ d) :
    MvPowerSeries.coeff (bideg d d)
        (genericHilbertSeries k p2p2Weights (fun _ : Fin 4 ↦ bideg 1 1)
          p2p2Weights_ne_zero) = 6 := by
  let W₄ := WeightedFormTuple k p2p2Weights (fun _ : Fin 4 ↦ bideg 1 1)
  let W₅ := WeightedFormTuple k p2p2Weights (fun _ : Fin 5 ↦ bideg 1 1)
  have _ : FiniteDimensional k W₄ := moduleFinite_weightedFormTuple p2p2Weights_ne_zero
  have _ : FiniteDimensional k W₅ := moduleFinite_weightedFormTuple p2p2Weights_ne_zero
  have _ : Module.Finite k (weightedHomogeneousSubmodule k p2p2Weights (bideg 3 3)) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p2p2Weights_ne_zero (bideg 3 3)
  let _ : TopologicalSpace W₄ := Module.zariskiTopology k W₄
  let _ : TopologicalSpace W₅ := Module.zariskiTopology k W₅
  have hElt_mem (i : Fin 5) :
      (hElt (k := k) i).1 ∈ weightedHomogeneousSubmodule k p2p2Weights (bideg 1 1) := by
    rw [← map_val_segreGr_eq_p2p2]; exact ⟨hElt i, hElt_mem_segreGr_one i, rfl⟩
  let h4Form : weightedHomogeneousSubmodule k p2p2Weights (bideg 1 1) := ⟨(hElt 4).1, hElt_mem 4⟩
  let snocForm (f : W₄) : W₅ := fun i ↦ if h : i.1 < 4 then f ⟨i.1, h⟩ else h4Form
  let U : Set W₄ := {f | quotientPiece (weightedHomogeneousSubmodule k p2p2Weights)
    (idealOfTuple (snocForm f)) (bideg 3 3) = ⊥}
  have hU_open : @IsOpen W₄ (Module.zariskiTopology k W₄) U := by
    have hadd4 (f g : W₄) (j) : (f + g) j = f j + g j := rfl
    have hsmul4 (c : k) (f : W₄) (j) : (c • f) j = c • f j := rfl
    have hadd5 (f g : W₅) (i) : (f + g) i = f i + g i := rfl
    have hsmul5 (c : k) (f : W₅) (i) : (c • f) i = c • f i := rfl
    let L : W₄ →ₗ[k] W₅ :=
      { toFun := fun f i ↦ if h : i.1 < 4 then f ⟨i.1, h⟩ else 0
        map_add' := fun _ _ ↦ funext fun i ↦ by
          rw [hadd5]; by_cases h : i.1 < 4 <;> simp [hadd4, h]
        map_smul' := fun _ _ ↦ funext fun i ↦ by
          rw [hsmul5]; by_cases h : i.1 < 4 <;> simp [hsmul4, h] }
    let c : W₅ := fun i ↦ if i.1 < 4 then 0 else h4Form
    have hpre : U = (fun f : W₄ ↦ L f + c) ⁻¹' {g | Module.finrank k
        (quotientPiece (weightedHomogeneousSubmodule k p2p2Weights) (idealOfTuple g)
          (bideg 3 3)) ≤ 0} := by
      ext f
      have hsnoc : snocForm f = L f + c := funext fun i ↦ by
        dsimp only [snocForm, L, c]; rw [hadd5]; by_cases h : i.1 < 4 <;> simp [h]
      have _ : Module.Finite k (quotientPiece (weightedHomogeneousSubmodule k p2p2Weights)
          (idealOfTuple (snocForm f)) (bideg 3 3)) :=
        by rw [quotientPiece_def]; exact Module.Finite.map _ _
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, ← hsnoc, Nat.le_zero,
        Submodule.finrank_eq_zero]
    rw [hpre]
    exact (isOpen_zariski_finrank_quotientPiece_le p2p2Weights_ne_zero (bideg 3 3) 0).preimage
      ((continuous_add_const_zariski c).comp (LinearMap.continuous_zariski L))
  have hU_ne : U.Nonempty := by
    let f₀ : W₄ := fun l ↦ ⟨(hElt (k := k) l.castSucc).1, hElt_mem l.castSucc⟩
    refine ⟨f₀, ?_⟩
    have e := p2p2QuotientPieceEquivSegre (snocForm f₀) 3
    have hI : Ideal.span (Set.range fun l : Fin 5 ↦ formToSegreA (snocForm f₀ l)) = hIdeal k := by
      rw [ideal_span_range_fin5_eq_ofList, hIdeal]
      have hl (l : Fin 5) : formToSegreA (snocForm f₀ l) = hElt l := by
        fin_cases l <;> exact Subtype.ext rfl
      rw [hl 0, hl 1, hl 2, hl 3, hl 4]
    rw [hI] at e
    refine submodule_eq_bot_of_equiv e ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_)
    obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff _ _).1 hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (segreGr_three_le_hIdeal k ha)
  obtain ⟨f, hfU, hfgen⟩ := Module.nonempty_inter_of_isOpen_zariski hU_open
    (isOpen_zariski_genericHilbertLocus p2p2Weights_ne_zero) hU_ne
    (nonempty_genericHilbertLocus p2p2Weights_ne_zero)
  rw [mem_genericHilbertLocus_iff] at hfgen; rw [← hfgen, coeff_hilbertSeriesOfTuple]
  let fA : Fin 4 → segreA k := fun l ↦ formToSegreA (f l)
  let h4A : segreA k := formToSegreA h4Form
  let J : Ideal (segreA k) := Ideal.span (Set.range fun l : Fin 5 ↦ formToSegreA (snocForm f l))
  have hJ_bot : quotientPiece (segreGr k) J 3 = ⊥ :=
    submodule_eq_bot_of_equiv (p2p2QuotientPieceEquivSegre (snocForm f) 3).symm hfU
  let 𝔪 := SegreSubalgebra.maxIdeal k (Fin 3) (Fin 3)
  have _ : 𝔪.IsMaximal := SegreSubalgebra.isMaximal_maxIdeal
  have _ : 𝔪.IsPrime := SegreSubalgebra.isPrime_maxIdeal
  let A_𝔪 := Localization.AtPrime 𝔪; let ιₘ := algebraMap (segreA k) A_𝔪
  have hrad : 𝔪 ≤ J.radical := by
    let _ : GradedAlgebra (segreGr k) := SegreSubalgebra.gradedAlgebraLeft
    dsimp only [𝔪]; rw [SegreSubalgebra.maxIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩; refine ⟨3, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [← Submodule.mem_bot (R := k), ← hJ_bot]
    exact mk_mem_quotientPiece _ J (SetLike.pow_mem_graded 3 (sGen_mem_segreGr_one (k := k) i j))
  let rs : List (segreA k) := [fA 0, fA 1, fA 2, fA 3, h4A]
  have hJ_eq : J = Ideal.ofList rs := by dsimp only [J]; rw [ideal_span_range_fin5_eq_ofList]; rfl
  have hmem_𝔪 : ∀ r ∈ rs.map ιₘ, r ∈ IsLocalRing.maximalIdeal A_𝔪 := by
    rintro _ hy; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A_𝔪 𝔪]
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_maxIdeal_of_mem_segreGr_one (formToSegreA_mem_segreGr _)
  have hrad_loc : IsLocalRing.maximalIdeal A_𝔪 ≤
      (Ideal.ofList (rs.map ιₘ) ⊔ Module.annihilator A_𝔪 A_𝔪).radical := by
    have hmap_rs : Ideal.ofList (rs.map ιₘ) = J.map ιₘ := by
      rw [hJ_eq, Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext x; simp [Set.mem_image]
    rw [← Localization.AtPrime.map_eq_maximalIdeal, hmap_rs]
    exact (Ideal.map_mono hrad).trans
      ((Ideal.map_radical_le ιₘ).trans (Ideal.radical_mono le_sup_left))
  obtain ⟨hcm, hsupp⟩ := isCohenMacaulay_segreA_localized k
  have hreg_loc : RingTheory.Sequence.IsRegular A_𝔪 (rs.map ιₘ) :=
    hcm.isRegular_of_le_radical hmem_𝔪 hrad_loc (by simp [rs, hsupp])
  have hreg4_loc : RingTheory.Sequence.IsWeaklyRegular A_𝔪
      (((List.finRange 4).map fA).map ιₘ) := by
    rw [show rs.map ιₘ = ((List.finRange 4).map fA).map ιₘ ++ [ιₘ h4A] by
      simp [rs, List.finRange_succ]] at hreg_loc
    exact ((RingTheory.Sequence.isWeaklyRegular_append_iff _ _ _).1 hreg_loc.toIsWeaklyRegular).1
  have hreg4 : RingTheory.Sequence.IsWeaklyRegular (segreA k) ((List.finRange 4).map fA) :=
    isWeaklyRegular_segreA_of_localized _ (fun _ hg ↦ by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hg; exact formToSegreA_mem_segreGr _) hreg4_loc
  rw [(p2p2QuotientPieceEquivSegre f d).finrank_eq,
    coeff_segreA_quotient_of_isWeaklyRegular fA (fun l ↦ formToSegreA_mem_segreGr _) hreg4 hd]
  rfl

/-- Over any infinite field `k`, the generic bigraded Hilbert series of four `(1, 1)`-forms
on $\mathbb{P}^2 \times \mathbb{P}^2$ differs from the naive Fröberg series. -/
theorem p2p2_four_one_one_generic_ne_froberg (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k p2p2Weights (fun _ : Fin 4 ↦ bideg 1 1) p2p2Weights_ne_zero ≠
      frobergSeries k p2p2Weights (fun _ : Fin 4 ↦ bideg 1 1) := by
  intro heq
  have hgen := p2p2_four_one_one_generic_diag k (d := 6) (by omega)
  have hfro := p2p2_frobergSeries_diag_ge_six k (d := 6) (by omega)
  rw [heq, hfro] at hgen; omega

end CohenMacaulayAndGenericLocus

/-! ### 5. Open Questions 1–2 and boundary/counterexample connections -/

section OpenQuestions

private theorem weightedHomogeneous_rename_le {ι τ₁ τ₂ k : Type*} [Field k]
    {u₁ : τ₁ → (ι →₀ ℕ)} {u₂ : τ₂ → (ι →₀ ℕ)} (g : τ₁ → τ₂) (hg : ∀ x, u₂ (g x) = u₁ x)
    (α : ι →₀ ℕ) (q : MvPolynomial τ₁ k) (hq : q ∈ weightedHomogeneousSubmodule k u₁ α) :
    MvPolynomial.rename g q ∈ weightedHomogeneousSubmodule k u₂ α := by
  rw [← q.support_sum_monomial_coeff, map_sum]
  refine (weightedHomogeneousSubmodule k u₂ α).sum_mem fun m hm ↦ ?_
  rw [MvPolynomial.rename_monomial]; refine isWeightedHomogeneous_monomial u₂ _ _ ?_
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ add_nsmul _ _ _),
    ← (mem_weightedHomogeneousSubmodule k u₁ α q).1 hq (MvPolynomial.mem_support_iff.1 hm),
    Finsupp.weight_apply]
  exact Finsupp.sum_congr fun x _ ↦ by rw [hg x]

private theorem weightedHomogeneous_rename {ι σ₁ σ₂ k : Type*} [Field k]
    {w₁ : σ₁ → (ι →₀ ℕ)} {w₂ : σ₂ → (ι →₀ ℕ)} (e : σ₁ ≃ σ₂) (he : ∀ x, w₂ (e x) = w₁ x)
    (α : ι →₀ ℕ) (p : MvPolynomial σ₁ k) :
    MvPolynomial.rename e p ∈ weightedHomogeneousSubmodule k w₂ α ↔
      p ∈ weightedHomogeneousSubmodule k w₁ α := by
  refine ⟨fun h ↦ ?_, weightedHomogeneous_rename_le e he α p⟩
  have h' := weightedHomogeneous_rename_le e.symm
    (fun y ↦ (he (e.symm y)).symm.trans (congrArg w₂ (e.apply_symm_apply y))) α
    (MvPolynomial.rename e p) h
  rwa [MvPolynomial.rename_rename, show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,
    MvPolynomial.rename_id] at h'

private theorem hilbertSeriesOfTuple_rename_eq {ι σ₁ σ₂ k : Type*} [Field k]
    {w₁ : σ₁ → (ι →₀ ℕ)} {w₂ : σ₂ → (ι →₀ ℕ)} (e : σ₁ ≃ σ₂) (he : ∀ x, w₂ (e x) = w₁ x)
    {r : ℕ} {d : Fin r → (ι →₀ ℕ)} (f : WeightedFormTuple k w₁ d) (f' : WeightedFormTuple k w₂ d)
    (hf' : ∀ l, (f' l : MvPolynomial σ₂ k) = MvPolynomial.rename e (f l : MvPolynomial σ₁ k)) :
    hilbertSeriesOfTuple k w₁ d f = hilbertSeriesOfTuple k w₂ d f' := by
  let φ := MvPolynomial.renameEquiv k e
  have hI : idealOfTuple f' = Ideal.map (φ : MvPolynomial σ₁ k →+* MvPolynomial σ₂ k)
      (idealOfTuple f) := by
    rw [idealOfTuple_def, idealOfTuple_def, Ideal.map_span]
    congr 1; ext p; simp [φ, Set.mem_image, Set.mem_range, hf']
  let eQ := Ideal.quotientEquivAlg (idealOfTuple f) (idealOfTuple f') φ hI
  ext α; rw [coeff_hilbertSeriesOfTuple, coeff_hilbertSeriesOfTuple]
  have heq : (quotientPiece (weightedHomogeneousSubmodule k w₁) (idealOfTuple f) α).map
      eQ.toLinearMap = quotientPiece (weightedHomogeneousSubmodule k w₂) (idealOfTuple f') α := by
    ext q; rw [Submodule.mem_map]; constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ _).1 hx
      exact (mem_quotientPiece_iff _ _).2 ⟨φ p, (weightedHomogeneous_rename e he α p).2 hp,
        (Ideal.quotientEquivAlg_mk (idealOfTuple f') φ hI p).symm⟩
    · intro hq; obtain ⟨p', hp', rfl⟩ := (mem_quotientPiece_iff _ _).1 hq
      have hpre : φ.symm p' ∈ weightedHomogeneousSubmodule k w₁ α := by
        rw [← weightedHomogeneous_rename e he]; simpa [φ, MvPolynomial.renameEquiv] using hp'
      refine ⟨Ideal.Quotient.mk (idealOfTuple f) (φ.symm p'), mk_mem_quotientPiece _ _ hpre, ?_⟩
      dsimp only [eQ]; rw [AlgEquiv.toLinearMap_apply, Ideal.quotientEquivAlg_mk]
      exact congrArg (Ideal.Quotient.mk (idealOfTuple f')) (φ.apply_symm_apply p')
  exact congrArg (Nat.cast : ℕ → ℤ) ((Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective
    (quotientPiece (weightedHomogeneousSubmodule k w₁) (idealOfTuple f) α)).trans
    (LinearEquiv.ofEq _ _ heq)).finrank_eq

private theorem frobergSeries_rename {ι σ₁ σ₂ k : Type*} [Field k]
    {w₁ : σ₁ → (ι →₀ ℕ)} {w₂ : σ₂ → (ι →₀ ℕ)} (e : σ₁ ≃ σ₂) (he : ∀ x, w₂ (e x) = w₁ x)
    {r : ℕ} (d : Fin r → (ι →₀ ℕ)) : frobergSeries k w₁ d = frobergSeries k w₂ d := by
  rw [frobergSeries_def, frobergSeries_def]
  have hmulti : multiHilbertSeries k (weightedHomogeneousSubmodule k w₁) =
      multiHilbertSeries k (weightedHomogeneousSubmodule k w₂) := by
    ext α; rw [coeff_multiHilbertSeries, coeff_multiHilbertSeries]
    let φ := (MvPolynomial.renameEquiv k e).toLinearMap
    have hmap : (weightedHomogeneousSubmodule k w₁ α).map φ =
        weightedHomogeneousSubmodule k w₂ α := by
      ext q; rw [Submodule.mem_map]; constructor
      · rintro ⟨p, hp, rfl⟩; exact (weightedHomogeneous_rename e he α p).2 hp
      · intro hq; refine ⟨(MvPolynomial.renameEquiv k e).symm q, ?_,
          (MvPolynomial.renameEquiv k e).apply_symm_apply q⟩
        rw [← weightedHomogeneous_rename e he]; simpa [MvPolynomial.renameEquiv] using hq
    exact congrArg (Nat.cast : ℕ → ℤ) ((Submodule.equivMapOfInjective φ
      (MvPolynomial.renameEquiv k e).injective (weightedHomogeneousSubmodule k w₁ α)).trans
      (LinearEquiv.ofEq _ _ hmap)).finrank_eq
  rw [hmulti]

private theorem genericHilbertSeries_rename {ι σ₁ σ₂ k : Type*} [Field k] [Infinite k]
    [Finite σ₁] [Finite σ₂] {w₁ : σ₁ → (ι →₀ ℕ)} {w₂ : σ₂ → (ι →₀ ℕ)}
    (hw₁ : ∀ x, w₁ x ≠ 0) (hw₂ : ∀ x, w₂ x ≠ 0) (e : σ₁ ≃ σ₂) (he : ∀ x, w₂ (e x) = w₁ x)
    {r : ℕ} (d : Fin r → (ι →₀ ℕ)) :
    genericHilbertSeries k w₁ d hw₁ = genericHilbertSeries k w₂ d hw₂ := by
  have he' (y) : w₁ (e.symm y) = w₂ y :=
    (he (e.symm y)).symm.trans (congrArg w₂ (e.apply_symm_apply y))
  obtain ⟨f₁, hf₁⟩ := nonempty_genericHilbertLocus (k := k) (d := d) hw₁
  obtain ⟨f₂, hf₂⟩ := nonempty_genericHilbertLocus (k := k) (d := d) hw₂
  rw [mem_genericHilbertLocus_iff] at hf₁ hf₂
  let f₁' : WeightedFormTuple k w₂ d := fun l ↦ ⟨MvPolynomial.rename e (f₁ l),
    (weightedHomogeneous_rename e he (d l) (f₁ l : MvPolynomial σ₁ k)).2 (f₁ l).2⟩
  let f₂' : WeightedFormTuple k w₁ d := fun l ↦ ⟨MvPolynomial.rename e.symm (f₂ l),
    (weightedHomogeneous_rename e.symm he' (d l) (f₂ l : MvPolynomial σ₂ k)).2 (f₂ l).2⟩
  exact TermwiseLE.antisymm
    (hf₂ ▸ (hilbertSeriesOfTuple_rename_eq e.symm he' f₂ f₂' fun _ ↦ rfl).symm ▸
      genericHilbertSeries_termwiseLE hw₁ f₂')
    (hf₁ ▸ (hilbertSeriesOfTuple_rename_eq e he f₁ f₁' fun _ ↦ rfl).symm ▸
      genericHilbertSeries_termwiseLE hw₂ f₁')

/-- **Open Question 1**: explicit determination of the generic multigraded Hilbert series on
$(\mathbb{P}^1)^m$ for `m > 2`. -/
theorem question_one_def.{u} :
    P1PowGenericSeriesCharacterization.{u} =
      (∀ (k : Type u) [Field k] [Infinite k] (m : ℕ), 2 < m →
        ∀ (r : ℕ) (d : Fin r → (Fin m →₀ ℕ)),
          {H : MvPowerSeries (Fin m) ℤ //
            H = genericHilbertSeries k (p1PowWeights m) d (p1PowWeights_ne_zero m)}) := by
  exact rfl

/-- **Open Question 2**: explicit determination of the generic multigraded Hilbert series on
$\mathbb{P}^{n_0} \times \cdots \times \mathbb{P}^{n_{m-1}}$. -/
theorem question_two_def.{u} :
    ProdProjGenericSeriesCharacterization.{u} =
      (∀ (k : Type u) [Field k] [Infinite k] (m : ℕ) (n : Fin m → ℕ)
        (r : ℕ) (d : Fin r → (Fin m →₀ ℕ)),
          {H : MvPowerSeries (Fin m) ℤ //
            H = genericHilbertSeries k (prodProjWeights n) d (prodProjWeights_ne_zero n)}) := by
  exact rfl

/-- For `m = 2`, the naive Fröberg formula on $(\mathbb{P}^1)^m$ coincides with Conjecture 6
on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
theorem p1PowFrobergFormula_two_iff.{u} :
    P1PowFrobergFormula.{u} 2 ↔ P1P1FrobergConjecture.{u} := by
  let e : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 × Fin 2) :=
    { toFun := Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j))
      invFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun v ↦ by rcases v with j | j <;> simp
      right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> simp }
  have he (v) : p1PowWeights 2 (e v) = p1p1Weights v := by
    rcases v with j | j <;> simp [e, p1p1Weights_def]
  rw [p1p1FrobergConjecture_def]
  change (∀ (k : Type u) [Field k] [Infinite k] (r : ℕ) (d : Fin r → (Fin 2 →₀ ℕ)),
      genericHilbertSeries k (p1PowWeights 2) d (p1PowWeights_ne_zero 2) =
        frobergSeries k (p1PowWeights 2) d) ↔ _
  refine ⟨fun h k _ _ r d ↦ ?_, fun h k _ _ r d ↦ ?_⟩
  · change genericHilbertSeries k p1p1Weights d p1p1Weights_ne_zero =
      frobergSeries k p1p1Weights d
    rw [genericHilbertSeries_rename p1p1Weights_ne_zero (p1PowWeights_ne_zero 2) e he d,
      frobergSeries_rename e he d]; exact h k r d
  · rw [← genericHilbertSeries_rename p1p1Weights_ne_zero (p1PowWeights_ne_zero 2) e he d,
      ← frobergSeries_rename e he d]; exact h k r d

private def p2p2ProdProjEquiv : (Fin 3 ⊕ Fin 3) ≃ (Σ i : Fin 2, Fin (![2, 2] i + 1)) where
  toFun := Sum.elim (fun i ↦ ⟨0, i⟩) (fun j ↦ ⟨1, j⟩)
  invFun := fun ⟨i, j⟩ ↦ match i with | 0 => Sum.inl j | 1 => Sum.inr j
  left_inv v := by rcases v with i | j <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl

private theorem prodProj_p2p2_weight (v : Fin 3 ⊕ Fin 3) :
    prodProjWeights ![2, 2] (p2p2ProdProjEquiv v) = p2p2Weights v := by
  rcases v with i | j <;> simp [p2p2ProdProjEquiv, prodProjWeights_def, p2p2Weights_def]

/-- Specialization of `p2p2_four_one_one_generic_diag` to `prodProjWeights ![2, 2]` for
$\mathbb{P}^2 \times \mathbb{P}^2$ in Open Question 2. -/
theorem prodProj_p2p2_four_one_one_generic_diag (k : Type*) [Field k] [Infinite k]
    {d : ℕ} (hd : 2 ≤ d) :
    MvPowerSeries.coeff (bideg d d)
        (genericHilbertSeries k (prodProjWeights ![2, 2]) (fun _ : Fin 4 ↦ bideg 1 1)
          (prodProjWeights_ne_zero ![2, 2])) = 6 := by
  rw [← genericHilbertSeries_rename p2p2Weights_ne_zero (prodProjWeights_ne_zero ![2, 2])
    p2p2ProdProjEquiv prodProj_p2p2_weight]
  exact p2p2_four_one_one_generic_diag k hd

/-- Specialization of `p2p2_four_one_one_generic_ne_froberg` to `prodProjWeights ![2, 2]`
for $\mathbb{P}^2 \times \mathbb{P}^2$ in Open Question 2. -/
theorem prodProj_p2p2_four_one_one_generic_ne_froberg (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k (prodProjWeights ![2, 2]) (fun _ : Fin 4 ↦ bideg 1 1)
        (prodProjWeights_ne_zero ![2, 2]) ≠
      frobergSeries k (prodProjWeights ![2, 2]) (fun _ : Fin 4 ↦ bideg 1 1) := by
  rw [← genericHilbertSeries_rename p2p2Weights_ne_zero (prodProjWeights_ne_zero ![2, 2])
      p2p2ProdProjEquiv prodProj_p2p2_weight,
    ← frobergSeries_rename p2p2ProdProjEquiv prodProj_p2p2_weight]
  exact p2p2_four_one_one_generic_ne_froberg k

end OpenQuestions

end Papers.arxiv_2102_11516
