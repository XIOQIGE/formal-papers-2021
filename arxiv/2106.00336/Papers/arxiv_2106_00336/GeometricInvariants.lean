module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.KrullDimension
public import Papers.arxiv_2106_00336.DegenerationsHigh

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Geometric Invariants, Orbit-Closure Separations, and Krull Dimension 15

Formalization of the geometric invariants needed for Section 2.3 / Theorem B of
`arXiv:2106.00336`:

1. Explicit pairwise non-isomorphism witnesses inside the three candidate component families:
   `¬ Isomorphic (L4_12 1) (L4_12 2)`, `¬ Isomorphic (L4_21 0) (L4_21 1)`, and
   `¬ Isomorphic (L4_23 2 0) (L4_23 3 0)`.
2. Zariski irreducibility of `Cl(L^4_{12})`, `Cl(L^4_{21})`, `Cl(L^4_{23})`, all six
   non-degenerations `¬ FamilyDegeneratesTo` (via derivation-dimension bounds and Borel stability
   on `tailFlagVariety ℂ 4 0 0 2` and `tailFlagVariety ℂ 4 0 1 3`), and all six pairwise
   non-inclusions `¬ (Cl(F_i) ⊆ Cl(F_j))`.
3. Exact Krull dimension `15` (`15 ≤ dim ≤ 15`) via derivation-dimension lower bounds and a
   15-parameter rational-parametrization upper bound using `conjRatNum`, `conjRatDen`,
   automorphism elimination `conjAction_eq_self_of_mulVec_basis`, and `clearDenomFamilyPoly`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix

public section

/-! ### 1. Coordinate Multiplication Helpers and Non-Isomorphism Witnesses -/

section NonIsomorphism

private lemma L4_12_toBilinMap_apply (lam : ℂ) (x y : Fin 4 → ℂ) :
    (L4_12 lam).toBilinMap x y =
      ![0, 0, lam * x 0 * y 0 + x 1 * y 0 + x 1 * y 1,
        x 0 * y 1 + x 1 * y 2 + lam * x 2 * y 0] := by
  ext m
  fin_cases m <;>
    simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_12_apply] <;> ring

private lemma L4_12_mul_val (lam : ℂ) (x y : (L4_12 lam).Alg) :
    (x * y).val =
      ![0, 0, lam * x.val 0 * y.val 0 + x.val 1 * y.val 0 + x.val 1 * y.val 1,
        x.val 0 * y.val 1 + x.val 1 * y.val 2 + lam * x.val 2 * y.val 0] := by
  rw [LinearMap.BilinAlg.mul_val]
  exact L4_12_toBilinMap_apply lam x.val y.val

private lemma L4_21_toBilinMap_apply (alpha : ℂ) (x y : Fin 4 → ℂ) :
    (L4_21 alpha).toBilinMap x y =
      ![0, x 0 * y 0, x 1 * y 0,
        x 0 * y 1 + alpha * x 0 * y 2 + x 1 * y 2 - alpha * x 2 * y 0] := by
  ext m
  fin_cases m <;>
    simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_21_apply]; ring

private lemma L4_21_mul_val (alpha : ℂ) (x y : (L4_21 alpha).Alg) :
    (x * y).val =
      ![0, x.val 0 * y.val 0, x.val 1 * y.val 0,
        x.val 0 * y.val 1 + alpha * x.val 0 * y.val 2 + x.val 1 * y.val 2 -
          alpha * x.val 2 * y.val 0] := by
  rw [LinearMap.BilinAlg.mul_val]
  exact L4_21_toBilinMap_apply alpha x.val y.val

private lemma L4_23_toBilinMap_apply (lam alpha : ℂ) (x y : Fin 4 → ℂ) :
    (L4_23 lam alpha).toBilinMap x y =
      ![0, x 0 * y 0, x 0 * y 1 + lam * x 1 * y 0,
        ((2 - lam) * alpha + 1) * x 0 * y 2 + (lam * alpha + 1) * x 1 * y 1 +
          (lam * alpha - 1) * x 2 * y 0] := by
  ext m
  fin_cases m <;>
    simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_23_apply] <;> ring

private lemma L4_23_mul_val (lam alpha : ℂ) (x y : (L4_23 lam alpha).Alg) :
    (x * y).val =
      ![0, x.val 0 * y.val 0, x.val 0 * y.val 1 + lam * x.val 1 * y.val 0,
        ((2 - lam) * alpha + 1) * x.val 0 * y.val 2 + (lam * alpha + 1) * x.val 1 * y.val 1 +
          (lam * alpha - 1) * x.val 2 * y.val 0] := by
  rw [LinearMap.BilinAlg.mul_val]
  exact L4_23_toBilinMap_apply lam alpha x.val y.val

private lemma L4_12_basisElem_mul (lam : ℂ) :
    (L4_12 lam).basisElem 0 * (L4_12 lam).basisElem 0 = lam • (L4_12 lam).basisElem 2 ∧
    (L4_12 lam).basisElem 0 * (L4_12 lam).basisElem 2 = 0 ∧
    (L4_12 lam).basisElem 1 * (L4_12 lam).basisElem 0 = (L4_12 lam).basisElem 2 ∧
    (L4_12 lam).basisElem 1 * (L4_12 lam).basisElem 1 = (L4_12 lam).basisElem 2 ∧
    (L4_12 lam).basisElem 1 * (L4_12 lam).basisElem 2 = (L4_12 lam).basisElem 3 ∧
    (L4_12 lam).basisElem 2 * (L4_12 lam).basisElem 0 = lam • (L4_12 lam).basisElem 3 ∧
    (L4_12 lam).basisElem 2 * (L4_12 lam).basisElem 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext m; rw [L4_12_mul_val]; fin_cases m <;> simp)

/-- Non-isomorphism witness inside `L^4_{12}`: `L^4_{12}(1)` and `L^4_{12}(2)` are not
isomorphic. -/
theorem not_isomorphic_L4_12_one_two : ¬ Isomorphic (L4_12 1) (L4_12 2) := by
  intro hiso
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  set eu := e ((L4_12 1).basisElem 0)
  set ev := e ((L4_12 1).basisElem 1)
  set ew := e ((L4_12 1).basisElem 2)
  set ez := e ((L4_12 1).basisElem 3)
  obtain ⟨h00, h02, h10, h11, h12, h20, h21⟩ := L4_12_basisElem_mul 1
  have he00 : eu * eu = ew := by
    simpa [eu, ew] using (map_mul e _ _).symm.trans (congrArg e h00)
  have he02 : eu * ew = 0 := by
    simpa [eu, ew] using (map_mul e _ _).symm.trans (congrArg e h02)
  have he10 : ev * eu = ew := by
    simpa [ev, eu, ew] using (map_mul e _ _).symm.trans (congrArg e h10)
  have he11 : ev * ev = ew := by
    simpa [ev, ew] using (map_mul e _ _).symm.trans (congrArg e h11)
  have he12 : ev * ew = ez := by
    simpa [ev, ew, ez] using (map_mul e _ _).symm.trans (congrArg e h12)
  have he20 : ew * eu = ez := by
    simpa [ew, eu, ez] using (map_mul e _ _).symm.trans (congrArg e h20)
  have he21 : ew * ev = 0 := by
    simpa [ew, ev] using (map_mul e _ _).symm.trans (congrArg e h21)
  have hw0 : ew.val 0 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 0) he10.symm
    rw [L4_12_mul_val] at h; simpa using h
  have hw1 : ew.val 1 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 1) he10.symm
    rw [L4_12_mul_val] at h; simpa using h
  have hz0 : ez.val 0 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 0) he12.symm
    rw [L4_12_mul_val] at h; simpa using h
  have hz1 : ez.val 1 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 1) he12.symm
    rw [L4_12_mul_val] at h; simpa using h
  have hz2 : ez.val 2 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 2) he12.symm
    rw [L4_12_mul_val] at h; simpa [hw0, hw1] using h
  have hz3 : ez.val 3 ≠ 0 := by
    intro h3
    have hz_zero : ez = 0 := by
      ext m; fin_cases m <;> simp [hz0, hz1, hz2, h3]
    have hb3 : (L4_12 1).basisElem 3 = 0 := e.injective (hz_zero.trans (map_zero e).symm)
    have h10' := congrArg (fun x : (L4_12 1).Alg ↦ x.val 3) hb3
    simp at h10'
  have h2wu : 2 * ew.val 2 * eu.val 0 = ez.val 3 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 3) he20
    rw [L4_12_mul_val] at h; simpa [hw0, hw1] using h
  have hw2 : ew.val 2 ≠ 0 := fun h ↦ hz3 (by rw [← h2wu, h, mul_zero, zero_mul])
  have hu1 : eu.val 1 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 3) he02
    rw [L4_12_mul_val] at h
    have h' : eu.val 1 * ew.val 2 = 0 := by simpa [hw0, hw1] using h
    exact (mul_eq_zero.mp h').resolve_right hw2
  have hv0 : ev.val 0 = 0 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 3) he21
    rw [L4_12_mul_val] at h
    have h' : 2 * ew.val 2 * ev.val 0 = 0 := by simpa [hw0, hw1] using h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero two_ne_zero hw2)
  have huu : 2 * eu.val 0 ^ 2 = ew.val 2 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 2) he00
    rw [L4_12_mul_val] at h; simpa [hu1, sq, mul_assoc] using h
  have hvv : ev.val 1 ^ 2 = ew.val 2 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 2) he11
    rw [L4_12_mul_val] at h; simpa [hv0, sq] using h
  have hvu : ev.val 1 * eu.val 0 = ew.val 2 := by
    have h := congrArg (fun x : (L4_12 2).Alg ↦ x.val 2) he10
    rw [L4_12_mul_val] at h; simpa [hv0, hu1] using h
  have hsq : ew.val 2 ^ 2 = 0 := by
    have h1 : 2 * ew.val 2 ^ 2 = ew.val 2 ^ 2 := by
      calc 2 * ew.val 2 ^ 2 = 2 * (ev.val 1 * eu.val 0) ^ 2 := by rw [hvu]
        _ = ev.val 1 ^ 2 * (2 * eu.val 0 ^ 2) := by ring
        _ = ew.val 2 * ew.val 2 := by rw [hvv, huu]
        _ = ew.val 2 ^ 2 := (sq _).symm
    linear_combination h1
  exact hw2 (sq_eq_zero_iff.mp hsq)

private lemma L4_21_quartic_val (alpha : ℂ) (x : (L4_21 alpha).Alg) :
    (x * ((x * x) * x) - ((x * x) * x) * x - (x * x) * (x * x)).val =
      ![0, 0, 0, 2 * alpha * (x.val 0) ^ 4] := by
  ext m
  simp only [LinearMap.BilinAlg.sub_val, Pi.sub_apply, L4_21_mul_val]
  fin_cases m <;> simp; ring

/-- Non-isomorphism witness inside `L^4_{21}`: `L^4_{21}(0)` and `L^4_{21}(1)` are not
isomorphic. -/
theorem not_isomorphic_L4_21_zero_one : ¬ Isomorphic (L4_21 0) (L4_21 1) := by
  intro hiso
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  have h0 : ∀ x : (L4_21 0).Alg,
      x * ((x * x) * x) - ((x * x) * x) * x - (x * x) * (x * x) = 0 := fun x ↦ by
    apply LinearMap.BilinAlg.ext
    rw [L4_21_quartic_val]
    ext m; fin_cases m <;> simp
  let y : (L4_21 1).Alg := (L4_21 1).basisElem 0
  have hy := congrArg e (h0 (e.symm y))
  simp only [map_sub, map_mul, map_zero, NonUnitalAlgEquiv.apply_symm_apply] at hy
  have h3 := congrArg (fun z : (L4_21 1).Alg ↦ z.val 3) hy
  rw [L4_21_quartic_val 1 y] at h3
  simp [y] at h3

private lemma L4_23_quartic_val (lam : ℂ) (x y : (L4_23 lam 0).Alg) :
    (((x * x) * x - (2 : ℂ) • (x * (x * x))) * y).val =
      ![0, 0, 0, -(lam - 2) * (x.val 0) ^ 3 * y.val 0] := by
  ext m
  simp only [L4_23_mul_val, LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.smul_val,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases m <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring

/-- Non-isomorphism witness inside `L^4_{23}`: `L^4_{23}(2, 0)` and `L^4_{23}(3, 0)` are not
isomorphic. -/
theorem not_isomorphic_L4_23_two_three : ¬ Isomorphic (L4_23 2 0) (L4_23 3 0) := by
  intro hiso
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  have h0 : ∀ x y : (L4_23 2 0).Alg, ((x * x) * x - (2 : ℂ) • (x * (x * x))) * y = 0 := fun x y ↦ by
    apply LinearMap.BilinAlg.ext
    rw [L4_23_quartic_val]
    ext m; fin_cases m <;> simp
  let b0 : (L4_23 3 0).Alg := (L4_23 3 0).basisElem 0
  have hy := congrArg e (h0 (e.symm b0) (e.symm b0))
  simp only [map_sub, map_mul, map_smul, map_zero, NonUnitalAlgEquiv.apply_symm_apply] at hy
  have h3 := congrArg (fun z : (L4_23 3 0).Alg ↦ z.val 3) hy
  rw [L4_23_quartic_val 3 b0 b0] at h3
  simp [b0] at h3
  norm_num at h3

end NonIsomorphism

/-! ### 2. Component Irreducibility and Pairwise Non-Inclusions -/

section Separations

/-- Zariski irreducibility of `Cl(L^4_{12})`. -/
theorem isIrreducible_zariskiClosure_L4_12 :
    @IsIrreducible _ (zariskiTopology ℂ 4)
      (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)) := by
  have hU : orbitUnion (polyFamily L4_12_poly) Set.univ = orbitUnion L4_12 Set.univ := by
    ext c
    simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_12_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨lam, hc⟩ ↦ ⟨fun _ ↦ lam, hc⟩⟩
  rw [← hU]
  exact isIrreducible_zariskiClosure_orbitUnion_polyFamily_univ L4_12_poly

/-- Zariski irreducibility of `Cl(L^4_{21})`. -/
theorem isIrreducible_zariskiClosure_L4_21 :
    @IsIrreducible _ (zariskiTopology ℂ 4)
      (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)) := by
  have hU : orbitUnion (polyFamily L4_21_poly) Set.univ = orbitUnion L4_21 Set.univ := by
    ext c
    simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_21_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨alpha, hc⟩ ↦ ⟨fun _ ↦ alpha, hc⟩⟩
  rw [← hU]
  exact isIrreducible_zariskiClosure_orbitUnion_polyFamily_univ L4_21_poly

/-- Zariski irreducibility of `Cl(L^4_{23})`. -/
theorem isIrreducible_zariskiClosure_L4_23 :
    @IsIrreducible _ (zariskiTopology ℂ 4)
      (MvPolynomial.zariskiClosure ℂ
        (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)) := by
  have hU : orbitUnion (polyFamily L4_23_poly) Set.univ =
      orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ := by
    ext c
    simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_23_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨(x 0, x 1), hc⟩, fun ⟨p, hc⟩ ↦ ⟨![p.1, p.2], by simpa using hc⟩⟩
  rw [← hU]
  exact isIrreducible_zariskiClosure_orbitUnion_polyFamily_univ L4_23_poly

/-- Non-degeneration `L^4_{23} ↛ L^4_{12}(1)` via derivation dimension. -/
theorem not_familyDegeneratesTo_L4_23_L4_12_one :
    ¬ FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (L4_12 1) := by
  refine not_familyDegeneratesTo_of_finrank_derivationLieAlgebra_lt fun p _ ↦ ?_
  rw [finrank_derivationLieAlgebra_L4_12 one_ne_zero]
  exact lt_of_lt_of_le (by decide) (three_le_finrank_derivationLieAlgebra_L4_23 p.1 p.2)

/-- Non-degeneration `L^4_{23} ↛ L^4_{21}(0)` via derivation dimension. -/
theorem not_familyDegeneratesTo_L4_23_L4_21_zero :
    ¬ FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (L4_21 0) := by
  refine not_familyDegeneratesTo_of_finrank_derivationLieAlgebra_lt fun p _ ↦ ?_
  rw [finrank_derivationLieAlgebra_L4_21 0]
  exact lt_of_lt_of_le (by decide) (three_le_finrank_derivationLieAlgebra_L4_23 p.1 p.2)

private lemma L4_12_mem_tailFlagVariety_002 (lam : ℂ) :
    L4_12 lam ∈ tailFlagVariety ℂ 4 0 0 2 := by
  rw [mem_tailFlagVariety_iff]
  intro i j k _ _ hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma not_exists_isomorphic_tailFlag_002 {c : AlgStruct ℂ 4}
    (h1 : ∃ x y : c.Alg, x * y = c.basisElem 1)
    (h2 : ∃ x y : c.Alg, x * y = c.basisElem 2)
    (h3 : ∃ x y : c.Alg, x * y = c.basisElem 3) :
    ¬ ∃ d ∈ tailFlagVariety ℂ 4 0 0 2, Isomorphic c d := by
  rintro ⟨d, hd, hiso⟩
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  have hmul_lt (x y : c.Alg) (k : Fin 4) (hk : k.val < 2) : (e (x * y)).val k = 0 := by
    rw [map_mul, LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mem_tailFlagVariety_iff.mp hd i j k (Nat.zero_le _) (Nat.zero_le _) hk, mul_zero]
  have hcoord01 (z : c.Alg) (hz : ∃ x y : c.Alg, x * y = z) (k : Fin 4) (hk : k.val < 2) :
      (e z).val k = 0 := by
    rcases hz with ⟨x, y, rfl⟩
    exact hmul_lt x y k hk
  let lift (a : Fin 3 → ℂ) : c.Alg :=
    a 0 • c.basisElem 1 + a 1 • c.basisElem 2 + a 2 • c.basisElem 3
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun a ↦ ![(e (lift a)).val 2, (e (lift a)).val 3]
      map_add' := fun a b ↦ by
        have hadd : lift (a + b) = lift a + lift b := by
          ext m; fin_cases m <;> simp [lift, add_smul]
        rw [hadd, map_add]
        ext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by
        have hsmul : lift (r • a) = r • lift a := by
          ext m; fin_cases m <;> simp [lift, mul_smul]
        rw [hsmul, map_smul]
        ext i; fin_cases i <;> simp }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h2' : (e (lift a)).val 2 = 0 := by simpa [f] using congrFun ha 0
    have h3' : (e (lift a)).val 3 = 0 := by simpa [f] using congrFun ha 1
    have h0' : (e (lift a)).val 0 = 0 := by
      simp only [lift, map_add, map_smul, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord01 _ h1 0 (by decide),
        hcoord01 _ h2 0 (by decide), hcoord01 _ h3 0 (by decide), mul_zero, add_zero]
    have h1' : (e (lift a)).val 1 = 0 := by
      simp only [lift, map_add, map_smul, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord01 _ h1 1 (by decide),
        hcoord01 _ h2 1 (by decide), hcoord01 _ h3 1 (by decide), mul_zero, add_zero]
    have he0 : e (lift a) = 0 := by
      ext m; fin_cases m <;> simp [h0', h1', h2', h3']
    have hlift0 : lift a = 0 := e.injective (he0.trans (map_zero e).symm)
    ext i
    fin_cases i
    · simpa [lift] using congrArg (fun x : c.Alg ↦ x.val 1) hlift0
    · simpa [lift] using congrArg (fun x : c.Alg ↦ x.val 2) hlift0
    · simpa [lift] using congrArg (fun x : c.Alg ↦ x.val 3) hlift0
  have hdim := f.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hdim
  omega

/-- Non-degeneration `L^4_{12} ↛ L^4_{21}(0)` via Borel stability on `tailFlagVariety ℂ 4 0 0 2`.
-/
theorem not_familyDegeneratesTo_L4_12_L4_21_zero :
    ¬ FamilyDegeneratesTo L4_12 Set.univ (L4_21 0) := by
  intro hdeg
  have hmem := borelStability_degeneration isBorelSubgroup_lowerTriangularGroup
    (isZariskiClosed_tailFlagVariety ℂ 4 0 0 2)
    (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) hdeg
    fun lam _ ↦ ⟨L4_12 lam, L4_12_mem_tailFlagVariety_002 lam, Isomorphic.refl _⟩
  refine not_exists_isomorphic_tailFlag_002 ?_ ?_ ?_ hmem
  · exact ⟨(L4_21 0).basisElem 0, (L4_21 0).basisElem 0,
      by ext m; rw [L4_21_mul_val]; fin_cases m <;> simp⟩
  · exact ⟨(L4_21 0).basisElem 1, (L4_21 0).basisElem 0,
      by ext m; rw [L4_21_mul_val]; fin_cases m <;> simp⟩
  · exact ⟨(L4_21 0).basisElem 0, (L4_21 0).basisElem 1,
      by ext m; rw [L4_21_mul_val]; fin_cases m <;> simp⟩

/-- Non-degeneration `L^4_{12} ↛ L^4_{23}(2, 0)` via Borel stability on
`tailFlagVariety ℂ 4 0 0 2`. -/
theorem not_familyDegeneratesTo_L4_12_L4_23_two_zero :
    ¬ FamilyDegeneratesTo L4_12 Set.univ (L4_23 2 0) := by
  intro hdeg
  have hmem := borelStability_degeneration isBorelSubgroup_lowerTriangularGroup
    (isZariskiClosed_tailFlagVariety ℂ 4 0 0 2)
    (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) hdeg
    fun lam _ ↦ ⟨L4_12 lam, L4_12_mem_tailFlagVariety_002 lam, Isomorphic.refl _⟩
  refine not_exists_isomorphic_tailFlag_002 ?_ ?_ ?_ hmem
  · exact ⟨(L4_23 2 0).basisElem 0, (L4_23 2 0).basisElem 0,
      by ext m; rw [L4_23_mul_val]; fin_cases m <;> simp⟩
  · exact ⟨(L4_23 2 0).basisElem 0, (L4_23 2 0).basisElem 1,
      by ext m; rw [L4_23_mul_val]; fin_cases m <;> simp⟩
  · exact ⟨(L4_23 2 0).basisElem 1, (L4_23 2 0).basisElem 1,
      by ext m; rw [L4_23_mul_val]; fin_cases m <;> simp⟩

private lemma L4_21_mem_tailFlagVariety_013 (alpha : ℂ) :
    L4_21 alpha ∈ tailFlagVariety ℂ 4 0 1 3 := by
  rw [mem_tailFlagVariety_iff]
  intro i j k _ hj hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma exists_smul_of_mem_tailFlagVariety_013 {c d : AlgStruct ℂ 4}
    (hd : d ∈ tailFlagVariety ℂ 4 0 1 3) (hiso : Isomorphic c d) :
    ∃ (w : c.Alg) (v : (Fin 3 → ℂ) →ₗ[ℂ] c.Alg),
      Function.Injective v ∧ ∀ (y : c.Alg) (a : Fin 3 → ℂ), ∃ r : ℂ, y * v a = r • w := by
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso.symm
  let u : (Fin 3 → ℂ) →ₗ[ℂ] d.Alg :=
    { toFun := fun a ↦ a 0 • d.basisElem 1 + a 1 • d.basisElem 2 + a 2 • d.basisElem 3
      map_add' := fun a b ↦ by ext m; fin_cases m <;> simp [add_smul]
      map_smul' := fun r a ↦ by ext m; fin_cases m <;> simp [mul_smul] }
  have hu0 (a : Fin 3 → ℂ) : (u a).val 0 = 0 := by simp [u]
  have hu_inj : Function.Injective u := fun a b hab ↦ by
    ext i
    fin_cases i
    · simpa [u] using congrArg (fun x : d.Alg ↦ x.val 1) hab
    · simpa [u] using congrArg (fun x : d.Alg ↦ x.val 2) hab
    · simpa [u] using congrArg (fun x : d.Alg ↦ x.val 3) hab
  let v : (Fin 3 → ℂ) →ₗ[ℂ] c.Alg := (NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp u
  refine ⟨e (d.basisElem 3), v,
    (NonAssocAlgebra.toLinearEquiv e).injective.comp hu_inj, fun y a ↦ ?_⟩
  let z := e.symm y
  have hmul : z * u a = (z * u a).val 3 • d.basisElem 3 := by
    ext k
    fin_cases k
    · change (z * u a).val 0 = _
      rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
      have hz0 : ∑ i, ∑ j, z.val i * (u a).val j * d (i, j, 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        fin_cases j
        · simp [hu0 a]
        all_goals rw [mem_tailFlagVariety_iff.mp hd i _ 0 (Nat.zero_le _) (by decide) (by decide),
          mul_zero]
      simp [hz0]
    · change (z * u a).val 1 = _
      rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
      have hz1 : ∑ i, ∑ j, z.val i * (u a).val j * d (i, j, 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        fin_cases j
        · simp [hu0 a]
        all_goals rw [mem_tailFlagVariety_iff.mp hd i _ 1 (Nat.zero_le _) (by decide) (by decide),
          mul_zero]
      simp [hz1]
    · change (z * u a).val 2 = _
      rw [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
      have hz2 : ∑ i, ∑ j, z.val i * (u a).val j * d (i, j, 2) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        fin_cases j
        · simp [hu0 a]
        all_goals rw [mem_tailFlagVariety_iff.mp hd i _ 2 (Nat.zero_le _) (by decide) (by decide),
          mul_zero]
      simp [hz2]
    · simp
  refine ⟨(z * u a).val 3, ?_⟩
  calc y * v a = e z * e (u a) := by
        rw [e.apply_symm_apply y]; rfl
    _ = e (z * u a) := (map_mul e z (u a)).symm
    _ = e ((z * u a).val 3 • d.basisElem 3) := congrArg e hmul
    _ = (z * u a).val 3 • e (d.basisElem 3) := map_smul e _ _

/-- Non-degeneration `L^4_{21} ↛ L^4_{12}(1)` via Borel stability on `tailFlagVariety ℂ 4 0 1 3`.
-/
theorem not_familyDegeneratesTo_L4_21_L4_12_one :
    ¬ FamilyDegeneratesTo L4_21 Set.univ (L4_12 1) := by
  intro hdeg
  obtain ⟨d, hd, hiso⟩ := borelStability_degeneration isBorelSubgroup_lowerTriangularGroup
    (isZariskiClosed_tailFlagVariety ℂ 4 0 1 3)
    (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) hdeg
    fun alpha _ ↦ ⟨L4_21 alpha, L4_21_mem_tailFlagVariety_013 alpha, Isomorphic.refl _⟩
  obtain ⟨w, v, hv_inj, hspan⟩ := exists_smul_of_mem_tailFlagVariety_013 hd hiso
  have he0_mul (z : (L4_12 1).Alg) :
      ((L4_12 1).basisElem 0 * z).val = ![0, 0, z.val 0, z.val 1] := by
    ext m; rw [L4_12_mul_val]; fin_cases m <;> simp
  have he1_mul (z : (L4_12 1).Alg) :
      ((L4_12 1).basisElem 1 * z).val = ![0, 0, z.val 0 + z.val 1, z.val 2] := by
    ext m; rw [L4_12_mul_val]; fin_cases m <;> simp
  by_cases hw2 : w.val 2 = 0
  · let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun a ↦ ![(v a).val 2, (v a).val 3]
        map_add' := fun a b ↦ by rw [map_add]; ext i; fin_cases i <;> rfl
        map_smul' := fun r a ↦ by rw [map_smul]; ext i; fin_cases i <;> simp }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have h2' : (v a).val 2 = 0 := by simpa [f] using congrFun ha 0
      have h3' : (v a).val 3 = 0 := by simpa [f] using congrFun ha 1
      obtain ⟨r0, hr0⟩ := hspan ((L4_12 1).basisElem 0) a
      obtain ⟨r1, hr1⟩ := hspan ((L4_12 1).basisElem 1) a
      have h0' : (v a).val 0 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 2) hr0
        rw [he0_mul] at h; simpa [hw2] using h
      have h1' : (v a).val 1 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 2) hr1
        rw [he1_mul] at h
        have hsum : (v a).val 0 + (v a).val 1 = 0 := by simpa [hw2] using h
        linear_combination hsum - h0'
      exact hv_inj (by ext m; fin_cases m <;> simp [h0', h1', h2', h3'])
    have hdim := f.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hdim
    omega
  · let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun a ↦ ![(v a).val 0, (v a).val 3]
        map_add' := fun a b ↦ by rw [map_add]; ext i; fin_cases i <;> rfl
        map_smul' := fun r a ↦ by rw [map_smul]; ext i; fin_cases i <;> simp }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have h0' : (v a).val 0 = 0 := by simpa [f] using congrFun ha 0
      have h3' : (v a).val 3 = 0 := by simpa [f] using congrFun ha 1
      obtain ⟨r0, hr0⟩ := hspan ((L4_12 1).basisElem 0) a
      obtain ⟨r1, hr1⟩ := hspan ((L4_12 1).basisElem 1) a
      have hr0_0 : r0 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 2) hr0
        rw [he0_mul] at h
        have hmul : r0 * w.val 2 = 0 := by simpa [h0'] using h.symm
        exact (mul_eq_zero.mp hmul).resolve_right hw2
      have h1' : (v a).val 1 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 3) hr0
        rw [he0_mul] at h; simpa [hr0_0] using h
      have hr1_0 : r1 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 2) hr1
        rw [he1_mul] at h
        have hmul : r1 * w.val 2 = 0 := by simpa [h0', h1'] using h.symm
        exact (mul_eq_zero.mp hmul).resolve_right hw2
      have h2' : (v a).val 2 = 0 := by
        have h := congrArg (fun x : (L4_12 1).Alg ↦ x.val 3) hr1
        rw [he1_mul] at h; simpa [hr1_0] using h
      exact hv_inj (by ext m; fin_cases m <;> simp [h0', h1', h2', h3'])
    have hdim := f.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hdim
    omega

/-- Non-degeneration `L^4_{21} ↛ L^4_{23}(2, 0)` via Borel stability on
`tailFlagVariety ℂ 4 0 1 3`. -/
theorem not_familyDegeneratesTo_L4_21_L4_23_two_zero :
    ¬ FamilyDegeneratesTo L4_21 Set.univ (L4_23 2 0) := by
  intro hdeg
  obtain ⟨d, hd, hiso⟩ := borelStability_degeneration isBorelSubgroup_lowerTriangularGroup
    (isZariskiClosed_tailFlagVariety ℂ 4 0 1 3)
    (fun _ hb _ hc ↦ conjAction_mem_tailFlagVariety_of_mem_lowerTriangularGroup hb hc) hdeg
    fun alpha _ ↦ ⟨L4_21 alpha, L4_21_mem_tailFlagVariety_013 alpha, Isomorphic.refl _⟩
  obtain ⟨w, v, hv_inj, hspan⟩ := exists_smul_of_mem_tailFlagVariety_013 hd hiso
  have he0_mul (z : (L4_23 2 0).Alg) :
      ((L4_23 2 0).basisElem 0 * z).val = ![0, z.val 0, z.val 1, z.val 2] := by
    ext m; rw [L4_23_mul_val]; fin_cases m <;> simp
  have hcol (a : Fin 3 → ℂ) : ∃ r : ℂ,
      (v a).val 0 = r * w.val 1 ∧ (v a).val 1 = r * w.val 2 ∧ (v a).val 2 = r * w.val 3 := by
    obtain ⟨r, hr⟩ := hspan ((L4_23 2 0).basisElem 0) a
    refine ⟨r, ?_, ?_, ?_⟩
    · have h := congrArg (fun x : (L4_23 2 0).Alg ↦ x.val 1) hr
      rw [he0_mul] at h; simpa using h
    · have h := congrArg (fun x : (L4_23 2 0).Alg ↦ x.val 2) hr
      rw [he0_mul] at h; simpa using h
    · have h := congrArg (fun x : (L4_23 2 0).Alg ↦ x.val 3) hr
      rw [he0_mul] at h; simpa using h
  have contra_of_coord (j : Fin 3)
      (hzero : ∀ a : Fin 3 → ℂ, (v a).val j.castSucc = 0 → (v a).val 3 = 0 →
        (v a).val 0 = 0 ∧ (v a).val 1 = 0 ∧ (v a).val 2 = 0) : False := by
    let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun a ↦ ![(v a).val j.castSucc, (v a).val 3]
        map_add' := fun a b ↦ by rw [map_add]; ext i; fin_cases i <;> rfl
        map_smul' := fun r a ↦ by rw [map_smul]; ext i; fin_cases i <;> simp }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have hj : (v a).val j.castSucc = 0 := by simpa [f] using congrFun ha 0
      have h3 : (v a).val 3 = 0 := by simpa [f] using congrFun ha 1
      obtain ⟨h0, h1, h2⟩ := hzero a hj h3
      exact hv_inj (by ext m; fin_cases m <;> simp [h0, h1, h2, h3])
    have hdim := f.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hdim
    omega
  by_cases hw1 : w.val 1 = 0
  · by_cases hw2 : w.val 2 = 0
    · by_cases hw3 : w.val 3 = 0
      · exact contra_of_coord 0 fun a _ _ ↦ by
          obtain ⟨r, h0, h1, h2⟩ := hcol a
          simp only [hw1, hw2, hw3, mul_zero] at h0 h1 h2; exact ⟨h0, h1, h2⟩
      · exact contra_of_coord 2 fun a hj _ ↦ by
          obtain ⟨r, h0, h1, h2⟩ := hcol a
          have h2' : r * w.val 3 = 0 := by simpa [h2] using hj
          have hr : r = 0 := (mul_eq_zero.mp h2').resolve_right hw3
          simp only [hr, zero_mul] at h0 h1 h2; exact ⟨h0, h1, h2⟩
    · exact contra_of_coord 1 fun a hj _ ↦ by
        obtain ⟨r, h0, h1, h2⟩ := hcol a
        have h1' : r * w.val 2 = 0 := by simpa [h1] using hj
        have hr : r = 0 := (mul_eq_zero.mp h1').resolve_right hw2
        simp only [hr, zero_mul] at h0 h1 h2; exact ⟨h0, h1, h2⟩
  · exact contra_of_coord 0 fun a hj _ ↦ by
      obtain ⟨r, h0, h1, h2⟩ := hcol a
      have h0' : r * w.val 1 = 0 := by simpa [h0] using hj
      have hr : r = 0 := (mul_eq_zero.mp h0').resolve_right hw1
      simp only [hr, zero_mul] at h0 h1 h2; exact ⟨h0, h1, h2⟩

private lemma not_zariskiClosure_subset_of_not_familyDegeneratesTo
    {α β : Type*} {μ₁ : α → AlgStruct ℂ 4} {I₁ : Set α}
    {μ₂ : β → AlgStruct ℂ 4} {I₂ : Set β} {a : α} (ha : a ∈ I₁)
    (hndeg : ¬ FamilyDegeneratesTo μ₂ I₂ (μ₁ a)) :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion μ₁ I₁) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion μ₂ I₂) := fun hsub ↦
  hndeg (familyDegeneratesTo_def.mpr (hsub (familyDegeneratesTo_def.mp
    (FamilyDegeneratesTo.self_of_mem ha))))

/-- Non-inclusion `Cl(L^4_{12}) ⊈ Cl(L^4_{21})`. -/
theorem not_zariskiClosure_L4_12_subset_L4_21 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ (1 : ℂ))
    not_familyDegeneratesTo_L4_21_L4_12_one

/-- Non-inclusion `Cl(L^4_{12}) ⊈ Cl(L^4_{23})`. -/
theorem not_zariskiClosure_L4_12_subset_L4_23 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ (1 : ℂ))
    not_familyDegeneratesTo_L4_23_L4_12_one

/-- Non-inclusion `Cl(L^4_{21}) ⊈ Cl(L^4_{12})`. -/
theorem not_zariskiClosure_L4_21_subset_L4_12 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ (0 : ℂ))
    not_familyDegeneratesTo_L4_12_L4_21_zero

/-- Non-inclusion `Cl(L^4_{21}) ⊈ Cl(L^4_{23})`. -/
theorem not_zariskiClosure_L4_21_subset_L4_23 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ (0 : ℂ))
    not_familyDegeneratesTo_L4_23_L4_21_zero

/-- Non-inclusion `Cl(L^4_{23}) ⊈ Cl(L^4_{12})`. -/
theorem not_zariskiClosure_L4_23_subset_L4_12 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ ((2 : ℂ), (0 : ℂ)))
    not_familyDegeneratesTo_L4_12_L4_23_two_zero

/-- Non-inclusion `Cl(L^4_{23}) ⊈ Cl(L^4_{21})`. -/
theorem not_zariskiClosure_L4_23_subset_L4_21 :
    ¬ MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  not_zariskiClosure_subset_of_not_familyDegeneratesTo (Set.mem_univ ((2 : ℂ), (0 : ℂ)))
    not_familyDegeneratesTo_L4_21_L4_23_two_zero

end Separations

/-! ### 3. Krull Dimension `15` (`15 ≤ dim ≤ 15`) -/

section KrullDimension

private lemma not_degeneratesTo_of_finrank_derivationLieAlgebra_eq {d : ℕ} {c₁ c₂ : AlgStruct ℂ 4}
    (h1 : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ c₁.Alg) = d)
    (h2 : Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ c₂.Alg) = d)
    (hne : ¬ Isomorphic c₁ c₂) : ¬ DegeneratesTo c₁ c₂ := fun hdeg ↦ by
  have hlt := finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit
    (degeneratesTo_def.mp hdeg) hne
  omega

/-- Lower bound `15 ≤ dim Cl(L^4_{12})`. -/
theorem fifteen_le_topologicalKrullDim_zariskiClosure_L4_12 :
    let _ := zariskiTopology ℂ 4
    15 ≤ topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)) := by
  dsimp only; let _ := zariskiTopology ℂ 4
  have hndeg : ¬ DegeneratesTo (L4_12 1) (L4_12 2) :=
    not_degeneratesTo_of_finrank_derivationLieAlgebra_eq
      (finrank_derivationLieAlgebra_L4_12 one_ne_zero)
      (finrank_derivationLieAlgebra_L4_12 two_ne_zero) not_isomorphic_L4_12_one_two
  have hge := topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo
    isIrreducible_zariskiClosure_L4_12 (Set.mem_univ (1 : ℂ)) (Set.mem_univ (2 : ℂ)) hndeg
  rw [finrank_derivationLieAlgebra_L4_12 one_ne_zero] at hge
  exact le_trans (by norm_num) hge

/-- Lower bound `15 ≤ dim Cl(L^4_{21})`. -/
theorem fifteen_le_topologicalKrullDim_zariskiClosure_L4_21 :
    let _ := zariskiTopology ℂ 4
    15 ≤ topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)) := by
  dsimp only; let _ := zariskiTopology ℂ 4
  have hndeg : ¬ DegeneratesTo (L4_21 0) (L4_21 1) :=
    not_degeneratesTo_of_finrank_derivationLieAlgebra_eq
      (finrank_derivationLieAlgebra_L4_21 0) (finrank_derivationLieAlgebra_L4_21 1)
      not_isomorphic_L4_21_zero_one
  have hge := topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo
    isIrreducible_zariskiClosure_L4_21 (Set.mem_univ (0 : ℂ)) (Set.mem_univ (1 : ℂ)) hndeg
  rw [finrank_derivationLieAlgebra_L4_21 0] at hge
  exact le_trans (by norm_num) hge

private noncomputable def L4_23_two_poly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ :=
  mkAlgStruct (MvPolynomial Unit ℂ) 4 [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 1),
    (1, 0, 2, 2), (1, 1, 3, 2 * MvPolynomial.X () + 1), (2, 0, 3, 2 * MvPolynomial.X () - 1)]

private lemma polyFamily_L4_23_two_poly (x : Unit → ℂ) :
    polyFamily L4_23_two_poly x = L4_23 2 (x ()) := by
  ext ⟨i, j, k⟩
  rw [polyFamily_apply, L4_23_two_poly, mkAlgStruct_apply, L4_23_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma L4_23_two_quartic_diff_val (alpha : ℂ) (x : (L4_23 2 alpha).Alg) :
    ((x * x) * (x * x) - x * (x * (x * x))).val = ![0, 0, 0, 2 * alpha * (x.val 0) ^ 4] := by
  ext m
  simp only [LinearMap.BilinAlg.sub_val, Pi.sub_apply, L4_23_mul_val]
  fin_cases m <;> simp; ring

private lemma not_isomorphic_L4_23_two_zero_one : ¬ Isomorphic (L4_23 2 0) (L4_23 2 1) := by
  intro hiso
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  have h0 : ∀ x : (L4_23 2 0).Alg, (x * x) * (x * x) - x * (x * (x * x)) = 0 := fun x ↦ by
    apply LinearMap.BilinAlg.ext
    rw [L4_23_two_quartic_diff_val]
    ext m; fin_cases m <;> simp
  let b0 : (L4_23 2 1).Alg := (L4_23 2 1).basisElem 0
  have hy := congrArg e (h0 (e.symm b0))
  simp only [map_sub, map_mul, map_zero, NonUnitalAlgEquiv.apply_symm_apply] at hy
  have h3 := congrArg (fun z : (L4_23 2 1).Alg ↦ z.val 3) hy
  rw [L4_23_two_quartic_diff_val 1 b0] at h3
  simp [b0] at h3

private noncomputable abbrev quarticL423Id : AlgIdentity ℂ :=
  let x := FreeNonUnitalNonAssocAlgebra.of ℂ (X := Fin 2)
  ⟨2, ((x 0 * x 0) * x 0 - (2 : ℂ) • (x 0 * (x 0 * x 0))) * x 1⟩

private lemma satisfiesIdentity_quarticL423Id_iff {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    SatisfiesIdentity quarticL423Id A ↔
      ∀ a b : A, ((a * a) * a - (2 : ℂ) • (a * (a * a))) * b = 0 := by
  constructor
  · intro h a b
    have hv := h ![a, b]
    dsimp only [quarticL423Id] at hv
    simp only [map_mul, map_sub, map_smul, FreeNonUnitalNonAssocAlgebra.lift_of_apply] at hv
    simpa using hv
  · intro h v
    dsimp only [quarticL423Id]
    simp only [map_mul, map_sub, map_smul, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
    exact h (v 0) (v 1)

private lemma L4_23_two_mem_quarticVariety (alpha : ℂ) :
    L4_23 2 alpha ∈ varietyOfIdentities 4 {quarticL423Id} := by
  rw [mem_varietyOfIdentities_iff]
  rintro _ rfl
  rw [satisfiesIdentity_quarticL423Id_iff]
  intro x y
  apply LinearMap.BilinAlg.ext
  ext m
  simp only [L4_23_mul_val, LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.smul_val,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, LinearMap.BilinAlg.zero_val, Pi.zero_apply]
  fin_cases m <;> simp [-mul_eq_zero]; ring

private lemma L4_23_three_zero_notMem_quarticVariety :
    L4_23 3 0 ∉ varietyOfIdentities 4 {quarticL423Id} := by
  intro hmem
  have hsat := satisfiesIdentity_quarticL423Id_iff.mp
    ((mem_varietyOfIdentities_iff.mp hmem) quarticL423Id (Set.mem_singleton _))
    ((L4_23 3 0).basisElem 0) ((L4_23 3 0).basisElem 0)
  have h3 := congrArg (fun z : (L4_23 3 0).Alg ↦ z.val 3) hsat
  rw [L4_23_quartic_val] at h3
  simp at h3; norm_num at h3

/-- Lower bound `15 ≤ dim Cl(L^4_{23})`. -/
theorem fifteen_le_topologicalKrullDim_zariskiClosure_L4_23 :
    let _ := zariskiTopology ℂ 4
    15 ≤ topologicalKrullDim
      (MvPolynomial.zariskiClosure ℂ
        (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)) := by
  dsimp only; let _ := zariskiTopology ℂ 4
  let Z₁ := MvPolynomial.zariskiClosure ℂ (orbitUnion (fun alpha : ℂ ↦ L4_23 2 alpha) Set.univ)
  have hU : orbitUnion (polyFamily L4_23_two_poly) Set.univ =
      orbitUnion (fun alpha : ℂ ↦ L4_23 2 alpha) Set.univ := by
    ext c; simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_23_two_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨alpha, hc⟩ ↦ ⟨fun _ ↦ alpha, hc⟩⟩
  have hirr1 : @IsIrreducible _ (zariskiTopology ℂ 4) Z₁ := by
    dsimp only [Z₁]; rw [← hU]
    exact isIrreducible_zariskiClosure_orbitUnion_polyFamily_univ L4_23_two_poly
  have hndeg : ¬ DegeneratesTo (L4_23 2 0) (L4_23 2 1) :=
    not_degeneratesTo_of_finrank_derivationLieAlgebra_eq
      finrank_derivationLieAlgebra_L4_23_two_zero
      (finrank_derivationLieAlgebra_L4_23_eq_three (by norm_num))
      not_isomorphic_L4_23_two_zero_one
  have hge14 := topologicalKrullDim_zariskiClosure_orbitUnion_ge_of_not_degeneratesTo
    hirr1 (Set.mem_univ (0 : ℂ)) (Set.mem_univ (1 : ℂ)) hndeg
  rw [finrank_derivationLieAlgebra_L4_23_two_zero] at hge14
  have hZ1_sub_quartic : Z₁ ⊆ varietyOfIdentities 4 {quarticL423Id} := by
    refine (isZariskiClosed_varietyOfIdentities 4 {quarticL423Id}).closure_le_iff.mpr ?_
    intro d hd
    rcases mem_orbitUnion_iff.mp hd with ⟨alpha, _, g, rfl⟩
    exact (isInvariant_varietyOfIdentities g (L4_23 2 alpha)).mpr
      (L4_23_two_mem_quarticVariety alpha)
  have hsub_Z1_Z : Z₁ ⊂ MvPolynomial.zariskiClosure ℂ
      (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨(MvPolynomial.zariskiClosure ℂ).monotone ?_, fun hEq ↦ ?_⟩
    · intro d hd
      rcases mem_orbitUnion_iff.mp hd with ⟨alpha, _, g, rfl⟩
      exact mem_orbitUnion_iff.mpr ⟨(2, alpha), Set.mem_univ _, g, rfl⟩
    · have h30 : L4_23 3 0 ∈ MvPolynomial.zariskiClosure ℂ
          (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
        L4_23_mem_zariskiClosure_orbitUnion_L4_23 3 0
      rw [← hEq] at h30
      exact L4_23_three_zero_notMem_quarticVariety (hZ1_sub_quartic h30)
  have hadd := IsIrreducible.topologicalKrullDim_add_one_le isIrreducible_zariskiClosure_L4_23
    (isClosed_zariskiTopology_iff.mpr ((MvPolynomial.zariskiClosure ℂ).isClosed_closure _))
    hsub_Z1_Z
  have h14 : (14 : WithBot ℕ∞) ≤ topologicalKrullDim Z₁ :=
    le_trans (by norm_num) hge14
  exact le_trans (by norm_num : (15 : WithBot ℕ∞) ≤ 14 + 1)
    ((add_le_add h14 le_rfl).trans hadd)

private noncomputable def mkGL {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hdet : M.det ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨M, M.det⁻¹ • M.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]⟩

private lemma mulVec_single_one_eq_col {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    H.mulVec (Pi.single i 1) = fun r ↦ H r i := by
  ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma conjAction_eq_self_of_mulVec_basis {n : ℕ} {c : AlgStruct ℂ n}
    {H : Matrix (Fin n) (Fin n) ℂ} (hdet : H.det ≠ 0)
    (hmul : ∀ i j : Fin n,
      c.toBilinMap (H.mulVec (Pi.single i 1)) (H.mulVec (Pi.single j 1)) =
        H.mulVec (c.toBilinMap (Pi.single i 1) (Pi.single j 1))) :
    conjAction (mkGL hdet) c = c := by
  have hcuv (u v : Fin n → ℂ) :
      c.toBilinMap (H.mulVec u) (H.mulVec v) = H.mulVec (c.toBilinMap u v) := by
    have hpi (z : Fin n → ℂ) : z = ∑ i, z i • Pi.single (M := fun _ ↦ ℂ) i 1 := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hpi u, hpi v]
    conv_rhs => rw [hpi u, hpi v]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, hmul]
  rw [← AlgStruct.toBilinMap_ext_iff]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [conjAction_toBilinMap]
  let g := mkGL hdet
  have hg : g.val = H := rfl
  have hinvx : H.mulVec ((g⁻¹).val.mulVec x) = x := by
    rw [← hg, Matrix.mulVec_mulVec]
    have hmul_inv : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    rw [hmul_inv, Matrix.one_mulVec]
  have hinvy : H.mulVec ((g⁻¹).val.mulVec y) = y := by
    rw [← hg, Matrix.mulVec_mulVec]
    have hmul_inv : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    rw [hmul_inv, Matrix.one_mulVec]
  calc H.mulVec (c.toBilinMap ((g⁻¹).val.mulVec x) ((g⁻¹).val.mulVec y))
      = c.toBilinMap (H.mulVec ((g⁻¹).val.mulVec x)) (H.mulVec ((g⁻¹).val.mulVec y)) :=
        (hcuv _ _).symm
    _ = c.toBilinMap x y := by rw [hinvx, hinvy]

private noncomputable def conjRatNum {σ : Type*}
    (G : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ))
    (cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ) :
    (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ := fun p ↦
  ∑ a, ∑ b, ∑ r, G p.2.2 r * G.adjugate a p.1 * G.adjugate b p.2.1 * cPoly (a, b, r)

private noncomputable def conjRatDen {σ : Type*}
    (G : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ)) : MvPolynomial σ ℂ :=
  G.det ^ 2

private lemma conjAction_eq_rationalFamily {σ : Type*}
    (G : Matrix (Fin 4) (Fin 4) (MvPolynomial σ ℂ))
    (cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ)
    (w : σ → ℂ) {N : Matrix (Fin 4) (Fin 4) ℂ} (hN : N.det ≠ 0)
    (hGN : (MvPolynomial.aeval w).mapMatrix G = N)
    {c : AlgStruct ℂ 4} (hc : (fun p ↦ MvPolynomial.aeval w (cPoly p)) = c) :
    conjAction (mkGL hN) c = rationalFamily (conjRatNum G cPoly) (conjRatDen G) w := by
  ext ⟨i, j, k⟩
  have hD : MvPolynomial.aeval w (conjRatDen G) = N.det ^ 2 := by
    rw [conjRatDen, map_pow, AlgHom.map_det, hGN]
  have hAdj : (MvPolynomial.aeval w).mapMatrix G.adjugate = N.adjugate := by
    rw [AlgHom.map_adjugate, hGN]
  rw [rationalFamily_apply, hD, conjRatNum, map_sum]
  simp only [map_sum, map_mul]
  have hsum : (∑ a, ∑ b, ∑ r, MvPolynomial.aeval w (G k r) *
      MvPolynomial.aeval w (G.adjugate a i) * MvPolynomial.aeval w (G.adjugate b j) *
      MvPolynomial.aeval w (cPoly (a, b, r))) =
      ∑ a, ∑ b, ∑ r, N k r * N.adjugate a i * N.adjugate b j * c (a, b, r) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : MvPolynomial.aeval w (G k r) = N k r := by
      simpa [AlgHom.mapMatrix_apply] using congrFun (congrFun hGN k) r
    have h2 : MvPolynomial.aeval w (G.adjugate a i) = N.adjugate a i := by
      simpa [AlgHom.mapMatrix_apply] using congrFun (congrFun hAdj a) i
    have h3 : MvPolynomial.aeval w (G.adjugate b j) = N.adjugate b j := by
      simpa [AlgHom.mapMatrix_apply] using congrFun (congrFun hAdj b) j
    have h4 : MvPolynomial.aeval w (cPoly (a, b, r)) = c (a, b, r) := congrFun hc (a, b, r)
    rw [h1, h2, h3, h4]
  rw [hsum, conjAction_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmk1 : (mkGL hN).val k r = N k r := rfl
  have hmk2 : (mkGL hN)⁻¹.val a i = N.det⁻¹ * N.adjugate a i := rfl
  have hmk3 : (mkGL hN)⁻¹.val b j = N.det⁻¹ * N.adjugate b j := rfl
  rw [hmk1, hmk2, hmk3]
  field_simp [hN]

private noncomputable def familyGenericMat4 (σ : Type*) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private noncomputable def clearDenomFamilyPoly4 {σ : Type*}
    (P : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ)
    (q : MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ) : MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ :=
  let M := familyGenericMat4 σ
  let N (p : Fin 4 × Fin 4 × Fin 4) : MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ :=
    ∑ a, ∑ b, ∑ r, M p.2.2 r * M.adjugate a p.1 * M.adjugate b p.2.1 *
      MvPolynomial.rename Sum.inr (P (a, b, r))
  ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) *
    M.det ^ (2 * (q.totalDegree - m.sum fun _ e ↦ e)) * ∏ p ∈ m.support, (N p) ^ (m p)

private lemma eval_familyGenericDet4 {σ : Type*} (A : Matrix (Fin 4) (Fin 4) ℂ) (x : σ → ℂ) :
    MvPolynomial.aeval (Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A ij.1 ij.2) x)
      (familyGenericMat4 σ).det = A.det := by
  let ev : MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A ij.1 ij.2) x)
  change ev (familyGenericMat4 σ).det = A.det
  rw [AlgHom.map_det]
  congr 1; ext i j; simp [familyGenericMat4, ev, AlgHom.mapMatrix_apply]

private lemma clearDenomFamily4_eval_conjAction {σ : Type*}
    (P : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ)
    (q : MvPolynomial (Fin 4 × Fin 4 × Fin 4) ℂ)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (hdet : A.det ≠ 0) (x : σ → ℂ) :
    MvPolynomial.aeval (Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A ij.1 ij.2) x)
        (clearDenomFamilyPoly4 P q) =
      A.det ^ (2 * q.totalDegree) *
        MvPolynomial.aeval (conjAction (mkGL hdet) (polyFamily P x)) q := by
  let ev : MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A ij.1 ij.2) x)
  have hM : ev.mapMatrix (familyGenericMat4 σ) = A := by
    ext i j; simp [familyGenericMat4, ev, AlgHom.mapMatrix_apply]
  have hD : ev (familyGenericMat4 σ).det = A.det := eval_familyGenericDet4 A x
  have hAdj : ev.mapMatrix (familyGenericMat4 σ).adjugate = A.adjugate := by
    rw [AlgHom.map_adjugate, hM]
  have hP (t : Fin 4 × Fin 4 × Fin 4) :
      ev (MvPolynomial.rename Sum.inr (P t)) = polyFamily P x t := by
    simp [ev, MvPolynomial.aeval_rename, Function.comp_def]
  have hN (p : Fin 4 × Fin 4 × Fin 4) :
      ev (∑ a, ∑ b, ∑ r, familyGenericMat4 σ p.2.2 r *
        (familyGenericMat4 σ).adjugate a p.1 * (familyGenericMat4 σ).adjugate b p.2.1 *
        MvPolynomial.rename Sum.inr (P (a, b, r))) =
        A.det ^ 2 * conjAction (mkGL hdet) (polyFamily P x) p := by
    rcases p with ⟨i, j, k⟩
    simp only [map_sum, map_mul, hP]
    rw [conjAction_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hAdj_e (u v : Fin 4) : ev ((familyGenericMat4 σ).adjugate u v) = A.adjugate u v :=
      congrFun (congrFun hAdj u) v
    have hmk1 : (mkGL hdet).val k r = A k r := rfl
    have hmk2 : (mkGL hdet)⁻¹.val a i = A.det⁻¹ * A.adjugate a i := rfl
    have hmk3 : (mkGL hdet)⁻¹.val b j = A.det⁻¹ * A.adjugate b j := rfl
    rw [hmk1, hmk2, hmk3]
    rw [show ev (familyGenericMat4 σ k r) = A k r by simp [familyGenericMat4, ev],
      hAdj_e a i, hAdj_e b j]
    field_simp [hdet]
  change ev (clearDenomFamilyPoly4 P q) =
    A.det ^ (2 * q.totalDegree) * MvPolynomial.aeval (conjAction (mkGL hdet) (polyFamily P x)) q
  rw [clearDenomFamilyPoly4, map_sum]
  conv_rhs => rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.sum fun _ e ↦ e) ≤ q.totalDegree :=
    Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hm
  simp only [map_mul, map_pow, map_prod, hD, hN, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [show ev (MvPolynomial.C (q.coeff m)) = q.coeff m by simp [ev],
    show ∑ z ∈ m.support, 2 * m z = 2 * m.sum fun _ e ↦ e by rw [Finsupp.sum, Finset.mul_sum],
    Finset.prod_subset (Finset.subset_univ _) fun z _ hz ↦ by
      simp [Finsupp.notMem_support_iff.mp hz],
    mul_assoc (q.coeff m), ← mul_assoc (A.det ^ _), ← pow_add, ← mul_add,
    Nat.sub_add_cancel hdeg]
  ring

private lemma topologicalKrullDim_zariskiClosure_orbitUnion_le_fifteen {σ : Type*}
    (P : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial σ ℂ)
    (G : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) ℂ))
    (cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 15) ℂ)
    (δ : MvPolynomial ((Fin 4 × Fin 4) ⊕ σ) ℂ)
    (hGdet : G.det ≠ 0) (hδ : δ ≠ 0)
    (y : (((Fin 4 × Fin 4) ⊕ σ) → ℂ) → (Fin 15 → ℂ))
    (hgood : ∀ z : ((Fin 4 × Fin 4) ⊕ σ) → ℂ, MvPolynomial.aeval z δ ≠ 0 →
      let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
      ∃ hM : M.det ≠ 0, MvPolynomial.aeval (y z) G.det ≠ 0 ∧
        conjAction (mkGL hM) (polyFamily P (z ∘ Sum.inr)) =
          rationalFamily (conjRatNum G cPoly) (conjRatDen G) (y z)) :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion (polyFamily P) Set.univ)) ≤
      15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  let num := conjRatNum G cPoly
  let D := conjRatDen G
  have hD : D ≠ 0 := pow_ne_zero 2 hGdet
  let R := rationalFamily num D '' {w : Fin 15 → ℂ | MvPolynomial.aeval w D ≠ 0}
  refine topologicalKrullDim_le_of_subset_zariskiClosure_rationalFamily num hD ?_
  refine ((MvPolynomial.zariskiClosure ℂ).isClosed_closure R).closure_le_iff.mpr ?_
  intro d hd
  rcases mem_orbitUnion_iff.mp hd with ⟨x, _, g, rfl⟩
  rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
  intro q hq
  have hvan : δ * clearDenomFamilyPoly4 P q ∈
      MvPolynomial.vanishingIdeal ℂ
        (Set.univ.pi fun _ : (Fin 4 × Fin 4) ⊕ σ ↦ (Set.univ : Set ℂ)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro z _
    rw [map_mul]
    by_cases hδz : MvPolynomial.aeval z δ = 0
    · rw [hδz, zero_mul]
    · obtain ⟨hM, hGyz, hconj⟩ := hgood z hδz
      let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
      have hz_eq : z = Sum.elim (fun ij : Fin 4 × Fin 4 ↦ M ij.1 ij.2) (z ∘ Sum.inr) := by
        ext s; cases s <;> rfl
      have hDy : MvPolynomial.aeval (y z) D ≠ 0 := by
        change MvPolynomial.aeval (y z) (G.det ^ 2) ≠ 0
        rw [map_pow]; exact pow_ne_zero 2 hGyz
      have hmemR : conjAction (mkGL hM) (polyFamily P (z ∘ Sum.inr)) ∈ R := by
        rw [hconj]; exact ⟨y z, hDy, rfl⟩
      have hq0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hq) _ hmemR
      have hcd := clearDenomFamily4_eval_conjAction P q M hM (z ∘ Sum.inr)
      rw [← hz_eq] at hcd
      rw [hcd, hq0, mul_zero, mul_zero]
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hvan
  have hcd_zero : clearDenomFamilyPoly4 P q = 0 := (mul_eq_zero.mp hvan).resolve_left hδ
  have hdet_g : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
  have hev := clearDenomFamily4_eval_conjAction P q g.val hdet_g x
  rw [hcd_zero, map_zero, show mkGL hdet_g = g from Units.ext rfl] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hdet_g)

private lemma mul_rev_perm_det_ne_zero :
    (!![0, 0, 0, (1 : ℂ); 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]).det ≠ 0 := by
  rw [Matrix.det_fin_four]; norm_num

private lemma upper_witness_det_ne_zero :
    (!![1, 0, 1, (1 : ℂ); 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]).det ≠ 0 := by
  rw [Matrix.det_fin_four]; norm_num

private noncomputable def L4_12_G : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) ℂ) :=
  ![ ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1],
     ![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5],
     ![MvPolynomial.X 6, MvPolynomial.X 7, MvPolynomial.X 8, MvPolynomial.X 9],
     ![MvPolynomial.X 10, MvPolynomial.X 11, MvPolynomial.X 12, MvPolynomial.X 13] ]

private lemma L4_12_G_det_ne_zero : L4_12_G.det ≠ 0 := by
  intro h0
  let w : Fin 15 → ℂ := ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
  have h1 := congrArg (MvPolynomial.aeval w) h0
  rw [AlgHom.map_det, map_zero] at h1
  have hmat : (MvPolynomial.aeval w).mapMatrix L4_12_G =
      !![0, 0, 0, (1 : ℂ); 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
    ext i j; rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [L4_12_G, w]
  rw [hmat] at h1
  exact mul_rev_perm_det_ne_zero h1

/-- Upper bound `dim Cl(L^4_{12}) ≤ 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_12_le_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)) ≤ 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  have hU : orbitUnion (polyFamily L4_12_poly) Set.univ = orbitUnion L4_12 Set.univ := by
    ext c; simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_12_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨lam, hc⟩ ↦ ⟨fun _ ↦ lam, hc⟩⟩
  rw [← hU]
  let cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 15) ℂ :=
    fun p ↦ MvPolynomial.rename (fun _ ↦ (14 : Fin 15)) (L4_12_poly p)
  let δ : MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) ℂ :=
    (familyGenericMat4 Unit).det * MvPolynomial.X (Sum.inl (0, 3))
  let H (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
    ![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![a, b, 0, 1] ]
  let y : (((Fin 4 × Fin 4) ⊕ Unit) → ℂ) → (Fin 15 → ℂ) := fun z ↦
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
    let N := M * H (-M 0 0 / M 0 3) (-M 0 1 / M 0 3)
    ![N 0 2, N 0 3, N 1 0, N 1 1, N 1 2, N 1 3, N 2 0, N 2 1, N 2 2, N 2 3,
      N 3 0, N 3 1, N 3 2, N 3 3, z (Sum.inr ())]
  have hδ : δ ≠ 0 := by
    intro h0
    let A0 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 1, (1 : ℂ); 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]
    let z0 := Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A0 ij.1 ij.2) (fun _ : Unit ↦ (0 : ℂ))
    have h1 := congrArg (MvPolynomial.aeval z0) h0
    rw [map_mul, eval_familyGenericDet4, map_zero] at h1
    have h03 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl ((0 : Fin 4), (3 : Fin 4))) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) ℂ) = 1 := by simp [z0, A0]
    rw [h03, mul_one] at h1
    exact upper_witness_det_ne_zero h1
  refine topologicalKrullDim_zariskiClosure_orbitUnion_le_fifteen L4_12_poly L4_12_G cPoly δ
    L4_12_G_det_ne_zero hδ y fun z hz ↦ ?_
  dsimp only
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
  have hz' : M.det * M 0 3 ≠ 0 := by
    have hz_eq : z = Sum.elim (fun ij : Fin 4 × Fin 4 ↦ M ij.1 ij.2) (z ∘ Sum.inr) := by
      ext s; cases s <;> rfl
    have hval : MvPolynomial.aeval z δ = M.det * M 0 3 := by
      dsimp only [δ]; rw [hz_eq, map_mul, eval_familyGenericDet4]; simp [M]
    rwa [hval] at hz
  have hM : M.det ≠ 0 := left_ne_zero_of_mul hz'
  have h03 : M 0 3 ≠ 0 := right_ne_zero_of_mul hz'
  let H0 := H (-M 0 0 / M 0 3) (-M 0 1 / M 0 3)
  have hH0 : H0.det ≠ 0 := by
    have h1 : H0.det = 1 := by rw [Matrix.det_fin_four]; simp [H0, H]
    rw [h1]; exact one_ne_zero
  let N := M * H0
  have hN : N.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM hH0
  have haut : conjAction (mkGL hH0) (polyFamily L4_12_poly (z ∘ Sum.inr)) =
      polyFamily L4_12_poly (z ∘ Sum.inr) := by
    rw [polyFamily_L4_12_poly]
    refine conjAction_eq_self_of_mulVec_basis hH0 fun i j ↦ ?_
    rw [mulVec_single_one_eq_col, mulVec_single_one_eq_col, L4_12_toBilinMap_apply,
      L4_12_toBilinMap_apply]
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [H0, H]
  have hGN00 : (0 : ℂ) = N 0 0 := by
    change 0 = (M * H0) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H0, H]; field_simp [h03]; ring
  have hGN01 : (0 : ℂ) = N 0 1 := by
    change 0 = (M * H0) 0 1
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H0, H]; field_simp [h03]; ring
  have hGN : (MvPolynomial.aeval (y z)).mapMatrix L4_12_G = N := by
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · change (MvPolynomial.aeval (y z)) 0 = N 0 0; rw [map_zero]; exact hGN00
    · change (MvPolynomial.aeval (y z)) 0 = N 0 1; rw [map_zero]; exact hGN01
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, L4_12_G,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.aeval_X]
      rfl
  have hcw : (fun p ↦ MvPolynomial.aeval (y z) (cPoly p)) =
      polyFamily L4_12_poly (z ∘ Sum.inr) := by
    ext ⟨i, j, k⟩
    dsimp only [cPoly]
    rw [MvPolynomial.aeval_rename]
    have hcomp : (y z) ∘ (fun _ : Unit ↦ (14 : Fin 15)) = z ∘ Sum.inr := by
      ext u; cases u; rfl
    rw [hcomp]; rfl
  have hGyz : MvPolynomial.aeval (y z) L4_12_G.det ≠ 0 := by
    rw [AlgHom.map_det, hGN]; exact hN
  refine ⟨hM, hGyz, ?_⟩
  calc conjAction (mkGL hM) (polyFamily L4_12_poly (z ∘ Sum.inr))
      = conjAction (mkGL hM) (conjAction (mkGL hH0) (polyFamily L4_12_poly (z ∘ Sum.inr))) := by
        rw [haut]
    _ = conjAction (mkGL hN) (polyFamily L4_12_poly (z ∘ Sum.inr)) := by
        rw [← conjAction_mul]; congr 1; exact Units.ext rfl
    _ = rationalFamily (conjRatNum L4_12_G cPoly) (conjRatDen L4_12_G) (y z) :=
        conjAction_eq_rationalFamily L4_12_G cPoly (y z) hN hGN hcw

private noncomputable def L4_21_G : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) ℂ) :=
  ![ ![0, MvPolynomial.X 0, 0, MvPolynomial.X 1],
     ![MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5],
     ![MvPolynomial.X 6, MvPolynomial.X 7, MvPolynomial.X 8, MvPolynomial.X 9],
     ![MvPolynomial.X 10, MvPolynomial.X 11, MvPolynomial.X 12, MvPolynomial.X 13] ]

private lemma L4_21_G_det_ne_zero : L4_21_G.det ≠ 0 := by
  intro h0
  let w : Fin 15 → ℂ := ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
  have h1 := congrArg (MvPolynomial.aeval w) h0
  rw [AlgHom.map_det, map_zero] at h1
  have hmat : (MvPolynomial.aeval w).mapMatrix L4_21_G =
      !![0, 0, 0, (1 : ℂ); 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
    ext i j; rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [L4_21_G, w]
  rw [hmat] at h1
  exact mul_rev_perm_det_ne_zero h1

/-- Upper bound `dim Cl(L^4_{21}) ≤ 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_21_le_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)) ≤ 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  have hU : orbitUnion (polyFamily L4_21_poly) Set.univ = orbitUnion L4_21 Set.univ := by
    ext c; simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_21_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨alpha, hc⟩ ↦ ⟨fun _ ↦ alpha, hc⟩⟩
  rw [← hU]
  let cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 15) ℂ :=
    fun p ↦ MvPolynomial.rename (fun _ ↦ (14 : Fin 15)) (L4_21_poly p)
  let δ : MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) ℂ :=
    (familyGenericMat4 Unit).det * MvPolynomial.X (Sum.inl (0, 3))
  let H (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
    ![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![a, 0, 1, 0], ![b, 0, a, 1] ]
  let y : (((Fin 4 × Fin 4) ⊕ Unit) → ℂ) → (Fin 15 → ℂ) := fun z ↦
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
    let a := -M 0 2 / M 0 3
    let b := -(M 0 0 + a * M 0 2) / M 0 3
    let N := M * H a b
    ![N 0 1, N 0 3, N 1 0, N 1 1, N 1 2, N 1 3, N 2 0, N 2 1, N 2 2, N 2 3,
      N 3 0, N 3 1, N 3 2, N 3 3, z (Sum.inr ())]
  have hδ : δ ≠ 0 := by
    intro h0
    let A0 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 0, 1, (1 : ℂ); 0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]
    let z0 := Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A0 ij.1 ij.2) (fun _ : Unit ↦ (0 : ℂ))
    have h1 := congrArg (MvPolynomial.aeval z0) h0
    rw [map_mul, eval_familyGenericDet4, map_zero] at h1
    have h03 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl ((0 : Fin 4), (3 : Fin 4))) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Unit) ℂ) = 1 := by simp [z0, A0]
    rw [h03, mul_one] at h1
    exact upper_witness_det_ne_zero h1
  refine topologicalKrullDim_zariskiClosure_orbitUnion_le_fifteen L4_21_poly L4_21_G cPoly δ
    L4_21_G_det_ne_zero hδ y fun z hz ↦ ?_
  dsimp only
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
  have hz' : M.det * M 0 3 ≠ 0 := by
    have hz_eq : z = Sum.elim (fun ij : Fin 4 × Fin 4 ↦ M ij.1 ij.2) (z ∘ Sum.inr) := by
      ext s; cases s <;> rfl
    have hval : MvPolynomial.aeval z δ = M.det * M 0 3 := by
      dsimp only [δ]; rw [hz_eq, map_mul, eval_familyGenericDet4]; simp [M]
    rwa [hval] at hz
  have hM : M.det ≠ 0 := left_ne_zero_of_mul hz'
  have h03 : M 0 3 ≠ 0 := right_ne_zero_of_mul hz'
  let a := -M 0 2 / M 0 3
  let b := -(M 0 0 + a * M 0 2) / M 0 3
  let H0 := H a b
  have hH0 : H0.det ≠ 0 := by
    have h1 : H0.det = 1 := by rw [Matrix.det_fin_four]; simp [H0, H]
    rw [h1]; exact one_ne_zero
  let N := M * H0
  have hN : N.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM hH0
  have haut : conjAction (mkGL hH0) (polyFamily L4_21_poly (z ∘ Sum.inr)) =
      polyFamily L4_21_poly (z ∘ Sum.inr) := by
    rw [polyFamily_L4_21_poly]
    refine conjAction_eq_self_of_mulVec_basis hH0 fun i j ↦ ?_
    rw [mulVec_single_one_eq_col, mulVec_single_one_eq_col, L4_21_toBilinMap_apply,
      L4_21_toBilinMap_apply]
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [H0, H]
  have hGN00 : (0 : ℂ) = N 0 0 := by
    change 0 = (M * H0) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H0, H]; dsimp only [a, b]; field_simp [h03]; ring
  have hGN02 : (0 : ℂ) = N 0 2 := by
    change 0 = (M * H0) 0 2
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H0, H]; dsimp only [a]; field_simp [h03]; ring
  have hGN : (MvPolynomial.aeval (y z)).mapMatrix L4_21_G = N := by
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · change (MvPolynomial.aeval (y z)) 0 = N 0 0; rw [map_zero]; exact hGN00
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L4_21_G,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.aeval_X]
      rfl
    · change (MvPolynomial.aeval (y z)) 0 = N 0 2; rw [map_zero]; exact hGN02
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, L4_21_G,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.aeval_X]
      rfl
  have hcw : (fun p ↦ MvPolynomial.aeval (y z) (cPoly p)) =
      polyFamily L4_21_poly (z ∘ Sum.inr) := by
    ext ⟨i, j, k⟩
    dsimp only [cPoly]
    rw [MvPolynomial.aeval_rename]
    have hcomp : (y z) ∘ (fun _ : Unit ↦ (14 : Fin 15)) = z ∘ Sum.inr := by
      ext u; cases u; rfl
    rw [hcomp]; rfl
  have hGyz : MvPolynomial.aeval (y z) L4_21_G.det ≠ 0 := by
    rw [AlgHom.map_det, hGN]; exact hN
  refine ⟨hM, hGyz, ?_⟩
  calc conjAction (mkGL hM) (polyFamily L4_21_poly (z ∘ Sum.inr))
      = conjAction (mkGL hM) (conjAction (mkGL hH0) (polyFamily L4_21_poly (z ∘ Sum.inr))) := by
        rw [haut]
    _ = conjAction (mkGL hN) (polyFamily L4_21_poly (z ∘ Sum.inr)) := by
        rw [← conjAction_mul]; congr 1; exact Units.ext rfl
    _ = rationalFamily (conjRatNum L4_21_G cPoly) (conjRatDen L4_21_G) (y z) :=
        conjAction_eq_rationalFamily L4_21_G cPoly (y z) hN hGN hcw

private noncomputable def L4_23_G : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 15) ℂ) :=
  ![ ![0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 1],
     ![0, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4],
     ![MvPolynomial.X 5, MvPolynomial.X 6, MvPolynomial.X 7, MvPolynomial.X 8],
     ![MvPolynomial.X 9, MvPolynomial.X 10, MvPolynomial.X 11, MvPolynomial.X 12] ]

private lemma L4_23_G_det_ne_zero : L4_23_G.det ≠ 0 := by
  intro h0
  let w : Fin 15 → ℂ := ![0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  have h1 := congrArg (MvPolynomial.aeval w) h0
  rw [AlgHom.map_det, map_zero] at h1
  have hmat : (MvPolynomial.aeval w).mapMatrix L4_23_G =
      !![0, 0, 1, (1 : ℂ); 0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 0, 1] := by
    ext i j; rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [L4_23_G, w]
  rw [hmat, Matrix.det_fin_four] at h1
  norm_num at h1

/-- Upper bound `dim Cl(L^4_{23}) ≤ 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_23_le_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim
      (MvPolynomial.zariskiClosure ℂ
        (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)) ≤ 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  have hU : orbitUnion (polyFamily L4_23_poly) Set.univ =
      orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ := by
    ext c; simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_23_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨(x 0, x 1), hc⟩, fun ⟨p, hc⟩ ↦ ⟨![p.1, p.2], by simpa using hc⟩⟩
  rw [← hU]
  let cPoly : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial (Fin 15) ℂ :=
    fun p ↦ MvPolynomial.rename ![13, 14] (L4_23_poly p)
  let δ : MvPolynomial ((Fin 4 × Fin 4) ⊕ Fin 2) ℂ :=
    (familyGenericMat4 (Fin 2)).det * MvPolynomial.X (Sum.inl (0, 2)) *
      MvPolynomial.X (Sum.inl (0, 3)) *
      (MvPolynomial.X (Sum.inl (0, 2)) * MvPolynomial.X (Sum.inl (1, 3)) -
        MvPolynomial.X (Sum.inl (1, 2)) * MvPolynomial.X (Sum.inl (0, 3)))
  let H₁ (a b alpha : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
    ![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![a, 0, 1, 0], ![b, 2 * alpha * a, 0, 1] ]
  let H₂ (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![c, c ^ 2, c ^ 3, c ^ 4]
  let y : (((Fin 4 × Fin 4) ⊕ Fin 2) → ℂ) → (Fin 15 → ℂ) := fun z ↦
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
    let Δ := M 0 2 * M 1 3 - M 1 2 * M 0 3
    let a := (-M 0 0 * M 1 3 + M 1 0 * M 0 3) / Δ
    let b := (-M 0 2 * M 1 0 + M 1 2 * M 0 0) / Δ
    let c := M 0 2 / M 0 3
    let N := (M * H₁ a b (z (Sum.inr 1))) * H₂ c
    ![N 0 1, N 0 2, N 1 1, N 1 2, N 1 3, N 2 0, N 2 1, N 2 2, N 2 3,
      N 3 0, N 3 1, N 3 2, N 3 3, z (Sum.inr 0), z (Sum.inr 1)]
  have hδ : δ ≠ 0 := by
    intro h0
    let A0 : Matrix (Fin 4) (Fin 4) ℂ :=
      ![![1, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let z0 := Sum.elim (fun ij : Fin 4 × Fin 4 ↦ A0 ij.1 ij.2) (fun _ : Fin 2 ↦ (0 : ℂ))
    have h1 := congrArg (MvPolynomial.aeval z0) h0
    rw [map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, eval_familyGenericDet4,
      map_zero] at h1
    have hx02 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl (0, 2)) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Fin 2) ℂ) = 1 := by simp [z0, A0]
    have hx03 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl (0, 3)) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Fin 2) ℂ) = 1 := by simp [z0, A0]
    have hx12 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl (1, 2)) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Fin 2) ℂ) = 0 := by simp [z0, A0]
    have hx13 : MvPolynomial.aeval z0 (MvPolynomial.X (Sum.inl (1, 3)) :
        MvPolynomial ((Fin 4 × Fin 4) ⊕ Fin 2) ℂ) = 1 := by simp [z0, A0]
    rw [hx02, hx03, hx12, hx13] at h1
    have h1' : A0.det = 0 := by linear_combination h1
    exact upper_witness_det_ne_zero h1'
  refine topologicalKrullDim_zariskiClosure_orbitUnion_le_fifteen L4_23_poly L4_23_G cPoly δ
    L4_23_G_det_ne_zero hδ y fun z hz ↦ ?_
  dsimp only
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ z (Sum.inl (i, j))
  have hz' : M.det * M 0 2 * M 0 3 * (M 0 2 * M 1 3 - M 1 2 * M 0 3) ≠ 0 := by
    have hz_eq : z = Sum.elim (fun ij : Fin 4 × Fin 4 ↦ M ij.1 ij.2) (z ∘ Sum.inr) := by
      ext s; cases s <;> rfl
    have hval : MvPolynomial.aeval z δ =
        M.det * M 0 2 * M 0 3 * (M 0 2 * M 1 3 - M 1 2 * M 0 3) := by
      rw [hz_eq]
      dsimp only [δ]
      rw [map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, eval_familyGenericDet4]
      simp [M]
    rwa [hval] at hz
  have hΔ : M 0 2 * M 1 3 - M 1 2 * M 0 3 ≠ 0 := right_ne_zero_of_mul hz'
  have hz'' := left_ne_zero_of_mul hz'
  have h03 : M 0 3 ≠ 0 := right_ne_zero_of_mul hz''
  have hz''' := left_ne_zero_of_mul hz''
  have h02 : M 0 2 ≠ 0 := right_ne_zero_of_mul hz'''
  have hM : M.det ≠ 0 := left_ne_zero_of_mul hz'''
  let Δ := M 0 2 * M 1 3 - M 1 2 * M 0 3
  let a := (-M 0 0 * M 1 3 + M 1 0 * M 0 3) / Δ
  let b := (-M 0 2 * M 1 0 + M 1 2 * M 0 0) / Δ
  let c := M 0 2 / M 0 3
  let H1 := H₁ a b (z (Sum.inr 1))
  let H2 := H₂ c
  have hH1 : H1.det ≠ 0 := by
    have h1 : H1.det = 1 := by rw [Matrix.det_fin_four]; simp [H1, H₁]
    rw [h1]; exact one_ne_zero
  have hc0 : c ≠ 0 := div_ne_zero h02 h03
  have hH2 : H2.det ≠ 0 := by
    simp only [H2, H₂, Matrix.det_diagonal, Fin.prod_univ_four]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hc0)) (pow_ne_zero 3 hc0))
      (pow_ne_zero 4 hc0)
  let N := (M * H1) * H2
  have hN : N.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hM hH1) hH2
  have haut1 : conjAction (mkGL hH1) (polyFamily L4_23_poly (z ∘ Sum.inr)) =
      polyFamily L4_23_poly (z ∘ Sum.inr) := by
    rw [polyFamily_L4_23_poly]
    refine conjAction_eq_self_of_mulVec_basis hH1 fun i j ↦ ?_
    rw [mulVec_single_one_eq_col, mulVec_single_one_eq_col, L4_23_toBilinMap_apply,
      L4_23_toBilinMap_apply]
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [H1, H₁]; ring
  have haut2 : conjAction (mkGL hH2) (polyFamily L4_23_poly (z ∘ Sum.inr)) =
      polyFamily L4_23_poly (z ∘ Sum.inr) := by
    rw [polyFamily_L4_23_poly]
    refine conjAction_eq_self_of_mulVec_basis hH2 fun i j ↦ ?_
    rw [mulVec_single_one_eq_col, mulVec_single_one_eq_col, L4_23_toBilinMap_apply,
      L4_23_toBilinMap_apply]
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [H2, H₂] <;> ring
  have hΔ₁ : M 0 2 * M 1 3 - M 0 3 * M 1 2 ≠ 0 :=
    fun h ↦ hΔ (by linear_combination h)
  have hΔ₂ : -(M 1 2 * M 0 3) + M 1 3 * M 0 2 ≠ 0 :=
    fun h ↦ hΔ (by linear_combination h)
  have hΔ₃ : M 1 3 * M 0 2 - M 1 2 * M 0 3 ≠ 0 :=
    fun h ↦ hΔ (by linear_combination h)
  have hMH00 : (M * H1) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H1, H₁]; dsimp only [a, b, Δ]; field_simp [hΔ, hΔ₁, hΔ₂, hΔ₃]; ring
  have hMH10 : (M * H1) 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H1, H₁]; dsimp only [a, b, Δ]; field_simp [hΔ, hΔ₁, hΔ₂, hΔ₃]; ring
  have hGN00 : (0 : ℂ) = N 0 0 := by
    change 0 = ((M * H1) * H2) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, hMH00]; simp [H2, H₂]
  have hGN10 : (0 : ℂ) = N 1 0 := by
    change 0 = ((M * H1) * H2) 1 0
    rw [Matrix.mul_apply, Fin.sum_univ_four, hMH10]; simp [H2, H₂]
  have hGN03 : N 0 2 = N 0 3 := by
    change ((M * H1) * H2) 0 2 = ((M * H1) * H2) 0 3
    simp_rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [H1, H₁, H2, H₂]; dsimp only [c]; field_simp [h03]
  have hGN : (MvPolynomial.aeval (y z)).mapMatrix L4_23_G = N := by
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · change (MvPolynomial.aeval (y z)) 0 = N 0 0; rw [map_zero]; exact hGN00
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L4_23_G,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.aeval_X]
      rfl
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, L4_23_G,
        Matrix.cons_val_zero, Matrix.cons_val, MvPolynomial.aeval_X]
      rfl
    · change (MvPolynomial.aeval (y z)) (MvPolynomial.X 1) = N 0 3
      rw [MvPolynomial.aeval_X]; exact hGN03
    · change (MvPolynomial.aeval (y z)) 0 = N 1 0; rw [map_zero]; exact hGN10
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, L4_23_G,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.aeval_X]
      rfl
  have hcw : (fun p ↦ MvPolynomial.aeval (y z) (cPoly p)) =
      polyFamily L4_23_poly (z ∘ Sum.inr) := by
    have hcomp : (y z) ∘ ![13, 14] = z ∘ Sum.inr := by
      ext m; fin_cases m <;> rfl
    ext p; dsimp only [cPoly]; rw [MvPolynomial.aeval_rename, hcomp]; rfl
  have hGyz : MvPolynomial.aeval (y z) L4_23_G.det ≠ 0 := by
    rw [AlgHom.map_det, hGN]; exact hN
  refine ⟨hM, hGyz, ?_⟩
  calc conjAction (mkGL hM) (polyFamily L4_23_poly (z ∘ Sum.inr))
      = conjAction (mkGL hM)
          (conjAction (mkGL hH1) (conjAction (mkGL hH2)
            (polyFamily L4_23_poly (z ∘ Sum.inr)))) := by
        rw [haut2, haut1]
    _ = conjAction (mkGL hN) (polyFamily L4_23_poly (z ∘ Sum.inr)) := by
        rw [← conjAction_mul, ← conjAction_mul]
        congr 1; exact Units.ext (by simp [mkGL, N, Matrix.mul_assoc])
    _ = rationalFamily (conjRatNum L4_23_G cPoly) (conjRatDen L4_23_G) (y z) :=
        conjAction_eq_rationalFamily L4_23_G cPoly (y z) hN hGN hcw

/-- Exact Krull dimension `dim Cl(L^4_{12}) = 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_12_eq_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ)) = 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  exact le_antisymm topologicalKrullDim_zariskiClosure_L4_12_le_fifteen
    fifteen_le_topologicalKrullDim_zariskiClosure_L4_12

/-- Exact Krull dimension `dim Cl(L^4_{21}) = 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_21_eq_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim (MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ)) = 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  exact le_antisymm topologicalKrullDim_zariskiClosure_L4_21_le_fifteen
    fifteen_le_topologicalKrullDim_zariskiClosure_L4_21

/-- Exact Krull dimension `dim Cl(L^4_{23}) = 15`. -/
theorem topologicalKrullDim_zariskiClosure_L4_23_eq_fifteen :
    let _ := zariskiTopology ℂ 4
    topologicalKrullDim
      (MvPolynomial.zariskiClosure ℂ
        (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)) = 15 := by
  dsimp only; let _ := zariskiTopology ℂ 4
  exact le_antisymm topologicalKrullDim_zariskiClosure_L4_23_le_fifteen
    fifteen_le_topologicalKrullDim_zariskiClosure_L4_23

end KrullDimension

end

end Papers.arxiv_2106_00336
