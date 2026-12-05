module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Vanchinathan, Krithika M, "An Infinite,
   Two-parameter Family of Polynomials with Factorization Similar to $X^m-1$", arXiv:2111.14389,
   https://arxiv.org/abs/2111.14389, DOI: https://doi.org/10.1080/00927872.2022.2100898.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2111_14389.Defs
public import Papers.arxiv_2111_14389.RelativeCyclotomic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Concrete Galois Polynomial Applications (Section 4)

This module formalizes all three concrete Galois polynomial constructions from Section 4 and the
Abstract of M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials
with Factorization Similar to $X^m - 1$* (`arXiv:2111.14389`), proved under standard Lean axioms:

- **Example 1**: Starting from $f(X) = X^6 + 3X^5 - 2X^4 - 9X^3 + 5X + 1$ with Galois group
  $S_3$ and $m = 8$, the relative cyclotomic polynomial $\Phi_{8, f}(X)$ is a Galois polynomial of
  degree $24$ with Galois group of order $24$ isomorphic to $S_3 \times C_2 \times C_2$.
- **Example 2**: Starting from $g(X) = X^6 + 3X^5 + 5X^4 + 5X^3 + 5X^2 + 3X + 1$ with Galois group
  $S_3$ and $m = 3$, the relative cyclotomic polynomial $\Phi_{3, g}(X)$ is a Galois polynomial of
  degree $12$ with Galois group of order $12$ isomorphic to $S_3 \times C_2$.
- **Example 3**: Starting from the same $g(X)$ and $m = 5$, the relative cyclotomic polynomial
  $\Phi_{5, g}(X)$ is a Galois polynomial of degree $24$ with Galois group of order $24$
  isomorphic to $S_3 \times C_4$.

## Main declarations

- `Papers.arxiv_2111_14389.example1Base`, `Papers.arxiv_2111_14389.example1F8`,
  `Papers.arxiv_2111_14389.example1Phi8`
- `Papers.arxiv_2111_14389.example2Base`, `Papers.arxiv_2111_14389.example2F3`,
  `Papers.arxiv_2111_14389.example2Phi3`
- `Papers.arxiv_2111_14389.example3F5`, `Papers.arxiv_2111_14389.example3Phi5`
- `Papers.arxiv_2111_14389.example1Base_isGaloisPolynomial`,
  `Papers.arxiv_2111_14389.example1Base_gal_equiv_perm3`
- `Papers.arxiv_2111_14389.example2Base_isGaloisPolynomial`,
  `Papers.arxiv_2111_14389.example2Base_gal_equiv_perm3`
- `Papers.arxiv_2111_14389.example1_relativePowerPoly_eq`,
  `Papers.arxiv_2111_14389.example1_relativeCyclotomic_eq`,
  `Papers.arxiv_2111_14389.example1_theorem`
- `Papers.arxiv_2111_14389.example2_relativePowerPoly_eq`,
  `Papers.arxiv_2111_14389.example2_relativeCyclotomic_eq`,
  `Papers.arxiv_2111_14389.example2_theorem`
- `Papers.arxiv_2111_14389.example3_relativePowerPoly_eq`,
  `Papers.arxiv_2111_14389.example3_relativeCyclotomic_eq`,
  `Papers.arxiv_2111_14389.example3_theorem`

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Abstract (lines 34–38) and
  Section 4 (Examples 1–3, lines 319–391).

## Formalization Notes

None for this section.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField

section Definitions

/-- Degree-6 Galois polynomial $f(X) = X^6 + 3X^5 - 2X^4 - 9X^3 + 5X + 1 \in \mathbb{Q}[X]$
with Galois group $S_3$. -/
noncomputable def example1Base : ℚ[X] :=
  X ^ 6 + 3 * X ^ 5 - 2 * X ^ 4 - 9 * X ^ 3 + 5 * X + 1

/-- Definitional unfolding lemma for `example1Base`. -/
theorem example1Base_def :
    example1Base = X ^ 6 + 3 * X ^ 5 - 2 * X ^ 4 - 9 * X ^ 3 + 5 * X + 1 := by
  unfold example1Base; rfl

/-- Composed degree-48 polynomial $F_8(X)$ attached to `example1Base` at $m = 8$. -/
noncomputable def example1F8 : ℚ[X] :=
  X ^ 48 - 1405 * X ^ 40 + 226310 * X ^ 32 - 3670777 * X ^ 24 + 1940230 * X ^ 16 -
    201085 * X ^ 8 + 1

/-- Definitional unfolding lemma for `example1F8`. -/
theorem example1F8_def :
    example1F8 = X ^ 48 - 1405 * X ^ 40 + 226310 * X ^ 32 - 3670777 * X ^ 24 +
      1940230 * X ^ 16 - 201085 * X ^ 8 + 1 := by
  unfold example1F8; rfl

/-- Relative cyclotomic polynomial $\Phi_{8, f}(X)$ of degree $24$ attached to `example1Base`. -/
noncomputable def example1Phi8 : ℚ[X] :=
  X ^ 24 + 53 * X ^ 20 + 702 * X ^ 16 + 2553 * X ^ 12 + 2062 * X ^ 8 + 453 * X ^ 4 + 1

/-- Definitional unfolding lemma for `example1Phi8`. -/
theorem example1Phi8_def :
    example1Phi8 = X ^ 24 + 53 * X ^ 20 + 702 * X ^ 16 + 2553 * X ^ 12 + 2062 * X ^ 8 +
      453 * X ^ 4 + 1 := by
  unfold example1Phi8; rfl

/-- Degree-6 Galois polynomial
$g(X) = X^6 + 3X^5 + 5X^4 + 5X^3 + 5X^2 + 3X + 1 \in \mathbb{Q}[X]$ with Galois group $S_3$. -/
noncomputable def example2Base : ℚ[X] :=
  X ^ 6 + 3 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1

/-- Definitional unfolding lemma for `example2Base`. -/
theorem example2Base_def :
    example2Base = X ^ 6 + 3 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 := by
  unfold example2Base; rfl

/-- Composed degree-18 polynomial $F_3(X)$ attached to `example2Base` at $m = 3$. -/
noncomputable def example2F3 : ℚ[X] :=
  X ^ 18 - 3 * X ^ 15 + 11 * X ^ 12 + 5 * X ^ 9 + 11 * X ^ 6 - 3 * X ^ 3 + 1

/-- Definitional unfolding lemma for `example2F3`. -/
theorem example2F3_def :
    example2F3 = X ^ 18 - 3 * X ^ 15 + 11 * X ^ 12 + 5 * X ^ 9 + 11 * X ^ 6 - 3 * X ^ 3 + 1 := by
  unfold example2F3; rfl

/-- Relative cyclotomic polynomial $\Phi_{3, g}(X)$ of degree $12$ attached to `example2Base`. -/
noncomputable def example2Phi3 : ℚ[X] :=
  X ^ 12 - 3 * X ^ 11 + 4 * X ^ 10 - 5 * X ^ 9 + 5 * X ^ 8 + 2 * X ^ 7 - 7 * X ^ 6 + 2 * X ^ 5 +
    5 * X ^ 4 - 5 * X ^ 3 + 4 * X ^ 2 - 3 * X + 1

/-- Definitional unfolding lemma for `example2Phi3`. -/
theorem example2Phi3_def :
    example2Phi3 = X ^ 12 - 3 * X ^ 11 + 4 * X ^ 10 - 5 * X ^ 9 + 5 * X ^ 8 + 2 * X ^ 7 -
      7 * X ^ 6 + 2 * X ^ 5 + 5 * X ^ 4 - 5 * X ^ 3 + 4 * X ^ 2 - 3 * X + 1 := by
  unfold example2Phi3; rfl

/-- Composed degree-30 polynomial $F_5(X)$ attached to `example2Base` at $m = 5$. -/
noncomputable def example3F5 : ℚ[X] :=
  X ^ 30 - 17 * X ^ 25 + 95 * X ^ 20 - 135 * X ^ 15 + 95 * X ^ 10 - 17 * X ^ 5 + 1

/-- Definitional unfolding lemma for `example3F5`. -/
theorem example3F5_def :
    example3F5 =
      X ^ 30 - 17 * X ^ 25 + 95 * X ^ 20 - 135 * X ^ 15 + 95 * X ^ 10 - 17 * X ^ 5 + 1 := by
  unfold example3F5; rfl

/-- Relative cyclotomic polynomial $\Phi_{5, g}(X)$ of degree $24$ attached to `example2Base`. -/
noncomputable def example3Phi5 : ℚ[X] :=
  X ^ 24 - 3 * X ^ 23 + 4 * X ^ 22 - 2 * X ^ 21 - 4 * X ^ 20 - 3 * X ^ 19 + 27 * X ^ 18 -
    45 * X ^ 17 + 37 * X ^ 16 + 8 * X ^ 15 - 11 * X ^ 14 - 45 * X ^ 13 + 73 * X ^ 12 -
    45 * X ^ 11 - 11 * X ^ 10 + 8 * X ^ 9 + 37 * X ^ 8 - 45 * X ^ 7 + 27 * X ^ 6 - 3 * X ^ 5 -
    4 * X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 1

/-- Definitional unfolding lemma for `example3Phi5`. -/
theorem example3Phi5_def :
    example3Phi5 =
      X ^ 24 - 3 * X ^ 23 + 4 * X ^ 22 - 2 * X ^ 21 - 4 * X ^ 20 - 3 * X ^ 19 + 27 * X ^ 18 -
        45 * X ^ 17 + 37 * X ^ 16 + 8 * X ^ 15 - 11 * X ^ 14 - 45 * X ^ 13 + 73 * X ^ 12 -
        45 * X ^ 11 - 11 * X ^ 10 + 8 * X ^ 9 + 37 * X ^ 8 - 45 * X ^ 7 + 27 * X ^ 6 -
        3 * X ^ 5 - 4 * X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 3 * X + 1 := by
  unfold example3Phi5; rfl

end Definitions

section ZModUnitGroups

private def unitsZMod3Equiv : (ZMod 3)ˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  invFun a := if Multiplicative.toAdd a = 0 then 1 else -1
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private def unitsZMod5Equiv : (ZMod 5)ˣ ≃* Multiplicative (ZMod 4) where
  toFun u :=
    if u.val = 1 then Multiplicative.ofAdd 0 else if u.val = 2 then Multiplicative.ofAdd 1
    else if u.val = 4 then Multiplicative.ofAdd 2 else Multiplicative.ofAdd 3
  invFun a :=
    if Multiplicative.toAdd a = 0 then 1
    else if Multiplicative.toAdd a = 1 then ⟨2, 3, by decide, by decide⟩
    else if Multiplicative.toAdd a = 2 then ⟨4, 4, by decide, by decide⟩
    else ⟨3, 2, by decide, by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private def unitsZMod8Equiv :
    (ZMod 8)ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun u :=
    if u.val = 1 then (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)
    else if u.val = 3 then (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
    else if u.val = 5 then (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
    else (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  invFun p :=
    if Multiplicative.toAdd p.1 = 0 then
      if Multiplicative.toAdd p.2 = 0 then 1 else ⟨5, 5, by decide, by decide⟩
    else if Multiplicative.toAdd p.2 = 0 then ⟨3, 3, by decide, by decide⟩
    else ⟨7, 7, by decide, by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

end ZModUnitGroups

section SexticIrreducibility

private lemma dvd_natDegree_of_dvd_multiset_prod {p d : ℕ} [Fact p.Prime]
    {g : (ZMod p)[X]} (s : Multiset (ZMod p)[X])
    (hi : ∀ q ∈ s, Irreducible q) (hd : ∀ q ∈ s, d ∣ q.natDegree) (hdvd : g ∣ s.prod) :
    d ∣ g.natDegree := by
  classical
  have hs_ne : s.prod ≠ 0 := fun h0 ↦ (hi 0 (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero hs_ne hdvd
  have hle : UniqueFactorizationMonoid.normalizedFactors g ≤
      UniqueFactorizationMonoid.normalizedFactors s.prod :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hs_ne).mp hdvd
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s hi] at hle
  rw [← Polynomial.sum_natDegree_normalizedFactors g]
  refine Multiset.dvd_sum fun m hm ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hle hr)
  rw [Polynomial.natDegree_normalize]
  exact hd q hq

private lemma irreducible_sextic_of_mod_quad_and_cubic
    {f : ℤ[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 6)
    {p₁ p₂ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime]
    {q₁ q₂ q₃ : (ZMod p₁)[X]} {r₁ r₂ : (ZMod p₂)[X]}
    (hiq₁ : Irreducible q₁) (hiq₂ : Irreducible q₂) (hiq₃ : Irreducible q₃)
    (hdq₁ : q₁.natDegree = 2) (hdq₂ : q₂.natDegree = 2) (hdq₃ : q₃.natDegree = 2)
    (hf₁ : f.map (Int.castRingHom (ZMod p₁)) = q₁ * q₂ * q₃)
    (hir₁ : Irreducible r₁) (hir₂ : Irreducible r₂)
    (hdr₁ : r₁.natDegree = 3) (hdr₂ : r₂.natDegree = 3)
    (hf₂ : f.map (Int.castRingHom (ZMod p₂)) = r₁ * r₂) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hirr_int : Irreducible f := by
    refine ⟨Polynomial.not_isUnit_of_natDegree_pos f (by omega), fun a b hab ↦ ?_⟩
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_mon.ne_zero)
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hf_mon.leadingCoeff]
    let u : ℤˣ := (IsUnit.of_mul_eq_one b.leadingCoeff hlc).unit
    let a' : ℤ[X] := C (↑u⁻¹ : ℤ) * a
    let b' : ℤ[X] := C (↑u : ℤ) * b
    have ha'_mon : a'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact Units.inv_mul u
    have hab' : f = a' * b' := by
      dsimp only [a', b']
      calc f = (C (↑u : ℤ) * C (↑u⁻¹ : ℤ)) * (a * b) := by
            rw [← hab, ← map_mul, Units.mul_inv u, map_one, one_mul]
        _ = (C (↑u⁻¹ : ℤ) * a) * (C (↑u : ℤ) * b) := by ring
    have hb'_mon : b'.Monic := by
      have h1 : (a' * b').Monic := hab' ▸ hf_mon
      rwa [Polynomial.Monic, Polynomial.leadingCoeff_mul, ha'_mon.leadingCoeff, one_mul] at h1
    have ha'_deg_eq : a'.natDegree = a.natDegree := by
      rw [Polynomial.natDegree_mul (C_ne_zero.mpr (Units.ne_zero _)) ha_ne,
        Polynomial.natDegree_C, zero_add]
    have hsum : a'.natDegree + b'.natDegree = 6 := by
      rw [← ha'_mon.natDegree_mul hb'_mon, ← hab', hf_deg]
    have heven : 2 ∣ a'.natDegree := by
      rw [← ha'_mon.natDegree_map (Int.castRingHom (ZMod p₁))]
      refine dvd_natDegree_of_dvd_multiset_prod (q₁ ::ₘ q₂ ::ₘ {q₃}) ?_ ?_ ?_
      · intro q hq; rcases Multiset.mem_cons.mp hq with rfl | hq; · exact hiq₁
        rcases Multiset.mem_cons.mp hq with rfl | hq; · exact hiq₂
        exact Multiset.mem_singleton.mp hq ▸ hiq₃
      · intro q hq; rcases Multiset.mem_cons.mp hq with rfl | hq; · rw [hdq₁]
        rcases Multiset.mem_cons.mp hq with rfl | hq; · rw [hdq₂]
        rw [Multiset.mem_singleton.mp hq, hdq₃]
      · rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton, ← mul_assoc, ← hf₁,
          hab', Polynomial.map_mul (Int.castRingHom (ZMod p₁)) (p := a') (q := b')]
        exact dvd_mul_right _ _
    have hthree : 3 ∣ a'.natDegree := by
      rw [← ha'_mon.natDegree_map (Int.castRingHom (ZMod p₂))]
      refine dvd_natDegree_of_dvd_multiset_prod (r₁ ::ₘ {r₂}) ?_ ?_ ?_
      · intro r hr; rcases Multiset.mem_cons.mp hr with rfl | hr; · exact hir₁
        exact Multiset.mem_singleton.mp hr ▸ hir₂
      · intro r hr; rcases Multiset.mem_cons.mp hr with rfl | hr; · rw [hdr₁]
        rw [Multiset.mem_singleton.mp hr, hdr₂]
      · rw [Multiset.prod_cons, Multiset.prod_singleton, ← hf₂, hab',
          Polynomial.map_mul (Int.castRingHom (ZMod p₂)) (p := a') (q := b')]
        exact dvd_mul_right _ _
    obtain ⟨k, hk⟩ : 6 ∣ a'.natDegree :=
      (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd heven hthree
    rcases (by omega : a'.natDegree = 0 ∨ a'.natDegree = 6) with ha0 | ha6
    · left
      have ha_deg0 : a.natDegree = 0 := ha'_deg_eq.symm.trans ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0,
        show a.coeff 0 = a.leadingCoeff by rw [Polynomial.leadingCoeff, ha_deg0]]
      exact isUnit_C.mpr u.isUnit
    · right
      have hb0 : b'.natDegree = 0 := by omega
      have hb'_eq : b' = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0,
          show b'.coeff 0 = b'.leadingCoeff by rw [Polynomial.leadingCoeff, hb0],
          hb'_mon.leadingCoeff, map_one]
      exact isUnit_of_mul_isUnit_right (hb'_eq ▸ isUnit_one)
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hf_mon.isPrimitive).mp hirr_int

private lemma irreducible_of_deg_le_three {p d : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hd : q.natDegree = d) (hle : d = 2 ∨ d = 3) (hnr : ∀ x : ZMod p, q.eval x ≠ 0) :
    Irreducible q :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rcases hle with rfl | rfl <;> (rw [hd]; decide)) hnr

private noncomputable def sexticInt (a₅ a₄ a₃ a₂ a₁ a₀ : ℤ) : ℤ[X] :=
  X ^ 6 + C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

private lemma monic_sexticInt (a₅ a₄ a₃ a₂ a₁ a₀ : ℤ) :
    (sexticInt a₅ a₄ a₃ a₂ a₁ a₀).Monic := by
  have hdeg : (C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 +
      C a₁ * X + C a₀ : ℤ[X]).degree < (X ^ 6 : ℤ[X]).degree := by compute_degree!
  simpa [sexticInt, add_assoc] using (monic_X_pow 6).add_of_left hdeg

private lemma natDegree_sexticInt (a₅ a₄ a₃ a₂ a₁ a₀ : ℤ) :
    (sexticInt a₅ a₄ a₃ a₂ a₁ a₀).natDegree = 6 := by rw [sexticInt]; compute_degree!

private lemma map_sexticInt {R : Type*} [CommRing R] (φ : ℤ →+* R) (a₅ a₄ a₃ a₂ a₁ a₀ : ℤ) :
    (sexticInt a₅ a₄ a₃ a₂ a₁ a₀).map φ =
      X ^ 6 + C (φ a₅) * X ^ 5 + C (φ a₄) * X ^ 4 + C (φ a₃) * X ^ 3 +
        C (φ a₂) * X ^ 2 + C (φ a₁) * X + C (φ a₀) := by
  simp [sexticInt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma zmod_sexticInt_eq {p : ℕ} {g : ℤ[X]} (a₅ a₄ a₃ a₂ a₁ a₀ b₅ b₄ b₃ b₂ b₁ b₀ : ℤ)
    (hg : g = sexticInt b₅ b₄ b₃ b₂ b₁ b₀)
    (h : (a₅ : ZMod p) = b₅ ∧ (a₄ : ZMod p) = b₄ ∧ (a₃ : ZMod p) = b₃ ∧
      (a₂ : ZMod p) = b₂ ∧ (a₁ : ZMod p) = b₁ ∧ (a₀ : ZMod p) = b₀) :
    (sexticInt a₅ a₄ a₃ a₂ a₁ a₀).map (Int.castRingHom (ZMod p)) =
      g.map (Int.castRingHom (ZMod p)) := by
  rw [hg, map_sexticInt, map_sexticInt]
  simp only [Int.coe_castRingHom, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

private lemma zmod2_quad_irr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
  irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) (by
    intro x; simp only [eval_add, eval_pow, eval_X, eval_one]; revert x; decide)

private lemma zmod2_cubic1_irr : Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) :=
  irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
    intro x; simp only [eval_add, eval_pow, eval_X, eval_one]; revert x; decide)

private lemma zmod2_cubic2_irr : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) :=
  irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
    intro x; simp only [eval_add, eval_pow, eval_X, eval_one]; revert x; decide)

private lemma zmod5_quad_irrs :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    Irreducible (X ^ 2 + 4 * X + 1 : (ZMod 5)[X]) ∧
      Irreducible (X ^ 2 + X + 2 : (ZMod 5)[X]) ∧
      Irreducible (X ^ 2 + 3 * X + 3 : (ZMod 5)[X]) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) ?_,
    irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) ?_,
    irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) ?_⟩ <;>
    (intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
     revert x; decide)

private noncomputable def f1Pow4 : ℚ[X] :=
  X ^ 6 - 53 * X ^ 5 + 702 * X ^ 4 - 2553 * X ^ 3 + 2062 * X ^ 2 - 453 * X + 1

private noncomputable def f1Pow8 : ℚ[X] :=
  X ^ 6 - 1405 * X ^ 5 + 226310 * X ^ 4 - 3670777 * X ^ 3 + 1940230 * X ^ 2 - 201085 * X + 1

private noncomputable def gPow3 : ℚ[X] :=
  X ^ 6 - 3 * X ^ 5 + 11 * X ^ 4 + 5 * X ^ 3 + 11 * X ^ 2 - 3 * X + 1

private noncomputable def gPow5 : ℚ[X] :=
  X ^ 6 - 17 * X ^ 5 + 95 * X ^ 4 - 135 * X ^ 3 + 95 * X ^ 2 - 17 * X + 1

private lemma zmod2_prod_quad_eq :
    ((X ^ 2 + X + 1 : ℤ[X]) * (X ^ 2 + X + 1) * (X ^ 2 + X + 1)).map
      (Int.castRingHom (ZMod 2)) = (X ^ 2 + X + 1) * (X ^ 2 + X + 1) * (X ^ 2 + X + 1) := by
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one]

private lemma zmod2_prod_cubic_eq :
    ((X ^ 3 + X ^ 2 + 1 : ℤ[X]) * (X ^ 3 + X + 1)).map (Int.castRingHom (ZMod 2)) =
      (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X + 1) := by
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one]

private lemma zmod5_prod_quad_eq :
    ((X ^ 2 + 4 * X + 1 : ℤ[X]) * (X ^ 2 + X + 2) * (X ^ 2 + 3 * X + 3)).map
      (Int.castRingHom (ZMod 5)) =
      (X ^ 2 + 4 * X + 1) * (X ^ 2 + X + 2) * (X ^ 2 + 3 * X + 3) := by
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_one]

private lemma example1Base_irreducible : Irreducible example1Base := by
  have hmap : (sexticInt 3 (-2) (-9) 0 5 1).map (Int.castRingHom ℚ) = example1Base := by
    rw [map_sexticInt, example1Base_def]; simp only [map_ofNat, map_neg, map_zero, map_one]; ring
  rw [← hmap]
  have hi3a : Irreducible (X ^ 3 + 2 * X ^ 2 + 1 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      revert x; decide)
  have hi3b : Irreducible (X ^ 3 + X ^ 2 + 2 * X + 1 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      revert x; decide)
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    zmod2_quad_irr zmod2_quad_irr zmod2_quad_irr
    (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    hi3a hi3b (by compute_degree!) (by compute_degree!) ?_
  · rw [← zmod2_prod_quad_eq]
    exact zmod_sexticInt_eq 3 (-2) (-9) 0 5 1 3 6 7 6 3 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)
  · rw [← (show ((X ^ 3 + 2 * X ^ 2 + 1 : ℤ[X]) * (X ^ 3 + X ^ 2 + 2 * X + 1)).map
        (Int.castRingHom (ZMod 3)) = (X ^ 3 + 2 * X ^ 2 + 1) * (X ^ 3 + X ^ 2 + 2 * X + 1) by
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, Polynomial.map_one])]
    exact zmod_sexticInt_eq 3 (-2) (-9) 0 5 1 3 4 6 3 2 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)

private lemma f1Pow4_irreducible : Irreducible f1Pow4 := by
  have hmap : (sexticInt (-53) 702 (-2553) 2062 (-453) 1).map (Int.castRingHom ℚ) = f1Pow4 := by
    rw [map_sexticInt, f1Pow4]; simp only [map_ofNat, map_neg, map_one]; ring
  rw [← hmap]
  have hi3a : Irreducible (X ^ 3 + X ^ 2 + X + 2 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  have hi3b : Irreducible (X ^ 3 + 2 * X + 2 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    zmod2_quad_irr zmod2_quad_irr zmod2_quad_irr
    (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    hi3a hi3b (by compute_degree!) (by compute_degree!) ?_
  · rw [← zmod2_prod_quad_eq]
    exact zmod_sexticInt_eq (-53) 702 (-2553) 2062 (-453) 1 3 6 7 6 3 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)
  · rw [← (show ((X ^ 3 + X ^ 2 + X + 2 : ℤ[X]) * (X ^ 3 + 2 * X + 2)).map
        (Int.castRingHom (ZMod 3)) = (X ^ 3 + X ^ 2 + X + 2) * (X ^ 3 + 2 * X + 2) by
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat])]
    exact zmod_sexticInt_eq (-53) 702 (-2553) 2062 (-453) 1 1 3 6 4 6 4
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)

private lemma f1Pow8_irreducible : Irreducible f1Pow8 := by
  have hmap : (sexticInt (-1405) 226310 (-3670777) 1940230 (-201085) 1).map
      (Int.castRingHom ℚ) = f1Pow8 := by
    rw [map_sexticInt, f1Pow8]; simp only [map_ofNat, map_neg, map_one]; ring
  rw [← hmap]
  have hi3a : Irreducible (X ^ 3 + X ^ 2 + 2 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  have hi3b : Irreducible (X ^ 3 + X ^ 2 + X + 2 : (ZMod 3)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inr rfl) (by
      intro x; simp only [eval_add, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    zmod2_quad_irr zmod2_quad_irr zmod2_quad_irr
    (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    hi3a hi3b (by compute_degree!) (by compute_degree!) ?_
  · rw [← zmod2_prod_quad_eq]
    exact zmod_sexticInt_eq (-1405) 226310 (-3670777) 1940230 (-201085) 1 3 6 7 6 3 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)
  · rw [← (show ((X ^ 3 + X ^ 2 + 2 : ℤ[X]) * (X ^ 3 + X ^ 2 + X + 2)).map
        (Int.castRingHom (ZMod 3)) = (X ^ 3 + X ^ 2 + 2) * (X ^ 3 + X ^ 2 + X + 2) by
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat])]
    exact zmod_sexticInt_eq (-1405) 226310 (-3670777) 1940230 (-201085) 1 2 2 5 4 2 4
      (by rw [sexticInt]; simp only [map_ofNat]; ring) (by decide)

private lemma example2Base_irreducible : Irreducible example2Base := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmap : (sexticInt 3 5 5 5 3 1).map (Int.castRingHom ℚ) = example2Base := by
    rw [map_sexticInt, example2Base_def]; simp only [map_ofNat, map_one]
  rw [← hmap]
  obtain ⟨hi5a, hi5b, hi5c⟩ := zmod5_quad_irrs
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    hi5a hi5b hi5c (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    zmod2_cubic1_irr zmod2_cubic2_irr (by compute_degree!) (by compute_degree!) ?_
  · rw [← zmod5_prod_quad_eq]
    exact zmod_sexticInt_eq 3 5 5 5 3 1 8 25 45 50 33 6
      (by rw [sexticInt]; simp only [map_ofNat]; ring) (by decide)
  · rw [← zmod2_prod_cubic_eq]
    exact zmod_sexticInt_eq 3 5 5 5 3 1 1 1 3 1 1 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)

private lemma gPow3_irreducible : Irreducible gPow3 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmap : (sexticInt (-3) 11 5 11 (-3) 1).map (Int.castRingHom ℚ) = gPow3 := by
    rw [map_sexticInt, gPow3]; simp only [map_ofNat, map_neg, map_one]; ring
  rw [← hmap]
  have hi7a : Irreducible (X ^ 2 + 4 * X + 1 : (ZMod 7)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      revert x; decide)
  have hi7b : Irreducible (X ^ 2 + 3 * X + 6 : (ZMod 7)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  have hi7c : Irreducible (X ^ 2 + 4 * X + 6 : (ZMod 7)[X]) :=
    irreducible_of_deg_le_three (by compute_degree!) (Or.inl rfl) (by
      intro x; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; revert x; decide)
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    hi7a hi7b hi7c (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    zmod2_cubic1_irr zmod2_cubic2_irr (by compute_degree!) (by compute_degree!) ?_
  · rw [← (show ((X ^ 2 + 4 * X + 1 : ℤ[X]) * (X ^ 2 + 3 * X + 6) * (X ^ 2 + 4 * X + 6)).map
        (Int.castRingHom (ZMod 7)) =
        (X ^ 2 + 4 * X + 1) * (X ^ 2 + 3 * X + 6) * (X ^ 2 + 4 * X + 6) by
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat, Polynomial.map_one])]
    exact zmod_sexticInt_eq (-3) 11 5 11 (-3) 1 11 53 145 228 186 36
      (by rw [sexticInt]; simp only [map_ofNat]; ring) (by decide)
  · rw [← zmod2_prod_cubic_eq]
    exact zmod_sexticInt_eq (-3) 11 5 11 (-3) 1 1 1 3 1 1 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)

private lemma gPow5_irreducible : Irreducible gPow5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmap : (sexticInt (-17) 95 (-135) 95 (-17) 1).map (Int.castRingHom ℚ) = gPow5 := by
    rw [map_sexticInt, gPow5]; simp only [map_ofNat, map_neg, map_one]; ring
  rw [← hmap]
  obtain ⟨hi5a, hi5b, hi5c⟩ := zmod5_quad_irrs
  refine irreducible_sextic_of_mod_quad_and_cubic (monic_sexticInt ..) (natDegree_sexticInt ..)
    hi5a hi5b hi5c (by compute_degree!) (by compute_degree!) (by compute_degree!) ?_
    zmod2_cubic1_irr zmod2_cubic2_irr (by compute_degree!) (by compute_degree!) ?_
  · rw [← zmod5_prod_quad_eq]
    exact zmod_sexticInt_eq (-17) 95 (-135) 95 (-17) 1 8 25 45 50 33 6
      (by rw [sexticInt]; simp only [map_ofNat]; ring) (by decide)
  · rw [← zmod2_prod_cubic_eq]
    exact zmod_sexticInt_eq (-17) 95 (-135) 95 (-17) 1 1 1 3 1 1 1
      (by rw [sexticInt]; simp only [map_ofNat, map_one]; ring) (by decide)

end SexticIrreducibility

section S3GaloisCriterion

private def perm3Rot : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def perm3Refl : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def perm3OfIdx : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => perm3Rot | 2 => perm3Rot ^ 2
  | 3 => perm3Refl | 4 => perm3Rot * perm3Refl | 5 => perm3Rot ^ 2 * perm3Refl

private lemma perm3OfIdx_bijective : Function.Bijective perm3OfIdx :=
  (Fintype.bijective_iff_injective_and_card perm3OfIdx).mpr ⟨by decide, by decide⟩

private def perm3MulOp : Fin 6 → Fin 6 → Fin 6
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 3 | 2, 5 => 4
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0

private lemma perm3OfIdx_mul : ∀ i j : Fin 6,
    perm3OfIdx i * perm3OfIdx j = perm3OfIdx (perm3MulOp i j) := by decide

private def g3El {G : Type*} [Group G] (σ τ : G) : Fin 6 → G
  | 0 => 1 | 1 => σ | 2 => σ ^ 2 | 3 => τ | 4 => σ * τ | 5 => σ ^ 2 * τ

private lemma s3_elem_mul_eq {G : Type*} [Group G] (σ τ : G)
    (hσ3 : σ ^ 3 = 1) (hτ2 : τ ^ 2 = 1) (hrel : τ * σ * τ = σ ^ 2) :
    ∀ i j : Fin 6, g3El σ τ i * g3El σ τ j = g3El σ τ (perm3MulOp i j) := by
  have hτσ : τ * σ = σ ^ 2 * τ := by
    calc τ * σ = (τ * σ * τ) * τ := by rw [mul_assoc, ← sq, hτ2, mul_one]
      _ = σ ^ 2 * τ := by rw [hrel]
  have hτσ2 : τ * σ ^ 2 = σ * τ := by
    calc τ * σ ^ 2 = (τ * σ) * σ := by rw [sq (a := σ), mul_assoc]
      _ = σ ^ 2 * τ * σ := by rw [hτσ]
      _ = σ ^ 2 * (σ ^ 2 * τ) := by rw [mul_assoc, hτσ]
      _ = σ ^ 3 * (σ * τ) := by group
      _ = σ * τ := by rw [hσ3, one_mul]
  have hs12 : σ * σ ^ 2 = 1 := (by group : σ * σ ^ 2 = σ ^ 3).trans hσ3
  have hs21 : σ ^ 2 * σ = 1 := (by group : σ ^ 2 * σ = σ ^ 3).trans hσ3
  have hs22 : σ ^ 2 * σ ^ 2 = σ :=
    (by group : σ ^ 2 * σ ^ 2 = σ ^ 3 * σ).trans (by rw [hσ3, one_mul])
  have htt : τ * τ = 1 := (sq τ).symm.trans hτ2
  intro i j
  fin_cases i
  · fin_cases j <;> exact one_mul _
  · fin_cases j
    · exact mul_one σ
    · exact (sq σ).symm
    · exact hs12
    · rfl
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, ← sq]
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, hs12, one_mul]
  · fin_cases j
    · exact mul_one (σ ^ 2)
    · exact hs21
    · exact hs22
    · rfl
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, hs21, one_mul]
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, hs22]
  · fin_cases j
    · exact mul_one τ
    · exact hτσ
    · exact hτσ2
    · exact htt
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, hτσ, mul_assoc, htt, mul_one]
    · dsimp only [g3El, perm3MulOp]; rw [← mul_assoc, hτσ2, mul_assoc, htt, mul_one]
  · fin_cases j
    · exact mul_one (σ * τ)
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, hτσ, ← mul_assoc, hs12, one_mul]
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, hτσ2, ← mul_assoc, ← sq]
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, htt, mul_one]
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc σ τ (σ * τ), ← mul_assoc τ σ τ, hrel, hs12]
    · dsimp only [g3El, perm3MulOp]
      rw [mul_assoc σ τ (σ ^ 2 * τ), ← mul_assoc τ (σ ^ 2) τ, hτσ2, mul_assoc σ τ τ, htt, mul_one,
        ← sq]
  · fin_cases j
    · exact mul_one (σ ^ 2 * τ)
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, hτσ, ← mul_assoc, hs22]
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, hτσ2, ← mul_assoc, hs21, one_mul]
    · dsimp only [g3El, perm3MulOp]; rw [mul_assoc, htt, mul_one]
    · dsimp only [g3El, perm3MulOp]
      rw [mul_assoc (σ ^ 2) τ (σ * τ), ← mul_assoc τ σ τ, hrel, hs22]
    · dsimp only [g3El, perm3MulOp]
      rw [mul_assoc (σ ^ 2) τ (σ ^ 2 * τ), ← mul_assoc τ (σ ^ 2) τ, hτσ2, mul_assoc σ τ τ, htt,
        mul_one, hs21]

private lemma perm3_normal_subgroups (N : Subgroup (Equiv.Perm (Fin 3))) [hN : N.Normal] :
    N = ⊥ ∨ N = Subgroup.zpowers perm3Rot ∨ N = ⊤ := by
  classical
  have h1 : perm3Rot ∈ N → perm3Rot ^ 2 ∈ N := fun h ↦ pow_mem h 2
  have h2 : perm3Rot ^ 2 ∈ N → perm3Rot ∈ N := fun h ↦
    (by decide : (perm3Rot ^ 2) ^ 2 = perm3Rot) ▸ pow_mem h 2
  by_cases hrefl : ∃ i : Fin 6, i ∈ ({3, 4, 5} : Set (Fin 6)) ∧ perm3OfIdx i ∈ N
  · right; right; rw [eq_top_iff]; intro x _
    obtain ⟨i, hi_set, hiN⟩ := hrefl
    have hgen : ∀ i : Fin 6, i ∈ ({3, 4, 5} : Set (Fin 6)) →
        ∃ y : Equiv.Perm (Fin 3),
          ((y * perm3OfIdx i * y⁻¹) * perm3OfIdx i = perm3Rot ∨
            (y * perm3OfIdx i * y⁻¹) * perm3OfIdx i = perm3Rot ^ 2) ∧
          (perm3OfIdx i = perm3Refl ∨ perm3Rot * perm3OfIdx i = perm3Refl ∨
            perm3Rot ^ 2 * perm3OfIdx i = perm3Refl) := by decide
    obtain ⟨y, hy_rot, hy_refl⟩ := hgen i hi_set
    have hprod : (y * perm3OfIdx i * y⁻¹) * perm3OfIdx i ∈ N :=
      mul_mem (hN.conj_mem _ hiN y) hiN
    have hrot_mem : perm3Rot ∈ N := by
      rcases hy_rot with h | h
      · exact h ▸ hprod
      · exact h2 (h ▸ hprod)
    have hrefl_mem : perm3Refl ∈ N := by
      rcases hy_refl with h | h | h
      · exact h ▸ hiN
      · exact h ▸ mul_mem hrot_mem hiN
      · exact h ▸ mul_mem (h1 hrot_mem) hiN
    obtain ⟨j, rfl⟩ := perm3OfIdx_bijective.2 x
    fin_cases j
    · exact one_mem N
    · exact hrot_mem
    · exact h1 hrot_mem
    · exact hrefl_mem
    · exact mul_mem hrot_mem hrefl_mem
    · exact mul_mem (h1 hrot_mem) hrefl_mem
  · push Not at hrefl
    by_cases hrot : perm3Rot ∈ N
    · right; left
      refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hrot)
      obtain ⟨j, rfl⟩ := perm3OfIdx_bijective.2 x
      fin_cases j
      · exact one_mem _
      · exact Subgroup.mem_zpowers perm3Rot
      · exact pow_mem (Subgroup.mem_zpowers perm3Rot) 2
      · exact (hrefl 3 (by decide) hx).elim
      · exact (hrefl 4 (by decide) hx).elim
      · exact (hrefl 5 (by decide) hx).elim
    · left; rw [eq_bot_iff]; intro x hx
      obtain ⟨j, rfl⟩ := perm3OfIdx_bijective.2 x
      fin_cases j
      · rfl
      · exact (hrot hx).elim
      · exact (hrot (h2 hx)).elim
      · exact (hrefl 3 (by decide) hx).elim
      · exact (hrefl 4 (by decide) hx).elim
      · exact (hrefl 5 (by decide) hx).elim

private lemma not_isMulCommutative_perm3 : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun h ↦
  (by decide : perm3Rot * perm3Refl ≠ perm3Refl * perm3Rot) (h.is_comm.comm perm3Rot perm3Refl)

private lemma s3_galois_and_disjoint_of_polynomials
    {f s s₂ w : ℚ[X]} {D : ℤ}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = 6) (hf_irr : Irreducible f)
    (hs_dvd : f ∣ f.comp s) (ht_dvd : f ∣ f.comp (-X - 1))
    (hs2_dvd : f ∣ s.comp s - s₂) (hs3_dvd : f ∣ s₂.comp s - X)
    (htst_dvd : f ∣ -s.comp (-X - 1) - 1 - s₂) (hs_ne : ¬ (f ∣ s - X))
    (hw_sq : f ∣ w ^ 2 - C (D : ℚ)) (hw_s : f ∣ w.comp s - w) :
    IsGaloisPolynomial f ∧
      Nonempty (f.Gal ≃* Equiv.Perm (Fin 3)) ∧
      ∀ {α : ℂ}, aeval α f = 0 →
        ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L],
          (¬ ∃ y ∈ L, y ^ 2 = (D : ℂ)) → (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint L := by
  let : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  have hfinK : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis hf_irr.ne_zero).finite
  have hrankK : Module.finrank ℚ K = 6 := by
    rw [(AdjoinRoot.powerBasis hf_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  let r : K := AdjoinRoot.root f
  have hmk_eq_zero : ∀ {p : ℚ[X]}, AdjoinRoot.mk f p = 0 ↔ f ∣ p := fun {_} ↦ AdjoinRoot.mk_eq_zero
  have haeval_r : ∀ p : ℚ[X], aeval r p = AdjoinRoot.mk f p := AdjoinRoot.aeval_eq
  have haeval_comp : ∀ p q : ℚ[X], aeval (aeval r q) p = AdjoinRoot.mk f (p.comp q) := fun p q ↦ by
    rw [← Polynomial.aeval_comp, haeval_r]
  have hs_root : aeval (aeval r s) f = 0 := (haeval_comp f s).trans (hmk_eq_zero.mpr hs_dvd)
  have ht_root : aeval (aeval r (-X - 1 : ℚ[X])) f = 0 :=
    (haeval_comp f (-X - 1)).trans (hmk_eq_zero.mpr ht_dvd)
  let σHom : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) (aeval r s) hs_root
  let τHom : K →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) (aeval r (-X - 1 : ℚ[X])) ht_root
  have hσ_r : σHom r = aeval r s := AdjoinRoot.liftAlgHom_root f _ _ _
  have hτ_r : τHom r = aeval r (-X - 1 : ℚ[X]) := AdjoinRoot.liftAlgHom_root f _ _ _
  have hσ_aeval : ∀ p : ℚ[X], σHom (aeval r p) = aeval r (p.comp s) := fun p ↦ by
    rw [← Polynomial.aeval_algHom_apply σHom r p, hσ_r, Polynomial.aeval_comp]
  have hτ_aeval : ∀ p : ℚ[X], τHom (aeval r p) = aeval r (p.comp (-X - 1)) := fun p ↦ by
    rw [← Polynomial.aeval_algHom_apply τHom r p, hτ_r, Polynomial.aeval_comp]
  have hσ2_r : σHom (σHom r) = aeval r s₂ := by
    rw [hσ_r, hσ_aeval, haeval_r, haeval_r]
    exact sub_eq_zero.mp (by rw [← map_sub, hmk_eq_zero]; exact hs2_dvd)
  have hσ3_r : σHom (σHom (σHom r)) = r := by
    rw [hσ2_r, hσ_aeval, haeval_r]
    have h0 : AdjoinRoot.mk f (s₂.comp s - X) = 0 := hmk_eq_zero.mpr hs3_dvd
    rwa [map_sub, AdjoinRoot.mk_X, sub_eq_zero] at h0
  have hτ2_r : τHom (τHom r) = r := by
    rw [hτ_r, hτ_aeval, show (-X - 1 : ℚ[X]).comp (-X - 1) = X by
      simp only [sub_comp, neg_comp, X_comp, one_comp]; ring, aeval_X]
  let σ : Gal(K/ℚ) := AlgEquiv.ofBijective σHom ⟨σHom.injective, fun x ↦ ⟨σHom (σHom x),
    AlgHom.congr_fun (AdjoinRoot.algHom_ext
      (show (σHom.comp (σHom.comp σHom)) r = AlgHom.id ℚ K r from hσ3_r)) x⟩⟩
  let τ : Gal(K/ℚ) := AlgEquiv.ofBijective τHom ⟨τHom.injective, fun x ↦ ⟨τHom x,
    AlgHom.congr_fun (AdjoinRoot.algHom_ext
      (show (τHom.comp τHom) r = AlgHom.id ℚ K r from hτ2_r)) x⟩⟩
  have hσ3 : σ ^ 3 = 1 :=
    AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext (show σ (σ (σ r)) = r from hσ3_r))
  have hτ2 : τ ^ 2 = 1 :=
    AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext (show τ (τ r) = r from hτ2_r))
  have hrel : τ * σ * τ = σ ^ 2 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    change τHom (σHom (τHom r)) = σHom (σHom r)
    rw [hτ_r, hσ_aeval, hτ_aeval, hσ2_r, haeval_r, haeval_r,
      show ((-X - 1 : ℚ[X]).comp s).comp (-X - 1) = -s.comp (-X - 1) - 1 by
        simp only [neg_comp, sub_comp, X_comp, one_comp]]
    exact sub_eq_zero.mp (by rw [← map_sub, hmk_eq_zero]; exact htst_dvd)
  let gIdx : Fin 6 → Gal(K/ℚ) := g3El σ τ
  have hg_mul : ∀ i j : Fin 6, gIdx i * gIdx j = gIdx (perm3MulOp i j) :=
    s3_elem_mul_eq σ τ hσ3 hτ2 hrel
  have hσ_ne_one : σ ≠ 1 := fun h1 ↦ hs_ne (by
    rw [← hmk_eq_zero, map_sub, AdjoinRoot.mk_X, ← haeval_r, ← show σ r = aeval r s from hσ_r, h1]
    exact sub_self r)
  have hg_inj : Function.Injective gIdx := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, perm3MulOp k j = 0 :=
      (show ∀ b : Fin 6, ∃ k : Fin 6, perm3MulOp k b = 0 by decide) j
    have hmul_eq : gIdx (perm3MulOp k i) = 1 := by
      rw [← hg_mul k i, hij, hg_mul k j, hk]; rfl
    have hki_ne : perm3MulOp k i ≠ 0 := fun h0 ↦ hne
      ((show ∀ k a b : Fin 6, perm3MulOp k a = perm3MulOp k b → a = b by decide) k i j
        (h0.trans hk.symm))
    revert hmul_eq hki_ne
    generalize perm3MulOp k i = m
    intro hmul_eq hki_ne
    have hconj : ∀ m : Fin 6, m ≠ 0 → m ≠ 1 → m ≠ 2 →
        perm3MulOp m (perm3MulOp 1 m) = 2 := by decide
    rcases (show ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2) by decide) m with
      rfl | rfl | rfl | ⟨hm0, hm1, hm2⟩
    · exact hki_ne rfl
    · exact hσ_ne_one hmul_eq
    · exact hσ_ne_one ((by group : σ = (σ ^ 2) ^ 2 * (σ ^ 3)⁻¹).trans
        (by rw [show σ ^ 2 = 1 from hmul_eq, hσ3]; simp))
    · have hc : σ ^ 2 = σ := by
        calc σ ^ 2 = gIdx (perm3MulOp m (perm3MulOp 1 m)) := by
              rw [hconj m hm0 hm1 hm2]; rfl
          _ = gIdx m * (gIdx 1 * gIdx m) := by rw [← hg_mul, ← hg_mul]
          _ = σ := by rw [hmul_eq, one_mul, mul_one]; rfl
      exact hσ_ne_one (mul_left_cancel (hc.trans (mul_one σ).symm))
  have hcard_gal : Nat.card Gal(K/ℚ) = 6 := by
    have hle : Nat.card Gal(K/ℚ) ≤ 6 := by
      rw [Nat.card_eq_fintype_card, ← hrankK]; exact AlgEquiv.card_le
    have hge : 6 ≤ Nat.card Gal(K/ℚ) := by
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective gIdx hg_inj
    omega
  have hg_bij : Function.Bijective gIdx :=
    (Fintype.bijective_iff_injective_and_card gIdx).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard_gal]⟩
  let eIdxPerm : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective perm3OfIdx perm3OfIdx_bijective
  let ePermGal : Equiv.Perm (Fin 3) ≃* Gal(K/ℚ) :=
    { toEquiv := eIdxPerm.symm.trans (Equiv.ofBijective gIdx hg_bij)
      map_mul' := fun x y ↦ by
        obtain ⟨i, rfl⟩ := eIdxPerm.surjective x
        obtain ⟨j, rfl⟩ := eIdxPerm.surjective y
        change gIdx (eIdxPerm.symm (perm3OfIdx i * perm3OfIdx j)) =
          gIdx (eIdxPerm.symm (eIdxPerm i)) * gIdx (eIdxPerm.symm (eIdxPerm j))
        rw [perm3OfIdx_mul, eIdxPerm.symm_apply_apply, eIdxPerm.symm_apply_apply]
        change gIdx (eIdxPerm.symm (eIdxPerm (perm3MulOp i j))) = gIdx i * gIdx j
        rw [eIdxPerm.symm_apply_apply, hg_mul] }
  have hgalK : IsGalois ℚ K :=
    IsGalois.of_card_aut_eq_finrank (F := ℚ) (E := K) (hcard_gal.trans hrankK.symm)
  have hmin_r : minpoly ℚ r = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr ((haeval_r f).trans AdjoinRoot.mk_self) hf_mon).symm
  have hsplitK : f.IsSplittingField ℚ K := by
    have hmap_eq : (minpoly ℚ r).map (algebraMap ℚ K) = f.map (algebraMap ℚ K) :=
      congrArg (Polynomial.map (algebraMap ℚ K)) hmin_r
    refine ⟨hmap_eq ▸ hgalK.to_normal.splits r, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hr_mem : r ∈ f.rootSet K := by
      rw [mem_rootSet_of_ne hf_irr.ne_zero, haeval_r, AdjoinRoot.mk_self]
    apply Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hr_mem)
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact Algebra.adjoin_singleton_eq_range_aeval ℚ r ▸ ⟨p, haeval_r p⟩
  have hf_galPoly : IsGaloisPolynomial f := by rw [isGaloisPolynomial_def]; exact ⟨hf_irr, hsplitK⟩
  refine ⟨hf_galPoly,
    ⟨(AlgEquiv.autCongr (Polynomial.IsSplittingField.algEquiv K f)).symm.trans ePermGal.symm⟩, ?_⟩
  intro α hα L _ _ hno_sq
  have hgalα : IsGalois ℚ ℚ⟮α⟯ :=
    (isGaloisPolynomial_iff_isGalois_of_root hf_irr hα).mp hf_galPoly
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional ⟨f, hf_mon, hα⟩
  rw [IntermediateField.LinearDisjoint.iff_inf_eq_bot]
  let αSub : ℚ⟮α⟯ := ⟨α, mem_adjoin_simple_self ℚ α⟩
  have hαSub_root : aeval αSub f = 0 := Subtype.ext
    (by simpa [αSub] using (Polynomial.aeval_algHom_apply ℚ⟮α⟯.val αSub f).symm.trans hα)
  let ιK : K →ₐ[ℚ] ℚ⟮α⟯ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℚ⟮α⟯) αSub hαSub_root
  have hιK_surj : Function.Surjective ιK := fun x ↦ by
    have hsub : (ℚ⟮α⟯ : IntermediateField ℚ ℂ) ≤ ιK.fieldRange.map ℚ⟮α⟯.val :=
      adjoin_simple_le_iff.mpr ⟨αSub, ⟨r, AdjoinRoot.liftAlgHom_root f _ _ _⟩, rfl⟩
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := hsub x.2
    exact ⟨z, hz.trans (Subtype.ext hy)⟩
  let eKα : K ≃ₐ[ℚ] ℚ⟮α⟯ := AlgEquiv.ofBijective ιK ⟨ιK.injective, hιK_surj⟩
  let ePermα : Equiv.Perm (Fin 3) ≃* Gal(ℚ⟮α⟯/ℚ) := ePermGal.trans (AlgEquiv.autCongr eKα)
  set M : IntermediateField ℚ ℂ := (ℚ⟮α⟯ : IntermediateField ℚ ℂ) ⊓ L
  have hMab : IsAbelianGalois ℚ M :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion (inf_le_right : M ≤ L))
  have hMcomm : IsMulCommutative Gal(M/ℚ) := inferInstance
  let ιM : M →ₐ[ℚ] ℚ⟮α⟯ := IntermediateField.inclusion (inf_le_left : M ≤ ℚ⟮α⟯)
  let M' : IntermediateField ℚ ℚ⟮α⟯ := ιM.fieldRange
  let eMM' : M ≃ₐ[ℚ] M' := AlgEquiv.ofInjectiveField ιM
  have hM'gal : IsGalois ℚ M' := IsGalois.of_algEquiv eMM'
  have : Normal ℚ M' := hM'gal.to_normal
  have hM'comm : IsMulCommutative Gal(M'/ℚ) := ⟨⟨fun a b ↦ by
    have hc := congrArg eMM'.autCongr
      (hMcomm.is_comm.comm (eMM'.autCongr.symm a) (eMM'.autCongr.symm b))
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hc⟩⟩
  let φ : Gal(ℚ⟮α⟯/ℚ) →* Gal(M'/ℚ) := AlgEquiv.restrictNormalHom (K₁ := ℚ⟮α⟯) M'
  let ψ : Equiv.Perm (Fin 3) →* Gal(M'/ℚ) := φ.comp ePermα.toMonoidHom
  have hψ_surj : Function.Surjective ψ :=
    (AlgEquiv.restrictNormalHom_surjective (E := ℚ⟮α⟯) (K₁ := M')).comp ePermα.surjective
  rcases perm3_normal_subgroups ψ.ker with hbot | hrot | htop
  · exfalso
    have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    exact not_isMulCommutative_perm3
      ⟨⟨fun a b ↦ hinj (by rw [map_mul, map_mul, hM'comm.is_comm.comm])⟩⟩
  · exfalso
    let wK : K := aeval r w
    have hwK_sq : wK ^ 2 = algebraMap ℚ K (D : ℚ) := by
      dsimp only [wK]; rw [haeval_r, ← map_pow]
      have h0 : AdjoinRoot.mk f (w ^ 2 - C (D : ℚ)) = 0 := hmk_eq_zero.mpr hw_sq
      rw [map_sub, sub_eq_zero] at h0
      exact h0.trans (AdjoinRoot.mk_C (D : ℚ))
    have hσ_wK : σ wK = wK := by
      change σHom (aeval r w) = aeval r w
      rw [hσ_aeval, haeval_r, haeval_r]
      exact sub_eq_zero.mp (by rw [← map_sub, hmk_eq_zero]; exact hw_s)
    let wα : ℚ⟮α⟯ := eKα wK
    have hwα_fix : ePermα perm3Rot wα = wα := by
      have hrot_eq : ePermGal perm3Rot = σ := by
        change gIdx (eIdxPerm.symm perm3Rot) = σ
        rw [show eIdxPerm.symm perm3Rot = 1 from
          eIdxPerm.injective (by rw [eIdxPerm.apply_symm_apply]; rfl)]; rfl
      change eKα (ePermGal perm3Rot (eKα.symm (eKα wK))) = eKα wK
      rw [eKα.symm_apply_apply, hrot_eq, hσ_wK]
    have hwα_mem_M' : wα ∈ M' := by
      rw [← IsGalois.fixedField_fixingSubgroup M', IntermediateField.mem_fixedField_iff]
      intro g hg
      have hφg : φ g = 1 := AlgEquiv.ext fun x ↦ Subtype.ext
        ((AlgEquiv.restrictNormal_commutes g M' x).trans
          ((M'.mem_fixingSubgroup_iff g).mp hg x.1 x.2))
      obtain ⟨x, rfl⟩ := ePermα.surjective g
      have hx : x ∈ ψ.ker := MonoidHom.mem_ker.mpr hφg
      rw [hrot, Subgroup.mem_zpowers_iff] at hx
      obtain ⟨n, rfl⟩ := hx
      rw [map_zpow]
      have hind : ∀ k : ℕ, ((ePermα perm3Rot) ^ k) wα = wα := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hwα_fix, ih]
      cases n with
      | ofNat k => exact hind k
      | negSucc k =>
        have hinv := congrArg ((ePermα perm3Rot) ^ (k + 1)).symm (hind (k + 1))
        rw [AlgEquiv.symm_apply_apply] at hinv
        exact zpow_negSucc (ePermα perm3Rot) k ▸ hinv.symm
    obtain ⟨wM, hwM⟩ := hwα_mem_M'
    apply hno_sq ⟨(wα : ℂ), (congrArg Subtype.val hwM) ▸ (inf_le_right : M ≤ L) wM.2, ?_⟩
    have hsq_sub : wα ^ 2 = algebraMap ℚ ℚ⟮α⟯ (D : ℚ) := by
      dsimp only [wα]; rw [← map_pow, hwK_sq, AlgEquiv.commutes]
    simpa using congrArg (Subtype.val : ℚ⟮α⟯ → ℂ) hsq_sub
  · have hsub : Subsingleton Gal(M'/ℚ) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := hψ_surj a; obtain ⟨y, rfl⟩ := hψ_surj b
      rw [MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top x),
        MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top y)]⟩
    have : FiniteDimensional ℚ M' := Module.Finite.of_injective M'.val.toLinearMap M'.val.injective
    have hrankM : Module.finrank ℚ M = 1 := by
      rw [eMM'.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank, Nat.card_unique]
    exact IntermediateField.finrank_eq_one_iff.mp hrankM

end S3GaloisCriterion

section BasePolynomials

private lemma example1Base_monic : example1Base.Monic := by
  have hdeg : (3 * X ^ 5 - 2 * X ^ 4 - 9 * X ^ 3 + 5 * X + 1 : ℚ[X]).degree <
      (X ^ 6 : ℚ[X]).degree := by compute_degree!
  rw [example1Base_def]; convert (monic_X_pow 6).add_of_left hdeg using 1; ring

private lemma example1Base_natDegree : example1Base.natDegree = 6 := by
  rw [example1Base_def]; compute_degree!

private lemma example2Base_monic : example2Base.Monic := by
  have hdeg : (3 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1 : ℚ[X]).degree <
      (X ^ 6 : ℚ[X]).degree := by compute_degree!
  rw [example2Base_def]; convert (monic_X_pow 6).add_of_left hdeg using 1; ring

private lemma example2Base_natDegree : example2Base.natDegree = 6 := by
  rw [example2Base_def]; compute_degree!

private lemma example1Base_s3_props :
    IsGaloisPolynomial example1Base ∧
      Nonempty (example1Base.Gal ≃* Equiv.Perm (Fin 3)) ∧
      ∀ {α : ℂ}, aeval α example1Base = 0 →
        ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L],
          (¬ ∃ y ∈ L, y ^ 2 = (37 : ℂ)) → (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint L := by
  let s : ℚ[X] := -X ^ 5 - 3 * X ^ 4 + 2 * X ^ 3 + 8 * X ^ 2 - X - 3
  let s₂ : ℚ[X] := -X ^ 5 - 2 * X ^ 4 + 4 * X ^ 3 + 6 * X ^ 2 - 4 * X - 3
  let w : ℚ[X] := -4 * X ^ 5 - 10 * X ^ 4 + 12 * X ^ 3 + 28 * X ^ 2 - 8 * X - 9
  refine s3_galois_and_disjoint_of_polynomials
    (s := s) (s₂ := s₂) (w := w) (D := 37)
    example1Base_monic example1Base_natDegree example1Base_irreducible
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨X ^ 24 + 15 * X ^ 23 + 80 * X ^ 22 + 111 * X ^ 21 - 557 * X ^ 20 - 2189 * X ^ 19 -
      210 * X ^ 18 + 10888 * X ^ 17 + 12631 * X ^ 16 - 25285 * X ^ 15 - 51678 * X ^ 14 +
      27582 * X ^ 13 + 105350 * X ^ 12 - 5138 * X ^ 11 - 126636 * X ^ 10 - 18670 * X ^ 9 +
      93520 * X ^ 8 + 18795 * X ^ 7 - 41923 * X ^ 6 - 7346 * X ^ 5 + 10747 * X ^ 4 +
      1240 * X ^ 3 - 1392 * X ^ 2 - 70 * X + 67, ?_⟩
    rw [example1Base_def]
    simp only [s, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  · refine ⟨1, ?_⟩; rw [example1Base_def]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  · refine ⟨X ^ 19 + 12 * X ^ 18 + 46 * X ^ 17 + 5 * X ^ 16 - 385 * X ^ 15 - 671 * X ^ 14 +
      991 * X ^ 13 + 3350 * X ^ 12 - 435 * X ^ 11 - 7526 * X ^ 10 - 2148 * X ^ 9 +
      9171 * X ^ 8 + 3718 * X ^ 7 - 6303 * X ^ 6 - 2197 * X ^ 5 + 2331 * X ^ 4 +
      472 * X ^ 3 - 391 * X ^ 2 - 25 * X + 21, ?_⟩
    rw [example1Base_def]
    simp only [s, s₂, add_comp, sub_comp, neg_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · refine ⟨X ^ 19 + 12 * X ^ 18 + 46 * X ^ 17 + 5 * X ^ 16 - 385 * X ^ 15 - 670 * X ^ 14 +
      1000 * X ^ 13 + 3371 * X ^ 12 - 467 * X ^ 11 - 7702 * X ^ 10 - 2198 * X ^ 9 +
      9665 * X ^ 8 + 4068 * X ^ 7 - 6960 * X ^ 6 - 2698 * X ^ 5 + 2780 * X ^ 4 +
      712 * X ^ 3 - 536 * X ^ 2 - 60 * X + 36, ?_⟩
    rw [example1Base_def]
    simp only [s, s₂, add_comp, sub_comp, neg_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · refine ⟨0, ?_⟩
    simp only [s, s₂, add_comp, sub_comp, neg_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · intro hdvd
    have hdeg5 : (s - X).natDegree = 5 := by dsimp only [s]; compute_degree!
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg5; omega)
    rw [example1Base_natDegree, hdeg5] at hle; omega
  · refine ⟨16 * X ^ 4 + 32 * X ^ 3 - 60 * X ^ 2 - 76 * X + 44, ?_⟩
    rw [example1Base_def]; simp only [w, map_intCast]; norm_num; ring
  · refine ⟨4 * X ^ 19 + 48 * X ^ 18 + 184 * X ^ 17 + 20 * X ^ 16 - 1540 * X ^ 15 -
      2682 * X ^ 14 + 3982 * X ^ 13 + 13442 * X ^ 12 - 1804 * X ^ 11 - 30456 * X ^ 10 -
      8692 * X ^ 9 + 37672 * X ^ 8 + 15572 * X ^ 7 - 26526 * X ^ 6 - 9790 * X ^ 5 +
      10222 * X ^ 4 + 2368 * X ^ 3 - 1854 * X ^ 2 - 170 * X + 114, ?_⟩
    rw [example1Base_def]
    simp only [s, w, add_comp, sub_comp, neg_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring

private lemma example2Base_s3_props :
    IsGaloisPolynomial example2Base ∧
      Nonempty (example2Base.Gal ≃* Equiv.Perm (Fin 3)) ∧
      ∀ {α : ℂ}, aeval α example2Base = 0 →
        ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L],
          (¬ ∃ y ∈ L, y ^ 2 = ((-23 : ℤ) : ℂ)) →
            (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint L := by
  let s : ℚ[X] := X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 5 * X ^ 2 + 5 * X + 2
  let s₂ : ℚ[X] := X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X
  let w : ℚ[X] := 4 * X ^ 5 + 10 * X ^ 4 + 16 * X ^ 3 + 14 * X ^ 2 + 18 * X + 7
  refine s3_galois_and_disjoint_of_polynomials
    (s := s) (s₂ := s₂) (w := w) (D := -23)
    example2Base_monic example2Base_natDegree example2Base_irreducible
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨X ^ 24 + 15 * X ^ 23 + 115 * X ^ 22 + 595 * X ^ 21 + 2330 * X ^ 20 +
      7355 * X ^ 19 + 19468 * X ^ 18 + 44351 * X ^ 17 + 88522 * X ^ 16 + 156719 * X ^ 15 +
      248233 * X ^ 14 + 353847 * X ^ 13 + 455598 * X ^ 12 + 530804 * X ^ 11 + 559639 * X ^ 10 +
      533070 * X ^ 9 + 457086 * X ^ 8 + 350736 * X ^ 7 + 238707 * X ^ 6 + 142198 * X ^ 5 +
      72672 * X ^ 4 + 30886 * X ^ 3 + 10353 * X ^ 2 + 2454 * X + 307, ?_⟩
    rw [example2Base_def]
    simp only [s, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  · refine ⟨1, ?_⟩; rw [example2Base_def]
    simp only [add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  · refine ⟨X ^ 19 + 12 * X ^ 18 + 74 * X ^ 17 + 308 * X ^ 16 + 971 * X ^ 15 + 2470 * X ^ 14 +
      5269 * X ^ 13 + 9651 * X ^ 12 + 15403 * X ^ 11 + 21618 * X ^ 10 + 26824 * X ^ 9 +
      29477 * X ^ 8 + 28640 * X ^ 7 + 24483 * X ^ 6 + 18249 * X ^ 5 + 11675 * X ^ 4 +
      6247 * X ^ 3 + 2680 * X ^ 2 + 846 * X + 152, ?_⟩
    rw [example2Base_def]; simp only [s, s₂, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · refine ⟨X ^ 19 + 12 * X ^ 18 + 74 * X ^ 17 + 308 * X ^ 16 + 971 * X ^ 15 + 2469 * X ^ 14 +
      5260 * X ^ 13 + 9609 * X ^ 12 + 15271 * X ^ 11 + 21303 * X ^ 10 + 26217 * X ^ 9 +
      28501 * X ^ 8 + 27313 * X ^ 7 + 22947 * X ^ 6 + 16734 * X ^ 5 + 10412 * X ^ 4 +
      5377 * X ^ 3 + 2201 * X ^ 2 + 648 * X + 102, ?_⟩
    rw [example2Base_def]; simp only [s, s₂, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · refine ⟨0, ?_⟩; simp only [s, s₂, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring
  · intro hdvd
    have hdeg5 : (s - X).natDegree = 5 := by dsimp only [s]; compute_degree!
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg5; omega)
    rw [example2Base_natDegree, hdeg5] at hle; omega
  · refine ⟨16 * X ^ 4 + 32 * X ^ 3 + 52 * X ^ 2 + 36 * X + 72, ?_⟩
    rw [example2Base_def]; simp only [w, map_intCast]; norm_num; ring
  · refine ⟨4 * X ^ 19 + 48 * X ^ 18 + 296 * X ^ 17 + 1232 * X ^ 16 + 3884 * X ^ 15 +
      9878 * X ^ 14 + 21058 * X ^ 13 + 38520 * X ^ 12 + 61348 * X ^ 11 + 85842 * X ^ 10 +
      106082 * X ^ 9 + 115956 * X ^ 8 + 111906 * X ^ 7 + 94860 * X ^ 6 + 69966 * X ^ 5 +
      44174 * X ^ 4 + 23248 * X ^ 3 + 9762 * X ^ 2 + 2988 * X + 508, ?_⟩
    rw [example2Base_def]; simp only [s, w, add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring

/-- The base degree-6 polynomial `example1Base` is a Galois polynomial over `ℚ`. -/
theorem example1Base_isGaloisPolynomial : IsGaloisPolynomial example1Base :=
  example1Base_s3_props.1

/-- The Galois group of `example1Base` over `ℚ` is isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem example1Base_gal_equiv_perm3 :
    Nonempty (example1Base.Gal ≃* Equiv.Perm (Fin 3)) :=
  example1Base_s3_props.2.1

/-- The base degree-6 polynomial `example2Base` is a Galois polynomial over `ℚ`. -/
theorem example2Base_isGaloisPolynomial : IsGaloisPolynomial example2Base :=
  example2Base_s3_props.1

/-- The Galois group of `example2Base` over `ℚ` is isomorphic to `Equiv.Perm (Fin 3)`. -/
theorem example2Base_gal_equiv_perm3 :
    Nonempty (example2Base.Gal ≃* Equiv.Perm (Fin 3)) :=
  example2Base_s3_props.2.1

end BasePolynomials

section CyclotomicNonSquares

private lemma isCyclotomicExtension_adjoin_exp {m : ℕ} (hm : 0 < m) :
    IsCyclotomicExtension {m} ℚ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C (1 : ℚ) hm.ne', by simp [hζ.pow_eq_one]⟩
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  let r : ℚ⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have hr : IsPrimitiveRoot r m := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext (by simpa [r] using hζ.pow_eq_one),
      fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  refine ⟨fun n hn _ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · cases Set.mem_singleton_iff.mp hn; exact ⟨r, hr⟩
  have hx : x.1 ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) := by
    have hx' : x.1 ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ).toSubalgebra := x.2
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at hx'
  obtain ⟨p, hp⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ ζ ▸ hx
  apply Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
    (⟨m, Set.mem_singleton m, hm.ne', hr.pow_eq_one⟩ :
      r ∈ {b : ℚ⟮ζ⟯ | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}))
  exact Algebra.adjoin_singleton_eq_range_aeval ℚ r ▸
    ⟨p, Subtype.ext ((Polynomial.aeval_algHom_apply ℚ⟮ζ⟯.val r p).symm.trans hp)⟩

private lemma not_exists_sq_eq_in_cyclotomic_of_mod_prime
    {m p : ℕ} (hm : 0 < m) [Fact p.Prime] [NeZero (m : ZMod p)] {D : ℤ} {z : ZMod p}
    (hz : IsPrimitiveRoot z m) (hnsq : ∀ a : ZMod p, a ^ 2 ≠ (D : ZMod p)) :
    ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = (D : ℂ) := by
  rintro ⟨y, hy_mem, hy_sq⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have : NeZero m := ⟨hm.ne'⟩
  have hcyc : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := isCyclotomicExtension_adjoin_exp hm
  have : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {m} ℚ ℚ⟮ζ⟯
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  let r : ℚ⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have hr : IsPrimitiveRoot r m := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext (by simpa [r] using hζ.pow_eq_one),
      fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  let ySub : ℚ⟮ζ⟯ := ⟨y, hy_mem⟩
  have hySub_sq : ySub ^ 2 = (D : ℚ⟮ζ⟯) := Subtype.ext (by simpa [ySub] using hy_sq)
  have hySub_int : IsIntegral ℤ ySub := ⟨X ^ 2 - C D, Polynomial.monic_X_pow_sub_C D (by decide),
    by rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, aeval_C, hySub_sq]; simp⟩
  have hIC : IsIntegralClosure (Algebra.adjoin ℤ ({r} : Set ℚ⟮ζ⟯)) ℤ ℚ⟮ζ⟯ :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hr
  have hySub_mem : ySub ∈ Algebra.adjoin ℤ ({r} : Set ℚ⟮ζ⟯) :=
    (IsIntegralClosure.algebraMap_mk' (Algebra.adjoin ℤ ({r} : Set ℚ⟮ζ⟯)) ySub hySub_int) ▸
      (IsIntegralClosure.mk' (Algebra.adjoin ℤ ({r} : Set ℚ⟮ζ⟯)) ySub hySub_int).2
  obtain ⟨P, hP_val⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ r ▸ hySub_mem
  have hP_val' : aeval r P = ySub := hP_val
  have hdvd_Q : (Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℚ) ∣
      (P ^ 2 - C D).map (Int.castRingHom ℚ) := by
    have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    have : NeZero (m : ℚ⟮ζ⟯) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    rw [Polynomial.map_cyclotomic_int m ℚ,
      ← (hr.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm)).symm]
    apply minpoly.dvd
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ by ext; simp, Polynomial.aeval_map_algebraMap,
      map_sub, map_pow, aeval_C, hP_val', hySub_sq]; simp
  obtain ⟨R, hR⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
    (Polynomial.cyclotomic.monic m ℤ).isPrimitive).mpr hdvd_Q
  have hcyc_z : ((Polynomial.cyclotomic m ℤ).map (Int.castRingHom (ZMod p))).eval z = 0 := by
    rw [Polynomial.map_cyclotomic_int]; exact Polynomial.isRoot_cyclotomic_iff.mpr hz
  have hPD : ((P ^ 2 - C D).map (Int.castRingHom (ZMod p))).eval z = 0 := by
    rw [hR, Polynomial.map_mul, Polynomial.eval_mul, hcyc_z, zero_mul]
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, sub_eq_zero] at hPD
  exact hnsq ((P.map (Int.castRingHom (ZMod p))).eval z) hPD

private lemma isPrimitiveRoot_of_fin_pow_ne_one {R : Type*} [CommRing R] {z : R}
    {m : ℕ} (hm : 0 < m) (hz_pow : z ^ m = 1)
    (hdiv : ∀ k : Fin m, 0 < k.val → z ^ k.val ≠ 1) : IsPrimitiveRoot z m := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hz_pow, fun l hl ↦ ?_⟩
  have hmod : z ^ (l % m) = 1 := by
    have h1 : z ^ l = (z ^ m) ^ (l / m) * z ^ (l % m) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rwa [hl, hz_pow, one_pow, one_mul, eq_comm] at h1
  by_contra hndvd
  exact hdiv ⟨l % m, Nat.mod_lt l hm⟩
    (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)) hmod

private lemma not_exists_sq_eq_37_cyclotomic8 :
    ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 8)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = (37 : ℂ) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩; have : NeZero (8 : ZMod 17) := ⟨by decide⟩
  simpa using not_exists_sq_eq_in_cyclotomic_of_mod_prime (m := 8) (p := 17) (D := 37) (by decide)
    (isPrimitiveRoot_of_fin_pow_ne_one (z := (2 : ZMod 17)) (by decide) (by decide) (by decide))
    (by decide)

private lemma not_exists_sq_eq_neg23_cyclotomic3 :
    ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 3)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = ((-23 : ℤ) : ℂ) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩; have : NeZero (3 : ZMod 7) := ⟨by decide⟩
  exact not_exists_sq_eq_in_cyclotomic_of_mod_prime (m := 3) (p := 7) (D := -23) (by decide)
    (isPrimitiveRoot_of_fin_pow_ne_one (z := (2 : ZMod 7)) (by decide) (by decide) (by decide))
    (by decide)

private lemma not_exists_sq_eq_neg23_cyclotomic5 :
    ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 5)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = ((-23 : ℤ) : ℂ) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩; have : NeZero (5 : ZMod 11) := ⟨by decide⟩
  exact not_exists_sq_eq_in_cyclotomic_of_mod_prime (m := 5) (p := 11) (D := -23) (by decide)
    (isPrimitiveRoot_of_fin_pow_ne_one (z := (3 : ZMod 11)) (by decide) (by decide) (by decide))
    (by decide)

end CyclotomicNonSquares

section Examples

private lemma monic_and_natDegree_sextic_rat {f : ℚ[X]} (a₅ a₄ a₃ a₂ a₁ a₀ : ℚ)
    (hf : f = X ^ 6 + C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 +
      C a₁ * X + C a₀) : f.Monic ∧ f.natDegree = 6 := by
  rw [hf]
  have hdeg : (C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 +
      C a₁ * X + C a₀ : ℚ[X]).degree < (X ^ 6 : ℚ[X]).degree := by compute_degree!
  exact ⟨by simpa [add_assoc] using (monic_X_pow 6).add_of_left hdeg, by compute_degree!⟩

private lemma f1Pow4_monic : f1Pow4.Monic :=
  (monic_and_natDegree_sextic_rat (-53) 702 (-2553) 2062 (-453) 1
    (by rw [f1Pow4]; simp only [map_neg, map_ofNat, map_one]; ring)).1

private lemma f1Pow8_monic_deg : f1Pow8.Monic ∧ f1Pow8.natDegree = 6 :=
  monic_and_natDegree_sextic_rat (-1405) 226310 (-3670777) 1940230 (-201085) 1
    (by rw [f1Pow8]; simp only [map_neg, map_ofNat, map_one]; ring)

private lemma gPow3_monic_deg : gPow3.Monic ∧ gPow3.natDegree = 6 :=
  monic_and_natDegree_sextic_rat (-3) 11 5 11 (-3) 1
    (by rw [gPow3]; simp only [map_neg, map_ofNat, map_one]; ring)

private lemma gPow5_monic_deg : gPow5.Monic ∧ gPow5.natDegree = 6 :=
  monic_and_natDegree_sextic_rat (-17) 95 (-135) 95 (-17) 1
    (by rw [gPow5]; simp only [map_neg, map_ofNat, map_one]; ring)

private lemma s3_example_galois_summary
    {base fm phi : ℚ[X]} {m degPhi : ℕ} {D : ℤ} {G : Type*} [Group G] (hm : 0 < m)
    (hbase_mon : base.Monic) (hbase_deg : base.natDegree = 6) (hbase_gal : IsGaloisPolynomial base)
    (heS3 : Nonempty (base.Gal ≃* Equiv.Perm (Fin 3)))
    (hdisj_fn : ∀ {α : ℂ}, aeval α base = 0 →
      ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L],
        (¬ ∃ y ∈ L, y ^ 2 = (D : ℂ)) → (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint L)
    (hno_sq : ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / m)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = (D : ℂ))
    (h0_eval : aeval (0 : ℂ) base ≠ 0) (hpm : ∀ {α : ℂ}, aeval α base = 0 → powerMinpoly α m = fm)
    (hfm_deg : fm.natDegree = 6) (hphi_eq : ∀ {α : ℂ}, aeval α base = 0 →
      relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / m)) = phi)
    (htot : m.totient * 6 = degPhi) (eUnits : (ZMod m)ˣ ≃* G) :
    IsGaloisPolynomial phi ∧ phi.natDegree = degPhi ∧ Nat.card phi.Gal = degPhi ∧
      Nonempty (phi.Gal ≃* Equiv.Perm (Fin 3) × G) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (k := ℂ) base
    (by rw [Polynomial.degree_eq_natDegree hbase_mon.ne_zero, hbase_deg]; decide)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hα_int : IsIntegral ℚ α := ⟨base, hbase_mon, hα⟩
  have hα0 : α ≠ 0 := fun h0 ↦ h0_eval (h0 ▸ hα)
  have hmin_α : minpoly ℚ α = base :=
    (minpoly.eq_of_irreducible_of_monic hbase_gal.irreducible hα hbase_mon).symm
  have hdeg_m : (minpoly ℚ (α ^ m)).natDegree = (minpoly ℚ α).natDegree := by
    rw [← powerMinpoly_def, hpm hα, hmin_α, hfm_deg, hbase_deg]
  have hcyc : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := isCyclotomicExtension_adjoin_exp hm
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {m} ℚ ℚ⟮ζ⟯
  have : IsAbelianGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isAbelianGalois {m} ℚ ℚ⟮ζ⟯
  have hdisj : (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ⟯ := hdisj_fn hα ℚ⟮ζ⟯ hno_sq
  have hgalα : IsGalois ℚ ℚ⟮α⟯ :=
    (isGaloisPolynomial_iff_isGalois_of_root hbase_gal.irreducible hα).mp hbase_gal
  have hcor := corollary_isGaloisPolynomial_relativeCyclotomic
    hm hα_int hα0 hζ hdisj hdeg_m hgalα dvd_rfl
  have hgal_prod := gal_relativeCyclotomic_mulEquiv_prod_units_zmod
    hm hα_int hα0 hζ hdisj hdeg_m hgalα dvd_rfl
  rw [Nat.div_self hm, pow_one, hphi_eq hα, hmin_α] at hcor hgal_prod
  rw [hbase_deg, htot] at hcor
  obtain ⟨e1⟩ := hgal_prod; obtain ⟨eS3⟩ := heS3
  exact ⟨hcor.1, hcor.2, ((isGaloisPolynomial_iff_natCard_gal.mp hcor.1).2).trans hcor.2,
    ⟨e1.trans (MulEquiv.prodCongr eS3 eUnits)⟩⟩

private lemma prime_relativeCyclotomic_eq
    {base fm fM phi : ℚ[X]} {p : ℕ} (hp : p.Prime) {D : ℤ}
    (hbase_mon : base.Monic) (hbase_deg : base.natDegree = 6) (hbase_irr : Irreducible base)
    (h0_eval : aeval (0 : ℂ) base ≠ 0)
    (hdisj_fn : ∀ {α : ℂ}, aeval α base = 0 →
      ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L],
        (¬ ∃ y ∈ L, y ^ 2 = (D : ℂ)) → (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint L)
    (hno_sq : ¬ ∃ y ∈ (ℚ⟮Complex.exp (2 * Real.pi * Complex.I / p)⟯ : IntermediateField ℚ ℂ),
      y ^ 2 = (D : ℂ))
    (hpm : ∀ {α : ℂ}, aeval α base = 0 → powerMinpoly α p = fm) (hfm_deg : fm.natDegree = 6)
    (hfM_eq : ∀ {α : ℂ}, aeval α base = 0 → relativePowerPoly α p = fM)
    (hprod : fM = base * phi) {α : ℂ} (hα : aeval α base = 0) :
    relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / p)) = phi := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hα_int : IsIntegral ℚ α := ⟨base, hbase_mon, hα⟩
  have hα0 : α ≠ 0 := fun h0 ↦ h0_eval (h0 ▸ hα)
  have hmin_α : minpoly ℚ α = base :=
    (minpoly.eq_of_irreducible_of_monic hbase_irr hα hbase_mon).symm
  have hdeg_p : (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree := by
    rw [← powerMinpoly_def, hpm hα, hmin_α, hfm_deg, hbase_deg]
  have hcyc : IsCyclotomicExtension {p} ℚ ℚ⟮ζ⟯ := isCyclotomicExtension_adjoin_exp hp.pos
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {p} ℚ ℚ⟮ζ⟯
  have : IsAbelianGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isAbelianGalois {p} ℚ ℚ⟮ζ⟯
  have hfac := mainTheorem_factorization hp.pos hα_int hα0 hζ (hdisj_fn hα ℚ⟮ζ⟯ hno_sq) hdeg_p
  rw [hp.divisors, Finset.prod_insert (Finset.notMem_singleton.mpr hp.ne_one.symm),
    Finset.prod_singleton, Nat.div_one, Nat.div_self hp.pos, pow_one, hζ.pow_eq_one,
    relativeCyclotomic_one, hmin_α, hfM_eq hα, hprod] at hfac
  exact mul_left_cancel₀ hbase_mon.ne_zero hfac.symm

private lemma example1_powerMinpoly_4_and_8 {α : ℂ} (hα : aeval α example1Base = 0) :
    powerMinpoly α 4 = f1Pow4 ∧ powerMinpoly α 8 = f1Pow8 := by
  let f1Pow2 : ℚ[X] := X ^ 6 - 13 * X ^ 5 + 58 * X ^ 4 - 109 * X ^ 3 + 86 * X ^ 2 - 25 * X + 1
  have hid2 : f1Pow2.comp (X ^ 2) = example1Base * example1Base.comp (-X) := by
    rw [example1Base_def]
    simp only [f1Pow2, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  have hid4 : f1Pow4.comp (X ^ 2) = f1Pow2 * f1Pow2.comp (-X) := by
    simp only [f1Pow4, f1Pow2, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp,
      one_comp]; ring
  have hid8 : f1Pow8.comp (X ^ 2) = f1Pow4 * f1Pow4.comp (-X) := by
    simp only [f1Pow8, f1Pow4, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp,
      one_comp]; ring
  have ha2 : aeval (α ^ 2) f1Pow2 = 0 := by
    have h := congrArg (aeval α) hid2
    rwa [aeval_comp, map_pow, aeval_X, map_mul, hα, zero_mul] at h
  have ha4 : aeval (α ^ 4) f1Pow4 = 0 := by
    have h := congrArg (aeval (α ^ 2)) hid4
    rwa [aeval_comp, map_pow, aeval_X, ← pow_mul, map_mul, ha2, zero_mul] at h
  have ha8 : aeval (α ^ 8) f1Pow8 = 0 := by
    have h := congrArg (aeval (α ^ 4)) hid8
    rwa [aeval_comp, map_pow, aeval_X, ← pow_mul, map_mul, ha4, zero_mul] at h
  exact ⟨powerMinpoly_def α 4 ▸
      (minpoly.eq_of_irreducible_of_monic f1Pow4_irreducible ha4 f1Pow4_monic).symm,
    powerMinpoly_def α 8 ▸
      (minpoly.eq_of_irreducible_of_monic f1Pow8_irreducible ha8 f1Pow8_monic_deg.1).symm⟩

/-- For any complex root `α` of `example1Base`, `relativePowerPoly α 8` equals `example1F8`. -/
theorem example1_relativePowerPoly_eq {α : ℂ} (hα : aeval α example1Base = 0) :
    relativePowerPoly α 8 = example1F8 := by
  rw [relativePowerPoly_def, (example1_powerMinpoly_4_and_8 hα).2, f1Pow8, example1F8_def]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring

/-- For any complex root `α` of `example1Base`, the 8th relative cyclotomic polynomial
`relativeCyclotomic α (exp(2πi/8))` equals `example1Phi8`. -/
theorem example1_relativeCyclotomic_eq {α : ℂ} (hα : aeval α example1Base = 0) :
    relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / 8)) = example1Phi8 := by
  let ζ₈ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)
  have hζ₈ : IsPrimitiveRoot ζ₈ 8 := Complex.isPrimitiveRoot_exp 8 (by decide)
  have hζ₄ : IsPrimitiveRoot (ζ₈ ^ 2) 4 := by
    simpa using hζ₈.pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (by decide : 2 ∣ 8)
  have hα_int : IsIntegral ℚ α := ⟨example1Base, example1Base_monic, hα⟩
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, example1Base_def] at hα; simp at hα
  have hmin_α : minpoly ℚ α = example1Base :=
    (minpoly.eq_of_irreducible_of_monic example1Base_irreducible hα example1Base_monic).symm
  obtain ⟨hpm4, hpm8⟩ := example1_powerMinpoly_4_and_8 hα
  have hdeg8 : (minpoly ℚ (α ^ 8)).natDegree = (minpoly ℚ α).natDegree := by
    rw [← powerMinpoly_def, hpm8, hmin_α, f1Pow8_monic_deg.2, example1Base_natDegree]
  have hdeg4 : (minpoly ℚ (α ^ 4)).natDegree = (minpoly ℚ α).natDegree :=
    natDegree_minpoly_pow_of_dvd hα_int hdeg8 (by decide)
  have hcyc8 : IsCyclotomicExtension {8} ℚ ℚ⟮ζ₈⟯ := isCyclotomicExtension_adjoin_exp (by decide)
  have : NeZero (8 : ℕ) := ⟨by decide⟩
  have : FiniteDimensional ℚ ℚ⟮ζ₈⟯ := IsCyclotomicExtension.finiteDimensional {8} ℚ ℚ⟮ζ₈⟯
  have : IsAbelianGalois ℚ ℚ⟮ζ₈⟯ := IsCyclotomicExtension.isAbelianGalois {8} ℚ ℚ⟮ζ₈⟯
  have hdisj8 : (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ₈⟯ :=
    example1Base_s3_props.2.2 hα ℚ⟮ζ₈⟯ not_exists_sq_eq_37_cyclotomic8
  have hdisj4 : (ℚ⟮α⟯ : IntermediateField ℚ ℂ).LinearDisjoint ℚ⟮ζ₈ ^ 2⟯ :=
    hdisj8.of_le_right (adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self ℚ ζ₈) 2))
  have hfac8 := mainTheorem_factorization (by decide : 0 < 8) hα_int hα0 hζ₈ hdisj8 hdeg8
  have hfac4 := mainTheorem_factorization (by decide : 0 < 4) hα_int hα0 hζ₄ hdisj4 hdeg4
  rw [show (8 : ℕ).divisors = {1, 2, 4, 8} by decide] at hfac8
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at hfac4
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.reduceDiv, pow_one,
    ← pow_mul, Nat.reduceMul] at hfac8 hfac4
  have hrel : relativePowerPoly α 8 = relativePowerPoly α 4 * relativeCyclotomic α ζ₈ := by
    rw [hfac8, hfac4]; ring
  have hpoly : relativePowerPoly α 8 = relativePowerPoly α 4 * example1Phi8 := by
    rw [example1_relativePowerPoly_eq hα, relativePowerPoly_def, hpm4, f1Pow4, example1F8_def,
      example1Phi8_def]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  exact mul_left_cancel₀ (monic_relativePowerPoly hα_int (by decide : 4 ≠ 0)).ne_zero
    (hrel.symm.trans hpoly)

/-- `example1Phi8` is a Galois polynomial of degree `24` whose Galois group over `ℚ` has order
`24` and is isomorphic to `S_3 × C_2 × C_2`. -/
theorem example1_theorem :
    IsGaloisPolynomial example1Phi8 ∧
      example1Phi8.natDegree = 24 ∧
      Nat.card example1Phi8.Gal = 24 ∧
      Nonempty
        (example1Phi8.Gal ≃*
          Equiv.Perm (Fin 3) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  have : NeZero (8 : ℕ) := ⟨by decide⟩
  s3_example_galois_summary (m := 8) (D := 37) (by decide)
    example1Base_monic example1Base_natDegree example1Base_isGaloisPolynomial
    example1Base_gal_equiv_perm3 (fun hα ↦ example1Base_s3_props.2.2 hα)
    not_exists_sq_eq_37_cyclotomic8 (by rw [example1Base_def]; simp)
    (fun hα ↦ (example1_powerMinpoly_4_and_8 hα).2) f1Pow8_monic_deg.2
    (fun hα ↦ example1_relativeCyclotomic_eq hα) (by decide) unitsZMod8Equiv

private lemma example2_powerMinpoly_3 {α : ℂ} (hα : aeval α example2Base = 0) :
    powerMinpoly α 3 = gPow3 := by
  have hid : gPow3.comp (X ^ 3) = example2Base * example2Phi3 := by
    rw [gPow3, example2Base_def, example2Phi3_def]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  have ha3 : aeval (α ^ 3) gPow3 = 0 := by
    have h := congrArg (aeval α) hid
    rw [aeval_comp, map_pow, aeval_X, map_mul, hα, zero_mul] at h; exact h
  rw [powerMinpoly_def]
  exact (minpoly.eq_of_irreducible_of_monic gPow3_irreducible ha3 gPow3_monic_deg.1).symm

/-- For any complex root `α` of `example2Base`, `relativePowerPoly α 3` equals `example2F3`. -/
theorem example2_relativePowerPoly_eq {α : ℂ} (hα : aeval α example2Base = 0) :
    relativePowerPoly α 3 = example2F3 := by
  rw [relativePowerPoly_def, example2_powerMinpoly_3 hα, gPow3, example2F3_def]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring

/-- For any complex root `α` of `example2Base`, the 3rd relative cyclotomic polynomial
`relativeCyclotomic α (exp(2πi/3))` equals `example2Phi3`. -/
theorem example2_relativeCyclotomic_eq {α : ℂ} (hα : aeval α example2Base = 0) :
    relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / 3)) = example2Phi3 :=
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  prime_relativeCyclotomic_eq (p := 3) (by decide) (D := -23)
    example2Base_monic example2Base_natDegree example2Base_irreducible
    (by rw [example2Base_def]; simp) (fun h ↦ example2Base_s3_props.2.2 h)
    not_exists_sq_eq_neg23_cyclotomic3 (fun h ↦ example2_powerMinpoly_3 h) gPow3_monic_deg.2
    (fun h ↦ example2_relativePowerPoly_eq h)
    (by rw [example2F3_def, example2Base_def, example2Phi3_def]; ring) hα

/-- `example2Phi3` is a Galois polynomial of degree `12` whose Galois group over `ℚ` has order
`12` and is isomorphic to `S_3 × C_2`. -/
theorem example2_theorem :
    IsGaloisPolynomial example2Phi3 ∧
      example2Phi3.natDegree = 12 ∧
      Nat.card example2Phi3.Gal = 12 ∧
      Nonempty (example2Phi3.Gal ≃* Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) :=
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  s3_example_galois_summary (m := 3) (D := -23) (by decide)
    example2Base_monic example2Base_natDegree example2Base_isGaloisPolynomial
    example2Base_gal_equiv_perm3 (fun hα ↦ example2Base_s3_props.2.2 hα)
    not_exists_sq_eq_neg23_cyclotomic3 (by rw [example2Base_def]; simp)
    (fun hα ↦ example2_powerMinpoly_3 hα) gPow3_monic_deg.2
    (fun hα ↦ example2_relativeCyclotomic_eq hα) (by decide) unitsZMod3Equiv

private lemma example3_powerMinpoly_5 {α : ℂ} (hα : aeval α example2Base = 0) :
    powerMinpoly α 5 = gPow5 := by
  have hid : gPow5.comp (X ^ 5) = example2Base * example3Phi5 := by
    rw [gPow5, example2Base_def, example3Phi5_def]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring
  have ha5 : aeval (α ^ 5) gPow5 = 0 := by
    have h := congrArg (aeval α) hid
    rw [aeval_comp, map_pow, aeval_X, map_mul, hα, zero_mul] at h; exact h
  rw [powerMinpoly_def]
  exact (minpoly.eq_of_irreducible_of_monic gPow5_irreducible ha5 gPow5_monic_deg.1).symm

/-- For any complex root `α` of `example2Base`, `relativePowerPoly α 5` equals `example3F5`. -/
theorem example3_relativePowerPoly_eq {α : ℂ} (hα : aeval α example2Base = 0) :
    relativePowerPoly α 5 = example3F5 := by
  rw [relativePowerPoly_def, example3_powerMinpoly_5 hα, gPow5, example3F5_def]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, one_comp]; ring

/-- For any complex root `α` of `example2Base`, the 5th relative cyclotomic polynomial
`relativeCyclotomic α (exp(2πi/5))` equals `example3Phi5`. -/
theorem example3_relativeCyclotomic_eq {α : ℂ} (hα : aeval α example2Base = 0) :
    relativeCyclotomic α (Complex.exp (2 * Real.pi * Complex.I / 5)) = example3Phi5 :=
  have : NeZero (5 : ℕ) := ⟨by decide⟩
  prime_relativeCyclotomic_eq (p := 5) (by decide) (D := -23)
    example2Base_monic example2Base_natDegree example2Base_irreducible
    (by rw [example2Base_def]; simp) (fun h ↦ example2Base_s3_props.2.2 h)
    not_exists_sq_eq_neg23_cyclotomic5 (fun h ↦ example3_powerMinpoly_5 h) gPow5_monic_deg.2
    (fun h ↦ example3_relativePowerPoly_eq h)
    (by rw [example3F5_def, example2Base_def, example3Phi5_def]; ring) hα

/-- `example3Phi5` is a Galois polynomial of degree `24` whose Galois group over `ℚ` has order
`24` and is isomorphic to `S_3 × C_4`. -/
theorem example3_theorem :
    IsGaloisPolynomial example3Phi5 ∧
      example3Phi5.natDegree = 24 ∧
      Nat.card example3Phi5.Gal = 24 ∧
      Nonempty (example3Phi5.Gal ≃* Equiv.Perm (Fin 3) × Multiplicative (ZMod 4)) :=
  have : NeZero (5 : ℕ) := ⟨by decide⟩
  s3_example_galois_summary (m := 5) (D := -23) (by decide)
    example2Base_monic example2Base_natDegree example2Base_isGaloisPolynomial
    example2Base_gal_equiv_perm3 (fun hα ↦ example2Base_s3_props.2.2 hα)
    not_exists_sq_eq_neg23_cyclotomic5 (by rw [example2Base_def]; simp)
    (fun hα ↦ example3_powerMinpoly_5 hα) gPow5_monic_deg.2
    (fun hα ↦ example3_relativeCyclotomic_eq hα) (by decide) unitsZMod5Equiv

end Examples

end Papers.arxiv_2111_14389
