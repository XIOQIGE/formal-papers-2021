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

public import Papers.arxiv_2111_14389.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Linear Disjointness and Nonabelian Simple Galois Witnesses

This module formalizes Lemma 2 and Lemma 3 from Section 2 of M. Krithika and P. Vanchinathan,
*An Infinite, Two-parameter Family of Polynomials with Factorization Similar to $X^m - 1$*
(`arXiv:2111.14389`), proved under standard Lean axioms:

- **Lemma 2**: For finite extensions $K, L / F$ inside an ambient field $E$ with $K / F$ Galois,
  $K$ and $L$ are linearly disjoint over $F$ if and only if $K \cap L = F$.
- **Nonabelian simple criterion**: Any finite Galois extension $F / \mathbb{Q}$ whose Galois
  group is a nonabelian simple group is linearly disjoint over $\mathbb{Q}$ from every finite
  abelian Galois extension (in particular, from every cyclotomic extension).
- **Explicit $A_5$ witness**: The quintic $f(X) = X^5 + 20 X + 16 \in \mathbb{Q}[X]$ is
  irreducible with Galois group isomorphic to $A_5$: irreducibility follows by reduction modulo
  $3$, containment in $A_5$ follows from the Vandermonde discriminant identity
  $\delta^2 = 32000^2$, divisibility by $3$ follows from the inertia degree at a prime above $7$
  via the factorization $X^5 + 6X + 2 = (X - 4)(X - 5)(X^3 + 2X^2 + 5X + 5)$ in
  $\mathbb{F}_7[X]$, and simplicity of $A_5$ forces the image of index dividing $4$ to be all of
  $A_5$. Embedding the splitting field into $\mathbb{C}$ yields **Lemma 3**.

## Main declarations

- `Papers.arxiv_2111_14389.lemma2_linearDisjoint_iff_inf_eq_bot`
- `Papers.arxiv_2111_14389.linearDisjoint_of_isSimpleGroup_not_comm`
- `Papers.arxiv_2111_14389.linearDisjoint_cyclotomic_of_isSimpleGroup_not_comm`
- `Papers.arxiv_2111_14389.quinticA5`
- `Papers.arxiv_2111_14389.quinticA5Int`
- `Papers.arxiv_2111_14389.quinticA5_irreducible`
- `Papers.arxiv_2111_14389.quinticA5_gal_equiv_alternatingGroup`
- `Papers.arxiv_2111_14389.a5NumberField`
- `Papers.arxiv_2111_14389.lemma3_exists_linearDisjoint_all_cyclotomic`

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Section 2: Lemma 2
  (lines 152–156) and Lemma 3 (lines 165–188). The paper invokes Schur's Laguerre polynomials
  and the $\mathrm{PSL}(2, \mathbb{F}_7)$ polynomial $x^7 - 154x + 99$ for the existence of a
  nonabelian simple Galois extension of $\mathbb{Q}$; here we supply the self-contained
  $A_5$-extension of $X^5 + 20X + 16$ directly from first principles.

## Formalization Notes

None for this section.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField

section LinearDisjointnessCriteria

/-- If `K` and `L` are finite extensions of a field `F` inside `E` with `K / F` Galois, then `K`
and `L` are linearly disjoint over `F` if and only if `K ⊓ L = ⊥`. -/
theorem lemma2_linearDisjoint_iff_inf_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K L : IntermediateField F E) [FiniteDimensional F K] [FiniteDimensional F L]
    [IsGalois F K] :
    K.LinearDisjoint L ↔ K ⊓ L = ⊥ :=
  IntermediateField.LinearDisjoint.iff_inf_eq_bot

/-- A finite Galois extension `F / ℚ` whose Galois group is nonabelian and simple is linearly
disjoint over `ℚ` from every finite abelian Galois extension `L / ℚ`. -/
theorem linearDisjoint_of_isSimpleGroup_not_comm {E : Type*} [Field E] [CharZero E]
    (F L : IntermediateField ℚ E) [FiniteDimensional ℚ F] [FiniteDimensional ℚ L]
    [IsGalois ℚ F] [IsAbelianGalois ℚ L]
    (hsimp : IsSimpleGroup Gal(F/ℚ)) (hnonab : ¬ IsMulCommutative Gal(F/ℚ)) :
    F.LinearDisjoint L := by
  rw [lemma2_linearDisjoint_iff_inf_eq_bot]
  set K : IntermediateField ℚ E := F ⊓ L
  have hKab : IsAbelianGalois ℚ K :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion (inf_le_right : K ≤ L))
  have hKnorm : Normal ℚ K := hKab.to_normal
  have hKcomm : IsMulCommutative Gal(K/ℚ) := inferInstance
  let ι : K →ₐ[ℚ] F := IntermediateField.inclusion (inf_le_left : K ≤ F)
  let K' : IntermediateField ℚ F := ι.fieldRange
  let e : K ≃ₐ[ℚ] K' := AlgEquiv.ofInjectiveField ι
  have hK'gal : IsGalois ℚ K' := IsGalois.of_algEquiv e
  have hK'norm : Normal ℚ K' := hK'gal.to_normal
  have hK'fin : FiniteDimensional ℚ K' := e.toLinearEquiv.finiteDimensional
  have hK'comm : IsMulCommutative Gal(K'/ℚ) := by
    refine ⟨⟨fun σ τ ↦ ?_⟩⟩
    have hc := hKcomm.is_comm.comm (e.autCongr.symm σ) (e.autCongr.symm τ)
    have h := congrArg e.autCongr hc
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
    exact h
  let φ : Gal(F/ℚ) →* Gal(K'/ℚ) := AlgEquiv.restrictNormalHom (K₁ := F) K'
  have hsurj : Function.Surjective φ := AlgEquiv.restrictNormalHom_surjective (E := F) (K₁ := K')
  rcases hsimp.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
  · exfalso
    apply hnonab
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
    exact ⟨⟨fun σ τ ↦ hinj (by rw [map_mul, map_mul, hK'comm.is_comm.comm])⟩⟩
  · have hsub : Subsingleton Gal(K'/ℚ) := by
      refine ⟨fun σ τ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hsurj σ
      obtain ⟨b, rfl⟩ := hsurj τ
      have ha : φ a = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top a)
      have hb : φ b = 1 := MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top b)
      rw [ha, hb]
    have hcard : Nat.card Gal(K'/ℚ) = 1 := Nat.card_unique
    have hfinK' : Module.finrank ℚ K' = 1 := by
      rw [← IsGalois.card_aut_eq_finrank, hcard]
    have hfinK : Module.finrank ℚ K = 1 := by
      rw [e.toLinearEquiv.finrank_eq, hfinK']
    exact IntermediateField.finrank_eq_one_iff.mp hfinK

/-- A finite Galois extension `F / ℚ` with nonabelian simple Galois group is linearly disjoint
over `ℚ` from every finite cyclotomic extension `L / ℚ`. -/
theorem linearDisjoint_cyclotomic_of_isSimpleGroup_not_comm {E : Type*} [Field E] [CharZero E]
    (F L : IntermediateField ℚ E) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    (hsimp : IsSimpleGroup Gal(F/ℚ)) (hnonab : ¬ IsMulCommutative Gal(F/ℚ))
    {S : Set ℕ} [Finite S] [IsCyclotomicExtension S ℚ L] :
    F.LinearDisjoint L := by
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional S ℚ L
  have : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois S ℚ L
  exact linearDisjoint_of_isSimpleGroup_not_comm F L hsimp hnonab

end LinearDisjointnessCriteria

section QuinticA5

/-- The integer quintic polynomial `X ^ 5 + 20 * X + 16 ∈ ℤ[X]`, whose splitting field over `ℚ`
has Galois group `A_5`. -/
noncomputable def quinticA5Int : ℤ[X] :=
  X ^ 5 + 20 * X + 16

/-- Definitional unfolding lemma for `quinticA5Int`. -/
theorem quinticA5Int_def : quinticA5Int = X ^ 5 + 20 * X + 16 := by
  unfold quinticA5Int
  rfl

/-- The rational quintic polynomial `X ^ 5 + 20 * X + 16 ∈ ℚ[X]`, whose splitting field over `ℚ`
has Galois group `A_5`. -/
noncomputable def quinticA5 : ℚ[X] :=
  X ^ 5 + 20 * X + 16

/-- Definitional unfolding lemma for `quinticA5`. -/
theorem quinticA5_def : quinticA5 = X ^ 5 + 20 * X + 16 := by
  unfold quinticA5
  rfl

private lemma monic_quinticA5Int : quinticA5Int.Monic := by
  rw [quinticA5Int_def]
  have h1 : (X ^ 5 : ℤ[X]).Monic := monic_X_pow 5
  have hdeg : (20 * X + 16 : ℤ[X]).degree < (X ^ 5 : ℤ[X]).degree := by
    compute_degree!
  simpa [add_assoc] using h1.add_of_left hdeg

private lemma quinticA5Int_map_rat :
    quinticA5Int.map (Int.castRingHom ℚ) = quinticA5 := by
  rw [quinticA5Int_def, quinticA5_def]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

private lemma monic_quinticA5 : quinticA5.Monic := by
  rw [← quinticA5Int_map_rat]
  exact monic_quinticA5Int.map _

private lemma natDegree_quinticA5 : quinticA5.natDegree = 5 := by
  rw [quinticA5_def]
  compute_degree!

private lemma quinticA5Int_map_zmod3 :
    quinticA5Int.map (Int.castRingHom (ZMod 3)) = (X ^ 5 + 2 * X + 1 : (ZMod 3)[X]) := by
  rw [quinticA5Int_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]
  have h20 : (20 : (ZMod 3)[X]) = 2 := by
    change (C (20 : ZMod 3)) = C (2 : ZMod 3)
    congr 1
  have h16 : (16 : (ZMod 3)[X]) = 1 := by
    change (C (16 : ZMod 3)) = C (1 : ZMod 3)
    congr 1
  rw [h20, h16]

private lemma quinticA5_zmod3_no_root (x : ZMod 3) :
    (X ^ 5 + 2 * X + 1 : (ZMod 3)[X]).eval x ≠ 0 := by
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  revert x
  decide

private lemma quinticA5_zmod3_no_quad_dvd (a b : ZMod 3) :
    ¬ ((X ^ 2 + C a * X + C b : (ZMod 3)[X]) ∣ X ^ 5 + 2 * X + 1) := by
  intro hdvd
  let g : (ZMod 3)[X] := X ^ 2 + C a * X + C b
  let q : (ZMod 3)[X] := X ^ 3 - C a * X ^ 2 + C (a ^ 2 - b) * X + C (2 * a * b - a ^ 3)
  let r : (ZMod 3)[X] :=
    C (2 - (3 * a ^ 2 * b - a ^ 4 - b ^ 2)) * X + C (1 - b * (2 * a * b - a ^ 3))
  have hid : (X ^ 5 + 2 * X + 1 : (ZMod 3)[X]) - g * q = r := by
    dsimp only [g, q, r]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hdvd_r : g ∣ r := by
    rw [← hid]
    exact dvd_sub hdvd (dvd_mul_right g q)
  have hdeg_g : g.natDegree = 2 := by
    dsimp only [g]
    compute_degree!
  have hr0 : r = 0 := by
    by_contra hne
    have hle : g.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hdvd_r hne
    have hr_le : r.natDegree ≤ 1 := by
      dsimp only [r]
      compute_degree!
    omega
  have hc1 : 2 - (3 * a ^ 2 * b - a ^ 4 - b ^ 2) = 0 := by
    have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) hr0
    simp only [r, coeff_add, coeff_C_mul_X, coeff_C, one_ne_zero, ↓reduceIte, add_zero,
      coeff_zero] at h
    exact h
  have hc0 : 1 - b * (2 * a * b - a ^ 3) = 0 := by
    have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) hr0
    simp only [r, coeff_add, coeff_C_mul_X, coeff_C, zero_ne_one, ↓reduceIte, zero_add,
      coeff_zero] at h
    exact h
  have hcontra :
      ∀ u v : ZMod 3, ¬ (2 - (3 * u ^ 2 * v - u ^ 4 - v ^ 2) = 0 ∧
        1 - v * (2 * u * v - u ^ 3) = 0) := by
    decide
  exact hcontra a b ⟨hc1, hc0⟩

private lemma quinticA5_zmod3_irreducible :
    Irreducible (X ^ 5 + 2 * X + 1 : (ZMod 3)[X]) := by
  let p3 : (ZMod 3)[X] := X ^ 5 + 2 * X + 1
  change Irreducible p3
  have hp3_deg : p3.natDegree = 5 := by
    dsimp only [p3]
    compute_degree!
  have hp3_ne : p3 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hp3_deg
    omega
  have hno_low : ∀ f : (ZMod 3)[X], f ∣ p3 → 1 ≤ f.natDegree → f.natDegree ≤ 2 → False := by
    intro f hf h1 h2
    have hf_ne : f ≠ 0 := ne_zero_of_dvd_ne_zero hp3_ne hf
    let f' : (ZMod 3)[X] := f * C f.leadingCoeff⁻¹
    have hf'_monic : f'.Monic := Polynomial.monic_mul_leadingCoeff_inv hf_ne
    have hf'_deg : f'.natDegree = f.natDegree := by
      dsimp only [f']
      rw [Polynomial.natDegree_mul hf_ne
        (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf_ne))),
        Polynomial.natDegree_C, add_zero]
    have hf'_dvd : f' ∣ p3 := by
      obtain ⟨k, hk⟩ := hf
      refine ⟨C f.leadingCoeff * k, ?_⟩
      dsimp only [f']
      calc p3 = f * k := hk
        _ = f * (C f.leadingCoeff⁻¹ * C f.leadingCoeff) * k := by
            rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf_ne), map_one, mul_one]
        _ = (f * C f.leadingCoeff⁻¹) * (C f.leadingCoeff * k) := by ring
    have hdeg_cases : f'.natDegree = 1 ∨ f'.natDegree = 2 := by omega
    rcases hdeg_cases with hdeg1 | hdeg2
    · let c0 : ZMod 3 := f'.coeff 0
      have hf'_eq : f' = X + C c0 := by
        ext n
        rcases n with _ | _ | n
        · simp [c0]
        · have h1c : f'.coeff 1 = 1 := hdeg1 ▸ hf'_monic.coeff_natDegree
          rw [h1c]
          simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X]
      have hroot : p3.eval (-c0) = 0 := by
        obtain ⟨k, hk⟩ := hf'_dvd
        rw [hk, hf'_eq, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
      exact quinticA5_zmod3_no_root (-c0) hroot
    · let c1 : ZMod 3 := f'.coeff 1
      let c0 : ZMod 3 := f'.coeff 0
      have hf'_eq : f' = X ^ 2 + C c1 * X + C c0 := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [c0]
        · simp [c1, Polynomial.coeff_X_pow]
        · have h2c : f'.coeff 2 = 1 := hdeg2 ▸ hf'_monic.coeff_natDegree
          rw [h2c]
          simp [Polynomial.coeff_X_pow]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow]
      rw [hf'_eq] at hf'_dvd
      exact quinticA5_zmod3_no_quad_dvd c1 c0 hf'_dvd
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hp3_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hp3_ne)
    have hsum : g.natDegree + h.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hgh, hp3_deg]
    by_cases hg0 : g.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_natDegree hg_ne).trans (by simp [hg0]))
    · by_cases hh0 : h.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          ((Polynomial.degree_eq_natDegree hh_ne).trans (by simp [hh0]))
      · exfalso
        by_cases hgle : g.natDegree ≤ 2
        · exact hno_low g ⟨h, hgh⟩ (by omega) hgle
        · exact hno_low h ⟨g, hgh.trans (mul_comm g h)⟩ (by omega) (by omega)

/-- The polynomial `X ^ 5 + 20 * X + 16` is irreducible over `ℚ`. -/
theorem quinticA5_irreducible : Irreducible quinticA5 := by
  have hirr_int : Irreducible quinticA5Int := by
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3))
      quinticA5Int monic_quinticA5Int
    rw [quinticA5Int_map_zmod3]
    exact quinticA5_zmod3_irreducible
  rw [← quinticA5Int_map_rat]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_quinticA5Int.isPrimitive).mp hirr_int

private lemma five_dvd_natCard_quinticA5_gal : 5 ∣ Nat.card quinticA5.Gal := by
  have h := Polynomial.Gal.prime_degree_dvd_card quinticA5_irreducible
    (by rw [natDegree_quinticA5]; exact Nat.prime_five)
  rwa [natDegree_quinticA5] at h

private lemma prod_erase_eq_sq_det_vandermonde_five {R : Type*} [CommRing R] (α : Fin 5 → R) :
    (∏ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      (Matrix.det (Matrix.vandermonde α)) ^ 2 := by
  rw [Matrix.det_vandermonde]
  let S : Finset (Fin 5 × Fin 5) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2)
  let T : Finset (Fin 5 × Fin 5) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2)
  have hδ : (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      ∏ p ∈ S, (α p.2 - α p.1) := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  have hLHS : (∏ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ p ∈ T, (α p.1 - α p.2) := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [ne_comm]
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hq
    exact lt_asymm hp1 hq
  have hunion : T = S ∪ S.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨j, i, hgt, rfl, rfl⟩
    · rintro (hlt | ⟨a, b, hab, rfl, rfl⟩)
      · exact ne_of_lt hlt
      · exact ne_of_gt hab
  have hswap : (∏ p ∈ S.image Prod.swap, (α p.1 - α p.2)) = ∏ p ∈ S, (α p.2 - α p.1) := by
    rw [Finset.prod_image (fun x _ y _ hxy ↦ Prod.swap_injective hxy)]
    rfl
  have hneg : (∏ p ∈ S, (α p.1 - α p.2)) = ∏ p ∈ S, (α p.2 - α p.1) := by
    calc (∏ p ∈ S, (α p.1 - α p.2))
        = ∏ p ∈ S, ((-1 : R) * (α p.2 - α p.1)) := by
            refine Finset.prod_congr rfl fun p _ ↦ by ring
      _ = (-1 : R) ^ S.card * ∏ p ∈ S, (α p.2 - α p.1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = ∏ p ∈ S, (α p.2 - α p.1) := by
            have hcard : S.card = 10 := by decide
            rw [hcard]
            norm_num
  rw [hLHS, hδ, hunion, Finset.prod_union hdisj, hswap, hneg, sq]

private lemma quinticA5_splittingField_roots_and_prod :
    ∃ e : Fin 5 ≃ quinticA5.rootSet quinticA5.SplittingField,
      quinticA5.map (algebraMap ℚ quinticA5.SplittingField) =
        ∏ i : Fin 5, (X - C (e i : quinticA5.SplittingField)) := by
  classical
  let L := quinticA5.SplittingField
  have hsep : quinticA5.Separable := quinticA5_irreducible.separable
  have hsplits : (quinticA5.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits quinticA5
  have hnodup : (quinticA5.map (algebraMap ℚ L)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hcard_rootSet : Fintype.card (quinticA5.rootSet L) = 5 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplits, natDegree_quinticA5]
  let e : Fin 5 ≃ quinticA5.rootSet L := (Fintype.equivFinOfCardEq hcard_rootSet).symm
  refine ⟨e, ?_⟩
  have hmonic_L : (quinticA5.map (algebraMap ℚ L)).Monic := monic_quinticA5.map _
  rw [hsplits.eq_prod_roots_of_monic hmonic_L]
  have hmult : (quinticA5.map (algebraMap ℚ L)).roots =
      Finset.univ.val.map (fun i : Fin 5 ↦ (e i : L)) := by
    apply (Multiset.Nodup.ext hnodup ?_).mpr
    · intro x
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx' : x ∈ quinticA5.rootSet L := by
          rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
          exact hx
        exact ⟨e.symm ⟨x, hx'⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact Multiset.mem_toFinset.mp (e i).2
    · exact Finset.univ.nodup.map (fun i j hij ↦ e.injective (Subtype.ext hij))
  rw [hmult, Multiset.map_map]
  rfl

private lemma quinticA5_exists_inj_alternatingGroup :
    ∃ ψ : quinticA5.Gal →* alternatingGroup (Fin 5), Function.Injective ψ := by
  classical
  let L := quinticA5.SplittingField
  obtain ⟨e, hprod⟩ := quinticA5_splittingField_roots_and_prod
  let α : Fin 5 → L := fun i ↦ (e i : L)
  have hα_inj : Function.Injective α := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hmapL : quinticA5.map (algebraMap ℚ L) = X ^ 5 + 20 * X + 16 := by
    have h := congrArg (Polynomial.map (algebraMap ℚ L)) quinticA5_def
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] using h
  have hα_root : ∀ i : Fin 5, α i ^ 5 + 20 * α i + 16 = 0 := by
    intro i
    have hi := (Polynomial.mem_rootSet_of_ne quinticA5_irreducible.ne_zero).mp (e i).2
    have hev : (quinticA5.map (algebraMap ℚ L)).eval (α i) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hi
      exact hi
    rw [hmapL] at hev
    simpa [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] using hev
  have hprod_eval : ∀ x : L, x ^ 5 + 20 * x + 16 = ∏ i : Fin 5, (x - α i) := by
    intro x
    have h := congrArg (Polynomial.eval x) (hmapL.symm.trans hprod)
    simpa [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, Polynomial.eval_prod] using h
  have hprod_α : (∏ i : Fin 5, α i) = -16 := by
    have h0 := hprod_eval 0
    have hneg : (∏ i : Fin 5, (0 - α i)) = (-1 : L) ^ 5 * ∏ i : Fin 5, α i := by
      calc (∏ i : Fin 5, (0 - α i))
          = ∏ i : Fin 5, ((-1 : L) * α i) := Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (-1 : L) ^ (Finset.univ : Finset (Fin 5)).card * ∏ i : Fin 5, α i := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (-1 : L) ^ 5 * ∏ i : Fin 5, α i := by simp
    rw [hneg] at h0
    have h0' : (16 : L) = -(∏ i : Fin 5, α i) := by
      norm_num at h0
      exact h0
    exact neg_eq_iff_eq_neg.mp h0'.symm
  have hprod_neg1 : (∏ i : Fin 5, (-1 - α i)) = -5 := by
    have h1 := hprod_eval (-1)
    norm_num at h1
    exact h1.symm
  have hderiv : ∀ i : Fin 5, 5 * α i ^ 4 + 20 = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    have hd := congrArg (fun p : L[X] ↦ (Polynomial.derivative p).eval (α i)) hprod
    have hLHS : (Polynomial.derivative (quinticA5.map (algebraMap ℚ L))).eval (α i) =
        5 * α i ^ 4 + 20 := by
      rw [hmapL]
      simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hRHS : (Polynomial.derivative (∏ j : Fin 5, (X - C (α j)))).eval (α i) =
        ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      rw [Polynomial.derivative_prod_finset]
      change (Polynomial.evalRingHom (α i)) _ = _
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom]
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.eval_prod]
      · intro k _ hki
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hmem (by simp), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hLHS.symm.trans (hd.trans hRHS)
  let δ : L := Matrix.det (Matrix.vandermonde α)
  have hδ_ne : δ ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
  have hδ_sq : δ ^ 2 = (32000 : L) ^ 2 := by
    have h1 : (-16 : L) * δ ^ 2 =
        ∏ i : Fin 5, (α i * (5 * α i ^ 4 + 20)) := by
      rw [← hprod_α, ← prod_erase_eq_sq_det_vandermonde_five α, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hderiv i]
    have h2 : (∏ i : Fin 5, (α i * (5 * α i ^ 4 + 20))) =
        (80 : L) ^ 5 * ∏ i : Fin 5, (-1 - α i) := by
      have hterm : ∀ i : Fin 5, α i * (5 * α i ^ 4 + 20) = 80 * (-1 - α i) := by
        intro i
        have hr := hα_root i
        linear_combination 5 * hr
      calc (∏ i : Fin 5, (α i * (5 * α i ^ 4 + 20)))
          = ∏ i : Fin 5, ((80 : L) * (-1 - α i)) :=
              Finset.prod_congr rfl fun i _ ↦ hterm i
        _ = (80 : L) ^ (Finset.univ : Finset (Fin 5)).card * ∏ i : Fin 5, (-1 - α i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (80 : L) ^ 5 * ∏ i : Fin 5, (-1 - α i) := by simp
    have h3 : (-16 : L) * δ ^ 2 = (-16 : L) * (32000 : L) ^ 2 := by
      rw [h1, h2, hprod_neg1]
      norm_num
    have hne16 : (-16 : L) ≠ 0 := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
      norm_num
    exact mul_left_cancel₀ hne16 h3
  have hδ_fixed : ∀ σ : quinticA5.Gal, σ δ = δ := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ_sq with hpos | hneg
    · rw [hpos, map_ofNat]
    · rw [hneg, map_neg, map_ofNat]
  let ψ_roots : quinticA5.Gal →* Equiv.Perm (quinticA5.rootSet L) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨σ x.1, Polynomial.rootSet_mapsTo σ.toAlgHom x.2⟩
          invFun := fun x ↦ ⟨σ.symm x.1, Polynomial.rootSet_mapsTo σ.symm.toAlgHom x.2⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
      map_one' := by ext x; rfl
      map_mul' := fun σ τ ↦ by ext x; rfl }
  have hψ_roots_inj : Function.Injective ψ_roots := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hfix : ∀ x ∈ quinticA5.rootSet L, σ.toAlgHom x = AlgHom.id ℚ L x := by
      intro x hx
      exact congrArg (fun f : Equiv.Perm (quinticA5.rootSet L) ↦ (f ⟨x, hx⟩ : L)) hσ
    have heq : σ.toAlgHom = AlgHom.id ℚ L := by
      apply AlgHom.ext
      intro x
      have hx : x ∈ Algebra.adjoin ℚ (quinticA5.rootSet L : Set L) := by
        rw [Polynomial.SplittingField.adjoin_rootSet quinticA5]
        trivial
      exact Algebra.adjoin_induction hfix (fun r ↦ by simp)
        (fun _ _ _ _ ih1 ih2 ↦ by simp [ih1, ih2])
        (fun _ _ _ _ ih1 ih2 ↦ by simp [ih1, ih2]) hx
    ext x
    exact AlgHom.congr_fun heq x
  let ψ0 : quinticA5.Gal →* Equiv.Perm (Fin 5) :=
    (Equiv.permCongrHom e.symm).toMonoidHom.comp ψ_roots
  have hψ0_inj : Function.Injective ψ0 :=
    (Equiv.permCongrHom e.symm).injective.comp hψ_roots_inj
  have hact : ∀ (σ : quinticA5.Gal) (i : Fin 5), α (ψ0 σ i) = σ (α i) := by
    intro σ i
    change (e (e.symm (ψ_roots σ (e i))) : L) = σ (e i : L)
    rw [Equiv.apply_symm_apply]
    rfl
  have hmem : ∀ σ : quinticA5.Gal, ψ0 σ ∈ alternatingGroup (Fin 5) := by
    intro σ
    rw [Equiv.Perm.mem_alternatingGroup]
    have hdet : σ δ = ((Equiv.Perm.sign (ψ0 σ) : ℤ) : L) * δ := by
      have hsub : σ.toRingHom.mapMatrix (Matrix.vandermonde α) =
          (Matrix.vandermonde α).submatrix (ψ0 σ) id := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          Matrix.vandermonde_apply, map_pow, hact]
        rfl
      calc σ δ = (σ.toRingHom.mapMatrix (Matrix.vandermonde α)).det :=
            RingHom.map_det σ.toRingHom (Matrix.vandermonde α)
        _ = ((Matrix.vandermonde α).submatrix (ψ0 σ) id).det := by rw [hsub]
        _ = ((Equiv.Perm.sign (ψ0 σ) : ℤ) : L) * δ :=
            Matrix.det_permute (ψ0 σ) (Matrix.vandermonde α)
    have hmul : ((Equiv.Perm.sign (ψ0 σ) : ℤ) : L) * δ = 1 * δ := by
      rw [one_mul, ← hdet, hδ_fixed σ]
    have hcast : ((Equiv.Perm.sign (ψ0 σ) : ℤ) : L) = 1 :=
      mul_right_cancel₀ hδ_ne hmul
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    have hint : (Equiv.Perm.sign (ψ0 σ) : ℤ) = 1 := by
      exact_mod_cast hcast
    exact Units.ext hint
  refine ⟨ψ0.codRestrict (alternatingGroup (Fin 5)) hmem, ?_⟩
  intro σ τ h
  exact hψ0_inj (congrArg Subtype.val h)

private lemma quinticA5Int_map_zmod7 :
    quinticA5Int.map (Int.castRingHom (ZMod 7)) =
      (X - 4) * (X - 5) * (X ^ 3 + 2 * X ^ 2 + 5 * X + 5 : (ZMod 7)[X]) := by
  rw [quinticA5Int_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]
  have h20 : (20 : (ZMod 7)[X]) = 6 := by
    change C (20 : ZMod 7) = C (6 : ZMod 7); congr 1
  have h16 : (16 : (ZMod 7)[X]) = 2 := by
    change C (16 : ZMod 7) = C (2 : ZMod 7); congr 1
  rw [h20, h16]
  have h7 : (7 : (ZMod 7)[X]) = 0 := by
    change C (7 : ZMod 7) = 0
    have h70 : (7 : ZMod 7) = 0 := by decide
    rw [h70, map_zero]
  have hring : (X - 4) * (X - 5) * (X ^ 3 + 2 * X ^ 2 + 5 * X + 5 : (ZMod 7)[X]) =
      X ^ 5 + 6 * X + 2 + 7 * (-X ^ 4 + X ^ 3 + 7 * X + 14) := by
    ring
  rw [hring, h7, zero_mul, add_zero]

private lemma cubic_zmod7_irreducible :
    Irreducible (X ^ 3 + 2 * X ^ 2 + 5 * X + 5 : (ZMod 7)[X]) := by
  have hno : ∀ y : ZMod 7, y ^ 3 + 2 * y ^ 2 + 5 * y + 5 ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let q : (ZMod 7)[X] := X ^ 3 + 2 * X ^ 2 + 5 * X + 5
  change Irreducible q
  have hdeg : q.natDegree = 3 := by
    dsimp only [q]
    compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [hdeg]
  · intro x hx
    rw [Polynomial.IsRoot.def] at hx
    simp only [q, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hx
    exact hno x hx

private lemma three_dvd_natCard_quinticA5_gal : 3 ∣ Nat.card quinticA5.Gal := by
  classical
  let L := quinticA5.SplittingField
  have hcharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hfinL : FiniteDimensional ℚ L :=
    Polynomial.IsSplittingField.finiteDimensional quinticA5.SplittingField quinticA5
  have hNF : NumberField L := {}
  have hgalL : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field quinticA5_irreducible.separable
  let O := NumberField.RingOfIntegers L
  let p7 : Ideal ℤ := Ideal.span {(7 : ℤ)}
  have h7_prime : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hp7_prime : p7.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr h7_prime
  have hp7_max : p7.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h7_prime.irreducible
  have hker_le : RingHom.ker (algebraMap ℤ O) ≤ p7 := by
    intro z hz
    rw [RingHom.mem_ker] at hz
    have h0 : z = 0 := by simpa using hz
    rw [h0]
    exact p7.zero_mem
  obtain ⟨P, hP_prime, hP_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := O) p7 hker_le
  have hP_lies : P.LiesOver p7 := ⟨hP_under.symm⟩
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have h7p7 : (7 : ℤ) ∈ p7 := Ideal.subset_span rfl
    rw [← hP_under, Ideal.under_def, Ideal.mem_comap, hbot, Ideal.mem_bot] at h7p7
    simp at h7p7
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  -- Lift the splitting of `quinticA5Int` into `O[X]`.
  obtain ⟨e, hprodL⟩ := quinticA5_splittingField_roots_and_prod
  have hα_int : ∀ i : Fin 5, IsIntegral ℤ (e i : L) := by
    intro i
    refine ⟨quinticA5Int, monic_quinticA5Int, ?_⟩
    have hi := (Polynomial.mem_rootSet_of_ne quinticA5_irreducible.ne_zero).mp (e i).2
    have hmap_eq : eval₂ (algebraMap ℚ L) (e i : L) (quinticA5Int.map (Int.castRingHom ℚ)) =
        aeval (e i : L) quinticA5 :=
      congrArg (aeval (e i : L)) quinticA5Int_map_rat
    rw [Polynomial.eval₂_map] at hmap_eq
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [hcomp] at hmap_eq
    exact hmap_eq.trans hi
  let αO : Fin 5 → O := fun i ↦ ⟨(e i : L), hα_int i⟩
  have hprodO : quinticA5Int.map (Int.castRingHom O) = ∏ i : Fin 5, (X - C (αO i)) := by
    apply Polynomial.map_injective (algebraMap O L) Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have hcomp : (algebraMap O L).comp (Int.castRingHom O) =
        (algebraMap ℚ L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, quinticA5Int_map_rat, hprodL]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  -- Reduce modulo `P` to find a root of the irreducible cubic factor in `O ⧸ P`.
  let : Field (ℤ ⧸ p7) := Ideal.Quotient.field p7
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let π : O →+* O ⧸ P := Ideal.Quotient.mk P
  let e7 : ZMod 7 ≃+* ℤ ⧸ p7 := (Int.quotientSpanNatEquivZMod 7).symm
  let f : ZMod 7 →+* O ⧸ P := (algebraMap (ℤ ⧸ p7) (O ⧸ P)).comp e7.toRingHom
  let q : (ZMod 7)[X] := X ^ 3 + 2 * X ^ 2 + 5 * X + 5
  have hq_deg : q.natDegree = 3 := by
    dsimp only [q]
    compute_degree!
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
    simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hprodQ : ((X - 4) * (X - 5) * q).map f = ∏ i : Fin 5, (X - C (π (αO i))) := by
    rw [← quinticA5Int_map_zmod7, Polynomial.map_map]
    have hcomp : f.comp (Int.castRingHom (ZMod 7)) = π.comp (Int.castRingHom O) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hprodO, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hsplits_prod : (∏ i : Fin 5, (X - C (π (αO i)))).Splits :=
    Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (π (αO i))
  have hsplits_q : (q.map f).Splits := by
    rw [← hprodQ] at hsplits_prod
    have hne : (((X - 4) * (X - 5) * q).map f) ≠ 0 := by
      rw [hprodQ]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    exact hsplits_prod.of_dvd hne (Polynomial.map_dvd f (dvd_mul_left q _))
  have hq_map_deg : (q.map f).natDegree = 3 := by
    rw [hq_monic.natDegree_map, hq_deg]
  have hroots_ne : (q.map f).roots ≠ 0 := by
    intro h0
    have h := Polynomial.Splits.natDegree_eq_card_roots hsplits_q
    rw [hq_map_deg, h0, Multiset.card_zero] at h
    omega
  obtain ⟨β, hβ_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hβ_eval : (q.map f).eval β = 0 := by
    have hne : q.map f ≠ 0 := (hq_monic.map f).ne_zero
    exact (Polynomial.mem_roots hne).mp hβ_mem
  -- Compare with `minpoly (ℤ ⧸ p7) β` to obtain `3 ∣ P.inertiaDeg ℤ`.
  let q' : (ℤ ⧸ p7)[X] := q.map e7.toRingHom
  have hq'_monic : q'.Monic := hq_monic.map e7.toRingHom
  have hq'_irr : Irreducible q' :=
    (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv e7).toMulEquiv)).mpr
      cubic_zmod7_irreducible
  have hq'_deg : q'.natDegree = 3 := by
    rw [hq_monic.natDegree_map, hq_deg]
  have hβ_aeval : aeval β q' = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    exact hβ_eval
  have hβ_int : IsIntegral (ℤ ⧸ p7) β := ⟨q', hq'_monic, hβ_aeval⟩
  have hmin : minpoly (ℤ ⧸ p7) β = q' :=
    (minpoly.eq_of_irreducible_of_monic hq'_irr hβ_aeval hq'_monic).symm
  have hfin_adjoin :
      Module.finrank (ℤ ⧸ p7) (IntermediateField.adjoin (ℤ ⧸ p7) ({β} : Set (O ⧸ P))) = 3 := by
    rw [IntermediateField.adjoin.finrank hβ_int, hmin, hq'_deg]
  have h3_dvd_finrank : 3 ∣ Module.finrank (ℤ ⧸ p7) (O ⧸ P) := by
    rw [← hfin_adjoin]
    exact ⟨Module.finrank (IntermediateField.adjoin (ℤ ⧸ p7) ({β} : Set (O ⧸ P))) (O ⧸ P),
      (Module.finrank_mul_finrank (ℤ ⧸ p7)
        (IntermediateField.adjoin (ℤ ⧸ p7) ({β} : Set (O ⧸ P))) (O ⧸ P)).symm⟩
  have h3_dvd_inertia : 3 ∣ P.inertiaDeg ℤ := by
    rwa [Ideal.inertiaDeg_eq_of_isMaximal (p := p7)]
  -- Conclude `3 ∣ Nat.card Gal(L/ℚ)` from the Galois fundamental identity `e f g = |G|`.
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p7 O Gal(L/ℚ)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p7 P Gal(L/ℚ)] at hfund
  have h_inertia_dvd : P.inertiaDeg ℤ ∣ Nat.card Gal(L/ℚ) := by
    rw [← hfund]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact dvd_trans h3_dvd_inertia h_inertia_dvd

/-- The Galois group of `X ^ 5 + 20 * X + 16` over `ℚ` is isomorphic to the alternating group
`A_5`. -/
theorem quinticA5_gal_equiv_alternatingGroup :
    Nonempty (quinticA5.Gal ≃* alternatingGroup (Fin 5)) := by
  classical
  obtain ⟨ψ, hψ_inj⟩ := quinticA5_exists_inj_alternatingGroup
  let H : Subgroup (alternatingGroup (Fin 5)) := ψ.range
  have hcard_H : Nat.card H = Nat.card quinticA5.Gal := by
    have hbij : Function.Bijective ψ.rangeRestrict :=
      ⟨fun _ _ h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
    exact (Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict hbij)).symm
  have h5 : 5 ∣ Nat.card H := hcard_H.symm ▸ five_dvd_natCard_quinticA5_gal
  have h3 : 3 ∣ Nat.card H := hcard_H.symm ▸ three_dvd_natCard_quinticA5_gal
  have h15 : 15 ∣ Nat.card H :=
    (show Nat.Coprime 5 3 by decide).mul_dvd_of_dvd_of_dvd h5 h3
  have hcard_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hlag : Nat.card H * H.index = 60 := by
    rw [Subgroup.card_mul_index, hcard_A5]
  have hidx_le : H.index ≤ 4 := by
    obtain ⟨k, hk⟩ := h15
    rw [hk, mul_assoc] at hlag
    have hmul : k * H.index = 4 := by omega
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hmul
      · exact hpos
    nlinarith
  have hH_top : H = ⊤ := by
    by_contra hne
    let act : alternatingGroup (Fin 5) →* Equiv.Perm (alternatingGroup (Fin 5) ⧸ H) :=
      MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)
    have hker_le : act.ker ≤ H := by
      intro g hg
      have hfix := Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg)
        (QuotientGroup.mk (1 : alternatingGroup (Fin 5)))
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : alternatingGroup (Fin 5)) at hfix
      rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hfix
      exact hfix
    have hker_ne_top : act.ker ≠ ⊤ := fun htop ↦ hne (top_le_iff.mp (htop ▸ hker_le))
    have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    have hker_bot : act.ker = ⊥ :=
      (hsimp.eq_bot_or_eq_top_of_normal act.ker).resolve_right hker_ne_top
    have hact_inj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
    have hle_card : Nat.card (alternatingGroup (Fin 5)) ≤
        Nat.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H)) :=
      Nat.card_le_card_of_injective act hact_inj
    have : Finite (alternatingGroup (Fin 5) ⧸ H) := Quotient.finite _
    have : Fintype (alternatingGroup (Fin 5) ⧸ H) := Fintype.ofFinite _
    have hcard_perm :
        Nat.card (Equiv.Perm (alternatingGroup (Fin 5) ⧸ H)) = H.index.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
        ← Subgroup.index_eq_card]
    rw [hcard_A5, hcard_perm] at hle_card
    have hfac_le : H.index.factorial ≤ 24 := by
      calc H.index.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hidx_le
        _ = 24 := by decide
    omega
  have hψ_surj : Function.Surjective ψ := MonoidHom.range_eq_top.mp hH_top
  exact ⟨MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

private lemma not_isMulCommutative_alternatingGroup_five :
    ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
  intro hcomm
  let a : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let b : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
  let σ : alternatingGroup (Fin 5) :=
    ⟨a, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      simp⟩
  let τ : alternatingGroup (Fin 5) :=
    ⟨b, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      simp⟩
  have h := hcomm.is_comm.comm σ τ
  have hval : (σ * τ : alternatingGroup (Fin 5)).1 (0 : Fin 5) =
      (τ * σ : alternatingGroup (Fin 5)).1 (0 : Fin 5) :=
    congrArg (fun g : alternatingGroup (Fin 5) ↦ g.1 (0 : Fin 5)) h
  have hne : (a * b) 0 ≠ (b * a) 0 := by decide
  exact hne hval

end QuinticA5

section A5NumberFieldWitness

/-- An explicit Galois number field `F ⊆ ℂ` with Galois group isomorphic to `A_5`, realized as
the image of the splitting field of `X ^ 5 + 20 * X + 16` under an embedding into `ℂ`. -/
noncomputable def a5NumberField : IntermediateField ℚ ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := quinticA5.SplittingField) (M := ℂ)).fieldRange

/-- Definitional unfolding lemma for `a5NumberField`. -/
theorem a5NumberField_def :
    a5NumberField =
      (IsAlgClosed.lift (R := ℚ) (S := quinticA5.SplittingField) (M := ℂ)).fieldRange := by
  unfold a5NumberField
  rfl

private noncomputable def a5SplittingFieldEquiv :
    quinticA5.SplittingField ≃ₐ[ℚ] a5NumberField :=
  AlgEquiv.ofInjectiveField (IsAlgClosed.lift (R := ℚ) (S := quinticA5.SplittingField) (M := ℂ))

/-- The `A_5` number field `a5NumberField` is finite-dimensional over `ℚ`. -/
theorem a5NumberField_finiteDimensional : FiniteDimensional ℚ a5NumberField := by
  have : FiniteDimensional ℚ quinticA5.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional quinticA5.SplittingField quinticA5
  exact a5SplittingFieldEquiv.toLinearEquiv.finiteDimensional

/-- The `A_5` number field `a5NumberField` is Galois over `ℚ`. -/
theorem a5NumberField_isGalois : IsGalois ℚ a5NumberField := by
  have : IsGalois ℚ quinticA5.SplittingField :=
    IsGalois.of_separable_splitting_field quinticA5_irreducible.separable
  exact IsGalois.of_algEquiv a5SplittingFieldEquiv

/-- The Galois group of `a5NumberField` over `ℚ` is isomorphic to `A_5`. -/
theorem a5NumberField_gal_equiv_alternatingGroup :
    Nonempty (Gal(a5NumberField/ℚ) ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨eA5⟩ := quinticA5_gal_equiv_alternatingGroup
  exact ⟨a5SplittingFieldEquiv.symm.autCongr.trans eA5⟩

/-- The degree of `a5NumberField` over `ℚ` equals `60`. -/
theorem a5NumberField_finrank : Module.finrank ℚ a5NumberField = 60 := by
  have : FiniteDimensional ℚ a5NumberField := a5NumberField_finiteDimensional
  have : IsGalois ℚ a5NumberField := a5NumberField_isGalois
  obtain ⟨e⟩ := a5NumberField_gal_equiv_alternatingGroup
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, nat_card_alternatingGroup,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- The Galois group of `a5NumberField` over `ℚ` is simple. -/
theorem a5NumberField_gal_isSimpleGroup : IsSimpleGroup Gal(a5NumberField/ℚ) := by
  obtain ⟨e⟩ := a5NumberField_gal_equiv_alternatingGroup
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  exact e.isSimpleGroup

/-- The Galois group of `a5NumberField` over `ℚ` is nonabelian. -/
theorem a5NumberField_gal_not_isMulCommutative : ¬ IsMulCommutative Gal(a5NumberField/ℚ) := by
  obtain ⟨e⟩ := a5NumberField_gal_equiv_alternatingGroup
  intro hcomm
  apply not_isMulCommutative_alternatingGroup_five
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have h := congrArg e (hcomm.is_comm.comm (e.symm x) (e.symm y))
  simpa [map_mul] using h

/-- `a5NumberField` is linearly disjoint over `ℚ` from every finite cyclotomic extension
in `ℂ`. -/
theorem a5NumberField_linearDisjoint_cyclotomic {S : Set ℕ} [Finite S]
    (L : IntermediateField ℚ ℂ) [IsCyclotomicExtension S ℚ L] :
    a5NumberField.LinearDisjoint L := by
  have : FiniteDimensional ℚ a5NumberField := a5NumberField_finiteDimensional
  have : IsGalois ℚ a5NumberField := a5NumberField_isGalois
  exact linearDisjoint_cyclotomic_of_isSimpleGroup_not_comm (S := S) a5NumberField L
    a5NumberField_gal_isSimpleGroup a5NumberField_gal_not_isMulCommutative

/-- There exists a nontrivial finite Galois number field `F ⊆ ℂ` over `ℚ` (with
`1 < Module.finrank ℚ F`) that is linearly disjoint over `ℚ` with every cyclotomic extension. -/
theorem lemma3_exists_linearDisjoint_all_cyclotomic :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ 1 < Module.finrank ℚ F ∧
      ∀ (n : ℕ) [NeZero n] (L : IntermediateField ℚ ℂ),
        IsCyclotomicExtension {n} ℚ L → F.LinearDisjoint L :=
  ⟨a5NumberField, a5NumberField_finiteDimensional, a5NumberField_isGalois,
    by rw [a5NumberField_finrank]; decide, fun n _ L hL ↦ by
      have := hL
      exact a5NumberField_linearDisjoint_cyclotomic (S := {n}) L⟩

end A5NumberFieldWitness

end Papers.arxiv_2111_14389
