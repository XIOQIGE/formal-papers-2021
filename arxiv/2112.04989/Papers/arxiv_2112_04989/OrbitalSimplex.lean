module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04989.OrbitalSimplexEquiv

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sum-Rank Simplex Codes: Concrete Example 6.7

Formalization of Example 6.7 (`ex:simplex`) in Section 6.2 of Alessandro Neri,
Paolo Santonastaso, and Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric"
(`arXiv:2112.04989`, JCTA 2023), under standard Lean axioms. Together with its `public import`s
`OrbitalConstruction.lean`, `OrbitalSimplexSystem.lean`, and `OrbitalSimplexEquiv.lean`, this
module exports all of Section 6.

## Main declarations

* `exists_standard_three_simplex_witness_gf4` (Example 6.7 / `ex:simplex`)

## Source correspondence

* `main.tex` (Section 6.2, Example `ex:simplex`).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial in
abbrev _root_.Matrix.companion {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    Matrix (Fin n) (Fin n) R :=
  PaperLib.Matrix.companion n p

namespace Papers.arxiv_2112_04989

open Matrix Polynomial
open scoped LinearAlgebra.Projectivization

/-! ### Concrete Example 6.7 (`ex:simplex`): `3`-simplex code over `𝔽_4 / 𝔽_2` -/

section Example67

private lemma gf4_card_and_char :
    Nat.card (GaloisField 2 2) = 4 ∧ (2 : GaloisField 2 2) = 0 :=
  ⟨GaloisField.card 2 2 two_ne_zero, CharTwo.two_eq_zero⟩

private lemma exists_gf4_gen :
    ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 + α + 1 = 0 ∧ α ^ 3 = 1 ∧
      ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = α ∨ x = α ^ 2 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have ⟨hnat, hchar2⟩ := gf4_card_and_char
  have hcard : Fintype.card (GaloisField 2 2) = 4 := Nat.card_eq_fintype_card.symm.trans hnat
  have hsub : (Finset.univ \ ({0, 1} : Finset (GaloisField 2 2))).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (GaloisField 2 2)) {0, 1}
    have hinter : (Finset.univ ∩ ({0, 1} : Finset (GaloisField 2 2))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ, hcard] at hle; omega
  obtain ⟨α, hα_mem⟩ := hsub
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hα_mem
  obtain ⟨hα0, hα1⟩ := hα_mem
  have hpow4 : α ^ 4 = α := by rw [← hcard]; exact FiniteField.pow_card α
  have hfact : α * (α + 1) * (α ^ 2 + α + 1) = 0 := by
    calc α * (α + 1) * (α ^ 2 + α + 1)
      _ = α ^ 4 + 2 * α ^ 3 + 2 * α ^ 2 + α := by ring
      _ = α + α := by rw [hpow4, hchar2]; ring
      _ = 0 := CharTwo.add_self_eq_zero α
  have hα_add1 : α + 1 ≠ 0 := fun h ↦ hα1 (by
    calc α = (α + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, hchar2, add_zero]
      _ = 1 := by rw [h, zero_add])
  have hmin : α ^ 2 + α + 1 = 0 :=
    ((mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hα0 hα_add1))
  have hα2_eq : α ^ 2 = α + 1 := by
    calc α ^ 2 = α ^ 2 + 2 * α + 2 := by rw [hchar2]; ring
      _ = (α ^ 2 + α + 1) + (α + 1) := by ring
      _ = α + 1 := by rw [hmin, zero_add]
  have hcube : α ^ 3 = 1 := by
    calc α ^ 3 = α * α ^ 2 := by ring
      _ = α * (α + 1) := by rw [hα2_eq]
      _ = α ^ 2 + α + 2 := by rw [hchar2]; ring
      _ = (α ^ 2 + α + 1) + 1 := by ring
      _ = 1 := by rw [hmin, zero_add]
  have hall : ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = α ∨ x = α ^ 2 := by
    let S : Finset (GaloisField 2 2) := {0, 1, α, α ^ 2}
    have hα2_ne0 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0
    have hα2_ne1 : α ^ 2 ≠ 1 := by
      rw [hα2_eq]; intro h
      exact hα0 (by calc α = (α + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, hchar2, add_zero]
        _ = 0 := by rw [h, one_add_one_eq_two, hchar2])
    have hα2_neα : α ^ 2 ≠ α := by
      rw [hα2_eq]; intro h
      exact one_ne_zero (α := GaloisField 2 2) (by
        calc (1 : GaloisField 2 2) = α + (α + 1) := by
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          _ = 0 := by rw [h, CharTwo.add_self_eq_zero])
    have hScard : S.card = 4 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hα0, Ne.symm hα2_ne0]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hα1, Ne.symm hα2_ne1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hα2_neα]), Finset.card_singleton]
    have hSuniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
      (by rw [Finset.card_univ, hcard, hScard])
    intro x; have hx : x ∈ S := hSuniv ▸ Finset.mem_univ x; simpa [S] using hx
  exact ⟨α, hα0, hα1, hmin, hcube, hall⟩

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma vecRank_gf4_pair_ne {x y : GaloisField 2 2} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : LinearIndependent (ZMod 2) ![x, y] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hsum : f 0 • x + f 1 • y = 0 := by simpa [Fin.sum_univ_two] using hf
  have hab : f 0 = 0 ∧ f 1 = 0 := by
    rcases zmod2_eq_zero_or_one (f 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (f 1) with h1 | h1
    · exact ⟨h0, h1⟩
    · simp only [h0, h1, zero_smul, one_smul, zero_add] at hsum; exact absurd hsum hy
    · simp only [h0, h1, zero_smul, one_smul, add_zero] at hsum; exact absurd hsum hx
    · simp only [h0, h1, one_smul] at hsum; exact absurd (CharTwo.add_eq_zero.mp hsum) hxy
  intro i; fin_cases i <;> [exact hab.1; exact hab.2]

private lemma vecRank_gf4_triple_two {a b c : GaloisField 2 2}
    (hab : (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∨ (a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c) ∨ (b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c)) :
    vecRank (ZMod 2) (![a, b, c] : Fin 3 → GaloisField 2 2) = 2 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have _ : Module.Finite (ZMod 2) (GaloisField 2 2) :=
    Module.Finite.of_basis (Module.Basis.ofVectorSpace (ZMod 2) (GaloisField 2 2))
  have htop_dim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2)
    have h4 : Fintype.card (GaloisField 2 2) = 4 :=
      Nat.card_eq_fintype_card.symm.trans gf4_card_and_char.1
    rw [h4, ZMod.card, show (4 : ℕ) = 2 ^ 2 by decide] at hcard
    exact (Nat.pow_right_injective (by decide) hcard).symm
  have hle2 : vecRank (ZMod 2) (![a, b, c] : Fin 3 → GaloisField 2 2) ≤ 2 := by
    rw [vecRank_def]
    have hle := Submodule.finrank_le (R := ZMod 2) (M := GaloisField 2 2)
      (Submodule.span (ZMod 2) (Set.range (![a, b, c] : Fin 3 → GaloisField 2 2)))
    omega
  have hge2 : 2 ≤ vecRank (ZMod 2) (![a, b, c] : Fin 3 → GaloisField 2 2) := by
    rw [vecRank_def]
    rcases hab with ⟨ha, hb, hne⟩ | ⟨ha, hc, hne⟩ | ⟨hb, hc, hne⟩
    · have hsub : Submodule.span (ZMod 2) (Set.range ![a, b]) ≤
          Submodule.span (ZMod 2) (Set.range ![a, b, c]) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
      exact (by rw [finrank_span_eq_card (vecRank_gf4_pair_ne ha hb hne), Fintype.card_fin] :
        2 = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range ![a, b]))).trans_le
        (Submodule.finrank_mono hsub)
    · have hsub : Submodule.span (ZMod 2) (Set.range ![a, c]) ≤
          Submodule.span (ZMod 2) (Set.range ![a, b, c]) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩])
      exact (by rw [finrank_span_eq_card (vecRank_gf4_pair_ne ha hc hne), Fintype.card_fin] :
        2 = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range ![a, c]))).trans_le
        (Submodule.finrank_mono hsub)
    · have hsub : Submodule.span (ZMod 2) (Set.range ![b, c]) ≤
          Submodule.span (ZMod 2) (Set.range ![a, b, c]) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
      exact (by rw [finrank_span_eq_card (vecRank_gf4_pair_ne hb hc hne), Fintype.card_fin] :
        2 = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range ![b, c]))).trans_le
        (Submodule.finrank_mono hsub)
  omega

/-- **Example 6.7 (`ex:simplex`)**: over $F = \mathbb{F}_2$ and
$E = \mathbb{F}_4 = \mathbb{F}_2(\alpha)$ ($\alpha^2 + \alpha + 1 = 0$), the polynomial
$P(X) = X^2 + X + \alpha^2 \in \mathbb{F}_4[X]$ is primitive irreducible with companion matrix
$M_P = \begin{pmatrix} 0 & \alpha^2 \\ 1 & 1 \end{pmatrix}$ generating a Singer subgroup
$\mathcal{H}_P \le \mathrm{GL}_2(\mathbb{F}_4)$ of order $15$ ($t = 5$ blocks), the subspace
$\mathcal{U} = \langle (\alpha, 1), (\alpha^2, 0), (0, \alpha) \rangle_{\mathbb{F}_2} \le
\mathbb{F}_4^2$ has $\mathbb{F}_2$-dimension $3$, and the resulting standard
$[(3,3,3,3,3), 2]_{4/2}$ $3$-simplex code has constant sum-rank weight $9$ and constant
rank-profile $(2, 2, 2, 2, 1)$. -/
theorem exists_standard_three_simplex_witness_gf4 :
    ∃ (α : GaloisField 2 2) (P : (GaloisField 2 2)[X])
      (hP : P.IsPrimitiveIrreducible) (hd : P.natDegree = 1 + 1) (h0 : IsUnit (P.coeff 0))
      (U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2))
      (h5 : simplexBlockCount (GaloisField 2 2) 2 = 5)
      (C : Submodule (GaloisField 2 2)
        (VecSumRank (GaloisField 2 2)
          (fun _ : Fin (simplexBlockCount (GaloisField 2 2) 2) ↦ 3))),
      α ^ 2 + α + 1 = 0 ∧
      P = X ^ 2 + X + Polynomial.C (α ^ 2) ∧
      Matrix.companion 2 P = !![0, α ^ 2; 1, 1] ∧
      U = Submodule.span (ZMod 2) (Set.range ![![α, 1], ![α ^ 2, 0], ![0, α]]) ∧
      Module.finrank (ZMod 2) U = 3 ∧
      IsStandardSimplexSumRankCode (ZMod 2) hP hd h0 U C ∧
      IsOneWeight (ZMod 2) C 9 ∧
      IsConstantRankProfile (ZMod 2) C (![2, 2, 2, 2, 1] ∘ Fin.cast h5) := by
  classical
  obtain ⟨α, hα0, hα1, hmin, hcube, hall⟩ := exists_gf4_gen
  let E := GaloisField 2 2
  let _ : Fintype E := Fintype.ofFinite E
  have ⟨hnat, hchar2⟩ := gf4_card_and_char
  have hcard : Fintype.card E = 4 := Nat.card_eq_fintype_card.symm.trans hnat
  have hα2_eq : α ^ 2 = α + 1 := by
    calc α ^ 2 = α ^ 2 + 2 * α + 2 := by rw [hchar2]; ring
      _ = (α ^ 2 + α + 1) + (α + 1) := by ring
      _ = α + 1 := by rw [hmin, zero_add]
  have hα2_0 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0
  have hα2_1 : α ^ 2 ≠ 1 := by
    rw [hα2_eq]; intro h
    exact hα0 (by calc α = (α + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, hchar2, add_zero]
      _ = 0 := by rw [h, one_add_one_eq_two, hchar2])
  have hα2_α : α ^ 2 ≠ α := by
    rw [hα2_eq]; intro h
    exact one_ne_zero (α := E) (by
      calc (1 : E) = α + (α + 1) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = 0 := by rw [h, CharTwo.add_self_eq_zero])
  let P : E[X] := X ^ 2 + X + Polynomial.C (α ^ 2)
  have hndeg_lin : (X + Polynomial.C (α ^ 2) : E[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le natDegree_X_le (by rw [natDegree_C]; omega))
  have hdeg : P.natDegree = 2 := by
    rw [show P = X ^ 2 + (X + Polynomial.C (α ^ 2)) by ring,
      natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  have hdeg_lin : (X + Polynomial.C (α ^ 2) : E[X]).degree ≤ 1 :=
    (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
  have hm : P.Monic := by
    rw [show P = X ^ 2 + (X + Polynomial.C (α ^ 2)) by ring]
    refine (monic_X_pow 2).add_of_left ?_
    rw [degree_X_pow]; exact lt_of_le_of_lt hdeg_lin (by decide)
  have hno_root : ∀ x : E, P.eval x ≠ 0 := fun x ↦ by
    have hev : P.eval x = x ^ 2 + x + α ^ 2 := by simp [P]
    rw [hev]
    rcases hall x with hx0 | hx1 | hxα | hxα2
    · rw [hx0]; simpa using hα2_0
    · rw [hx1, one_pow, CharTwo.add_self_eq_zero, zero_add]; exact hα2_0
    · rw [hxα, hα2_eq]; intro h
      have h1 : α + 1 + α + (α + 1) = α := by
        calc α + 1 + α + (α + 1) = 2 * α + 2 + α := by ring
          _ = α := by rw [hchar2]; ring
      exact hα0 (h1 ▸ h)
    · rw [hxα2]
      have hsq4 : (α ^ 2) ^ 2 + α ^ 2 + α ^ 2 = α := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero,
          show (α ^ 2) ^ 2 = α ^ 4 by ring, ← hcard]
        exact FiniteField.pow_card α
      rw [hsq4]; exact hα0
  have hirr : Irreducible P :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ hno_root x hx
  have hP0 : P.eval 0 ≠ 0 := hno_root 0
  have hP : P.IsPrimitiveIrreducible := by
    refine ⟨inferInstance, hm, hirr, hP0, ?_⟩
    have h15 : Nat.card E ^ P.natDegree - 1 = 15 := by rw [hnat, hdeg]; rfl
    rw [h15]
    have hdvd15 : orderOf (PaperLib.Polynomial.quotientXUnit P 1 hP0) ∣ 15 :=
      h15 ▸ PaperLib.Polynomial.orderOf_quotientXUnit_one_dvd hirr hP0
    have hndvd1 : ¬ orderOf (PaperLib.Polynomial.quotientXUnit P 1 hP0) ∣ 1 := fun hd1 ↦ by
      have hPdvd : P ∣ X - 1 := by
        simpa [pow_one] using (PaperLib.Polynomial.orderOf_quotientXUnit_dvd_iff P 1 hP0 1).mp hd1
      have hle := natDegree_le_of_dvd hPdvd (by
        intro h0; exact one_ne_zero (α := E) (by
          simpa using congrArg (fun f : E[X] ↦ f.coeff 0) h0))
      have hr_deg : (X - 1 : E[X]).natDegree ≤ 1 := (natDegree_sub_le X 1).trans (by simp)
      omega
    have hndvd3 : ¬ orderOf (PaperLib.Polynomial.quotientXUnit P 1 hP0) ∣ 3 := fun hd3 ↦ by
      have hPdvd : P ∣ X ^ 3 - 1 := by
        simpa [pow_one] using (PaperLib.Polynomial.orderOf_quotientXUnit_dvd_iff P 1 hP0 3).mp hd3
      have hrem : (X ^ 3 - 1 : E[X]) - (X + 1) * P = Polynomial.C α * X + Polynomial.C α := by
        dsimp [P]; rw [hα2_eq, map_add, map_one, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
        have hcalc : (X ^ 3 + 1 : E[X]) + (X + 1) * (X ^ 2 + X + (Polynomial.C α + 1)) =
            (1 + 1) * X ^ 3 + (1 + 1) * X ^ 2 + (Polynomial.C α + (1 + 1)) * X +
              (Polynomial.C α + (1 + 1)) := by ring
        rw [hcalc, CharTwo.add_self_eq_zero]; ring
      have hdvd_r : P ∣ Polynomial.C α * X + Polynomial.C α :=
        hrem ▸ dvd_sub hPdvd (dvd_mul_left P (X + 1))
      have hr_ne : (Polynomial.C α * X + Polynomial.C α : E[X]) ≠ 0 := fun h0 ↦ hα0 (by
        simpa using congrArg (fun f : E[X] ↦ f.coeff 0) h0)
      have hle := natDegree_le_of_dvd hdvd_r hr_ne
      have hr_deg : (Polynomial.C α * X + Polynomial.C α : E[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le α X).trans (by simp)) (by simp))
      omega
    have hndvd5 : ¬ orderOf (PaperLib.Polynomial.quotientXUnit P 1 hP0) ∣ 5 := fun hd5 ↦ by
      have hPdvd : P ∣ X ^ 5 - 1 := by
        simpa [pow_one] using (PaperLib.Polynomial.orderOf_quotientXUnit_dvd_iff P 1 hP0 5).mp hd5
      have ha3 : Polynomial.C α * Polynomial.C (α ^ 2) = (1 : E[X]) := by
        rw [← C_mul, ← pow_succ', hcube, C_1]
      have hrem : (X ^ 5 - 1 : E[X]) - (X ^ 3 + X ^ 2 + Polynomial.C α * X + 1) * P =
          Polynomial.C α := by
        dsimp [P]; rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
        have hcalc : (X ^ 5 + 1 : E[X]) + (X ^ 3 + X ^ 2 + Polynomial.C α * X + 1) *
              (X ^ 2 + X + Polynomial.C (α ^ 2)) =
            (1 + 1) * X ^ 5 + (1 + 1) * X ^ 4 + (Polynomial.C (α ^ 2) + Polynomial.C α + 1) *
                X ^ 3 +
              (Polynomial.C (α ^ 2) + Polynomial.C α + 1) * X ^ 2 +
              (Polynomial.C α * Polynomial.C (α ^ 2) + 1) * X + (Polynomial.C (α ^ 2) + 1) := by
          ring
        rw [hcalc, ha3, hα2_eq, map_add, map_one,
          show Polynomial.C α + 1 + Polynomial.C α + 1 =
            (Polynomial.C α + Polynomial.C α) + (1 + 1) by ring,
          show Polynomial.C α + 1 + 1 = Polynomial.C α + (1 + 1) by ring,
          CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring
      have hdvd_r : P ∣ Polynomial.C α := hrem ▸ dvd_sub hPdvd (dvd_mul_left P _)
      have hle := natDegree_le_of_dvd hdvd_r (C_ne_zero.mpr hα0)
      rw [natDegree_C] at hle; omega
    set m := orderOf (PaperLib.Polynomial.quotientXUnit P 1 hP0)
    have hm_le : m ≤ 15 := Nat.le_of_dvd (by decide) hdvd15
    have hm_cases : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 15 := by
      revert hdvd15; interval_cases m <;> decide
    rcases hm_cases with h1 | h3 | h5m | h15m
    · exact False.elim (hndvd1 (h1 ▸ dvd_rfl))
    · exact False.elim (hndvd3 (h3 ▸ dvd_rfl))
    · exact False.elim (hndvd5 (h5m ▸ dvd_rfl))
    · exact h15m
  have h0 : IsUnit (P.coeff 0) :=
    (PaperLib.Polynomial.isUnit_coeff_zero_iff_eval_zero_ne_zero P).mpr hP0
  have hd : P.natDegree = 1 + 1 := hdeg
  have hcomp : Matrix.companion 2 P = !![0, α ^ 2; 1, 1] := by
    ext i j
    have hc0 : P.coeff 0 = α ^ 2 := by rw [coeff_zero_eq_eval_zero]; simp [P]
    have hc1 : P.coeff 1 = 1 := by
      change (X ^ 2 + X + Polynomial.C (α ^ 2)).coeff 1 = 1
      rw [coeff_add, coeff_add, coeff_X_pow, coeff_X_one, coeff_C]; simp
    fin_cases i <;> fin_cases j <;>
      simp [PaperLib.Matrix.companion_apply, hc0, hc1, CharTwo.neg_eq]
  let uVec : Fin 3 → (Fin 2 → E) := ![![α, 1], ![α ^ 2, 0], ![0, α]]
  have hli_u : LinearIndependent (ZMod 2) uVec := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have hsum0 : f 0 • α + f 1 • α ^ 2 = 0 := by
      simpa [Fin.sum_univ_three, uVec] using congrFun hf 0
    have hsum1 : f 0 • (1 : E) + f 2 • α = 0 := by
      simpa [Fin.sum_univ_three, uVec] using congrFun hf 1
    have hf02 : f 0 = 0 ∧ f 2 = 0 := by
      rcases zmod2_eq_zero_or_one (f 0) with h0f | h0f <;>
        rcases zmod2_eq_zero_or_one (f 2) with h2f | h2f
      · exact ⟨h0f, h2f⟩
      · simp only [h0f, h2f, zero_smul, one_smul, zero_add] at hsum1; exact absurd hsum1 hα0
      · simp only [h0f, h2f, zero_smul, one_smul, add_zero] at hsum1; exact absurd hsum1 one_ne_zero
      · simp only [h0f, h2f, one_smul] at hsum1
        exact absurd (CharTwo.add_eq_zero.mp hsum1).symm hα1
    rw [hf02.1, zero_smul, zero_add] at hsum0
    have hf1 : f 1 = 0 := by
      rcases zmod2_eq_zero_or_one (f 1) with h1f | h1f
      · exact h1f
      · simp only [h1f, one_smul] at hsum0; exact absurd hsum0 hα2_0
    intro j; fin_cases j <;> [exact hf02.1; exact hf1; exact hf02.2]
  let U : Submodule (ZMod 2) (Fin 2 → E) := Submodule.span (ZMod 2) (Set.range uVec)
  let b : Module.Basis (Fin 3) (ZMod 2) U := Module.Basis.span hli_u
  have hb_coe (j : Fin 3) : (b j).1 = uVec j :=
    congrArg Subtype.val (Module.Basis.span_apply hli_u j)
  have hdimU : Module.finrank (ZMod 2) U = 3 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h5 : simplexBlockCount E 2 = 5 := by
    rw [simplexBlockCount_eq_div, hnat]; decide
  let hHp := SingerCycle.isSingerSubgroup_zpowers_companionGL hP hd h0
  let C := canonicalSimplexCode hHp b
  have hcan := isSimplexSumRankCode_canonicalSimplexCode hHp b (by decide)
  have hstd : IsStandardSimplexSumRankCode (ZMod 2) hP hd h0 U C := hcan.2.2
  let v₀ : Fin 2 → E := ![1, 0]
  have hv₀0 : v₀ ≠ 0 := fun h ↦ one_ne_zero (α := E) (by simpa [v₀] using congrFun h 0)
  let c₀ : VecSumRank E (fun _ : Fin (simplexBlockCount E 2) ↦ 3) :=
    vecFlatEquiv.symm (v₀ ᵥ* blockMatrix (canonicalSimplexGenMat hHp b))
  have hc₀_mem : c₀ ∈ C := Matrix.mem_generatedBy_iff.mpr ⟨v₀, by simp [c₀]⟩
  have hspan_top : Submodule.span E (U : Set (Fin 2 → E)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_eq : x = x 1 • uVec 0 + (x 0 * α + x 1 * α ^ 2) • uVec 1 := by
      ext r; fin_cases r <;> simp only [uVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · calc x 0 = x 0 * α ^ 3 + x 1 * (α + α) := by
              rw [hcube, CharTwo.add_self_eq_zero]; ring
          _ = x 1 * α + (x 0 * α + x 1 * α ^ 2) * α ^ 2 := by
              have h4 : α ^ 4 = α := by rw [← hcard]; exact FiniteField.pow_card α
              calc x 0 * α ^ 3 + x 1 * (α + α)
                _ = x 1 * α + x 0 * α ^ 3 + x 1 * α ^ 4 := by rw [h4]; ring
                _ = x 1 * α + (x 0 * α + x 1 * α ^ 2) * α ^ 2 := by ring
      · simp
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨0, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span ⟨1, rfl⟩)))
  have hs2 : Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))) = 2 := by
    rw [hspan_top, finrank_top, Module.finrank_fin_fun]
  have hc₀0 : c₀ ≠ 0 := fun h0c ↦ by
    have hflat0 : v₀ ᵥ* blockMatrix (canonicalSimplexGenMat hHp b) = 0 := by
      simpa [c₀] using congrArg vecFlatEquiv h0c
    have hrn := (Matrix.vecMulLinear
      (blockMatrix (canonicalSimplexGenMat hHp b))).finrank_range_add_finrank_ker
    have hrange : LinearMap.range (Matrix.vecMulLinear
        (blockMatrix (canonicalSimplexGenMat hHp b))) = flatCode C := by
      rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hcan.1]
      ext y; simp [Matrix.mem_generatedBy_iff]
    rw [hrange, finrank_flatCode, hcan.2.2.2.2.2.choose, Module.finrank_fin_fun] at hrn
    have hker0 : Module.finrank E (LinearMap.ker (Matrix.vecMulLinear
        (blockMatrix (canonicalSimplexGenMat hHp b)))) = 0 := by omega
    have hv_ker : v₀ ∈ LinearMap.ker (Matrix.vecMulLinear
        (blockMatrix (canonicalSimplexGenMat hHp b))) := hflat0
    rw [(Submodule.finrank_eq_zero (R := E)).mp hker0, Submodule.mem_bot] at hv_ker
    exact hv₀0 hv_ker
  let D₀ := canonicalAssociatedRankCode b
  have hD₀_dim : Module.finrank E D₀ = 2 :=
    (finrank_ker_basisMat_add_finrank_span b).2.trans hs2
  let _ : Fintype (ℙ E D₀) := Fintype.ofFinite _
  have hPD₀_card : Fintype.card (ℙ E D₀) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Projectivization.ncard_univ_eq_qSum,
      hD₀_dim, hnat]; rfl
  let G₀ : Matrix (Fin 2) (Fin 3) E := Matrix.of fun r j ↦ (b j).1 r
  have hG₀_apply (w : Fin 2 → E) :
      w ᵥ* G₀ = ![w 0 * α + w 1, w 0 * α ^ 2, w 1 * α] := by
    ext j; fin_cases j <;> simp [G₀, hb_coe, uVec, vecMul, dotProduct, Fin.sum_univ_two]
  let wVec : Fin 5 → (Fin 3 → E) := fun m ↦ match m with
    | 0 => ![1, 0] ᵥ* G₀
    | 1 => ![0, 1] ᵥ* G₀
    | 2 => ![1, 1] ᵥ* G₀
    | 3 => ![1, α ^ 2] ᵥ* G₀
    | 4 => ![1, α] ᵥ* G₀
  have hw_mem (m : Fin 5) : wVec m ∈ D₀ := by
    fin_cases m <;> exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  have hw_val0 : wVec 0 = ![α, α ^ 2, 0] := by simp [wVec, hG₀_apply]
  have hw_val1 : wVec 1 = ![1, 0, α] := by simp [wVec, hG₀_apply]
  have hw_val2 : wVec 2 = ![α ^ 2, α ^ 2, α] := by simp [wVec, hG₀_apply, hα2_eq]
  have hw_val3 : wVec 3 = ![1, α ^ 2, 1] := by
    have ha3 : α ^ 2 * α = 1 := by rw [← pow_succ, hcube]
    have ha_sum : α + α ^ 2 = 1 := by
      rw [hα2_eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [wVec, hG₀_apply, ha3, ha_sum]
  have hw_val4 : wVec 4 = ![0, α ^ 2, α ^ 2] := by
    simp [wVec, hG₀_apply, CharTwo.add_self_eq_zero, sq]
  have hw_ne (m : Fin 5) : (⟨wVec m, hw_mem m⟩ : D₀) ≠ 0 := by
    intro hm0; have hv := congrArg Subtype.val hm0
    fin_cases m
    · exact hα0 (by simpa [hw_val0] using congrFun hv 0)
    · exact one_ne_zero (α := E) (by simpa [hw_val1] using congrFun hv 0)
    · exact hα2_0 (by simpa [hw_val2] using congrFun hv 0)
    · exact one_ne_zero (α := E) (by simpa [hw_val3] using congrFun hv 0)
    · exact hα2_0 (by simpa [hw_val4] using congrFun hv 1)
  let pMap : Fin 5 → ℙ E D₀ := fun m ↦ Projectivization.mk E ⟨wVec m, hw_mem m⟩ (hw_ne m)
  have hpMap_inj : Function.Injective pMap := by
    intro m₁ m₂ hpm
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp hpm
    have hval : ∀ j : Fin 3, (u : E) * wVec m₂ j = wVec m₁ j := fun j ↦ by
      simpa [Units.smul_def] using congrFun (congrArg Subtype.val hu) j
    have hu0 : (u : E) ≠ 0 := u.ne_zero
    fin_cases m₁ <;> fin_cases m₂
    · rfl
    · exact False.elim (hα2_0 (by simpa [hw_val0, hw_val1] using (hval 1).symm))
    · exact False.elim (mul_ne_zero hu0 hα0 (by simpa [hw_val0, hw_val2] using hval 2))
    · exact False.elim (hu0 (by simpa [hw_val0, hw_val3] using hval 2))
    · exact False.elim (hα0 (by simpa [hw_val0, hw_val4] using (hval 0).symm))
    · exact False.elim (mul_ne_zero hu0 hα2_0 (by simpa [hw_val1, hw_val0] using hval 1))
    · rfl
    · exact False.elim (mul_ne_zero hu0 hα2_0 (by simpa [hw_val1, hw_val2] using hval 1))
    · exact False.elim (mul_ne_zero hu0 hα2_0 (by simpa [hw_val1, hw_val3] using hval 1))
    · exact False.elim (one_ne_zero (α := E) (by simpa [hw_val1, hw_val4] using (hval 0).symm))
    · exact False.elim (hα0 (by simpa [hw_val2, hw_val0] using (hval 2).symm))
    · exact False.elim (hα2_0 (by simpa [hw_val2, hw_val1] using (hval 1).symm))
    · rfl
    · exact False.elim (by
        have h1 : (u : E) * α ^ 2 = α ^ 2 := by simpa [hw_val2, hw_val3] using hval 1
        have hu1 : (u : E) = 1 := mul_right_cancel₀ hα2_0 (by simpa using h1)
        have h0 : (u : E) * 1 = α ^ 2 := by simpa [hw_val2, hw_val3] using hval 0
        rw [hu1, one_mul] at h0; exact hα2_1 h0.symm)
    · exact False.elim (hα2_0 (by simpa [hw_val2, hw_val4] using (hval 0).symm))
    · exact False.elim (one_ne_zero (α := E) (by simpa [hw_val3, hw_val0] using (hval 2).symm))
    · exact False.elim (hα2_0 (by simpa [hw_val3, hw_val1] using (hval 1).symm))
    · exact False.elim (by
        have h1 : (u : E) * α ^ 2 = α ^ 2 := by simpa [hw_val3, hw_val2] using hval 1
        have hu1 : (u : E) = 1 := mul_right_cancel₀ hα2_0 (by simpa using h1)
        have h0 : (u : E) * α ^ 2 = 1 := by simpa [hw_val3, hw_val2] using hval 0
        rw [hu1, one_mul] at h0; exact hα2_1 h0)
    · rfl
    · exact False.elim (one_ne_zero (α := E) (by simpa [hw_val3, hw_val4] using (hval 0).symm))
    · exact False.elim (mul_ne_zero hu0 hα0 (by simpa [hw_val4, hw_val0] using hval 0))
    · exact False.elim (hu0 (by simpa [hw_val4, hw_val1] using hval 0))
    · exact False.elim (mul_ne_zero hu0 hα2_0 (by simpa [hw_val4, hw_val2] using hval 0))
    · exact False.elim (hu0 (by simpa [hw_val4, hw_val3] using hval 0))
    · rfl
  let ePD : Fin 5 ≃ ℙ E D₀ := Equiv.ofBijective pMap
    ((Fintype.bijective_iff_injective_and_card pMap).mpr
      ⟨hpMap_inj, by rw [Fintype.card_fin, hPD₀_card]⟩)
  have hrk_w (m : Fin 5) : vecRank (ZMod 2) (wVec m) = (![2, 2, 2, 2, 1] : Fin 5 → ℕ) m := by
    fin_cases m
    · rw [hw_val0]; exact vecRank_gf4_triple_two (Or.inl ⟨hα0, hα2_0, hα2_α.symm⟩)
    · rw [hw_val1]; exact vecRank_gf4_triple_two (Or.inr (Or.inl ⟨one_ne_zero, hα0, hα1.symm⟩))
    · rw [hw_val2]; exact vecRank_gf4_triple_two (Or.inr (Or.inr ⟨hα2_0, hα0, hα2_α⟩))
    · rw [hw_val3]; exact vecRank_gf4_triple_two (Or.inl ⟨one_ne_zero, hα2_0, hα2_1.symm⟩)
    · rw [hw_val4]
      have hsmul : (![0, α ^ 2, α ^ 2] : Fin 3 → E) =
          (α ^ 2) • (algebraMap (ZMod 2) E ∘ (![0, 1, 1] : Fin 3 → ZMod 2)) := by
        ext j; fin_cases j <;> simp
      have hpos : 0 < vecRank (ZMod 2) (![0, α ^ 2, α ^ 2] : Fin 3 → E) :=
        Nat.pos_of_ne_zero fun h0r ↦
          hα2_0 (by simpa using congrFun (vecRank_eq_zero_iff.mp h0r) 1)
      have hle1 : vecRank (ZMod 2) (![0, α ^ 2, α ^ 2] : Fin 3 → E) ≤ 1 := by
        rw [hsmul, vecRank_smul hα2_0]; exact vecRank_algebraMap_comp_le_one _
      change vecRank (ZMod 2) (![0, α ^ 2, α ^ 2] : Fin 3 → E) = 1; omega
  have hrk_pMap (m : Fin 5) :
      vecRank (ZMod 2) (pMap m).rep.1 = (![2, 2, 2, 2, 1] : Fin 5 → ℕ) m := by
    have hmk : Projectivization.mk E (pMap m).rep (pMap m).rep_ne_zero = pMap m :=
      Projectivization.mk_rep (pMap m)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp hmk
    have hval : (pMap m).rep.1 = (u : E) • wVec m := by
      simpa [Units.smul_def] using congrArg Subtype.val hu.symm
    rw [hval, vecRank_smul u.ne_zero, hrk_w m]
  obtain ⟨eRearr, _, he_supp⟩ :=
    canonicalSimplex_vecSumRankSupport_rearrangement (F := ZMod 2) hHp b hc₀_mem hc₀0
  have hsub0 : 2 - Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))) = 0 := by
    rw [hs2]
  have hq0 : Projectivization.qSum (Nat.card E)
      (2 - Module.finrank E (Submodule.span E (U : Set (Fin 2 → E)))) = 0 := by
    rw [hsub0]; rfl
  have hp0 : Nat.card E ^
      (2 - Module.finrank E (Submodule.span E (U : Set (Fin 2 → E)))) = 1 := by
    rw [hsub0, pow_zero]
  let embInr : Fin 5 ≃ Fin (Projectivization.qSum (Nat.card E)
      (2 - Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))))) ⊕
      (Fin (Nat.card E ^ (2 - Module.finrank E (Submodule.span E (U : Set (Fin 2 → E))))) ×
        ℙ E D₀) :=
    { toFun := fun m ↦ Sum.inr (⟨0, by rw [hp0]; decide⟩, ePD m)
      invFun := by
        rintro (z | ⟨r, Q⟩)
        · exact Fin.elim0 (Fin.cast hq0 z)
        · exact ePD.symm Q
      left_inv := fun m ↦ by simp
      right_inv := by
        rintro (z | ⟨r, Q⟩)
        · exact Fin.elim0 (Fin.cast hq0 z)
        · simp only [ePD.apply_symm_apply]
          congr 1; refine Prod.ext ?_ rfl
          apply Fin.ext
          have hr : r.1 < 1 := r.2.trans_eq hp0
          change 0 = r.1; omega }
  let τ : Fin 5 ≃ Fin (simplexBlockCount E 2) := embInr.trans eRearr
  let σ : Equiv.Perm (Fin 5) := τ.trans (finCongr h5)
  have hlist_σ : vecRankList (ZMod 2) c₀ ∘ Fin.cast h5.symm =
      (![2, 2, 2, 2, 1] : Fin 5 → ℕ) ∘ σ.symm := by
    ext i
    have hi : Fin.cast h5.symm i = τ (σ.symm i) := by
      dsimp [σ]
      change (finCongr h5).symm i = τ (τ.symm ((finCongr h5).symm i))
      rw [τ.apply_symm_apply]
    rw [Function.comp_apply, Function.comp_apply, hi]
    change vecRank (ZMod 2) (c₀ (eRearr (Sum.inr (_, ePD (σ.symm i))))) = _
    rw [← finrank_vecBlockSupport]
    change Module.finrank (ZMod 2)
      ↥(vecSumRankSupport (ZMod 2) c₀ (eRearr (Sum.inr (_, ePD (σ.symm i))))) = _
    rw [he_supp, finrank_vecBlockSupport]
    exact hrk_pMap (σ.symm i)
  have hprof_c₀ : vecRankProfile (ZMod 2) c₀ = (![2, 2, 2, 2, 1] : Fin 5 → ℕ) ∘ Fin.cast h5 := by
    let p5 : Fin 5 → ℕ := vecRankProfile (ZMod 2) c₀ ∘ Fin.cast h5.symm
    let tgt : Fin 5 → ℕ := ![2, 2, 2, 2, 1]
    have hp5_anti : Antitone p5 := fun i j hij ↦ by
      have hij' : Fin.cast h5.symm i ≤ Fin.cast h5.symm j := by
        rwa [Fin.le_iff_val_le_val, Fin.val_cast, Fin.val_cast, ← Fin.le_iff_val_le_val]
      exact antitone_vecRankProfile (F := ZMod 2) c₀ hij'
    have htgt_anti : Antitone tgt := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [tgt] at hij ⊢
    let γ : Equiv.Perm (Fin 5) :=
      ((finCongr h5).symm.trans ((Tuple.sortDesc (vecRankList (ZMod 2) c₀)).trans
        (finCongr h5))).trans σ.symm
    have hp5_γ : p5 = tgt ∘ γ := by
      ext m; dsimp [p5, γ]
      rw [vecRankProfile_def, Function.comp_apply]
      have hcast : (Tuple.sortDesc (vecRankList (ZMod 2) c₀) (Fin.cast h5.symm m)) =
          Fin.cast h5.symm (finCongr h5
            (Tuple.sortDesc (vecRankList (ZMod 2) c₀) (Fin.cast h5.symm m))) := rfl
      rw [hcast, ← Function.comp_apply (f := vecRankList (ZMod 2) c₀) (g := Fin.cast h5.symm),
        hlist_σ]; rfl
    have hp5_eq : p5 = tgt := List.ofFn_injective
      (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ hp5_anti hij.le)
        (List.pairwise_ofFn.mpr fun _ _ hij ↦ htgt_anti hij.le)
        (hp5_γ ▸ γ.ofFn_comp_perm tgt))
    ext i
    simpa [p5, tgt] using congrFun hp5_eq (Fin.cast h5 i)
  obtain ⟨μ, hμ⟩ := hstd.isConstantRankProfile
  have hμ_eq : μ = (![2, 2, 2, 2, 1] : Fin 5 → ℕ) ∘ Fin.cast h5 := by
    rw [← hμ c₀ hc₀_mem hc₀0, hprof_c₀]
  rw [hμ_eq] at hμ
  have hwt9 : IsOneWeight (ZMod 2) C 9 := by
    have hsum9 : (∑ i : Fin (simplexBlockCount E 2),
        ((![2, 2, 2, 2, 1] : Fin 5 → ℕ) ∘ Fin.cast h5) i) = 9 := by
      have heq_sum := Fintype.sum_equiv (finCongr h5)
        (fun i ↦ ((![2, 2, 2, 2, 1] : Fin 5 → ℕ) ∘ Fin.cast h5) i)
        (![2, 2, 2, 2, 1] : Fin 5 → ℕ) (fun _ ↦ rfl)
      exact heq_sum.trans (by decide)
    have h1 := hμ.isOneWeight
    rwa [hsum9] at h1
  exact ⟨α, P, hP, hd, h0, U, h5, C, hmin, rfl, hcomp, rfl, hdimU, hstd, hwt9, hμ⟩

end Example67

end Papers.arxiv_2112_04989
