module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2111_10905.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laurent Phenomenon for Somos-4 and Dual Somos-4 Sequences

Formalizes Section 1 of `main.tex` (`arXiv:2111.10905`):
the Laurent property for the Somos-4 recurrence (`eq (lprop)`) and for the dual-number Somos-4
system (`eq (lp)` and the Lemma at `main.tex:323-334`), together with specialization and
uniqueness over commutative rings and fields and the integer corollary for the dual Somos-4
recurrences `eq (s4be)` and `eq (s4al)` (`main.tex:253-255`).

## Main declarations

- `Papers.arxiv_2111_10905.univSomos4`, `Papers.arxiv_2111_10905.isSomos4_univSomos4`:
  universal Somos-4 sequence in `ℤ[α, β, x₀^{±1}, x₁^{±1}, x₂^{±1}, x₃^{±1}]`.
- `Papers.arxiv_2111_10905.evalSomos4`, `Papers.arxiv_2111_10905.evalSomos4_isSomos4`,
  `Papers.arxiv_2111_10905.evalSomos4_unique`,
  `Papers.arxiv_2111_10905.evalSomos4_unique_field`:
  specialization of the universal Somos-4 Laurent polynomials and uniqueness for unit-valued or
  nonvanishing orbits.
- `Papers.arxiv_2111_10905.univDualEven`, `Papers.arxiv_2111_10905.univDualOdd`,
  `Papers.arxiv_2111_10905.isSomos4_univDualEven`,
  `Papers.arxiv_2111_10905.isOddSomos4_univDual`:
  universal even and odd Somos-4 Laurent polynomials in
  `ℤ[α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃, x₀^{±1}, x₁^{±1}, x₂^{±1}, x₃^{±1}]`.
- `Papers.arxiv_2111_10905.evalDualSomos4`, `Papers.arxiv_2111_10905.evalDualSomos4_unique`,
  `Papers.arxiv_2111_10905.evalDualSomos4_unique_field`,
  `Papers.arxiv_2111_10905.evalSomos4_dualNumber_fst`,
  `Papers.arxiv_2111_10905.evalSomos4_dualNumber_snd`,
  `Papers.arxiv_2111_10905.dualSomos4_int_of_charZero`,
  `Papers.arxiv_2111_10905.dualSomos4_s4be_int`,
  `Papers.arxiv_2111_10905.dualSomos4_s4al_int`:
  specialization, uniqueness, dual-number identification, and the integer corollary for dual
  Somos-4 sequences.

## Source correspondence

Formalizes `eq (lprop)` (`main.tex:218-220`), the integer corollary for `eq (s4be)` and
`eq (s4al)` (`main.tex:253-255`), global orbit existence from dual units (`main.tex:288-290`),
and `eq (lp)` together with the Section 1 Laurent lemma (`main.tex:317-334`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

open PaperLib

noncomputable section

private abbrev Somos4Poly := MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ)

private abbrev DualSomos4Poly := MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 8) ℤ)

/-! ### Laurent Polynomial Ring Infrastructure: Extensionality, Domain, and UFD -/

section DomainUFD

private lemma single_eq_C_mul_prod_XPow {R : Type*} [CommRing R]
    (m : Fin 4 →₀ ℤ) (r : R) :
    AddMonoidAlgebra.single m r =
      MvLaurentPolynomial.C r * ∏ i : Fin 4, MvLaurentPolynomial.XPow i (m i) := by
  have hexp : m = ∑ i : Fin 4, Finsupp.single i (m i) := by ext j; simp
  have hprod : ∀ t : Finset (Fin 4),
      (∏ i ∈ t, (MvLaurentPolynomial.XPow i (m i) : MvLaurentPolynomial (Fin 4) R)) =
        AddMonoidAlgebra.single (∑ i ∈ t, Finsupp.single i (m i)) 1 := fun t ↦ by
    induction t using Finset.induction with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        MvLaurentPolynomial.XPow_def, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod Finset.univ, ← hexp, MvLaurentPolynomial.C_mul_single, mul_one]

private lemma mvLaurent_mvPoly_ringHom_ext {d : ℕ} {A : Type*} [CommRing A]
    {f g : MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin d) ℤ) →+* A}
    (hX_poly : ∀ j : Fin d,
      f (MvLaurentPolynomial.C (MvPolynomial.X j)) =
        g (MvLaurentPolynomial.C (MvPolynomial.X j)))
    (hX_laur : ∀ i : Fin 4, f (MvLaurentPolynomial.X i) = g (MvLaurentPolynomial.X i)) :
    f = g := by
  have hC : ∀ p : MvPolynomial (Fin d) ℤ,
      f (MvLaurentPolynomial.C p) = g (MvLaurentPolynomial.C p) :=
    RingHom.congr_fun (MvPolynomial.ringHom_ext (f := f.comp MvLaurentPolynomial.C)
      (g := g.comp MvLaurentPolynomial.C)
      (fun n ↦ by simp only [eq_intCast, map_intCast]) hX_poly)
  have hXInv : ∀ i : Fin 4, f (MvLaurentPolynomial.XInv i) = g (MvLaurentPolynomial.XInv i) := by
    intro i
    have hmul : f (MvLaurentPolynomial.X i) * f (MvLaurentPolynomial.XInv i) = 1 := by
      rw [← map_mul, MvLaurentPolynomial.X_mul_XInv, map_one]
    have hmul' : g (MvLaurentPolynomial.X i) * g (MvLaurentPolynomial.XInv i) = 1 := by
      rw [← map_mul, MvLaurentPolynomial.X_mul_XInv, map_one]
    calc f (MvLaurentPolynomial.XInv i)
        = (g (MvLaurentPolynomial.XInv i) * g (MvLaurentPolynomial.X i)) *
            f (MvLaurentPolynomial.XInv i) := by rw [mul_comm (g _), hmul', one_mul]
      _ = g (MvLaurentPolynomial.XInv i) *
            (f (MvLaurentPolynomial.X i) * f (MvLaurentPolynomial.XInv i)) := by
          rw [← hX_laur i, mul_assoc]
      _ = g (MvLaurentPolynomial.XInv i) := by rw [hmul, mul_one]
  have hXPow : ∀ (i : Fin 4) (k : ℤ),
      f (MvLaurentPolynomial.XPow i k) = g (MvLaurentPolynomial.XPow i k) := fun i k ↦ by
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, MvLaurentPolynomial.XPow_natCast, map_pow, map_pow, hX_laur i]
    | negSucc n =>
      change f (MvLaurentPolynomial.XPow i (-((n + 1 : ℕ) : ℤ))) =
        g (MvLaurentPolynomial.XPow i (-((n + 1 : ℕ) : ℤ)))
      rw [MvLaurentPolynomial.XPow_neg_natCast, map_pow, map_pow, hXInv i]
  refine RingHom.ext fun p ↦ ?_
  induction p using MvLaurentPolynomial.induction_on' with
  | h_single m r =>
    rw [single_eq_C_mul_prod_XPow m r, map_mul, map_mul, hC r, map_prod, map_prod]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ hXPow i (m i))
  | h_add a b ha hb => simp [map_add, ha, hb]

private lemma isDomain_mvLaurent_fin4 {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvLaurentPolynomial (Fin 4) R) := by
  have : NoZeroDivisors (MvLaurentPolynomial (Fin 4) R) := inferInstance
  exact NoZeroDivisors.to_isDomain _

private instance instIsDomainSomos4Poly : IsDomain Somos4Poly :=
  isDomain_mvLaurent_fin4

private def xProd : MvPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ) :=
  ∏ i : Fin 4, MvPolynomial.X i

private def somos4LocMap :
    (Submonoid.powers xProd).LocalizationMap Somos4Poly where
  toFun := MvLaurentPolynomial.toLaurentAlg
  map_mul' := map_mul _
  isLocalizationMap :=
    { map_units := fun ⟨_, k, rfl⟩ ↦ by
        change IsUnit (MvLaurentPolynomial.toLaurentAlg (xProd ^ k))
        rw [map_pow, xProd, map_prod]
        refine IsUnit.pow _ (Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
          fun i _ ↦ ?_)
        rw [MvLaurentPolynomial.toLaurentAlg_X]
        exact MvLaurentPolynomial.isUnit_X i
      surj := fun z ↦ by
        induction z using MvLaurentPolynomial.induction_on' with
        | h_single m r =>
          let k : ℕ := ∑ i : Fin 4, (-m i).toNat
          have hk : ∀ i : Fin 4, 0 ≤ m i + (k : ℤ) := fun i ↦ by
            have := Finset.single_le_sum (f := fun j : Fin 4 ↦ (-m j).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          let q : MvPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ) :=
            MvPolynomial.C r * ∏ i : Fin 4, MvPolynomial.X i ^ (m i + (k : ℤ)).toNat
          refine ⟨(q, ⟨xProd ^ k, k, rfl⟩), ?_⟩
          change AddMonoidAlgebra.single m r * MvLaurentPolynomial.toLaurentAlg (xProd ^ k) =
            MvLaurentPolynomial.toLaurentAlg q
          rw [single_eq_C_mul_prod_XPow, xProd, map_pow, map_prod,
            show q = MvPolynomial.C r * _ from rfl, map_mul, MvLaurentPolynomial.toLaurentAlg_C,
            map_prod, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
          rw [MvLaurentPolynomial.toLaurentAlg_X, map_pow, MvLaurentPolynomial.toLaurentAlg_X,
            ← MvLaurentPolynomial.XPow_natCast, ← MvLaurentPolynomial.XPow_natCast,
            ← MvLaurentPolynomial.XPow_add]
          congr 1; have := hk i; omega
        | h_add p q hp hq =>
          obtain ⟨⟨p', ⟨up, hp_mem⟩⟩, hp_eq⟩ := hp
          obtain ⟨⟨q', ⟨uq, hq_mem⟩⟩, hq_eq⟩ := hq
          refine ⟨(p' * uq + q' * up, ⟨up * uq, Submonoid.mul_mem _ hp_mem hq_mem⟩), ?_⟩
          change (p + q) * MvLaurentPolynomial.toLaurentAlg (up * uq) =
            MvLaurentPolynomial.toLaurentAlg (p' * uq + q' * up)
          have hp' : p * MvLaurentPolynomial.toLaurentAlg up =
              MvLaurentPolynomial.toLaurentAlg p' := hp_eq
          have hq' : q * MvLaurentPolynomial.toLaurentAlg uq =
              MvLaurentPolynomial.toLaurentAlg q' := hq_eq
          rw [map_add, map_mul, map_mul, map_mul, add_mul]
          calc p * (MvLaurentPolynomial.toLaurentAlg up * MvLaurentPolynomial.toLaurentAlg uq) +
                q * (MvLaurentPolynomial.toLaurentAlg up * MvLaurentPolynomial.toLaurentAlg uq)
              = (p * MvLaurentPolynomial.toLaurentAlg up) * MvLaurentPolynomial.toLaurentAlg uq +
                  (q * MvLaurentPolynomial.toLaurentAlg uq) *
                    MvLaurentPolynomial.toLaurentAlg up := by ring
            _ = _ := by rw [hp', hq']
      exists_of_eq := fun h ↦ ⟨1, by simp [MvLaurentPolynomial.toLaurentAlg_injective h]⟩ }

private theorem ufm_somos4Poly : UniqueFactorizationMonoid Somos4Poly :=
  somos4LocMap.uniqueFactorizationMonoid

end DomainUFD

/-! ### Primality of `α` and `β` and Specializations -/

section PrimesAndSpec

private def alpha0 : Somos4Poly := MvLaurentPolynomial.C (MvPolynomial.X 0)

private def beta0 : Somos4Poly := MvLaurentPolynomial.C (MvPolynomial.X 1)

private def evalKillPoly (j : Fin 2) : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
    (fun i ↦ if i = j then 0 else Polynomial.X)

private lemma coeff_evalKillPoly (j : Fin 2) (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (evalKillPoly j p).coeff k = p.coeff (Finsupp.single (1 - j) k) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [evalKillPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      Fin.prod_univ_two, eq_intCast, ← Polynomial.C_eq_intCast, MvPolynomial.coeff_monomial]
    have hj : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | _, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    have hkill0 : (if (0 : Fin 2) = j then (0 : Polynomial ℤ) else Polynomial.X) ^ s 0 *
        (if (1 : Fin 2) = j then (0 : Polynomial ℤ) else Polynomial.X) ^ s 1 =
        if s j = 0 then Polynomial.X ^ s (1 - j) else 0 := by
      rcases hj with rfl | rfl
      · by_cases hs0 : s 0 = 0 <;> simp [hs0]
      · by_cases hs1 : s 1 = 0 <;> simp [hs1]
    rw [hkill0]
    by_cases hsj : s j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsj).elim, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hk hsing hsing
      · rfl
      · exfalso; exact hsing (by rcases hj with rfl | rfl <;> (ext i; fin_cases i <;> simp_all))
      · exfalso; exact hk (by rw [hsing]; simp)
      · rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hsj h).elim, mul_zero, Polynomial.coeff_zero]
      exact (ite_eq_right_iff.mpr fun hsing ↦
        False.elim (hsj (by rw [hsing]; rcases hj with rfl | rfl <;> simp))).symm
  | add p q hp hq => simp [map_add, hp, hq]

private lemma X_dvd_of_evalKillPoly {j : Fin 2} {p : MvPolynomial (Fin 2) ℤ}
    (hp : evalKillPoly j p = 0) : MvPolynomial.X j ∣ p := by
  have hsupp : ∀ s ∈ p.support, 1 ≤ s j := fun s hs ↦ by
    by_contra hlt
    have hsj : s j = 0 := by omega
    have hsing : s = Finsupp.single (1 - j) (s (1 - j)) := by
      rcases j with ⟨_ | _ | _, _⟩
      · change s 0 = 0 at hsj; ext i; fin_cases i <;> simp [hsj]
      · change s 1 = 0 at hsj; ext i; fin_cases i <;> simp [hsj]
      · omega
    exact MvPolynomial.mem_support_iff.mp hs (by
      rw [hsing, ← coeff_evalKillPoly j p (s (1 - j)), hp, Polynomial.coeff_zero])
  refine ⟨∑ s ∈ p.support, MvPolynomial.monomial (s - Finsupp.single j 1) (p.coeff s), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (MvPolynomial.monomial · (p.coeff s)) ?_
  ext i
  by_cases hij : i = j
  · subst hij; have := hsupp s hs; simp; omega
  · simp [hij]

private lemma prime_C_X (j : Fin 2) :
    Prime (MvLaurentPolynomial.C (MvPolynomial.X j) : Somos4Poly) := by
  let killJ : Somos4Poly →+* MvLaurentPolynomial (Fin 4) (Polynomial ℤ) :=
    MvLaurentPolynomial.mapRingHom (evalKillPoly j)
  have hJ : killJ (MvLaurentPolynomial.C (MvPolynomial.X j)) = 0 := by
    rw [MvLaurentPolynomial.mapRingHom_C, show evalKillPoly j (MvPolynomial.X j) = 0 by
      simp [evalKillPoly], map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [MvLaurentPolynomial.C_eq_zero] at h0; exact MvPolynomial.X_ne_zero j h0
  · rintro ⟨u, hu⟩
    have hu1 : killJ (u : Somos4Poly) * killJ (↑u⁻¹ : Somos4Poly) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hu, hJ, zero_mul] at hu1
    exact one_ne_zero hu1.symm
  · intro f g ⟨h, hfg⟩
    have hkill : killJ f * killJ g = 0 := by rw [← map_mul, hfg, map_mul, hJ, zero_mul]
    have : IsDomain (MvLaurentPolynomial (Fin 4) (Polynomial ℤ)) := isDomain_mvLaurent_fin4
    have dvd_of_kill : ∀ p : Somos4Poly, killJ p = 0 →
        MvLaurentPolynomial.C (MvPolynomial.X j) ∣ p := fun p hp ↦ by
      have hdiv : ∀ m : Fin 4 →₀ ℤ, ∃ q, p.coeff m = MvPolynomial.X j * q := fun m ↦
        X_dvd_of_evalKillPoly (by
          rw [← MvLaurentPolynomial.coeff_mapRingHom (evalKillPoly j) p m]
          change (killJ p).coeff m = 0; rw [hp]; rfl)
      choose q hq using hdiv
      refine ⟨∑ m ∈ p.coeff.support, AddMonoidAlgebra.single m (q m), ?_⟩
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [MvLaurentPolynomial.C_mul_single, ← hq m]
    rcases mul_eq_zero.mp hkill with hf | hg
    · exact Or.inl (dvd_of_kill f hf)
    · exact Or.inr (dvd_of_kill g hg)

private def phi10 : Somos4Poly →+* MvLaurentPolynomial (Fin 4) ℤ :=
  MvLaurentPolynomial.mapRingHom (MvPolynomial.eval ![1, 0])

private def phi01 : Somos4Poly →+* MvLaurentPolynomial (Fin 4) ℤ :=
  MvLaurentPolynomial.mapRingHom (MvPolynomial.eval ![0, 1])

@[simp] private lemma phi10_alpha0 : phi10 alpha0 = 1 := by
  rw [phi10, alpha0, MvLaurentPolynomial.mapRingHom_C]; simp

@[simp] private lemma phi10_beta0 : phi10 beta0 = 0 := by
  rw [phi10, beta0, MvLaurentPolynomial.mapRingHom_C]; simp

@[simp] private lemma phi01_alpha0 : phi01 alpha0 = 0 := by
  rw [phi01, alpha0, MvLaurentPolynomial.mapRingHom_C]; simp

@[simp] private lemma phi01_beta0 : phi01 beta0 = 1 := by
  rw [phi01, beta0, MvLaurentPolynomial.mapRingHom_C]; simp

private def exp10 : ℕ → (Fin 4 →₀ ℤ)
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single 1 1
  | 2 => Finsupp.single 2 1
  | 3 => Finsupp.single 3 1
  | n + 4 => exp10 (n + 3) + exp10 (n + 1) - exp10 n

private def exp01 : ℕ → (Fin 4 →₀ ℤ)
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single 1 1
  | 2 => Finsupp.single 2 1
  | 3 => Finsupp.single 3 1
  | n + 4 => exp01 (n + 2) + exp01 (n + 2) - exp01 n

private def u10 (n : ℕ) : MvLaurentPolynomial (Fin 4) ℤ :=
  AddMonoidAlgebra.single (exp10 n) 1

private def u01 (n : ℕ) : MvLaurentPolynomial (Fin 4) ℤ :=
  AddMonoidAlgebra.single (exp01 n) 1

private lemma isUnit_single_one (e : Fin 4 →₀ ℤ) :
    IsUnit (AddMonoidAlgebra.single e (1 : ℤ) : MvLaurentPolynomial (Fin 4) ℤ) :=
  ⟨⟨AddMonoidAlgebra.single e 1, AddMonoidAlgebra.single (-e) 1,
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def],
    by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]⟩, rfl⟩

private lemma u10_mul (n : ℕ) : u10 (n + 4) * u10 n = u10 (n + 3) * u10 (n + 1) := by
  simp [u10, exp10, AddMonoidAlgebra.single_mul_single]

private lemma u01_mul (n : ℕ) : u01 (n + 4) * u01 n = u01 (n + 2) ^ 2 := by
  simp [u01, exp01, sq, AddMonoidAlgebra.single_mul_single]

end PrimesAndSpec

/-! ### Caterpillar Identity and Laurent Proof for Somos-4 -/

section Somos4LaurentProof

private lemma caterpillar_identity {R : Type*} [CommRing R]
    (α β xm4 xm3 xm2 xm1 xm xp1 xp2 xp3 : R)
    (hE0 : xm * xm4 = α * xm1 * xm3 + β * xm2 ^ 2)
    (hE1 : xp1 * xm3 = α * xm * xm2 + β * xm1 ^ 2)
    (hE2 : xp2 * xm2 = α * xp1 * xm1 + β * xm ^ 2)
    (hE3 : xp3 * xm1 = α * xp2 * xm + β * xp1 ^ 2) :
    let A1 := α * xm2
    let A2 := α * xm1 * A1 + β * xm3 * xm
    let A3 := α * xm3 ^ 2 * xp2 + 2 * β ^ 2 * xm1 ^ 2 * A1 + β * xm * A1 ^ 2
    let Q :=
      α * β ^ 3 * xm1 ^ 6 * xm4 +
        α * xm2 ^ 2 * (β ^ 3 * xm1 ^ 4 * A1 + β * xm1 ^ 2 * A3 + xm * A3 * A1) +
        β * xm3 * xm1 * (2 * α * β * xm1 ^ 3 * A2 + xm * A2 ^ 2)
    xm3 ^ 3 * xm2 ^ 2 * xm1 * (α * xp3 * xp1 + β * xp2 ^ 2) = xm * Q := by
  intro A1 A2 A3 Q
  have step1 : xp1 * xm3 = xm * A1 + β * xm1 ^ 2 := by linear_combination hE1
  have step2 : xp2 * xm2 * xm3 = xm * A2 + α * β * xm1 ^ 3 := by
    calc xp2 * xm2 * xm3 = (α * xp1 * xm1 + β * xm ^ 2) * xm3 := by rw [hE2]
      _ = α * (xp1 * xm3) * xm1 + β * xm ^ 2 * xm3 := by ring
      _ = α * (xm * A1 + β * xm1 ^ 2) * xm1 + β * xm ^ 2 * xm3 := by rw [step1]
      _ = xm * A2 + α * β * xm1 ^ 3 := by dsimp [A2]; ring
  have step3 : xp3 * xm1 * xm3 ^ 2 = xm * A3 + β ^ 3 * xm1 ^ 4 := by
    calc xp3 * xm1 * xm3 ^ 2 = (α * xp2 * xm + β * xp1 ^ 2) * xm3 ^ 2 := by rw [hE3]
      _ = α * xm * xm3 ^ 2 * xp2 + β * (xp1 * xm3) ^ 2 := by ring
      _ = α * xm * xm3 ^ 2 * xp2 + β * (xm * A1 + β * xm1 ^ 2) ^ 2 := by rw [step1]
      _ = xm * A3 + β ^ 3 * xm1 ^ 4 := by dsimp [A3]; ring
  calc xm3 ^ 3 * xm2 ^ 2 * xm1 * (α * xp3 * xp1 + β * xp2 ^ 2)
      = α * xm2 ^ 2 * (xp3 * xm1 * xm3 ^ 2) * (xp1 * xm3) +
          β * xm3 * xm1 * (xp2 * xm2 * xm3) ^ 2 := by ring
    _ = α * xm2 ^ 2 * (xm * A3 + β ^ 3 * xm1 ^ 4) * (xm * A1 + β * xm1 ^ 2) +
          β * xm3 * xm1 * (xm * A2 + α * β * xm1 ^ 3) ^ 2 := by rw [step3, step1, step2]
    _ = α * β ^ 3 * xm1 ^ 6 * (α * xm1 * xm3 + β * xm2 ^ 2) + xm *
          (α * xm2 ^ 2 * (β ^ 3 * xm1 ^ 4 * A1 + β * xm1 ^ 2 * A3 + xm * A3 * A1) +
            β * xm3 * xm1 * (2 * α * β * xm1 ^ 3 * A2 + xm * A2 ^ 2)) := by ring
    _ = α * β ^ 3 * xm1 ^ 6 * (xm * xm4) + xm *
          (α * xm2 ^ 2 * (β ^ 3 * xm1 ^ 4 * A1 + β * xm1 ^ 2 * A3 + xm * A3 * A1) +
            β * xm3 * xm1 * (2 * α * β * xm1 ^ 3 * A2 + xm * A2 ^ 2)) := by rw [← hE0]
    _ = xm * Q := by dsimp [Q]; ring

private abbrev FracSomos4 := FractionRing Somos4Poly

private def seqK : ℕ → FracSomos4
  | 0 => algebraMap Somos4Poly FracSomos4 (MvLaurentPolynomial.X 0)
  | 1 => algebraMap Somos4Poly FracSomos4 (MvLaurentPolynomial.X 1)
  | 2 => algebraMap Somos4Poly FracSomos4 (MvLaurentPolynomial.X 2)
  | 3 => algebraMap Somos4Poly FracSomos4 (MvLaurentPolynomial.X 3)
  | n + 4 =>
      (algebraMap Somos4Poly FracSomos4 alpha0 * seqK (n + 3) * seqK (n + 1) +
        algebraMap Somos4Poly FracSomos4 beta0 * seqK (n + 2) ^ 2) / seqK n

private lemma isRelPrime_of_phi10_phi01 {P : Somos4Poly} {u1 u2 : MvLaurentPolynomial (Fin 4) ℤ}
    (h10 : phi10 P = u1) (hu1 : IsUnit u1) (h01 : phi01 P = u2) (hu2 : IsUnit u2) :
    IsRelPrime P alpha0 ∧ IsRelPrime P beta0 := by
  have ha : ¬ alpha0 ∣ P := by
    rintro ⟨q, hq⟩
    have h0 := congrArg phi01 hq
    rw [h01, map_mul, phi01_alpha0, zero_mul] at h0
    exact hu2.ne_zero h0
  have hb : ¬ beta0 ∣ P := by
    rintro ⟨q, hq⟩
    have h0 := congrArg phi10 hq
    rw [h10, map_mul, phi10_beta0, zero_mul] at h0
    exact hu1.ne_zero h0
  exact ⟨((prime_C_X 0).irreducible.isRelPrime_iff_not_dvd.mpr ha).symm,
    ((prime_C_X 1).irreducible.isRelPrime_iff_not_dvd.mpr hb).symm⟩

private lemma isRelPrime_step {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]
    {α β P P0 P1 P2 P3 : R}
    (hrec : P * P0 = α * P3 * P1 + β * P2 ^ 2)
    (h1b : IsRelPrime P1 β) (h2a : IsRelPrime P2 α) (h3b : IsRelPrime P3 β)
    (h12 : IsRelPrime P2 P1) (h23 : IsRelPrime P3 P2) :
    IsRelPrime P P3 ∧ IsRelPrime P P2 ∧ IsRelPrime P P1 := by
  have hdvd1 : ∀ {d}, d ∣ P → d ∣ P3 → d ∣ β * P2 ^ 2 := fun hdP hd3 ↦ by
    rw [show β * P2 ^ 2 = P * P0 - α * P3 * P1 by linear_combination -hrec]
    exact dvd_sub (dvd_mul_of_dvd_left hdP _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd3 _) _)
  have hdvd2 : ∀ {d}, d ∣ P → d ∣ P2 → d ∣ α * P3 * P1 := fun hdP hd2 ↦ by
    rw [show α * P3 * P1 = P * P0 - β * P2 ^ 2 by linear_combination -hrec]
    exact dvd_sub (dvd_mul_of_dvd_left hdP _) (dvd_mul_of_dvd_right (hd2.pow two_ne_zero) _)
  have hdvd3 : ∀ {d}, d ∣ P → d ∣ P1 → d ∣ β * P2 ^ 2 := fun hdP hd1 ↦ by
    rw [show β * P2 ^ 2 = P * P0 - α * P3 * P1 by linear_combination -hrec]
    exact dvd_sub (dvd_mul_of_dvd_left hdP _) (dvd_mul_of_dvd_right hd1 _)
  exact ⟨fun _ hdP hd3 ↦ (h3b.mul_right h23.pow_right) hd3 (hdvd1 hdP hd3),
    fun _ hdP hd2 ↦ ((h2a.mul_right h23.symm).mul_right h12) hd2 (hdvd2 hdP hd2),
    fun _ hdP hd1 ↦ (h1b.mul_right h12.symm.pow_right) hd1 (hdvd3 hdP hd1)⟩

private lemma seqK_rec_of_eq {j : ℕ} {A B C D E : Somos4Poly}
    (hA : seqK j = algebraMap Somos4Poly FracSomos4 A)
    (hB : seqK (j + 1) = algebraMap Somos4Poly FracSomos4 B)
    (hC : seqK (j + 2) = algebraMap Somos4Poly FracSomos4 C)
    (hD : seqK (j + 3) = algebraMap Somos4Poly FracSomos4 D)
    (hE : seqK (j + 4) = algebraMap Somos4Poly FracSomos4 E)
    (h10A : phi10 A = u10 j) :
    E * A = alpha0 * D * B + beta0 * C ^ 2 := by
  let ι := algebraMap Somos4Poly FracSomos4
  have hinj := IsFractionRing.injective Somos4Poly FracSomos4
  have hAne : A ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at h10A; exact (isUnit_single_one _).ne_zero h10A.symm
  have hKA_ne : seqK j ≠ 0 := by
    rw [hA]; exact mt (fun h ↦ hinj (h.trans (map_zero ι).symm)) hAne
  have hKrec : seqK (j + 4) * seqK j =
      ι alpha0 * seqK (j + 3) * seqK (j + 1) + ι beta0 * seqK (j + 2) ^ 2 := by
    rw [seqK, div_mul_cancel₀ _ hKA_ne]
  rw [hA, hB, hC, hD, hE] at hKrec
  exact hinj (by simpa [map_mul, map_add, map_pow] using hKrec)

private lemma seqN_exists :
    ∀ n : ℕ, ∃ P : Somos4Poly,
      seqK n = algebraMap Somos4Poly FracSomos4 P ∧
      phi10 P = u10 n ∧
      phi01 P = u01 n ∧
      (∀ k : ℕ, k < n → n ≤ k + 3 → ∀ Q : Somos4Poly,
        seqK k = algebraMap Somos4Poly FracSomos4 Q → IsRelPrime P Q) := by
  let ι := algebraMap Somos4Poly FracSomos4
  have hinj : Function.Injective ι := IsFractionRing.injective Somos4Poly FracSomos4
  have : UniqueFactorizationMonoid Somos4Poly := ufm_somos4Poly
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · exact ⟨MvLaurentPolynomial.X 0, rfl, by simp [phi10, u10, exp10, MvLaurentPolynomial.X_def],
        by simp [phi01, u01, exp01, MvLaurentPolynomial.X_def], fun _ hk ↦ by omega⟩
    · exact ⟨MvLaurentPolynomial.X 1, rfl, by simp [phi10, u10, exp10, MvLaurentPolynomial.X_def],
        by simp [phi01, u01, exp01, MvLaurentPolynomial.X_def],
        fun _ _ _ _ _ ↦ (MvLaurentPolynomial.isUnit_X 1).isRelPrime_left⟩
    · exact ⟨MvLaurentPolynomial.X 2, rfl, by simp [phi10, u10, exp10, MvLaurentPolynomial.X_def],
        by simp [phi01, u01, exp01, MvLaurentPolynomial.X_def],
        fun _ _ _ _ _ ↦ (MvLaurentPolynomial.isUnit_X 2).isRelPrime_left⟩
    · exact ⟨MvLaurentPolynomial.X 3, rfl, by simp [phi10, u10, exp10, MvLaurentPolynomial.X_def],
        by simp [phi01, u01, exp01, MvLaurentPolynomial.X_def],
        fun _ _ _ _ _ ↦ (MvLaurentPolynomial.isUnit_X 3).isRelPrime_left⟩
    · obtain ⟨Pm, hKm, h10m, h01m, hPm_rel⟩ := ih m (by omega)
      obtain ⟨Pm1, hKm1, h10m1, h01m1, _⟩ := ih (m + 1) (by omega)
      obtain ⟨Pm2, hKm2, h10m2, h01m2, hPm2_rel⟩ := ih (m + 2) (by omega)
      obtain ⟨Pm3, hKm3, h10m3, h01m3, hPm3_rel⟩ := ih (m + 3) (by omega)
      have hPm_ne : Pm ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at h10m; exact (isUnit_single_one _).ne_zero h10m.symm
      have ⟨_, h1b⟩ :=
        isRelPrime_of_phi10_phi01 h10m1 (isUnit_single_one _) h01m1 (isUnit_single_one _)
      have ⟨h2a, _⟩ :=
        isRelPrime_of_phi10_phi01 h10m2 (isUnit_single_one _) h01m2 (isUnit_single_one _)
      have ⟨_, h3b⟩ :=
        isRelPrime_of_phi10_phi01 h10m3 (isUnit_single_one _) h01m3 (isUnit_single_one _)
      have h12 : IsRelPrime Pm2 Pm1 := hPm2_rel (m + 1) (by omega) (by omega) Pm1 hKm1
      have h23 : IsRelPrime Pm3 Pm2 := hPm3_rel (m + 2) (by omega) (by omega) Pm2 hKm2
      let N1 : Somos4Poly := alpha0 * Pm3 * Pm1 + beta0 * Pm2 ^ 2
      have hP_div : Pm ∣ N1 := by
        by_cases hm4 : m < 4
        · have hunit_m : IsUnit Pm := by
            rcases m with _ | _ | _ | _ | _
            · rw [hinj hKm.symm]; exact MvLaurentPolynomial.isUnit_X 0
            · rw [hinj hKm.symm]; exact MvLaurentPolynomial.isUnit_X 1
            · rw [hinj hKm.symm]; exact MvLaurentPolynomial.isUnit_X 2
            · rw [hinj hKm.symm]; exact MvLaurentPolynomial.isUnit_X 3
            · omega
          exact hunit_m.dvd
        · obtain ⟨Pm_4, hKm_4, h10m_4, _, _⟩ := ih (m - 4) (by omega)
          obtain ⟨Pm_3, hKm_3, h10m_3, _, _⟩ := ih (m - 3) (by omega)
          obtain ⟨Pm_2, hKm_2, h10m_2, _, _⟩ := ih (m - 2) (by omega)
          obtain ⟨Pm_1, hKm_1, h10m_1, _, _⟩ := ih (m - 1) (by omega)
          have hE0 := seqK_rec_of_eq hKm_4 (by rwa [show m - 4 + 1 = m - 3 by omega])
            (by rwa [show m - 4 + 2 = m - 2 by omega])
            (by rwa [show m - 4 + 3 = m - 1 by omega])
            (by rwa [show m - 4 + 4 = m by omega]) h10m_4
          have hE1 := seqK_rec_of_eq hKm_3 (by rwa [show m - 3 + 1 = m - 2 by omega])
            (by rwa [show m - 3 + 2 = m - 1 by omega])
            (by rwa [show m - 3 + 3 = m by omega])
            (by rwa [show m - 3 + 4 = m + 1 by omega]) h10m_3
          have hE2 := seqK_rec_of_eq hKm_2 (by rwa [show m - 2 + 1 = m - 1 by omega])
            (by rwa [show m - 2 + 2 = m by omega])
            (by rwa [show m - 2 + 3 = m + 1 by omega])
            (by rwa [show m - 2 + 4 = m + 2 by omega]) h10m_2
          have hE3 := seqK_rec_of_eq hKm_1 (by rwa [show m - 1 + 1 = m by omega])
            (by rwa [show m - 1 + 2 = m + 1 by omega])
            (by rwa [show m - 1 + 3 = m + 2 by omega])
            (by rwa [show m - 1 + 4 = m + 3 by omega]) h10m_1
          have hcat := caterpillar_identity alpha0 beta0 Pm_4 Pm_3 Pm_2 Pm_1 Pm Pm1 Pm2 Pm3
            hE0 hE1 hE2 hE3
          dsimp only at hcat
          have hdvd_mul : Pm ∣ N1 * (Pm_3 ^ 3 * Pm_2 ^ 2 * Pm_1) :=
            ⟨_, by rw [mul_comm N1, hcat]⟩
          have hr1 := hPm_rel (m - 1) (by omega) (by omega) Pm_1 hKm_1
          have hr2 := hPm_rel (m - 2) (by omega) (by omega) Pm_2 hKm_2
          have hr3 := hPm_rel (m - 3) (by omega) (by omega) Pm_3 hKm_3
          exact ((hr3.pow_right.mul_right hr2.pow_right).mul_right hr1).dvd_of_dvd_mul_right
            hdvd_mul
      obtain ⟨P, hNP⟩ := hP_div
      have hP_rec : P * Pm = N1 := by rw [mul_comm, hNP]
      have hKP : seqK (m + 4) = ι P := by
        rw [seqK, hKm3, hKm2, hKm1, hKm,
          div_eq_iff (mt (fun h ↦ hinj (h.trans (map_zero ι).symm)) hPm_ne)]
        have : ι P * ι Pm = ι alpha0 * ι Pm3 * ι Pm1 + ι beta0 * ι Pm2 ^ 2 := by
          rw [← map_mul, hP_rec]; simp [N1, map_add, map_mul, map_pow]
        exact this.symm
      have h10P : phi10 P = u10 (m + 4) := by
        have h := congrArg phi10 hP_rec
        rw [map_mul, h10m, mul_comm (phi10 P), show phi10 N1 = u10 (m + 3) * u10 (m + 1) by
          simp [N1, h10m1, h10m3], ← u10_mul m, mul_comm (u10 (m + 4))] at h
        exact (isUnit_single_one _).mul_left_cancel h
      have h01P : phi01 P = u01 (m + 4) := by
        have h := congrArg phi01 hP_rec
        rw [map_mul, h01m, mul_comm (phi01 P), show phi01 N1 = u01 (m + 2) ^ 2 by
          simp [N1, h01m2], ← u01_mul m, mul_comm (u01 (m + 4))] at h
        exact (isUnit_single_one _).mul_left_cancel h
      have ⟨hrel3, hrel2, hrel1⟩ := isRelPrime_step hP_rec h1b h2a h3b h12 h23
      refine ⟨P, hKP, h10P, h01P, fun k hk1 hk2 Q hKQ ↦ ?_⟩
      by_cases hk3 : k = m + 3
      · subst hk3; rwa [hinj (hKQ.symm.trans hKm3)]
      · by_cases hk2' : k = m + 2
        · subst hk2'; rwa [hinj (hKQ.symm.trans hKm2)]
        · have hk1' : k = m + 1 := by omega
          subst hk1'; rwa [hinj (hKQ.symm.trans hKm1)]

private def seqN (n : ℕ) : Somos4Poly := Classical.choose (seqN_exists n)

private lemma seqK_eq_seqN (n : ℕ) :
    seqK n = algebraMap Somos4Poly FracSomos4 (seqN n) :=
  (Classical.choose_spec (seqN_exists n)).1

private lemma phi10_seqN (n : ℕ) : phi10 (seqN n) = u10 n :=
  (Classical.choose_spec (seqN_exists n)).2.1

private lemma seqN_zero : seqN 0 = MvLaurentPolynomial.X 0 :=
  IsFractionRing.injective Somos4Poly FracSomos4 (seqK_eq_seqN 0).symm

private lemma seqN_one : seqN 1 = MvLaurentPolynomial.X 1 :=
  IsFractionRing.injective Somos4Poly FracSomos4 (seqK_eq_seqN 1).symm

private lemma seqN_two : seqN 2 = MvLaurentPolynomial.X 2 :=
  IsFractionRing.injective Somos4Poly FracSomos4 (seqK_eq_seqN 2).symm

private lemma seqN_three : seqN 3 = MvLaurentPolynomial.X 3 :=
  IsFractionRing.injective Somos4Poly FracSomos4 (seqK_eq_seqN 3).symm

private lemma seqN_rec (n : ℕ) :
    seqN (n + 4) * seqN n =
      alpha0 * seqN (n + 3) * seqN (n + 1) + beta0 * seqN (n + 2) ^ 2 :=
  seqK_rec_of_eq (seqK_eq_seqN n) (seqK_eq_seqN (n + 1)) (seqK_eq_seqN (n + 2))
    (seqK_eq_seqN (n + 3)) (seqK_eq_seqN (n + 4)) (phi10_seqN n)

private def revMap : Somos4Poly ≃ₐ[MvPolynomial (Fin 2) ℤ] Somos4Poly :=
  MvLaurentPolynomial.renameEquiv Fin.revPerm

@[simp] private lemma revMap_alpha0 : revMap alpha0 = alpha0 :=
  MvLaurentPolynomial.renameEquiv_C Fin.revPerm _

@[simp] private lemma revMap_beta0 : revMap beta0 = beta0 :=
  MvLaurentPolynomial.renameEquiv_C Fin.revPerm _

@[simp] private lemma revMap_X (i : Fin 4) :
    revMap (MvLaurentPolynomial.X i) = MvLaurentPolynomial.X (Fin.rev i) :=
  MvLaurentPolynomial.renameEquiv_X Fin.revPerm i

end Somos4LaurentProof

/-! ### Universal Somos-4 Laurent Polynomials and Evaluation -/

section UnivSomos4API

/-- Universal Somos-4 sequence in `ℤ[α, β, x₀^{±1}, x₁^{±1}, x₂^{±1}, x₃^{±1}]`, where
`MvPolynomial.X 0, MvPolynomial.X 1` represent `α, β` and `MvLaurentPolynomial.X 0..3`
represent `x₀..x₃`. -/
def univSomos4 : ℤ → MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ)
  | (n : ℕ) => seqN n
  | Int.negSucc k => revMap (seqN (k + 4))

/-- Value of `univSomos4` at index `0`. -/
@[simp] theorem univSomos4_zero : univSomos4 0 = MvLaurentPolynomial.X 0 := seqN_zero

/-- Value of `univSomos4` at index `1`. -/
@[simp] theorem univSomos4_one : univSomos4 1 = MvLaurentPolynomial.X 1 := seqN_one

/-- Value of `univSomos4` at index `2`. -/
@[simp] theorem univSomos4_two : univSomos4 2 = MvLaurentPolynomial.X 2 := seqN_two

/-- Value of `univSomos4` at index `3`. -/
@[simp] theorem univSomos4_three : univSomos4 3 = MvLaurentPolynomial.X 3 := seqN_three

private lemma univSomos4_three_sub (m : ℕ) :
    univSomos4 (3 - (m : ℤ)) = revMap (seqN m) := by
  rcases m with _ | _ | _ | _ | k
  · change univSomos4 3 = revMap (seqN 0); simp [seqN_zero]
  · change univSomos4 2 = revMap (seqN 1); simp [seqN_one]
  · change univSomos4 1 = revMap (seqN 2); simp [seqN_two]
  · change univSomos4 0 = revMap (seqN 3); simp [seqN_three]
  · rw [show (3 : ℤ) - ((k + 4 : ℕ) : ℤ) = Int.negSucc k by omega, univSomos4]

/-- The universal sequence `univSomos4` satisfies the Somos-4 recurrence in
`MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ)` for all `n : ℤ`. -/
theorem isSomos4_univSomos4 :
    IsSomos4 (MvLaurentPolynomial.C (MvPolynomial.X 0))
      (MvLaurentPolynomial.C (MvPolynomial.X 1)) univSomos4 := by
  rw [isSomos4_def]
  intro n
  cases n with
  | ofNat m =>
    change seqN (m + 4) * seqN m =
      alpha0 * seqN (m + 3) * seqN (m + 1) + beta0 * seqN (m + 2) ^ 2
    exact seqN_rec m
  | negSucc k =>
    have h0 : Int.negSucc k = 3 - ((k + 4 : ℕ) : ℤ) := by omega
    have h1 : Int.negSucc k + 1 = 3 - ((k + 3 : ℕ) : ℤ) := by omega
    have h2 : Int.negSucc k + 2 = 3 - ((k + 2 : ℕ) : ℤ) := by omega
    have h3 : Int.negSucc k + 3 = 3 - ((k + 1 : ℕ) : ℤ) := by omega
    have h4 : Int.negSucc k + 4 = 3 - (k : ℤ) := by omega
    rw [h4, h3, h2, h1, h0, univSomos4_three_sub, univSomos4_three_sub, univSomos4_three_sub,
      univSomos4_three_sub, univSomos4_three_sub]
    have hrec := congrArg revMap (seqN_rec k)
    simp only [map_mul, map_add, map_pow, revMap_alpha0, revMap_beta0] at hrec
    change revMap (seqN k) * revMap (seqN (k + 4)) = _
    simp only [alpha0, beta0] at hrec
    rw [mul_comm (revMap (seqN k)), hrec]
    ring

private def evalMvLaurentHom {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    (φ : R →+* A) (x : σ → Aˣ) : MvLaurentPolynomial σ R →+* A :=
  AddMonoidAlgebra.liftNCRingHom φ
    { toFun := fun m ↦ ∏ i : σ, ((x i ^ (Multiplicative.toAdd m i) : Aˣ) : A)
      map_one' := by simp [toAdd_one]
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, Finsupp.add_apply, zpow_add, Units.val_mul,
          Finset.prod_mul_distrib] }
    (fun _ _ ↦ Commute.all _ _)

private lemma evalMvLaurentHom_C {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    (φ : R →+* A) (x : σ → Aˣ) (r : R) :
    evalMvLaurentHom φ x (MvLaurentPolynomial.C r) = φ r := by
  rw [evalMvLaurentHom, MvLaurentPolynomial.C_apply, AddMonoidAlgebra.liftNCRingHom_single]
  simp [toAdd_one]

private lemma evalMvLaurentHom_X {σ R A : Type*} [Fintype σ] [CommRing R] [CommRing A]
    (φ : R →+* A) (x : σ → Aˣ) (i : σ) :
    evalMvLaurentHom φ x (MvLaurentPolynomial.X i) = (x i : A) := by
  classical
  rw [evalMvLaurentHom, MvLaurentPolynomial.X_def, AddMonoidAlgebra.liftNCRingHom_single,
    map_one, one_mul]
  change (∏ j : σ, ((x j ^ (Finsupp.single i (1 : ℤ) j) : Aˣ) : A)) = (x i : A)
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- Ring homomorphism specializing the universal Somos-4 Laurent polynomials at parameters
`α, β : A` and initial units `x₀, x₁, x₂, x₃ : Aˣ` in a commutative ring `A`. -/
def evalSomos4 {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ) :
    MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 2) ℤ) →+* A :=
  evalMvLaurentHom (MvPolynomial.eval₂Hom (Int.castRingHom A) ![α, β]) ![x₀, x₁, x₂, x₃]

/-- Evaluation of a coefficient polynomial `C p` under `evalSomos4`. -/
theorem evalSomos4_C {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ)
    (p : MvPolynomial (Fin 2) ℤ) :
    evalSomos4 α β x₀ x₁ x₂ x₃ (MvLaurentPolynomial.C p) =
      MvPolynomial.eval₂ (Int.castRingHom A) ![α, β] p :=
  evalMvLaurentHom_C _ _ p

/-- Evaluation of the first parameter `C (X 0)` (`α`) under `evalSomos4`. -/
theorem evalSomos4_C_X_zero {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ) :
    evalSomos4 α β x₀ x₁ x₂ x₃ (MvLaurentPolynomial.C (MvPolynomial.X 0)) = α := by
  rw [evalSomos4_C, MvPolynomial.eval₂_X]; rfl

/-- Evaluation of the second parameter `C (X 1)` (`β`) under `evalSomos4`. -/
theorem evalSomos4_C_X_one {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ) :
    evalSomos4 α β x₀ x₁ x₂ x₃ (MvLaurentPolynomial.C (MvPolynomial.X 1)) = β := by
  rw [evalSomos4_C, MvPolynomial.eval₂_X]; rfl

/-- Evaluation of the Laurent indeterminate `X i` under `evalSomos4`. -/
@[simp] theorem evalSomos4_X {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ)
    (i : Fin 4) :
    evalSomos4 α β x₀ x₁ x₂ x₃ (MvLaurentPolynomial.X i) = (![x₀, x₁, x₂, x₃] i : A) :=
  evalMvLaurentHom_X _ _ i

/-- Any specialization of `univSomos4` via `evalSomos4` satisfies the Somos-4 recurrence over
`A`. -/
theorem evalSomos4_isSomos4 {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ) :
    IsSomos4 α β (fun n ↦ evalSomos4 α β x₀ x₁ x₂ x₃ (univSomos4 n)) := by
  rw [isSomos4_def]
  intro n
  have h := congrArg (fun z ↦ evalSomos4 α β x₀ x₁ x₂ x₃ z)
    ((isSomos4_def _ _ _).mp isSomos4_univSomos4 n)
  simpa only [map_mul, map_add, map_pow, evalSomos4_C_X_zero, evalSomos4_C_X_one] using h

private lemma fourStep_induction {P : ℤ → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (hfwd : ∀ k : ℤ, P k → P (k + 1) → P (k + 2) → P (k + 3) → P (k + 4))
    (hbwd : ∀ k : ℤ, P (k + 1) → P (k + 2) → P (k + 3) → P (k + 4) → P k) (n : ℤ) : P n := by
  have hpos : ∀ m : ℕ, P (m : ℤ) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | _ | k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · have ih0 : P k := ih k (by omega)
        have ih1 : P (k + 1 : ℕ) := ih (k + 1) (by omega)
        have ih2 : P (k + 2 : ℕ) := ih (k + 2) (by omega)
        have ih3 : P (k + 3 : ℕ) := ih (k + 3) (by omega)
        push_cast at ih1 ih2 ih3
        exact hfwd k ih0 ih1 ih2 ih3
  have hback : ∀ m : ℕ, P (3 - (m : ℤ)) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | _ | k
      · exact h3
      · exact h2
      · exact h1
      · exact h0
      · have hb := hbwd (3 - ((k + 4 : ℕ) : ℤ))
        simp only [show (3 - ((k + 4 : ℕ) : ℤ)) + 4 = 3 - (k : ℤ) by omega,
          show (3 - ((k + 4 : ℕ) : ℤ)) + 3 = 3 - ((k + 1 : ℕ) : ℤ) by omega,
          show (3 - ((k + 4 : ℕ) : ℤ)) + 2 = 3 - ((k + 2 : ℕ) : ℤ) by omega,
          show (3 - ((k + 4 : ℕ) : ℤ)) + 1 = 3 - ((k + 3 : ℕ) : ℤ) by omega] at hb
        exact hb (ih (k + 3) (by omega)) (ih (k + 2) (by omega))
          (ih (k + 1) (by omega)) (ih k (by omega))
  cases n with
  | ofNat m => exact hpos m
  | negSucc k =>
    rw [show Int.negSucc k = 3 - ((k + 4 : ℕ) : ℤ) by omega]; exact hback (k + 4)

private lemma somos4_eq_of_cancel {A : Type*} [CommRing A] {α β : A} {x y : ℤ → A}
    (hx : IsSomos4 α β x) (hy : IsSomos4 α β y)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (hcancel : ∀ (n : ℤ) (a b : A), x n * a = x n * b → a = b) (n : ℤ) : x n = y n := by
  rw [isSomos4_def] at hx hy
  refine fourStep_induction (P := fun k ↦ x k = y k) h0 h1 h2 h3 ?_ ?_ n
  · intro k hk0 hk1 hk2 hk3
    refine hcancel k _ _ ?_
    calc x k * x (k + 4) = x (k + 4) * x k := mul_comm _ _
      _ = α * x (k + 3) * x (k + 1) + β * x (k + 2) ^ 2 := hx k
      _ = α * y (k + 3) * y (k + 1) + β * y (k + 2) ^ 2 := by rw [hk1, hk2, hk3]
      _ = y (k + 4) * y k := (hy k).symm
      _ = x k * y (k + 4) := by rw [← hk0, mul_comm]
  · intro k hk1 hk2 hk3 hk4
    refine hcancel (k + 4) _ _ ?_
    calc x (k + 4) * x k = α * x (k + 3) * x (k + 1) + β * x (k + 2) ^ 2 := hx k
      _ = α * y (k + 3) * y (k + 1) + β * y (k + 2) ^ 2 := by rw [hk1, hk2, hk3]
      _ = y (k + 4) * y k := (hy k).symm
      _ = x (k + 4) * y k := by rw [hk4]

/-- Uniqueness of the universal Somos-4 evaluation over any commutative ring `A` for any
unit-valued solution of `IsSomos4 α β x`. -/
theorem evalSomos4_unique {A : Type*} [CommRing A] (α β : A) (x₀ x₁ x₂ x₃ : Aˣ)
    {x : ℤ → A} (hx : IsSomos4 α β x)
    (h0 : x 0 = x₀) (h1 : x 1 = x₁) (h2 : x 2 = x₂) (h3 : x 3 = x₃)
    (hunit : ∀ n : ℤ, IsUnit (x n)) (n : ℤ) :
    x n = evalSomos4 α β x₀ x₁ x₂ x₃ (univSomos4 n) :=
  somos4_eq_of_cancel hx (evalSomos4_isSomos4 α β x₀ x₁ x₂ x₃)
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
    (fun k _ _ h ↦ (hunit k).mul_left_cancel h) n

/-- Uniqueness of the universal Somos-4 evaluation over an integral domain `A` for any
nonvanishing solution of `IsSomos4 α β x` with unit initial terms. -/
theorem evalSomos4_unique_domain {A : Type*} [CommRing A] [IsDomain A] (α β : A)
    (x₀ x₁ x₂ x₃ : Aˣ) {x : ℤ → A} (hx : IsSomos4 α β x)
    (h0 : x 0 = x₀) (h1 : x 1 = x₁) (h2 : x 2 = x₂) (h3 : x 3 = x₃)
    (hne : ∀ n : ℤ, x n ≠ 0) (n : ℤ) :
    x n = evalSomos4 α β x₀ x₁ x₂ x₃ (univSomos4 n) :=
  somos4_eq_of_cancel hx (evalSomos4_isSomos4 α β x₀ x₁ x₂ x₃)
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
    (fun k _ _ h ↦ mul_left_cancel₀ (hne k) h) n

/-- Uniqueness of the universal Somos-4 evaluation over a field `K` for any nonvanishing solution
of `IsSomos4 α β x`. -/
theorem evalSomos4_unique_field {K : Type*} [Field K] (α β : K) (x₀ x₁ x₂ x₃ : Kˣ)
    {x : ℤ → K} (hx : IsSomos4 α β x)
    (h0 : x 0 = x₀) (h1 : x 1 = x₁) (h2 : x 2 = x₂) (h3 : x 3 = x₃)
    (hne : ∀ n : ℤ, x n ≠ 0) (n : ℤ) :
    x n = evalSomos4 α β x₀ x₁ x₂ x₃ (univSomos4 n) :=
  evalSomos4_unique α β x₀ x₁ x₂ x₃ hx h0 h1 h2 h3 (fun k ↦ (hne k).isUnit) n

end UnivSomos4API

/-! ### Dual Somos-4 Laurent Phenomenon -/

section DualSomos4Laurent

private def dualUnitOfUnit {R : Type*} [CommRing R] (u : Rˣ) (y : R) : (DualNumber R)ˣ where
  val := TrivSqZeroExt.inl (u : R) + TrivSqZeroExt.inr y
  inv := TrivSqZeroExt.inl ((u⁻¹ : Rˣ) : R) -
    TrivSqZeroExt.inr (((u⁻¹ : Rˣ) : R) ^ 2 * y)
  val_inv := by
    ext
    · simp
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, sub_zero, zero_sub, zero_add]
      have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
      linear_combination -((u⁻¹ : Rˣ) : R) * y * hmul
  inv_val := by
    ext
    · simp
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.fst_add, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_sub, zero_sub, TrivSqZeroExt.snd_one, zero_add]
      have hmul : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := Units.inv_mul u
      linear_combination -((u⁻¹ : Rˣ) : R) * y * hmul

@[simp]
private lemma dualUnitOfUnit_fst {R : Type*} [CommRing R] (u : Rˣ) (y : R) :
    ((dualUnitOfUnit u y : (DualNumber R)ˣ) : DualNumber R).fst = (u : R) := by
  simp [dualUnitOfUnit]

@[simp]
private lemma dualUnitOfUnit_snd {R : Type*} [CommRing R] (u : Rˣ) (y : R) :
    ((dualUnitOfUnit u y : (DualNumber R)ˣ) : DualNumber R).snd = y := by
  simp [dualUnitOfUnit]

private def laurentXUnit {R : Type*} [CommRing R] (i : Fin 4) :
    (MvLaurentPolynomial (Fin 4) R)ˣ :=
  ⟨MvLaurentPolynomial.X i, MvLaurentPolynomial.XInv i,
    MvLaurentPolynomial.X_mul_XInv i, MvLaurentPolynomial.XInv_mul_X i⟩

private def univDualAlpha : DualNumber DualSomos4Poly :=
  TrivSqZeroExt.inl (MvLaurentPolynomial.C (MvPolynomial.X 0)) +
    TrivSqZeroExt.inr (MvLaurentPolynomial.C (MvPolynomial.X 1))

private def univDualBeta : DualNumber DualSomos4Poly :=
  TrivSqZeroExt.inl (MvLaurentPolynomial.C (MvPolynomial.X 2)) +
    TrivSqZeroExt.inr (MvLaurentPolynomial.C (MvPolynomial.X 3))

private def univDualInit (i : Fin 4) : (DualNumber DualSomos4Poly)ˣ :=
  dualUnitOfUnit (laurentXUnit i)
    (MvLaurentPolynomial.C (MvPolynomial.X ⟨i.1 + 4, by omega⟩))

private def univDualHom : Somos4Poly →+* DualNumber DualSomos4Poly :=
  evalSomos4 univDualAlpha univDualBeta
    (univDualInit 0) (univDualInit 1) (univDualInit 2) (univDualInit 3)

private def embedEvenHom : Somos4Poly →+* DualSomos4Poly :=
  MvLaurentPolynomial.mapRingHom (MvPolynomial.rename (![0, 2] : Fin 2 → Fin 8)).toRingHom

/-- Universal even Somos-4 sequence embedded into
`ℤ[α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃, x₀^{±1}, x₁^{±1}, x₂^{±1}, x₃^{±1}]`, obtained from
`univSomos4` via `(α, β) ↦ (α₀, β₀)`. -/
def univDualEven (n : ℤ) :
    MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 8) ℤ) :=
  embedEvenHom (univSomos4 n)

/-- Definitional unfolding of `univDualEven`. -/
theorem univDualEven_def (n : ℤ) :
    univDualEven n =
      MvLaurentPolynomial.mapRingHom
        (MvPolynomial.rename (![0, 2] : Fin 2 → Fin 8)).toRingHom (univSomos4 n) := by
  rfl

/-- Universal odd (shadow) Somos-4 sequence in
`ℤ[α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃, x₀^{±1}, x₁^{±1}, x₂^{±1}, x₃^{±1}]`, obtained as the
odd part of `univSomos4` evaluated over `DualNumber`. -/
def univDualOdd (n : ℤ) :
    MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 8) ℤ) :=
  (univDualHom (univSomos4 n)).snd

private lemma univDualHom_fst (f : Somos4Poly) :
    (univDualHom f).fst = embedEvenHom f := by
  let fstHom : DualNumber DualSomos4Poly →+* DualSomos4Poly :=
    (TrivSqZeroExt.fstHom DualSomos4Poly DualSomos4Poly DualSomos4Poly).toRingHom
  change (fstHom.comp univDualHom) f = embedEvenHom f
  refine RingHom.congr_fun ?_ f
  refine mvLaurent_mvPoly_ringHom_ext (fun j ↦ ?_) (fun i ↦ ?_)
  · rw [RingHom.comp_apply, embedEvenHom, MvLaurentPolynomial.mapRingHom_C]
    have hj : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | _, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj with rfl | rfl
    · rw [univDualHom, evalSomos4_C_X_zero]
      simp [fstHom, univDualAlpha]
    · rw [univDualHom, evalSomos4_C_X_one]
      simp [fstHom, univDualBeta]
  · rw [RingHom.comp_apply, embedEvenHom, MvLaurentPolynomial.mapRingHom_X]
    fin_cases i <;> simp [fstHom, univDualHom, univDualInit, laurentXUnit]

/-- Value of `univDualEven` at index `0`. -/
@[simp] theorem univDualEven_zero : univDualEven 0 = MvLaurentPolynomial.X 0 := by
  simp [univDualEven, embedEvenHom]

/-- Value of `univDualEven` at index `1`. -/
@[simp] theorem univDualEven_one : univDualEven 1 = MvLaurentPolynomial.X 1 := by
  simp [univDualEven, embedEvenHom]

/-- Value of `univDualEven` at index `2`. -/
@[simp] theorem univDualEven_two : univDualEven 2 = MvLaurentPolynomial.X 2 := by
  simp [univDualEven, embedEvenHom]

/-- Value of `univDualEven` at index `3`. -/
@[simp] theorem univDualEven_three : univDualEven 3 = MvLaurentPolynomial.X 3 := by
  simp [univDualEven, embedEvenHom]

/-- Value of `univDualOdd` at index `0`. -/
@[simp] theorem univDualOdd_zero :
    univDualOdd 0 = MvLaurentPolynomial.C (MvPolynomial.X 4) := by
  simp [univDualOdd, univDualHom, univDualInit]

/-- Value of `univDualOdd` at index `1`. -/
@[simp] theorem univDualOdd_one :
    univDualOdd 1 = MvLaurentPolynomial.C (MvPolynomial.X 5) := by
  simp [univDualOdd, univDualHom, univDualInit]

/-- Value of `univDualOdd` at index `2`. -/
@[simp] theorem univDualOdd_two :
    univDualOdd 2 = MvLaurentPolynomial.C (MvPolynomial.X 6) := by
  simp [univDualOdd, univDualHom, univDualInit]

/-- Value of `univDualOdd` at index `3`. -/
@[simp] theorem univDualOdd_three :
    univDualOdd 3 = MvLaurentPolynomial.C (MvPolynomial.X 7) := by
  simp [univDualOdd, univDualHom, univDualInit]

/-- The embedded universal sequence `univDualEven` satisfies the Somos-4 recurrence with
parameters `α₀ = C (X 0)` and `β₀ = C (X 2)`. -/
theorem isSomos4_univDualEven :
    IsSomos4 (MvLaurentPolynomial.C (MvPolynomial.X 0))
      (MvLaurentPolynomial.C (MvPolynomial.X 2)) univDualEven := by
  rw [isSomos4_def]
  intro n
  have h := congrArg (fun z ↦ embedEvenHom z) ((isSomos4_def _ _ _).mp isSomos4_univSomos4 n)
  simp only [map_mul, map_add, map_pow, embedEvenHom, MvLaurentPolynomial.mapRingHom_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  simpa only [univDualEven_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h

private lemma univDualHom_apply (f : Somos4Poly) :
    univDualHom f =
      evalSomos4 univDualAlpha univDualBeta
        (univDualInit 0) (univDualInit 1) (univDualInit 2) (univDualInit 3) f :=
  rfl

/-- The universal dual pair `(univDualEven, univDualOdd)` satisfies the odd Somos-4 equation
`IsOddSomos4` unconditionally over `MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 8) ℤ)`. -/
theorem isOddSomos4_univDual :
    IsOddSomos4 (MvLaurentPolynomial.C (MvPolynomial.X 0))
      (MvLaurentPolynomial.C (MvPolynomial.X 1))
      (MvLaurentPolynomial.C (MvPolynomial.X 2))
      (MvLaurentPolynomial.C (MvPolynomial.X 3)) univDualEven univDualOdd := by
  have hdual := evalSomos4_isSomos4 univDualAlpha univDualBeta
    (univDualInit 0) (univDualInit 1) (univDualInit 2) (univDualInit 3)
  rw [isSomos4_dualNumber_iff] at hdual
  have hodd := hdual.2
  simp only [← univDualHom_apply, univDualHom_fst] at hodd
  simp only [univDualAlpha, univDualBeta, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add] at hodd
  exact hodd

/-- Ring homomorphism specializing the 8-parameter dual Somos-4 Laurent polynomials at
`(α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃ : A)` and initial units `(x₀, x₁, x₂, x₃ : Aˣ)`. -/
def evalDualSomos4 {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) :
    MvLaurentPolynomial (Fin 4) (MvPolynomial (Fin 8) ℤ) →+* A :=
  evalMvLaurentHom
    (MvPolynomial.eval₂Hom (Int.castRingHom A) ![α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃])
    ![x₀, x₁, x₂, x₃]

/-- Evaluation of a coefficient polynomial `C p` under `evalDualSomos4`. -/
theorem evalDualSomos4_C {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) (p : MvPolynomial (Fin 8) ℤ) :
    evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (MvLaurentPolynomial.C p) =
      MvPolynomial.eval₂ (Int.castRingHom A) ![α₀, α₁, β₀, β₁, y₀, y₁, y₂, y₃] p :=
  evalMvLaurentHom_C _ _ p

/-- Evaluation of `X i` under `evalDualSomos4`. -/
@[simp] theorem evalDualSomos4_X {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) (i : Fin 4) :
    evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (MvLaurentPolynomial.X i) =
      (![x₀, x₁, x₂, x₃] i : A) :=
  evalMvLaurentHom_X _ _ i

/-- Evaluating `univDualEven n` under `evalDualSomos4` agrees with evaluating `univSomos4 n`
under `evalSomos4`. -/
theorem evalDualSomos4_univDualEven {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) (n : ℤ) :
    evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualEven n) =
      evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ (univSomos4 n) := by
  have h : (evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃).comp embedEvenHom =
      evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ := by
    refine mvLaurent_mvPoly_ringHom_ext (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, embedEvenHom, MvLaurentPolynomial.mapRingHom_C,
        evalDualSomos4_C, evalSomos4_C]
      fin_cases j <;> simp
    · rw [RingHom.comp_apply, embedEvenHom, MvLaurentPolynomial.mapRingHom_X]
      fin_cases i <;> simp
  exact RingHom.congr_fun h (univSomos4 n)

/-- Evaluating `(univDualEven, univDualOdd)` under `evalDualSomos4` yields a solution to
`IsSomos4` and `IsOddSomos4` over any commutative ring `A`. -/
theorem evalDualSomos4_isOddSomos4 {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) :
    IsOddSomos4 α₀ α₁ β₀ β₁
      (fun n ↦ evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualEven n))
      (fun n ↦ evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd n)) := by
  rw [isOddSomos4_def]
  intro n
  have h := congrArg (fun z ↦ evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ z)
    ((isOddSomos4_def _ _ _ _ _ _).mp isOddSomos4_univDual n)
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, evalDualSomos4_C,
    MvPolynomial.eval₂_X] at h
  exact h

private def dualMapHom {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) :
    DualNumber R →+* DualNumber A where
  toFun z := TrivSqZeroExt.inl (φ z.fst) + TrivSqZeroExt.inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp only [DualNumber.snd_mul, map_add, map_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

private lemma dualMapHom_comp_univDualHom {A : Type*} [CommRing A]
    (α β : DualNumber A) (X₀ X₁ X₂ X₃ : (DualNumber A)ˣ) :
    let fstM := (TrivSqZeroExt.fstHom A A A).toMonoidHom
    let ev := evalDualSomos4 α.fst α.snd β.fst β.snd
      (Units.map fstM X₀) (Units.map fstM X₁) (Units.map fstM X₂) (Units.map fstM X₃)
      X₀.1.snd X₁.1.snd X₂.1.snd X₃.1.snd
    (dualMapHom ev).comp univDualHom = evalSomos4 α β X₀ X₁ X₂ X₃ := by
  intro fstM ev
  refine mvLaurent_mvPoly_ringHom_ext (fun j ↦ ?_) (fun i ↦ ?_)
  · rw [RingHom.comp_apply]
    have hj : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | _, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj with rfl | rfl
    · rw [evalSomos4_C_X_zero]
      simp only [univDualHom, evalSomos4_C_X_zero, dualMapHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, univDualAlpha, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, ev, evalDualSomos4_C, MvPolynomial.eval₂_X]
      exact TrivSqZeroExt.inl_fst_add_inr_snd_eq α
    · rw [evalSomos4_C_X_one]
      simp only [univDualHom, evalSomos4_C_X_one, dualMapHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, univDualBeta, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, ev, evalDualSomos4_C, MvPolynomial.eval₂_X]
      exact TrivSqZeroExt.inl_fst_add_inr_snd_eq β
  · rw [RingHom.comp_apply, evalSomos4_X, univDualHom, evalSomos4_X]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases i with ⟨_ | _ | _ | _ | _, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      · dsimp [univDualInit, dualMapHom]
        rw [dualUnitOfUnit_fst, dualUnitOfUnit_snd, laurentXUnit]
        change TrivSqZeroExt.inl (ev (MvLaurentPolynomial.X _)) +
            TrivSqZeroExt.inr (ev (MvLaurentPolynomial.C (MvPolynomial.X _))) = _
        rw [evalDualSomos4_C, evalDualSomos4_X]
        simp only [MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Units.coe_map]
        exact TrivSqZeroExt.inl_fst_add_inr_snd_eq _

/-- Even component of evaluating `univSomos4 n` in `DualNumber A` equals the `evalDualSomos4`
specialization of `univDualEven n`. -/
theorem evalSomos4_dualNumber_fst {A : Type*} [CommRing A]
    (α β : DualNumber A) (X₀ X₁ X₂ X₃ : (DualNumber A)ˣ) (n : ℤ) :
    (evalSomos4 α β X₀ X₁ X₂ X₃ (univSomos4 n)).fst =
      evalDualSomos4 α.fst α.snd β.fst β.snd
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₀)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₁)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₂)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₃)
        X₀.1.snd X₁.1.snd X₂.1.snd X₃.1.snd (univDualEven n) := by
  have h := RingHom.congr_fun (dualMapHom_comp_univDualHom α β X₀ X₁ X₂ X₃) (univSomos4 n)
  have hfst := congrArg TrivSqZeroExt.fst h
  simpa [dualMapHom, univDualHom_fst, univDualEven] using hfst.symm

/-- Odd component of evaluating `univSomos4 n` in `DualNumber A` equals the `evalDualSomos4`
specialization of `univDualOdd n` (`eq (lp)` and `main.tex:288-290`). -/
theorem evalSomos4_dualNumber_snd {A : Type*} [CommRing A]
    (α β : DualNumber A) (X₀ X₁ X₂ X₃ : (DualNumber A)ˣ) (n : ℤ) :
    (evalSomos4 α β X₀ X₁ X₂ X₃ (univSomos4 n)).snd =
      evalDualSomos4 α.fst α.snd β.fst β.snd
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₀)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₁)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₂)
        (Units.map (TrivSqZeroExt.fstHom A A A).toMonoidHom X₃)
        X₀.1.snd X₁.1.snd X₂.1.snd X₃.1.snd (univDualOdd n) := by
  have h := RingHom.congr_fun (dualMapHom_comp_univDualHom α β X₀ X₁ X₂ X₃) (univSomos4 n)
  have hsnd := congrArg TrivSqZeroExt.snd h
  simpa [dualMapHom, univDualOdd] using hsnd.symm

private lemma evalDualSomos4_unique_aux {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) {x y : ℤ → A}
    (hx : IsSomos4 α₀ β₀ x) (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) (hx2 : x 2 = x₂) (hx3 : x 3 = x₃)
    (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (hy3 : y 3 = y₃)
    (hcancel : ∀ (n : ℤ) (a b : A), x n * a = x n * b → a = b) (n : ℤ) :
    x n = evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ (univSomos4 n) ∧
      y n = evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd n) := by
  let E := fun k ↦ evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualEven k)
  let O := fun k ↦ evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd k)
  have hEO_odd := (isOddSomos4_def _ _ _ _ _ _).mp
    (evalDualSomos4_isOddSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃)
  have hy' := (isOddSomos4_def _ _ _ _ _ _).mp hy
  have hxE : ∀ k : ℤ, x k = E k := fun k ↦ by
    rw [somos4_eq_of_cancel hx (evalSomos4_isSomos4 α₀ β₀ x₀ x₁ x₂ x₃)
      (by simp [hx0]) (by simp [hx1]) (by simp [hx2]) (by simp [hx3]) hcancel k,
      ← evalDualSomos4_univDualEven α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ k]
  have hy_eq : y n = O n := by
    refine fourStep_induction (P := fun k ↦ y k = O k)
      (by dsimp [O]; rw [hy0, univDualOdd_zero, evalDualSomos4_C]; simp)
      (by dsimp [O]; rw [hy1, univDualOdd_one, evalDualSomos4_C]; simp)
      (by dsimp [O]; rw [hy2, univDualOdd_two, evalDualSomos4_C]; simp)
      (by dsimp [O]; rw [hy3, univDualOdd_three, evalDualSomos4_C]; simp) ?_ ?_ n
    · intro k hk0 hk1 hk2 hk3
      have hyk := hy' k
      rw [hxE k, hxE (k + 1), hxE (k + 2), hxE (k + 3), hxE (k + 4),
        hk0, hk1, hk2, hk3] at hyk
      have hmul : E k * y (k + 4) = E k * O (k + 4) := by linear_combination hyk - hEO_odd k
      rw [← hxE k] at hmul
      exact hcancel k _ _ hmul
    · intro k hk1 hk2 hk3 hk4
      have hyk := hy' k
      rw [hxE k, hxE (k + 1), hxE (k + 2), hxE (k + 3), hxE (k + 4),
        hk1, hk2, hk3, hk4] at hyk
      have hmul : E (k + 4) * y k = E (k + 4) * O k := by linear_combination hyk - hEO_odd k
      rw [← hxE (k + 4)] at hmul
      exact hcancel (k + 4) _ _ hmul
  exact ⟨(hxE n).trans (evalDualSomos4_univDualEven _ _ _ _ _ _ _ _ _ _ _ _ n), hy_eq⟩

/-- Uniqueness of the universal dual Somos-4 evaluation over any commutative ring `A` when
`x n` is a unit for all `n : ℤ`. -/
theorem evalDualSomos4_unique {A : Type*} [CommRing A] (α₀ α₁ β₀ β₁ : A)
    (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) {x y : ℤ → A}
    (hx : IsSomos4 α₀ β₀ x) (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) (hx2 : x 2 = x₂) (hx3 : x 3 = x₃)
    (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (hy3 : y 3 = y₃)
    (hunit : ∀ n : ℤ, IsUnit (x n)) (n : ℤ) :
    x n = evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ (univSomos4 n) ∧
      y n = evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd n) :=
  evalDualSomos4_unique_aux α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy
    hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 (fun k _ _ h ↦ (hunit k).mul_left_cancel h) n

/-- Uniqueness of the universal dual Somos-4 evaluation over an integral domain `A` when
`x n ≠ 0` for all `n : ℤ`. -/
theorem evalDualSomos4_unique_domain {A : Type*} [CommRing A] [IsDomain A]
    (α₀ α₁ β₀ β₁ : A) (x₀ x₁ x₂ x₃ : Aˣ) (y₀ y₁ y₂ y₃ : A) {x y : ℤ → A}
    (hx : IsSomos4 α₀ β₀ x) (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) (hx2 : x 2 = x₂) (hx3 : x 3 = x₃)
    (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (hy3 : y 3 = y₃)
    (hne : ∀ n : ℤ, x n ≠ 0) (n : ℤ) :
    x n = evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ (univSomos4 n) ∧
      y n = evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd n) :=
  evalDualSomos4_unique_aux α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy
    hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 (fun k _ _ h ↦ mul_left_cancel₀ (hne k) h) n

/-- Uniqueness of the universal dual Somos-4 evaluation over a field `K` when `x n ≠ 0` for all
`n : ℤ`. -/
theorem evalDualSomos4_unique_field {K : Type*} [Field K] (α₀ α₁ β₀ β₁ : K)
    (x₀ x₁ x₂ x₃ : Kˣ) (y₀ y₁ y₂ y₃ : K) {x y : ℤ → K}
    (hx : IsSomos4 α₀ β₀ x) (hy : IsOddSomos4 α₀ α₁ β₀ β₁ x y)
    (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) (hx2 : x 2 = x₂) (hx3 : x 3 = x₃)
    (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (hy3 : y 3 = y₃)
    (hne : ∀ n : ℤ, x n ≠ 0) (n : ℤ) :
    x n = evalSomos4 α₀ β₀ x₀ x₁ x₂ x₃ (univSomos4 n) ∧
      y n = evalDualSomos4 α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ (univDualOdd n) :=
  evalDualSomos4_unique α₀ α₁ β₀ β₁ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy
    hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 (fun k ↦ (hne k).isUnit) n

end DualSomos4Laurent

/-! ### Integer Corollary for Classical Dual Somos-4 Sequences -/

section IntegerCorollary

private def classicalSomos4Z (n : ℤ) : ℤ :=
  evalSomos4 (1 : ℤ) 1 1 1 1 1 (univSomos4 n)

private lemma classicalSomos4Z_pos (n : ℤ) : 0 < classicalSomos4Z n := by
  have hrec := (isSomos4_def _ _ _).mp (evalSomos4_isSomos4 (1 : ℤ) 1 (1 : ℤˣ) 1 1 1)
  refine fourStep_induction (P := fun k ↦ 0 < classicalSomos4Z k)
    (by simp [classicalSomos4Z]) (by simp [classicalSomos4Z])
    (by simp [classicalSomos4Z]) (by simp [classicalSomos4Z]) ?_ ?_ n
  · intro k hk0 hk1 hk2 hk3
    have hrhs : 0 < classicalSomos4Z (k + 4) * classicalSomos4Z k := by
      dsimp only [classicalSomos4Z] at hk0 hk1 hk2 hk3 ⊢; rw [hrec k]; nlinarith
    exact pos_of_mul_pos_left hrhs (by positivity)
  · intro k hk1 hk2 hk3 hk4
    have hrhs : 0 < classicalSomos4Z (k + 4) * classicalSomos4Z k := by
      dsimp only [classicalSomos4Z] at hk1 hk2 hk3 hk4 ⊢; rw [hrec k]; nlinarith
    exact pos_of_mul_pos_right hrhs (by positivity)

private lemma evalDualSomos4_intCast {A : Type*} [CommRing A]
    (α₁ β₁ y₀ y₁ y₂ y₃ : ℤ) (g : DualSomos4Poly) :
    evalDualSomos4 (1 : A) (α₁ : A) (1 : A) (β₁ : A) 1 1 1 1
        (y₀ : A) (y₁ : A) (y₂ : A) (y₃ : A) g =
      ((evalDualSomos4 (1 : ℤ) α₁ 1 β₁ 1 1 1 1 y₀ y₁ y₂ y₃ g : ℤ) : A) := by
  have hcomp :
      (Int.castRingHom A).comp (evalDualSomos4 (1 : ℤ) α₁ 1 β₁ 1 1 1 1 y₀ y₁ y₂ y₃) =
        evalDualSomos4 (1 : A) (α₁ : A) (1 : A) (β₁ : A) 1 1 1 1
          (y₀ : A) (y₁ : A) (y₂ : A) (y₃ : A) := by
    refine mvLaurent_mvPoly_ringHom_ext (fun j ↦ ?_) (fun i ↦ ?_)
    · rw [RingHom.comp_apply, Int.coe_castRingHom, evalDualSomos4_C, evalDualSomos4_C]
      fin_cases j <;> simp
    · fin_cases i <;> simp
  exact (RingHom.congr_fun hcomp g).symm

/-- Integer corollary for dual Somos-4 recurrences with `α₀ = β₀ = 1`, `x₀ = x₁ = x₂ = x₃ = 1`,
and integer `α₁, β₁, y₀, y₁, y₂, y₃`: over any characteristic-zero integral domain `A` (such as
`ℤ`, `ℚ`, `ℝ`, or `ℂ`), every term `x n` and `y n` is an integer, with `x n > 0`. -/
theorem dualSomos4_int_of_charZero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (α₁ β₁ y₀ y₁ y₂ y₃ : ℤ) {x y : ℤ → A}
    (hx : IsSomos4 (1 : A) 1 x)
    (hy : IsOddSomos4 (1 : A) (α₁ : A) 1 (β₁ : A) x y)
    (hx0 : x 0 = 1) (hx1 : x 1 = 1) (hx2 : x 2 = 1) (hx3 : x 3 = 1)
    (hy0 : y 0 = y₀) (hy1 : y 1 = y₁) (hy2 : y 2 = y₂) (hy3 : y 3 = y₃) (n : ℤ) :
    (∃ k : ℤ, 0 < k ∧ x n = (k : A)) ∧ (∃ m : ℤ, y n = (m : A)) := by
  let xZ : ℤ → A := fun k ↦ (classicalSomos4Z k : A)
  have hxZ_somos : IsSomos4 (1 : A) 1 xZ := by
    rw [isSomos4_def]
    intro k
    have hz := (isSomos4_def _ _ _).mp (evalSomos4_isSomos4 (1 : ℤ) 1 (1 : ℤˣ) 1 1 1) k
    change classicalSomos4Z (k + 4) * classicalSomos4Z k =
      1 * classicalSomos4Z (k + 3) * classicalSomos4Z (k + 1) +
        1 * classicalSomos4Z (k + 2) ^ 2 at hz
    simpa [xZ] using congrArg (Int.cast : ℤ → A) hz
  have hxZ_ne : ∀ k : ℤ, xZ k ≠ 0 := fun k ↦ Int.cast_ne_zero.mpr (classicalSomos4Z_pos k).ne'
  have hx_eq : ∀ k : ℤ, x k = xZ k := fun k ↦
    (somos4_eq_of_cancel hxZ_somos hx
      (by simp [xZ, classicalSomos4Z, hx0]) (by simp [xZ, classicalSomos4Z, hx1])
      (by simp [xZ, classicalSomos4Z, hx2]) (by simp [xZ, classicalSomos4Z, hx3])
      (fun j _ _ h ↦ mul_left_cancel₀ (hxZ_ne j) h) k).symm
  have huniq := evalDualSomos4_unique_domain (1 : A) (α₁ : A) 1 (β₁ : A)
    1 1 1 1 (y₀ : A) (y₁ : A) (y₂ : A) (y₃ : A) hx hy
    (by simp [hx0]) (by simp [hx1]) (by simp [hx2]) (by simp [hx3])
    hy0 hy1 hy2 hy3 (fun k ↦ by rw [hx_eq k]; exact hxZ_ne k) n
  exact ⟨⟨classicalSomos4Z n, classicalSomos4Z_pos n, hx_eq n⟩,
    ⟨evalDualSomos4 (1 : ℤ) α₁ 1 β₁ 1 1 1 1 y₀ y₁ y₂ y₃ (univDualOdd n),
      huniq.2.trans (evalDualSomos4_intCast α₁ β₁ y₀ y₁ y₂ y₃ (univDualOdd n))⟩⟩

/-- Integer corollary for the dual Somos-4 recurrence `eq (s4be)`:
`X_{n+4} X_n = X_{n+3} X_{n+1} + (1 + ε) X_{n+2}^2` with `x₀ = x₁ = x₂ = x₃ = 1` and
integer `y₀, y₁, y₂, y₃` has integer-valued `x_n` and `y_n` for all `n : ℤ`. -/
theorem dualSomos4_s4be_int {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (y₀ y₁ y₂ y₃ : ℤ) {X : ℤ → DualNumber A}
    (hX : IsSomos4 (1 : DualNumber A) (1 + DualNumber.eps) X)
    (h0 : X 0 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₀ : A))
    (h1 : X 1 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₁ : A))
    (h2 : X 2 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₂ : A))
    (h3 : X 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₃ : A)) (n : ℤ) :
    (∃ k : ℤ, 0 < k ∧ (X n).fst = (k : A)) ∧ (∃ m : ℤ, (X n).snd = (m : A)) := by
  rw [isSomos4_dualNumber_iff] at hX
  simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
    DualNumber.fst_eps, add_zero, TrivSqZeroExt.snd_add, DualNumber.snd_eps, zero_add] at hX
  exact dualSomos4_int_of_charZero 0 1 y₀ y₁ y₂ y₃ hX.1 (by simpa using hX.2)
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) n

/-- Integer corollary for the dual Somos-4 recurrence `eq (s4al)`:
`X_{n+4} X_n = (1 + ε) X_{n+3} X_{n+1} + X_{n+2}^2` with `x₀ = x₁ = x₂ = x₃ = 1` and
integer `y₀, y₁, y₂, y₃` has integer-valued `x_n` and `y_n` for all `n : ℤ`. -/
theorem dualSomos4_s4al_int {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (y₀ y₁ y₂ y₃ : ℤ) {X : ℤ → DualNumber A}
    (hX : IsSomos4 (1 + DualNumber.eps : DualNumber A) 1 X)
    (h0 : X 0 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₀ : A))
    (h1 : X 1 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₁ : A))
    (h2 : X 2 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₂ : A))
    (h3 : X 3 = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (y₃ : A)) (n : ℤ) :
    (∃ k : ℤ, 0 < k ∧ (X n).fst = (k : A)) ∧ (∃ m : ℤ, (X n).snd = (m : A)) := by
  rw [isSomos4_dualNumber_iff] at hX
  simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
    DualNumber.fst_eps, add_zero, TrivSqZeroExt.snd_add, DualNumber.snd_eps, zero_add] at hX
  exact dualSomos4_int_of_charZero 1 0 y₀ y₁ y₂ y₃ hX.1 (by simpa using hX.2)
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
    (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) n

end IntegerCorollary

end

end Papers.arxiv_2111_10905
