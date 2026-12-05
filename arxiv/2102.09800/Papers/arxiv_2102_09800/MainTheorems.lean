module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "A short
   characterization of the Octonions", arXiv:2102.09800, https://arxiv.org/abs/2102.09800, DOI:
   https://doi.org/10.1080/00927872.2021.1943425. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Octonion.BruckKleinfeld
public import Papers.arxiv_2102_09800.ZeroDivisors

import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Associator

/-!
# Main Characterization Theorems (Theorems 1.1 and 1.3)

Complete formalization of Theorems 1.1 and 1.3 from Erwin Kleinfeld and Yoav Segev,
*A short characterization of the Octonions* (`arXiv:2102.09800`), proved unconditionally under
standard Lean axioms:

- **Theorem 1.1**: for any alternative, non-associative ring `R` satisfying
  `(A)` (nonzero commutators are not zero divisors) and `(B)` (`(x * y) * z = x * (y * z)` for
  `y, z` in the commutative center), (a) `R` contains no zero divisors, and (b) if `R` has
  characteristic not `2`, its central quotient ring `CentralQuotient R` (`R // C`) is an
  `8`-dimensional octonion division algebra over its center `CentralFractionRing R` (which is a
  field isomorphic to `assocCenter (CentralQuotient R)`, and to `FractionRing (assocCenter R)` when
  `R` is unital).
- **Theorem 1.3**: the same conclusions hold whenever `R` satisfies at least
  one of `(H1)`, `(H2)`, `(H3)` and at least one of `(T1)`, `(T2)`.
- **Concrete intended-domain witnesses**: `TauCeti.CayleyDickson ℍ[ℤ]` satisfies `(H1)`, `(H2)`,
  `(T1)`, `(T2)`, and characteristic `≠ 2`, while `TauCeti.CayleyDickson ℍ[ℚ]` jointly satisfies
  all hypotheses `(H1)`, `(H2)`, `(H3)` / `(H3Unital)`, `(T1)`, `(T2)`, and characteristic `≠ 2`.

## Main declarations

- `Papers.arxiv_2102_09800.nontrivial_assocCenter_of_hypA_hypB`: nontriviality of `assocCenter R`
  under `(A)` and `(B)` via Kleinfeld's commutator fourth-power nuclearity theorem.
- `Papers.arxiv_2102_09800.thm_1_1_b`, `Papers.arxiv_2102_09800.thm_1_1`,
  `Papers.arxiv_2102_09800.thm_1_1_b_unital`, `Papers.arxiv_2102_09800.thm_1_1_unital`:
  Theorem 1.1(b) and the full Theorem 1.1 in general and unital forms.
- `Papers.arxiv_2102_09800.thm_1_3_b_nonUnital`, `Papers.arxiv_2102_09800.thm_1_3_b`,
  `Papers.arxiv_2102_09800.thm_1_3`, `Papers.arxiv_2102_09800.thm_1_3_b_unital`,
  `Papers.arxiv_2102_09800.thm_1_3_unital`: Theorem 1.3(b) and the full Theorem 1.3 in general
  and unital forms.
- `Papers.arxiv_2102_09800.witness_cayleyDickson_int`,
  `Papers.arxiv_2102_09800.witness_cayleyDickson_rat`: concrete non-degenerate instantiations on
  `TauCeti.CayleyDickson ℍ[ℤ]` and `TauCeti.CayleyDickson ℍ[ℚ]`.

## Source correspondence

- `main.tex`:
  - `\label{thm 1.1}` (lines 308–332, 913–921) — `thm_1_1_a`, `thm_1_1_b`, `thm_1_1`,
    `thm_1_1_b_unital`, `thm_1_1_unital`
  - `\label{thm 1.3}` (lines 390–415, 417–419) — `thm_1_3_a`, `thm_1_3_a_unital`,
    `thm_1_3_b_nonUnital`, `thm_1_3_b`, `thm_1_3`, `thm_1_3_b_unital`, `thm_1_3_unital`
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2102_09800

open NonAssocRing

private lemma nuclear_mem_assocCenter_of_noZeroDivisors {R : Type*} [NonUnitalNonAssocRing R]
    [IsAlternative R] [NoZeroDivisors R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    {n : R} (hn : n ∈ nucleus R) : n ∈ assocCenter R := by
  rw [mem_assocCenter_iff]
  refine ⟨hn, fun w ↦ ?_⟩
  have ⟨x, y, z, hassoc⟩ : ∃ x y z : R, assoc x y z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnotassoc
      ⟨fun x y z ↦ sub_eq_zero.mp (associator_apply x y z ▸ assoc_apply x y z ▸ hall x y z)⟩
  have hzero := (lem_2_4_5 hn w x y z).1
  have hcomm : comm w n = 0 :=
    (mul_eq_zero.mp hzero).elim id (fun h ↦ (mul_eq_zero.mp h).resolve_right hassoc)
  rw [comm_apply] at hcomm
  exact (sub_eq_zero.mp hcomm).symm

/-- In any alternative, non-associative ring satisfying Hypotheses `(A)` and `(B)`, the
commutative-associative center `NonAssocRing.assocCenter R` is nontrivial (witnessed by the fourth
power of any nonzero commutator). -/
theorem nontrivial_assocCenter_of_hypA_hypB {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R) :
    Nontrivial (assocCenter R) := by
  have hnd : NoZeroDivisors R := thm_1_1_a hnotassoc hA hB
  obtain ⟨a, b, hv⟩ := exists_comm_ne_zero_of_not_associative hnotassoc hB
  let v := comm a b
  have hv2 : v * v ≠ 0 := mul_ne_zero hv hv
  have hv4 : rightMulPow v 3 ≠ 0 := by
    rw [rightMulPow_three, ← IsFourthPowerAssociative.sq_mul_sq]
    exact mul_ne_zero hv2 hv2
  have hv4_center : rightMulPow v 3 ∈ assocCenter R :=
    nuclear_mem_assocCenter_of_noZeroDivisors hnotassoc (fact_2_2_1 a b)
  exact ⟨⟨⟨rightMulPow v 3, hv4_center⟩, 0, fun h ↦ hv4 (congrArg Subtype.val h)⟩⟩

/-- **Theorem 1.1(b)**: if `R` is an alternative, non-associative ring of
characteristic not `2` satisfying Hypotheses `(A)` and `(B)`, then its central quotient ring
`CentralQuotient R` (`R // C`) is an `8`-dimensional octonion division algebra over its center
`CentralFractionRing R` (which is a field isomorphic to `assocCenter (CentralQuotient R)`). -/
theorem thm_1_1_b {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R)
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R; IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
      Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  have hnd : NoZeroDivisors R := thm_1_1_a hnotassoc hA hB
  have hcenter : Nontrivial (assocCenter R) := nontrivial_assocCenter_of_hypA_hypB hnotassoc hA hB
  obtain ⟨hfin, hdim, hdiv, α, β, γ, hα, hβ, hγ, he⟩ :=
    bruck_kleinfeld_centralQuotient hnotassoc h2
  exact ⟨isField_centralFractionRing, ⟨assocCenterCentralQuotientEquiv R⟩,
    hfin, hdim, hdiv, α, β, γ, hα, hβ, hγ, he⟩

/-- **Theorem 1.1**: combined statement of parts (a) and (b). -/
theorem thm_1_1 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R) :
    NoZeroDivisors R ∧
      ((¬ ∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
          Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
          IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) :=
  ⟨thm_1_1_a hnotassoc hA hB, fun h2 ↦ thm_1_1_b hnotassoc hA hB h2⟩

/-- **Theorem 1.1(b)** (unital form): when `R` is unital, `CentralFractionRing R` is also
canonically isomorphic to `FractionRing (assocCenter R)`. -/
theorem thm_1_1_b_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R)
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R; IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
      Nonempty (F ≃+* FractionRing (assocCenter R)) ∧ Module.Finite F (CentralQuotient R) ∧
      Module.finrank F (CentralQuotient R) = 8 ∧ IsDivisionRing (CentralQuotient R) ∧
      ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  have hnd : NoZeroDivisors R := thm_1_1_a hnotassoc hA hB
  have hnt : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ h2 fun x ↦ by
    have h21 : (2 : ℕ) • (1 : R) = 0 := by rw [two_nsmul, h10, add_zero]
    rw [← one_mul x, ← smul_mul_assoc, h21, zero_mul]⟩⟩
  obtain ⟨hF, hZ, hfin, hdim, hdiv, α, β, γ, hα, hβ, hγ, he⟩ := thm_1_1_b hnotassoc hA hB h2
  exact ⟨hF, hZ, ⟨centralFractionRingEquivFractionRing R⟩, hfin, hdim, hdiv,
    α, β, γ, hα, hβ, hγ, he⟩

/-- **Theorem 1.1** (unital form): combined statement of parts (a) and (b) when `R` is unital. -/
theorem thm_1_1_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R)) (hA : HypA R) (hB : HypB R) :
    NoZeroDivisors R ∧
      ((¬ ∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
          Nonempty (F ≃+* FractionRing (assocCenter R)) ∧ Module.Finite F (CentralQuotient R) ∧
          Module.finrank F (CentralQuotient R) = 8 ∧ IsDivisionRing (CentralQuotient R) ∧
          ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) :=
  ⟨thm_1_1_a hnotassoc hA hB, fun h2 ↦ thm_1_1_b_unital hnotassoc hA hB h2⟩

/-- **Theorem 1.3(b)** (`\label{thm 1.3}`, disjunction of `(H1)` and `(H2)`). -/
theorem thm_1_3_b_nonUnital {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R) (hT : HypT1 R ∨ HypT2 R)
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R; IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
      Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  have hA : HypA R := hH.elim hypH1_iff.mp prop_1_4_1_of_hypH2
  exact thm_1_1_b hnotassoc hA (prop_1_4_3 hT) h2

/-- **Theorem 1.3(b)**: if `R` is an alternative, non-associative ring of
characteristic not `2` satisfying at least one of `(H1)`, `(H2)`, `(H3)` and at least one of
`(T1)`, `(T2)`, then its central quotient ring `CentralQuotient R` (`R // C`) is an
`8`-dimensional octonion division algebra over its center `CentralFractionRing R` (which is a
field isomorphic to `assocCenter (CentralQuotient R)`). -/
theorem thm_1_3_b {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3 R) (hT : HypT1 R ∨ HypT2 R)
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R; IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
      Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
      IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  have hA : HypA R := hH.elim hypH1_iff.mp (prop_1_4_1 hnotassoc)
  exact thm_1_1_b hnotassoc hA (prop_1_4_3 hT) h2

/-- **Theorem 1.3**: combined statement of parts (a) and (b). -/
theorem thm_1_3 {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3 R) (hT : HypT1 R ∨ HypT2 R) :
    NoZeroDivisors R ∧
      ((¬ ∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
          Module.Finite F (CentralQuotient R) ∧ Module.finrank F (CentralQuotient R) = 8 ∧
          IsDivisionRing (CentralQuotient R) ∧ ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) :=
  ⟨thm_1_3_a hnotassoc hH hT, fun h2 ↦ thm_1_3_b hnotassoc hH hT h2⟩

/-- **Theorem 1.3(b)** (unital form): if `R` is a unital alternative, non-associative ring of
characteristic not `2` satisfying at least one of `(H1)`, `(H2)`, `(H3Unital)` and at least one of
`(T1)`, `(T2)`, then its central quotient ring `CentralQuotient R` (`R // C`) is an
`8`-dimensional octonion division algebra over its center `CentralFractionRing R` (isomorphic to
`FractionRing (assocCenter R)`). -/
theorem thm_1_3_b_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3Unital R) (hT : HypT1 R ∨ HypT2 R)
    (h2 : ¬ ∀ x : R, (2 : ℕ) • x = 0) :
    let F := CentralFractionRing R; IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
      Nonempty (F ≃+* FractionRing (assocCenter R)) ∧ Module.Finite F (CentralQuotient R) ∧
      Module.finrank F (CentralQuotient R) = 8 ∧ IsDivisionRing (CentralQuotient R) ∧
      ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
        Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ) := by
  have hA : HypA R := hH.elim hypH1_iff.mp (prop_1_4_1_unital hnotassoc)
  exact thm_1_1_b_unital hnotassoc hA (prop_1_4_3 hT) h2

/-- **Theorem 1.3** (unital form): combined statement of parts (a) and (b) for a unital
alternative, non-associative ring. -/
theorem thm_1_3_unital {R : Type*} [NonAssocRing R] [IsAlternative R]
    (hnotassoc : ¬ Std.Associative (· * · : R → R → R))
    (hH : HypH1 R ∨ HypH2 R ∨ HypH3Unital R) (hT : HypT1 R ∨ HypT2 R) :
    NoZeroDivisors R ∧
      ((¬ ∀ x : R, (2 : ℕ) • x = 0) →
        let F := CentralFractionRing R
        IsField F ∧ Nonempty (F ≃+* assocCenter (CentralQuotient R)) ∧
          Nonempty (F ≃+* FractionRing (assocCenter R)) ∧ Module.Finite F (CentralQuotient R) ∧
          Module.finrank F (CentralQuotient R) = 8 ∧ IsDivisionRing (CentralQuotient R) ∧
          ∃ α β γ : F, α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧
            Nonempty (CentralQuotient R ≃ₙₐ[F] CayleyDicksonOctonion F α β γ)) :=
  ⟨thm_1_3_a_unital hnotassoc hH hT, fun h2 ↦ thm_1_3_b_unital hnotassoc hH hT h2⟩

section IntendedDomainWitness

open scoped Quaternion

private lemma cayleyDickson_int_nsmul_eq_zero {k : ℕ} (hk : k ≠ 0)
    (x : TauCeti.CayleyDickson ℍ[ℤ]) (hx : k • x = 0) : x = 0 := by
  have hk' : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← natCast_zsmul] at hx
  have h1 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.re) hx
  have h2 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.imI) hx
  have h3 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.imJ) hx
  have h4 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.fst.imK) hx
  have h5 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.snd.re) hx
  have h6 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.snd.imI) hx
  have h7 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.snd.imJ) hx
  have h8 := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℤ] ↦ z.snd.imK) hx
  simp only [TauCeti.CayleyDickson.smul_fst, TauCeti.CayleyDickson.smul_snd,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, TauCeti.CayleyDickson.zero_fst, TauCeti.CayleyDickson.zero_snd,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero, smul_eq_mul, mul_eq_zero, hk', false_or]
    at h1 h2 h3 h4 h5 h6 h7 h8
  ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Intended-domain joint-satisfiability witness**: the integral Cayley–Dickson octonion ring
`TauCeti.CayleyDickson ℍ[ℤ]` is alternative, non-associative, has characteristic not `2`, and
jointly satisfies `(H1)`, `(H2)`, `(T1)`, and `(T2)`. -/
theorem witness_cayleyDickson_int :
    let R := TauCeti.CayleyDickson ℍ[ℤ]
    IsAlternative R ∧ ¬ Std.Associative (· * · : R → R → R) ∧
      HypH1 R ∧ HypH2 R ∧ HypT1 R ∧ HypT2 R ∧
      (¬ ∀ x : R, (2 : ℕ) • x = 0) := by
  dsimp only
  have hnd : NoZeroDivisors (TauCeti.CayleyDickson ℍ[ℤ]) :=
    ⟨fun {x y} hxy ↦ by
      have hn : TauCeti.CayleyDickson.normSq x * TauCeti.CayleyDickson.normSq y = 0 := by
        rw [← TauCeti.CayleyDickson.normSq_mul, hxy, map_zero]
      exact (mul_eq_zero.mp hn).imp TauCeti.CayleyDickson.normSq_eq_zero.mp
        TauCeti.CayleyDickson.normSq_eq_zero.mp⟩
  have hnozd : ∀ r : TauCeti.CayleyDickson ℍ[ℤ], r ≠ 0 → IsNotZeroDivisor r := fun r hr ↦
    isNotZeroDivisor_iff.mpr
      (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hr, fun y hry ↦ (mul_eq_zero.mp hry).resolve_left hr⟩))
  have hH1 : HypH1 (TauCeti.CayleyDickson ℍ[ℤ]) :=
    hypH1_iff.mpr (hypA_iff.mpr fun a b hcomm ↦ hnozd _ hcomm)
  have hH2 : HypH2 (TauCeti.CayleyDickson ℍ[ℤ]) := hypH2_iff.mpr
    ⟨fun a b hcomm n ↦ by
      induction n with
      | zero => rwa [rightMulPow_zero]
      | succ k ih =>
        rw [rightMulPow_succ]
        exact mul_ne_zero hcomm ih,
      fun n _ hn ↦ hnozd n hn⟩
  have hT1 : HypT1 (TauCeti.CayleyDickson ℍ[ℤ]) :=
    hypT1_iff.mpr (cayleyDickson_int_nsmul_eq_zero (by decide))
  have hT2 : HypT2 (TauCeti.CayleyDickson ℍ[ℤ]) := hypT2_iff.mpr
    ⟨fun S hcomm ↦ ⟨fun a b c ↦ Subtype.ext <| by
      let _ : NonUnitalNonAssocCommRing S :=
        { (inferInstance : NonUnitalNonAssocRing S) with mul_comm := hcomm }
      let _ : IsAlternative S :=
        { left_alt := fun u v ↦ Subtype.ext (IsLeftAlternative.left_alt u.1 v.1)
          right_alt := fun u v ↦ Subtype.ext (IsRightAlternative.right_alt u.1 v.1) }
      have h3 : (3 : ℕ) • associator a.1 b.1 c.1 = 0 :=
        congrArg Subtype.val (three_nsmul_associator_eq_zero (A := S) a b c)
      exact sub_eq_zero.mp (cayleyDickson_int_nsmul_eq_zero (by decide) _ h3)⟩,
     cayleyDickson_int_nsmul_eq_zero (by decide)⟩
  refine ⟨inferInstance, not_associative_cayleyDickson_quaternion_int, hH1, hH2, hT1, hT2, ?_⟩
  intro h2
  exact one_ne_zero
    (cayleyDickson_int_nsmul_eq_zero (by decide) (1 : TauCeti.CayleyDickson ℍ[ℤ]) (h2 1))

private lemma cayleyDickson_rat_nsmul_eq_zero {k : ℕ} (hk : k ≠ 0)
    (x : TauCeti.CayleyDickson ℍ[ℚ]) (hx : k • x = 0) : x = 0 := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [← Nat.cast_smul_eq_nsmul ℚ k x] at hx
  calc x = ((k : ℚ)⁻¹ * (k : ℚ)) • x := by rw [inv_mul_cancel₀ hk', one_smul]
    _ = (k : ℚ)⁻¹ • ((k : ℚ) • x) := mul_smul _ _ _
    _ = 0 := by rw [hx, smul_zero]

/-- **Intended-domain joint-satisfiability witness (`(H3)` / `(H3Unital)` included)**: the rational
Cayley–Dickson octonion division algebra `TauCeti.CayleyDickson ℍ[ℚ]` is alternative,
non-associative, has characteristic not `2`, and jointly satisfies `(H1)`, `(H2)`, `(H3)`,
`(H3Unital)`, `(T1)`, and `(T2)`. -/
theorem witness_cayleyDickson_rat :
    let R := TauCeti.CayleyDickson ℍ[ℚ]
    IsAlternative R ∧ ¬ Std.Associative (· * · : R → R → R) ∧
      HypH1 R ∧ HypH2 R ∧ HypH3 R ∧ HypH3Unital R ∧ HypT1 R ∧ HypT2 R ∧
      (¬ ∀ x : R, (2 : ℕ) • x = 0) := by
  dsimp only
  have hna : ¬ Std.Associative
      (· * · : TauCeti.CayleyDickson ℍ[ℚ] → TauCeti.CayleyDickson ℍ[ℚ] →
        TauCeti.CayleyDickson ℍ[ℚ]) := fun h ↦ by
    have h2 : (2 : ℚ) = 0 := TauCeti.CayleyDickson.associative_mul_quaternion_iff.mp h
    norm_num at h2
  have hnozd : ∀ r : TauCeti.CayleyDickson ℍ[ℚ], r ≠ 0 → IsNotZeroDivisor r := fun r hr ↦
    isNotZeroDivisor_iff.mpr
      (Or.inl (isNotLeftZeroDivisor_iff.mpr ⟨hr, fun y hry ↦ (mul_eq_zero.mp hry).resolve_left hr⟩))
  have hH1 : HypH1 (TauCeti.CayleyDickson ℍ[ℚ]) :=
    hypH1_iff.mpr (hypA_iff.mpr fun a b hcomm ↦ hnozd _ hcomm)
  have hnonnil : ∀ a b : TauCeti.CayleyDickson ℍ[ℚ],
      comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0 := by
    intro a b hcomm n
    induction n with
    | zero => rwa [rightMulPow_zero]
    | succ k ih =>
      rw [rightMulPow_succ]
      exact mul_ne_zero hcomm ih
  have hnzd : ∀ n ∈ NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ]),
      n ≠ 0 → IsNotZeroDivisor n :=
    fun n _ hn ↦ hnozd n hn
  have hH2 : HypH2 (TauCeti.CayleyDickson ℍ[ℚ]) := hypH2_iff.mpr ⟨hnonnil, hnzd⟩
  let instCommNuc : CommRing (NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ])) :=
    { (inferInstance : Ring (NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ]))) with
      mul_comm := lem_2_4_4 hna hnzd }
  have hfN : IsField (NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ])) :=
    { exists_pair_ne :=
        ⟨1, 0, fun h ↦ one_ne_zero (α := TauCeti.CayleyDickson ℍ[ℚ]) (congrArg Subtype.val h)⟩
      mul_comm := lem_2_4_4 hna hnzd
      mul_inv_cancel := fun {u} hu ↦ by
        have hu0 : (u : TauCeti.CayleyDickson ℍ[ℚ]) ≠ 0 := fun h ↦ hu (Subtype.ext h)
        have hinv_mem :
            (u : TauCeti.CayleyDickson ℍ[ℚ])⁻¹ ∈
              NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ]) := by
          rw [mem_nucleus_iff_left]
          intro x y
          rw [assoc_apply]
          have h0 : (u : TauCeti.CayleyDickson ℍ[ℚ]) *
              associator (u : TauCeti.CayleyDickson ℍ[ℚ])⁻¹ x y = 0 := by
            rw [← associator_nucleus_mul_left u.2,
              TauCeti.CayleyDickson.mul_inv_cancel₀ hu0,
              associator_apply, one_mul, one_mul, sub_self]
          exact (mul_eq_zero.mp h0).resolve_left hu0
        refine ⟨⟨(u : TauCeti.CayleyDickson ℍ[ℚ])⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
        exact TauCeti.CayleyDickson.mul_inv_cancel₀ hu0 }
  have hsimpleN : IsSimpleRing (NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ])) :=
    (@isSimpleRing_iff_isField (NonAssocRing.nucleus (TauCeti.CayleyDickson ℍ[ℚ])) instCommNuc).mpr
      hfN
  have hH3U : HypH3Unital (TauCeti.CayleyDickson ℍ[ℚ]) :=
    hypH3Unital_iff.mpr ⟨hnonnil, hsimpleN⟩
  have hH3 : HypH3 (TauCeti.CayleyDickson ℍ[ℚ]) := hypH3_iff_unital.mpr hH3U
  have hT1 : HypT1 (TauCeti.CayleyDickson ℍ[ℚ]) :=
    hypT1_iff.mpr (cayleyDickson_rat_nsmul_eq_zero (by decide))
  have hT2 : HypT2 (TauCeti.CayleyDickson ℍ[ℚ]) := hypT2_iff.mpr
    ⟨fun S hcomm ↦ ⟨fun a b c ↦ Subtype.ext <| by
      let _ : NonUnitalNonAssocCommRing S :=
        { (inferInstance : NonUnitalNonAssocRing S) with mul_comm := hcomm }
      let _ : IsAlternative S :=
        { left_alt := fun u v ↦ Subtype.ext (IsLeftAlternative.left_alt u.1 v.1)
          right_alt := fun u v ↦ Subtype.ext (IsRightAlternative.right_alt u.1 v.1) }
      have h3 : (3 : ℕ) • associator a.1 b.1 c.1 = 0 :=
        congrArg Subtype.val (three_nsmul_associator_eq_zero (A := S) a b c)
      exact sub_eq_zero.mp (cayleyDickson_rat_nsmul_eq_zero (by decide) _ h3)⟩,
     cayleyDickson_rat_nsmul_eq_zero (by decide)⟩
  refine ⟨inferInstance, hna, hH1, hH2, hH3, hH3U, hT1, hT2, ?_⟩
  intro h2
  exact one_ne_zero
    (cayleyDickson_rat_nsmul_eq_zero (by decide) (1 : TauCeti.CayleyDickson ℍ[ℚ]) (h2 1))

end IntendedDomainWitness

end Papers.arxiv_2102_09800
