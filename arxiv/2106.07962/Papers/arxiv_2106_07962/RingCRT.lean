module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ReversibleCyclic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Field.ZMod

/-!
# Quotient Ring $R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$ and Chinese Remainder Theorem

Ring-theoretic foundations and Chinese Remainder Theorem decomposition for
$R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$ over a finite field $\mathbb{F}_q$ with
$e \mid (q - 1)$ (Section 2 and Table A of Islam, Martínez-Moro, and Prakash,
`arXiv:2106.07962v1`).

## Main declarations

- `Papers.arxiv_2106_07962.RingR`, `Papers.arxiv_2106_07962.ringRVar`,
  `Papers.arxiv_2106_07962.ringRPolyCoords`: the quotient ring
  $R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$, its canonical generator $u = \overline{X}$,
  cardinality $q^e$ (`card_ringR`), characteristic $p$ (`ringChar_ringR`, `charP_ringR`), and
  polynomial coordinate basis $1, u, \dots, u^{e-1}$ (`ringR_eq_sum_polyCoords`,
  `existsUnique_polyCoords_ringR`).
- `Papers.arxiv_2106_07962.crtFactor`, `Papers.arxiv_2106_07962.crtCofactor`,
  `Papers.arxiv_2106_07962.crtIdempotent`: linear factors $G_i = u - \alpha_i$, deleted products
  $\widehat{G}_i = (u^e - 1)/G_i$, Bezout identities $z_i G_i + h_i \widehat{G}_i = 1$, and
  canonical orthogonal idempotents $\mu_i \in R_{e,q}$ (`sum_crtIdempotent`,
  `crtIdempotent_mul_self`, `crtIdempotent_mul_ne`, `lemma_1_crt_bezout`).
- `Papers.arxiv_2106_07962.ringRCrtEquiv`, `Papers.arxiv_2106_07962.polyRingRCrtEquiv`:
  explicit CRT ring isomorphisms $R_{e,q} \simeq+* \mathbb{F}_q^e$ and
  $R_{e,q}[x] \simeq+* \mathbb{F}_q[x]^e$, unique component decomposition
  (`existsUnique_crt_decomposition`), direct-sum decomposition (`directSum_crtIdempotent`), unit
  characterization (`isUnit_ringR_iff`), and zero-divisor characterization
  (`isZeroDivisor_ringR_iff`).
- `Papers.arxiv_2106_07962.exists_injective_roots_of_dvd_card_sub_one`,
  `Papers.arxiv_2106_07962.finite_maximalSpectrum_ringR`,
  `Papers.arxiv_2106_07962.isMaximal_ideal_ringR_iff`,
  `Papers.arxiv_2106_07962.isPrincipalIdealRing_ringR`,
  `Papers.arxiv_2106_07962.ringRFrobeniusBilin_nondegenerate`,
  `Papers.arxiv_2106_07962.idealAnn_idealAnn_ringR`,
  `Papers.arxiv_2106_07962.not_isChain_ideal_ringR`: root splitting for $e \mid (q - 1)$,
  semilocality, principal ideal ring property, nondegenerate Frobenius trace pairing and
  double-annihilator property, and the non-chain property for $e \ge 2$.
- `Papers.arxiv_2106_07962.example1_and_tableA_row2_crt`,
  `Papers.arxiv_2106_07962.tableA_row1_crt`, `Papers.arxiv_2106_07962.tableA_row3_crt`,
  `Papers.arxiv_2106_07962.tableA_row4_crt`, `Papers.arxiv_2106_07962.tableA_row5_crt`,
  `Papers.arxiv_2106_07962.tableA_row6_crt`: explicit verification of Example 1 and all six
  rows of Table A.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.07962v1`):
- Section 2 (``, lines 127–166): `RingR`, `card_ringR`, `charP_ringR`,
  `ringR_eq_sum_polyCoords`, `finite_maximalSpectrum_ringR`, `isPrincipalIdealRing_ringR`,
  `ringRFrobeniusBilin_nondegenerate`, `idealAnn_idealAnn_ringR`, `not_isChain_ideal_ringR`,
  `ringRCrtEquiv`, `isUnit_ringR_iff`.
- Lemma 1 (``, lines 135–160): `sum_crtIdempotent`, `crtIdempotent_mul_self`,
  `crtIdempotent_mul_ne`, `crtIdempotent_eq_of_bezout`, `lemma_1_crt_bezout`.
- Example 1 (lines 186–211) and Table A (``, lines 549–591):
  `example1_and_tableA_row2_crt`, `tableA_row1_crt`, `tableA_row3_crt`–`tableA_row6_crt`.

## Formalization Notes

In Table A, Row 6 (`e = 4, q = 17`, `main.tex:584`), the second canonical component $s_2$ prints
$a_0 + 13a_1 + 16a_2 + 4a_2$ instead of $a_0 + 13a_1 + 16a_2 + 4a_3$; `tableA_row6_crt`
formalizes the repaired formula and `Errata.lean` verifies the counterexample at $r = u^3$.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2106_07962

/-! ### Quotient ring $R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$ -/

section BasicRing

variable (F : Type*) [Field F] (e : ℕ)

/-- The quotient ring $R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$. -/
abbrev RingR := F[X] ⧸ Ideal.span ({X ^ e - 1} : Set F[X])

/-- The canonical image $u = \overline{X}$ in `RingR F e`. -/
noncomputable def ringRVar : RingR F e :=
  Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) X

/-- Defining equation for `ringRVar`. -/
theorem ringRVar_def :
    ringRVar F e = Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) X := rfl

/-- In `RingR F e`, the generator satisfies $u^e = 1$. -/
@[simp]
theorem ringRVar_pow_self : ringRVar F e ^ e = 1 := by
  rw [ringRVar_def, ← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr dvd_rfl

scoped instance instNontrivialRingR [NeZero e] : Nontrivial (RingR F e) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top]
  intro hu
  have hdeg : (X ^ e - 1 : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hpos : 0 < e := NeZero.pos e
  rw [← C_1, Polynomial.natDegree_X_pow_sub_C] at hdeg
  omega

open scoped Papers.arxiv_2106_07962

/-- The ring $R_{e,q}$ has cardinality $q^e$. -/
theorem card_ringR [Fintype F] [Fintype (RingR F e)] [NeZero e] :
    Fintype.card (RingR F e) = Fintype.card F ^ e := by
  rw [Fintype.card_congr (TauCeti.cyclicQuotLinearEquiv F e).toEquiv.symm,
    Fintype.card_fun, Fintype.card_fin]

/-- As an $\mathbb{F}_q$-vector space, $R_{e,q}$ has dimension $e$. -/
theorem finrank_ringR [NeZero e] :
    Module.finrank F (RingR F e) = e := by
  rw [← (TauCeti.cyclicQuotLinearEquiv F e).finrank_eq, Module.finrank_fin_fun]

/-- If $\mathbb{F}_q$ has characteristic $p$, then $R_{e,q}$ has characteristic $p$. -/
theorem charP_ringR [NeZero e] (p : ℕ) [CharP F p] :
    CharP (RingR F e) p :=
  charP_of_injective_algebraMap (algebraMap F (RingR F e)).injective p

/-- The characteristic of $R_{e,q}$ coincides with the characteristic of $\mathbb{F}_q$. -/
theorem ringChar_ringR [NeZero e] :
    ringChar (RingR F e) = ringChar F := by
  have := charP_ringR F e (ringChar F)
  exact ringChar.eq_iff.mpr this

end BasicRing

open scoped Papers.arxiv_2106_07962

section PolyBasis

variable {F : Type*} [Field F] {e : ℕ} [NeZero e]

/-- Polynomial basis coordinate isomorphism $R_{e,q} \simeq_{\mathbb{F}_q} \mathbb{F}_q^e$. -/
noncomputable def ringRPolyCoords : RingR F e ≃ₗ[F] (Fin e → F) :=
  (TauCeti.cyclicQuotLinearEquiv F e).symm

/-- Defining equation for `ringRPolyCoords`. -/
theorem ringRPolyCoords_def :
    (ringRPolyCoords : RingR F e ≃ₗ[F] (Fin e → F)) =
      (TauCeti.cyclicQuotLinearEquiv F e).symm := rfl

private lemma cyclicQuotLinearEquiv_eq_sum_monomial (a : Fin e → F) :
    TauCeti.cyclicQuotLinearEquiv F e a =
      ∑ i : Fin e, algebraMap F (RingR F e) (a i) * ringRVar F e ^ (i : ℕ) := by
  rw [TauCeti.cyclicQuotLinearEquiv_apply, TauCeti.codewordToPoly_def]
  change Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
    (∑ i : Fin e, Polynomial.monomial (i : ℕ) (a i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ringRVar_def]
  rfl

/-- Every element $r \in R_{e,q}$ expands in the polynomial basis $1, u, \dots, u^{e-1}$. -/
theorem ringR_eq_sum_polyCoords (r : RingR F e) :
    r = ∑ i : Fin e, algebraMap F (RingR F e) (ringRPolyCoords r i) * ringRVar F e ^ (i : ℕ) := by
  have h1 : TauCeti.cyclicQuotLinearEquiv F e (ringRPolyCoords r) = r := by
    rw [ringRPolyCoords_def]
    exact (TauCeti.cyclicQuotLinearEquiv F e).apply_symm_apply r
  rw [← cyclicQuotLinearEquiv_eq_sum_monomial]
  exact h1.symm

/-- Unique representation $r = a_0 + u a_1 + \dots + u^{e-1} a_{e-1}$ in $R_{e,q}$. -/
theorem existsUnique_polyCoords_ringR (r : RingR F e) :
    ∃! a : Fin e → F,
      r = ∑ i : Fin e, algebraMap F (RingR F e) (a i) * ringRVar F e ^ (i : ℕ) := by
  refine ⟨ringRPolyCoords r, ringR_eq_sum_polyCoords r, fun a ha ↦ ?_⟩
  dsimp only at ha
  rw [← cyclicQuotLinearEquiv_eq_sum_monomial] at ha
  have ha' := congrArg (TauCeti.cyclicQuotLinearEquiv F e).symm ha
  rw [(TauCeti.cyclicQuotLinearEquiv F e).symm_apply_apply] at ha'
  exact ha'.symm

end PolyBasis

/-! ### Linear factors of $u^e - 1$, CRT idempotents, and Lemma 1 -/

section CRTFactors

variable {F : Type*} [Field F] {e : ℕ}

/-- Linear factor $G_i(u) = u - \alpha_i$ of $u^e - 1$. -/
noncomputable def crtFactor (α : Fin e → F) (i : Fin e) : F[X] :=
  X - C (α i)

/-- Defining equation for `crtFactor`. -/
theorem crtFactor_def (α : Fin e → F) (i : Fin e) :
    crtFactor α i = X - C (α i) := rfl

/-- Cofactor $\widehat{G}_i(u) = \prod_{j \neq i} (u - \alpha_j) = (u^e - 1)/G_i(u)$. -/
noncomputable def crtCofactor (α : Fin e → F) (i : Fin e) : F[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (α j))

/-- Defining equation for `crtCofactor`. -/
theorem crtCofactor_def (α : Fin e → F) (i : Fin e) :
    crtCofactor α i = ∏ j ∈ Finset.univ.erase i, (X - C (α j)) := rfl

/-- Over any field, $e$ pairwise distinct roots $\alpha_0, \dots, \alpha_{e-1}$ of $u^e - 1$ give
$u^e - 1 = \prod_{i=0}^{e-1} (u - \alpha_i)$. -/
theorem X_pow_sub_one_eq_prod_sub_C [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    (X ^ e - 1 : F[X]) = ∏ i : Fin e, (X - C (α i)) := by
  have hmon : (∏ i : Fin e, (X - C (α i))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ i : Fin e, (X - C (α i))).natDegree = e := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp
  have hdvd : (∏ i : Fin e, (X - C (α i))) ∣ (X ^ e - 1 : F[X]) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun i _ ↦ ?_
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hα.ne hij)))
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hroots i, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hXn0 : (X ^ e - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne e)).ne_zero
  have hq0 : q ≠ 0 := fun h ↦ hXn0 (by simpa [h] using hq)
  have hqdeg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmon.ne_zero hq0, hdeg] at hd
    omega
  have hqlc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [← C_1, (monic_X_pow_sub_C (1 : F) (NeZero.ne e)).leadingCoeff, leadingCoeff_mul,
      hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
    have hlc0 : q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hqdeg] using hqlc
    rw [hqC, hlc0, C_1]
  rw [hq, hq1, mul_one]

/-- Product identity $G_i(u) \widehat{G}_i(u) = u^e - 1$. -/
theorem crtFactor_mul_crtCofactor [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) :
    crtFactor α i * crtCofactor α i = X ^ e - 1 := by
  rw [crtFactor_def, crtCofactor_def,
    Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (α j)) (Finset.mem_univ i),
    ← X_pow_sub_one_eq_prod_sub_C α hα hroots]

/-- Evaluating $\widehat{G}_i$ at $\alpha_i$ is nonzero when $\alpha$ is injective. -/
theorem eval_crtCofactor_self_ne_zero (α : Fin e → F) (hα : Function.Injective α) (i : Fin e) :
    (crtCofactor α i).eval (α i) ≠ 0 := by
  rw [crtCofactor_def, eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj).symm)

/-- Evaluating $\widehat{G}_j$ at $\alpha_i$ vanishes for $i \neq j$. -/
@[simp]
theorem eval_crtCofactor_ne (α : Fin e → F) {i j : Fin e} (hij : i ≠ j) :
    (crtCofactor α j).eval (α i) = 0 := by
  rw [crtCofactor_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)

/-- Explicit Bezout identity $z_i G_i + h_i \widehat{G}_i = 1$ with constant $h_i$. -/
theorem exists_bezout_crtFactor_crtCofactor (α : Fin e → F) (hα : Function.Injective α)
    (i : Fin e) :
    ∃ z h : F[X], z * crtFactor α i + h * crtCofactor α i = 1 := by
  set h : F[X] := C ((crtCofactor α i).eval (α i))⁻¹
  have hdvd : crtFactor α i ∣ (1 - h * crtCofactor α i) := by
    rw [crtFactor_def, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_one, eval_mul, eval_C,
      inv_mul_cancel₀ (eval_crtCofactor_self_ne_zero α hα i), sub_self]
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, h, ?_⟩
  linear_combination -hz

/-- Canonical CRT idempotent $\mu_i \in R_{e,q}$ associated with root $\alpha_i$. -/
noncomputable def crtIdempotent (α : Fin e → F) (i : Fin e) : RingR F e :=
  Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
    (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i)

/-- Defining equation for `crtIdempotent`. -/
theorem crtIdempotent_def (α : Fin e → F) (i : Fin e) :
    crtIdempotent α i =
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
        (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i) := rfl

/-- Any Bezout representation $z_i G_i + h_i \widehat{G}_i = 1$ yields the exact same element
$\mu_i = \overline{h_i \widehat{G}_i}$ in $R_{e,q}$. -/
theorem crtIdempotent_eq_of_bezout [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) {z h : F[X]}
    (hzh : z * crtFactor α i + h * crtCofactor α i = 1) :
    Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (h * crtCofactor α i) =
      crtIdempotent α i := by
  rw [crtIdempotent_def, Ideal.Quotient.eq]
  set c : F := ((crtCofactor α i).eval (α i))⁻¹
  have hdvd : (X ^ e - 1 : F[X]) ∣ (h - C c) * crtCofactor α i := by
    have hh_eval : h.eval (α i) = c := by
      have hz_eval : (z * crtFactor α i + h * crtCofactor α i).eval (α i) = 1 := by
        rw [hzh, eval_one]
      rw [eval_add, eval_mul, crtFactor_def, eval_sub, eval_X, eval_C, sub_self, mul_zero,
        zero_add, eval_mul] at hz_eval
      calc h.eval (α i) = h.eval (α i) * ((crtCofactor α i).eval (α i) * c) := by
            rw [mul_inv_cancel₀ (eval_crtCofactor_self_ne_zero α hα i), mul_one]
        _ = (h.eval (α i) * (crtCofactor α i).eval (α i)) * c := by ring
        _ = 1 * c := by rw [hz_eval]
        _ = c := one_mul c
    have hdvd1 : crtFactor α i ∣ h - C c := by
      rw [crtFactor_def, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hh_eval, sub_self]
    obtain ⟨q, hq⟩ := hdvd1
    refine ⟨q, ?_⟩
    rw [hq, ← crtFactor_mul_crtCofactor α hα hroots i]
    ring
  rw [sub_mul] at hdvd
  exact Ideal.mem_span_singleton.mpr hdvd

private lemma mk_mul_crtIdempotent_eq [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (f : F[X]) (i : Fin e) :
    Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) f * crtIdempotent α i =
      algebraMap F (RingR F e) (f.eval (α i)) * crtIdempotent α i := by
  rw [crtIdempotent_def]
  change Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
      (f * (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i)) =
    Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
      (C (f.eval (α i)) * (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i))
  rw [Ideal.Quotient.eq]
  have hdvd : crtFactor α i ∣ f - C (f.eval (α i)) := by
    rw [crtFactor_def, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  refine Ideal.mem_span_singleton.mpr ⟨C ((crtCofactor α i).eval (α i))⁻¹ * q, ?_⟩
  calc f * (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i) -
        C (f.eval (α i)) * (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i)
      = (f - C (f.eval (α i))) * crtCofactor α i * C ((crtCofactor α i).eval (α i))⁻¹ := by ring
    _ = (crtFactor α i * q) * crtCofactor α i * C ((crtCofactor α i).eval (α i))⁻¹ := by rw [hq]
    _ = (crtFactor α i * crtCofactor α i) * (C ((crtCofactor α i).eval (α i))⁻¹ * q) := by ring
    _ = (X ^ e - 1) * (C ((crtCofactor α i).eval (α i))⁻¹ * q) := by
        rw [crtFactor_mul_crtCofactor α hα hroots i]

/-- **Lemma 1 (``, orthogonality for distinct indices)**: $\mu_i \mu_j = 0$ for
$i \neq j$. -/
@[simp]
theorem crtIdempotent_mul_ne [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {i j : Fin e} (hij : i ≠ j) :
    crtIdempotent α i * crtIdempotent α j = 0 := by
  rw [crtIdempotent_def, mk_mul_crtIdempotent_eq α hα hroots, eval_mul, eval_C,
    eval_crtCofactor_ne α hij.symm, mul_zero, map_zero, zero_mul]

/-- **Lemma 1 (``, idempotence)**: $\mu_i^2 = \mu_i$ for each $i$. -/
@[simp]
theorem crtIdempotent_mul_self [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) :
    crtIdempotent α i * crtIdempotent α i = crtIdempotent α i := by
  nth_rw 1 [crtIdempotent_def]
  rw [mk_mul_crtIdempotent_eq α hα hroots, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_crtCofactor_self_ne_zero α hα i), map_one, one_mul]

/-- **Lemma 1 (``, partition of unity)**: $\sum_{i=0}^{e-1} \mu_i = 1$ in $R_{e,q}$. -/
@[simp]
theorem sum_crtIdempotent [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    ∑ i : Fin e, crtIdempotent α i = 1 := by
  set s : RingR F e := 1 - ∑ i : Fin e, crtIdempotent α i
  have hprod : ∏ i : Fin e, (1 - crtIdempotent α i) = s := by
    have hind : ∀ T : Finset (Fin e),
        ∏ i ∈ T, (1 - crtIdempotent α i) = 1 - ∑ i ∈ T, crtIdempotent α i := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
        have hmul : (1 - crtIdempotent α a) * (1 - ∑ i ∈ T, crtIdempotent α i) =
            1 - (crtIdempotent α a + ∑ i ∈ T, crtIdempotent α i) := by
          rw [sub_mul, one_mul, mul_sub, mul_one, Finset.mul_sum]
          have h0 : ∑ i ∈ T, crtIdempotent α a * crtIdempotent α i = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              crtIdempotent_mul_ne α hα hroots (ne_of_mem_of_not_mem hi ha).symm
          rw [h0, sub_zero]
          ring
        exact hmul
    exact hind Finset.univ
  have hzero : ∏ i : Fin e, (1 - crtIdempotent α i) = 0 := by
    have hex : ∀ i : Fin e, ∃ z h : F[X], z * crtFactor α i + h * crtCofactor α i = 1 :=
      fun i ↦ exists_bezout_crtFactor_crtCofactor α hα i
    choose z h hzh using hex
    have hcongr : ∀ i : Fin e, 1 - crtIdempotent α i =
        Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (z i * crtFactor α i) := by
      intro i
      rw [← crtIdempotent_eq_of_bezout α hα hroots i (hzh i), ← map_one (Ideal.Quotient.mk _),
        ← map_sub]
      congr 1
      linear_combination -(hzh i)
    simp_rw [hcongr, ← map_prod, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [Finset.prod_mul_distrib, X_pow_sub_one_eq_prod_sub_C α hα hroots]
    refine ⟨∏ i : Fin e, z i, ?_⟩
    simp_rw [crtFactor_def]
    ring
  have hs0 : (1 : RingR F e) - ∑ i : Fin e, crtIdempotent α i = 0 := hprod.symm.trans hzero
  exact (sub_eq_zero.mp hs0).symm

/-- **Lemma 1 (``, Bezout form)**: for any $z_i, h_i \in \mathbb{F}_q[u]$ with
$z_i G_i + h_i \widehat{G}_i = 1$, the elements $\mu_i = \overline{h_i \widehat{G}_i} \in R_{e,q}$
form a complete system of orthogonal idempotents. -/
theorem lemma_1_crt_bezout [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (z h : Fin e → F[X])
    (hzh : ∀ i : Fin e, z i * crtFactor α i + h i * crtCofactor α i = 1) :
    (∑ i : Fin e, Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
      (h i * crtCofactor α i) = 1) ∧
    (∀ i j : Fin e,
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (h i * crtCofactor α i) *
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (h j * crtCofactor α j) =
        if i = j then
          Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (h i * crtCofactor α i)
        else 0) := by
  have hmu : ∀ i : Fin e,
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (h i * crtCofactor α i) =
        crtIdempotent α i :=
    fun i ↦ crtIdempotent_eq_of_bezout α hα hroots i (hzh i)
  simp_rw [hmu]
  refine ⟨sum_crtIdempotent α hα hroots, fun i j ↦ ?_⟩
  split_ifs with hij
  · subst hij
    exact crtIdempotent_mul_self α hα hroots i
  · exact crtIdempotent_mul_ne α hα hroots hij

end CRTFactors

/-! ### Chinese Remainder Theorem isomorphism $R_{e,q} \simeq+* \mathbb{F}_q^e$ -/

section CRTIsomorphism

variable {F : Type*} [Field F] {e : ℕ}

private lemma ringRCrt_algebraMap_mul_idempotent (α : Fin e → F) (a : F) (i : Fin e) :
    algebraMap F (RingR F e) a * crtIdempotent α i =
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X]))
        (C a * (C ((crtCofactor α i).eval (α i))⁻¹ * crtCofactor α i)) := rfl

/-- Explicit Chinese Remainder Theorem ring isomorphism $R_{e,q} \simeq+* \mathbb{F}_q^e$
associated with pairwise distinct roots $\alpha_0, \dots, \alpha_{e-1}$ of $u^e - 1$. -/
noncomputable def ringRCrtEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    RingR F e ≃+* (Fin e → F) where
  toFun := Ideal.Quotient.lift (Ideal.span ({X ^ e - 1} : Set F[X]))
    (RingHom.pi fun i ↦ Polynomial.evalRingHom (α i)) fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      ext i
      simp [hroots i]
  invFun s := ∑ i : Fin e, algebraMap F (RingR F e) (s i) * crtIdempotent α i
  left_inv r := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change ∑ i : Fin e, algebraMap F (RingR F e) (f.eval (α i)) * crtIdempotent α i =
      Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) f
    simp_rw [← mk_mul_crtIdempotent_eq α hα hroots f]
    rw [← Finset.mul_sum, sum_crtIdempotent α hα hroots, mul_one]
  right_inv s := by
    ext i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [ringRCrt_algebraMap_mul_idempotent, Ideal.Quotient.lift_mk]
      simp [inv_mul_cancel₀ (eval_crtCofactor_self_ne_zero α hα i)]
    · intro j _ hji
      rw [ringRCrt_algebraMap_mul_idempotent, Ideal.Quotient.lift_mk]
      simp [hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  map_mul' := RingHom.map_mul _
  map_add' := RingHom.map_add _

/-- Defining equation for `ringRCrtEquiv`. -/
theorem ringRCrtEquiv_def [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (f : F[X]) (i : Fin e) :
    ringRCrtEquiv α hα hroots
        (Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) f) i =
      f.eval (α i) := rfl

/-- Evaluation of `ringRCrtEquiv` on a quotient representative. -/
@[simp]
theorem ringRCrtEquiv_mk [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (f : F[X]) (i : Fin e) :
    ringRCrtEquiv α hα hroots
        (Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) f) i =
      f.eval (α i) := rfl

/-- Evaluation of `(ringRCrtEquiv α hα hroots).symm`. -/
@[simp]
theorem ringRCrtEquiv_symm_apply [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (s : Fin e → F) :
    (ringRCrtEquiv α hα hroots).symm s =
      ∑ i : Fin e, algebraMap F (RingR F e) (s i) * crtIdempotent α i := rfl

/-- `ringRCrtEquiv` maps `crtIdempotent α i` to the `i`-th standard basis vector. -/
@[simp]
theorem ringRCrtEquiv_crtIdempotent [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i j : Fin e) :
    ringRCrtEquiv α hα hroots (crtIdempotent α i) j = if i = j then 1 else 0 := by
  rw [crtIdempotent_def, ringRCrtEquiv_mk, eval_mul, eval_C]
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (eval_crtCofactor_self_ne_zero α hα i)]
  · simp [hij, Ne.symm hij]

/-- `ringRCrtEquiv` maps `algebraMap F (RingR F e) a` to the constant vector `fun _ ↦ a`. -/
@[simp]
theorem ringRCrtEquiv_algebraMap [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (a : F) (i : Fin e) :
    ringRCrtEquiv α hα hroots (algebraMap F (RingR F e) a) i = a := by
  change ringRCrtEquiv α hα hroots
    (Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (C a)) i = a
  rw [ringRCrtEquiv_mk, eval_C]

/-- `ringRCrtEquiv` maps `ringRVar F e` to `α`. -/
@[simp]
theorem ringRCrtEquiv_ringRVar [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) :
    ringRCrtEquiv α hα hroots (ringRVar F e) i = α i := by
  rw [ringRVar_def, ringRCrtEquiv_mk, eval_X]

/-- Every element $r \in R_{e,q}$ has a unique CRT expansion $r = \sum_{i=0}^{e-1} s_i \mu_i$
with $s_i \in \mathbb{F}_q$. -/
theorem existsUnique_crt_decomposition [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (r : RingR F e) :
    ∃! s : Fin e → F, r = ∑ i : Fin e, algebraMap F (RingR F e) (s i) * crtIdempotent α i := by
  refine ⟨ringRCrtEquiv α hα hroots r, ?_, fun s hs ↦ ?_⟩
  · have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply r
    rw [ringRCrtEquiv_symm_apply] at hs
    exact hs.symm
  · dsimp only at hs
    exact (ringRCrtEquiv α hα hroots).symm_apply_eq.mp hs.symm

/-- Direct sum decomposition $R_{e,q} = \bigoplus_{i=0}^{e-1} \mu_i R_{e,q}$. -/
theorem directSum_crtIdempotent [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    DirectSum.IsInternal (fun i : Fin e ↦ Ideal.span ({crtIdempotent α i} : Set (RingR F e))) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxi, hxj⟩
    have hle : (⨆ (j) (_ : j ≠ i), Ideal.span ({crtIdempotent α j} : Set (RingR F e))) ≤
        Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e)) := by
      refine iSup₂_le fun j hij ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change crtIdempotent α j ∈ Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e))
      rw [Ideal.mem_span_singleton]
      exact ⟨crtIdempotent α j, by
        rw [sub_mul, one_mul, crtIdempotent_mul_ne α hα hroots hij.symm, sub_zero]⟩
    have hx1mi : x ∈ Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e)) := hle hxj
    change x ∈ Ideal.span ({crtIdempotent α i} : Set (RingR F e)) at hxi
    rw [Ideal.mem_span_singleton] at hxi hx1mi
    obtain ⟨c, rfl⟩ := hxi
    obtain ⟨d, hd⟩ := hx1mi
    have horth : crtIdempotent α i * (1 - crtIdempotent α i) = 0 := by
      rw [mul_sub, mul_one, crtIdempotent_mul_self α hα hroots i, sub_self]
    calc crtIdempotent α i * c
        = (crtIdempotent α i * c) * (crtIdempotent α i + (1 - crtIdempotent α i)) := by
            rw [add_sub_cancel, mul_one]
      _ = (crtIdempotent α i * c) * crtIdempotent α i +
            (crtIdempotent α i * c) * (1 - crtIdempotent α i) := by rw [mul_add]
      _ = ((1 - crtIdempotent α i) * d) * crtIdempotent α i +
            (crtIdempotent α i * (1 - crtIdempotent α i)) * c := by
            rw [← hd]; ring
      _ = ((1 - crtIdempotent α i) * crtIdempotent α i) * d + 0 * c := by
            rw [horth]; ring
      _ = 0 := by rw [mul_comm (1 - crtIdempotent α i), horth, zero_mul, zero_mul, add_zero]
  · rw [eq_top_iff]
    intro r _
    have hr : r = ∑ i : Fin e,
        ((algebraMap F (RingR F e) (ringRCrtEquiv α hα hroots r i)) • crtIdempotent α i) := by
      have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply r
      rw [ringRCrtEquiv_symm_apply] at hs
      refine hs.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_eq_mul]
    rw [hr]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      (Submodule.smul_mem (Ideal.span ({crtIdempotent α i} : Set (RingR F e))) _
        (Submodule.subset_span rfl))

/-- Unit characterization in $R_{e,q}$: $r = \sum_{i=0}^{e-1} s_i \mu_i$ is a unit in $R_{e,q}$ if
and only if each component $s_i \in \mathbb{F}_q$ is nonzero. -/
theorem isUnit_ringR_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (r : RingR F e) :
    IsUnit r ↔ ∀ i : Fin e, ringRCrtEquiv α hα hroots r i ≠ 0 := by
  rw [← MulEquiv.isUnit_map (ringRCrtEquiv α hα hroots).toMulEquiv, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero]
  rfl

/-- Zero-divisor characterization in $R_{e,q}$: an element $r = \sum_{i=0}^{e-1} s_i \mu_i$
annihilates a nonzero element of $R_{e,q}$ if and only if some component $s_i \in \mathbb{F}_q$
vanishes. -/
theorem isZeroDivisor_ringR_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (r : RingR F e) :
    (∃ x : RingR F e, x ≠ 0 ∧ r * x = 0) ↔ ∃ i : Fin e, ringRCrtEquiv α hα hroots r i = 0 := by
  constructor
  · rintro ⟨x, hx0, hrx⟩
    have hx_ne : ∃ i : Fin e, ringRCrtEquiv α hα hroots x i ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      apply (ringRCrtEquiv α hα hroots).injective
      ext i
      rw [h i, map_zero, Pi.zero_apply]
    obtain ⟨i, hxi⟩ := hx_ne
    have hmul := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) hrx
    rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply] at hmul
    exact ⟨i, (mul_eq_zero.mp hmul).resolve_right hxi⟩
  · rintro ⟨i, hri⟩
    refine ⟨crtIdempotent α i, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) h0
      simp at h1
    · apply (ringRCrtEquiv α hα hroots).injective
      ext j
      rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply, ringRCrtEquiv_crtIdempotent]
      split_ifs with hij
      · subst hij; rw [hri, zero_mul]
      · rw [mul_zero]

end CRTIsomorphism

/-! ### Polynomial CRT isomorphism $R_{e,q}[x] \simeq+* \mathbb{F}_q[x]^e$ -/

section PolyCRTIsomorphism

variable {F : Type*} [Field F] {e : ℕ}

/-- Explicit ring isomorphism $R_{e,q}[x] \simeq+* \mathbb{F}_q[x]^e$ induced by `ringRCrtEquiv`.
-/
noncomputable def polyRingRCrtEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    (RingR F e)[X] ≃+* (Fin e → F[X]) where
  toFun := RingHom.pi fun i ↦ Polynomial.mapRingHom
    ((Pi.evalRingHom (fun _ : Fin e ↦ F) i).comp (ringRCrtEquiv α hα hroots).toRingHom)
  invFun p := ∑ i : Fin e, C (crtIdempotent α i) * (p i).map (algebraMap F (RingR F e))
  left_inv f := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      change (∑ i : Fin e, C (crtIdempotent α i) *
          (((RingHom.pi fun j ↦ Polynomial.mapRingHom
            ((Pi.evalRingHom (fun _ : Fin e ↦ F) j).comp
              (ringRCrtEquiv α hα hroots).toRingHom)) (f₁ + f₂)) i).map
            (algebraMap F (RingR F e))) = f₁ + f₂
      simp only [map_add, Pi.add_apply, Polynomial.map_add, mul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial k r =>
      rw [← C_mul_X_pow_eq_monomial]
      have hterm : ∀ i : Fin e,
          C (crtIdempotent α i) *
            ((RingHom.pi fun j ↦ Polynomial.mapRingHom
              ((Pi.evalRingHom (fun _ : Fin e ↦ F) j).comp
                (ringRCrtEquiv α hα hroots).toRingHom)) (C r * X ^ k) i).map
              (algebraMap F (RingR F e)) =
          C (algebraMap F (RingR F e) (ringRCrtEquiv α hα hroots r i) *
            crtIdempotent α i) * X ^ k := by
        intro i
        rw [RingHom.pi_apply]
        simp only [coe_mapRingHom, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
          RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Pi.evalRingHom_apply, ← mul_assoc, ← map_mul, mul_comm (crtIdempotent α i)]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
      congr 2
      have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply r
      rw [ringRCrtEquiv_symm_apply] at hs
      exact hs
  right_inv p := by
    ext i k
    rw [RingHom.pi_apply, coe_mapRingHom]
    dsimp only
    rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i]
    · simp only [Polynomial.lcoeff_apply, coeff_map, map_mul, ringRCrtEquiv_crtIdempotent,
        ↓reduceIte, one_mul, coeff_C_mul, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Pi.evalRingHom_apply, ringRCrtEquiv_algebraMap]
    · intro j _ hji
      simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  map_mul' := RingHom.map_mul _
  map_add' := RingHom.map_add _

/-- Coefficient evaluation of `polyRingRCrtEquiv`. -/
@[simp]
theorem polyRingRCrtEquiv_apply_coeff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (f : (RingR F e)[X]) (i : Fin e) (k : ℕ) :
    (polyRingRCrtEquiv α hα hroots f i).coeff k =
      ringRCrtEquiv α hα hroots (f.coeff k) i := by
  change (f.map _).coeff k = _
  rw [coeff_map]
  rfl

/-- Evaluation of `(polyRingRCrtEquiv α hα hroots).symm`. -/
@[simp]
theorem polyRingRCrtEquiv_symm_apply [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (p : Fin e → F[X]) :
    (polyRingRCrtEquiv α hα hroots).symm p =
      ∑ i : Fin e, C (crtIdempotent α i) * (p i).map (algebraMap F (RingR F e)) := rfl

/-- `polyRingRCrtEquiv` maps `X` to the constant family `fun _ ↦ X`. -/
@[simp]
theorem polyRingRCrtEquiv_X [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots X i = X := by
  change (X : (RingR F e)[X]).map _ = X
  exact Polynomial.map_X _

/-- `polyRingRCrtEquiv` maps `C r` to `fun i ↦ C (ringRCrtEquiv α hα hroots r i)`. -/
@[simp]
theorem polyRingRCrtEquiv_C [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (r : RingR F e) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots (C r) i = C (ringRCrtEquiv α hα hroots r i) := by
  change (C r).map _ = _
  exact Polynomial.map_C _

/-- `polyRingRCrtEquiv` maps `X ^ n - 1` to `fun _ ↦ X ^ n - 1`. -/
@[simp]
theorem polyRingRCrtEquiv_X_pow_sub_one [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (n : ℕ) (i : Fin e) :
    polyRingRCrtEquiv α hα hroots (X ^ n - 1 : (RingR F e)[X]) i = X ^ n - 1 := by
  rw [map_sub, map_pow, Pi.sub_apply, Pi.pow_apply, polyRingRCrtEquiv_X, map_one, Pi.one_apply]

/-- Divisibility in $R_{e,q}[x]$ reduces componentwise via `polyRingRCrtEquiv`. -/
theorem dvd_iff_polyRingRCrtEquiv [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (g f : (RingR F e)[X]) :
    g ∣ f ↔ ∀ i : Fin e, polyRingRCrtEquiv α hα hroots g i ∣ polyRingRCrtEquiv α hα hroots f i := by
  set φ := polyRingRCrtEquiv α hα hroots
  refine ⟨fun ⟨q, hq⟩ i ↦ ⟨φ q i, by rw [hq, map_mul, Pi.mul_apply]⟩, fun h ↦ ?_⟩
  choose q hq using h
  refine ⟨φ.symm q, φ.injective ?_⟩
  ext i
  rw [map_mul, Pi.mul_apply, φ.apply_symm_apply, hq i]

end PolyCRTIsomorphism

/-! ### Semilocality, Frobenius property, PID property, and non-chain property of $R_{e,q}$ -/

section RingProperties

/-- When $e \mid (q - 1)$ over a finite field $\mathbb{F}_q$ ($e \neq 0$), $u^e - 1$ admits $e$
pairwise distinct roots in $\mathbb{F}_q$. -/
theorem exists_injective_roots_of_dvd_card_sub_one (F : Type*) [Field F] [Fintype F]
    (e : ℕ) [NeZero e] (he : e ∣ Fintype.card F - 1) :
    ∃ α : Fin e → F, Function.Injective α ∧ ∀ i : Fin e, α i ^ e = 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  set m : ℕ := (Fintype.card F - 1) / e
  obtain ⟨a, b, hab⟩ := exists_pair_ne F
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (by omega) he) (NeZero.pos e)
  have hm : e * m = Fintype.card F - 1 := Nat.mul_div_cancel' he
  set ζ : Fˣ := g ^ m
  have hord_ζ : orderOf ζ = e := by
    rw [orderOf_pow' g (Nat.ne_of_gt hm_pos), hord_g, ← hm,
      Nat.gcd_eq_right (dvd_mul_left m e), Nat.mul_div_cancel e hm_pos]
  have hpow_ζ : ζ ^ e = 1 := hord_ζ ▸ pow_orderOf_eq_one ζ
  refine ⟨fun i : Fin e ↦ ((ζ ^ (i : ℕ) : Fˣ) : F), fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hunit : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := Units.ext hij
    have hi : (i : ℕ) < orderOf ζ := Nat.lt_of_lt_of_eq i.2 hord_ζ.symm
    have hj : (j : ℕ) < orderOf ζ := Nat.lt_of_lt_of_eq j.2 hord_ζ.symm
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hunit)
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hpow_ζ, one_pow, Units.val_one]

/-- The quotient ring $R_{e,q}$ is semilocal (its maximal spectrum is finite). -/
theorem finite_maximalSpectrum_ringR (F : Type*) [Field F] [Finite F] (e : ℕ) [NeZero e] :
    Finite (MaximalSpectrum (RingR F e)) := by
  have : Finite (RingR F e) :=
    Finite.of_equiv (Fin e → F) (TauCeti.cyclicQuotLinearEquiv F e).toEquiv
  have hfin_ideal : Finite (Ideal (RingR F e)) :=
    Finite.of_injective (SetLike.coe : Ideal (RingR F e) → Set (RingR F e)) SetLike.coe_injective
  exact Finite.of_injective MaximalSpectrum.asIdeal fun x y h ↦ MaximalSpectrum.ext h

variable {F : Type*} [Field F] {e : ℕ}

private lemma isMaximal_span_one_sub_crtIdempotent [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (i : Fin e) :
    (Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e))).IsMaximal := by
  set φ := ringRCrtEquiv α hα hroots
  let ev : RingR F e →+* F := (Pi.evalRingHom (fun _ : Fin e ↦ F) i).comp φ.toRingHom
  have hev_surj : Function.Surjective ev :=
    (Function.surjective_eval i).comp φ.surjective
  have hker : RingHom.ker ev = Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e)) := by
    ext r
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hr
      refine ⟨r, ?_⟩
      apply φ.injective
      ext j
      rw [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      by_cases hij : i = j
      · subst hij
        have hr' : φ r i = 0 := hr
        rw [hr', ringRCrtEquiv_crtIdempotent]
        simp
      · have hne : ringRCrtEquiv α hα hroots (crtIdempotent α i) j = 0 := by
          rw [ringRCrtEquiv_crtIdempotent, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        change φ r j = (1 - ringRCrtEquiv α hα hroots (crtIdempotent α i) j) * φ r j
        rw [hne, sub_zero, one_mul]
    · rintro ⟨q, rfl⟩
      change φ ((1 - crtIdempotent α i) * q) i = 0
      simp [φ]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective ev hev_surj

/-- Under $e \mid (q - 1)$, the maximal ideals of $R_{e,q}$ are precisely the $e$ ideals
$\langle 1 - \mu_i \rangle$. -/
theorem isMaximal_ideal_ringR_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Ideal (RingR F e)) :
    M.IsMaximal ↔ ∃ i : Fin e, M = Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e)) := by
  constructor
  · intro hM
    have hex : ∃ i : Fin e, crtIdempotent α i ∉ M := by
      by_contra hall
      push Not at hall
      have h1 : (1 : RingR F e) ∈ M := by
        rw [← sum_crtIdempotent α hα hroots]
        exact M.sum_mem fun i _ ↦ hall i
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
    obtain ⟨i, hiM⟩ := hex
    have hle : Ideal.span ({1 - crtIdempotent α i} : Set (RingR F e)) ≤ M := by
      rw [Ideal.span_singleton_le_iff_mem]
      by_contra h1mi
      obtain ⟨r, y, hyM, hry⟩ := hM.exists_inv h1mi
      have hy_eq : 1 - r * (1 - crtIdempotent α i) = y := by linear_combination -hry
      have hmul := M.mul_mem_right (crtIdempotent α i) hyM
      rw [← hy_eq] at hmul
      have hsimp : (1 - r * (1 - crtIdempotent α i)) * crtIdempotent α i =
          crtIdempotent α i := by
        calc (1 - r * (1 - crtIdempotent α i)) * crtIdempotent α i
            = crtIdempotent α i -
                r * (crtIdempotent α i - crtIdempotent α i * crtIdempotent α i) := by ring
          _ = crtIdempotent α i - r * 0 := by
              rw [crtIdempotent_mul_self α hα hroots i, sub_self]
          _ = crtIdempotent α i := by ring
      rw [hsimp] at hmul
      exact hiM hmul
    exact ⟨i, ((isMaximal_span_one_sub_crtIdempotent α hα hroots i).eq_of_le hM.ne_top hle).symm⟩
  · rintro ⟨i, rfl⟩
    exact isMaximal_span_one_sub_crtIdempotent α hα hroots i

/-- Under $e \mid (q - 1)$, $R_{e,q}$ is a principal ideal ring. -/
theorem isPrincipalIdealRing_ringR [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    IsPrincipalIdealRing (RingR F e) := by
  classical
  set φ := ringRCrtEquiv α hα hroots
  refine ⟨fun I ↦ ?_⟩
  let s : Fin e → F := fun i ↦ if (φ.symm (Pi.single i (1 : F)) ∈ I) then 1 else 0
  refine ⟨φ.symm s, ?_⟩
  have hs_mem : φ.symm s ∈ I := by
    have hdecomp : s = ∑ i : Fin e,
        Pi.single i (if (φ.symm (Pi.single i (1 : F)) ∈ I) then (1 : F) else 0) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [s]
      · intro j _ hji
        simp [hji]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hdecomp, map_sum]
    refine I.sum_mem fun i _ ↦ ?_
    split_ifs with hi
    · exact hi
    · simp [I.zero_mem]
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs_mem))
  rw [Ideal.mem_span_singleton]
  refine ⟨x, ?_⟩
  apply φ.injective
  rw [map_mul, φ.apply_symm_apply]
  ext i
  rw [Pi.mul_apply]
  by_cases hi : φ.symm (Pi.single i (1 : F)) ∈ I
  · have hsi : s i = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [hsi, one_mul]
  · have hsi : s i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hxi : φ x i = 0 := by
      by_contra hne
      have hsingle : φ.symm (Pi.single i (1 : F)) =
          φ.symm (Pi.single i (φ x i)⁻¹) * x := by
        apply φ.injective
        rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
        ext j
        by_cases hij : i = j
        · subst hij; simp [hne]
        · simp [hij]
      exact hi (hsingle ▸ I.mul_mem_left _ hx)
    rw [hsi, hxi, zero_mul]

/-- Standard Frobenius $\mathbb{F}_q$-linear trace functional on $R_{e,q}$. -/
noncomputable def ringRFrobeniusLinear [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) : RingR F e →ₗ[F] F where
  toFun r := ∑ i : Fin e, ringRCrtEquiv α hα hroots r i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Algebra.smul_def, map_mul, Pi.mul_apply, ringRCrtEquiv_algebraMap,
      ← Finset.mul_sum]
    rfl

/-- Defining equation for `ringRFrobeniusLinear`. -/
theorem ringRFrobeniusLinear_def [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (r : RingR F e) :
    ringRFrobeniusLinear α hα hroots r = ∑ i : Fin e, ringRCrtEquiv α hα hroots r i := rfl

/-- Symmetric Frobenius $\mathbb{F}_q$-bilinear pairing $(x, y) \mapsto \lambda(xy)$ on
$R_{e,q}$. -/
noncomputable def ringRFrobeniusBilin [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) : LinearMap.BilinForm F (RingR F e) where
  toFun x :=
    { toFun := fun y ↦ ringRFrobeniusLinear α hα hroots (x * y)
      map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun a y ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul, map_add]
  map_smul' a x := LinearMap.ext fun y ↦ by simp

/-- Defining equation for `ringRFrobeniusBilin`. -/
theorem ringRFrobeniusBilin_apply [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (x y : RingR F e) :
    ringRFrobeniusBilin α hα hroots x y = ∑ i : Fin e,
      ringRCrtEquiv α hα hroots x i * ringRCrtEquiv α hα hroots y i := by
  change ringRFrobeniusLinear α hα hroots (x * y) = _
  simp [ringRFrobeniusLinear_def]

/-- The Frobenius pairing on $R_{e,q}$ is nondegenerate (establishing that $R_{e,q}$ is a finite
commutative Frobenius ring). -/
theorem ringRFrobeniusBilin_nondegenerate [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    (ringRFrobeniusBilin α hα hroots).Nondegenerate := by
  have hleft : ∀ x : RingR F e,
      (∀ y : RingR F e, ringRFrobeniusBilin α hα hroots x y = 0) → x = 0 := by
    intro x hx
    apply (ringRCrtEquiv α hα hroots).injective
    ext i
    have hi := hx (crtIdempotent α i)
    rw [ringRFrobeniusBilin_apply] at hi
    simp only [ringRCrtEquiv_crtIdempotent, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    rw [hi, map_zero, Pi.zero_apply]
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  rw [ringRFrobeniusBilin_apply]
  simp_rw [mul_comm (ringRCrtEquiv α hα hroots y _)]
  rw [← ringRFrobeniusBilin_apply]
  exact hy x

/-- Double-annihilator property $\mathrm{Ann}(\mathrm{Ann}(I)) = I$ for every ideal $I$ of
$R_{e,q}$ (Frobenius property). -/
theorem idealAnn_idealAnn_ringR [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (I : Ideal (RingR F e)) :
    (I.annihilator).annihilator = I := by
  refine le_antisymm ?_ fun x hx ↦ Submodule.mem_annihilator.mpr fun y hy ↦ by
    rw [smul_eq_mul, mul_comm]
    exact Submodule.mem_annihilator.mp hy x hx
  intro x hx
  set φ := ringRCrtEquiv α hα hroots
  have hx_decomp : x = ∑ i : Fin e, algebraMap F (RingR F e) (φ x i) • crtIdempotent α i := by
    have hs := φ.symm_apply_apply x
    rw [ringRCrtEquiv_symm_apply] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [smul_eq_mul]
  rw [hx_decomp]
  refine I.sum_mem fun i _ ↦ ?_
  by_cases hi : crtIdempotent α i ∈ I
  · exact I.smul_mem (algebraMap F (RingR F e) (φ x i)) hi
  · have hann : crtIdempotent α i ∈ I.annihilator := Submodule.mem_annihilator.mpr fun y hy ↦ by
      rw [smul_eq_mul]
      by_contra hmul0
      have hcrt_ne : φ y i ≠ 0 := by
        intro hy0
        apply hmul0
        apply φ.injective
        ext j
        rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply, ringRCrtEquiv_crtIdempotent]
        split_ifs with hij
        · subst hij; rw [hy0, mul_zero]
        · rw [zero_mul]
      have hmem : crtIdempotent α i =
          (algebraMap F (RingR F e) (φ y i)⁻¹ * crtIdempotent α i) * y := by
        apply φ.injective
        ext j
        rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, ringRCrtEquiv_algebraMap,
          ringRCrtEquiv_crtIdempotent]
        split_ifs with hij
        · subst hij; simp [hcrt_ne]
        · simp
      exact hi (hmem ▸ I.mul_mem_left _ hy)
    have hmul : x * crtIdempotent α i = 0 := by
      simpa only [smul_eq_mul] using Submodule.mem_annihilator.mp hx (crtIdempotent α i) hann
    have hi0 : φ x i = 0 := by
      have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) hmul
      rw [map_mul, Pi.mul_apply, map_zero, Pi.zero_apply, ringRCrtEquiv_crtIdempotent] at h1
      simpa using h1
    rw [hi0, map_zero, zero_smul]
    exact I.zero_mem

end RingProperties

section RingPropertiesExplicit

/-- For $e \ge 2$ and $e \mid (q - 1)$, $R_{e,q}$ has incomparable principal ideals
$\langle \mu_0 \rangle$ and $\langle \mu_1 \rangle$, so it is not a chain ring. -/
theorem not_isChain_ideal_ringR (F : Type*) [Field F] [Fintype F] {e : ℕ} (he2 : 2 ≤ e)
    (hedvd : e ∣ Fintype.card F - 1) :
    ¬ IsChain (· ≤ ·) (Set.univ : Set (Ideal (RingR F e))) := by
  have : NeZero e := ⟨by omega⟩
  obtain ⟨α, hα, hroots⟩ := exists_injective_roots_of_dvd_card_sub_one F e hedvd
  set i₀ : Fin e := ⟨0, by omega⟩
  set i₁ : Fin e := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hval : (i₀ : ℕ) = (i₁ : ℕ) := congrArg Fin.val h
    simp [i₀, i₁] at hval
  set I₀ : Ideal (RingR F e) := Ideal.span {crtIdempotent α i₀}
  set I₁ : Ideal (RingR F e) := Ideal.span {crtIdempotent α i₁}
  intro hchain
  have hneI : I₀ ≠ I₁ := by
    intro heq
    have hmem : crtIdempotent α i₀ ∈ I₁ := heq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i₀) hc
    simp [hne.symm] at h1
  rcases hchain (Set.mem_univ I₀) (Set.mem_univ I₁) hneI with h01 | h10
  · have hmem : crtIdempotent α i₀ ∈ I₁ := h01 (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i₀) hc
    simp [hne.symm] at h1
  · have hmem : crtIdempotent α i₁ ∈ I₀ := h10 (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i₁) hc
    simp [hne] at h1
end RingPropertiesExplicit

/-! ### Example 1 and Table A (``) -/
section ConcreteCRT

private lemma crtIdempotent_explicit_eq {F : Type*} [Field F] {e : ℕ}
    (α c : Fin e → F) (hα : Function.Injective α)
    (hc : ∀ i : Fin e, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1) (i : Fin e) :
    Ideal.Quotient.mk (Ideal.span ({X ^ e - 1} : Set F[X])) (C (c i) * crtCofactor α i) =
      crtIdempotent α i := by
  rw [crtIdempotent_def]
  have heval : (crtCofactor α i).eval (α i) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    rw [crtCofactor_def, eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hne : (crtCofactor α i).eval (α i) ≠ 0 := eval_crtCofactor_self_ne_zero α hα i
  have hci : c i * (crtCofactor α i).eval (α i) = 1 := heval ▸ hc i
  have hceq : c i = ((crtCofactor α i).eval (α i))⁻¹ :=
    mul_right_cancel₀ hne (hci.trans (inv_mul_cancel₀ hne).symm)
  rw [hceq]

private lemma ringRCrtEquiv_poly_eval_apply {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (a : Fin e → F) (i : Fin e) :
    ringRCrtEquiv α hα hroots
      (∑ k : Fin e, algebraMap F (RingR F e) (a k) * ringRVar F e ^ (k : ℕ)) i =
    ∑ k : Fin e, a k * α i ^ (k : ℕ) := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Pi.mul_apply, map_pow, Pi.pow_apply, ringRCrtEquiv_algebraMap,
    ringRCrtEquiv_ringRVar]

private lemma crt_coords_explicit {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (a : Fin e → F) :
    (∑ k : Fin e, algebraMap F (RingR F e) (a k) * ringRVar F e ^ (k : ℕ)) =
      ∑ i : Fin e, algebraMap F (RingR F e) (∑ k : Fin e, a k * α i ^ (k : ℕ)) *
        crtIdempotent α i := by
  apply (ringRCrtEquiv α hα hroots).injective
  ext j
  rw [ringRCrtEquiv_poly_eval_apply, map_sum, Finset.sum_apply]
  simp only [map_mul, Pi.mul_apply, ringRCrtEquiv_algebraMap, ringRCrtEquiv_crtIdempotent,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Table A, Row 1** (`main.tex:560`): for $e = 2$ over any field $\mathbb{F}_q$ of odd
characteristic ($2 \neq 0$), $\mu_1 = \frac{1+u}{2}$ and $\mu_2 = \frac{1-u}{2}$ form orthogonal
idempotents summing to $1$, and $a_0 + u a_1 = (a_0 + a_1)\mu_1 + (a_0 - a_1)\mu_2$. -/
theorem tableA_row1_crt (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    let α : Fin 2 → F := ![1, -1]
    have hα : Function.Injective α := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [α, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hij ⊢
      · exact absurd (eq_neg_iff_add_eq_zero.mp hij) (by simpa only [one_add_one_eq_two] using h2)
      · exact absurd (eq_neg_iff_add_eq_zero.mp hij.symm)
          (by simpa only [one_add_one_eq_two] using h2)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := fun i ↦ by fin_cases i <;> simp [α]
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set F[X]))
        (C (2⁻¹ : F) * (1 + X))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set F[X]))
        (C (2⁻¹ : F) * (1 - X))) ∧
    (∀ a₀ a₁ : F,
      algebraMap F (RingR F 2) a₀ + ringRVar F 2 * algebraMap F (RingR F 2) a₁ =
        algebraMap F (RingR F 2) (a₀ + a₁) * crtIdempotent α 0 +
          algebraMap F (RingR F 2) (a₀ - a₁) * crtIdempotent α 1) := by
  intro α hα hroots
  have hc : ∀ i : Fin 2,
      (![2⁻¹, -2⁻¹] : Fin 2 → F) i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by
    intro i
    fin_cases i
    · have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      change 2⁻¹ * ∏ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, (α 0 - α j) = 1
      rw [he, Finset.prod_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, α]
      rw [sub_neg_eq_add, one_add_one_eq_two, inv_mul_cancel₀ h2]
    · have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      change -2⁻¹ * ∏ j ∈ (Finset.univ : Finset (Fin 2)).erase 1, (α 1 - α j) = 1
      rw [he, Finset.prod_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, α]
      rw [show (-1 - 1 : F) = -2 by ring, neg_mul_neg, inv_mul_cancel₀ h2]
  have h0 : crtIdempotent α 0 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set F[X])) (C (2⁻¹ : F) * (1 + X)) := by
    rw [← crtIdempotent_explicit_eq α ![2⁻¹, -2⁻¹] hα hc 0]
    congr 1
    have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [crtCofactor_def, he, Finset.prod_singleton]
    simp [α, sub_neg_eq_add, add_comm]
  have h1 : crtIdempotent α 1 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set F[X])) (C (2⁻¹ : F) * (1 - X)) := by
    rw [← crtIdempotent_explicit_eq α ![2⁻¹, -2⁻¹] hα hc 1]
    congr 1
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [crtCofactor_def, he, Finset.prod_singleton]
    have hc1 : (![2⁻¹, -2⁻¹] : Fin 2 → F) 1 = -2⁻¹ := rfl
    have hα0 : α 0 = 1 := rfl
    rw [hc1, hα0, map_neg, C_1]
    ring
  refine ⟨h0, h1, fun a₀ a₁ ↦ ?_⟩
  have hcoords := crt_coords_explicit α hα hroots ![a₀, a₁]
  simp_rw [Fin.sum_univ_two] at hcoords
  have hb0 : (![a₀, a₁] : Fin 2 → F) 0 = a₀ := rfl
  have hb1 : (![a₀, a₁] : Fin 2 → F) 1 = a₁ := rfl
  rw [hb0, hb1] at hcoords
  simpa only [Fin.val_zero, Fin.val_one, α, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, pow_one, mul_one, mul_neg_one, ← sub_eq_add_neg,
    mul_comm (ringRVar F 2) (algebraMap F (RingR F 2) a₁)] using hcoords

local instance instFactPrimeFiveCRT : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenCRT : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeThirteenCRT : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrimeSeventeenCRT : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- **Example 1 & Table A, Row 2** (`main.tex:186-211, 563-565`): over $\mathbb{F}_7$ with $e = 3$,
$u^3 - 1 = (u+3)(u+5)(u+6)$, $\mu_1 = 6(u+5)(u+6)$, $\mu_2 = 3(u+3)(u+6)$,
$\mu_3 = 5(u+3)(u+5)$ form orthogonal idempotents summing to $1$, and
$a_0 + u a_1 + u^2 a_2 = (a_0 + 4a_1 + 2a_2)\mu_1 + (a_0 + 2a_1 + 4a_2)\mu_2 +
(a_0 + a_1 + a_2)\mu_3$. -/
theorem example1_and_tableA_row2_crt :
    let α : Fin 3 → ZMod 7 := ![4, 2, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 3, α i ^ 3 = 1 := by decide
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X]))
        (6 * (X + 5) * (X + 6))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X]))
        (3 * (X + 3) * (X + 6))) ∧
    (crtIdempotent α 2 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X]))
        (5 * (X + 3) * (X + 5))) ∧
    (∀ a₀ a₁ a₂ : ZMod 7,
      algebraMap (ZMod 7) (RingR (ZMod 7) 3) a₀ +
        ringRVar (ZMod 7) 3 * algebraMap (ZMod 7) (RingR (ZMod 7) 3) a₁ +
        ringRVar (ZMod 7) 3 ^ 2 * algebraMap (ZMod 7) (RingR (ZMod 7) 3) a₂ =
      algebraMap (ZMod 7) (RingR (ZMod 7) 3) (a₀ + 4 * a₁ + 2 * a₂) * crtIdempotent α 0 +
      algebraMap (ZMod 7) (RingR (ZMod 7) 3) (a₀ + 2 * a₁ + 4 * a₂) * crtIdempotent α 1 +
      algebraMap (ZMod 7) (RingR (ZMod 7) 3) (a₀ + a₁ + a₂) * crtIdempotent α 2) := by
  intro α hα hroots
  set c : Fin 3 → ZMod 7 := ![6, 3, 5]
  have hc : ∀ i : Fin 3, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by decide
  have ha0 : α 0 = -(3 : ZMod 7) := by decide
  have ha1 : α 1 = -(5 : ZMod 7) := by decide
  have ha2 : α 2 = -(6 : ZMod 7) := by decide
  have h0 : crtIdempotent α 0 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X])) (6 * (X + 5) * (X + 6)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 0]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha1, ha2, show c 0 = 6 from rfl,
      map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, mul_assoc]
  have h1 : crtIdempotent α 1 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X])) (3 * (X + 3) * (X + 6)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 1]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha0, ha2, show c 1 = 3 from rfl,
      map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, mul_assoc]
  have h2 : crtIdempotent α 2 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 7)[X])) (5 * (X + 3) * (X + 5)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 2]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha0, ha1, show c 2 = 5 from rfl,
      map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, mul_assoc]
  refine ⟨h0, h1, h2, fun a₀ a₁ a₂ ↦ ?_⟩
  have hcoords := crt_coords_explicit α hα hroots ![a₀, a₁, a₂]
  simp_rw [Fin.sum_univ_three] at hcoords
  have hb0 : (![a₀, a₁, a₂] : Fin 3 → ZMod 7) 0 = a₀ := rfl
  have hb1 : (![a₀, a₁, a₂] : Fin 3 → ZMod 7) 1 = a₁ := rfl
  have hb2 : (![a₀, a₁, a₂] : Fin 3 → ZMod 7) 2 = a₂ := rfl
  have hα2 : α 2 = 1 := rfl
  have hpow0 : (4 : ZMod 7) ^ 2 = 2 := by decide
  have hpow1 : (2 : ZMod 7) ^ 2 = 4 := by decide
  rw [hb0, hb1, hb2] at hcoords
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_pow, mul_one,
    hpow0, hpow1, hα2, α, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_comm (ringRVar (ZMod 7) 3) (algebraMap (ZMod 7) (RingR (ZMod 7) 3) a₁),
    mul_comm (ringRVar (ZMod 7) 3 ^ 2) (algebraMap (ZMod 7) (RingR (ZMod 7) 3) a₂),
    mul_comm a₁ 4, mul_comm a₂ 2, mul_comm a₁ 2, mul_comm a₂ 4] using hcoords

/-- **Table A, Row 3** (`main.tex:568-570`): over $\mathbb{F}_{13}$ with $e = 3$,
$\mu_1 = 3(u+10)(u+12)$, $\mu_2 = (u+4)(u+12)$, $\mu_3 = 9(u+4)(u+10)$, and
$a_0 + u a_1 + u^2 a_2 = (a_0 + 9a_1 + 3a_2)\mu_1 + (a_0 + 3a_1 + 9a_2)\mu_2 +
(a_0 + a_1 + a_2)\mu_3$. -/
theorem tableA_row3_crt :
    let α : Fin 3 → ZMod 13 := ![9, 3, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 3, α i ^ 3 = 1 := by decide
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X]))
        (3 * (X + 10) * (X + 12))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X]))
        ((X + 4) * (X + 12))) ∧
    (crtIdempotent α 2 = Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X]))
        (9 * (X + 4) * (X + 10))) ∧
    (∀ a₀ a₁ a₂ : ZMod 13,
      algebraMap (ZMod 13) (RingR (ZMod 13) 3) a₀ +
        ringRVar (ZMod 13) 3 * algebraMap (ZMod 13) (RingR (ZMod 13) 3) a₁ +
        ringRVar (ZMod 13) 3 ^ 2 * algebraMap (ZMod 13) (RingR (ZMod 13) 3) a₂ =
      algebraMap (ZMod 13) (RingR (ZMod 13) 3) (a₀ + 9 * a₁ + 3 * a₂) * crtIdempotent α 0 +
      algebraMap (ZMod 13) (RingR (ZMod 13) 3) (a₀ + 3 * a₁ + 9 * a₂) * crtIdempotent α 1 +
      algebraMap (ZMod 13) (RingR (ZMod 13) 3) (a₀ + a₁ + a₂) * crtIdempotent α 2) := by
  intro α hα hroots
  set c : Fin 3 → ZMod 13 := ![3, 1, 9]
  have hc : ∀ i : Fin 3, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by decide
  have ha0 : α 0 = -(4 : ZMod 13) := by decide
  have ha1 : α 1 = -(10 : ZMod 13) := by decide
  have ha2 : α 2 = -(12 : ZMod 13) := by decide
  have hc0 : c 0 = 3 := rfl
  have hc1 : c 1 = 1 := rfl
  have hc2 : c 2 = 9 := rfl
  have h0 : crtIdempotent α 0 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X]))
        (3 * (X + 10) * (X + 12)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 0]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha1, ha2, hc0, map_neg, map_neg,
      sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, mul_assoc]
  have h1 : crtIdempotent α 1 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X])) ((X + 4) * (X + 12)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 1]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha0, ha2, hc1, map_neg, map_neg,
      sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, C_1, one_mul]
  have h2 : crtIdempotent α 2 =
      Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (ZMod 13)[X]))
        (9 * (X + 4) * (X + 10)) := by
    rw [← crtIdempotent_explicit_eq α c hα hc 2]
    congr 1
    have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [crtCofactor_def, herase, Finset.prod_pair (by decide), ha0, ha1, hc2, map_neg, map_neg,
      sub_neg_eq_add, sub_neg_eq_add]
    simp only [map_ofNat, mul_assoc]
  refine ⟨h0, h1, h2, fun a₀ a₁ a₂ ↦ ?_⟩
  have hcoords := crt_coords_explicit α hα hroots ![a₀, a₁, a₂]
  simp_rw [Fin.sum_univ_three] at hcoords
  have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hα0 : α 0 = 9 := rfl
  have hα1 : α 1 = 3 := rfl
  have hα2 : α 2 = 1 := rfl
  have hb0 : (![a₀, a₁, a₂] : Fin 3 → ZMod 13) 0 = a₀ := rfl
  have hb1 : (![a₀, a₁, a₂] : Fin 3 → ZMod 13) 1 = a₁ := rfl
  have hb2 : (![a₀, a₁, a₂] : Fin 3 → ZMod 13) 2 = a₂ := rfl
  rw [hv0, hv1, hv2, hα0, hα1, hα2, hb0, hb1, hb2, show (9 : ZMod 13) ^ 2 = 3 by decide,
    show (3 : ZMod 13) ^ 2 = 9 by decide, show (1 : ZMod 13) ^ 2 = 1 by decide] at hcoords
  simpa only [pow_zero, pow_one, mul_one,
    mul_comm (ringRVar (ZMod 13) 3) (algebraMap (ZMod 13) (RingR (ZMod 13) 3) a₁),
    mul_comm (ringRVar (ZMod 13) 3 ^ 2) (algebraMap (ZMod 13) (RingR (ZMod 13) 3) a₂),
    mul_comm a₁ 9, mul_comm a₂ 3, mul_comm a₁ 3, mul_comm a₂ 9] using hcoords

private lemma prod_erase_four_eq {α : Type*} (f : Fin 4 → α) [CommMonoid α] :
    (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, f j = f 1 * f 2 * f 3) ∧
    (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 1, f j = f 0 * f 2 * f 3) ∧
    (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 2, f j = f 0 * f 1 * f 3) ∧
    (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 3, f j = f 0 * f 1 * f 2) := by
  have h0 : (Finset.univ : Finset (Fin 4)).erase 0 = insert 1 (insert 2 {3}) := by decide
  have h1 : (Finset.univ : Finset (Fin 4)).erase 1 = insert 0 (insert 2 {3}) := by decide
  have h2 : (Finset.univ : Finset (Fin 4)).erase 2 = insert 0 (insert 1 {3}) := by decide
  have h3 : (Finset.univ : Finset (Fin 4)).erase 3 = insert 0 (insert 1 {2}) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, mul_assoc]
  · rw [h1, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, mul_assoc]
  · rw [h2, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, mul_assoc]
  · rw [h3, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, mul_assoc]

private lemma fin4_crt_eval {F : Type*} [CommRing F] (r₀ r₁ r₂ r₃ : F)
    (h₀ : r₀ ^ (2 : ℕ) = 1) (h₀' : r₀ ^ (3 : ℕ) = r₀)
    (h₁ : r₁ ^ (2 : ℕ) = r₃) (h₁' : r₁ ^ (3 : ℕ) = r₂)
    (h₂ : r₂ ^ (2 : ℕ) = r₃) (h₂' : r₂ ^ (3 : ℕ) = r₁) (a : Fin 4 → F) (i : Fin 4) :
    ∑ k : Fin 4, a k * (![r₀, r₁, r₂, 1] i) ^ (k : ℕ) =
      ![a 0 + r₀ * a 1 + a 2 + r₀ * a 3,
        a 0 + r₁ * a 1 + r₃ * a 2 + r₂ * a 3,
        a 0 + r₂ * a 1 + r₃ * a 2 + r₁ * a 3,
        a 0 + a 1 + a 2 + a 3] i := by
  fin_cases i <;> rw [Fin.sum_univ_four]
  · change a 0 * r₀ ^ 0 + a 1 * r₀ ^ 1 + a 2 * r₀ ^ 2 + a 3 * r₀ ^ 3 =
      a 0 + r₀ * a 1 + a 2 + r₀ * a 3
    rw [h₀, h₀']; ring
  · change a 0 * r₁ ^ 0 + a 1 * r₁ ^ 1 + a 2 * r₁ ^ 2 + a 3 * r₁ ^ 3 =
      a 0 + r₁ * a 1 + r₃ * a 2 + r₂ * a 3
    rw [h₁, h₁']; ring
  · change a 0 * r₂ ^ 0 + a 1 * r₂ ^ 1 + a 2 * r₂ ^ 2 + a 3 * r₂ ^ 3 =
      a 0 + r₂ * a 1 + r₃ * a 2 + r₁ * a 3
    rw [h₂, h₂']; ring
  · change a 0 * (1 : F) ^ 0 + a 1 * (1 : F) ^ 1 + a 2 * (1 : F) ^ 2 + a 3 * (1 : F) ^ 3 =
      a 0 + a 1 + a 2 + a 3
    ring

/-- **Table A, Row 4** (`main.tex:573-576`): over $\mathbb{F}_5$ with $e = 4$,
$\mu_1 = (u+2)(u+3)(u+4)$, $\mu_2 = 2(u+1)(u+3)(u+4)$, $\mu_3 = 3(u+1)(u+2)(u+4)$,
$\mu_4 = 4(u+1)(u+2)(u+3)$, and $s_i = r(\alpha_i)$ for $\alpha = (4, 3, 2, 1)$. -/
theorem tableA_row4_crt :
    let α : Fin 4 → ZMod 5 := ![4, 3, 2, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 4, α i ^ 4 = 1 := by decide
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 5)[X]))
        ((X + 2) * (X + 3) * (X + 4))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 5)[X]))
        (2 * (X + 1) * (X + 3) * (X + 4))) ∧
    (crtIdempotent α 2 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 5)[X]))
        (3 * (X + 1) * (X + 2) * (X + 4))) ∧
    (crtIdempotent α 3 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 5)[X]))
        (4 * (X + 1) * (X + 2) * (X + 3))) ∧
    (∀ a : Fin 4 → ZMod 5,
      ringRCrtEquiv α hα hroots
        (∑ k : Fin 4,
          algebraMap (ZMod 5) (RingR (ZMod 5) 4) (a k) * ringRVar (ZMod 5) 4 ^ (k : ℕ)) =
      ![a 0 + 4 * a 1 + a 2 + 4 * a 3,
        a 0 + 3 * a 1 + 4 * a 2 + 2 * a 3,
        a 0 + 2 * a 1 + 4 * a 2 + 3 * a 3,
        a 0 + a 1 + a 2 + a 3]) := by
  intro α hα hroots
  set c : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
  have hc : ∀ i : Fin 4, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by decide
  obtain ⟨hp0, hp1, hp2, hp3⟩ := prod_erase_four_eq (fun j ↦ X - C (α j))
  have ha0 : α 0 = -(1 : ZMod 5) := by decide
  have ha1 : α 1 = -(2 : ZMod 5) := by decide
  have ha2 : α 2 = -(3 : ZMod 5) := by decide
  have ha3 : α 3 = -(4 : ZMod 5) := by decide
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 2 := rfl
  have hc2 : c 2 = 3 := rfl
  have hc3 : c 3 = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun a ↦ ?_⟩
  · rw [← crtIdempotent_explicit_eq α c hα hc 0, crtCofactor_def, hp0, ha1, ha2, ha3, hc0]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, one_mul, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 1, crtCofactor_def, hp1, ha0, ha2, ha3, hc1]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 2, crtCofactor_def, hp2, ha0, ha1, ha3, hc2]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 3, crtCofactor_def, hp3, ha0, ha1, ha2, hc3]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · ext i
    rw [ringRCrtEquiv_poly_eval_apply]
    exact fin4_crt_eval (4 : ZMod 5) 3 2 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a i

/-- **Table A, Row 5** (`main.tex:578-581`): over $\mathbb{F}_{13}$ with $e = 4$,
$\mu_1 = 3(u+5)(u+8)(u+12)$, $\mu_2 = 2(u+1)(u+8)(u+12)$, $\mu_3 = 11(u+1)(u+5)(u+12)$,
$\mu_4 = 10(u+1)(u+5)(u+8)$, and $s_i = r(\alpha_i)$ for $\alpha = (12, 8, 5, 1)$. -/
theorem tableA_row5_crt :
    let α : Fin 4 → ZMod 13 := ![12, 8, 5, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 4, α i ^ 4 = 1 := by decide
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 13)[X]))
        (3 * (X + 5) * (X + 8) * (X + 12))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 13)[X]))
        (2 * (X + 1) * (X + 8) * (X + 12))) ∧
    (crtIdempotent α 2 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 13)[X]))
        (11 * (X + 1) * (X + 5) * (X + 12))) ∧
    (crtIdempotent α 3 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 13)[X]))
        (10 * (X + 1) * (X + 5) * (X + 8))) ∧
    (∀ a : Fin 4 → ZMod 13,
      ringRCrtEquiv α hα hroots
        (∑ k : Fin 4,
          algebraMap (ZMod 13) (RingR (ZMod 13) 4) (a k) * ringRVar (ZMod 13) 4 ^ (k : ℕ)) =
      ![a 0 + 12 * a 1 + a 2 + 12 * a 3,
        a 0 + 8 * a 1 + 12 * a 2 + 5 * a 3,
        a 0 + 5 * a 1 + 12 * a 2 + 8 * a 3,
        a 0 + a 1 + a 2 + a 3]) := by
  intro α hα hroots
  set c : Fin 4 → ZMod 13 := ![3, 2, 11, 10]
  have hc : ∀ i : Fin 4, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by decide
  obtain ⟨hp0, hp1, hp2, hp3⟩ := prod_erase_four_eq (fun j ↦ X - C (α j))
  have ha0 : α 0 = -(1 : ZMod 13) := by decide
  have ha1 : α 1 = -(5 : ZMod 13) := by decide
  have ha2 : α 2 = -(8 : ZMod 13) := by decide
  have ha3 : α 3 = -(12 : ZMod 13) := by decide
  have hc0 : c 0 = 3 := rfl
  have hc1 : c 1 = 2 := rfl
  have hc2 : c 2 = 11 := rfl
  have hc3 : c 3 = 10 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun a ↦ ?_⟩
  · rw [← crtIdempotent_explicit_eq α c hα hc 0, crtCofactor_def, hp0, ha1, ha2, ha3, hc0]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 1, crtCofactor_def, hp1, ha0, ha2, ha3, hc1]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 2, crtCofactor_def, hp2, ha0, ha1, ha3, hc2]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 3, crtCofactor_def, hp3, ha0, ha1, ha2, hc3]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · ext i
    rw [ringRCrtEquiv_poly_eval_apply]
    exact fin4_crt_eval (12 : ZMod 13) 8 5 12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a i

/-- **Table A, Row 6 (repaired)** (`main.tex:583-586`): over $\mathbb{F}_{17}$ with $e = 4$,
$\mu_1 = 4(u+4)(u+13)(u+16)$, $\mu_2 = 16(u+1)(u+13)(u+16)$, $\mu_3 = (u+1)(u+4)(u+16)$,
$\mu_4 = 13(u+1)(u+4)(u+13)$, and repaired second component
$s_2 = a_0 + 13a_1 + 16a_2 + 4a_3$. -/
theorem tableA_row6_crt :
    let α : Fin 4 → ZMod 17 := ![16, 13, 4, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 4, α i ^ 4 = 1 := by decide
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 17)[X]))
        (4 * (X + 4) * (X + 13) * (X + 16))) ∧
    (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 17)[X]))
        (16 * (X + 1) * (X + 13) * (X + 16))) ∧
    (crtIdempotent α 2 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 17)[X]))
        ((X + 1) * (X + 4) * (X + 16))) ∧
    (crtIdempotent α 3 = Ideal.Quotient.mk (Ideal.span ({X ^ 4 - 1} : Set (ZMod 17)[X]))
        (13 * (X + 1) * (X + 4) * (X + 13))) ∧
    (∀ a : Fin 4 → ZMod 17,
      ringRCrtEquiv α hα hroots
        (∑ k : Fin 4,
          algebraMap (ZMod 17) (RingR (ZMod 17) 4) (a k) * ringRVar (ZMod 17) 4 ^ (k : ℕ)) =
      ![a 0 + 16 * a 1 + a 2 + 16 * a 3,
        a 0 + 13 * a 1 + 16 * a 2 + 4 * a 3,
        a 0 + 4 * a 1 + 16 * a 2 + 13 * a 3,
        a 0 + a 1 + a 2 + a 3]) := by
  intro α hα hroots
  set c : Fin 4 → ZMod 17 := ![4, 16, 1, 13]
  have hc : ∀ i : Fin 4, c i * ∏ j ∈ Finset.univ.erase i, (α i - α j) = 1 := by decide
  obtain ⟨hp0, hp1, hp2, hp3⟩ := prod_erase_four_eq (fun j ↦ X - C (α j))
  have ha0 : α 0 = -(1 : ZMod 17) := by decide
  have ha1 : α 1 = -(4 : ZMod 17) := by decide
  have ha2 : α 2 = -(13 : ZMod 17) := by decide
  have ha3 : α 3 = -(16 : ZMod 17) := by decide
  have hc0 : c 0 = 4 := rfl
  have hc1 : c 1 = 16 := rfl
  have hc2 : c 2 = 1 := rfl
  have hc3 : c 3 = 13 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun a ↦ ?_⟩
  · rw [← crtIdempotent_explicit_eq α c hα hc 0, crtCofactor_def, hp0, ha1, ha2, ha3, hc0]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 1, crtCofactor_def, hp1, ha0, ha2, ha3, hc1]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 2, crtCofactor_def, hp2, ha0, ha1, ha3, hc2]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, one_mul, mul_assoc]
  · rw [← crtIdempotent_explicit_eq α c hα hc 3, crtCofactor_def, hp3, ha0, ha1, ha2, hc3]
    simp only [map_neg, sub_neg_eq_add, map_ofNat, C_1, mul_assoc]
  · ext i
    rw [ringRCrtEquiv_poly_eval_apply]
    exact fin4_crt_eval (16 : ZMod 17) 13 4 16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a i

end ConcreteCRT

end Papers.arxiv_2106_07962
