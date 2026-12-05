module

/- Source paper attribution (adapted work):
   Adapted from: N. Uday Kiran, "An Algebraic Approach to q-Partial Fractions and
   Sylvester Denumerants", arXiv:2104.10989, https://arxiv.org/abs/2104.10989
   (The Ramanujan Journal, DOI: 10.1007/s11139-022-00595-z). Copyright (c) 2021-2022
   N. Uday Kiran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source work; no endorsement by the original author is implied.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Field

/-!
# Algebraic Partial Fractions and the Extended Cover-Up Method

Formalization in Lean with standard axioms of Section 1.2 (`\ref{our_methodology}`) and
Section 2 (`\ref{sec_PFs}`) of N. Uday Kiran, *An Algebraic Approach to $q$-Partial Fractions
and Sylvester Denumerants* (`main.tex`, `arXiv:2104.10989`).

Over an arbitrary field $K$, we develop `coprimeSubmonoid`, the quotient remainder homomorphism
`quotientRemHom` ($\eta$), the Generalized Remainder Theorem (`substStep`, `iterSubstRem`), the
localization-quotient isomorphism `locQuotientEquiv`, the symbolic evaluation operator (`polyEval`,
`locEval`) and its rules, the remainder reduction and Fundamental Lemmas, the Extended Cover-Up
Theorem in $K[X]$ and $\mathrm{RatFunc}\,K$, worked examples, and `\ref{pow_k_eval}`.

## Main declarations

- `coprimeSubmonoid`, `coprimeSubmonoid_def`, `mem_coprimeSubmonoid_iff`,
  `mem_coprimeSubmonoid_iff_forall_prime_not_dvd`
- `quotientRemHom`, `quotientRemHom_mk`, `quotientRemHom_eq_minDegree`
- `substStep`, `substStep_def`, `degree_substStep_lt`, `iterSubstRem`, `iterSubstRem_eq_mod`,
  `rem_X_pow_101_add_five_X_pow_31_rat`
- `locQuotientEquiv`, `locQuotientEquiv_apply`, `locQuotientEquiv_symm_apply`
- `polyEval`, `polyEval_def`, `polyEval_eq_of_isCoprime`, `locEval`, `locEval_def`,
  `locEval_mk_eq_polyEval`, `polyEval_one_denom`, `polyEval_add`, `polyEval_frac_add`,
  `polyEval_mul`, `polyEval_subst`, `degree_polyEval_lt`, `polyEval_mul_mod_eq`
- `sum_mod_mul_eraseProd_eq`, `sum_polyEval_mul_eraseProd_eq_one`, `coverUp_mul_eq`,
  `div_prod_eq_sum_polyEval`, `partialFraction_sq_add_cube_add_rat`,
  `partialFraction_sq_add_cube_add_rat_source_counterexample`, `polyEval_inv_pow_pow`,
  `polyEval_inv_pow`

## Source correspondence

- `\label{our_methodology}`, `\label{cover_up}` (lines 275–297, 609–655):
  `coverUp_mul_eq`, `div_prod_eq_sum_polyEval`, `partialFraction_sq_add_cube_add_rat`,
  `partialFraction_sq_add_cube_add_rat_source_counterexample`.
- `\label{ax}`, `S_a`, `\cite{laudano}` (lines 422–468):
  `coprimeSubmonoid`, `mem_coprimeSubmonoid_iff_forall_prime_not_dvd`, `quotientRemHom`,
  `quotientRemHom_mk`, `quotientRemHom_eq_minDegree`, `substStep`, `degree_substStep_lt`,
  `iterSubstRem`, `iterSubstRem_eq_mod`, `rem_X_pow_101_add_five_X_pow_31_rat`.
- `\label{eval}`, `\label{lem_res}` (lines 477–515):
  `locQuotientEquiv`, `polyEval`, `polyEval_eq_of_isCoprime`, `locEval`, `locEval_mk_eq_polyEval`,
  `polyEval_one_denom`, `polyEval_add`, `polyEval_frac_add`, `polyEval_mul`, `polyEval_subst`,
  `degree_polyEval_lt`, `polyEval_mul_mod_eq`.
- `\label{lem_rem}`, `\label{pow_k_eval}` (lines 550–605, 679–688):
  `sum_mod_mul_eraseProd_eq`, `sum_polyEval_mul_eraseProd_eq_one`, `polyEval_inv_pow_pow`,
  `polyEval_inv_pow`.

## Formalization Notes

1. In Section 2 (`main.tex`, lines 648, 652), the remainder of
   $x^4 - a^2 x^2 + a^4$ modulo $x^3 + b^3$ is $-a^2 x^2 - b^3 x + a^4$, not
   $-a^2 x^2 - b^3 x - a^4$ (refuted at $a = b = 1$ by
   `partialFraction_sq_add_cube_add_rat_source_counterexample`, repaired in
   `partialFraction_sq_add_cube_add_rat`).
2. In the proof of `\ref{lem_bez2}` (`line 604`), $(\sum a_i \alpha_i) / f$ is a polynomial
   ($f \mid \sum a_i \alpha_i$), not necessarily zero; `sum_polyEval_mul_eraseProd_eq_one` proves
   the identity via congruence modulo each $p_i$ without $\deg f < \deg(\prod p_i)$.
-/

@[expose] public section

namespace Papers.arxiv_2104_10989

section PolynomialPart

open Polynomial

section CoprimeSubmonoid

variable {K : Type*} [CommRing K]

/-- The multiplicative submonoid of `K[X]` consisting of polynomials coprime to `a`. -/
def coprimeSubmonoid (a : K[X]) : Submonoid K[X] where
  carrier := {g | IsCoprime g a}
  mul_mem' {_ _} hg₁ hg₂ := hg₁.mul_left hg₂
  one_mem' := isCoprime_one_left

/-- Defining carrier set of `coprimeSubmonoid a`. -/
theorem coprimeSubmonoid_def (a : K[X]) :
    (coprimeSubmonoid a : Set K[X]) = {g | IsCoprime g a} := rfl

@[simp, grind =]
theorem mem_coprimeSubmonoid_iff {a g : K[X]} : g ∈ coprimeSubmonoid a ↔ IsCoprime g a := Iff.rfl

end CoprimeSubmonoid

section CoprimeSubmonoidField

variable {K : Type*} [Field K]

/-- When `a ≠ 0`, `g ∈ coprimeSubmonoid a` iff no prime divisor of `a` divides `g`. -/
theorem mem_coprimeSubmonoid_iff_forall_prime_not_dvd {a g : K[X]} (ha : a ≠ 0) :
    g ∈ coprimeSubmonoid a ↔ ∀ p : K[X], Prime p → p ∣ a → ¬ p ∣ g := by
  rw [mem_coprimeSubmonoid_iff]
  refine ⟨fun hcop p hp hpa hpg ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hpg hpa), fun h ↦ ?_⟩
  refine EuclideanDomain.isCoprime_of_dvd (fun ⟨_, ha0⟩ ↦ ha ha0) fun z hzu hz0 hzg hza ↦ ?_
  obtain ⟨p, hp, hpz⟩ := WfDvdMonoid.exists_irreducible_factor hzu hz0
  exact h p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) (hpz.trans hza) (hpz.trans hzg)

end CoprimeSubmonoidField

section QuotientRem

variable {K : Type*} [Field K]

/-- The additive homomorphism `(K[X] ⧸ Ideal.span {a}) →+ K[X]` mapping each coset `f + (a)` to
its Euclidean remainder `f % a` modulo `a ≠ 0`. -/
noncomputable def quotientRemHom {a : K[X]} (ha : a ≠ 0) : (K[X] ⧸ Ideal.span {a}) →+ K[X] :=
  let remHom : K[X] →+ K[X] :=
    { toFun := fun f ↦ f % a
      map_zero' := (mod_eq_self_iff ha).mpr
        (by rw [degree_zero, bot_lt_iff_ne_bot]; exact degree_ne_bot.mpr ha)
      map_add' := fun f g ↦ add_mod f g a }
  QuotientAddGroup.lift (Ideal.span {a} : Ideal K[X]).toAddSubgroup remHom fun f hf ↦ by
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hf
    exact EuclideanDomain.mod_eq_zero.mpr hf

@[simp, grind =]
theorem quotientRemHom_mk {a : K[X]} (ha : a ≠ 0) (f : K[X]) :
    quotientRemHom ha (Ideal.Quotient.mk (Ideal.span {a}) f) = f % a := rfl

/-- For `0 < a.natDegree`, `quotientRemHom ha A` equals `0` if `0` lies in the coset `A` (`A = 0`),
and otherwise is the unique polynomial of minimal `natDegree` in `A`. -/
theorem quotientRemHom_eq_minDegree {a : K[X]} (ha : a ≠ 0) (hdeg : 0 < a.natDegree)
    (A : K[X] ⧸ Ideal.span {a}) :
    (A = 0 → quotientRemHom ha A = 0) ∧
      (A ≠ 0 → Ideal.Quotient.mk (Ideal.span {a}) (quotientRemHom ha A) = A ∧
        (∀ g : K[X], Ideal.Quotient.mk (Ideal.span {a}) g = A →
          g ≠ quotientRemHom ha A → (quotientRemHom ha A).natDegree < g.natDegree) ∧
        (∀ r : K[X], Ideal.Quotient.mk (Ideal.span {a}) r = A →
          (∀ g : K[X], Ideal.Quotient.mk (Ideal.span {a}) g = A → r.natDegree ≤ g.natDegree) →
          quotientRemHom ha A = r)) := by
  refine ⟨fun hA ↦ by simp [hA], fun _ ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective A
  have hr_mk : Ideal.Quotient.mk (Ideal.span {a})
      (quotientRemHom ha (Ideal.Quotient.mk (Ideal.span {a}) f)) =
      Ideal.Quotient.mk (Ideal.span {a}) f := by
    rw [quotientRemHom_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-(f / a), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  have hstrict : ∀ g, Ideal.Quotient.mk (Ideal.span {a}) g = Ideal.Quotient.mk (Ideal.span {a}) f →
      g ≠ quotientRemHom ha (Ideal.Quotient.mk (Ideal.span {a}) f) →
      (quotientRemHom ha (Ideal.Quotient.mk (Ideal.span {a}) f)).natDegree < g.natDegree := by
    intro g hg hne; rw [quotientRemHom_mk] at hne ⊢
    obtain ⟨q, hq⟩ : a ∣ g - f % a := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, hg, ← quotientRemHom_mk ha f, hr_mk]
    have hq0 : q ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [hq, h0, mul_zero]))
    have hlt_sub : (f % a).natDegree < (g - f % a).natDegree := (natDegree_mod_lt f
      hdeg.ne').trans_le (by rw [hq, natDegree_mul ha hq0]; exact Nat.le_add_right _ _)
    have hg_deg : g.natDegree = (g - f % a).natDegree :=
      (congrArg natDegree (sub_add_cancel g (f % a))).symm.trans
        (natDegree_add_eq_left_of_natDegree_lt hlt_sub)
    exact hg_deg ▸ hlt_sub
  refine ⟨hr_mk, hstrict, fun r hr hmin ↦ ?_⟩
  by_contra hne; have h1 := hstrict r hr (Ne.symm hne); have h2 := hmin _ hr_mk; omega

end QuotientRem

section GeneralizedRemainder

section CommRingStep

variable {K : Type*} [CommRing K]

/-- One step of the Generalized Remainder substitution rule: decompose `f = (f /ₘ X ^ k) * X ^ k +
f %ₘ X ^ k` and replace `X ^ k` by `s`. -/
noncomputable def substStep (k : ℕ) (s f : K[X]) : K[X] :=
  f /ₘ (X ^ k : K[X]) * s + f %ₘ (X ^ k : K[X])

/-- Defining equation for `substStep`. -/
theorem substStep_def (k : ℕ) (s f : K[X]) :
    substStep k s f = f /ₘ (X ^ k : K[X]) * s + f %ₘ (X ^ k : K[X]) := rfl

@[simp]
theorem substStep_zero (k : ℕ) (s : K[X]) : substStep k s 0 = 0 := by simp [substStep]

end CommRingStep

section FieldIter

variable {K : Type*} [Field K]

/-- Each substitution step strictly decreases the degree whenever `s.degree < k ≤ f.degree`. -/
theorem degree_substStep_lt {k : ℕ} {s f : K[X]}
    (hs : s.degree < (k : WithBot ℕ)) (hf : (k : WithBot ℕ) ≤ f.degree) :
    (substStep k s f).degree < f.degree := by
  have hdiv : f /ₘ (X ^ k : K[X]) * X ^ k + f %ₘ (X ^ k : K[X]) = f := by
    rw [mul_comm, add_comm, modByMonic_add_div f (X ^ k)]
  have hr_lt : (f %ₘ (X ^ k : K[X])).degree < (k : WithBot ℕ) := by
    simpa [degree_X_pow] using degree_modByMonic_lt f (monic_X_pow k)
  have hq0 : f /ₘ (X ^ k : K[X]) ≠ 0 := fun hq ↦
    not_lt_of_ge hf ((by simpa [hq] using hdiv : f %ₘ (X ^ k : K[X]) = f) ▸ hr_lt)
  have hqX : (f /ₘ (X ^ k : K[X]) * X ^ k).degree = (f /ₘ (X ^ k : K[X])).degree + k := by
    rw [degree_mul, degree_X_pow]
  have hf_deg : f.degree = (f /ₘ (X ^ k : K[X])).degree + k := by
    have hlt : (f %ₘ (X ^ k : K[X])).degree < (f /ₘ (X ^ k : K[X]) * X ^ k).degree :=
      hqX ▸ hr_lt.trans_le (le_add_of_nonneg_left (zero_le_degree_iff.mpr hq0))
    conv_lhs => rw [← hdiv]
    rw [degree_add_eq_left_of_degree_lt hlt, hqX]
  have hqs_lt : (f /ₘ (X ^ k : K[X]) * s).degree < f.degree :=
    (degree_mul_le _ _).trans_lt (hf_deg ▸ WithBot.add_lt_add_left (degree_ne_bot.mpr hq0) hs)
  rw [substStep_def]
  exact (degree_add_le _ _).trans_lt (max_lt hqs_lt (hr_lt.trans_le hf))

/-- Iterated substitution remainder: while `1 ≤ k`, `s.degree < k`, and `k ≤ f.degree`, apply
`substStep k s` recursively. -/
noncomputable def iterSubstRem (k : ℕ) (s f : K[X]) : K[X] :=
  if h : 1 ≤ k ∧ s.degree < (k : WithBot ℕ) ∧ (k : WithBot ℕ) ≤ f.degree then
    have _wf := degree_substStep_lt h.2.1 h.2.2
    iterSubstRem k s (substStep k s f)
  else f
termination_by f

@[simp]
theorem iterSubstRem_zero (k : ℕ) (s : K[X]) : iterSubstRem k s 0 = 0 := by
  unfold iterSubstRem; simp

private lemma substStep_mod_eq (k : ℕ) (s f : K[X]) :
    substStep k s f % (X ^ k - s) = f % (X ^ k - s) := by
  refine mod_eq_of_dvd_sub ⟨-(f /ₘ (X ^ k : K[X])), ?_⟩
  have hdiv : f %ₘ (X ^ k : K[X]) + X ^ k * (f /ₘ (X ^ k : K[X])) = f :=
    modByMonic_add_div f (X ^ k)
  calc substStep k s f - f
      = f /ₘ (X ^ k : K[X]) * s + f %ₘ (X ^ k : K[X]) -
          (f %ₘ (X ^ k : K[X]) + X ^ k * (f /ₘ (X ^ k : K[X]))) := by rw [substStep_def, hdiv]
    _ = (X ^ k - s) * -(f /ₘ (X ^ k : K[X])) := by ring

/-- **Generalized Remainder Theorem**: for `1 ≤ k` and `s.degree < k`, iterating `substStep k s`
computes the remainder `f % (X ^ k - s)`. -/
theorem iterSubstRem_eq_mod {k : ℕ} (hk : 1 ≤ k) {s : K[X]}
    (hs : s.degree < (k : WithBot ℕ)) (f : K[X]) :
    iterSubstRem k s f = f % (X ^ k - s) := by
  by_cases hf : (k : WithBot ℕ) ≤ f.degree
  · have _wf := degree_substStep_lt hs hf
    have ih := iterSubstRem_eq_mod hk hs (substStep k s f)
    rw [iterSubstRem, dite_eq_left_of_eq_true (eq_true ⟨hk, hs, hf⟩), ih, substStep_mod_eq]
  · rw [iterSubstRem, dite_eq_right_of_eq_false (eq_false (fun h ↦ hf h.2.2))]
    have hdeg_mod : (X ^ k - s).degree = (k : WithBot ℕ) := by
      have hs_lt : s.degree < (X ^ k : K[X]).degree := by simpa [degree_X_pow] using hs
      rw [degree_sub_eq_left_of_degree_lt hs_lt, degree_X_pow]
    have hne : X ^ k - s ≠ 0 := fun h0 ↦ by
      rw [h0, degree_zero] at hdeg_mod; exact absurd hdeg_mod.symm (WithBot.natCast_ne_bot k)
    exact ((mod_eq_self_iff hne).mpr (hdeg_mod.symm ▸ lt_of_not_ge hf)).symm
termination_by f

/-- Worked remainder example over `ℚ[X]`: `(X ^ 101 + 5 * X ^ 31) % (X ^ 2 + X + 1) = 4 * X - 1`. -/
theorem rem_X_pow_101_add_five_X_pow_31_rat :
    (X ^ 101 + 5 * X ^ 31 : ℚ[X]) % (X ^ 2 + X + 1) = 4 * X - 1 := by
  have hdvd1 : (X ^ 2 + X + 1 : ℚ[X]) ∣ (X ^ 101 + 5 * X ^ 31) - (X ^ 2 + 5 * X) := by
    have h3 : (X ^ 2 + X + 1 : ℚ[X]) ∣ X ^ 3 - 1 := ⟨X - 1, by ring⟩
    have h99 : (X ^ 3 - 1 : ℚ[X]) ∣ X ^ 99 - 1 :=
      (by rw [← pow_mul, one_pow] : (X ^ 3) ^ 33 - 1 ^ 33 = (X ^ 99 - 1 : ℚ[X])) ▸
        sub_dvd_pow_sub_pow (X ^ 3 : ℚ[X]) 1 33
    have h30 : (X ^ 3 - 1 : ℚ[X]) ∣ X ^ 30 - 1 :=
      (by rw [← pow_mul, one_pow] : (X ^ 3) ^ 10 - 1 ^ 10 = (X ^ 30 - 1 : ℚ[X])) ▸
        sub_dvd_pow_sub_pow (X ^ 3 : ℚ[X]) 1 10
    rw [show (X ^ 101 + 5 * X ^ 31 : ℚ[X]) - (X ^ 2 + 5 * X) =
      X ^ 2 * (X ^ 99 - 1) + 5 * X * (X ^ 30 - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (h3.trans h99) _) (dvd_mul_of_dvd_right (h3.trans h30) _)
  have hs : (-X - 1 : ℚ[X]).degree < ((2 : ℕ) : WithBot ℕ) :=
    (by compute_degree! : (-X - 1 : ℚ[X]).degree ≤ 1).trans_lt (by norm_num)
  have heq : (X ^ 2 + X + 1 : ℚ[X]) = X ^ 2 - (-X - 1) := by ring
  have h2 : (X ^ 2 + X + 1 : ℚ[X]).degree = 2 := by compute_degree!
  have hdeg4 : (4 * X - 1 : ℚ[X]).degree < (X ^ 2 + X + 1 : ℚ[X]).degree :=
    (by compute_degree! : (4 * X - 1 : ℚ[X]).degree ≤ 1).trans_lt (h2 ▸ by norm_num)
  have hstep : (X ^ 2 + 5 * X : ℚ[X]) % (X ^ 2 - (-X - 1)) =
      iterSubstRem 2 (-X - 1) (X ^ 2 + 5 * X) := (iterSubstRem_eq_mod (by omega) hs _).symm
  rw [mod_eq_of_dvd_sub hdvd1, heq, hstep, iterSubstRem_eq_mod (by omega) hs, ← heq,
    mod_eq_of_dvd_sub (p₂ := 4 * X - 1) ⟨1, by ring⟩,
    (mod_eq_self_iff (fun h0 ↦ by simp [h0] at h2)).mpr hdeg4]

end FieldIter

end GeneralizedRemainder

section LocalizationIso

variable {K : Type*} [CommRing K]

/-- Ring isomorphism between the quotient of `S_a⁻¹ K[X]` by `(a)` and `K[X] ⧸ (a)`. -/
noncomputable def locQuotientEquiv (a : K[X]) :
    (Localization (coprimeSubmonoid a) ⧸
      Ideal.span {algebraMap K[X] (Localization (coprimeSubmonoid a)) a}) ≃+*
      (K[X] ⧸ Ideal.span {a}) :=
  let S := Localization (coprimeSubmonoid a)
  let J : Ideal S := Ideal.span {algebraMap K[X] S a}
  let I : Ideal K[X] := Ideal.span {a}
  let locHom : S →+* K[X] ⧸ I :=
    IsLocalization.lift (M := coprimeSubmonoid a) (g := Ideal.Quotient.mk I) fun s ↦ by
      obtain ⟨α, β, hbez⟩ := s.2
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I α, ?_⟩
      rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_span_singleton]
      exact ⟨-β, by rw [mul_comm s.1 α, ← hbez]; ring⟩
  let toFunHom : S ⧸ J →+* K[X] ⧸ I := Ideal.Quotient.lift J locHom fun z hz ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, show locHom (algebraMap K[X] S a) = Ideal.Quotient.mk I a from
      IsLocalization.lift_eq _ _, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      zero_mul]
  let invFunHom : K[X] ⧸ I →+* S ⧸ J :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap K[X] S)) fun x hx ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [RingHom.comp_apply, map_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]; exact zero_mul (_ : S ⧸ J)
  RingEquiv.ofRingHom toFunHom invFunHom
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
      change toFunHom (invFunHom (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk I x
      rw [Ideal.Quotient.lift_mk]; change toFunHom (Ideal.Quotient.mk J (algebraMap K[X] S x)) = _
      rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq]))
    (Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext (coprimeSubmonoid a)
      (RingHom.ext fun x ↦ by
        change invFunHom (toFunHom (Ideal.Quotient.mk J (algebraMap K[X] S x))) = _
        rw [Ideal.Quotient.lift_mk, show locHom (algebraMap K[X] S x) = Ideal.Quotient.mk I x from
          IsLocalization.lift_eq _ _, Ideal.Quotient.lift_mk]; rfl)))

@[simp]
theorem locQuotientEquiv_apply (a f : K[X]) :
    locQuotientEquiv a (@algebraMap K[X] _ _ (Ideal.Quotient.semiring _) _ f) =
      Ideal.Quotient.mk (Ideal.span {a}) f :=
  (locQuotientEquiv a).apply_symm_apply (Ideal.Quotient.mk (Ideal.span {a}) f)

@[simp]
theorem locQuotientEquiv_symm_apply (a f : K[X]) :
    (locQuotientEquiv a).symm (Ideal.Quotient.mk (Ideal.span {a}) f) =
      @algebraMap K[X] _ _ (Ideal.Quotient.semiring _) _ f := rfl

end LocalizationIso

section PolyEval

variable {K : Type*} [Field K]

/-- Symbolic evaluation `eval(r / s; a)` of `r / s` modulo `a`, using normalized Bézout
coefficients from the extended Euclidean algorithm. -/
noncomputable def polyEval (r s a : K[X]) : K[X] :=
  let := Classical.decEq K[X]
  (C (EuclideanDomain.gcd s a).leadingCoeff⁻¹ * EuclideanDomain.gcdA s a * r) % a

/-- Defining formula for `polyEval`. -/
theorem polyEval_def (r s a : K[X]) :
    polyEval r s a =
      let := Classical.decEq K[X]
      (C (EuclideanDomain.gcd s a).leadingCoeff⁻¹ * EuclideanDomain.gcdA s a * r) % a := rfl

/-- Characterization of `polyEval r s a` via any Bézout identity `α * s + β * a = 1`. -/
theorem polyEval_eq_of_isCoprime {r s a α β : K[X]} (h : α * s + β * a = 1) :
    polyEval r s a = (α * r) % a := by
  let := Classical.decEq K[X]
  let g := EuclideanDomain.gcd s a
  have hg_unit : IsUnit g := EuclideanDomain.gcd_isUnit_iff.mpr ⟨α, β, h⟩
  have hg_natDeg : g.natDegree = 0 :=
    natDegree_eq_zero_iff_degree_le_zero.mpr (isUnit_iff_degree_eq_zero.mp hg_unit).le
  have hg_eq : g = C g.leadingCoeff := by
    have hc := eq_C_of_natDegree_eq_zero hg_natDeg; nth_rw 2 [hc]; rw [leadingCoeff_C]; exact hc
  let α₀ : K[X] := C g.leadingCoeff⁻¹ * EuclideanDomain.gcdA s a
  let β₀ : K[X] := C g.leadingCoeff⁻¹ * EuclideanDomain.gcdB s a
  have hbez₀ : α₀ * s + β₀ * a = 1 := by
    have hmul := congrArg (C g.leadingCoeff⁻¹ * ·) (EuclideanDomain.gcd_eq_gcd_ab s a)
    have hleft : C g.leadingCoeff⁻¹ * g = 1 := by
      conv_lhs => rhs; rw [hg_eq]
      rw [← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg_unit.ne_zero), C_1]
    rw [hleft] at hmul; linear_combination -hmul
  have hdvd : a ∣ α₀ * r - α * r := ⟨(α₀ * β - α * β₀) * r, by
    calc α₀ * r - α * r = (α₀ * (α * s + β * a) - α * (α₀ * s + β₀ * a)) * r := by
          rw [h, hbez₀]; ring
      _ = a * ((α₀ * β - α * β₀) * r) := by ring⟩
  simpa [polyEval_def, α₀, g] using mod_eq_of_dvd_sub hdvd

/-- The localization evaluation additive homomorphism `η ∘ h ∘ π` from `S_a⁻¹ K[X]` to `K[X]`. -/
noncomputable def locEval {a : K[X]} (ha : a ≠ 0) : Localization (coprimeSubmonoid a) →+ K[X] :=
  (quotientRemHom ha).comp ((locQuotientEquiv a).toAddMonoidHom.comp (Ideal.Quotient.mk
    (Ideal.span {algebraMap K[X] (Localization (coprimeSubmonoid a)) a})).toAddMonoidHom)

/-- Defining composition for `locEval`. -/
theorem locEval_def {a : K[X]} (ha : a ≠ 0) (z : Localization (coprimeSubmonoid a)) :
    locEval ha z = quotientRemHom ha (locQuotientEquiv a (Ideal.Quotient.mk _ z)) := rfl

/-- `locEval` agrees with `polyEval` on fractions `r / s` with `IsCoprime s a`. -/
theorem locEval_mk_eq_polyEval {a : K[X]} (ha : a ≠ 0) (r : K[X]) {s : K[X]}
    (hs : IsCoprime s a) : locEval ha (Localization.mk r ⟨s, hs⟩) = polyEval r s a := by
  have ⟨α, β, hbez⟩ := hs
  let S := Localization (coprimeSubmonoid a)
  let J : Ideal S := Ideal.span {algebraMap K[X] S a}
  have hq : Ideal.Quotient.mk J (Localization.mk r ⟨s, hs⟩) =
      Ideal.Quotient.mk J (algebraMap K[X] S (α * r)) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨sinv, hsinv⟩ :=
      (IsLocalization.map_units S (⟨s, hs⟩ : coprimeSubmonoid a)).exists_right_inv
    refine ⟨Localization.mk (r * β) ⟨s, hs⟩, ?_⟩
    have hmk_s : Localization.mk r ⟨s, hs⟩ * algebraMap K[X] S s = algebraMap K[X] S r := by
      rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
    have hmk_b : Localization.mk (r * β) ⟨s, hs⟩ * algebraMap K[X] S s =
        algebraMap K[X] S (r * β) := by rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
    have hmul_eq : (Localization.mk r ⟨s, hs⟩ - algebraMap K[X] S (α * r)) *
        algebraMap K[X] S s = algebraMap K[X] S (r * β) * algebraMap K[X] S a := by
      rw [sub_mul, hmk_s, ← map_mul, ← map_mul, ← map_sub]
      exact congrArg (algebraMap K[X] S) (by linear_combination -r * hbez)
    calc Localization.mk r ⟨s, hs⟩ - algebraMap K[X] S (α * r)
        = ((Localization.mk r ⟨s, hs⟩ - algebraMap K[X] S (α * r)) *
            algebraMap K[X] S s) * sinv := by rw [mul_assoc, hsinv, mul_one]
      _ = algebraMap K[X] S a * (Localization.mk (r * β) ⟨s, hs⟩ *
            algebraMap K[X] S s * sinv) := by rw [hmul_eq, hmk_b]; ring
      _ = algebraMap K[X] S a * Localization.mk (r * β) ⟨s, hs⟩ := by rw [mul_assoc, hsinv, mul_one]
  rw [locEval_def, hq, Ideal.Quotient.mk_algebraMap, locQuotientEquiv_apply, quotientRemHom_mk,
    polyEval_eq_of_isCoprime hbez]

@[simp]
theorem polyEval_one_denom (r a : K[X]) : polyEval r 1 a = r % a := by
  simpa using polyEval_eq_of_isCoprime (by ring : (1 : K[X]) * 1 + 0 * a = 1)

/-- Additivity of `polyEval` in the numerator for a fixed denominator. -/
theorem polyEval_add (r₀ r₁ s a : K[X]) :
    polyEval (r₀ + r₁) s a = polyEval r₀ s a + polyEval r₁ s a := by
  rw [polyEval_def]; dsimp only; rw [mul_add, add_mod, ← polyEval_def, ← polyEval_def]

private lemma isCoprime_mul_bezout {s₀ s₁ a α₀ β₀ α₁ β₁ : K[X]}
    (h₀ : α₀ * s₀ + β₀ * a = 1) (h₁ : α₁ * s₁ + β₁ * a = 1) :
    (α₀ * α₁) * (s₀ * s₁) + (α₀ * s₀ * β₁ + β₀ * (α₁ * s₁ + β₁ * a)) * a = 1 := by
  linear_combination (α₁ * s₁ + β₁ * a) * h₀ + h₁

/-- Additivity of `polyEval` on fractions `r₀ / s₀ + r₁ / s₁` with denominators coprime to `a`. -/
theorem polyEval_frac_add {r₀ s₀ r₁ s₁ a : K[X]} (hs₀ : IsCoprime s₀ a) (hs₁ : IsCoprime s₁ a) :
    polyEval (r₀ * s₁ + r₁ * s₀) (s₀ * s₁) a = polyEval r₀ s₀ a + polyEval r₁ s₁ a := by
  obtain ⟨α₀, β₀, h₀⟩ := hs₀; obtain ⟨α₁, β₁, h₁⟩ := hs₁
  rw [polyEval_eq_of_isCoprime (isCoprime_mul_bezout h₀ h₁), polyEval_eq_of_isCoprime h₀,
    polyEval_eq_of_isCoprime h₁, mod_eq_of_dvd_sub (p₂ := α₀ * r₀ + α₁ * r₁)
      ⟨-(α₀ * r₀ * β₁ + α₁ * r₁ * β₀), by linear_combination α₀ * r₀ * h₁ + α₁ * r₁ * h₀⟩, add_mod]

/-- Multiplicativity of `polyEval` modulo `a`. -/
theorem polyEval_mul {r₀ s₀ r₁ s₁ a : K[X]} (hs₀ : IsCoprime s₀ a) (hs₁ : IsCoprime s₁ a) :
    polyEval (r₀ * r₁) (s₀ * s₁) a = (polyEval r₀ s₀ a * polyEval r₁ s₁ a) % a := by
  obtain ⟨α₀, β₀, h₀⟩ := hs₀; obtain ⟨α₁, β₁, h₁⟩ := hs₁
  rw [polyEval_eq_of_isCoprime (isCoprime_mul_bezout h₀ h₁), polyEval_eq_of_isCoprime h₀,
    polyEval_eq_of_isCoprime h₁, ← mul_mod]; congr 1; ring

/-- Substitution rule for `polyEval`: replacing numerator and denominator modulo `a` preserves
`polyEval`. -/
theorem polyEval_subst (r₀ p₀ q₀ : K[X]) {s₀ a : K[X]} (hs₀ : IsCoprime s₀ a) :
    polyEval (r₀ - p₀ * a) (s₀ - q₀ * a) a = polyEval r₀ s₀ a := by
  obtain ⟨α, β, hbez⟩ := hs₀
  have hbez' : α * (s₀ - q₀ * a) + (β + α * q₀) * a = 1 := by linear_combination hbez
  rw [polyEval_eq_of_isCoprime hbez', polyEval_eq_of_isCoprime hbez]
  exact mod_eq_of_dvd_sub ⟨-(α * p₀), by ring⟩

/-- Strict degree bound for `polyEval` when `0 < a.degree`. -/
theorem degree_polyEval_lt (r s : K[X]) {a : K[X]} (ha : 0 < a.degree) :
    (polyEval r s a).degree < a.degree := by
  rw [polyEval_def]; exact degree_mod_lt _ (fun h ↦ by simp [h] at ha)

/-- Clearing the denominator modulo `a`: `(polyEval r s a * s) % a = r % a`. -/
theorem polyEval_mul_mod_eq (r : K[X]) {s a : K[X]} (hs : IsCoprime s a) :
    (polyEval r s a * s) % a = r % a := by
  obtain ⟨α, β, hbez⟩ := hs; rw [polyEval_eq_of_isCoprime hbez]
  have hdiv : a * (α * r / a) + (α * r) % a = α * r := EuclideanDomain.div_add_mod (α * r) a
  exact mod_eq_of_dvd_sub ⟨-(β * r + (α * r) / a * s), by linear_combination r * hbez + s * hdiv⟩

end PolyEval

section ExtendedCoverUp

variable {K : Type*} [Field K]

/-- Remainder reduction lemma for partial fractions: if `∑ j ∈ s, b j * ∏ i ∈ s.erase j, p i = f`
with `deg f < deg (∏ j ∈ s, p j)`, then each `b j` may be replaced by `b j % p j`. -/
theorem sum_mod_mul_eraseProd_eq {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p b : ι → K[X]} (hp : ∀ i ∈ s, p i ≠ 0) {f : K[X]}
    (hb : ∑ j ∈ s, b j * ∏ i ∈ s.erase j, p i = f)
    (hf : f.degree < (∏ j ∈ s, p j).degree) :
    ∑ j ∈ s, (b j % p j) * ∏ i ∈ s.erase j, p i = f := by
  let P : K[X] := ∏ j ∈ s, p j
  let q : ι → K[X] := fun j ↦ b j / p j
  have hdecomp : ∑ j ∈ s, b j * ∏ i ∈ s.erase j, p i =
      (∑ j ∈ s, q j) * P + ∑ j ∈ s, (b j % p j) * ∏ i ∈ s.erase j, p i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    calc b j * ∏ i ∈ s.erase j, p i
        = (p j * q j + b j % p j) * ∏ i ∈ s.erase j, p i := by rw [EuclideanDomain.div_add_mod]
      _ = q j * P + (b j % p j) * ∏ i ∈ s.erase j, p i := by
          dsimp [P]; rw [← Finset.mul_prod_erase s p hj]; ring
  have hrem_deg : (∑ j ∈ s, (b j % p j) * ∏ i ∈ s.erase j, p i).degree < P.degree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr
      (degree_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr hp)))).mpr fun j hj ↦ ?_)
    have her_ne : ∏ i ∈ s.erase j, p i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hp i (Finset.mem_of_mem_erase hi)
    rw [degree_mul, ← Finset.mul_prod_erase s p hj, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr her_ne) (degree_mod_lt (b j) (hp j hj))
  have hqsum : ∑ j ∈ s, q j = 0 := by
    by_contra hq0
    have hge : P.degree ≤ ((∑ j ∈ s, q j) * P).degree := by
      rw [degree_mul]; exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hq0)
    have hmul : (∑ j ∈ s, q j) * P = f - ∑ j ∈ s, (b j % p j) * ∏ i ∈ s.erase j, p i := by
      rw [← hb, hdecomp]; ring
    exact not_lt_of_ge hge (hmul ▸ (degree_sub_le _ _).trans_lt (max_lt hf hrem_deg))
  rw [hqsum, zero_mul, zero_add] at hdecomp; exact hdecomp.symm.trans hb

/-- **Fundamental Lemma**: if `∑ j ∈ s, a j * ∏ i ∈ s.erase j, p i = f` and `f` is coprime to
each `p j`, then replacing `a j` by `polyEval (a j) f (p j)` yields `1`. -/
theorem sum_polyEval_mul_eraseProd_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p a : ι → K[X]} (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i) (p j))
    (hp_deg : ∀ i ∈ s, 0 < (p i).degree) (hs_ne : s.Nonempty) {f : K[X]}
    (ha : ∑ j ∈ s, a j * ∏ i ∈ s.erase j, p i = f) (hf : ∀ j ∈ s, IsCoprime f (p j)) :
    ∑ j ∈ s, polyEval (a j) f (p j) * ∏ i ∈ s.erase j, p i = 1 := by
  let Z : K[X] := ∑ k ∈ s, polyEval (a k) f (p k) * ∏ i ∈ s.erase k, p i
  let P : K[X] := ∏ i ∈ s, p i
  have hp_ne : ∀ i ∈ s, p i ≠ 0 := fun i hi h0 ↦ by have := hp_deg i hi; simp [h0] at this
  have hdvd_all : ∀ j ∈ s, p j ∣ Z - 1 := fun j hj ↦ by
    have hdvd_er : ∀ w : ι → K[X], p j ∣ ∑ k ∈ s.erase j, w k * ∏ i ∈ s.erase k, p i := fun w ↦
      Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, hj⟩)) _
    have hZ_mod : p j ∣ Z - polyEval (a j) f (p j) * ∏ i ∈ s.erase j, p i := by
      have hsp := Finset.add_sum_erase s (fun k ↦ polyEval (a k) f (p k) * ∏ i ∈ s.erase k, p i) hj
      rw [show Z - polyEval (a j) f (p j) * ∏ i ∈ s.erase j, p i =
        ∑ k ∈ s.erase j, polyEval (a k) f (p k) * ∏ i ∈ s.erase k, p i from by
          dsimp [Z]; rw [← hsp]; ring]; exact hdvd_er _
    have hf_mod : p j ∣ f - a j * ∏ i ∈ s.erase j, p i := by
      have hsp := Finset.add_sum_erase s (fun k ↦ a k * ∏ i ∈ s.erase k, p i) hj
      rw [show f - a j * ∏ i ∈ s.erase j, p i =
        ∑ k ∈ s.erase j, a k * ∏ i ∈ s.erase k, p i from by rw [← ha, ← hsp]; ring]; exact hdvd_er _
    have hev_mod : p j ∣ polyEval (a j) f (p j) * f - a j := by
      rw [← EuclideanDomain.mod_eq_zero, sub_mod, polyEval_mul_mod_eq (a j) (hf j hj), sub_self]
    have hmul_dvd : p j ∣ f * (Z - 1) := by
      rw [show f * (Z - 1) = f * (Z - polyEval (a j) f (p j) * ∏ i ∈ s.erase j, p i) +
        (polyEval (a j) f (p j) * f - a j) * (∏ i ∈ s.erase j, p i) -
        (f - a j * ∏ i ∈ s.erase j, p i) by ring]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hZ_mod _) (dvd_mul_of_dvd_left hev_mod _)) hf_mod
    exact (hf j hj).symm.dvd_of_dvd_mul_left hmul_dvd
  have hP_deg_pos : 0 < P.degree := by
    obtain ⟨j₀, hj₀⟩ := hs_ne
    have her_ne : ∏ i ∈ s.erase j₀, p i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hp_ne i (Finset.mem_of_mem_erase hi)
    dsimp [P]; rw [← Finset.mul_prod_erase s p hj₀, degree_mul]
    exact lt_of_lt_of_le (hp_deg j₀ hj₀) (le_add_of_nonneg_right (zero_le_degree_iff.mpr her_ne))
  have hZ_deg : Z.degree < P.degree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr
      (degree_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr hp_ne)))).mpr fun j hj ↦ ?_)
    have her_ne : ∏ i ∈ s.erase j, p i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hp_ne i (Finset.mem_of_mem_erase hi)
    rw [degree_mul, ← Finset.mul_prod_erase s p hj, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr her_ne)
      (degree_polyEval_lt _ _ (hp_deg j hj))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (Finset.prod_dvd_of_coprime hcop hdvd_all)
    ((degree_sub_le _ _).trans_lt (max_lt hZ_deg (by simpa using hP_deg_pos))))

/-- **Extended Cover-Up Theorem (polynomial form)**: for pairwise coprime polynomials `p i` on
`s` of positive degree and `f` with `f.degree < (∏ j ∈ s, p j).degree`, `f` decomposes as
`∑ j ∈ s, polyEval f (∏ i ∈ s.erase j, p i) (p j) * ∏ i ∈ s.erase j, p i`. -/
theorem coverUp_mul_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → K[X]}
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i) (p j))
    (hp_deg : ∀ i ∈ s, 0 < (p i).degree) {f : K[X]}
    (hf : f.degree < (∏ j ∈ s, p j).degree) :
    f = ∑ j ∈ s, polyEval f (∏ i ∈ s.erase j, p i) (p j) * ∏ i ∈ s.erase j, p i := by
  by_cases hs_ne : s.Nonempty
  · have hp_ne : ∀ i ∈ s, p i ≠ 0 := fun i hi h0 ↦ by have := hp_deg i hi; simp [h0] at this
    obtain ⟨a, ha⟩ := (exists_sum_eq_one_iff_pairwise_coprime hs_ne).mpr
      (fun ⟨_, hi⟩ ⟨_, hj⟩ hij ↦ hcop hi hj (fun h ↦ hij (Subtype.ext h)))
    have ha' : ∑ j ∈ s, a j * ∏ i ∈ s.erase j, p i = 1 := by
      simpa only [Finset.sdiff_singleton_eq_erase] using ha
    have hmul : ∑ j ∈ s, (f * a j) * ∏ i ∈ s.erase j, p i = f := by
      conv_rhs => rw [← mul_one f, ← ha']
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    conv_lhs => rw [← sum_mod_mul_eraseProd_eq hp_ne hmul hf]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; congr 1
    have hsplit := Finset.add_sum_erase s (fun k ↦ a k * ∏ i ∈ s.erase k, p i) hj
    obtain ⟨β, hβ⟩ : p j ∣ ∑ k ∈ s.erase j, a k * ∏ i ∈ s.erase k, p i :=
      Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, hj⟩)) _
    have hbez : a j * (∏ i ∈ s.erase j, p i) + β * p j = 1 := by
      rw [mul_comm β (p j), ← hβ, hsplit, ha']
    rw [polyEval_eq_of_isCoprime hbez, mul_comm (a j) f]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs_ne] at hf ⊢
    simp only [Finset.prod_empty, degree_one, Finset.sum_empty] at hf ⊢
    by_contra hf0; exact not_le_of_gt hf (zero_le_degree_iff.mpr hf0)

private lemma pow_k_eval_bezout {a₁ a₂ p₁ p₂ : K[X]} (hbez : a₁ * p₁ + a₂ * p₂ = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let q : K[X] := ∑ k ∈ Finset.Ico 1 n,
      (n.choose k : K[X]) * a₁ ^ k * a₂ ^ (n - k) * p₂ ^ (n - k) * p₁ ^ (k - 1)
    (a₂ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k) * p₂ ^ n +
      (a₁ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k + q ^ n) * p₁ ^ n = 1 := by
  intro q
  have hbin : (a₁ * p₁ + a₂ * p₂) ^ n = 1 := by rw [hbez, one_pow]
  rw [add_pow] at hbin
  have hrange : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
    Finset.sum_insert (by simp)] at hbin
  have hmid : ∑ k ∈ Finset.Ico 1 n, (a₁ * p₁) ^ k * (a₂ * p₂) ^ (n - k) * ↑(n.choose k) =
      p₁ * q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : p₁ ^ k = p₁ * p₁ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1, pow_succ']
    rw [mul_pow, mul_pow, hpow]; ring
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self] at hbin
  rw [hmid, mul_pow, mul_pow] at hbin
  have h1pq : a₁ ^ n * p₁ ^ n + a₂ ^ n * p₂ ^ n = 1 - p₁ * q := by linear_combination hbin
  let S : K[X] := ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k
  have hgeom : (1 - p₁ * q) * S = 1 - (p₁ * q) ^ n := by
    rw [show S = ∑ k ∈ Finset.range n, (p₁ * q) ^ k from
      Finset.sum_congr rfl fun k _ ↦ (mul_pow p₁ q k).symm, mul_comm, geom_sum_mul_neg]
  calc (a₂ ^ n * S) * p₂ ^ n + (a₁ ^ n * S + q ^ n) * p₁ ^ n
      = (a₁ ^ n * p₁ ^ n + a₂ ^ n * p₂ ^ n) * S + q ^ n * p₁ ^ n := by ring
    _ = (1 - p₁ * q) * S + (p₁ * q) ^ n := by rw [h1pq, mul_pow]; ring
    _ = 1 := by rw [hgeom, sub_add_cancel]

/-- Higher-power evaluation formula for `1 / p₂ ^ n` modulo `p₁ ^ n` from `a₁ * p₁ + a₂ * p₂ = 1`
and `1 ≤ n`. -/
theorem polyEval_inv_pow_pow {a₁ a₂ p₁ p₂ : K[X]} (hbez : a₁ * p₁ + a₂ * p₂ = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let q : K[X] := ∑ k ∈ Finset.Ico 1 n,
      (n.choose k : K[X]) * a₁ ^ k * a₂ ^ (n - k) * p₂ ^ (n - k) * p₁ ^ (k - 1)
    polyEval 1 (p₂ ^ n) (p₁ ^ n) =
      (a₂ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k) % p₁ ^ n := by
  intro q; rw [polyEval_eq_of_isCoprime (pow_k_eval_bezout hbez hn), mul_one]

/-- Higher-power evaluation formula for `1 / p₂` modulo `p₁ ^ n` from `a₁ * p₁ + a₂ * p₂ = 1`
and `1 ≤ n`. -/
theorem polyEval_inv_pow {a₁ a₂ p₁ p₂ : K[X]} (hbez : a₁ * p₁ + a₂ * p₂ = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let q : K[X] := ∑ k ∈ Finset.Ico 1 n,
      (n.choose k : K[X]) * a₁ ^ k * a₂ ^ (n - k) * p₂ ^ (n - k) * p₁ ^ (k - 1)
    polyEval 1 p₂ (p₁ ^ n) =
      (p₂ ^ (n - 1) * a₂ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k) % p₁ ^ n := by
  intro q
  have hp2 : p₂ ^ n = p₂ ^ (n - 1) * p₂ := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hbez' : (p₂ ^ (n - 1) * a₂ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k) * p₂ +
      (a₁ ^ n * ∑ k ∈ Finset.range n, p₁ ^ k * q ^ k + q ^ n) * p₁ ^ n = 1 := by
    have h0 := pow_k_eval_bezout hbez hn; dsimp only at h0; rw [hp2] at h0; linear_combination h0
  rw [polyEval_eq_of_isCoprime hbez', mul_one]

end ExtendedCoverUp

end PolynomialPart

section RatFuncPart

open RatFunc
open scoped Polynomial

section CoverUp

variable {K : Type*} [Field K]

/-- **Extended Cover-Up Theorem (`RatFunc K` form)**: for pairwise coprime polynomials `p i` on
`s` of positive degree and `f` with `f.degree < (∏ j ∈ s, p j).degree`, `f / ∏ j ∈ s, p j` equals
`∑ j ∈ s, polyEval f (∏ i ∈ s.erase j, p i) (p j) / p j` in `RatFunc K`. -/
theorem div_prod_eq_sum_polyEval {ι : Type*} [DecidableEq ι] {s : Finset ι} {p : ι → K[X]}
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i) (p j))
    (hp_deg : ∀ i ∈ s, 0 < (p i).degree) {f : K[X]}
    (hf : f.degree < (∏ j ∈ s, p j).degree) :
    algebraMap K[X] (RatFunc K) f / ∏ j ∈ s, algebraMap K[X] (RatFunc K) (p j) =
      ∑ j ∈ s, algebraMap K[X] (RatFunc K) (polyEval f (∏ i ∈ s.erase j, p i) (p j)) /
        algebraMap K[X] (RatFunc K) (p j) := by
  have hp_ne : ∀ i ∈ s, p i ≠ 0 := fun i hi h0 ↦ by have := hp_deg i hi; simp [h0] at this
  conv_lhs => rw [coverUp_mul_eq hcop hp_deg hf, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsplit : algebraMap K[X] (RatFunc K) (p j) *
      ∏ i ∈ s.erase j, algebraMap K[X] (RatFunc K) (p i) =
      ∏ i ∈ s, algebraMap K[X] (RatFunc K) (p i) :=
    Finset.mul_prod_erase s (fun i ↦ algebraMap K[X] (RatFunc K) (p i)) hj
  have her_ne : ∏ i ∈ s.erase j, algebraMap K[X] (RatFunc K) (p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      RatFunc.algebraMap_ne_zero (hp_ne i (Finset.mem_of_mem_erase hi))
  rw [map_mul, map_prod, ← hsplit, mul_div_mul_right _ _ her_ne]

/-- Repaired partial-fraction decomposition over `RatFunc ℚ` for
`1 / ((X^2 + a^2)(X^3 + b^3))` with `0 < a` and `0 < b` (correcting the sign on `+ C (a ^ 4)`
in the second numerator relative to the source preprint). -/
theorem partialFraction_sq_add_cube_add_rat {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (1 / ((X ^ 2 + C (a ^ 2)) * (X ^ 3 + C (b ^ 3))) : RatFunc ℚ) =
      C ((a ^ 6 + b ^ 6)⁻¹) *
        ((C (a ^ 2) * X + C (b ^ 3)) / (X ^ 2 + C (a ^ 2)) +
          (-C (a ^ 2) * X ^ 2 - C (b ^ 3) * X + C (a ^ 4)) / (X ^ 3 + C (b ^ 3))) := by
  have hne : a ^ 6 + b ^ 6 ≠ 0 := ne_of_gt (add_pos (pow_pos ha 6) (pow_pos hb 6))
  let p₀ : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (a ^ 2)
  let p₁ : ℚ[X] := Polynomial.X ^ 3 + Polynomial.C (b ^ 3)
  let c : ℚ[X] := Polynomial.C ((a ^ 6 + b ^ 6)⁻¹)
  let u : ℚ[X] := Polynomial.X ^ 4 - Polynomial.C (a ^ 2) * Polynomial.X ^ 2 + Polynomial.C (a ^ 4)
  let v : ℚ[X] := -(Polynomial.X ^ 3 - Polynomial.C (b ^ 3))
  have hp₀_deg : p₀.degree = 2 := by dsimp [p₀]; compute_degree!
  have hp₁_deg : p₁.degree = 3 := by dsimp [p₁]; compute_degree!
  have hbez : (c * u) * p₀ + (c * v) * p₁ = 1 := by
    have hpoly : u * p₀ + v * p₁ = Polynomial.C (a ^ 6 + b ^ 6) := by
      dsimp [p₀, p₁, u, v]; simp only [map_add, map_pow]; ring
    rw [show (c * u) * p₀ + (c * v) * p₁ = c * (u * p₀ + v * p₁) by ring, hpoly,
      ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]
  let p : Bool → ℚ[X] := Bool.rec p₁ p₀
  have hcop : ((Finset.univ : Finset Bool) : Set Bool).Pairwise
      fun i j ↦ IsCoprime (p i) (p j) := by
    simp [p, Set.pairwise_insert, show IsCoprime p₀ p₁ from ⟨c * u, c * v, hbez⟩,
      (show IsCoprime p₀ p₁ from ⟨c * u, c * v, hbez⟩).symm]
  have hp_deg : ∀ i ∈ (Finset.univ : Finset Bool), 0 < (p i).degree := fun i _ ↦ by
    cases i <;> simp [p, hp₀_deg, hp₁_deg]
  have hprod_deg : (∏ j ∈ (Finset.univ : Finset Bool), p j).degree = 5 := by
    rw [Fintype.prod_bool]; dsimp [p]; rw [Polynomial.degree_mul, hp₀_deg, hp₁_deg]; norm_num
  have hcov := div_prod_eq_sum_polyEval (K := ℚ) (f := 1) hcop hp_deg
    (by rw [hprod_deg, Polynomial.degree_one]; norm_num)
  have hlt_deg0 : (c * (Polynomial.C (a ^ 2) * Polynomial.X + Polynomial.C (b ^ 3))).degree <
      p₀.degree := by
    dsimp [c]; rw [Polynomial.degree_C_mul (inv_ne_zero hne), hp₀_deg]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)).trans_lt (by norm_num))
      (Polynomial.degree_C_le.trans_lt (by norm_num)))
  have hlt_deg1 : (c * (-Polynomial.C (a ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (b ^ 3) * Polynomial.X + Polynomial.C (a ^ 4))).degree < p₁.degree := by
    dsimp [c]; rw [Polynomial.degree_C_mul (inv_ne_zero hne), hp₁_deg]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ((Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (((Polynomial.degree_mul_le _ _).trans (add_le_add
        (Polynomial.degree_neg (Polynomial.C (a ^ 2)) ▸ Polynomial.degree_C_le)
        (Polynomial.degree_X_pow_le 2))).trans_lt (by norm_num))
      (((Polynomial.degree_mul_le _ _).trans
        (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)).trans_lt (by norm_num))))
      (Polynomial.degree_C_le.trans_lt (by norm_num)))
  have hev0 : polyEval 1 p₁ p₀ =
      c * (Polynomial.C (a ^ 2) * Polynomial.X + Polynomial.C (b ^ 3)) := by
    have hbez0 : (c * v) * p₁ + (c * u) * p₀ = 1 := by rw [add_comm]; exact hbez
    rw [polyEval_eq_of_isCoprime hbez0, mul_one, Polynomial.mod_eq_of_dvd_sub
      (p₂ := c * (Polynomial.C (a ^ 2) * Polynomial.X + Polynomial.C (b ^ 3)))
      ⟨-(c * Polynomial.X), by dsimp [p₀, v]; ring⟩,
      (Polynomial.mod_eq_self_iff (fun h ↦ by simp [h] at hp₀_deg)).mpr hlt_deg0]
  have hev1 : polyEval 1 p₀ p₁ = c * (-Polynomial.C (a ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (b ^ 3) * Polynomial.X + Polynomial.C (a ^ 4)) := by
    rw [polyEval_eq_of_isCoprime hbez, mul_one, Polynomial.mod_eq_of_dvd_sub
      (p₂ := c * (-Polynomial.C (a ^ 2) * Polynomial.X ^ 2 - Polynomial.C (b ^ 3) * Polynomial.X +
        Polynomial.C (a ^ 4))) ⟨c * Polynomial.X, by dsimp [p₁, u]; ring⟩,
      (Polynomial.mod_eq_self_iff (fun h ↦ by simp [h] at hp₁_deg)).mpr hlt_deg1]
  have heT : (Finset.univ : Finset Bool).erase true = {false} := by decide
  have heF : (Finset.univ : Finset Bool).erase false = {true} := by decide
  rw [Fintype.prod_bool, Fintype.sum_bool, heT, heF] at hcov
  have hcov' : (1 / ((X ^ 2 + C (a ^ 2)) * (X ^ 3 + C (b ^ 3))) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) (polyEval 1 p₁ p₀) / (X ^ 2 + C (a ^ 2)) +
      algebraMap ℚ[X] (RatFunc ℚ) (polyEval 1 p₀ p₁) / (X ^ 3 + C (b ^ 3)) := by
    dsimp [p] at hcov; simpa [p₀, p₁, Finset.prod_singleton, algebraMap_C, algebraMap_X] using hcov
  rw [hcov', hev0, hev1]
  simp only [c, map_mul, map_add, map_sub, map_neg, map_pow, algebraMap_C, algebraMap_X]; ring

/-- Counterexample refuting the literal `- C (a ^ 4)` sign printed in `main.tex` lines 648 and 652
at `a = 1`, `b = 1` over `RatFunc ℚ`. -/
theorem partialFraction_sq_add_cube_add_rat_source_counterexample :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧
      (1 / ((X ^ 2 + C (a ^ 2)) * (X ^ 3 + C (b ^ 3))) : RatFunc ℚ) ≠
        C ((a ^ 6 + b ^ 6)⁻¹) *
          ((C (a ^ 2) * X + C (b ^ 3)) / (X ^ 2 + C (a ^ 2)) +
            (-C (a ^ 2) * X ^ 2 - C (b ^ 3) * X - C (a ^ 4)) / (X ^ 3 + C (b ^ 3))) := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun h ↦ ?_⟩
  have hdiff := congrArg (· - C ((1 ^ 6 + 1 ^ 6 : ℚ)⁻¹) *
      ((C (1 ^ 2) * X + C (1 ^ 3)) / (X ^ 2 + C (1 ^ 2)) +
        (-C (1 ^ 2) * X ^ 2 - C (1 ^ 3) * X + C (1 ^ 4)) / (X ^ 3 + C (1 ^ 3)))) h
  rw [partialFraction_sq_add_cube_add_rat zero_lt_one zero_lt_one, sub_self] at hdiff
  have hsub : C ((1 ^ 6 + 1 ^ 6 : ℚ)⁻¹) * ((C (1 ^ 2) * X + C (1 ^ 3)) / (X ^ 2 + C (1 ^ 2)) +
        (-C (1 ^ 2) * X ^ 2 - C (1 ^ 3) * X - C (1 ^ 4)) / (X ^ 3 + C (1 ^ 3))) -
      C ((1 ^ 6 + 1 ^ 6 : ℚ)⁻¹) * ((C (1 ^ 2) * X + C (1 ^ 3)) / (X ^ 2 + C (1 ^ 2)) +
        (-C (1 ^ 2) * X ^ 2 - C (1 ^ 3) * X + C (1 ^ 4)) / (X ^ 3 + C (1 ^ 3))) =
      -(C ((1 ^ 6 + 1 ^ 6 : ℚ)⁻¹) * 2 / (X ^ 3 + 1)) := by
    simp only [one_pow, map_one, ← mul_sub, add_sub_add_left_eq_sub, ← sub_div]; ring
  have hzero : C ((1 ^ 6 + 1 ^ 6 : ℚ)⁻¹) * 2 / (X ^ 3 + 1) = 0 := by
    rw [hsub] at hdiff; exact neg_eq_zero.mp hdiff.symm
  rw [div_eq_zero_iff, mul_eq_zero] at hzero
  rcases hzero with (hc | htwo) | hden
  · exact absurd (C_injective (hc.trans (map_zero C).symm)) (by norm_num)
  · have h2 : (C (2 : ℚ) : RatFunc ℚ) = 0 := by rwa [map_ofNat]
    exact absurd (C_injective (h2.trans (map_zero C).symm)) (by norm_num)
  · have hpoly : (Polynomial.X ^ 3 + 1 : ℚ[X]) = 0 := RatFunc.algebraMap_injective ℚ
      (by simpa [map_add, map_pow, map_one, algebraMap_X] using hden)
    exact absurd (congrArg (Polynomial.eval 0) hpoly) (by simp)

end CoverUp

end RatFuncPart

end Papers.arxiv_2104_10989
