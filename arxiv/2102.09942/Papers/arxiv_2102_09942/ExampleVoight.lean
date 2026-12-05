module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2102_09942.ElementaryEstimates
public import Papers.arxiv_2102_09942.ImaginaryQuadratic

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Example 5.1: Degree-9 Inequality over $\mathbb{Q}(\sqrt{2})$

This module formalizes Section 5.1 of István Gaál, *Calculating "small" solutions of inhomogeneous
relative Thue inequalities* (`arXiv:2102.09942v1`), under standard Lean axioms, together with
shared degree-coprimality irreducibility and real-root localization helpers.

Section 5.1 studies a degree-$9$ inhomogeneous relative Thue inequality over the real quadratic
field $M = \mathbb{Q}(\sqrt{2})$ built from Voight's totally real degree-$9$ polynomial, computes
the conjugate basis constants $c_6 = 1 + \sqrt{2}$ and $c_7 = 1$ for $\mathbb{Z}[\sqrt{2}]$,
deduces the initial coordinate bound $A \le 10^{100}$ from $\max(\overline{|X|}, \overline{|Y|})
\le 10^{100}$, and exhibits the fundamental unit witness $(X, Y) = (99 - 70\sqrt{2}, 0)$ showing
why the relative Thue inequality over $\mathbb{Q}(\sqrt{2})$ requires controlling the
house-realizing embedding rather than a single fixed real embedding.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_09942`:

- `irreducible_map_of_monic_of_coprime_finrank`: monic rational polynomials remain irreducible over
  any finite extension $M / \mathbb{Q}$ of coprime degree.
- `voightPoly`, `voightPoly_monic`, `voightPoly_natDegree`, `voightPoly_irreducible_int`,
  `voightPoly_irreducible_rat`, `voightPoly_irreducible_realQuad`, `voightPoly_has_nine_real_roots`:
  Voight's degree-$9$ polynomial, irreducibility over $\mathbb{Z}$, $\mathbb{Q}$, and
  $\mathbb{Q}(\sqrt{2})$, and localization of its nine distinct nonzero real roots.
- `realQuadTwoBasis`, `realQuadTwoEmbedEquiv`, `constC6_realQuadTwo`, `constC7_realQuadTwo`,
  `realQuadTwo_coordBound_le_of_houseMax_le`, `voightExample_constC8_gt_56`,
  `voightExample_single_embedding_large_solution`,
  `voightExample_single_embedding_box61_solution`:
  integral basis $\{1, \sqrt{2}\}$ of $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$, basis constants
  $c_6 = 1 + \sqrt{2}$ and $c_7 = 1$, coordinate bound $A \le 10^{100}$, lower bound
  $c_{8,0} > 56$ at $\varepsilon_0 = 1 / 2$, and the unit witnesses $(99 - 70\sqrt{2}, 0)$ ($A =
  99 > 61$) and $(17 - 12\sqrt{2}, 0)$ ($4 < A = 17 \le 61$) under $\sqrt{2} \mapsto \sqrt{2}$.

## Source correspondence

- Section 5.1 (lines 833–892): `voightPoly`, `voightPoly_irreducible_realQuad`,
  `voightPoly_has_nine_real_roots`, `realQuadTwoBasis`, `constC6_realQuadTwo`,
  `constC7_realQuadTwo`, `realQuadTwo_coordBound_le_of_houseMax_le`,
  `voightExample_constC8_gt_56`, `voightExample_single_embedding_large_solution`,
  `voightExample_single_embedding_box61_solution`.

## Formalization Notes

1. **All-embeddings (house-norm) vs. single-embedding formulation in Section 5.1 (lines 845, 849,
   889–891)**: over $M = \mathbb{Q}(\sqrt{2})$ with $\max(\overline{|X|}, \overline{|Y|}) \le
   10^{100}$, evaluating the product inequality at $\sigma_+ : \sqrt{2} \mapsto \sqrt{2}$ alone
   admits both $(99, -70, 0, 0)$ with $A = 99 > 61$
   (`voightExample_single_embedding_large_solution`) and $(17, -12, 0, 0)$ inside $[-61, 61]^4$
   with $4 < A = 17 \le 61$ (`voightExample_single_embedding_box61_solution`), whereas at the
   conjugate house-realizing embedding $\sigma_-$ the product exceeds $10$.
2. **Threshold constant $A \ge 56$ in Section 5.1 (lines 859–860)**: for $\varepsilon_i = 0.5$,
   $c_{8,0}^{\mathrm{corr}} = c_{8,0}^{\mathrm{paper}} = c_{4,0} > 56$
   (`voightExample_constC8_gt_56`) due to the root separation $|\alpha_1 - \alpha_0| < 3 / 20$.
-/

public section

open Matrix Module NumberField Polynomial
open scoped NumberField

namespace Papers.arxiv_2102_09942

/-! ### 1. Degree-Coprimality Irreducibility and Real-Root Localization Helpers -/

section GeneralHelpers

/-- A monic irreducible polynomial $f \in \mathbb{Q}[X]$ remains irreducible over any finite field
extension $M / \mathbb{Q}$ whose degree $[M : \mathbb{Q}]$ is coprime to $\deg f$. -/
theorem irreducible_map_of_monic_of_coprime_finrank {f : ℚ[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (M : Type*) [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    (hcop : Nat.Coprime f.natDegree (Module.finrank ℚ M)) :
    Irreducible (f.map (algebraMap ℚ M)) := by
  have hf_pos : 0 < f.natDegree := hf_irr.natDegree_pos
  set fM : M[X] := f.map (algebraMap ℚ M)
  have hfM_monic : fM.Monic := hf_monic.map (algebraMap ℚ M)
  have hfM_deg : fM.natDegree = f.natDegree := hf_monic.natDegree_map (algebraMap ℚ M)
  have hfM_not_unit : ¬ IsUnit fM := by
    intro hu
    have h0 : fM.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot_irr
  obtain ⟨p, hp_irr, hp_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hfM_not_unit hfM_monic.ne_zero
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
  obtain ⟨r, hfM_eq⟩ := hp_dvd
  have hr_ne : r ≠ 0 := fun hr0 ↦ hfM_monic.ne_zero (by simp [hfM_eq, hr0])
  have hdeg_sum : fM.natDegree = p.natDegree + r.natDegree := by
    rw [hfM_eq, Polynomial.natDegree_mul hp_ne hr_ne]
  have hp_lt : p.natDegree < f.natDegree := by
    by_cases hr0 : r.natDegree = 0
    · exfalso
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr0
      have hc : c ≠ 0 := fun hc0 ↦ hr_ne (by simp [hc0])
      have hu : IsUnit (C c : M[X]) := isUnit_C.mpr (IsUnit.mk0 c hc)
      exact hnot_irr ((Associated.irreducible ⟨hu.unit, hfM_eq.symm⟩ hp_irr))
    · omega
  let _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let α : AdjoinRoot p := AdjoinRoot.root p
  have haeval_M : Polynomial.aeval α fM = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact ⟨r, hfM_eq⟩
  have haeval_Q : Polynomial.aeval α f = 0 := by
    simpa [fM, Polynomial.aeval_map_algebraMap] using haeval_M
  have hmin : minpoly ℚ α = f := (minpoly.eq_of_irreducible_of_monic hf_irr haeval_Q hf_monic).symm
  have hfin_MK : Module.finrank M (AdjoinRoot p) = p.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hp_ne), AdjoinRoot.powerBasis_dim]
  have _ : FiniteDimensional M (AdjoinRoot p) := (AdjoinRoot.powerBasis hp_ne).finite
  have _ : FiniteDimensional ℚ (AdjoinRoot p) := Module.Finite.trans M (AdjoinRoot p)
  have hint_α : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have hfin_adj : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set (AdjoinRoot p))) =
      f.natDegree := by
    rw [IntermediateField.adjoin.finrank hint_α, hmin]
  have htower_α :
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set (AdjoinRoot p))) *
        Module.finrank (IntermediateField.adjoin ℚ ({α} : Set (AdjoinRoot p))) (AdjoinRoot p) =
      Module.finrank ℚ (AdjoinRoot p) :=
    Module.finrank_mul_finrank ℚ
      (IntermediateField.adjoin ℚ ({α} : Set (AdjoinRoot p))) (AdjoinRoot p)
  have htower_M : Module.finrank ℚ M * Module.finrank M (AdjoinRoot p) =
      Module.finrank ℚ (AdjoinRoot p) := Module.finrank_mul_finrank ℚ M (AdjoinRoot p)
  have hdvd_prod : f.natDegree ∣ Module.finrank ℚ M * p.natDegree :=
    ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set (AdjoinRoot p))) (AdjoinRoot p), by
      rw [← hfin_adj, ← hfin_MK, htower_α, ← htower_M]⟩
  have hdvd_p : f.natDegree ∣ p.natDegree := hcop.dvd_of_dvd_mul_left hdvd_prod
  exact absurd (Nat.le_of_dvd hp_pos hdvd_p) (by omega)

/-- Every rational quadratic algebra `QuadraticAlgebra ℚ a b` has $\mathbb{Q}$-dimension $2$. -/
theorem finrank_rat_quadraticAlgebra (a b : ℚ) :
    Module.finrank ℚ (QuadraticAlgebra ℚ a b) = 2 := by
  let e : (Fin 2 → ℚ) ≃ₗ[ℚ] QuadraticAlgebra ℚ a b :=
    { toFun := fun c ↦ ⟨c 0, c 1⟩
      invFun := fun z ↦ ![z.re, z.im]
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun c ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext <;> simp }
  rw [LinearEquiv.finrank_eq e.symm, Module.finrank_fin_fun]

/-- If $f = p q + r$ over a field with $r \ne 0$ and $\deg r < \deg p$, then $p \nmid f$. -/
theorem not_dvd_of_eq_mul_add {F : Type*} [Field F] {f p q r : F[X]}
    (heq : f = p * q + r) (hr0 : r ≠ 0) (hdeg : r.natDegree < p.natDegree) : ¬ p ∣ f := by
  rintro ⟨u, hu⟩
  have hdvd_r : p ∣ r := ⟨u - q, by rw [mul_sub, ← hu, heq]; ring⟩
  exact absurd (Polynomial.natDegree_le_of_dvd hdvd_r hr0) (by omega)

/-- Exhaustive case split on `ZMod 2`: every element is $0$ or $1$. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- Any reducible monic polynomial $f \in \mathbb{F}_2[X]$ of degree $\ge 2$ with $f(0) \ne 0$ and
$f(1) \ne 0$ admits a monic divisor $p \mid f$ of degree $1 \le \deg p \le \lfloor \deg f / 2
\rfloor$ satisfying $p(0) \ne 0$ and $p(1) \ne 0$. -/
theorem exists_monic_factor_zmod2 {f : (ZMod 2)[X]} (hf_monic : f.Monic)
    (hdeg : 2 ≤ f.natDegree) (hf0 : f.eval 0 ≠ 0) (hf1 : f.eval 1 ≠ 0)
    (hnot_irr : ¬ Irreducible f) :
    ∃ p : (ZMod 2)[X], p.Monic ∧ p ∣ f ∧ 1 ≤ p.natDegree ∧ p.natDegree ≤ f.natDegree / 2 ∧
      p.eval 0 ≠ 0 ∧ p.eval 1 ≠ 0 := by
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff, not_and_or] at hnot_irr
  rcases hnot_irr with hnu | hfac
  · exact absurd hf_not_unit hnu
  · push Not at hfac
    obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hfac
    have ha0 : a ≠ 0 := fun h ↦ hf_monic.ne_zero (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ hf_monic.ne_zero (by simp [hab, h])
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra hlt
      have hd0 : a.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
      have hc : c ≠ 0 := fun hc0 ↦ ha0 (by simp [hc0])
      exact ha_nu (isUnit_C.mpr (IsUnit.mk0 c hc))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra hlt
      have hd0 : b.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
      have hc : c ≠ 0 := fun hc0 ↦ hb0 (by simp [hc0])
      exact hb_nu (isUnit_C.mpr (IsUnit.mk0 c hc))
    have hsum : f.natDegree = a.natDegree + b.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    have hmonic_of_ne_zero : ∀ u : (ZMod 2)[X], u ≠ 0 → u.Monic := fun u hu ↦ by
      have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu
      rcases zmod2_eq_zero_or_one u.leadingCoeff with h0 | h1
      · exact absurd h0 hlc
      · exact h1
    rcases le_or_gt a.natDegree (f.natDegree / 2) with ha_le | ha_gt
    · refine ⟨a, hmonic_of_ne_zero a ha0, ⟨b, hab⟩, ha_pos, ha_le, ?_, ?_⟩
      · intro he0; apply hf0; rw [hab, eval_mul, he0, zero_mul]
      · intro he1; apply hf1; rw [hab, eval_mul, he1, zero_mul]
    · refine ⟨b, hmonic_of_ne_zero b hb0, ⟨a, by rw [hab, mul_comm]⟩, hb_pos, by omega, ?_, ?_⟩
      · intro he0; apply hf0; rw [hab, eval_mul, he0, mul_zero]
      · intro he1; apply hf1; rw [hab, eval_mul, he1, mul_zero]

/-- In characteristic $2$, the constant polynomial `2 : (ZMod 2)[X]` vanishes. -/
theorem zmod2_poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  ext n
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl, coeff_C]
  split_ifs
  · exact h2
  · rfl

/-- Intermediate-value root localization and linear factorization for a monic integer polynomial
$f \in \mathbb{Z}[X]$ of degree $n$ changing sign on $n$ pairwise separated nonzero intervals
$(a_i, b_i)$. -/
theorem exists_roots_strictMono_prod {n : ℕ} {f : ℤ[X]} (hf_monic : f.Monic)
    (hf_deg : f.natDegree = n) (a b : Fin n → ℝ)
    (hab : ∀ i, a i < b i)
    (hsep : ∀ i j : Fin n, i < j → b i ≤ a j)
    (hzero : ∀ i, b i < 0 ∨ 0 < a i)
    (hsign : ∀ i,
      (Polynomial.aeval (a i) f < 0 ∧ 0 < Polynomial.aeval (b i) f) ∨
        (0 < Polynomial.aeval (a i) f ∧ Polynomial.aeval (b i) f < 0)) :
    ∃ α : Fin n → ℝ,
      (∀ i, a i < α i ∧ α i < b i) ∧
      StrictMono α ∧
      (∀ i, α i ≠ 0) ∧
      (∀ i, Polynomial.aeval (α i) f = 0) ∧
      f.map (Int.castRingHom ℝ) = ∏ i : Fin n, (X - C (α i)) := by
  let fR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have haeval_eq : ∀ x : ℝ, Polynomial.aeval x f = fR.eval x := fun x ↦ by
    simp [fR, Polynomial.aeval_def, Polynomial.eval_map]
  have hex : ∀ i : Fin n, ∃ r : ℝ, (a i < r ∧ r < b i) ∧ Polynomial.aeval r f = 0 := fun i ↦ by
    have hcont : ContinuousOn (fun x : ℝ ↦ fR.eval x) (Set.Icc (a i) (b i)) :=
      fR.continuous.continuousOn
    rcases hsign i with ⟨hla, hrb⟩ | ⟨hla, hrb⟩
    · rw [haeval_eq] at hla hrb
      have hmem : (0 : ℝ) ∈ Set.Ioo (fR.eval (a i)) (fR.eval (b i)) := ⟨hla, hrb⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo (hab i).le hcont hmem
      exact ⟨r, hr_mem, by rwa [haeval_eq]⟩
    · rw [haeval_eq] at hla hrb
      have hmem : (0 : ℝ) ∈ Set.Ioo (fR.eval (b i)) (fR.eval (a i)) := ⟨hrb, hla⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo' (hab i).le hcont hmem
      exact ⟨r, hr_mem, by rwa [haeval_eq]⟩
  choose α hα_int hα_root using hex
  have hmono : StrictMono α := fun i j hij ↦
    (hα_int i).2.trans ((hsep i j hij).trans_lt (hα_int j).1)
  have hne : ∀ i : Fin n, α i ≠ 0 := fun i ↦ by
    rcases hzero i with hb0 | ha0
    · linarith [(hα_int i).2]
    · linarith [(hα_int i).1]
  have hfR_monic : fR.Monic := hf_monic.map (Int.castRingHom ℝ)
  have hfR_deg : fR.natDegree = n := by rw [hf_monic.natDegree_map, hf_deg]
  let P : ℝ[X] := ∏ i : Fin n, (X - C (α i))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]
    simp
  have hP_dvd : P ∣ fR := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun i _ ↦ ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C hmono.injective hij
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← haeval_eq]
      exact hα_root i
  obtain ⟨q, hq⟩ := hP_dvd
  have hq_ne : q ≠ 0 := fun hq0 ↦ hfR_monic.ne_zero (by simp [hq, hq0])
  have hq_monic : q.Monic := by
    have hlc : P.leadingCoeff * q.leadingCoeff = fR.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hq]
    rw [hP_monic.leadingCoeff, hfR_monic.leadingCoeff, one_mul] at hlc
    exact hlc
  have hq_deg : q.natDegree = 0 := by
    have hsum : fR.natDegree = P.natDegree + q.natDegree := by
      rw [hq, Polynomial.natDegree_mul hP_monic.ne_zero hq_ne]
    omega
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq_one, mul_one] at hq
  exact ⟨α, hα_int, hmono, hne, hα_root, hq⟩

end GeneralHelpers

/-! ### 2. Section 5.1: Degree-9 Inequality over $\mathbb{Q}(\sqrt{2})$ -/

section VoightExample

/-- Voight's totally real degree-$9$ polynomial
$f(X) = X^9 - 9X^7 + 24X^5 - 2X^4 - 20X^3 + 3X^2 + 5X - 1 \in \mathbb{Z}[X]$. -/
noncomputable def voightPoly : ℤ[X] :=
  X ^ 9 - 9 * X ^ 7 + 24 * X ^ 5 - 2 * X ^ 4 - 20 * X ^ 3 + 3 * X ^ 2 + 5 * X - 1

/-- Definitional unfolding of `voightPoly`. -/
theorem voightPoly_def :
    voightPoly =
      X ^ 9 - 9 * X ^ 7 + 24 * X ^ 5 - 2 * X ^ 4 - 20 * X ^ 3 + 3 * X ^ 2 + 5 * X - 1 := by
  rfl

/-- `voightPoly` is monic. -/
theorem voightPoly_monic : voightPoly.Monic := by
  rw [voightPoly_def]
  monicity!

/-- `voightPoly` has degree $9$. -/
theorem voightPoly_natDegree : voightPoly.natDegree = 9 := by
  rw [voightPoly_def]
  compute_degree!

private lemma voightPoly_irreducible_zmod2 :
    Irreducible (voightPoly.map (Int.castRingHom (ZMod 2))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f₂ : (ZMod 2)[X] := voightPoly.map (Int.castRingHom (ZMod 2))
  have h2 : (2 : (ZMod 2)[X]) = 0 := zmod2_poly_two_eq_zero
  have hf₂_eq : f₂ = X ^ 9 + X ^ 7 + X ^ 2 + X + 1 := by
    simp only [f₂, voightPoly_def, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    linear_combination (-5 * X ^ 7 + 12 * X ^ 5 - X ^ 4 - 10 * X ^ 3 + X ^ 2 + 2 * X - 1) * h2
  have hf₂_monic : f₂.Monic := voightPoly_monic.map (Int.castRingHom (ZMod 2))
  have hf₂_deg : f₂.natDegree = 9 := by rw [voightPoly_monic.natDegree_map, voightPoly_natDegree]
  have hf₂_0 : f₂.eval 0 ≠ 0 := by rw [hf₂_eq]; simp
  have hf₂_1 : f₂.eval 1 ≠ 0 := by
    rw [hf₂_eq]; simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]
    decide
  by_contra hnot_irr
  obtain ⟨p, hp_monic, hp_dvd, hp_lo, hp_hi, hp0, hp1⟩ :=
    exists_monic_factor_zmod2 hf₂_monic (by omega) hf₂_0 hf₂_1 hnot_irr
  rw [hf₂_deg] at hp_hi
  have hndvd_2 : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 7 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2) (r := X + 1) ?_ ?_ ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3) * h2
    · intro hr; have := congrArg (eval 0) hr; simp at this
    · have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
      have h2' : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      omega
  have hndvd_3a : ¬ (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 6 + X ^ 3 + X + 1) (r := X) ?_ ?_ ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 6 + X ^ 4 + X ^ 3 + X) * h2
    · exact X_ne_zero
    · have h2' : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      simp [h2']
  have hndvd_3b : ¬ (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 6 + X ^ 5 + X ^ 3 + 1) (r := X) ?_ ?_ ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3) * h2
    · exact X_ne_zero
    · have h2' : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
      simp [h2']
  have hndvd_4a : ¬ (X ^ 4 + X + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 5 + X ^ 3 + X ^ 2 + X + 1) (r := X ^ 2 + X) ?_ ?_ ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) * h2
    · intro hr; have := congrArg (fun u ↦ u.coeff 1) hr; simp at this
    · have h1 : (X ^ 2 + X : (ZMod 2)[X]).natDegree ≤ 2 := by compute_degree!
      have h2' : (X ^ 4 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
      omega
  have hndvd_4b : ¬ (X ^ 4 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ f₂ := by
    intro hdvd
    apply hndvd_2
    refine dvd_trans ⟨X ^ 2 + X + 1, ?_⟩ hdvd
    linear_combination -(X ^ 3 + X ^ 2 + X) * h2
  have hndvd_4c : ¬ (X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 5 + X ^ 4 + X) (r := X ^ 2 + 1) ?_ ?_ ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 8 + X ^ 5 + X ^ 4) * h2
    · intro hr; have := congrArg (eval 0) hr; simp at this
    · have h1 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 2 := by compute_degree!
      have h2' : (X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
      omega
  have hndvd_4d : ¬ (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
      (r := X ^ 3 + X ^ 2) ?_ ?_ ?_
    · rw [hf₂_eq]
      linear_combination -(X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2) *
        h2
    · intro hr; have := congrArg (fun u ↦ u.coeff 2) hr; simp at this
    · have h1 : (X ^ 3 + X ^ 2 : (ZMod 2)[X]).natDegree ≤ 3 := by compute_degree!
      have h2' : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by
        compute_degree!
      omega
  have hp_sum := p.as_sum_range_C_mul_X_pow
  interval_cases hd : p.natDegree
  · have hc1 : p.coeff 1 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum1 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc1] at hp_sum1
    set c₀ := p.coeff 0
    rcases zmod2_eq_zero_or_one c₀ with h0 | h1
    · rw [hp_sum1, h0, C_0, zero_add, map_one, one_mul] at hp0; simp at hp0
    · rw [hp_sum1, h1, map_one, one_mul] at hp1
      rw [eval_add, eval_one, eval_X] at hp1
      exact hp1 (by decide)
  · have hc2 : p.coeff 2 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum2 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 + C (p.coeff 2) * X ^ 2 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc2] at hp_sum2
    set c₀ := p.coeff 0; set c₁ := p.coeff 1
    rcases zmod2_eq_zero_or_one c₀ with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one c₁ with h1 | h1
    · rw [hp_sum2, h0, h1] at hp0; simp at hp0
    · rw [hp_sum2, h0, h1] at hp0; simp at hp0
    · rw [hp_sum2, h0, h1] at hp1
      simp only [C_0, zero_mul, add_zero, C_1, one_mul, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 2 + X + 1 := by
        rw [hp_sum2, h0, h1]; simp; ring
      exact hndvd_2 (hp_eq ▸ hp_dvd)
  · have hc3 : p.coeff 3 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum3 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 + C (p.coeff 2) * X ^ 2 +
        C (p.coeff 3) * X ^ 3 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc3] at hp_sum3
    set c₀ := p.coeff 0; set c₁ := p.coeff 1; set c₂ := p.coeff 2
    rcases zmod2_eq_zero_or_one c₀ with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one c₁ with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one c₂ with h2' | h2'
    · rw [hp_sum3, h0, h1, h2'] at hp0; simp at hp0
    · rw [hp_sum3, h0, h1, h2'] at hp0; simp at hp0
    · rw [hp_sum3, h0, h1, h2'] at hp0; simp at hp0
    · rw [hp_sum3, h0, h1, h2'] at hp0; simp at hp0
    · rw [hp_sum3, h0, h1, h2'] at hp1
      simp only [C_1, one_mul, C_0, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 3 + X ^ 2 + 1 := by
        rw [hp_sum3, h0, h1, h2']; simp; ring
      exact hndvd_3b (hp_eq ▸ hp_dvd)
    · have hp_eq : p = X ^ 3 + X + 1 := by
        rw [hp_sum3, h0, h1, h2']; simp; ring
      exact hndvd_3a (hp_eq ▸ hp_dvd)
    · rw [hp_sum3, h0, h1, h2'] at hp1
      simp only [C_1, one_mul, eval_add, eval_pow, eval_X, eval_one, one_pow] at hp1
      exact hp1 (by decide)
  · have hc4 : p.coeff 4 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum4 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 + C (p.coeff 2) * X ^ 2 +
        C (p.coeff 3) * X ^ 3 + C (p.coeff 4) * X ^ 4 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc4] at hp_sum4
    set c₀ := p.coeff 0; set c₁ := p.coeff 1; set c₂ := p.coeff 2; set c₃ := p.coeff 3
    rcases zmod2_eq_zero_or_one c₀ with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one c₁ with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one c₂ with h2' | h2' <;>
      rcases zmod2_eq_zero_or_one c₃ with h3 | h3
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp0; simp at hp0
    · rw [hp_sum4, h0, h1, h2', h3] at hp1
      simp only [C_1, one_mul, C_0, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 4 + X ^ 3 + 1 := by
        rw [hp_sum4, h0, h1, h2', h3]; simp; ring
      exact hndvd_4c (hp_eq ▸ hp_dvd)
    · have hp_eq : p = X ^ 4 + X ^ 2 + 1 := by
        rw [hp_sum4, h0, h1, h2', h3]; simp; ring
      exact hndvd_4b (hp_eq ▸ hp_dvd)
    · rw [hp_sum4, h0, h1, h2', h3] at hp1
      simp only [C_1, one_mul, C_0, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 4 + X + 1 := by
        rw [hp_sum4, h0, h1, h2', h3]; simp; ring
      exact hndvd_4a (hp_eq ▸ hp_dvd)
    · rw [hp_sum4, h0, h1, h2', h3] at hp1
      simp only [C_1, one_mul, C_0, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · rw [hp_sum4, h0, h1, h2', h3] at hp1
      simp only [C_1, one_mul, C_0, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
        rw [hp_sum4, h0, h1, h2', h3]; simp; ring
      exact hndvd_4d (hp_eq ▸ hp_dvd)

/-- `voightPoly` is irreducible in $\mathbb{Z}[X]$. -/
theorem voightPoly_irreducible_int : Irreducible voightPoly := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) voightPoly
    voightPoly_monic voightPoly_irreducible_zmod2

/-- `voightPoly` is irreducible over $\mathbb{Q}$. -/
theorem voightPoly_irreducible_rat : Irreducible (voightPoly.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    voightPoly_monic.isPrimitive).mp voightPoly_irreducible_int

/-- `voightPoly` remains irreducible over the real quadratic field $\mathbb{Q}(\sqrt{2})$. -/
theorem voightPoly_irreducible_realQuad :
    Irreducible (voightPoly.map (algebraMap ℤ (QuadraticAlgebra ℚ 2 0))) := by
  have hmap : voightPoly.map (algebraMap ℤ (QuadraticAlgebra ℚ 2 0)) =
      (voightPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ (QuadraticAlgebra ℚ 2 0)) := by
    rw [Polynomial.map_map]
    rfl
  rw [hmap]
  refine irreducible_map_of_monic_of_coprime_finrank
    (voightPoly_monic.map (Int.castRingHom ℚ)) voightPoly_irreducible_rat
    (QuadraticAlgebra ℚ 2 0) ?_
  rw [voightPoly_monic.natDegree_map, voightPoly_natDegree, finrank_rat_quadraticAlgebra]
  decide

/-- Lower endpoints of isolating open intervals for the nine real roots of `voightPoly`. -/
noncomputable def voightRootLo : Fin 9 → ℝ :=
  ![-41 / 20, -39 / 20, -9 / 10, -7 / 10, 1 / 5, 13 / 20, 4 / 5, 31 / 20, 9 / 4]

/-- Definitional unfolding of `voightRootLo`. -/
theorem voightRootLo_def :
    voightRootLo =
      ![-41 / 20, -39 / 20, -9 / 10, -7 / 10, 1 / 5, 13 / 20, 4 / 5, 31 / 20, 9 / 4] := by
  rfl

/-- Upper endpoints of isolating open intervals for the nine real roots of `voightPoly`. -/
noncomputable def voightRootHi : Fin 9 → ℝ :=
  ![-2, -19 / 10, -17 / 20, -13 / 20, 1 / 4, 7 / 10, 17 / 20, 8 / 5, 23 / 10]

/-- Definitional unfolding of `voightRootHi`. -/
theorem voightRootHi_def :
    voightRootHi =
      ![-2, -19 / 10, -17 / 20, -13 / 20, 1 / 4, 7 / 10, 17 / 20, 8 / 5, 23 / 10] := by
  rfl

/-- `voightPoly` splits completely over $\mathbb{R}$ into nine distinct nonzero real roots
strictly ordered inside `(voightRootLo i, voightRootHi i)`. -/
theorem voightPoly_has_nine_real_roots :
    ∃ α : Fin 9 → ℝ,
      (∀ i, voightRootLo i < α i ∧ α i < voightRootHi i) ∧
      StrictMono α ∧
      (∀ i, α i ≠ 0) ∧
      (∀ i, Polynomial.aeval (α i) voightPoly = 0) ∧
      voightPoly.map (Int.castRingHom ℝ) = ∏ i : Fin 9, (X - C (α i)) := by
  refine exists_roots_strictMono_prod voightPoly_monic voightPoly_natDegree voightRootLo
    voightRootHi ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [voightRootLo_def, voightRootHi_def]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [voightRootLo_def, voightRootHi_def]
  · intro i; fin_cases i <;> norm_num [voightRootLo_def, voightRootHi_def]
  · intro i
    have haeval : ∀ x : ℝ, Polynomial.aeval x voightPoly =
        x ^ 9 - 9 * x ^ 7 + 24 * x ^ 5 - 2 * x ^ 4 - 20 * x ^ 3 + 3 * x ^ 2 + 5 * x - 1 := by
      intro x
      rw [voightPoly_def, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_one]
      norm_num
    fin_cases i <;> simp only [haeval] <;> norm_num [voightRootLo_def, voightRootHi_def]

/-- Standard integral $\mathbb{Z}$-basis $\{1, \sqrt{2}\}$ of
$\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$. -/
noncomputable def realQuadTwoBasis : Module.Basis (Fin 2) ℤ (𝓞 (QuadraticAlgebra ℚ 2 0)) :=
  let hsf : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  let hd4 : (2 : ℤ) % 4 ≠ 1 := by decide
  let eint : 𝓞 (QuadraticAlgebra ℚ 2 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 2 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := 2) hsf hd4
  let coordEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] QuadraticAlgebra ℤ 2 0 :=
    { toFun := fun c ↦ ⟨c 0, c 1⟩
      invFun := fun z ↦ ![z.re, z.im]
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun c ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext <;> simp }
  (Pi.basisFun ℤ (Fin 2)).map (coordEquiv.trans eint.symm.toLinearEquiv)

/-- Definitional unfolding of `realQuadTwoBasis`. -/
theorem realQuadTwoBasis_def :
    realQuadTwoBasis =
      (Pi.basisFun ℤ (Fin 2)).map
        (({ toFun := fun c ↦ ⟨c 0, c 1⟩
            invFun := fun z ↦ ![z.re, z.im]
            map_add' := fun _ _ ↦ by ext <;> simp
            map_smul' := fun _ _ ↦ by ext <;> simp
            left_inv := fun c ↦ by ext i; fin_cases i <;> simp
            right_inv := fun z ↦ by ext <;> simp } :
              (Fin 2 → ℤ) ≃ₗ[ℤ] QuadraticAlgebra ℤ 2 0).trans
          (QuadraticAlgebra.ringOfIntegersEquiv (d := 2) Int.prime_two.squarefree
            (by decide)).symm.toLinearEquiv) := by
  rfl

@[simp, grind =]
theorem realQuadTwoBasis_zero_coe :
    ((realQuadTwoBasis 0 : 𝓞 (QuadraticAlgebra ℚ 2 0)) : QuadraticAlgebra ℚ 2 0) = 1 := by
  have h0 : realQuadTwoBasis 0 =
      (QuadraticAlgebra.ringOfIntegersEquiv (d := 2) Int.prime_two.squarefree (by decide)).symm
        1 := by
    rw [realQuadTwoBasis_def, Module.Basis.map_apply, LinearEquiv.trans_apply,
      AlgEquiv.toLinearEquiv_apply]
    congr 1; ext <;> simp [Pi.basisFun_apply]
  rw [h0, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
  ext
  · change (((1 : ℤ) : ℚ)) = (1 : ℚ); simp
  · change (((0 : ℤ) : ℚ)) = (0 : ℚ); simp

@[simp, grind =]
theorem realQuadTwoBasis_one_coe :
    ((realQuadTwoBasis 1 : 𝓞 (QuadraticAlgebra ℚ 2 0)) : QuadraticAlgebra ℚ 2 0) = ⟨0, 1⟩ := by
  have h1 : realQuadTwoBasis 1 =
      (QuadraticAlgebra.ringOfIntegersEquiv (d := 2) Int.prime_two.squarefree (by decide)).symm
        ⟨0, 1⟩ := by
    rw [realQuadTwoBasis_def, Module.Basis.map_apply, LinearEquiv.trans_apply,
      AlgEquiv.toLinearEquiv_apply]
    congr 1; ext <;> simp [Pi.basisFun_apply]
  rw [h1, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
  ext <;> simp

/-- Coercion to $\mathbb{Q}(\sqrt{2})$ of an element given by integer coordinates in
`realQuadTwoBasis`. -/
theorem coordElem_realQuadTwoBasis_coe (x : Fin 2 → ℤ) :
    ((coordElem realQuadTwoBasis x : 𝓞 (QuadraticAlgebra ℚ 2 0)) : QuadraticAlgebra ℚ 2 0) =
      ⟨x 0, x 1⟩ := by
  rw [coordElem_def, Fin.sum_univ_two, NumberField.RingOfIntegers.coe_eq_algebraMap, map_add,
    map_zsmul, map_zsmul, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, realQuadTwoBasis_zero_coe,
    realQuadTwoBasis_one_coe]
  ext <;> simp [zsmul_eq_mul]

/-- Equivalence indexing the two complex embeddings $\sqrt{2} \mapsto \pm\sqrt{2}$ of
$\mathbb{Q}(\sqrt{2})$. -/
noncomputable def realQuadTwoEmbedEquiv : Fin 2 ≃ (QuadraticAlgebra ℚ 2 0 →+* ℂ) :=
  Equiv.ofBijective
    ![(QuadraticAlgebra.sqrtEmbedding (2 : ℚ)).toRingHom,
      (QuadraticAlgebra.negSqrtEmbedding (2 : ℚ)).toRingHom]
    (by
      have hne : (QuadraticAlgebra.sqrtEmbedding (2 : ℚ)).toRingHom ≠
          (QuadraticAlgebra.negSqrtEmbedding (2 : ℚ)).toRingHom := fun h ↦
        QuadraticAlgebra.sqrtEmbedding_ne_negSqrtEmbedding (r := (2 : ℚ)) (by norm_num)
          (AlgHom.ext fun z ↦ RingHom.congr_fun h z)
      refine ⟨?_, fun φ ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij hne.symm
        · rfl
      · rcases QuadraticAlgebra.algHom_eq_sqrtEmbedding_or_eq_negSqrtEmbedding φ.toRatAlgHom with
          h | h
        · exact ⟨0, RingHom.ext fun z ↦ (AlgHom.congr_fun h z).symm⟩
        · exact ⟨1, RingHom.ext fun z ↦ (AlgHom.congr_fun h z).symm⟩)

@[simp, grind =]
theorem realQuadTwoEmbedEquiv_zero :
    realQuadTwoEmbedEquiv 0 = (QuadraticAlgebra.sqrtEmbedding (2 : ℚ)).toRingHom := by
  simp [realQuadTwoEmbedEquiv]

@[simp, grind =]
theorem realQuadTwoEmbedEquiv_one :
    realQuadTwoEmbedEquiv 1 = (QuadraticAlgebra.negSqrtEmbedding (2 : ℚ)).toRingHom := by
  simp [realQuadTwoEmbedEquiv]

private lemma sqrtRadicand_two : QuadraticAlgebra.sqrtRadicand (2 : ℚ) = (Real.sqrt 2 : ℂ) := by
  rw [QuadraticAlgebra.sqrtRadicand_of_nonneg (by norm_num)]
  norm_num

/-- Exact evaluation of `rowSumNorm` for a $2 \times 2$ complex matrix whose first row has $\ell^1$
norm $B \ge 0$ and whose second row has $\ell^1$ norm at most $B$. -/
theorem rowSumNorm_eq_of_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∑ j : Fin 2, ‖A 0 j‖ = B) (h1 : ∑ j : Fin 2, ‖A 1 j‖ ≤ B) :
    rowSumNorm A = B := by
  refine le_antisymm ?_ (by have := sum_norm_le_rowSumNorm A 0; rwa [h0] at this)
  rw [rowSumNorm_def, ← Real.coe_toNNReal B hB]
  refine NNReal.coe_mono (Finset.sup_le fun i _ ↦ ?_)
  have hi : ((∑ j : Fin 2, ‖A i j‖₊ : NNReal) : ℝ) ≤ B := by
    push_cast
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact h0.le
    · rw [Fin.eq_zero j, Fin.succ_zero_eq_one]; exact h1
  simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hi

/-- For $M = \mathbb{Q}(\sqrt{2})$ with integral basis $\{1, \sqrt{2}\}$, the conjugate basis
matrix norm is $c_6 = 1 + \sqrt{2}$. -/
theorem constC6_realQuadTwo :
    constC6 realQuadTwoBasis realQuadTwoEmbedEquiv = 1 + Real.sqrt 2 := by
  rw [constC6_def]
  have h00 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 0 0 = 1 := by simp
  have h01 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 0 1 = (Real.sqrt 2 : ℂ) := by
    rw [basisConjMatrix_apply, realQuadTwoEmbedEquiv_zero, realQuadTwoBasis_one_coe]
    change QuadraticAlgebra.sqrtEmbedding 2 ⟨0, 1⟩ = _
    rw [QuadraticAlgebra.sqrtEmbedding_apply, sqrtRadicand_two]; simp
  have h10 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 1 0 = 1 := by simp
  have h11 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 1 1 = -(Real.sqrt 2 : ℂ) := by
    rw [basisConjMatrix_apply, realQuadTwoEmbedEquiv_one, realQuadTwoBasis_one_coe]
    change QuadraticAlgebra.negSqrtEmbedding 2 ⟨0, 1⟩ = _
    rw [QuadraticAlgebra.negSqrtEmbedding_apply, sqrtRadicand_two]; simp
  refine rowSumNorm_eq_of_fin_two _ (by positivity) ?_ ?_
  · rw [Fin.sum_univ_two, h00, h01, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · rw [Fin.sum_univ_two, h10, h11, norm_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

/-- For $M = \mathbb{Q}(\sqrt{2})$ with integral basis $\{1, \sqrt{2}\}$, the inverse conjugate
basis matrix norm is $c_7 = 1$. -/
theorem constC7_realQuadTwo :
    constC7 realQuadTwoBasis realQuadTwoEmbedEquiv = 1 := by
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1 / 2, 1 / 2], ![1 / (2 * (Real.sqrt 2 : ℂ)), -1 / (2 * (Real.sqrt 2 : ℂ))]]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hTS : T * basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv = 1 := by
    have h00 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 0 0 = 1 := by simp
    have h01 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 0 1 = (Real.sqrt 2 : ℂ) := by
      rw [basisConjMatrix_apply, realQuadTwoEmbedEquiv_zero, realQuadTwoBasis_one_coe]
      change QuadraticAlgebra.sqrtEmbedding 2 ⟨0, 1⟩ = _
      rw [QuadraticAlgebra.sqrtEmbedding_apply, sqrtRadicand_two]; simp
    have h10 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 1 0 = 1 := by simp
    have h11 : basisConjMatrix realQuadTwoBasis realQuadTwoEmbedEquiv 1 1 = -(Real.sqrt 2 : ℂ) := by
      rw [basisConjMatrix_apply, realQuadTwoEmbedEquiv_one, realQuadTwoBasis_one_coe]
      change QuadraticAlgebra.negSqrtEmbedding 2 ⟨0, 1⟩ = _
      rw [QuadraticAlgebra.negSqrtEmbedding_apply, sqrtRadicand_two]; simp
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, T,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by field_simp [hsqrt_ne]; ring⟩⟩
  rw [constC7_def, Matrix.inv_eq_left_inv hTS]
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, show (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 by
      rw [Real.sq_sqrt (by norm_num)]; norm_num]
  refine rowSumNorm_eq_of_fin_two T zero_le_one ?_ ?_
  · rw [Fin.sum_univ_two]
    change ‖(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ = 1
    norm_num
  · rw [Fin.sum_univ_two]
    change ‖(1 / (2 * (Real.sqrt 2 : ℂ)) : ℂ)‖ + ‖(-1 / (2 * (Real.sqrt 2 : ℂ)) : ℂ)‖ ≤ 1
    rw [neg_div, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hdiv : 1 / (2 * Real.sqrt 2) + 1 / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
    rw [hdiv, div_le_one (by positivity)]
    exact hsqrt_gt1.le

/-- Over $M = \mathbb{Q}(\sqrt{2})$ with integral basis $\{1, \sqrt{2}\}$, the house bound
$\max(\overline{|X|}, \overline{|Y|}) \le 10^{100}$ implies the coordinate bound
$A = \max(|x_1|, |x_2|, |y_1|, |y_2|) \le 10^{100}$. -/
theorem realQuadTwo_coordBound_le_of_houseMax_le (x y : Fin 2 → ℤ)
    (hZ : houseMax
      ((coordElem realQuadTwoBasis x : 𝓞 (QuadraticAlgebra ℚ 2 0)) : QuadraticAlgebra ℚ 2 0)
      ((coordElem realQuadTwoBasis y : 𝓞 (QuadraticAlgebra ℚ 2 0)) : QuadraticAlgebra ℚ 2 0) ≤
        (10 : ℝ) ^ 100) :
    coordBound x y ≤ (10 : ℝ) ^ 100 := by
  have h := coordBound_le_of_houseMax_le realQuadTwoBasis realQuadTwoEmbedEquiv x y hZ
  rwa [constC7_realQuadTwo, one_mul] at h

/-- Under the single real embedding $\sigma_+ : \sqrt{2} \mapsto \sqrt{2}$ of
$M = \mathbb{Q}(\sqrt{2})$, for any root tuple $\alpha : \mathrm{Fin}\;9 \to \mathbb{R}$ localized
in `(voightRootLo i, voightRootHi i)` with shifts $\lambda_i = \alpha_i^2 + 2\alpha_i$, the unit
coordinate pair $x = (99, -70)$, $y = (0, 0)$ ($X = 99 - 70\sqrt{2}$, $Y = 0$) satisfies
$\max(\overline{|X|}, \overline{|Y|}) \le 10^{100}$ and
$|\prod_{i=1}^9 (\sigma_+(X) - \alpha_i \sigma_+(Y) + \lambda_i)| \le 10$, while
`coordBound x y = 99 > 61` and the conjugate house-realizing embedding $\sigma_-$ exceeds $10$. -/
theorem voightExample_single_embedding_large_solution_of_roots {α : Fin 9 → ℝ}
    (hα : ∀ i, voightRootLo i < α i ∧ α i < voightRootHi i) :
    let M := QuadraticAlgebra ℚ 2 0
    let σ_pos : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
    let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom
    let lam : Fin 9 → ℂ := fun i ↦ (α i : ℂ) ^ 2 + 2 * (α i : ℂ)
    let x : Fin 2 → ℤ := ![99, -70]
    let y : Fin 2 → ℤ := ![0, 0]
    let X₀ : 𝓞 M := coordElem realQuadTwoBasis x
    let Y₀ : 𝓞 M := coordElem realQuadTwoBasis y
    houseMax (X₀ : M) (Y₀ : M) ≤ (10 : ℝ) ^ 100 ∧
      ‖∏ i : Fin 9, linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ ≤
        10 ∧
      coordBound x y = 99 ∧
      (61 : ℝ) < coordBound x y ∧
      (10 : ℝ) <
        ‖∏ i : Fin 9,
          linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
  dsimp only
  let M := QuadraticAlgebra ℚ 2 0
  let σ_pos : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
  let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom
  let lam : Fin 9 → ℂ := fun i ↦ (α i : ℂ) ^ 2 + 2 * (α i : ℂ)
  let x : Fin 2 → ℤ := ![99, -70]
  let y : Fin 2 → ℤ := ![0, 0]
  set X₀ : 𝓞 M := coordElem realQuadTwoBasis x
  set Y₀ : 𝓞 M := coordElem realQuadTwoBasis y
  have hX_coe : (X₀ : M) = ⟨99, -70⟩ := by
    simpa [X₀, x] using coordElem_realQuadTwoBasis_coe x
  have hY_coe : (Y₀ : M) = 0 := by
    have hy0 : y = 0 := by ext i; fin_cases i <;> rfl
    simp [Y₀, hy0, NumberField.RingOfIntegers.coe_eq_algebraMap]
  have hsqrt_lo : (9899 : ℝ) / 100 < 70 * Real.sqrt 2 := by
    have hsq : ((9899 : ℝ) / 100) ^ 2 < (70 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_hi : 70 * Real.sqrt 2 < 99 := by
    have hsq : (70 * Real.sqrt 2) ^ 2 < (99 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set u : ℝ := 99 - 70 * Real.sqrt 2
  set v : ℝ := 99 + 70 * Real.sqrt 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt : u < 1 / 100 := by dsimp [u]; linarith
  have hv_gt : 197 < v := by dsimp [v]; linarith
  have hσ_pos_X : σ_pos (X₀ : M) = (u : ℂ) := by
    rw [hX_coe]; change QuadraticAlgebra.sqrtEmbedding 2 ⟨99, -70⟩ = (u : ℂ)
    rw [QuadraticAlgebra.sqrtEmbedding_apply, sqrtRadicand_two]
    simp [u]; ring
  have hσ_neg_X : σ_neg (X₀ : M) = (v : ℂ) := by
    rw [hX_coe]; change QuadraticAlgebra.negSqrtEmbedding 2 ⟨99, -70⟩ = (v : ℂ)
    rw [QuadraticAlgebra.negSqrtEmbedding_apply, sqrtRadicand_two]
    simp [v]
  have hA : coordBound x y = 99 := le_antisymm
    (coordBound_le_iff.mpr ⟨by norm_num, by rw [Fin.forall_fin_two]; norm_num [x],
      by rw [Fin.forall_fin_two]; norm_num [y]⟩)
    (by simpa [x] using abs_left_le_coordBound x y 0)
  have hZ_le : houseMax (X₀ : M) (Y₀ : M) ≤ (10 : ℝ) ^ 100 := by
    refine (houseMax_le_constC6_mul_coordBound realQuadTwoBasis realQuadTwoEmbedEquiv x y).trans ?_
    rw [constC6_realQuadTwo, hA]
    nlinarith
  have hnorm_pos : ∀ i : Fin 9,
      ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ =
        |u + (α i) ^ 2 + 2 * α i| := fun i ↦ by
    rw [linearFactor_apply, hσ_pos_X, hY_coe, map_zero, mul_zero, sub_zero]
    have hc : (u : ℂ) + lam i = ((u + (α i) ^ 2 + 2 * α i : ℝ) : ℂ) := by
      simp [lam, add_assoc]
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
  let B : Fin 9 → ℝ := ![3 / 25, 1 / 5, 1, 1, 3 / 5, 19 / 10, 5 / 2, 6, 10]
  have hbound_pos : ∀ i : Fin 9, |u + (α i) ^ 2 + 2 * α i| ≤ B i := fun i ↦ by
    have hlo_lt : voightRootLo i < α i := (hα i).1
    have hhi_lt : α i < voightRootHi i := (hα i).2
    have hquad_le_of_le : ∀ {a b c r : ℝ}, a < r → r < b → b ≤ -1 →
        -c ≤ b ^ 2 + 2 * b → a ^ 2 + 2 * a + 1 / 100 ≤ c →
        |u + r ^ 2 + 2 * r| ≤ c := by
      intro a b c r har hrb hb1 hb_lo ha_hi
      have hinc1 : b ^ 2 + 2 * b ≤ r ^ 2 + 2 * r := by nlinarith
      have hinc2 : r ^ 2 + 2 * r ≤ a ^ 2 + 2 * a := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hquad_le_of_ge : ∀ {a b c r : ℝ}, a < r → r < b → -1 ≤ a →
        -c ≤ a ^ 2 + 2 * a → b ^ 2 + 2 * b + 1 / 100 ≤ c →
        |u + r ^ 2 + 2 * r| ≤ c := by
      intro a b c r har hrb ha1 ha_lo hb_hi
      have hinc1 : a ^ 2 + 2 * a ≤ r ^ 2 + 2 * r := by nlinarith
      have hinc2 : r ^ 2 + 2 * r ≤ b ^ 2 + 2 * b := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    fin_cases i
    · have ha : (-41 / 20 : ℝ) < α 0 := hlo_lt
      have hb : α 0 < (-2 : ℝ) := hhi_lt
      change |u + α 0 ^ 2 + 2 * α 0| ≤ 3 / 25
      exact hquad_le_of_le ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (-39 / 20 : ℝ) < α 1 := hlo_lt
      have hb : α 1 < (-19 / 10 : ℝ) := hhi_lt
      change |u + α 1 ^ 2 + 2 * α 1| ≤ 1 / 5
      exact hquad_le_of_le ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (-9 / 10 : ℝ) < α 2 := hlo_lt
      have hb : α 2 < (-17 / 20 : ℝ) := hhi_lt
      change |u + α 2 ^ 2 + 2 * α 2| ≤ 1
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (-7 / 10 : ℝ) < α 3 := hlo_lt
      have hb : α 3 < (-13 / 20 : ℝ) := hhi_lt
      change |u + α 3 ^ 2 + 2 * α 3| ≤ 1
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (1 / 5 : ℝ) < α 4 := hlo_lt
      have hb : α 4 < (1 / 4 : ℝ) := hhi_lt
      change |u + α 4 ^ 2 + 2 * α 4| ≤ 3 / 5
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (13 / 20 : ℝ) < α 5 := hlo_lt
      have hb : α 5 < (7 / 10 : ℝ) := hhi_lt
      change |u + α 5 ^ 2 + 2 * α 5| ≤ 19 / 10
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (4 / 5 : ℝ) < α 6 := hlo_lt
      have hb : α 6 < (17 / 20 : ℝ) := hhi_lt
      change |u + α 6 ^ 2 + 2 * α 6| ≤ 5 / 2
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (31 / 20 : ℝ) < α 7 := hlo_lt
      have hb : α 7 < (8 / 5 : ℝ) := hhi_lt
      change |u + α 7 ^ 2 + 2 * α 7| ≤ 6
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
    · have ha : (9 / 4 : ℝ) < α 8 := hlo_lt
      have hb : α 8 < (23 / 10 : ℝ) := hhi_lt
      change |u + α 8 ^ 2 + 2 * α 8| ≤ 10
      exact hquad_le_of_ge ha hb (by norm_num) (by norm_num) (by norm_num)
  have hprod_pos :
      ‖∏ i : Fin 9, linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ ≤
        10 := by
    rw [Complex.norm_prod]
    calc ∏ i : Fin 9, ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖
        = ∏ i : Fin 9, |u + (α i) ^ 2 + 2 * α i| := Finset.prod_congr rfl fun i _ ↦ hnorm_pos i
      _ ≤ ∏ i : Fin 9, B i :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hbound_pos i
      _ ≤ 10 := by
          simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, B, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_succ]
          norm_num
  have hprod_neg :
      (10 : ℝ) <
        ‖∏ i : Fin 9,
          linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
    rw [Complex.norm_prod]
    have hfac_ge : ∀ i : Fin 9,
        (2 : ℝ) ≤ ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ :=
      fun i ↦ by
        rw [linearFactor_apply, hσ_neg_X, hY_coe, map_zero, mul_zero, sub_zero]
        have hc : (v : ℂ) + lam i = ((v + (α i) ^ 2 + 2 * α i : ℝ) : ℂ) := by
          simp [lam, add_assoc]
        rw [hc, Complex.norm_real, Real.norm_eq_abs]
        have hsq_ge : -1 ≤ (α i) ^ 2 + 2 * α i := by nlinarith [sq_nonneg (α i + 1)]
        exact (by linarith : (2 : ℝ) ≤ v + (α i) ^ 2 + 2 * α i).trans (le_abs_self _)
    have hpow : (2 : ℝ) ^ 9 ≤
        ∏ i : Fin 9,
          ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
      calc (2 : ℝ) ^ 9 = ∏ _i : Fin 9, (2 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_two) fun i _ ↦ hfac_ge i
    linarith [show (10 : ℝ) < (2 : ℝ) ^ 9 by norm_num]
  refine ⟨hZ_le, ?_, hA, by rw [hA]; norm_num, ?_⟩
  · simpa [σ_pos, lam, x, y] using hprod_pos
  · simpa [σ_neg, lam, x, y] using hprod_neg

/-- Unconditional single-embedding witness for Voight's degree-$9$ polynomial over
$\mathbb{Q}(\sqrt{2})$: there exists a complete root tuple $\alpha : \mathrm{Fin}\;9 \to
\mathbb{R}$ of `voightPoly` for which $(x, y) = ((99, -70), (0, 0))$ satisfies the house bound
$\le 10^{100}$ and the single-embedding inequality $\le 10$ at $\sigma_+$, while
`coordBound x y = 99 > 61` and the conjugate embedding $\sigma_-$ exceeds $10$. -/
theorem voightExample_single_embedding_large_solution :
    let M := QuadraticAlgebra ℚ 2 0
    let σ_pos : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
    let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom
    let x : Fin 2 → ℤ := ![99, -70]
    let y : Fin 2 → ℤ := ![0, 0]
    let X₀ : 𝓞 M := coordElem realQuadTwoBasis x
    let Y₀ : 𝓞 M := coordElem realQuadTwoBasis y
    ∃ α : Fin 9 → ℝ,
      StrictMono α ∧
      (∀ i, Polynomial.aeval (α i) voightPoly = 0) ∧
      voightPoly.map (Int.castRingHom ℝ) = ∏ i : Fin 9, (X - C (α i)) ∧
      houseMax (X₀ : M) (Y₀ : M) ≤ (10 : ℝ) ^ 100 ∧
      ‖∏ i : Fin 9,
        linearFactor (fun j ↦ (α j : ℂ)) (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ))
          (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ ≤ 10 ∧
      coordBound x y = 99 ∧
      (61 : ℝ) < coordBound x y ∧
      (10 : ℝ) <
        ‖∏ i : Fin 9,
          linearFactor (fun j ↦ (α j : ℂ)) (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ))
            (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
  obtain ⟨α, hα_int, hmono, -, hroot, hprod_eq⟩ := voightPoly_has_nine_real_roots
  obtain ⟨hZ, hp_pos, hA, h61, hp_neg⟩ := voightExample_single_embedding_large_solution_of_roots
    hα_int
  exact ⟨α, hmono, hroot, hprod_eq, hZ, hp_pos, hA, h61, hp_neg⟩

/-- For the ordered real root tuple $\alpha : \mathrm{Fin}\;9 \to \mathbb{R}$ of `voightPoly` with
shifts $\lambda_i = \alpha_i^2 + 2\alpha_i$, $c_0 = 10$, $k = 0$, and $\varepsilon_0 = 1 / 2$ over
$M = \mathbb{Q}(\sqrt{2})$, both $c_{8,0}^{\mathrm{corr}}$ and $c_{8,0}^{\mathrm{paper}}$ strictly
exceed $56$ (since $|\alpha_1 - \alpha_0| < 3 / 20$ makes $c_{1,0,1} < 3 / 40$). -/
theorem voightExample_constC8_gt_56 :
    ∃ α : Fin 9 → ℝ,
      StrictMono α ∧
      (∀ i, Polynomial.aeval (α i) voightPoly = 0) ∧
      voightPoly.map (Int.castRingHom ℝ) = ∏ i : Fin 9, (X - C (α i)) ∧
      (56 : ℝ) < constC8Corr realQuadTwoBasis realQuadTwoEmbedEquiv (fun j ↦ (α j : ℂ))
        (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ)) 10 0 (1 / 2) 0 ∧
      (56 : ℝ) < constC8Paper realQuadTwoBasis realQuadTwoEmbedEquiv (fun j ↦ (α j : ℂ))
        (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ)) 10 0 (1 / 2) 0 := by
  obtain ⟨α, hα_int, hmono, -, hroot, hprod_eq⟩ := voightPoly_has_nine_real_roots
  let αc : Fin 9 → ℂ := fun j ↦ (α j : ℂ)
  let lam : Fin 9 → ℂ := fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ)
  have hα0_lo : (-41 / 20 : ℝ) < α 0 := by simpa [voightRootLo] using (hα_int 0).1
  have hα0_hi : α 0 < (-2 : ℝ) := by simpa [voightRootHi] using (hα_int 0).2
  have hα1_lo : (-39 / 20 : ℝ) < α 1 := by simpa [voightRootLo] using (hα_int 1).1
  have hα1_hi : α 1 < (-19 / 10 : ℝ) := by simpa [voightRootHi] using (hα_int 1).2
  have hnorm0 : ‖αc 0‖ = -α 0 := by
    rw [show αc 0 = ((α 0 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
  have hdiff_norm : ‖αc 1 - αc 0‖ = α 1 - α 0 := by
    have hc : αc 1 - αc 0 = ((α 1 - α 0 : ℝ) : ℂ) := by simp [αc]
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hc1_pos : 0 < constC1 αc 0 1 := by
    rw [constC1_def, hdiff_norm, hnorm0]
    exact mul_pos (by linarith) (lt_min one_pos (div_pos one_pos (by linarith)))
  have hc1_lt : constC1 αc 0 1 < 3 / 40 := by
    rw [constC1_def, hdiff_norm, hnorm0]
    have hmin_lt : min 1 (1 / (-α 0)) < 1 / 2 :=
      lt_of_le_of_lt (min_le_right _ _) (div_lt_div_of_pos_left one_pos two_pos (by linarith))
    have hdiff_lt : α 1 - α 0 < 3 / 20 := by linarith
    have hmin_pos : 0 < min (1 : ℝ) (1 / (-α 0)) :=
      lt_min one_pos (div_pos one_pos (by linarith))
    nlinarith
  have h10_root : (5 / 4 : ℝ) ≤ (10 : ℝ) ^ (1 / (9 : ℝ)) := by
    have hpow : ((5 / 4 : ℝ) ^ (9 : ℕ)) ≤ 10 := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have hsimp : (((5 / 4 : ℝ) ^ (9 : ℕ)) ^ (1 / (9 : ℝ))) = 5 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [hsimp] at hr
  have hc2_ge : (5 / 4 : ℝ) ≤ constC2 αc 10 0 1 := by
    rw [constC2_def]
    calc (5 / 4 : ℝ) = (5 / 4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (10 : ℝ) ^ (1 / (9 : ℝ)) * max 1 (‖αc 1‖ / ‖αc 0‖) :=
          mul_le_mul h10_root (le_max_left _ _) zero_le_one (by positivity)
  have hc4_gt : (56 : ℝ) < constC4 αc lam 10 0 (1 / 2) 0 := by
    have hle := le_constC4_left αc lam 10 0 (1 / 2) (i := 0) (j := 1) (by decide)
    have hexp : ((9 : ℕ) : ℝ) / (((9 : ℕ) : ℝ) - 0) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hle
    have hquot : (56 : ℝ) < 2 * constC2 αc 10 0 1 / ((1 / 2) * constC1 αc 0 1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact hquot.trans_le hle
  refine ⟨α, hmono, hroot, hprod_eq, ?_, ?_⟩
  · rw [constC8Corr_def, constC7_realQuadTwo, one_mul]; exact hc4_gt
  · rw [constC8Paper_def, constC7_realQuadTwo, div_one]; exact hc4_gt

/-- Inside the small coordinate box $[-61, 61]^4$, under the single real embedding
$\sigma_+ : \sqrt{2} \mapsto \sqrt{2}$ of $M = \mathbb{Q}(\sqrt{2})$, the unit coordinate pair
$(x, y) = ((17, -12), (0, 0))$ ($X = 17 - 12\sqrt{2}$, $Y = 0$) satisfies $\max(\overline{|X|},
\overline{|Y|}) \le 10^{100}$, `coordBound x y = 17 ≤ 61`, and the single-embedding inequality
$\le 10$ at $\sigma_+$, while `4 < coordBound x y` (and $\sigma_-$ exceeds $10$). -/
theorem voightExample_single_embedding_box61_solution :
    let M := QuadraticAlgebra ℚ 2 0
    let σ_pos : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
    let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom
    let x : Fin 2 → ℤ := ![17, -12]
    let y : Fin 2 → ℤ := ![0, 0]
    let X₀ : 𝓞 M := coordElem realQuadTwoBasis x
    let Y₀ : 𝓞 M := coordElem realQuadTwoBasis y
    ∃ α : Fin 9 → ℝ,
      StrictMono α ∧
      (∀ i, Polynomial.aeval (α i) voightPoly = 0) ∧
      voightPoly.map (Int.castRingHom ℝ) = ∏ i : Fin 9, (X - C (α i)) ∧
      houseMax (X₀ : M) (Y₀ : M) ≤ (10 : ℝ) ^ 100 ∧
      ‖∏ i : Fin 9,
        linearFactor (fun j ↦ (α j : ℂ)) (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ))
          (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ ≤ 10 ∧
      coordBound x y = 17 ∧
      coordBound x y ≤ 61 ∧
      (4 : ℝ) < coordBound x y ∧
      (10 : ℝ) <
        ‖∏ i : Fin 9,
          linearFactor (fun j ↦ (α j : ℂ)) (fun j ↦ (α j : ℂ) ^ 2 + 2 * (α j : ℂ))
            (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
  dsimp only
  obtain ⟨α, hα_int, hmono, -, hroot, hprod_eq⟩ := voightPoly_has_nine_real_roots
  let M := QuadraticAlgebra ℚ 2 0
  let σ_pos : M →+* ℂ := (QuadraticAlgebra.sqrtEmbedding 2).toRingHom
  let σ_neg : M →+* ℂ := (QuadraticAlgebra.negSqrtEmbedding 2).toRingHom
  let lam : Fin 9 → ℂ := fun i ↦ (α i : ℂ) ^ 2 + 2 * (α i : ℂ)
  let x : Fin 2 → ℤ := ![17, -12]
  let y : Fin 2 → ℤ := ![0, 0]
  set X₀ : 𝓞 M := coordElem realQuadTwoBasis x
  set Y₀ : 𝓞 M := coordElem realQuadTwoBasis y
  have hX_coe : (X₀ : M) = ⟨17, -12⟩ := by simpa [X₀, x] using coordElem_realQuadTwoBasis_coe x
  have hY_coe : (Y₀ : M) = 0 := by
    have hy0 : y = 0 := by ext i; fin_cases i <;> rfl
    simp [Y₀, hy0, NumberField.RingOfIntegers.coe_eq_algebraMap]
  have hsqrt_lo : (1697 : ℝ) / 100 < 12 * Real.sqrt 2 := by
    have hsq : ((1697 : ℝ) / 100) ^ 2 < (12 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_hi : 12 * Real.sqrt 2 < 17 := by
    have hsq : (12 * Real.sqrt 2) ^ 2 < (17 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set u : ℝ := 17 - 12 * Real.sqrt 2
  set v : ℝ := 17 + 12 * Real.sqrt 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt : u < 3 / 100 := by dsimp [u]; linarith
  have hv_gt : 33 < v := by dsimp [v]; linarith
  have hσ_pos_X : σ_pos (X₀ : M) = (u : ℂ) := by
    rw [hX_coe]; change QuadraticAlgebra.sqrtEmbedding 2 ⟨17, -12⟩ = (u : ℂ)
    rw [QuadraticAlgebra.sqrtEmbedding_apply, sqrtRadicand_two]; simp [u]; ring
  have hσ_neg_X : σ_neg (X₀ : M) = (v : ℂ) := by
    rw [hX_coe]; change QuadraticAlgebra.negSqrtEmbedding 2 ⟨17, -12⟩ = (v : ℂ)
    rw [QuadraticAlgebra.negSqrtEmbedding_apply, sqrtRadicand_two]; simp [v]
  have hA : coordBound x y = 17 := le_antisymm
    (coordBound_le_iff.mpr ⟨by norm_num, by rw [Fin.forall_fin_two]; norm_num [x],
      by rw [Fin.forall_fin_two]; norm_num [y]⟩)
    (by simpa [x] using abs_left_le_coordBound x y 0)
  have hZ_le : houseMax (X₀ : M) (Y₀ : M) ≤ (10 : ℝ) ^ 100 := by
    refine (houseMax_le_constC6_mul_coordBound realQuadTwoBasis realQuadTwoEmbedEquiv x y).trans ?_
    rw [constC6_realQuadTwo, hA]; nlinarith
  have hnorm_pos : ∀ i : Fin 9,
      ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ =
        |u + (α i) ^ 2 + 2 * α i| := fun i ↦ by
    rw [linearFactor_apply, hσ_pos_X, hY_coe, map_zero, mul_zero, sub_zero]
    have hc : (u : ℂ) + lam i = ((u + (α i) ^ 2 + 2 * α i : ℝ) : ℂ) := by simp [lam, add_assoc]
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
  let B : Fin 9 → ℝ := ![1 / 5, 1 / 5, 1, 1, 3 / 5, 2, 5 / 2, 6, 10]
  have hbound_pos : ∀ i : Fin 9, |u + (α i) ^ 2 + 2 * α i| ≤ B i := fun i ↦ by
    have hle_case : ∀ {a b c r : ℝ}, a < r → r < b → b ≤ -1 →
        -c ≤ b ^ 2 + 2 * b → a ^ 2 + 2 * a + 3 / 100 ≤ c → |u + r ^ 2 + 2 * r| ≤ c := by
      intro a b c r har hrb hb1 hb_lo ha_hi
      have h1 : b ^ 2 + 2 * b ≤ r ^ 2 + 2 * r := by nlinarith
      have h2 : r ^ 2 + 2 * r ≤ a ^ 2 + 2 * a := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hge_case : ∀ {a b c r : ℝ}, a < r → r < b → -1 ≤ a →
        -c ≤ a ^ 2 + 2 * a → b ^ 2 + 2 * b + 3 / 100 ≤ c → |u + r ^ 2 + 2 * r| ≤ c := by
      intro a b c r har hrb ha1 ha_lo hb_hi
      have h1 : a ^ 2 + 2 * a ≤ r ^ 2 + 2 * r := by nlinarith
      have h2 : r ^ 2 + 2 * r ≤ b ^ 2 + 2 * b := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    fin_cases i
    · exact hle_case (hα_int 0).1 (hα_int 0).2 (by norm_num [voightRootHi])
        (by norm_num [voightRootHi, B]) (by norm_num [voightRootLo, B])
    · exact hle_case (hα_int 1).1 (hα_int 1).2 (by norm_num [voightRootHi])
        (by norm_num [voightRootHi, B]) (by norm_num [voightRootLo, B])
    · exact hge_case (hα_int 2).1 (hα_int 2).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 3).1 (hα_int 3).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 4).1 (hα_int 4).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 5).1 (hα_int 5).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 6).1 (hα_int 6).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 7).1 (hα_int 7).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
    · exact hge_case (hα_int 8).1 (hα_int 8).2 (by norm_num [voightRootLo])
        (by norm_num [voightRootLo, B]) (by norm_num [voightRootHi, B])
  have hprod_pos :
      ‖∏ i : Fin 9, linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖ ≤
        10 := by
    rw [Complex.norm_prod]
    calc ∏ i : Fin 9, ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_pos (X₀ : M)) (σ_pos (Y₀ : M)) i‖
        = ∏ i : Fin 9, |u + (α i) ^ 2 + 2 * α i| := Finset.prod_congr rfl fun i _ ↦ hnorm_pos i
      _ ≤ ∏ i : Fin 9, B i :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hbound_pos i
      _ ≤ 10 := by
          simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, B, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_succ]
          norm_num
  have hprod_neg :
      (10 : ℝ) <
        ‖∏ i : Fin 9,
          linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
    rw [Complex.norm_prod]
    have hfac_ge : ∀ i : Fin 9,
        (2 : ℝ) ≤ ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ :=
      fun i ↦ by
        rw [linearFactor_apply, hσ_neg_X, hY_coe, map_zero, mul_zero, sub_zero]
        have hc : (v : ℂ) + lam i = ((v + (α i) ^ 2 + 2 * α i : ℝ) : ℂ) := by simp [lam, add_assoc]
        rw [hc, Complex.norm_real, Real.norm_eq_abs]
        have hsq_ge : -1 ≤ (α i) ^ 2 + 2 * α i := by nlinarith [sq_nonneg (α i + 1)]
        exact (by linarith : (2 : ℝ) ≤ v + (α i) ^ 2 + 2 * α i).trans (le_abs_self _)
    have hpow : (2 : ℝ) ^ 9 ≤
        ∏ i : Fin 9,
          ‖linearFactor (fun j ↦ (α j : ℂ)) lam (σ_neg (X₀ : M)) (σ_neg (Y₀ : M)) i‖ := by
      calc (2 : ℝ) ^ 9 = ∏ _i : Fin 9, (2 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_two) fun i _ ↦ hfac_ge i
    linarith [show (10 : ℝ) < (2 : ℝ) ^ 9 by norm_num]
  refine ⟨α, hmono, hroot, hprod_eq, hZ_le, ?_, hA, by rw [hA]; norm_num, by rw [hA]; norm_num, ?_⟩
  · simpa [σ_pos, lam, x, y] using hprod_pos
  · simpa [σ_neg, lam, x, y] using hprod_neg

end VoightExample

end Papers.arxiv_2102_09942
