module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.TreeAlgorithm
public import Papers.arxiv_2106_04487.RadialCompression

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Discrepancy Counterexamples and Non-Vacuity Witnesses

Formalizes rigorous Lean 4 counterexamples (under standard Lean axioms) to every discrepancy
identified in Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform* (`arXiv:2106.04487v1`,
`neurips_2021.tex`), together with constructive non-vacuity witnesses establishing joint
satisfiability of all hypotheses of the main analytic multipole expansion and end-to-end
Algorithm 1 error theorems.

## Main declarations

* `Papers.arxiv_2106_04487.not_hasRadialRankAtMost_of_rFactor_linearIndependent`,
  `Papers.arxiv_2106_04487.not_hasRadialRankAtMost_exp_inv`,
  `Papers.arxiv_2106_04487.not_hasRadialRankAtMost_exp_inv_sq`,
  `Papers.arxiv_2106_04487.not_hasRadialRankAtMost_caption_bound`: Vandermonde rank lower bound
  and refutations of the constant-rank claims for `e^(-1/r)` and `e^(-1/r^2)` as well as the
  caption upper bound `⌊(P + k - 2)/2⌋`.
* `Papers.arxiv_2106_04487.literalKdefTerm_missing_const`,
  `Papers.arxiv_2106_04487.literal_lem_error_counterexample_prob`,
  `Papers.arxiv_2106_04487.literal_lem_error_counterexample_area`: refutations of the literal
  `m = 1` lower sum bound in `\label{eq:kdef}` and the missing `1 / Z_k^{(\alpha)}` factor in
  the truncation error bound `\label{lem:error}`.
* `Papers.arxiv_2106_04487.cauchyKernel`,
  `Papers.arxiv_2106_04487.eps_gamma_zero_criterion_counterexample`: counterexample showing the
  `\varepsilon_{\gamma=0} = r'^2 / r^2` convergence criterion fails for antipodal vectors.
* `Papers.arxiv_2106_04487.literalCosChangeCoeff`,
  `Papers.arxiv_2106_04487.literalCosChangeCoeff_ne_cosChangeCoeff`,
  `Papers.arxiv_2106_04487.literalTBarCoeff`,
  `Papers.arxiv_2106_04487.literalTBarCoeff_sum_ne_zero`,
  `Papers.arxiv_2106_04487.bernoulliTriangle_self_ne_two_pow_sub_one`,
  `Papers.arxiv_2106_04487.literalL777BellSum`,
  `Papers.arxiv_2106_04487.bell_l777_sign_counterexample`,
  `Papers.arxiv_2106_04487.bell_l851_l857_l861_binomial_counterexamples`,
  `Papers.arxiv_2106_04487.table_two_literal_caption_counterexample`: appendix formula typos
  and Table 2 missing `1 / r` factor.
* `Papers.arxiv_2106_04487.multipoleExpansion_of_analytic_ball_nonvacuous`,
  `Papers.arxiv_2106_04487.fktTreeMVM_error_le_nonvacuous`: constructive joint non-vacuity
  witnesses for Theorem 3.1 (analytic ball) and Algorithm 1 end-to-end error control.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - Table 1 rows 7–8 (lines 1185–1186, `e^{-1/r}` rank 4, `e^{-1/r^2}` rank 2 across `d = 3..9`):
    `not_hasRadialRankAtMost_exp_inv`, `not_hasRadialRankAtMost_exp_inv_sq`.
  - Table 1 caption bound `\lfloor (P + k - 2)/2 \rfloor` (line 1191):
    `not_hasRadialRankAtMost_caption_bound`.
  - Eq. (7) (`\label{eq:kdef}`, line 337) & Lemma 4.1 (`\label{lem:error}`, Eq. (9), lines 360–380):
    `literalKdefTerm_missing_const`, `literal_lem_error_counterexample_prob`,
    `literal_lem_error_counterexample_area`.
  - Section A.2 `\varepsilon_{\gamma=0}` criterion (lines 928, 973):
    `eps_gamma_zero_criterion_counterexample`.
  - Section A.2 `\mathcal{A}_{ki}` formula (line 914): `literalCosChangeCoeff_ne_cosChangeCoeff`.
  - Section A.2 `\overline{\mathcal{T}}` formula (line 1048): `literalTBarCoeff_sum_ne_zero`.
  - Lemma A.1 diagonal entry `2^m - 1` (line 688): `bernoulliTriangle_self_ne_two_pow_sub_one`.
  - Lemma A.2 sign typo (line 777) and binomial typos (lines 851, 857, 861):
    `bell_l777_sign_counterexample`, `bell_l851_l857_l861_binomial_counterexamples`.
  - Table 2 caption formula (lines 1205, 1220, 1229): `table_two_literal_caption_counterexample`.
-/

public section

open Finset
open scoped RealInnerProductSpace Nat Topology

namespace Papers.arxiv_2106_04487

section RadialRankCounterexamples

/-- **Vandermonde radial-rank lower bound**: if `k ≤ p`, `R < (p - k) / 2 + 1`, and the even-step
target factors `r ↦ radialGegenbauerRFactor K d k (k + 2 * s) r` are linearly independent on
`Set.Ioi (0 : ℝ)`, then `K` cannot have separable radial rank at most `R` at `(d, p, k)`. -/
theorem not_hasRadialRankAtMost_of_rFactor_linearIndependent
    {K : ℝ → ℝ} {d p k R : ℕ} (hkp : k ≤ p) (hR : R < (p - k) / 2 + 1)
    (hli : ∀ u : Fin ((p - k) / 2 + 1) → ℝ,
      (∀ r > 0, ∑ s : Fin ((p - k) / 2 + 1),
        u s * radialGegenbauerRFactor K d k (k + 2 * s.1) r = 0) → u = 0) :
    ¬ HasRadialRankAtMost K d p k R := by
  intro hrank
  rcases (hasRadialRankAtMost_def K d p k R).mp hrank with ⟨F, G, hFG⟩
  let M : ℕ := (p - k) / 2 + 1
  let evalG : (Fin M → ℝ) →ₗ[ℝ] (Fin R → ℝ) :=
    { toFun := fun w i ↦ ∑ a : Fin M, w a * G i ((a.1 : ℝ) + 1)
      map_add' := fun x y ↦ by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Fin R → ℝ) < Module.finrank ℝ (Fin M → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact hR
  obtain ⟨w, hw_ker, hw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := evalG) hfin)
  have heval : ∀ i : Fin R, ∑ a : Fin M, w a * G i ((a.1 : ℝ) + 1) = 0 := fun i ↦ by
    simpa [evalG] using congrFun (LinearMap.mem_ker.mp hw_ker) i
  have hlin : ∀ r > 0, ∑ s : Fin M,
      (∑ a : Fin M, w a * ((a.1 : ℝ) + 1) ^ (k + 2 * s.1)) *
        radialGegenbauerRFactor K d k (k + 2 * s.1) r = 0 := by
    intro r hr
    calc
      ∑ s : Fin M, (∑ a : Fin M, w a * ((a.1 : ℝ) + 1) ^ (k + 2 * s.1)) *
            radialGegenbauerRFactor K d k (k + 2 * s.1) r
        = ∑ s : Fin M, ∑ a : Fin M,
            w a * (((a.1 : ℝ) + 1) ^ (k + 2 * s.1) *
              radialGegenbauerRFactor K d k (k + 2 * s.1) r) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : Fin M, w a * ∑ s : Fin M,
            ((a.1 : ℝ) + 1) ^ (k + 2 * s.1) *
              radialGegenbauerRFactor K d k (k + 2 * s.1) r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin M, w a * radialGegenbauerPartial K d p k ((a.1 : ℝ) + 1) r :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [radialGegenbauerPartial_eq_sum_even K d hkp ((a.1 : ℝ) + 1) r]
      _ = ∑ a : Fin M, w a * ∑ i : Fin R, F i r * G i ((a.1 : ℝ) + 1) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hFG ((a.1 : ℝ) + 1) r hr]
      _ = ∑ i : Fin R, F i r * ∑ a : Fin M, w a * G i ((a.1 : ℝ) + 1) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [heval i, mul_zero]
  have hvan := hli (fun s ↦ ∑ a : Fin M, w a * ((a.1 : ℝ) + 1) ^ (k + 2 * s.1)) hlin
  have hpow_zero : ∀ s : Fin M,
      ∑ a : Fin M, (w a * ((a.1 : ℝ) + 1) ^ k) * (((a.1 : ℝ) + 1) ^ 2) ^ s.1 = 0 := by
    intro s
    have hs : ∑ a : Fin M, w a * ((a.1 : ℝ) + 1) ^ (k + 2 * s.1) = 0 := congrFun hvan s
    rw [← hs]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_add, pow_mul]; ring
  have hinj : Function.Injective (fun a : Fin M ↦ ((a.1 : ℝ) + 1) ^ 2) := by
    intro a b hab
    have ha : (0 : ℝ) < (a.1 : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b.1 : ℝ) + 1 := by positivity
    have heq : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := by nlinarith
    exact Fin.ext (by exact_mod_cast add_right_cancel heq)
  have hv_zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hpow_zero
  apply hw_ne
  ext a
  have ha0 := congrFun hv_zero a
  have hpos : ((a.1 : ℝ) + 1) ^ k ≠ 0 := by positivity
  exact (mul_eq_zero.mp ha0).resolve_right hpos

/-- Nonvanishing of the diagonal transfer coefficient `tBarCoeff d 0 (2 * s) (2 * s)` for `d ≥ 3`
and `1 ≤ s`. -/
theorem tBarCoeff_diag_ne_zero {d : ℕ} (hd : 3 ≤ d) {s : ℕ} (hs : 1 ≤ s) :
    tBarCoeff d 0 (2 * s) (2 * s) ≠ 0 := by
  rw [tBarCoeff_def]
  have hcond : 0 ≤ 2 * s ∧ (2 * s - 0) % 2 = 0 ∧ 1 ≤ 2 * s ∧ 2 * s ≤ 2 * s := by omega
  simp only [hcond, and_self, ↓reduceIte, show max ((2 * s + 0) / 2) (2 * s) = 2 * s by omega,
    Finset.Icc_self, Finset.sum_singleton, show 2 * (2 * s) - 2 * s = 2 * s by omega,
    Nat.choose_self, Nat.cast_one]
  have hcos : 0 < cosChangeCoeff d 0 (2 * s) := by
    rw [cosChangeCoeff_def]
    simp only [Nat.zero_le, Nat.sub_zero, Nat.mul_mod_right, true_and, ↓reduceIte,
      Nat.cast_zero, add_zero, show 2 * s / 2 = s by omega]
    have hα : 0 < alphaOfDim d := alphaOfDim_pos hd
    have hr := risingFactorialReal_pos hα (s + 1)
    positivity
  have hbell : bellSqrtCoeff (2 * s) (2 * s) ≠ 0 := by
    rw [bellSqrtCoeff_def]
    have hb : 1 ≤ 2 * s ∧ 2 * s ≤ 2 * s := by omega
    simp only [hb, and_self, ↓reduceIte, Nat.sub_self, oddDoubleFactorial_zero,
      show 2 * (2 * s) - 2 * s - 1 = 2 * s - 1 by omega, Nat.choose_self, Nat.cast_one]
    positivity
  have hpow : (-2 : ℝ) ^ (2 * s) ≠ 0 := by positivity
  have hfac : ((2 * s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  positivity

private lemma poly_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma linearIndependent_eval_inv_of_natDegree_strictMono {N : ℕ}
    (Q : Fin N → Polynomial ℝ) (hdeg : StrictMono (fun i ↦ (Q i).natDegree))
    (hne : ∀ i, Q i ≠ 0) :
    ∀ u : Fin N → ℝ, (∀ r > 0, ∑ i : Fin N, u i * (Q i).eval r⁻¹ = 0) → u = 0 := by
  intro u hsum
  let R : Polynomial ℝ := ∑ i : Fin N, Polynomial.C (u i) * Q i
  have hR_eval : ∀ x : ℝ, 0 < x → R.eval x = 0 := by
    intro x hx
    have hr := hsum x⁻¹ (inv_pos.mpr hx)
    rw [inv_inv] at hr
    dsimp only [R]
    rw [Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_mul, Polynomial.eval_C] using hr
  have hR_zero : R = 0 := by
    by_contra hR0
    obtain ⟨x, hx_pos, hx_not⟩ := (Set.Ioi_infinite 0).exists_notMem_finset R.roots.toFinset
    exact hx_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr (hR_eval x hx_pos)))
  by_contra hu_ne
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ u i ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin N := S.max' hS_ne
  have hi₀_ne : u i₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hcoef : R.coeff (Q i₀).natDegree = 0 := by rw [hR_zero, Polynomial.coeff_zero]
  dsimp only [R] at hcoef
  rw [poly_coeff_sum, Finset.sum_eq_single i₀] at hcoef
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree] at hcoef
    exact (mul_eq_zero.mp hcoef).elim hi₀_ne (Polynomial.leadingCoeff_ne_zero.mpr (hne i₀))
  · intro i _ hii₀
    by_cases hi : u i = 0
    · simp [hi]
    · have hlt : i < i₀ :=
        lt_of_le_of_ne (S.le_max' i (Finset.mem_filter.mpr ⟨mem_univ i, hi⟩)) hii₀
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg hlt), mul_zero]
  · intro hi₀_not; exact absurd (Finset.mem_univ i₀) hi₀_not

private lemma not_hasRadialRankAtMost_expInv_aux
    {K E : ℝ → ℝ} (P : ℕ → Polynomial ℝ) (c : ℕ → ℝ)
    {d p R D : ℕ} (hd : 3 ≤ d) (hR : R < p / 2 + 1) (hD : 2 ≤ D)
    (hE : ∀ r > 0, E r ≠ 0) (hK0 : ∀ r > 0, K r = E r)
    (hiter : ∀ m : ℕ, ∀ r > 0, iteratedDeriv m K r = (P m).eval r⁻¹ * E r)
    (hP : ∀ m : ℕ, (P m).natDegree ≤ D * m ∧ (P m).coeff (D * m) = c m)
    (hc : ∀ s : ℕ, 1 ≤ s → c (2 * s) ≠ 0) :
    ¬ HasRadialRankAtMost K d p 0 R := by
  let Q : ℕ → Polynomial ℝ := fun s ↦
    if s = 0 then 1
    else ∑ m ∈ Finset.Icc 1 (2 * s),
      Polynomial.C (tBarCoeff d 0 (2 * s) m) * Polynomial.X ^ (2 * s - m) * P m
  have hQ_deg_coeff : ∀ s : ℕ,
      (Q s).natDegree = 2 * D * s ∧ (Q s).coeff (2 * D * s) ≠ 0 := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [Q]
    · have hQ_eq : Q s = ∑ m ∈ Finset.Icc 1 (2 * s),
          Polynomial.C (tBarCoeff d 0 (2 * s) m) * Polynomial.X ^ (2 * s - m) * P m :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hs0
      have hterm_deg : ∀ m ∈ Finset.Icc 1 (2 * s),
          (Polynomial.C (tBarCoeff d 0 (2 * s) m) * Polynomial.X ^ (2 * s - m) *
            P m).natDegree ≤ 2 * D * s := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have h1 : (Polynomial.C (tBarCoeff d 0 (2 * s) m) * Polynomial.X ^ (2 * s - m)).natDegree ≤
            2 * s - m := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h2 := (hP m).1
        have hle : (Polynomial.C (tBarCoeff d 0 (2 * s) m) * Polynomial.X ^ (2 * s - m) *
            P m).natDegree ≤ (2 * s - m) + D * m :=
          (Polynomial.natDegree_mul_le).trans (add_le_add h1 h2)
        have hdm : (2 * s - m) + D * m ≤ 2 * D * s := by
          calc (2 * s - m) + D * m
              ≤ D * (2 * s - m) + D * m := by
                gcongr; exact Nat.le_mul_of_pos_left _ (by omega)
            _ = D * ((2 * s - m) + m) := by rw [← mul_add]
            _ = 2 * D * s := by rw [Nat.sub_add_cancel hm.2]; ring
        exact hle.trans hdm
      have hdeg_le : (Q s).natDegree ≤ 2 * D * s := by
        rw [hQ_eq]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
      have hcoef : (Q s).coeff (2 * D * s) = tBarCoeff d 0 (2 * s) (2 * s) * c (2 * s) := by
        rw [hQ_eq, poly_coeff_sum, Finset.sum_eq_single (2 * s)]
        · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul,
            show 2 * D * s = D * (2 * s) by ring]
          rw [(hP (2 * s)).2]
        · intro m hm hne
          rw [Finset.mem_Icc] at hm
          have h1 : (Polynomial.C (tBarCoeff d 0 (2 * s) m) *
              Polynomial.X ^ (2 * s - m)).natDegree ≤ 2 * s - m :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have h2 := (hP m).1
          have hlt : (Polynomial.C (tBarCoeff d 0 (2 * s) m) *
              Polynomial.X ^ (2 * s - m) * P m).natDegree < 2 * D * s := by
            have hle := (Polynomial.natDegree_mul_le).trans (add_le_add h1 h2)
            have h1lt : 2 * s - m < D * (2 * s - m) := lt_mul_of_one_lt_left (by omega) (by omega)
            have hdm : (2 * s - m) + D * m < 2 * D * s := by
              calc (2 * s - m) + D * m
                  < D * (2 * s - m) + D * m := by omega
                _ = D * ((2 * s - m) + m) := by rw [← mul_add]
                _ = 2 * D * s := by rw [Nat.sub_add_cancel hm.2]; ring
            exact lt_of_le_of_lt hle hdm
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      have hcoef_ne : (Q s).coeff (2 * D * s) ≠ 0 := by
        rw [hcoef]
        exact mul_ne_zero (tBarCoeff_diag_ne_zero hd (by omega)) (hc s (by omega))
      exact ⟨le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoef_ne), hcoef_ne⟩
  have hQ_ne : ∀ i : Fin (p / 2 + 1), Q i.1 ≠ 0 := fun i h0 ↦
    (hQ_deg_coeff i.1).2 (by rw [h0, Polynomial.coeff_zero])
  have hQ_strict : StrictMono (fun i : Fin (p / 2 + 1) ↦ (Q i.1).natDegree) := by
    intro a b hab
    dsimp only
    rw [(hQ_deg_coeff a.1).1, (hQ_deg_coeff b.1).1]
    exact Nat.mul_lt_mul_of_pos_left hab (by omega)
  refine not_hasRadialRankAtMost_of_rFactor_linearIndependent (Nat.zero_le p)
    (by simpa using hR) ?_
  intro u hu
  have hu' : ∀ r > 0, ∑ s : Fin (p / 2 + 1), u s * (Q s.1).eval r⁻¹ = 0 := by
    intro r hr
    have hsum_r := hu r hr
    have hfactor : ∀ s : Fin (p / 2 + 1), radialGegenbauerRFactor K d 0 (0 + 2 * s.1) r =
        (Q s.1).eval r⁻¹ * E r := by
      intro s
      rw [Nat.zero_add, radialGegenbauerRFactor_def]
      rcases eq_or_ne s.1 0 with hs0 | hs0
      · simp [hs0, Q, hK0 r hr]
      · have h2s : 2 * s.1 ≠ 0 := by omega
        simp only [h2s, ↓reduceIte]
        have hQ_eq : Q s.1 = ∑ m ∈ Finset.Icc 1 (2 * s.1),
            Polynomial.C (tBarCoeff d 0 (2 * s.1) m) * Polynomial.X ^ (2 * s.1 - m) * P m :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hs0
        rw [hQ_eq, Polynomial.eval_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        rw [hiter m r hr]
        have hzpow : r ^ ((m : ℤ) - (2 * s.1 : ℕ)) = (r⁻¹) ^ (2 * s.1 - m) := by
          rw [show (m : ℤ) - (2 * s.1 : ℕ) = -((2 * s.1 - m : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast, inv_pow]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hzpow]
        ring
    have hmul : (∑ s : Fin (p / 2 + 1), u s * (Q s.1).eval r⁻¹) * E r = 0 := by
      calc (∑ s : Fin (p / 2 + 1), u s * (Q s.1).eval r⁻¹) * E r
          = ∑ s : Fin (p / 2 + 1), u s * ((Q s.1).eval r⁻¹ * E r) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ s : Fin (p / 2 + 1), u s * radialGegenbauerRFactor K d 0 (0 + 2 * s.1) r := by
            exact Finset.sum_congr rfl fun s _ ↦ by rw [hfactor s]
        _ = 0 := hsum_r
    exact (mul_eq_zero.mp hmul).resolve_right (hE r hr)
  exact linearIndependent_eval_inv_of_natDegree_strictMono
    (fun i : Fin (p / 2 + 1) ↦ Q i.1) hQ_strict hQ_ne u hu'

private noncomputable def expInvPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.X ^ 2 * (expInvPoly m - (expInvPoly m).derivative)

private lemma expInvPoly_deg_coeff (m : ℕ) :
    (expInvPoly m).natDegree ≤ 2 * m ∧ (expInvPoly m).coeff (2 * m) = 1 := by
  induction m with
  | zero => simp [expInvPoly]
  | succ m ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    let D : Polynomial ℝ := expInvPoly m - (expInvPoly m).derivative
    have hderiv_deg : (expInvPoly m).derivative.natDegree ≤ 2 * m :=
      le_trans (Polynomial.natDegree_derivative_le _) (by omega)
    have hderiv_coeff : (expInvPoly m).derivative.coeff (2 * m) = 0 := by
      rcases eq_or_ne (expInvPoly m).natDegree 0 with hz | hnz
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C,
          Polynomial.coeff_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_derivative_lt hnz).trans_le hdeg)
    have hD_deg : D.natDegree ≤ 2 * m :=
      (Polynomial.natDegree_sub_le_of_le hdeg hderiv_deg).trans_eq (max_self _)
    have hD_coeff : D.coeff (2 * m) = 1 := by
      dsimp only [D]
      rw [Polynomial.coeff_sub, hcoeff, hderiv_coeff, sub_zero]
    change (Polynomial.X ^ 2 * D).natDegree ≤ 2 * (m + 1) ∧
      (Polynomial.X ^ 2 * D).coeff (2 * (m + 1)) = 1
    refine ⟨(Polynomial.natDegree_mul_le).trans ?_, ?_⟩
    · simp only [Polynomial.natDegree_X_pow]; omega
    · rw [show 2 * (m + 1) = 2 * m + 2 by omega, Polynomial.coeff_X_pow_mul]
      exact hD_coeff

private lemma iteratedDeriv_exp_neg_inv (m : ℕ) :
    ∀ r > 0, iteratedDeriv m (fun x : ℝ ↦ Real.exp (-x⁻¹)) r =
      (expInvPoly m).eval r⁻¹ * Real.exp (-r⁻¹) := by
  induction m with
  | zero => intro r _; simp [expInvPoly]
  | succ m ih =>
    intro r hr
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv m (fun x : ℝ ↦ Real.exp (-x⁻¹)) =ᶠ[𝓝 r]
        fun x : ℝ ↦ (expInvPoly m).eval x⁻¹ * Real.exp (-x⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun x hx ↦ ih x hx
    rw [hcongr.deriv_eq]
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hpoly : HasDerivAt (fun x : ℝ ↦ (expInvPoly m).eval x⁻¹)
        ((expInvPoly m).derivative.eval r⁻¹ * (-(r ^ 2)⁻¹)) r := by
      simpa [Function.comp_def] using ((expInvPoly m).hasDerivAt r⁻¹).comp r hinv
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x⁻¹))
        (Real.exp (-r⁻¹) * -(-(r ^ 2)⁻¹)) r := hinv.neg.exp
    rw [show (fun x : ℝ ↦ (expInvPoly m).eval x⁻¹ * Real.exp (-x⁻¹)) =
        (fun x ↦ (expInvPoly m).eval x⁻¹) * (fun x ↦ Real.exp (-x⁻¹)) from rfl,
      (hpoly.mul hexp).deriv]
    simp only [expInvPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, inv_pow]
    ring

/-- **Table 1 row 7 refutation**: `K(r) = e^{-1/r}` does not have separable radial rank `4` at
`p = 8, k = 0` in any dimension `d ≥ 3` (its actual rank is `⌊(8 - 0 + 2)/2⌋ = 5 > 4`). -/
theorem not_hasRadialRankAtMost_exp_inv (d : ℕ) (hd : 3 ≤ d) :
    ¬ HasRadialRankAtMost (fun r ↦ Real.exp (-r⁻¹)) d 8 0 4 :=
  not_hasRadialRankAtMost_expInv_aux expInvPoly (fun _ ↦ 1) hd (by omega) (by omega)
    (fun r _ ↦ Real.exp_ne_zero _) (fun _ _ ↦ rfl)
    iteratedDeriv_exp_neg_inv expInvPoly_deg_coeff (fun _ _ ↦ one_ne_zero)

private noncomputable def expInvSqPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.C 2 * Polynomial.X ^ 3 * expInvSqPoly m -
      Polynomial.X ^ 2 * (expInvSqPoly m).derivative

private lemma expInvSqPoly_deg_coeff (m : ℕ) :
    (expInvSqPoly m).natDegree ≤ 3 * m ∧ (expInvSqPoly m).coeff (3 * m) = (2 : ℝ) ^ m := by
  induction m with
  | zero => simp [expInvSqPoly]
  | succ m ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    let A : Polynomial ℝ := Polynomial.C 2 * Polynomial.X ^ 3 * expInvSqPoly m
    let B : Polynomial ℝ := Polynomial.X ^ 2 * (expInvSqPoly m).derivative
    have hA_deg : A.natDegree ≤ 3 * (m + 1) := by
      dsimp only [A]
      have h1 : (Polynomial.C (2 : ℝ) * Polynomial.X ^ 3).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hB_deg : B.natDegree ≤ 3 * m + 2 := by
      dsimp only [B]
      have h1 : (expInvSqPoly m).derivative.natDegree ≤ 3 * m :=
        le_trans (Polynomial.natDegree_derivative_le _) (by omega)
      exact (Polynomial.natDegree_mul_le).trans (by simp only [Polynomial.natDegree_X_pow]; omega)
    have hB_coeff : B.coeff (3 * (m + 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hA_coeff : A.coeff (3 * (m + 1)) = (2 : ℝ) ^ (m + 1) := by
      dsimp only [A]
      rw [mul_assoc, Polynomial.coeff_C_mul, show 3 * (m + 1) = 3 * m + 3 by omega,
        Polynomial.coeff_X_pow_mul, hcoeff, pow_succ']
    change (A - B).natDegree ≤ 3 * (m + 1) ∧ (A - B).coeff (3 * (m + 1)) = (2 : ℝ) ^ (m + 1)
    refine ⟨(Polynomial.natDegree_sub_le_of_le hA_deg (by omega)).trans_eq (max_self _), ?_⟩
    rw [Polynomial.coeff_sub, hA_coeff, hB_coeff, sub_zero]

private lemma iteratedDeriv_exp_neg_inv_sq (m : ℕ) :
    ∀ r > 0, iteratedDeriv m (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹)) r =
      (expInvSqPoly m).eval r⁻¹ * Real.exp (-(r ^ 2)⁻¹) := by
  induction m with
  | zero => intro r _; simp [expInvSqPoly]
  | succ m ih =>
    intro r hr
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv m (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹)) =ᶠ[𝓝 r]
        fun x : ℝ ↦ (expInvSqPoly m).eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun x hx ↦ ih x hx
    rw [hcongr.deriv_eq]
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hinv_sq : HasDerivAt (fun x : ℝ ↦ -((x ^ 2)⁻¹))
        (-(-(↑2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
      ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).fun_neg
    have hpoly : HasDerivAt (fun x : ℝ ↦ (expInvSqPoly m).eval x⁻¹)
        ((expInvSqPoly m).derivative.eval r⁻¹ * (-(r ^ 2)⁻¹)) r := by
      simpa [Function.comp_def] using ((expInvSqPoly m).hasDerivAt r⁻¹).comp r hinv
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹))
        (Real.exp (-(r ^ 2)⁻¹) * -(-(↑2 * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r := hinv_sq.exp
    rw [show (fun x : ℝ ↦ (expInvSqPoly m).eval x⁻¹ * Real.exp (-(x ^ 2)⁻¹)) =
        (fun x ↦ (expInvSqPoly m).eval x⁻¹) * (fun x ↦ Real.exp (-(x ^ 2)⁻¹)) from rfl,
      (hpoly.mul hexp).deriv]
    simp only [expInvSqPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.add_one_sub_one, pow_one]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
    ring

/-- **Table 1 row 8 refutation**: `K(r) = e^{-1/r^2}` does not have separable radial rank `2` at
`p = 4, k = 0` in any dimension `d ≥ 3` (its actual rank is `⌊(4 - 0 + 2)/2⌋ = 3 > 2`). -/
theorem not_hasRadialRankAtMost_exp_inv_sq (d : ℕ) (hd : 3 ≤ d) :
    ¬ HasRadialRankAtMost (fun r ↦ Real.exp (-(r ^ 2)⁻¹)) d 4 0 2 :=
  not_hasRadialRankAtMost_expInv_aux expInvSqPoly (fun m ↦ (2 : ℝ) ^ m) hd (by omega) (by omega)
    (fun r _ ↦ Real.exp_ne_zero _) (fun _ _ ↦ rfl)
    iteratedDeriv_exp_neg_inv_sq expInvSqPoly_deg_coeff (fun _ _ ↦ by positivity)

private noncomputable def expNegSqPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => (expNegSqPoly m).derivative - Polynomial.C 2 * Polynomial.X * expNegSqPoly m

private lemma iteratedDeriv_exp_neg_sq (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ Real.exp (-(x ^ 2))) r =
      (expNegSqPoly m).eval r * Real.exp (-(r ^ 2)) := by
  induction m generalizing r with
  | zero => simp [expNegSqPoly]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ ↦ Real.exp (-(x ^ 2))) =
        fun x : ℝ ↦ (expNegSqPoly m).eval x * Real.exp (-(x ^ 2)) := funext ih
    rw [hfun]
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)))
        (Real.exp (-(r ^ 2)) * (-(2 * r ^ 1))) r := ((hasDerivAt_pow 2 r).neg).exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ (expNegSqPoly m).eval x)
        ((expNegSqPoly m).derivative.eval r) r := (expNegSqPoly m).hasDerivAt r
    rw [show (fun x : ℝ ↦ (expNegSqPoly m).eval x * Real.exp (-(x ^ 2))) =
        (fun x ↦ (expNegSqPoly m).eval x) * (fun x ↦ Real.exp (-(x ^ 2))) from rfl,
      (hpoly.mul hexp).deriv]
    simp only [expNegSqPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_one]
    ring

private lemma cosChangeCoeff_three_zero (i : ℕ) :
    (i = 0 → cosChangeCoeff 3 0 0 = 1) ∧
    (i = 2 → cosChangeCoeff 3 0 2 = 1 / 3) ∧
    (i = 4 → cosChangeCoeff 3 0 4 = 1 / 5) ∧
    (i = 6 → cosChangeCoeff 3 0 6 = 1 / 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro rfl <;>
    simp [cosChangeCoeff_def, alphaOfDim_def, risingFactorialReal_succ] <;> norm_num

private lemma tBarCoeff_three_zero_two :
    tBarCoeff 3 0 2 1 = 1 / 3 ∧ tBarCoeff 3 0 2 2 = 1 / 6 := by
  have hcos0 := (cosChangeCoeff_three_zero 0).1 rfl
  have hcos2 := (cosChangeCoeff_three_zero 2).2.1 rfl
  constructor <;>
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hcos0, hcos2] <;> norm_num

private lemma tBarCoeff_three_zero_four :
    tBarCoeff 3 0 4 1 = 0 ∧ tBarCoeff 3 0 4 2 = 0 ∧
    tBarCoeff 3 0 4 3 = 1 / 30 ∧ tBarCoeff 3 0 4 4 = 1 / 120 := by
  have hcos0 := (cosChangeCoeff_three_zero 0).1 rfl
  have hcos2 := (cosChangeCoeff_three_zero 2).2.1 rfl
  have hcos4 := (cosChangeCoeff_three_zero 4).2.2.1 rfl
  have hc42 : Nat.choose 4 2 = 6 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hcos0, hcos2, hcos4, hc42] <;> norm_num

/-- **Table 1 caption bound refutation**: the literal caption formula
`\lfloor (P + k - 2)/2 \rfloor` fails for `K(r) = e^{-r^2}` at `d = 3, p = 4, k = 0`
(`(4 + 0 - 2)/2 = 1 < 3`). -/
theorem not_hasRadialRankAtMost_caption_bound :
    ¬ HasRadialRankAtMost (fun r ↦ Real.exp (-(r ^ 2))) 3 4 0 ((4 + 0 - 2) / 2) := by
  let K₃ : ℝ → ℝ := fun r ↦ Real.exp (-(r ^ 2))
  refine not_hasRadialRankAtMost_of_rFactor_linearIndependent (by omega) (by omega) ?_
  intro u hu
  have hr0 : ∀ r > 0, radialGegenbauerRFactor K₃ 3 0 0 r = Real.exp (-(r ^ 2)) := fun r _ ↦ by
    simp [radialGegenbauerRFactor_def, K₃]
  have hr2 : ∀ r > 0, radialGegenbauerRFactor K₃ 3 0 2 r =
      ((2 / 3 : ℝ) * r ^ 2 - 1) * Real.exp (-(r ^ 2)) := by
    intro r hr
    rw [radialGegenbauerRFactor_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [iteratedDeriv_exp_neg_sq 1 r, iteratedDeriv_exp_neg_sq 2 r,
      tBarCoeff_three_zero_two.1, tBarCoeff_three_zero_two.2]
    have h1 : (expNegSqPoly 1).eval r = -2 * r := by simp [expNegSqPoly]
    have h2 : (expNegSqPoly 2).eval r = 4 * r ^ 2 - 2 := by simp [expNegSqPoly]; ring
    rw [h1, h2, show ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = -1 by rfl,
      show ((1 + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 0 by rfl, zpow_neg_one, zpow_zero]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
    ring
  have hr4 : ∀ r > 0, radialGegenbauerRFactor K₃ 3 0 4 r =
      ((2 / 15 : ℝ) * r ^ 4 - (2 / 3 : ℝ) * r ^ 2 + 1 / 2) * Real.exp (-(r ^ 2)) := by
    intro r hr
    rw [radialGegenbauerRFactor_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [tBarCoeff_three_zero_four.1, tBarCoeff_three_zero_four.2.1,
      tBarCoeff_three_zero_four.2.2.1, tBarCoeff_three_zero_four.2.2.2,
      iteratedDeriv_exp_neg_sq 3 r, iteratedDeriv_exp_neg_sq 4 r]
    have h3 : (expNegSqPoly 3).eval r = -8 * r ^ 3 + 12 * r := by simp [expNegSqPoly]; ring
    have h4 : (expNegSqPoly 4).eval r = 16 * r ^ 4 - 48 * r ^ 2 + 12 := by
      simp [expNegSqPoly]; ring
    rw [h3, h4, show ((2 + 1 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = -1 by rfl,
      show ((3 + 1 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = 0 by rfl, zpow_neg_one, zpow_zero]
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
    ring
  have heval : ∀ r > 0,
      u 0 + u 1 * ((2 / 3 : ℝ) * r ^ 2 - 1) +
        u 2 * ((2 / 15 : ℝ) * r ^ 4 - (2 / 3 : ℝ) * r ^ 2 + 1 / 2) = 0 := by
    intro r hr
    have h := hu r hr
    rw [Fin.sum_univ_three] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, mul_zero, mul_one,
      Nat.reduceMul] at h
    rw [hr0 r hr, hr2 r hr, hr4 r hr] at h
    have hexp : Real.exp (-(r ^ 2)) ≠ 0 := Real.exp_ne_zero _
    have hmul : (u 0 + u 1 * ((2 / 3 : ℝ) * r ^ 2 - 1) +
        u 2 * ((2 / 15 : ℝ) * r ^ 4 - (2 / 3 : ℝ) * r ^ 2 + 1 / 2)) *
          Real.exp (-(r ^ 2)) = 0 := by
      rw [← h]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hexp
  have e1 := heval 1 (by norm_num)
  have e2 := heval 2 (by norm_num)
  have e3 := heval 3 (by norm_num)
  norm_num at e1 e2 e3
  have hu0 : u 0 = 0 := by linarith
  have hu1 : u 1 = 0 := by linarith
  have hu2 : u 2 = 0 := by linarith
  ext s
  fin_cases s <;> simp [hu0, hu1, hu2]

end RadialRankCounterexamples

section TruncationErrorCounterexamples

/-- **Eq. (7) `m = 1` lower index omission**: `literalKdefTerm` vanishes at `(k, j) = (0, 0)`,
whereas `K(1) = 1 ≠ 0` for `K(r) = r⁻¹`. -/
theorem literalKdefTerm_missing_const :
    literalKdefTerm (fun r : ℝ ↦ r⁻¹) 3 0 0 1 1 = 0 ∧ (fun r : ℝ ↦ r⁻¹) 1 = 1 := by
  rw [literalKdefTerm_def]
  simp

private lemma coulomb_geom_setup :
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    v ≠ 0 ∧ ‖u‖ = 1 / 2 ∧ ‖v‖ = 1 ∧ ‖u - v‖ = 1 / 2 ∧
      (if ‖u‖ = 0 then (0 : ℝ) else ⟪u, v⟫ / (‖u‖ * ‖v‖)) = 1 := by
  intro u v
  have hu_norm : ‖u‖ = 1 / 2 := by
    simp only [u, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hv_norm : ‖v‖ = 1 := by simp only [v, PiLp.norm_single, norm_one]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have huv_sub : u - v = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp [u, v]; norm_num
  have huv_norm : ‖u - v‖ = 1 / 2 := by
    rw [huv_sub, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hcos : (if ‖u‖ = 0 then (0 : ℝ) else ⟪u, v⟫ / (‖u‖ * ‖v‖)) = 1 := by
    rw [hu_norm, hv_norm]
    simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hinner : ⟪u, v⟫ = 1 / 2 := by simp [u, v, EuclideanSpace.inner_single_left]
    rw [hinner]; norm_num
  exact ⟨hv_ne, hu_norm, hv_norm, huv_norm, hcos⟩

/-- **Lemma 4.1 (`\label{lem:error}`) counterexample in probability normalization**: at `d = 3`,
`K(r) = r⁻¹`, `p = 0`, `u = e₀ / 2`, `v = e₀`, the true truncation error is `1`, while the literal
spherical-harmonic tail sum bound is at most `1 / 3 < 1`. -/
theorem literal_lem_error_counterexample_prob :
    let K : ℝ → ℝ := fun r ↦ r⁻¹
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    |K ‖u - v‖ - fktTruncatedKernel K (by omega) 0 u v| = 1 ∧
    (∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialHarmonicTerm K 3 k (max (0 + 1) k + m) ‖u‖ ‖v‖|) ≤ 1 / 3 ∧
    (∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialHarmonicTerm K 3 k (max (0 + 1) k + m) ‖u‖ ‖v‖|) <
        |K ‖u - v‖ - fktTruncatedKernel K (by omega) 0 u v| := by
  intro K u v
  obtain ⟨hv_ne, hu_norm, hv_norm, huv_norm, hcos⟩ := coulomb_geom_setup
  have herr : |K ‖u - v‖ - fktTruncatedKernel K (by omega) 0 u v| = 1 := by
    have hfkt := fktTruncatedKernel_eq_gegenbauer K (by omega) 0 u v hv_ne
    dsimp only at hfkt
    rw [hfkt, Finset.range_one, Finset.sum_singleton, gegenbauerEval_zero, one_mul,
      hu_norm, hv_norm, radialGegenbauerPartial_inv_three le_rfl (1 / 2) one_pos, huv_norm]
    norm_num [K]
  have hterm_eq : ∀ k : ℕ,
      ((k + 3 - 3).choose k : ℝ) *
        |∑' m : ℕ, radialHarmonicTerm K 3 k (max (0 + 1) k + m) ‖u‖ ‖v‖| =
      if k = 0 then 0 else (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [show k + 3 - 3 = k by omega, Nat.choose_self, Nat.cast_one, one_mul, hu_norm, hv_norm]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hzero : (fun m : ℕ ↦ radialHarmonicTerm K 3 0 (max (0 + 1) 0 + m) (1 / 2) 1) =
          fun _ ↦ 0 := by
        ext m
        rw [radialHarmonicTerm_eq_additionNormConst_mul,
          radialGegenbauerTerm_inv_three 0 (max (0 + 1) 0 + m) (1 / 2) one_pos]
        simp
      rw [hzero, tsum_zero, abs_zero]; simp
    · have hsingle : ∑' m : ℕ, radialHarmonicTerm K 3 k (max (0 + 1) k + m) (1 / 2) 1 =
          additionNormConst 3 k * ((1 / 2 : ℝ) ^ k / (1 : ℝ) ^ (k + 1)) := by
        have hmax : max (0 + 1) k = k := by omega
        rw [hmax, tsum_eq_single 0]
        · rw [add_zero, radialHarmonicTerm_eq_additionNormConst_mul,
            radialGegenbauerTerm_inv_three k k (1 / 2) one_pos]
          simp
        · intro m hm
          rw [radialHarmonicTerm_eq_additionNormConst_mul,
            radialGegenbauerTerm_inv_three k (k + m) (1 / 2) one_pos,
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : m = 0) hm), mul_zero]
      rw [hsingle, one_pow, div_one, additionNormConst_def, show k + 3 - 3 = k by omega,
        Nat.choose_self, Nat.cast_one, harmonicDim_three, abs_of_nonneg (by positivity),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
      push_cast; ring
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k
  have hg_sum : HasSum g (1 / 3 : ℝ) := by
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) (1 / 3 : ℝ) := by
      have h0 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((1 / 3 : ℝ) * (1 / 2 : ℝ))
      convert h0 using 1
      · ext k; rw [pow_succ']; ring
      · norm_num
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g, ↓reduceIte, sub_zero]
    refine hgeom.congr_fun fun k ↦ ?_
    simp
  have hle_g : ∀ k : ℕ,
      (if k = 0 then (0 : ℝ) else (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k) ≤ g k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [g]
    · simp only [hk0, ↓reduceIte, g]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      gcongr
      linarith
  have hf_sum : Summable (fun k : ℕ ↦
      if k = 0 then (0 : ℝ) else (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hle_g hg_sum.summable
  have hbd : (∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialHarmonicTerm K 3 k (max (0 + 1) k + m) ‖u‖ ‖v‖|) ≤ 1 / 3 := by
    simp_rw [hterm_eq]
    rw [← hg_sum.tsum_eq]
    exact hf_sum.tsum_le_tsum hle_g hg_sum.summable
  exact ⟨herr, hbd, lt_of_le_of_lt hbd (by linarith [herr])⟩

/-- **Lemma 4.1 (`\label{lem:error}`) counterexample in surface-area normalization**: at `d = 3`,
`K(r) = r⁻¹`, `p = 5`, `u = e₀ / 2`, `v = e₀`, with `Z_k = 4\pi / (2k + 1)`, the literal
`\mathcal{T}` bound is strictly smaller than the actual truncation error `1 / 32`. -/
theorem literal_lem_error_counterexample_area :
    let K : ℝ → ℝ := fun r ↦ r⁻¹
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    ∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, (4 * Real.pi / (2 * (k : ℝ) + 1)) *
        radialGegenbauerTerm K 3 k (max (5 + 1) k + m) ‖u‖ ‖v‖| <
      |K ‖u - v‖ - fktTruncatedKernel K (by omega) 5 u v| := by
  intro K u v
  obtain ⟨hv_ne, hu_norm, hv_norm, huv_norm, hcos⟩ := coulomb_geom_setup
  have herr : |K ‖u - v‖ - fktTruncatedKernel K (by omega) 5 u v| = 1 / 32 := by
    have hfkt := fktTruncatedKernel_eq_gegenbauer K (by omega) 5 u v hv_ne
    dsimp only at hfkt
    rw [hfkt]
    have hsum : (∑ k ∈ Finset.range (5 + 1), gegenbauerEval 3 k
        (if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)) *
        radialGegenbauerPartial K 3 5 k ‖u‖ ‖v‖) =
        ∑ k ∈ Finset.range 6, (1 / 2 : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hcos, gegenbauerEval_one_eq_choose (by omega) k, show k + 3 - 3 = k by omega,
        Nat.choose_self, Nat.cast_one, one_mul, hu_norm, hv_norm,
        radialGegenbauerPartial_inv_three hk_le (1 / 2) one_pos, one_pow, div_one]
    rw [hsum, huv_norm]
    norm_num [K, Finset.sum_range_succ]
  have hterm_eq : ∀ k : ℕ,
      ((k + 3 - 3).choose k : ℝ) *
        |∑' m : ℕ, (4 * Real.pi / (2 * (k : ℝ) + 1)) *
          radialGegenbauerTerm K 3 k (max (5 + 1) k + m) ‖u‖ ‖v‖| =
      if k < 6 then 0 else (4 * Real.pi / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [show k + 3 - 3 = k by omega, Nat.choose_self, Nat.cast_one, one_mul, hu_norm, hv_norm]
    by_cases hk : k < 6
    · have hzero : (fun m : ℕ ↦ (4 * Real.pi / (2 * (k : ℝ) + 1)) *
          radialGegenbauerTerm K 3 k (max (5 + 1) k + m) (1 / 2) 1) = fun _ ↦ 0 := by
        ext m
        rw [radialGegenbauerTerm_inv_three k (max (5 + 1) k + m) (1 / 2) one_pos,
          ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
      rw [hzero, tsum_zero, abs_zero]
      simp [hk]
    · have hsingle : ∑' m : ℕ, (4 * Real.pi / (2 * (k : ℝ) + 1)) *
          radialGegenbauerTerm K 3 k (max (5 + 1) k + m) (1 / 2) 1 =
          (4 * Real.pi / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k := by
        have hmax : max (5 + 1) k = k := by omega
        rw [hmax, tsum_eq_single 0]
        · rw [add_zero, radialGegenbauerTerm_inv_three k k (1 / 2) one_pos]
          simp
        · intro m hm
          rw [radialGegenbauerTerm_inv_three k (k + m) (1 / 2) one_pos,
            ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : m = 0) hm), mul_zero]
      rw [hsingle, abs_of_nonneg (by positivity), ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  let g : ℕ → ℝ := fun k ↦ if k < 6 then 0 else (4 * Real.pi / 13) * (1 / 2 : ℝ) ^ k
  have hg_sum : HasSum g ((4 * Real.pi / 13) * (1 / 32 : ℝ)) := by
    have hgeom : HasSum (fun k : ℕ ↦ (4 * Real.pi / 13) * (1 / 2 : ℝ) ^ (k + 6))
        ((4 * Real.pi / 13) * (1 / 32 : ℝ)) := by
      have h0 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((4 * Real.pi / 13) * (1 / 2 : ℝ) ^ 6)
      convert h0 using 1
      · ext k; rw [pow_add, mul_assoc]; ring
      · ring
    rw [← hasSum_nat_add_iff' 6]
    have hinit : ∑ i ∈ Finset.range 6, g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h
    rw [hinit, sub_zero]
    refine hgeom.congr_fun fun k ↦ ?_
    simp [g, show ¬ k + 6 < 6 by omega]
  have hle_g : ∀ k : ℕ,
      (if k < 6 then (0 : ℝ) else (4 * Real.pi / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k) ≤
        g k := by
    intro k
    by_cases hk : k < 6
    · simp [g, hk]
    · simp only [hk, ↓reduceIte, g]
      have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk
      have hpi : 0 ≤ 4 * Real.pi := by positivity
      gcongr
      linarith
  have hf_sum : Summable (fun k : ℕ ↦
      if k < 6 then (0 : ℝ) else (4 * Real.pi / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hle_g hg_sum.summable
  have hbd : (∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, (4 * Real.pi / (2 * (k : ℝ) + 1)) *
        radialGegenbauerTerm K 3 k (max (5 + 1) k + m) ‖u‖ ‖v‖|) ≤
      (4 * Real.pi / 13) * (1 / 32 : ℝ) := by
    simp_rw [hterm_eq]
    rw [← hg_sum.tsum_eq]
    exact hf_sum.tsum_le_tsum hle_g hg_sum.summable
  have hpi : 4 * Real.pi / 13 < 1 := by linarith [Real.pi_lt_d2]
  rw [herr]
  exact lt_of_le_of_lt hbd (by nlinarith)

end TruncationErrorCounterexamples

section ConvergenceCriterionAndCauchyKernel

/-- Isotropic Cauchy (inverse-quadratic) kernel `K(r) = (1 + r^2)⁻¹`. -/
noncomputable def cauchyKernel (r : ℝ) : ℝ :=
  (1 + r ^ 2)⁻¹

/-- Unfolding equation for `cauchyKernel`. -/
theorem cauchyKernel_def (r : ℝ) : cauchyKernel r = (1 + r ^ 2)⁻¹ := by
  rfl

private noncomputable def cauchyKernelSeries (r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n ↦
    (1 + r ^ 2)⁻¹ * (-(r ^ 2 / (1 + r ^ 2))) ^ n

private lemma cauchyKernel_sqrt_hasFPowerSeriesOnBall (r : ℝ) :
    HasFPowerSeriesOnBall (fun ε : ℝ ↦ cauchyKernel (r * Real.sqrt (1 + ε)))
      (cauchyKernelSeries r) 0 1 := by
  have hden : 0 < 1 + r ^ 2 := by positivity
  have hratio_nonneg : 0 ≤ r ^ 2 / (1 + r ^ 2) := by positivity
  have hratio_lt : r ^ 2 / (1 + r ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  have hr_le : (1 : ENNReal) ≤ (cauchyKernelSeries r).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound (cauchyKernelSeries r) (1 + r ^ 2)⁻¹
      (r := 1) fun n ↦ ?_
    rw [cauchyKernelSeries, FormalMultilinearSeries.ofScalars_norm]
    simp only [NNReal.coe_one, one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
    rw [abs_of_pos (inv_pos.mpr hden), abs_of_nonneg hratio_nonneg]
    exact mul_le_of_le_one_right (inv_pos.mpr hden).le (pow_le_one₀ hratio_nonneg hratio_lt.le)
  refine ⟨hr_le, one_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at hy
  have hy_abs : |y| < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal |y| := by
      simpa using ENNReal.ofReal_le_ofReal hge
    exact absurd (lt_of_le_of_lt h1 hy) (lt_irrefl _)
  have h1y : 0 < 1 + y := by linarith [abs_lt.mp hy_abs]
  have hval : cauchyKernel (r * Real.sqrt (1 + (0 + y))) =
      (1 + r ^ 2)⁻¹ * (1 - (-(r ^ 2 / (1 + r ^ 2)) * y))⁻¹ := by
    rw [zero_add, cauchyKernel_def, mul_pow, Real.sq_sqrt h1y.le]
    have heq : 1 + r ^ 2 * (1 + y) =
        (1 + r ^ 2) * (1 - -(r ^ 2 / (1 + r ^ 2)) * y) := by
      field_simp [hden.ne']
      ring
    rw [heq, mul_inv]
  have hq_abs : |-(r ^ 2 / (1 + r ^ 2)) * y| < 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hratio_nonneg]
    calc (r ^ 2 / (1 + r ^ 2)) * |y|
        ≤ 1 * |y| := mul_le_mul_of_nonneg_right hratio_lt.le (abs_nonneg y)
      _ < 1 := by linarith
  have hgeom := (hasSum_geometric_of_abs_lt_one hq_abs).mul_left (1 + r ^ 2)⁻¹
  rw [← hval] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [cauchyKernelSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

private lemma cauchyKernel_sqrt_iteratedDeriv (r : ℝ) (n : ℕ) :
    iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (r * Real.sqrt (1 + ε))) 0 / (n.factorial : ℝ) =
      (1 + r ^ 2)⁻¹ * (-(r ^ 2 / (1 + r ^ 2))) ^ n := by
  have hs := cauchyKernel_sqrt_hasFPowerSeriesOnBall r
  have hfac := hs.factorial_smul (1 : ℝ) n
  have hiter : iteratedFDeriv ℝ n (fun ε : ℝ ↦ cauchyKernel (r * Real.sqrt (1 + ε))) 0
      (fun _ ↦ (1 : ℝ)) =
      iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (r * Real.sqrt (1 + ε))) 0 := by
    rw [← iteratedDeriv_eq_iteratedFDeriv]
  have hrhs : (cauchyKernelSeries r) n (fun _ ↦ (1 : ℝ)) =
      (1 + r ^ 2)⁻¹ * (-(r ^ 2 / (1 + r ^ 2))) ^ n := by
    simp [cauchyKernelSeries]
  rw [hiter, nsmul_eq_mul, hrhs] at hfac
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_eq_iff hn_ne).mpr (by linarith)

/-- **Section A.2 convergence criterion refutation**: `r'^2 / r^2 = 9 / 16` lies strictly inside
the analyticity radius `5 / 4` of `\varepsilon ↦ cauchyKernel(2 √(1 + \varepsilon))`, and the
`r'^2 / r^2` series converges, yet at the antipodal vector pair (`\cos\gamma = -1`),
`\varepsilon = 33 / 16` exceeds `5 / 4` and the Taylor series diverges. -/
theorem eps_gamma_zero_criterion_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-3 / 2 : ℝ)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (2 : ℝ)
    let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
    v ≠ 0 ∧ ‖u‖ ^ 2 / ‖v‖ ^ 2 < 5 / 4 ∧ |epsOfAngle ‖u‖ ‖v‖ 1| < 5 / 4 ∧
    Summable (fun n : ℕ ↦
      (‖u‖ ^ 2 / ‖v‖ ^ 2) ^ n / (n.factorial : ℝ) *
        |iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0|) ∧
    cosGamma = -1 ∧
    ¬ Summable (fun n : ℕ ↦
      (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0) := by
  intro u v cosGamma
  have hu_norm : ‖u‖ = 3 / 2 := by
    simp only [u, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hv_norm : ‖v‖ = 2 := by
    simp only [v, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hcos : cosGamma = -1 := by
    dsimp only [cosGamma]
    rw [hu_norm, hv_norm]
    simp only [show (3 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hinner : ⟪u, v⟫ = -3 := by
      simp [u, v, EuclideanSpace.inner_single_left]
    rw [hinner]; norm_num
  have hratio_lt : ‖u‖ ^ 2 / ‖v‖ ^ 2 < 5 / 4 := by
    rw [hu_norm, hv_norm]; norm_num
  have heps1_lt : |epsOfAngle ‖u‖ ‖v‖ 1| < 5 / 4 := by
    rw [epsOfAngle_def, hu_norm, hv_norm]; norm_num
  have hsumm : Summable (fun n : ℕ ↦
      (‖u‖ ^ 2 / ‖v‖ ^ 2) ^ n / (n.factorial : ℝ) *
        |iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0|) := by
    have hcongr : (fun n : ℕ ↦
        (‖u‖ ^ 2 / ‖v‖ ^ 2) ^ n / (n.factorial : ℝ) *
          |iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0|) =
        fun n : ℕ ↦ (1 / 5 : ℝ) * (9 / 20 : ℝ) ^ n := by
      ext n
      rw [show (‖u‖ ^ 2 / ‖v‖ ^ 2) ^ n / (n.factorial : ℝ) *
            |iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0| =
          (‖u‖ ^ 2 / ‖v‖ ^ 2) ^ n *
            |iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0 /
              (n.factorial : ℝ)| by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ))]; ring,
        cauchyKernel_sqrt_iteratedDeriv ‖v‖ n, hu_norm, hv_norm]
      norm_num [abs_mul, abs_pow]
      rw [← mul_assoc, mul_comm _ (1 / 5 : ℝ), mul_assoc, ← mul_pow]; norm_num
    rw [hcongr]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (9 / 20 : ℝ) < 1)).mul_left _
  have hnot_summ : ¬ Summable (fun n : ℕ ↦
      (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0) := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    have heq : (fun n : ℕ ↦
        ‖(epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
          iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0‖) =
        fun n : ℕ ↦ (1 / 5 : ℝ) * (33 / 20 : ℝ) ^ n := by
      ext n
      rw [Real.norm_eq_abs, show (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
            iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0 =
          (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n *
            (iteratedDeriv n (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) 0 /
              (n.factorial : ℝ)) by ring,
        cauchyKernel_sqrt_iteratedDeriv ‖v‖ n, hcos, epsOfAngle_def, hu_norm, hv_norm]
      norm_num [abs_mul, abs_pow]
      rw [← mul_assoc, mul_comm _ (1 / 5 : ℝ), mul_assoc, ← mul_pow]; norm_num
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 5 : ℝ) * (33 / 20 : ℝ) ^ n)
        Filter.atTop (𝓝 0) := by
      have h0 := ht.norm
      simp only [norm_zero] at h0
      rwa [← heq]
    have hge : ∀ n : ℕ, (1 / 5 : ℝ) ≤ (1 / 5 : ℝ) * (33 / 20 : ℝ) ^ n := fun n ↦
      le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
    have hle0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge)
    linarith
  exact ⟨hv_ne, hratio_lt, heps1_lt, hsumm, hcos, hnot_summ⟩

end ConvergenceCriterionAndCauchyKernel

section AppendixAndTableTwoCounterexamples

/-- Literal formula for `\mathcal{A}_{ki}` omitting the factorial symbol on `(i - k) / 2`. -/
noncomputable def literalCosChangeCoeff (d k i : ℕ) : ℝ :=
  if k ≤ i ∧ (i - k) % 2 = 0 then
    (i.factorial : ℝ) * (alphaOfDim d + (k : ℝ)) /
      ((2 : ℝ) ^ i * (((i - k) / 2 : ℕ) : ℝ) *
        risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1))
  else 0

/-- Unfolding equation for `literalCosChangeCoeff`. -/
theorem literalCosChangeCoeff_def (d k i : ℕ) :
    literalCosChangeCoeff d k i =
      if k ≤ i ∧ (i - k) % 2 = 0 then
        (i.factorial : ℝ) * (alphaOfDim d + (k : ℝ)) /
          ((2 : ℝ) ^ i * (((i - k) / 2 : ℕ) : ℝ) *
            risingFactorialReal (alphaOfDim d) ((i + k) / 2 + 1))
      else 0 := by
  rfl

/-- **Appendix `\mathcal{A}_{ki}` factorial omission counterexample**:
`literalCosChangeCoeff 3 0 6 = 2 / 7 ≠ 1 / 7 = cosChangeCoeff 3 0 6`. -/
theorem literalCosChangeCoeff_ne_cosChangeCoeff :
    literalCosChangeCoeff 3 0 6 ≠ cosChangeCoeff 3 0 6 := by
  have h1 : literalCosChangeCoeff 3 0 6 = 2 / 7 := by
    simp [literalCosChangeCoeff_def, alphaOfDim_def, risingFactorialReal_succ]
    norm_num
  have h2 := (cosChangeCoeff_three_zero 6).2.2.2 rfl
  rw [h1, h2]
  norm_num

/-- Literal formula for `\overline{\mathcal{T}}_{k,j,m}^{(\alpha)}` omitting `\binom{n}{2n-j}`.
-/
noncomputable def literalTBarCoeff (d k j m : ℕ) : ℝ :=
  if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
    ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
      cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
        (1 / (n.factorial : ℝ)) * bellSqrtCoeff n m
  else 0

/-- Unfolding equation for `literalTBarCoeff`. -/
theorem literalTBarCoeff_def (d k j m : ℕ) :
    literalTBarCoeff d k j m =
      if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
        ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
          cosChangeCoeff d k (2 * n - j) * (-2 : ℝ) ^ (2 * n - j) *
            (1 / (n.factorial : ℝ)) * bellSqrtCoeff n m
      else 0 := by
  rfl

private lemma iteratedDeriv_inv_on_Ioi (m : ℕ) :
    ∀ r > 0, iteratedDeriv m (fun x : ℝ ↦ x⁻¹) r =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * r ^ (-((m + 1 : ℕ) : ℤ)) := by
  induction m with
  | zero => intro r _; simp
  | succ m ih =>
    intro r hr
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv m (fun x : ℝ ↦ x⁻¹) =ᶠ[𝓝 r]
        fun x : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ (-((m + 1 : ℕ) : ℤ)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun x hx ↦ ih x hx
    rw [hcongr.deriv_eq]
    have hz : HasDerivAt (fun x : ℝ ↦ x ^ (-((m + 1 : ℕ) : ℤ)))
        ((-((m + 1 : ℕ) : ℝ)) * r ^ (-((m + 1 : ℕ) : ℤ) - 1)) r := by
      simpa using hasDerivAt_zpow (-((m + 1 : ℕ) : ℤ)) r (Or.inl hr.ne')
    rw [(hz.const_mul ((-1 : ℝ) ^ m * (m.factorial : ℝ))).deriv]
    rw [show (-((m + 1 : ℕ) : ℤ) - 1) = -((m + 1 + 1 : ℕ) : ℤ) by omega,
      Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- **Appendix `\overline{\mathcal{T}}` binomial omission counterexample**: for `K(r) = r⁻¹`,
`d = 3, k = 0, j = 4, r = 1`, the literal `\overline{\mathcal{T}}` sum evaluates to `5 / 6 ≠ 0`,
whereas the true `radialGegenbauerTerm` vanishes. -/
theorem literalTBarCoeff_sum_ne_zero :
    (∑ m ∈ Finset.Icc 1 4,
      iteratedDeriv m (fun r : ℝ ↦ r⁻¹) 1 * (1 : ℝ) ^ ((m : ℤ) - 4) *
        literalTBarCoeff 3 0 4 m) ≠ 0 ∧
    radialGegenbauerTerm (fun r : ℝ ↦ r⁻¹) 3 0 4 1 1 = 0 := by
  have hcos0 := (cosChangeCoeff_three_zero 0).1 rfl
  have hcos2 := (cosChangeCoeff_three_zero 2).2.1 rfl
  have hcos4 := (cosChangeCoeff_three_zero 4).2.2.1 rfl
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hl1 : literalTBarCoeff 3 0 4 1 = -1 / 6 := by
    simp [literalTBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ,
      Finset.sum_Icc_succ_top, hcos0, hcos2, hcos4]; norm_num
  have hl2 : literalTBarCoeff 3 0 4 2 = 1 / 6 := by
    simp [literalTBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ,
      Finset.sum_Icc_succ_top, hcos0, hcos2, hcos4]; norm_num
  have hl3 : literalTBarCoeff 3 0 4 3 = -1 / 45 := by
    simp [literalTBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ,
      Finset.sum_Icc_succ_top, hcos2, hcos4, hc42]; norm_num
  have hl4 : literalTBarCoeff 3 0 4 4 = 1 / 120 := by
    simp [literalTBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_zero, hcos4]; norm_num
  have hd1 : iteratedDeriv 1 (fun r : ℝ ↦ r⁻¹) 1 = -1 := by
    rw [iteratedDeriv_inv_on_Ioi 1 1 one_pos]; norm_num
  have hd2 : iteratedDeriv 2 (fun r : ℝ ↦ r⁻¹) 1 = 2 := by
    rw [iteratedDeriv_inv_on_Ioi 2 1 one_pos]; norm_num
  have hd3 : iteratedDeriv 3 (fun r : ℝ ↦ r⁻¹) 1 = -6 := by
    rw [iteratedDeriv_inv_on_Ioi 3 1 one_pos]; norm_num
  have hd4 : iteratedDeriv 4 (fun r : ℝ ↦ r⁻¹) 1 = 24 := by
    rw [iteratedDeriv_inv_on_Ioi 4 1 one_pos]; norm_num
  have hsum : (∑ m ∈ Finset.Icc 1 4,
      iteratedDeriv m (fun r : ℝ ↦ r⁻¹) 1 * (1 : ℝ) ^ ((m : ℤ) - 4) *
        literalTBarCoeff 3 0 4 m) = 5 / 6 := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp only [one_zpow, mul_one, hd1, hd2, hd3, hd4, hl1, hl2, hl3, hl4]
    norm_num
  refine ⟨by rw [hsum]; norm_num, ?_⟩
  rw [radialGegenbauerTerm_inv_three 0 4 1 one_pos]
  simp

/-- **Lemma A.1 diagonal formula counterexample**: for every `m : ℕ`,
`bernoulliTriangle m m = 2 ^ (m + 1) - 1 ≠ 2 ^ m - 1`. -/
theorem bernoulliTriangle_self_ne_two_pow_sub_one (m : ℕ) :
    bernoulliTriangle m m ≠ 2 ^ m - 1 := by
  rw [bernoulliTriangle_self]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  omega

/-- Literal inductive sum printed in Lemma A.2 with `(n - i + m - 1)!` in place of
`(n - i - m + 1)!`. -/
noncomputable def literalL777BellSum (r : ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - m + 1),
    ((n - 1).choose (i - 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
      (oddDoubleFactorial (i - 1) : ℝ) / (2 : ℝ) ^ i * r *
      ((-1 : ℝ) ^ (n - i + m - 1) * r ^ (m - 1) *
        ((2 * n - 2 * i - m).factorial : ℝ) /
        (((m - 2).factorial : ℝ) * ((n - i + m - 1).factorial : ℝ) *
          (2 : ℝ) ^ (2 * n - 2 * i - m + 1)))

/-- Unfolding equation for `literalL777BellSum`. -/
theorem literalL777BellSum_def (r : ℝ) (n m : ℕ) :
    literalL777BellSum r n m =
      ∑ i ∈ Finset.Icc 1 (n - m + 1),
        ((n - 1).choose (i - 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
          (oddDoubleFactorial (i - 1) : ℝ) / (2 : ℝ) ^ i * r *
          ((-1 : ℝ) ^ (n - i + m - 1) * r ^ (m - 1) *
            ((2 * n - 2 * i - m).factorial : ℝ) /
            (((m - 2).factorial : ℝ) * ((n - i + m - 1).factorial : ℝ) *
              (2 : ℝ) ^ (2 * n - 2 * i - m + 1))) := by
  rfl

/-- **Lemma A.2 sign typo counterexample**: at `(n, m, i) = (3, 2, 1)`, `(3 - 1 + 2 - 1)! = 6 ≠
1 = (3 - 1 - 2 + 1)!`, and the literal sum evaluates to `-7 / 48 ≠ -3 / 8 = sqrtBellPoly 1 3 2`. -/
theorem bell_l777_sign_counterexample :
    (3 - 1 + 2 - 1).factorial ≠ (3 - 1 - 2 + 1).factorial ∧
    literalL777BellSum 1 3 2 ≠ sqrtBellPoly 1 3 2 := by
  refine ⟨by decide, ?_⟩
  have hl : literalL777BellSum 1 3 2 = -7 / 48 := by
    rw [literalL777BellSum_def]
    simp [Finset.sum_Icc_succ_top]
    norm_num
  have hr : sqrtBellPoly 1 3 2 = -3 / 8 := by
    rw [sqrtBellPoly_eq_bellSqrtCoeff_mul_pow 1 (by omega) (by omega)]
    simp [bellSqrtCoeff_def]
    norm_num
  rw [hl, hr]
  norm_num

/-- **Lemma A.2 binomial typo counterexamples**: at `(n, m) = (5, 2)` (`\binom{2n-m-2}{n-m-1} =
15`), each of the three literal printed binomial sums (with `n - i - 2`, `n - i`, and
`2n - m - (2i + 1) - 1` / `n - i - 1`) disagrees with the true value. -/
theorem bell_l851_l857_l861_binomial_counterexamples :
    let n : ℕ := 5
    let m : ℕ := 2
    let trueFirst : ℤ := ∑ i ∈ Finset.Icc 1 (n - m),
      (((2 * i - 1).choose i * (2 * n - 2 * i - m - 1).choose (n - i - 1) : ℕ) : ℤ)
    let trueSecond : ℤ := ∑ i ∈ Finset.Icc 1 (n - m - 1),
      (((2 * i - 1).choose i * (2 * n - 2 * i - m - 2).choose (n - i - 1) : ℕ) : ℤ)
    let litL851Second : ℤ := ∑ i ∈ Finset.Icc 1 (n - m - 1),
      (((2 * i - 1).choose i * (2 * n - 2 * i - m - 2).choose (n - i - 2) : ℕ) : ℤ)
    let litL857First : ℤ := ∑ i ∈ Finset.range (n - m),
      (((2 * i + 1).choose i * (2 * n - m - 2 - (2 * i + 1)).choose (n - i) : ℕ) : ℤ)
    let litL861Second : ℤ := ∑ i ∈ Finset.range (n - m - 1),
      (((2 * i + 1).choose i * (2 * n - m - (2 * i + 1) - 1).choose (n - i - 1) : ℕ) : ℤ)
    trueFirst - 2 * trueSecond = (((2 * n - m - 2).choose (n - m - 1) : ℕ) : ℤ) ∧
    litL851Second ≠ trueSecond ∧
    trueFirst - 2 * litL851Second ≠ (((2 * n - m - 2).choose (n - m - 1) : ℕ) : ℤ) ∧
    litL857First ≠ trueFirst ∧
    litL861Second ≠ trueSecond ∧
    litL857First - 2 * litL861Second ≠ (((2 * n - m - 2).choose (n - m - 1) : ℕ) : ℤ) := by
  decide

private lemma iteratedDeriv_exp_neg (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ Real.exp (-x)) r = (-1 : ℝ) ^ m * Real.exp (-r) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ ↦ Real.exp (-x)) =
        fun x : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-x) := funext ih
    rw [hfun]
    have hder : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-x))
        ((-1 : ℝ) ^ m * (Real.exp (-r) * -1)) r :=
      (hasDerivAt_neg r).exp.const_mul ((-1 : ℝ) ^ m)
    rw [hder.deriv, pow_succ]
    ring

private lemma tBarCoeff_three_zero_six :
    tBarCoeff 3 0 6 1 = 0 ∧ tBarCoeff 3 0 6 2 = 0 ∧
    tBarCoeff 3 0 6 3 = 0 ∧ tBarCoeff 3 0 6 4 = 0 ∧
    tBarCoeff 3 0 6 5 = 1 / 840 ∧ tBarCoeff 3 0 6 6 = 1 / 5040 := by
  have hc0 := (cosChangeCoeff_three_zero 0).1 rfl
  have hc2 := (cosChangeCoeff_three_zero 2).2.1 rfl
  have hc4 := (cosChangeCoeff_three_zero 4).2.2.1 rfl
  have hc6 := (cosChangeCoeff_three_zero 6).2.2.2 rfl
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hc73 : Nat.choose 7 3 = 35 := by decide
  have hc82 : Nat.choose 8 2 = 28 := by decide
  have hm1 : tBarCoeff 3 0 6 1 = 0 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hc0, hc2, hc4, hc6, hc42]; norm_num
  have hm2 : tBarCoeff 3 0 6 2 = 0 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hc0, hc2, hc4, hc6, hc42]; norm_num
  have hm3 : tBarCoeff 3 0 6 3 = 0 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hc0, hc2, hc4, hc6, hc42, hc62, hc82]; norm_num
  have hm4 : tBarCoeff 3 0 6 4 = 0 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hc2, hc4, hc6, hc42, hc53, hc73]; norm_num
  have hm5 : tBarCoeff 3 0 6 5 = 1 / 840 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_succ, Finset.sum_Icc_succ_top,
      hc4, hc6, hc64]; norm_num
  have hm6 : tBarCoeff 3 0 6 6 = 1 / 5040 := by
    simp [tBarCoeff_def, bellSqrtCoeff_def, oddDoubleFactorial_zero, hc6]; norm_num
  exact ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩

/-- **Table 2 literal caption counterexample**: at `k = 0, p = 7, r = 2, r' = 1`, the literal
Table 2 formula `F_{0,0}(2) G_{0,0}(1) + F_{0,1}(2) G_{0,1}(1)` omits `1 / r` and evaluates to
twice the true `radialGegenbauerPartial (fun r ↦ Real.exp (-r)) 3 7 0 1 2`. -/
theorem table_two_literal_caption_counterexample :
    2 * Real.exp (-2) * (1 + 1 / 6 + 1 / 120 + 1 / 5040) -
      (1 / 3 : ℝ) * Real.exp (-2) * (1 + 1 / 10 + 1 / 280) ≠
      radialGegenbauerPartial (fun r ↦ Real.exp (-r)) 3 7 0 1 2 := by
  let K : ℝ → ℝ := fun r ↦ Real.exp (-r)
  have hr0 : radialGegenbauerRFactor K 3 0 0 2 = Real.exp (-2) := by
    simp [radialGegenbauerRFactor_def, K]
  have hr2 : radialGegenbauerRFactor K 3 0 2 2 = 0 := by
    rw [radialGegenbauerRFactor_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [iteratedDeriv_exp_neg 1 2, iteratedDeriv_exp_neg 2 2,
      tBarCoeff_three_zero_two.1, tBarCoeff_three_zero_two.2]
    norm_num
    ring
  have hr4 : radialGegenbauerRFactor K 3 0 4 2 = -(1 / 120 : ℝ) * Real.exp (-2) := by
    rw [radialGegenbauerRFactor_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [iteratedDeriv_exp_neg 3 2, iteratedDeriv_exp_neg 4 2,
      tBarCoeff_three_zero_four.1, tBarCoeff_three_zero_four.2.1,
      tBarCoeff_three_zero_four.2.2.1, tBarCoeff_three_zero_four.2.2.2]
    norm_num
    ring
  have hr6 : radialGegenbauerRFactor K 3 0 6 2 = -(1 / 2520 : ℝ) * Real.exp (-2) := by
    rw [radialGegenbauerRFactor_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_Icc_succ_top (by omega : 1 ≤ 6),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 5), Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [iteratedDeriv_exp_neg 5 2, iteratedDeriv_exp_neg 6 2,
      tBarCoeff_three_zero_six.1, tBarCoeff_three_zero_six.2.1,
      tBarCoeff_three_zero_six.2.2.1, tBarCoeff_three_zero_six.2.2.2.1,
      tBarCoeff_three_zero_six.2.2.2.2.1, tBarCoeff_three_zero_six.2.2.2.2.2]
    norm_num
    ring
  have hpart : radialGegenbauerPartial K 3 7 0 1 2 = (1249 / 1260 : ℝ) * Real.exp (-2) := by
    rw [radialGegenbauerPartial_eq_sum_even K 3 (by omega : 0 ≤ 7) 1 2, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_pow, one_mul, Nat.reduceMul]
    rw [show ((3 : Fin ((7 - 0) / 2 + 1)) : ℕ) = 3 by decide, hr0, hr2, hr4, hr6]
    ring
  rw [hpart]
  intro heq
  have hexp : Real.exp (-2) ≠ 0 := Real.exp_ne_zero _
  have hdiff : (1249 / 1260 : ℝ) * Real.exp (-2) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · norm_num at h
  · exact hexp h

end AppendixAndTableTwoCounterexamples

section NonVacuityWitnesses

private lemma cauchyKernel_contDiffOn :
    ContDiffOn ℝ ⊤ cauchyKernel {y : ℝ | y ≠ 0} := by
  have hcd : ContDiff ℝ ⊤ (fun y : ℝ ↦ (1 : ℝ) + y ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact (hcd.inv fun y ↦ by positivity).contDiffOn

/-- **Non-vacuity witness for `multipoleExpansion_of_analytic_ball`**: constructs an explicit
smooth radial kernel `cauchyKernel`, nonzero vectors `u, v ∈ ℝ^3`, power series `p`, and
radius `R = 1` jointly satisfying every hypothesis and yielding the harmonic multipole expansion.
-/
theorem multipoleExpansion_of_analytic_ball_nonvacuous :
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 4 : ℝ)
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (2 : ℝ)
    let p : FormalMultilinearSeries ℝ ℝ ℝ :=
      FormalMultilinearSeries.ofScalars ℝ fun n ↦ (1 / 5 : ℝ) * (-4 / 5 : ℝ) ^ n
    v ≠ 0 ∧ ContDiffOn ℝ ⊤ cauchyKernel {y | y ≠ 0} ∧
    HasFPowerSeriesOnBall (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) p 0 1 ∧
    ENNReal.ofReal ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) < (1 : ENNReal) ∧
    Summable (fun k : ℕ ↦
      (∑ h : Fin (harmonicDim 3 k),
        sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
          radialHarmonicSeries cauchyKernel 3 k ‖u‖ ‖v‖) ∧
    cauchyKernel ‖u - v‖ =
      ∑' k : ℕ,
        (∑ h : Fin (harmonicDim 3 k),
          sphericalHarmonicAt (by omega) k h v * sphericalHarmonicAt (by omega) k h u) *
            radialHarmonicSeries cauchyKernel 3 k ‖u‖ ‖v‖ := by
  intro u v p
  have hu_norm : ‖u‖ = 1 / 4 := by
    simp only [u, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hv_norm : ‖v‖ = 2 := by
    simp only [v, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hK := cauchyKernel_contDiffOn
  have hp_eq : p = cauchyKernelSeries ‖v‖ := by
    dsimp only [p, cauchyKernelSeries]
    rw [hv_norm]
    congr 1
    ext n
    norm_num
  have hAnalytic : HasFPowerSeriesOnBall
      (fun ε : ℝ ↦ cauchyKernel (‖v‖ * Real.sqrt (1 + ε))) p 0 1 := by
    rw [hp_eq]
    exact cauchyKernel_sqrt_hasFPowerSeriesOnBall ‖v‖
  have hRad : ENNReal.ofReal ((‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2)) < (1 : ENNReal) := by
    rw [hu_norm, hv_norm]
    norm_num
  have hexp := multipoleExpansion_of_analytic_ball (by omega : 3 ≤ 3) u v hv_ne hK hAnalytic hRad
  exact ⟨hv_ne, hK, hAnalytic, hRad, hexp.1, hexp.2⟩

/-- **Non-vacuity witness for `fktTreeMVM_error_le_of_truncation_error`**: constructs an explicit
two-leaf midpoint-bisected 3D spatial tree with nonempty far interaction lists `F_L = {1}` and
`F_R = {0}`, smooth kernel `cauchyKernel`, and jointly proves `ValidBoxes`, `ValidPartition`,
all centered analytic convergence and tail summability hypotheses, and the end-to-end Algorithm 1
entrywise error bound. -/
theorem fktTreeMVM_error_le_nonvacuous :
    let K : ℝ → ℝ := cauchyKernel
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single 0 (4 : ℝ)]
    let y : Fin 2 → ℝ := ![1, 1]
    let lo : Fin 3 → ℝ := ![0, 0, 0]
    let hi : Fin 3 → ℝ := ![4, 0, 0]
    let t : SpatialTree 3 2 :=
      SpatialTree.twoLeafSplit {0} {1} lo hi lo (bisectUpperLeft lo hi 0)
        (bisectLowerRight lo hi 0) hi ∅ {1} {0}
    let ε : ℝ := ∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialGegenbauerTerm K 3 k (max (1 + 1) k + m) 1 3|
    t.ValidBoxes pts ∧ t.ValidPartition ∧
    (∃ b ∈ t.nodes, b.far.Nonempty ∧ b.indices.Nonempty) ∧
    0 ≤ ε ∧
    Summable (fun k : ℕ ↦ ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialGegenbauerTerm K 3 k (max (1 + 1) k + m) 1 3|) ∧
    ∀ i : Fin 2, |exactKernelMVM K pts y i - fktTreeMVM K (by omega) 1 t pts y i| ≤
      ε * ∑ j : Fin 2, |y j| := by
  intro K pts y lo hi t ε
  have hbound : ∀ k : Fin 3, lo k ≤ hi k := fun k ↦ by
    fin_cases k <;> norm_num [lo, hi]
  have hpts_box : ∀ j : Fin 2, inBox lo hi (pts j) := fun j ↦ (inBox_iff _ _ _).mpr fun k ↦ by
    fin_cases j <;> fin_cases k <;> simp [pts, lo, hi]
  have hL_box : ∀ j ∈ ({0} : Finset (Fin 2)), pts j 0 ≤ (lo 0 + hi 0) / 2 := fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; subst hj; norm_num [pts, lo, hi]
  have hR_box : ∀ j ∈ ({1} : Finset (Fin 2)), (lo 0 + hi 0) / 2 ≤ pts j 0 := fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; subst hj; norm_num [pts, lo, hi]
  have hvbox : t.ValidBoxes pts :=
    SpatialTree.twoLeafSplit_validBoxes 0 hbound hpts_box hL_box hR_box
  have hvpart : t.ValidPartition := by
    refine SpatialTree.twoLeafSplit_validPartition (by decide) (by decide) (by decide) (by decide)
  have hnodes : t.nodes =
      [⟨Finset.univ, boxCenter lo hi, ∅⟩,
       ⟨{0}, boxCenter lo (bisectUpperLeft lo hi 0), {1}⟩,
       ⟨{1}, boxCenter (bisectLowerRight lo hi 0) hi, {0}⟩] := by
    simp [t, SpatialTree.twoLeafSplit_def]
  have hcL : boxCenter lo (bisectUpperLeft lo hi 0) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [boxCenter_apply, bisectUpperLeft_apply, lo, hi]; norm_num
  have hcR : boxCenter (bisectLowerRight lo hi 0) hi = EuclideanSpace.single 0 (3 : ℝ) := by
    ext k; fin_cases k <;> simp [boxCenter_apply, bisectLowerRight_apply, lo, hi]; norm_num
  have hpair_norms : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      ‖pts j - b.center‖ = 1 ∧ ‖pts i - b.center‖ = 3 ∧ pts i ≠ b.center := by
    intro b hb i hi_far j hj_idx
    rw [hnodes] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simp at hi_far
    · simp only [Finset.mem_singleton] at hi_far hj_idx
      subst hi_far; subst hj_idx
      have hu_eq : pts 0 - boxCenter lo (bisectUpperLeft lo hi 0) =
          EuclideanSpace.single 0 (-1 : ℝ) := by rw [hcL]; ext k; fin_cases k <;> simp [pts]
      have hv_eq : pts 1 - boxCenter lo (bisectUpperLeft lo hi 0) =
          EuclideanSpace.single 0 (3 : ℝ) := by
        rw [hcL]; ext k; fin_cases k <;> simp [pts]; norm_num
      have hnu : ‖pts 0 - boxCenter lo (bisectUpperLeft lo hi 0)‖ = 1 := by
        rw [hu_eq, PiLp.norm_single]; norm_num
      have hnv : ‖pts 1 - boxCenter lo (bisectUpperLeft lo hi 0)‖ = 3 := by
        rw [hv_eq, PiLp.norm_single]; norm_num
      exact ⟨hnu, hnv, fun h ↦ by rw [h, sub_self, norm_zero] at hnv; norm_num at hnv⟩
    · simp only [Finset.mem_singleton] at hi_far hj_idx
      subst hi_far; subst hj_idx
      have hu_eq : pts 1 - boxCenter (bisectLowerRight lo hi 0) hi =
          EuclideanSpace.single 0 (1 : ℝ) := by
        rw [hcR]; ext k; fin_cases k <;> simp [pts]; norm_num
      have hv_eq : pts 0 - boxCenter (bisectLowerRight lo hi 0) hi =
          EuclideanSpace.single 0 (-3 : ℝ) := by rw [hcR]; ext k; fin_cases k <;> simp [pts]
      have hnu : ‖pts 1 - boxCenter (bisectLowerRight lo hi 0) hi‖ = 1 := by
        rw [hu_eq, PiLp.norm_single]; norm_num
      have hnv : ‖pts 0 - boxCenter (bisectLowerRight lo hi 0) hi‖ = 3 := by
        rw [hv_eq, PiLp.norm_single]; norm_num
      exact ⟨hnu, hnv, fun h ↦ by rw [h, sub_self, norm_zero] at hnv; norm_num at hnv⟩
  have hK := cauchyKernel_contDiffOn
  have hAnalytic3 := cauchyKernel_sqrt_hasFPowerSeriesOnBall 3
  have hmaj3 : ∀ (q : ℝ), |q| < 1 → Summable (fun n : ℕ ↦
      |iteratedDeriv n (fun δ : ℝ ↦ K (3 * Real.sqrt (1 + δ))) 0 / (n.factorial : ℝ)| *
        |q| ^ n) := fun q hq ↦ by
    have hq_eball : q ∈ Metric.eball (0 : ℝ) (cauchyKernelSeries 3).radius := by
      refine Metric.eball_subset_eball hAnalytic3.r_le ?_
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_lt_one.mpr hq
    refine ((cauchyKernelSeries 3).summable_norm_apply hq_eball).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, cauchyKernelSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, abs_mul, abs_pow, ← cauchyKernel_sqrt_iteratedDeriv 3 n]
  have hMaj : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      Summable (fun n : ℕ ↦
        |iteratedDeriv n (fun δ : ℝ ↦ K (‖pts i - b.center‖ * Real.sqrt (1 + δ))) 0 /
            (n.factorial : ℝ)| *
          ((‖pts j - b.center‖ / ‖pts i - b.center‖) *
            (‖pts j - b.center‖ / ‖pts i - b.center‖ + 2)) ^ n) := by
    intro b hb i hi_far j hj_idx
    obtain ⟨hnu, hnv, _⟩ := hpair_norms b hb i hi_far j hj_idx
    rw [hnu, hnv]
    convert hmaj3 (7 / 9 : ℝ) (by norm_num) using 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 9)]; norm_num
  have hTaylor : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      let u := pts j - b.center
      let v := pts i - b.center
      let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
      HasSum (fun n : ℕ ↦
        (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
          iteratedDeriv n (fun δ : ℝ ↦ K (‖v‖ * Real.sqrt (1 + δ))) 0) (K ‖u - v‖) := by
    intro b hb i hi_far j hj_idx u v cosGamma
    obtain ⟨hnu, hnv, hne_c⟩ := hpair_norms b hb i hi_far j hj_idx
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_c
    have hcos_abs : |cosGamma| ≤ 1 := by
      dsimp only [cosGamma]
      split_ifs with hu0
      · norm_num
      · have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (by rw [hnu]; norm_num) (by rw [hnv]; norm_num)
        rw [abs_div, abs_of_pos hden]; exact (div_le_one hden).mpr (abs_real_inner_le_norm u v)
    have heps_lt : |epsOfAngle ‖u‖ ‖v‖ cosGamma| < 1 := by
      rw [epsOfAngle_def, hnu, hnv]
      have htri : |((1 / 3 : ℝ) * (1 / 3 - 2 * cosGamma))| ≤ 7 / 9 := calc
        |((1 / 3 : ℝ) * (1 / 3 - 2 * cosGamma))|
            = (1 / 3 : ℝ) * |1 / 3 - 2 * cosGamma| := by rw [abs_mul]; norm_num
          _ ≤ (1 / 3 : ℝ) * (|1 / 3| + |2 * cosGamma|) := by gcongr; exact abs_sub _ _
          _ ≤ (1 / 3 : ℝ) * (1 / 3 + 2 * 1) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
              gcongr
          _ = 7 / 9 := by norm_num
      linarith
    have heball : epsOfAngle ‖u‖ ‖v‖ cosGamma ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_lt_one.mpr heps_lt
    have hsum := hAnalytic3.hasSum heball
    have hK_eq : K ‖u - v‖ = K (3 * Real.sqrt (1 + (0 + epsOfAngle ‖u‖ ‖v‖ cosGamma))) := by
      rw [zero_add, ← hnv, ← (norm_sub_eq_mul_sqrt_one_add_eps u v hv_ne).2]
    rw [hK_eq]
    refine hsum.congr_fun fun n ↦ ?_
    rw [cauchyKernelSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← cauchyKernel_sqrt_iteratedDeriv 3 n, hnv]
    ring
  have hε : 0 ≤ ε := tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hne : ∀ b ∈ t.nodes, ∀ i ∈ b.far, pts i ≠ b.center := by
    intro b hb i hi
    rw [hnodes] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simp at hi
    · exact (hpair_norms _ (by rw [hnodes]; simp) i hi 0 (by simp)).2.2
    · exact (hpair_norms _ (by rw [hnodes]; simp) i hi 1 (by simp)).2.2
  have htail : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      ∑' k : ℕ, ((k + 3 - 3).choose k : ℝ) *
        |∑' m : ℕ, radialGegenbauerTerm K 3 k (max (1 + 1) k + m)
          ‖pts j - b.center‖ ‖pts i - b.center‖| ≤ ε := by
    intro b hb i hi_far j hj_idx
    obtain ⟨hnu, hnv, _⟩ := hpair_norms b hb i hi_far j hj_idx
    rw [hnu, hnv]
  have hsumm_tail : Summable (fun k : ℕ ↦ ((k + 3 - 3).choose k : ℝ) *
      |∑' m : ℕ, radialGegenbauerTerm K 3 k (max (1 + 1) k + m) 1 3|) := by
    let bL : TreeNode 3 2 := ⟨{0}, boxCenter lo (bisectUpperLeft lo hi 0), {1}⟩
    have hbL : bL ∈ t.nodes := by rw [hnodes]; simp [bL]
    have hvL : pts 1 - bL.center ≠ 0 :=
      sub_ne_zero.mpr (hne bL hbL 1 (Finset.mem_singleton.mpr rfl))
    have hnormL := hpair_norms bL hbL 1 (Finset.mem_singleton.mpr rfl) 0
      (Finset.mem_singleton.mpr rfl)
    have htrunc := truncation_error_le (by omega : 3 ≤ 3) 1 (pts 0 - bL.center) (pts 1 - bL.center)
      hvL hK (hMaj bL hbL 1 (Finset.mem_singleton.mpr rfl) 0 (Finset.mem_singleton.mpr rfl))
      (hTaylor bL hbL 1 (Finset.mem_singleton.mpr rfl) 0 (Finset.mem_singleton.mpr rfl))
    have hs1 := htrunc.1
    rwa [hnormL.1, hnormL.2.1] at hs1
  have hnonempty_node : ∃ b ∈ t.nodes, b.far.Nonempty ∧ b.indices.Nonempty := by
    refine ⟨⟨{0}, boxCenter lo (bisectUpperLeft lo hi 0), {1}⟩, ?_,
      ⟨1, Finset.mem_singleton.mpr rfl⟩, ⟨0, Finset.mem_singleton.mpr rfl⟩⟩
    rw [hnodes]; simp
  exact ⟨hvbox, hvpart, hnonempty_node, hε, hsumm_tail, fun i ↦
    fktTreeMVM_error_le_of_truncation_error (by omega : 3 ≤ 3) 1 hvpart pts y hK hε hne
      hMaj hTaylor htail i⟩

end NonVacuityWitnesses

end Papers.arxiv_2106_04487
