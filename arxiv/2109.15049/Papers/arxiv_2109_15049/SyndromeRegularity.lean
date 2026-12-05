module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2109_15049.DiscreteGaussian
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syndrome Regularity and Conditional Coset Laws (Lemma 2)

This module proves **Lemma 2** (`\label{fourLemma}`, `main.tex`,
lines 231–236, adopted from Gentry–Peikert–Vaikuntanathan STOC 2008, Lemma 5.2) unconditionally
under standard Lean axioms using `Cslib.Probability.IsTwoUniversal.leftover_hash_of_mass_le` and
the 1D discrete Gaussian modular point-mass bound from `DiscreteGaussian.lean`.

## Main definitions

* `Papers.arxiv_2109_15049.syndromeLaw`: distribution of `u = A *ᵥ r mod q` for
  `r ← D_{ℤ^m, σ}`.
* `Papers.arxiv_2109_15049.syndromeModMap`: the matrix-vector multiplication map
  `r ↦ A *ᵥ (r mod q)`.

## Main results

* `Papers.arxiv_2109_15049.isTwoUniversal_matrixMulVec`: for prime `q`, the hash family
  `A ↦ (x ↦ A *ᵥ x)` over `ZMod q` is 2-universal.
* `Papers.arxiv_2109_15049.lemma2_conditional_coset`: exact conditional law of
  `r ← D_{ℤ^m, σ}` given `A r = u mod q` is `D_{Λ_q^u(A), σ}`.
* `Papers.arxiv_2109_15049.discreteGaussianVec_eq_syndrome_bind_coset`: exact joint
  factorization of `D_{ℤ^m, σ}` into `syndromeLaw A` followed by `discreteGaussianCoset A u`.
* `Papers.arxiv_2109_15049.lemma2_syndrome_uniformity`: for prime `q`, `n ≥ 1`,
  `m ≥ 2 n log₂ q`, and `σ ≥ √(n + log₂ m)`, for all but a `2 · 2^{-n/12}` fraction of
  `A ∈ ZMod q ^ (n × m)`, `syndromeLaw A` is `2 · 2^{-n/12}`-close to uniform over `ZMod q ^ n`.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Probability Real
open scoped BigOperators Cslib.Probability.PMF ENNReal Matrix

/-! ### Syndrome Map and Law -/

/-- The syndrome map `r ↦ A *ᵥ (r mod q)`. -/
def syndromeModMap {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (r : Fin m → ℤ) :
    Fin n → ZMod q :=
  A *ᵥ (fun j => (r j : ZMod q))

/-- Explicit matrix-vector formula for `syndromeModMap`. -/
theorem syndromeModMap_eq {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (r : Fin m → ℤ) :
    syndromeModMap A r = A *ᵥ (fun j => (r j : ZMod q)) := by
  rfl

/-- Distribution of `u = A r mod q` for `r ← D_{ℤ^m, σ}`. -/
noncomputable def syndromeLaw {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    {σ : ℝ} (hσ : 0 < σ) : PMF (Fin n → ZMod q) :=
  (discreteGaussianVec m hσ).map (syndromeModMap A)

/-- Explicit pushforward formula for `syndromeLaw`. -/
theorem syndromeLaw_eq {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    {σ : ℝ} (hσ : 0 < σ) :
    syndromeLaw A hσ = (discreteGaussianVec m hσ).map (syndromeModMap A) := by
  rfl

/-! ### Lemma 2, Part 2: Exact Conditional Distribution on Cosets -/

/-- Marginal probability of syndrome `u` under `syndromeLaw A hσ`. -/
theorem syndromeLaw_apply {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    {σ : ℝ} (hσ : 0 < σ) (u : Fin n → ZMod q) :
    (syndromeLaw A hσ u).toReal =
      (∑' x : Fin m → ℤ, cosetGaussianWeight A u σ x) /
        (∑' k : ℤ, gaussianRho σ 0 k) ^ m := by
  classical
  have hdenom_pos : 0 < (∑' k : ℤ, gaussianRho σ 0 k) ^ m :=
    pow_pos (tsum_gaussianRho_pos hσ 0) m
  have hmap : syndromeLaw A hσ u =
      ∑' x : Fin m → ℤ, ENNReal.ofReal
        (cosetGaussianWeight A u σ x / (∑' k : ℤ, gaussianRho σ 0 k) ^ m) := by
    rw [syndromeLaw, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hu : u = syndromeModMap A x
    · have hu' : x ∈ qArySyndromeCoset A u := (mem_qArySyndromeCoset_iff).mpr hu.symm
      rw [cosetGaussianWeight_of_mem hu']
      simp only [hu, ↓reduceIte]
      have hne : discreteGaussianVec m hσ x ≠ ⊤ := PMF.apply_ne_top _ x
      rw [← ENNReal.ofReal_toReal hne, discreteGaussianVec_apply]
    · have hu' : x ∉ qArySyndromeCoset A u := fun h => hu ((mem_qArySyndromeCoset_iff).mp h).symm
      rw [cosetGaussianWeight_of_not_mem hu']
      simp only [hu, ↓reduceIte, zero_div, ENNReal.ofReal_zero]
  have hnn : ∀ x : Fin m → ℤ,
      0 ≤ cosetGaussianWeight A u σ x / (∑' k : ℤ, gaussianRho σ 0 k) ^ m := fun x =>
    div_nonneg (cosetGaussianWeight_nonneg A u σ x) hdenom_pos.le
  have hsum : Summable fun x : Fin m → ℤ =>
      cosetGaussianWeight A u σ x / (∑' k : ℤ, gaussianRho σ 0 k) ^ m :=
    (summable_cosetGaussianWeight A u hσ).div_const _
  rw [hmap, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_div_const,
    ENNReal.toReal_ofReal (div_nonneg (tsum_nonneg fun x => cosetGaussianWeight_nonneg A u σ x)
      hdenom_pos.le)]

/-- **Lemma 2, Part 2 (`main.tex:233–235`)**: for any fixed syndrome `u ∈ ZMod q ^ n` with
nonempty coset `Λ_q^u(A)`, the conditional probability of `r ← D_{ℤ^m, σ}` given
`A r = u mod q` equals `D_{Λ_q^u(A), σ}(r)`. -/
theorem lemma2_conditional_coset {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) (hne : (qArySyndromeCoset A u).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) (r : Fin m → ℤ) (hr : r ∈ qArySyndromeCoset A u) :
    (discreteGaussianVec m hσ r).toReal / (syndromeLaw A hσ u).toReal =
      (discreteGaussianCoset A u hne hσ r).toReal := by
  rw [discreteGaussianVec_apply, syndromeLaw_apply, discreteGaussianCoset_apply]
  have hdenom : (∑' k : ℤ, gaussianRho σ 0 k) ^ m ≠ 0 :=
    (pow_pos (tsum_gaussianRho_pos hσ 0) m).ne'
  have hcoset_pos : (∑' x : Fin m → ℤ, cosetGaussianWeight A u σ x) ≠ 0 :=
    (tsum_cosetGaussianWeight_pos hne hσ).ne'
  rw [cosetGaussianWeight_of_mem hr]
  field_simp

/-- **Joint factorization of `D_{ℤ^m, σ}`**: when every syndrome `u ∈ ZMod q ^ n` has a nonempty
preimage coset (in particular whenever `A` has full rank), sampling `r ← D_{ℤ^m, σ}` is identical
to sampling `u ← syndromeLaw A hσ` and then sampling `r ← D_{Λ_q^u(A), σ}`. -/
theorem discreteGaussianVec_eq_syndrome_bind_coset {n m q : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (hne : ∀ u : Fin n → ZMod q, (qArySyndromeCoset A u).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) :
    discreteGaussianVec m hσ =
      (syndromeLaw A hσ).bind (fun u => discreteGaussianCoset A u (hne u) hσ) := by
  ext r
  rw [PMF.bind_apply]
  set u₀ := syndromeModMap A r with hu₀_def
  have hsingle : (∑' u : Fin n → ZMod q,
      syndromeLaw A hσ u * discreteGaussianCoset A u (hne u) hσ r) =
      syndromeLaw A hσ u₀ * discreteGaussianCoset A u₀ (hne u₀) hσ r := by
    refine tsum_eq_single u₀ fun u hu => ?_
    have hzero : discreteGaussianCoset A u (hne u) hσ r = 0 :=
      discreteGaussianCoset_apply_of_not_mem (hne u) hσ fun h =>
        hu ((mem_qArySyndromeCoset_iff).mp h).symm
    rw [hzero, mul_zero]
  rw [hsingle]
  have hneL : discreteGaussianVec m hσ r ≠ ⊤ := PMF.apply_ne_top _ r
  have hneS : syndromeLaw A hσ u₀ ≠ ⊤ := PMF.apply_ne_top _ u₀
  have hneC : discreteGaussianCoset A u₀ (hne u₀) hσ r ≠ ⊤ := PMF.apply_ne_top _ r
  rw [← ENNReal.toReal_eq_toReal_iff' hneL (ENNReal.mul_ne_top hneS hneC), ENNReal.toReal_mul]
  have hr : r ∈ qArySyndromeCoset A u₀ := (mem_qArySyndromeCoset_iff).mpr rfl
  have hcond := lemma2_conditional_coset A u₀ (hne u₀) hσ r hr
  have hpos : 0 < (syndromeLaw A hσ u₀).toReal := by
    rw [syndromeLaw_apply]
    exact div_pos (tsum_cosetGaussianWeight_pos (hne u₀) hσ)
      (pow_pos (tsum_gaussianRho_pos hσ 0) m)
  rw [← hcond, mul_div_cancel₀ _ hpos.ne']

/-! ### Two-Universality of Prime-Modulus Matrix Multiplication -/

/-- For a prime modulus `q`, multiplying a uniformly random matrix `A : Matrix (Fin n) (Fin m)
(ZMod q)` on the right by `x : Fin m → ZMod q` is a 2-universal hash family. -/
theorem isTwoUniversal_matrixMulVec (n m q : ℕ) [Fact (Nat.Prime q)] :
    IsTwoUniversal (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)))
      (fun A (x : Fin m → ZMod q) => A *ᵥ x) := by
  classical
  rw [isTwoUniversal_uniformOfFintype_iff]
  intro x y hxy
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hex : ∃ j₀ : Fin m, x j₀ - y j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdiff
    funext j
    exact hall j
  obtain ⟨j₀, hj₀⟩ := hex
  set d : ZMod q := x j₀ - y j₀
  -- Bijection `(A_other, col j₀) ≃ Matrix (Fin n) (Fin m) (ZMod q)` shifting col `j₀` by the
  -- unique solution of `A *ᵥ (x - y) = v`.
  let φ : Matrix (Fin n) (Fin m) (ZMod q) ≃ Matrix (Fin n) (Fin m) (ZMod q) :=
    { toFun := fun A i j =>
        if j = j₀ then (A *ᵥ (x - y)) i else A i j
      invFun := fun B i j =>
        if j = j₀ then
          d⁻¹ * (B i j₀ - ∑ k ∈ Finset.univ.erase j₀, B i k * (x k - y k))
        else B i j
      left_inv := fun A => by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceIte]
          have hsum : (∑ k ∈ Finset.univ.erase j,
              (if k = j then (A *ᵥ (x - y)) i else A i k) * (x k - y k)) =
              ∑ k ∈ Finset.univ.erase j, A i k * (x k - y k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            simp [hkj]
          rw [hsum]
          have hmv : (A *ᵥ (x - y)) i =
              A i j * d + ∑ k ∈ Finset.univ.erase j, A i k * (x k - y k) := by
            simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
          rw [hmv, add_sub_cancel_right]
          have hd : d⁻¹ * (A i j * d) = A i j := by
            rw [mul_comm (A i j) d, ← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
          exact hd
        · simp [hj]
      right_inv := fun B => by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, Pi.sub_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hsum : (∑ k ∈ Finset.univ.erase j,
              (if k = j then d⁻¹ * (B i j - ∑ l ∈ Finset.univ.erase j, B i l * (x l - y l))
               else B i k) * (x k - y k)) =
              ∑ k ∈ Finset.univ.erase j, B i k * (x k - y k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            simp [hkj]
          rw [hsum]
          simp only [↓reduceIte]
          have hd : d⁻¹ * (B i j - ∑ l ∈ Finset.univ.erase j, B i l * (x l - y l)) * d +
              ∑ k ∈ Finset.univ.erase j, B i k * (x k - y k) = B i j := by
            rw [mul_comm (d⁻¹ * _) d, ← mul_assoc, mul_inv_cancel₀ hj₀, one_mul, sub_add_cancel]
          exact hd
        · simp [hj] }
  have heq_iff : ∀ A : Matrix (Fin n) (Fin m) (ZMod q),
      (A *ᵥ x = A *ᵥ y) ↔ (∀ i : Fin n, φ A i j₀ = 0) := fun A => by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, funext_iff]
    refine forall_congr' fun i => ?_
    change (A *ᵥ (x - y)) i = 0 ↔ (if j₀ = j₀ then (A *ᵥ (x - y)) i else A i j₀) = 0
    simp
  have hexp : (𝔼 s : Matrix (Fin n) (Fin m) (ZMod q),
        if s *ᵥ x = s *ᵥ y then (1 : ℝ) else 0) =
      (𝔼 B : Matrix (Fin n) (Fin m) (ZMod q),
        if ∀ i : Fin n, B i j₀ = 0 then (1 : ℝ) else 0) := by
    simp only [Finset.expect_univ, heq_iff]
    congr 1
    exact Fintype.sum_equiv φ _ _ fun _ => rfl
  trans (𝔼 B : Matrix (Fin n) (Fin m) (ZMod q),
      if ∀ i : Fin n, B i j₀ = 0 then (1 : ℝ) else 0)
  · refine le_of_eq ((Finset.expect_congr rfl fun s _ => ?_).trans hexp)
    by_cases h : s *ᵥ x = s *ᵥ y <;> simp [h]
  · rw [Finset.expect_eq_sum_div_card]
    have hcard : (Finset.univ.filter (fun B : Matrix (Fin n) (Fin m) (ZMod q) =>
        ∀ i : Fin n, B i j₀ = 0)).card * Fintype.card (Fin n → ZMod q) =
        Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) := by
      let ψ : {B : Matrix (Fin n) (Fin m) (ZMod q) // ∀ i, B i j₀ = 0} × (Fin n → ZMod q) ≃
          Matrix (Fin n) (Fin m) (ZMod q) :=
        { toFun := fun ⟨B, v⟩ i j => if j = j₀ then v i else B.1 i j
          invFun := fun B =>
            (⟨fun i j => if j = j₀ then 0 else B i j, fun i => by simp⟩, fun i => B i j₀)
          left_inv := fun ⟨⟨B, hB⟩, v⟩ => by
            apply Prod.ext
            · apply Subtype.ext; ext i j
              by_cases hj : j = j₀
              · subst hj; simp [hB i]
              · simp [hj]
            · funext i; simp
          right_inv := fun B => by
            ext i j
            by_cases hj : j = j₀ <;> simp [hj] }
      have hc := Fintype.card_congr ψ
      rw [Fintype.card_prod, Fintype.card_subtype] at hc
      exact hc
    have hsum_card : (∑ B : Matrix (Fin n) (Fin m) (ZMod q),
        if ∀ i : Fin n, B i j₀ = 0 then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun B : Matrix (Fin n) (Fin m) (ZMod q) =>
          ∀ i : Fin n, B i j₀ = 0)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_card, Finset.card_univ]
    have hcardR : ((Finset.univ.filter (fun B : Matrix (Fin n) (Fin m) (ZMod q) =>
        ∀ i : Fin n, B i j₀ = 0)).card : ℝ) * (Fintype.card (Fin n → ZMod q) : ℝ) =
        (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) := by
      exact_mod_cast hcard
    have hMpos : (0 : ℝ) < Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) := by positivity
    have hOpos : (0 : ℝ) < Fintype.card (Fin n → ZMod q) := by positivity
    have hdiv : ((Finset.univ.filter (fun B : Matrix (Fin n) (Fin m) (ZMod q) =>
          ∀ i : Fin n, B i j₀ = 0)).card : ℝ) /
        (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) =
        (Fintype.card (Fin n → ZMod q) : ℝ)⁻¹ := by
      rw [div_eq_iff hMpos.ne', ← hcardR, mul_comm _ (Fintype.card (Fin n → ZMod q) : ℝ),
        ← mul_assoc, inv_mul_cancel₀ hOpos.ne', one_mul]
    exact le_of_eq hdiv

/-! ### Lemma 2, Part 1: Leftover Hash Lemma for Discrete Gaussian Syndromes -/

/-- Expected statistical distance of `syndromeLaw A hσ` from uniform over uniform `A`:
for prime `q`, `σ ≥ 2`, `E_A[dist(syndromeLaw A, U)] ≤ (1 / 2) * √(q^n * (3 / 5)^m)`. -/
theorem expect_dist_syndromeLaw_uniform_le {n m q : ℕ} [Fact (Nat.Prime q)]
    {σ : ℝ} (hσ : 2 ≤ σ) :
    (∑ A : Matrix (Fin n) (Fin m) (ZMod q),
        dist (syndromeLaw A (by linarith : 0 < σ)) (PMF.uniformOfFintype (Fin n → ZMod q))) /
      (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) ≤
      Real.sqrt ((q : ℝ) ^ n * (3 / 5 : ℝ) ^ m) / 2 := by
  classical
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hσpos : 0 < σ := by linarith
  let source : PMF (Fin m → ZMod q) :=
    (discreteGaussianVec m hσpos).map (fun r j => (r j : ZMod q))
  have hsource_eq : source =
      Cslib.Probability.PMF.pi (fun _ : Fin m => (discreteGaussian1D hσpos 0).map Int.cast) := by
    have hrec : ∀ k : ℕ, (discreteGaussianVec k hσpos).map (fun r j => (r j : ZMod q)) =
        Cslib.Probability.PMF.pi (fun _ : Fin k => (discreteGaussian1D hσpos 0).map Int.cast) := by
      intro k
      induction k with
      | zero =>
        ext x
        rw [discreteGaussianVec_zero, PMF.pure_map, Cslib.Probability.PMF.pi_apply]
        have hfun : x = (fun j : Fin 0 => ((Fin.elim0 j : ℤ) : ZMod q)) :=
          funext fun j => Fin.elim0 j
        simp [hfun]
      | succ k ih =>
        ext x
        rw [discreteGaussianVec_succ, PMF.map_bind, PMF.bind_apply,
          Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
        have hstep : ∀ x0 : ℤ,
            ((discreteGaussianVec k hσpos).map (fun xs : Fin k → ℤ =>
                Fin.cons (α := fun _ => ℤ) x0 xs)).map
              (fun (r : Fin (k + 1) → ℤ) j => (r j : ZMod q)) x =
            if (x0 : ZMod q) = x 0 then
              ∏ i : Fin k, ((discreteGaussian1D hσpos 0).map (Int.cast : ℤ → ZMod q)) (x i.succ)
            else 0 := by
          intro x0
          rw [PMF.map_comp]
          have hcons : ((fun r : Fin (k + 1) → ℤ => fun j => (r j : ZMod q)) ∘
              fun xs => Fin.cons x0 xs) =
              (fun ys : Fin k → ZMod q => Fin.cons (x0 : ZMod q) ys) ∘
                (fun xs : Fin k → ℤ => fun j => (xs j : ZMod q)) := by
            funext xs j
            refine Fin.cases ?_ (fun i => ?_) j <;> rfl
          rw [hcons, ← PMF.map_comp, ih, PMF.map_apply]
          by_cases hx0 : (x0 : ZMod q) = x 0
          · simp only [hx0, ↓reduceIte]
            rw [tsum_eq_single (Fin.tail x)]
            · have hct : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
              simp only [hct, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
              rfl
            · intro ys hne
              have hne' : x ≠ Fin.cons (x 0) ys := by
                intro h
                apply hne
                funext j
                have := congrFun h j.succ
                simpa [Fin.tail] using this.symm
              simp [hne']
          · simp only [hx0, ↓reduceIte]
            refine (tsum_congr fun ys => ?_).trans tsum_zero
            have hne' : x ≠ Fin.cons (x0 : ZMod q) ys := fun h => hx0 (by
              simpa using (congrFun h 0).symm)
            simp [hne']
        simp_rw [hstep]
        have hmul : (∑' a : ℤ, discreteGaussian1D hσpos 0 a *
              if (a : ZMod q) = x 0 then
                ∏ i : Fin k, ((discreteGaussian1D hσpos 0).map (Int.cast : ℤ → ZMod q)) (x i.succ)
              else 0) =
            (∑' a : ℤ, if x 0 = (a : ZMod q) then discreteGaussian1D hσpos 0 a else 0) *
              ∏ i : Fin k,
                ((discreteGaussian1D hσpos 0).map (Int.cast : ℤ → ZMod q)) (x i.succ) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => ?_
          by_cases ha : (a : ZMod q) = x 0
          · rw [ha]; simp
          · have ha' : x 0 ≠ (a : ZMod q) := fun h => ha h.symm
            simp [ha, ha']
        rw [hmul, PMF.map_apply]
        congr 1
        refine tsum_congr fun a => ?_
        by_cases h : x 0 = (a : ZMod q) <;> simp [h]
    exact hrec m
  have hmass : ∀ x : Fin m → ZMod q, (source x).toReal ≤ (3 / 5 : ℝ) ^ m := by
    intro x
    rw [hsource_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    calc (∏ i : Fin m, (((discreteGaussian1D hσpos 0).map (Int.cast : ℤ → ZMod q)) (x i)).toReal)
        ≤ ∏ _i : Fin m, (3 / 5 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => ?_)
          have h1 := discreteGaussian1D_mod_le (q := q) (s := σ) (by linarith) (x i)
          have hmin : (2 : ℝ) ≤ min (q : ℝ) σ := le_min (by exact_mod_cast hq2) hσ
          have h2 : (6 / 5 : ℝ) / min (q : ℝ) σ ≤ (6 / 5 : ℝ) / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmin
          linarith
      _ = (3 / 5 : ℝ) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlhl := (isTwoUniversal_matrixMulVec n m q).leftover_hash_of_mass_le source hmass
  have hcardO : (Fintype.card (Fin n → ZMod q) : ℝ) = (q : ℝ) ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcardO] at hlhl
  -- Relate `dist (seededHash unif source (· *ᵥ ·)) (unif × unif)` to the average over `A`.
  have hseeded : seededHash (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))) source
      (fun A x => A *ᵥ x) =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
        (syndromeLaw A hσpos).map (A, ·) := by
    simp only [seededHash, syndromeLaw, source]
    congr 1
    funext A
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hseeded, Cslib.Probability.PMF.dist_bind_pair] at hlhl
  have havg : (∑ A : Matrix (Fin n) (Fin m) (ZMod q),
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) A).toReal *
        dist (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q))) =
      (∑ A : Matrix (Fin n) (Fin m) (ZMod q),
        dist (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q))) /
      (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) := by
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, div_eq_inv_mul]
  rw [havg] at hlhl
  exact hlhl

/-- **Lemma 2, Part 1 (`\label{fourLemma}`, `main.tex:231–236`)**:
Let `n, m, q` be positive integers with `q` prime and `m ≥ 2 n log₂ q`, and let
`σ ≥ √(n + log₂ m)`. Then for all but at most a `2 · 2^{-n / 12}` fraction of matrices
`A ∈ ZMod q ^ (n × m)`, the syndrome distribution `u = A r mod q` (for `r ← D_{ℤ^m, σ}`) is
`2 · 2^{-n / 12}`-close to the uniform distribution over `ZMod q ^ n`. -/
theorem lemma2_syndrome_uniformity {n m q : ℕ} [Fact (Nat.Prime q)]
    (hn : 0 < n) (hm : 2 * (n : ℝ) * Real.logb 2 q ≤ m)
    {σ : ℝ} (hσpos : 0 < σ) (hσ : Real.sqrt ((n : ℝ) + Real.logb 2 m) ≤ σ) :
    ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).toOuterMeasure
      {A | ¬ CloseTo (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q))
        (ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n : ℝ) / 12)))}).toReal ≤
      2 * (2 : ℝ) ^ (-(n : ℝ) / 12) := by
  classical
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hlogq : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hq2R
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  have hlogm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm1
  set ε : ℝ := 2 * (2 : ℝ) ^ (-(n : ℝ) / 12)
  set badSet : Set (Matrix (Fin n) (Fin m) (ZMod q)) :=
    {A | ¬ CloseTo (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q))
      (ENNReal.ofReal ε)}
  let bad := Finset.univ.filter fun A : Matrix (Fin n) (Fin m) (ZMod q) => A ∈ badSet
  have hmeas_eq : ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).toOuterMeasure
      badSet).toReal =
      (bad.card : ℝ) / (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : (∑ A : Matrix (Fin n) (Fin m) (ZMod q),
        badSet.indicator (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))) A) =
        (bad.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ≥0∞)⁻¹ := by
      simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter (p := fun A => A ∈ badSet)]
      calc ∑ A ∈ bad, (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) A)
          = ∑ _A ∈ bad, (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ≥0∞)⁻¹ := by
              refine Finset.sum_congr rfl fun A _ => PMF.uniformOfFintype_apply A
        _ = (bad.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ≥0∞)⁻¹ := by
              simp
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [hmeas_eq]
  have hε_pos : 0 < ε := by positivity
  by_cases hn4 : n < 4
  · -- For `n ≤ 3`, `ε = 2 * 2^(-n/12) > 1`, so the fraction bound `≤ 1 ≤ ε` is immediate.
    have hε_gt1 : 1 ≤ ε := by
      have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 12) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hn4
        linarith
      dsimp [ε]
      linarith
    have hfrac_le1 : (bad.card : ℝ) / (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Finset.card_le_univ bad
    exact hfrac_le1.trans hε_gt1
  · -- For `n ≥ 4`, `σ ≥ √n ≥ 2`, apply `expect_dist_syndromeLaw_uniform_le` + Markov!
    have hn4' : 4 ≤ n := by omega
    have hσ2 : 2 ≤ σ := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) + Real.logb 2 m := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn4'
        linarith
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt ((n : ℝ) + Real.logb 2 m) := Real.sqrt_le_sqrt h4
        _ ≤ σ := hσ
    have hexp := expect_dist_syndromeLaw_uniform_le (n := n) (m := m) (q := q) hσ2
    -- Show `q^n * (3/5)^m ≤ 2^(-n / 3)`.
    have hbound_rad : (q : ℝ) ^ n * (3 / 5 : ℝ) ^ m ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := by
      have hq_eq : (q : ℝ) = (2 : ℝ) ^ (Real.logb 2 q) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      have hqn : (q : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) := by
        conv_lhs => rw [← Real.rpow_natCast, hq_eq, ← Real.rpow_mul (by norm_num), mul_comm]
      have h35_m : (3 / 5 : ℝ) ^ m ≤ (3 / 5 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 q) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm
      have hprod : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) *
          (3 / 5 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 q) =
          (18 / 25 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) := by
        have h35_2 : (3 / 5 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 q) =
            ((3 / 5 : ℝ) ^ (2 : ℝ)) ^ ((n : ℝ) * Real.logb 2 q) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [h35_2, ← Real.mul_rpow (by norm_num) (by norm_num)]
        congr 1
        norm_num
      have h18_le : (18 / 25 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) ≤ (18 / 25 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by nlinarith)
      have h18_lt : (18 / 25 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have h3 : ((18 / 25 : ℝ) ^ (3 : ℕ)) ≤ (1 / 2 : ℝ) := by norm_num
        have hr3 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hposL : 0 ≤ (18 / 25 : ℝ) := by norm_num
        have hposR : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
        by_contra hgt
        push Not at hgt
        have hpow_gt : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) < (18 / 25 : ℝ) ^ (3 : ℕ) :=
          pow_lt_pow_left₀ hgt hposR (by norm_num)
        linarith
      have hfinal : (18 / 25 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := by
        calc (18 / 25 : ℝ) ^ (n : ℝ)
            ≤ ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (n : ℝ) :=
              Real.rpow_le_rpow (by norm_num) h18_lt (by positivity)
          _ = (2 : ℝ) ^ (-(n : ℝ) / 3) := by
              rw [← Real.rpow_mul (by norm_num)]
              congr 1; ring
      calc (q : ℝ) ^ n * (3 / 5 : ℝ) ^ m
          = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) * (3 / 5 : ℝ) ^ m := by rw [hqn]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) * (3 / 5 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 q) :=
            mul_le_mul_of_nonneg_left h35_m (by positivity)
        _ = (18 / 25 : ℝ) ^ ((n : ℝ) * Real.logb 2 q) := hprod
        _ ≤ (18 / 25 : ℝ) ^ (n : ℝ) := h18_le
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := hfinal
    have hsqrt_le : Real.sqrt ((q : ℝ) ^ n * (3 / 5 : ℝ) ^ m) / 2 ≤ ε ^ 2 := by
      have hsq : Real.sqrt ((2 : ℝ) ^ (-(n : ℝ) / 3)) = (2 : ℝ) ^ (-(n : ℝ) / 6) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hε2 : ε ^ 2 = 4 * (2 : ℝ) ^ (-(n : ℝ) / 6) := by
        dsimp [ε]
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 12)) 2, ← Real.rpow_mul (by norm_num)]
        congr 2
        push_cast
        ring
      calc Real.sqrt ((q : ℝ) ^ n * (3 / 5 : ℝ) ^ m) / 2
          ≤ Real.sqrt ((2 : ℝ) ^ (-(n : ℝ) / 3)) / 2 := by gcongr
        _ = (2 : ℝ) ^ (-(n : ℝ) / 6) / 2 := by rw [hsq]
        _ ≤ 4 * (2 : ℝ) ^ (-(n : ℝ) / 6) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 6) := by positivity
            linarith
        _ = ε ^ 2 := hε2.symm
    -- Markov inequality on `bad`: every `A ∈ bad` has `ε < dist (syndromeLaw A) unif`.
    have hmarkov : (bad.card : ℝ) * ε ≤
        ∑ A : Matrix (Fin n) (Fin m) (ZMod q),
          dist (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q)) := by
      calc (bad.card : ℝ) * ε
          = ∑ _A ∈ bad, ε := by simp
        _ ≤ ∑ A ∈ bad, dist (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hnot : ¬ CloseTo (syndromeLaw A hσpos)
                (PMF.uniformOfFintype (Fin n → ZMod q)) (ENNReal.ofReal ε) :=
              (Finset.mem_filter.mp hA).2
            rw [closeTo_ofReal_iff_dist_le hε_pos.le] at hnot
            linarith
        _ ≤ ∑ A : Matrix (Fin n) (Fin m) (ZMod q),
              dist (syndromeLaw A hσpos) (PMF.uniformOfFintype (Fin n → ZMod q)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => dist_nonneg
    have hMpos : (0 : ℝ) < Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) := by positivity
    have hdiv_le : (bad.card : ℝ) * ε / (Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) : ℝ) ≤
        ε ^ 2 :=
      (div_le_div_of_nonneg_right hmarkov hMpos.le).trans (hexp.trans hsqrt_le)
    rw [mul_div_right_comm] at hdiv_le
    nlinarith

end Papers.arxiv_2109_15049
