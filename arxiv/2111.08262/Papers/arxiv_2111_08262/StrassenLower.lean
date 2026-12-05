module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.StrassenTypes

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2111_08262.StrassenHash
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strassen (1991) Lower Bound for Tight Sets (Theorem 35)

This module formalizes the lower bound direction of Theorem 35 (`\label{thm:tight}`, L1896-1902)
in Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`), originally due to Strassen (1991):
for every tight set `Φ ⊆ V^3` and every probability distribution `P` supported on `Φ`,
`\min_{i \in [3]} 2^{H(P_i)} \le \tilde{Q}_{\mathrm{IM}}(\Phi)`.

The proof combines:
1. Empirical type classes `empType`, `jointTypeSet`, and fiber regularity from
   `Papers.arxiv_2111_08262.StrassenTypes`.
2. The random linear hash and pruning construction `exists_isInducedMatching_card_ge_of_isTightSet`
   from `Papers.arxiv_2111_08262.StrassenHash`, paired with a Bertrand prime `p ∈ (K, 2K]` and
   Behrend's `3`-AP-free lower bound `Behrend.roth_lower_bound`.
3. Empirical integer approximation `approxType` of `P`, continuity of finite Shannon entropy, and
   Fekete's limit `tendsto_inducedMatchingNum_supportPow_rpow`.

## Main declarations

* `Papers.arxiv_2111_08262.minMarginalEntropyPow_le_asympInducedMatchingNum_of_isTightSet`:
  Strassen's lower bound half of Theorem 35 (`\label{thm:tight}`), proved under standard Lean
  axioms.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 3.3 (L1896-1902, Theorem 35
  `\label{thm:tight}`).
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology
open scoped BigOperators

/-! ### Finite-`n` induced matching lower bound via Behrend and Bertrand -/

private lemma finite_n_inducedMatching_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} (htight : IsTightSet Φ) {u : Fin 3 → V → ℤ}
    (hu_inj : ∀ i, Function.Injective (u i))
    (hu_sum : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0)
    {U n : ℕ} (hu_bdd : ∀ i v, (u i v).natAbs ≤ U)
    {t : (Fin 3 → V) → ℕ} (ht_supp : ∀ e, t e ≠ 0 → e ∈ Φ) (ht_sum : ∑ e : Fin 3 → V, t e = n) :
    ((minMarginalCard n t : ℝ) / (1600 * ((4 * U + 1 : ℕ) : ℝ) ^ 2)) *
        Real.exp (-4 * Real.sqrt (Real.log (2 *
          ((max (4 * U + 1) (100 * (4 * U + 1) ^ 2 *
            ((jointTypeSet Φ n t).card / minMarginalCard n t + 1)) : ℕ) : ℝ)))) ≤
      (inducedMatchingNum (supportPow Φ n) : ℝ) := by
  let T_star := jointTypeSet Φ n t
  have ht_ne : T_star.Nonempty := jointTypeSet_nonempty ht_supp ht_sum
  let E := T_star.card
  let M_min := minMarginalCard n t
  let q := E / M_min
  let A := 4 * U + 1
  let K := max A (100 * A ^ 2 * (q + 1))
  have hM_pos : 1 ≤ M_min := one_le_minMarginalCard ht_ne
  have hM_dvd : M_min ∣ E := minMarginalCard_dvd_card_jointTypeSet ht_ne
  have hM_le : M_min ≤ E := minMarginalCard_le_card_jointTypeSet ht_ne
  have hq_pos : 1 ≤ q := Nat.div_pos hM_le hM_pos
  have hA_pos : 1 ≤ A := by omega
  have hK_eq : K = 100 * A ^ 2 * (q + 1) := by
    refine max_eq_right ?_
    calc
      A = A * 1 * 1 := by ring
      _ ≤ A * (100 * A) * (q + 1) := by gcongr <;> omega
      _ = 100 * A ^ 2 * (q + 1) := by ring
  have hK_pos : K ≠ 0 := by
    have : 0 < A := by omega
    omega
  obtain ⟨p, hp_prime, hKp, hp2K⟩ := Nat.exists_prime_lt_and_le_two_mul K hK_pos
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp4U : 4 * U < p := by omega
  have hp4 : 4 < p := by
    have hK200 : 200 ≤ K := by
      rw [hK_eq]
      calc
        200 = 100 * 1 * 2 := by norm_num
        _ ≤ 100 * A ^ 2 * (q + 1) := by gcongr <;> [exact one_le_pow₀ hA_pos; omega]
    omega
  have hp_pos : 0 < p := by omega
  obtain ⟨S_AP, hAP_sub, hAP_card, hAP_free⟩ := rothNumberNat_spec ((p + 1) / 2)
  have hqA_p : 100 * (q * A ^ 2) ≤ p := by
    have h1 : 100 * (q * A ^ 2) ≤ 100 * A ^ 2 * (q + 1) := by
      have h2 : 100 * A ^ 2 * (q + 1) = 100 * (q * A ^ 2) + 100 * A ^ 2 := by ring
      omega
    exact h1.trans (hK_eq ▸ hKp).le
  have hq_p : 100 * q ≤ p := by
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA_pos
    have h1 : 100 * q ≤ 100 * (q * A ^ 2) := by
      calc
        100 * q = 100 * (q * 1) := by ring
        _ ≤ 100 * (q * A ^ 2) := by gcongr
    exact h1.trans hqA_p
  have hcoeff : 8 * q * A ^ 2 * p ^ 2 + 4 * q ^ 2 * A ^ 2 * p + 2 * q ^ 3 ≤ p ^ 3 := by
    have ht1 : 10 * (8 * q * A ^ 2 * p ^ 2) ≤ p ^ 3 := by
      calc
        10 * (8 * q * A ^ 2 * p ^ 2) = 80 * (q * A ^ 2) * p ^ 2 := by ring
        _ ≤ 100 * (q * A ^ 2) * p ^ 2 := by gcongr; omega
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hqA_p
        _ = p ^ 3 := by ring
    have ht2 : 10 * (4 * q ^ 2 * A ^ 2 * p) ≤ p ^ 3 := by
      calc
        10 * (4 * q ^ 2 * A ^ 2 * p) = 40 * (q ^ 2 * A ^ 2 * p) := by ring
        _ ≤ 10000 * (q ^ 2 * A ^ 2 * p) := by gcongr; omega
        _ = (100 * q) * (100 * (q * A ^ 2)) * p := by ring
        _ ≤ p * p * p := Nat.mul_le_mul_right p (Nat.mul_le_mul hq_p hqA_p)
        _ = p ^ 3 := by ring
    have ht3 : 10 * (2 * q ^ 3) ≤ p ^ 3 := by
      calc
        10 * (2 * q ^ 3) = 20 * q ^ 3 := by ring
        _ ≤ 1000000 * q ^ 3 := by gcongr; omega
        _ = (100 * q) * (100 * q) * (100 * q) := by ring
        _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hq_p hq_p) hq_p
        _ = p ^ 3 := by ring
    omega
  obtain ⟨D, hD_im, hD_card⟩ := exists_isInducedMatching_card_ge_of_isTightSet
    htight hu_inj hu_sum hu_bdd hp4U hp4 ht_ne hAP_sub hAP_free hcoeff
  have him_le : D.card ≤ inducedMatchingNum (supportPow Φ n) :=
    card_le_inducedMatchingNum (by decide) hD_im
  have hnat_bound : E * rothNumberNat ((p + 1) / 2) ≤
      2 * p ^ 2 * inducedMatchingNum (supportPow Φ n) :=
    (hAP_card ▸ hD_card).trans (Nat.mul_le_mul_left _ him_le)
  have hbehrend : ((p : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) ≤
      (rothNumberNat ((p + 1) / 2) : ℝ) := by
    have hB := Behrend.roth_lower_bound (N := (p + 1) / 2)
    have hp_div : (p : ℝ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
      have h2 : p ≤ 2 * ((p + 1) / 2) := by omega
      have h2r : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hNap_ge2 : (2 : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ (p + 1) / 2)
    have hNap_le_2K : (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast (by omega : (p + 1) / 2 ≤ 2 * K)
    have hsqrt_le : Real.sqrt (Real.log (((p + 1) / 2 : ℕ) : ℝ)) ≤
        Real.sqrt (Real.log (2 * (K : ℝ))) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNap_le_2K)
    have hexp_le : Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) ≤
        Real.exp (-4 * Real.sqrt (Real.log (((p + 1) / 2 : ℕ) : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      ((p : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ))))
        ≤ (((p + 1) / 2 : ℕ) : ℝ) *
            Real.exp (-4 * Real.sqrt (Real.log (((p + 1) / 2 : ℕ) : ℝ))) :=
          mul_le_mul hp_div hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (rothNumberNat ((p + 1) / 2) : ℝ) := hB
  have hreal_bound : (E : ℝ) * ((p : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) ≤
      2 * (p : ℝ) ^ 2 * (inducedMatchingNum (supportPow Φ n) : ℝ) := by
    have hnat_r : (E : ℝ) * (rothNumberNat ((p + 1) / 2) : ℝ) ≤
        2 * (p : ℝ) ^ 2 * (inducedMatchingNum (supportPow Φ n) : ℝ) := by
      exact_mod_cast hnat_bound
    calc
      (E : ℝ) * ((p : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ))))
        = (E : ℝ) * (((p : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ))))) := by
          ring
      _ ≤ (E : ℝ) * (rothNumberNat ((p + 1) / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hbehrend (Nat.cast_nonneg E)
      _ ≤ 2 * (p : ℝ) ^ 2 * (inducedMatchingNum (supportPow Φ n) : ℝ) := hnat_r
  have hp_le_nat : p ≤ 400 * A ^ 2 * q := by
    have hK_le : K ≤ 200 * A ^ 2 * q := by
      rw [hK_eq]
      calc
        100 * A ^ 2 * (q + 1) ≤ 100 * A ^ 2 * (2 * q) := by gcongr; omega
        _ = 200 * A ^ 2 * q := by ring
    exact hp2K.trans ((Nat.mul_le_mul_left 2 hK_le).trans_eq (by ring))
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hM_pos_r : (0 : ℝ) < (M_min : ℝ) := Nat.cast_pos.mpr hM_pos
  have hA_pos_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
  have hq_real : (q : ℝ) = (E : ℝ) / (M_min : ℝ) := by
    dsimp only [q]
    rw [Nat.cast_div hM_dvd hM_pos_r.ne']
  have hp_le_r : (p : ℝ) ≤ 400 * (A : ℝ) ^ 2 * ((E : ℝ) / (M_min : ℝ)) := by
    rw [← hq_real]
    exact_mod_cast hp_le_nat
  have hM_div_le : (M_min : ℝ) / (1600 * (A : ℝ) ^ 2) ≤ (E : ℝ) / (4 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (M_min : ℝ) * (4 * (p : ℝ))
        ≤ (M_min : ℝ) * (4 * (400 * (A : ℝ) ^ 2 * ((E : ℝ) / (M_min : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_pos_r.le
      _ = (E : ℝ) * (1600 * (A : ℝ) ^ 2) := by
          field_simp [hM_pos_r.ne']; ring
  have hdiv_real : ((E : ℝ) / (4 * (p : ℝ))) *
      Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) ≤
      (inducedMatchingNum (supportPow Φ n) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hreal_bound (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ) ^ 2)
    have hLHS : ((E : ℝ) * ((p : ℝ) / 2) *
          Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ))))) / (2 * (p : ℝ) ^ 2) =
        ((E : ℝ) / (4 * (p : ℝ))) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) := by
      field_simp [hp_pos_r.ne']; ring
    have hRHS : (2 * (p : ℝ) ^ 2 * (inducedMatchingNum (supportPow Φ n) : ℝ)) /
          (2 * (p : ℝ) ^ 2) = (inducedMatchingNum (supportPow Φ n) : ℝ) := by
      field_simp [hp_pos_r.ne']
    rwa [hLHS, hRHS] at hdiv
  calc
    ((M_min : ℝ) / (1600 * (A : ℝ) ^ 2)) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ))))
      ≤ ((E : ℝ) / (4 * (p : ℝ))) * Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_right hM_div_le (Real.exp_pos _).le
    _ ≤ (inducedMatchingNum (supportPow Φ n) : ℝ) := hdiv_real

/-! ### Empirical approximation and Theorem 35 lower bound -/

private noncomputable def approxType {V : Type*} [Fintype V] [DecidableEq V]
    (P : PMF (Fin 3 → V)) (e₀ : Fin 3 → V) (n : ℕ) (e : Fin 3 → V) : ℕ :=
  let c₀ : (Fin 3 → V) → ℕ := fun e' ↦ ⌊(n : ℝ) * (P e').toReal⌋₊
  if e = e₀ then c₀ e + (n - ∑ e' : Fin 3 → V, c₀ e') else c₀ e

private lemma sum_approxType {V : Type*} [Fintype V] [DecidableEq V]
    (P : PMF (Fin 3 → V)) (e₀ : Fin 3 → V) (n : ℕ) :
    ∑ e : Fin 3 → V, approxType P e₀ n e = n := by
  let c₀ : (Fin 3 → V) → ℕ := fun e' ↦ ⌊(n : ℝ) * (P e').toReal⌋₊
  have hsum_le_r : ∑ e' : Fin 3 → V, (c₀ e' : ℝ) ≤ (n : ℝ) := by
    calc
      ∑ e' : Fin 3 → V, (c₀ e' : ℝ)
        ≤ ∑ e' : Fin 3 → V, (n : ℝ) * (P e').toReal :=
          Finset.sum_le_sum fun e' _ ↦ Nat.floor_le (by positivity)
      _ = (n : ℝ) * ∑ e' : Fin 3 → V, (P e').toReal := by rw [Finset.mul_sum]
      _ = (n : ℝ) := by rw [P.sum_toReal_eq_one, mul_one]
  have hsum_le : ∑ e' : Fin 3 → V, c₀ e' ≤ n := by exact_mod_cast hsum_le_r
  have hite : ∑ e : Fin 3 → V, approxType P e₀ n e =
      ∑ e : Fin 3 → V, (c₀ e + if e = e₀ then n - ∑ e' : Fin 3 → V, c₀ e' else 0) :=
    Finset.sum_congr rfl fun e _ ↦ by
      by_cases he : e = e₀ <;> simp [approxType, c₀, he]
  rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  exact Nat.add_sub_of_le hsum_le

private lemma approxType_support {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {P : PMF (Fin 3 → V)} (hP : P.support ⊆ Φ)
    {e₀ : Fin 3 → V} (he₀ : e₀ ∈ P.support) (n : ℕ) {e : Fin 3 → V}
    (ht : approxType P e₀ n e ≠ 0) : e ∈ Φ := by
  by_cases he : e = e₀
  · subst he; exact hP he₀
  · simp only [approxType, he, ↓reduceIte] at ht
    have hpos : 0 < (n : ℝ) * (P e).toReal := by
      by_contra hle
      push Not at hle
      have hfl : ⌊(n : ℝ) * (P e).toReal⌋₊ = 0 := Nat.floor_of_nonpos hle
      exact ht hfl
    have hPe_pos : 0 < (P e).toReal := pos_of_mul_pos_right hpos (Nat.cast_nonneg n)
    have hPe_ne : P e ≠ 0 := fun h ↦ by simp [h] at hPe_pos
    exact hP ((P.mem_support_iff e).mpr hPe_ne)

private lemma abs_marginal_empirical_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : PMF (Fin 3 → V)) (e₀ : Fin 3 → V) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin 3) (v : V) :
    |(empiricalPMF hn (marginalCount (approxType P e₀ n) i)
        ((sum_marginalCount (approxType P e₀ n) i).trans (sum_approxType P e₀ n)) v).toReal -
        (P.map (fun e ↦ e i) v).toReal| ≤
      (Fintype.card (Fin 3 → V) : ℝ) * ((Fintype.card (Fin 3 → V) : ℝ) + 1) / (n : ℝ) := by
  let c₀ : (Fin 3 → V) → ℕ := fun e' ↦ ⌊(n : ℝ) * (P e').toReal⌋₊
  let C : ℝ := (Fintype.card (Fin 3 → V) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_le_r : ∑ e' : Fin 3 → V, (c₀ e' : ℝ) ≤ (n : ℝ) := by
    calc
      ∑ e' : Fin 3 → V, (c₀ e' : ℝ)
        ≤ ∑ e' : Fin 3 → V, (n : ℝ) * (P e').toReal :=
          Finset.sum_le_sum fun e' _ ↦ Nat.floor_le (by positivity)
      _ = (n : ℝ) * ∑ e' : Fin 3 → V, (P e').toReal := by rw [Finset.mul_sum]
      _ = (n : ℝ) := by rw [P.sum_toReal_eq_one, mul_one]
  have hsum_le : ∑ e' : Fin 3 → V, c₀ e' ≤ n := by exact_mod_cast hsum_le_r
  have hrem_lt : ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ) < C := by
    rw [Nat.cast_sub hsum_le, Nat.cast_sum]
    have hlt : (n : ℝ) < ∑ e' : Fin 3 → V, ((c₀ e' : ℝ) + 1) := by
      calc
        (n : ℝ) = ∑ e' : Fin 3 → V, (n : ℝ) * (P e').toReal := by
          rw [← Finset.mul_sum, P.sum_toReal_eq_one, mul_one]
        _ < ∑ e' : Fin 3 → V, ((c₀ e' : ℝ) + 1) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨e₀, Finset.mem_univ e₀⟩ fun e' _ ↦ ?_
          exact Nat.lt_floor_add_one _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
    linarith
  have hpt : ∀ e : Fin 3 → V, |(approxType P e₀ n e : ℝ) / (n : ℝ) - (P e).toReal| ≤
      (C + 1) / (n : ℝ) := fun e ↦ by
    have hfl_le : (c₀ e : ℝ) ≤ (n : ℝ) * (P e).toReal := Nat.floor_le (by positivity)
    have hlt_fl : (n : ℝ) * (P e).toReal < (c₀ e : ℝ) + 1 := Nat.lt_floor_add_one _
    have hc_abs : |(c₀ e : ℝ) - (n : ℝ) * (P e).toReal| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have ht_abs : |(approxType P e₀ n e : ℝ) - (n : ℝ) * (P e).toReal| ≤ C + 1 := by
      by_cases he : e = e₀
      · subst he
        simp only [approxType, ite_true, Nat.cast_add]
        have htri := abs_add_le ((c₀ e : ℝ) - (n : ℝ) * (P e).toReal)
          ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ)
        have hrem_nn : (0 : ℝ) ≤ ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ) := Nat.cast_nonneg _
        calc
          |(c₀ e : ℝ) + ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ) - (n : ℝ) * (P e).toReal|
            = |((c₀ e : ℝ) - (n : ℝ) * (P e).toReal) +
                ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ)| := by ring_nf
          _ ≤ |(c₀ e : ℝ) - (n : ℝ) * (P e).toReal| +
                |((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ)| := htri
          _ = |(c₀ e : ℝ) - (n : ℝ) * (P e).toReal| +
                ((n - ∑ e' : Fin 3 → V, c₀ e' : ℕ) : ℝ) := by rw [abs_of_nonneg hrem_nn]
          _ ≤ 1 + C := by linarith
          _ = C + 1 := by ring
      · simp only [approxType, he, ↓reduceIte]
        have hC_nn : 0 ≤ C := Nat.cast_nonneg _
        linarith
    have hdiv : (approxType P e₀ n e : ℝ) / (n : ℝ) - (P e).toReal =
        ((approxType P e₀ n e : ℝ) - (n : ℝ) * (P e).toReal) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right ht_abs hn_pos.le
  have hQ_eq : (empiricalPMF hn (marginalCount (approxType P e₀ n) i)
        ((sum_marginalCount (approxType P e₀ n) i).trans (sum_approxType P e₀ n)) v).toReal =
      ∑ e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v),
        (approxType P e₀ n e : ℝ) / (n : ℝ) := by
    rw [toReal_empiricalPMF_apply, marginalCount_def, Nat.cast_sum, Finset.sum_div]
  have hP_eq : (P.map (fun e ↦ e i) v).toReal =
      ∑ e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v), (P e).toReal := by
    have hmap : P.map (fun e : Fin 3 → V ↦ e i) v =
        ∑ e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v), P e := by
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [eq_comm (a := v)]
      rw [← Finset.sum_filter]
    rw [hmap, ENNReal.toReal_sum fun e _ ↦ P.apply_ne_top e]
  rw [hQ_eq, hP_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v),
        ((approxType P e₀ n e : ℝ) / (n : ℝ) - (P e).toReal)|
      ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v),
          |(approxType P e₀ n e : ℝ) / (n : ℝ) - (P e).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v), (C + 1) / (n : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ hpt e
    _ = ((Finset.univ.filter (fun e : Fin 3 → V ↦ e i = v)).card : ℝ) * ((C + 1) / (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * ((C + 1) / (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [C]
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_univ)
    _ = C * (C + 1) / (n : ℝ) := by ring

private lemma tendsto_add_one_rpow_one_div_atTop :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have hadd1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    hlog_div.comp hadd1
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hinv
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only
    field_simp [hn0]
  have hprod : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hm := h1.mul h2
    rw [zero_mul] at hm
    refine hm.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only
    field_simp [hn0, hn1]
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log ((n : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp hprod
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_one_div]

/-- Strassen (1991) lower bound half of Theorem 35 (`\label{thm:tight}`, L1896-1902):
for any tight set `Φ : Set (Fin 3 → V)` (`[Fintype V]`, `[Nonempty V]`) and any probability
distribution `P : PMF (Fin 3 → V)` supported on `Φ`,
`\min_{i \in [3]} 2^{H(P_i)} \le \tilde{Q}_{\mathrm{IM}}(\Phi)`. -/
theorem minMarginalEntropyPow_le_asympInducedMatchingNum_of_isTightSet
    {V : Type*} [Fintype V] [Nonempty V] {Φ : Set (Fin 3 → V)}
    (htight : IsTightSet Φ) {P : PMF (Fin 3 → V)} (hP : P.support ⊆ Φ) :
    minMarginalEntropyPow (by decide) P ≤ asympInducedMatchingNum Φ := by
  classical
  obtain ⟨u, hu_inj, hu_sum⟩ := isTightSet_iff.mp htight
  let U : ℕ := Finset.univ.sup fun iv : Fin 3 × V ↦ (u iv.1 iv.2).natAbs
  have hu_bdd : ∀ (i : Fin 3) (v : V), (u i v).natAbs ≤ U := fun i v ↦
    Finset.le_sup (f := fun iv : Fin 3 × V ↦ (u iv.1 iv.2).natAbs) (Finset.mem_univ (i, v))
  obtain ⟨e₀, he₀⟩ := P.support_nonempty
  let t : ℕ → (Fin 3 → V) → ℕ := fun n ↦ approxType P e₀ n
  have ht_sum : ∀ n, ∑ e : Fin 3 → V, t n e = n := fun n ↦ sum_approxType P e₀ n
  have ht_supp : ∀ n e, t n e ≠ 0 → e ∈ Φ := fun n e ht ↦ approxType_support hP he₀ n ht
  let Q (n : ℕ) (hn : 1 ≤ n) (i : Fin 3) : PMF V :=
    empiricalPMF hn (marginalCount (t n) i) ((sum_marginalCount (t n) i).trans (ht_sum n))
  let H_n (n : ℕ) (i : Fin 3) : ℝ :=
    if hn : 1 ≤ n then InformationTheory.pmfEntropyBase 2 (Q n hn i) else 0
  have hH_tendsto : ∀ i : Fin 3,
      Tendsto (fun n ↦ H_n n i) atTop
        (𝓝 (InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i))) := fun i ↦ by
    let q_r (n : ℕ) (v : V) : ℝ :=
      if hn : 1 ≤ n then (Q n hn i v).toReal else 0
    have hq_tendsto : ∀ v : V, Tendsto (fun n ↦ q_r n v) atTop
        (𝓝 ((P.map (fun e ↦ e i) v).toReal)) := fun v ↦ by
      let C_err : ℝ := (Fintype.card (Fin 3 → V) : ℝ) * ((Fintype.card (Fin 3 → V) : ℝ) + 1)
      have h_err : Tendsto (fun n : ℕ ↦ C_err / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) h_err)
      simp only [q_r, hn, ↓reduceDIte, Real.norm_eq_abs]
      exact abs_marginal_empirical_sub_le P e₀ hn i v
    have hpi : Tendsto q_r atTop (𝓝 fun v : V ↦ (P.map (fun e ↦ e i) v).toReal) :=
      tendsto_pi_nhds.mpr hq_tendsto
    have hcont : Continuous fun p : V → ℝ ↦
        (∑ v : V, Real.negMulLog (p v)) / Real.log ((2 : ℕ) : ℝ) :=
      Continuous.div_const (continuous_finsetSum _ fun v _ ↦
        Real.continuous_negMulLog.comp (continuous_apply v)) _
    have h_lim := (hcont.continuousAt.tendsto.comp hpi)
    rw [← InformationTheory.pmfEntropyBase_def] at h_lim
    refine h_lim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    simp only [Function.comp_apply, H_n, q_r, hn, ↓reduceDIte, InformationTheory.pmfEntropyBase_def]
  let H_min (n : ℕ) : ℝ := min (H_n n 0) (min (H_n n 1) (H_n n 2))
  have hH_min_tendsto : Tendsto H_min atTop
      (𝓝 (min (InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e 0))
        (min (InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e 1))
          (InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e 2))))) :=
    (hH_tendsto 0).min ((hH_tendsto 1).min (hH_tendsto 2))
  let A_nat : ℕ := 4 * U + 1
  let A_const : ℝ := Real.log (400 * (A_nat : ℝ) ^ 2) + 3 * Real.log (Fintype.card V : ℝ) + 1
  have hA1_r : (1 : ℝ) ≤ (A_nat : ℝ) := by exact_mod_cast (by omega : 1 ≤ A_nat)
  have hA_const_pos : 0 < A_const := by
    have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    have h400 : (1 : ℝ) ≤ 400 * (A_nat : ℝ) ^ 2 := by nlinarith
    have hl1 : 0 ≤ Real.log (400 * (A_nat : ℝ) ^ 2) := Real.log_nonneg h400
    have hl2 : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hV1
    linarith
  let L (n : ℕ) : ℝ :=
    ((2 : ℝ) ^ H_min n / (((n : ℝ) + 1) ^ (1 / (n : ℝ))) ^ Fintype.card V) *
      ((1600 * (A_nat : ℝ) ^ 2)⁻¹) ^ (1 / (n : ℝ)) *
      Real.exp (-4 * Real.sqrt (A_const / (n : ℝ)))
  have hL_le : ∀ᶠ n : ℕ in atTop,
      L n ≤ (inducedMatchingNum (supportPow Φ n) : ℝ) ^ (1 / (n : ℝ)) := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let T_star := jointTypeSet Φ n (t n)
    have ht_ne : T_star.Nonempty := jointTypeSet_nonempty (ht_supp n) (ht_sum n)
    let M_min := minMarginalCard n (t n)
    let q := T_star.card / M_min
    let K := max A_nat (100 * A_nat ^ 2 * (q + 1))
    have hM_le_low : (2 : ℝ) ^ ((n : ℝ) * H_min n) / (n + 1 : ℝ) ^ Fintype.card V ≤
        (M_min : ℝ) := by
      obtain ⟨i₀, hi₀⟩ := exists_minMarginalCard_eq n (t n)
      obtain ⟨x₀, hx₀⟩ := ht_ne
      have hy₀ : x₀ i₀ ∈ empType n (marginalCount (t n) i₀) :=
        (mem_jointTypeSet_iff.mp hx₀).1 i₀
      have hH_le_i₀ : H_min n ≤ InformationTheory.pmfEntropyBase 2 (Q n hn i₀) := by
        have h_eq : H_n n i₀ = InformationTheory.pmfEntropyBase 2 (Q n hn i₀) := by
          simp [H_n, hn]
        rw [← h_eq]
        fin_cases i₀
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) * H_min n) ≤
          (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 (Q n hn i₀)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hH_le_i₀ hn_pos.le)
      have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card V := by positivity
      calc
        (2 : ℝ) ^ ((n : ℝ) * H_min n) / (n + 1 : ℝ) ^ Fintype.card V
          ≤ (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 (Q n hn i₀)) /
              (n + 1 : ℝ) ^ Fintype.card V := div_le_div_of_nonneg_right hpow_le hden_pos.le
        _ ≤ ((empType n (marginalCount (t n) i₀)).card : ℝ) :=
            card_empType_lower_bound hn _ hy₀
        _ = (M_min : ℝ) := by rw [← hi₀]
    have hK_le : 2 * (K : ℝ) ≤ 400 * (A_nat : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (3 * n) := by
      have hM_pos : 1 ≤ M_min := one_le_minMarginalCard ht_ne
      have hM_le : M_min ≤ T_star.card := minMarginalCard_le_card_jointTypeSet ht_ne
      have hq_pos : 1 ≤ q := Nat.div_pos hM_le hM_pos
      have hK_eq : K = 100 * A_nat ^ 2 * (q + 1) := max_eq_right (by
        have hA1 : 1 ≤ A_nat := by omega
        calc
          A_nat = A_nat * 1 * 1 := by ring
          _ ≤ A_nat * (100 * A_nat) * (q + 1) := by gcongr <;> omega
          _ = 100 * A_nat ^ 2 * (q + 1) := by ring)
      have hT_le : T_star.card ≤ Fintype.card V ^ (3 * n) := by
        calc
          T_star.card ≤ Fintype.card (Fin 3 → Fin n → V) := Finset.card_le_univ T_star
          _ = Fintype.card V ^ (3 * n) := by
            simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm n 3]
      have hq_le : q ≤ Fintype.card V ^ (3 * n) := (Nat.div_le_self T_star.card M_min).trans hT_le
      have hnat : 2 * K ≤ 400 * A_nat ^ 2 * Fintype.card V ^ (3 * n) := by
        rw [hK_eq]
        have h1 : q + 1 ≤ 2 * q := by omega
        calc
          2 * (100 * A_nat ^ 2 * (q + 1)) ≤ 2 * (100 * A_nat ^ 2 * (2 * q)) := by gcongr
          _ = 400 * A_nat ^ 2 * q := by ring
          _ ≤ 400 * A_nat ^ 2 * Fintype.card V ^ (3 * n) := by gcongr
      exact_mod_cast hnat
    have h2K_pos : 0 < 2 * (K : ℝ) := by
      have hK_pos : 0 < K := lt_of_lt_of_le (by omega : 0 < A_nat) (le_max_left _ _)
      positivity
    have hlog_le : Real.log (2 * (K : ℝ)) ≤ A_const * (n : ℝ) := by
      have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hA_pos_r : (0 : ℝ) < (A_nat : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul_pos : 0 < 400 * (A_nat : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (3 * n) := by positivity
      calc
        Real.log (2 * (K : ℝ))
          ≤ Real.log (400 * (A_nat : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (3 * n)) :=
            Real.log_le_log h2K_pos hK_le
        _ = Real.log (400 * (A_nat : ℝ) ^ 2) + (3 * n : ℕ) * Real.log (Fintype.card V : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ = Real.log (400 * (A_nat : ℝ) ^ 2) + (n : ℝ) * (3 * Real.log (Fintype.card V : ℝ)) := by
            push_cast; ring
        _ ≤ (n : ℝ) * Real.log (400 * (A_nat : ℝ) ^ 2) +
              (n : ℝ) * (3 * Real.log (Fintype.card V : ℝ)) + (n : ℝ) * 1 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hl1 : 0 ≤ Real.log (400 * (A_nat : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
            nlinarith
        _ = A_const * (n : ℝ) := by dsimp only [A_const]; ring
    have hexp_le : Real.exp (-4 * Real.sqrt (A_const * (n : ℝ))) ≤
        Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith [Real.sqrt_le_sqrt hlog_le])
    have hfin := finite_n_inducedMatching_lower_bound htight hu_inj hu_sum hu_bdd
      (ht_supp n) (ht_sum n)
    have hA_pos_r : (0 : ℝ) < (A_nat : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_inner_pos : 0 < ((2 : ℝ) ^ ((n : ℝ) * H_min n) / (n + 1 : ℝ) ^ Fintype.card V /
        (1600 * (A_nat : ℝ) ^ 2)) * Real.exp (-4 * Real.sqrt (A_const * (n : ℝ))) := by positivity
    have h_inner_le : ((2 : ℝ) ^ ((n : ℝ) * H_min n) / (n + 1 : ℝ) ^ Fintype.card V /
          (1600 * (A_nat : ℝ) ^ 2)) * Real.exp (-4 * Real.sqrt (A_const * (n : ℝ))) ≤
        (inducedMatchingNum (supportPow Φ n) : ℝ) := by
      calc
        ((2 : ℝ) ^ ((n : ℝ) * H_min n) / (n + 1 : ℝ) ^ Fintype.card V /
            (1600 * (A_nat : ℝ) ^ 2)) * Real.exp (-4 * Real.sqrt (A_const * (n : ℝ)))
          ≤ ((M_min : ℝ) / (1600 * (A_nat : ℝ) ^ 2)) *
              Real.exp (-4 * Real.sqrt (Real.log (2 * (K : ℝ)))) :=
            mul_le_mul (div_le_div_of_nonneg_right hM_le_low (by positivity))
              hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ (inducedMatchingNum (supportPow Φ n) : ℝ) := hfin
    have hrpow := Real.rpow_le_rpow h_inner_pos.le h_inner_le (by positivity : 0 ≤ 1 / (n : ℝ))
    refine le_trans ?_ hrpow
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hp1 : ((2 : ℝ) ^ ((n : ℝ) * H_min n)) ^ (1 / (n : ℝ)) = (2 : ℝ) ^ H_min n := by
      rw [← Real.rpow_mul (by norm_num), mul_right_comm, mul_one_div_cancel hn_ne, one_mul]
    have hp2 : (((n + 1 : ℝ) ^ Fintype.card V) ^ (1 / (n : ℝ))) =
        (((n : ℝ) + 1) ^ (1 / (n : ℝ))) ^ Fintype.card V := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm]
    have hp3 : (Real.exp (-4 * Real.sqrt (A_const * (n : ℝ)))) ^ (1 / (n : ℝ)) =
        Real.exp (-4 * Real.sqrt (A_const / (n : ℝ))) := by
      rw [← Real.exp_mul]
      congr 1
      have hsq : Real.sqrt (A_const * (n : ℝ)) * (1 / (n : ℝ)) =
          Real.sqrt (A_const / (n : ℝ)) := by
        rw [Real.sqrt_mul hA_const_pos.le, Real.sqrt_div hA_const_pos.le]
        have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        calc
          Real.sqrt A_const * Real.sqrt (n : ℝ) * (1 / (n : ℝ))
            = Real.sqrt A_const * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
              rw [Real.mul_self_sqrt hn_pos.le]; ring
          _ = Real.sqrt A_const / Real.sqrt (n : ℝ) := by field_simp [hsn_ne]
      linarith
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, div_eq_mul_inv,
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity), hp1, hp2, hp3]
  have hL_tendsto : Tendsto L atTop (𝓝 (minMarginalEntropyPow (by decide) P)) := by
    let H (i : Fin 3) : ℝ := InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i)
    have ht1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ H_min n) atTop
        (𝓝 ((2 : ℝ) ^ min (H 0) (min (H 1) (H 2)))) :=
      (Continuous.rpow continuous_const continuous_id
        (fun _ ↦ Or.inl (by norm_num))).continuousAt.tendsto.comp hH_min_tendsto
    have ht2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (1 / (n : ℝ))) ^ Fintype.card V) atTop
        (𝓝 ((1 : ℝ) ^ Fintype.card V)) :=
      (continuous_pow (Fintype.card V)).continuousAt.tendsto.comp tendsto_add_one_rpow_one_div_atTop
    rw [one_pow] at ht2
    have hA_inv_pos : (0 : ℝ) < (1600 * (A_nat : ℝ) ^ 2)⁻¹ := by positivity
    have ht3 : Tendsto (fun n : ℕ ↦ ((1600 * (A_nat : ℝ) ^ 2)⁻¹) ^ (1 / (n : ℝ))) atTop
        (𝓝 (((1600 * (A_nat : ℝ) ^ 2)⁻¹) ^ (0 : ℝ))) :=
      (ContinuousAt.rpow continuousAt_const continuousAt_id
        (Or.inl hA_inv_pos.ne')).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at ht3
    have ht4 : Tendsto (fun n : ℕ ↦ Real.exp (-4 * Real.sqrt (A_const / (n : ℝ)))) atTop
        (𝓝 (Real.exp (-4 * Real.sqrt 0))) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ A_const / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsqrt0 : Tendsto (fun n : ℕ ↦ -4 * Real.sqrt (A_const / (n : ℝ))) atTop
          (𝓝 (-4 * Real.sqrt 0)) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv0)
      exact Real.continuous_exp.continuousAt.tendsto.comp hsqrt0
    rw [Real.sqrt_zero, mul_zero, Real.exp_zero] at ht4
    have hprod := ((ht1.div ht2 one_ne_zero).mul ht3).mul ht4
    rw [div_one, mul_one, mul_one] at hprod
    have hlim_eq : (2 : ℝ) ^ min (H 0) (min (H 1) (H 2)) = minMarginalEntropyPow (by decide) P := by
      refine le_antisymm ?_ ?_
      · refine le_minMarginalEntropyPow (by decide) fun i ↦
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      · rcases le_total (H 1) (H 2) with h12 | h21
        · rcases le_total (H 0) (H 1) with h01 | h10
          · simpa [H, min_eq_left h12, min_eq_left h01] using
              minMarginalEntropyPow_le (by decide) P 0
          · simpa [H, min_eq_left h12, min_eq_right h10] using
              minMarginalEntropyPow_le (by decide) P 1
        · rcases le_total (H 0) (H 2) with h02 | h20
          · simpa [H, min_eq_right h21, min_eq_left h02] using
              minMarginalEntropyPow_le (by decide) P 0
          · simpa [H, min_eq_right h21, min_eq_right h20] using
              minMarginalEntropyPow_le (by decide) P 2
    change Tendsto L atTop (𝓝 ((2 : ℝ) ^ min (H 0) (min (H 1) (H 2)))) at hprod
    rwa [hlim_eq] at hprod
  exact le_of_tendsto_of_tendsto hL_tendsto
    (tendsto_inducedMatchingNum_supportPow_rpow (by decide) Φ) hL_le

end Papers.arxiv_2111_08262
