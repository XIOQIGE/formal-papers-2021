module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.BinarySplitting
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Waring Rank and Sylvester's Hyperbolic Rank Theorem

Comparison of real and complex Waring ranks, the general degree bound over `ℝ`, and Sylvester's
theorem on hyperbolic binary forms:
1. **Complex vs. real comparison (`waringRank_complex_le_real`)**: `rk_ℂ(F) ≤ rk_ℝ(F)`.
2. **Degree bound (`waringRank_real_le_degree`)**: every real binary form of degree `d ≥ 1` has
   real Waring rank at most `d`.
3. **Sylvester's hyperbolic theorem (`sylvester_hyperbolic_real_waringRank`)**: if a real binary
   form `F` of degree `d ≥ 3` splits completely into real linear factors and is not a `d`-th power
   of a linear form, then `rk_ℝ(F) = d`.

## Main declarations

- `Papers.arxiv_2106_15658.waringRank_complex_le_real`
- `Papers.arxiv_2106_15658.waringRank_real_le_degree`
- `Papers.arxiv_2106_15658.sylvester_hyperbolic_real_waringRank`

## Source correspondence

- Theorem 3.2 (`thr:maximal-rank-forms`): `sylvester_hyperbolic_real_waringRank` (with
  supporting bounds `waringRank_complex_le_real` and `waringRank_real_le_degree`).
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 5. Real Waring Rank and Sylvester's Hyperbolic Rank Theorem -/

section RealWaringRank

/-- The complex Waring rank of a real binary form never exceeds its real Waring rank. -/
theorem waringRank_complex_le_real {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    MvPolynomial.waringRank (F.map Complex.ofRealHom) d ≤ MvPolynomial.waringRank F d := by
  obtain ⟨α, v, hv, hdecomp⟩ := hasWaringDecomp_waringRank hF
  refine waringRank_le_of_hasWaringDecomp
    ⟨fun i ↦ Complex.ofRealHom (α i), fun i j ↦ Complex.ofRealHom (v i j),
      fun i h0 ↦ hv i (funext fun j ↦ Complex.ofReal_injective (congrFun h0 j)), ?_⟩
  conv_lhs => rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [linearForm_def, Fin.sum_univ_two]

private lemma prod_X0_sub_splits {K : Type*} [Field K] {d : ℕ} (t : Fin d → K) :
    splitsIntoLinearFactors (∏ i : Fin d, (X 0 - C (t i) * X 1)) d := by
  rw [splitsIntoLinearFactors_iff]
  refine ⟨1, fun i ↦ ![1, -t i], one_ne_zero, fun i h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
  rw [map_one, one_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]

private lemma prod_X0_sub_squarefree {K : Type*} [Field K] {d : ℕ} {t : Fin d → K}
    (ht : Function.Injective t) :
    Squarefree (∏ i : Fin d, (X 0 - C (t i) * X 1) : MvPolynomial (Fin 2) K) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0_prime : Prime (X 0 - C (t 0) * X 1 : MvPolynomial (Fin 2) K) := by
      have hlin : X 0 - C (t 0) * X 1 = linearForm ![1, -t 0] := by
        simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hlin]
      exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))).prime
    have hcop : IsRelPrime (X 0 - C (t 0) * X 1 : MvPolynomial (Fin 2) K)
        (∏ i : Fin d, (X 0 - C (t i.succ) * X 1)) := by
      refine h0_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨j, _, hj⟩ := h0_prime.exists_mem_finset_dvd hdvd
      obtain ⟨q, hq⟩ := hj
      have hev := congrArg (eval ![t 0, 1]) hq
      simp only [map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, sub_self, zero_mul] at hev
      exact Fin.succ_ne_zero j (ht (sub_eq_zero.mp hev)).symm
    exact squarefree_mul_of_isRelPrime hcop h0_prime.squarefree
      (ih (ht.comp (Fin.succ_injective d)))

private lemma homogenize_prod_X_sub_C {K : Type*} [Field K] :
    ∀ {n : ℕ} (t : Fin n → K),
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (t i))).homogenize n =
        ∏ i : Fin n, (X 0 - C (t i) * X 1)
  | 0, _ => by simp
  | n + 1, t => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hdeg1 : (Polynomial.X - Polynomial.C (t 0)).natDegree ≤ 1 :=
      (Polynomial.natDegree_X_sub_C (t 0)).le
    have hdegn : (∏ i : Fin n, (Polynomial.X - Polynomial.C (t i.succ))).natDegree ≤ n :=
      (Polynomial.natDegree_prod_le _ _).trans (by simp)
    have hmul := Polynomial.homogenize_mul _ _ hdeg1 hdegn
    rw [Nat.add_comm 1 n] at hmul
    rw [hmul, homogenize_X_sub_C, homogenize_prod_X_sub_C (fun i ↦ t i.succ)]
    congr 1
    simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]

/-- Every real binary form of degree `d ≥ 1` has real Waring rank at most `d`. -/
theorem waringRank_real_le_degree {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) :
    MvPolynomial.waringRank F d ≤ d := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ fischerBilin (Fin 2) ℝ g F
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let t₀ : Fin m → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ)
  let g₀ : MvPolynomial (Fin 2) ℝ := ∏ k : Fin m, (X 0 - C (t₀ k) * X 1)
  let a : ℝ := φ (X 0 * g₀)
  let b : ℝ := φ (X 1 * g₀)
  by_cases hb : b = 0
  · let g : MvPolynomial (Fin 2) ℝ := X 1 * g₀
    have hg_split : splitsIntoLinearFactors g (m + 1) := by
      rw [splitsIntoLinearFactors_iff]
      refine ⟨1, Fin.cases ![0, 1] (fun k ↦ ![1, -t₀ k]), one_ne_zero, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · exact fun h0 ↦ one_ne_zero (congrFun h0 1)
        · exact fun k h0 ↦ one_ne_zero (congrFun h0 0)
      · dsimp only [g, g₀]
        rw [map_one, one_mul, Fin.prod_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        congr 1
        · simp [linearForm_def, Fin.sum_univ_two]
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
    have hg_in : g ∈ apolarIdeal F := by
      rw [mem_apolarIdeal_iff, diffOp_eq_C_fischerBilin hg_split.isHomogeneous hF]
      change C b = 0; rw [hb, map_zero]
    have hg_sq : Squarefree g := by
      have hX1_prime : Prime (X 1 : MvPolynomial (Fin 2) ℝ) := by
        have hlin : (X 1 : MvPolynomial (Fin 2) ℝ) = linearForm ![0, 1] := by
          simp [linearForm_def, Fin.sum_univ_two]
        rw [hlin]
        exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 1))).prime
      have hcop : IsRelPrime (X 1 : MvPolynomial (Fin 2) ℝ) g₀ := by
        refine hX1_prime.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
        obtain ⟨j, _, hj⟩ := hX1_prime.exists_mem_finset_dvd hdvd
        obtain ⟨q, hq⟩ := hj
        have hev := congrArg (eval ![1, 0]) hq
        simp only [map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, sub_zero, zero_mul] at hev
        exact one_ne_zero hev
      have ht₀_inj : Function.Injective t₀ := fun i j hij ↦ by
        have hnat : i.1 + 1 = j.1 + 1 := Nat.cast_injective hij
        exact Fin.ext (by omega)
      have hg₀_sq : Squarefree g₀ := prod_X0_sub_squarefree ht₀_inj
      exact squarefree_mul_of_isRelPrime hcop hX1_prime.squarefree hg₀_sq
    exact waringRank_le_of_splits_squarefree_mem_apolar hF hg_in hg_split hg_sq
  · let c : Fin (m + 2) → ℝ := fun i ↦
      if i.1 = 0 then min 0 (a / b) - 1
      else if i.1 = m + 1 then max ((m + 1 : ℕ) : ℝ) (a / b) + 1
      else (i.1 : ℝ)
    have hc0 : c 0 = min 0 (a / b) - 1 := by simp [c]
    have hclast : c (Fin.last (m + 1)) = max ((m + 1 : ℕ) : ℝ) (a / b) + 1 := by
      simp [c]
    have hc_mono : StrictMono c := by
      intro i j hij
      have hij' : i.1 < j.1 := hij
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := by omega
        have hci : c i ≤ -1 := by
          simp only [c, hi0, ↓reduceIte]
          linarith [min_le_left 0 (a / b)]
        by_cases hjl : j.1 = m + 1
        · have hcj : 1 ≤ c j := by
            dsimp only [c]; rw [ite_eq_right hj0, ite_eq_left hjl]
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith [le_max_left ((m + 1 : ℕ) : ℝ) (a / b)]
          linarith
        · have hcj : (1 : ℝ) ≤ c j := by
            dsimp only [c]; rw [ite_eq_right hj0, ite_eq_right hjl]
            exact_mod_cast (by omega : 1 ≤ j.1)
          linarith
      · have hil : i.1 ≠ m + 1 := by omega
        have hj0 : j.1 ≠ 0 := by omega
        have hci : c i = (i.1 : ℝ) := by
          dsimp only [c]; rw [ite_eq_right hi0, ite_eq_right hil]
        by_cases hjl : j.1 = m + 1
        · have hcj : ((m + 1 : ℕ) : ℝ) + 1 ≤ c j := by
            dsimp only [c]; rw [ite_eq_right hj0, ite_eq_left hjl]
            linarith [le_max_left ((m + 1 : ℕ) : ℝ) (a / b)]
          have him : (i.1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 < m + 1)
          linarith
        · have hcj : c j = (j.1 : ℝ) := by
            dsimp only [c]; rw [ite_eq_right hj0, ite_eq_right hjl]
          rw [hci, hcj]; exact_mod_cast hij'
    let L : Fin (m + 2) → MvPolynomial (Fin 2) ℝ := fun j ↦
      ∏ k ∈ Finset.univ.erase j, (X 0 - C (c k) * X 1)
    have hmid : ∏ k ∈ (Finset.univ.erase (0 : Fin (m + 2))).erase (Fin.last (m + 1)),
        (X 0 - C (c k) * X 1) = g₀ := by
      refine (Finset.prod_bij (fun (k : Fin m) _ ↦ (⟨k.1 + 1, by omega⟩ : Fin (m + 2)))
        (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ by
          have hk1 : k.1 ≠ m + 1 := fun h ↦
            (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hk0 : k.1 ≠ 0 := fun h ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
          exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun k _ ↦ by
          have h1 : k.1 + 1 ≠ 0 := by omega
          have h2 : k.1 + 1 ≠ m + 1 := by omega
          have hck : c ⟨k.1 + 1, by omega⟩ = t₀ k := by
            dsimp only [c, t₀]; rw [ite_eq_right h1, ite_eq_right h2]
          rw [hck])).symm
    have hL0 : L 0 = (X 0 - C (c (Fin.last (m + 1))) * X 1) * g₀ := by
      have hmem : Fin.last (m + 1) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero m), Finset.mem_univ _⟩
      dsimp only [L]
      rw [← Finset.mul_prod_erase _ _ hmem, hmid]
    have hLlast : L (Fin.last (m + 1)) = (X 0 - C (c 0) * X 1) * g₀ := by
      have hmem : (0 : Fin (m + 2)) ∈ Finset.univ.erase (Fin.last (m + 1)) :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero m).symm, Finset.mem_univ _⟩
      dsimp only [L]
      rw [← Finset.mul_prod_erase _ _ hmem, Finset.erase_right_comm, hmid]
    have hφL0 : φ (L 0) = a - c (Fin.last (m + 1)) * b := by
      rw [hL0, sub_mul, mul_assoc, ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul]
    have hφLlast : φ (L (Fin.last (m + 1))) = a - c 0 * b := by
      rw [hLlast, sub_mul, mul_assoc, ← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul]
    have hprod_neg : φ (L 0) * φ (L (Fin.last (m + 1))) < 0 := by
      have h1 : a / b - c (Fin.last (m + 1)) < 0 := by
        rw [hclast]; linarith [le_max_right ((m + 1 : ℕ) : ℝ) (a / b)]
      have h2 : 0 < a / b - c 0 := by
        rw [hc0]; linarith [min_le_right 0 (a / b)]
      have hfac : φ (L 0) * φ (L (Fin.last (m + 1))) =
          b ^ 2 * (a / b - c (Fin.last (m + 1))) * (a / b - c 0) := by
        rw [hφL0, hφLlast]; field_simp [hb]
      rw [hfac]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) h1) h2
    have hex_sign : ∃ jpos jneg : Fin (m + 2),
        jpos ≠ jneg ∧ 0 < φ (L jpos) ∧ φ (L jneg) < 0 := by
      by_cases h0 : 0 < φ (L 0)
      · refine ⟨0, Fin.last (m + 1), Fin.ne_of_val_ne (Nat.succ_ne_zero m).symm, h0, ?_⟩
        nlinarith
      · have h0' : φ (L 0) < 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt h0) with hlt | heq
          · exact hlt
          · rw [heq, zero_mul] at hprod_neg; exact absurd hprod_neg (lt_irrefl 0)
        refine ⟨Fin.last (m + 1), 0, Fin.ne_of_val_ne (Nat.succ_ne_zero m), ?_, h0'⟩
        nlinarith
    obtain ⟨jpos, jneg, hj_ne, hjpos, hjneg⟩ := hex_sign
    let rest : ℝ := ∑ j ∈ (Finset.univ.erase jpos).erase jneg, φ (L j)
    let w : Fin (m + 2) → ℝ := fun j ↦
      if j = jpos then (|rest| + 1) / φ (L jpos)
      else if j = jneg then (rest + |rest| + 1) / (-φ (L jneg))
      else 1
    have hw_pos : ∀ j : Fin (m + 2), 0 < w j := fun j ↦ by
      dsimp only [w]
      split_ifs
      · exact div_pos (by linarith [abs_nonneg rest]) hjpos
      · exact div_pos (by linarith [neg_le_abs rest]) (neg_pos.mpr hjneg)
      · exact zero_lt_one
    have hw_sum : ∑ j : Fin (m + 2), w j * φ (L j) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jpos),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ jneg⟩)]
      have hrest_eq : ∑ j ∈ (Finset.univ.erase jpos).erase jneg, w j * φ (L j) = rest := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j ≠ jneg := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ jpos := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [w, hj1, hj2]
      rw [hrest_eq]
      have hwpos : w jpos * φ (L jpos) = |rest| + 1 := by
        dsimp only [w]; rw [ite_eq_left rfl, div_mul_cancel₀ _ hjpos.ne']
      have hwneg : w jneg * φ (L jneg) = -(rest + |rest| + 1) := by
        dsimp only [w]; rw [ite_eq_right hj_ne.symm, ite_eq_left rfl, div_neg, neg_mul,
          div_mul_cancel₀ _ hjneg.ne]
      rw [hwpos, hwneg]; ring
    let g : MvPolynomial (Fin 2) ℝ := ∑ j : Fin (m + 2), C (w j) * L j
    have hL_hom : ∀ j : Fin (m + 2), (L j).IsHomogeneous (m + 1) := fun j ↦ by
      have hprod := IsHomogeneous.prod (Finset.univ.erase j)
        (fun k ↦ (X 0 - C (c k) * X 1 : MvPolynomial (Fin 2) ℝ)) (fun _ ↦ 1) fun k _ ↦ by
          have hlin : X 0 - C (c k) * X 1 = linearForm ![1, -c k] := by
            simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
          rw [hlin]; exact isHomogeneous_linearForm _
      simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using hprod
    have hg_hom : g.IsHomogeneous (m + 1) :=
      IsHomogeneous.sum Finset.univ _ (m + 1) fun j _ ↦ by
        simpa using (isHomogeneous_C (σ := Fin 2) (w j)).mul (hL_hom j)
    have hg_in : g ∈ apolarIdeal F := by
      rw [mem_apolarIdeal_iff, diffOp_eq_C_fischerBilin hg_hom hF]
      have hφg : φ g = 0 := by
        simp only [g, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]
        exact hw_sum
      change C (φ g) = 0; rw [hφg, map_zero]
    let p : Polynomial ℝ := dehomogX1 g
    have hp_eq : p = ∑ j : Fin (m + 2), Polynomial.C (w j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (c k)) := by
      simp only [p, g, L, dehomogX1_sum, dehomogX1_mul, dehomogX1_C, dehomogX1_prod]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hlin : X 0 - C (c k) * X 1 = linearForm ![1, -c k] := by
        simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
      rw [hlin, dehomogX1_linearForm]
      simp [sub_eq_add_neg]
    have hp_eval : ∀ i : Fin (m + 2),
        p.eval (c i) = w i * ∏ k ∈ Finset.univ.erase i, (c i - c k) := fun i ↦ by
      rw [hp_eq, poly_eval_sum, Finset.sum_eq_single i]
      · simp [Polynomial.eval_prod]
      · intro j _ hji
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hp_sign : ∀ i : Fin (m + 2), 0 < (-1 : ℝ) ^ (m + 1 - i.1) * p.eval (c i) := fun i ↦ by
      rw [hp_eval i]
      let Slt : Finset (Fin (m + 2)) := Finset.univ.filter (· < i)
      let Sgt : Finset (Fin (m + 2)) := Finset.univ.filter (i < ·)
      have hunion : Finset.univ.erase i = Slt ∪ Sgt := by
        ext k; simp only [Slt, Sgt, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦
        (lt_asymm h1) h2
      have hcard : Sgt.card = m + 1 - i.1 := by
        have hlt_card : Slt.card = i.1 := by
          have hbij : Finset.card (Finset.univ : Finset (Fin i.1)) = Slt.card :=
            Finset.card_bij (fun (t : Fin i.1) _ ↦ (⟨t.1, by omega⟩ : Fin (m + 2)))
              (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr t.2⟩)
              (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
              (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _,
                Fin.ext rfl⟩)
          simpa using hbij.symm
        have herase_card : (Finset.univ.erase i).card = m + 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        rw [hunion, Finset.card_union_of_disjoint hdisj, hlt_card] at herase_card
        omega
      have hprod_lt : 0 < ∏ k ∈ Slt, (c i - c k) :=
        Finset.prod_pos fun k hk ↦ sub_pos.mpr (hc_mono (Finset.mem_filter.mp hk).2)
      have hprod_gt : ∏ k ∈ Sgt, (c i - c k) =
          (-1 : ℝ) ^ (m + 1 - i.1) * ∏ k ∈ Sgt, (c k - c i) := by
        calc ∏ k ∈ Sgt, (c i - c k)
            = ∏ k ∈ Sgt, ((-1 : ℝ) * (c k - c i)) :=
              Finset.prod_congr rfl fun k _ ↦ by ring
          _ = (-1 : ℝ) ^ Sgt.card * ∏ k ∈ Sgt, (c k - c i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = (-1 : ℝ) ^ (m + 1 - i.1) * ∏ k ∈ Sgt, (c k - c i) := by rw [hcard]
      have hprod_gt_pos : 0 < ∏ k ∈ Sgt, (c k - c i) :=
        Finset.prod_pos fun k hk ↦ sub_pos.mpr (hc_mono (Finset.mem_filter.mp hk).2)
      rw [hunion, Finset.prod_union hdisj, hprod_gt]
      have hsq1 : (-1 : ℝ) ^ (m + 1 - i.1) * (-1 : ℝ) ^ (m + 1 - i.1) = 1 := by
        rw [← mul_pow]; norm_num
      have hrearr : (-1 : ℝ) ^ (m + 1 - i.1) *
            (w i * ((∏ k ∈ Slt, (c i - c k)) *
              ((-1 : ℝ) ^ (m + 1 - i.1) * ∏ k ∈ Sgt, (c k - c i)))) =
          ((-1 : ℝ) ^ (m + 1 - i.1) * (-1 : ℝ) ^ (m + 1 - i.1)) *
            (w i * ((∏ k ∈ Slt, (c i - c k)) * ∏ k ∈ Sgt, (c k - c i))) := by ring
      rw [hrearr, hsq1, one_mul]
      exact mul_pos (hw_pos i) (mul_pos hprod_lt hprod_gt_pos)
    have hex_root : ∀ i : Fin (m + 1),
        ∃ r ∈ Set.Ioo (c i.castSucc) (c i.succ), p.eval r = 0 := fun i ↦ by
      have h1 := hp_sign i.castSucc
      have h2 := hp_sign i.succ
      have hsub : m + 1 - i.castSucc.1 = (m + 1 - i.succ.1) + 1 := by
        simp [Fin.val_castSucc, Fin.val_succ]; omega
      have hmul_neg : p.eval (c i.castSucc) * p.eval (c i.succ) < 0 := by
        have hpos := mul_pos h1 h2
        rw [hsub, pow_succ] at hpos
        have hsq : (-1 : ℝ) ^ (m + 1 - i.succ.1) * (-1 : ℝ) ^ (m + 1 - i.succ.1) = 1 := by
          rw [← mul_pow]; norm_num
        have hrearr : (-1 : ℝ) ^ (m + 1 - i.succ.1) * (-1) * p.eval (c i.castSucc) *
              ((-1 : ℝ) ^ (m + 1 - i.succ.1) * p.eval (c i.succ)) =
            -((-1 : ℝ) ^ (m + 1 - i.succ.1) * (-1 : ℝ) ^ (m + 1 - i.succ.1) *
              (p.eval (c i.castSucc) * p.eval (c i.succ))) := by ring
        rw [hrearr, hsq, one_mul] at hpos
        linarith
      have hcle : c i.castSucc ≤ c i.succ := (hc_mono i.castSucc_lt_succ).le
      by_cases hpos : 0 < p.eval (c i.castSucc)
      · have hneg : p.eval (c i.succ) < 0 := by nlinarith
        exact intermediate_value_Ioo' hcle p.continuous.continuousOn ⟨hneg, hpos⟩
      · have hneg : p.eval (c i.castSucc) < 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hpos) with hlt | heq
          · exact hlt
          · rw [heq, zero_mul] at hmul_neg; exact absurd hmul_neg (lt_irrefl 0)
        have hpos' : 0 < p.eval (c i.succ) := by nlinarith
        exact intermediate_value_Ioo hcle p.continuous.continuousOn ⟨hneg, hpos'⟩
    choose r hr_mem hr_root using hex_root
    have hr_mono : StrictMono r := fun i j hij ↦ by
      have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      calc r i < c i.succ := (hr_mem i).2
        _ ≤ c j.castSucc := hc_mono.monotone hle
        _ < r j := (hr_mem j).1
    let q : Polynomial ℝ := ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (r i))
    have hq_dvd : q ∣ p := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hr_root i)
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hr_mono.injective.ne hij)))
    obtain ⟨u, hu⟩ := hq_dvd
    have hp0 : p ≠ 0 := fun h0 ↦ by
      have h := hp_sign 0; rw [h0, Polynomial.eval_zero, mul_zero] at h; exact lt_irrefl 0 h
    have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    have hu0 : u ≠ 0 := fun h0 ↦ hp0 (by rw [hu, h0, mul_zero])
    have hq_deg : q.natDegree = m + 1 := by
      rw [Polynomial.natDegree_prod _ _ (fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp
    have hp_deg : p.natDegree ≤ m + 1 := dehomogX1_natDegree_le hg_hom
    have hu_deg : u.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hq0 hu0
      rw [← hu, hq_deg] at hmul
      omega
    have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
    have hu0_coeff : u.coeff 0 ≠ 0 := fun h0 ↦ hu0 (by rw [hu_eq, h0, map_zero])
    have hp_fac : p = Polynomial.C (u.coeff 0) * q := by
      calc p = q * u := hu
        _ = q * Polynomial.C (u.coeff 0) := by rw [← hu_eq]
        _ = Polynomial.C (u.coeff 0) * q := mul_comm _ _
    have hg_fac : g = C (u.coeff 0) * ∏ i : Fin (m + 1), (X 0 - C (r i) * X 1) := by
      have hhom := congrArg (fun f : Polynomial ℝ ↦ f.homogenize (m + 1)) hp_fac
      rw [homogenize_dehomogX1 hg_hom, Polynomial.homogenize_C_mul, homogenize_prod_X_sub_C] at hhom
      exact hhom
    have hg_split : splitsIntoLinearFactors g (m + 1) := by
      rw [hg_fac, splitsIntoLinearFactors_iff]
      refine ⟨u.coeff 0, fun i ↦ ![1, -r i], hu0_coeff, fun i h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [linearForm_def, Fin.sum_univ_two, sub_eq_add_neg]
    have hg_sq : Squarefree g := by
      rw [hg_fac]
      have hu_unit : IsUnit (C (u.coeff 0) : MvPolynomial (Fin 2) ℝ) :=
        (isUnit_iff_ne_zero.mpr hu0_coeff).map C
      exact squarefree_mul_of_isRelPrime hu_unit.isRelPrime_left hu_unit.squarefree
        (prod_X0_sub_squarefree hr_mono.injective)
    exact waringRank_le_of_splits_squarefree_mem_apolar hF hg_in hg_split hg_sq

private lemma splits_reflect {K : Type*} [Field K] {f : Polynomial K} {N : ℕ}
    (hf : Polynomial.Splits f) (hdeg : f.natDegree ≤ N) :
    Polynomial.Splits (f.reflect N) := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  let m : ℕ := f.roots.card
  have hcard : m = f.natDegree := hf.natDegree_eq_card_roots.symm
  have hprod_deg : (f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree ≤ m :=
    (Polynomial.natDegree_multiset_prod_le _).trans (by simp [m, Multiset.map_map])
  have hlin_ref : ∀ r : K,
      (Polynomial.X - Polynomial.C r).reflect 1 = 1 - Polynomial.C r * Polynomial.X := fun r ↦ by
    rw [sub_eq_add_neg, Polynomial.reflect_add, ← Polynomial.C_neg, Polynomial.reflect_C,
      show (Polynomial.X : Polynomial K) = Polynomial.X ^ 1 by simp,
      Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl]
    simp [sub_eq_add_neg]
  have hmult_ref : ∀ (s : Multiset K),
      (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.reflect s.card =
        (s.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have hs_deg : (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree ≤ s.card :=
        (Polynomial.natDegree_multiset_prod_le _).trans (by simp [Multiset.map_map])
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm,
        Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C a).le hs_deg,
        hlin_ref a, ih, Multiset.map_cons, Multiset.prod_cons]
  have href_eq : f.reflect N =
      Polynomial.C f.leadingCoeff *
        ((f.roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod *
          Polynomial.X ^ (N - m)) := by
    have hmN : m + (N - m) = N := Nat.add_sub_of_le (hcard ▸ hdeg)
    calc
      f.reflect N =
          (Polynomial.C f.leadingCoeff *
            ((f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod * 1)).reflect
            (m + (N - m)) := by rw [hmN, mul_one, ← hf.eq_prod_roots]
      _ = Polynomial.C f.leadingCoeff *
            ((f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.reflect m *
              (1 : Polynomial K).reflect (N - m)) := by
          rw [Polynomial.reflect_C_mul, Polynomial.reflect_mul _ _ hprod_deg (by simp)]
      _ = Polynomial.C f.leadingCoeff *
            ((f.roots.map fun r ↦ 1 - Polynomial.C r * Polynomial.X).prod *
              Polynomial.X ^ (N - m)) := by rw [hmult_ref, Polynomial.reflect_one]
  rw [href_eq]
  refine (Polynomial.Splits.C _).mul (Polynomial.Splits.mul ?_ (Polynomial.Splits.X_pow _))
  refine Polynomial.Splits.multisetProd fun p hp ↦ ?_
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hlin : 1 - Polynomial.C r * Polynomial.X =
        Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
      simp [mul_sub, ← map_mul, mul_inv_cancel₀ hr0]; ring
    rw [hlin]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)

private lemma sum_C_mul_X_sub_C_pow_ne_zero {s e : ℕ} (hs : 1 ≤ s) (hse : s ≤ e + 1)
    {x c : Fin s → ℝ} (hx : StrictMono x) (hc0 : c ⟨0, hs⟩ ≠ 0) :
    (∑ k : Fin s, Polynomial.C (c k) * (Polynomial.X - Polynomial.C (x k)) ^ e) ≠ 0 := by
  intro hP0
  have hmom : ∀ j < s, ∑ k : Fin s, c k * x k ^ j = 0 := by
    intro j hj
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (e - j)) hP0
    simp only [poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    have hbin : ∀ a : ℝ, ((Polynomial.X - Polynomial.C a) ^ e).coeff (e - j) =
        (-1 : ℝ) ^ j * (e.choose j : ℝ) * a ^ j := fun a ↦ by
      rw [sub_eq_add_neg, add_pow, poly_coeff_sum, Finset.sum_eq_single (e - j)]
      · have hsub : e - (e - j) = j := by omega
        rw [hsub, ← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
          ← Polynomial.C_mul, Polynomial.coeff_X_pow_mul', Nat.sub_self, Polynomial.coeff_C_zero,
          neg_pow, Nat.choose_symm (by omega)]
        simp only [le_rfl, ↓reduceIte]
        ring
      · intro m _ hmne
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
          ← Polynomial.C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · simp
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    simp_rw [hbin] at hcoeff
    have hpull : ∑ k : Fin s, c k * ((-1 : ℝ) ^ j * (e.choose j : ℝ) * x k ^ j) =
        ((-1 : ℝ) ^ j * (e.choose j : ℝ)) * ∑ k : Fin s, c k * x k ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull] at hcoeff
    have hfac : (-1 : ℝ) ^ j * (e.choose j : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    exact (mul_eq_zero.mp hcoeff).resolve_left hfac
  let idx0 : Fin s := ⟨0, hs⟩
  let q : Polynomial ℝ := ∏ k ∈ Finset.univ.erase idx0, (Polynomial.X - Polynomial.C (x k))
  have hq_deg : q.natDegree < s := by
    refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
    simp [Finset.card_erase_of_mem (Finset.mem_univ idx0)]
    omega
  have hsum_q : ∑ k : Fin s, c k * q.eval (x k) = 0 := by
    have hq_eq : q = ∑ j ∈ Finset.range s, Polynomial.C (q.coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' q hq_deg
    have hswap : ∑ k : Fin s, c k * q.eval (x k) =
        ∑ j ∈ Finset.range s, q.coeff j * ∑ k : Fin s, c k * x k ^ j := by
      conv_lhs => arg 2; ext k; rw [hq_eq, poly_eval_sum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hmom j (Finset.mem_range.mp hj), mul_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)] at hsum_q
  have herase_zero : ∑ k ∈ Finset.univ.erase idx0, c k * q.eval (x k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_root : q.eval (x k) = 0 := by
      dsimp [q]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hk (by simp)
    rw [hk_root, mul_zero]
  rw [herase_zero, add_zero] at hsum_q
  have hq0_ne : q.eval (x idx0) ≠ 0 := by
    rw [show q.eval (x idx0) =
      ∏ k ∈ Finset.univ.erase idx0, (Polynomial.X - Polynomial.C (x k)).eval (x idx0) from
        Polynomial.eval_prod ..]
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun heq ↦ Finset.ne_of_mem_erase hk (hx.injective heq).symm
  exact mul_ne_zero hc0 hq0_ne hsum_q

private lemma not_splits_two_powers {b₀ b₁ a₀ a₁ : ℝ} {e : ℕ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (ha : a₀ < a₁) (he : 3 ≤ e) :
    let P : Polynomial ℝ :=
      Polynomial.C b₀ * (Polynomial.X - Polynomial.C a₀) ^ e +
        Polynomial.C b₁ * (Polynomial.X - Polynomial.C a₁) ^ e
    ¬ (P ≠ 0 ∧ P.roots.card = P.natDegree) := by
  intro P ⟨hP0, hsplit⟩
  let a := a₁ - a₀
  have ha_pos : 0 < a := sub_pos.mpr ha
  let Q : Polynomial ℝ :=
    Polynomial.C b₀ * Polynomial.X ^ e + Polynomial.C b₁ * (Polynomial.X - Polynomial.C a) ^ e
  have hPQ : Q = P.comp (Polynomial.X + Polynomial.C a₀) := by
    simp only [Q, P, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, a, Polynomial.C_sub]
    ring
  have hQ_splits : Polynomial.Splits Q := by
    rw [hPQ]
    exact (Polynomial.splits_iff_card_roots.mpr hsplit).comp_X_add_C a₀
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 <| by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.comp (Polynomial.X - Polynomial.C a₀)) h0
    simp only [hPQ, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X,
      Polynomial.zero_comp] at h1
    exact h1
  have hQ_card : Q.roots.card = Q.natDegree := hQ_splits.natDegree_eq_card_roots.symm
  have hQ_eval_zero : Q.eval 0 ≠ 0 := by
    simp [Q, zero_pow (by omega : e ≠ 0), hb₁, neg_ne_zero.mpr ha_pos.ne']
  have hQ_eval_a : Q.eval a ≠ 0 := by
    simp [Q, hb₀, ha_pos.ne', zero_pow (by omega : e ≠ 0)]
  have hmult_le1 : ∀ r : ℝ, Q.roots.count r ≤ 1 := by
    intro r; by_contra hgt
    have h2 : 2 ≤ Q.rootMultiplicity r := by rw [← Polynomial.count_roots]; omega
    obtain ⟨R, hR⟩ := (Polynomial.le_rootMultiplicity_iff hQ0).mp h2
    have hr0 : Q.eval r = 0 := by rw [hR]; simp
    have hr'0 : (Polynomial.derivative Q).eval r = 0 := by
      have hder : Polynomial.derivative Q =
          (Polynomial.X - Polynomial.C r) *
            (2 * R + (Polynomial.X - Polynomial.C r) * Polynomial.derivative R) := by
        rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [map_ofNat]; ring
      rw [hder]; simp
    have hev1 : b₀ * r ^ e + b₁ * (r - a) ^ e = 0 := by simpa [Q] using hr0
    have hev2 : (e : ℝ) * (b₀ * r ^ (e - 1) + b₁ * (r - a) ^ (e - 1)) = 0 := by
      have hderQ : Polynomial.derivative Q =
          Polynomial.C ((e : ℝ) * b₀) * Polynomial.X ^ (e - 1) +
            Polynomial.C ((e : ℝ) * b₁) * (Polynomial.X - Polynomial.C a) ^ (e - 1) := by
        simp [Q, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_sub]
        ring
      have h1 := hr'0
      rw [hderQ] at h1; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at h1
      linear_combination h1
    have hev2' : b₀ * r ^ (e - 1) + b₁ * (r - a) ^ (e - 1) = 0 :=
      (mul_eq_zero.mp hev2).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hr_pow : b₀ * a * r ^ (e - 1) = 0 := by
      have he1 : e = (e - 1) + 1 := by omega
      have hre : r ^ e = r ^ (e - 1) * r := by rw [← pow_succ, ← he1]
      have hrae : (r - a) ^ e = (r - a) ^ (e - 1) * (r - a) := by rw [← pow_succ, ← he1]
      have h1 : b₀ * r ^ e + b₁ * (r - a) ^ e -
          (r - a) * (b₀ * r ^ (e - 1) + b₁ * (r - a) ^ (e - 1)) = b₀ * a * r ^ (e - 1) := by
        rw [hre, hrae]; ring
      rw [hev1, hev2', mul_zero, sub_zero] at h1
      exact h1.symm
    have hr_zero : r = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr_pow).resolve_left
      (mul_ne_zero hb₀ ha_pos.ne'))
    rw [hr_zero] at hr0; exact hQ_eval_zero hr0
  have hfin_le2 : Q.roots.toFinset.card ≤ 2 := by
    by_contra hgt
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Finset.exists_subset_card_eq (by omega : 3 ≤ Q.roots.toFinset.card)
    let f : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
    let r : Fin 3 → ℝ := fun i ↦ (f i).1
    have hr_inj : Function.Injective r := fun i j h ↦ f.injective (Subtype.ext h)
    have hr_root : ∀ i : Fin 3, Q.eval (r i) = 0 := fun i ↦
      (Polynomial.mem_roots hQ0).mp (Multiset.mem_toFinset.mp (hs_sub (f i).2))
    have hr_ne_a : ∀ i : Fin 3, r i ≠ a := fun i h ↦ hQ_eval_a (h ▸ hr_root i)
    let y : Fin 3 → ℝ := fun i ↦ r i / (r i - a)
    have hy_pow : ∀ i : Fin 3, y i ^ e = -b₁ / b₀ := fun i ↦ by
      have h1 : b₀ * r i ^ e + b₁ * (r i - a) ^ e = 0 := by simpa [Q] using hr_root i
      have hsub : r i - a ≠ 0 := sub_ne_zero.mpr (hr_ne_a i)
      simp only [y, div_pow]
      field_simp [hb₀, pow_ne_zero e hsub]
      linear_combination h1
    have hy_abs : ∀ i j : Fin 3, y i = y j ∨ y i = -y j := fun i j ↦ by
      have hp : |y i| ^ e = |y j| ^ e := by rw [← abs_pow, ← abs_pow, hy_pow i, hy_pow j]
      exact abs_eq_abs.mp ((pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega)).mp hp)
    have hy_inj : Function.Injective y := fun i j hij ↦ by
      apply hr_inj
      have h1 : r i * (r j - a) = r j * (r i - a) :=
        (div_eq_div_iff (sub_ne_zero.mpr (hr_ne_a i)) (sub_ne_zero.mpr (hr_ne_a j))).mp hij
      have h2 : a * (r j - r i) = 0 := by linear_combination h1
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha_pos.ne')).symm
    rcases hy_abs 0 1 with h01 | h01 <;> rcases hy_abs 0 2 with h02 | h02
    · exact absurd (hy_inj h01) (by decide)
    · exact absurd (hy_inj h01) (by decide)
    · exact absurd (hy_inj h02) (by decide)
    · exact absurd (hy_inj (neg_inj.mp (h01.symm.trans h02))) (by decide)
  have hroots_le2 : Q.roots.card ≤ 2 := by
    calc Q.roots.card = ∑ r ∈ Q.roots.toFinset, Q.roots.count r :=
          (Multiset.toFinset_sum_count_eq Q.roots).symm
    _ ≤ ∑ _r ∈ Q.roots.toFinset, 1 := Finset.sum_le_sum fun r _ ↦ hmult_le1 r
    _ = Q.roots.toFinset.card := by simp
    _ ≤ 2 := hfin_le2
  by_cases hb_sum : b₀ + b₁ ≠ 0
  · have hcoeff_e : Q.coeff e = b₀ + b₁ := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsub : ((Polynomial.X - Polynomial.C a) ^ e).coeff e = 1 := by
        have h1 : ((Polynomial.X - Polynomial.C a) ^ e).leadingCoeff = 1 :=
          ((Polynomial.monic_X_sub_C a).pow e).leadingCoeff
        rwa [Polynomial.leadingCoeff, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
          mul_one] at h1
      simp [hsub]
    have hdeg_e : e ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (hcoeff_e ▸ hb_sum)
    omega
  · push Not at hb_sum
    have hb₁_eq : b₁ = -b₀ := eq_neg_of_add_eq_zero_right hb_sum
    have hcoeff_pred : Q.coeff (e - 1) = b₀ * (e : ℝ) * a := by
      simp only [Q, hb₁_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : e - 1 ≠ e := by omega
      simp only [hne, ↓reduceIte, mul_zero, zero_add]
      have hbin : ((Polynomial.X - Polynomial.C a) ^ e).coeff (e - 1) = -(e : ℝ) * a := by
        rw [sub_eq_add_neg, add_pow, poly_coeff_sum, Finset.sum_eq_single (e - 1)]
        · have hsub : e - (e - 1) = 1 := by omega
          rw [hsub, pow_one, ← Polynomial.C_neg, ← Polynomial.C_eq_natCast, mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_X_pow_mul', Nat.sub_self, Polynomial.coeff_C_zero,
            Nat.choose_symm (by omega), Nat.choose_one_right]
          simp only [le_rfl, ↓reduceIte]
          ring
        · intro k _ hkne
          rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
          split_ifs with h
          · omega
          · simp
        · intro hnot; rw [Finset.mem_range] at hnot; omega
      rw [hbin]; ring
    have hdeg_ge : e - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero <| by
      rw [hcoeff_pred]; exact mul_ne_zero (mul_ne_zero hb₀ (Nat.cast_ne_zero.mpr (by omega)))
        ha_pos.ne'
    by_cases he4 : 4 ≤ e
    · omega
    · obtain rfl : e = 3 := by omega
      have hno_roots : Q.roots = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro r hr
        have hev : Q.eval r = 0 := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hQ0).mp hr)
        simp only [Q, hb₁_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at hev
        have hpos : 0 < 3 * (r - a / 2) ^ 2 + a ^ 2 / 4 := by
          nlinarith [sq_nonneg (r - a / 2), sq_pos_of_pos ha_pos]
        have hfac : b₀ * r ^ 3 + -b₀ * (r - a) ^ 3 =
            b₀ * a * (3 * (r - a / 2) ^ 2 + a ^ 2 / 4) := by ring
        rw [hfac] at hev
        exact mul_ne_zero (mul_ne_zero hb₀ ha_pos.ne') hpos.ne' hev
      rw [hno_roots, Multiset.card_zero] at hQ_card
      omega

private lemma reduce_hyperbolic_sum {s e : ℕ} (hs : 2 ≤ s) (hse : s ≤ e)
    {l β : Fin (s + 1) → ℝ} (hl : StrictMono l) (hβ : ∀ k : Fin (s + 1), β k ≠ 0)
    (hP : let P : Polynomial ℝ :=
      ∑ k : Fin (s + 1), Polynomial.C (β k) * (Polynomial.X - Polynomial.C (l k)) ^ (e + 1)
      P ≠ 0 ∧ P.roots.card = P.natDegree) :
    let l' : Fin s → ℝ := fun k ↦ l k.succ
    let β' : Fin s → ℝ := fun k ↦ ((e + 1 : ℕ) : ℝ) * β k.succ * (l k.succ - l 0)
    let P' : Polynomial ℝ :=
      ∑ k : Fin s, Polynomial.C (β' k) * (Polynomial.X - Polynomial.C (l' k)) ^ e
    StrictMono l' ∧ (∀ k : Fin s, β' k ≠ 0) ∧ P' ≠ 0 ∧ P'.roots.card = P'.natDegree := by
  intro l' β' P'
  have hl' : StrictMono l' := fun i j hij ↦ hl (Fin.succ_lt_succ_iff.mpr hij)
  have hβ' : ∀ k : Fin s, β' k ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hβ k.succ))
      (sub_pos.mpr (hl (Fin.succ_pos k))).ne'
  refine ⟨hl', hβ', ?_⟩
  let P : Polynomial ℝ :=
    ∑ k : Fin (s + 1), Polynomial.C (β k) * (Polynomial.X - Polynomial.C (l k)) ^ (e + 1)
  obtain ⟨hP0, hP_split⟩ := hP
  let a : Fin s → ℝ := fun k ↦ l k.succ - l 0
  let Q : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C (l 0))
  have hQ_eq : Q = Polynomial.C (β 0) * Polynomial.X ^ (e + 1) +
      ∑ k : Fin s, Polynomial.C (β k.succ) * (Polynomial.X - Polynomial.C (a k)) ^ (e + 1) := by
    simp only [Q, P, poly_sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp]
    rw [Fin.sum_univ_succ]
    simp only [add_sub_cancel_right]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; simp [a]; ring
  have hQ_splits : Polynomial.Splits Q :=
    (Polynomial.splits_iff_card_roots.mpr hP_split).comp_X_add_C (l 0)
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 <| by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.comp (Polynomial.X - Polynomial.C (l 0))) h0
    simp only [Q, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X,
      Polynomial.zero_comp] at h1
    exact h1
  have hQ_deg : Q.natDegree ≤ e + 1 := by
    rw [hQ_eq]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
      simp
  let H : Polynomial ℝ := Q.reflect (e + 1)
  have hH0 : H ≠ 0 := mt Polynomial.reflect_eq_zero_iff.mp hQ0
  have hH_card : H.roots.card = H.natDegree :=
    (splits_reflect hQ_splits hQ_deg).natDegree_eq_card_roots.symm
  have href_lin_pow : ∀ (n : ℕ) (c : ℝ),
      ((Polynomial.X - Polynomial.C c) ^ n).reflect n =
        (1 - Polynomial.C c * Polynomial.X) ^ n := by
    intro n c
    have h1 : (Polynomial.X - Polynomial.C c).reflect 1 = 1 - Polynomial.C c * Polynomial.X := by
      rw [sub_eq_add_neg, Polynomial.reflect_add, ← Polynomial.C_neg, Polynomial.reflect_C,
        show (Polynomial.X : Polynomial ℝ) = Polynomial.X ^ 1 by simp,
        Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl]
      simp [sub_eq_add_neg]
    induction n with
    | zero => simp
    | succ n ih =>
      have hdeg_n : ((Polynomial.X - Polynomial.C c) ^ n).natDegree ≤ n := by simp
      rw [pow_succ, Polynomial.reflect_mul _ _ hdeg_n (Polynomial.natDegree_X_sub_C c).le,
        ih, h1, pow_succ]
  have hH_eq : H = Polynomial.C (β 0) +
      ∑ k : Fin s, Polynomial.C (β k.succ) * (1 - Polynomial.C (a k) * Polynomial.X) ^ (e + 1) := by
    rw [show H = Q.reflect (e + 1) from rfl, hQ_eq, Polynomial.reflect_add,
      Polynomial.reflect_C_mul, Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl,
      Nat.sub_self, pow_zero, mul_one]
    congr 1
    have hsum_ref : ∀ (S : Finset (Fin s)) (f : Fin s → Polynomial ℝ),
        (∑ k ∈ S, f k).reflect (e + 1) = ∑ k ∈ S, (f k).reflect (e + 1) := by
      intro S f; induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi, Polynomial.reflect_add, ih, Finset.sum_insert hi]
    rw [hsum_ref]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.reflect_C_mul, href_lin_pow]
  let H' : Polynomial ℝ := Polynomial.derivative H
  have hH'_eq : H' =
      ∑ k : Fin s, Polynomial.C (-β' k) * (1 - Polynomial.C (a k) * Polynomial.X) ^ e := by
    simp only [H', hH_eq, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
      zero_sub, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [β', a, Polynomial.C_neg, Polynomial.C_mul]; ring
  let Q' : Polynomial ℝ := P'.comp (Polynomial.X + Polynomial.C (l 0))
  have hQ'_eq : Q' =
      ∑ k : Fin s, Polynomial.C (β' k) * (Polynomial.X - Polynomial.C (a k)) ^ e := by
    simp only [Q', P', l', a, poly_sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; rw [Polynomial.C_sub]; ring
  have hH'_ref : H'.reflect e = -Q' := by
    have href_e : ∀ (n : ℕ) (c : ℝ),
        ((1 - Polynomial.C c * Polynomial.X) ^ n).reflect n =
          (Polynomial.X - Polynomial.C c) ^ n := by
      intro n c
      have h1 : (1 - Polynomial.C c * Polynomial.X).reflect 1 = Polynomial.X - Polynomial.C c := by
        rw [sub_eq_add_neg, Polynomial.reflect_add, Polynomial.reflect_one, pow_one,
          Polynomial.reflect_neg, Polynomial.reflect_C_mul,
          show (Polynomial.X : Polynomial ℝ) = Polynomial.X ^ 1 by simp,
          Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl]
        simp [sub_eq_add_neg]
      have hdeg_1 : (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by rw [Polynomial.natDegree_one]; exact Nat.zero_le 1)
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      induction n with
      | zero => simp
      | succ n ih =>
        have hdeg_n : ((1 - Polynomial.C c * Polynomial.X) ^ n).natDegree ≤ n :=
          Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hdeg_1)
        rw [pow_succ, Polynomial.reflect_mul _ _ hdeg_n hdeg_1, ih, h1, pow_succ]
    rw [hH'_eq]
    have hsum_ref : ∀ (S : Finset (Fin s)) (f : Fin s → Polynomial ℝ),
        (∑ k ∈ S, f k).reflect e = ∑ k ∈ S, (f k).reflect e := by
      intro S f; induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.sum_insert hi, Polynomial.reflect_add, ih, Finset.sum_insert hi]
    rw [hsum_ref, hQ'_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.reflect_C_mul, href_e, Polynomial.C_neg, neg_mul]
  have hP'0 : P' ≠ 0 :=
    sum_C_mul_X_sub_C_pow_ne_zero (by omega : 1 ≤ s) (by omega : s ≤ e + 1) hl' (hβ' ⟨0, by omega⟩)
  have hQ'0 : Q' ≠ 0 := fun h0 ↦ hP'0 <| by
    have h1 := congrArg (fun p : Polynomial ℝ ↦ p.comp (Polynomial.X - Polynomial.C (l 0))) h0
    simp only [Q', Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X,
      Polynomial.zero_comp] at h1
    exact h1
  have hH'0 : H' ≠ 0 := fun h0 ↦
    hQ'0 (neg_eq_zero.mp (by rw [← hH'_ref, h0, Polynomial.reflect_zero]))
  have hH_deg_ne0 : H.natDegree ≠ 0 := fun h0 ↦
    hH'0 (by
      rw [show H' = Polynomial.derivative H from rfl, Polynomial.eq_C_of_natDegree_eq_zero h0,
        Polynomial.derivative_C])
  have hH'_lt : H'.natDegree < H.natDegree := Polynomial.natDegree_derivative_lt hH_deg_ne0
  have hH'_card : H'.roots.card = H'.natDegree := by
    have h1 := Polynomial.card_roots_le_derivative H
    change H.roots.card ≤ H'.roots.card + 1 at h1
    have h2 := Polynomial.card_roots' H'
    omega
  have hH'_deg : H'.natDegree ≤ e := by
    have hH_deg : H.natDegree ≤ e + 1 :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hQ_deg)
    omega
  have hQ'_splits : Polynomial.Splits Q' := by
    have h1 := splits_reflect (Polynomial.splits_iff_card_roots.mpr hH'_card) hH'_deg
    rw [hH'_ref] at h1
    simpa using h1.neg
  have hP'_splits : Polynomial.Splits P' := by
    have h1 := hQ'_splits.comp_X_add_C (-l 0)
    simpa [Q', Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_eq_add_neg] using h1
  exact ⟨hP'0, hP'_splits.natDegree_eq_card_roots.symm⟩

private noncomputable def hypSumPoly {m : ℕ} (e : ℕ) (l β : Fin m → ℝ) : Polynomial ℝ :=
  ∑ k : Fin m, Polynomial.C (β k) * (Polynomial.X - Polynomial.C (l k)) ^ e

/-- **Sylvester's hyperbolic rank theorem (`\label{thr:maximal-rank-forms}`)**: if a real binary
form `F` of degree `d ≥ 3` splits into real linear factors and is not a `d`-th power of a linear
form, then its real Waring rank is `d`. -/
theorem sylvester_hyperbolic_real_waringRank {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 3 ≤ d)
    (hnotpow : ¬ isPowerOfLinearForm F d) (hsplit : splitsIntoLinearFactors F d) :
    MvPolynomial.waringRank F d = d := by
  classical
  refine le_antisymm (waringRank_real_le_degree hF (by omega)) ?_
  by_contra hlt
  have hF0 : F ≠ 0 := fun h0 ↦ hnotpow (isPowerOfLinearForm_iff.mpr ⟨0, 0, by simp [h0]⟩)
  let r := MvPolynomial.waringRank F d
  obtain ⟨α, v, hv, hdecomp⟩ := hasWaringDecomp_waringRank hF
  obtain ⟨c, w, hc0, hw, hF_split⟩ := splitsIntoLinearFactors_iff.mp hsplit
  let badW : Finset ℝ := Finset.univ.biUnion fun j : Fin d ↦
    if w j 1 = 0 then ∅ else {-w j 0 / w j 1}
  let badV : Finset ℝ := Finset.univ.biUnion fun i : Fin r ↦
    if v i 1 = 0 then ∅ else {-v i 0 / v i 1}
  obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset (badW ∪ badV)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![a₀, 1]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-a₀, 1]]
  have hMN : N * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, N]
  have hNM : M * N = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, N]
  have hM_lin : ∀ u : Fin 2 → ℝ,
      coordChange M (linearForm u) = linearForm ![u 0 + a₀ * u 1, u 1] := fun u ↦ by
    rw [coordChange_linearForm]
    simp only [M, linearForm_def, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_one, map_zero]
    ring
  let F' : MvPolynomial (Fin 2) ℝ := coordChange M F
  have hF'_hom : F'.IsHomogeneous d := coordChange_isHomogeneous M hF
  let w' : Fin d → (Fin 2 → ℝ) := fun j ↦ ![w j 0 + a₀ * w j 1, w j 1]
  let v' : Fin r → (Fin 2 → ℝ) := fun i ↦ ![v i 0 + a₀ * v i 1, v i 1]
  have hw'0 : ∀ j : Fin d, w' j 0 ≠ 0 := by
    intro j; dsimp [w']
    by_cases hj1 : w j 1 = 0
    · rw [hj1, mul_zero, add_zero]
      exact fun hj0 ↦ hw j (by ext k; fin_cases k <;> simp [hj0, hj1])
    · intro h0; apply ha₀
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      simp only [hj1, ↓reduceIte, Finset.mem_singleton]
      field_simp [hj1]; linear_combination h0
  have hv'0 : ∀ i : Fin r, v' i 0 ≠ 0 := by
    intro i; dsimp [v']
    by_cases hi1 : v i 1 = 0
    · rw [hi1, mul_zero, add_zero]
      exact fun hi0 ↦ hv i (by ext k; fin_cases k <;> simp [hi0, hi1])
    · intro h0; apply ha₀
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      simp only [hi1, ↓reduceIte, Finset.mem_singleton]
      field_simp [hi1]; linear_combination h0
  have hdehom_lin' : ∀ u : Fin 2 → ℝ, u 0 ≠ 0 →
      dehomogX1 (linearForm u) = Polynomial.C (u 0) * (Polynomial.X - Polynomial.C (-u 1 / u 0)) :=
    fun u hu0 ↦ by
      rw [dehomogX1_linearForm, mul_sub, ← Polynomial.C_mul]
      have hdiv : u 0 * (-u 1 / u 0) = -u 1 := by field_simp [hu0]
      rw [hdiv, Polynomial.C_neg, sub_neg_eq_add]
  let P₀ : Polynomial ℝ := dehomogX1 F'
  have hP₀_prod : P₀ =
      Polynomial.C (c * ∏ j : Fin d, w' j 0) *
        ∏ j : Fin d, (Polynomial.X - Polynomial.C (-w' j 1 / w' j 0)) := by
    have hF'_split : F' = C c * ∏ j : Fin d, linearForm (w' j) := by
      simp only [F', hF_split, map_mul, coordChange_C, map_prod, hM_lin]; rfl
    simp only [P₀, hF'_split, dehomogX1_mul, dehomogX1_C, dehomogX1_prod]
    simp_rw [hdehom_lin' _ (hw'0 _), Finset.prod_mul_distrib, Polynomial.C_mul,
      map_prod Polynomial.C, mul_assoc]
  have hlead0 : c * ∏ j : Fin d, w' j 0 ≠ 0 :=
    mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw'0 j)
  have hP₀0 : P₀ ≠ 0 := by
    rw [hP₀_prod]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlead0)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)
  have hP₀_splits : Polynomial.Splits P₀ := by
    rw [hP₀_prod]
    exact (Polynomial.Splits.C _).mul
      (Polynomial.Splits.prod fun j _ ↦ Polynomial.Splits.X_sub_C _)
  have hP₀_card : P₀.roots.card = P₀.natDegree := hP₀_splits.natDegree_eq_card_roots.symm
  have hP₀_deg : P₀.natDegree = d := by
    rw [hP₀_prod, Polynomial.natDegree_C_mul hlead0, Polynomial.natDegree_prod _ _
      (fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp
  let β₀ : Fin r → ℝ := fun i ↦ α i * (v' i 0) ^ d
  let μ : Fin r → ℝ := fun i ↦ -v' i 1 / v' i 0
  have hP₀_sum : P₀ =
      ∑ i : Fin r, Polynomial.C (β₀ i) * (Polynomial.X - Polynomial.C (μ i)) ^ d := by
    have hF'_sum : F' = ∑ i : Fin r, C (α i) * linearForm (v' i) ^ d := by
      simp only [F', hdecomp, map_sum, map_mul, coordChange_C, map_pow, hM_lin]; rfl
    simp only [P₀, hF'_sum, dehomogX1_sum, dehomogX1_mul, dehomogX1_C, dehomogX1_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdehom_lin' _ (hv'0 i), mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  let S₀ : Finset ℝ := Finset.univ.image μ
  let coeffFn : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = x), β₀ i
  let S : Finset ℝ := S₀.filter (fun x ↦ coeffFn x ≠ 0)
  have hP₀_fib : P₀ =
      ∑ x ∈ S, Polynomial.C (coeffFn x) * (Polynomial.X - Polynomial.C x) ^ d := by
    rw [hP₀_sum, ← Finset.sum_fiberwise_of_maps_to (g := μ) (t := S₀)
      (fun i _ ↦ Finset.mem_image_of_mem μ (Finset.mem_univ i))]
    have hpull : ∀ x ∈ S₀,
        (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = x),
          Polynomial.C (β₀ i) * (Polynomial.X - Polynomial.C (μ i)) ^ d) =
        Polynomial.C (coeffFn x) * (Polynomial.X - Polynomial.C x) ^ d := by
      intro x _
      have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ μ i = x),
            Polynomial.C (β₀ i) * (Polynomial.X - Polynomial.C (μ i)) ^ d) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = x),
            Polynomial.C (β₀ i) * (Polynomial.X - Polynomial.C x) ^ d :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [h1, ← Finset.sum_mul, map_sum Polynomial.C]
    rw [Finset.sum_congr rfl hpull]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
    have hc_zero : coeffFn x = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hx, hne⟩)
    rw [hc_zero, map_zero, zero_mul]
  let s : ℕ := S.card
  have hs_le_r : s ≤ r :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hs0
    rw [hS_emp, Finset.sum_empty] at hP₀_fib
    exact hP₀0 hP₀_fib
  have hs_ne1 : s ≠ 1 := by
    intro hs1
    obtain ⟨x₀, hS_eq⟩ := Finset.card_eq_one.mp hs1
    rw [hS_eq, Finset.sum_singleton] at hP₀_fib
    have hF'_pow : F' = C (coeffFn x₀) * (linearForm ![1, -x₀]) ^ d := by
      have hhom := congrArg (fun p : Polynomial ℝ ↦ p.homogenize d) hP₀_fib
      rw [homogenize_dehomogX1 hF'_hom, Polynomial.homogenize_C_mul] at hhom
      have hdeg1 : (Polynomial.X - Polynomial.C x₀).natDegree ≤ 1 :=
        (Polynomial.natDegree_X_sub_C x₀).le
      have hpow_hom : ∀ n : ℕ, ((Polynomial.X - Polynomial.C x₀) ^ n).homogenize n =
          (linearForm ![1, -x₀]) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have hn_deg : ((Polynomial.X - Polynomial.C x₀) ^ n).natDegree ≤ n := by simp
          rw [pow_succ, Polynomial.homogenize_mul _ _ hn_deg hdeg1,
            ih, homogenize_X_sub_C, pow_succ]
      rwa [hpow_hom d] at hhom
    apply hnotpow
    rw [isPowerOfLinearForm_iff]
    refine ⟨coeffFn x₀, ![1 + a₀ * x₀, -x₀], ?_⟩
    have hF_eq : F = coordChange N F' := by
      rw [show F' = coordChange M F from rfl, coordChange_mul, hNM, coordChange_one]
    rw [hF_eq, hF'_pow, map_mul, coordChange_C, map_pow]
    congr 2
    rw [coordChange_linearForm]
    simp only [N, linearForm_def, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg, map_one, map_zero]
    ring
  let l₀ : Fin s → ℝ := fun k ↦ S.orderEmbOfFin rfl k
  let β_init : Fin s → ℝ := fun k ↦ coeffFn (l₀ k)
  have hl₀_mono : StrictMono l₀ := (S.orderEmbOfFin rfl).strictMono
  have hβ_init : ∀ k : Fin s, β_init k ≠ 0 := fun k ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl k)).2
  have hP₀_ord : P₀ = hypSumPoly d l₀ β_init := by
    rw [hP₀_fib, hypSumPoly]
    refine (Finset.sum_bij (fun (k : Fin s) (_ : k ∈ Finset.univ) ↦ l₀ k)
      (fun k _ ↦ S.orderEmbOfFin_mem rfl k)
      (fun k₁ _ k₂ _ h ↦ hl₀_mono.injective h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
    let f : Fin s ≃ S := (S.orderIsoOfFin rfl).toEquiv
    exact ⟨f.symm ⟨x, hx⟩, Finset.mem_univ _, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
  have hind : ∀ t : ℕ, t ≤ s - 2 →
      ∃ (l : Fin (s - t) → ℝ) (β : Fin (s - t) → ℝ),
        StrictMono l ∧ (∀ k : Fin (s - t), β k ≠ 0) ∧
        hypSumPoly (d - t) l β ≠ 0 ∧
        (hypSumPoly (d - t) l β).roots.card = (hypSumPoly (d - t) l β).natDegree := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨l₀, β_init, hl₀_mono, hβ_init, ?_⟩
      simpa [← hP₀_ord] using ⟨hP₀0, hP₀_card⟩
    | succ t ih =>
      obtain ⟨l, β, hl, hβ, hP⟩ := ih (by omega)
      have hs_sub : s - t = (s - (t + 1)) + 1 := by omega
      have hd_sub : d - t = (d - (t + 1)) + 1 := by omega
      let l₁ : Fin ((s - (t + 1)) + 1) → ℝ := fun k ↦ l (Fin.cast hs_sub.symm k)
      let β₁ : Fin ((s - (t + 1)) + 1) → ℝ := fun k ↦ β (Fin.cast hs_sub.symm k)
      have hl₁ : StrictMono l₁ := fun i j hij ↦ hl hij
      have hβ₁ : ∀ k, β₁ k ≠ 0 := fun k ↦ hβ _
      have hsum_eq : hypSumPoly ((d - (t + 1)) + 1) l₁ β₁ = hypSumPoly (d - t) l β := by
        rw [hypSumPoly, hypSumPoly, ← hd_sub]
        exact Finset.sum_bij (fun k _ ↦ Fin.cast hs_sub.symm k) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
          (fun k _ ↦ ⟨Fin.cast hs_sub k, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
      have hP₁ : hypSumPoly ((d - (t + 1)) + 1) l₁ β₁ ≠ 0 ∧
          (hypSumPoly ((d - (t + 1)) + 1) l₁ β₁).roots.card =
            (hypSumPoly ((d - (t + 1)) + 1) l₁ β₁).natDegree := by
        rw [hsum_eq]; exact hP
      have hred := reduce_hyperbolic_sum (by omega : 2 ≤ s - (t + 1))
        (by omega : s - (t + 1) ≤ d - (t + 1)) hl₁ hβ₁ hP₁
      exact ⟨_, _, hred⟩
  obtain ⟨l_f, β_f, hl_f, hβ_f, hP_f0, hP_fc⟩ := hind (s - 2) le_rfl
  have hs2 : s - (s - 2) = 2 := by omega
  let i₀ : Fin (s - (s - 2)) := ⟨0, by omega⟩
  let i₁ : Fin (s - (s - 2)) := ⟨1, by omega⟩
  have hsum2 : hypSumPoly (d - (s - 2)) l_f β_f =
      Polynomial.C (β_f i₀) * (Polynomial.X - Polynomial.C (l_f i₀)) ^ (d - (s - 2)) +
        Polynomial.C (β_f i₁) * (Polynomial.X - Polynomial.C (l_f i₁)) ^ (d - (s - 2)) := by
    rw [hypSumPoly, ← Finset.sum_bij (fun (k : Fin 2) _ ↦ Fin.cast hs2.symm k)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun k _ ↦ ⟨Fin.cast hs2 k, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl),
      Fin.sum_univ_two]
    rfl
  rw [hsum2] at hP_f0 hP_fc
  have hi_lt : i₀ < i₁ := Fin.mk_lt_mk.mpr (by decide)
  exact not_splits_two_powers (hβ_f i₀) (hβ_f i₁) (hl_f hi_lt) (by omega : 3 ≤ d - (s - 2))
    ⟨hP_f0, hP_fc⟩

end RealWaringRank

end Papers.arxiv_2106_15658
