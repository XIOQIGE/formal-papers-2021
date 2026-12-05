module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Tichavsky, "Characterization of
   Decomposition of Matrix Multiplication Tensors", arXiv:2104.05323,
   https://arxiv.org/abs/2104.05323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05323.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_05323.Formulation
import Papers.arxiv_2104_05323.Signature

/-!
# Novel Rank-40 Decompositions of the `3 × 3 × 6` Matrix Multiplication Tensor `T_{336}`

This module formalizes Section 6.3, Table 1, and Appendix E (Decompositions A and B) of Petr
Tichavsky, *Characterization of Decomposition of Matrix Multiplication Tensors*
(`arXiv:2104.05323`).

## Main results

* `t336DecompAA`, `t336DecompAB`, `t336DecompAC`, `isCPDecomp_t336DecompA`: Decomposition A of
  `T_{336}` (rank 40, entries in `{0, ±1/2}`), exact CP decomposition verification, signature
  `(3/2)^{16}, (5/4)^{24}`, rank signatures `s^A = (2^{16}, 1^{24})`, `s^B = s^C = (3^{40})`,
  nonzero counts `(192, 384, 384)` (Table 1), and proof that no De Groote-equivalent integer
  decomposition exists.
* `t336DecompBA`, `t336DecompBB`, `t336DecompBC`, `isCPDecomp_t336DecompB`: Decomposition B of
  `T_{336}` (rank 40, sparse upper/lower basis reduction), exact CP decomposition verification,
  signature `(3/2)^{16}, (5/4)^{24}`, rank signatures `s^A = (2^{16}, 1^{24})`,
  `s^B = s^C = (3^{40})`, nonzero counts `(144, 192, 312)` (Table 1), and proof that no
  De Groote-equivalent integer decomposition exists.
-/

public section

namespace Papers.arxiv_2104_05323

open Matrix

/-! ### Fast Integer Verification Helpers -/

section Helpers

private def fin3Det (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma det_eq_fin3Det (M : Matrix (Fin 3) (Fin 3) ℤ) : M.det = fin3Det M := by
  rw [Matrix.det_fin_three, fin3Det]
  ring

private def fin2Det (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

private lemma det_eq_fin2Det (M : Matrix (Fin 2) (Fin 2) ℤ) : M.det = fin2Det M := by
  rw [Matrix.det_fin_two, fin2Det]

private def arrDot {n : ℕ} (f : Fin n → Array ℤ) (r₁ r₂ : Fin 40) : ℤ :=
  Fin.foldl n (fun acc i ↦ acc + (f i).getD r₁.val 0 * (f i).getD r₂.val 0) 0

private lemma arrDot_eq_sum {n : ℕ} (f : Fin n → Array ℤ) (r₁ r₂ : Fin 40) :
    arrDot f r₁ r₂ = ∑ i : Fin n, (f i).getD r₁.val 0 * (f i).getD r₂.val 0 := by
  unfold arrDot
  have h : ∀ (k : ℕ) (hk : k ≤ n) (init : ℤ),
      Fin.foldl k (fun acc (i : Fin k) ↦
        acc + (f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).getD r₁.val 0 *
          (f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).getD r₂.val 0) init =
      init + ∑ i : Fin k,
        (f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).getD r₁.val 0 *
          (f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).getD r₂.val 0 := by
    intro k
    induction k with
    | zero => intro _ init; simp [Fin.foldl_zero]
    | succ k ih =>
      intro hk init
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  simpa using h n le_rfl 0

private def gramTerm (Arows : Fin 9 → Array ℤ) (Brows Crows : Fin 18 → Array ℤ)
    (r₁ r₂ : Fin 40) : ℤ :=
  arrDot Arows r₁ r₂ * arrDot Brows r₁ r₂ * arrDot Crows r₁ r₂

private def gramTripleSum (Arows : Fin 9 → Array ℤ) (Brows Crows : Fin 18 → Array ℤ)
    (r₁ : Fin 40) : ℤ :=
  ∑ a : Fin 5, ∑ b : Fin 8, gramTerm Arows Brows Crows r₁ (finProdFinEquiv (a, b))

private lemma gramTripleSum_eq (Arows : Fin 9 → Array ℤ) (Brows Crows : Fin 18 → Array ℤ)
    (r₁ : Fin 40) :
    gramTripleSum Arows Brows Crows r₁ =
      ∑ r₂ : Fin 40,
        (∑ i : Fin 9, (Arows i).getD r₁.val 0 * (Arows i).getD r₂.val 0) *
        (∑ j : Fin 18, (Brows j).getD r₁.val 0 * (Brows j).getD r₂.val 0) *
        (∑ k : Fin 18, (Crows k).getD r₁.val 0 * (Crows k).getD r₂.val 0) := by
  unfold gramTripleSum
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (finProdFinEquiv (m := 5) (n := 8))]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [gramTerm, arrDot_eq_sum, arrDot_eq_sum, arrDot_eq_sum]

private lemma trace_CGC_eq_gramTripleSum
    (Arows : Fin 9 → Array ℤ) (Brows Crows : Fin 18 → Array ℤ) :
    let AZ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ :=
      Matrix.of fun pq r ↦ (Arows (finProdFinEquiv pq)).getD r.val 0
    let BZ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ :=
      Matrix.of fun qs r ↦ (Brows (finProdFinEquiv qs)).getD r.val 0
    let CZ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ :=
      Matrix.of fun sp r ↦ (Crows (finProdFinEquiv sp)).getD r.val 0
    Matrix.trace (CZ * auxG AZ BZ * CZᵀ) = ∑ r₁ : Fin 40, gramTripleSum Arows Brows Crows r₁ := by
  intro AZ BZ CZ
  have htr : Matrix.trace (CZ * auxG AZ BZ * CZᵀ) =
      ∑ r₁ : Fin 40, ∑ r₂ : Fin 40,
        (AZᵀ * AZ) r₁ r₂ * (BZᵀ * BZ) r₁ r₂ * (CZᵀ * CZ) r₁ r₂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      auxG_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [gramTripleSum_eq]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hA : (AZᵀ * AZ) r₁ r₂ =
      ∑ i : Fin 9, (Arows i).getD r₁.val 0 * (Arows i).getD r₂.val 0 := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 3))]
    simp [Matrix.mul_apply, AZ]
  have hB : (BZᵀ * BZ) r₁ r₂ =
      ∑ j : Fin 18, (Brows j).getD r₁.val 0 * (Brows j).getD r₂.val 0 := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 6))]
    simp [Matrix.mul_apply, BZ]
  have hC : (CZᵀ * CZ) r₁ r₂ =
      ∑ k : Fin 18, (Crows k).getD r₁.val 0 * (Crows k).getD r₂.val 0 := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 6) (n := 3))]
    simp [Matrix.mul_apply, CZ]
  rw [hA, hB, hC]

private lemma isCPDecomp_of_scaled_int
    {cA cB cC : ℚ}
    (AZ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ)
    (BZ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ)
    (CZ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ)
    (hcrit :
      (54 : ℚ) - 2 * (cA * cB * cC) * ((Matrix.trace ((auxF AZ BZ)ᵀ * CZ) : ℤ) : ℚ) +
        (cA * cB * cC) ^ 2 * ((Matrix.trace (CZ * auxG AZ BZ * CZᵀ) : ℤ) : ℚ) = 0) :
    IsCPDecomp (cA • AZ.map (Int.cast : ℤ → ℚ))
      (cB • BZ.map (Int.cast : ℤ → ℚ)) (cC • CZ.map (Int.cast : ℤ → ℚ)) := by
  rw [← proposition1_eq_zero_iff, cpCriterion_eq]
  have hF :
      auxF (cA • AZ.map (Int.cast : ℤ → ℚ)) (cB • BZ.map (Int.cast : ℤ → ℚ)) =
        (cA * cB) • (auxF AZ BZ).map (Int.cast : ℤ → ℚ) := by
    ext ⟨s, p⟩ r
    simp only [auxF_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hG :
      auxG (cA • AZ.map (Int.cast : ℤ → ℚ)) (cB • BZ.map (Int.cast : ℤ → ℚ)) =
        (cA ^ 2 * cB ^ 2) • (auxG AZ BZ).map (Int.cast : ℤ → ℚ) := by
    ext r₁ r₂
    simp only [auxG_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
    have h1 :
        (∑ x : Fin 3 × Fin 3, cA * (AZ x r₁ : ℚ) * (cA * (AZ x r₂ : ℚ))) =
          cA ^ 2 * ∑ x : Fin 3 × Fin 3, (AZ x r₁ : ℚ) * (AZ x r₂ : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr1 :
      Matrix.trace ((auxF (cA • AZ.map (Int.cast : ℤ → ℚ))
        (cB • BZ.map (Int.cast : ℤ → ℚ)))ᵀ * (cC • CZ.map (Int.cast : ℤ → ℚ))) =
      (cA * cB * cC) * ((Matrix.trace ((auxF AZ BZ)ᵀ * CZ) : ℤ) : ℚ) := by
    rw [hF, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hmap :
        Matrix.trace (((auxF AZ BZ).map (Int.cast : ℤ → ℚ))ᵀ * CZ.map (Int.cast : ℤ → ℚ)) =
          ((Matrix.trace ((auxF AZ BZ)ᵀ * CZ) : ℤ) : ℚ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hmap]
    ring
  have htr2 :
      Matrix.trace ((cC • CZ.map (Int.cast : ℤ → ℚ)) *
        auxG (cA • AZ.map (Int.cast : ℤ → ℚ)) (cB • BZ.map (Int.cast : ℤ → ℚ)) *
        (cC • CZ.map (Int.cast : ℤ → ℚ))ᵀ) =
      (cA * cB * cC) ^ 2 * ((Matrix.trace (CZ * auxG AZ BZ * CZᵀ) : ℤ) : ℚ) := by
    rw [hG, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hmap :
        Matrix.trace (CZ.map (Int.cast : ℤ → ℚ) * (auxG AZ BZ).map (Int.cast : ℤ → ℚ) *
          (CZ.map (Int.cast : ℤ → ℚ))ᵀ) =
          ((Matrix.trace (CZ * auxG AZ BZ * CZᵀ) : ℤ) : ℚ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hmap]
    ring
  rw [htr1, htr2]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (by linarith :
    (3 : ℚ) * 3 * 6 - 2 * (cA * cB * cC * ((Matrix.trace ((auxF AZ BZ)ᵀ * CZ) : ℤ) : ℚ)) +
      (cA * cB * cC) ^ 2 * ((Matrix.trace (CZ * auxG AZ BZ * CZᵀ) : ℤ) : ℚ) = 0)

private lemma signature_scaled_int
    {cA cB cC : ℚ}
    (AZ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ)
    (BZ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ)
    (CZ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ) (r : Fin 40) :
    signature (cA • AZ.map (Int.cast : ℤ → ℚ))
      (cB • BZ.map (Int.cast : ℤ → ℚ)) (cC • CZ.map (Int.cast : ℤ → ℚ)) r =
      (cA * cB * cC) * ((signature AZ BZ CZ r : ℤ) : ℚ) := by
  simp only [signature_apply, Fintype.sum_prod_type, auxF_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ by ring

private lemma not_int_three_halves : ∀ k : ℤ, (3 / 2 : ℚ) ≠ (k : ℚ) := by
  intro k hk
  have h2 : (3 : ℚ) = 2 * (k : ℚ) := by linarith
  have hz : (3 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

private lemma rankSignatureA_of_witnesses
    (AZ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ)
    (w2 : Fin 16 → (Fin 3 × Fin 3) × (Fin 3 × Fin 3))
    (w1 : Fin 24 → Fin 3 × Fin 3)
    (h2 : ∀ i : Fin 16,
      let r : Fin 40 := ⟨i.val, by omega⟩
      fin3Det (sliceA AZ r) = 0 ∧
        fin2Det ((sliceA AZ r).submatrix ![((w2 i).1).1, ((w2 i).1).2]
          ![((w2 i).2).1, ((w2 i).2).2]) ≠ 0)
    (h1 : ∀ j : Fin 24,
      let r : Fin 40 := ⟨j.val + 16, by omega⟩
      let i₀ := (w1 j).1
      let j₀ := (w1 j).2
      sliceA AZ r i₀ j₀ ≠ 0 ∧
        ∀ a b : Fin 3,
          sliceA AZ r a b * sliceA AZ r i₀ j₀ = sliceA AZ r a j₀ * sliceA AZ r i₀ b)
    {c : ℚ} (hc : c ≠ 0) (r : Fin 40) :
    rankSignatureA (c • AZ.map (Int.cast : ℤ → ℚ)) r = if r.val < 16 then 2 else 1 := by
  rw [rankSignatureA_eq]
  have hsl : sliceA (c • AZ.map (Int.cast : ℤ → ℚ)) r =
      c • (sliceA AZ r).map (Int.castRingHom ℚ) := by
    ext q p; simp [sliceA_apply]
  rw [hsl, rank_smul_of_ne_zero hc]
  by_cases hr : r.val < 16
  · simp only [hr, ↓reduceIte]
    let i : Fin 16 := ⟨r.val, hr⟩
    have hi := h2 i
    have hrEq : (⟨i.val, by omega⟩ : Fin 40) = r := by ext; rfl
    rw [hrEq] at hi
    refine rank_eq_two_of_det_zero_and_minor _ ?_
      ![((w2 i).1).1, ((w2 i).1).2] ![((w2 i).2).1, ((w2 i).2).2] ?_
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_fin3Det, hi.1, map_zero]
    · have hsub : ((sliceA AZ r).map (Int.castRingHom ℚ)).submatrix
          ![((w2 i).1).1, ((w2 i).1).2] ![((w2 i).2).1, ((w2 i).2).2] =
          ((sliceA AZ r).submatrix ![((w2 i).1).1, ((w2 i).1).2]
            ![((w2 i).2).1, ((w2 i).2).2]).map (Int.castRingHom ℚ) := by
        ext a b; rfl
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_fin2Det]
      simpa using hi.2
  · simp only [hr, ↓reduceIte]
    let j : Fin 24 := ⟨r.val - 16, by omega⟩
    have hj := h1 j
    have hrEq : (⟨j.val + 16, by omega⟩ : Fin 40) = r := by ext; simp [j]; omega
    rw [hrEq] at hj
    refine rank_eq_one_of_proportional _ (w1 j).1 (w1 j).2 ?_ fun a b ↦ ?_
    · simpa [Matrix.map_apply] using hj.1
    · simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (hj.2 a b)

private lemma rankSignatureB_of_witnesses
    (BZ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ)
    (wB : Fin 40 → Fin 6 × Fin 6 × Fin 6)
    (hB : ∀ r : Fin 40,
      fin3Det ((sliceB BZ r).submatrix ![(wB r).1, (wB r).2.1, (wB r).2.2] id) ≠ 0)
    {c : ℚ} (hc : c ≠ 0) (r : Fin 40) :
    rankSignatureB (c • BZ.map (Int.cast : ℤ → ℚ)) r = 3 := by
  rw [rankSignatureB_eq]
  have hsl : sliceB (c • BZ.map (Int.cast : ℤ → ℚ)) r =
      c • (sliceB BZ r).map (Int.castRingHom ℚ) := by
    ext s q; simp [sliceB_apply]
  rw [hsl, rank_smul_of_ne_zero hc]
  refine rank_eq_three_of_minor_cols _ ![(wB r).1, (wB r).2.1, (wB r).2.2] id ?_
  have hsub : ((sliceB BZ r).map (Int.castRingHom ℚ)).submatrix
      ![(wB r).1, (wB r).2.1, (wB r).2.2] id =
      ((sliceB BZ r).submatrix ![(wB r).1, (wB r).2.1, (wB r).2.2] id).map
        (Int.castRingHom ℚ) := by
    ext a b; rfl
  rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_fin3Det]
  simpa using hB r

private lemma rankSignatureC_of_witnesses
    (CZ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ)
    (wC : Fin 40 → Fin 6 × Fin 6 × Fin 6)
    (hC : ∀ r : Fin 40,
      fin3Det ((sliceC CZ r).submatrix id ![(wC r).1, (wC r).2.1, (wC r).2.2]) ≠ 0)
    {c : ℚ} (hc : c ≠ 0) (r : Fin 40) :
    rankSignatureC (c • CZ.map (Int.cast : ℤ → ℚ)) r = 3 := by
  rw [rankSignatureC_eq]
  have hsl : sliceC (c • CZ.map (Int.cast : ℤ → ℚ)) r =
      c • (sliceC CZ r).map (Int.castRingHom ℚ) := by
    ext p s; simp [sliceC_apply]
  rw [hsl, rank_smul_of_ne_zero hc]
  refine rank_eq_three_of_minor_rows _ id ![(wC r).1, (wC r).2.1, (wC r).2.2] ?_
  have hsub : ((sliceC CZ r).map (Int.castRingHom ℚ)).submatrix
      id ![(wC r).1, (wC r).2.1, (wC r).2.2] =
      ((sliceC CZ r).submatrix id ![(wC r).1, (wC r).2.1, (wC r).2.2]).map
        (Int.castRingHom ℚ) := by
    ext a b; rfl
  rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_fin3Det]
  simpa using hC r

private lemma sum_fin_list_getD_ne_zero :
    ∀ (l : List ℤ),
      (∑ r : Fin l.length, if l.getD r.val 0 ≠ 0 then 1 else 0) = l.countP (· ≠ 0)
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.countP_cons, decide_eq_true_eq]
    rw [sum_fin_list_getD_ne_zero xs]
    split_ifs <;> omega

private lemma card_filter_scaled_eq {m n total : ℕ} {c : ℚ}
    (M : Matrix (Fin m × Fin n) (Fin 40) ℚ)
    (f : Fin (m * n) → Array ℤ)
    (hc : c ≠ 0)
    (hM : ∀ ij r, M ij r = c * (((f (finProdFinEquiv ij)).getD r.val 0 : ℤ) : ℚ))
    (hsz : ∀ i, (f i).size = 40)
    (hsum : (∑ i : Fin (m * n), (f i).toList.countP (· ≠ 0)) = total) :
    (Finset.univ.filter fun x : (Fin m × Fin n) × Fin 40 ↦ M x.1 x.2 ≠ 0).card = total := by
  rw [← hsum]
  have hcard :
      (Finset.univ.filter fun x : (Fin m × Fin n) × Fin 40 ↦ M x.1 x.2 ≠ 0).card =
        ∑ i : Fin (m * n), ∑ r : Fin 40, if (f i).getD r.val 0 ≠ 0 then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type,
      ← Equiv.sum_comp (finProdFinEquiv (m := m) (n := n))]
    refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hM ij r, hc]
  rw [hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlen : (f i).toList.length = 40 := by simpa using hsz i
  rw [← sum_fin_list_getD_ne_zero (f i).toList]
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun r ↦ ?_
  have hget : (f i).getD r.val 0 = (f i).toList.getD r.val 0 := by
    have hlt : r.val < (f i).size := by rw [hsz i]; exact r.isLt
    simp [Array.getD, List.getD, hlt]
  simp [hget]

end Helpers

/-! ### Appendix E: Decomposition A of `T_{336}` (Rank 40) -/

section DecompA

private def t336ARowsA : Fin 9 → Array ℤ
  | 0 => #[1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 0, 1, 0, 0,
      -1, -1, 0, 0, -1, 0, 1, -1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, -1]
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, -1, 0]
  | 2 => #[1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, 0, 0, 1,
      1, -1, 0, 0, 0, 1, 1, -1, -1, 0, 0, -1, 0, -1, -1, 0, 0, 0, -1, -1]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0,
      1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 1]
  | 4 => #[1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 0, 1, 1,
      0, 0, -1, -1, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, -1, 1, 0]
  | 5 => #[1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1,
      -1, -1, 1, -1, 0, -1, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 1, 1]
  | 6 => #[-1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, 0,
      0, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 1, 0, 0]
  | 7 => #[1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 0,
      0, 0, -1, -1, -1, 0, 0, 0, 0, -1, 1, 0, -1, 0, 0, 1, -1, 1, 0, 0]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 1, -1, 0, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

private def t336ARowsB (i : Fin 18) : Array ℤ :=
  match i.val with
  | 0 => #[0, 0, -1, 0, 0, -1, -1, 0, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, 1,
      1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, -1, 1, 1, -1]
  | 1 => #[-1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0,
      1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1]
  | 2 => #[0, -1, 1, 0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 1, 1, 0, 1, 0,
      1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 1]
  | 3 => #[0, -1, 0, 0, 1, 1, 0, 0, 0, -1, 1, -1, 0, 0, 1, -1, -1, 0, 1, 0,
      -1, -1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, -1, -1, 0, -1]
  | 4 => #[1, -1, 0, -1, 1, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 1, 1, -1, 1, 1,
      1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, -1, 1, -1]
  | 5 => #[1, 0, -1, -1, 0, 0, 1, 1, -1, 0, 0, 0, 1, -1, 0, 0, -1, 0, 1, 0,
      1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, -1, 0, 0, -1, -1, 0, 1]
  | 6 => #[0, 0, -1, 0, 0, 1, 1, 0, 1, 1, -1, 0, 0, 1, 1, 0, -1, -1, 1, 1,
      -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 1, -1, 1]
  | 7 => #[0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
      0, 0, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 0, 1, -1, 0, 0, 1, 0]
  | 8 => #[1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, 1, 0, 1, 0, 0, -1, 0, 1,
      0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0]
  | 9 => #[1, 0, 1, 1, 0, 0, 1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1,
      0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, -1, 0]
  | 10 => #[-1, 1, 0, -1, 1, 0, 0, -1, 0, 0, 0, -1, 1, 0, 0, 1, 1, -1, -1, -1,
      1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, -1, -1, 1, -1]
  | 11 => #[0, -1, 0, 0, -1, 1, 0, 0, 0, -1, -1, -1, 0, 0, -1, 1, 0, 1, 0, -1,
      0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 1, 0]
  | 12 => #[-1, -1, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0,
      0, 0, 1, -1, 0, 0, -1, 1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => #[0, -1, -1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1,
      0, 0, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 0, -1, -1, 0, 0, 1, 0]
  | 14 => #[1, 0, 0, -1, 0, -1, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, 0, -1, 0, 1,
      0, 0, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 0, -1, -1, 0, 0, 1, 0]
  | 15 => #[0, 1, 0, 0, 1, -1, 0, 0, 0, -1, 1, -1, 0, 0, -1, 1, 1, 0, -1, 0,
      1, -1, -1, -1, 0, 0, 1, 1, -1, 1, 1, -1, 0, -1, 0, 0, -1, -1, 0, -1]
  | 16 => #[0, 0, 1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0,
      0, 0, -1, 1, 0, 0, -1, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 17 => #[1, 0, -1, 1, 0, 0, 1, 1, 1, 0, 0, 0, -1, 1, 0, 0, -1, 0, 1, 0,
      -1, 1, 1, 1, 0, 0, 1, 1, -1, -1, -1, -1, 0, 1, 0, 0, 1, 1, 0, 1]
  | _ => #[]

private def t336ARowsC (i : Fin 18) : Array ℤ :=
  match i.val with
  | 0 => #[-1, 1, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0, -1, -1, -1, 1, 1,
      -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 1, 1, 1, 1]
  | 1 => #[-1, 1, 0, 1, 1, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, 1, 1, 1, 1, 1,
      1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 1, -1, -1, -1]
  | 2 => #[0, 0, -1, 0, 0, 1, 1, 0, -1, -1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0,
      0, 0, 1, 1, 0, 0, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => #[-1, 0, 0, 1, 0, 1, 0, 1, 0, -1, 1, 0, 1, 0, -1, 0, 0, 1, 0, 1,
      0, 0, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 1, -1, 0, 0, -1, 0]
  | 4 => #[0, 1, 1, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0,
      1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 1]
  | 5 => #[1, 0, 0, -1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, -1, 0, -1,
      0, 0, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 0, 1, -1, 0, 0, 1, 0]
  | 6 => #[0, -1, -1, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1,
      0, 0, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 0, 1, 1, 0, 0, -1, 0]
  | 7 => #[1, 0, 0, 1, 0, 1, 0, 1, 0, -1, -1, 0, -1, 0, 1, 0, -1, 0, -1, 0,
      1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1]
  | 8 => #[0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1,
      0, 0, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 0, -1, 1, 0, 0, -1, 0]
  | 9 => #[0, -1, 0, 0, 1, -1, 0, 0, 0, 1, 1, -1, 0, 0, -1, -1, 0, 1, 0, 1,
      0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 1, 0]
  | 10 => #[1, 0, 1, -1, 0, 0, 1, -1, -1, 0, 0, 0, -1, 1, 0, 0, 1, 0, -1, 0,
      -1, 1, -1, 1, 0, 0, -1, -1, -1, -1, -1, 1, 0, 1, 0, 0, 1, 1, 0, -1]
  | 11 => #[1, 0, 1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 0, 0, 1, 0, -1, 0,
      1, 1, -1, 1, 0, 0, -1, -1, 1, 1, 1, -1, 0, -1, 0, 0, -1, -1, 0, -1]
  | 12 => #[0, 0, -1, 0, 0, -1, -1, 0, -1, -1, 1, 0, 0, 1, 1, 0, -1, -1, 1, -1,
      -1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 1, 1, -1, 1]
  | 13 => #[0, 0, -1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, -1, -1, -1, -1,
      1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, -1]
  | 14 => #[-1, 1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0,
      0, 0, -1, -1, 0, 0, 1, -1, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => #[1, 0, 1, 1, 0, 0, -1, 1, 1, 0, 0, 0, -1, 1, 0, 0, 0, 1, 0, -1,
      0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, -1, 0]
  | 16 => #[0, -1, 0, 0, -1, 1, 0, 0, 0, -1, 1, -1, 0, 0, -1, 1, 1, 0, -1, 0,
      1, -1, 1, -1, 0, 0, 1, 1, 1, 1, 1, -1, 0, -1, 0, 0, 1, 1, 0, 1]
  | 17 => #[0, -1, 0, 0, 1, 1, 0, 0, 0, 1, -1, 1, 0, 0, -1, 1, 1, 0, -1, 0,
      1, 1, 1, -1, 0, 0, -1, -1, 1, -1, -1, -1, 0, -1, 0, 0, -1, -1, 0, -1]
  | _ => #[]

/-- Integer numerator matrix `2 A` of Decomposition A of `T_{336}` (Appendix E). -/
def t336DecompAAInt : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ :=
  Matrix.of fun pq r ↦ (t336ARowsA (finProdFinEquiv pq)).getD r.val 0

/-- Integer numerator matrix `2 B` of Decomposition A of `T_{336}` (Appendix E). -/
def t336DecompABInt : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ :=
  Matrix.of fun qs r ↦ (t336ARowsB (finProdFinEquiv qs)).getD r.val 0

/-- Integer numerator matrix `2 C` of Decomposition A of `T_{336}` (Appendix E). -/
def t336DecompACInt : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ :=
  Matrix.of fun sp r ↦ (t336ARowsC (finProdFinEquiv sp)).getD r.val 0

/-- Left factor matrix `A` of Decomposition A of `T_{336}` (Appendix E, lines 751–772). -/
def t336DecompAA : Matrix (Fin 3 × Fin 3) (Fin 40) ℚ :=
  (1 / 2 : ℚ) • t336DecompAAInt.map (Int.cast : ℤ → ℚ)

/-- Middle factor matrix `B` of Decomposition A of `T_{336}` (Appendix E, lines 774–813). -/
def t336DecompAB : Matrix (Fin 3 × Fin 6) (Fin 40) ℚ :=
  (1 / 2 : ℚ) • t336DecompABInt.map (Int.cast : ℤ → ℚ)

/-- Output factor matrix `C` of Decomposition A of `T_{336}` (Appendix E, lines 815–854). -/
def t336DecompAC : Matrix (Fin 6 × Fin 3) (Fin 40) ℚ :=
  (1 / 2 : ℚ) • t336DecompACInt.map (Int.cast : ℤ → ℚ)

private lemma signature_t336DecompAInt :
    ∀ r : Fin 40, signature t336DecompAAInt t336DecompABInt t336DecompACInt r =
      if r.val < 16 then 12 else 10 := by
  simp only [signature_apply, Fintype.sum_prod_type, auxF_apply]
  decide

private lemma gramTripleSum_t336DecompA :
    ∀ r₁ : Fin 40, gramTripleSum t336ARowsA t336ARowsB t336ARowsC r₁ =
      if r₁.val < 16 then 96 else 80 := by
  intro r₁
  fin_cases r₁ <;> decide

/-- **Decomposition A of `T_{336}`** (Appendix E, lines 748–855): exact rank-40 CP
decomposition of `T_{336}` over `ℚ`. -/
theorem isCPDecomp_t336DecompA : IsCPDecomp t336DecompAA t336DecompAB t336DecompAC := by
  refine isCPDecomp_of_scaled_int t336DecompAAInt t336DecompABInt t336DecompACInt ?_
  have htr1 : Matrix.trace ((auxF t336DecompAAInt t336DecompABInt)ᵀ * t336DecompACInt) = 432 := by
    have hsum : Matrix.trace ((auxF t336DecompAAInt t336DecompABInt)ᵀ * t336DecompACInt) =
        ∑ r : Fin 40, signature t336DecompAAInt t336DecompABInt t336DecompACInt r := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        signature_apply]
    rw [hsum]
    simp_rw [signature_t336DecompAInt]
    decide
  have htr2 : Matrix.trace (t336DecompACInt * auxG t336DecompAAInt t336DecompABInt *
      t336DecompACIntᵀ) = 3456 := by
    dsimp only [t336DecompAAInt, t336DecompABInt, t336DecompACInt]
    rw [trace_CGC_eq_gramTripleSum t336ARowsA t336ARowsB t336ARowsC]
    simp_rw [gramTripleSum_t336DecompA]
    decide
  rw [htr1, htr2]
  norm_num

/-- Signature of Decomposition A of `T_{336}`: sixteen `3/2` entries followed by twenty-four
`5/4` entries (Section 4.1, line 371). -/
theorem signature_t336DecompA (r : Fin 40) :
    signature t336DecompAA t336DecompAB t336DecompAC r =
      if r.val < 16 then (3 / 2 : ℚ) else 5 / 4 := by
  rw [t336DecompAA, t336DecompAB, t336DecompAC, signature_scaled_int, signature_t336DecompAInt]
  split_ifs <;> norm_num

/-- Nonzero entry counts of Decomposition A of `T_{336}`: `(192, 384, 384)` (Table 1,
line 617). -/
theorem t336DecompA_nnz :
    (Finset.univ.filter fun x : (Fin 3 × Fin 3) × Fin 40 ↦ t336DecompAA x.1 x.2 ≠ 0).card = 192 ∧
    (Finset.univ.filter fun x : (Fin 3 × Fin 6) × Fin 40 ↦ t336DecompAB x.1 x.2 ≠ 0).card = 384 ∧
    (Finset.univ.filter fun x : (Fin 6 × Fin 3) × Fin 40 ↦ t336DecompAC x.1 x.2 ≠ 0).card =
      384 := by
  have hc : (1 / 2 : ℚ) ≠ 0 := by norm_num
  exact ⟨card_filter_scaled_eq t336DecompAA t336ARowsA hc (fun _ _ ↦ rfl) (by decide) (by decide),
    card_filter_scaled_eq t336DecompAB t336ARowsB hc (fun _ _ ↦ rfl) (by decide) (by decide),
    card_filter_scaled_eq t336DecompAC t336ARowsC hc (fun _ _ ↦ rfl) (by decide) (by decide)⟩

private def t336AWitA2 (i : Fin 16) : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
  match i.val with
  | 0 => ((0, 1), (0, 1))
  | 1 => ((0, 1), (0, 1))
  | 2 => ((0, 1), (0, 1))
  | 3 => ((0, 1), (0, 1))
  | 4 => ((0, 1), (0, 1))
  | 5 => ((0, 1), (0, 1))
  | 6 => ((0, 1), (0, 1))
  | 7 => ((0, 1), (0, 1))
  | 8 => ((0, 1), (0, 1))
  | 9 => ((0, 1), (0, 1))
  | 10 => ((0, 1), (0, 1))
  | 11 => ((0, 1), (0, 1))
  | 12 => ((0, 1), (0, 1))
  | 13 => ((0, 1), (0, 1))
  | 14 => ((0, 1), (0, 1))
  | 15 => ((0, 1), (0, 1))
  | _ => ((0, 0), (0, 0))

private def t336AWitA1 (i : Fin 24) : Fin 3 × Fin 3 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (1, 0)
  | 4 => (0, 0)
  | 5 => (0, 0)
  | 6 => (1, 1)
  | 7 => (1, 1)
  | 8 => (0, 0)
  | 9 => (1, 0)
  | 10 => (0, 0)
  | 11 => (0, 0)
  | 12 => (0, 0)
  | 13 => (1, 1)
  | 14 => (1, 1)
  | 15 => (0, 0)
  | 16 => (0, 0)
  | 17 => (0, 0)
  | 18 => (1, 0)
  | 19 => (0, 0)
  | 20 => (0, 1)
  | 21 => (0, 1)
  | 22 => (1, 0)
  | 23 => (0, 0)
  | _ => (0, 0)

private def t336AWitB (i : Fin 40) : Fin 6 × Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 2)
  | 2 => (0, 1, 2)
  | 3 => (0, 1, 2)
  | 4 => (0, 1, 2)
  | 5 => (0, 1, 2)
  | 6 => (0, 1, 2)
  | 7 => (0, 1, 2)
  | 8 => (0, 1, 2)
  | 9 => (0, 1, 2)
  | 10 => (0, 1, 2)
  | 11 => (0, 1, 2)
  | 12 => (0, 1, 2)
  | 13 => (0, 1, 2)
  | 14 => (0, 1, 2)
  | 15 => (0, 1, 2)
  | 16 => (0, 1, 3)
  | 17 => (0, 1, 2)
  | 18 => (0, 1, 3)
  | 19 => (0, 1, 3)
  | 20 => (0, 1, 3)
  | 21 => (0, 1, 3)
  | 22 => (0, 1, 3)
  | 23 => (0, 1, 3)
  | 24 => (0, 1, 2)
  | 25 => (0, 1, 3)
  | 26 => (0, 1, 3)
  | 27 => (0, 1, 3)
  | 28 => (0, 1, 3)
  | 29 => (0, 1, 3)
  | 30 => (0, 1, 3)
  | 31 => (0, 1, 3)
  | 32 => (0, 1, 2)
  | 33 => (0, 1, 3)
  | 34 => (0, 1, 3)
  | 35 => (0, 1, 2)
  | 36 => (0, 1, 3)
  | 37 => (0, 1, 3)
  | 38 => (0, 1, 3)
  | 39 => (0, 1, 3)
  | _ => (0, 0, 0)

private def t336AWitC (i : Fin 40) : Fin 6 × Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 2)
  | 2 => (0, 1, 2)
  | 3 => (0, 1, 2)
  | 4 => (0, 1, 2)
  | 5 => (0, 1, 2)
  | 6 => (0, 1, 2)
  | 7 => (0, 1, 2)
  | 8 => (0, 1, 2)
  | 9 => (0, 1, 2)
  | 10 => (0, 1, 2)
  | 11 => (0, 1, 2)
  | 12 => (0, 1, 2)
  | 13 => (0, 1, 2)
  | 14 => (0, 1, 2)
  | 15 => (0, 1, 2)
  | 16 => (0, 1, 3)
  | 17 => (0, 1, 3)
  | 18 => (0, 1, 3)
  | 19 => (0, 1, 2)
  | 20 => (0, 1, 3)
  | 21 => (0, 1, 3)
  | 22 => (0, 1, 3)
  | 23 => (0, 1, 3)
  | 24 => (0, 1, 3)
  | 25 => (0, 1, 2)
  | 26 => (0, 1, 3)
  | 27 => (0, 1, 3)
  | 28 => (0, 1, 3)
  | 29 => (0, 1, 3)
  | 30 => (0, 1, 3)
  | 31 => (0, 1, 3)
  | 32 => (0, 1, 3)
  | 33 => (0, 1, 3)
  | 34 => (0, 1, 2)
  | 35 => (0, 1, 3)
  | 36 => (0, 1, 3)
  | 37 => (0, 1, 3)
  | 38 => (0, 1, 2)
  | 39 => (0, 1, 3)
  | _ => (0, 0, 0)

/-- Rank signatures of Decomposition A of `T_{336}`: `s^A = (2^{16}, 1^{24})` and
`s^B = s^C = (3^{40})` (Section 6.3, line 602). -/
theorem rankSignature_t336DecompA (r : Fin 40) :
    rankSignatureA t336DecompAA r = (if r.val < 16 then 2 else 1) ∧
    rankSignatureB t336DecompAB r = 3 ∧
    rankSignatureC t336DecompAC r = 3 := by
  have hc : (1 / 2 : ℚ) ≠ 0 := by norm_num
  refine ⟨rankSignatureA_of_witnesses t336DecompAAInt t336AWitA2 t336AWitA1
      (by simp only [fin3Det, fin2Det, Matrix.submatrix_apply, sliceA_apply]; decide)
      (by simp only [sliceA_apply]; decide) hc r,
    rankSignatureB_of_witnesses t336DecompABInt t336AWitB
      (by simp only [fin3Det, Matrix.submatrix_apply, sliceB_apply]; decide) hc r,
    rankSignatureC_of_witnesses t336DecompACInt t336AWitC
      (by simp only [fin3Det, Matrix.submatrix_apply, sliceC_apply]; decide) hc r⟩

/-- Decomposition A of `T_{336}` is not De Groote-equivalent (even up to column permutation and
unit column scaling) to any integer-valued (in particular ternary) decomposition (Section 4.1,
line 376). -/
theorem not_fullDeGrooteEquiv_int_t336DecompA :
    ¬ ∃ (Aℤ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ)
        (Bℤ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ)
        (Cℤ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ),
        FullDeGrooteEquiv t336DecompAA t336DecompAB t336DecompAC
          (Aℤ.map Int.cast) (Bℤ.map Int.cast) (Cℤ.map Int.cast) := by
  apply not_fullDeGrooteEquiv_int_of_nonint_signature
  refine ⟨0, ?_⟩
  rw [signature_t336DecompA 0]
  simpa using not_int_three_halves

end DecompA

/-! ### Appendix E: Decomposition B of `T_{336}` (Rank 40, Reduced Nonzeros) -/

section DecompB

private def t336BRowsA : Fin 9 → Array ℤ
  | 0 => #[0, 1, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, -1,
      -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0]
  | 1 => #[1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1,
      0, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1]
  | 2 => #[0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, -1, 0, -1, 0, 0,
      1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, -1, -1, -1, 0, 0, 0, 0]
  | 3 => #[-1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, -1, 0, -1, -1, -1, 0, 0, -1, -1,
      1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0, -1, 0]
  | 4 => #[1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, -1, 0, 0, 1,
      0, -1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1, 1]
  | 5 => #[0, -1, -1, 0, -1, -1, 0, -1, -1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0,
      -1, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, 1, 0, 0]
  | 6 => #[-1, -1, 0, 0, 0, -1, -1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, 1, 1, 0, 0, 0, 1, 0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0]
  | 7 => #[0, 0, 1, 1, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 1, 1, -1, -1, 0, 0,
      0, 0, 0, -1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0]
  | 8 => #[0, 0, -1, -1, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, -1, -1, 1, 1, 0, 0,
      0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0]

private def t336BRowsB (i : Fin 18) : Array ℤ :=
  match i.val with
  | 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0]
  | 1 => #[0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0]
  | 2 => #[1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1,
      0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, -1]
  | 3 => #[1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1,
      0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1]
  | 4 => #[0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0,
      -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0]
  | 5 => #[0, 0, -1, -1, 1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 1, -1, -1, -1, 0, 0,
      0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, -1, 0, 0]
  | 6 => #[1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | 7 => #[0, -1, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 1, 1, 1, 0, -1, 0, 1,
      1, 0, 0, 0, 1, -1, 0, 0, -1, 0, 0, 1, -1, 1, -1, -1, 0, 0, 1, 0]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
  | 9 => #[1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0,
      0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
  | 10 => #[0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1]
  | 11 => #[0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0,
      0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
  | 12 => #[0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -1, 0, -1, 0, 0, 0, -1, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0]
  | 13 => #[0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, -1, 0, 0, -1, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0]
  | 14 => #[0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | 15 => #[1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, -1, -1, 0, 1, 1,
      -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 1, -1, 1]
  | 16 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | 17 => #[0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0,
      0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | _ => #[]

private def t336BRowsC (i : Fin 18) : Array ℤ :=
  match i.val with
  | 0 => #[1, -1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0]
  | 1 => #[1, -1, 0, 0, 0, 1, 1, 0, -1, -1, 0, -1, -1, 0, 0, 0, 0, 0, -2, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
  | 2 => #[0, 0, 1, 1, 1, 0, 0, -1, 0, 0, -1, 0, 0, -1, -1, 1, 1, 1, -1, 1,
      1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1]
  | 3 => #[-1, 0, -1, 0, -1, 0, -1, 1, 0, -1, 1, -1, 0, 0, 0, 0, -1, -1, 1, 1,
      -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1]
  | 4 => #[0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0,
      2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  | 5 => #[0, 1, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => #[0, 1, 0, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 1, 1, -1, -1, -1, 1, -1,
      -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1]
  | 7 => #[-1, 0, -1, 0, 1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
  | 8 => #[-1, 0, -1, 0, -1, 0, 1, -1, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 9 => #[1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 1, 0, 1, 1, 1, 0, 0, 0, -2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0]
  | 10 => #[0, -1, -1, 0, -1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, -1, -1, -1, -1,
      1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1]
  | 11 => #[-1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 1, 0, 1, -1, 1, 0, 0, 0, 0,
      0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 12 => #[0, -1, -1, 0, 1, -1, 0, -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
  | 13 => #[1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, -1, -1, -1, -1, -1,
      -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1]
  | 14 => #[0, 1, 1, 0, -1, -1, 0, -1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 15 => #[0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, -1, -1, 0, 2, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0]
  | 16 => #[0, 0, 1, -1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, -1, 1, 2, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
  | 17 => #[1, -1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, -1, -1, -1,
      1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1]
  | _ => #[]

/-- Integer numerator matrix `2 A` of Decomposition B of `T_{336}` (Appendix E). -/
def t336DecompBAInt : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ :=
  Matrix.of fun pq r ↦ (t336BRowsA (finProdFinEquiv pq)).getD r.val 0

/-- Integer matrix `B` of Decomposition B of `T_{336}` (Appendix E). -/
def t336DecompBBInt : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ :=
  Matrix.of fun qs r ↦ (t336BRowsB (finProdFinEquiv qs)).getD r.val 0

/-- Integer numerator matrix `2 C` of Decomposition B of `T_{336}` (Appendix E). -/
def t336DecompBCInt : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ :=
  Matrix.of fun sp r ↦ (t336BRowsC (finProdFinEquiv sp)).getD r.val 0

/-- Left factor matrix `A` of Decomposition B of `T_{336}` (Appendix E, lines 859–880). -/
def t336DecompBA : Matrix (Fin 3 × Fin 3) (Fin 40) ℚ :=
  (1 / 2 : ℚ) • t336DecompBAInt.map (Int.cast : ℤ → ℚ)

/-- Middle factor matrix `B` of Decomposition B of `T_{336}` (Appendix E, lines 882–921). -/
def t336DecompBB : Matrix (Fin 3 × Fin 6) (Fin 40) ℚ :=
  (1 : ℚ) • t336DecompBBInt.map (Int.cast : ℤ → ℚ)

/-- Output factor matrix `C` of Decomposition B of `T_{336}` (Appendix E, lines 923–962). -/
def t336DecompBC : Matrix (Fin 6 × Fin 3) (Fin 40) ℚ :=
  (1 / 2 : ℚ) • t336DecompBCInt.map (Int.cast : ℤ → ℚ)

private lemma signature_t336DecompBInt :
    ∀ r : Fin 40, signature t336DecompBAInt t336DecompBBInt t336DecompBCInt r =
      if r.val < 16 then 6 else 5 := by
  simp only [signature_apply, Fintype.sum_prod_type, auxF_apply]
  decide

private lemma gramTripleSum_t336DecompB :
    ∀ r₁ : Fin 40, gramTripleSum t336BRowsA t336BRowsB t336BRowsC r₁ =
      if r₁.val < 16 then 24 else 20 := by
  intro r₁
  fin_cases r₁ <;> decide

/-- **Decomposition B of `T_{336}`** (Appendix E, lines 856–963): exact rank-40 CP
decomposition of `T_{336}` over `ℚ` with reduced nonzero count. -/
theorem isCPDecomp_t336DecompB : IsCPDecomp t336DecompBA t336DecompBB t336DecompBC := by
  refine isCPDecomp_of_scaled_int t336DecompBAInt t336DecompBBInt t336DecompBCInt ?_
  have htr1 : Matrix.trace ((auxF t336DecompBAInt t336DecompBBInt)ᵀ * t336DecompBCInt) = 216 := by
    have hsum : Matrix.trace ((auxF t336DecompBAInt t336DecompBBInt)ᵀ * t336DecompBCInt) =
        ∑ r : Fin 40, signature t336DecompBAInt t336DecompBBInt t336DecompBCInt r := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        signature_apply]
    rw [hsum]
    simp_rw [signature_t336DecompBInt]
    decide
  have htr2 : Matrix.trace (t336DecompBCInt * auxG t336DecompBAInt t336DecompBBInt *
      t336DecompBCIntᵀ) = 864 := by
    dsimp only [t336DecompBAInt, t336DecompBBInt, t336DecompBCInt]
    rw [trace_CGC_eq_gramTripleSum t336BRowsA t336BRowsB t336BRowsC]
    simp_rw [gramTripleSum_t336DecompB]
    decide
  rw [htr1, htr2]
  norm_num

/-- Signature of Decomposition B of `T_{336}`: sixteen `3/2` entries followed by twenty-four
`5/4` entries (Section 4.1, line 371). -/
theorem signature_t336DecompB (r : Fin 40) :
    signature t336DecompBA t336DecompBB t336DecompBC r =
      if r.val < 16 then (3 / 2 : ℚ) else 5 / 4 := by
  rw [t336DecompBA, t336DecompBB, t336DecompBC, signature_scaled_int, signature_t336DecompBInt]
  split_ifs <;> norm_num

/-- Nonzero entry counts of Decomposition B of `T_{336}`: `(144, 192, 312)` (Table 1,
line 618). -/
theorem t336DecompB_nnz :
    (Finset.univ.filter fun x : (Fin 3 × Fin 3) × Fin 40 ↦ t336DecompBA x.1 x.2 ≠ 0).card = 144 ∧
    (Finset.univ.filter fun x : (Fin 3 × Fin 6) × Fin 40 ↦ t336DecompBB x.1 x.2 ≠ 0).card = 192 ∧
    (Finset.univ.filter fun x : (Fin 6 × Fin 3) × Fin 40 ↦ t336DecompBC x.1 x.2 ≠ 0).card =
      312 := by
  have hc : (1 / 2 : ℚ) ≠ 0 := by norm_num
  exact ⟨card_filter_scaled_eq t336DecompBA t336BRowsA hc (fun _ _ ↦ rfl) (by decide) (by decide),
    card_filter_scaled_eq t336DecompBB t336BRowsB one_ne_zero
      (fun _ _ ↦ by simp [t336DecompBB, t336DecompBBInt]) (by decide) (by decide),
    card_filter_scaled_eq t336DecompBC t336BRowsC hc (fun _ _ ↦ rfl) (by decide) (by decide)⟩

private def t336BWitA2 (i : Fin 16) : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
  match i.val with
  | 0 => ((0, 1), (0, 1))
  | 1 => ((0, 2), (0, 1))
  | 2 => ((1, 2), (0, 1))
  | 3 => ((0, 1), (0, 1))
  | 4 => ((1, 2), (0, 1))
  | 5 => ((0, 2), (0, 1))
  | 6 => ((0, 1), (0, 1))
  | 7 => ((1, 2), (0, 1))
  | 8 => ((0, 2), (0, 1))
  | 9 => ((0, 1), (0, 1))
  | 10 => ((1, 2), (0, 1))
  | 11 => ((0, 1), (0, 1))
  | 12 => ((0, 2), (0, 1))
  | 13 => ((0, 1), (0, 1))
  | 14 => ((0, 1), (0, 1))
  | 15 => ((0, 1), (0, 1))
  | _ => ((0, 0), (0, 0))

private def t336BWitA1 (i : Fin 24) : Fin 3 × Fin 3 :=
  match i.val with
  | 0 => (1, 1)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (0, 0)
  | 4 => (0, 0)
  | 5 => (1, 0)
  | 6 => (2, 1)
  | 7 => (0, 1)
  | 8 => (0, 0)
  | 9 => (2, 0)
  | 10 => (1, 0)
  | 11 => (1, 0)
  | 12 => (0, 0)
  | 13 => (2, 1)
  | 14 => (0, 1)
  | 15 => (0, 0)
  | 16 => (0, 0)
  | 17 => (0, 0)
  | 18 => (2, 0)
  | 19 => (1, 0)
  | 20 => (0, 1)
  | 21 => (1, 1)
  | 22 => (0, 0)
  | 23 => (1, 0)
  | _ => (0, 0)

private def t336BWitB (i : Fin 40) : Fin 6 × Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0, 2, 3)
  | 1 => (0, 1, 4)
  | 2 => (2, 4, 5)
  | 3 => (1, 3, 5)
  | 4 => (2, 4, 5)
  | 5 => (0, 1, 4)
  | 6 => (0, 2, 3)
  | 7 => (2, 4, 5)
  | 8 => (0, 1, 4)
  | 9 => (0, 2, 3)
  | 10 => (2, 4, 5)
  | 11 => (0, 2, 3)
  | 12 => (0, 1, 4)
  | 13 => (1, 3, 5)
  | 14 => (1, 3, 5)
  | 15 => (1, 3, 5)
  | 16 => (3, 4, 5)
  | 17 => (1, 2, 5)
  | 18 => (0, 3, 4)
  | 19 => (1, 2, 3)
  | 20 => (1, 3, 4)
  | 21 => (2, 3, 4)
  | 22 => (0, 4, 5)
  | 23 => (0, 3, 5)
  | 24 => (0, 1, 2)
  | 25 => (1, 2, 4)
  | 26 => (0, 2, 5)
  | 27 => (0, 2, 5)
  | 28 => (0, 1, 5)
  | 29 => (0, 4, 5)
  | 30 => (0, 3, 5)
  | 31 => (0, 1, 5)
  | 32 => (0, 1, 2)
  | 33 => (1, 3, 4)
  | 34 => (1, 2, 4)
  | 35 => (1, 2, 5)
  | 36 => (0, 3, 4)
  | 37 => (3, 4, 5)
  | 38 => (1, 2, 3)
  | 39 => (2, 3, 4)
  | _ => (0, 0, 0)

private def t336BWitC (i : Fin 40) : Fin 6 × Fin 6 × Fin 6 :=
  match i.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 1, 2)
  | 2 => (0, 1, 2)
  | 3 => (0, 1, 2)
  | 4 => (0, 1, 2)
  | 5 => (0, 1, 2)
  | 6 => (0, 1, 2)
  | 7 => (0, 1, 2)
  | 8 => (0, 1, 2)
  | 9 => (0, 1, 2)
  | 10 => (0, 1, 2)
  | 11 => (0, 1, 2)
  | 12 => (0, 1, 2)
  | 13 => (0, 1, 2)
  | 14 => (0, 1, 2)
  | 15 => (0, 1, 2)
  | 16 => (0, 1, 3)
  | 17 => (0, 1, 3)
  | 18 => (0, 1, 3)
  | 19 => (0, 1, 3)
  | 20 => (0, 1, 2)
  | 21 => (0, 1, 2)
  | 22 => (0, 1, 3)
  | 23 => (0, 1, 3)
  | 24 => (0, 1, 3)
  | 25 => (0, 1, 3)
  | 26 => (0, 1, 3)
  | 27 => (0, 1, 3)
  | 28 => (0, 1, 3)
  | 29 => (0, 1, 3)
  | 30 => (0, 1, 3)
  | 31 => (0, 1, 3)
  | 32 => (0, 1, 3)
  | 33 => (0, 1, 2)
  | 34 => (0, 1, 3)
  | 35 => (0, 1, 3)
  | 36 => (0, 1, 3)
  | 37 => (0, 1, 3)
  | 38 => (0, 1, 3)
  | 39 => (0, 1, 2)
  | _ => (0, 0, 0)

/-- Rank signatures of Decomposition B of `T_{336}`: `s^A = (2^{16}, 1^{24})` and
`s^B = s^C = (3^{40})` (Section 6.3, line 602). -/
theorem rankSignature_t336DecompB (r : Fin 40) :
    rankSignatureA t336DecompBA r = (if r.val < 16 then 2 else 1) ∧
    rankSignatureB t336DecompBB r = 3 ∧
    rankSignatureC t336DecompBC r = 3 := by
  have hc : (1 / 2 : ℚ) ≠ 0 := by norm_num
  refine ⟨rankSignatureA_of_witnesses t336DecompBAInt t336BWitA2 t336BWitA1
      (by simp only [fin3Det, fin2Det, Matrix.submatrix_apply, sliceA_apply]; decide)
      (by simp only [sliceA_apply]; decide) hc r,
    rankSignatureB_of_witnesses t336DecompBBInt t336BWitB
      (by simp only [fin3Det, Matrix.submatrix_apply, sliceB_apply]; decide) one_ne_zero r,
    rankSignatureC_of_witnesses t336DecompBCInt t336BWitC
      (by simp only [fin3Det, Matrix.submatrix_apply, sliceC_apply]; decide) hc r⟩

/-- Decomposition B of `T_{336}` is not De Groote-equivalent (even up to column permutation and
unit column scaling) to any integer-valued (in particular ternary) decomposition (Section 4.1,
line 376). -/
theorem not_fullDeGrooteEquiv_int_t336DecompB :
    ¬ ∃ (Aℤ : Matrix (Fin 3 × Fin 3) (Fin 40) ℤ)
        (Bℤ : Matrix (Fin 3 × Fin 6) (Fin 40) ℤ)
        (Cℤ : Matrix (Fin 6 × Fin 3) (Fin 40) ℤ),
        FullDeGrooteEquiv t336DecompBA t336DecompBB t336DecompBC
          (Aℤ.map Int.cast) (Bℤ.map Int.cast) (Cℤ.map Int.cast) := by
  apply not_fullDeGrooteEquiv_int_of_nonint_signature
  refine ⟨0, ?_⟩
  rw [signature_t336DecompB 0]
  simpa using not_int_three_halves

end DecompB

end Papers.arxiv_2104_05323
