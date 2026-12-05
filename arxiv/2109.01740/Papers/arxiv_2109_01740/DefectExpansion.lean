module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01740.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Laplace Expansion and Recursion of Permanents with Defects

Laplace expansion of `perm` along any row or column, together with Lemmas 1 and 2 from Section 3
(`Method: Recursion of permanents with defects`) of Kocharovsky, Kocharovsky, Martyanov, and
Tarasov (`arXiv:2109.01740v1`).

## Main declarations

* `perm_succ_column_zero`, `perm_succ_row_zero`, `perm_succ_row`, `perm_succ_column`: Laplace
  expansion of the permanent along row `0`, column `0`, arbitrary row `i`, and arbitrary column
  `j`.
* `perm_eq_add_sum_row_defect`, `perm_eq_add_sum_col_defect`: Lemma 1 (``),
  expressing `per \tilde{M}` when `\tilde{M}` differs from `M` only in a single row `p^*` or
  a single column `q^*`.
* `minor2_swap_rows`, `minor2_swap_cols`: symmetry of second minors under swapping deleted rows
  or columns.
* `perm_eq_add_sum_row_col_defect`: Lemma 2 (``), expressing
  `per \tilde{M}` when `\tilde{M}` differs from `M` only in row `p^*` and column `q^*` as a
  superposition of linear single-defect corrections and cross-correlated quadratic corrections.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`Method: Recursion of
permanents with defects`, lines 141–172):
* `` (Lemma 1): `perm_eq_add_sum_row_defect`,
  `perm_eq_add_sum_col_defect`.
* `` (Lemma 2): `perm_eq_add_sum_row_col_defect`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### Laplace expansion of the permanent -/

section Laplace

private lemma cycleRange_symm_zero {n : ℕ} (p : Fin (n + 1)) :
    p.cycleRange.symm 0 = p :=
  (Equiv.symm_apply_eq _).2 (Fin.cycleRange_self p).symm

private lemma cycleRange_symm_succ {n : ℕ} (p : Fin (n + 1)) (r : Fin n) :
    p.cycleRange.symm r.succ = p.succAbove r := by
  refine (Equiv.symm_apply_eq _).2 ?_
  by_cases hlt : r.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p r hlt, Fin.cycleRange_of_lt hlt]
    ext
    have hr := r.isLt
    have hp := p.isLt
    rw [Fin.lt_def, Fin.val_castSucc] at hlt
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; omega),
      Fin.val_castSucc, Fin.val_succ]
  · have hge : p ≤ r.castSucc := not_lt.1 hlt
    have hgt : p < r.succ := by
      rw [Fin.le_def, Fin.val_castSucc] at hge
      rw [Fin.lt_def, Fin.val_succ]
      omega
    rw [Fin.succAbove_of_le_castSucc p r hge, Fin.cycleRange_of_gt hgt]

/-- Laplace expansion of `perm` along column `0`. -/
theorem perm_succ_column_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    perm A = ∑ i : Fin (n + 1), A i 0 * perm (minor1 A i 0) := by
  rw [perm_def, Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, minor1_def,
    Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [Fin.prod_univ_succ, perm_def, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.refl_apply, Fin.succAbove_zero, Matrix.of_apply]
  · let τ : Equiv.Perm (Fin n) := (Equiv.Perm.decomposeFin k.succ.cycleRange.symm).2
    have hdecomp : Equiv.Perm.decomposeFin.symm (k.succ, τ) = k.succ.cycleRange.symm :=
      Equiv.Perm.decomposeFin.symm_apply_eq.2
        (Prod.ext (by simp [Equiv.Perm.decomposeFin]) rfl)
    have hstep : ∀ (y : Equiv.Perm (Fin n)) (r : Fin n),
        Equiv.swap 0 k.succ ((τ * y) r).succ = k.succ.succAbove (y r) := by
      intro y r
      have h := congrFun (congrArg DFunLike.coe hdecomp) (y r).succ
      simpa [Equiv.Perm.decomposeFin_symm_apply_succ, cycleRange_symm_succ] using h
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun y : Equiv.Perm (Fin n) ↦ ∏ x : Fin (n + 1),
        A ((Equiv.Perm.decomposeFin.symm (k.succ, y)) x) x)]
    simp only [Equiv.coe_mulLeft, Fin.prod_univ_succ, perm_def, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero, hstep, Matrix.of_apply]

/-- Laplace expansion of `perm` along row `0`. -/
theorem perm_succ_row_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    perm A = ∑ j : Fin (n + 1), A 0 j * perm (minor1 A 0 j) := by
  rw [← perm_transpose A, perm_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← perm_transpose]
  simp [minor1_def]

/-- Laplace expansion of `perm` along an arbitrary row `i`. -/
theorem perm_succ_row {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    perm A = ∑ j : Fin (n + 1), A i j * perm (minor1 A i j) := by
  refine Fin.cases (perm_succ_row_zero A) (fun k ↦ ?_) i
  rw [perm_def, ← Matrix.permanent_permute_cols k.succ.cycleRange⁻¹ A, ← perm_def,
    perm_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq]
  rw [Equiv.Perm.coe_inv, cycleRange_symm_zero]
  congr 2
  ext r c
  simp only [minor1_apply, Matrix.submatrix_apply, id_eq, Fin.succAbove_zero]
  rw [cycleRange_symm_succ]

/-- Laplace expansion of `perm` along an arbitrary column `j`. -/
theorem perm_succ_column {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    perm A = ∑ i : Fin (n + 1), A i j * perm (minor1 A i j) := by
  rw [← perm_transpose A, perm_succ_row _ j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← perm_transpose]
  simp [minor1_def]

end Laplace

/-! ### Lemma 1: Single-row and single-column defect expansions -/

section Lemma1

/-- Lemma 1 (``): If `\tilde{M}` differs from `M` only in row `p₀`, then
`per \tilde{M} = per M + ∑ q, (\tilde{M}_{p₀, q} - M_{p₀, q}) * per M(p₀ | q)`. -/
theorem perm_eq_add_sum_row_defect {n : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (p₀ : Fin (n + 1))
    (hrow : ∀ p : Fin (n + 1), p ≠ p₀ → ∀ q : Fin (n + 1), M' p q = M p q) :
    perm M' = perm M + ∑ q : Fin (n + 1), (M' p₀ q - M p₀ q) * perm (minor1 M p₀ q) := by
  have hminor : ∀ q : Fin (n + 1), minor1 M' p₀ q = minor1 M p₀ q := by
    intro q
    ext r c
    simp only [minor1_apply]
    exact hrow (p₀.succAbove r) (Fin.succAbove_ne p₀ r) (q.succAbove c)
  rw [perm_succ_row M' p₀, perm_succ_row M p₀]
  simp_rw [hminor, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Column counterpart of Lemma 1 (``, line 160): If `\tilde{M}` differs
from `M` only in column `q₀`, then
`per \tilde{M} = per M + ∑ p, (\tilde{M}_{p, q₀} - M_{p, q₀}) * per M(p | q₀)`. -/
theorem perm_eq_add_sum_col_defect {n : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (q₀ : Fin (n + 1))
    (hcol : ∀ p : Fin (n + 1), ∀ q : Fin (n + 1), q ≠ q₀ → M' p q = M p q) :
    perm M' = perm M + ∑ p : Fin (n + 1), (M' p q₀ - M p q₀) * perm (minor1 M p q₀) := by
  rw [← perm_transpose M', ← perm_transpose M,
    perm_eq_add_sum_row_defect (Matrix.transpose M) (Matrix.transpose M') q₀
      (fun q hq p ↦ hcol p q hq)]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← perm_transpose]
  simp [minor1_def]

end Lemma1

/-! ### Lemma 2: Simultaneous row-and-column defect expansion -/

section Lemma2

private lemma succAbove_comp_delIdx_succAbove_eq {n : ℕ} {a b : Fin (n + 2)} (hab : a ≠ b) :
    a.succAbove ∘ (delIdx a b).succAbove = b.succAbove ∘ (delIdx b a).succAbove := by
  have hf : StrictMono (a.succAbove ∘ (delIdx a b).succAbove) :=
    (Fin.strictMono_succAbove a).comp (Fin.strictMono_succAbove (delIdx a b))
  have hg : StrictMono (b.succAbove ∘ (delIdx b a).succAbove) :=
    (Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove (delIdx b a))
  have hrange : Set.range (a.succAbove ∘ (delIdx a b).succAbove) =
      Set.range (b.succAbove ∘ (delIdx b a).succAbove) := by
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hx_ne_a : a.succAbove ((delIdx a b).succAbove r) ≠ a := Fin.succAbove_ne a _
      have hx_ne_b : a.succAbove ((delIdx a b).succAbove r) ≠ b := by
        intro heq
        apply Fin.succAbove_ne (delIdx a b) r
        apply (Fin.strictMono_succAbove a).injective
        rwa [succAbove_delIdx hab]
      rcases Fin.exists_succAbove_eq hx_ne_b with ⟨u, hu⟩
      have hu_ne : u ≠ delIdx b a := by
        intro h
        apply hx_ne_a
        rw [← hu, h, succAbove_delIdx hab.symm]
      rcases Fin.exists_succAbove_eq hu_ne with ⟨s, hs⟩
      exact ⟨s, by rw [hs, hu]⟩
    · rintro ⟨s, rfl⟩
      have hx_ne_b : b.succAbove ((delIdx b a).succAbove s) ≠ b := Fin.succAbove_ne b _
      have hx_ne_a : b.succAbove ((delIdx b a).succAbove s) ≠ a := by
        intro heq
        apply Fin.succAbove_ne (delIdx b a) s
        apply (Fin.strictMono_succAbove b).injective
        rwa [succAbove_delIdx hab.symm]
      rcases Fin.exists_succAbove_eq hx_ne_a with ⟨u, hu⟩
      have hu_ne : u ≠ delIdx a b := by
        intro h
        apply hx_ne_b
        rw [← hu, h, succAbove_delIdx hab]
      rcases Fin.exists_succAbove_eq hu_ne with ⟨r, hs⟩
      exact ⟨r, by rw [hs, hu]⟩
  exact (hf.range_inj_of_wellFoundedLT hg).1 hrange

/-- Swapping the two deleted row indices in `minor2` yields the identical submatrix. -/
theorem minor2_swap_rows {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 2)) (Fin (n + 2)) R)
    {i₁ i₂ : Fin (m + 2)} (hi : i₁ ≠ i₂) (j₁ j₂ : Fin (n + 2)) :
    minor2 M i₁ i₂ j₁ j₂ = minor2 M i₂ i₁ j₁ j₂ := by
  ext r c
  simp only [minor2_apply]
  have h := congrFun (succAbove_comp_delIdx_succAbove_eq hi) r
  simp only [Function.comp_apply] at h
  rw [h]

/-- Swapping the two deleted column indices in `minor2` yields the identical submatrix. -/
theorem minor2_swap_cols {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 2)) (Fin (n + 2)) R)
    (i₁ i₂ : Fin (m + 2)) {j₁ j₂ : Fin (n + 2)} (hj : j₁ ≠ j₂) :
    minor2 M i₁ i₂ j₁ j₂ = minor2 M i₁ i₂ j₂ j₁ := by
  ext r c
  simp only [minor2_apply]
  have h := congrFun (succAbove_comp_delIdx_succAbove_eq hj) c
  simp only [Function.comp_apply] at h
  rw [h]

private lemma sum_erase_eq_sum_succAbove {n : ℕ} {R : Type*} [AddCommMonoid R]
    (a : Fin (n + 2)) (f : Fin (n + 2) → R) :
    (∑ x ∈ Finset.univ.erase a, f x) = ∑ r : Fin (n + 1), f (a.succAbove r) := by
  refine (Finset.sum_bij (fun (r : Fin (n + 1)) _ ↦ a.succAbove r) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · intro r _
    exact Finset.mem_erase.2 ⟨Fin.succAbove_ne a r, Finset.mem_univ _⟩
  · intro r₁ _ r₂ _ h
    exact (Fin.strictMono_succAbove a).injective h
  · intro x hx
    rcases Fin.exists_succAbove_eq (Finset.mem_erase.1 hx).1 with ⟨r, rfl⟩
    exact ⟨r, Finset.mem_univ r, rfl⟩

/-- Lemma 2 (``): If `\tilde{M}` differs from `M` only in row `p₀`
and column `q₀`, then `per \tilde{M}` equals `per M` plus the linear corrections along row `p₀`
and column `q₀` (with `\tilde{M}_{p₀, q₀} - M_{p₀, q₀}` counted once) plus the quadratic
cross-correlations over `p ≠ p₀` and `q ≠ q₀`. -/
theorem perm_eq_add_sum_row_col_defect {n : ℕ} {R : Type*} [CommRing R]
    (M M' : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (p₀ q₀ : Fin (n + 2))
    (hdiff : ∀ p : Fin (n + 2), p ≠ p₀ → ∀ q : Fin (n + 2), q ≠ q₀ → M' p q = M p q) :
    perm M' =
      perm M +
        ∑ q : Fin (n + 2), (M' p₀ q - M p₀ q) * perm (minor1 M p₀ q) +
        ∑ p ∈ Finset.univ.erase p₀, (M' p q₀ - M p q₀) * perm (minor1 M p q₀) +
        ∑ q ∈ Finset.univ.erase q₀, ∑ p ∈ Finset.univ.erase p₀,
          (M' p₀ q - M p₀ q) * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q) := by
  have hminor_q₀ : minor1 M' p₀ q₀ = minor1 M p₀ q₀ := by
    ext r c
    simp only [minor1_apply]
    exact hdiff _ (Fin.succAbove_ne p₀ r) _ (Fin.succAbove_ne q₀ c)
  have hminor_q : ∀ q ∈ Finset.univ.erase q₀,
      perm (minor1 M' p₀ q) =
        perm (minor1 M p₀ q) +
          ∑ p ∈ Finset.univ.erase p₀, (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q) := by
    intro q hq
    have hq_ne : q ≠ q₀ := (Finset.mem_erase.1 hq).1
    have hcol : ∀ r : Fin (n + 1), ∀ c : Fin (n + 1), c ≠ delIdx q q₀ →
        minor1 M' p₀ q r c = minor1 M p₀ q r c := by
      intro r c hc
      simp only [minor1_apply]
      refine hdiff _ (Fin.succAbove_ne p₀ r) _ ?_
      intro hceq
      apply hc
      apply (Fin.strictMono_succAbove q).injective
      rw [hceq, succAbove_delIdx hq_ne]
    rw [perm_eq_add_sum_col_defect (minor1 M p₀ q) (minor1 M' p₀ q) (delIdx q q₀) hcol]
    congr 1
    rw [sum_erase_eq_sum_succAbove p₀]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [minor1_apply, succAbove_delIdx hq_ne]
    congr 2
    have hdel : delIdx p₀ (p₀.succAbove r) = r :=
      (Fin.strictMono_succAbove p₀).injective
        (succAbove_delIdx (Fin.succAbove_ne p₀ r).symm)
    ext a b
    simp only [minor1_apply, minor2_apply, hdel]
    have hcol_eq := congrFun (succAbove_comp_delIdx_succAbove_eq hq_ne) b
    simp only [Function.comp_apply] at hcol_eq
    rw [hcol_eq]
  have hexpand_col : ∀ p ∈ Finset.univ.erase p₀,
      perm (minor1 M p q₀) =
        ∑ q ∈ Finset.univ.erase q₀, M p₀ q * perm (minor2 M p₀ p q₀ q) := by
    intro p hp
    have hp_ne : p ≠ p₀ := (Finset.mem_erase.1 hp).1
    rw [perm_succ_row (minor1 M p q₀) (delIdx p p₀), sum_erase_eq_sum_succAbove q₀]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [minor1_apply, succAbove_delIdx hp_ne]
    congr 2
    have hdel : delIdx q₀ (q₀.succAbove c) = c :=
      (Fin.strictMono_succAbove q₀).injective
        (succAbove_delIdx (Fin.succAbove_ne q₀ c).symm)
    ext a b
    simp only [minor1_apply, minor2_apply, hdel]
    have hrow_eq := congrFun (succAbove_comp_delIdx_succAbove_eq hp_ne) a
    simp only [Function.comp_apply] at hrow_eq
    rw [hrow_eq]
  rw [perm_succ_row M' p₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀), hminor_q₀]
  rw [perm_succ_row M p₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
  have hsum_q :
      (∑ q ∈ Finset.univ.erase q₀, M' p₀ q * perm (minor1 M' p₀ q)) =
        (∑ q ∈ Finset.univ.erase q₀, M p₀ q * perm (minor1 M p₀ q)) +
        (∑ q ∈ Finset.univ.erase q₀, (M' p₀ q - M p₀ q) * perm (minor1 M p₀ q)) +
        (∑ q ∈ Finset.univ.erase q₀, ∑ p ∈ Finset.univ.erase p₀,
          M p₀ q * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q)) +
        (∑ q ∈ Finset.univ.erase q₀, ∑ p ∈ Finset.univ.erase p₀,
          (M' p₀ q - M p₀ q) * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hminor_q q hq, mul_add, Finset.mul_sum]
    have hsplit :
        M' p₀ q * perm (minor1 M p₀ q) =
          M p₀ q * perm (minor1 M p₀ q) + (M' p₀ q - M p₀ q) * perm (minor1 M p₀ q) := by ring
    have hsplit2 :
        (∑ p ∈ Finset.univ.erase p₀,
          M' p₀ q * ((M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q))) =
        (∑ p ∈ Finset.univ.erase p₀,
          M p₀ q * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q)) +
        (∑ p ∈ Finset.univ.erase p₀,
          (M' p₀ q - M p₀ q) * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsplit, hsplit2]
    ring
  rw [hsum_q]
  have hcol_sum :
      (∑ p ∈ Finset.univ.erase p₀, (M' p q₀ - M p q₀) * perm (minor1 M p q₀)) =
        ∑ q ∈ Finset.univ.erase q₀, ∑ p ∈ Finset.univ.erase p₀,
          M p₀ q * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q) := by
    have h1 : ∀ p ∈ Finset.univ.erase p₀,
        (M' p q₀ - M p q₀) * perm (minor1 M p q₀) =
          ∑ q ∈ Finset.univ.erase q₀,
            M p₀ q * (M' p q₀ - M p q₀) * perm (minor2 M p₀ p q₀ q) := by
      intro p hp
      rw [hexpand_col p hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hcol_sum, ← Finset.add_sum_erase Finset.univ (fun q : Fin (n + 2) ↦
    (M' p₀ q - M p₀ q) * perm (minor1 M p₀ q)) (Finset.mem_univ q₀)]
  ring

end Lemma2

end Papers.arxiv_2109_01740
