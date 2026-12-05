module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14995.Defs
public import PaperLib.Analysis.EquiangularTightFrame.SkewConference
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Johnson Bounds, Jacobsthal Matrices, and Conference-Matrix Ternary Codes

This module formalizes all preliminary theorems of Section 2 of `arXiv:2109.14995` (except the
projective orthogonal array construction, which is in `ProjectiveOA.lean`):

* Theorems `\ref{J1}` and `\ref{J2}`: the restricted Johnson bound and the second Johnson bound
  for ternary constant-weight codes `A_3(n, d, w)`.
* Theorem `\ref{Jacob}`: existence of Jacobsthal matrices of every odd prime power order `p`,
  together with the Paley bordering construction of conference matrices `W(p + 1, p)`.
* Theorem `\ref{con-code}`: optimality of the derived code `D` of a conference matrix `W(n + 1, n)`.
* Theorem `\ref{con-main}`: counterexample at `n = 1` (`conference_double_counterexample_one`) and
  the sharp repaired theorem for `2 ≤ n` (`conference_double_optimal`).
* Corollary `\ref{cor}` and Remark (`W(16, 15)`): `A_3(p ^ m + 1, (p ^ m + 3) / 2, p ^ m) =
  2 * (p ^ m + 1)` and `A_3(16, 9, 15) = 32` via skew-conference doubling.

## Main declarations

* `restricted_johnson_bound_ternary_mul`, `restricted_johnson_bound_ternary`
* `second_johnson_bound_ternary_mul`, `second_johnson_bound_ternary`
* `jacobsthalMatrix`, `exists_jacobsthal_matrix`, `paleyConferenceMatrix`,
  `exists_conference_of_odd_primePow`
* `conference_normalForm_derived_code`, `conference_derived_code`,
  `maxHammingConstWeightCodeCard_conference_derived`
* `conferenceTwo`, `conference_double_counterexample_one`, `conference_double_code`,
  `conference_double_optimal`
* `maxHammingConstWeightCodeCard_odd_prime_pow_succ`
* `isConferenceMatrix_of_isSkewConferenceMatrix`, `skewConferenceDouble`,
  `isSkewConferenceMatrix_skewConferenceDouble`, `conferenceSixteen`,
  `isConferenceMatrix_conferenceSixteen`, `maxHammingConstWeightCodeCard_sixteen`

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Theorem `\ref{J1}` (`main.tex:131-138`): `restricted_johnson_bound_ternary`.
  * Theorem `\ref{Jacob}` (`main.tex:147-149`): `exists_jacobsthal_matrix`.
  * Theorem `\ref{con-code}` (`main.tex:151-156`): `conference_derived_code`,
    `maxHammingConstWeightCodeCard_conference_derived`.
  * Theorem `\ref{J2}` (`main.tex:160-164`): `second_johnson_bound_ternary`.
  * Theorem `\ref{con-main}` (`main.tex:168-178`): `conference_double_counterexample_one`,
    `conference_double_optimal`.
  * Corollary `\ref{cor}` (`main.tex:181-187`): `maxHammingConstWeightCodeCard_odd_prime_pow_succ`.
  * Remark (`main.tex:188`): `isConferenceMatrix_conferenceSixteen`,
    `maxHammingConstWeightCodeCard_sixteen`.

## Formalization notes

* Theorem `\ref{con-main}` (`main.tex:168-178`) omits the hypothesis `2 ≤ n` (`n ≥ 3` by oddness):
  at `n = 1`, the `2 × 2` conference matrix `W(2, 1)` gives minimum distance `1 < (1 + 3) / 2 = 2`
  between `[0, 1]` and `[0, -1]`, and `A_3(2, 2, 1) = 2 ≠ 4` (refuted by
  `conference_double_counterexample_one` and repaired for `2 ≤ n` by `conference_double_optimal`).
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section JohnsonBounds

private lemma maxHammingConstWeightCodeCard_zero_len (d : ℕ) {w : ℕ} (hw : 0 < w) :
    TauCeti.maxHammingConstWeightCodeCard 3 0 d w = 0 := by
  obtain ⟨C, hwt, -, hcard⟩ := TauCeti.exists_hammingConstWeightCode_card_eq (q := 3) 0 d w
  have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
    have hnorm : hammingNorm c = w := hwt c hc
    have hle : hammingNorm c ≤ 0 := by
      simpa using (hammingNorm_le_card_fintype (x := c))
    omega
  rw [← hcard, hC, Finset.card_empty]

/-- Restricted Johnson bound in integer product form: if `3 * w ^ 2 - 4 * n * w + 2 * n * d > 0`,
then `(3 * w ^ 2 - 4 * n * w + 2 * n * d) * A_3(n, d, w) ≤ 2 * n * d`. -/
theorem restricted_johnson_bound_ternary_mul {n d w : ℕ}
    (hden : 0 < 3 * (w : ℤ) ^ 2 - 4 * n * w + 2 * n * d) :
    (3 * (w : ℤ) ^ 2 - 4 * n * w + 2 * n * d) *
        (TauCeti.maxHammingConstWeightCodeCard 3 n d w : ℤ) ≤
      2 * (n : ℤ) * d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hw0 : 0 < w := by
      simp only [CharP.cast_eq_zero, mul_zero] at hden
      by_contra hwle
      have hwz : w = 0 := by omega
      simp [hwz] at hden
    rw [maxHammingConstWeightCodeCard_zero_len d hw0]
    simp
  · have hden_r : (0 : ℝ) < (d : ℝ) - 2 * w + (3 : ℝ) * w ^ 2 / (((3 : ℝ) - 1) * n) := by
      have hn_r : (0 : ℝ) < n := by exact_mod_cast hn
      have hden_pos : (0 : ℝ) < 3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d := by
        exact_mod_cast hden
      have heq : (d : ℝ) - 2 * w + (3 : ℝ) * w ^ 2 / (((3 : ℝ) - 1) * n) =
          (3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d) / (2 * n) := by
        field_simp; ring
      rw [heq]
      positivity
    have hbound := TauCeti.maxHammingConstWeightCodeCard_cast_le_restrictedJohnson
      (q := 3) hn (by omega) hden_r
    norm_num at hbound
    have hn_r : (0 : ℝ) < n := by exact_mod_cast hn
    have heq_rhs : (d : ℝ) / ((d : ℝ) - 2 * w + 3 * w ^ 2 / (2 * n)) =
        (2 * (n : ℝ) * d) / (3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d) := by
      field_simp; ring
    rw [heq_rhs] at hbound
    have hden_pos : (0 : ℝ) < 3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d := by
      exact_mod_cast hden
    have hmul_r := (le_div_iff₀ hden_pos).mp hbound
    have hmul_r' : (3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d) *
        (TauCeti.maxHammingConstWeightCodeCard 3 n d w : ℝ) ≤ 2 * (n : ℝ) * d := by
      linarith
    exact_mod_cast hmul_r'

/-- Restricted Johnson bound for ternary constant-weight codes: if
`3 * w ^ 2 - 4 * n * w + 2 * n * d > 0`, then
`A_3(n, d, w) ≤ ⌊(2 * n * d) / (3 * w ^ 2 - 4 * n * w + 2 * n * d)⌋`. -/
theorem restricted_johnson_bound_ternary {n d w : ℕ}
    (hden : 0 < 3 * (w : ℤ) ^ 2 - 4 * n * w + 2 * n * d) :
    TauCeti.maxHammingConstWeightCodeCard 3 n d w ≤
      Nat.floor ((2 * (n : ℝ) * d) / (3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d)) := by
  refine Nat.le_floor ?_
  have hden_pos : (0 : ℝ) < 3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d := by exact_mod_cast hden
  rw [le_div_iff₀ hden_pos]
  have hmul : (3 * (w : ℝ) ^ 2 - 4 * n * w + 2 * n * d) *
      (TauCeti.maxHammingConstWeightCodeCard 3 n d w : ℝ) ≤ 2 * (n : ℝ) * d := by
    exact_mod_cast restricted_johnson_bound_ternary_mul hden
  linarith

/-- Second Johnson bound in division-free form: for `1 ≤ w`,
`w * A_3(n, d, w) ≤ 2 * n * A_3(n - 1, d, w - 1)`. -/
theorem second_johnson_bound_ternary_mul {n d w : ℕ} (hw : 1 ≤ w) :
    w * TauCeti.maxHammingConstWeightCodeCard 3 n d w ≤
      2 * n * TauCeti.maxHammingConstWeightCodeCard 3 (n - 1) d (w - 1) := by
  classical
  cases n with
  | zero =>
    rw [maxHammingConstWeightCodeCard_zero_len d (by omega)]
    simp
  | succ k =>
    obtain ⟨C, hwt, hdist, hcard⟩ :=
      TauCeti.exists_hammingConstWeightCode_card_eq (q := 3) (k + 1) d w
    rw [← hcard, Nat.succ_sub_one]
    have hsum_rows : (∑ c ∈ C, ∑ i : Fin (k + 1), if c i ≠ 0 then 1 else 0) = w * C.card := by
      have hterm : ∀ c ∈ C, (∑ i : Fin (k + 1), if c i ≠ 0 then 1 else 0) = w := fun c hc ↦ by
        simpa [hammingNorm, Finset.card_filter] using hwt c hc
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hfin3 : ∀ a : Fin 3, a ≠ 0 ↔ a = 1 ∨ a = 2 := by decide
    have hcol_bound : ∀ (i : Fin (k + 1)) (a : Fin 3), a ≠ 0 →
        (C.filter fun c ↦ c i = a).card ≤ TauCeti.maxHammingConstWeightCodeCard 3 k d (w - 1) := by
      intro i a ha
      let Cia : Finset (Fin (k + 1) → Fin 3) := C.filter fun c ↦ c i = a
      let punct : (Fin (k + 1) → Fin 3) → (Fin k → Fin 3) := fun c ↦ c ∘ i.succAbove
      have hinj : Set.InjOn punct Cia := by
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁a : c₁ i = a := (Finset.mem_filter.mp hc₁).2
        have hc₂a : c₂ i = a := (Finset.mem_filter.mp hc₂).2
        funext j
        rcases eq_or_ne j i with rfl | hj
        · exact hc₁a.trans hc₂a.symm
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun heq m
      rw [← Finset.card_image_of_injOn hinj]
      refine TauCeti.card_le_maxHammingConstWeightCodeCard ?_ ?_
        (Fintype.card_fin k) (Fintype.card_fin 3)
      · intro c' hc'
        rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
        have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
        have hci : c i = a := (Finset.mem_filter.mp hc).2
        have hwt_c : hammingNorm c = w := hwt c hcC
        have hsplit : hammingNorm c = (if c i ≠ 0 then 1 else 0) + hammingNorm (punct c) := by
          simp only [hammingNorm, Finset.card_filter, punct, Function.comp_apply]
          exact Fin.sum_univ_succAbove (fun j ↦ if c j ≠ 0 then 1 else 0) i
        have hci_nz : c i ≠ 0 := by rw [hci]; exact ha
        have hite : (if c i ≠ 0 then 1 else 0) = 1 := by simp [hci_nz]
        rw [hite] at hsplit
        omega
      · intro x' hx' y' hy' hne
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
        have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
        have hxi : x i = a := (Finset.mem_filter.mp hx).2
        have hyi : y i = a := (Finset.mem_filter.mp hy).2
        have hxy : x ≠ y := fun h ↦ hne (congrArg punct h)
        have hsplit : hammingDist x y =
            (if x i ≠ y i then 1 else 0) + hammingDist (punct x) (punct y) := by
          simp only [hammingDist, Finset.card_filter, punct, Function.comp_apply]
          exact Fin.sum_univ_succAbove (fun j ↦ if x j ≠ y j then 1 else 0) i
        have hite : (if x i ≠ y i then 1 else 0) = 0 := by simp [hxi, hyi]
        rw [hite, zero_add] at hsplit
        rw [← hsplit]
        exact hdist x hxC y hyC hxy
    have hswap : (∑ c ∈ C, ∑ i : Fin (k + 1), if c i ≠ 0 then 1 else 0) =
        ∑ i : Fin (k + 1), (C.filter fun c ↦ c i ≠ 0).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
    have hsplit_i : ∀ i : Fin (k + 1),
        (C.filter fun c ↦ c i ≠ 0).card ≤
          2 * TauCeti.maxHammingConstWeightCodeCard 3 k d (w - 1) := by
      intro i
      have hunion : (C.filter fun c ↦ c i ≠ 0) =
          (C.filter fun c ↦ c i = 1) ∪ (C.filter fun c ↦ c i = 2) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_union, hfin3]
        tauto
      have hdisj : Disjoint (C.filter fun c ↦ c i = 1) (C.filter fun c ↦ c i = 2) := by
        rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have h12 : (1 : Fin 3) = 2 := h1.2.symm.trans h2.2
        exact absurd h12 (by decide)
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have b1 := hcol_bound i 1 (by decide)
      have b2 := hcol_bound i 2 (by decide)
      omega
    calc w * C.card = ∑ c ∈ C, ∑ i : Fin (k + 1), if c i ≠ 0 then 1 else 0 := hsum_rows.symm
      _ = ∑ i : Fin (k + 1), (C.filter fun c ↦ c i ≠ 0).card := hswap
      _ ≤ ∑ _i : Fin (k + 1), 2 * TauCeti.maxHammingConstWeightCodeCard 3 k d (w - 1) :=
        Finset.sum_le_sum fun i _ ↦ hsplit_i i
      _ = 2 * (k + 1) * TauCeti.maxHammingConstWeightCodeCard 3 k d (w - 1) := by
        simp [Finset.sum_const, smul_eq_mul]; ring

/-- Second Johnson bound for ternary constant-weight codes: for `1 ≤ w`,
`A_3(n, d, w) ≤ ⌊(2 * n / w) * A_3(n - 1, d, w - 1)⌋`. -/
theorem second_johnson_bound_ternary {n d w : ℕ} (hw : 1 ≤ w) :
    TauCeti.maxHammingConstWeightCodeCard 3 n d w ≤
      Nat.floor
        (((2 : ℝ) * n / w) * TauCeti.maxHammingConstWeightCodeCard 3 (n - 1) d (w - 1)) := by
  refine Nat.le_floor ?_
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hmul : (w : ℝ) * TauCeti.maxHammingConstWeightCodeCard 3 n d w ≤
      2 * (n : ℝ) * TauCeti.maxHammingConstWeightCodeCard 3 (n - 1) d (w - 1) := by
    exact_mod_cast second_johnson_bound_ternary_mul (n := n) (d := d) hw
  rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
  linarith

end JohnsonBounds

section JacobsthalAndPaley

/-- The Jacobsthal matrix `Q : Matrix F F ℤ` over a finite field `F` with entry
`Q x y = quadraticChar F (y - x)`. -/
noncomputable def jacobsthalMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix F F ℤ :=
  Matrix.of fun x y ↦ quadraticChar F (y - x)

/-- Definitional unfolding of `jacobsthalMatrix`. -/
theorem jacobsthalMatrix_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    jacobsthalMatrix F = Matrix.of fun x y ↦ quadraticChar F (y - x) := by
  rw [jacobsthalMatrix.eq_1]

@[simp]
theorem jacobsthalMatrix_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x y : F) :
    jacobsthalMatrix F x y = quadraticChar F (y - x) := by
  rw [jacobsthalMatrix_def]; rfl

theorem jacobsthalMatrix_diag (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    jacobsthalMatrix F x x = 0 := by
  simp

theorem jacobsthalMatrix_offDiag (F : Type*) [Field F] [Fintype F] [DecidableEq F] {x y : F}
    (hxy : x ≠ y) : jacobsthalMatrix F x y = 1 ∨ jacobsthalMatrix F x y = -1 := by
  rw [jacobsthalMatrix_apply]
  exact quadraticChar_dichotomy (sub_ne_zero.mpr hxy.symm)

theorem jacobsthalMatrix_zeroOneNegOne (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsZeroOneNegOneMatrix (jacobsthalMatrix F) := by
  rw [isZeroOneNegOneMatrix_iff]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · exact Or.inl (jacobsthalMatrix_diag F x)
  · exact Or.inr (jacobsthalMatrix_offDiag F hxy)

theorem jacobsthalMatrix_rowSum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (x : F) : ∑ y : F, jacobsthalMatrix F x y = 0 := by
  simp only [jacobsthalMatrix_apply]
  change ∑ y : F, quadraticChar F ((Equiv.subRight x) y) = 0
  rw [Equiv.sum_comp (Equiv.subRight x) (fun z ↦ quadraticChar F z)]
  exact quadraticChar_sum_zero hchar

theorem jacobsthalMatrix_colSum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (y : F) : ∑ x : F, jacobsthalMatrix F x y = 0 := by
  simp only [jacobsthalMatrix_apply]
  change ∑ x : F, quadraticChar F ((Equiv.subLeft y) x) = 0
  rw [Equiv.sum_comp (Equiv.subLeft y) (fun z ↦ quadraticChar F z)]
  exact quadraticChar_sum_zero hchar

theorem jacobsthalMatrix_mul_transpose (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    jacobsthalMatrix F * (jacobsthalMatrix F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - Matrix.of fun _ _ ↦ 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  simp only [Matrix.transpose_apply, jacobsthalMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    have hsplit : ∑ z : F, quadraticChar F (z - x) * quadraticChar F (z - x) =
        ∑ w : F, quadraticChar F w * quadraticChar F w :=
      Equiv.sum_comp (Equiv.subRight x) (fun w ↦ quadraticChar F w * quadraticChar F w)
    rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      quadraticChar_zero, mul_zero, zero_add]
    have hones : ∀ w ∈ (Finset.univ : Finset F).erase 0,
        quadraticChar F w * quadraticChar F w = 1 := fun w hw ↦ by
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      rw [← sq]
      exact quadraticChar_sq_one hw0
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · simp only [hxy, ↓reduceIte, mul_zero, zero_sub]
    let d : F := x - y
    have hd : d ≠ 0 := sub_ne_zero.mpr hxy
    have hshift : ∑ z : F, quadraticChar F (z - x) * quadraticChar F (z - y) =
        ∑ w : F, quadraticChar F w * quadraticChar F (w + d) := by
      rw [← Equiv.sum_comp (Equiv.subRight x)
        (fun w ↦ quadraticChar F w * quadraticChar F (w + d))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [d, sub_add_sub_cancel]
    rw [hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      quadraticChar_zero, zero_mul, zero_add]
    have hrewrite : ∀ w ∈ (Finset.univ : Finset F).erase 0,
        quadraticChar F w * quadraticChar F (w + d) = quadraticChar F (1 + d * w⁻¹) := by
      intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      rw [← map_mul, show w * (w + d) = w ^ 2 * (1 + d * w⁻¹) by field_simp [hw0],
        map_mul, quadraticChar_sq_one' hw0, one_mul]
    rw [Finset.sum_congr rfl hrewrite]
    have hbij : ∑ w ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (1 + d * w⁻¹) =
        ∑ u ∈ (Finset.univ : Finset F).erase 1, quadraticChar F u :=
      Finset.sum_bij (fun w _ ↦ 1 + d * w⁻¹)
        (fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ mul_ne_zero hd
          (inv_ne_zero (Finset.mem_erase.mp hw).1) (by linear_combination h), Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ inv_injective (mul_left_cancel₀ hd (by linear_combination heq)))
        (fun u hu ↦ ⟨d * (u - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd
          (inv_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)), Finset.mem_univ _⟩,
          by field_simp [hd, sub_ne_zero.mpr (Finset.mem_erase.mp hu).1]; ring⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hall := Finset.add_sum_erase (Finset.univ : Finset F) (fun u ↦ quadraticChar F u)
      (Finset.mem_univ (1 : F))
    rw [quadraticChar_sum_zero hchar, map_one] at hall
    linarith

/-- Existence of Jacobsthal matrices: for every odd prime power `p`, there exists a
`(0, ±1)`-matrix `Q` of order `p` with `0` on the diagonal, `±1` off the diagonal, row and column
sums `0`, and `Q * Qᵀ = p • 1 - J_p`. -/
theorem exists_jacobsthal_matrix {p : ℕ} (hp : IsPrimePow p) (hodd : Odd p) :
    ∃ Q : Matrix (Fin p) (Fin p) ℤ,
      IsZeroOneNegOneMatrix Q ∧
      (∀ i, Q i i = 0) ∧
      (∀ i j, i ≠ j → Q i j = 1 ∨ Q i j = -1) ∧
      (∀ i, ∑ j, Q i j = 0) ∧
      (∀ j, ∑ i, Q i j = 0) ∧
      Q * Qᵀ = (p : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) - Matrix.of fun _ _ ↦ 1 := by
  classical
  rw [isPrimePow_def] at hp
  rcases hp with ⟨q, k, hq, hk, hqk⟩
  have : Fact (Nat.Prime q) := ⟨Nat.prime_iff.mpr hq⟩
  let F := GaloisField q k
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q k (by omega), hqk]
  have hchar : ringChar F ≠ 2 := by
    have hcp : CharP F q := inferInstance
    rw [ringChar.eq_iff.mpr hcp]
    intro hq2
    subst hq2
    have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [hqk] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  let e : Fin p ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
  let Q : Matrix (Fin p) (Fin p) ℤ := Matrix.reindex e.symm e.symm (jacobsthalMatrix F)
  have hQ01 : IsZeroOneNegOneMatrix Q := isZeroOneNegOneMatrix_iff.mpr fun i j ↦
    (isZeroOneNegOneMatrix_iff.mp (jacobsthalMatrix_zeroOneNegOne F)) (e i) (e j)
  refine ⟨Q, hQ01, fun i ↦ jacobsthalMatrix_diag F _,
    fun i j hij ↦ jacobsthalMatrix_offDiag F (e.injective.ne hij),
    fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · change ∑ j : Fin p, jacobsthalMatrix F (e i) (e j) = 0
    rw [Equiv.sum_comp e (fun z ↦ jacobsthalMatrix F (e i) z)]
    exact jacobsthalMatrix_rowSum F hchar (e i)
  · change ∑ i : Fin p, jacobsthalMatrix F (e i) (e j) = 0
    rw [Equiv.sum_comp e (fun z ↦ jacobsthalMatrix F z (e j))]
    exact jacobsthalMatrix_colSum F hchar (e j)
  · ext i j
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul]
    simp only [Matrix.transpose_apply, Q, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    rw [Equiv.sum_comp e (fun z ↦ jacobsthalMatrix F (e i) z * jacobsthalMatrix F (e j) z)]
    have hmul := congrFun (congrFun (jacobsthalMatrix_mul_transpose F hchar) (e i)) (e j)
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul] at hmul
    simp only [Matrix.transpose_apply, hcardF, e.apply_eq_iff_eq] at hmul
    exact hmul

/-- The bordered conference matrix of order `|F| + 1` built from `jacobsthalMatrix F`. -/
noncomputable def paleyConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => jacobsthalMatrix F x y

/-- Definitional unfolding of `paleyConferenceMatrix`. -/
theorem paleyConferenceMatrix_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyConferenceMatrix F = Matrix.of fun a b ↦ match a, b with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some x, some y => jacobsthalMatrix F x y := by
  rw [paleyConferenceMatrix.eq_1]; rfl

@[simp]
theorem paleyConferenceMatrix_none_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyConferenceMatrix F none none = 0 := by
  rw [paleyConferenceMatrix_def]; rfl

@[simp]
theorem paleyConferenceMatrix_none_some (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    paleyConferenceMatrix F none (some x) = 1 := by
  rw [paleyConferenceMatrix_def]; rfl

@[simp]
theorem paleyConferenceMatrix_some_none (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) :
    paleyConferenceMatrix F (some x) none = 1 := by
  rw [paleyConferenceMatrix_def]; rfl

@[simp]
theorem paleyConferenceMatrix_some_some (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x y : F) :
    paleyConferenceMatrix F (some x) (some y) = jacobsthalMatrix F x y := by
  rw [paleyConferenceMatrix_def]; rfl

/-- Over any finite field of odd characteristic, `paleyConferenceMatrix F` is a conference matrix
`W(|F| + 1, |F|)`. -/
theorem isConferenceMatrix_paleyConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) : IsConferenceMatrix (paleyConferenceMatrix F) := by
  rw [isConferenceMatrix_def, isWeighingMatrix_iff, isZeroOneNegOneMatrix_iff]
  refine ⟨by simp [Fintype.card_option], fun a b ↦ ?_, ?_⟩
  · cases a with
    | none => cases b <;> simp
    | some x => cases b with
      | none => simp
      | some y =>
        simpa using (isZeroOneNegOneMatrix_iff.mp (jacobsthalMatrix_zeroOneNegOne F)) x y
  · ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_option,
      Nat.add_sub_cancel]
    cases a with
    | none => cases b with
      | none => simp [Fintype.sum_option]
      | some y =>
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, Fintype.sum_option,
          paleyConferenceMatrix_none_none, paleyConferenceMatrix_none_some,
          Matrix.transpose_apply, paleyConferenceMatrix_some_none,
          paleyConferenceMatrix_some_some, zero_mul, zero_add, one_mul]
        exact jacobsthalMatrix_rowSum F hchar y
    | some x => cases b with
      | none =>
        simp only [reduceCtorEq, ↓reduceIte, mul_zero, Fintype.sum_option,
          paleyConferenceMatrix_some_none, paleyConferenceMatrix_none_none,
          Matrix.transpose_apply, paleyConferenceMatrix_none_some,
          paleyConferenceMatrix_some_some, mul_zero, zero_add, mul_one]
        exact jacobsthalMatrix_rowSum F hchar x
      | some y =>
        simp only [Option.some.injEq, Fintype.sum_option, paleyConferenceMatrix_some_none,
          Matrix.transpose_apply, paleyConferenceMatrix_some_some, mul_one]
        have hmul := congrFun (congrFun (jacobsthalMatrix_mul_transpose F hchar) x) y
        rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul] at hmul
        simp only [Matrix.transpose_apply] at hmul
        rw [hmul]
        by_cases hxy : x = y <;> simp [hxy]

/-- Existence of a conference matrix `W(p + 1, p)` for every odd prime power `p`. -/
theorem exists_conference_of_odd_primePow {p : ℕ} (hp : IsPrimePow p) (hodd : Odd p) :
    ∃ C : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ, IsConferenceMatrix C := by
  classical
  rw [isPrimePow_def] at hp
  rcases hp with ⟨q, k, hq, hk, hqk⟩
  have : Fact (Nat.Prime q) := ⟨Nat.prime_iff.mpr hq⟩
  let F := GaloisField q k
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q k (by omega), hqk]
  have hchar : ringChar F ≠ 2 := by
    have hcp : CharP F q := inferInstance
    rw [ringChar.eq_iff.mpr hcp]
    intro hq2; subst hq2
    have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [hqk] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  let e : Option F ≃ Fin (p + 1) := Fintype.equivFinOfCardEq (by simp [hcardF])
  refine ⟨Matrix.reindex e e (paleyConferenceMatrix F), ?_⟩
  rw [isConferenceMatrix_fin_succ]
  have hconf := isConferenceMatrix_paleyConferenceMatrix F hchar
  have hweigh : IsWeighingMatrix (paleyConferenceMatrix F) p := by
    simpa [Fintype.card_option, hcardF] using ((isConferenceMatrix_def _).mp hconf).2
  exact hweigh.reindex e e

end JacobsthalAndPaley

section ConferenceCodes

private lemma conference_derived_commonSupport {n : ℕ} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hC : IsNormalForm n C) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    commonSupport (normalFormDerived (Nat.le_succ n) C i₁)
      (normalFormDerived (Nat.le_succ n) C i₂) = n - 2 := by
  classical
  let D := normalFormDerived (Nat.le_succ n) C
  have hC_weigh : IsWeighingMatrix C n := ((isNormalForm_def n C).mp hC).1
  have hno_both : ∀ j : Fin n, D i₁ j ≠ 0 ∨ D i₂ j ≠ 0 := by
    intro j
    by_contra hboth
    push Not at hboth
    have hjlt : j.val + 1 < n + 1 := Nat.add_lt_of_lt_sub j.isLt
    let jcol : Fin (n + 1) := ⟨j.val + 1, hjlt⟩
    let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ C r jcol = 0
    have hcol : hammingNorm (fun r : Fin (n + 1) ↦ C r jcol) = n :=
      hC_weigh.col_hammingNorm_eq jcol
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (fun r ↦ C r jcol = 0)
    have hnz : (Finset.univ.filter fun r : Fin (n + 1) ↦ ¬ C r jcol = 0).card = n := hcol
    rw [hnz, Finset.card_univ, Fintype.card_fin] at hpart
    have hZ : Z.card = 1 := by change Z.card + n = n + 1 at hpart; omega
    let r₁ : Fin (n + 1) := ⟨n + 1 - n + i₁.val, by omega⟩
    let r₂ : Fin (n + 1) := ⟨n + 1 - n + i₂.val, by omega⟩
    have hr₁ : r₁ ∈ Z := by simpa [Z, D, normalFormDerived_apply, r₁, jcol] using hboth.1
    have hr₂ : r₂ ∈ Z := by simpa [Z, D, normalFormDerived_apply, r₂, jcol] using hboth.2
    have hr_ne : r₁ ≠ r₂ := fun h ↦
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega))
    have hlt1 : 1 < Z.card := Finset.one_lt_card.mpr ⟨r₁, hr₁, r₂, hr₂, hr_ne⟩
    omega
  let S₁ : Finset (Fin (n + 1 - 1)) := Finset.univ.filter fun j ↦ D i₁ j ≠ 0
  let S₂ : Finset (Fin (n + 1 - 1)) := Finset.univ.filter fun j ↦ D i₂ j ≠ 0
  let e : Fin (n + 1 - 1) ≃ Fin n := finCongr (Nat.add_sub_cancel n 1)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [e] using hno_both (e j)
  have hinter : S₁ ∩ S₂ = Finset.univ.filter fun j ↦ D i₁ j ≠ 0 ∧ D i₂ j ≠ 0 := by
    ext j; simp [S₁, S₂]
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, Finset.card_univ, Fintype.card_fin, hinter] at hcard
  have hS₁ : S₁.card = n - 1 := normalFormDerived_row_hammingNorm (Nat.le_succ n) hC i₁
  have hS₂ : S₂.card = n - 1 := normalFormDerived_row_hammingNorm (Nat.le_succ n) hC i₂
  rw [commonSupport_def]
  change (Finset.univ.filter fun j ↦ D i₁ j ≠ 0 ∧ D i₂ j ≠ 0).card = n - 2
  have hn1' : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, hne⟩
  have hn2 : 2 ≤ n := hn1'
  omega

/-- Properties of the derived code `matrixRowCode D` (reindexed to length `n`) for a normal-form
conference matrix `C` of order `n + 1` (`1 ≤ n`). -/
theorem conference_normalForm_derived_code {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsNormalForm n C) :
    let D : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.reindex (Equiv.refl _) (finCongr (Nat.add_sub_cancel n 1))
        (normalFormDerived (Nat.le_succ n) C)
    (matrixRowCode D).card = n ∧
    (∀ c ∈ matrixRowCode D, hammingNorm c = n - 1) ∧
    (∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y → (n + 3) / 2 ≤ hammingDist x y) ∧
    (2 ≤ n → ∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y →
      hammingDist x y = (n + 3) / 2) ∧
    (2 ≤ n → (matrixRowCode D : Set (Fin n → Fin 3)).hammingMinDist = (n + 3) / 2) := by
  intro D
  let e : Fin (n + 1 - 1) ≃ Fin n := finCongr (Nat.add_sub_cancel n 1)
  let D₀ := normalFormDerived (Nat.le_succ n) C
  have h01₀ := normalFormDerived_zeroOneNegOne (Nat.le_succ n) hC
  have h01 : IsZeroOneNegOneMatrix D :=
    isZeroOneNegOneMatrix_iff.mpr fun i j ↦ (isZeroOneNegOneMatrix_iff.mp h01₀) i (e.symm j)
  have hD_mul := normalFormDerived_mul_transpose (Nat.le_succ n) hC
  have hnorm_eq (i : Fin n) : hammingNorm (D i) = n - 1 := by
    have heq : hammingNorm (D i) = hammingNorm (D₀ i) := by
      rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
      simp only [D, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      exact Equiv.sum_comp e.symm (fun k ↦ if D₀ i k ≠ 0 then 1 else 0)
    rw [heq]
    exact normalFormDerived_row_hammingNorm (Nat.le_succ n) hC i
  have hdist_eq : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ → hammingDist (D i₁) (D i₂) = (n + 3) / 2 := by
    intro i₁ i₂ hne
    have hdot₀ : D₀ i₁ ⬝ᵥ D₀ i₂ = -1 := by
      have h := congrFun (congrFun hD_mul i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, zero_sub] at h
      exact h
    have hdot : D i₁ ⬝ᵥ D i₂ = -1 := by
      rw [← hdot₀]; simp only [dotProduct, D, D₀, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.coe_refl, id_eq]
      exact Equiv.sum_comp e.symm (fun k ↦ D₀ i₁ k * D₀ i₂ k)
    have hcomm₀ := conference_derived_commonSupport hC hne
    have hcomm : commonSupport (D i₁) (D i₂) = n - 2 := by
      rw [← hcomm₀, commonSupport_def, commonSupport_def, Finset.card_filter, Finset.card_filter]
      simp only [D, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      exact Equiv.sum_comp e.symm (fun k ↦ if D₀ i₁ k ≠ 0 ∧ D₀ i₂ k ≠ 0 then 1 else 0)
    have hid := two_mul_hammingDist_eq (h01.row i₁) (h01.row i₂)
    change 2 * (hammingDist (D i₁) (D i₂) : ℤ) =
      2 * (hammingNorm (D i₁) : ℤ) + 2 * (hammingNorm (D i₂) : ℤ) -
        3 * (commonSupport (D i₁) (D i₂) : ℤ) - D i₁ ⬝ᵥ D i₂ at hid
    have hn1' : 1 < n := by simpa using Fintype.one_lt_card_iff.mpr ⟨i₁, i₂, hne⟩
    have hn2 : 2 ≤ n := hn1'
    rw [hnorm_eq i₁, hnorm_eq i₂, hcomm, hdot, Int.ofNat_sub hn, Int.ofNat_sub hn2] at hid
    omega
  have hinj : Function.Injective (fun i : Fin n ↦ toFin3 ∘ D i) := by
    intro i₁ i₂ heq
    by_contra hne
    have h0 : hammingDist (toFin3 ∘ D i₁) (toFin3 ∘ D i₂) = 0 := by
      rw [show toFin3 ∘ D i₁ = toFin3 ∘ D i₂ from heq, hammingDist_self]
    rw [hammingDist_toFin3_comp (h01.row i₁) (h01.row i₂), hdist_eq hne] at h0
    omega
  have hcard : (matrixRowCode D).card = n := by
    classical
    rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have hwt : ∀ c ∈ matrixRowCode D, hammingNorm c = n - 1 := by
    intro c hc
    rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
    rw [hammingNorm_toFin3_comp (h01.row i), hnorm_eq i]
  have hpair : ∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y →
      hammingDist x y = (n + 3) / 2 := by
    intro x hx y hy hxy
    rcases mem_matrixRowCode_iff.mp hx with ⟨i₁, rfl⟩
    rcases mem_matrixRowCode_iff.mp hy with ⟨i₂, rfl⟩
    have hne : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
    rw [hammingDist_toFin3_comp (h01.row i₁) (h01.row i₂)]
    exact hdist_eq hne
  refine ⟨hcard, hwt, fun x hx y hy hxy ↦ (hpair x hx y hy hxy).ge, fun _ ↦ hpair, fun hn2 ↦ ?_⟩
  have hnt : (matrixRowCode D : Set (Fin n → Fin 3)).Nontrivial :=
    ⟨toFin3 ∘ D ⟨0, hn⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨0, hn⟩, rfl⟩),
      toFin3 ∘ D ⟨1, hn2⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨1, hn2⟩, rfl⟩),
      hinj.ne (by simp [Fin.ext_iff])⟩
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  have hxy_d : hammingDist x y = (n + 3) / 2 :=
    hpair x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  rw [← hmin, hxy_d]

/-- From any conference matrix `C` of order `n + 1` (`1 ≤ n`), normalizing `C` produces a derived
matrix `D` whose rows form an `(n, n, (n + 3) / 2)` constant-weight `n - 1` ternary code. -/
theorem conference_derived_code {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C) :
    ∃ (σ : Equiv.Perm (Fin (n + 1))) (s : Fin (n + 1) → ℤ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      IsNormalForm n (Matrix.of fun i j ↦ s i * C (σ i) j) ∧
        let D : Matrix (Fin n) (Fin n) ℤ :=
          Matrix.reindex (Equiv.refl _) (finCongr (Nat.add_sub_cancel n 1))
            (normalFormDerived (Nat.le_succ n) (Matrix.of fun i j ↦ s i * C (σ i) j))
        (matrixRowCode D).card = n ∧
        (∀ c ∈ matrixRowCode D, hammingNorm c = n - 1) ∧
        (∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y → (n + 3) / 2 ≤ hammingDist x y) ∧
        (2 ≤ n → (matrixRowCode D : Set (Fin n → Fin 3)).hammingMinDist = (n + 3) / 2) := by
  have hCn : IsWeighingMatrix C n := (isConferenceMatrix_fin_succ C).mp hC
  obtain ⟨σ, s, hs, hnf⟩ := exists_normalForm_of_isWeighingMatrix (by omega : 1 ≤ n + 1) hCn
  have hcode := conference_normalForm_derived_code hn hnf
  exact ⟨σ, s, hs, hnf, hcode.1, hcode.2.1, hcode.2.2.1, hcode.2.2.2.2⟩

/-- If a conference matrix of order `n + 1` exists with `1 ≤ n`, then
`A_3(n, (n + 3) / 2, n - 1) = n`. -/
theorem maxHammingConstWeightCodeCard_conference_derived {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C) :
    TauCeti.maxHammingConstWeightCodeCard 3 n ((n + 3) / 2) (n - 1) = n := by
  obtain ⟨σ, s, -, _hnf, hcard, hwt, hdist, -⟩ := conference_derived_code hn hC
  have hle_lower : n ≤ TauCeti.maxHammingConstWeightCodeCard 3 n ((n + 3) / 2) (n - 1) := by
    let D : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.reindex (Equiv.refl _) (finCongr (Nat.add_sub_cancel n 1))
        (normalFormDerived (Nat.le_succ n) (Matrix.of fun i j ↦ s i * C (σ i) j))
    calc n = (matrixRowCode D).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 n ((n + 3) / 2) (n - 1) :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt hdist
          (Fintype.card_fin n) (Fintype.card_fin 3)
  have hodd : Odd n := hC.odd_sub_one hn
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1 + 3) / 2 = k + 2 := by omega
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hdiv, hsub] at hle_lower ⊢
  have hden : (0 : ℤ) < 3 * ((2 * k : ℕ) : ℤ) ^ 2 - 4 * (2 * k + 1 : ℕ) * (2 * k : ℕ) +
      2 * (2 * k + 1 : ℕ) * (k + 2 : ℕ) := by
    push_cast
    nlinarith
  have hmul := restricted_johnson_bound_ternary_mul (n := 2 * k + 1) (d := k + 2) (w := 2 * k) hden
  have hden_eq : 3 * ((2 * k : ℕ) : ℤ) ^ 2 - 4 * (2 * k + 1 : ℕ) * (2 * k : ℕ) +
      2 * (2 * k + 1 : ℕ) * (k + 2 : ℕ) = 2 * k + 4 := by
    push_cast; ring
  have hrhs_eq : 2 * ((2 * k + 1 : ℕ) : ℤ) * (k + 2 : ℕ) = (2 * k + 4) * (2 * k + 1) := by
    push_cast; ring
  rw [hden_eq, hrhs_eq] at hmul
  have hle_upper : TauCeti.maxHammingConstWeightCodeCard 3 (2 * k + 1) (k + 2) (2 * k) ≤
      2 * k + 1 := by
    have : (2 * (k : ℤ) + 4) * (TauCeti.maxHammingConstWeightCodeCard 3 (2 * k + 1)
        (k + 2) (2 * k) : ℤ) ≤ (2 * (k : ℤ) + 4) * (2 * k + 1) := hmul
    have := le_of_mul_le_mul_left this (by omega : (0 : ℤ) < 2 * k + 4)
    exact_mod_cast this
  exact le_antisymm hle_upper hle_lower

/-- The `2 × 2` conference matrix `W(2, 1)` serving as a counterexample at order `n + 1 = 2`. -/
def conferenceTwo : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp]
theorem conferenceTwo_apply (i j : Fin 2) :
    conferenceTwo i j = if i = j then 0 else 1 := by
  rw [conferenceTwo.eq_1]; rfl

theorem isConferenceMatrix_conferenceTwo : IsConferenceMatrix conferenceTwo := by
  rw [isConferenceMatrix_fin_succ, isWeighingMatrix_iff, isZeroOneNegOneMatrix_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Counterexample at `n = 1`: for the `2 × 2` conference matrix `C = conferenceTwo`, the combined
row code of `C` and `-C` has two distinct codewords at Hamming distance `1 < (1 + 3) / 2 = 2`,
and `A_3(2, 2, 1) = 2 ≠ 4 = 2 * (1 + 1)`. -/
theorem conference_double_counterexample_one :
    IsConferenceMatrix conferenceTwo ∧
    (∃ x ∈ matrixRowCode conferenceTwo ∪ matrixRowCode (-conferenceTwo),
      ∃ y ∈ matrixRowCode conferenceTwo ∪ matrixRowCode (-conferenceTwo),
        x ≠ y ∧ hammingDist x y < (1 + 3) / 2) ∧
    TauCeti.maxHammingConstWeightCodeCard 3 (1 + 1) ((1 + 3) / 2) 1 = 2 ∧
    TauCeti.maxHammingConstWeightCodeCard 3 (1 + 1) ((1 + 3) / 2) 1 ≠ 2 * (1 + 1) := by
  have hC := isConferenceMatrix_conferenceTwo
  let x : Fin 2 → Fin 3 := toFin3 ∘ conferenceTwo 0
  let y : Fin 2 → Fin 3 := toFin3 ∘ (-conferenceTwo) 0
  have hx : x ∈ matrixRowCode conferenceTwo ∪ matrixRowCode (-conferenceTwo) :=
    Finset.mem_union_left _ (mem_matrixRowCode_iff.mpr ⟨0, rfl⟩)
  have hy : y ∈ matrixRowCode conferenceTwo ∪ matrixRowCode (-conferenceTwo) :=
    Finset.mem_union_right _ (mem_matrixRowCode_iff.mpr ⟨0, rfl⟩)
  have hne : x ≠ y := by
    intro heq
    have h1 := congrFun heq 1
    simp [x, y, toFin3_one, toFin3_neg_one] at h1
  have hdist : hammingDist x y < (1 + 3) / 2 := by
    have h01 : IsZeroOneNegOneMatrix conferenceTwo :=
      ((isConferenceMatrix_fin_succ _).mp hC).zeroOneNegOne
    have hd : hammingDist x y = 1 := by
      rw [hammingDist_toFin3_comp (h01.row 0) (h01.neg.row 0)]
      have heq_neg : (-conferenceTwo) 0 = -(conferenceTwo 0) := rfl
      rw [heq_neg, hammingDist_self_neg (h01.row 0)]
      exact ((isConferenceMatrix_fin_succ _).mp hC).row_hammingNorm_eq 0
    omega
  have hA3_le : TauCeti.maxHammingConstWeightCodeCard 3 2 2 1 ≤ 2 := by
    have hden : (0 : ℤ) < 3 * (1 : ℤ) ^ 2 - 4 * 2 * 1 + 2 * 2 * 2 := by norm_num
    have hmul := restricted_johnson_bound_ternary_mul (n := 2) (d := 2) (w := 1) hden
    push_cast at hmul
    omega
  have hA3_ge : 2 ≤ TauCeti.maxHammingConstWeightCodeCard 3 2 2 1 := by
    have hcard : (matrixRowCode conferenceTwo).card = 2 := by
      classical
      have hinj : Function.Injective (fun i : Fin 2 ↦ toFin3 ∘ conferenceTwo i) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> try rfl
        · have h0 := congrFun hij 0; simp [toFin3_one, toFin3_zero] at h0
        · have h0 := congrFun hij 0; simp [toFin3_one, toFin3_zero] at h0
      rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin]
    calc 2 = (matrixRowCode conferenceTwo).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 2 2 1 := by
        refine TauCeti.card_le_maxHammingConstWeightCodeCard
          (fun c hc ↦ ?_) (fun u hu v hv huv ↦ ?_) (Fintype.card_fin 2) (Fintype.card_fin 3)
        · rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
          have h01 := (isConferenceMatrix_fin_succ _).mp hC
          rw [hammingNorm_toFin3_comp (h01.zeroOneNegOne.row i)]
          exact h01.row_hammingNorm_eq i
        · rcases mem_matrixRowCode_iff.mp hu with ⟨i, rfl⟩
          rcases mem_matrixRowCode_iff.mp hv with ⟨j, rfl⟩
          fin_cases i <;> fin_cases j
          · exact absurd rfl huv
          · rw [hammingDist, Finset.card_filter, Fin.sum_univ_two]; simp
          · rw [hammingDist, Finset.card_filter, Fin.sum_univ_two]; simp
          · exact absurd rfl huv
  have hA3_eq : TauCeti.maxHammingConstWeightCodeCard 3 (1 + 1) ((1 + 3) / 2) 1 = 2 := by
    change TauCeti.maxHammingConstWeightCodeCard 3 2 2 1 = 2
    omega
  exact ⟨hC, ⟨x, hx, y, hy, hne, hdist⟩, hA3_eq, by omega⟩

/-- For any conference matrix `C` of order `n + 1` with `2 ≤ n`, the `2 * (n + 1)` rows of `C`
and `-C` form a ternary code of length `n + 1`, constant weight `n`, and pairwise Hamming
distance at least `(n + 3) / 2`. -/
theorem conference_double_code {n : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C) :
    let code := matrixRowCode C ∪ matrixRowCode (-C)
    code.card = 2 * (n + 1) ∧
    (∀ c ∈ code, hammingNorm c = n) ∧
    (∀ x ∈ code, ∀ y ∈ code, x ≠ y → (n + 3) / 2 ≤ hammingDist x y) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hodd : Odd n := hC.odd_sub_one hn1
  have hn3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hCn : IsWeighingMatrix C n := (isConferenceMatrix_fin_succ C).mp hC
  have hcomm : ∀ {i j : Fin (n + 1)}, i ≠ j → commonSupport (C i) (C j) = n - 1 := by
    intro i j hij
    have hno_both : ∀ k : Fin (n + 1), C i k ≠ 0 ∨ C j k ≠ 0 := by
      intro k
      by_contra hboth
      push Not at hboth
      let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ C r k = 0
      have hcol : hammingNorm (fun r : Fin (n + 1) ↦ C r k) = n := hCn.col_hammingNorm_eq k
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (fun r ↦ C r k = 0)
      have hnz : (Finset.univ.filter fun r : Fin (n + 1) ↦ ¬ C r k = 0).card = n := hcol
      rw [hnz, Finset.card_univ, Fintype.card_fin] at hpart
      have hZ : Z.card = 1 := by change Z.card + n = n + 1 at hpart; omega
      have hlt1 : 1 < Z.card := Finset.one_lt_card.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩, hij⟩
      omega
    let S₁ : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ C i k ≠ 0
    let S₂ : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ C j k ≠ 0
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hno_both k
    have hinter : S₁ ∩ S₂ = Finset.univ.filter fun k ↦ C i k ≠ 0 ∧ C j k ≠ 0 := by
      ext k; simp [S₁, S₂]
    have hcard_ui := Finset.card_union_add_card_inter S₁ S₂
    rw [hunion, Finset.card_univ, Fintype.card_fin, hinter] at hcard_ui
    have hS₁ : S₁.card = n := hCn.row_hammingNorm_eq i
    have hS₂ : S₂.card = n := hCn.row_hammingNorm_eq j
    rw [commonSupport_def]
    change (Finset.univ.filter fun k ↦ C i k ≠ 0 ∧ C j k ≠ 0).card = n - 1
    omega
  have hdist_same : ∀ {i j : Fin (n + 1)}, i ≠ j →
      hammingDist (C i) (C j) = (n + 3) / 2 := by
    intro i j hij
    have hid := two_mul_hammingDist_of_dotProduct_zero (hCn.zeroOneNegOne.row i)
      (hCn.zeroOneNegOne.row j) (hCn.row_dotProduct_ne hij)
    rw [hCn.row_hammingNorm_eq i, hCn.row_hammingNorm_eq j, hcomm hij] at hid
    omega
  have hdist_neg : ∀ {i j : Fin (n + 1)}, (n + 3) / 2 ≤ hammingDist (C i) ((-C) j) := by
    intro i j
    change (n + 3) / 2 ≤ hammingDist (C i) (-(C j))
    rcases eq_or_ne i j with rfl | hij
    · rw [hammingDist_self_neg (hCn.zeroOneNegOne.row i), hCn.row_hammingNorm_eq i]
      omega
    · rw [hammingDist_neg_right_of_dotProduct_zero (hCn.zeroOneNegOne.row i)
        (hCn.zeroOneNegOne.row j) (hCn.row_dotProduct_ne hij), hdist_same hij]
  have hinj_pos : Function.Injective (fun i : Fin (n + 1) ↦ toFin3 ∘ C i) := by
    intro i j hij
    by_contra hne
    have h0 : hammingDist (toFin3 ∘ C i) (toFin3 ∘ C j) = 0 := by
      rw [show toFin3 ∘ C i = toFin3 ∘ C j from hij, hammingDist_self]
    rw [hammingDist_toFin3_comp (hCn.zeroOneNegOne.row i) (hCn.zeroOneNegOne.row j),
      hdist_same hne] at h0
    omega
  have hinj_neg : Function.Injective (fun i : Fin (n + 1) ↦ toFin3 ∘ (-C) i) := by
    intro i j hij
    by_contra hne
    have h0 : hammingDist (toFin3 ∘ (-C) i) (toFin3 ∘ (-C) j) = 0 := by
      rw [show toFin3 ∘ (-C) i = toFin3 ∘ (-C) j from hij, hammingDist_self]
    rw [hammingDist_toFin3_comp (hCn.neg.zeroOneNegOne.row i) (hCn.neg.zeroOneNegOne.row j)] at h0
    have hneg_dist : hammingDist ((-C) i) ((-C) j) = hammingDist (C i) (C j) :=
      hammingDist_comp (fun _ (z : ℤ) ↦ -z) (fun _ ↦ neg_injective)
    rw [hneg_dist, hdist_same hne] at h0
    omega
  have hdisj : Disjoint (matrixRowCode C) (matrixRowCode (-C)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_matrixRowCode_iff.mp hx1 with ⟨i, rfl⟩
    rcases mem_matrixRowCode_iff.mp hx2 with ⟨j, hj⟩
    have h0 : hammingDist (toFin3 ∘ C i) (toFin3 ∘ (-C) j) = 0 := by rw [hj, hammingDist_self]
    rw [hammingDist_toFin3_comp (hCn.zeroOneNegOne.row i) (hCn.neg.zeroOneNegOne.row j)] at h0
    have hge := hdist_neg (i := i) (j := j)
    omega
  intro code
  have hcard1 : (matrixRowCode C).card = n + 1 := by
    rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj_pos, Finset.card_univ,
      Fintype.card_fin]
  have hcard2 : (matrixRowCode (-C)).card = n + 1 := by
    rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj_neg, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨by rw [show code = matrixRowCode C ∪ matrixRowCode (-C) from rfl,
      Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; ring, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
      rw [hammingNorm_toFin3_comp (hCn.zeroOneNegOne.row i)]
      exact hCn.row_hammingNorm_eq i
    · rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
      rw [hammingNorm_toFin3_comp (hCn.neg.zeroOneNegOne.row i)]
      exact hCn.neg.row_hammingNorm_eq i
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      have hij : i ≠ j := fun h ↦ hxy (by rw [h])
      rw [hammingDist_toFin3_comp (hCn.zeroOneNegOne.row i) (hCn.zeroOneNegOne.row j),
        hdist_same hij]
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      rw [hammingDist_toFin3_comp (hCn.zeroOneNegOne.row i) (hCn.neg.zeroOneNegOne.row j)]
      exact hdist_neg
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      rw [hammingDist_comm,
        hammingDist_toFin3_comp (hCn.zeroOneNegOne.row j) (hCn.neg.zeroOneNegOne.row i)]
      exact hdist_neg
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      have hij : i ≠ j := fun h ↦ hxy (by rw [h])
      rw [hammingDist_toFin3_comp (hCn.neg.zeroOneNegOne.row i) (hCn.neg.zeroOneNegOne.row j)]
      have hneg_dist : hammingDist ((-C) i) ((-C) j) = hammingDist (C i) (C j) :=
        hammingDist_comp (fun _ (z : ℤ) ↦ -z) (fun _ ↦ neg_injective)
      rw [hneg_dist, hdist_same hij]

/-- For any `2 ≤ n` admitting a conference matrix of order `n + 1`,
`A_3(n + 1, (n + 3) / 2, n) = 2 * (n + 1)`. -/
theorem conference_double_optimal {n : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C) :
    TauCeti.maxHammingConstWeightCodeCard 3 (n + 1) ((n + 3) / 2) n = 2 * (n + 1) := by
  obtain ⟨hcard, hwt, hdist⟩ := conference_double_code hn hC
  have hle_lower : 2 * (n + 1) ≤
      TauCeti.maxHammingConstWeightCodeCard 3 (n + 1) ((n + 3) / 2) n := by
    calc 2 * (n + 1) = (matrixRowCode C ∪ matrixRowCode (-C)).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 (n + 1) ((n + 3) / 2) n :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt hdist
          (Fintype.card_fin (n + 1)) (Fintype.card_fin 3)
  have hsub := maxHammingConstWeightCodeCard_conference_derived (by omega : 1 ≤ n) hC
  have hmul := second_johnson_bound_ternary_mul (n := n + 1) (d := (n + 3) / 2) (w := n)
    (by omega)
  rw [Nat.add_sub_cancel, hsub] at hmul
  have hmul' : n * TauCeti.maxHammingConstWeightCodeCard 3 (n + 1) ((n + 3) / 2) n ≤
      n * (2 * (n + 1)) := by nlinarith
  have hle_upper : TauCeti.maxHammingConstWeightCodeCard 3 (n + 1) ((n + 3) / 2) n ≤
      2 * (n + 1) :=
    Nat.le_of_mul_le_mul_left hmul' (by omega)
  exact le_antisymm hle_upper hle_lower

/-- For every odd prime power `p` and `m ≥ 1`,
`A_3(p ^ m + 1, (p ^ m + 3) / 2, p ^ m) = 2 * (p ^ m + 1)`. -/
theorem maxHammingConstWeightCodeCard_odd_prime_pow_succ {p m : ℕ}
    (hp : IsPrimePow p) (hodd : Odd p) (hm : 1 ≤ m) :
    TauCeti.maxHammingConstWeightCodeCard 3 (p ^ m + 1) ((p ^ m + 3) / 2) (p ^ m) =
      2 * (p ^ m + 1) := by
  have hp_pow : IsPrimePow (p ^ m) := hp.pow (by omega)
  have hodd_pow : Odd (p ^ m) := hodd.pow
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpm2 : 2 ≤ p ^ m := by
    have := Nat.pow_le_pow_left hp3 m
    have := Nat.pow_le_pow_right (by omega : 0 < 3) hm
    omega
  obtain ⟨C, hC⟩ := exists_conference_of_odd_primePow hp_pow hodd_pow
  exact conference_double_optimal hpm2 hC

end ConferenceCodes

section SkewConferenceSixteen

/-- Skew-conference doubling: sends a `n × n` matrix `S` to `[[S, I + S], [-I + S, -S]]` of
order `2 * n`. -/
def skewConferenceDouble {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks S (1 + S) (-1 + S) (-S))

/-- Every integer skew-conference matrix on a nonempty finite index type is a conference matrix. -/
theorem isConferenceMatrix_of_isSkewConferenceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) {S : Matrix n n ℤ} (hS : Matrix.IsSkewConferenceMatrix S) :
    IsConferenceMatrix S := by
  rw [Matrix.isSkewConferenceMatrix_iff] at hS
  rcases hS with ⟨_, hdiag, hoff, hmul⟩
  rw [isConferenceMatrix_def, isWeighingMatrix_iff, isZeroOneNegOneMatrix_iff]
  refine ⟨hn, fun i j ↦ ?_, hmul⟩
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inl (hdiag i)
  · exact Or.inr (hoff i j hij)

/-- Doubling an integer skew-conference matrix of order `n ≥ 1` yields a skew-conference matrix
of order `n + n`. -/
theorem isSkewConferenceMatrix_skewConferenceDouble {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℤ} (hS : Matrix.IsSkewConferenceMatrix S) :
    Matrix.IsSkewConferenceMatrix (skewConferenceDouble S) := by
  rw [Matrix.isSkewConferenceMatrix_iff] at hS ⊢
  rcases hS with ⟨hskew, hdiag, hoff, hmul⟩
  have hSS : S * S = -((n - 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    calc S * S = -(S * (-S)) := by simp
      _ = -(S * Sᵀ) := by rw [hskew]
      _ = -((n - 1 : ℤ) • 1) := by
        rw [hmul, Fintype.card_fin, Int.ofNat_sub hn, Int.ofNat_one]
  let B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
    Matrix.fromBlocks S (1 + S) (-1 + S) (-S)
  have hBskew : Bᵀ = -B := by
    rw [Matrix.fromBlocks_transpose, hskew]
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_neg, hskew]
    ext i j; cases i <;> cases j <;> simp [B, add_comm]
  have hBdiag : ∀ a : Fin n ⊕ Fin n, B a a = 0 := fun a ↦ by
    cases a with
    | inl i => simp [B, hdiag i]
    | inr i => simp [B, hdiag i]
  have hBoff : ∀ a b : Fin n ⊕ Fin n, a ≠ b → B a b = 1 ∨ B a b = -1 := by
    intro a b hab
    cases a with
    | inl i => cases b with
      | inl j => exact hoff i j (fun h ↦ hab (by rw [h]))
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp [B, hdiag i]
        · simpa [B, hij] using hoff i j hij
    | inr i => cases b with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simp [B, hdiag i]
        · simpa [B, hij] using hoff i j hij
      | inr j =>
        rcases hoff i j (fun h ↦ hab (by rw [h])) with h | h <;> simp [B, h]
  have hBmul : B * Bᵀ = ((n + n - 1 : ℕ) : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) := by
    rw [hBskew, Matrix.mul_neg]
    have h11 : S * S + (1 + S) * (-1 + S) = -1 + (2 : ℤ) • (S * S) := by noncomm_ring
    have h22 : (-1 + S) * (1 + S) + (-S) * (-S) = -1 + (2 : ℤ) • (S * S) := by noncomm_ring
    have h12 : S * (1 + S) + (1 + S) * (-S) = 0 := by noncomm_ring
    have h21 : (-1 + S) * S + (-S) * (-1 + S) = 0 := by noncomm_ring
    have hdiag_scalar : -1 + (2 : ℤ) • -((n - 1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
        -(((n + n - 1 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      have hm1 : (-1 : Matrix (Fin n) (Fin n) ℤ) = (-1 : ℤ) • 1 := by simp
      rw [smul_neg, smul_smul, ← neg_smul, ← neg_smul, hm1, ← add_smul]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n + n), Nat.cast_add]
      ring
    have hbb : B * B = -(((n + n - 1 : ℕ) : ℤ) • 1) := by
      rw [show B = Matrix.fromBlocks S (1 + S) (-1 + S) (-S) from rfl,
        Matrix.fromBlocks_multiply, h11, h12, h21, h22, hSS, hdiag_scalar]
      ext a b
      cases a with
      | inl i => cases b with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.one_apply, Sum.inl.injEq, smul_eq_mul]
        | inr j =>
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.neg_apply,
            Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero,
            neg_zero]
      | inr i => cases b with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.neg_apply,
            Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero,
            neg_zero]
        | inr j =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.one_apply, Sum.inr.injEq, smul_eq_mul]
    rw [hbb, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [skewConferenceDouble, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    have h := congrFun (congrFun hBskew (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact h
  · intro i
    simp only [skewConferenceDouble, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hBdiag _
  · intro i j hij
    simp only [skewConferenceDouble, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hBoff _ _ (finSumFinEquiv.symm.injective.ne hij)
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
    simp only [skewConferenceDouble, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [Equiv.sum_comp finSumFinEquiv.symm
      (fun k ↦ B (finSumFinEquiv.symm i) k * B (finSumFinEquiv.symm j) k)]
    have h := congrFun (congrFun hBmul (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simpa [Matrix.transpose_apply, finSumFinEquiv.symm.apply_eq_iff_eq] using h

private def conferenceTwoSkew : Matrix (Fin 2) (Fin 2) ℤ :=
  skewConferenceDouble (0 : Matrix (Fin 1) (Fin 1) ℤ)

private def conferenceFourSkew : Matrix (Fin 4) (Fin 4) ℤ :=
  skewConferenceDouble conferenceTwoSkew

private def conferenceEightSkew : Matrix (Fin 8) (Fin 8) ℤ :=
  skewConferenceDouble conferenceFourSkew

/-- Explicit `16 × 16` conference matrix `W(16, 15)` (`15` is not a prime power). -/
def conferenceSixteen : Matrix (Fin 16) (Fin 16) ℤ :=
  skewConferenceDouble conferenceEightSkew

/-- `conferenceSixteen` is a conference matrix `W(16, 15)`. -/
theorem isConferenceMatrix_conferenceSixteen : IsConferenceMatrix conferenceSixteen := by
  have h1 : Matrix.IsSkewConferenceMatrix (0 : Matrix (Fin 1) (Fin 1) ℤ) := by
    rw [Matrix.isSkewConferenceMatrix_iff]
    refine ⟨by simp, fun _ ↦ rfl, fun i j hij ↦ by
      fin_cases i; fin_cases j; exact absurd rfl hij, by simp⟩
  have h2 := isSkewConferenceMatrix_skewConferenceDouble (by decide : 1 ≤ 1) h1
  have h4 := isSkewConferenceMatrix_skewConferenceDouble (by decide : 1 ≤ 2) h2
  have h8 := isSkewConferenceMatrix_skewConferenceDouble (by decide : 1 ≤ 4) h4
  have h16 := isSkewConferenceMatrix_skewConferenceDouble (by decide : 1 ≤ 8) h8
  exact isConferenceMatrix_of_isSkewConferenceMatrix (by decide) h16

/-- From `W(16, 15)` (`conferenceSixteen`), `A_3(16, 9, 15) = 32`. -/
theorem maxHammingConstWeightCodeCard_sixteen :
    TauCeti.maxHammingConstWeightCodeCard 3 16 9 15 = 32 := by
  simpa using conference_double_optimal (n := 15) (by decide) isConferenceMatrix_conferenceSixteen

end SkewConferenceSixteen

end Papers.arxiv_2109_14995
