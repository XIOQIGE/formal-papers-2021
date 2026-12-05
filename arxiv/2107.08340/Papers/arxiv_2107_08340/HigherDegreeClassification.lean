module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2107_08340.HigherDegreeInvolutive

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Higher-Degree Involutive Classification (`v₀ > 1`)

Following Section 5 (`arXiv:2107.08340v1`, lines 2076–2140) of Guccione, Guccione, and Valqui,
this module establishes the recursive characterization and full classification of higher-degree
involutive cycle-coalgebra structures (`v₀ > 1`) under standard Lean axioms, covering both:

1. **Finite-`n` results on `TruncPolyDual K n`**:
   - Recursive formulas for `i - 1 + v₀ < n` (`structCoeff_rec_v0_of_add_lt`) and for
     output degree `k > 1` (`structCoeff_succ_rec_v0`).
   - Sharp finite-`C_N`-extension classification (`N ≥ n + v₀ - 1`):
     `eq_sccCoalgHom_of_extends_finite` and `exists_scc_equiv_of_extends_finite`.
2. **Untruncated classification (`IsUntruncatedCycleStruct`)**:
   - Full Theorem 5.6 (`untrunc_rec_v0`, `untrunc_succ_rec`, `untrunc_eq_sccCoeff`),
   - Corollary 5.7 (`untrunc_scale_eq_sccCoeff_of_root`, `untrunc_scale_eq_sccCoeff`),
   - Finite-`n` extension corollaries (`eq_sccCoalgHom_of_extends_untruncated`,
     `exists_scc_equiv_of_extends_untruncated`).

## Main declarations

* `Papers.arxiv_2107_08340.structCoeff_rec_v0_of_add_lt`,
  `Papers.arxiv_2107_08340.structCoeff_succ_rec_v0`: finite-`n` recursive formulas on
  `TruncPolyDual K n`.
* `Papers.arxiv_2107_08340.eq_sccCoalgHom_of_extends_finite`,
  `Papers.arxiv_2107_08340.exists_scc_equiv_of_extends_finite`: sharp finite `C_N`-extension
  classification (`N ≥ n + v₀ - 1`).
* `Papers.arxiv_2107_08340.untrunc_rec_v0`,
  `Papers.arxiv_2107_08340.untrunc_succ_rec`,
  `Papers.arxiv_2107_08340.untrunc_eq_sccCoeff`: untruncated Theorem 5.6.
* `Papers.arxiv_2107_08340.untrunc_scale_eq_sccCoeff_of_root`,
  `Papers.arxiv_2107_08340.untrunc_scale_eq_sccCoeff`: untruncated Corollary 5.7.
* `Papers.arxiv_2107_08340.eq_sccCoalgHom_of_extends_untruncated`,
  `Papers.arxiv_2107_08340.exists_scc_equiv_of_extends_untruncated`: finite-`n` extension
  corollaries from untruncated cycle structures.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 5, lines 2076–2140):
  * `` (Theorem 5.6):
    `structCoeff_rec_v0_of_add_lt`, `structCoeff_succ_rec_v0`,
    `untrunc_rec_v0`, `untrunc_succ_rec`, `untrunc_eq_sccCoeff`.
  * `` (Corollary 5.7):
    `untrunc_scale_eq_sccCoeff_of_root`, `untrunc_scale_eq_sccCoeff`,
    `eq_sccCoalgHom_of_extends_finite`, `exists_scc_equiv_of_extends_finite`,
    `eq_sccCoalgHom_of_extends_untruncated`, `exists_scc_equiv_of_extends_untruncated`.

## Formalization notes

See `Papers/arxiv_2107_08340/README.md#formalization-notes` for the finite-`n` counterexamples to
literal Theorem 5.6 and Corollary 5.7 and the root-of-unity non-uniqueness in Corollary 5.7.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Bounded Classification Engine -/

section ClassificationEngine

variable {K : Type*} [Field K]

private lemma sum_range_single' {α : Type*} [AddCommMonoid α] {n a : ℕ} (ha : a < n)
    (f : ℕ → α) (hf : ∀ x < n, x ≠ a → f x = 0) : ∑ x ∈ Finset.range n, f x = f a :=
  Finset.sum_eq_single a (fun x hx hxa ↦ hf x (Finset.mem_range.mp hx) hxa)
    (fun hm ↦ absurd (Finset.mem_range.mpr ha) hm)

private lemma sum_antidiag_single' {α : Type*} [AddCommMonoid α] {n a : ℕ} (ha : a ≤ n)
    (f : ℕ × ℕ → α) (hf : ∀ p ∈ Finset.antidiagonal n, p.1 ≠ a → f p = 0) :
    ∑ p ∈ Finset.antidiagonal n, f p = f (a, n - a) :=
  Finset.sum_eq_single (a, n - a)
    (fun p hp hne ↦ hf p hp fun h1 ↦ hne (Prod.ext h1 (by
      have := Finset.mem_antidiagonal.mp hp; omega)))
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)

private lemma sum_antidiag_add' {α : Type*} [AddCommMonoid α] {n a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n) (hb : b ≤ n) (f : ℕ × ℕ → α)
    (hf : ∀ p ∈ Finset.antidiagonal n, p.1 ≠ a → p.1 ≠ b → f p = 0) :
    ∑ p ∈ Finset.antidiagonal n, f p = f (a, n - a) + f (b, n - b) :=
  Finset.sum_eq_add (a, n - a) (b, n - b) (fun h ↦ hab (congrArg Prod.fst h))
    (fun p hp hne ↦ hf p hp
      (fun h1 ↦ hne.1 (Prod.ext h1 (by have := Finset.mem_antidiagonal.mp hp; omega)))
      (fun h2 ↦ hne.2 (Prod.ext h2 (by have := Finset.mem_antidiagonal.mp hp; omega))))
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hm)

private lemma CycleStructUpTo.rec_v0 [CharZero K] {N M v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) (hMN : M ≤ N) (hv₀ : 1 < v₀) (hv₀M : v₀ < M)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv01 : c 1 v₀ 1 = 1)
    {i j : ℕ} (hvan : ∀ h, 1 ≤ h → h ≤ i → ∀ l, 0 < l → l < v₀ → c h l 1 = 0)
    (hi1 : 1 < i) (hiM : i < M) (hjv : v₀ < j) (hjM : j < M) :
    ((i + j - 1 : ℕ) : K) * c i j 1 =
      (∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
        if h = 1 ∧ ab.1 = j then 0 else c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1) -
      (∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
        if h = i ∧ l = j then 0 else c i cd.1 h * c j cd.2 l * c h l 1) := by
  have hbr := hc.braid i (by omega) j (by omega) v₀ (by omega)
  have hrange_Icc : ∀ (m : ℕ) (F : ℕ → K), F 0 = 0 →
      ∑ x ∈ Finset.range (m + 1), F x = ∑ x ∈ Finset.Icc 1 m, F x := by
    intro m F hF0
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hF0, zero_add]
  have hlhs : braidSumR c i j v₀ =
      c i j 1 + ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
        if h = 1 ∧ ab.1 = j then 0 else c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1 := by
    rw [braidSumR_def]
    have hsimp : ∀ ab ∈ Finset.antidiagonal j,
        ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (v₀ + 1),
          c i ab.1 h * c v₀ ab.2 l * c h l 1 =
        ∑ h ∈ Finset.Icc 1 i, c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1 := by
      intro ab hab
      have hab' := Finset.mem_antidiagonal.mp hab
      rw [hrange_Icc i _ (Finset.sum_eq_zero fun l _ ↦ by rw [hc.zero_left, mul_zero])]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh' := Finset.mem_Icc.mp hh
      rw [sum_range_single' (a := v₀) (by omega)]
      intro l hl hlv
      by_cases hl0 : l = 0
      · rw [hl0, hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul]
      · rw [hvan h hh'.1 hh'.2 l (by omega) (by omega), mul_zero]
    rw [Finset.sum_congr rfl hsimp]
    have hsplit : ∀ ab ∈ Finset.antidiagonal j,
        ∑ h ∈ Finset.Icc 1 i, c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1 =
        (∑ h ∈ Finset.Icc 1 i, if h = 1 ∧ ab.1 = j then c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1
          else 0) +
        (∑ h ∈ Finset.Icc 1 i, if h = 1 ∧ ab.1 = j then 0
          else c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1) := by
      intro ab _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [sum_antidiag_single' (a := j) le_rfl]
    · simp only [Nat.sub_self]
      rw [Finset.sum_eq_single 1]
      · simp [hc.diag_zero h10 (k := v₀) (by omega), hv01]
      · intro h _ hh1; simp [hh1]
      · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hm
    · intro ab _ habj
      exact Finset.sum_eq_zero fun h _ ↦ by simp [habj]
  have hrhs : braidSumR c i v₀ j =
      ((i + j : ℕ) : K) * c i j 1 +
      ∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
        if h = i ∧ l = j then 0 else c i cd.1 h * c j cd.2 l * c h l 1 := by
    rw [braidSumR_def]
    have hsimp : ∀ cd ∈ Finset.antidiagonal v₀,
        ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          c i cd.1 h * c j cd.2 l * c h l 1 =
        ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j, c i cd.1 h * c j cd.2 l * c h l 1 := by
      intro cd hcd
      have hcd' := Finset.mem_antidiagonal.mp hcd
      rw [hrange_Icc i _ (Finset.sum_eq_zero fun l _ ↦ by rw [hc.zero_left, mul_zero])]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      exact hrange_Icc j _ (by
        rw [hc.zero_right_eq_zero (by omega) (by omega) (by omega), mul_zero, zero_mul])
    rw [Finset.sum_congr rfl hsimp]
    have hsplit : ∀ cd ∈ Finset.antidiagonal v₀,
        ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j, c i cd.1 h * c j cd.2 l * c h l 1 =
        (∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
          if h = i ∧ l = j then c i cd.1 h * c j cd.2 l * c h l 1 else 0) +
        (∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
          if h = i ∧ l = j then 0 else c i cd.1 h * c j cd.2 l * c h l 1) := by
      intro cd _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    have hdiag : ∀ cd ∈ Finset.antidiagonal v₀,
        ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
          (if h = i ∧ l = j then c i cd.1 h * c j cd.2 l * c h l 1 else 0) =
        c i cd.1 i * c j cd.2 j * c i j 1 := by
      intro cd _
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hm
      · intro h _ hhi; exact Finset.sum_eq_zero fun l _ ↦ by simp [hhi]
      · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hm
    rw [Finset.sum_congr rfl hdiag,
      sum_antidiag_add' (a := v₀) (b := 0) (by omega) le_rfl (by omega)]
    · simp only [Nat.sub_self, Nat.sub_zero]
      rw [hc.diag_v0 (by omega) (by omega) h10 hgap (k := i) (by omega),
        hc.diag_zero h10 (k := j) (by omega),
        hc.diag_zero h10 (k := i) (by omega),
        hc.diag_v0 (by omega) (by omega) h10 hgap (k := j) (by omega), hv01]
      push_cast; ring
    · intro cd hcd hcv hc0
      have hcd' := Finset.mem_antidiagonal.mp hcd
      rw [hc.diag_eq_zero_of_lt_v0 h10 hgap (by omega) (by omega) (by omega) (by omega),
        zero_mul, zero_mul]
  rw [hlhs, hrhs] at hbr
  have hcast : ((i + j - 1 : ℕ) : K) + 1 = ((i + j : ℕ) : K) := by
    exact_mod_cast (show i + j - 1 + 1 = i + j by omega)
  linear_combination -hbr + hcast * c i j 1

private lemma CycleStructUpTo.succ_rec {N : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : CycleStructUpTo N c) {i j k : ℕ} (hi : i < N) (hj : j < N) (hk1 : 1 < k) (hkN : k < N) :
    c i j k =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        if 1 ≤ ab.1 + cd.1 ∧ k - 1 ≤ ab.2 + cd.2
        then c ab.1 cd.1 1 * c ab.2 cd.2 (k - 1) else 0 := by
  have hadd := hc.add_right i hi j hj 1 (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun cd _ ↦ ?_
  split_ifs with h
  · rfl
  · by_cases h1 : ab.1 = 0
    · rw [h1, hc.zero_left, zero_mul]
    · have h2 : ab.2 < k - 1 := by omega
      rw [hc.lt_zero ab.2 cd.2 (k - 1) h2, mul_zero]

private lemma CycleStructUpTo.eq_sccCoeff_of_le [CharZero K] {N n v₀ : ℕ}
    {c : ℕ → ℕ → ℕ → K} (hc : CycleStructUpTo N c) (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n)
    (hN : n + v₀ - 1 ≤ N) (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    (hv01 : c 1 v₀ 1 = 1) {f : PowerSeries K} (hf : IsStandardParamSeries f v₀)
    (hfc : ∀ j < N, coeff j f = c 1 j 1) :
    ∀ i < n, ∀ j < n, ∀ k < n, c i j k = sccCoeff f v₀ i j k := by
  have hv0ne : c 1 v₀ 1 ≠ 0 := hv01 ▸ one_ne_zero
  set c' := sccCoeff f v₀
  have hc' : CycleStructUpTo N c' := cycleStructUpTo_sccCoeff hf N
  have h10' : c' 1 0 1 = 1 := sccCoeff_one_zero_one f v₀
  have hgap' : ∀ i, 0 < i → i < v₀ → c' 1 i 1 = 0 := fun i hi0 hiv ↦ by
    dsimp only [c']; rw [hf.sccCoeff_one_one i, hf.coeff_eq_zero_of_lt hi0 hiv]
  have hv01' : c' 1 v₀ 1 = 1 := by
    dsimp only [c']; rw [hf.sccCoeff_one_one v₀, hf.coeff_self]
  have hzero := hc.zero_eq_delta hv₀ (by omega) h10 hgap hv0ne
  have hzero' := hc'.zero_eq_delta hv₀ (by omega) h10' hgap' (hv01' ▸ one_ne_zero)
  have hvan : ∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, c i j k = 0 := by
    intro i hi j hj0 hjv k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hc.zero_right_eq_zero (by omega) (by omega) (by omega)
    · exact hc.eq_zero_of_lt_v0_of_add_lt hv₀ (by omega) h10 hgap hv0ne i (by omega) j hj0 hjv
        k (by omega) (by omega)
  have hvan' : ∀ i < n, ∀ j, 0 < j → j < v₀ → ∀ k < n, c' i j k = 0 := by
    intro i hi j hj0 hjv k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hc'.zero_right_eq_zero (by omega) (by omega) (by omega)
    · exact hc'.eq_zero_of_lt_v0_of_add_lt hv₀ (by omega) h10' hgap' (hv01' ▸ one_ne_zero)
        i (by omega) j hj0 hjv k (by omega) (by omega)
  let g : PowerSeries K := PowerSeries.mk fun i ↦ if 1 ≤ i ∧ i < N then c i v₀ 1 else 0
  have hg_eq : ∀ i < n, c i v₀ 1 = c' i v₀ 1 := by
    have hcoeff_g : ∀ i < n, coeff i g = coeff i (sccSmallG f v₀) := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ihi =>
        intro hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp [g]
        have hg0 : coeff 0 g = 0 := by simp [g]
        have hg_coeff : ∀ r, 1 ≤ r → r < N → coeff r g = c r v₀ 1 := fun r hr1 hrN ↦ by
          rw [coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hr1, hrN⟩ h)]
        have hrel := hc.coeff_g_mul_deriv_f_eq hv₀ (by omega) h10 hgap hv01 (g := g) hfc
          hg0 hg_coeff (i + v₀ - 1) (by omega)
        rw [← hf.sccSmallG_mul_derivative, coeff_mul, coeff_mul] at hrel
        have hdiff : ∑ ab ∈ Finset.antidiagonal (i + v₀ - 1),
            (coeff ab.1 g - coeff ab.1 (sccSmallG f v₀)) * coeff ab.2 (derivative f) = 0 := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact hrel
        rw [sum_antidiag_single' (a := i) (by omega)] at hdiff
        · dsimp only at hdiff
          rw [show i + v₀ - 1 - i = v₀ - 1 by omega, coeff_derivative,
            show v₀ - 1 + 1 = v₀ by omega, hf.coeff_self, one_mul,
            show ((v₀ - 1 : ℕ) : K) + 1 = (v₀ : K) by
              exact_mod_cast (show v₀ - 1 + 1 = v₀ by omega)] at hdiff
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
            (Nat.cast_ne_zero.mpr (by omega)))
        · intro ab hab hai
          have hab' := Finset.mem_antidiagonal.mp hab
          by_cases hlt : ab.1 < i
          · rw [ihi ab.1 hlt (by omega), sub_self, zero_mul]
          · rw [coeff_derivative, hf.coeff_eq_zero_of_lt (by omega) (by omega), zero_mul, mul_zero]
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hc.zero_left, hc'.zero_left]
    · have h1 := hcoeff_g i hi
      rw [coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)] at h1
      have h2 : c' i v₀ 1 = coeff i (sccSmallG f v₀) := by
        dsimp only [c']; rw [sccCoeff_one, bivarCoeff_sccBigG, hf.sccGSeq_self]
      rw [h1, h2]
  have hv0_eq : ∀ i < n, ∀ k < n, c i v₀ k = c' i v₀ k := by
    intro i hi k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hc.zero_right_eq_zero (by omega) (by omega) (by omega),
        hc'.zero_right_eq_zero (by omega) (by omega) (by omega)]
    · by_cases hki : k ≤ i
      · have h1 := hc.v0_eq_mul_of_low hv₀ (by omega) h10 hgap hzero
          (d := i - k) (fun d' hd' j hj0 hjv ↦ hvan (1 + d') (by omega) j hj0 hjv 1 (by omega))
          k (by omega)
        have h2 := hc'.v0_eq_mul_of_low hv₀ (by omega) h10' hgap' hzero'
          (d := i - k) (fun d' hd' j hj0 hjv ↦ hvan' (1 + d') (by omega) j hj0 hjv 1 (by omega))
          k (by omega)
        rw [show k + (i - k) = i by omega] at h1 h2
        rw [h1, h2, hg_eq (1 + (i - k)) (by omega)]
      · rw [hc.lt_zero i v₀ k (by omega), hc'.lt_zero i v₀ k (by omega)]
  have h1_eq : ∀ s, ∀ i < n, ∀ j < n, i + j = s → c i j 1 = c' i j 1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ihs =>
      have hk_eq : ∀ k, ∀ a < n, ∀ b < n,
          (k = 1 ∧ a + b < s) ∨ (2 ≤ k ∧ a + b ≤ s) → c a b k = c' a b k := by
        intro k
        induction k with
        | zero => intro _ _ _ _ h; omega
        | succ k ihk =>
          intro a ha b hb hcond
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · rcases hcond with ⟨_, hlt⟩ | ⟨hge, _⟩
            · exact ihs (a + b) hlt a ha b hb rfl
            · omega
          · by_cases hlt : a < k + 1
            · rw [hc.lt_zero a b (k + 1) hlt, hc'.lt_zero a b (k + 1) hlt]
            have hadd1 := hc.add_right a (by omega) b (by omega) 1 k (by omega)
            have hadd2 := hc'.add_right a (by omega) b (by omega) 1 k (by omega)
            rw [add_comm 1 k] at hadd1 hadd2
            rw [hadd1, hadd2]
            refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ ?_
            have hab' := Finset.mem_antidiagonal.mp hab
            have hcd' := Finset.mem_antidiagonal.mp hcd
            by_cases ha0 : ab.1 = 0
            · rw [ha0, hc.zero_left, hc'.zero_left, zero_mul, zero_mul]
            by_cases hbk : ab.2 < k
            · rw [hc.lt_zero ab.2 cd.2 k hbk, hc'.lt_zero ab.2 cd.2 k hbk, mul_zero, mul_zero]
            have hsum_le : a + b ≤ s := by omega
            have hfac1 : c ab.1 cd.1 1 = c' ab.1 cd.1 1 :=
              ihs (ab.1 + cd.1) (by omega) ab.1 (by omega) cd.1 (by omega) rfl
            have hfac2 : c ab.2 cd.2 k = c' ab.2 cd.2 k :=
              ihk ab.2 (by omega) cd.2 (by omega) (by
                by_cases hk1 : k = 1
                · exact Or.inl ⟨hk1, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩)
            rw [hfac1, hfac2]
      intro i hi j hj hs
      by_cases hi0 : i = 0
      · rw [hi0, hc.zero_left, hc'.zero_left]
      by_cases hi1 : i = 1
      · rw [hi1, ← hfc j (by omega)]; dsimp only [c']; rw [hf.sccCoeff_one_one j]
      by_cases hj0 : j = 0
      · rw [hj0, hzero i (by omega) 1 (by omega), hzero' i (by omega) 1 (by omega)]
      by_cases hjv : j < v₀
      · rw [hvan i hi j (by omega) hjv 1 (by omega), hvan' i hi j (by omega) hjv 1 (by omega)]
      by_cases hjeqv : j = v₀
      · rw [hjeqv, hg_eq i hi]
      have hrec1 := hc.rec_v0 (M := n) (by omega) hv₀ hv₀n h10 hgap hv01
        (fun h _ _ l hl0 hlv ↦ hvan h (by omega) l hl0 hlv 1 (by omega))
        (by omega) hi (by omega) hj
      have hrec2 := hc'.rec_v0 (M := n) (by omega) hv₀ hv₀n h10' hgap' hv01'
        (fun h _ _ l hl0 hlv ↦ hvan' h (by omega) l hl0 hlv 1 (by omega))
        (by omega) hi (by omega) hj
      have hrhs_eq :
          ((∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
              if h = 1 ∧ ab.1 = j then 0 else c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1) -
            (∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
              if h = i ∧ l = j then 0 else c i cd.1 h * c j cd.2 l * c h l 1)) =
          ((∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
              if h = 1 ∧ ab.1 = j then 0 else c' i ab.1 h * c' v₀ ab.2 v₀ * c' h v₀ 1) -
            (∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
              if h = i ∧ l = j then 0 else c' i cd.1 h * c' j cd.2 l * c' h l 1)) := by
        congr 1
        · refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun h hh ↦ ?_
          have hab' := Finset.mem_antidiagonal.mp hab
          have hh' := Finset.mem_Icc.mp hh
          split_ifs with hcond
          · rfl
          · have hf1 : c i ab.1 h = c' i ab.1 h :=
              hk_eq h i hi ab.1 (by omega) (by
                by_cases hh1 : h = 1
                · exact Or.inl ⟨hh1, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩)
            have hf2 : c v₀ ab.2 v₀ = c' v₀ ab.2 v₀ := by
              rw [hc.diag_eq_pow_coeff hfc (by omega) (by omega),
                hc'.diag_eq_pow_coeff (fun r _ ↦ (hf.sccCoeff_one_one r).symm)
                  (by omega) (by omega)]
            rw [hf1, hf2, hg_eq h (by omega)]
        · refine Finset.sum_congr rfl fun cd hcd ↦ Finset.sum_congr rfl fun h hh ↦
            Finset.sum_congr rfl fun l hl ↦ ?_
          have hcd' := Finset.mem_antidiagonal.mp hcd
          have hh' := Finset.mem_Icc.mp hh
          have hl' := Finset.mem_Icc.mp hl
          split_ifs with hcond
          · rfl
          · have hfc1 : ∀ r < n, ∀ t ≤ v₀, ∀ u < n, c r t u = c' r t u := by
              intro r hr t ht u hu
              rcases Nat.eq_zero_or_pos t with rfl | ht0
              · rw [hzero r (by omega) u (by omega), hzero' r (by omega) u (by omega)]
              · by_cases htv : t = v₀
                · rw [htv, hv0_eq r hr u hu]
                · rw [hvan r hr t ht0 (by omega) u hu, hvan' r hr t ht0 (by omega) u hu]
            rw [hfc1 i hi cd.1 (by omega) h (by omega),
              hfc1 j hj cd.2 (by omega) l (by omega),
              ihs (h + l) (by omega) h (by omega) l (by omega) rfl]
      rw [hrhs_eq, ← hrec2] at hrec1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hrec1
  intro i hi j hj k hk
  induction k generalizing i j with
  | zero => rw [hc.zero_right i (by omega) j (by omega), hc'.zero_right i (by omega) j (by omega)]
  | succ k ihk =>
    have hadd1 := hc.add_right i (by omega) j (by omega) 1 k (by omega)
    have hadd2 := hc'.add_right i (by omega) j (by omega) 1 k (by omega)
    rw [add_comm 1 k] at hadd1 hadd2
    rw [hadd1, hadd2]
    refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    have hcd' := Finset.mem_antidiagonal.mp hcd
    rw [h1_eq (ab.1 + cd.1) ab.1 (by omega) cd.1 (by omega) rfl,
      ihk ab.2 (by omega) cd.2 (by omega) (by omega)]

end ClassificationEngine

/-! ### 2. Finite-`n` Recursive Formulas and Extension Classification -/

section FiniteClassification

variable {K : Type*} [Field K] [CharZero K]

/-- Sharp finite-`n` recursive formula for `p_{ij}^1` (`1 < i`, `i - 1 + v₀ < n`, `v₀ < j < n`)
on `TruncPolyDual K n`. -/
theorem structCoeff_rec_v0_of_add_lt {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hp : IsCycleCoalgebra p)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 = 1)
    {i j : ℕ} (hi1 : 1 < i) (hiv : i - 1 + v₀ < n) (hjv : v₀ < j) (hjn : j < n) :
    ((i + j - 1 : ℕ) : K) * structCoeff p.toLinearMap i j 1 =
      (∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
        if h = 1 ∧ ab.1 = j then 0
        else structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap v₀ ab.2 v₀ *
          structCoeff p.toLinearMap h v₀ 1) -
      (∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
        if h = i ∧ l = j then 0
        else structCoeff p.toLinearMap i cd.1 h * structCoeff p.toLinearMap j cd.2 l *
          structCoeff p.toLinearMap h l 1) :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).rec_v0 le_rfl hv₀ hv₀n hp10 hgap hpv0
    (fun h _ hhi l hl0 hlv ↦ structCoeff_eq_zero_of_lt_v0_of_add_lt hn hv₀ hv₀n hp hp10 hgap
      (hpv0 ▸ one_ne_zero) (by omega) hl0 hlv (by omega) (by omega))
    hi1 (by omega) hjv hjn

/-- Filtered comultiplicative recurrence for `p_{ij}^k` with `1 < k < n` on `TruncPolyDual K n`. -/
theorem structCoeff_succ_rec_v0 {n : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hp : IsCycleCoalgebra p) (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk1 : 1 < k) (hkn : k < n) :
    structCoeff p.toLinearMap i j k =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        if 1 ≤ ab.1 + cd.1 ∧ k - 1 ≤ ab.2 + cd.2
        then structCoeff p.toLinearMap ab.1 cd.1 1 * structCoeff p.toLinearMap ab.2 cd.2 (k - 1)
        else 0 :=
  (cycleStructUpTo_of_isCycleCoalgebra hn hp hp10).succ_rec hi hj hk1 hkn

/-- Sharp finite-`C_N`-extension classification (`N ≥ n + v₀ - 1`): if a normalized cycle coalgebra
`p` on `TruncPolyDual K n` extends to a cycle coalgebra `p'` on `TruncPolyDual K N` with
`N ≥ n + v₀ - 1`, then `p = sccCoalgHom n f v₀` for
`f = sccParamPoly N v₀ (fun j ↦ structCoeff p'.toLinearMap 1 j 1)`. -/
theorem eq_sccCoalgHom_of_extends_finite {n N v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    {p' : TruncPolyDual K N ⊗[K] TruncPolyDual K N →ₗc[K] TruncPolyDual K N}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hN : n + v₀ - 1 ≤ N)
    (hp' : IsCycleCoalgebra p')
    (hext : ∀ i < n, ∀ j < n, ∀ k < n,
      structCoeff p.toLinearMap i j k = structCoeff p'.toLinearMap i j k)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 = 1) :
    let f := sccParamPoly N v₀ fun j ↦ structCoeff p'.toLinearMap 1 j 1
    IsStandardParamSeries f v₀ ∧ p = sccCoalgHom n f v₀ := by
  intro f
  have hp10' : structCoeff p'.toLinearMap 1 0 1 = 1 := by
    rw [← hext 1 (by omega) 0 (by omega) 1 (by omega), hp10]
  have hgap' : ∀ i, 0 < i → i < v₀ → structCoeff p'.toLinearMap 1 i 1 = 0 := fun i hi0 hiv ↦ by
    rw [← hext 1 (by omega) i (by omega) 1 (by omega)]; exact hgap i hi0 hiv
  have hpv0' : structCoeff p'.toLinearMap 1 v₀ 1 = 1 := by
    rw [← hext 1 (by omega) v₀ hv₀n 1 (by omega), hpv0]
  have hf : IsStandardParamSeries f v₀ :=
    isStandardParamSeries_sccParamPoly (by omega) (by omega) hpv0'
  have hfc : ∀ j < N, coeff j f = structCoeff p'.toLinearMap 1 j 1 := by
    intro j hj
    rw [coeff_sccParamPoly]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [show v₀ ≠ 0 by omega] using hp10'.symm
    · by_cases hjv : j < v₀
      · simpa [show j ≠ 0 by omega, show ¬ (v₀ ≤ j ∧ j < N) by omega] using (hgap' j hj0 hjv).symm
      · simp [show j ≠ 0 by omega, show v₀ ≤ j by omega, hj]
  refine ⟨hf, coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_⟩
  rw [hext i hi j hj k hk, structCoeff_sccCoalgHom n f v₀ hi hj hk]
  exact (cycleStructUpTo_of_isCycleCoalgebra (by omega) hp' hp10').eq_sccCoeff_of_le
    hn hv₀ hv₀n hN hp10' hgap' hpv0' hf hfc i hi j hj k hk

/-- Sharp finite-`C_N`-extension classification over an algebraically closed field
(`N ≥ n + v₀ - 1`): if `p` on `TruncPolyDual K n` extends to a cycle coalgebra on
`TruncPolyDual K N` with `p_{1, v₀}^1 ≠ 0`, then there exist `u : Kˣ` with
`(u : K) ^ v₀ = p_{1, v₀}^1` and a standard parameter series `f` of degree `v₀` such that
`scaleCoalgHom u p = sccCoalgHom n f v₀`. -/
theorem exists_scc_equiv_of_extends_finite [IsAlgClosed K] {n N v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    {p' : TruncPolyDual K N ⊗[K] TruncPolyDual K N →ₗc[K] TruncPolyDual K N}
    (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n) (hN : n + v₀ - 1 ≤ N)
    (hp' : IsCycleCoalgebra p')
    (hext : ∀ i < n, ∀ j < n, ∀ k < n,
      structCoeff p.toLinearMap i j k = structCoeff p'.toLinearMap i j k)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 ≠ 0) :
    ∃ (u : Kˣ) (f : PowerSeries K),
      (u : K) ^ v₀ = structCoeff p.toLinearMap 1 v₀ 1 ∧
      IsStandardParamSeries f v₀ ∧
      scaleCoalgHom u p = sccCoalgHom n f v₀ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (structCoeff p.toLinearMap 1 v₀ 1)
    (by omega : 0 < v₀)
  have hrne : r ≠ 0 := fun h0 ↦ hpv0 (by rw [← hr, h0, zero_pow (by omega)])
  let u : Kˣ := Units.mk0 r hrne
  have hu_pow : (u : K) ^ v₀ = structCoeff p.toLinearMap 1 v₀ 1 := hr
  have hp'_scale : IsCycleCoalgebra (scaleCoalgHom u p') := (isCycleCoalgebra_scale u p').mpr hp'
  have hext_scale : ∀ i < n, ∀ j < n, ∀ k < n,
      structCoeff (scaleCoalgHom u p).toLinearMap i j k =
        structCoeff (scaleCoalgHom u p').toLinearMap i j k := fun i hi j hj k hk ↦ by
    simp only [structCoeff_scaleCoalgHom, scaleStructCoeff_def, hext i hi j hj k hk]
  have hp10_scale : structCoeff (scaleCoalgHom u p).toLinearMap 1 0 1 = 1 := by
    rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def, hp10]; simp
  have hgap_scale : ∀ i, 0 < i → i < v₀ →
      structCoeff (scaleCoalgHom u p).toLinearMap 1 i 1 = 0 := fun i hi0 hiv ↦ by
    rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def, hgap i hi0 hiv, mul_zero]
  have hpv0_scale : structCoeff (scaleCoalgHom u p).toLinearMap 1 v₀ 1 = 1 := by
    rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def]
    have hexp : ((1 : ℕ) : ℤ) - (1 : ℕ) - (v₀ : ℕ) = -(v₀ : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, hu_pow, inv_mul_cancel₀ hpv0]
  obtain ⟨hf, heq⟩ := eq_sccCoalgHom_of_extends_finite hn hv₀ hv₀n hN hp'_scale hext_scale
    hp10_scale hgap_scale hpv0_scale
  exact ⟨u, _, hu_pow, hf, heq⟩

end FiniteClassification

/-! ### 3. Untruncated Classification and Extension Corollaries -/

section UntruncatedClassification

variable {K : Type*} [Field K]

/-- Untruncated filtered comultiplicative recurrence for `c i j k` when `k > 1`. -/
theorem untrunc_succ_rec {c : ℕ → ℕ → ℕ → K} (hc : IsUntruncatedCycleStruct c)
    (i j : ℕ) {k : ℕ} (hk1 : 1 < k) :
    c i j k =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        if 1 ≤ ab.1 + cd.1 ∧ k - 1 ≤ ab.2 + cd.2
        then c ab.1 cd.1 1 * c ab.2 cd.2 (k - 1) else 0 :=
  (hc.toCycleStructUpTo (max (max i j) k + 2)).succ_rec (by omega) (by omega) hk1 (by omega)

variable [CharZero K]

/-- Untruncated recursive formula for `c i j 1` when `1 < i` and `v₀ < j`. -/
theorem untrunc_rec_v0 {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv01 : c 1 v₀ 1 = 1)
    {i j : ℕ} (hi1 : 1 < i) (hjv : v₀ < j) :
    ((i + j - 1 : ℕ) : K) * c i j 1 =
      (∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.Icc 1 i,
        if h = 1 ∧ ab.1 = j then 0 else c i ab.1 h * c v₀ ab.2 v₀ * c h v₀ 1) -
      (∑ cd ∈ Finset.antidiagonal v₀, ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 j,
        if h = i ∧ l = j then 0 else c i cd.1 h * c j cd.2 l * c h l 1) :=
  (hc.toCycleStructUpTo (max i j + 2)).rec_v0 le_rfl hv₀ (by omega) h10 hgap hv01
    (fun h _ _ l hl0 hlv ↦
      untrunc_eq_zero_of_lt_v0 hc hv₀ h10 hgap (hv01 ▸ one_ne_zero) h hl0 hlv 1)
    hi1 (by omega) hjv (by omega)

/-- Untruncated classification for normalized degree `v₀ > 1`: every normalized untruncated cycle
structure `c` of degree `v₀ > 1` coincides with `sccCoeff f v₀` for
`f = PowerSeries.mk (fun j ↦ c 1 j 1)`. -/
theorem untrunc_eq_sccCoeff {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv01 : c 1 v₀ 1 = 1) :
    let f : PowerSeries K := PowerSeries.mk fun j ↦ c 1 j 1
    IsStandardParamSeries f v₀ ∧ c = sccCoeff f v₀ := by
  intro f
  have hf : IsStandardParamSeries f v₀ :=
    isStandardParamSeries_iff.mpr ⟨by omega, by simp [f, h10],
      fun v hv0 hv ↦ by simp [f, hgap v hv0 hv], by simp [f, hv01]⟩
  refine ⟨hf, ?_⟩
  funext i j k
  set n := max (max i j) (max k v₀) + 2
  exact (hc.toCycleStructUpTo (n + v₀)).eq_sccCoeff_of_le (n := n) (by omega) hv₀ (by omega)
    (by omega) h10 hgap hv01 hf (fun r _ ↦ coeff_mk r _) i (by omega) j (by omega) k (by omega)

/-- Fixed-root untruncated classification: for any choice of `v₀`-th root `u : Kˣ` of `c 1 v₀ 1`,
`scaleStructCoeff u c` coincides with `sccCoeff f v₀` for a unique standard parameter series `f`
of degree `v₀`. -/
theorem untrunc_scale_eq_sccCoeff_of_root {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0)
    {u : Kˣ} (hu : (u : K) ^ v₀ = c 1 v₀ 1) :
    ∃! f : PowerSeries K, IsStandardParamSeries f v₀ ∧ scaleStructCoeff u c = sccCoeff f v₀ := by
  have hc_sc : IsUntruncatedCycleStruct (scaleStructCoeff u c) :=
    isUntruncatedCycleStruct_scaleStructCoeff u hc
  have h10_sc : scaleStructCoeff u c 1 0 1 = 1 := by
    rw [scaleStructCoeff_def, h10]; simp
  have hgap_sc : ∀ i, 0 < i → i < v₀ → scaleStructCoeff u c 1 i 1 = 0 := fun i hi0 hiv ↦ by
    rw [scaleStructCoeff_def, hgap i hi0 hiv, mul_zero]
  have hv01_sc : scaleStructCoeff u c 1 v₀ 1 = 1 := by
    rw [scaleStructCoeff_def]
    have hexp : ((1 : ℕ) : ℤ) - (1 : ℕ) - (v₀ : ℕ) = -(v₀ : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, hu, inv_mul_cancel₀ (hu ▸ pow_ne_zero v₀ u.ne_zero)]
  obtain ⟨hf, heq⟩ := untrunc_eq_sccCoeff hc_sc hv₀ h10_sc hgap_sc hv01_sc
  refine ⟨_, ⟨hf, heq⟩, ?_⟩
  rintro f' ⟨hf', heq'⟩
  ext j
  rw [coeff_mk, ← hf'.sccCoeff_one_one j, ← heq']

/-- Untruncated classification over an algebraically closed field: there exists a `v₀`-th root
`u : Kˣ` of `c 1 v₀ 1` such that `scaleStructCoeff u c = sccCoeff f v₀` for a unique standard
parameter series `f` of degree `v₀` (uniqueness holds for each fixed choice of `v₀`-th root `u`).
-/
theorem untrunc_scale_eq_sccCoeff [IsAlgClosed K] {v₀ : ℕ} {c : ℕ → ℕ → ℕ → K}
    (hc : IsUntruncatedCycleStruct c) (hv₀ : 1 < v₀)
    (h10 : c 1 0 1 = 1) (hgap : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0) (hv0ne : c 1 v₀ 1 ≠ 0) :
    ∃ u : Kˣ, (u : K) ^ v₀ = c 1 v₀ 1 ∧
      ∃! f : PowerSeries K, IsStandardParamSeries f v₀ ∧ scaleStructCoeff u c = sccCoeff f v₀ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c 1 v₀ 1) (by omega : 0 < v₀)
  have hrne : r ≠ 0 := fun h0 ↦ hv0ne (by rw [← hr, h0, zero_pow (by omega)])
  exact ⟨Units.mk0 r hrne, hr, untrunc_scale_eq_sccCoeff_of_root hc hv₀ h10 hgap hr⟩

/-- Finite-`n` extension corollary (normalized): if `p` on `TruncPolyDual K n` is the truncation of
an untruncated cycle structure `c` with `p_{10}^1 = 1`, `p_{1i}^1 = 0` (`0 < i < v₀`), and
`p_{1, v₀}^1 = 1`, then `p = sccCoalgHom n f v₀` for `f = PowerSeries.mk (fun j ↦ c 1 j 1)`. -/
theorem eq_sccCoalgHom_of_extends_untruncated {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    {c : ℕ → ℕ → ℕ → K} (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n)
    (hc : IsUntruncatedCycleStruct c)
    (hext : ∀ i < n, ∀ j < n, ∀ k < n, structCoeff p.toLinearMap i j k = c i j k)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 = 1) :
    let f : PowerSeries K := PowerSeries.mk fun j ↦ c 1 j 1
    IsStandardParamSeries f v₀ ∧ p = sccCoalgHom n f v₀ := by
  intro f
  have h10c : c 1 0 1 = 1 := by rw [← hext 1 (by omega) 0 (by omega) 1 (by omega), hp10]
  have hgapc : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0 := fun i hi0 hiv ↦ by
    rw [← hext 1 (by omega) i (by omega) 1 (by omega)]; exact hgap i hi0 hiv
  have hv01c : c 1 v₀ 1 = 1 := by rw [← hext 1 (by omega) v₀ hv₀n 1 (by omega), hpv0]
  obtain ⟨hf, heqc⟩ := untrunc_eq_sccCoeff hc hv₀ h10c hgapc hv01c
  refine ⟨hf, coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_⟩
  rw [hext i hi j hj k hk, structCoeff_sccCoalgHom n f v₀ hi hj hk, heqc]

/-- Finite-`n` extension classification over an algebraically closed field: if `p` on
`TruncPolyDual K n` is the truncation of an untruncated cycle structure `c` with `p_{1, v₀}^1 ≠ 0`,
then `p` is equivalent via `scaleCoalgHom u p` (for a `v₀`-th root `u` of `p_{1, v₀}^1`) to
`sccCoalgHom n f v₀`. -/
theorem exists_scc_equiv_of_extends_untruncated [IsAlgClosed K] {n v₀ : ℕ}
    {p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    {c : ℕ → ℕ → ℕ → K} (hn : 2 ≤ n) (hv₀ : 1 < v₀) (hv₀n : v₀ < n)
    (hc : IsUntruncatedCycleStruct c)
    (hext : ∀ i < n, ∀ j < n, ∀ k < n, structCoeff p.toLinearMap i j k = c i j k)
    (hp10 : structCoeff p.toLinearMap 1 0 1 = 1)
    (hgap : ∀ i, 0 < i → i < v₀ → structCoeff p.toLinearMap 1 i 1 = 0)
    (hpv0 : structCoeff p.toLinearMap 1 v₀ 1 ≠ 0) :
    ∃ (u : Kˣ) (f : PowerSeries K),
      (u : K) ^ v₀ = structCoeff p.toLinearMap 1 v₀ 1 ∧
      IsStandardParamSeries f v₀ ∧
      scaleCoalgHom u p = sccCoalgHom n f v₀ := by
  have h10c : c 1 0 1 = 1 := by rw [← hext 1 (by omega) 0 (by omega) 1 (by omega), hp10]
  have hgapc : ∀ i, 0 < i → i < v₀ → c 1 i 1 = 0 := fun i hi0 hiv ↦ by
    rw [← hext 1 (by omega) i (by omega) 1 (by omega)]; exact hgap i hi0 hiv
  have hv0nec : c 1 v₀ 1 ≠ 0 := by rw [← hext 1 (by omega) v₀ hv₀n 1 (by omega)]; exact hpv0
  obtain ⟨u, hu, f, ⟨hf, hsc⟩, _⟩ := untrunc_scale_eq_sccCoeff hc hv₀ h10c hgapc hv0nec
  refine ⟨u, f, by rw [hext 1 (by omega) v₀ hv₀n 1 (by omega), hu], hf, ?_⟩
  refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
  rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def, hext i hi j hj k hk,
    ← scaleStructCoeff_def, hsc, structCoeff_sccCoalgHom n f v₀ hi hj hk]

end UntruncatedClassification

end Papers.arxiv_2107_08340

end

end
