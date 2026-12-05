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

public import Papers.arxiv_2107_08340.TruncatedPolySolutions
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Special Examples and the Case $n = 3$

Formalizes Section 7 (`arXiv:2107.08340v1`, lines 2259–2367) on the almost-standard vanishing
proposition and the three $n = 3$ parametric families demonstrating independence of the three
hypotheses characterizing equivalence to a standard cycle coalgebra of degree $v_0 \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 7, lines 2259–2367):
  * `` (Proposition 7.1):
    `structCoeff_i_one_one_eq_zero_of_almost_standard`
  * `` (Example 7.2):
    `exAlmostSIQ`, `structCoeff_exAlmostSIQ`, `isCycleCoalgebra_exAlmostSIQ`,
    `exAlmostSIQ_zero_satisfies_almost_standard`
  * `` (Example 7.3):
    `exInvolutiveNegOne`, `structCoeff_exInvolutiveNegOne`,
    `isCycleCoalgebra_exInvolutiveNegOne`
  * `` (Example 7.4):
    `exNonInvP`, `exNonInvD`, `structCoeff_exNonInvP`, `structCoeff_exNonInvD`,
    `isQCycleCoalgebra_exNonInv`, `exNonInv_ne`
  * Remark 7.5 (`main.tex:2356-2367`):
    `three_standard_conditions_independent`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Almost-Standard Vanishing Proposition -/

section AlmostStandard

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private lemma structCoeff_zero_eq_delta_of_one_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hi0 : ∀ i < n, structCoeff p.toLinearMap i 0 1 = if i = 1 then 1 else 0) :
    ∀ k {i : ℕ}, i < n → structCoeff p.toLinearMap i 0 k = if i = k then 1 else 0
  | 0, i, hi => by rw [structCoeff_zero_eq p hi (by omega), add_zero]
  | k + 1, i, hi => by
    rw [show k + 1 = 1 + k by omega, structCoeff_add_eq p hi (by omega : 0 < n) 1 k]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    by_cases hi0' : i = 0
    · subst hi0'
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hi0 0 (by omega),
        show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 1 + k by omega, ↓reduceIte, zero_mul]
    · rw [Finset.sum_eq_single (1, i - 1)]
      · rw [hi0 1 (by omega), structCoeff_zero_eq_delta_of_one_zero p hn hi0 k (by omega)]
        simp only [↓reduceIte, one_mul, show (i - 1 = k) ↔ (i = 1 + k) by omega]
      · intro ab hab hne
        have hab' := Finset.mem_antidiagonal.mp hab
        have ha1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
        rw [hi0 ab.1 (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h ha1, zero_mul]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

private lemma structCoeff_diag_pos_eq_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp1 : structCoeff p.toLinearMap 1 0 1 ≠ 0)
    (h1j : ∀ j, 0 < j → j < n → structCoeff p.toLinearMap 1 j 1 = 0)
    {i j : ℕ} (hi0 : 0 < i) (hin : i < n) (hj0 : 0 < j) (hjn : j < n) :
    structCoeff p.toLinearMap i j i = 0 := by
  rw [structCoeff_eq_sum_prod p i hin hjn]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  obtain ⟨hu, hv, _⟩ := mem_posBidegTuples.mp huv
  by_cases hall : ∀ s : Fin i, 1 ≤ uv.1 s
  · have hu1 : ∀ s : Fin i, uv.1 s = 1 := by
      intro s
      by_contra hne
      have hge : 2 ≤ uv.1 s := by have := hall s; omega
      have hsum_ge : i + 1 ≤ ∑ t : Fin i, uv.1 t := by
        have hle : ∑ t ∈ Finset.univ.erase s, 1 ≤ ∑ t ∈ Finset.univ.erase s, uv.1 t :=
          Finset.sum_le_sum fun t _ ↦ hall t
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one] at hle
        have hadd := Finset.add_sum_erase Finset.univ (fun t : Fin i ↦ uv.1 t) (Finset.mem_univ s)
        omega
      omega
    have hex : ∃ s : Fin i, 0 < uv.2 s := by
      by_contra hno; push Not at hno
      have h0 : ∑ s : Fin i, uv.2 s = 0 :=
        Finset.sum_eq_zero fun s _ ↦ Nat.eq_zero_of_le_zero (hno s)
      omega
    obtain ⟨s₀, hs₀⟩ := hex
    have hs₀_lt : uv.2 s₀ < n := by
      have hle : uv.2 s₀ ≤ ∑ s : Fin i, uv.2 s :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
      omega
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    rw [hu1 s₀, h1j (uv.2 s₀) hs₀ hs₀_lt]
  · push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    exact structCoeff_eq_zero_of_lt p hn hp1 hs₀

private lemma structCoeff_i_one_h_eq_zero_of_ih
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp1 : structCoeff p.toLinearMap 1 0 1 ≠ 0)
    {t : ℕ} (ht : ∀ m ≤ t, structCoeff p.toLinearMap m 1 1 = 0)
    {i h : ℕ} (hin : i < n) (hlt : i < h + t) :
    structCoeff p.toLinearMap i 1 h = 0 := by
  rw [structCoeff_eq_sum_prod p h hin (by omega : 1 < n)]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  obtain ⟨hu, hv, _⟩ := mem_posBidegTuples.mp huv
  by_cases hall : ∀ s : Fin h, 1 ≤ uv.1 s
  · have hex : ∃ s : Fin h, uv.2 s = 1 := by
      by_contra hno; push Not at hno
      have hle : ∀ s : Fin h, uv.2 s = 0 := fun s ↦ by
        have h1 : uv.2 s ≤ 1 :=
          hv ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
        have := hno s; omega
      have h0 : ∑ s : Fin h, uv.2 s = 0 := Finset.sum_eq_zero fun s _ ↦ hle s
      omega
    obtain ⟨s₀, hs₀⟩ := hex
    have hu_le : uv.1 s₀ ≤ t := by
      have hle : ∑ s ∈ Finset.univ.erase s₀, 1 ≤ ∑ s ∈ Finset.univ.erase s₀, uv.1 s :=
        Finset.sum_le_sum fun s _ ↦ hall s
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hle
      have hadd := Finset.add_sum_erase Finset.univ (fun s : Fin h ↦ uv.1 s) (Finset.mem_univ s₀)
      have hh1 : 1 ≤ h := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact s₀.elim0)
      omega
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    rw [hs₀, ht (uv.1 s₀) hu_le]
  · push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    exact structCoeff_eq_zero_of_lt p hn hp1 hs₀

/-- In an involutive $q$-cycle coalgebra with $\mathfrak{p}_{11}^1 = 0$,
$\mathfrak{p}_{i0}^1 = \delta_{1i}$, and $\mathfrak{p}_{1j}^1 = 0$ for all $0 < j < n$,
one has $\mathfrak{p}_{i1}^1 = 0$ for all $i < n$. -/
theorem structCoeff_i_one_one_eq_zero_of_almost_standard
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (h11 : structCoeff p.toLinearMap 1 1 1 = 0) (hpd : p = d)
    (hi0 : ∀ i < n, structCoeff p.toLinearMap i 0 1 = if i = 1 then 1 else 0)
    (h1j : ∀ j, 0 < j → j < n → structCoeff p.toLinearMap 1 j 1 = 0) :
    ∀ i < n, structCoeff p.toLinearMap i 1 1 = 0 := by
  subst hpd
  have hp10 : structCoeff p.toLinearMap 1 0 1 = 1 := by simpa using hi0 1 (by omega)
  have hp1 : structCoeff p.toLinearMap 1 0 1 ≠ 0 := by rw [hp10]; exact one_ne_zero
  have hcyc : IsCycleCoalgebra p := (isCycleCoalgebra_iff_isQCycleCoalgebra p).mpr hq
  have heq1 := (isCycleCoalgebra_iff_structCoeff_one hn hp1).mp hcyc
  have hdiag0 : ∀ k {i : ℕ}, i < n → structCoeff p.toLinearMap i 0 k = if i = k then 1 else 0 :=
    structCoeff_zero_eq_delta_of_one_zero p hn hi0
  have hdiag1 : ∀ {i : ℕ}, 1 ≤ i → i < n → structCoeff p.toLinearMap i 1 i = 0 := fun hi1 hin ↦ by
    rw [structCoeff_one_diag p hn hp1 hi1 hin, h11, mul_zero, zero_mul]
  have hstar : ∀ {i j : ℕ}, 0 < i → i < n → 0 < j → j < n →
      ∑ h ∈ Finset.Ico 2 i, structCoeff p.toLinearMap i j h * structCoeff p.toLinearMap h 1 1 =
        (∑ h ∈ Finset.Ico 2 i, structCoeff p.toLinearMap i 1 h * structCoeff p.toLinearMap h j 1) +
        (∑ l ∈ Finset.Ico 1 j,
          structCoeff p.toLinearMap j 1 l * structCoeff p.toLinearMap i l 1) := by
    intro i j hi0' hin hj0' hjn
    have hmain := heq1 i hin j hjn 1 (by omega)
    rw [ternarySumLHS_def, ternarySumRHS_def] at hmain
    have hlhs : (∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1),
        ∑ l ∈ Finset.range (1 + 1),
          structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 l *
            structCoeff p.toLinearMap h l 1) =
        ∑ h ∈ Finset.Ico 2 i,
          structCoeff p.toLinearMap i j h * structCoeff p.toLinearMap h 1 1 := by
      rw [Finset.sum_eq_single (j, 0)]
      · have hinner : ∀ h ∈ Finset.range (i + 1),
            (∑ l ∈ Finset.range (1 + 1),
              structCoeff p.toLinearMap i j h * structCoeff p.toLinearMap 1 0 l *
                structCoeff p.toLinearMap h l 1) =
              structCoeff p.toLinearMap i j h * structCoeff p.toLinearMap h 1 1 := fun h _ ↦ by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            structCoeff_zero_eq_of_pos p (by omega), hp10]
          simp
        rw [Finset.sum_congr rfl hinner]
        have hsub : Finset.Ico 2 i ⊆ Finset.range (i + 1) := fun h hh ↦
          Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hh).2; omega)
        symm
        refine Finset.sum_subset hsub fun h hh hnot ↦ ?_
        simp only [Finset.mem_range] at hh
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        by_cases h0 : h = 0
        · subst h0; rw [structCoeff_eq_zero_of_lt p hn hp1 Nat.zero_lt_one, mul_zero]
        · by_cases h1 : h = 1
          · subst h1; rw [h11, mul_zero]
          · have hhi : h = i := by omega
            subst hhi
            rw [structCoeff_diag_pos_eq_zero p hn hp1 h1j hi0' hin hj0' hjn, zero_mul]
      · intro ab hab hne
        have hab' := Finset.mem_antidiagonal.mp hab
        have hb0 : 0 < ab.2 := by
          have : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
          omega
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [structCoeff_zero_eq_of_pos p (by omega), ite_eq_right_iff.mpr fun h ↦ by omega,
          h1j ab.2 hb0 (by omega)]
        simp
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero j)) hm
    have hrhs : (∑ cd ∈ Finset.antidiagonal 1, ∑ h ∈ Finset.range (i + 1),
        ∑ l ∈ Finset.range (j + 1),
          structCoeff p.toLinearMap i cd.1 h * structCoeff p.toLinearMap j cd.2 l *
            structCoeff p.toLinearMap h l 1) =
        (∑ h ∈ Finset.Ico 2 i, structCoeff p.toLinearMap i 1 h * structCoeff p.toLinearMap h j 1) +
        (∑ l ∈ Finset.Ico 1 j,
          structCoeff p.toLinearMap j 1 l * structCoeff p.toLinearMap i l 1) := by
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [add_comm]
      congr 1
      · have hinner : ∀ h ∈ Finset.range (i + 1),
            (∑ l ∈ Finset.range (j + 1),
              structCoeff p.toLinearMap i 1 h * structCoeff p.toLinearMap j 0 l *
                structCoeff p.toLinearMap h l 1) =
              structCoeff p.toLinearMap i 1 h * structCoeff p.toLinearMap h j 1 := fun h _ ↦ by
          rw [Finset.sum_eq_single j]
          · rw [hdiag0 j hjn]; simp
          · intro l _ hlj
            rw [hdiag0 l hjn, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hlj, mul_zero,
              zero_mul]
          · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hm
        rw [Finset.sum_congr rfl hinner]
        have hsub : Finset.Ico 2 i ⊆ Finset.range (i + 1) := fun h hh ↦
          Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hh).2; omega)
        symm
        refine Finset.sum_subset hsub fun h hh hnot ↦ ?_
        simp only [Finset.mem_range] at hh
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        by_cases h0 : h = 0
        · subst h0; rw [structCoeff_eq_zero_of_lt p hn hp1 Nat.zero_lt_one, mul_zero]
        · by_cases h1 : h = 1
          · subst h1; rw [h1j j hj0' hjn, mul_zero]
          · have hhi : h = i := by omega
            subst hhi; rw [hdiag1 (by omega) hin, zero_mul]
      · rw [Finset.sum_eq_single i]
        · have hsub : Finset.Ico 1 j ⊆ Finset.range (j + 1) := fun l hl ↦
            Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hl).2; omega)
          have hsimp : ∀ l ∈ Finset.range (j + 1),
              structCoeff p.toLinearMap i 0 i * structCoeff p.toLinearMap j 1 l *
                structCoeff p.toLinearMap i l 1 =
                structCoeff p.toLinearMap j 1 l * structCoeff p.toLinearMap i l 1 := fun l _ ↦ by
            rw [hdiag0 i hin]; simp
          rw [Finset.sum_congr rfl hsimp]
          symm
          refine Finset.sum_subset hsub fun l hl hnot ↦ ?_
          simp only [Finset.mem_range] at hl
          simp only [Finset.mem_Ico, not_and, not_lt] at hnot
          by_cases l0 : l = 0
          · subst l0
            rw [structCoeff_zero_eq_of_pos p (by omega), ite_eq_right_iff.mpr fun h ↦ by omega,
              zero_mul]
          · have hlj : l = j := by omega
            subst hlj; rw [hdiag1 (by omega) hjn, zero_mul]
        · intro h _ hhi
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [hdiag0 h hin, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hhi, zero_mul, zero_mul]
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
    rw [hlhs, hrhs] at hmain; exact hmain
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hin
    cases i with
    | zero => exact structCoeff_eq_zero_of_lt p hn hp1 Nat.zero_lt_one
    | succ t =>
      cases t with
      | zero => exact h11
      | succ t' =>
        have hprev : ∀ m ≤ t' + 1, structCoeff p.toLinearMap m 1 1 = 0 := fun m hm ↦
          ih m (by omega) (by omega)
        have hkey := hstar (by omega : 0 < t' + 2) hin (by omega : 0 < t' + 2) hin
        have hl0 : ∑ h ∈ Finset.Ico 2 (t' + 2),
            structCoeff p.toLinearMap (t' + 2) (t' + 2) h * structCoeff p.toLinearMap h 1 1 = 0 :=
          Finset.sum_eq_zero fun h hh ↦ by
            rw [hprev h (by have := (Finset.mem_Ico.mp hh).2; omega), mul_zero]
        have hr1 : ∑ h ∈ Finset.Ico 2 (t' + 2),
            structCoeff p.toLinearMap (t' + 2) 1 h * structCoeff p.toLinearMap h (t' + 2) 1 = 0 :=
          Finset.sum_eq_zero fun h hh ↦ by
            have hh1 := (Finset.mem_Ico.mp hh).1
            rw [structCoeff_i_one_h_eq_zero_of_ih p hn hp1 hprev hin (by omega), zero_mul]
        have hr2 : ∑ l ∈ Finset.Ico 1 (t' + 2),
            structCoeff p.toLinearMap (t' + 2) 1 l * structCoeff p.toLinearMap (t' + 2) l 1 =
            structCoeff p.toLinearMap (t' + 2) 1 1 * structCoeff p.toLinearMap (t' + 2) 1 1 := by
          rw [Finset.sum_eq_single 1]
          · intro l hl hl1
            have hl' := Finset.mem_Ico.mp hl
            rw [structCoeff_i_one_h_eq_zero_of_ih p hn hp1 hprev hin (by omega), zero_mul]
          · intro hm; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) hm
        rw [hl0, hr1, hr2, zero_add] at hkey
        exact mul_self_eq_zero.mp hkey.symm

end AlmostStandard

/-! ### 2. Explicit Parametric Families for `n = 3` -/

section Dim3Examples

noncomputable section

variable {K : Type*} [Field K]

private def dim3Coeff (c₁ : ℕ → ℕ → K) (i j k : ℕ) : K :=
  match k with
  | 0 => if i + j = 0 then 1 else 0
  | 1 => if i < 3 ∧ j < 3 then c₁ i j else 0
  | 2 => if i < 3 ∧ j < 3 then
      ∑ ab ∈ Finset.antidiagonal i, ∑ ef ∈ Finset.antidiagonal j, c₁ ab.1 ef.1 * c₁ ab.2 ef.2
    else 0
  | _ => 0

private def coalgHomDim3 (c₁ : ℕ → ℕ → K) (hc0 : ∀ j, c₁ 0 j = 0) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomOfStructCoeff 3 (dim3Coeff c₁)
    (fun _ _ _ _ ↦ rfl)
    (fun i hi j hj l hl h hh ↦ by
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases h <;>
        simp [dim3Coeff, Finset.Nat.sum_antidiagonal_succ, hc0])

private lemma structCoeff_coalgHomDim3_eq (c₁ : ℕ → ℕ → K) (hc0 : ∀ j, c₁ 0 j = 0)
    (i j k : ℕ) :
    structCoeff (coalgHomDim3 c₁ hc0).toLinearMap i j k = dim3Coeff c₁ i j k := by
  by_cases hi : i < 3
  · by_cases hj : j < 3
    · by_cases hk : k < 3
      · exact structCoeff_coalgHomOfStructCoeff 3 (dim3Coeff c₁) _ _ hi hj hk
      · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hk)]
        match k with
        | 0 | 1 | 2 => omega
        | _ + 3 => rfl
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)]
      match k with
      | 0 => simp [dim3Coeff]; omega
      | 1 | 2 => simp [dim3Coeff, hj]
      | _ + 3 => rfl
  · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hi)]
    match k with
    | 0 => simp [dim3Coeff]; omega
    | 1 | 2 => simp [dim3Coeff, hi]
    | _ + 3 => rfl

/-! #### Almost-Standard Involutive Family (`n = 3`) -/

private def exAlmostSIQDeg1 (a b : K) (i j : ℕ) : K :=
  if i = 1 ∧ j = 0 then 1
  else if i = 2 ∧ j = 0 then b
  else if i = 2 ∧ j = 2 then a
  else 0

/-- Parametric family of involutive $q$-cycle coalgebras on `TruncPolyDual K 3` with
$\mathfrak{p}_{10}^1 = 1$, $\mathfrak{p}_{20}^1 = b$, $\mathfrak{p}_{22}^1 = a$, and all other
$\mathfrak{p}_{ij}^1 = 0$. -/
def exAlmostSIQ (a b : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomDim3 (exAlmostSIQDeg1 a b) (fun _ ↦ by simp [exAlmostSIQDeg1])

theorem structCoeff_exAlmostSIQ (a b : K) {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    structCoeff (exAlmostSIQ a b).toLinearMap i j k =
      match k with
      | 0 => if i + j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 0 then 1 else if i = 2 ∧ j = 0 then b
          else if i = 2 ∧ j = 2 then a else 0
      | 2 => if i = 2 ∧ j = 0 then 1 else 0
      | _ => 0 := by
  unfold exAlmostSIQ
  rw [structCoeff_coalgHomDim3_eq]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [dim3Coeff, exAlmostSIQDeg1, Finset.Nat.sum_antidiagonal_succ]

/-- `exAlmostSIQ a b` is an involutive $q$-cycle coalgebra on `TruncPolyDual K 3` for all
$a, b \in K$. -/
theorem isCycleCoalgebra_exAlmostSIQ [CharZero K] (a b : K) :
    IsCycleCoalgebra (exAlmostSIQ a b) := by
  have h10 : structCoeff (exAlmostSIQ a b).toLinearMap 1 0 1 = 1 := by
    rw [structCoeff_exAlmostSIQ a b (by omega) (by omega) (by omega)]; simp
  rw [isCycleCoalgebra_iff_structCoeff_one (by omega : 2 ≤ 3) (by rw [h10]; exact one_ne_zero)]
  intro i hi j hj k hk
  rw [ternarySumLHS_def, ternarySumRHS_def]
  simp_rw [exAlmostSIQ, structCoeff_coalgHomDim3_eq]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [dim3Coeff, exAlmostSIQDeg1, Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ]

/-- When $b = 0$, `exAlmostSIQ a 0` satisfies all hypotheses of the almost-standard vanishing
proposition (providing a non-vacuity witness) and satisfies $\mathfrak{p}_{22}^1 = a$. -/
theorem exAlmostSIQ_zero_satisfies_almost_standard [CharZero K] (a : K) :
    IsQCycleCoalgebra (exAlmostSIQ a 0) (exAlmostSIQ a 0) ∧
    structCoeff (exAlmostSIQ a 0).toLinearMap 1 1 1 = 0 ∧
    (∀ i < 3, structCoeff (exAlmostSIQ a 0).toLinearMap i 0 1 = if i = 1 then 1 else 0) ∧
    (∀ j, 0 < j → j < 3 → structCoeff (exAlmostSIQ a 0).toLinearMap 1 j 1 = 0) ∧
    structCoeff (exAlmostSIQ a 0).toLinearMap 2 2 1 = a := by
  refine ⟨(isCycleCoalgebra_iff_isQCycleCoalgebra _).mp (isCycleCoalgebra_exAlmostSIQ a 0), ?_,
    ?_, ?_, ?_⟩
  · rw [structCoeff_exAlmostSIQ a 0 (by omega) (by omega) (by omega)]; simp
  · intro i hi
    interval_cases i <;>
      (rw [structCoeff_exAlmostSIQ a 0 (by omega) (by omega) (by omega)]; simp)
  · intro j hj0 hj3
    interval_cases j <;>
      (rw [structCoeff_exAlmostSIQ a 0 (by omega) (by omega) (by omega)]; simp)
  · rw [structCoeff_exAlmostSIQ a 0 (by omega) (by omega) (by omega)]; simp

/-! #### Involutive Family with $\mathfrak{p}_{10}^1 = -1$ (`n = 3`) -/

private def exInvolutiveNegOneDeg1 (a b : K) (i j : ℕ) : K :=
  if i = 1 ∧ j = 0 then -1
  else if i = 1 ∧ j = 2 then a
  else if i = 2 ∧ j = 0 then b
  else if i = 2 ∧ j = 1 then 2 * a
  else if i = 2 ∧ j = 2 then -(5 / 2 : K) * a * b
  else 0

private def exInvolutiveNegOneCoeff (a b : K) (i j k : ℕ) : K :=
  match k with
  | 0 => if i + j = 0 then 1 else 0
  | 1 => if i = 1 ∧ j = 0 then -1
      else if i = 1 ∧ j = 2 then a
      else if i = 2 ∧ j = 0 then b
      else if i = 2 ∧ j = 1 then 2 * a
      else if i = 2 ∧ j = 2 then -(5 / 2 : K) * a * b
      else 0
  | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -2 * a else 0
  | _ => 0

/-- Parametric family of involutive $q$-cycle coalgebras on `TruncPolyDual K 3` with
$\mathfrak{p}_{10}^1 = -1$, $\mathfrak{p}_{12}^1 = a$, $\mathfrak{p}_{20}^1 = b$,
$\mathfrak{p}_{21}^1 = 2a$, and $\mathfrak{p}_{22}^1 = -\frac{5}{2} a b$. -/
def exInvolutiveNegOne (a b : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomDim3 (exInvolutiveNegOneDeg1 a b) (fun _ ↦ by simp [exInvolutiveNegOneDeg1])

theorem structCoeff_exInvolutiveNegOne (a b : K) {i j k : ℕ}
    (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    structCoeff (exInvolutiveNegOne a b).toLinearMap i j k =
      match k with
      | 0 => if i + j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 0 then -1
          else if i = 1 ∧ j = 2 then a
          else if i = 2 ∧ j = 0 then b
          else if i = 2 ∧ j = 1 then 2 * a
          else if i = 2 ∧ j = 2 then -(5 / 2 : K) * a * b
          else 0
      | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -2 * a else 0
      | _ => 0 := by
  unfold exInvolutiveNegOne
  rw [structCoeff_coalgHomDim3_eq]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [dim3Coeff, exInvolutiveNegOneDeg1, Finset.Nat.sum_antidiagonal_succ]
  ring

private lemma structCoeff_eq_of_lt3_zero_outside
    {p : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗ[K] TruncPolyDual K 3}
    {c : ℕ → ℕ → ℕ → K}
    (h_lt : ∀ i j k : ℕ, i < 3 → j < 3 → k < 3 → structCoeff p i j k = c i j k)
    (h_out : ∀ i j k : ℕ, (3 ≤ i ∨ 3 ≤ j ∨ 3 ≤ k) → c i j k = 0)
    (i j k : ℕ) :
    structCoeff p i j k = c i j k := by
  by_cases hi : i < 3
  · by_cases hj : j < 3
    · by_cases hk : k < 3
      · exact h_lt i j k hi hj hk
      · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hk),
          h_out i j k (Or.inr (Or.inr (Nat.le_of_not_lt hk)))]
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hj),
        h_out i j k (Or.inr (Or.inl (Nat.le_of_not_lt hj)))]
  · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hi),
      h_out i j k (Or.inl (Nat.le_of_not_lt hi))]

private lemma structCoeff_exInvolutiveNegOne_all (a b : K) (i j k : ℕ) :
    structCoeff (exInvolutiveNegOne a b).toLinearMap i j k =
      exInvolutiveNegOneCoeff a b i j k :=
  structCoeff_eq_of_lt3_zero_outside
    (fun _ _ k hi hj hk ↦ by
      rw [structCoeff_exInvolutiveNegOne a b hi hj hk]; interval_cases k <;> rfl)
    (fun i j k h ↦ by
      rcases k with _ | _ | _ | k
      · simp [exInvolutiveNegOneCoeff]; omega
      · simp only [exInvolutiveNegOneCoeff]; split_ifs <;> first | rfl | omega
      · simp only [exInvolutiveNegOneCoeff]; split_ifs <;> first | rfl | omega
      · rfl)
    i j k

/-- `exInvolutiveNegOne a b` is an involutive $q$-cycle coalgebra on `TruncPolyDual K 3` for all
$a, b \in K$. -/
theorem isCycleCoalgebra_exInvolutiveNegOne [CharZero K] (a b : K) :
    IsCycleCoalgebra (exInvolutiveNegOne a b) := by
  have h10 : structCoeff (exInvolutiveNegOne a b).toLinearMap 1 0 1 = -1 := by
    rw [structCoeff_exInvolutiveNegOne a b (by omega) (by omega) (by omega)]; simp
  rw [isCycleCoalgebra_iff_structCoeff_one (by omega : 2 ≤ 3)
    (by rw [h10]; exact neg_ne_zero.mpr one_ne_zero)]
  intro i hi j hj k hk
  rw [ternarySumLHS_def, ternarySumRHS_def]
  simp_rw [structCoeff_exInvolutiveNegOne_all]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [exInvolutiveNegOneCoeff, Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ] <;>
    ring

/-! #### Non-Involutive Family (`n = 3`) -/

private def exNonInvPDeg1 (a : K) (i j : ℕ) : K :=
  if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then a else 0

private def exNonInvDDeg1 (a : K) (i j : ℕ) : K :=
  if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 2 then -a else 0

private def exNonInvPCoeff (a : K) (i j k : ℕ) : K :=
  match k with
  | 0 => if i + j = 0 then 1 else 0
  | 1 => if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then a else 0
  | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 2 * a else 0
  | _ => 0

private def exNonInvDCoeff (a : K) (i j k : ℕ) : K :=
  match k with
  | 0 => if i + j = 0 then 1 else 0
  | 1 => if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 2 then -a else 0
  | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 2 * a else 0
  | _ => 0

/-- Left coalgebra homomorphism $\mathfrak{p}$ of the non-involutive $n = 3$ family, with
$\mathfrak{p}_{10}^1 = 1$, $\mathfrak{p}_{12}^1 = a$, and all other $\mathfrak{p}_{ij}^1 = 0$. -/
def exNonInvP (a : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomDim3 (exNonInvPDeg1 a) (fun _ ↦ by simp [exNonInvPDeg1])

/-- Right coalgebra homomorphism $\mathfrak{d}$ of the non-involutive $n = 3$ family, with
$\mathfrak{d}_{10}^1 = -1$, $\mathfrak{d}_{12}^1 = -a$, and all other $\mathfrak{d}_{ij}^1 = 0$. -/
def exNonInvD (a : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomDim3 (exNonInvDDeg1 a) (fun _ ↦ by simp [exNonInvDDeg1])

theorem structCoeff_exNonInvP (a : K) {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    structCoeff (exNonInvP a).toLinearMap i j k =
      match k with
      | 0 => if i + j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then a else 0
      | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 2 * a else 0
      | _ => 0 := by
  unfold exNonInvP
  rw [structCoeff_coalgHomDim3_eq]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [dim3Coeff, exNonInvPDeg1, Finset.Nat.sum_antidiagonal_succ]
  ring

theorem structCoeff_exNonInvD (a : K) {i j k : ℕ} (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    structCoeff (exNonInvD a).toLinearMap i j k =
      match k with
      | 0 => if i + j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 2 then -a else 0
      | 2 => if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 2 * a else 0
      | _ => 0 := by
  unfold exNonInvD
  rw [structCoeff_coalgHomDim3_eq]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [dim3Coeff, exNonInvDDeg1, Finset.Nat.sum_antidiagonal_succ]
  ring

private lemma structCoeff_exNonInvP_all (a : K) (i j k : ℕ) :
    structCoeff (exNonInvP a).toLinearMap i j k = exNonInvPCoeff a i j k :=
  structCoeff_eq_of_lt3_zero_outside
    (fun _ _ k hi hj hk ↦ by rw [structCoeff_exNonInvP a hi hj hk]; interval_cases k <;> rfl)
    (fun i j k h ↦ by
      rcases k with _ | _ | _ | k
      · simp [exNonInvPCoeff]; omega
      · simp only [exNonInvPCoeff]; split_ifs <;> first | rfl | omega
      · simp only [exNonInvPCoeff]; split_ifs <;> first | rfl | omega
      · rfl)
    i j k

private lemma structCoeff_exNonInvD_all (a : K) (i j k : ℕ) :
    structCoeff (exNonInvD a).toLinearMap i j k = exNonInvDCoeff a i j k :=
  structCoeff_eq_of_lt3_zero_outside
    (fun _ _ k hi hj hk ↦ by rw [structCoeff_exNonInvD a hi hj hk]; interval_cases k <;> rfl)
    (fun i j k h ↦ by
      rcases k with _ | _ | _ | k
      · simp [exNonInvDCoeff]; omega
      · simp only [exNonInvDCoeff]; split_ifs <;> first | rfl | omega
      · simp only [exNonInvDCoeff]; split_ifs <;> first | rfl | omega
      · rfl)
    i j k

/-- `(exNonInvP a, exNonInvD a)` is a $q$-cycle coalgebra on `TruncPolyDual K 3` for every
$a \in K$. -/
theorem isQCycleCoalgebra_exNonInv [CharZero K] (a : K) :
    IsQCycleCoalgebra (exNonInvP a) (exNonInvD a) := by
  have hp10 : structCoeff (exNonInvP a).toLinearMap 1 0 1 = 1 := by
    rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega)]; simp
  have hd10 : structCoeff (exNonInvD a).toLinearMap 1 0 1 = -1 := by
    rw [structCoeff_exNonInvD a (by omega) (by omega) (by omega)]; simp
  have hreg : IsRegularQMagmaCoalgebra (exNonInvP a) (exNonInvD a) :=
    (isRegularQMagmaCoalgebra_iff_structCoeff _ _ (by omega : 2 ≤ 3)).mpr
      ⟨by rw [hp10]; exact one_ne_zero, by rw [hd10]; exact neg_ne_zero.mpr one_ne_zero⟩
  rw [isQCycleCoalgebra_iff_structCoeff_one (by omega : 2 ≤ 3) hreg]
  refine ⟨fun i hi j hj k hk ↦ ?_, fun i hi j hj k hk ↦ ?_, fun i hi j hj k hk ↦ ?_⟩ <;>
    (rw [ternarySumLHS_def, ternarySumRHS_def]
     simp_rw [structCoeff_exNonInvP_all, structCoeff_exNonInvD_all]
     interval_cases i <;> interval_cases j <;> interval_cases k <;>
       simp [exNonInvPCoeff, exNonInvDCoeff, Finset.Nat.sum_antidiagonal_succ,
         Finset.sum_range_succ])
  ring

/-- The non-involutive family satisfies $\mathfrak{p} \ne \mathfrak{d}$,
$\mathfrak{p}_{j0}^1 = \delta_{1j}$, and for $a \ne 0$, $\mathfrak{p}_{12}^1 \ne 0$. -/
theorem exNonInv_ne [CharZero K] (a : K) :
    exNonInvP a ≠ exNonInvD a ∧
    (∀ j < 3, structCoeff (exNonInvP a).toLinearMap j 0 1 = if j = 1 then 1 else 0) ∧
    (a ≠ 0 → structCoeff (exNonInvP a).toLinearMap 1 2 1 ≠ 0) := by
  refine ⟨fun h ↦ ?_, fun j hj ↦ ?_, fun ha ↦ ?_⟩
  · have h1 := congrArg
      (fun m : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 ↦
        structCoeff m.toLinearMap 1 0 1) h
    rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega),
      structCoeff_exNonInvD a (by omega) (by omega) (by omega)] at h1
    simp only [and_self, ↓reduceIte] at h1
    have h2 : (2 : K) = 0 := by linear_combination h1
    exact two_ne_zero h2
  · interval_cases j
    · rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega)]; simp
    · rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega)]; simp
    · rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega)]; simp
  · rw [structCoeff_exNonInvP a (by omega) (by omega) (by omega)]
    simpa using ha

/-! ### 3. Independence of the Three Standard-Equivalence Conditions -/

/-- Independence of the three conditions
(a) $\mathfrak{p} = \mathfrak{d}$, (b) $\mathfrak{p}_{10}^1 = 1$, and
(c) $\exists j,\ 0 < j < n \wedge \mathfrak{p}_{1j}^1 \ne 0$:
for each pair of conditions, there exists a $q$-cycle coalgebra on `TruncPolyDual K 3`
satisfying those two conditions and failing the third. -/
theorem three_standard_conditions_independent [CharZero K] :
    (∃ p d : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3,
      IsQCycleCoalgebra p d ∧ p = d ∧ structCoeff p.toLinearMap 1 0 1 = 1 ∧
      ¬ ∃ j, 0 < j ∧ j < 3 ∧ structCoeff p.toLinearMap 1 j 1 ≠ 0) ∧
    (∃ p d : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3,
      IsQCycleCoalgebra p d ∧ p = d ∧ structCoeff p.toLinearMap 1 0 1 ≠ 1 ∧
      ∃ j, 0 < j ∧ j < 3 ∧ structCoeff p.toLinearMap 1 j 1 ≠ 0) ∧
    (∃ p d : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3,
      IsQCycleCoalgebra p d ∧ p ≠ d ∧ structCoeff p.toLinearMap 1 0 1 = 1 ∧
      ∃ j, 0 < j ∧ j < 3 ∧ structCoeff p.toLinearMap 1 j 1 ≠ 0) := by
  refine ⟨⟨exAlmostSIQ (K := K) 0 0, exAlmostSIQ (K := K) 0 0, ?_, rfl, ?_, ?_⟩,
    ⟨exInvolutiveNegOne (K := K) 1 0, exInvolutiveNegOne (K := K) 1 0, ?_, rfl, ?_, ?_⟩,
    ⟨exNonInvP (K := K) 1, exNonInvD (K := K) 1, ?_, ?_, ?_, ?_⟩⟩
  · exact (isCycleCoalgebra_iff_isQCycleCoalgebra _).mp (isCycleCoalgebra_exAlmostSIQ 0 0)
  · rw [structCoeff_exAlmostSIQ 0 0 (by omega) (by omega) (by omega)]; simp
  · rintro ⟨j, hj0, hj3, hjne⟩
    interval_cases j
    · rw [structCoeff_exAlmostSIQ 0 0 (by omega) (by omega) (by omega)] at hjne; simp at hjne
    · rw [structCoeff_exAlmostSIQ 0 0 (by omega) (by omega) (by omega)] at hjne; simp at hjne
  · exact (isCycleCoalgebra_iff_isQCycleCoalgebra _).mp (isCycleCoalgebra_exInvolutiveNegOne 1 0)
  · rw [structCoeff_exInvolutiveNegOne 1 0 (by omega) (by omega) (by omega)]
    simp only [and_self, ↓reduceIte]
    intro h; exact two_ne_zero (by linear_combination -h : (2 : K) = 0)
  · refine ⟨2, by omega, by omega, ?_⟩
    rw [structCoeff_exInvolutiveNegOne 1 0 (by omega) (by omega) (by omega)]
    simp
  · exact isQCycleCoalgebra_exNonInv 1
  · exact (exNonInv_ne (K := K) 1).1
  · rw [structCoeff_exNonInvP 1 (by omega) (by omega) (by omega)]; simp
  · exact ⟨2, by omega, by omega, (exNonInv_ne (K := K) 1).2.2 one_ne_zero⟩

end

end Dim3Examples

end Papers.arxiv_2107_08340
