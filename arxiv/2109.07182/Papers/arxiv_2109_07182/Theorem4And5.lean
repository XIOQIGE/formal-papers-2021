module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
public import Papers.arxiv_2109_07182.RealizabilityHelpers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of $(3, 0)$ Couples and Non-Realizability of $D(a, b, c)$ (Theorems 4, 5)

This module formalizes the Remark (`disconnect.tex:479-493`), Theorem 4 (`\label{tmD}`),
Lemma 1 (`\label{lmlm}`), and Theorem 5 (`\label{tmDbis}`) of Vladimir Petrov Kostov, *The
disconnectedness of certain sets defined after uni-variate polynomials* (`arXiv:2109.07182`,
CC0 1.0):

- `sigmaD_signChanges`, `sigmaD_signPreservations`, `isCompatible_sigmaD_iff`,
  `isRealizable_sigmaD_one_zero`: exact sign-change and sign-preservation counts of $D(a, b, c)$,
  complete classification of its compatible pairs $(pos, neg)$, and realizability of $(1, 0)$.
- `theorem4`: every odd-degree sign pattern compatible with $(3, 0)$ and not of the form
  $D(a, b, c)$ is realizable.
- `lemma1_deriv_pos`: if a degree-$d$ polynomial $P$ has $P_o(1) = 1$, $P_e(1) = -1$, positive
  leading coefficient, and coefficient signs matching $D(a, b, c)$ non-strictly, then
  $P^{(m)}(1) > 0$ for all $1 \le m \le d$.
- `theorem5`: for every $1 \le j \le b$, the couple $(D(a, b, c), (2j + 1, 0))$ is not
  realizable.

All proofs proceed under standard Lean axioms.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`):
  Section 2 (`\label{tmD}`, `\label{tmDbis}`, Remark at lines 457–493), Section 5
  (`\label{secprtmD}`, lines 1024–1099), and Section 6 (`\label{secprtmDbis}`, `\label{lmlm}`,
  lines 1102–1245).

## Formalization notes

None.
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Remark: Compatibility counts for $D(a, b, c)$ (`disconnect.tex:479-493`) -/

/-- The number of sign changes of `sigmaD a b c` equals `2 * b + 1`. -/
theorem sigmaD_signChanges {d : ℕ} (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) :
    (sigmaD a b c ha hb hc hd).signChanges = 2 * b + 1 := by
  let σ := sigmaD a b c ha hb hc hd
  rw [SignPattern.signChanges_def]
  have hpred : ∀ j : Fin d, (σ.signs j.castSucc ≠ σ.signs j.succ) ↔
      (2 * c - 1 ≤ j.val ∧ j.val < 2 * b + 2 * c) := by
    intro j
    simp only [σ, sigmaD_signs, Fin.val_castSucc, Fin.val_succ]
    by_cases hj_hi : 2 * b + 2 * c ≤ j.val
    · have hj_hi1 : 2 * b + 2 * c ≤ j.val + 1 := by omega
      simp [hj_hi, hj_hi1]
    · by_cases hj_mid : 2 * c ≤ j.val
      · have hj_mid1 : 2 * c ≤ j.val + 1 := by omega
        by_cases hj_top : j.val + 1 = 2 * b + 2 * c
        · have hj_odd : ¬ Even j.val := by intro ⟨m, hm⟩; omega
          simp [hj_hi, hj_mid, hj_top, hj_odd]
          omega
        · have hj_hi1 : ¬ 2 * b + 2 * c ≤ j.val + 1 := by omega
          have hev_iff : decide (Even j.val) ≠ decide (Even (j.val + 1)) := by
            rw [ne_eq, decide_eq_decide, Nat.even_add_one]
            tauto
          simp [hj_hi, hj_mid, hj_hi1, hj_mid1, hev_iff]
          omega
      · by_cases hj_bot : j.val + 1 = 2 * c
        · have hbot' : j.val = 2 * c - 1 := by omega
          have hj_hi1 : ¬ 2 * b + 2 * c ≤ j.val + 1 := by omega
          have hj_mid1 : 2 * c ≤ j.val + 1 := by omega
          have hj_even : Even (j.val + 1) := ⟨c, by omega⟩
          simp [hj_hi, hj_mid, hj_hi1, hj_mid1, hj_even]
          omega
        · have hj_hi1 : ¬ 2 * b + 2 * c ≤ j.val + 1 := by omega
          have hj_mid1 : ¬ 2 * c ≤ j.val + 1 := by omega
          simp [hj_hi, hj_mid, hj_hi1, hj_mid1]
  have hfilter : (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc ≠ σ.signs j.succ) =
      Finset.univ.filter fun j : Fin d ↦ 2 * c - 1 ≤ j.val ∧ j.val < 2 * b + 2 * c :=
    Finset.filter_congr fun j _ ↦ hpred j
  rw [hfilter]
  have hbij :
      (Finset.univ.filter fun j : Fin d ↦ 2 * c - 1 ≤ j.val ∧ j.val < 2 * b + 2 * c).card =
        (Finset.Ico (2 * c - 1) (2 * b + 2 * c)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
    · intro _ _ _ _ heq; exact Fin.ext heq
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- The number of sign preservations of `sigmaD a b c` equals `2 * a + 2 * c - 2`. -/
theorem sigmaD_signPreservations {d : ℕ} (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) :
    (sigmaD a b c ha hb hc hd).signPreservations = 2 * a + 2 * c - 2 := by
  have h1 := (sigmaD a b c ha hb hc hd).signChanges_add_signPreservations
  rw [sigmaD_signChanges] at h1
  omega

/-- Complete classification of compatible pairs `(pos, neg)` for `sigmaD a b c`
(`disconnect.tex:479-489`). -/
theorem isCompatible_sigmaD_iff {d : ℕ} (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) (pos neg : ℕ) :
    IsCompatible (sigmaD a b c ha hb hc hd) pos neg ↔
      (∃ j ≤ b, pos = 2 * j + 1) ∧ (∃ r ≤ a + c - 1, neg = 2 * r) := by
  rw [isCompatible_iff, sigmaD_signChanges, sigmaD_signPreservations]
  constructor
  · rintro ⟨hpos_le, hpos_even, hneg_le, hneg_even⟩
    have hpos_odd : Odd pos := by
      rw [Nat.even_sub hpos_le] at hpos_even
      by_cases hp : Even pos
      · obtain ⟨k, hk⟩ := hpos_even.mpr hp
        omega
      · exact Nat.not_even_iff_odd.mp hp
    have hneg_ev : Even neg := by
      rw [Nat.even_sub hneg_le] at hneg_even
      exact hneg_even.mp ⟨a + c - 1, by omega⟩
    obtain ⟨j, rfl⟩ := hpos_odd
    obtain ⟨r, hr⟩ := hneg_ev
    exact ⟨⟨j, by omega, rfl⟩, ⟨r, by omega, by omega⟩⟩
  · rintro ⟨⟨j, hjb, rfl⟩, ⟨r, hrac, rfl⟩⟩
    exact ⟨by omega, ⟨b - j, by omega⟩, by omega, ⟨a + c - 1 - r, by omega⟩⟩

/-! ### Shared `signVariations`, root-count, interval, and algebraic helpers -/

private lemma signVariations_C_mul_X_pow_add_aux {c : ℝ} (hc : c ≠ 0) {k : ℕ} {Q : ℝ[X]}
    (hdeg : Q.natDegree < k) :
    (C c * X ^ k + Q).natDegree = k ∧ (C c * X ^ k + Q).leadingCoeff = c ∧
      C c * X ^ k + Q ≠ 0 ∧
      (C c * X ^ k + Q).signVariations =
        Q.signVariations + if SignType.sign c = -SignType.sign Q.leadingCoeff then 1 else 0 := by
  let P : ℝ[X] := C c * X ^ k + Q
  have hP_coeff : ∀ m : ℕ, P.coeff m = (if m = k then c else 0) + Q.coeff m := by
    intro m; simp [P, coeff_C_mul, coeff_X_pow]
  have hP_deg : P.natDegree = k := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    · rw [hP_coeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        coeff_eq_zero_of_natDegree_lt hdeg, add_zero]
      exact hc
  have hP_lc : P.leadingCoeff = c := by
    rw [leadingCoeff, hP_deg, hP_coeff, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      coeff_eq_zero_of_natDegree_lt hdeg, add_zero]
  have hP_ne : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hP_lc]; exact hc)
  have hP_erase : P.eraseLead = Q := by
    ext m
    rw [Polynomial.eraseLead_coeff, hP_deg]
    split_ifs with hmk
    · subst hmk; exact (coeff_eq_zero_of_natDegree_lt hdeg).symm
    · rw [hP_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmk h)), zero_add]
  refine ⟨hP_deg, hP_lc, hP_ne, ?_⟩
  rw [Polynomial.signVariations_eq_eraseLead_add_ite hP_ne, hP_erase, hP_lc]

private lemma signVariations_three_alt {c₃ c₂ c₁ : ℝ} {k₃ k₂ k₁ : ℕ} {Q₀ : ℝ[X]}
    (hc₃ : 0 < c₃) (hc₂ : c₂ < 0) (hc₁ : 0 < c₁)
    (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃) (hQ₀_deg : Q₀.natDegree < k₁)
    (hQ₀_lc : Q₀.leadingCoeff < 0) (hQ₀_sv : Q₀.signVariations = 0) :
    (C c₃ * X ^ k₃ + (C c₂ * X ^ k₂ + (C c₁ * X ^ k₁ + Q₀))).signVariations = 3 := by
  obtain ⟨h1_deg, h1_lc, _, h1_sv⟩ := signVariations_C_mul_X_pow_add_aux hc₁.ne' hQ₀_deg
  have h1_sv' : (C c₁ * X ^ k₁ + Q₀).signVariations = 1 := by
    rw [h1_sv, hQ₀_sv, sign_pos hc₁, sign_neg hQ₀_lc]; norm_num
  obtain ⟨h2_deg, h2_lc, _, h2_sv⟩ :=
    signVariations_C_mul_X_pow_add_aux hc₂.ne (h1_deg.trans_lt hk₁₂)
  have h2_sv' : (C c₂ * X ^ k₂ + (C c₁ * X ^ k₁ + Q₀)).signVariations = 2 := by
    rw [h2_sv, h1_sv', h1_lc, sign_pos hc₁, sign_neg hc₂]; norm_num
  obtain ⟨_, _, _, h3_sv⟩ :=
    signVariations_C_mul_X_pow_add_aux hc₃.ne' (h2_deg.trans_lt hk₂₃)
  rw [h3_sv, h2_sv', h2_lc, sign_pos hc₃, sign_neg hc₂]
  norm_num

private lemma nonreal_ge_sub_of_sv {d k : ℕ} {R : ℝ[X]} (hdeg : R.natDegree = d)
    (hne : R ≠ 0) (hsv : R.signVariations ≤ k) (hnonpos : ∀ x ≤ 0, R.eval x < 0) :
    d - k ≤ ((R.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
  have hroots : R.roots.card ≤ k := by
    have htot : R.roots.card = R.roots.countP (0 < ·) := by
      rw [Multiset.countP_eq_card_filter]
      congr 1
      ext r
      by_cases hr : r ∈ R.roots
      · have hr_pos : 0 < r := by
          by_contra hle
          linarith [hnonpos r (not_lt.mp hle), ((mem_roots hne).mp hr).eq_zero]
        simp [Multiset.count_filter_of_pos hr_pos]
      · simp only [Multiset.count_filter]
        split_ifs <;> simp [Multiset.count_eq_zero.mpr hr]
    rw [htot]
    exact (Polynomial.descartes_rule_of_signs R).1.trans hsv
  have hsum := nonreal_card_eq_sub_roots_card hne hdeg
  omega

private lemma realizes_three_zero_of_intervals {d : ℕ} (R : ℝ[X]) (σ : SignPattern d)
    (hdeg : R.natDegree = d) (hlc : 0 < R.leadingCoeff)
    (hsigns : ∀ j : Fin d, R.coeff j.val ≠ 0 →
      decide (0 < R.coeff j.val) = σ.signs j.castSucc)
    (hnr : d - 3 ≤ ((R.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card)
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℝ}
    (hp₁ : 0 < p₁) (hpq₁ : p₁ < q₁) (hq₁p₂ : q₁ ≤ p₂) (hpq₂ : p₂ < q₂)
    (hq₂p₃ : q₂ ≤ p₃) (hpq₃ : p₃ < q₃)
    (h1 : R.eval p₁ * R.eval q₁ < 0) (h2 : R.eval p₂ * R.eval q₂ < 0)
    (h3 : R.eval p₃ * R.eval q₃ < 0) :
    IsRealizable σ 3 0 := by
  let aP : Fin 3 → ℝ := ![p₁, p₂, p₃]
  let bP : Fin 3 → ℝ := ![q₁, q₂, q₃]
  let aN : Fin 0 → ℝ := fun i ↦ i.elim0
  let bN : Fin 0 → ℝ := fun i ↦ i.elim0
  obtain ⟨avec, ha_real, _, _⟩ := exists_realizes_of_intervals R σ hdeg hlc hsigns hnr
    aP bP
    (fun i ↦ by fin_cases i <;> [exact hp₁; exact hp₁.trans (hpq₁.trans_le hq₁p₂);
      exact hp₁.trans (hpq₁.trans_le (hq₁p₂.trans (hpq₂.le.trans hq₂p₃)))])
    (fun i ↦ by fin_cases i <;> [exact hpq₁; exact hpq₂; exact hpq₃])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact Or.inl hq₁p₂
      · exact Or.inl (hq₁p₂.trans (hpq₂.le.trans hq₂p₃))
      · exact Or.inr hq₁p₂
      · exact False.elim (hij rfl)
      · exact Or.inl hq₂p₃
      · exact Or.inr (hq₁p₂.trans (hpq₂.le.trans hq₂p₃))
      · exact Or.inr hq₂p₃
      · exact False.elim (hij rfl))
    (fun i ↦ by fin_cases i <;> [exact h1; exact h2; exact h3])
    aN bN (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i _ _ ↦ i.elim0) (fun i ↦ i.elim0)
  rw [isRealizable_iff]
  exact ⟨avec, ha_real⟩

private lemma neg_pow_add_ratio_pow_sub_nonpos {m p : ℕ} (hp : 0 < p) (hpm : p < m)
    {y : ℝ} (hy : 0 ≤ y) :
    -(y ^ m) + ((m : ℝ) / p) * y ^ p - ((m : ℝ) - p) / p ≤ 0 ∧
      (-(y ^ m) + ((m : ℝ) / p) * y ^ p - ((m : ℝ) - p) / p = 0 ↔ y = 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  let S₁ : ℝ := ∑ i ∈ Finset.range m, y ^ i
  let S₂ : ℝ := ∑ j ∈ Finset.range p, y ^ j
  let S₃ : ℝ := ∑ i ∈ Finset.Ico p m, y ^ i
  have hS₁ : S₁ = S₂ + S₃ := (Finset.sum_range_add_sum_Ico _ hpm.le).symm
  have hg₁ : (y - 1) * S₁ = y ^ m - 1 := by dsimp [S₁]; rw [mul_comm]; exact geom_sum_mul y m
  have hg₂ : (y - 1) * S₂ = y ^ p - 1 := by dsimp [S₂]; rw [mul_comm]; exact geom_sum_mul y p
  let D : ℝ := ∑ i ∈ Finset.Ico p m, ∑ j ∈ Finset.range p, (y - 1) * (y ^ i - y ^ j)
  have hD_eq : D = (p : ℝ) * y ^ m - (m : ℝ) * y ^ p + ((m : ℝ) - p) := by
    have hD1 : D = (y - 1) * ((p : ℝ) * S₃ - ((m : ℝ) - p) * S₂) := by
      dsimp [D, S₃, S₂]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum, Nat.card_Ico, Nat.cast_sub hpm.le]
    have hlin : (p : ℝ) * S₃ - ((m : ℝ) - p) * S₂ = (p : ℝ) * S₁ - (m : ℝ) * S₂ := by
      rw [hS₁]; ring
    rw [hD1, hlin, mul_sub, mul_left_comm (y - 1) (p : ℝ) S₁, hg₁,
      mul_left_comm (y - 1) (m : ℝ) S₂, hg₂]
    ring
  have hterm_nn : ∀ {i j : ℕ}, j < i → 0 ≤ (y - 1) * (y ^ i - y ^ j) := fun {i j} hji ↦ by
    rcases le_total y 1 with hy1 | hy1
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr (pow_le_pow_of_le_one hy hy1 hji.le))
    · exact mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_right₀ hy1 hji.le))
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
    hterm_nn (lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_Ico.mp hi).1)
  have hD_pos_of_ne : y ≠ 1 → 0 < D := fun hne ↦ by
    have hterm_pos : 0 < (y - 1) * (y ^ p - y ^ 0) := by
      rw [pow_zero]
      rcases lt_or_gt_of_ne hne with hy1 | hy1
      · exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (pow_lt_one₀ hy hy1 hp.ne'))
      · exact mul_pos (by linarith) (sub_pos.mpr (one_lt_pow₀ hy1 hp.ne'))
    have hinner : (y - 1) * (y ^ p - y ^ 0) ≤
        ∑ j ∈ Finset.range p, (y - 1) * (y ^ p - y ^ j) :=
      Finset.single_le_sum (fun j hj ↦ hterm_nn (Finset.mem_range.mp hj))
        (Finset.mem_range.mpr hp)
    have hsub_le := hinner.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j ∈ Finset.range p, (y - 1) * (y ^ i - y ^ j))
      (fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        hterm_nn (lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_Ico.mp hi).1))
      (Finset.mem_Ico.mpr ⟨le_rfl, hpm⟩))
    linarith
  have hratio : -(y ^ m) + ((m : ℝ) / p) * y ^ p - ((m : ℝ) - p) / p = -(D / p) := by
    rw [hD_eq]; field_simp [hp_pos.ne']; ring
  rw [hratio]
  refine ⟨neg_nonpos.mpr (div_nonneg hD_nonneg hp_pos.le), ⟨fun heq ↦ by_contra fun hne ↦ ?_, ?_⟩⟩
  · have hpos : 0 < D / p := div_pos (hD_pos_of_ne hne) hp_pos; linarith
  · rintro rfl
    have h0 : ∑ i ∈ Finset.Ico p m, ∑ j ∈ Finset.range p, ((1 : ℝ) - 1) * (1 ^ i - 1 ^ j) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
    dsimp [D]; rw [h0, zero_div, neg_zero]

/-- Realizability of `(D(a, b, c), (1, 0))` (Remark item 2, `disconnect.tex:485`). -/
theorem isRealizable_sigmaD_one_zero {d a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) :
    IsRealizable (sigmaD a b c ha hb hc hd) 1 0 := by
  let σ := sigmaD a b c ha hb hc hd
  have hd_ge5 : 5 ≤ d := by omega
  have hd_odd : Odd d := ⟨a + b + c - 1, by omega⟩
  have h0_f : σ.signs 0 = false := by
    simp [σ, sigmaD_signs, show ¬ 2 * b + 2 * c ≤ 0 by omega, show ¬ 2 * c ≤ 0 by omega]
  let P₀ : ℝ[X] := X ^ d - 1
  have hP₀_coeff : ∀ m : ℕ, P₀.coeff m = (if m = d then 1 else 0) - if m = 0 then 1 else 0 := by
    intro m; simp [P₀, coeff_X_pow, coeff_one]
  have hP₀_deg : P₀.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [hP₀_coeff, show m ≠ d by omega, show m ≠ 0 by omega]
    · simp [hP₀_coeff, show d ≠ 0 by omega]
  have hP₀_lc : 0 < P₀.leadingCoeff := by
    rw [leadingCoeff, hP₀_deg, hP₀_coeff]; simp [show d ≠ 0 by omega]
  have hP₀_ne : P₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hP₀_lc.ne'
  have hP₀_signs : ∀ j : Fin d, P₀.coeff j.val ≠ 0 →
      decide (0 < P₀.coeff j.val) = σ.signs j.castSucc := fun j hj ↦ by
    rw [hP₀_coeff] at hj ⊢; simp only [j.2.ne, ↓reduceIte, zero_sub] at hj ⊢
    by_cases hj0 : j.val = 0
    · rw [show j.castSucc = 0 from Fin.ext hj0, h0_f, hj0]; simp
    · simp [hj0] at hj
  have hP₀_sv : P₀.signVariations = 1 := by
    rw [show P₀ = C (1 : ℝ) * X ^ d + C (-1 : ℝ) by simp [P₀, sub_eq_add_neg]]
    refine (signVariations_C_mul_X_pow_add_aux one_ne_zero
      (by rw [natDegree_C]; omega)).2.2.2.trans ?_
    have h1 : (C (-1 : ℝ)).signVariations = 0 := by
      rw [← monomial_zero_left, Polynomial.signVariations_monomial]
    rw [h1, leadingCoeff_C, sign_one, sign_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
  have hP₀_nonpos : ∀ x ≤ 0, P₀.eval x < 0 := fun x hx ↦ by
    simp only [P₀, eval_sub, eval_pow, eval_X, eval_one]
    have hxd : x ^ d ≤ 0 := by
      rw [← neg_neg x, hd_odd.neg_pow]; exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr hx) d)
    linarith
  have hnr := nonreal_ge_sub_of_sv hP₀_deg hP₀_ne hP₀_sv.le hP₀_nonpos
  have hhalf : P₀.eval (1 / 2) < 0 := by
    simp only [P₀, eval_sub, eval_pow, eval_X, eval_one]
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : d ≠ 0)]
  have htwo : 0 < P₀.eval 2 := by
    simp only [P₀, eval_sub, eval_pow, eval_X, eval_one]
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : d ≠ 0)]
  obtain ⟨avec, ha_real, _, _⟩ := exists_realizes_of_intervals P₀ σ hP₀_deg hP₀_lc hP₀_signs hnr
    ![1 / 2] ![2] (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact False.elim (hij rfl))
    (fun i ↦ by fin_cases i; exact mul_neg_of_neg_of_pos hhalf htwo)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i _ _ ↦ i.elim0) (fun i ↦ i.elim0)
  exact isRealizable_iff.mpr ⟨avec, ha_real⟩

private lemma fiveTermAlt_deg_lc_signs {d k₃ k₂ k₁ : ℕ} {σ : SignPattern d} {P : ℝ[X]}
    {c_d c₃ c₂ c₁ c₀ : ℝ}
    (hc_d : 0 < c_d) (hc₃ : 0 < c₃) (hc₂ : 0 < c₂) (hc₁ : 0 ≤ c₁) (hc₀ : 0 < c₀)
    (hk₁₂ : k₁ < k₂) (hk₂₃ : k₂ < k₃) (hk₃d : k₃ < d)
    (h0 : σ.signs 0 = false)
    (hk₃_f : σ.signs ⟨k₃, by omega⟩ = false)
    (hk₂_t : σ.signs ⟨k₂, by omega⟩ = true)
    (hk₁_f : 0 < c₁ → σ.signs ⟨k₁, by omega⟩ = false)
    (hcoeff : ∀ m : ℕ, P.coeff m =
      (if m = d then c_d else 0) - (if m = k₃ then c₃ else 0) +
        (if m = k₂ then c₂ else 0) - (if m = k₁ then c₁ else 0) -
        (if m = 0 then c₀ else 0)) :
    P.natDegree = d ∧ 0 < P.leadingCoeff ∧
      ∀ j : Fin d, P.coeff j.val ≠ 0 → decide (0 < P.coeff j.val) = σ.signs j.castSucc := by
  have hdeg : P.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [hcoeff, show m ≠ d by omega, show m ≠ k₃ by omega,
        show m ≠ k₂ by omega, show m ≠ k₁ by omega, show m ≠ 0 by omega]
    · simp [hcoeff, show d ≠ k₃ by omega, show d ≠ k₂ by omega,
        show d ≠ k₁ by omega, show d ≠ 0 by omega, hc_d.ne']
  have hlc : 0 < P.leadingCoeff := by
    rw [leadingCoeff, hdeg, hcoeff]
    simp [show d ≠ k₃ by omega, show d ≠ k₂ by omega,
      show d ≠ k₁ by omega, show d ≠ 0 by omega, hc_d]
  refine ⟨hdeg, hlc, fun j hj_ne ↦ ?_⟩
  by_cases hj3 : j.val = k₃
  · have hneg : P.coeff j.val < 0 := by
      rw [hcoeff, hj3]
      simp [show k₃ ≠ d by omega, show k₃ ≠ k₂ by omega, show k₃ ≠ k₁ by omega,
        show k₃ ≠ 0 by omega]
      linarith
    rw [show j.castSucc = ⟨k₃, by omega⟩ from Fin.ext hj3, hk₃_f,
      decide_eq_false (not_lt.mpr hneg.le)]
  · by_cases hj2 : j.val = k₂
    · have hpos : 0 < P.coeff j.val := by
        rw [hcoeff, hj2]
        simp [show k₂ ≠ d by omega, show k₂ ≠ k₃ by omega, show k₂ ≠ k₁ by omega,
          show k₂ ≠ 0 by omega]
        linarith
      rw [show j.castSucc = ⟨k₂, by omega⟩ from Fin.ext hj2, hk₂_t, decide_eq_true hpos]
    · by_cases hj0 : j.val = 0
      · have hneg : P.coeff j.val < 0 := by
          rw [hcoeff, hj0]
          simp [show (0 : ℕ) ≠ d by omega, show (0 : ℕ) ≠ k₃ by omega,
            show (0 : ℕ) ≠ k₂ by omega]
          split_ifs <;> linarith
        rw [show j.castSucc = 0 from Fin.ext hj0, h0, decide_eq_false (not_lt.mpr hneg.le)]
      · by_cases hj1 : j.val = k₁
        · have hc₁_pos : 0 < c₁ := by
            by_contra hle
            have hc₁0 : c₁ = 0 := by linarith
            apply hj_ne; rw [hcoeff, hj1]
            simp [hc₁0, show k₁ ≠ d by omega, show k₁ ≠ k₃ by omega,
              show k₁ ≠ k₂ by omega, show k₁ ≠ 0 by omega]
          have hneg : P.coeff j.val < 0 := by
            rw [hcoeff, hj1]
            simp [show k₁ ≠ d by omega, show k₁ ≠ k₃ by omega, show k₁ ≠ k₂ by omega,
              show k₁ ≠ 0 by omega]
            linarith
          rw [show j.castSucc = ⟨k₁, by omega⟩ from Fin.ext hj1, hk₁_f hc₁_pos,
            decide_eq_false (not_lt.mpr hneg.le)]
        · exfalso; apply hj_ne; rw [hcoeff]
          simp [j.2.ne, hj3, hj2, hj1, hj0]

/-! ### Theorem 4 (`\label{tmD}`): Cases 1–4 -/

private lemma compat_three_zero {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 3 0) :
    Odd d ∧ 3 ≤ d ∧ σ.signs 0 = false ∧ 3 ≤ σ.signChanges := by
  rw [isCompatible_iff] at hcompat
  rcases hcompat with ⟨hpos_le, hpos_even, _, hneg_even⟩
  have hcp := σ.signChanges_add_signPreservations
  have hodd_c : Odd σ.signChanges := by
    rw [Nat.even_sub hpos_le] at hpos_even
    by_cases hc : Even σ.signChanges
    · exact absurd (hpos_even.mp hc) (by decide)
    · exact Nat.not_even_iff_odd.mp hc
  have hev_p : Even σ.signPreservations := by simpa using hneg_even
  have hodd_d : Odd d := by rw [← hcp]; exact hodd_c.add_even hev_p
  have h0 : σ.signs 0 = false := by
    by_contra ht
    have h0t : σ.signs 0 = true := Bool.eq_true_of_not_eq_false ht
    exact (Nat.not_even_iff_odd.mpr hodd_c) ((even_signChanges_iff_signs_zero σ).mpr h0t)
  exact ⟨hodd_d, by linarith, h0, hpos_le⟩

private lemma theorem4_case1 {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = false) (m p : ℕ) (hp : 0 < p) (hpm : p < m) (hmd : 2 * m < d)
    (hm_f : σ.signs ⟨2 * m, by omega⟩ = false) (hp_t : σ.signs ⟨2 * p, by omega⟩ = true) :
    IsRealizable σ 3 0 := by
  let A : ℝ := (m : ℝ) / p
  let B : ℝ := ((m : ℝ) - p) / p
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hpm' : (p : ℝ) < m := by exact_mod_cast hpm
  have hA : 0 < A := div_pos (by exact_mod_cast (hp.trans hpm)) hp_pos
  have hB : 0 < B := div_pos (by linarith) hp_pos
  let P₃ : ℝ[X] := -X ^ (2 * m) + C A * X ^ (2 * p) - C B
  have hP₃_nonpos : ∀ x : ℝ, P₃.eval x ≤ 0 ∧ (P₃.eval x = 0 ↔ x ^ 2 = 1) := fun x ↦ by
    have hev : P₃.eval x = -((x ^ 2) ^ m) + ((m : ℝ) / p) * (x ^ 2) ^ p - ((m : ℝ) - p) / p := by
      simp only [P₃, eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_pow, eval_X, A, B]
      rw [← pow_mul', ← pow_mul']; ring
    rw [hev]
    exact neg_pow_add_ratio_pow_sub_nonpos hp hpm (sq_nonneg x)
  have hP₃_half : P₃.eval (1 / 2) < 0 := lt_of_le_of_ne (hP₃_nonpos (1 / 2)).1 fun h ↦ by
    have := (hP₃_nonpos (1 / 2)).2.mp h; norm_num at this
  have hP₃_1 : P₃.eval 1 = 0 := (hP₃_nonpos 1).2.mpr (by norm_num)
  have hP₃_2 : P₃.eval 2 < 0 := lt_of_le_of_ne (hP₃_nonpos 2).1 fun h ↦ by
    have := (hP₃_nonpos 2).2.mp h; norm_num at this
  have hneg_half : 0 < -P₃.eval (1 / 2) := neg_pos.mpr hP₃_half
  have hneg_2 : 0 < -P₃.eval 2 := neg_pos.mpr hP₃_2
  let ε : ℝ := min (-P₃.eval (1 / 2)) (-P₃.eval 2) / (2 * (2 : ℝ) ^ d)
  have hε_pos : 0 < ε := by positivity
  have hε2 : ε * (2 : ℝ) ^ d = min (-P₃.eval (1 / 2)) (-P₃.eval 2) / 2 := by
    dsimp [ε]; field_simp
  let R : ℝ[X] := C ε * X ^ d + P₃
  have hR_coeff : ∀ k : ℕ, R.coeff k =
      (if k = d then ε else 0) - (if k = 2 * m then 1 else 0) +
        (if k = 2 * p then A else 0) - (if k = 0 then (0 : ℝ) else 0) -
        (if k = 0 then B else 0) := fun k ↦ by
    simp only [R, P₃, coeff_add, coeff_sub, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_C,
      mul_ite, mul_one, mul_zero, ite_self, sub_zero]
    ring
  obtain ⟨hR_deg, hR_lc, hR_signs⟩ := fiveTermAlt_deg_lc_signs hε_pos one_pos hA le_rfl hB
    (by omega : 0 < 2 * p) (by omega : 2 * p < 2 * m) hmd h0 hm_f hp_t
    (fun h ↦ False.elim (lt_irrefl 0 h)) hR_coeff
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hR_lc.ne'
  have hR_sv : R.signVariations = 3 := by
    have hR_eq : R = C ε * X ^ d + (C (-1 : ℝ) * X ^ (2 * m) +
        (C A * X ^ (2 * p) + C (-B))) := by
      dsimp [R, P₃]; simp only [map_neg, map_one]; ring
    rw [hR_eq]
    refine signVariations_three_alt hε_pos (by norm_num : (-1 : ℝ) < 0) hA (by omega) hmd
      (by rw [natDegree_C]; omega) (by rw [leadingCoeff_C]; linarith) ?_
    rw [← monomial_zero_left, Polynomial.signVariations_monomial]
  have hR_nonpos : ∀ x ≤ 0, R.eval x < 0 := fun x hx ↦ by
    simp only [R, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rcases eq_or_lt_of_le hx with rfl | hx_neg
    · rw [zero_pow (by omega : d ≠ 0), mul_zero, zero_add]
      simp [P₃, zero_pow (by omega : 2 * m ≠ 0), zero_pow (by omega : 2 * p ≠ 0), hB]
    · have hxd : x ^ d < 0 := by
        rw [← neg_neg x, hd.neg_pow]; exact neg_lt_zero.mpr (pow_pos (neg_pos.mpr hx_neg) d)
      have h1 : ε * x ^ d < 0 := mul_neg_of_pos_of_neg hε_pos hxd
      linarith [(hP₃_nonpos x).1]
  have hnr := nonreal_ge_sub_of_sv hR_deg hR_ne hR_sv.le hR_nonpos
  have hR_half : R.eval (1 / 2) < 0 := by
    simp only [R, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hpow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 2) d) hε_pos.le
    linarith [min_le_left (-P₃.eval (1 / 2)) (-P₃.eval 2)]
  have hR_1 : 0 < R.eval 1 := by simp [R, hP₃_1, hε_pos]
  have hR_2 : R.eval 2 < 0 := by
    simp only [R, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith [min_le_right (-P₃.eval (1 / 2)) (-P₃.eval 2)]
  let M : ℝ := max 3 ((2 + B) / ε)
  have hM2 : 2 < M := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)
  have hR_M : 0 < R.eval M := by
    simp only [R, P₃, eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_pow, eval_X]
    have hMd : M ^ d = M * M ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have hMm : M ^ (2 * m) ≤ M ^ (d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hdm1 : (1 : ℝ) ≤ M ^ (d - 1) := one_le_pow₀ (by linarith)
    have hdm1_pos : (0 : ℝ) < M ^ (d - 1) := by linarith
    have hεM : 2 + B ≤ ε * M := by
      have := (div_le_iff₀ hε_pos).mp (le_max_right (3 : ℝ) ((2 + B) / ε))
      linarith
    have hbig : (2 + B) * M ^ (d - 1) ≤ ε * M ^ d := by
      rw [hMd, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hεM hdm1_pos.le
    have hB_le : B ≤ B * M ^ (d - 1) := le_mul_of_one_le_right hB.le hdm1
    have hApow : 0 ≤ A * M ^ (2 * p) := mul_nonneg hA.le (pow_nonneg (by linarith) _)
    linarith
  exact realizes_three_zero_of_intervals R σ hR_deg hR_lc hR_signs hnr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
    (by norm_num : (1 : ℝ) < 2) le_rfl hM2
    (mul_neg_of_neg_of_pos hR_half hR_1) (mul_neg_of_pos_of_neg hR_1 hR_2)
    (mul_neg_of_neg_of_pos hR_2 hR_M)

private lemma theorem4_case2 {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = false) (ν μ θ : ℕ) (hθμ : 2 * θ < 2 * μ - 1)
    (hμν : 2 * μ - 1 < 2 * ν) (hνd : 2 * ν < d) (hμ1 : 1 ≤ μ)
    (hν_f : σ.signs ⟨2 * ν, by omega⟩ = false)
    (hμ_t : σ.signs ⟨2 * μ - 1, by omega⟩ = true)
    (hθ_f : σ.signs ⟨2 * θ, by omega⟩ = false) :
    IsRealizable σ 3 0 := by
  have h2θ_2μ : (2 : ℝ) ^ (2 * θ) < (2 : ℝ) ^ (2 * μ - 1) := pow_lt_pow_right₀ (by norm_num) hθμ
  have h2μ_2ν : (2 : ℝ) ^ (2 * μ - 1) < (2 : ℝ) ^ (2 * ν) := pow_lt_pow_right₀ (by norm_num) hμν
  let D₀ : ℝ := ((2 : ℝ) ^ (2 * ν) - (2 : ℝ) ^ (2 * μ - 1)) /
    ((2 : ℝ) ^ (2 * μ - 1) - (2 : ℝ) ^ (2 * θ))
  let C₀ : ℝ := D₀ + 1
  have hD₀ : 0 < D₀ := div_pos (by linarith) (by linarith)
  have hC₀ : 0 < C₀ := by linarith
  let P₅ : ℝ[X] := -X ^ (2 * ν) + C C₀ * X ^ (2 * μ - 1) - C D₀ * X ^ (2 * θ)
  have hP₅_coeff : ∀ k : ℕ, P₅.coeff k =
      -(if k = 2 * ν then 1 else 0) + (if k = 2 * μ - 1 then C₀ else 0) -
        (if k = 2 * θ then D₀ else 0) := by
    intro k
    simp only [P₅, coeff_sub, coeff_add, coeff_neg, coeff_X_pow, coeff_C_mul,
      mul_ite, mul_one, mul_zero]
  have hP₅_deg : P₅.natDegree = 2 * ν := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · simp [hP₅_coeff, show k ≠ 2 * ν by omega, show k ≠ 2 * μ - 1 by omega,
        show k ≠ 2 * θ by omega]
    · simp [hP₅_coeff, show 2 * ν ≠ 2 * μ - 1 by omega, show 2 * ν ≠ 2 * θ by omega]
  have hP₅_lc : P₅.leadingCoeff = -1 := by
    rw [leadingCoeff, hP₅_deg, hP₅_coeff]
    simp [show 2 * ν ≠ 2 * μ - 1 by omega, show 2 * ν ≠ 2 * θ by omega]
  have hP₅_ne : P₅ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hP₅_lc]; norm_num)
  have hP₅_1 : P₅.eval 1 = 0 := by
    simp only [P₅, eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_pow, eval_X, one_pow,
      mul_one, C₀]
    ring
  have hP₅_2 : P₅.eval 2 = 0 := by
    simp only [P₅, eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_pow, eval_X, C₀, D₀]
    field_simp [sub_ne_zero.mpr h2θ_2μ.ne']
    ring
  have hP₅_sv : P₅.signVariations = 2 := by
    let Q₁ : ℝ[X] := C C₀ * X ^ (2 * μ - 1) + C (-D₀) * X ^ (2 * θ)
    have hterm_deg : (C (-D₀) * X ^ (2 * θ)).natDegree = 2 * θ := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial,
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((neg_ne_zero.mpr hD₀.ne') h))]
    have hterm_lc : (C (-D₀) * X ^ (2 * θ)).leadingCoeff = -D₀ := by
      rw [C_mul_X_pow_eq_monomial, leadingCoeff_monomial]
    have hterm_sv : (C (-D₀) * X ^ (2 * θ)).signVariations = 0 := by
      rw [C_mul_X_pow_eq_monomial, Polynomial.signVariations_monomial]
    obtain ⟨hQ₁_deg, hQ₁_lc, _, hQ₁_sv⟩ :=
      signVariations_C_mul_X_pow_add_aux hC₀.ne' (by rw [hterm_deg]; omega)
    have hQ₁_sv' : Q₁.signVariations = 1 := by
      dsimp [Q₁]; rw [hQ₁_sv, hterm_sv, hterm_lc, sign_pos hC₀, sign_neg (neg_lt_zero.mpr hD₀)]
      norm_num
    have hP₅_eq : P₅ = C (-1 : ℝ) * X ^ (2 * ν) + Q₁ := by
      dsimp [P₅, Q₁]; simp only [map_neg, map_one]; ring
    obtain ⟨_, _, _, hsv⟩ := signVariations_C_mul_X_pow_add_aux (neg_ne_zero.mpr one_ne_zero)
      (hQ₁_deg.trans_lt (by omega))
    rw [hP₅_eq, hsv, hQ₁_sv', hQ₁_lc, sign_pos hC₀, sign_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  have hP₅_pos_roots_set : P₅.roots.filter (0 < ·) = ({1, 2} : Multiset ℝ) := by
    let T : Multiset ℝ := {1, 2}
    have hpair : T ≤ P₅.roots.filter (0 < ·) := by
      rw [Multiset.le_iff_count]; intro r
      by_cases hr : r ∈ T
      · have hnodup : T.Nodup := Multiset.nodup_cons.mpr ⟨by simp, Multiset.nodup_singleton 2⟩
        rw [Multiset.count_eq_one_of_mem hnodup hr]
        rcases Multiset.mem_cons.mp hr with rfl | hr2
        · rw [Multiset.count_filter_of_pos zero_lt_one]
          exact Multiset.one_le_count_iff_mem.mpr ((mem_roots hP₅_ne).mpr hP₅_1)
        · rw [Multiset.mem_singleton.mp hr2, Multiset.count_filter_of_pos (by norm_num)]
          exact Multiset.one_le_count_iff_mem.mpr ((mem_roots hP₅_ne).mpr hP₅_2)
      · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
    have hcard_le : (P₅.roots.filter (0 < ·)).card ≤ T.card := by
      rw [show T.card = 2 by simp [T], ← Multiset.countP_eq_card_filter]
      exact (Polynomial.descartes_rule_of_signs P₅).1.trans hP₅_sv.le
    exact (Multiset.eq_of_le_of_card_le hpair hcard_le).symm
  have hP₅_no_other_pos : ∀ x : ℝ, 0 < x → x ≠ 1 → x ≠ 2 → P₅.eval x ≠ 0 := by
    intro x hx hx1 hx2 hev
    have hmem : x ∈ P₅.roots.filter (0 < ·) :=
      Multiset.mem_filter.mpr ⟨(mem_roots hP₅_ne).mpr hev, hx⟩
    rw [hP₅_pos_roots_set] at hmem; simp [hx1, hx2] at hmem
  have hP₅_mult1 : P₅.rootMultiplicity 1 ≤ 1 := by
    rw [← count_roots, ← Multiset.count_filter_of_pos (a := (1 : ℝ)) zero_lt_one,
      hP₅_pos_roots_set]
    simp [show (1 : ℝ) ≠ 2 by norm_num]
  have hP₅_mult2 : P₅.rootMultiplicity 2 ≤ 1 := by
    rw [← count_roots, ← Multiset.count_filter_of_pos (a := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2),
      hP₅_pos_roots_set]
    simp [show (2 : ℝ) ≠ 1 by norm_num]
  have hsame_sign : ∀ {a b : ℝ}, 0 < a → a < b → (1 ≤ a ∨ b ≤ 1) → (2 ≤ a ∨ b ≤ 2) →
      P₅.eval a ≠ 0 → P₅.eval b ≠ 0 → 0 < P₅.eval a * P₅.eval b := by
    intro a b ha hab h1 h2 hfa hfb
    by_contra hle
    have hmul : P₅.eval a * P₅.eval b < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hfa hfb)
    obtain ⟨r, hr_mem, hr_ev⟩ := exists_root_Ioo_of_mul_neg P₅ hab hmul
    exact hP₅_no_other_pos r (ha.trans hr_mem.1)
      (fun h ↦ by rcases h1 with h1 | h1 <;> linarith [hr_mem.1, hr_mem.2])
      (fun h ↦ by rcases h2 with h2 | h2 <;> linarith [hr_mem.1, hr_mem.2]) hr_ev
  let M₀ : ℝ := max 4 (C₀ + 1)
  have hM₀_gt3 : 3 < M₀ := lt_of_lt_of_le (by norm_num : (3 : ℝ) < 4) (le_max_left _ _)
  have hM₀_neg : P₅.eval M₀ < 0 := by
    simp only [P₅, eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_pow, eval_X]
    have hM₀1 : 1 ≤ M₀ := by linarith
    have hpow1 : M₀ ^ (2 * ν) = M₀ * M₀ ^ (2 * ν - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpow2 : M₀ ^ (2 * μ - 1) ≤ M₀ ^ (2 * ν - 1) := pow_le_pow_right₀ hM₀1 (by omega)
    have hmul1 : (C₀ + 1) * M₀ ^ (2 * μ - 1) ≤ M₀ ^ (2 * ν) := by
      rw [hpow1]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left hpow2 (by linarith))
    have hpos1 : 0 < M₀ ^ (2 * μ - 1) := pow_pos (by linarith) _
    have hpos2 : 0 ≤ D₀ * M₀ ^ (2 * θ) := mul_nonneg hD₀.le (pow_nonneg (by linarith) _)
    linarith
  have hP₅_3 : P₅.eval 3 < 0 := by
    have hmul := hsame_sign (by norm_num : (0 : ℝ) < 3) hM₀_gt3 (Or.inl (by norm_num))
      (Or.inl (by norm_num)) (hP₅_no_other_pos 3 (by norm_num) (by norm_num) (by norm_num))
      hM₀_neg.ne
    nlinarith
  obtain ⟨r₂, hr₂_pos, hr₂_lt, hr₂_mul⟩ :=
    simple_root_sign_change hP₅_ne hP₅_2 hP₅_mult2 (by norm_num : (0 : ℝ) < 1 / 4)
  have hr₂_left : 0 < P₅.eval (2 - r₂) := by
    have hmul := hsame_sign (by linarith : (0 : ℝ) < 2 + r₂) (by linarith : 2 + r₂ < 3)
      (Or.inl (by linarith)) (Or.inl (by linarith))
      (hP₅_no_other_pos _ (by linarith) (by linarith) (by linarith)) hP₅_3.ne
    have hright : P₅.eval (2 + r₂) < 0 := by nlinarith
    nlinarith
  have hP₅_32 : 0 < P₅.eval (3 / 2) := by
    have hmul := hsame_sign (by norm_num : (0 : ℝ) < 3 / 2) (by linarith : (3 / 2 : ℝ) < 2 - r₂)
      (Or.inl (by norm_num)) (Or.inr (by linarith))
      (hP₅_no_other_pos _ (by norm_num) (by norm_num) (by norm_num)) hr₂_left.ne'
    nlinarith
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_mul⟩ :=
    simple_root_sign_change hP₅_ne hP₅_1 hP₅_mult1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hr₁_left : P₅.eval (1 - r₁) < 0 := by
    have hmul := hsame_sign (by linarith : (0 : ℝ) < 1 + r₁) (by linarith : 1 + r₁ < 3 / 2)
      (Or.inl (by linarith)) (Or.inr (by linarith))
      (hP₅_no_other_pos _ (by linarith) (by linarith) (by linarith)) hP₅_32.ne'
    have hright : 0 < P₅.eval (1 + r₁) := by nlinarith
    nlinarith
  have hP₅_half : P₅.eval (1 / 2) < 0 := by
    have hmul := hsame_sign (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) < 1 - r₁)
      (Or.inr (by linarith)) (Or.inr (by linarith))
      (hP₅_no_other_pos _ (by norm_num) (by norm_num) (by norm_num)) hr₁_left.ne
    nlinarith
  have hP₅_nonpos : ∀ x ≤ 0, P₅.eval x ≤ 0 := fun x hx ↦ by
    simp only [P₅, eval_sub, eval_add, eval_neg, eval_mul, eval_C, eval_pow, eval_X]
    have h1 : 0 ≤ x ^ (2 * ν) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) ν
    have h2 : x ^ (2 * μ - 1) ≤ 0 := by
      rw [← neg_neg x, Odd.neg_pow ⟨μ - 1, by omega⟩]
      exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr hx) _)
    have h3 : 0 ≤ x ^ (2 * θ) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) θ
    have hC2 : C₀ * x ^ (2 * μ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC₀.le h2
    have hD3 : 0 ≤ D₀ * x ^ (2 * θ) := mul_nonneg hD₀.le h3
    linarith
  have hneg_half : 0 < -P₅.eval (1 / 2) := neg_pos.mpr hP₅_half
  have hneg_3 : 0 < -P₅.eval 3 := neg_pos.mpr hP₅_3
  let ε : ℝ := min (-P₅.eval (1 / 2)) (-P₅.eval 3) / (2 * (3 : ℝ) ^ d)
  have hε_pos : 0 < ε := by positivity
  have hε3 : ε * (3 : ℝ) ^ d = min (-P₅.eval (1 / 2)) (-P₅.eval 3) / 2 := by
    dsimp [ε]; field_simp
  let Q₀ : ℝ[X] := C ε * X ^ d + P₅
  have hQ₀_half : Q₀.eval (1 / 2) < 0 := by
    simp only [Q₀, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hpow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 3) d) hε_pos.le
    linarith [min_le_left (-P₅.eval (1 / 2)) (-P₅.eval 3)]
  have hQ₀_32 : 0 < Q₀.eval (3 / 2) := by
    simp only [Q₀, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hpow : (0 : ℝ) < ε * (3 / 2 : ℝ) ^ d := by positivity
    linarith
  have hQ₀_3 : Q₀.eval 3 < 0 := by
    simp only [Q₀, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith [min_le_right (-P₅.eval (1 / 2)) (-P₅.eval 3)]
  let M : ℝ := max 4 ((2 + C₀ + D₀) / ε)
  have hM3 : 3 < M := lt_of_lt_of_le (by norm_num : (3 : ℝ) < 4) (le_max_left _ _)
  have hQ₀_M : 0 < Q₀.eval M := by
    simp only [Q₀, P₅, eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_pow, eval_X]
    have hMd : M ^ d = M * M ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have hM1 : 1 ≤ M := by linarith
    have hMν : M ^ (2 * ν) ≤ M ^ (d - 1) := pow_le_pow_right₀ hM1 (by omega)
    have hMθ : D₀ * M ^ (2 * θ) ≤ D₀ * M ^ (d - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hD₀.le
    have hdm1 : (0 : ℝ) < M ^ (d - 1) := pow_pos (by linarith) _
    have hεM : 2 + C₀ + D₀ ≤ ε * M := by
      have := (div_le_iff₀ hε_pos).mp (le_max_right (4 : ℝ) ((2 + C₀ + D₀) / ε))
      linarith
    have hbig : (2 + C₀ + D₀) * M ^ (d - 1) ≤ ε * M ^ d := by
      rw [hMd, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hεM hdm1.le
    have hstrict : (1 + D₀) * M ^ (d - 1) < (2 + C₀ + D₀) * M ^ (d - 1) :=
      mul_lt_mul_of_pos_right (by linarith) hdm1
    have hCpow : 0 ≤ C₀ * M ^ (2 * μ - 1) := mul_nonneg hC₀.le (pow_nonneg (by linarith) _)
    linarith
  have hq1 : 0 < -Q₀.eval (1 / 2) := neg_pos.mpr hQ₀_half
  have hq3 : 0 < -Q₀.eval 3 := neg_pos.mpr hQ₀_3
  let δ₀ : ℝ :=
    min (-Q₀.eval (1 / 2)) (min (Q₀.eval (3 / 2)) (min (-Q₀.eval 3) (Q₀.eval M))) / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  let R : ℝ[X] := Q₀ - C δ₀
  have hR_coeff : ∀ k : ℕ, R.coeff k =
      (if k = d then ε else 0) - (if k = 2 * ν then 1 else 0) +
        (if k = 2 * μ - 1 then C₀ else 0) - (if k = 2 * θ then D₀ else 0) -
        (if k = 0 then δ₀ else 0) := fun k ↦ by
    simp only [R, Q₀, P₅, coeff_sub, coeff_add, coeff_neg, coeff_C_mul, coeff_X_pow, coeff_C,
      mul_ite, mul_one, mul_zero]
    ring
  obtain ⟨hR_deg, hR_lc, hR_signs⟩ := fiveTermAlt_deg_lc_signs hε_pos one_pos hC₀ hD₀.le hδ₀_pos
    hθμ hμν hνd h0 hν_f hμ_t (fun _ ↦ hθ_f) hR_coeff
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hR_lc.ne'
  have hR_sv : R.signVariations = 3 := by
    let Qbot : ℝ[X] := C (-D₀) * X ^ (2 * θ) + C (-δ₀)
    have hR_eq : R = C ε * X ^ d + (C (-1 : ℝ) * X ^ (2 * ν) +
        (C C₀ * X ^ (2 * μ - 1) + Qbot)) := by
      dsimp [R, Q₀, P₅, Qbot]; simp only [map_neg, map_one]; ring
    have hQbot_spec : Qbot.natDegree < 2 * μ - 1 ∧
        Qbot.leadingCoeff < 0 ∧ Qbot.signVariations = 0 := by
      by_cases hθ0 : θ = 0
      · have hQbot_eq : Qbot = C (-D₀ - δ₀) := by
          dsimp [Qbot]; rw [hθ0, pow_zero, mul_one, ← C_add, ← sub_eq_add_neg]
        rw [hQbot_eq]
        refine ⟨by rw [natDegree_C]; omega, by rw [leadingCoeff_C]; linarith, ?_⟩
        rw [← monomial_zero_left, Polynomial.signVariations_monomial]
      · obtain ⟨hdg, hlc', _, hsv'⟩ :=
          signVariations_C_mul_X_pow_add_aux (k := 2 * θ) (Q := C (-δ₀))
            (neg_ne_zero.mpr hD₀.ne') (by rw [natDegree_C]; omega)
        have hCδ_sv : (C (-δ₀)).signVariations = 0 := by
          rw [← monomial_zero_left, Polynomial.signVariations_monomial]
        have hsv0 : Qbot.signVariations = 0 := by
          dsimp [Qbot] at hdg hlc' hsv' ⊢
          rw [hsv', hCδ_sv, leadingCoeff_C, sign_neg (neg_lt_zero.mpr hD₀),
            sign_neg (neg_lt_zero.mpr hδ₀_pos)]
          norm_num
        exact ⟨hdg.trans_lt (by omega), by rw [hlc']; linarith, hsv0⟩
    rw [hR_eq]
    exact signVariations_three_alt hε_pos (by norm_num : (-1 : ℝ) < 0) hC₀ hμν hνd
      hQbot_spec.1 hQbot_spec.2.1 hQbot_spec.2.2
  have hR_nonpos : ∀ x ≤ 0, R.eval x < 0 := fun x hx ↦ by
    simp only [R, Q₀, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hxd : x ^ d ≤ 0 := by
      rw [← neg_neg x, hd.neg_pow]; exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr hx) d)
    have hP := hP₅_nonpos x hx
    have hεx : ε * x ^ d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hxd
    linarith
  have hnr := nonreal_ge_sub_of_sv hR_deg hR_ne hR_sv.le hR_nonpos
  have hR_half : R.eval (1 / 2) < 0 := by simp [R]; linarith
  have hR_32 : 0 < R.eval (3 / 2) := by
    have h1 : δ₀ ≤ Q₀.eval (3 / 2) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    simp [R]; linarith
  have hR_3 : R.eval 3 < 0 := by simp [R]; linarith
  have hR_M : 0 < R.eval M := by
    have h1 : δ₀ ≤ Q₀.eval M / 2 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    simp [R]; linarith
  exact realizes_three_zero_of_intervals R σ hR_deg hR_lc hR_signs hnr
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 2) le_rfl
    (by norm_num : (3 / 2 : ℝ) < 3) le_rfl hM3
    (mul_neg_of_neg_of_pos hR_half hR_32) (mul_neg_of_pos_of_neg hR_32 hR_3)
    (mul_neg_of_neg_of_pos hR_3 hR_M)

private lemma theorem4_case3 {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d) {σ : SignPattern d}
    (h0 : σ.signs 0 = false) (u v : ℕ) (hv : 0 < v) (hvu : v < u) (hud : 2 * u - 1 < d)
    (hu_f : σ.signs ⟨2 * u - 1, by omega⟩ = false)
    (hv_t : σ.signs ⟨2 * v - 1, by omega⟩ = true) :
    IsRealizable σ 3 0 := by
  obtain ⟨n, hn⟩ := hd
  let m₁ : ℕ := n + 1 - v
  let p₁ : ℕ := u - v
  have hp₁ : 0 < p₁ := by omega
  have hp₁m₁ : p₁ < m₁ := by omega
  have hm₁_eq : 2 * m₁ = d - (2 * v - 1) := by omega
  have hp₁_eq : 2 * p₁ = (2 * u - 1) - (2 * v - 1) := by omega
  let F : ℝ := ((d : ℝ) - (2 * u - 1)) / (2 * ((u : ℝ) - v))
  let E : ℝ := F + 1
  have huv_pos : (0 : ℝ) < (u : ℝ) - v := by
    have : (v : ℝ) < u := by exact_mod_cast hvu
    linarith
  have hF : 0 < F := by
    have h2u : 2 * (u : ℝ) - 1 < d := by
      have hcast : ((2 * u - 1 : ℕ) : ℝ) < d := by exact_mod_cast hud
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * u), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      exact hcast
    exact div_pos (by linarith) (by linarith)
  have hE : 0 < E := by linarith
  have hE_eq : E = (m₁ : ℝ) / p₁ := by
    have hmv : (m₁ : ℝ) + v = n + 1 := by exact_mod_cast (by omega : m₁ + v = n + 1)
    have hd' : (d : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
    have hpu : (p₁ : ℝ) + v = u := by exact_mod_cast (by omega : p₁ + v = u)
    have h1 : (m₁ : ℝ) = ((d : ℝ) + 1) / 2 - v := by linarith
    have h2 : (p₁ : ℝ) = (u : ℝ) - v := by linarith
    dsimp [E, F]; rw [h1, h2]; field_simp [huv_pos.ne']; ring
  have hF_eq : F = ((m₁ : ℝ) - p₁) / p₁ := by
    have hp₁_ne : (p₁ : ℝ) ≠ 0 := by exact_mod_cast hp₁.ne'
    rw [show F = E - 1 by simp [E], hE_eq]; field_simp [hp₁_ne]
  let P₇ : ℝ[X] := X ^ d - C E * X ^ (2 * u - 1) + C F * X ^ (2 * v - 1)
  have hP₇_fac : ∀ x : ℝ, P₇.eval x =
      x ^ (2 * v - 1) * ((x ^ 2) ^ m₁ - E * (x ^ 2) ^ p₁ + F) := fun x ↦ by
    simp only [P₇, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hpow1 : x ^ d = x ^ (2 * v - 1) * (x ^ 2) ^ m₁ := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpow2 : x ^ (2 * u - 1) = x ^ (2 * v - 1) * (x ^ 2) ^ p₁ := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow1, hpow2]; ring
  have hquad_nonneg : ∀ x : ℝ, 0 ≤ (x ^ 2) ^ m₁ - E * (x ^ 2) ^ p₁ + F ∧
      ((x ^ 2) ^ m₁ - E * (x ^ 2) ^ p₁ + F = 0 ↔ x ^ 2 = 1) := fun x ↦ by
    obtain ⟨hle, heq⟩ := neg_pow_add_ratio_pow_sub_nonpos hp₁ hp₁m₁ (sq_nonneg x)
    rw [← hE_eq, ← hF_eq] at hle heq
    exact ⟨by linarith, by rw [← heq]; constructor <;> intro h <;> linarith⟩
  have hP₇_pos_of : ∀ {x : ℝ}, 0 < x → x ^ 2 ≠ 1 → 0 < P₇.eval x := fun {x} hx hne ↦ by
    rw [hP₇_fac]
    obtain ⟨hle, heq⟩ := hquad_nonneg x
    exact mul_pos (pow_pos hx _) (lt_of_le_of_ne hle (fun h ↦ hne (heq.mp h.symm)))
  have hP₇_half : 0 < P₇.eval (1 / 2) := hP₇_pos_of (by norm_num) (by norm_num)
  have hP₇_1 : P₇.eval 1 = 0 := by
    rw [hP₇_fac, one_pow, one_mul]; exact (hquad_nonneg 1).2.mpr (by norm_num)
  have hP₇_2 : 0 < P₇.eval 2 := hP₇_pos_of (by norm_num) (by norm_num)
  let ε : ℝ := min (P₇.eval (1 / 2)) (P₇.eval 2) / 2
  have hε_pos : 0 < ε := by positivity
  let R : ℝ[X] := P₇ - C ε
  have hR_coeff : ∀ k : ℕ, R.coeff k =
      (if k = d then 1 else 0) - (if k = 2 * u - 1 then E else 0) +
        (if k = 2 * v - 1 then F else 0) - (if k = 0 then (0 : ℝ) else 0) -
        (if k = 0 then ε else 0) := fun k ↦ by
    simp [R, P₇, coeff_X_pow, coeff_C_mul, coeff_C]
  obtain ⟨hR_deg, hR_lc, hR_signs⟩ := fiveTermAlt_deg_lc_signs one_pos hE hF le_rfl hε_pos
    (by omega : 0 < 2 * v - 1) (by omega : 2 * v - 1 < 2 * u - 1) hud h0 hu_f hv_t
    (fun h ↦ False.elim (lt_irrefl 0 h)) hR_coeff
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hR_lc.ne'
  have hR_sv : R.signVariations = 3 := by
    have hR_eq : R = C (1 : ℝ) * X ^ d + (C (-E) * X ^ (2 * u - 1) +
        (C F * X ^ (2 * v - 1) + C (-ε))) := by
      dsimp [R, P₇]; simp only [map_neg, map_one]; ring
    rw [hR_eq]
    refine signVariations_three_alt one_pos (neg_lt_zero.mpr hE) hF (by omega) hud
      (by rw [natDegree_C]; omega) (by rw [leadingCoeff_C]; linarith) ?_
    rw [← monomial_zero_left, Polynomial.signVariations_monomial]
  have hR_nonpos : ∀ x ≤ 0, R.eval x < 0 := fun x hx ↦ by
    simp only [R, eval_sub, eval_C, hP₇_fac]
    have hxv : x ^ (2 * v - 1) ≤ 0 := by
      rw [← neg_neg x, Odd.neg_pow ⟨v - 1, by omega⟩]
      exact neg_nonpos.mpr (pow_nonneg (neg_nonneg.mpr hx) _)
    have hprod := mul_nonpos_of_nonpos_of_nonneg hxv (hquad_nonneg x).1
    linarith
  have hnr := nonreal_ge_sub_of_sv hR_deg hR_ne hR_sv.le hR_nonpos
  let x₀ : ℝ := min (1 / 4) (ε / (2 * (1 + F)))
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt_half : x₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hR_x₀ : R.eval x₀ < 0 := by
    simp only [R, eval_sub, eval_C, hP₇_fac]
    have hx₀_le1 : x₀ ≤ 1 := by linarith
    have hquad_le : (x₀ ^ 2) ^ m₁ - E * (x₀ ^ 2) ^ p₁ + F ≤ 1 + F := by
      have h1 : (x₀ ^ 2) ^ m₁ ≤ 1 := pow_le_one₀ (sq_nonneg x₀) (by nlinarith)
      have h2 : 0 ≤ E * (x₀ ^ 2) ^ p₁ := mul_nonneg hE.le (pow_nonneg (sq_nonneg x₀) _)
      linarith
    have hxv_le : x₀ ^ (2 * v - 1) ≤ x₀ := by
      rw [show x₀ ^ (2 * v - 1) = x₀ * x₀ ^ (2 * v - 2) by rw [← pow_succ']; congr 1; omega]
      exact mul_le_of_le_one_right hx₀_pos.le (pow_le_one₀ hx₀_pos.le hx₀_le1)
    have hP₇_le : x₀ ^ (2 * v - 1) * ((x₀ ^ 2) ^ m₁ - E * (x₀ ^ 2) ^ p₁ + F) ≤ x₀ * (1 + F) :=
      (mul_le_mul_of_nonneg_left hquad_le (pow_nonneg hx₀_pos.le _)).trans
        (mul_le_mul_of_nonneg_right hxv_le (by linarith))
    have hx₀_bd : x₀ * (1 + F) ≤ ε / 2 := by
      have h1 : x₀ * (2 * (1 + F)) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      linarith
    linarith
  have hR_half : 0 < R.eval (1 / 2) := by
    have h1 : ε ≤ P₇.eval (1 / 2) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    simp only [R, eval_sub, eval_C]; linarith
  have hR_1 : R.eval 1 < 0 := by simp [R, hP₇_1, hε_pos]
  have hR_2 : 0 < R.eval 2 := by
    have h1 : ε ≤ P₇.eval 2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    simp only [R, eval_sub, eval_C]; linarith
  exact realizes_three_zero_of_intervals R σ hR_deg hR_lc hR_signs hnr
    hx₀_pos hx₀_lt_half le_rfl (by norm_num : (1 / 2 : ℝ) < 1) le_rfl (by norm_num : (1 : ℝ) < 2)
    (mul_neg_of_neg_of_pos hR_x₀ hR_half) (mul_neg_of_pos_of_neg hR_half hR_1)
    (mul_neg_of_neg_of_pos hR_1 hR_2)

private lemma signChanges_le_one_of_threshold {d : ℕ} {σ : SignPattern d} (k : ℕ)
    (hlo : ∀ j : Fin (d + 1), j.val < k → σ.signs j = false)
    (hhi : ∀ j : Fin (d + 1), k ≤ j.val → σ.signs j = true) :
    σ.signChanges ≤ 1 := by
  rw [SignPattern.signChanges_def]
  have hsub : (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc ≠ σ.signs j.succ) ⊆
      Finset.univ.filter fun j : Fin d ↦ j.val + 1 = k := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj.2 ((hlo j.castSucc (by simp; omega)).trans (hlo j.succ (by simp; omega)).symm)
    · exact hj.2 ((hhi j.castSucc (by simp; omega)).trans (hhi j.succ (by simp; omega)).symm)
  have hcard1 : (Finset.univ.filter fun j : Fin d ↦ j.val + 1 = k).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    rw [Finset.mem_filter] at hj₁ hj₂
    exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans hcard1

private lemma isSigmaD_of_no_cases {d : ℕ} {σ : SignPattern d}
    (hd : Odd d) (_hd3 : 3 ≤ d) (h0 : σ.signs 0 = false) (hc3 : 3 ≤ σ.signChanges)
    (hn1 : ¬ ∃ (m p : ℕ) (_ : 0 < p) (_ : p < m) (_ : 2 * m < d),
      σ.signs ⟨2 * m, by omega⟩ = false ∧ σ.signs ⟨2 * p, by omega⟩ = true)
    (hn2 : ¬ ∃ (ν μ θ : ℕ) (_ : 2 * θ < 2 * μ - 1) (_ : 2 * μ - 1 < 2 * ν) (_ : 2 * ν < d),
      1 ≤ μ ∧ σ.signs ⟨2 * ν, by omega⟩ = false ∧ σ.signs ⟨2 * μ - 1, by omega⟩ = true ∧
      σ.signs ⟨2 * θ, by omega⟩ = false)
    (hn3 : ¬ ∃ (u v : ℕ) (_ : 0 < v) (_ : v < u) (_ : 2 * u - 1 < d),
      σ.signs ⟨2 * u - 1, by omega⟩ = false ∧ σ.signs ⟨2 * v - 1, by omega⟩ = true) :
    IsSigmaD σ := by
  classical
  obtain ⟨n, hn⟩ := hd
  have h_ev : ∀ {j : Fin (d + 1)} {i : ℕ} (hi : j.val = 2 * i) (b : Bool),
      σ.signs ⟨2 * i, by omega⟩ = b → σ.signs j = b := by
    intro j i hi b h; rwa [show j = ⟨2 * i, by omega⟩ from Fin.ext hi]
  have h_od : ∀ {j : Fin (d + 1)} {i : ℕ} (hi : j.val = 2 * i + 1) (b : Bool),
      σ.signs ⟨2 * i + 1, by omega⟩ = b → σ.signs j = b := by
    intro j i hi b h; rwa [show j = ⟨2 * i + 1, by omega⟩ from Fin.ext hi]
  have hex_even : ∃ (i : ℕ) (_ : i ≤ n), σ.signs ⟨2 * i, by omega⟩ = true := by
    by_contra hall_even
    push Not at hall_even
    have hall_even_f : ∀ (i : ℕ) (hi : i ≤ n), σ.signs ⟨2 * i, by omega⟩ = false := fun i hi ↦
      Bool.eq_false_of_not_eq_true (hall_even i hi)
    have hall_odd_f : ∀ (j : ℕ) (hj : j < n), σ.signs ⟨2 * j + 1, by omega⟩ = false := by
      intro j hj
      by_contra ht
      have hjt : σ.signs ⟨2 * j + 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false ht
      apply hn2
      refine ⟨n, j + 1, 0, by omega, by omega, by omega, by omega, hall_even_f n le_rfl, ?_,
        by simpa using h0⟩
      exact h_od (by simp; omega) true hjt
    have hsc := signChanges_le_one_of_threshold (σ := σ) d
      (fun j hj ↦ by
        rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact h_ev (by omega) false (hall_even_f i (by omega))
        · exact h_od (by omega) false (hall_odd_f i (by omega)))
      (fun j hj ↦ by
        have hjd : j = Fin.last d := Fin.ext (by simp; omega)
        rw [hjd, σ.leading_pos])
    omega
  let c := Nat.find hex_even
  have hc_spec := Nat.find_spec hex_even
  have hc_le : c ≤ n := hc_spec.fst
  have hc_t : σ.signs ⟨2 * c, by omega⟩ = true := hc_spec.snd
  have hc_ge1 : 1 ≤ c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    have h0' : σ.signs 0 = true := h_ev (i := c) (by simp [hc0']) true hc_t
    rw [h0] at h0'
    exact Bool.noConfusion h0'
  have hc_below : ∀ (i : ℕ) (_ : i < c), σ.signs ⟨2 * i, by omega⟩ = false := by
    intro i hi
    have hnot := Nat.find_min hex_even hi
    push Not at hnot
    exact Bool.eq_false_of_not_eq_true (hnot (by omega))
  have hc_above : ∀ (i : ℕ) (_ : i ≤ n) (_ : c ≤ i), σ.signs ⟨2 * i, by omega⟩ = true := by
    intro i hi hci
    rcases eq_or_lt_of_le hci with rfl | hlt
    · exact hc_t
    · by_contra hf
      have hif : σ.signs ⟨2 * i, by omega⟩ = false := Bool.eq_false_of_not_eq_true hf
      exact hn1 ⟨i, c, hc_ge1, hlt, by omega, hif, hc_t⟩
  have hex_odd : ∃ (i : ℕ) (_ : i ≤ n), σ.signs ⟨2 * i + 1, by omega⟩ = true := by
    refine ⟨n, le_rfl, ?_⟩
    have hlast : (⟨2 * n + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hn])
    rw [hlast, σ.leading_pos]
  let k := Nat.find hex_odd
  have hk_spec := Nat.find_spec hex_odd
  have hk_le : k ≤ n := hk_spec.fst
  have hk_t : σ.signs ⟨2 * k + 1, by omega⟩ = true := hk_spec.snd
  have hk_below : ∀ (i : ℕ) (_ : i < k), σ.signs ⟨2 * i + 1, by omega⟩ = false := by
    intro i hi
    have hnot := Nat.find_min hex_odd hi
    push Not at hnot
    exact Bool.eq_false_of_not_eq_true (hnot (by omega))
  have hk_above : ∀ (i : ℕ) (_ : i ≤ n) (_ : k ≤ i), σ.signs ⟨2 * i + 1, by omega⟩ = true := by
    intro i hi hki
    rcases eq_or_lt_of_le hki with rfl | hlt
    · exact hk_t
    · rcases eq_or_lt_of_le hi with h_eq | hin
      · subst h_eq
        have hlast : (⟨2 * i + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hn])
        rw [hlast, σ.leading_pos]
      · by_contra hf
        have hif : σ.signs ⟨2 * i + 1, by omega⟩ = false := Bool.eq_false_of_not_eq_true hf
        apply hn3
        refine ⟨i + 1, k + 1, by omega, by omega, by omega, ?_, ?_⟩
        · exact h_od (by simp; omega) false hif
        · exact h_od (by simp; omega) true hk_t
  have hck1 : c ≤ k + 1 := by
    by_contra hlt
    apply hn2
    refine ⟨c - 1, k + 1, 0, by omega, by omega, by omega, by omega, ?_, ?_, by simpa using h0⟩
    · exact hc_below (c - 1) (by omega)
    · exact h_od (by simp; omega) true hk_t
  have hnot_split : ∀ t : ℕ,
      (∀ i : ℕ, 2 * i < t → i < c) → (∀ i : ℕ, 2 * i + 1 < t → i < k) →
      (∀ i : ℕ, i ≤ n → t ≤ 2 * i → c ≤ i) →
      (∀ i : ℕ, i ≤ n → t ≤ 2 * i + 1 → k ≤ i) → False := by
    intro t h1 h2 h3 h4
    have hsc := signChanges_le_one_of_threshold (σ := σ) t
      (fun j hj ↦ by
        rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact h_ev (by omega) false (hc_below i (h1 i (by omega)))
        · exact h_od (by omega) false (hk_below i (h2 i (by omega))))
      (fun j hj ↦ by
        rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact h_ev (by omega) true (hc_above i (by omega) (h3 i (by omega) (by omega)))
        · exact h_od (by omega) true (hk_above i (by omega) (h4 i (by omega) (by omega))))
    omega
  have hck_ne : c ≠ k + 1 := fun heq ↦
    hnot_split (2 * k + 1) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
  have hck_ne2 : c ≠ k := fun heq ↦
    hnot_split (2 * c) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
      (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)
  have hc_lt_k : c < k := by omega
  let a := n + 1 - k
  let b := k - c
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hd_eq : 2 * a + 2 * b + 2 * c = d + 1 := by omega
  rw [isSigmaD_iff]
  refine ⟨a, b, c, ha, hb, hc_ge1, hd_eq, ?_⟩
  ext j
  rw [sigmaD_signs]
  by_cases hj_hi : 2 * b + 2 * c ≤ j.val
  · simp only [hj_hi, ↓reduceIte]
    rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact h_ev (j := j) (by omega) true (hc_above i (by omega) (by omega))
    · exact h_od (j := j) (by omega) true (hk_above i (by omega) (by omega))
  · by_cases hj_mid : 2 * c ≤ j.val
    · simp only [hj_hi, hj_mid, ↓reduceIte]
      rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [decide_eq_true ⟨i, hi⟩]
        exact h_ev (j := j) (by omega) true (hc_above i (by omega) (by omega))
      · rw [decide_eq_false (Nat.not_even_iff_odd.mpr ⟨i, hi⟩)]
        exact h_od (j := j) (by omega) false (hk_below i (by omega))
    · simp only [hj_hi, hj_mid, ↓reduceIte]
      rcases Nat.even_or_odd j.val with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact h_ev (j := j) (by omega) false (hc_below i (by omega))
      · exact h_od (j := j) (by omega) false (hk_below i (by omega))

/-- **Theorem 4** (`\label{tmD}`): Suppose that the pair $(3, 0)$ is compatible with an
odd-degree sign pattern $\sigma$ that is not of the form $D(a, b, c)$. Then $(\sigma, (3, 0))$
is realizable. -/
theorem theorem4 {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 3 0)
    (hnotD : ¬ IsSigmaD σ) :
    IsRealizable σ 3 0 := by
  obtain ⟨hd, hd3, h0, hc3⟩ := compat_three_zero hcompat
  by_cases h1 : ∃ (m p : ℕ) (_ : 0 < p) (_ : p < m) (_ : 2 * m < d),
      σ.signs ⟨2 * m, by omega⟩ = false ∧ σ.signs ⟨2 * p, by omega⟩ = true
  · obtain ⟨m, p, hp, hpm, hmd, hm_f, hp_t⟩ := h1
    exact theorem4_case1 hd hd3 h0 m p hp hpm hmd hm_f hp_t
  · by_cases h2 : ∃ (ν μ θ : ℕ) (_ : 2 * θ < 2 * μ - 1) (_ : 2 * μ - 1 < 2 * ν)
        (_ : 2 * ν < d), 1 ≤ μ ∧ σ.signs ⟨2 * ν, by omega⟩ = false ∧
        σ.signs ⟨2 * μ - 1, by omega⟩ = true ∧ σ.signs ⟨2 * θ, by omega⟩ = false
    · obtain ⟨ν, μ, θ, hθμ, hμν, hνd, hμ1, hν_f, hμ_t, hθ_f⟩ := h2
      exact theorem4_case2 hd hd3 h0 ν μ θ hθμ hμν hνd hμ1 hν_f hμ_t hθ_f
    · by_cases h3 : ∃ (u v : ℕ) (_ : 0 < v) (_ : v < u) (_ : 2 * u - 1 < d),
          σ.signs ⟨2 * u - 1, by omega⟩ = false ∧ σ.signs ⟨2 * v - 1, by omega⟩ = true
      · obtain ⟨u, v, hv, hvu, hud, hu_f, hv_t⟩ := h3
        exact theorem4_case3 hd hd3 h0 u v hv hvu hud hu_f hv_t
      · exact False.elim (hnotD (isSigmaD_of_no_cases hd hd3 h0 hc3 h1 h2 h3))

/-! ### Lemma 1 (`\label{lmlm}`) and Theorem 5 (`\label{tmDbis}`) -/

private lemma iterate_derivative_C_mul_X_pow (c : ℝ) (j : ℕ) :
    ∀ m : ℕ, derivative^[m] (C c * X ^ j) = C (c * (j.descFactorial m : ℝ)) * X ^ (j - m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_C_mul_X_pow c j m,
      derivative_C_mul_X_pow, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring_nf

private lemma eval_iterate_derivative_at_one {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = d)
    (m : ℕ) :
    (derivative^[m] P).eval 1 =
      ∑ j ∈ Finset.range (d + 1), P.coeff j * (j.descFactorial m : ℝ) := by
  have hP : P = ∑ j ∈ Finset.range (d + 1), C (P.coeff j) * X ^ j := by
    rw [← hdeg]
    exact Polynomial.as_sum_range_C_mul_X_pow P
  conv_lhs => rw [hP, Polynomial.iterate_derivative_sum]
  simp_rw [iterate_derivative_C_mul_X_pow, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, one_pow, mul_one]

private lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), f j =
      (∑ j ∈ Finset.range N, f (2 * j)) + (∑ j ∈ Finset.range N, f (2 * j + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_two_mul f N, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma descFactorial_pos_of_le {n m : ℕ} (h : m ≤ n) : 0 < n.descFactorial m := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_pos (Nat.factorial_pos m) (Nat.choose_pos h)

private lemma descFactorial_lt_descFactorial {j₁ j₂ : ℕ} :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ j₂ → j₁ < j₂ → j₁.descFactorial m < j₂.descFactorial m
  | 0, hm1, _, _ => by omega
  | 1, _, _, h12 => by simpa using h12
  | k + 2, _, hm2, h12 => by
    have ih := descFactorial_lt_descFactorial (by omega : 1 ≤ k + 1) (by omega) h12
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (j₁ - (k + 1)) * j₁.descFactorial (k + 1)
        ≤ (j₂ - (k + 1)) * j₁.descFactorial (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ < (j₂ - (k + 1)) * j₂.descFactorial (k + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)

/-- **Lemma 1** (`\label{lmlm}`): If $P \in \mathbb{R}[X]$ has degree $d = 2a + 2b + 2c - 1$,
positive coefficient at $x^d$, coefficient signs matching $D(a, b, c)$ non-strictly, and
$P_o(1) = 1$, $P_e(1) = -1$, then $P^{(m)}(1) > 0$ for every $1 \le m \le d$. -/
theorem lemma1_deriv_pos {d a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) {P : ℝ[X]} (hdeg : P.natDegree = d)
    (hlc : 0 < P.coeff d)
    (hsigns : ∀ j : Fin (d + 1),
      if (sigmaD a b c ha hb hc hd).signs j then 0 ≤ P.coeff j.val else P.coeff j.val ≤ 0)
    (hodd_sum : ∑ j ∈ Finset.range ((d + 1) / 2), P.coeff (2 * j + 1) = 1)
    (heven_sum : ∑ j ∈ Finset.range ((d + 1) / 2), P.coeff (2 * j) = -1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    0 < (derivative^[m] P).eval 1 := by
  rw [eval_iterate_derivative_at_one hdeg m]
  let N : ℕ := (d + 1) / 2
  have hN_eq : N = a + b + c := by omega
  have hd1_eq : d + 1 = 2 * N := by omega
  rw [hd1_eq, sum_range_two_mul]
  have hev_nonneg : ∀ j ∈ Finset.Ico c N, 0 ≤ P.coeff (2 * j) := fun j hj ↦ by
    have hj' := Finset.mem_Ico.mp hj
    have hs := hsigns ⟨2 * j, by omega⟩
    by_cases hhi : 2 * b + 2 * c ≤ 2 * j
    · simpa [sigmaD_signs, hhi] using hs
    · simpa [sigmaD_signs, hhi, show 2 * c ≤ 2 * j by omega,
        show Even (2 * j) from ⟨j, by omega⟩] using hs
  have hev_nonpos : ∀ j ∈ Finset.range c, P.coeff (2 * j) ≤ 0 := fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    simpa [sigmaD_signs, show ¬ 2 * b + 2 * c ≤ 2 * j by omega,
      show ¬ 2 * c ≤ 2 * j by omega] using hsigns ⟨2 * j, by omega⟩
  have hodd_nonneg : ∀ j ∈ Finset.Ico (b + c) N, 0 ≤ P.coeff (2 * j + 1) := fun j hj ↦ by
    have hj' := Finset.mem_Ico.mp hj
    simpa [sigmaD_signs, show 2 * b + 2 * c ≤ 2 * j + 1 by omega] using
      hsigns ⟨2 * j + 1, by omega⟩
  have hodd_nonpos : ∀ j ∈ Finset.range (b + c), P.coeff (2 * j + 1) ≤ 0 := fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    have hs := hsigns ⟨2 * j + 1, by omega⟩
    have hhi : ¬ 2 * b + 2 * c ≤ 2 * j + 1 := by omega
    by_cases hmid : 2 * c ≤ 2 * j + 1
    · simpa [sigmaD_signs, hhi, hmid, show ¬ Even (2 * j + 1) from fun ⟨r, hr⟩ ↦ by omega]
        using hs
    · simpa [sigmaD_signs, hhi, hmid] using hs
  by_cases hm_hi : 2 * b + 2 * c ≤ m
  · have hsum_ev_pos :
        0 ≤ ∑ j ∈ Finset.range N, P.coeff (2 * j) * ((2 * j).descFactorial m : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : c ≤ N)]
      have h0_lt : ∑ j ∈ Finset.range c, P.coeff (2 * j) * ((2 * j).descFactorial m : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hj; omega),
            Nat.cast_zero, mul_zero]
      rw [h0_lt, zero_add]
      exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hev_nonneg j hj) (Nat.cast_nonneg _)
    have hsum_odd_pos :
        0 < ∑ j ∈ Finset.range N, P.coeff (2 * j + 1) * ((2 * j + 1).descFactorial m : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : b + c ≤ N)]
      have h0_lt : ∑ j ∈ Finset.range (b + c),
            P.coeff (2 * j + 1) * ((2 * j + 1).descFactorial m : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hj; omega),
            Nat.cast_zero, mul_zero]
      rw [h0_lt, zero_add]
      refine Finset.sum_pos' (fun j hj ↦ mul_nonneg (hodd_nonneg j hj) (Nat.cast_nonneg _))
        ⟨N - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show 2 * (N - 1) + 1 = d by omega]
      exact mul_pos hlc (by exact_mod_cast descFactorial_pos_of_le hmd)
    linarith
  · have hm_lo : m ≤ 2 * b + 2 * c - 1 := by omega
    let E : ℝ := ∑ j ∈ Finset.Ico (b + c) N, P.coeff (2 * j + 1)
    let F : ℝ := -∑ j ∈ Finset.range (b + c), P.coeff (2 * j + 1)
    let G : ℝ := ∑ j ∈ Finset.Ico c N, P.coeff (2 * j)
    let H : ℝ := -∑ j ∈ Finset.range c, P.coeff (2 * j)
    have hE_nonneg : 0 ≤ E := Finset.sum_nonneg hodd_nonneg
    have hG_nonneg : 0 ≤ G := Finset.sum_nonneg hev_nonneg
    have hEF : E - F = 1 := by
      have := hodd_sum; rw [← Finset.sum_range_add_sum_Ico _ (by omega : b + c ≤ N)] at this
      dsimp [E, F]; linarith
    have hGH : G - H = -1 := by
      have := heven_sum; rw [← Finset.sum_range_add_sum_Ico _ (by omega : c ≤ N)] at this
      dsimp [G, H]; linarith
    let u : ℝ := ((2 * b + 2 * c + 1).descFactorial m : ℝ)
    let v : ℝ := ((2 * b + 2 * c - 1).descFactorial m : ℝ)
    let w : ℝ := ((2 * c).descFactorial m : ℝ)
    let t : ℝ := ((2 * c - 2).descFactorial m : ℝ)
    have huv : v < u := Nat.cast_lt.mpr (descFactorial_lt_descFactorial hm1 (by omega) (by omega))
    have hvw : w < v := Nat.cast_lt.mpr (descFactorial_lt_descFactorial hm1 hm_lo (by omega))
    have hwt : t ≤ w := Nat.cast_le.mpr (Nat.descFactorial_le m (by omega))
    have hbd_odd_hi : u * E ≤
        ∑ j ∈ Finset.Ico (b + c) N, P.coeff (2 * j + 1) * ((2 * j + 1).descFactorial m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.descFactorial_le m (by have := Finset.mem_Ico.mp hj; omega)))
        (hodd_nonneg j hj)
    have hbd_odd_lo : -v * F ≤
        ∑ j ∈ Finset.range (b + c), P.coeff (2 * j + 1) * ((2 * j + 1).descFactorial m : ℝ) := by
      rw [show -v * F = ∑ j ∈ Finset.range (b + c), P.coeff (2 * j + 1) * v by
        dsimp [F]; rw [← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hle : ((2 * j + 1).descFactorial m : ℝ) ≤ v :=
        Nat.cast_le.mpr (Nat.descFactorial_le m (by have := Finset.mem_range.mp hj; omega))
      nlinarith [hodd_nonpos j hj]
    have hbd_ev_hi : w * G ≤
        ∑ j ∈ Finset.Ico c N, P.coeff (2 * j) * ((2 * j).descFactorial m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.descFactorial_le m (by have := Finset.mem_Ico.mp hj; omega)))
        (hev_nonneg j hj)
    have hbd_ev_lo : -t * H ≤
        ∑ j ∈ Finset.range c, P.coeff (2 * j) * ((2 * j).descFactorial m : ℝ) := by
      rw [show -t * H = ∑ j ∈ Finset.range c, P.coeff (2 * j) * t by
        dsimp [H]; rw [← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hle : ((2 * j).descFactorial m : ℝ) ≤ t :=
        Nat.cast_le.mpr (Nat.descFactorial_le m (by have := Finset.mem_range.mp hj; omega))
      nlinarith [hev_nonpos j hj]
    have hsplit_ev := (Finset.sum_range_add_sum_Ico
      (fun j ↦ P.coeff (2 * j) * ((2 * j).descFactorial m : ℝ)) (by omega : c ≤ N)).symm
    have hsplit_odd := (Finset.sum_range_add_sum_Ico
      (fun j ↦ P.coeff (2 * j + 1) * ((2 * j + 1).descFactorial m : ℝ))
      (by omega : b + c ≤ N)).symm
    have hcomb : u * E - v * F + w * G - t * H =
        (u - v) * E + v * (E - F) + (w - t) * G + t * (G - H) := by ring
    rw [hEF, hGH] at hcomb
    have h1 : 0 ≤ (u - v) * E := mul_nonneg (by linarith) hE_nonneg
    have h2 : 0 ≤ (w - t) * G := mul_nonneg (by linarith) hG_nonneg
    linarith [hsplit_ev, hsplit_odd]

/-- **Theorem 5** (`\label{tmDbis}`): For $a, b, c \ge 1$ with $2a + 2b + 2c = d + 1$ and every
$1 \le j \le b$, the couple $(D(a, b, c), (2j + 1, 0))$ is not realizable. -/
theorem theorem5 {d a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) {j : ℕ} (hj1 : 1 ≤ j) (_hjb : j ≤ b) :
    ¬ IsRealizable (sigmaD a b c ha hb hc hd) (2 * j + 1) 0 := by
  intro hreal
  obtain ⟨avec, ha_real⟩ := isRealizable_iff.mp hreal
  let σ := sigmaD a b c ha hb hc hd
  rcases realizes_iff.mp ha_real with ⟨_, hsign, hpos_cnt, hneg_cnt⟩
  let P := polyOf avec
  have hP_ne : P ≠ 0 := polyOf_ne_zero avec
  have hP_deg : P.natDegree = d := natDegree_polyOf avec
  have hP_nodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r; rw [count_roots]
    exact (mem_R3_iff.mp (realizes_iff.mp ha_real).1).1 r
  let Spos : Finset ℝ := P.roots.toFinset.filter (0 < ·)
  have hSpos_card : Spos.card = 2 * j + 1 := by
    rw [← hpos_cnt, posRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hP_nodup.filter _), Multiset.toFinset_filter]
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Spos.card)
  obtain ⟨ξ₁, hξ₁_mem, ξ₂, hξ₂_mem, hξ₁₂⟩ : ∃ ξ₁ ∈ Spos, ∃ ξ₂ ∈ Spos, ξ₁ < ξ₂ :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨a₁, ha₁, a₂, ha₂, h⟩) (fun h ↦ ⟨a₂, ha₂, a₁, ha₁, h⟩)
  have hξ₁_pos : 0 < ξ₁ := (Finset.mem_filter.mp hξ₁_mem).2
  have hξ₁_root : P.eval ξ₁ = 0 :=
    (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hξ₁_mem).1)
  have hξ₂_root : P.eval ξ₂ = 0 :=
    (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hξ₂_mem).1)
  have hP0_neg : P.eval 0 < 0 := by
    rw [eval_polyOf_zero_of_pos (by omega)]
    have h0_f : σ.signs 0 = false := by
      simp [σ, sigmaD_signs, show ¬ 2 * b + 2 * c ≤ 0 by omega, show ¬ 2 * c ≤ 0 by omega]
    have hdec := (hasSignPattern_iff.mp hsign ⟨0, by omega⟩).2
    rw [show (⟨0, by omega⟩ : Fin d).castSucc = 0 from rfl, h0_f] at hdec
    exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hdec))
      (hasSignPattern_iff.mp hsign ⟨0, by omega⟩).1
  have hP_nonpos : ∀ x ≤ 0, P.eval x < 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_neg
    · exact hP0_neg
    · have hno : ∀ r < 0, P.eval r ≠ 0 := fun r hr hev ↦ by
        have hpos : 0 < negRoots P := by
          rw [negRoots_def, Multiset.countP_eq_card_filter]
          refine Multiset.card_pos.mpr fun h0 ↦ ?_
          have hmem : r ∈ P.roots.filter (· < 0) :=
            Multiset.mem_filter.mpr ⟨(mem_roots hP_ne).mpr hev, hr⟩
          rw [h0] at hmem; simp at hmem
        have hneg0 : negRoots P = 0 := hneg_cnt
        omega
      by_contra hle
      have hx_pos : 0 < P.eval x := lt_of_le_of_ne (not_lt.mp hle) (hno x hx_neg).symm
      obtain ⟨r, hr_mem, hr_ev⟩ :=
        exists_root_Ioo_of_mul_neg P hx_neg (mul_neg_of_pos_of_neg hx_pos hP0_neg)
      exact hno r hr_mem.2 hr_ev
  have hP_neg_ξ₁ : P.eval (-ξ₁) < 0 := hP_nonpos (-ξ₁) (neg_lt_zero.mpr hξ₁_pos).le
  let N : ℕ := (d + 1) / 2
  have hd1_eq : d + 1 = 2 * N := by omega
  have hP_eval_split : ∀ x : ℝ, P.eval x =
      (∑ i ∈ Finset.range N, P.coeff (2 * i + 1) * x ^ (2 * i + 1)) +
        (∑ i ∈ Finset.range N, P.coeff (2 * i) * x ^ (2 * i)) := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range, hP_deg, hd1_eq, sum_range_two_mul, add_comm]
  have hP_eval_neg_split : ∀ x : ℝ, P.eval (-x) =
      -(∑ i ∈ Finset.range N, P.coeff (2 * i + 1) * x ^ (2 * i + 1)) +
        (∑ i ∈ Finset.range N, P.coeff (2 * i) * x ^ (2 * i)) := fun x ↦ by
    rw [hP_eval_split (-x), ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Odd.neg_pow ⟨i, by omega⟩]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Even.neg_pow ⟨i, by omega⟩]
  let Po_ξ₁ : ℝ := ∑ i ∈ Finset.range N, P.coeff (2 * i + 1) * ξ₁ ^ (2 * i + 1)
  let Pe_ξ₁ : ℝ := ∑ i ∈ Finset.range N, P.coeff (2 * i) * ξ₁ ^ (2 * i)
  have hsum_ξ₁ : Po_ξ₁ + Pe_ξ₁ = 0 := by have := hP_eval_split ξ₁; linarith [hξ₁_root]
  have hdiff_ξ₁ : -Po_ξ₁ + Pe_ξ₁ < 0 := by have := hP_eval_neg_split ξ₁; linarith [hP_neg_ξ₁]
  have hPo_pos : 0 < Po_ξ₁ := by linarith
  let Q : ℝ[X] := C Po_ξ₁⁻¹ * P.comp (C ξ₁ * X)
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = Po_ξ₁⁻¹ * (ξ₁ ^ k * P.coeff k) := fun k ↦ by
    dsimp [Q]; rw [coeff_C_mul]; congr 1
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m : ℕ, (C (P.coeff m) * (C ξ₁ * X) ^ m).coeff k =
        if m = k then ξ₁ ^ m * P.coeff m else 0 := fun m ↦ by
      have hmul : C (P.coeff m) * (C ξ₁ * X) ^ m = C (P.coeff m * ξ₁ ^ m) * X ^ m := by
        rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      rw [hmul, coeff_C_mul, coeff_X_pow]
      split_ifs with h1 h2
      · subst h2; ring
      · omega
      · omega
      · simp
    simp_rw [hterm]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (fun h ↦ False.elim (h hk))]; simp
    · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)]]
      simp only [mem_support_iff, not_not] at hk; simp [hk]
  have hPd : P.coeff d = 1 := by
    rw [← hP_deg, ← leadingCoeff]; exact (monic_polyOf avec).leadingCoeff
  have hQ_deg : Q.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hQ_coeff, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),
        mul_zero, mul_zero]
    · rw [hQ_coeff, hPd, mul_one]
      exact mul_ne_zero (inv_ne_zero hPo_pos.ne') (pow_ne_zero d hξ₁_pos.ne')
  have hQ_lc : 0 < Q.coeff d := by
    rw [hQ_coeff, hPd, mul_one]
    exact mul_pos (inv_pos.mpr hPo_pos) (pow_pos hξ₁_pos d)
  have hQ_signs : ∀ k : Fin (d + 1),
      if σ.signs k then 0 ≤ Q.coeff k.val else Q.coeff k.val ≤ 0 := fun k ↦ by
    have hfac : 0 < Po_ξ₁⁻¹ * ξ₁ ^ k.val := mul_pos (inv_pos.mpr hPo_pos) (pow_pos hξ₁_pos _)
    rw [hQ_coeff, ← mul_assoc]
    by_cases hkd : k.val = d
    · rw [show k = Fin.last d from Fin.ext hkd, σ.leading_pos]; simp only [↓reduceIte]
      rw [Fin.val_last, hPd, mul_one]; exact hkd ▸ hfac.le
    · have hklt : k.val < d := by omega
      let i : Fin d := ⟨k.val, hklt⟩
      have hPi : P.coeff i.val = avec i := coeff_polyOf_of_lt avec hklt
      have hine := (hasSignPattern_iff.mp hsign i).1
      have hidec := (hasSignPattern_iff.mp hsign i).2
      rw [show i.castSucc = k from Fin.ext rfl] at hidec
      cases hs : σ.signs k <;> rw [hs] at hidec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hneg : avec i < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hidec)) hine
        exact mul_nonpos_of_nonneg_of_nonpos hfac.le (by simpa [i, hPi] using hneg.le)
      · simp only [↓reduceIte]
        have hpos : 0 < avec i := of_decide_eq_true hidec
        exact mul_nonneg hfac.le (by simpa [i, hPi] using hpos.le)
  have hQ_odd : ∑ i ∈ Finset.range ((d + 1) / 2), Q.coeff (2 * i + 1) = 1 := by
    change ∑ i ∈ Finset.range N, Q.coeff (2 * i + 1) = 1
    have hterm : ∀ i : ℕ,
        Q.coeff (2 * i + 1) = Po_ξ₁⁻¹ * (P.coeff (2 * i + 1) * ξ₁ ^ (2 * i + 1)) := fun i ↦ by
      rw [hQ_coeff, mul_comm (ξ₁ ^ (2 * i + 1))]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show ∑ i ∈ Finset.range N, P.coeff (2 * i + 1) * ξ₁ ^ (2 * i + 1) = Po_ξ₁ from rfl,
      inv_mul_cancel₀ hPo_pos.ne']
  have hQ_even : ∑ i ∈ Finset.range ((d + 1) / 2), Q.coeff (2 * i) = -1 := by
    change ∑ i ∈ Finset.range N, Q.coeff (2 * i) = -1
    have hterm : ∀ i : ℕ,
        Q.coeff (2 * i) = Po_ξ₁⁻¹ * (P.coeff (2 * i) * ξ₁ ^ (2 * i)) := fun i ↦ by
      rw [hQ_coeff, mul_comm (ξ₁ ^ (2 * i))]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show ∑ i ∈ Finset.range N, P.coeff (2 * i) * ξ₁ ^ (2 * i) = Pe_ξ₁ from rfl,
      show Pe_ξ₁ = -Po_ξ₁ by linarith, mul_neg, inv_mul_cancel₀ hPo_pos.ne']
  have hQ_1 : Q.eval 1 = 0 := by simp [Q, eval_mul, eval_C, eval_comp, eval_X, hξ₁_root]
  have hQ_ratio : Q.eval (ξ₂ / ξ₁) = 0 := by
    simp only [Q, eval_mul, eval_C, eval_comp, eval_X]
    rw [mul_div_cancel₀ _ hξ₁_pos.ne', hξ₂_root, mul_zero]
  have hQ_taylor : Q.eval (ξ₂ / ξ₁) =
      ∑ m ∈ Finset.range (d + 1), (Polynomial.taylor 1 Q).coeff m * (ξ₂ / ξ₁ - 1) ^ m := by
    rw [← Polynomial.taylor_eval_sub 1 Q (ξ₂ / ξ₁), Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_taylor, hQ_deg]
  have hratio_gt1 : 1 < ξ₂ / ξ₁ := (one_lt_div hξ₁_pos).mpr hξ₁₂
  have hQ_pos : 0 < Q.eval (ξ₂ / ξ₁) := by
    rw [hQ_taylor, Finset.sum_range_succ']
    rw [Polynomial.taylor_coeff_zero, hQ_1, zero_mul, add_zero]
    refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hm_lt : m < d := Finset.mem_range.mp hm
      have hder := lemma1_deriv_pos ha hb hc hd hQ_deg hQ_lc hQ_signs hQ_odd hQ_even
        (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ d)
      have hfact_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 1)
      have htc : (Polynomial.taylor 1 Q).coeff (m + 1) =
          (derivative^[m + 1] Q).eval 1 / ((m + 1).factorial : ℝ) := by
        rw [Polynomial.taylor_coeff]
        have hfac : ((m + 1).factorial : ℝ) • (Polynomial.hasseDeriv (m + 1) Q).eval 1 =
            (derivative^[m + 1] Q).eval 1 := by
          have hfn := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := m + 1)) Q
          simpa using congrArg (fun S : ℝ[X] ↦ S.eval 1) hfn
        exact eq_div_of_mul_eq hfact_pos.ne' (by simpa [nsmul_eq_mul, mul_comm] using hfac)
      rw [htc]
      exact mul_nonneg (div_pos hder hfact_pos).le (pow_nonneg (by linarith) _)
    · have hder := lemma1_deriv_pos ha hb hc hd hQ_deg hQ_lc hQ_signs hQ_odd hQ_even
        (by omega : 1 ≤ 1) (by omega : 1 ≤ d)
      rw [Function.iterate_one] at hder
      rw [zero_add, pow_one, Polynomial.taylor_coeff_one]
      exact mul_pos hder (by linarith)
  linarith

end

end Papers.arxiv_2109_07182
