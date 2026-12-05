module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, "Three supercongruences for
   Apéry numbers or Franel numbers", arXiv:2103.05830, https://arxiv.org/abs/2103.05830. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05830.AperyBinomialStep

import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1 (First Supercongruence): Linear Apéry Supercongruence

This module formalizes the first supercongruence of Theorem 1.1 (`\label{th1}`, equation
`\label{fangc2}`) and its $n = 1$ corollary from Yong Zhang, *Three supercongruences for Apéry
numbers or Franel numbers* (`arXiv:2103.05830`).

## Main declarations

- `Papers.«arxiv-2103.05830».apery_linear_supercongruence`: for any prime $p \ge 5$ and any
  positive integer $n \ge 1$,
  $$\frac{1}{n}\left(\sum_{k=0}^{pn-1}(2k+1)A_k - p\sum_{k=0}^{n-1}(2k+1)A_k\right)
    \equiv 0 \pmod{p^{4 + 3\nu_p(n)}}.$$
- `Papers.«arxiv-2103.05830».apery_linear_supercongruence_zmod`: equivalent statement in
  `ZMod (p ^ (4 + 3 * padicValNat p n))` via `Rat.zmodOf`.
- `Papers.«arxiv-2103.05830».sum_two_mul_add_one_mul_aperyNumber_prime_modEq`: specialization at
  $n = 1$ yielding $\sum_{k=0}^{p-1}(2k+1)A_k \equiv p \pmod{p^4}$.
- `Papers.«arxiv-2103.05830».apery_linear_supercongruence_p5_n1`,
  `Papers.«arxiv-2103.05830».apery_linear_supercongruence_p5_n5`: concrete non-vacuity checks at
  $(p, n) \in \{(5, 1), (5, 5)\}$.

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Theorem 1.1 (`\label{th1}`,
  `\label{fangc2}`, lines 109--112) and Section 3 (`\label{tfangc1}`--`\label{fangc31}`,
  lines 245--321).
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Coprime Odd-Denominator Sum Reduction (`\label{fangc24}`--`\label{fangc25}`) -/

private noncomputable def coprimeOddSum (p r m s : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (p ^ (r - s) * m),
    aperyBinomSq (p ^ (r - s) * m) l *
      ∑ k ∈ (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun k ↦ ¬ p ∣ (2 * k + 1)),
        ((2 * k + 1 : ℚ)⁻¹)

private lemma coprimeOddSum_zero (p r m : ℕ) :
    coprimeOddSum p r m 0 =
      ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ ¬ p ∣ (2 * k + 1)),
        aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) := by
  dsimp only [coprimeOddSum]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
  rw [hIco, Finset.filter_singleton]
  split_ifs <;> simp

private lemma coprimeOddSum_step {p r m s : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (2 * r)) (coprimeOddSum p r m (s - 1)) (coprimeOddSum p r m s) := by
  dsimp only [coprimeOddSum]
  have hSplit : p ^ (r - (s - 1)) * m = p ^ 1 * (p ^ (r - s) * m) := by
    have hExp : r - (s - 1) = (r - s) + 1 := by omega
    rw [hExp, pow_succ']; ring
  rw [hSplit, sum_range_mul_prime_pow_partition hp.out.pos 1 (p ^ (r - s) * m)]
  simp only [pow_one]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  have hStep : Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
        aperyBinomSq (p ^ (r - (s - 1)) * m) k *
          ∑ j ∈ (Finset.Ico (k * p ^ (s - 1)) ((k + 1) * p ^ (s - 1))).filter
            (fun j ↦ ¬ p ∣ (2 * j + 1)), ((2 * j + 1 : ℚ)⁻¹))
      (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
        aperyBinomSq (p ^ (r - s) * m) l *
          ∑ j ∈ (Finset.Ico (k * p ^ (s - 1)) ((k + 1) * p ^ (s - 1))).filter
            (fun j ↦ ¬ p ∣ (2 * j + 1)), ((2 * j + 1 : ℚ)⁻¹)) := by
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    have hkDiv : k / p = l := div_prime_eq_of_mem_Ico_one hp.out.pos hk
    have hBin := aperyBinomSq_step_modEq (p := p) (t := r - (s - 1)) (m := m)
      (by omega) hm k
    have hSub : r - (s - 1) - 1 = r - s := by omega
    rw [hSub, hkDiv] at hBin
    have hBinSimple : Rat.QModEq (p ^ (2 * (r - (s - 1))))
        (aperyBinomSq (p ^ (r - (s - 1)) * m) k) (aperyBinomSq (p ^ (r - s) * m) l) := by
      refine (hBin.of_dvd (pow_dvd_pow p (by omega : 2 * (r - (s - 1)) ≤ 4 * (r - (s - 1))))).trans
        ?_
      set T : ℚ := ∑ i ∈ (Finset.Icc 1 k).filter (fun i ↦ ¬ p ∣ i),
        ((m : ℚ) ^ 2 * (((i : ℚ) ^ 2)⁻¹))
      have hTInt : Rat.IsModIntegral (p ^ (2 * (r - (s - 1)))) T := by
        refine Rat.isModIntegral_sum _ _ fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        have hCop := ((hp.out.coprime_iff_not_dvd.mpr hi.2).symm.pow_left 2).pow_right
          (2 * (r - (s - 1)))
        simpa [Nat.cast_pow] using ((Rat.isModIntegral_natCast _ m).pow 2).mul
          ((Rat.isModIntegral_one _).div_natCast (pow_ne_zero 2 (by omega)) hCop)
      have hRem0 : Rat.QModEq (p ^ (2 * (r - (s - 1))))
          ((p : ℚ) ^ (2 * (r - (s - 1))) *
            (-2 * aperyBinomSq (p ^ (r - s) * m) l * T)) 0 := by
        have hBase := Rat.qModEq_mul_prime_pow_zero
          (((Rat.isModIntegral_intCast p (-2)).mul
            (isModIntegral_aperyBinomSq p (p ^ (r - s) * m) l)).mul
              (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : 2 * (r - (s - 1)) ≠ 0))
                hTInt))
          (le_refl (2 * (r - (s - 1))))
        exact hBase.congr (by push_cast; ring) rfl
      refine ((Rat.QModEq.refl _ (aperyBinomSq (p ^ (r - s) * m) l)).add hRem0).congr ?_
        (add_zero _)
      dsimp only [T]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum]
      ring
    rcases eq_or_ne s 1 with rfl | hs2
    · have hELe : 2 * r ≤ 2 * (r - (1 - 1)) := by omega
      have hInnerInt : Rat.IsModIntegral (p ^ (2 * r))
          (∑ j ∈ (Finset.Ico (k * 1) ((k + 1) * 1)).filter (fun j ↦ ¬ p ∣ (2 * j + 1)),
            ((2 * j + 1 : ℚ)⁻¹)) := by
        refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right (2 * r)
        have hCast : (2 * (j : ℚ) + 1) = ((2 * j + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hCast]
        simpa using (Rat.isModIntegral_one (p ^ (2 * r))).div_natCast (by omega) hCop
      exact ((hBinSimple.of_dvd (pow_dvd_pow p hELe)).mul_right hInnerInt)
    · have hInnerZero := sum_Ico_odd_coprime_inv_modEq_zero (p := p) (r := s - 1) hp5
        (by omega) k
      have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * (s - 1))
        (isModIntegral_aperyBinomSq p _ _) (isModIntegral_aperyBinomSq p _ _)
        hBinSimple hInnerZero
      have hELe : 2 * r ≤ 2 * (r - (s - 1)) + 2 * (s - 1) := by omega
      exact hTot.of_dvd (pow_dvd_pow p hELe)
  have hSplit' : p * (p ^ (r - s) * m) = p ^ (r - (s - 1)) * m := by rw [hSplit, pow_one]
  rw [hSplit']
  refine hStep.congr rfl ?_
  rw [← Finset.mul_sum]
  congr 1
  have hPs : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
  have hBiUnion : (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun j ↦ ¬ p ∣ (2 * j + 1)) =
      (Finset.Ico (l * p) ((l + 1) * p)).biUnion
        (fun k ↦ (Finset.Ico (k * p ^ (s - 1)) ((k + 1) * p ^ (s - 1))).filter
          (fun j ↦ ¬ p ∣ (2 * j + 1))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion]
    refine ⟨fun ⟨⟨hLo, hHi⟩, hnd⟩ ↦ ?_, fun ⟨k, ⟨hk1, hk2⟩, ⟨hj1, hj2⟩, hnd⟩ ↦ ?_⟩
    · refine ⟨j / p ^ (s - 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩, hnd⟩
      · rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.out.pos)]
        calc l * p * p ^ (s - 1) = l * p ^ s := by rw [hPs]; ring
          _ ≤ j := hLo
      · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.out.pos)]
        calc j < (l + 1) * p ^ s := hHi
          _ = (l + 1) * p * p ^ (s - 1) := by rw [hPs]; ring
      · exact Nat.div_mul_le_self j (p ^ (s - 1))
      · exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.out.pos)).mp
          (Nat.lt_succ_self (j / p ^ (s - 1)))
    · refine ⟨⟨?_, ?_⟩, hnd⟩
      · calc l * p ^ s = (l * p) * p ^ (s - 1) := by rw [hPs]; ring
          _ ≤ k * p ^ (s - 1) := Nat.mul_le_mul_right _ hk1
          _ ≤ j := hj1
      · calc j < (k + 1) * p ^ (s - 1) := hj2
          _ ≤ ((l + 1) * p) * p ^ (s - 1) := Nat.mul_le_mul_right _ hk2
          _ = (l + 1) * p ^ s := by rw [hPs]; ring
  rw [hBiUnion, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hNe
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
  have h1 : j / p ^ (s - 1) = k₁ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj1.1.1, by rw [Nat.succ_mul] at hj1; omega⟩
  have h2 : j / p ^ (s - 1) = k₂ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj2.1.1, by rw [Nat.succ_mul] at hj2; omega⟩
  exact hNe (h1.symm.trans h2)

private lemma coprimeOddSum_modEq_zero {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (2 * r)) (coprimeOddSum p r m 0) 0 := by
  have hChain : ∀ s : ℕ, s ≤ r →
      Rat.QModEq (p ^ (2 * r)) (coprimeOddSum p r m 0) (coprimeOddSum p r m s) := by
    intro s
    induction s with
    | zero => intro _; exact Rat.QModEq.refl _ _
    | succ s ih =>
      intro hs
      exact (ih (by omega)).trans
        (by simpa using coprimeOddSum_step hp5 (by omega) hs hm)
  refine (hChain r (le_refl r)).trans ?_
  dsimp only [coprimeOddSum]
  rw [Nat.sub_self, pow_zero, one_mul, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  have hHarm := sum_Ico_odd_coprime_inv_modEq_zero (p := p) (r := r) hp5 hr l
  exact (hHarm.mul_left (isModIntegral_aperyBinomSq _ _ _)).congr rfl (mul_zero _)

/-! ### 2. Centered-Index Difference Sum Reduction (`\label{fangc27}`--`\label{fangc31}`) -/

private noncomputable def aperyHalfDiffSum (p r m s L : ℕ) : ℚ :=
  ∑ l ∈ Finset.range L,
    ((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * (l : ℚ) + 1)) *
      (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
        aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l))

private lemma halfIdx_add_of_odd {p : ℕ} (hpOdd : p % 2 = 1) (a t j : ℕ) :
    halfIdx p a (halfIdx p t j) = halfIdx p (a + t) j := by
  induction t generalizing a j with
  | zero => rw [halfIdx_zero, add_zero]
  | succ t ih =>
    have hStep : halfIdx p (t + 1) j = halfIdx p t (halfIdx p 1 j) :=
      (halfIdx_halfIdx_one hpOdd j).symm
    rw [hStep, ih, halfIdx_halfIdx_one hpOdd j, Nat.add_assoc]

private lemma aperyHalfDiffSum_step {p r m s L : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hs1 : 1 ≤ s) (hsr : s ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 1))
      (aperyHalfDiffSum p r m s (p * L))
      (aperyHalfDiffSum p r m (s + 1) L) := by
  have hpOdd : p % 2 = 1 := by obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two (by omega); omega
  have h2not : ¬ p ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
  dsimp only [aperyHalfDiffSum]
  rw [show p * L = p ^ 1 * L by ring, sum_range_mul_prime_pow_partition hp.out.pos 1 L]
  simp only [pow_one]
  refine Rat.QModEq.sum _ fun j _ ↦ ?_
  set H := (p - 1) / 2
  have hMH : 2 * H + 1 = p := by dsimp only [H]; omega
  have hMidMem : j * p + H ∈ Finset.Ico (j * p) ((j + 1) * p) := by
    rw [Finset.mem_Ico]; refine ⟨by omega, ?_⟩; rw [Nat.succ_mul]; omega
  have hMidDvd : p ∣ 2 * (j * p + H) + 1 := by
    have hEq : 2 * (j * p + H) + 1 = p * (2 * j + 1) := by
      calc 2 * (j * p + H) + 1 = 2 * j * p + (2 * H + 1) := by ring
        _ = 2 * j * p + p := by rw [hMH]
        _ = p * (2 * j + 1) := by ring
    rw [hEq]
    exact dvd_mul_right p (2 * j + 1)
  have hNotDvdOfNe : ∀ l ∈ Finset.Ico (j * p) ((j + 1) * p),
      l ≠ j * p + H → ¬ p ∣ (2 * l + 1) := by
    intro l hl hNe hd
    rw [Finset.mem_Ico, Nat.succ_mul] at hl
    rcases le_or_gt (j * p + H) l with hLe | hGt
    · have h1 : p ∣ 2 * l + 1 - (2 * (j * p + H) + 1) :=
        (Nat.dvd_sub_iff_left (by omega : 2 * (j * p + H) + 1 ≤ 2 * l + 1) hMidDvd).mpr hd
      have hEq : 2 * l + 1 - (2 * (j * p + H) + 1) = 2 * (l - (j * p + H)) := by omega
      rw [hEq] at h1
      have := (hp.out.dvd_mul.mp h1).resolve_left h2not
      have hLt : l - (j * p + H) < p := by dsimp only [H] at hl ⊢; omega
      have h0 : l - (j * p + H) = 0 := Nat.eq_zero_of_dvd_of_lt this hLt
      dsimp only [H] at hLe hNe h0; omega
    · have h2 : p ∣ (2 * (j * p + H) + 1) - (2 * l + 1) :=
        (Nat.dvd_sub_iff_left (by omega : 2 * l + 1 ≤ 2 * (j * p + H) + 1) hd).mpr hMidDvd
      have hEq : (2 * (j * p + H) + 1) - (2 * l + 1) = 2 * ((j * p + H) - l) := by omega
      rw [hEq] at h2
      have := (hp.out.dvd_mul.mp h2).resolve_left h2not
      have hLt : (j * p + H) - l < p := by dsimp only [H]; omega
      have h0 : (j * p + H) - l = 0 := Nat.eq_zero_of_dvd_of_lt this hLt
      dsimp only [H] at hGt h0; omega
  have hMidEq : j * p + H = halfIdx p 1 j := by
    rw [halfIdx_def]
    dsimp only [H]
    simp only [pow_one]
  have hSplitSingle :
      ∑ l ∈ Finset.Ico (j * p) ((j + 1) * p),
        ((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * (l : ℚ) + 1)) *
          (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l)) =
      (((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * ((j * p + H : ℕ) : ℚ) + 1)) *
          (aperyBinomSq (p ^ r * m) (halfIdx p s (j * p + H)) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) (j * p + H)))) +
        ∑ l ∈ (Finset.Ico (j * p) ((j + 1) * p)).erase (j * p + H),
          ((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * (l : ℚ) + 1)) *
            (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
              aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l)) :=
    (Finset.add_sum_erase _ _ hMidMem).symm
  rw [hSplitSingle]
  have hMidTermEq :
      ((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * ((j * p + H : ℕ) : ℚ) + 1)) *
          (aperyBinomSq (p ^ r * m) (halfIdx p s (j * p + H)) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) (j * p + H))) =
        ((m : ℚ) * (p : ℚ) ^ (r + 1 - (s + 1)) / (2 * (j : ℚ) + 1)) *
          (aperyBinomSq (p ^ r * m) (halfIdx p (s + 1) j) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s + 1 - 1) j)) := by
    rw [hMidEq, halfIdx_halfIdx_one hpOdd j, halfIdx_halfIdx_one hpOdd j, Nat.sub_add_cancel hs1]
    have hDenNat : ((2 * (halfIdx p 1 j) + 1 : ℕ) : ℚ) =
        (2 * (j : ℚ) + 1) * (p : ℚ) := by
      rw [two_mul_halfIdx_add_one hpOdd, pow_one]; push_cast; ring
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hjQ0 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
    have hPowStep : (p : ℚ) ^ (r + 1 - s) = (p : ℚ) ^ (r + 1 - (s + 1)) * (p : ℚ) := by
      have : r + 1 - s = (r + 1 - (s + 1)) + 1 := by omega
      rw [this, pow_succ]
    have hCast2 : (2 * ((halfIdx p 1 j : ℕ) : ℚ) + 1) =
        ((2 * (halfIdx p 1 j) + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hCast2, hDenNat, hPowStep]
    congr 1
    field_simp [hpQ0, hjQ0]
  rw [hMidTermEq]
  have hErase0 : Rat.QModEq (p ^ (3 * r + 1))
      (∑ l ∈ (Finset.Ico (j * p) ((j + 1) * p)).erase (j * p + H),
        ((m : ℚ) * (p : ℚ) ^ (r + 1 - s) / (2 * (l : ℚ) + 1)) *
          (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l))) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun l hl ↦ ?_
    rw [Finset.mem_erase] at hl
    have hNotDvd := hNotDvdOfNe l hl.2 hl.1
    have hCop : (2 * l + 1).Coprime p := (hp.out.coprime_iff_not_dvd.mpr hNotDvd).symm
    have hDenInt : Rat.IsModIntegral p ((2 * (l : ℚ) + 1)⁻¹) := by
      have hCast : (2 * (l : ℚ) + 1) = ((2 * l + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hCast]
      simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop
    have hCoefInt : Rat.IsModIntegral p ((m : ℚ) / (2 * (l : ℚ) + 1)) := by
      rw [div_eq_mul_inv]
      exact (Rat.isModIntegral_natCast p m).mul hDenInt
    have hDiffMod : Rat.QModEq (p ^ (2 * r + s))
        (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l)) 0 := by
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
      have hStep := aperyBinomSq_step_modEq (p := p) (t := r) (m := m) (by omega) hm1
        (halfIdx p s l)
      rw [halfIdx_div_prime hp.out.pos hs1 l] at hStep
      have hHarm : Rat.QModEq (p ^ s)
          (∑ j ∈ (Finset.Icc 1 (halfIdx p s l)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) 0 :=
        sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero (p := p) (s := s) hp5 hs1 l
      have hStepSub : Rat.QModEq (p ^ (4 * r))
          (aperyBinomSq (p ^ r * m) (halfIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l))
          (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l) *
            ∑ i ∈ (Finset.Icc 1 (halfIdx p s l)).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
        refine (hStep.sub (Rat.QModEq.refl _ _)).congr rfl ?_
        have hCancel :
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l) *
              (1 - 2 * ∑ i ∈ (Finset.Icc 1 (halfIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
                ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) -
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l) =
            -aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l) *
              (2 * ∑ i ∈ (Finset.Icc 1 (halfIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
                ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) := by ring
        rw [hCancel, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hRhs0 : Rat.QModEq (p ^ (2 * r + s))
          (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l) *
            ∑ i ∈ (Finset.Icc 1 (halfIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
              (((i : ℚ) ^ 2)⁻¹)) 0 := by
        have hPreCoeff : Rat.IsModIntegral p
            (-2 * (m : ℚ) ^ 2 * aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l)) :=
          ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
            (isModIntegral_aperyBinomSq p _ _)
        have hPre0 : Rat.QModEq (p ^ (2 * r))
            ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
              aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l))) 0 :=
          Rat.qModEq_mul_prime_pow_zero hPreCoeff (le_refl (2 * r))
        have hPreInt : Rat.IsModIntegral p
            ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
              aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (s - 1) l))) :=
          ((Rat.isModIntegral_natCast p p).pow _).mul hPreCoeff
        have hProd0 := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ s) hPreInt
          (Rat.isModIntegral_zero p) hPre0 hHarm
        exact hProd0.congr (by ring) (zero_mul _)
      exact (hStepSub.of_dvd (pow_dvd_pow p (by omega : 2 * r + s ≤ 4 * r))).trans hRhs0
    have hPreLiftInt : Rat.IsModIntegral p
        ((p : ℚ) ^ (r + 1 - s) * ((m : ℚ) / (2 * (l : ℚ) + 1))) :=
      ((Rat.isModIntegral_natCast p p).pow _).mul hCoefInt
    have hLift := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * r + s) hPreLiftInt
      (Rat.isModIntegral_zero p)
      (Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl (r + 1 - s))) hDiffMod
    have hExp : (r + 1 - s) + (2 * r + s) = 3 * r + 1 := by omega
    rw [hExp] at hLift
    exact hLift.congr (by ring) (zero_mul _)
  exact ((Rat.QModEq.refl _ _).add hErase0).congr rfl (add_zero _)

private lemma aperyHalfDiffSum_eq_r {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 1))
      (aperyHalfDiffSum p r m 1 (p ^ (r - 1) * m))
      (aperyHalfDiffSum p r m r m) := by
  have hChain : ∀ k : ℕ, k ≤ r - 1 →
      Rat.QModEq (p ^ (3 * r + 1))
        (aperyHalfDiffSum p r m 1 (p ^ (r - 1) * m))
        (aperyHalfDiffSum p r m (k + 1) (p ^ (r - 1 - k) * m)) := by
    intro k
    induction k with
    | zero => intro _; exact Rat.QModEq.refl _ _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have hSplit : p ^ (r - 1 - k) * m = p * (p ^ (r - 1 - (k + 1)) * m) := by
        have hExp : r - 1 - k = (r - 1 - (k + 1)) + 1 := by omega
        rw [hExp, pow_succ']; ring
      rw [hSplit]
      exact aperyHalfDiffSum_step hp5 hr (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ r) hm
  have hEnd := hChain (r - 1) (le_refl (r - 1))
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hr0 : r - 1 - (r - 1) = 0 := Nat.sub_self (r - 1)
  rwa [hr1, hr0, pow_zero, one_mul] at hEnd

private lemma aperyHalfDiffSum_r_modEq_zero {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 1)) (aperyHalfDiffSum p r m r m) 0 := by
  have hpOdd : p % 2 = 1 := by obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two (by omega); omega
  dsimp only [aperyHalfDiffSum]
  rw [show r + 1 - r = 1 by omega, pow_one, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  set t := padicValNat p (2 * l + 1)
  set u := Nat.divMaxPow (2 * l + 1) p
  have hProdU : p ^ t * u = 2 * l + 1 := by
    rw [mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat p (2 * l + 1)
  have hNotDvdU : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp.out.one_lt (by omega : 2 * l + 1 ≠ 0)
  have hOddPt : p ^ t % 2 = 1 := by
    rw [Nat.pow_mod, hpOdd, one_pow]; norm_num
  have hOddU : u % 2 = 1 := by
    have hMod2 := congrArg (· % 2) hProdU
    rw [Nat.mul_mod, hOddPt, one_mul, Nat.mod_mod] at hMod2
    omega
  set j := (u - 1) / 2
  have huEq : 2 * j + 1 = u := by dsimp only [j]; omega
  have hlEq : l = halfIdx p t j := by
    have h2 : 2 * l + 1 = 2 * halfIdx p t j + 1 := by
      rw [two_mul_halfIdx_add_one hpOdd, huEq, mul_comm u (p ^ t), hProdU]
    omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht1
  · have hNotDvdL : ¬ p ∣ (2 * l + 1) := by
      rw [← hProdU, ht0, pow_zero, one_mul]
      exact hNotDvdU
    have hCop : (2 * l + 1).Coprime p := (hp.out.coprime_iff_not_dvd.mpr hNotDvdL).symm
    have hDenInt : Rat.IsModIntegral p ((2 * (l : ℚ) + 1)⁻¹) := by
      have hCast : (2 * (l : ℚ) + 1) = ((2 * l + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hCast]
      simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop
    have hCoefInt : Rat.IsModIntegral p ((m : ℚ) / (2 * (l : ℚ) + 1)) := by
      rw [div_eq_mul_inv]
      exact (Rat.isModIntegral_natCast p m).mul hDenInt
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
    have hStep := aperyBinomSq_step_modEq (p := p) (t := r) (m := m) hr hm1 (halfIdx p r l)
    rw [halfIdx_div_prime hp.out.pos hr l] at hStep
    have hHarm : Rat.QModEq (p ^ r)
        (∑ j ∈ (Finset.Icc 1 (halfIdx p r l)).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) 0 :=
      sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero (p := p) (s := r) hp5 hr l
    have hStepSub : Rat.QModEq (p ^ (4 * r))
        (aperyBinomSq (p ^ r * m) (halfIdx p r l) -
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l))
        (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l) *
          ∑ i ∈ (Finset.Icc 1 (halfIdx p r l)).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
      refine (hStep.sub (Rat.QModEq.refl _ _)).congr rfl ?_
      have hCancel :
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l) *
            (1 - 2 * ∑ i ∈ (Finset.Icc 1 (halfIdx p r l)).filter (fun i ↦ ¬ p ∣ i),
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) -
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l) =
          -aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l) *
            (2 * ∑ i ∈ (Finset.Icc 1 (halfIdx p r l)).filter (fun i ↦ ¬ p ∣ i),
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) := by ring
      rw [hCancel, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hRhs0 : Rat.QModEq (p ^ (3 * r))
        (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l) *
          ∑ i ∈ (Finset.Icc 1 (halfIdx p r l)).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) 0 := by
      have hPreCoeff : Rat.IsModIntegral p
          (-2 * (m : ℚ) ^ 2 * aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l)) :=
        ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
          (isModIntegral_aperyBinomSq p _ _)
      have hPre0 : Rat.QModEq (p ^ (2 * r))
          ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l))) 0 :=
        Rat.qModEq_mul_prime_pow_zero hPreCoeff (le_refl (2 * r))
      have hPreInt : Rat.IsModIntegral p
          ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l))) :=
        ((Rat.isModIntegral_natCast p p).pow _).mul hPreCoeff
      have hProd0 := qModEq_mul_of_right_modEq_zero hr hPreInt (Rat.isModIntegral_zero p)
        hPre0 hHarm
      have hExp3r : 2 * r + r = 3 * r := by omega
      rw [hExp3r] at hProd0
      exact hProd0.congr (by ring) (zero_mul _)
    have hDiff3r : Rat.QModEq (p ^ (3 * r))
        (aperyBinomSq (p ^ r * m) (halfIdx p r l) -
          aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r - 1) l)) 0 :=
      (hStepSub.of_dvd (pow_dvd_pow p (by omega : 3 * r ≤ 4 * r))).trans hRhs0
    have hPreLiftInt : Rat.IsModIntegral p ((p : ℚ) ^ 1 * ((m : ℚ) / (2 * (l : ℚ) + 1))) :=
      ((Rat.isModIntegral_natCast p p).pow 1).mul hCoefInt
    have hLift := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 3 * r) hPreLiftInt
      (Rat.isModIntegral_zero p)
      (Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl 1)) hDiff3r
    have hExp : 1 + 3 * r = 3 * r + 1 := by omega
    rw [hExp] at hLift
    exact hLift.congr (by ring) (zero_mul _)
  · set t' := t - 1
    have hHalfR : halfIdx p r l = halfIdx p (r + 1 + t') j := by
      rw [hlEq, halfIdx_add_of_odd hpOdd, show r + t = r + 1 + t' by omega]
    have hHalfR1 : halfIdx p (r - 1) l = halfIdx p (r + t') j := by
      rw [hlEq, halfIdx_add_of_odd hpOdd, show r - 1 + t = r + t' by omega]
    rw [hHalfR, hHalfR1]
    have hDiffMod := aperyBinomSq_halfIdx_diff_modEq (p := p) (r := r) (m := m) (t := t') (j := j)
      hp5 hr hm
    set d : ℚ := aperyBinomSq (p ^ r * m) (halfIdx p (r + 1 + t') j) -
      aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t') j)
    have hdCop : d.den.Coprime (p ^ (3 * r + 1)) := by
      have h1 := hDiffMod.1
      rw [sub_zero] at h1
      exact h1.coprime_dvd_right (pow_dvd_pow p (by omega : 3 * r + 1 ≤ 3 * r + 1 + t'))
    obtain ⟨w, hw⟩ := hDiffMod.2
    rw [sub_zero] at hw
    have hDenNat : ((2 * l + 1 : ℕ) : ℚ) = ((p ^ t : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) := by
      rw [← hProdU, ← huEq]; push_cast; ring
    have hDenCast : (2 * (l : ℚ) + 1) = ((p ^ t : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) := by
      have : (2 * (l : ℚ) + 1) = ((2 * l + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [this, hDenNat]
    have hPtNe0 : ((p ^ t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero t hp.out.ne_zero)
    have hdNumQ : (d.num : ℚ) = ((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ) := by
      have hwQ : (d.num : ℚ) = ((p ^ (3 * r + 1 + t') : ℕ) : ℚ) * (w : ℚ) := by
        exact_mod_cast hw
      have hExpT : 3 * r + 1 + t' = 3 * r + t := by dsimp only [t']; omega
      rwa [hExpT] at hwQ
    have hdEq : d = (((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ)) / (d.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den d]
      conv_lhs => rw [hdNumQ]
    have hTermEq :
        ((m : ℚ) * (p : ℚ) / (2 * (l : ℚ) + 1)) * d - 0 =
          ((((m : ℤ) * ((p ^ (3 * r + 1) : ℕ) : ℤ) * w : ℤ)) : ℚ) /
            ((((2 * j + 1) * d.den : ℕ)) : ℚ) := by
      rw [sub_zero, hDenCast]
      conv_lhs => rw [hdEq]
      rw [div_mul_div_comm]
      have hCancel :
          ((m : ℚ) * (p : ℚ) * (((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ))) /
            (((p ^ t : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) * (d.den : ℚ)) =
          ((m : ℚ) * ((p ^ (3 * r + 1) : ℕ) : ℚ) * (w : ℚ)) /
            (((2 * j + 1 : ℕ) : ℚ) * (d.den : ℚ)) := by
        have hPowBal :
            (p : ℚ) * ((p ^ (3 * r + t) : ℕ) : ℚ) =
            ((p ^ (3 * r + 1) : ℕ) : ℚ) * ((p ^ t : ℕ) : ℚ) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_succ', ← pow_add]
          congr 2
          omega
        have hNumSwap :
            (m : ℚ) * (p : ℚ) * (((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ)) =
            ((p ^ t : ℕ) : ℚ) * ((m : ℚ) * ((p ^ (3 * r + 1) : ℕ) : ℚ) * (w : ℚ)) := by
          calc (m : ℚ) * (p : ℚ) * (((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ)) =
                (m : ℚ) * ((p : ℚ) * ((p ^ (3 * r + t) : ℕ) : ℚ)) * (w : ℚ) := by ring
            _ = (m : ℚ) * (((p ^ (3 * r + 1) : ℕ) : ℚ) * ((p ^ t : ℕ) : ℚ)) * (w : ℚ) := by
                rw [hPowBal]
            _ = ((p ^ t : ℕ) : ℚ) * ((m : ℚ) * ((p ^ (3 * r + 1) : ℕ) : ℚ) * (w : ℚ)) := by
                ring
        have hDenSwap :
            ((p ^ t : ℕ) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) * (d.den : ℚ) =
            ((p ^ t : ℕ) : ℚ) * (((2 * j + 1 : ℕ) : ℚ) * (d.den : ℚ)) := by ring
        rw [hNumSwap, hDenSwap, mul_div_mul_left _ _ hPtNe0]
      have hNumZ :
          ((m : ℚ) * ((p ^ (3 * r + 1) : ℕ) : ℚ) * (w : ℚ)) =
          ((((m : ℤ) * ((p ^ (3 * r + 1) : ℕ) : ℤ) * w : ℤ)) : ℚ) := by
        push_cast; rfl
      have hDenZ :
          (((2 * j + 1 : ℕ) : ℚ) * (d.den : ℚ)) =
          ((((2 * j + 1) * d.den : ℕ)) : ℚ) := by
        push_cast; rfl
      rw [hCancel, hNumZ, hDenZ]
    have hCopU : ((2 * j + 1) * d.den).Coprime (p ^ (3 * r + 1)) := by
      have hNotDvdJ : ¬ p ∣ (2 * j + 1) := by rwa [huEq]
      exact ((hp.out.coprime_iff_not_dvd.mpr hNotDvdJ).symm.pow_right (3 * r + 1)).mul_left hdCop
    have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
      (Nat.mul_ne_zero (by omega) d.den_ne_zero) hCopU hTermEq
    refine ⟨hPair.1, hPair.2 ?_⟩
    refine ⟨(m : ℤ) * w, ?_⟩
    ring

/-! ### 3. Proof of Theorem 1.1, First Supercongruence (`\label{fangc2}`) -/

private theorem apery_linear_supercongruence_prime_pow {p r m : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 1))
      ((1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
        ((∑ k ∈ Finset.range (p ^ r * m),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (p : ℚ) *
            ∑ k ∈ Finset.range (p ^ (r - 1) * m),
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)))
      0 := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  have hPosN : 1 ≤ p ^ (r - 1) * m := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hm1
  have hPosPN : 1 ≤ p ^ r * m := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hm1
  have hSunPN := one_div_mul_sum_aperyNumber_eq_div hPosPN
  have hSunN := one_div_mul_sum_aperyNumber_eq_div hPosN
  have hSplit :
      (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
        ((∑ k ∈ Finset.range (p ^ r * m),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (p : ℚ) *
            ∑ k ∈ Finset.range (p ^ (r - 1) * m),
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) =
      (m : ℚ) * (p : ℚ) ^ (r + 1) *
          ∑ k ∈ Finset.range (p ^ r * m),
            aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) -
        (m : ℚ) * (p : ℚ) ^ r *
          ∑ k ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ (r - 1) * m) k * ((2 * k + 1 : ℚ)⁻¹) := by
    have hn0 : ((p ^ (r - 1) * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpnEq : ((p ^ r * m : ℕ) : ℚ) = (p : ℚ) * ((p ^ (r - 1) * m : ℕ) : ℚ) := by
      have : p ^ r * m = p * (p ^ (r - 1) * m) := by
        rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]; ring
      rw [this, Nat.cast_mul]
    have hSum1 : (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
        ∑ k ∈ Finset.range (p ^ r * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ) =
        (m : ℚ) * (p : ℚ) ^ (r + 1) *
          ∑ k ∈ Finset.range (p ^ r * m),
            aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) := by
      have hMul := congrArg ((p : ℚ) * ·) hSunPN
      have hL : (p : ℚ) * ((1 / ((p ^ r * m : ℕ) : ℚ)) *
          ∑ k ∈ Finset.range (p ^ r * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) =
          (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
            ∑ k ∈ Finset.range (p ^ r * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ) := by
        rw [hpnEq]; field_simp [hn0]
      rw [hL] at hMul
      rw [hMul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [aperyBinomSq_def]
      push_cast
      rw [pow_succ]
      ring
    have hSum2 : (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) * ((p : ℚ) *
        ∑ k ∈ Finset.range (p ^ (r - 1) * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) =
        (m : ℚ) * (p : ℚ) ^ r *
          ∑ k ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ (r - 1) * m) k * ((2 * k + 1 : ℚ)⁻¹) := by
      have hMul := congrArg ((p : ℚ) * ·) hSunN
      have hL : (p : ℚ) * ((1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
          ∑ k ∈ Finset.range (p ^ (r - 1) * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) =
          (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) * ((p : ℚ) *
            ∑ k ∈ Finset.range (p ^ (r - 1) * m), ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) := by
        ring
      rw [hL] at hMul
      rw [hMul, Finset.mul_sum, Finset.mul_sum]
      have hPrQ : (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [aperyBinomSq_def]
      push_cast
      rw [hPrQ]
      ring
    rw [mul_sub, hSum1, hSum2]
  rw [hSplit]
  have hPartSplit :
      (m : ℚ) * (p : ℚ) ^ (r + 1) *
          ∑ k ∈ Finset.range (p ^ r * m),
            aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) -
        (m : ℚ) * (p : ℚ) ^ r *
          ∑ k ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ (r - 1) * m) k * ((2 * k + 1 : ℚ)⁻¹) =
      (m : ℚ) * (p : ℚ) ^ (r + 1) * coprimeOddSum p r m 0 +
        aperyHalfDiffSum p r m 1 (p ^ (r - 1) * m) := by
    rw [coprimeOddSum_zero]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ r * m))
      (fun k ↦ ¬ p ∣ (2 * k + 1))]
    simp only [not_not]
    have hpOdd : p % 2 = 1 := by obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two (by omega); omega
    have hDvdBij :
        (m : ℚ) * (p : ℚ) ^ (r + 1) *
          ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ p ∣ (2 * k + 1)),
            aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) =
        ∑ l ∈ Finset.range (p ^ (r - 1) * m),
          ((m : ℚ) * (p : ℚ) ^ r / (2 * (l : ℚ) + 1)) *
            aperyBinomSq (p ^ r * m) (halfIdx p 1 l) := by
      have hSumBij :
          ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ p ∣ (2 * k + 1)),
            aperyBinomSq (p ^ r * m) k * ((2 * k + 1 : ℚ)⁻¹) =
          ∑ l ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ r * m) (halfIdx p 1 l) * ((2 * (halfIdx p 1 l) + 1 : ℚ)⁻¹) := by
        refine (Finset.sum_nbij' (fun l ↦ halfIdx p 1 l) (fun k ↦ k / p) ?_ ?_ ?_ ?_ ?_).symm
        · intro l hl
          rw [Finset.mem_range] at hl
          rw [Finset.mem_filter, Finset.mem_range]
          have hLt : halfIdx p 1 l < p ^ r * m := by
            rw [halfIdx_def]; simp only [pow_one]
            have hPr : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hr]
            have hSubLt : (p - 1) / 2 < p := by omega
            nlinarith
          have hDvd : p ∣ 2 * halfIdx p 1 l + 1 := by
            rw [two_mul_halfIdx_add_one hpOdd, pow_one]; exact dvd_mul_left p _
          exact ⟨hLt, hDvd⟩
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]
          have hPr : p ^ r * m = (p ^ (r - 1) * m) * p := by
            rw [show p ^ r = p ^ (r - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hr]]; ring
          exact (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (hPr ▸ hk.1)
        · intro l _; simpa [halfIdx_zero] using halfIdx_div_prime hp.out.pos (le_refl 1) l
        · intro k hk
          rw [Finset.mem_filter] at hk
          obtain ⟨q, hq⟩ := hk.2
          have hOddQ : q % 2 = 1 := by
            have hMod2 := congrArg (· % 2) hq
            rw [Nat.mul_mod, hpOdd, one_mul, Nat.mod_mod] at hMod2
            omega
          have hqEq : 2 * (k / p) + 1 = q := by
            have hP : p = 2 * ((p - 1) / 2) + 1 := by omega
            have hQ : q = 2 * (q / 2) + 1 := by omega
            have hkDecomp : k = (p - 1) / 2 + (q / 2) * p := by nlinarith [hq, hP, hQ]
            have hDiv : k / p = q / 2 := by
              rw [hkDecomp, Nat.add_mul_div_right _ _ hp.out.pos,
                Nat.div_eq_of_lt (by omega : (p - 1) / 2 < p), zero_add]
            omega
          have h2 : 2 * halfIdx p 1 (k / p) + 1 = 2 * k + 1 := by
            rw [two_mul_halfIdx_add_one hpOdd, pow_one, hqEq, mul_comm, ← hq]
          omega
        · intro _ _; rfl
      rw [hSumBij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hDen : (2 * (halfIdx p 1 l : ℚ) + 1) = (2 * (l : ℚ) + 1) * (p : ℚ) := by
        have hCast : (2 * (halfIdx p 1 l : ℚ) + 1) = ((2 * halfIdx p 1 l + 1 : ℕ) : ℚ) := by
          push_cast; ring
        rw [hCast, two_mul_halfIdx_add_one hpOdd, pow_one]; push_cast; ring
      have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hlQ0 : (2 * (l : ℚ) + 1) ≠ 0 := by positivity
      rw [hDen, pow_succ]
      field_simp [hpQ0, hlQ0]
    rw [mul_add, hDvdBij, add_sub_assoc]
    congr 1
    dsimp only [aperyHalfDiffSum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, halfIdx_zero]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hPartSplit]
  have hFirst0 : Rat.QModEq (p ^ (3 * r + 1))
      ((m : ℚ) * (p : ℚ) ^ (r + 1) * coprimeOddSum p r m 0) 0 := by
    have hCoefInt : Rat.IsModIntegral p (m : ℚ) := Rat.isModIntegral_natCast p m
    have hPre0 : Rat.QModEq (p ^ (r + 1)) ((p : ℚ) ^ (r + 1) * (m : ℚ)) 0 :=
      Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl (r + 1))
    have hPreInt : Rat.IsModIntegral p ((p : ℚ) ^ (r + 1) * (m : ℚ)) :=
      ((Rat.isModIntegral_natCast p p).pow _).mul hCoefInt
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * r) hPreInt
      (Rat.isModIntegral_zero p) hPre0 (coprimeOddSum_modEq_zero hp5 hr hm1)
    have hExp : (r + 1) + 2 * r = 3 * r + 1 := by omega
    rw [hExp] at hTot
    exact hTot.congr (by ring) (zero_mul _)
  have hSecond0 : Rat.QModEq (p ^ (3 * r + 1))
      (aperyHalfDiffSum p r m 1 (p ^ (r - 1) * m)) 0 :=
    (aperyHalfDiffSum_eq_r hp5 hr hm).trans (aperyHalfDiffSum_r_modEq_zero hp5 hr hm)
  exact (hFirst0.add hSecond0).congr rfl (add_zero _)

/-- **Theorem 1.1, first supercongruence** (`\label{fangc2}` in `arXiv:2103.05830`): for any prime
$p \ge 5$ and any positive integer $n \ge 1$,
$$\frac{1}{n}\left(\sum_{k=0}^{pn-1}(2k+1)A_k - p\sum_{k=0}^{n-1}(2k+1)A_k\right)
  \equiv 0 \pmod{p^{4 + 3\nu_p(n)}}.$$ -/
theorem apery_linear_supercongruence {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    Rat.QModEq (p ^ (4 + 3 * padicValNat p n))
      ((1 / (n : ℚ)) *
        ((∑ k ∈ Finset.range (p * n),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (p : ℚ) *
            ∑ k ∈ Finset.range n,
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)))
      0 := by
  have hnNe0 : n ≠ 0 := by omega
  set v := padicValNat p n
  set m := Nat.divMaxPow n p
  set r := v + 1
  have hmNotDvd : ¬ p ∣ m := Nat.not_dvd_divMaxPow hp.out.one_lt hnNe0
  have hnSplit : n = p ^ (r - 1) * m := by
    dsimp only [r, v, m]
    rw [Nat.add_sub_cancel, mul_comm]
    exact (Nat.divMaxPow_mul_pow_padicValNat p n).symm
  have hpnSplit : p * n = p ^ r * m := by
    rw [hnSplit]
    dsimp only [r]
    rw [Nat.add_sub_cancel, pow_succ', mul_assoc]
  have hExp : 4 + 3 * padicValNat p n = 3 * r + 1 := by
    dsimp only [r, v]; omega
  rw [hExp, hpnSplit, hnSplit]
  exact apery_linear_supercongruence_prime_pow hp5 (by dsimp only [r]; omega) hmNotDvd

/-- `ZMod` formulation of Theorem 1.1, first supercongruence (`\label{fangc2}`). -/
theorem apery_linear_supercongruence_zmod {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    Rat.zmodOf (p ^ (4 + 3 * padicValNat p n))
      ((1 / (n : ℚ)) *
        ((∑ k ∈ Finset.range (p * n),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (p : ℚ) *
            ∑ k ∈ Finset.range n,
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ))) =
      0 := by
  have hMod := apery_linear_supercongruence hp5 hn
  have hZ := (Rat.qModEq_iff_zmodOf_eq (by simpa using hMod.1) (Rat.isModIntegral_zero _)).mp hMod
  rw [show Rat.zmodOf (p ^ (4 + 3 * padicValNat p n)) 0 = 0 by simp [Rat.zmodOf_def]] at hZ
  exact hZ

/-- Specialization of Theorem 1.1 (`\label{fangc2}`) at $n = 1$: for every prime $p \ge 5$,
$$\sum_{k=0}^{p-1} (2k + 1) A_k \equiv p \pmod{p^4}.$$ -/
theorem sum_two_mul_add_one_mul_aperyNumber_prime_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.range p, (2 * k + 1 : ℤ) * (aperyNumber k : ℤ)) ≡
      (p : ℤ) [ZMOD ((p : ℤ) ^ 4)] := by
  have hMod := apery_linear_supercongruence hp5 (le_refl 1)
  have hv1 : padicValNat p 1 = 0 := by simp [padicValNat]
  rw [hv1] at hMod
  simp only [mul_zero, add_zero, Nat.cast_one, one_div, inv_one, one_mul, mul_one,
    Finset.range_one, Finset.sum_singleton, aperyNumber_zero, Nat.zero_add] at hMod
  have hCast :
      (∑ k ∈ Finset.range p, ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) - (p : ℚ) =
        (((∑ k ∈ Finset.range p, (2 * k + 1 : ℤ) * (aperyNumber k : ℤ)) - (p : ℤ) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hCast, show (0 : ℚ) = ((0 : ℤ) : ℚ) by rfl, Rat.qModEq_intCast_iff] at hMod
  exact Int.modEq_iff_dvd.mpr (by simpa using Int.modEq_iff_dvd.mp hMod)

/-- Non-vacuity check of `apery_linear_supercongruence` at $p = 5$, $n = 1$. -/
theorem apery_linear_supercongruence_p5_n1 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Rat.QModEq (5 ^ (4 + 3 * padicValNat 5 1))
      ((1 / (1 : ℚ)) *
        ((∑ k ∈ Finset.range (5 * 1),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (5 : ℚ) *
            ∑ k ∈ Finset.range 1,
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact apery_linear_supercongruence (by decide) (le_refl 1)

/-- Non-vacuity check of `apery_linear_supercongruence` at $p = 5$, $n = 5$ ($\nu_5(5) = 1$,
modulus $5^7$). -/
theorem apery_linear_supercongruence_p5_n5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Rat.QModEq (5 ^ (4 + 3 * padicValNat 5 5))
      ((1 / (5 : ℚ)) *
        ((∑ k ∈ Finset.range (5 * 5),
            ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)) -
          (5 : ℚ) *
            ∑ k ∈ Finset.range 5,
              ((2 * k + 1 : ℕ) : ℚ) * (aperyNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact apery_linear_supercongruence (by decide) (by decide)

end Papers.arxiv_2103_05830
