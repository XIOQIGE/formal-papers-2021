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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1 (Second Supercongruence): Cubic Apéry Supercongruence

This module formalizes the second supercongruence of Theorem 1.1 (`\label{th1}`, equation
`\label{fangc6}`) and its $n = 1$ corollary (`\label{fangc1}`) from Yong Zhang, *Three
supercongruences for Apéry numbers or Franel numbers* (`arXiv:2103.05830`).

## Main declarations

- `Papers.«arxiv-2103.05830».apery_cubic_supercongruence`: for any prime $p \ge 5$ and any
  positive integer $n \ge 1$,
  $$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(2k+1)^3 A_k - p^3\sum_{k=0}^{n-1}(2k+1)^3 A_k\right)
    \equiv 0 \pmod{p^{6 + 3\nu_p(n)}}.$$
- `Papers.«arxiv-2103.05830».apery_cubic_supercongruence_zmod`: equivalent statement in
  `ZMod (p ^ (6 + 3 * padicValNat p n))` via `Rat.zmodOf`.
- `Papers.«arxiv-2103.05830».sum_cube_mul_aperyNumber_prime_modEq`: Guo--Zeng's supercongruence
  (`\label{fangc1}`), obtained by setting $n = 1$:
  $\sum_{k=0}^{p-1}(2k+1)^3 A_k \equiv p^3 \pmod{p^6}$.
- `Papers.«arxiv-2103.05830».apery_cubic_supercongruence_p5_n1`,
  `Papers.«arxiv-2103.05830».apery_cubic_supercongruence_p5_n5`: concrete non-vacuity checks at
  $(p, n) \in \{(5, 1), (5, 5)\}$.

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Theorem 1.1 (`\label{th1}`,
  `\label{fangc6}`, lines 109--118), equation `\label{fangc1}` (line 104), and Section 3
  (`\label{fangc32}`--`\label{fangc42}`, lines 324--386).
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory
/-! ### 4. Proof of the Second Supercongruence (`\label{fangc6}`) -/

private noncomputable def coprimeSuccSum (p r m s : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (p ^ (r - s) * m),
    aperyBinomSq (p ^ (r - s) * m) l *
      ∑ k ∈ (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun k ↦ ¬ p ∣ (k + 1)),
        ((k + 1 : ℚ)⁻¹)

private lemma coprimeSuccSum_zero (p r m : ℕ) :
    coprimeSuccSum p r m 0 =
      ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ ¬ p ∣ (k + 1)),
        aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹) := by
  dsimp only [coprimeSuccSum]
  simp only [Nat.sub_zero, pow_zero, mul_one]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
  rw [hIco, Finset.filter_singleton]
  split_ifs <;> simp

private lemma coprimeSuccSum_step {p r m s : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (2 * r)) (coprimeSuccSum p r m (s - 1)) (coprimeSuccSum p r m s) := by
  dsimp only [coprimeSuccSum]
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
            (fun j ↦ ¬ p ∣ (j + 1)), ((j + 1 : ℚ)⁻¹))
      (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
        aperyBinomSq (p ^ (r - s) * m) l *
          ∑ j ∈ (Finset.Ico (k * p ^ (s - 1)) ((k + 1) * p ^ (s - 1))).filter
            (fun j ↦ ¬ p ∣ (j + 1)), ((j + 1 : ℚ)⁻¹)) := by
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    have hkDiv : k / p = l := div_prime_eq_of_mem_Ico_one hp.out.pos hk
    have hBin := aperyBinomSq_step_modEq (p := p) (t := r - (s - 1)) (m := m)
      (by omega) hm k
    have hSub : r - (s - 1) - 1 = r - s := by omega
    rw [hSub, hkDiv] at hBin
    have hBinSimple : Rat.QModEq (p ^ (2 * (r - (s - 1))))
        (aperyBinomSq (p ^ (r - (s - 1)) * m) k) (aperyBinomSq (p ^ (r - s) * m) l) := by
      refine (hBin.of_dvd
        (pow_dvd_pow p (by omega : 2 * (r - (s - 1)) ≤ 4 * (r - (s - 1))))).trans ?_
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
            (-2 * aperyBinomSq (p ^ (r - s) * m) l * T)) 0 :=
        Rat.qModEq_mul_prime_pow_zero
          (((Rat.isModIntegral_intCast p (-2)).mul
            (isModIntegral_aperyBinomSq p (p ^ (r - s) * m) l)).mul
              (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : 2 * (r - (s - 1)) ≠ 0))
                hTInt))
          (le_refl (2 * (r - (s - 1))))
      refine ((Rat.QModEq.refl _ (aperyBinomSq (p ^ (r - s) * m) l)).add hRem0).congr ?_
        (add_zero _)
      dsimp only [T]
      rw [mul_one_sub, sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    rcases eq_or_ne s 1 with rfl | hs2
    · have hELe : 2 * r ≤ 2 * (r - (1 - 1)) := by omega
      have hInnerInt : Rat.IsModIntegral (p ^ (2 * r))
          (∑ j ∈ (Finset.Ico (k * 1) ((k + 1) * 1)).filter (fun j ↦ ¬ p ∣ (j + 1)),
            ((j + 1 : ℚ)⁻¹)) := by
        refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_right (2 * r)
        have hCast : (j + 1 : ℚ) = ((j + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hCast]
        simpa using (Rat.isModIntegral_one (p ^ (2 * r))).div_natCast (by omega) hCop
      exact ((hBinSimple.of_dvd (pow_dvd_pow p hELe)).mul_right hInnerInt)
    · have hInnerZero := sum_Ico_add_one_coprime_inv_modEq_zero (p := p) (r := s - 1) hp5
        (by omega) k
      have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * (s - 1))
        (isModIntegral_aperyBinomSq _ _ _) (isModIntegral_aperyBinomSq _ _ _)
        hBinSimple hInnerZero
      have hELe : 2 * r ≤ 2 * (r - (s - 1)) + 2 * (s - 1) := by omega
      exact hTot.of_dvd (pow_dvd_pow p hELe)
  have hSplit' : p * (p ^ (r - s) * m) = p ^ (r - (s - 1)) * m := by rw [hSplit, pow_one]
  rw [hSplit']
  refine hStep.congr rfl ?_
  rw [← Finset.mul_sum]
  congr 1
  have hPs : p ^ s = p * p ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
  have hBiUnion : (Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)).filter (fun j ↦ ¬ p ∣ (j + 1)) =
      (Finset.Ico (l * p) ((l + 1) * p)).biUnion
        (fun k ↦ (Finset.Ico (k * p ^ (s - 1)) ((k + 1) * p ^ (s - 1))).filter
          (fun j ↦ ¬ p ∣ (j + 1))) := by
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
      · have hDivMod := Nat.div_add_mod j (p ^ (s - 1))
        have hModLt : j % p ^ (s - 1) < p ^ (s - 1) := Nat.mod_lt j (Nat.pow_pos hp.out.pos)
        nlinarith
    · refine ⟨⟨?_, ?_⟩, hnd⟩
      · calc l * p ^ s = (l * p) * p ^ (s - 1) := by rw [hPs]; ring
          _ ≤ k * p ^ (s - 1) := Nat.mul_le_mul_right _ hk1
          _ ≤ j := hj1
      · calc j < (k + 1) * p ^ (s - 1) := hj2
          _ ≤ ((l + 1) * p) * p ^ (s - 1) := Nat.mul_le_mul_right _ hk2
          _ = (l + 1) * p ^ s := by rw [hPs]; ring
  rw [hBiUnion, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hNe
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
  have h1 : j / p ^ (s - 1) = k₁ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj1.1.1, by rw [Nat.succ_mul] at hj1; omega⟩
  have h2 : j / p ^ (s - 1) = k₂ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj2.1.1, by rw [Nat.succ_mul] at hj2; omega⟩
  exact hNe (h1.symm.trans h2)

private lemma coprimeSuccSum_modEq_zero {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (2 * r)) (coprimeSuccSum p r m 0) 0 := by
  have hChain : ∀ s : ℕ, s ≤ r →
      Rat.QModEq (p ^ (2 * r)) (coprimeSuccSum p r m 0) (coprimeSuccSum p r m s) := by
    intro s
    induction s with
    | zero => intro _; exact Rat.QModEq.refl _ _
    | succ s ih =>
      intro hs
      exact (ih (by omega)).trans
        (by simpa using coprimeSuccSum_step hp5 (by omega) hs hm)
  refine (hChain r (le_refl r)).trans ?_
  dsimp only [coprimeSuccSum]
  rw [Nat.sub_self, pow_zero, one_mul, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  have hHarm := sum_Ico_add_one_coprime_inv_modEq_zero (p := p) (r := r) hp5 hr l
  exact (hHarm.mul_left (isModIntegral_aperyBinomSq _ _ _)).congr rfl (mul_zero _)

private noncomputable def aperyPredDiffSum (p r m s L : ℕ) : ℚ :=
  ∑ l ∈ Finset.range L,
    (2 * (p : ℚ) ^ (r - s) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
      (aperyBinomSq (p ^ r * m) (predIdx p s l) -
        aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l))

private lemma aperyPredDiffSum_step {p r m s L : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s < r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r))
      (aperyPredDiffSum p r m s (p * L))
      (aperyPredDiffSum p r m (s + 1) L) := by
  dsimp only [aperyPredDiffSum]
  rw [show p * L = p ^ 1 * L by ring, sum_range_mul_prime_pow_partition hp.out.pos 1 L]
  simp only [pow_one]
  refine Rat.QModEq.sum _ fun j _ ↦ ?_
  have hTopMem : j * p + (p - 1) ∈ Finset.Ico (j * p) ((j + 1) * p) := by
    rw [Finset.mem_Ico]; refine ⟨by omega, ?_⟩; rw [Nat.succ_mul]; omega
  have hTopEq : j * p + (p - 1) = predIdx p 1 j := by
    rw [predIdx_def]; simp only [pow_one]; omega
  have hNotDvdOfNe :
      ∀ l ∈ Finset.Ico (j * p) ((j + 1) * p), l ≠ j * p + (p - 1) → ¬ p ∣ (l + 1) := by
    intro l hl hNe hd
    rw [Finset.mem_Ico] at hl
    obtain ⟨q, hq⟩ := hd
    have hq' : l + 1 = q * p := by linarith [hq]
    have hqGt : j < q := by
      have : j * p < q * p := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hqLe : q ≤ j + 1 := by
      have : q * p ≤ (j + 1) * p := by omega
      exact Nat.le_of_mul_le_mul_right this hp.out.pos
    have hqEq : q = j + 1 := by omega
    rw [hqEq, Nat.add_mul, one_mul] at hq'
    omega
  have hSplitSingle :
      ∑ l ∈ Finset.Ico (j * p) ((j + 1) * p),
        (2 * (p : ℚ) ^ (r - s) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
          (aperyBinomSq (p ^ r * m) (predIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l)) =
      ((2 * (p : ℚ) ^ (r - s) * (m : ℚ) / (((j * p + (p - 1) + 1 : ℕ)) : ℚ)) *
          (aperyBinomSq (p ^ r * m) (predIdx p s (j * p + (p - 1))) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) (j * p + (p - 1))))) +
        ∑ l ∈ (Finset.Ico (j * p) ((j + 1) * p)).erase (j * p + (p - 1)),
          (2 * (p : ℚ) ^ (r - s) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
            (aperyBinomSq (p ^ r * m) (predIdx p s l) -
              aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l)) :=
    (Finset.add_sum_erase _ _ hTopMem).symm
  rw [hSplitSingle]
  have hTopTermEq :
      (2 * (p : ℚ) ^ (r - s) * (m : ℚ) / (((j * p + (p - 1) + 1 : ℕ)) : ℚ)) *
          (aperyBinomSq (p ^ r * m) (predIdx p s (j * p + (p - 1))) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) (j * p + (p - 1)))) =
        (2 * (p : ℚ) ^ (r - (s + 1)) * (m : ℚ) / ((j + 1 : ℕ) : ℚ)) *
          (aperyBinomSq (p ^ r * m) (predIdx p (s + 1) j) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s + 1 - 1) j)) := by
    rw [hTopEq, predIdx_predIdx_one hp.out.pos j, predIdx_predIdx_one hp.out.pos j,
      Nat.sub_add_cancel hs1]
    have hDenNat : ((predIdx p 1 j + 1 : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) * (p : ℚ) := by
      rw [predIdx_add_one hp.out.pos 1 j, pow_one]; push_cast; ring
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hjQ0 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hPowStep : (p : ℚ) ^ (r - s) = (p : ℚ) ^ (r - (s + 1)) * (p : ℚ) := by
      have : r - s = (r - (s + 1)) + 1 := by omega
      rw [this, pow_succ]
    rw [hDenNat, hPowStep]
    congr 1
    field_simp [hpQ0, hjQ0]
  rw [hTopTermEq]
  have hErase0 : Rat.QModEq (p ^ (3 * r))
      (∑ l ∈ (Finset.Ico (j * p) ((j + 1) * p)).erase (j * p + (p - 1)),
        (2 * (p : ℚ) ^ (r - s) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
          (aperyBinomSq (p ^ r * m) (predIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l))) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun l hl ↦ ?_
    rw [Finset.mem_erase] at hl
    have hNotDvd := hNotDvdOfNe l hl.2 hl.1
    have hCop : (l + 1).Coprime (p ^ (3 * r)) :=
      (hp.out.coprime_iff_not_dvd.mpr hNotDvd).symm.pow_right (3 * r)
    have hDenInt : Rat.IsModIntegral (p ^ (3 * r)) (((l + 1 : ℕ) : ℚ)⁻¹) := by
      simpa using (Rat.isModIntegral_one _).div_natCast (Nat.succ_ne_zero l) hCop
    have hCoefInt : Rat.IsModIntegral (p ^ (r - s))
        (2 * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) := by
      rw [div_eq_mul_inv]
      exact ((Rat.isModIntegral_natCast _ 2).mul (Rat.isModIntegral_natCast _ m)).mul
        (Nat.Coprime.coprime_dvd_right (pow_dvd_pow p (by omega : r - s ≤ 3 * r)) hDenInt)
    have hDiffMod : Rat.QModEq (p ^ (2 * r + s))
        (aperyBinomSq (p ^ r * m) (predIdx p s l) -
          aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l)) 0 := by
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
      have hStep := aperyBinomSq_step_modEq (p := p) (t := r) (m := m) (by omega) hm1
        (predIdx p s l)
      rw [predIdx_div_prime hp.out.pos hs1 l] at hStep
      have hHarm := sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero (p := p) (s := s) hp5 hs1 l
      have hStepSub : Rat.QModEq (p ^ (4 * r))
          (aperyBinomSq (p ^ r * m) (predIdx p s l) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l))
          (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l) *
            ∑ i ∈ (Finset.Icc 1 (predIdx p s l)).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
        refine (hStep.sub (Rat.QModEq.refl _ _)).congr rfl ?_
        have hCancel :
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l) *
              (1 - 2 * ∑ i ∈ (Finset.Icc 1 (predIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
                ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) -
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l) =
            -aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l) *
              (2 * ∑ i ∈ (Finset.Icc 1 (predIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
                ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (i : ℚ) ^ 2)) := by ring
        rw [hCancel, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hRhs0 : Rat.QModEq (p ^ (2 * r + s))
          (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
            aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l) *
            ∑ i ∈ (Finset.Icc 1 (predIdx p s l)).filter (fun i ↦ ¬ p ∣ i),
              (((i : ℚ) ^ 2)⁻¹)) 0 := by
        have hPreInt : Rat.IsModIntegral p
            (-2 * (m : ℚ) ^ 2 * aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l)) :=
          ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
            (isModIntegral_aperyBinomSq p _ _)
        have hPre0 : Rat.QModEq (p ^ (2 * r))
            ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
              aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l))) 0 :=
          Rat.qModEq_mul_prime_pow_zero hPreInt (le_refl (2 * r))
        have hPreIntP : Rat.IsModIntegral p
            ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2 *
              aperyBinomSq (p ^ (r - 1) * m) (predIdx p (s - 1) l))) :=
          ((Rat.isModIntegral_natCast p p).pow _).mul hPreInt
        have hProd0 := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ s) hPreIntP
          (Rat.isModIntegral_zero p) hPre0 hHarm
        exact hProd0.congr (by rw [predIdx_def p s l]; ring) (zero_mul _)
      exact (hStepSub.of_dvd (pow_dvd_pow p (by omega : 2 * r + s ≤ 4 * r))).trans hRhs0
    have hCoefIntP : Rat.IsModIntegral p (2 * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) := by
      rw [div_eq_mul_inv]
      have hDenP : Rat.IsModIntegral p (((l + 1 : ℕ) : ℚ)⁻¹) := by
        simpa using (Rat.isModIntegral_one p).div_natCast (Nat.succ_ne_zero l)
          (hp.out.coprime_iff_not_dvd.mpr hNotDvd).symm
      exact ((Rat.isModIntegral_natCast p 2).mul (Rat.isModIntegral_natCast p m)).mul hDenP
    have hPreLiftIntP : Rat.IsModIntegral p
        ((p : ℚ) ^ (r - s) * (2 * (m : ℚ) / ((l + 1 : ℕ) : ℚ))) :=
      ((Rat.isModIntegral_natCast p p).pow _).mul hCoefIntP
    have hLift := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * r + s) hPreLiftIntP
      (Rat.isModIntegral_zero p)
      (Rat.qModEq_mul_prime_pow_zero hCoefIntP (le_refl (r - s))) hDiffMod
    have hExp : (r - s) + (2 * r + s) = 3 * r := by omega
    rw [hExp] at hLift
    exact hLift.congr (by ring) (zero_mul _)
  exact ((Rat.QModEq.refl _ _).add hErase0).congr rfl (add_zero _)

private lemma aperyPredDiffSum_eq_r {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r))
      (aperyPredDiffSum p r m 1 (p ^ (r - 1) * m))
      (aperyPredDiffSum p r m r m) := by
  have hChain : ∀ k : ℕ, k ≤ r - 1 →
      Rat.QModEq (p ^ (3 * r))
        (aperyPredDiffSum p r m 1 (p ^ (r - 1) * m))
        (aperyPredDiffSum p r m (k + 1) (p ^ (r - 1 - k) * m)) := by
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
      exact aperyPredDiffSum_step hp5 (by omega : 1 ≤ k + 1) (by omega : k + 1 < r) hm
  have hEnd := hChain (r - 1) (le_refl (r - 1))
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hr0 : r - 1 - (r - 1) = 0 := Nat.sub_self (r - 1)
  rwa [hr1, hr0, pow_zero, one_mul] at hEnd

private lemma aperyPredDiffSum_r_modEq_zero {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r)) (aperyPredDiffSum p r m r m) 0 := by
  dsimp only [aperyPredDiffSum]
  rw [Nat.sub_self, pow_zero, mul_one, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  set t := padicValNat p (l + 1)
  set u := Nat.divMaxPow (l + 1) p
  have hProdU : p ^ t * u = l + 1 := by
    rw [mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat p (l + 1)
  have hNotDvdU : ¬ p ∣ u := Nat.not_dvd_divMaxPow hp.out.one_lt (Nat.succ_ne_zero l)
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by rintro h0; rw [h0, mul_zero] at hProdU; omega)
  set j := u - 1
  have huEq : j + 1 = u := Nat.sub_add_cancel hu1
  have hlEq : l = predIdx p t j := by
    have h1 : l + 1 = predIdx p t j + 1 := by
      rw [predIdx_add_one hp.out.pos, huEq, mul_comm, hProdU]
    omega
  have hPredAdd : ∀ (a b x : ℕ), predIdx p a (predIdx p b x) = predIdx p (a + b) x := by
    intro a b
    induction b with
    | zero => intro x; rw [predIdx_zero, add_zero]
    | succ b ih =>
      intro x
      rw [← predIdx_predIdx_one hp.out.pos x, ih, predIdx_predIdx_one hp.out.pos,
        show a + b + 1 = a + (b + 1) by omega]
  have hPredR : predIdx p r l = predIdx p (r + t) j := by
    rw [hlEq]; exact hPredAdd r t j
  have hPredR1 : predIdx p (r - 1) l = predIdx p (r - 1 + t) j := by
    rw [hlEq]; exact hPredAdd (r - 1) t j
  rw [hPredR, hPredR1]
  have hDiffMod := aperyBinomSq_predIdx_diff_modEq (p := p) (r := r) (m := m) (t := t) (j := j)
    hp5 hr hm
  set d : ℚ := aperyBinomSq (p ^ r * m) (predIdx p (r + t) j) -
    aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j)
  have hdCop : d.den.Coprime (p ^ (3 * r)) := by
    have h1 := hDiffMod.1
    rw [sub_zero] at h1
    exact h1.coprime_dvd_right (pow_dvd_pow p (by omega : 3 * r ≤ 3 * r + t))
  obtain ⟨w, hw⟩ := hDiffMod.2
  rw [sub_zero] at hw
  have hDenNat : ((l + 1 : ℕ) : ℚ) = ((p ^ t : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    rw [← hProdU, ← huEq]; push_cast; ring
  have hPtNe0 : ((p ^ t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero t hp.out.ne_zero)
  have hdNumQ : (d.num : ℚ) = ((p ^ (3 * r) : ℕ) : ℚ) * (((p ^ t : ℕ) : ℚ) * (w : ℚ)) := by
    have hwQ : (d.num : ℚ) = ((p ^ (3 * r + t) : ℕ) : ℚ) * (w : ℚ) := by exact_mod_cast hw
    have hPowCast : ((p ^ (3 * r + t) : ℕ) : ℚ) =
        ((p ^ (3 * r) : ℕ) : ℚ) * ((p ^ t : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← pow_add]
    rw [hwQ, hPowCast]
    ring
  have hdEq : d = (((p ^ (3 * r) : ℕ) : ℚ) * (((p ^ t : ℕ) : ℚ) * (w : ℚ))) / (d.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den d]
    conv_lhs => rw [hdNumQ]
  have hTermEq :
      (2 * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) * d - 0 =
        ((((2 * (m : ℤ) * ((p ^ (3 * r) : ℕ) : ℤ) * w : ℤ)) : ℚ)) /
          ((((j + 1) * d.den : ℕ)) : ℚ) := by
    rw [sub_zero, hDenNat]
    conv_lhs => rw [hdEq]
    rw [div_mul_div_comm]
    have hCancel :
        (2 * (m : ℚ) * (((p ^ (3 * r) : ℕ) : ℚ) * (((p ^ t : ℕ) : ℚ) * (w : ℚ)))) /
          (((p ^ t : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * (d.den : ℚ)) =
        (2 * (m : ℚ) * ((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ)) /
          (((j + 1 : ℕ) : ℚ) * (d.den : ℚ)) := by
      have hNumSwap :
          2 * (m : ℚ) * (((p ^ (3 * r) : ℕ) : ℚ) * (((p ^ t : ℕ) : ℚ) * (w : ℚ))) =
          ((p ^ t : ℕ) : ℚ) * (2 * (m : ℚ) * ((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ)) := by ring
      have hDenSwap :
          ((p ^ t : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * (d.den : ℚ) =
          ((p ^ t : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) * (d.den : ℚ)) := by ring
      rw [hNumSwap, hDenSwap, mul_div_mul_left _ _ hPtNe0]
    have hNumZ :
        (2 * (m : ℚ) * ((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ)) =
        ((((2 * (m : ℤ) * ((p ^ (3 * r) : ℕ) : ℤ) * w : ℤ)) : ℚ)) := by
      push_cast; rfl
    have hDenZ :
        (((j + 1 : ℕ) : ℚ) * (d.den : ℚ)) =
        ((((j + 1) * d.den : ℕ)) : ℚ) := by
      push_cast; rfl
    rw [hCancel, hNumZ, hDenZ]
  have hCopU : ((j + 1) * d.den).Coprime (p ^ (3 * r)) := by
    have hNotDvdJ : ¬ p ∣ (j + 1) := by rwa [huEq]
    exact ((hp.out.coprime_iff_not_dvd.mpr hNotDvdJ).symm.pow_right (3 * r)).mul_left hdCop
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
    (Nat.mul_ne_zero (Nat.succ_ne_zero j) d.den_ne_zero) hCopU hTermEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  refine ⟨2 * (m : ℤ) * w, ?_⟩
  ring

private noncomputable def aperyTailDoubleSum (p r m s : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (p ^ (r - s) * m),
    aperyBinomSq (p ^ (r - s) * m) l *
      ∑ k ∈ Finset.Ico (l * p ^ s) ((l + 1) * p ^ s),
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)

private lemma aperyTailDoubleSum_one {p r m : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (4 * r))
      ((∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
        (p : ℚ) * ∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k)
      (-2 * (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r) * aperyTailDoubleSum p r m 1) := by
  have hSplit : p ^ r * m = p ^ 1 * (p ^ (r - 1) * m) := by
    rw [show p ^ r = p ^ 1 * p ^ (r - 1) by rw [pow_one, ← pow_succ', Nat.sub_add_cancel hr]]; ring
  rw [hSplit, sum_range_mul_prime_pow_partition hp.out.pos 1 (p ^ (r - 1) * m)]
  simp only [pow_one]
  have hStep : Rat.QModEq (p ^ (4 * r))
      (∑ l ∈ Finset.range (p ^ (r - 1) * m),
        ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p), aperyBinomSq (p ^ r * m) k)
      (∑ l ∈ Finset.range (p ^ (r - 1) * m),
        ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
          aperyBinomSq (p ^ (r - 1) * m) l *
            (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) := by
    refine Rat.QModEq.sum _ fun l _ ↦ Rat.QModEq.sum _ fun k hk ↦ ?_
    have hkDiv : k / p = l := div_prime_eq_of_mem_Ico_one hp.out.pos hk
    have hBin := aperyBinomSq_step_modEq (p := p) (t := r) (m := m) hr hm k
    rwa [hkDiv] at hBin
  have hSplit' : p * (p ^ (r - 1) * m) = p ^ r * m := by rw [hSplit, pow_one]
  rw [hSplit']
  refine (hStep.sub (Rat.QModEq.refl _ _)).congr rfl ?_
  dsimp only [aperyTailDoubleSum]
  simp only [pow_one]
  have hExpand :
      (∑ l ∈ Finset.range (p ^ (r - 1) * m),
        ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
          aperyBinomSq (p ^ (r - 1) * m) l *
            (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) =
      ((p : ℚ) * ∑ l ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) l) +
        (-2 * (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r) *
          ∑ l ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ (r - 1) * m) l *
              ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
                ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
    have hInner : ∀ l ∈ Finset.range (p ^ (r - 1) * m),
        (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
          aperyBinomSq (p ^ (r - 1) * m) l *
            (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) =
        (p : ℚ) * aperyBinomSq (p ^ (r - 1) * m) l +
          (-2 * (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r)) *
            (aperyBinomSq (p ^ (r - 1) * m) l *
              ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
                ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
      intro l _
      have hCard : (Finset.Ico (l * p) ((l + 1) * p)).card = p := by
        rw [Nat.card_Ico, Nat.succ_mul]; omega
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hCard, nsmul_eq_mul, mul_one]
      have hPull :
          (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
            aperyBinomSq (p ^ (r - 1) * m) l *
              (2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
                ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) =
          2 * (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r) *
            (aperyBinomSq (p ^ (r - 1) * m) l *
              ∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
                ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹)) := by
        rw [← mul_assoc (2 * (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * r))]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc (aperyBinomSq (p ^ (r - 1) * m) l), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hPull]
      ring
    rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hExpand]
  ring

private lemma aperyTailDoubleSum_step {p r m s : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s < r) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ (2 * r)) (aperyTailDoubleSum p r m s) (aperyTailDoubleSum p r m (s + 1)) := by
  dsimp only [aperyTailDoubleSum]
  have hSplit : p ^ (r - s) * m = p ^ 1 * (p ^ (r - (s + 1)) * m) := by
    have hExp : r - s = (r - (s + 1)) + 1 := by omega
    rw [hExp, pow_succ']; ring
  rw [hSplit, sum_range_mul_prime_pow_partition hp.out.pos 1 (p ^ (r - (s + 1)) * m)]
  simp only [pow_one]
  refine Rat.QModEq.sum _ fun l _ ↦ ?_
  have hStep : Rat.QModEq (p ^ (2 * r))
      (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
        aperyBinomSq (p ^ (r - s) * m) k *
          ∑ j ∈ Finset.Ico (k * p ^ s) ((k + 1) * p ^ s),
            ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹))
      (∑ k ∈ Finset.Ico (l * p) ((l + 1) * p),
        aperyBinomSq (p ^ (r - (s + 1)) * m) l *
          ∑ j ∈ Finset.Ico (k * p ^ s) ((k + 1) * p ^ s),
            ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    have hkDiv : k / p = l := div_prime_eq_of_mem_Ico_one hp.out.pos hk
    have hBin := aperyBinomSq_step_modEq (p := p) (t := r - s) (m := m) (by omega) hm k
    have hSub : r - s - 1 = r - (s + 1) := by omega
    rw [hSub, hkDiv] at hBin
    have hBinSimple : Rat.QModEq (p ^ (2 * (r - s)))
        (aperyBinomSq (p ^ (r - s) * m) k) (aperyBinomSq (p ^ (r - (s + 1)) * m) l) := by
      refine (hBin.of_dvd (pow_dvd_pow p (by omega : 2 * (r - s) ≤ 4 * (r - s)))).trans ?_
      set T : ℚ := ∑ i ∈ (Finset.Icc 1 k).filter (fun i ↦ ¬ p ∣ i),
        ((m : ℚ) ^ 2 * (((i : ℚ) ^ 2)⁻¹))
      have hTInt : Rat.IsModIntegral (p ^ (2 * (r - s))) T := by
        refine Rat.isModIntegral_sum _ _ fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        have hCop := ((hp.out.coprime_iff_not_dvd.mpr hi.2).symm.pow_left 2).pow_right
          (2 * (r - s))
        simpa [Nat.cast_pow] using ((Rat.isModIntegral_natCast _ m).pow 2).mul
          ((Rat.isModIntegral_one _).div_natCast (pow_ne_zero 2 (by omega)) hCop)
      have hRem0 : Rat.QModEq (p ^ (2 * (r - s)))
          ((p : ℚ) ^ (2 * (r - s)) *
            (-2 * aperyBinomSq (p ^ (r - (s + 1)) * m) l * T)) 0 :=
        Rat.qModEq_mul_prime_pow_zero
          (((Rat.isModIntegral_intCast p (-2)).mul
            (isModIntegral_aperyBinomSq p (p ^ (r - (s + 1)) * m) l)).mul
              (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : 2 * (r - s) ≠ 0))
                hTInt))
          (le_refl (2 * (r - s)))
      refine ((Rat.QModEq.refl _ (aperyBinomSq (p ^ (r - (s + 1)) * m) l)).add hRem0).congr ?_
        (add_zero _)
      dsimp only [T]
      rw [← mul_assoc ((p : ℚ) ^ (2 * (r - s))), Finset.mul_sum, Finset.mul_sum]
      rw [mul_one_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    have hInnerZero := sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero (p := p) (r := s) hp5 hs1 k
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * s)
      (isModIntegral_aperyBinomSq _ _ _) (isModIntegral_aperyBinomSq _ _ _)
      hBinSimple hInnerZero
    exact hTot.of_dvd (pow_dvd_pow p (by omega : 2 * r ≤ 2 * (r - s) + 2 * s))
  have hSplit' : p * (p ^ (r - (s + 1)) * m) = p ^ (r - s) * m := by rw [hSplit, pow_one]
  rw [hSplit']
  refine hStep.congr rfl ?_
  rw [← Finset.mul_sum]
  congr 1
  have hPs1 : p ^ (s + 1) = p * p ^ s := by rw [pow_succ']
  have hBiUnion : Finset.Ico (l * p ^ (s + 1)) ((l + 1) * p ^ (s + 1)) =
      (Finset.Ico (l * p) ((l + 1) * p)).biUnion
        (fun k ↦ Finset.Ico (k * p ^ s) ((k + 1) * p ^ s)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_biUnion]
    refine ⟨fun ⟨hLo, hHi⟩ ↦ ?_, fun ⟨k, ⟨hk1, hk2⟩, ⟨hj1, hj2⟩⟩ ↦ ?_⟩
    · refine ⟨j / p ^ s, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.out.pos)]
        calc l * p * p ^ s = l * p ^ (s + 1) := by rw [hPs1]; ring
          _ ≤ j := hLo
      · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.out.pos)]
        calc j < (l + 1) * p ^ (s + 1) := hHi
          _ = (l + 1) * p * p ^ s := by rw [hPs1]; ring
      · exact Nat.div_mul_le_self j (p ^ s)
      · have hDivMod := Nat.div_add_mod j (p ^ s)
        have hModLt : j % p ^ s < p ^ s := Nat.mod_lt j (Nat.pow_pos hp.out.pos)
        nlinarith
    · refine ⟨?_, ?_⟩
      · calc l * p ^ (s + 1) = (l * p) * p ^ s := by rw [hPs1]; ring
          _ ≤ k * p ^ s := Nat.mul_le_mul_right _ hk1
          _ ≤ j := hj1
      · calc j < (k + 1) * p ^ s := hj2
          _ ≤ ((l + 1) * p) * p ^ s := Nat.mul_le_mul_right _ hk2
          _ = (l + 1) * p ^ (s + 1) := by rw [hPs1]; ring
  rw [hBiUnion, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hNe
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finset.mem_Ico] at hj1 hj2
  have h1 : j / p ^ s = k₁ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj1.1, by rw [Nat.succ_mul] at hj1; omega⟩
  have h2 : j / p ^ s = k₂ := by
    rw [Nat.div_eq_iff (Nat.pow_pos hp.out.pos)]
    exact ⟨hj2.1, by rw [Nat.succ_mul] at hj2; omega⟩
  exact hNe (h1.symm.trans h2)

private lemma aperyTail_modEq_zero {p r m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r))
      ((1 / ((p ^ r * m : ℕ) : ℚ)) *
          (∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
        (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
          (∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k))
      0 := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  have hChain : ∀ k : ℕ, k ≤ r - 1 →
      Rat.QModEq (p ^ (2 * r)) (aperyTailDoubleSum p r m 1) (aperyTailDoubleSum p r m (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact Rat.QModEq.refl _ _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (aperyTailDoubleSum_step hp5 (by omega) (by omega) hm1)
  have hTailR : Rat.QModEq (p ^ (2 * r)) (aperyTailDoubleSum p r m 1) 0 := by
    refine (hChain (r - 1) (le_refl (r - 1))).trans ?_
    rw [Nat.sub_add_cancel hr]
    dsimp only [aperyTailDoubleSum]
    rw [Nat.sub_self, pow_zero, one_mul, ← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun l _ ↦ ?_
    have hHarm := sum_Ico_sum_Icc_coprime_sq_inv_modEq_zero (p := p) (r := r) hp5 hr l
    exact (hHarm.mul_left (isModIntegral_aperyBinomSq _ _ _)).congr rfl (mul_zero _)
  have hMain4r : Rat.QModEq (p ^ (4 * r))
      ((∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
        (p : ℚ) * ∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k)
      0 := by
    refine (aperyTailDoubleSum_one hr hm1).trans ?_
    have hCoefInt : Rat.IsModIntegral p (-2 * (m : ℚ) ^ 2) :=
      (Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)
    have hPre0 : Rat.QModEq (p ^ (2 * r)) ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2)) 0 :=
      Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl (2 * r))
    have hPreIntP : Rat.IsModIntegral p ((p : ℚ) ^ (2 * r) * (-2 * (m : ℚ) ^ 2)) :=
      ((Rat.isModIntegral_natCast p p).pow _).mul
        ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2))
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * r) hPreIntP
      (Rat.isModIntegral_zero p) hPre0 hTailR
    have hExp : 2 * r + 2 * r = 4 * r := by omega
    rw [hExp] at hTot
    exact hTot.congr (by ring) (zero_mul _)
  -- Divide by p^r * m: p^(4*r) / p^r = p^(3*r) and m is invertible mod p^(3*r)
  have hRewrite :
      (1 / ((p ^ r * m : ℕ) : ℚ)) *
          (∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
        (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
          (∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k) =
      (1 / ((p ^ r : ℕ) : ℚ)) *
        ((1 / (m : ℚ)) *
          ((∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
            (p : ℚ) * ∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k)) := by
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hmQ0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPr : ((p ^ r : ℕ) : ℚ) = (p : ℚ) * ((p ^ (r - 1) : ℕ) : ℚ) := by
      rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr], Nat.cast_mul]
    rw [hPr]
    push_cast
    rw [show (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]
    field_simp [hpQ0, hmQ0]
  rw [hRewrite]
  have hCopM : m.Coprime (p ^ (4 * r)) :=
    (hp.out.coprime_iff_not_dvd.mpr hm).symm.pow_right (4 * r)
  have hmInvInt : Rat.IsModIntegral (p ^ (4 * r)) (1 / (m : ℚ)) :=
    (Rat.isModIntegral_one _).div_natCast (by omega) hCopM
  set X : ℚ := (1 / (m : ℚ)) *
    ((∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
      (p : ℚ) * ∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k)
  have hDivM : Rat.QModEq (p ^ (4 * r)) X 0 :=
    (hMain4r.mul_left hmInvInt).congr rfl (mul_zero _)
  have hXDen : X.den.Coprime (p ^ (3 * r)) := by
    have h1 := hDivM.1
    rw [sub_zero] at h1
    exact h1.coprime_dvd_right (pow_dvd_pow p (by omega : 3 * r ≤ 4 * r))
  obtain ⟨w, hw⟩ := hDivM.2
  rw [sub_zero] at hw
  have hPrNe0 : ((p ^ r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp.out.ne_zero)
  have hXNumQ : (X.num : ℚ) = ((p ^ r : ℕ) : ℚ) * (((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ)) := by
    have hwQ : (X.num : ℚ) = ((p ^ (4 * r) : ℕ) : ℚ) * (w : ℚ) := by exact_mod_cast hw
    have hPowCast : ((p ^ (4 * r) : ℕ) : ℚ) =
        ((p ^ r : ℕ) : ℚ) * ((p ^ (3 * r) : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← pow_add]
      congr 2
      omega
    rw [hwQ, hPowCast]
    ring
  have hTermEq :
      (1 / ((p ^ r : ℕ) : ℚ)) * X - 0 =
        ((((p ^ (3 * r) : ℕ) : ℤ) * w : ℤ) : ℚ) / ((X.den : ℕ) : ℚ) := by
    rw [sub_zero]
    conv_lhs => rw [← Rat.num_div_den X, hXNumQ]
    have hSwap :
        (1 / ((p ^ r : ℕ) : ℚ)) * (((p ^ r : ℕ) : ℚ) * (((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ)) /
          (X.den : ℚ)) =
        (((p ^ r : ℕ) : ℚ) * (((p ^ (3 * r) : ℕ) : ℚ) * (w : ℚ))) /
          (((p ^ r : ℕ) : ℚ) * (X.den : ℚ)) := by ring
    rw [hSwap, mul_div_mul_left _ _ hPrNe0]
    push_cast
    rfl
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div X.den_ne_zero hXDen hTermEq
  refine ⟨hPair.1, hPair.2 ⟨w, rfl⟩⟩

private theorem apery_cubic_supercongruence_prime_pow {p r m : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 3))
      ((1 / ((p ^ (r - 1) * m : ℕ) : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p ^ r * m),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (p : ℚ) ^ 3 *
            ∑ k ∈ Finset.range (p ^ (r - 1) * m),
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)))
      0 := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  have hPosN : 1 ≤ p ^ (r - 1) * m := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hm1
  have hPosPN : 1 ≤ p ^ r * m := Nat.mul_pos (Nat.one_le_pow _ p hp.out.pos) hm1
  have hGZPN := sum_cube_mul_aperyNumber_eq_div hPosPN
  have hGZN := sum_cube_mul_aperyNumber_eq_div hPosN
  have hSplit :
      (1 / ((p ^ (r - 1) * m : ℕ) : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p ^ r * m),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (p : ℚ) ^ 3 *
            ∑ k ∈ Finset.range (p ^ (r - 1) * m),
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) =
      (p : ℚ) ^ 3 *
        ((2 * (p : ℚ) ^ r * (m : ℚ) * coprimeSuccSum p r m 0) +
          aperyPredDiffSum p r m 1 (p ^ (r - 1) * m) -
          ((1 / ((p ^ r * m : ℕ) : ℚ)) *
              (∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
            (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
              (∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k))) := by
    rw [hGZPN, hGZN]
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hmQ0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPr : ((p ^ r : ℕ) : ℚ) = (p : ℚ) * ((p ^ (r - 1) : ℕ) : ℚ) := by
      rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr], Nat.cast_mul]
    have hCopSplit :
        (∑ k ∈ Finset.range (p ^ r * m),
            aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹)) =
          coprimeSuccSum p r m 0 +
            ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ p ∣ (k + 1)),
              aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹) := by
      rw [coprimeSuccSum_zero]
      have hPart := (Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ r * m))
        (fun k ↦ ¬ p ∣ (k + 1))
        (fun k ↦ aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹))).symm
      simpa only [not_not] using hPart
    have hDvdBij :
        2 * (p : ℚ) ^ r * (m : ℚ) *
          ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ p ∣ (k + 1)),
            aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹) =
        ∑ l ∈ Finset.range (p ^ (r - 1) * m),
          (2 * (p : ℚ) ^ (r - 1) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
            aperyBinomSq (p ^ r * m) (predIdx p 1 l) := by
      have hSumBij :
          ∑ k ∈ (Finset.range (p ^ r * m)).filter (fun k ↦ p ∣ (k + 1)),
            aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹) =
          ∑ l ∈ Finset.range (p ^ (r - 1) * m),
            aperyBinomSq (p ^ r * m) (predIdx p 1 l) * (((predIdx p 1 l + 1 : ℕ) : ℚ)⁻¹) := by
        refine (Finset.sum_nbij' (fun l ↦ predIdx p 1 l) (fun k ↦ k / p) ?_ ?_ ?_ ?_ ?_).symm
        · intro l hl
          rw [Finset.mem_range] at hl
          rw [Finset.mem_filter, Finset.mem_range]
          have hLt : predIdx p 1 l < p ^ r * m := by
            rw [predIdx_def]; simp only [pow_one]
            have hPrNat : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hr]
            have hSubLt : p - 1 < p := by omega
            have hPrBound : l * p + (p - 1) < (l + 1) * p := by nlinarith
            have hMulBound : (l + 1) * p ≤ (p ^ (r - 1) * m) * p := Nat.mul_le_mul_right p hl
            have hRhsEq : p ^ r * m = (p ^ (r - 1) * m) * p := by rw [hPrNat]; ring
            omega
          have hDvd : p ∣ predIdx p 1 l + 1 := by
            rw [predIdx_add_one hp.out.pos 1 l, pow_one]; exact dvd_mul_left p (l + 1)
          exact ⟨hLt, hDvd⟩
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]
          have hPrNat : p ^ r * m = (p ^ (r - 1) * m) * p := by
            rw [show p ^ r = p ^ (r - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hr]]; ring
          exact (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (hPrNat ▸ hk.1)
        · intro l _; simpa [predIdx_zero] using predIdx_div_prime hp.out.pos (le_refl 1) l
        · intro k hk
          rw [Finset.mem_filter] at hk
          obtain ⟨q, hq⟩ := hk.2
          have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hq)
          have hDecomp : k = (p - 1) + (q - 1) * p := by
            have hQp : q * p = (q - 1) * p + p := by
              calc q * p = ((q - 1) + 1) * p := by rw [Nat.sub_add_cancel hq1]
                _ = (q - 1) * p + p := by ring
            have hP1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
            nlinarith [hq, hQp, hP1]
          have hkDiv : k / p = q - 1 := by
            rw [hDecomp, Nat.add_mul_div_right _ _ hp.out.pos,
              Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
          rw [predIdx_def, hkDiv]; simp only [pow_one]
          omega
        · intro _ _; push_cast; rfl
      rw [hSumBij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hDen : ((predIdx p 1 l + 1 : ℕ) : ℚ) = ((l + 1 : ℕ) : ℚ) * (p : ℚ) := by
        rw [predIdx_add_one hp.out.pos 1 l, pow_one]; push_cast; ring
      have hlQ0 : ((l + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
      rw [hDen, show (p : ℚ) ^ r = (p : ℚ) ^ (r - 1) * (p : ℚ) by
        rw [← pow_succ, Nat.sub_add_cancel hr]]
      field_simp [hpQ0, hlQ0]
    have hS1 :
        ∑ k ∈ Finset.range (p ^ r * m),
          (((p ^ r * m + k).choose k : ℚ) ^ 2) * (((p ^ r * m - 1).choose k : ℚ) ^ 2) *
            (2 * ((p ^ r * m : ℕ) : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) - 1) =
        ((p ^ r * m : ℕ) : ℚ) *
          (2 * (p : ℚ) ^ r * (m : ℚ) * coprimeSuccSum p r m 0 +
            ∑ l ∈ Finset.range (p ^ (r - 1) * m),
              (2 * (p : ℚ) ^ (r - 1) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
                aperyBinomSq (p ^ r * m) (predIdx p 1 l) -
            (1 / ((p ^ r * m : ℕ) : ℚ)) *
              ∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) := by
      have hRewrite1 :
          ∑ k ∈ Finset.range (p ^ r * m),
            (((p ^ r * m + k).choose k : ℚ) ^ 2) * (((p ^ r * m - 1).choose k : ℚ) ^ 2) *
              (2 * ((p ^ r * m : ℕ) : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) - 1) =
          ((p ^ r * m : ℕ) : ℚ) *
            (2 * (p : ℚ) ^ r * (m : ℚ) *
                ∑ k ∈ Finset.range (p ^ r * m),
                  aperyBinomSq (p ^ r * m) k * ((k + 1 : ℚ)⁻¹) -
              (1 / ((p ^ r * m : ℕ) : ℚ)) *
                ∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) := by
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [← mul_assoc ((p ^ r * m : ℕ) : ℚ), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [aperyBinomSq_def]
          push_cast
          have hk0 : (k : ℚ) + 1 ≠ 0 := by positivity
          field_simp [hpQ0, hmQ0, hk0]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [aperyBinomSq_def]
          push_cast
          field_simp [hpQ0, hmQ0]
      rw [hRewrite1, hCopSplit, mul_add, hDvdBij]
    have hS2 :
        ∑ k ∈ Finset.range (p ^ (r - 1) * m),
          (((p ^ (r - 1) * m + k).choose k : ℚ) ^ 2) *
            (((p ^ (r - 1) * m - 1).choose k : ℚ) ^ 2) *
            (2 * ((p ^ (r - 1) * m : ℕ) : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) - 1) =
        ((p ^ (r - 1) * m : ℕ) : ℚ) *
          (∑ l ∈ Finset.range (p ^ (r - 1) * m),
              (2 * (p : ℚ) ^ (r - 1) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
                aperyBinomSq (p ^ (r - 1) * m) l -
            (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
              ∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [aperyBinomSq_def]
        push_cast
        have hk0 : (k : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hpQ0, hmQ0, hk0]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [aperyBinomSq_def]
        push_cast
        field_simp [hpQ0, hmQ0]
    rw [hS1, hS2]
    have hPred1 :
        aperyPredDiffSum p r m 1 (p ^ (r - 1) * m) =
          (∑ l ∈ Finset.range (p ^ (r - 1) * m),
              (2 * (p : ℚ) ^ (r - 1) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
                aperyBinomSq (p ^ r * m) (predIdx p 1 l)) -
            (∑ l ∈ Finset.range (p ^ (r - 1) * m),
              (2 * (p : ℚ) ^ (r - 1) * (m : ℚ) / ((l + 1 : ℕ) : ℚ)) *
                aperyBinomSq (p ^ (r - 1) * m) l) := by
      dsimp only [aperyPredDiffSum]
      simp only [Nat.sub_self, predIdx_zero]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hPred1]
    push_cast
    rw [show (p : ℚ) ^ r = (p : ℚ) * (p : ℚ) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]
    field_simp [hpQ0, hmQ0]
    ring
  rw [hSplit]
  have hTerm1 : Rat.QModEq (p ^ (3 * r))
      (2 * (p : ℚ) ^ r * (m : ℚ) * coprimeSuccSum p r m 0) 0 := by
    have hPreIntP : Rat.IsModIntegral p ((p : ℚ) ^ r * (2 * (m : ℚ))) :=
      ((Rat.isModIntegral_natCast p p).pow _).mul
        ((Rat.isModIntegral_natCast p 2).mul (Rat.isModIntegral_natCast p m))
    have hPre0 : Rat.QModEq (p ^ r) ((p : ℚ) ^ r * (2 * (m : ℚ))) 0 :=
      Rat.qModEq_mul_prime_pow_zero
        ((Rat.isModIntegral_natCast p 2).mul (Rat.isModIntegral_natCast p m)) (le_refl r)
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 2 * r) hPreIntP
      (Rat.isModIntegral_zero p) hPre0 (coprimeSuccSum_modEq_zero hp5 hr hm1)
    have hExp : r + 2 * r = 3 * r := by omega
    rw [hExp] at hTot
    exact hTot.congr (by ring) (zero_mul _)
  have hTerm2 : Rat.QModEq (p ^ (3 * r))
      (aperyPredDiffSum p r m 1 (p ^ (r - 1) * m)) 0 :=
    (aperyPredDiffSum_eq_r hp5 hr hm).trans (aperyPredDiffSum_r_modEq_zero hp5 hr hm)
  have hTerm3 := aperyTail_modEq_zero hp5 hr hm
  have hInner3r : Rat.QModEq (p ^ (3 * r))
      ((2 * (p : ℚ) ^ r * (m : ℚ) * coprimeSuccSum p r m 0) +
        aperyPredDiffSum p r m 1 (p ^ (r - 1) * m) -
        ((1 / ((p ^ r * m : ℕ) : ℚ)) *
            (∑ k ∈ Finset.range (p ^ r * m), aperyBinomSq (p ^ r * m) k) -
          (1 / ((p ^ (r - 1) * m : ℕ) : ℚ)) *
            (∑ k ∈ Finset.range (p ^ (r - 1) * m), aperyBinomSq (p ^ (r - 1) * m) k)))
      0 :=
    ((hTerm1.add hTerm2).sub hTerm3).congr rfl (by ring)
  have hPre3 : Rat.QModEq (p ^ 3) ((p : ℚ) ^ 3 * 1) 0 :=
    Rat.qModEq_mul_prime_pow_zero (Rat.isModIntegral_one p) (le_refl 3)
  have hPre3IntP : Rat.IsModIntegral p ((p : ℚ) ^ 3 * 1) :=
    ((Rat.isModIntegral_natCast p p).pow 3).mul (Rat.isModIntegral_one p)
  have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ 3 * r) hPre3IntP
    (Rat.isModIntegral_zero p) hPre3 hInner3r
  have hExp : 3 + 3 * r = 3 * r + 3 := by omega
  rw [hExp] at hTot
  exact hTot.congr (by ring) (zero_mul _)

/-- **Theorem 1.1, second supercongruence** (`\label{fangc6}` in `arXiv:2103.05830`): for any
prime $p \ge 5$ and any positive integer $n \ge 1$,
$$\frac{1}{n^3}\left(\sum_{k=0}^{pn-1}(2k+1)^3 A_k - p^3\sum_{k=0}^{n-1}(2k+1)^3 A_k\right)
  \equiv 0 \pmod{p^{6 + 3\nu_p(n)}}.$$ -/
theorem apery_cubic_supercongruence {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    Rat.QModEq (p ^ (6 + 3 * padicValNat p n))
      ((1 / (n : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p * n),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (p : ℚ) ^ 3 *
            ∑ k ∈ Finset.range n,
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)))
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
  have hExp : 6 + 3 * padicValNat p n = 3 * r + 3 := by
    dsimp only [r, v]; omega
  rw [hExp]
  rw [hpnSplit]
  rw [hnSplit]
  exact apery_cubic_supercongruence_prime_pow hp5 (by dsimp only [r]; omega) hmNotDvd

/-! ### 5. `ZMod` Formulation, $n = 1$ Corollary (`\label{fangc1}`), and Non-Vacuity Checks -/

/-- `ZMod` formulation of Theorem 1.1, second supercongruence (`\label{fangc6}`). -/
theorem apery_cubic_supercongruence_zmod {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    Rat.zmodOf (p ^ (6 + 3 * padicValNat p n))
      ((1 / (n : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (p * n),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (p : ℚ) ^ 3 *
            ∑ k ∈ Finset.range n,
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ))) =
      0 := by
  have hMod := apery_cubic_supercongruence hp5 hn
  have hZ := (Rat.qModEq_iff_zmodOf_eq (by simpa using hMod.1) (Rat.isModIntegral_zero _)).mp hMod
  rw [show Rat.zmodOf (p ^ (6 + 3 * padicValNat p n)) 0 = 0 by simp [Rat.zmodOf_def]] at hZ
  exact hZ

/-- **Guo and Zeng's supercongruence** (`\label{fangc1}` in `arXiv:2103.05830`, obtained by setting
$n = 1$ in `\label{fangc6}`): for every prime $p \ge 5$,
$$\sum_{k=0}^{p-1} (2k + 1)^3 A_k \equiv p^3 \pmod{p^6}.$$ -/
theorem sum_cube_mul_aperyNumber_prime_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ k ∈ Finset.range p, (2 * k + 1 : ℤ) ^ 3 * (aperyNumber k : ℤ)) ≡
      (p : ℤ) ^ 3 [ZMOD ((p : ℤ) ^ 6)] := by
  have hMod := apery_cubic_supercongruence hp5 (le_refl 1)
  have hv1 : padicValNat p 1 = 0 := by simp [padicValNat]
  rw [hv1] at hMod
  simp only [mul_zero, add_zero, Nat.cast_one, one_pow, one_div, inv_one, one_mul, mul_one,
    Finset.range_one, Finset.sum_singleton, aperyNumber_zero, Nat.zero_add] at hMod
  have hCast :
      (∑ k ∈ Finset.range p, ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) - (p : ℚ) ^ 3 =
        (((∑ k ∈ Finset.range p, (2 * k + 1 : ℤ) ^ 3 * (aperyNumber k : ℤ)) -
          (p : ℤ) ^ 3 : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hCast, show (0 : ℚ) = ((0 : ℤ) : ℚ) by rfl, Rat.qModEq_intCast_iff] at hMod
  exact Int.modEq_iff_dvd.mpr (by simpa using Int.modEq_iff_dvd.mp hMod)


/-- Non-vacuity check of `apery_cubic_supercongruence` at $p = 5$, $n = 1$. -/
theorem apery_cubic_supercongruence_p5_n1 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Rat.QModEq (5 ^ (6 + 3 * padicValNat 5 1))
      ((1 / (1 : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (5 * 1),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (5 : ℚ) ^ 3 *
            ∑ k ∈ Finset.range 1,
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact apery_cubic_supercongruence (by decide) (le_refl 1)

/-- Non-vacuity check of `apery_cubic_supercongruence` at $p = 5$, $n = 5$ ($\nu_5(5) = 1$,
modulus $5^9$). -/
theorem apery_cubic_supercongruence_p5_n5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Rat.QModEq (5 ^ (6 + 3 * padicValNat 5 5))
      ((1 / (5 : ℚ) ^ 3) *
        ((∑ k ∈ Finset.range (5 * 5),
            ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)) -
          (5 : ℚ) ^ 3 *
            ∑ k ∈ Finset.range 5,
              ((2 * k + 1 : ℕ) : ℚ) ^ 3 * (aperyNumber k : ℚ)))
      0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact apery_cubic_supercongruence (by decide) (by decide)

end Papers.arxiv_2103_05830
