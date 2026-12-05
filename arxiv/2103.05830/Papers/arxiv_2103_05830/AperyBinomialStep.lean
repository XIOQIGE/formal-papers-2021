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

public import Papers.arxiv_2103_05830.AuxiliaryLemmas
public import Papers.arxiv_2103_05830.Sequences

import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binomial Square Step Congruences and Dyadic-Index Block Divisibility

This module establishes the shared prime-power binomial-square step congruences and index-block
$p$-adic divisibility estimates used in the proofs of Theorem 1.1 (`\label{th1}`, equations
`\label{fangc2}` and `\label{fangc6}`) in Yong Zhang, *Three supercongruences for Apéry numbers
or Franel numbers* (`arXiv:2103.05830`).

## Main declarations

- `Papers.«arxiv-2103.05830».aperyBinomSq`: the squared binomial product
  $\binom{N-1}{k}^2 \binom{N+k}{k}^2$.
- `Papers.«arxiv-2103.05830».qModEq_mul_of_right_modEq_zero`: prime-power product congruence when
  the right factor is congruent to $0$ modulo $p^b$.
- `Papers.«arxiv-2103.05830».aperyBinomSq_step_modEq`: modulo-$p^{4t}$ step expansion of
  `aperyBinomSq (p ^ t * m) k`.
- `Papers.«arxiv-2103.05830».halfIdx`, `Papers.«arxiv-2103.05830».predIdx`: the prime-power
  centered and endpoint index maps $l p^s + (p^s - 1)/2$ and $l p^s + p^s - 1$.
- `Papers.«arxiv-2103.05830».aperyBinomSq_halfIdx_diff_modEq`,
  `Papers.«arxiv-2103.05830».aperyBinomSq_predIdx_diff_modEq`: higher-order prime-power step
  congruences at `halfIdx` and `predIdx`.

## Source correspondence

- `main.tex` (`arXiv:2103.05830`), Section 3 (`\label{fangc23}`,
  `\label{fangc27}`--`\label{fangc30}`, `\label{fangc39}`--`\label{fangc42}`, lines 264--369).
-/

@[expose] public section

namespace Papers.arxiv_2103_05830

open NumberTheory

/-! ### 1. Binomial Square Products and Prime-Power Step Congruences -/

/-- The squared binomial product $\binom{N - 1}{k}^2 \binom{N + k}{k}^2$ appearing in the
Apéry polynomial and cubic Apéry identities. -/
noncomputable def aperyBinomSq (N k : ℕ) : ℚ :=
  ((((N - 1).choose k : ℕ) : ℚ) ^ 2) * ((((N + k).choose k : ℕ) : ℚ) ^ 2)

/-- Definitional unfolding of `aperyBinomSq`. -/
theorem aperyBinomSq_def (N k : ℕ) :
    aperyBinomSq N k =
      ((((N - 1).choose k : ℕ) : ℚ) ^ 2) * ((((N + k).choose k : ℕ) : ℚ) ^ 2) := rfl

/-- `aperyBinomSq N k` is $M$-integral for every modulus $M$. -/
theorem isModIntegral_aperyBinomSq (M N k : ℕ) :
    Rat.IsModIntegral M (aperyBinomSq N k) :=
  ((Rat.isModIntegral_natCast M _).pow 2).mul ((Rat.isModIntegral_natCast M _).pow 2)

/-- If $x \equiv y \pmod{p^a}$ with $x, y$ both $p$-integral and $z \equiv 0 \pmod{p^b}$ with
$b \ge 1$, then $x z \equiv y z \pmod{p^{a + b}}$. -/
theorem qModEq_mul_of_right_modEq_zero {p a b : ℕ} {x y z : ℚ}
    (hb : 1 ≤ b) (hxInt : Rat.IsModIntegral p x) (hyInt : Rat.IsModIntegral p y)
    (hxy : Rat.QModEq (p ^ a) x y) (hz : Rat.QModEq (p ^ b) z 0) :
    Rat.QModEq (p ^ (a + b)) (x * z) (y * z) := by
  set d := x - y
  have hdInt : Rat.IsModIntegral p d := hxInt.sub hyInt
  have hzInt : Rat.IsModIntegral p z := by
    have h0 : z - 0 = z := sub_zero z
    have hz1 := hz.1
    rw [h0] at hz1
    exact hz1.coprime_dvd_right (dvd_pow_self p (by omega))
  have hDenCop : (d.den * z.den).Coprime (p ^ (a + b)) :=
    (hdInt.mul_left hzInt).pow_right (a + b)
  have hDiffEq : x * z - y * z =
      (((d.num * z.num : ℤ)) : ℚ) / (((d.den * z.den : ℕ)) : ℚ) := by
    have hFactor : x * z - y * z = d * z := by dsimp only [d]; ring
    rw [hFactor]
    conv_lhs => rw [← Rat.num_div_den d, ← Rat.num_div_den z]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr d.den_ne_zero, Nat.cast_ne_zero.mpr z.den_ne_zero]
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
    (Nat.mul_ne_zero d.den_ne_zero z.den_ne_zero) hDenCop hDiffEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  have hNumA : ((p ^ a : ℕ) : ℤ) ∣ d.num := hxy.2
  have hNumB : ((p ^ b : ℕ) : ℤ) ∣ z.num := by simpa using hz.2
  have hPowMul : ((p ^ (a + b) : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) * ((p ^ b : ℕ) : ℤ) := by
    rw [pow_add, Nat.cast_mul]
  rw [hPowMul]
  exact mul_dvd_mul hNumA hNumB

/-- Squared version of equation `\label{fangc23}`: for any prime $p$ and $t, m \ge 1$,
$$\binom{p^t m - 1}{k}^2 \binom{p^t m + k}{k}^2 \equiv
  \binom{p^{t-1} m - 1}{\lfloor k/p \rfloor}^2
  \binom{p^{t-1} m + \lfloor k/p \rfloor}{\lfloor k/p \rfloor}^2
  \left(1 - 2 p^{2t} m^2 \sum_{\substack{1 \le j \le k \\ p \nmid j}} \frac{1}{j^2}\right)
  \pmod{p^{4t}}.$$ -/
theorem aperyBinomSq_step_modEq {p t m : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    (hm : 1 ≤ m) (k : ℕ) :
    Rat.QModEq (p ^ (4 * t))
      (aperyBinomSq (p ^ t * m) k)
      (aperyBinomSq (p ^ (t - 1) * m) (k / p) *
        (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) :=
  choose_sub_one_mul_choose_add_sq_modEq ht hm k

/-- Partition of $\sum_{k < p^s L} f(k)$ into $L$ blocks of length $p^s$. -/
theorem sum_range_mul_prime_pow_partition {p : ℕ} (hp : 0 < p) (s L : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range (p ^ s * L), f k =
      ∑ l ∈ Finset.range L, ∑ k ∈ Finset.Ico (l * p ^ s) ((l + 1) * p ^ s), f k := by
  set M := p ^ s
  have hPosM : 0 < M := Nat.pow_pos hp
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_nbij' (fun i ↦ L * M + i) (fun k ↦ k - L * M) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      have hkHi : k < L * M + M := by rw [← Nat.succ_mul]; exact hk.2
      omega
    · intro _ _; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro _ _; simp [Nat.mul_comm]

/-- Quotient by $p$ on the $l$-th block $[l p^s, (l+1) p^s)$ for $s \ge 1$. -/
theorem div_prime_eq_of_mem_Ico {p s l k : ℕ} (hp : 0 < p) (hs : 1 ≤ s)
    (hk : k ∈ Finset.Ico (l * p ^ s) ((l + 1) * p ^ s)) :
    k / p = l * p ^ (s - 1) + (k - l * p ^ s) / p := by
  rw [Finset.mem_Ico] at hk
  have hPs : p ^ s = p ^ (s - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  have hDecomp : k = (k - l * p ^ s) + (l * p ^ (s - 1)) * p := by
    have : l * p ^ s = (l * p ^ (s - 1)) * p := by rw [hPs]; ring
    omega
  conv_lhs => rw [hDecomp]
  rw [Nat.add_mul_div_right _ _ hp, add_comm]

/-- Quotient by $p$ on the $l$-th length-$p$ block $[l p, (l+1) p)$. -/
theorem div_prime_eq_of_mem_Ico_one {p l k : ℕ} (hp : 0 < p)
    (hk : k ∈ Finset.Ico (l * p) ((l + 1) * p)) :
    k / p = l := by
  have h := div_prime_eq_of_mem_Ico (s := 1) hp (le_refl 1) (by simpa using hk)
  rw [Finset.mem_Ico] at hk
  have hRem : k - l * p < p := by rw [Nat.succ_mul] at hk; omega
  simpa [Nat.div_eq_of_lt hRem] using h

/-! ### 2. Interval Multiple Counting and Higher-Order Block Difference Congruences -/

private lemma card_Ico_dvd_ge (M : ℕ) (hM : 0 < M) :
    ∀ (L a : ℕ), L / M ≤ ((Finset.Ico a (a + L)).filter (fun x ↦ M ∣ x)).card := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro a
    rcases lt_or_ge L M with hLt | hGe
    · simp [Nat.div_eq_of_lt hLt]
    · have hStep : L / M = (L - M) / M + 1 := Nat.div_eq_sub_div hM hGe
      rw [hStep]
      have hSubLt : L - M < L := by omega
      have hIH := ih (L - M) hSubLt (a + M)
      have hSplit : (Finset.Ico a (a + L)).filter (fun x ↦ M ∣ x) =
          (Finset.Ico a (a + M)).filter (fun x ↦ M ∣ x) ∪
            (Finset.Ico (a + M) ((a + M) + (L - M))).filter (fun x ↦ M ∣ x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        omega
      have hDisj : Disjoint ((Finset.Ico a (a + M)).filter (fun x ↦ M ∣ x))
          ((Finset.Ico (a + M) ((a + M) + (L - M))).filter (fun x ↦ M ∣ x)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_filter, Finset.mem_Ico] at h1 h2
        omega
      have hOne : 1 ≤ ((Finset.Ico a (a + M)).filter (fun x ↦ M ∣ x)).card := by
        refine Finset.card_pos.mpr ⟨a + (M - a % M) % M, ?_⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        have hModLt : (M - a % M) % M < M := Nat.mod_lt _ hM
        have hDvd : M ∣ a + (M - a % M) % M := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
          have haMod : a % M < M := Nat.mod_lt a hM
          rcases eq_or_ne (a % M) 0 with h0 | hNe0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : M - a % M < M)]
            have : a % M + (M - a % M) = M := by omega
            rw [this, Nat.mod_self]
        exact ⟨⟨by omega, by omega⟩, hDvd⟩
      rw [hSplit, Finset.card_union_of_disjoint hDisj]
      omega

private lemma card_Icc_sub_add_dvd_ge {M m K : ℕ} (hM : 2 ≤ M) (hNotM : ¬ M ∣ m) (hKm : K < m) :
    (2 * K + 1) / M ≤
      ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m - i)).card +
        ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m + i)).card := by
  have hCount := card_Ico_dvd_ge M (by omega) (2 * K + 1) (m - K)
  have hIcoEq : Finset.Ico (m - K) ((m - K) + (2 * K + 1)) = Finset.Icc (m - K) (m + K) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIcoEq] at hCount
  have hUnion : (Finset.Icc (m - K) (m + K)).filter (fun x ↦ M ∣ x) =
      ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m - i)).image (fun i ↦ m - i) ∪
        ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m + i)).image (fun i ↦ m + i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨⟨hLo, hHi⟩, hDvd⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hNe : x ≠ m := fun hEq ↦ hNotM (hEq ▸ hDvd)
      rcases (show x < m ∨ m < x by omega) with hLt | hGt
      · exact Or.inl ⟨m - x, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_sub_self (by omega)]⟩, by omega⟩
      · exact Or.inr ⟨x - m, ⟨⟨by omega, by omega⟩, by rwa [Nat.add_sub_cancel' (by omega)]⟩,
          by omega⟩
    · rcases h with ⟨i, ⟨⟨hi1, hiK⟩, hDvd⟩, rfl⟩ | ⟨i, ⟨⟨hi1, hiK⟩, hDvd⟩, rfl⟩
      · exact ⟨⟨by omega, by omega⟩, hDvd⟩
      · exact ⟨⟨by omega, by omega⟩, hDvd⟩
  rw [hUnion] at hCount
  have hCardLe := Finset.card_union_le
    (((Finset.Icc 1 K).filter (fun i ↦ M ∣ m - i)).image (fun i ↦ m - i))
    (((Finset.Icc 1 K).filter (fun i ↦ M ∣ m + i)).image (fun i ↦ m + i))
  have hCard1 : (((Finset.Icc 1 K).filter (fun i ↦ M ∣ m - i)).image (fun i ↦ m - i)).card ≤
      ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m - i)).card := Finset.card_image_le
  have hCard2 : (((Finset.Icc 1 K).filter (fun i ↦ M ∣ m + i)).image (fun i ↦ m + i)).card ≤
      ((Finset.Icc 1 K).filter (fun i ↦ M ∣ m + i)).card := Finset.card_image_le
  omega

private lemma prod_Icc_sub_eq_choose_mul_factorial {m K : ℕ} (hKm : K < m) :
    (m - 1).choose K * K.factorial = ∏ i ∈ Finset.Icc 1 K, (m - i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hSub : m - 1 - K = m - (K + 1) := by omega
    have hStep := Nat.choose_succ_right_eq (m - 1) K
    rw [hSub] at hStep
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos K), ← ih (by omega), Nat.factorial_succ]
    calc
      (m - 1).choose (K + 1) * ((K + 1) * K.factorial) =
          ((m - 1).choose (K + 1) * (K + 1)) * K.factorial := by ring
      _ = ((m - 1).choose K * (m - (K + 1))) * K.factorial := by rw [hStep]
      _ = (m - 1).choose K * K.factorial * (m - (K + 1)) := by ring

private lemma prod_Icc_add_eq_choose_mul_factorial (m K : ℕ) :
    (m + K).choose K * K.factorial = ∏ i ∈ Finset.Icc 1 K, (m + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hAdd : m + (K + 1) = (m + K) + 1 := by ring
    have hAbs := Nat.add_one_mul_choose_eq (m + K) K
    rw [hAdd, Finset.prod_Icc_succ_top (Nat.succ_pos K), ← ih, Nat.factorial_succ]
    have hCancel : (m + K + 1).choose (K + 1) * (K + 1) = (m + K).choose K * (m + K + 1) := by
      rw [← hAbs, mul_comm]
    calc
      (m + K + 1).choose (K + 1) * ((K + 1) * K.factorial) =
          ((m + K + 1).choose (K + 1) * (K + 1)) * K.factorial := by ring
      _ = ((m + K).choose K * (m + K + 1)) * K.factorial := by rw [hCancel]
      _ = (m + K).choose K * K.factorial * (m + (K + 1)) := by ring

private lemma sum_card_dvd_le_factorization {p B n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) :
    ((Finset.Icc 1 B).filter (fun d ↦ p ^ d ∣ n)).card ≤ n.factorization p := by
  have hSub : (Finset.Icc 1 B).filter (fun d ↦ p ^ d ∣ n) ⊆ Finset.Icc 1 (n.factorization p) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_Icc]
    exact ⟨hd.1.1, (hp.out.pow_dvd_iff_le_factorization (by omega)).mp hd.2⟩
  calc ((Finset.Icc 1 B).filter (fun d ↦ p ^ d ∣ n)).card ≤
      (Finset.Icc 1 (n.factorization p)).card := Finset.card_le_card hSub
    _ = n.factorization p := by rw [Nat.card_Icc]; omega

private lemma sum_card_Icc_dvd_le_factorization_prod {p B : ℕ} [hp : Fact p.Prime] (S : Finset ℕ)
    (f : ℕ → ℕ) (hf : ∀ i ∈ S, 1 ≤ f i) :
    ∑ d ∈ Finset.Icc 1 B, (S.filter (fun i ↦ p ^ d ∣ f i)).card ≤
      (∏ i ∈ S, f i).factorization p := by
  have hNe0 : ∀ i ∈ S, f i ≠ 0 := fun i hi ↦ by have := hf i hi; omega
  rw [Nat.factorization_prod_apply hNe0]
  have hSwap : ∑ d ∈ Finset.Icc 1 B, (S.filter (fun i ↦ p ^ d ∣ f i)).card =
      ∑ i ∈ S, ((Finset.Icc 1 B).filter (fun d ↦ p ^ d ∣ f i)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hSwap]
  exact Finset.sum_le_sum fun i hi ↦ sum_card_dvd_le_factorization (hf i hi)

private lemma pow_dvd_choose_mul_choose_of_block {p t m K : ℕ} [hp : Fact p.Prime]
    (hpOdd : p % 2 = 1) (ht : 1 ≤ t) (hm : ¬ p ∣ m) (hKm : K < m)
    (hBlock : ∀ d ∈ Finset.Icc 1 t, p ^ d ∣ (2 * K + 1) ∨ p ^ d ∣ (2 * K + 2)) :
    p ^ t ∣ ((m - 1).choose K) * ((m + K).choose K) := by
  have hPos1 : 0 < (m - 1).choose K := Nat.choose_pos (by omega)
  have hPos2 : 0 < (m + K).choose K := Nat.choose_pos (by omega)
  have hPosProd : 0 < ((m - 1).choose K) * ((m + K).choose K) := Nat.mul_pos hPos1 hPos2
  rw [hp.out.pow_dvd_iff_le_factorization hPosProd.ne']
  set B := max t (K + 1)
  have hFacVal : K.factorial.factorization p = ∑ d ∈ Finset.Icc 1 B, K / p ^ d :=
    Nat.factorization_factorial (b := B + 1) hp.out
      (Nat.lt_of_le_of_lt (Nat.log_le_self p K) (by omega))
  have hIdProd : (((m - 1).choose K) * ((m + K).choose K)) * (K.factorial * K.factorial) =
      (∏ i ∈ Finset.Icc 1 K, (m - i)) * (∏ i ∈ Finset.Icc 1 K, (m + i)) := by
    calc (((m - 1).choose K) * ((m + K).choose K)) * (K.factorial * K.factorial) =
        ((m - 1).choose K * K.factorial) * ((m + K).choose K * K.factorial) := by ring
      _ = (∏ i ∈ Finset.Icc 1 K, (m - i)) * (∏ i ∈ Finset.Icc 1 K, (m + i)) := by
        rw [prod_Icc_sub_eq_choose_mul_factorial hKm, prod_Icc_add_eq_choose_mul_factorial]
  have hValEq := congrArg (fun n : ℕ ↦ n.factorization p) hIdProd
  have hFacPos : 0 < K.factorial := Nat.factorial_pos K
  have hProdSubPos : 0 < ∏ i ∈ Finset.Icc 1 K, (m - i) :=
    Finset.prod_pos fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
  have hProdAddPos : 0 < ∏ i ∈ Finset.Icc 1 K, (m + i) :=
    Finset.prod_pos fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
  simp only [Nat.factorization_mul hPosProd.ne' (Nat.mul_ne_zero hFacPos.ne' hFacPos.ne'),
    Nat.factorization_mul hFacPos.ne' hFacPos.ne',
    Nat.factorization_mul hProdSubPos.ne' hProdAddPos.ne', Finsupp.coe_add, Pi.add_apply] at hValEq
  have hSubBound := sum_card_Icc_dvd_le_factorization_prod (p := p) (B := B) (Finset.Icc 1 K)
    (fun i ↦ m - i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
  have hAddBound := sum_card_Icc_dvd_le_factorization_prod (p := p) (B := B) (Finset.Icc 1 K)
    (fun i ↦ m + i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
  have hSumLower : ∑ d ∈ Finset.Icc 1 B, (2 * (K / p ^ d) + if d ≤ t then 1 else 0) ≤
      ∑ d ∈ Finset.Icc 1 B,
        (((Finset.Icc 1 K).filter (fun i ↦ p ^ d ∣ m - i)).card +
          ((Finset.Icc 1 K).filter (fun i ↦ p ^ d ∣ m + i)).card) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hPdGe2 : 2 ≤ p ^ d :=
      le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
    have hNotPdM : ¬ p ^ d ∣ m := fun hDvd ↦
      hm (dvd_trans (dvd_pow_self p (by omega)) hDvd)
    have hCountGe := card_Icc_sub_add_dvd_ge (M := p ^ d) hPdGe2 hNotPdM hKm
    by_cases hdt : d ≤ t
    · simp only [hdt, ↓reduceIte]
      have hDivGe : 2 * (K / p ^ d) + 1 ≤ (2 * K + 1) / p ^ d := by
        rcases hBlock d (Finset.mem_Icc.mpr ⟨hd.1, hdt⟩) with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hDivQ : (2 * K + 1) / p ^ d = q := by
            rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hMulLe : p ^ d * (2 * (K / p ^ d)) ≤ 2 * K := by
            have := Nat.mul_div_le K (p ^ d)
            nlinarith
          have hLt : p ^ d * (2 * (K / p ^ d)) < p ^ d * q := by linarith [hMulLe, hq]
          have hStrict : 2 * (K / p ^ d) < q := Nat.lt_of_mul_lt_mul_left hLt
          omega
        · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hq)
          have hDivQ : (2 * K + 1) / p ^ d = q - 1 := by
            have hEq : 2 * K + 1 = (p ^ d - 1) + p ^ d * (q - 1) := by
              have hPosPd : 1 ≤ p ^ d := by omega
              have hLeMul : p ^ d ≤ p ^ d * q := Nat.le_mul_of_pos_right _ hq1
              rw [Nat.mul_sub_one]; omega
            rw [hEq, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega : p ^ d - 1 < p ^ d), zero_add]
          have hOddPd : p ^ d % 2 = 1 := by
            rw [Nat.pow_mod, hpOdd, one_pow]; norm_num
          have hEvenQ : q % 2 = 0 := by
            have hMod2 := congrArg (· % 2) hq
            rw [Nat.mul_mod, hOddPd, one_mul, Nat.mod_mod] at hMod2
            omega
          have hMulLe : p ^ d * (2 * (K / p ^ d)) ≤ 2 * K := by
            have := Nat.mul_div_le K (p ^ d)
            nlinarith
          have hLt : p ^ d * (2 * (K / p ^ d)) < p ^ d * q := by linarith [hMulLe, hq]
          have hStrict : 2 * (K / p ^ d) < q := Nat.lt_of_mul_lt_mul_left hLt
          omega
      linarith [hDivGe, hCountGe]
    · simp only [hdt, ↓reduceIte, add_zero]
      have hDivGe : 2 * (K / p ^ d) ≤ (2 * K + 1) / p ^ d := by
        have hMulLe : p ^ d * (2 * (K / p ^ d)) ≤ 2 * K + 1 := by
          have := Nat.mul_div_le K (p ^ d)
          nlinarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hMulLe)
      linarith [hDivGe, hCountGe]
  have hFilterEq : (Finset.Icc 1 B).filter (fun d ↦ d ≤ t) = Finset.Icc 1 t := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, B]; omega
  have hBoole : (∑ x ∈ Finset.Icc 1 B, if x ≤ t then (1 : ℕ) else 0) =
      ((Finset.Icc 1 B).filter (fun d ↦ d ≤ t)).card := by
    simp [Finset.sum_boole]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hFacVal, hBoole,
    hFilterEq, Nat.card_Icc] at hSumLower
  omega

/-- The centered block index $l p^s + (p^s - 1)/2$. -/
def halfIdx (p s l : ℕ) : ℕ :=
  l * p ^ s + (p ^ s - 1) / 2

theorem halfIdx_def (p s l : ℕ) : halfIdx p s l = l * p ^ s + (p ^ s - 1) / 2 := rfl

theorem halfIdx_zero (p l : ℕ) : halfIdx p 0 l = l := by
  simp [halfIdx]

theorem two_mul_halfIdx_add_one {p s : ℕ} (hpOdd : p % 2 = 1) (l : ℕ) :
    2 * halfIdx p s l + 1 = (2 * l + 1) * p ^ s := by
  dsimp only [halfIdx]
  have hOdd : p ^ s % 2 = 1 := by
    rw [Nat.pow_mod, hpOdd, one_pow]
    rcases eq_or_ne p 1 with rfl | hpNe1
    · simp
    · exact Nat.mod_eq_of_lt (by omega)
  have hPos : 1 ≤ p ^ s := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp at hpOdd
    · exact Nat.one_le_pow s p (by omega)
  have hExpand : (2 * l + 1) * p ^ s = 2 * (l * p ^ s) + p ^ s := by ring
  rw [hExpand]
  omega

theorem halfIdx_div_prime {p s : ℕ} (hp : 0 < p) (hs : 1 ≤ s) (l : ℕ) :
    halfIdx p s l / p = halfIdx p (s - 1) l := by
  dsimp only [halfIdx]
  have hPs : p ^ s = p ^ (s - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hs]
  have hDiv2 : ((p ^ s - 1) / 2) / p = (p ^ (s - 1) - 1) / 2 := by
    rw [Nat.div_div_eq_div_mul, mul_comm 2 p, ← Nat.div_div_eq_div_mul]
    congr 1
    have hPos1 : 1 ≤ p ^ (s - 1) := Nat.one_le_pow (s - 1) p hp
    have hPsStep : p ^ s = (p ^ (s - 1) - 1) * p + p := by
      calc p ^ s = p ^ (s - 1) * p := hPs
        _ = (p ^ (s - 1) - 1 + 1) * p := by rw [Nat.sub_add_cancel hPos1]
        _ = (p ^ (s - 1) - 1) * p + p := by ring
    have hSub : p ^ s - 1 = (p - 1) + (p ^ (s - 1) - 1) * p := by omega
    rw [hSub, Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
  have hSum : l * p ^ s + (p ^ s - 1) / 2 =
      (p ^ s - 1) / 2 + (l * p ^ (s - 1)) * p := by
    rw [hPs]; ring
  rw [hSum, Nat.add_mul_div_right _ _ hp, hDiv2, add_comm]

theorem halfIdx_halfIdx_one {p s : ℕ} (hpOdd : p % 2 = 1) (j : ℕ) :
    halfIdx p s (halfIdx p 1 j) = halfIdx p (s + 1) j := by
  dsimp only [halfIdx]
  simp only [pow_one]
  have hpPos : 0 < p := by omega
  have hOddP : p ^ s % 2 = 1 := by
    rw [Nat.pow_mod, hpOdd, one_pow]
    rcases eq_or_ne p 1 with rfl | hpNe1
    · simp
    · exact Nat.mod_eq_of_lt (by omega)
  have hOddPs1 : p ^ (s + 1) % 2 = 1 := by
    rw [Nat.pow_mod, hpOdd, one_pow]
    rcases eq_or_ne p 1 with rfl | hpNe1
    · simp
    · exact Nat.mod_eq_of_lt (by omega)
  have hPosP : 1 ≤ p := by omega
  have hPosPs : 1 ≤ p ^ s := Nat.one_le_pow s p hpPos
  have hPosPs1 : 1 ≤ p ^ (s + 1) := Nat.one_le_pow (s + 1) p hpPos
  have hPs1 : p ^ (s + 1) = p * p ^ s := by rw [pow_succ']
  have hStep : (p ^ (s + 1) - 1) / 2 = ((p - 1) / 2) * p ^ s + (p ^ s - 1) / 2 := by
    have h2 : 2 * ((p ^ (s + 1) - 1) / 2) = 2 * (((p - 1) / 2) * p ^ s + (p ^ s - 1) / 2) := by
      have hA : 2 * ((p ^ (s + 1) - 1) / 2) = p ^ (s + 1) - 1 := by omega
      have hB : 2 * ((p - 1) / 2) = p - 1 := by omega
      have hC : 2 * ((p ^ s - 1) / 2) = p ^ s - 1 := by omega
      calc 2 * ((p ^ (s + 1) - 1) / 2)
          = p ^ (s + 1) - 1 := hA
        _ = (p - 1) * p ^ s + (p ^ s - 1) := by
          zify [hPosP, hPosPs, hPosPs1]
          rw [pow_succ']
          ring
        _ = (2 * ((p - 1) / 2)) * p ^ s + 2 * ((p ^ s - 1) / 2) := by rw [hB, hC]
        _ = 2 * (((p - 1) / 2) * p ^ s + (p ^ s - 1) / 2) := by ring
    omega
  rw [hStep]
  ring

/-- The block-endpoint index $l p^s + p^s - 1$. -/
def predIdx (p s l : ℕ) : ℕ :=
  l * p ^ s + p ^ s - 1

/-- Definitional unfolding of `predIdx`. -/
theorem predIdx_def (p s l : ℕ) :
    predIdx p s l = l * p ^ s + p ^ s - 1 := rfl

theorem predIdx_zero (p l : ℕ) : predIdx p 0 l = l := by
  simp [predIdx]

theorem predIdx_add_one {p : ℕ} (hp : 0 < p) (s l : ℕ) :
    predIdx p s l + 1 = (l + 1) * p ^ s := by
  dsimp only [predIdx]
  have hPos : 1 ≤ l * p ^ s + p ^ s := by
    have := Nat.one_le_pow s p hp
    omega
  rw [Nat.sub_add_cancel hPos, Nat.add_mul, one_mul]

theorem predIdx_div_prime {p s : ℕ} (hp : 0 < p) (hs : 1 ≤ s) (l : ℕ) :
    predIdx p s l / p = predIdx p (s - 1) l := by
  dsimp only [predIdx]
  have hPs : p ^ s = p ^ (s - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hs]
  have hPos : 1 ≤ (l + 1) * p ^ (s - 1) :=
    Nat.mul_pos (Nat.succ_pos l) (Nat.one_le_pow (s - 1) p hp)
  have hDecomp : l * p ^ s + p ^ s - 1 =
      (p - 1) + ((l + 1) * p ^ (s - 1) - 1) * p := by
    have hEq1 : l * p ^ s + p ^ s = (l + 1) * p ^ (s - 1) * p := by rw [hPs]; ring
    have hPos1 : 1 ≤ l * p ^ s + p ^ s := by
      have := Nat.one_le_pow s p hp
      omega
    have hPos2 : 1 ≤ p := by omega
    zify [hPos1, hPos2, hPos]
    have hEq1Z : ((l * p ^ s + p ^ s : ℕ) : ℤ) = ((l + 1) * p ^ (s - 1) * p : ℕ) :=
      congrArg Nat.cast hEq1
    push_cast at hEq1Z ⊢
    linear_combination hEq1Z
  rw [hDecomp, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
  have : (l + 1) * p ^ (s - 1) - 1 = l * p ^ (s - 1) + p ^ (s - 1) - 1 := by
    rw [Nat.add_mul, one_mul]
  exact this

theorem predIdx_predIdx_one {p s : ℕ} (hp : 0 < p) (j : ℕ) :
    predIdx p s (predIdx p 1 j) = predIdx p (s + 1) j := by
  dsimp only [predIdx]
  simp only [pow_one]
  have hPs : 1 ≤ p ^ s := Nat.one_le_pow s p hp
  have hPs1 : 1 ≤ p ^ (s + 1) := Nat.one_le_pow (s + 1) p hp
  have hPosL : 1 ≤ j * p + p := by omega
  have hPosA : 1 ≤ (j * p + p - 1) * p ^ s + p ^ s := by have := hPs; omega
  have hPosB : 1 ≤ j * p ^ (s + 1) + p ^ (s + 1) := by have := hPs1; omega
  zify [hPosL, hPs, hPs1, hPosA, hPosB]
  rw [pow_succ']
  ring

private lemma choose_sub_one_mul_choose_add_eq_prod' {N k : ℕ} (hk : k < N) :
    (((N - 1).choose k : ℕ) : ℚ) * (((N + k).choose k : ℕ) : ℚ) =
      (-1 : ℚ) ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - (N : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
  rw [choose_sub_one_eq_neg_one_pow_mul_prod hk, choose_add_eq_prod_range N k, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro _ _; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro i _
    have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hi0]
    ring

private lemma choose_sub_one_mul_choose_add_step_exact {p t m : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    {k : ℕ} (hkLt : k < p ^ t * m) :
    (((p ^ t * m - 1).choose k : ℕ) : ℚ) * (((p ^ t * m + k).choose k : ℕ) : ℚ) =
      ((((p ^ (t - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
          (((p ^ (t - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) *
        (-1 : ℚ) ^ (k - k / p) *
        ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          (1 - (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
  have hSplit : p ^ t * m = (p ^ (t - 1) * m) * p := by
    rw [show p ^ t = p ^ (t - 1) * p by rw [← pow_succ, Nat.sub_add_cancel ht]]; ring
  have hkDivLt : k / p < p ^ (t - 1) * m :=
    (Nat.div_lt_iff_lt_mul hp).mpr (hSplit ▸ hkLt)
  have hLin1 := choose_sub_one_mul_choose_add_eq_prod' hkLt
  have hLin2 := choose_sub_one_mul_choose_add_eq_prod' hkDivLt
  have hDvdProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ p ∣ j),
      (1 - ((p ^ t * m : ℕ) : ℚ) ^ 2 / (j : ℚ) ^ 2) =
      ∏ l ∈ Finset.Icc 1 (k / p),
        (1 - ((p ^ (t - 1) * m : ℕ) : ℚ) ^ 2 / (l : ℚ) ^ 2) := by
    refine (Finset.prod_nbij' (fun l ↦ p * l) (fun j ↦ j / p) ?_ ?_ ?_ ?_ ?_).symm
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hMulLe : p * l ≤ k := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp).mp hl.2
      exact ⟨⟨Nat.mul_pos hp hl.1, hMulLe⟩, dvd_mul_right p l⟩
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc]
      obtain ⟨q, rfl⟩ := hj.2
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | _
        · simp at hj
        · omega
      rw [Nat.mul_div_cancel_left q hp]
      exact ⟨hq1, (Nat.le_div_iff_mul_le hp).mpr (by linarith [hj.1.2])⟩
    · intro l _; exact Nat.mul_div_cancel_left l hp
    · intro j hj; rw [Finset.mem_filter] at hj; exact Nat.mul_div_cancel' hj.2
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hSplit, Nat.cast_mul (p ^ (t - 1) * m) p, Nat.cast_mul p l]
      field_simp [hp0, hl0]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 k) (fun j ↦ p ∣ j),
    hDvdProd] at hLin1
  have hkSplit : k = k / p + (k - k / p) := (Nat.add_sub_cancel' (Nat.div_le_self k p)).symm
  have hSign : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k / p) * (-1 : ℚ) ^ (k - k / p) := by
    conv_lhs => rw [hkSplit, pow_add]
  have hNSq : ((p ^ t * m : ℕ) : ℚ) ^ 2 = (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 := by
    push_cast; rw [mul_pow, ← pow_mul, Nat.mul_comm t 2]
  have hCoprimeProd : ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
      (1 - ((p ^ t * m : ℕ) : ℚ) ^ 2 / (j : ℚ) ^ 2) =
      ∏ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
        (1 - (p : ℚ) ^ (2 * t) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [hNSq]
  rw [hLin1, hLin2, hSign, hCoprimeProd]
  ring

private lemma pow_two_mul_dvd_aperyBinomSq_of_block {p R m t K : ℕ} [hp : Fact p.Prime]
    (hpOdd : p % 2 = 1) (ht : 1 ≤ t) (hm : ¬ p ∣ m)
    (hBlock : ∀ d ∈ Finset.Icc 1 t, p ^ d ∣ (2 * (K / p ^ R) + 1) ∨ p ^ d ∣ (2 * (K / p ^ R) + 2)) :
    ∃ z : ℤ, aperyBinomSq (p ^ R * m) K = ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ) := by
  suffices hBase : ∃ w : ℤ,
      (((p ^ R * m - 1).choose K : ℕ) : ℚ) * (((p ^ R * m + K).choose K : ℕ) : ℚ) =
        ((p ^ t : ℕ) : ℚ) * (w : ℚ) by
    rcases hBase with ⟨w, hw⟩
    refine ⟨w ^ 2, ?_⟩
    have hSq : aperyBinomSq (p ^ R * m) K =
        ((((p ^ R * m - 1).choose K : ℕ) : ℚ) * (((p ^ R * m + K).choose K : ℕ) : ℚ)) ^ 2 := by
      dsimp only [aperyBinomSq]; ring
    rw [hSq, hw]
    push_cast
    rw [pow_mul]
    ring
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  induction R generalizing K with
  | zero =>
    simp only [pow_zero, one_mul, Nat.div_one] at hBlock ⊢
    rcases lt_or_ge K m with hKm | hGe
    · obtain ⟨q, hq⟩ := pow_dvd_choose_mul_choose_of_block hpOdd ht hm hKm hBlock
      refine ⟨(q : ℤ), ?_⟩
      have hCast := congrArg (Nat.cast : ℕ → ℚ) hq
      push_cast at hCast ⊢
      exact hCast
    · refine ⟨0, ?_⟩
      rw [Nat.choose_eq_zero_of_lt (by omega : m - 1 < K)]
      simp
  | succ R ih =>
    have hBlock' : ∀ d ∈ Finset.Icc 1 t,
        p ^ d ∣ (2 * ((K / p) / p ^ R) + 1) ∨ p ^ d ∣ (2 * ((K / p) / p ^ R) + 2) := by
      intro d hd
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hBlock d hd
    obtain ⟨w', hw'⟩ := ih (K := K / p) hBlock'
    rcases lt_or_ge K (p ^ (R + 1) * m) with hKLt | hKGe
    · have hExact := choose_sub_one_mul_choose_add_step_exact hp.out.pos (by omega : 1 ≤ R + 1)
        hKLt
      rw [Nat.add_sub_cancel, hw'] at hExact
      set G : ℚ := (-1 : ℚ) ^ (K - K / p) *
        ∏ j ∈ (Finset.Icc 1 K).filter (fun j ↦ ¬ p ∣ j),
          (1 - (p : ℚ) ^ (2 * (R + 1)) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)
      have hGInt : Rat.IsModIntegral p G := by
        dsimp only [G]
        refine ((Rat.isModIntegral_one _).neg.pow _).mul
          (Rat.isModIntegral_prod _ _ fun j hj ↦ ?_)
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_left 2
        have hNum : Rat.IsModIntegral p ((p : ℚ) ^ (2 * (R + 1)) * (m : ℚ) ^ 2) :=
          ((Rat.isModIntegral_natCast _ p).pow _).mul ((Rat.isModIntegral_natCast _ m).pow 2)
        have hDen : Rat.IsModIntegral p (((j : ℚ) ^ 2)⁻¹) := by
          simpa [Nat.cast_pow] using
            (Rat.isModIntegral_one p).div_natCast (pow_ne_zero 2 (by omega)) hCop
        exact (Rat.isModIntegral_one _).sub ((hNum.mul hDen).congr (by ring))
      have hL0 : Rat.QModEq (p ^ t)
          ((((p ^ (R + 1) * m - 1).choose K : ℕ) : ℚ) *
            (((p ^ (R + 1) * m + K).choose K : ℕ) : ℚ)) 0 := by
        have hMul := Rat.qModEq_mul_prime_pow_zero
          ((Rat.isModIntegral_intCast p w').mul hGInt) (le_refl t)
        rw [hExact]
        exact hMul.congr (by push_cast; ring) rfl
      set L : ℕ := (p ^ (R + 1) * m - 1).choose K * (p ^ (R + 1) * m + K).choose K
      have hLInt : (((p ^ (R + 1) * m - 1).choose K : ℕ) : ℚ) *
          (((p ^ (R + 1) * m + K).choose K : ℕ) : ℚ) - 0 = ((L : ℤ) : ℚ) := by
        dsimp only [L]; push_cast; ring
      have hDvdZ : ((p ^ t : ℕ) : ℤ) ∣ (L : ℤ) := by
        have h2 := hL0.2
        rwa [hLInt, Rat.num_intCast] at h2
      obtain ⟨uZ, huZ⟩ := hDvdZ
      refine ⟨uZ, ?_⟩
      have hCastQ : ((L : ℤ) : ℚ) = ((p ^ t : ℕ) : ℚ) * (uZ : ℚ) := by exact_mod_cast huZ
      dsimp only [L] at hCastQ
      push_cast at hCastQ ⊢
      exact hCastQ
    · have hPosR1 : 1 ≤ p ^ (R + 1) * m :=
        Nat.mul_pos (Nat.one_le_pow _ _ hp.out.pos) hm1
      refine ⟨0, ?_⟩
      rw [Nat.choose_eq_zero_of_lt (by omega : p ^ (R + 1) * m - 1 < K)]
      simp

private lemma halfIdx_div_prime_pow {p : ℕ} (hp : 0 < p) :
    ∀ (R s j : ℕ), halfIdx p (R + s) j / p ^ R = halfIdx p s j
  | 0, s, j => by simp
  | R + 1, s, j => by
    rw [show R + 1 + s = (R + s) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      halfIdx_div_prime hp (by omega), Nat.add_sub_cancel]
    exact halfIdx_div_prime_pow hp R s j

private lemma predIdx_div_prime_pow {p : ℕ} (hp : 0 < p) :
    ∀ (R s j : ℕ), predIdx p (R + s) j / p ^ R = predIdx p s j
  | 0, s, j => by simp
  | R + 1, s, j => by
    rw [show R + 1 + s = (R + s) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      predIdx_div_prime hp (by omega), Nat.add_sub_cancel]
    exact predIdx_div_prime_pow hp R s j

private lemma aperyBinomSq_step_modEq_of_dvd {p r m t : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    (hm : 1 ≤ m) (k : ℕ) {z : ℤ}
    (hz : aperyBinomSq (p ^ (r - 1) * m) (k / p) = ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ)) :
    Rat.QModEq (p ^ (4 * r + 2 * t))
      (aperyBinomSq (p ^ r * m) k)
      (aperyBinomSq (p ^ (r - 1) * m) (k / p) *
        (1 - 2 * ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j),
          ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2))) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using aperyBinomSq_step_modEq (p := p) (t := r) (m := m) hr hm k
  · rcases le_or_gt (p ^ r * m) k with hkGe | hkLt
    · have hPosR : 1 ≤ p ^ r * m := Nat.mul_pos (Nat.one_le_pow _ _ hp.out.pos) hm
      have hPosR1 : 1 ≤ p ^ (r - 1) * m := Nat.mul_pos (Nat.one_le_pow _ _ hp.out.pos) hm
      have hSplit : p ^ r * m = (p ^ (r - 1) * m) * p := by
        rw [show p ^ r = p ^ (r - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hr]]; ring
      have hkDivGe : p ^ (r - 1) * m ≤ k / p :=
        (Nat.le_div_iff_mul_le hp.out.pos).mpr (hSplit ▸ hkGe)
      have h0L : aperyBinomSq (p ^ r * m) k = 0 := by
        dsimp only [aperyBinomSq]
        rw [Nat.choose_eq_zero_of_lt (by omega : p ^ r * m - 1 < k)]
        simp
      have h0R : aperyBinomSq (p ^ (r - 1) * m) (k / p) = 0 := by
        dsimp only [aperyBinomSq]
        rw [Nat.choose_eq_zero_of_lt (by omega : p ^ (r - 1) * m - 1 < k / p)]
        simp
      rw [h0L, h0R, zero_mul]
    · set S := (Finset.Icc 1 k).filter (fun j ↦ ¬ p ∣ j)
      set T : ℚ := ∑ j ∈ S, ((m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹))
      have hProdS : Rat.QModEq (p ^ (4 * r))
          ((∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) ^ 2)
          (1 - 2 * ∑ j ∈ S, ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) := by
        have hRewriteProd : ∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
            ∏ j ∈ S, (1 + ((p ^ (2 * r) : ℕ) : ℚ) * (-(m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹))) := by
          refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
        have haInt : ∀ j ∈ S,
            Rat.IsModIntegral (p ^ (2 * r)) (-(m : ℚ) ^ 2 * (((j : ℚ) ^ 2)⁻¹)) := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hCop := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_left 2).pow_right (2 * r)
          simpa [Nat.cast_pow] using ((Rat.isModIntegral_natCast _ m).pow 2).neg.mul
            ((Rat.isModIntegral_one _).div_natCast (pow_ne_zero 2 (by omega)) hCop)
        have hP1 := Rat.qModEq_prod_one_add_mul_prime_sq S _ haInt
        have hPowEq : (p ^ (2 * r)) ^ 2 = p ^ (4 * r) := by
          rw [← pow_mul, show 2 * r * 2 = 4 * r by omega]
        rw [hPowEq, ← hRewriteProd] at hP1
        have hP1Int : Rat.IsModIntegral (p ^ (4 * r))
            (∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) := by
          refine Rat.isModIntegral_prod S _ fun j hj ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hCop := ((hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_left 2).pow_right (4 * r)
          have hTermInt : Rat.IsModIntegral (p ^ (4 * r))
              ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
            rw [div_eq_mul_inv]
            exact (((Rat.isModIntegral_natCast _ p).pow _).mul
              ((Rat.isModIntegral_natCast _ m).pow 2)).mul
              (by simpa [Nat.cast_pow] using
                (Rat.isModIntegral_one _).div_natCast (pow_ne_zero 2 (by omega)) hCop)
          exact (Rat.isModIntegral_one _).sub hTermInt
        have hSq := hP1.pow hP1Int 2
        have hTInt : Rat.IsModIntegral p T := by
          refine Rat.isModIntegral_sum S _ fun j hj ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hCop := (hp.out.coprime_iff_not_dvd.mpr hj.2).symm.pow_left 2
          simpa [Nat.cast_pow] using ((Rat.isModIntegral_natCast p m).pow 2).mul
            ((Rat.isModIntegral_one p).div_natCast (pow_ne_zero 2 (by omega)) hCop)
        have hRem0 : Rat.QModEq (p ^ (4 * r)) ((p : ℚ) ^ (4 * r) * T ^ 2) 0 :=
          Rat.qModEq_mul_prime_pow_zero (hTInt.pow 2) (le_refl (4 * r))
        have hSumPull : ∑ j ∈ S, ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
            (p : ℚ) ^ (2 * r) * T := by
          dsimp only [T]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hSumPull]
        have hPow4r : ((p : ℚ) ^ (2 * r)) ^ 2 = (p : ℚ) ^ (4 * r) := by
          rw [← pow_mul, show 2 * r * 2 = 4 * r by omega]
        refine (hSq.congr rfl ?_).trans
          (((Rat.QModEq.refl (p ^ (4 * r)) (1 - 2 * ((p : ℚ) ^ (2 * r) * T))).add hRem0).congr
            rfl (by ring))
        calc (1 + ((p ^ (2 * r) : ℕ) : ℚ) * ∑ j ∈ S, -(m : ℚ) ^ 2 * ((j : ℚ) ^ 2)⁻¹) ^ 2
            = (1 - (p : ℚ) ^ (2 * r) * T) ^ 2 := by
                congr 1
                dsimp only [T]
                rw [sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
          _ = 1 - 2 * ((p : ℚ) ^ (2 * r) * T) + ((p : ℚ) ^ (2 * r)) ^ 2 * T ^ 2 := by ring
          _ = 1 - 2 * ((p : ℚ) ^ (2 * r) * T) + (p : ℚ) ^ (4 * r) * T ^ 2 := by rw [hPow4r]
      have hExactSq : aperyBinomSq (p ^ r * m) k =
          aperyBinomSq (p ^ (r - 1) * m) (k / p) *
            (∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) ^ 2 := by
        have hStep := choose_sub_one_mul_choose_add_step_exact hp.out.pos hr hkLt
        have hSignSq : ((-1 : ℚ) ^ (k - k / p)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        have hSq1 : aperyBinomSq (p ^ r * m) k =
            ((((p ^ r * m - 1).choose k : ℕ) : ℚ) * (((p ^ r * m + k).choose k : ℕ) : ℚ)) ^ 2 := by
          dsimp only [aperyBinomSq]; ring
        have hSq2 : aperyBinomSq (p ^ (r - 1) * m) (k / p) =
            ((((p ^ (r - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
              (((p ^ (r - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) ^ 2 := by
          dsimp only [aperyBinomSq]; ring
        rw [hSq1, hStep, hSq2]
        calc (((((p ^ (r - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
              (((p ^ (r - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) *
              (-1 : ℚ) ^ (k - k / p) *
              ∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) ^ 2
            = ((((p ^ (r - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
                  (((p ^ (r - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) ^ 2 *
                ((-1 : ℚ) ^ (k - k / p)) ^ 2 *
                (∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) ^ 2 := by ring
          _ = ((((p ^ (r - 1) * m - 1).choose (k / p) : ℕ) : ℚ) *
                  (((p ^ (r - 1) * m + k / p).choose (k / p) : ℕ) : ℚ)) ^ 2 *
                (∏ j ∈ S, (1 - (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2)) ^ 2 := by
              rw [hSignSq]; ring
      have hMulZ := hProdS.mul_left (Rat.isModIntegral_intCast (p ^ (4 * r)) z)
      have hLift := hMulZ.mul_prime_pow_modulus (p := p) (k := 2 * t) (m := 4 * r) (by omega)
      rw [show 2 * t + 4 * r = 4 * r + 2 * t by omega] at hLift
      rw [hExactSq, hz]
      exact hLift.congr (by push_cast; ring) (by push_cast; ring)

/-- Higher-order binomial-square difference congruence at `halfIdx` (`\label{fangc28}`):
for $p \ge 5$, $r \ge 1$, $p \nmid m$, and $t, j \in \mathbb{N}$,
$$A(p^r m, \mathrm{halfIdx}(p, r + 1 + t, j)) - A(p^{r-1} m, \mathrm{halfIdx}(p, r + t, j))
  \equiv 0 \pmod{p^{3r + 1 + t}}.$$ -/
theorem aperyBinomSq_halfIdx_diff_modEq {p r m t j : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + 1 + t))
      (aperyBinomSq (p ^ r * m) (halfIdx p (r + 1 + t) j) -
        aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j))
      0 := by
  have hpOdd : p % 2 = 1 := by obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two (by omega); omega
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  set K := halfIdx p (r + 1 + t) j
  have hKDiv : K / p = halfIdx p (r + t) j := by
    simpa [Nat.add_sub_cancel] using halfIdx_div_prime hp.out.pos (by omega : 1 ≤ r + 1 + t) j
  have hDivCoef : ∃ z : ℤ,
      aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j) =
        ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨(((p ^ (r - 1) * m - 1).choose (halfIdx p r j) *
          (p ^ (r - 1) * m + halfIdx p r j).choose (halfIdx p r j) : ℕ) : ℤ) ^ 2, ?_⟩
      simp [aperyBinomSq]; ring
    · refine pow_two_mul_dvd_aperyBinomSq_of_block hpOdd (by omega : 1 ≤ t) hm ?_
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hDivR : halfIdx p (r + t) j / p ^ (r - 1) = halfIdx p (t + 1) j := by
        have hEq : r + t = (r - 1) + (t + 1) := by omega
        rw [hEq]
        exact halfIdx_div_prime_pow hp.out.pos (r - 1) (t + 1) j
      have hLeT1 : d ≤ t + 1 := by omega
      rw [hDivR, two_mul_halfIdx_add_one hpOdd]
      exact Or.inl (dvd_mul_of_dvd_right (pow_dvd_pow p hLeT1) _)
  rcases hDivCoef with ⟨z, hz⟩
  have hzK : aperyBinomSq (p ^ (r - 1) * m) (K / p) = ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ) := by
    rw [hKDiv]; exact hz
  have hStep := aperyBinomSq_step_modEq_of_dvd (p := p) (r := r) (m := m) (t := t) hr hm1 K hzK
  rw [hKDiv] at hStep
  have hHarm := sum_Icc_mul_pow_add_half_coprime_sq_inv_modEq_zero (p := p) (s := r + 1 + t)
    hp5 (by omega) j
  have hStepSub : Rat.QModEq (p ^ (4 * r + 2 * t))
      (aperyBinomSq (p ^ r * m) K - aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j))
      (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
        aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j) *
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
    have hRefl := Rat.QModEq.refl (p ^ (4 * r + 2 * t))
      (aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j))
    have hPull : ∑ j ∈ (Finset.Icc 1 K).filter (fun j ↦ ¬ p ∣ j),
        ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
        ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2) *
          ∑ j ∈ (Finset.Icc 1 K).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    refine (hStep.sub hRefl).congr rfl ?_
    rw [mul_sub, mul_one, sub_sub_cancel_left, hPull]
    ring
  have hRhsZero : Rat.QModEq (p ^ (3 * r + 1 + 3 * t))
      (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
        aperyBinomSq (p ^ (r - 1) * m) (halfIdx p (r + t) j) *
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹))
      0 := by
    rw [hz]
    have hCoefInt : Rat.IsModIntegral p (-2 * (m : ℚ) ^ 2 * (z : ℚ)) :=
      ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
        (Rat.isModIntegral_intCast p z)
    have hPreZero : Rat.QModEq (p ^ (2 * r + 2 * t))
        ((p : ℚ) ^ (2 * r) * (((p ^ (2 * t) : ℕ) : ℚ) * (-2 * (m : ℚ) ^ 2 * (z : ℚ)))) 0 := by
      have hMul := Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl (2 * r + 2 * t))
      exact hMul.congr (by push_cast; rw [pow_add]; ring) rfl
    have hPreInt : Rat.IsModIntegral p
        ((p : ℚ) ^ (2 * r) * (((p ^ (2 * t) : ℕ) : ℚ) * (-2 * (m : ℚ) ^ 2 * (z : ℚ)))) :=
      ((Rat.isModIntegral_natCast p p).pow (2 * r)).mul
        ((Rat.isModIntegral_natCast p (p ^ (2 * t))).mul hCoefInt)
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ r + 1 + t)
      hPreInt (Rat.isModIntegral_zero p) hPreZero hHarm
    have hExp : (2 * r + 2 * t) + (r + 1 + t) = 3 * r + 1 + 3 * t := by omega
    rw [hExp] at hTot
    refine hTot.congr ?_ (zero_mul _)
    dsimp only [K, halfIdx]
    ring
  exact (hStepSub.of_dvd (pow_dvd_pow p (by omega : 3 * r + 1 + t ≤ 4 * r + 2 * t))).trans
    (hRhsZero.of_dvd (pow_dvd_pow p (by omega : 3 * r + 1 + t ≤ 3 * r + 1 + 3 * t)))

/-- Higher-order binomial-square difference congruence at `predIdx` (eq. (3.21) /
`\label{fangc39}`):
for $p \ge 5$, $r \ge 1$, $p \nmid m$, and $t, j \in \mathbb{N}$,
$$A(p^r m, \mathrm{predIdx}(p, r + t, j)) - A(p^{r-1} m, \mathrm{predIdx}(p, r - 1 + t, j))
  \equiv 0 \pmod{p^{3r + t}}.$$ -/
theorem aperyBinomSq_predIdx_diff_modEq {p r m t j : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) (hm : ¬ p ∣ m) :
    Rat.QModEq (p ^ (3 * r + t))
      (aperyBinomSq (p ^ r * m) (predIdx p (r + t) j) -
        aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j))
      0 := by
  have hpOdd : p % 2 = 1 := by obtain ⟨k, rfl⟩ := hp.out.odd_of_ne_two (by omega); omega
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  set K := predIdx p (r + t) j
  have hKDiv : K / p = predIdx p (r - 1 + t) j := by
    have hEq : r + t - 1 = r - 1 + t := by omega
    simpa [hEq] using predIdx_div_prime hp.out.pos (by omega : 1 ≤ r + t) j
  have hDivCoef : ∃ z : ℤ,
      aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j) =
        ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨(((p ^ (r - 1) * m - 1).choose (predIdx p (r - 1) j) *
          (p ^ (r - 1) * m + predIdx p (r - 1) j).choose (predIdx p (r - 1) j) : ℕ) : ℤ) ^ 2, ?_⟩
      simp [aperyBinomSq]; ring
    · refine pow_two_mul_dvd_aperyBinomSq_of_block hpOdd (by omega : 1 ≤ t) hm ?_
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [predIdx_div_prime_pow hp.out.pos (r - 1) t j]
      have hAdd2 : 2 * predIdx p t j + 2 = 2 * (j + 1) * p ^ t := by
        have h1 := predIdx_add_one hp.out.pos t j
        calc 2 * predIdx p t j + 2 = 2 * (predIdx p t j + 1) := by ring
          _ = 2 * ((j + 1) * p ^ t) := by rw [h1]
          _ = 2 * (j + 1) * p ^ t := by ring
      rw [hAdd2]
      exact Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow p hd.2) _)
  rcases hDivCoef with ⟨z, hz⟩
  have hzK : aperyBinomSq (p ^ (r - 1) * m) (K / p) = ((p ^ (2 * t) : ℕ) : ℚ) * (z : ℚ) := by
    rw [hKDiv]; exact hz
  have hStep := aperyBinomSq_step_modEq_of_dvd (p := p) (r := r) (m := m) (t := t) hr hm1 K hzK
  rw [hKDiv] at hStep
  have hHarm := sum_Icc_mul_pow_add_pred_coprime_sq_inv_modEq_zero (p := p) (s := r + t)
    hp5 (by omega) j
  have hStepSub : Rat.QModEq (p ^ (4 * r + 2 * t))
      (aperyBinomSq (p ^ r * m) K - aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j))
      (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
        aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j) *
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹)) := by
    have hRefl := Rat.QModEq.refl (p ^ (4 * r + 2 * t))
      (aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j))
    have hPull : ∑ j ∈ (Finset.Icc 1 K).filter (fun j ↦ ¬ p ∣ j),
        ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 / (j : ℚ) ^ 2) =
        ((p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2) *
          ∑ j ∈ (Finset.Icc 1 K).filter (fun j ↦ ¬ p ∣ j), (((j : ℚ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    refine (hStep.sub hRefl).congr rfl ?_
    rw [mul_sub, mul_one, sub_sub_cancel_left, hPull]
    ring
  have hRhsZero : Rat.QModEq (p ^ (3 * r + 3 * t))
      (-2 * (p : ℚ) ^ (2 * r) * (m : ℚ) ^ 2 *
        aperyBinomSq (p ^ (r - 1) * m) (predIdx p (r - 1 + t) j) *
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i ↦ ¬ p ∣ i), (((i : ℚ) ^ 2)⁻¹))
      0 := by
    rw [hz]
    have hCoefInt : Rat.IsModIntegral p (-2 * (m : ℚ) ^ 2 * (z : ℚ)) :=
      ((Rat.isModIntegral_intCast p (-2)).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
        (Rat.isModIntegral_intCast p z)
    have hPreZero : Rat.QModEq (p ^ (2 * r + 2 * t))
        ((p : ℚ) ^ (2 * r) * (((p ^ (2 * t) : ℕ) : ℚ) * (-2 * (m : ℚ) ^ 2 * (z : ℚ)))) 0 := by
      have hMul := Rat.qModEq_mul_prime_pow_zero hCoefInt (le_refl (2 * r + 2 * t))
      exact hMul.congr (by push_cast; rw [pow_add]; ring) rfl
    have hPreInt : Rat.IsModIntegral p
        ((p : ℚ) ^ (2 * r) * (((p ^ (2 * t) : ℕ) : ℚ) * (-2 * (m : ℚ) ^ 2 * (z : ℚ)))) :=
      ((Rat.isModIntegral_natCast p p).pow (2 * r)).mul
        ((Rat.isModIntegral_natCast p (p ^ (2 * t))).mul hCoefInt)
    have hTot := qModEq_mul_of_right_modEq_zero (by omega : 1 ≤ r + t)
      hPreInt (Rat.isModIntegral_zero p) hPreZero hHarm
    have hExp : (2 * r + 2 * t) + (r + t) = 3 * r + 3 * t := by omega
    rw [hExp] at hTot
    refine hTot.congr ?_ (zero_mul _)
    dsimp only [K, predIdx]
    ring
  exact (hStepSub.of_dvd (pow_dvd_pow p (by omega : 3 * r + t ≤ 4 * r + 2 * t))).trans
    (hRhsZero.of_dvd (pow_dvd_pow p (by omega : 3 * r + t ≤ 3 * r + 3 * t)))

end Papers.arxiv_2103_05830
