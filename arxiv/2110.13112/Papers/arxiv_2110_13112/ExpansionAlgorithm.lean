module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hester Graves, "The Minimal Euclidean
   Function on the Gaussian Integers", arXiv:2110.13112, https://arxiv.org/abs/2110.13112.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13112.Algorithm
public import Papers.arxiv_2110_13112.Expansions
public import Papers.arxiv_2110_13112.StructuralSets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Minimal $(1+i)$-ary Expansion Algorithm and Symmetries

Completes Section 4 and Section 2 reflection symmetries of Hester Graves, *"The Minimal Euclidean
Function on the Gaussian Integers"* (`arXiv:2110.13112v1`) under standard Lean axioms:
`expansionTopDigit`, `expansion_step_descent`, `minimalExpansionDigits`, `evalBaseOnePlusI`,
`minimalExpansionDigits_length`, `minimalExpansionDigits_mem_baseDigits`,
`minimalExpansionDigits_eval`, `minimalExpansionDigits_getLast_ne_zero`,
`minimal_expansion_length_minimal`, `naive_expansion_descent`, `minimalExpansionDigits_90_add_44i`,
the four-line reflection symmetries of $S_n$, $B_n$, and $D_n$, and `erratum_doily_mainresult_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2110_13112

open GaussianInt EuclideanDomain Zsqrtd

/-! ### Top digit selection and descent step -/

private lemma neg_i_pow_mul_one_add_i_pow_two_mul (k : ℕ) :
    (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ (2 * k) = (2 : GaussianInt) ^ k := by
  rw [pow_mul, show (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 1⟩ * 2 by decide, mul_pow, ← mul_assoc,
    ← mul_pow, show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 by decide, one_pow, one_mul]

private lemma sub_top_mem_baseOnePlusISet {n m : ℕ} (hnm : n = m + 1) {z top : GaussianInt}
    (hex : ∃ v : Fin (n + 1) → GaussianInt,
      (∀ j, v j ∈ baseDigits) ∧
      z = ∑ j : Fin (n + 1), v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ) ∧
      v ⟨n, by omega⟩ * (⟨1, 1⟩ : GaussianInt) ^ n = top) :
    z - top ∈ baseOnePlusISet m := by
  subst hnm
  rcases hex with ⟨v, hv, hsum, htop⟩
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : (Fin.last (m + 1) : Fin (m + 2)) = ⟨m + 1, by omega⟩ := rfl
  simp only [Fin.val_castSucc, Fin.val_last] at hsum
  rw [hlast, htop] at hsum
  exact ⟨fun j ↦ v j.castSucc, fun j ↦ hv j.castSucc, by rw [hsum, add_sub_cancel_right]⟩

/-- Leading $(1 + i)$-ary digit $u_n \in \{0, \pm 1, \pm i\}$ selected for $z \in \mathbb{Z}[i]$
with $n = \phi_{\mathbb{Z}[i]}(z)$ (returning $0$ at $z = 0$). -/
def expansionTopDigit (z : GaussianInt) : GaussianInt :=
  if z = 0 then 0
  else
    let n := binaryPhi z
    let k := n / 2
    let u : GaussianInt := (⟨0, -1⟩ : GaussianInt) ^ k
    if n % 2 = 0 then
      if |z.im| ≤ z.re then u
      else if |z.im| ≤ -z.re then -u
      else if |z.re| ≤ -z.im then -⟨0, 1⟩ * u
      else ⟨0, 1⟩ * u
    else
      if 0 ≤ z.re ∧ 0 ≤ z.im then u
      else if z.re ≤ 0 ∧ z.im ≤ 0 then -u
      else if 0 ≤ z.re ∧ z.im ≤ 0 then -⟨0, 1⟩ * u
      else ⟨0, 1⟩ * u

private lemma isUnit_expansionTopDigit {z : GaussianInt} (hz : z ≠ 0) :
    IsUnit (expansionTopDigit z) := by
  dsimp only [expansionTopDigit]
  rw [ite_eq_right hz]
  have hi : IsUnit (⟨0, 1⟩ : GaussianInt) := isUnit_iff_eq.mpr (by decide)
  have hu : IsUnit ((⟨0, -1⟩ : GaussianInt) ^ (binaryPhi z / 2)) :=
    (isUnit_iff_eq.mpr (by decide)).pow _
  split_ifs <;> simp [hi, hu]

/-- Every leading digit produced by `expansionTopDigit` lies in `baseDigits`. -/
theorem expansionTopDigit_mem_baseDigits (z : GaussianInt) :
    expansionTopDigit z ∈ baseDigits := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [expansionTopDigit]
  · exact (mem_baseDigits_iff _).mpr (Or.inr (isUnit_expansionTopDigit hz))

/-- For every nonzero $z \in \mathbb{Z}[i]$, `expansionTopDigit z` is nonzero. -/
theorem expansionTopDigit_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    expansionTopDigit z ≠ 0 :=
  (isUnit_expansionTopDigit hz).ne_zero

/-- Multiplying `expansionTopDigit z` by $(1 + i)^{\phi(z)}$ recovers `evenTopTerm` or
`oddTopTerm` according to the parity of $\phi(z)$. -/
theorem expansionTopDigit_mul_pow_eq (z : GaussianInt) :
    expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (binaryPhi z) =
      if z = 0 then 0
      else if binaryPhi z % 2 = 0 then evenTopTerm (binaryPhi z / 2) z
      else oddTopTerm (binaryPhi z / 2) z := by
  by_cases hz : z = 0
  · subst hz; simp [expansionTopDigit]
  · rw [expansionTopDigit, ite_eq_right hz, ite_eq_right hz]
    dsimp only
    set n := binaryPhi z
    set k := n / 2
    by_cases hpar : n % 2 = 0
    · have hpow : (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ n =
          (2 : GaussianInt) ^ k := by
        rw [show n = 2 * k by omega, neg_i_pow_mul_one_add_i_pow_two_mul]
      rw [ite_eq_left hpar, ite_eq_left hpar, evenTopTerm_def]
      split_ifs <;> [exact hpow; rw [neg_mul, hpow]; (rw [mul_assoc, hpow]; ring);
        (rw [mul_assoc, hpow]; ring)]
    · have hpow : (⟨0, -1⟩ : GaussianInt) ^ k * (⟨1, 1⟩ : GaussianInt) ^ n =
          (2 : GaussianInt) ^ k * ⟨1, 1⟩ := by
        rw [show n = 2 * k + 1 by omega, pow_succ, ← mul_assoc,
          neg_i_pow_mul_one_add_i_pow_two_mul]
      have h1 : (-⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩ = ⟨1, -1⟩ := by decide
      have h2 : (⟨0, 1⟩ : GaussianInt) * ⟨1, 1⟩ = -⟨1, -1⟩ := by decide
      rw [ite_eq_right hpar, ite_eq_right hpar, oddTopTerm_def]
      split_ifs
      · exact hpow
      · rw [neg_mul, hpow]; ring
      · rw [mul_assoc, hpow, ← mul_assoc, mul_comm (-⟨0, 1⟩ : GaussianInt) ((2 : GaussianInt) ^ k),
          mul_assoc, h1]
      · rw [mul_assoc, hpow, ← mul_assoc, mul_comm (⟨0, 1⟩ : GaussianInt) ((2 : GaussianInt) ^ k),
          mul_assoc, h2]; ring

private lemma expansion_step_descent_zero {z : GaussianInt} (hz : z ≠ 0) (hphi : binaryPhi z = 0) :
    z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ 0 = 0 := by
  have hmin : minimalEuclideanFunction GaussianInt z = 2 * 0 :=
    (binaryPhi_eq_minimalEuclideanFunction z hz).symm.trans hphi
  obtain ⟨v, _, hsum, htop⟩ := even_expansion hz hmin
  have hz_eq : z = evenTopTerm 0 z := by simpa [← htop] using hsum
  have hmul := expansionTopDigit_mul_pow_eq z
  rw [ite_eq_right hz, hphi, ite_eq_left (by decide)] at hmul
  rw [hmul, ← hz_eq, sub_self]

private lemma expansion_step_descent_succ {z : GaussianInt} (hz : z ≠ 0) {m : ℕ}
    (hphi : binaryPhi z = m + 1) :
    z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1) ∈ baseOnePlusISet m ∧
      binaryPhi (z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1)) ≤ m := by
  have hmin : minimalEuclideanFunction GaussianInt z = m + 1 :=
    (binaryPhi_eq_minimalEuclideanFunction z hz).symm.trans hphi
  have hmem : z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1) ∈
      baseOnePlusISet m := by
    have h := expansionTopDigit_mul_pow_eq z
    rw [ite_eq_right hz, hphi] at h
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [ite_eq_right (by omega : ¬ ((2 * k + 1) % 2 = 0))] at h
      rw [show expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1) = oddTopTerm k z by
        simpa [show (2 * k + 1) / 2 = k by omega] using h]
      exact sub_top_mem_baseOnePlusISet rfl (odd_expansion hz hmin)
    · rw [ite_eq_left (by omega : (2 * k + 1 + 1) % 2 = 0)] at h
      rw [show expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (2 * k + 1 + 1) =
        evenTopTerm (k + 1) z by simpa [show (2 * k + 1 + 1) / 2 = k + 1 by omega] using h]
      exact sub_top_mem_baseOnePlusISet (by omega)
        (even_expansion hz (by convert hmin using 2))
  exact ⟨hmem, by simpa [binaryPhi_eq_minimalEuclideanFunction_all, lenstra_le_iff] using hmem⟩

/-- Section 4 descent property: for $z \ne 0$, subtracting `expansionTopDigit z * (1 + i)^n`
yields $0$ when $n = \phi_{\mathbb{Z}[i]}(z) = 0$, and lands in $B_m$ with strictly smaller
`binaryPhi` when $n = m + 1$. -/
theorem expansion_step_descent {z : GaussianInt} (hz : z ≠ 0) :
    (binaryPhi z = 0 → z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ 0 = 0) ∧
      (∀ m : ℕ, binaryPhi z = m + 1 →
        z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1) ∈ baseOnePlusISet m ∧
          binaryPhi (z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1)) ≤ m) :=
  ⟨fun h0 ↦ expansion_step_descent_zero hz h0, fun _ hm ↦ expansion_step_descent_succ hz hm⟩

/-! ### Recursive minimal $(1+i)$-ary expansion algorithm -/

/-- Computes a minimal-length $(1 + i)$-ary digit vector `[u_0, u_1, ..., u_n]` with digits in
`{0, ± 1, ± i}` representing $z \in \mathbb{Z}[i]$ (`[0]` for $z = 0$). -/
def minimalExpansionDigits (z : GaussianInt) : List GaussianInt :=
  if hz : z = 0 then [0]
  else if h0 : binaryPhi z = 0 then [expansionTopDigit z]
  else
    let m := binaryPhi z - 1
    let rem := z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1)
    let tail := minimalExpansionDigits rem
    (tail ++ List.replicate (m + 1 - tail.length) 0) ++ [expansionTopDigit z]
termination_by binaryPhi z
decreasing_by
  have hm : binaryPhi z = binaryPhi z - 1 + 1 := (Nat.succ_pred_eq_of_ne_zero h0).symm
  have hlt := (expansion_step_descent_succ hz hm).2
  omega

/-- Evaluates a $(1 + i)$-ary digit vector `[u_0, ..., u_{L-1}]` to
$\sum_{j=0}^{L-1} u_j (1 + i)^j \in \mathbb{Z}[i]$. -/
def evalBaseOnePlusI (ds : List GaussianInt) : GaussianInt :=
  ∑ j : Fin ds.length, ds[j] * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ)

private lemma minimalExpansionDigits_zero : minimalExpansionDigits 0 = [0] := by
  rw [minimalExpansionDigits.eq_def, dite_eq_left rfl]

private lemma minimalExpansionDigits_of_phi_zero {z : GaussianInt} (hz : z ≠ 0)
    (h0 : binaryPhi z = 0) : minimalExpansionDigits z = [expansionTopDigit z] := by
  rw [minimalExpansionDigits.eq_def, dite_eq_right hz, dite_eq_left h0]

private lemma minimalExpansionDigits_of_phi_succ {z : GaussianInt} (hz : z ≠ 0) {m : ℕ}
    (hm : binaryPhi z = m + 1) :
    minimalExpansionDigits z =
      let rem := z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1)
      let tail := minimalExpansionDigits rem
      (tail ++ List.replicate (m + 1 - tail.length) 0) ++ [expansionTopDigit z] := by
  have h0 : binaryPhi z ≠ 0 := by omega
  rw [minimalExpansionDigits.eq_def, dite_eq_right hz, dite_eq_right h0]
  simp only [hm, Nat.add_sub_cancel]

private lemma evalBaseOnePlusI_append (xs ys : List GaussianInt) :
    evalBaseOnePlusI (xs ++ ys) =
      evalBaseOnePlusI xs + (⟨1, 1⟩ : GaussianInt) ^ xs.length * evalBaseOnePlusI ys := by
  simp only [evalBaseOnePlusI]
  let e : Fin (xs.length + ys.length) ≃ Fin (xs ++ ys).length :=
    Fin.castOrderIso List.length_append.symm |>.toEquiv
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp [e, List.getElem_append_left]
  · simp [e, List.getElem_append_right, pow_add]; ring

private lemma minimalExpansionDigits_spec (n : ℕ) (z : GaussianInt) (hn : binaryPhi z = n) :
    (minimalExpansionDigits z).length = n + 1 ∧
      (∀ d ∈ minimalExpansionDigits z, d ∈ baseDigits) ∧
      evalBaseOnePlusI (minimalExpansionDigits z) = z := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    rcases n with _ | m
    · by_cases hz : z = 0
      · subst hz; rw [minimalExpansionDigits_zero]
        refine ⟨rfl, fun d hd ↦ by simp at hd; simp [hd], by simp [evalBaseOnePlusI]⟩
      · rw [minimalExpansionDigits_of_phi_zero hz hn]
        refine ⟨rfl, fun d hd ↦ ?_, ?_⟩
        · simp only [List.mem_singleton] at hd; exact hd ▸ expansionTopDigit_mem_baseDigits z
        · have hsub := expansion_step_descent_zero hz hn
          rw [pow_zero, mul_one, sub_eq_zero] at hsub
          simpa [evalBaseOnePlusI] using hsub.symm
    · have hz : z ≠ 0 := by rintro rfl; simp at hn
      have hdesc := (expansion_step_descent_succ hz hn).2
      obtain ⟨ih_len, ih_mem, ih_eval⟩ := ih _ (Nat.lt_succ_of_le hdesc) _ rfl
      rw [minimalExpansionDigits_of_phi_succ hz hn]
      dsimp only
      set tail := minimalExpansionDigits
        (z - expansionTopDigit z * (⟨1, 1⟩ : GaussianInt) ^ (m + 1))
      have htail_le : tail.length ≤ m + 1 := by omega
      refine ⟨by simp; omega, fun d hd ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
        rcases hd with (hd_tail | ⟨_, rfl⟩) | rfl
        · exact ih_mem d hd_tail
        · simp
        · exact expansionTopDigit_mem_baseDigits z
      · have hrep0 : evalBaseOnePlusI (List.replicate (m + 1 - tail.length) 0) = 0 := by
          simp [evalBaseOnePlusI]
        have hsing : evalBaseOnePlusI [expansionTopDigit z] = expansionTopDigit z := by
          simp [evalBaseOnePlusI]
        rw [evalBaseOnePlusI_append, evalBaseOnePlusI_append, hrep0, mul_zero, add_zero, hsing,
          ih_eval]
        simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel' htail_le]
        ring

/-- The length of `minimalExpansionDigits z` equals $\phi_{\mathbb{Z}[i]}(z) + 1$. -/
theorem minimalExpansionDigits_length (z : GaussianInt) :
    (minimalExpansionDigits z).length = minimalEuclideanFunction GaussianInt z + 1 := by
  rw [(minimalExpansionDigits_spec (binaryPhi z) z rfl).1,
    binaryPhi_eq_minimalEuclideanFunction_all z]

/-- Every digit in `minimalExpansionDigits z` belongs to `baseDigits = {0, ± 1, ± i}`. -/
theorem minimalExpansionDigits_mem_baseDigits (z : GaussianInt) :
    ∀ d ∈ minimalExpansionDigits z, d ∈ baseDigits :=
  (minimalExpansionDigits_spec (binaryPhi z) z rfl).2.1

/-- Evaluating `minimalExpansionDigits z` in base $1 + i$ recovers $z$. -/
theorem minimalExpansionDigits_eval (z : GaussianInt) :
    evalBaseOnePlusI (minimalExpansionDigits z) = z :=
  (minimalExpansionDigits_spec (binaryPhi z) z rfl).2.2

/-- For every nonzero $z \in \mathbb{Z}[i]$, the leading digit of `minimalExpansionDigits z` is
nonzero. -/
theorem minimalExpansionDigits_getLast_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    (minimalExpansionDigits z).getLast
      (by intro h; have := minimalExpansionDigits_length z; simp [h] at this) ≠ 0 := by
  rcases hphi : binaryPhi z with _ | m
  · simp [minimalExpansionDigits_of_phi_zero hz hphi, expansionTopDigit_ne_zero hz]
  · simp only [minimalExpansionDigits_of_phi_succ hz hphi, List.getLast_append_singleton]
    exact expansionTopDigit_ne_zero hz

/-- **Length Minimality**: every nonempty $(1 + i)$-ary expansion of $z \in \mathbb{Z}[i]$ with
digits in `{0, ± 1, ± i}` has length at least $\phi_{\mathbb{Z}[i]}(z) + 1$. -/
theorem minimal_expansion_length_minimal (z : GaussianInt) {L : ℕ} (hL : 1 ≤ L)
    (v : Fin L → GaussianInt) (hv : ∀ j, v j ∈ baseDigits)
    (hsum : z = ∑ j : Fin L, v j * (⟨1, 1⟩ : GaussianInt) ^ (j : ℕ)) :
    minimalEuclideanFunction GaussianInt z + 1 ≤ L := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hz_mem : z ∈ baseOnePlusISet n := (mem_baseOnePlusISet_def n z).mpr ⟨v, hv, hsum⟩
  have hle : minimalEuclideanFunction GaussianInt z ≤ n := (lenstra_le_iff z n).mpr hz_mem
  omega

/-- **Naive 4-Unit Descent**: for every nonzero $z \in \mathbb{Z}[i]$ with
$n = \phi_{\mathbb{Z}[i]}(z)$, some unit digit $w \in \{\pm 1, \pm i\}$ yields $z - w = 0$ (when
$n = 0$) or $\phi_{\mathbb{Z}[i]}(z - w (1 + i)^n) < n$ (when $n \ge 1$). -/
theorem naive_expansion_descent {z : GaussianInt} (hz : z ≠ 0) :
    (minimalEuclideanFunction GaussianInt z = 0 ∧
      ∃ w ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt), z - w = 0) ∨
    (1 ≤ minimalEuclideanFunction GaussianInt z ∧
      ∃ w ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt),
        minimalEuclideanFunction GaussianInt
          (z - w * (⟨1, 1⟩ : GaussianInt) ^ (minimalEuclideanFunction GaussianInt z)) <
          minimalEuclideanFunction GaussianInt z) := by
  set w := expansionTopDigit z
  have hw_mem : w ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt) := by
    have hbd := expansionTopDigit_mem_baseDigits z
    rw [mem_baseDigits_iff, isUnit_iff_eq] at hbd
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      hbd.resolve_left (expansionTopDigit_ne_zero hz)
  have hphi_eq : binaryPhi z = minimalEuclideanFunction GaussianInt z :=
    binaryPhi_eq_minimalEuclideanFunction z hz
  rcases hphi : binaryPhi z with _ | m
  · exact Or.inl ⟨hphi_eq.symm.trans hphi, w, hw_mem,
      by simpa [w] using expansion_step_descent_zero hz hphi⟩
  · have hmin : minimalEuclideanFunction GaussianInt z = m + 1 := hphi_eq.symm.trans hphi
    refine Or.inr ⟨by omega, w, hw_mem, ?_⟩
    rw [hmin, ← binaryPhi_eq_minimalEuclideanFunction_all]
    exact Nat.lt_succ_of_le (expansion_step_descent_succ hz hphi).2

/-! ### Explicit digit-vector verification of $90 + 44i$ -/

private lemma minimalExpansionDigits_step {z rem : GaussianInt} {m : ℕ} {d : GaussianInt}
    (hmin : minimalEuclideanFunction GaussianInt z = m + 1) (hz : z ≠ 0 := by decide)
    (hd : (let k := m + 1; let u : GaussianInt := (⟨0, -1⟩ : GaussianInt) ^ (k / 2);
      if k % 2 = 0 then
        if |z.im| ≤ z.re then u else if |z.im| ≤ -z.re then -u
        else if |z.re| ≤ -z.im then -⟨0, 1⟩ * u else ⟨0, 1⟩ * u
      else
        if 0 ≤ z.re ∧ 0 ≤ z.im then u else if z.re ≤ 0 ∧ z.im ≤ 0 then -u
        else if 0 ≤ z.re ∧ z.im ≤ 0 then -⟨0, 1⟩ * u else ⟨0, 1⟩ * u) = d := by decide)
    (hrem : z - d * (⟨1, 1⟩ : GaussianInt) ^ (m + 1) = rem := by decide) :
    minimalExpansionDigits z = ((minimalExpansionDigits rem) ++
      List.replicate (m + 1 - (minimalExpansionDigits rem).length) 0) ++ [d] := by
  have hm : binaryPhi z = m + 1 := (binaryPhi_eq_minimalEuclideanFunction z hz).trans hmin
  have htop : expansionTopDigit z = d := by
    rw [expansionTopDigit, ite_eq_right hz]; dsimp only; rw [hm]; exact hd
  rw [minimalExpansionDigits_of_phi_succ hz hm]; dsimp only; rw [htop, hrem]

/-- Explicit verification of the repaired 12-digit minimal $(1+i)$-ary expansion vector of
$90 + 44i$ with $u_5 = -1$ (`[0, 0, -i, 0, -1, -1, i, 1, 1, 1, 0, -i]`). -/
theorem minimalExpansionDigits_90_add_44i :
    minimalExpansionDigits ⟨90, 44⟩ =
      [0, 0, ⟨0, -1⟩, 0, -1, -1, ⟨0, 1⟩, 1, 1, 1, 0, ⟨0, -1⟩] := by
  rw [minimalExpansionDigits_step (rem := ⟨58, 12⟩) (d := ⟨0, -1⟩)
      minimalEuclideanFunction_90_add_44i,
    minimalExpansionDigits_step (rem := ⟨42, -4⟩) (d := 1) minimalEuclideanFunction_58_add_12i,
    minimalExpansionDigits_step (rem := ⟨26, -4⟩) (d := 1) minimalEuclideanFunction_42_sub_4i,
    minimalExpansionDigits_step (rem := ⟨18, 4⟩) (d := 1) minimalEuclideanFunction_26_sub_4i,
    minimalExpansionDigits_step (rem := ⟨10, 4⟩) (d := ⟨0, 1⟩)
      minimalEuclideanFunction_18_add_4i,
    minimalExpansionDigits_step (rem := 6) (d := -1) minimalEuclideanFunction_10_add_4i,
    minimalExpansionDigits_step (rem := 2) (d := -1) minimalEuclideanFunction_six,
    minimalExpansionDigits_step (rem := 0) (d := ⟨0, -1⟩) minimalEuclideanFunction_two,
    minimalExpansionDigits_zero]; decide

/-! ### Four-line reflection symmetries and doily displayed-equation counterexample -/

private lemma neg_star_eq (z : GaussianInt) : -star z = ⟨-z.re, z.im⟩ := by ext <;> simp
private lemma star_eq_reflect_im (z : GaussianInt) : star z = ⟨z.re, -z.im⟩ := by ext <;> simp
private lemma i_mul_star_eq (z : GaussianInt) : (⟨0, 1⟩ : GaussianInt) * star z = ⟨z.im, z.re⟩ := by
  ext <;> simp
private lemma neg_i_mul_star_eq (z : GaussianInt) :
    (⟨0, -1⟩ : GaussianInt) * star z = ⟨-z.im, -z.re⟩ := by ext <;> simp

/-- Reflection symmetry of $S_n$ across $\mathrm{Re}(z) = 0$. -/
theorem snowflakeSet_reflect_re (n : ℕ) (z : GaussianInt) :
    (⟨-z.re, z.im⟩ : GaussianInt) ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  rw [← neg_star_eq, neg_mem_snowflakeSet_iff, star_mem_snowflakeSet_iff]

/-- Reflection symmetry of $S_n$ across $\mathrm{Im}(z) = 0$. -/
theorem snowflakeSet_reflect_im (n : ℕ) (z : GaussianInt) :
    (⟨z.re, -z.im⟩ : GaussianInt) ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  rw [← star_eq_reflect_im, star_mem_snowflakeSet_iff]

/-- Reflection symmetry of $S_n$ across $\mathrm{Re}(z) = \mathrm{Im}(z)$. -/
theorem snowflakeSet_reflect_diag (n : ℕ) (z : GaussianInt) :
    (⟨z.im, z.re⟩ : GaussianInt) ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  simp [← i_mul_star_eq, unit_mul_mem_snowflakeSet_iff, isUnit_iff_eq]

/-- Reflection symmetry of $S_n$ across $\mathrm{Re}(z) = -\mathrm{Im}(z)$. -/
theorem snowflakeSet_reflect_antiDiag (n : ℕ) (z : GaussianInt) :
    (⟨-z.im, -z.re⟩ : GaussianInt) ∈ snowflakeSet n ↔ z ∈ snowflakeSet n := by
  simp [← neg_i_mul_star_eq, unit_mul_mem_snowflakeSet_iff, isUnit_iff_eq]

/-- Reflection symmetry of $B_n$ across $\mathrm{Re}(z) = 0$. -/
theorem baseOnePlusISet_reflect_re (n : ℕ) (z : GaussianInt) :
    (⟨-z.re, z.im⟩ : GaussianInt) ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  rw [← neg_star_eq, neg_mem_baseOnePlusISet_iff, star_mem_baseOnePlusISet_iff]

/-- Reflection symmetry of $B_n$ across $\mathrm{Im}(z) = 0$. -/
theorem baseOnePlusISet_reflect_im (n : ℕ) (z : GaussianInt) :
    (⟨z.re, -z.im⟩ : GaussianInt) ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  rw [← star_eq_reflect_im, star_mem_baseOnePlusISet_iff]

/-- Reflection symmetry of $B_n$ across $\mathrm{Re}(z) = \mathrm{Im}(z)$. -/
theorem baseOnePlusISet_reflect_diag (n : ℕ) (z : GaussianInt) :
    (⟨z.im, z.re⟩ : GaussianInt) ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  simp [← i_mul_star_eq, unit_mul_mem_baseOnePlusISet_iff, isUnit_iff_eq]

/-- Reflection symmetry of $B_n$ across $\mathrm{Re}(z) = -\mathrm{Im}(z)$. -/
theorem baseOnePlusISet_reflect_antiDiag (n : ℕ) (z : GaussianInt) :
    (⟨-z.im, -z.re⟩ : GaussianInt) ∈ baseOnePlusISet n ↔ z ∈ baseOnePlusISet n := by
  simp [← neg_i_mul_star_eq, unit_mul_mem_baseOnePlusISet_iff, isUnit_iff_eq]

/-- Reflection symmetry of $D_n$ across $\mathrm{Re}(z) = 0$. -/
theorem doilySet_reflect_re (n : ℕ) (z : GaussianInt) :
    (⟨-z.re, z.im⟩ : GaussianInt) ∈ doilySet n ↔ z ∈ doilySet n := by
  rw [← neg_star_eq, neg_mem_doilySet_iff, star_mem_doilySet_iff]

/-- Reflection symmetry of $D_n$ across $\mathrm{Im}(z) = 0$. -/
theorem doilySet_reflect_im (n : ℕ) (z : GaussianInt) :
    (⟨z.re, -z.im⟩ : GaussianInt) ∈ doilySet n ↔ z ∈ doilySet n := by
  rw [← star_eq_reflect_im, star_mem_doilySet_iff]

/-- Reflection symmetry of $D_n$ across $\mathrm{Re}(z) = \mathrm{Im}(z)$. -/
theorem doilySet_reflect_diag (n : ℕ) (z : GaussianInt) :
    (⟨z.im, z.re⟩ : GaussianInt) ∈ doilySet n ↔ z ∈ doilySet n := by
  simp [← i_mul_star_eq, unit_mul_mem_doilySet_iff, isUnit_iff_eq]

/-- Reflection symmetry of $D_n$ across $\mathrm{Re}(z) = -\mathrm{Im}(z)$. -/
theorem doilySet_reflect_antiDiag (n : ℕ) (z : GaussianInt) :
    (⟨-z.im, -z.re⟩ : GaussianInt) ∈ doilySet n ↔ z ∈ doilySet n := by
  simp [← neg_i_mul_star_eq, unit_mul_mem_doilySet_iff, isUnit_iff_eq]

/-- Counterexample inequality for the displayed equation of `Theorem \ref{doily_mainresult}`
(`main.tex` line 933): $B_n \ne \bigcup_{j=0}^n (1 + i)^j D_{n - j}$ for every $n \in \mathbb{N}$
because $0 \in B_n$ while $0$ lies outside every doily stratum. -/
theorem erratum_doily_mainresult_ne (n : ℕ) :
    baseOnePlusISet n ≠
      ⋃ j ∈ Finset.range (n + 1),
        (fun d : GaussianInt ↦ (⟨1, 1⟩ : GaussianInt) ^ j * d) '' doilySet (n - j) := by
  intro h
  obtain ⟨h0_mem, h0_nmem⟩ := erratum_doily_mainresult_counterexample n
  exact h0_nmem (h ▸ h0_mem)

end Papers.arxiv_2110_13112
