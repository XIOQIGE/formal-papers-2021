module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.CubeDefs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Iterated Cube Blow-Ups and Dense Container Lemma

This module formalizes the iterated cube blow-up construction $A_r$, the blow-up density
proposition, and the dense container lemma in Section 3.2 of Rödl and Sales, *A blurred view of
Van der Waerden type theorems* (`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».blowupCubeSet`, `Papers.«arxiv-2102.04651».blowupCubeSet_def`,
  `Papers.«arxiv-2102.04651».mem_blowupCubeSet`, `Papers.«arxiv-2102.04651».blowupCubeSet_zero`,
  `Papers.«arxiv-2102.04651».blowupCubeSet_succ`,
  `Papers.«arxiv-2102.04651».blowupCubeSet_subset_boxFinset_shift`,
  `Papers.«arxiv-2102.04651».card_blowupCubeSet`: the $r$-iterated blow-up of
  $\{0, \dots, k - 1\}^m$ at integer base $t$ and its cardinality $k^{rm}$ when $k \le t$.
* `Papers.«arxiv-2102.04651».not_card_blowupCubeSet_eq_erratum`: counterexample to
  $|A_r| = k^{rm}$ when $t < k$.
* `Papers.«arxiv-2102.04651».hasApproxCube_of_density_blowupCubeSet`,
  `Papers.«arxiv-2102.04651».not_propSimpleUpper_unguarded_erratum`: density-to-cube theorem on
  iterated blow-up sets under $0 < \varepsilon \le \sqrt{m}$ and counterexample when
  $\varepsilon > \sqrt{m}$.
* `Papers.«arxiv-2102.04651».exists_dense_approxCube_container`,
  `Papers.«arxiv-2102.04651».not_upperSzemeredi_alpha_near_one_erratum`,
  `Papers.«arxiv-2102.04651».not_upperSzemeredi_large_eps_erratum`: container lemma inside
  $[N_0]^m$ under $0 < \alpha \le 1/2$ and $0 < \varepsilon \le 1$, together with counterexamples
  for $\alpha$ near $1$ (with $0 < \varepsilon < 1/125$) and for large $\varepsilon$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 3.2
(`\label{pf:szemeredi}`):
* Lines 792–799 (iterated cube blow-up $A_r$): `Papers.«arxiv-2102.04651».blowupCubeSet`,
  `Papers.«arxiv-2102.04651».card_blowupCubeSet`,
  `Papers.«arxiv-2102.04651».not_card_blowupCubeSet_eq_erratum`.
* `\label{prop:simpleupper}`: `Papers.«arxiv-2102.04651».hasApproxCube_of_density_blowupCubeSet`,
  `Papers.«arxiv-2102.04651».not_propSimpleUpper_unguarded_erratum`.
* `\label{lem:upperszemeredi}`: `Papers.«arxiv-2102.04651».exists_dense_approxCube_container`,
  `Papers.«arxiv-2102.04651».not_upperSzemeredi_alpha_near_one_erratum`,
  `Papers.«arxiv-2102.04651».not_upperSzemeredi_large_eps_erratum`.

## Formalization notes

Statement discrepancies in Section 3.2 of `FuzzyAP_k.tex` (`arXiv:2102.04651v2`) formalized with
concrete counterexamples and repaired hypotheses:
1. Lines 792–799 write $t = k\sqrt{m}/\varepsilon$ for the integer blow-up base instead of
   $\lceil k\sqrt{m}/\varepsilon\rceil$, and state $|A_r| = k^{rm}$ without requiring $t \ge k$
   (`Papers.«arxiv-2102.04651».not_card_blowupCubeSet_eq_erratum` at $t = 2, m = 1, k = 3,
   r = 2$).
2. `\label{prop:simpleupper}` omits $\varepsilon \le \sqrt{m}$ (needed for $t \ge k$ and the
   geometric-series diameter bound); witnessed at $m = 1, k = 3, r = 10, \varepsilon = 3,
   \alpha = 1/25$ (`Papers.«arxiv-2102.04651».not_propSimpleUpper_unguarded_erratum`) and proved
   for all $\alpha > 0$ under $0 < \varepsilon \le \sqrt{m}$.
3. `\label{lem:upperszemeredi}` omits upper bounds such as $\alpha \le 1/2$ and
   $\varepsilon \le 1$ (and writes $[N]^m$ for $[N_0]^m$ in the statement); witnessed under the
   section's standing assumption $0 < \varepsilon < 1/125$ at $\varepsilon = 1/200,
   \alpha = 99/100, m = 1, k = 3$
   (`Papers.«arxiv-2102.04651».not_upperSzemeredi_alpha_near_one_erratum`) and for large
   $\varepsilon$ at $\varepsilon = 10, \alpha = 1/2, m = 1, k = 3$
   (`Papers.«arxiv-2102.04651».not_upperSzemeredi_large_eps_erratum`).
-/

public section

namespace Papers.arxiv_2102_04651

section BlowupCubeSet

/-- The $r$-iterated blow-up `A_r` of the standard cube `{0, ..., k - 1}^m` at integer base `t`,
consisting of all points `∑ i < r, t^i * b_i` with `b_i ∈ {0, ..., k - 1}^m`. -/
def blowupCubeSet (t m k r : ℕ) : Finset (Fin m → ℕ) :=
  Finset.univ.image fun b : Fin r → Fin m → Fin k ↦ fun j ↦ ∑ i : Fin r, t ^ i.1 * (b i j).1

/-- Definitional equality for `blowupCubeSet`. -/
theorem blowupCubeSet_def (t m k r : ℕ) :
    blowupCubeSet t m k r =
      Finset.univ.image fun (b : Fin r → Fin m → Fin k) j ↦ ∑ i : Fin r, t ^ i.1 * (b i j).1 := by
  rfl

/-- Membership characterization for `blowupCubeSet`. -/
@[simp, grind =]
theorem mem_blowupCubeSet {t m k r : ℕ} {x : Fin m → ℕ} :
    x ∈ blowupCubeSet t m k r ↔
      ∃ b : Fin r → Fin m → Fin k, (fun j ↦ ∑ i : Fin r, t ^ i.1 * (b i j).1) = x := by
  simp only [blowupCubeSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Base case `r = 0` of `blowupCubeSet`: the singleton `{0}`. -/
@[simp]
theorem blowupCubeSet_zero (t m k : ℕ) :
    blowupCubeSet t m k 0 = {(fun _ : Fin m ↦ 0)} := by
  ext x
  simp only [mem_blowupCubeSet, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ by subst h; ext j; simp,
    fun h ↦ ⟨fun i ↦ Fin.elim0 i, by subst h; ext j; simp⟩⟩

/-- Recursive step of `blowupCubeSet`: `A_{r + 1}` is the union of translates of `A_r` by
`t ^ r * u` over `u ∈ {0, ..., k - 1}^m`. -/
theorem blowupCubeSet_succ (t m k r : ℕ) :
    blowupCubeSet t m k (r + 1) =
      (Finset.univ : Finset (Fin m → Fin k)).biUnion fun u ↦
        (blowupCubeSet t m k r).image fun y j ↦ y j + t ^ r * (u j).1 := by
  ext x
  simp only [mem_blowupCubeSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨fun ⟨b, h⟩ ↦ ⟨b (Fin.last r), _, ⟨fun i ↦ b i.castSucc, rfl⟩, by
      subst h; ext j; rw [Fin.sum_univ_castSucc]; rfl⟩,
    fun ⟨u, _, ⟨b', hb'⟩, hx⟩ ↦ ⟨Fin.lastCases u b', by
      subst hb'; subst hx; ext j; rw [Fin.sum_univ_castSucc]; simp⟩⟩

/-- `blowupCubeSet t m k r` is nonempty whenever `1 ≤ k`. -/
theorem blowupCubeSet_nonempty (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (blowupCubeSet t m k r).Nonempty :=
  ⟨_, mem_blowupCubeSet.mpr ⟨fun _ _ ↦ ⟨0, hk⟩, rfl⟩⟩

/-- Every coordinate of a point in `blowupCubeSet t m k r` is at most
`(k - 1) * ∑ i ∈ Finset.range r, t ^ i`. -/
theorem coord_le_of_mem_blowupCubeSet {t m k r : ℕ} {x : Fin m → ℕ}
    (hx : x ∈ blowupCubeSet t m k r) (j : Fin m) :
    x j ≤ (k - 1) * ∑ i ∈ Finset.range r, t ^ i := by
  obtain ⟨b, rfl⟩ := mem_blowupCubeSet.mp hx
  calc
    ∑ i : Fin r, t ^ i.1 * (b i j).1
      ≤ ∑ i : Fin r, t ^ i.1 * (k - 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (b i j).2)
    _ = (k - 1) * ∑ i ∈ Finset.range r, t ^ i := by
      rw [← Finset.sum_mul, mul_comm, Fin.sum_univ_eq_sum_range]

private lemma eq_of_add_mul_lt {M x y u v : ℕ} (hx : x < M) (hy : y < M)
    (heq : x + M * u = y + M * v) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : x + M * u < M * (u + 1) := by rw [mul_add, mul_one]; omega
    have h2 : M * (u + 1) ≤ M * v := Nat.mul_le_mul_left M hlt
    omega
  · have h1 : y + M * v < M * (v + 1) := by rw [mul_add, mul_one]; omega
    have h2 : M * (v + 1) ≤ M * u := Nat.mul_le_mul_left M hgt
    omega

private lemma sum_mul_pow_lt {r t : ℕ} {a : Fin r → ℕ} (ha : ∀ i : Fin r, a i < t) :
    ∑ i : Fin r, t ^ i.1 * a i < t ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlow := ih fun i ↦ ha i.castSucc
    have hlast : a (Fin.last r) ≤ t - 1 := Nat.le_pred_of_lt (ha (Fin.last r))
    have ht1 : 1 ≤ t := Nat.lt_of_le_of_lt (Nat.zero_le _) (ha (Fin.last r))
    calc
      (∑ i : Fin r, t ^ i.1 * a i.castSucc) + t ^ r * a (Fin.last r)
        < t ^ r + t ^ r * (t - 1) :=
          Nat.add_lt_add_of_lt_of_le hlow (Nat.mul_le_mul_left _ hlast)
      _ = t ^ r * (1 + (t - 1)) := by ring
      _ = t ^ r * t := by rw [Nat.add_sub_cancel' ht1]

private lemma eq_of_sum_mul_pow_eq {r t : ℕ} {a b : Fin r → ℕ}
    (ha : ∀ i : Fin r, a i < t) (hb : ∀ i : Fin r, b i < t)
    (heq : ∑ i : Fin r, t ^ i.1 * a i = ∑ i : Fin r, t ^ i.1 * b i) :
    a = b := by
  induction r with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hlast : a (Fin.last r) = b (Fin.last r) :=
      eq_of_add_mul_lt (sum_mul_pow_lt fun i ↦ ha i.castSucc)
        (sum_mul_pow_lt fun i ↦ hb i.castSucc) heq
    have hcast : (fun i : Fin r ↦ a i.castSucc) = (fun i : Fin r ↦ b i.castSucc) :=
      ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) (Nat.add_right_cancel (hlast ▸ heq))
    exact funext fun i ↦ Fin.lastCases hlast (fun j ↦ congrFun hcast j) i

/-- Every coordinate of a point in `blowupCubeSet t m k r` is strictly less than `t ^ r` whenever
`k ≤ t`. -/
theorem coord_lt_pow_of_mem_blowupCubeSet {t m k r : ℕ} (hkt : k ≤ t) {x : Fin m → ℕ}
    (hx : x ∈ blowupCubeSet t m k r) (j : Fin m) : x j < t ^ r := by
  obtain ⟨b, rfl⟩ := mem_blowupCubeSet.mp hx
  exact sum_mul_pow_lt fun i ↦ lt_of_lt_of_le (b i j).2 hkt

/-- Shifting `blowupCubeSet t m k r` by `+ 1` in every coordinate embeds it into the discrete box
`[N_r]^m` with `N_r = (k - 1) * ∑ i < r, t ^ i + 1`. -/
theorem blowupCubeSet_subset_boxFinset_shift (t m k r : ℕ) :
    (blowupCubeSet t m k r).image (fun y j ↦ y j + 1) ⊆
      boxFinset m ((k - 1) * ∑ i ∈ Finset.range r, t ^ i + 1) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact mem_boxFinset.mpr fun j ↦
    ⟨Nat.le_add_left 1 (y j), Nat.add_le_add_right (coord_le_of_mem_blowupCubeSet hy j) 1⟩

/-- Whenever `k ≤ t`, the $r$-iterated cube blow-up has exact cardinality `k ^ (r * m)`. -/
theorem card_blowupCubeSet {t m k : ℕ} (hkt : k ≤ t) (r : ℕ) :
    (blowupCubeSet t m k r).card = k ^ (r * m) := by
  have hf_inj : Function.Injective
      (fun (b : Fin r → Fin m → Fin k) j ↦ ∑ i : Fin r, t ^ i.1 * (b i j).1) := by
    intro b₁ b₂ heq
    ext i j
    exact congrFun (eq_of_sum_mul_pow_eq (fun i' ↦ lt_of_lt_of_le (b₁ i' j).2 hkt)
      (fun i' ↦ lt_of_lt_of_le (b₂ i' j).2 hkt) (congrFun heq j)) i
  rw [blowupCubeSet_def, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm]

private lemma blowupCubeSet_succ_disjoint {t m k : ℕ} (hkt : k ≤ t) (r : ℕ)
    {u₁ u₂ : Fin m → Fin k} (hu : u₁ ≠ u₂) :
    Disjoint ((blowupCubeSet t m k r).image fun y j ↦ y j + t ^ r * (u₁ j).1)
      ((blowupCubeSet t m k r).image fun y j ↦ y j + t ^ r * (u₂ j).1) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hz₂
  exact hu (funext fun j ↦ Fin.ext (eq_of_add_mul_lt (coord_lt_pow_of_mem_blowupCubeSet hkt hy₂ j)
    (coord_lt_pow_of_mem_blowupCubeSet hkt hy₁ j) (congrFun heq j)).symm)

/-- Statement discrepancy: without requiring `k ≤ t` (for instance at `t = 2, m = 1, k = 3,
r = 2`, corresponding to `⌈3 √1 / (3 / 2)⌉ = 2 < 3`), the blow-up set collapses to `{0, ..., 6}`
of cardinality `7 ≠ 9 = 3 ^ (2 * 1)`. -/
theorem not_card_blowupCubeSet_eq_erratum :
    (blowupCubeSet 2 1 3 2).card = 7 ∧ (blowupCubeSet 2 1 3 2).card ≠ 3 ^ (2 * 1) := by
  have heq : blowupCubeSet 2 1 3 2 = (Finset.range 7).image (fun n _ ↦ n) := by
    ext x
    simp only [mem_blowupCubeSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨(b 0 0).1 + 2 * (b 1 0).1, by have := (b 0 0).2; have := (b 1 0).2; omega, ?_⟩
      ext j; rw [Fin.eq_zero j, Fin.sum_univ_two]; simp [pow_zero, pow_one]
    · rintro ⟨n, hn, rfl⟩
      rcases eq_or_ne n 6 with rfl | hne6
      · exact ⟨fun _ _ ↦ ⟨2, by omega⟩, by ext j; rw [Fin.eq_zero j, Fin.sum_univ_two]; norm_num⟩
      · let b0 : Fin 3 := ⟨n % 2, by omega⟩
        let b1 : Fin 3 := ⟨n / 2, by omega⟩
        refine ⟨fun i _ ↦ if i = 0 then b0 else b1, ?_⟩
        ext j; rw [Fin.eq_zero j, Fin.sum_univ_two]
        have h0 : (if (0 : Fin 2) = 0 then b0 else b1).1 = n % 2 := rfl
        have h1 : (if (1 : Fin 2) = 0 then b0 else b1).1 = n / 2 := rfl
        dsimp only; rw [h0, h1]
        simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
        omega
  have hinj : Function.Injective (fun n : ℕ ↦ fun _ : Fin 1 ↦ n) := fun a b h ↦ congrFun h 0
  have hcard : (blowupCubeSet 2 1 3 2).card = 7 := by
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]
  exact ⟨hcard, by rw [hcard]; omega⟩

end BlowupCubeSet

section SimpleUpper

private lemma erratum2_card_le : (blowupCubeSet 1 1 3 10).card ≤ 21 := by
  have hsub : blowupCubeSet 1 1 3 10 ⊆ (Finset.range 21).image (fun n _ ↦ n) := by
    intro x hx
    have hle := coord_le_of_mem_blowupCubeSet hx 0
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    exact Finset.mem_image.mpr ⟨x 0, Finset.mem_range.mpr (by omega),
      funext fun j ↦ by rw [Fin.eq_zero j]⟩
  have hinj : Function.Injective (fun n : ℕ ↦ fun _ : Fin 1 ↦ n) := fun a b h ↦ congrFun h 0
  calc
    (blowupCubeSet 1 1 3 10).card
      ≤ ((Finset.range 21).image (fun n _ ↦ n)).card := Finset.card_le_card hsub
    _ = 21 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Statement discrepancy: omitting `ε ≤ √m` falsifies the density-to-cube implication on
`blowupCubeSet`. At `m = 1, k = 3, r = 10, ε = 3, α = 1 / 25`, one has `t = ⌈3 √1 / 3⌉ = 1`,
`((3 ^ 1 - 1) / 3 ^ 1) ^ 10 < 1 / 25`, and `X = {0}` satisfies `|X| ≥ (1 / 25) |A_10|` yet
contains no `C_3(1, 3)`. -/
theorem not_propSimpleUpper_unguarded_erratum :
    Nat.ceil ((3 : ℝ) * Real.sqrt 1 / 3) = 1 ∧
      (0 : ℝ) < 1 / 25 ∧ (1 / 25 : ℝ) < 1 ∧
      (((3 : ℝ) ^ 1 - 1) / (3 : ℝ) ^ 1) ^ 10 < (1 / 25 : ℝ) ∧
      ({fun _ : Fin 1 ↦ 0} : Finset (Fin 1 → ℕ)) ⊆ blowupCubeSet 1 1 3 10 ∧
      (1 / 25 : ℝ) * ((blowupCubeSet 1 1 3 10).card : ℝ) ≤
        (({fun _ : Fin 1 ↦ 0} : Finset (Fin 1 → ℕ)).card : ℝ) ∧
      ¬ HasApproxCube 3 1 3 ({fun _ : Fin 1 ↦ 0} : Finset (Fin 1 → ℕ)) := by
  refine ⟨by rw [Real.sqrt_one, mul_one, div_self (by norm_num), Nat.ceil_one],
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx, mem_blowupCubeSet]
    exact ⟨fun _ _ ↦ ⟨0, by omega⟩, by ext j; simp⟩
  · have hcard_real : ((blowupCubeSet 1 1 3 10).card : ℝ) ≤ 21 := by
      exact_mod_cast erratum2_card_le
    rw [Finset.card_singleton]; linarith
  · rw [hasApproxCube_iff]
    rintro ⟨C, hCX, hC⟩
    have hle := Finset.card_le_card hCX
    rw [hC.card_eq, Finset.card_singleton] at hle
    omega

private lemma le_ceil_of_le_sqrt {m k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hεm : ε ≤ Real.sqrt m) :
    k ≤ Nat.ceil ((k : ℝ) * Real.sqrt m / ε) := by
  have hk_le : (k : ℝ) ≤ (k : ℝ) * Real.sqrt m / ε := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (Real.sqrt m / ε) :=
          mul_le_mul_of_nonneg_left ((one_le_div hε0).mpr hεm) (Nat.cast_nonneg k)
      _ = (k : ℝ) * Real.sqrt m / ε := (mul_div_assoc _ _ _).symm
  exact Nat.cast_le.mp (le_trans hk_le (Nat.le_ceil _))

private lemma norm_natVecToEuclidean_lt_of_mem_blowupCubeSet {m k r₁ : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε ≤ Real.sqrt m) {y : Fin m → ℕ}
    (hy : y ∈ blowupCubeSet (Nat.ceil ((k : ℝ) * Real.sqrt m / ε)) m k r₁) :
    ‖natVecToEuclidean y‖ < ε * (Nat.ceil ((k : ℝ) * Real.sqrt m / ε) : ℝ) ^ r₁ := by
  set t : ℕ := Nat.ceil ((k : ℝ) * Real.sqrt m / ε)
  have hy_le : ∀ j : Fin m, (y j : ℝ) ≤ ((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i := by
    intro j
    have hreal : ((y j : ℕ) : ℝ) ≤ (((k - 1) * ∑ i ∈ Finset.range r₁, t ^ i : ℕ) : ℝ) := by
      exact_mod_cast coord_le_of_mem_blowupCubeSet hy j
    push_cast [Nat.cast_sub hk] at hreal
    exact hreal
  have hsq :
      ‖natVecToEuclidean y‖ ^ 2 ≤
        (Real.sqrt m * (((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le :
        ∑ j : Fin m, ‖natVecToEuclidean y j‖ ^ 2 ≤
          ∑ _j : Fin m, (((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [natVecToEuclidean_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (by linarith [hy_le j, (Nat.cast_nonneg (y j) : (0 : ℝ) ≤ (y j : ℝ))])
        (hy_le j)
    refine le_trans hsum_le ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow (Real.sqrt m), Real.sq_sqrt (Nat.cast_nonneg m)]
  have hcoeff : ((k : ℝ) - 1) * Real.sqrt m ≤ ε * ((t : ℝ) - 1) := by
    have := (div_le_iff₀ hε0).mp (Nat.le_ceil ((k : ℝ) * Real.sqrt m / ε))
    linarith
  have hgeom : ((t : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i = (t : ℝ) ^ r₁ - 1 := by
    rw [mul_comm]; exact geom_sum_mul (t : ℝ) r₁
  have hlt_bound :
      Real.sqrt m * (((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i) < ε * (t : ℝ) ^ r₁ := by
    calc
      Real.sqrt m * (((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i)
        = (((k : ℝ) - 1) * Real.sqrt m) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i := by ring
      _ ≤ (ε * ((t : ℝ) - 1)) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ε * ((t : ℝ) ^ r₁ - 1) := by rw [mul_assoc, hgeom]
      _ < ε * (t : ℝ) ^ r₁ := mul_lt_mul_of_pos_left (by linarith) hε0
  have hk1_real : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hB_nn : 0 ≤ Real.sqrt m * (((k : ℝ) - 1) * ∑ i ∈ Finset.range r₁, (t : ℝ) ^ i) :=
    mul_nonneg (Real.sqrt_nonneg m) (mul_nonneg hk1_real (by positivity))
  have hsq_lt : ‖natVecToEuclidean y‖ ^ 2 < (ε * (t : ℝ) ^ r₁) ^ 2 :=
    lt_of_le_of_lt hsq (pow_lt_pow_left₀ hlt_bound hB_nn (by norm_num))
  by_contra hge
  push Not at hge
  linarith [pow_le_pow_left₀ (by positivity) hge 2]

private lemma exists_fiber_card_le_of_not_all {m k t r₁ : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hkt : k ≤ t) {X : Finset (Fin m → ℕ)} (hXA : X ⊆ blowupCubeSet t m k (r₁ + 1))
    (u₀ : Fin m → Fin k)
    (hu₀ : X ∩ ((blowupCubeSet t m k r₁).image fun y j ↦ y j + t ^ r₁ * (u₀ j).1) = ∅) :
    ∃ u₁ : Fin m → Fin k,
      X.card ≤
        (k ^ m - 1) *
          (X ∩ ((blowupCubeSet t m k r₁).image fun y j ↦ y j + t ^ r₁ * (u₁ j).1)).card := by
  let fiber : (Fin m → Fin k) → Finset (Fin m → ℕ) := fun u ↦
    (blowupCubeSet t m k r₁).image fun y j ↦ y j + t ^ r₁ * (u j).1
  have hX_eq : X = (Finset.univ.erase u₀).biUnion (fun u ↦ X ∩ fiber u) := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz_b := hXA hz
      rw [blowupCubeSet_succ, Finset.mem_biUnion] at hz_b
      obtain ⟨u, _, hzu⟩ := hz_b
      have hne : u ≠ u₀ := fun h ↦
        Finset.notMem_empty z (hu₀ ▸ Finset.mem_inter.mpr ⟨hz, h ▸ hzu⟩)
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩,
        Finset.mem_inter.mpr ⟨hz, hzu⟩⟩
    · obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_inter.mp hzu).1
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ.erase u₀) (fun u ↦ X ∩ fiber u) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_of_subset_right Finset.inter_subset_right
      (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (blowupCubeSet_succ_disjoint hkt r₁ hne))
  have hcard_sum : X.card = ∑ u ∈ Finset.univ.erase u₀, (X ∩ fiber u).card := by
    conv_lhs => rw [hX_eq]
    exact Finset.card_biUnion hdisj
  have h_erase_card : (Finset.univ.erase u₀).card = k ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hK2 : 2 ≤ k ^ m := le_trans hk (Nat.le_self_pow (by omega) k)
  have h_erase_ne : (Finset.univ.erase u₀).Nonempty := by
    rw [← Finset.card_pos, h_erase_card]; omega
  by_contra hlt_all
  push Not at hlt_all
  have hlt_sum :
      ∑ u ∈ Finset.univ.erase u₀, (k ^ m - 1) * (X ∩ fiber u).card <
        ∑ _u ∈ Finset.univ.erase u₀, X.card :=
    Finset.sum_lt_sum_of_nonempty h_erase_ne fun u _ ↦ hlt_all u
  rw [← Finset.mul_sum, ← hcard_sum, Finset.sum_const, h_erase_card, smul_eq_mul] at hlt_sum
  exact lt_irrefl _ hlt_sum

private lemma hasApproxCube_of_density_blowupCubeSet_aux {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεm : ε ≤ Real.sqrt m) :
    ∀ r' : ℕ, ∀ {α : ℝ}, 0 < α →
      (((k : ℝ) ^ m - 1) / (k : ℝ) ^ m) ^ (r' + 1) < α →
      ∀ X : Finset (Fin m → ℕ),
        X ⊆ blowupCubeSet (Nat.ceil ((k : ℝ) * Real.sqrt m / ε)) m k (r' + 1) →
        α * ((blowupCubeSet (Nat.ceil ((k : ℝ) * Real.sqrt m / ε)) m k (r' + 1)).card : ℝ) ≤
          (X.card : ℝ) →
        HasApproxCube ε m k X := by
  classical
  set t : ℕ := Nat.ceil ((k : ℝ) * Real.sqrt m / ε)
  have hkt : k ≤ t := le_ceil_of_le_sqrt hε0 hεm
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 2 ≤ t := le_trans hk hkt
    exact_mod_cast (by omega : 0 < t)
  have hK2 : 2 ≤ k ^ m := le_trans hk (Nat.le_self_pow (by omega) k)
  have hKm1_pos : (0 : ℝ) < (k : ℝ) ^ m - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) ^ m := by exact_mod_cast hK2
    linarith
  have hK_pos : (0 : ℝ) < (k : ℝ) ^ m := by positivity
  intro r'
  induction r' with
  | zero =>
    intro α _ hpow X hXA hcard
    have hcard_full : (blowupCubeSet t m k 1).card = k ^ m := by
      rw [card_blowupCubeSet hkt 1, one_mul]
    have hlt_real : (k : ℝ) ^ m - 1 < (X.card : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hpow hK_pos
      rw [pow_one, div_mul_cancel₀ _ hK_pos.ne'] at h1
      rw [hcard_full, Nat.cast_pow] at hcard
      exact lt_of_lt_of_le h1 hcard
    have hlt_nat : k ^ m - 1 < X.card := by
      rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_sub (by omega)] at hlt_real
      exact Nat.cast_lt.mp hlt_real
    rw [Finset.eq_of_subset_of_card_le hXA (by rw [hcard_full]; omega)]
    exact HasApproxCube.of_hasHomotheticCube hε0
      ⟨fun _ ↦ 0, 1, le_rfl, fun v ↦ mem_blowupCubeSet.mpr ⟨fun _ ↦ v, by ext j; simp⟩⟩
  | succ r ih =>
    intro α hα0 hpow X hXA hcard
    let r₁ : ℕ := r + 1
    let fiber : (Fin m → Fin k) → Finset (Fin m → ℕ) := fun u ↦
      (blowupCubeSet t m k r₁).image fun y j ↦ y j + t ^ r₁ * (u j).1
    by_cases hfull : ∀ u : Fin m → Fin k, (X ∩ fiber u).Nonempty
    · let w : (Fin m → Fin k) → (Fin m → ℕ) := fun u ↦ (hfull u).choose
      have hw_mem : ∀ u, w u ∈ X ∩ fiber u := fun u ↦ (hfull u).choose_spec
      have hw_inj : Function.Injective w := fun u₁ u₂ heq ↦ by
        by_contra hne
        exact (Finset.disjoint_left.mp (blowupCubeSet_succ_disjoint hkt r₁ hne))
          (Finset.mem_inter.mp (hw_mem u₁)).2 (heq ▸ (Finset.mem_inter.mp (hw_mem u₂)).2)
      let x : (Fin m → Fin k) ↪ (Fin m → ℕ) := ⟨w, hw_inj⟩
      rw [hasApproxCube_iff]
      refine ⟨Finset.univ.map x, ?_, isApproxCube_iff.mpr
        ⟨x, rfl, 0, (t : ℝ) ^ r₁, pow_pos ht_pos _, fun u ↦ ?_⟩⟩
      · intro z hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
        exact (Finset.mem_inter.mp (hw_mem u)).1
      · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (hw_mem u)).2
        have hdiff :
            natVecToEuclidean (x u) -
                (0 + (t : ℝ) ^ r₁ • natVecToEuclidean fun j ↦ (u j).1) =
              natVecToEuclidean y := by
          ext j
          have hj := congrFun hy_eq j
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, natVecToEuclidean_apply,
            zero_add]
          change ((w u j : ℕ) : ℝ) - (t : ℝ) ^ r₁ * ((u j).1 : ℝ) = (y j : ℝ)
          rw [← hj]; push_cast; ring
        rw [hdiff]
        exact norm_natVecToEuclidean_lt_of_mem_blowupCubeSet (by omega) hε0 hεm hy
    · push Not at hfull
      obtain ⟨u₀, hu₀⟩ := hfull
      obtain ⟨u₁, hu₁⟩ := exists_fiber_card_le_of_not_all hm hk hkt hXA u₀ hu₀
      let α' : ℝ := α * (k : ℝ) ^ m / ((k : ℝ) ^ m - 1)
      have hα'_pos : 0 < α' := div_pos (mul_pos hα0 hK_pos) hKm1_pos
      have hpow' : (((k : ℝ) ^ m - 1) / (k : ℝ) ^ m) ^ r₁ < α' := by
        have hmul := mul_lt_mul_of_pos_right hpow (div_pos hK_pos hKm1_pos)
        calc
          (((k : ℝ) ^ m - 1) / (k : ℝ) ^ m) ^ r₁
            = (((k : ℝ) ^ m - 1) / (k : ℝ) ^ m) ^ (r₁ + 1) *
                ((k : ℝ) ^ m / ((k : ℝ) ^ m - 1)) := by
              conv_rhs =>
                rw [pow_succ, mul_assoc, div_mul_div_cancel₀ hK_pos.ne',
                  div_self hKm1_pos.ne', mul_one]
          _ < α * ((k : ℝ) ^ m / ((k : ℝ) ^ m - 1)) := hmul
          _ = α' := by ring
      let c : Fin m → ℕ := fun j ↦ t ^ r₁ * (u₁ j).1
      let X' : Finset (Fin m → ℕ) := (X ∩ fiber u₁).image fun z j ↦ z j - c j
      have hX'_sub : X' ⊆ blowupCubeSet t m k r₁ := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        have hclean : (fun j ↦ y₀ j + t ^ r₁ * (u₁ j).1 - c j) = y₀ := by
          ext j; dsimp only [c]; omega
        rwa [hclean]
      have hX'_card : X'.card = (X ∩ fiber u₁).card := by
        refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq ↦ ?_
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz₁).2
        obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz₂).2
        ext j; have hj := congrFun heq j; dsimp only [c] at hj; omega
      have hcard' : α' * ((blowupCubeSet t m k r₁).card : ℝ) ≤ (X'.card : ℝ) := by
        have h1 : (X.card : ℝ) ≤ ((k : ℝ) ^ m - 1) * (X'.card : ℝ) := by
          rw [hX'_card]
          have h1' : (X.card : ℝ) ≤ (((k ^ m - 1) * (X ∩ fiber u₁).card : ℕ) : ℝ) := by
            exact_mod_cast hu₁
          push_cast [Nat.cast_sub (by omega : 1 ≤ k ^ m)] at h1'
          exact h1'
        have hcard_succ :
            (blowupCubeSet t m k (r₁ + 1)).card = k ^ m * (blowupCubeSet t m k r₁).card := by
          rw [card_blowupCubeSet hkt (r₁ + 1), card_blowupCubeSet hkt r₁, Nat.add_mul,
            Nat.one_mul, pow_add, mul_comm]
        rw [hcard_succ] at hcard; push_cast at hcard
        have h2 := le_trans hcard h1
        calc
          α' * ((blowupCubeSet t m k r₁).card : ℝ)
            = (α * ((k : ℝ) ^ m * ((blowupCubeSet t m k r₁).card : ℝ))) / ((k : ℝ) ^ m - 1) := by
              dsimp only [α']; ring
          _ ≤ (X'.card : ℝ) := (div_le_iff₀ hKm1_pos).mpr (by linarith [h2])
      obtain ⟨C, hCX', hC⟩ := hasApproxCube_iff.mp (ih hα'_pos hpow' X' hX'_sub hcard')
      rw [hasApproxCube_iff]
      refine ⟨C.image (fun y j ↦ y j + c j), ?_, hC.image_add_right c⟩
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨z₀, hz₀, hy_eq⟩ := Finset.mem_image.mp (hCX' hy)
      obtain ⟨y₀, _, hz₀_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz₀).2
      have hback : (fun j ↦ y j + c j) = z₀ := by
        ext j
        have hj1 := congrFun hy_eq j; have hj2 := congrFun hz₀_eq j
        dsimp only [c] at hj1 ⊢; omega
      rw [hback]
      exact (Finset.mem_inter.mp hz₀).1

/-- For `1 ≤ m`, `2 ≤ k`, `1 ≤ r`, `0 < ε ≤ √m`, and `((k^m - 1) / k^m)^r < α` (`0 < α`), every
subset `X ⊆ blowupCubeSet ⌈k √m / ε⌉ m k r` of density at least `α` contains an `ε`-approximate
cube `C_ε(m, k)`. -/
theorem hasApproxCube_of_density_blowupCubeSet {m k r : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hr : 1 ≤ r) {ε α : ℝ} (hε0 : 0 < ε) (hεm : ε ≤ Real.sqrt m) (hα0 : 0 < α)
    (hpow : (((k : ℝ) ^ m - 1) / (k : ℝ) ^ m) ^ r < α) {X : Finset (Fin m → ℕ)}
    (hXA : X ⊆ blowupCubeSet (Nat.ceil ((k : ℝ) * Real.sqrt m / ε)) m k r)
    (hcard :
      α * ((blowupCubeSet (Nat.ceil ((k : ℝ) * Real.sqrt m / ε)) m k r).card : ℝ) ≤
        (X.card : ℝ)) :
    HasApproxCube ε m k X := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact hasApproxCube_of_density_blowupCubeSet_aux hm hk hε0 hεm r' hα0 hpow X hXA hcard

end SimpleUpper

section UpperSzemeredi

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have h8 : Real.exp 2 < 2 ^ 3 := by
    have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7183 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
      _ < (2 : ℝ) ^ 3 := by norm_num
  have hlt := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3)).mpr h8
  rw [Real.log_pow] at hlt; push_cast at hlt; linarith

/-- Statement discrepancy: without an upper bound such as `α ≤ 1 / 2`, the container bound
`(k √m / ε) ^ (2 * k ^ m * log (1 / α))` can drop below `2` even when `0 < ε < 1 / 125` (at
`m = 1, k = 3, ε = 1 / 200, α = 99 / 100`), forcing `N₀ ≤ 1` so no subset `A ⊆ [N₀]^1` can force
a `C_{1/200}(1, 3)` at density `99 / 100`. -/
theorem not_upperSzemeredi_alpha_near_one_erratum {N₀ : ℕ}
    (hN₀ :
      (N₀ : ℝ) ≤
        ((3 : ℝ) * Real.sqrt 1 / (1 / 200)) ^
          (2 * (3 : ℝ) ^ 1 * Real.log (1 / (99 / 100))))
    {A : Finset (Fin 1 → ℕ)} (hA : A ⊆ boxFinset 1 N₀) :
    N₀ ≤ 1 ∧
      ∃ X ⊆ A,
        (99 / 100 : ℝ) * (A.card : ℝ) ≤ (X.card : ℝ) ∧ ¬ HasApproxCube (1 / 200) 1 3 X := by
  have hlog10099 : Real.log (100 / 99) ≤ 1 / 99 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99); linarith
  have hlog600 : Real.log 600 < 7 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h600 : (600 : ℝ) < Real.exp 7 := calc
      (600 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
      _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h600
  have hrhs :
      ((3 : ℝ) * Real.sqrt 1 / (1 / 200)) ^
        (2 * (3 : ℝ) ^ 1 * Real.log (1 / (99 / 100))) < 2 := by
    have hsimp : (3 : ℝ) * Real.sqrt 1 / (1 / 200) = 600 := by norm_num
    have hinv : (1 : ℝ) / (99 / 100) = 100 / 99 := by norm_num
    rw [hsimp, hinv, Real.rpow_def_of_pos (by norm_num)]
    refine (Real.lt_log_iff_exp_lt (by norm_num)).mp ?_
    rw [mul_comm (Real.log 600)]
    calc
      2 * (3 : ℝ) ^ 1 * Real.log (100 / 99) * Real.log 600
        = 6 * Real.log (100 / 99) * Real.log 600 := by ring
      _ ≤ 6 * (1 / 99) * Real.log 600 := by
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 600)]
      _ < 6 * (1 / 99) * 7 := by linarith
      _ < 2 / 3 := by norm_num
      _ < Real.log 2 := two_thirds_lt_log_two
  have hN₀_le1 : N₀ ≤ 1 := by
    have : N₀ < 2 := by exact_mod_cast lt_of_le_of_lt hN₀ hrhs
    omega
  refine ⟨hN₀_le1, A, Finset.Subset.rfl,
    by nlinarith [(Nat.cast_nonneg A.card : (0 : ℝ) ≤ (A.card : ℝ))], ?_⟩
  rw [hasApproxCube_iff]
  rintro ⟨C, hCA, hC⟩
  have hle := Finset.card_le_card (hCA.trans hA)
  rw [hC.card_eq, card_boxFinset] at hle
  simp only [pow_one] at hle
  omega

/-- Statement discrepancy: without an upper bound such as `ε ≤ 1`, the container bound
`(k √m / ε) ^ (2 * k ^ m * log (1 / α))` can drop below `1` (at `m = 1, k = 3, ε = 10,
α = 1 / 2`), forcing `N₀ = 0` so `[N₀]^1 = ∅`. -/
theorem not_upperSzemeredi_large_eps_erratum {N₀ : ℕ}
    (hN₀ :
      (N₀ : ℝ) ≤
        ((3 : ℝ) * Real.sqrt 1 / 10) ^
          (2 * (3 : ℝ) ^ 1 * Real.log (1 / (1 / 2))))
    {A : Finset (Fin 1 → ℕ)} (hA : A ⊆ boxFinset 1 N₀) :
    N₀ = 0 ∧ A = ∅ ∧
      ∃ X ⊆ A, (1 / 2 : ℝ) * (A.card : ℝ) ≤ (X.card : ℝ) ∧ ¬ HasApproxCube 10 1 3 X := by
  have hrhs : ((3 : ℝ) * Real.sqrt 1 / 10) ^ (2 * (3 : ℝ) ^ 1 * Real.log (1 / (1 / 2))) < 1 := by
    have hbase : (3 : ℝ) * Real.sqrt 1 / 10 = 3 / 10 := by norm_num
    have hexp : 0 < 2 * (3 : ℝ) ^ 1 * Real.log (1 / (1 / 2)) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    rw [hbase]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hexp
  have hN₀_eq0 : N₀ = 0 := by
    have : N₀ < 1 := by exact_mod_cast lt_of_le_of_lt hN₀ hrhs
    omega
  have hA_empty : A = ∅ := by
    rwa [hN₀_eq0, boxFinset_zero_right (le_refl 1), Finset.subset_empty] at hA
  refine ⟨hN₀_eq0, hA_empty, ∅, Finset.empty_subset A, ?_, not_hasApproxCube_empty (by omega)⟩
  rw [hA_empty, Finset.card_empty]; simp

private lemma blowup_nat_bound {k t r : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (hr : 1 ≤ r) :
    (k - 1) * ∑ i ∈ Finset.range r, t ^ i + 1 ≤ k * t ^ (r - 1) := by
  have hrec : ∀ s : ℕ, (k - 1) * ∑ i ∈ Finset.range (s + 1), t ^ i + 1 ≤ k * t ^ s := by
    intro s
    induction s with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]; omega
    | succ s ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc
        (k - 1) * (∑ i ∈ Finset.range (s + 1), t ^ i) + (k - 1) * t ^ (s + 1) + 1
          = ((k - 1) * ∑ i ∈ Finset.range (s + 1), t ^ i + 1) + (k - 1) * t ^ (s + 1) := by ring
        _ ≤ k * t ^ s + (k - 1) * t ^ (s + 1) := Nat.add_le_add_right ih _
        _ ≤ t * t ^ s + (k - 1) * t ^ (s + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hkt) _
        _ = (1 + (k - 1)) * t ^ (s + 1) := by rw [← pow_succ']; ring
        _ = k * t ^ (s + 1) := by rw [Nat.add_sub_cancel' hk]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact hrec s

private lemma container_rpow_bound {m k r N₀ : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k)
    {α ε : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) (hε0 : 0 < ε) (hεm : ε ≤ Real.sqrt m)
    (hr : (r : ℝ) ≤ (k : ℝ) ^ m * Real.log (1 / α) + 1) (hr1 : 1 ≤ r)
    (hN₀ : N₀ ≤ k * Nat.ceil ((k : ℝ) * Real.sqrt m / ε) ^ (r - 1)) :
    (N₀ : ℝ) ≤ ((k : ℝ) * Real.sqrt m / ε) ^ (2 * (k : ℝ) ^ m * Real.log (1 / α)) := by
  set X_base : ℝ := (k : ℝ) * Real.sqrt m / ε
  have hk_le_X : (k : ℝ) ≤ X_base := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (Real.sqrt m / ε) :=
          mul_le_mul_of_nonneg_left ((one_le_div hε0).mpr hεm) (Nat.cast_nonneg k)
      _ = X_base := (mul_div_assoc _ _ _).symm
  have hX_ge3 : 3 ≤ X_base := le_trans (by exact_mod_cast hk) hk_le_X
  set t : ℕ := Nat.ceil X_base
  have ht_lt : (t : ℝ) < (4 / 3 : ℝ) * X_base := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X_base)]
  have hK_real3 : (3 : ℝ) ≤ (k : ℝ) ^ m := by
    exact_mod_cast le_trans hk (Nat.le_self_pow (by omega) k)
  have hlog_inv_ge : (1 / 2 : ℝ) < Real.log (1 / α) := by
    have h2le : 2 ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith)
    exact lt_of_lt_of_le (by linarith [two_thirds_lt_log_two])
      (Real.log_le_log (by norm_num) h2le)
  have h4r_le : (4 * (r : ℝ) - 1) ≤ 6 * (k : ℝ) ^ m * Real.log (1 / α) := by nlinarith
  have hcube : (N₀ : ℝ) ^ 3 ≤ X_base ^ ((4 * r - 1 : ℕ) : ℝ) := by
    have hN₀_le_real : (N₀ : ℝ) ≤ (k : ℝ) * (t : ℝ) ^ (r - 1) := by exact_mod_cast hN₀
    have h43 : ((4 / 3 : ℝ) ^ 3) ^ (r - 1) ≤ X_base ^ (r - 1) :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hX_ge3) _
    have hexp_eq : 3 * (r - 1) + 3 = 4 * r - 1 - (r - 1) := by omega
    calc
      (N₀ : ℝ) ^ 3 ≤ ((k : ℝ) * (t : ℝ) ^ (r - 1)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg N₀) hN₀_le_real 3
      _ ≤ (X_base * ((4 / 3 : ℝ) * X_base) ^ (r - 1)) ^ 3 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul hk_le_X (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_lt.le _)
            (by positivity) (by linarith)) 3
      _ = ((4 / 3 : ℝ) ^ 3) ^ (r - 1) * (X_base ^ 3 * (X_base ^ 3) ^ (r - 1)) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (r - 1) 3, pow_mul,
          ← pow_mul X_base, mul_comm (r - 1) 3, pow_mul]
        ring
      _ ≤ X_base ^ (r - 1) * (X_base ^ 3 * (X_base ^ 3) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_right h43 (by positivity)
      _ = X_base ^ (4 * r - 1) := by
        rw [← pow_mul, ← pow_add, add_comm 3, ← pow_add, hexp_eq,
          Nat.add_sub_cancel' (by omega : r - 1 ≤ 4 * r - 1)]
      _ = X_base ^ ((4 * r - 1 : ℕ) : ℝ) := (Real.rpow_natCast X_base (4 * r - 1)).symm
  have hpow_mono :
      X_base ^ ((4 * r - 1 : ℕ) : ℝ) ≤ X_base ^ (6 * (k : ℝ) ^ m * Real.log (1 / α)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rwa [Nat.cast_sub (by omega : 1 ≤ 4 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hRHS_cube :
      (X_base ^ (2 * (k : ℝ) ^ m * Real.log (1 / α))) ^ 3 =
        X_base ^ (6 * (k : ℝ) ^ m * Real.log (1 / α)) := by
    rw [← Real.rpow_natCast (X_base ^ (2 * (k : ℝ) ^ m * Real.log (1 / α))) 3,
      ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hcube_le : (N₀ : ℝ) ^ 3 ≤ (X_base ^ (2 * (k : ℝ) ^ m * Real.log (1 / α))) ^ 3 := by
    rw [hRHS_cube]; exact le_trans hcube hpow_mono
  by_contra hlt
  push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]

/-- For `1 ≤ m`, `3 ≤ k`, `0 < α ≤ 1 / 2`, and `0 < ε ≤ 1`, there exists
`1 ≤ N₀ ≤ (k √m / ε) ^ (2 * k ^ m * log (1 / α))` and a nonempty `A ⊆ [N₀]^m` such that every
subset `X ⊆ A` with `|X| ≥ α |A|` contains an `ε`-approximate cube `C_ε(m, k)`. -/
theorem exists_dense_approxCube_container {m k : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k) {α ε : ℝ}
    (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (N₀ : ℝ) ≤ ((k : ℝ) * Real.sqrt m / ε) ^ (2 * (k : ℝ) ^ m * Real.log (1 / α)) ∧
      ∃ A : Finset (Fin m → ℕ), A.Nonempty ∧ A ⊆ boxFinset m N₀ ∧
        ∀ X ⊆ A, α * (A.card : ℝ) ≤ (X.card : ℝ) → HasApproxCube ε m k X := by
  have hsqrtm_ge1 : 1 ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hεm : ε ≤ Real.sqrt m := le_trans hε1 hsqrtm_ge1
  set t : ℕ := Nat.ceil ((k : ℝ) * Real.sqrt m / ε)
  have hkt : k ≤ t := le_ceil_of_le_sqrt hε0 hεm
  have hK_real3 : (3 : ℝ) ≤ (k : ℝ) ^ m := by
    exact_mod_cast le_trans hk (Nat.le_self_pow (by omega) k)
  have hKm1_pos : (0 : ℝ) < (k : ℝ) ^ m - 1 := by linarith
  set q : ℝ := ((k : ℝ) ^ m - 1) / (k : ℝ) ^ m
  have hq_pos : 0 < q := div_pos hKm1_pos (by positivity)
  have hq_lt1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog_qinv_pos : 0 < Real.log q⁻¹ := Real.log_pos ((one_lt_inv₀ hq_pos).mpr hq_lt1)
  set r : ℕ := Nat.floor (Real.log (1 / α) / Real.log q⁻¹) + 1
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  set N₀ : ℕ := (k - 1) * ∑ i ∈ Finset.range r, t ^ i + 1
  have hN₀_nat_le : N₀ ≤ k * t ^ (r - 1) := blowup_nat_bound (by omega) hkt hr1
  have hlog_qinv_lb : 1 / (k : ℝ) ^ m ≤ Real.log q⁻¹ := by
    have hle := Real.log_le_sub_one_of_pos hq_pos
    have hneg : Real.log q⁻¹ = -Real.log q := Real.log_inv q
    have hq_sub : 1 - q = 1 / (k : ℝ) ^ m := by dsimp only [q]; field_simp; ring
    linarith
  have hr_le : (r : ℝ) ≤ (k : ℝ) ^ m * Real.log (1 / α) + 1 := by
    have hlog_inv_nn : 0 ≤ Real.log (1 / α) :=
      Real.log_nonneg ((one_le_div hα0).mpr (le_trans hαhalf (by norm_num)))
    have hfl : (Nat.floor (Real.log (1 / α) / Real.log q⁻¹) : ℝ) ≤
        Real.log (1 / α) / Real.log q⁻¹ := Nat.floor_le (div_nonneg hlog_inv_nn hlog_qinv_pos.le)
    have hdiv_le : Real.log (1 / α) / Real.log q⁻¹ ≤ (k : ℝ) ^ m * Real.log (1 / α) := by
      rw [div_le_iff₀ hlog_qinv_pos]
      calc
        Real.log (1 / α) = (k : ℝ) ^ m * Real.log (1 / α) * (1 / (k : ℝ) ^ m) := by field_simp
        _ ≤ (k : ℝ) ^ m * Real.log (1 / α) * Real.log q⁻¹ := by
          nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg k) m) hlog_inv_nn]
    push_cast [r]; linarith
  have hN₀_rpow :
      (N₀ : ℝ) ≤ ((k : ℝ) * Real.sqrt m / ε) ^ (2 * (k : ℝ) ^ m * Real.log (1 / α)) :=
    container_rpow_bound hm hk hα0 hαhalf hε0 hεm hr_le hr1 hN₀_nat_le
  have hpow_lt : q ^ r < α := by
    have hlt_r : Real.log (1 / α) / Real.log q⁻¹ < (r : ℝ) := by
      push_cast [r]; exact Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hlog_qinv_pos).mp hlt_r
    rw [one_div, Real.log_inv, Real.log_inv] at hmul
    exact (Real.log_lt_log_iff (pow_pos hq_pos r) hα0).mp
      (by rw [Real.log_pow]; linarith)
  let A : Finset (Fin m → ℕ) := (blowupCubeSet t m k r).image (fun y j ↦ y j + 1)
  have hinj : Function.Injective (fun y : Fin m → ℕ ↦ fun j ↦ y j + 1) :=
    fun y₁ y₂ heq ↦ funext fun j ↦ by have hj := congrFun heq j; dsimp only at hj; omega
  refine ⟨N₀, Nat.le_add_left 1 _, hN₀_rpow, A, ?_, blowupCubeSet_subset_boxFinset_shift t m k r,
      ?_⟩
  · obtain ⟨y, hy⟩ := blowupCubeSet_nonempty t m (k := k) (by omega) r
    exact ⟨fun j ↦ y j + 1, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  · intro X hXA hXcard
    let X₀ : Finset (Fin m → ℕ) := X.image (fun z j ↦ z j - 1)
    have hX_ge1 : ∀ z ∈ X, ∀ j : Fin m, 1 ≤ z j := fun z hz j ↦ by
      obtain ⟨y, _, hyz⟩ := Finset.mem_image.mp (hXA hz)
      have hj := congrFun hyz j; omega
    have hX₀_sub : X₀ ⊆ blowupCubeSet t m k r := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨y₀, hy₀, hy₀z⟩ := Finset.mem_image.mp (hXA hz)
      have heq : (fun j ↦ z j - 1) = y₀ := funext fun j ↦ by have := congrFun hy₀z j; omega
      rwa [heq]
    have hX₀_inj : Set.InjOn (fun z : Fin m → ℕ ↦ fun j ↦ z j - 1) X :=
      fun z₁ hz₁ z₂ hz₂ heq ↦ funext fun j ↦ by
        have h1 := hX_ge1 z₁ hz₁ j; have h2 := hX_ge1 z₂ hz₂ j
        have hj := congrFun heq j; dsimp only at hj; omega
    have hX₀_dense : α * ((blowupCubeSet t m k r).card : ℝ) ≤ (X₀.card : ℝ) := by
      rw [Finset.card_image_of_injOn hX₀_inj,
        ← Finset.card_image_of_injective (blowupCubeSet t m k r) hinj]
      exact hXcard
    obtain ⟨C, hCX₀, hC⟩ :=
      hasApproxCube_iff.mp
        (hasApproxCube_of_density_blowupCubeSet hm (by omega) hr1 hε0 hεm hα0 hpow_lt hX₀_sub
          hX₀_dense)
    rw [hasApproxCube_iff]
    refine ⟨C.image (fun y j ↦ y j + 1), ?_, hC.image_add_right (fun _ ↦ 1)⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨z₀, hz₀, hy_eq⟩ := Finset.mem_image.mp (hCX₀ hy)
    have hback : (fun j ↦ y j + 1) = z₀ := funext fun j ↦ by
      have := hX_ge1 z₀ hz₀ j; have := congrFun hy_eq j; omega
    rwa [hback]

end UpperSzemeredi

end Papers.arxiv_2102_04651
