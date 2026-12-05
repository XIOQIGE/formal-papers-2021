module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08098.HenselianPairs

import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Complete Filtrations and Henselian Pairs

This module formalizes Subsection 2.12 (Theorem 2.7, `\label{HenselianRings}`) of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`), together with its opposite-ring dual for
right Henselian pairs:

1. **Jacobson property from squared-ideal convergence**: if $(A, I)$ is separated and complete with
   respect to a filtration $\mathcal{F} = (I_n)_{n \ge 1}$ satisfying $I_n^2 \subseteq I_{n+1}$,
   the alternating geometric series $1 - x + x^2 - \cdots$ converges for every $x \in I$, so
   $I \subseteq \mathrm{rad}(A)$.
2. **Sufficient filtration criterion for left Henselian pairs**
   (`PairFiltration.isLeftHenselianPair`, Theorem 2.7): if $(A, I)$ is $\mathcal{F}$-commutative
   ($[A, I_n] \subseteq I_{n+1}$), $\mathcal{F}$-separated, and $\mathcal{F}$-complete with
   $I_n [A, A] \subseteq I_{n+1}$ and $I_n^2 \subseteq I_{n+1}$ for all $n$, then $(A, I)$ is left
   Henselian.
3. **Dual criterion for right Henselian pairs** (`PairFiltration.isRightHenselianPair`): if
   $(A, I)$ is $\mathcal{F}$-commutative, $\mathcal{F}$-separated, and $\mathcal{F}$-complete with
   $[A, A] I_n \subseteq I_{n+1}$ and $I_n^2 \subseteq I_{n+1}$ for all $n$, then $(A, I)$ is
   right Henselian.

## Main declarations

* `Papers.«arxiv-2101.08098».PairFiltration.isLeftHenselianPair`: Theorem 2.7
  (`\label{HenselianRings}`).
* `Papers.«arxiv-2101.08098».PairFiltration.isRightHenselianPair`: right-handed dual of
  Theorem 2.7.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 2.12 (`\label{HenselianRings}`): `PairFiltration.isLeftHenselianPair`,
    `PairFiltration.isRightHenselianPair`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08098

open Polynomial MulOpposite

section Theorem27

private lemma pow_ge_two_pow_mem_of_sq_mem {A : Type*} [Ring A] {I : Ideal A}
    (F : PairFiltration A I) (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1))
    {x : A} (hx : x ∈ I) :
    ∀ (n m : ℕ), 2 ^ n ≤ m → (-x) ^ m ∈ F n
  | 0, m, hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.pow_zero, add_comm, pow_add, pow_one, F.zero_eq]
    exact I.mul_mem_left ((-x) ^ k) (I.neg_mem hx)
  | n + 1, m, hm => by
    have h2 : 2 ^ n + 2 ^ n ≤ m := by simpa [Nat.pow_succ, Nat.mul_two] using hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2
    have h1 : (-x) ^ (2 ^ n) ∈ F n := pow_ge_two_pow_mem_of_sq_mem F hsq hx n (2 ^ n) le_rfl
    have h2' : (-x) ^ (2 ^ n + r) ∈ F n :=
      pow_ge_two_pow_mem_of_sq_mem F hsq hx n (2 ^ n + r) (Nat.le_add_right _ _)
    rw [hr, add_assoc (2 ^ n) (2 ^ n) r, pow_add]
    exact hsq n _ h1 _ h2'

private def geomPartialSum {A : Type*} [Ring A] (x : A) : ℕ → A
  | 0 => 1
  | n + 1 => geomPartialSum x n + (-x) ^ (n + 1)

private lemma one_add_mul_geomPartialSum {A : Type*} [Ring A] (x : A) :
    ∀ n : ℕ, (1 + x) * geomPartialSum x n = 1 - (-x) ^ (n + 1)
  | 0 => by
    simp [geomPartialSum, sub_neg_eq_add]
  | n + 1 => by
    calc
      (1 + x) * geomPartialSum x (n + 1)
          = (1 + x) * geomPartialSum x n + (1 + x) * (-x) ^ (n + 1) := by
              rw [geomPartialSum, mul_add]
      _ = (1 - (-x) ^ (n + 1)) + ((-x) ^ (n + 1) + x * (-x) ^ (n + 1)) := by
              rw [one_add_mul_geomPartialSum x n, add_mul, one_mul]
      _ = 1 - (-x) * (-x) ^ (n + 1) := by
              rw [neg_mul]
              abel
      _ = 1 - (-x) ^ (n + 2) := by
              rw [← pow_succ']

private lemma geomPartialSum_mul_one_add {A : Type*} [Ring A] (x : A) :
    ∀ n : ℕ, geomPartialSum x n * (1 + x) = 1 - (-x) ^ (n + 1)
  | 0 => by
    simp [geomPartialSum, sub_neg_eq_add]
  | n + 1 => by
    calc
      geomPartialSum x (n + 1) * (1 + x)
          = geomPartialSum x n * (1 + x) + (-x) ^ (n + 1) * (1 + x) := by
              rw [geomPartialSum, add_mul]
      _ = (1 - (-x) ^ (n + 1)) + ((-x) ^ (n + 1) + (-x) ^ (n + 1) * x) := by
              rw [geomPartialSum_mul_one_add x n, mul_add, mul_one]
      _ = 1 - (-x) ^ (n + 1) * (-x) := by
              rw [mul_neg]
              abel
      _ = 1 - (-x) ^ (n + 2) := by
              rw [← pow_succ]

private lemma geomPartialSum_sub_mem {A : Type*} [Ring A] {I : Ideal A}
    (F : PairFiltration A I) (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1))
    {x : A} (hx : x ∈ I) {n m : ℕ} (hnm : 2 ^ n ≤ m) :
    geomPartialSum x m - geomPartialSum x (2 ^ n) ∈ F n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact (F n).zero_mem
  | succ k hk ih =>
    rw [geomPartialSum, add_sub_right_comm]
    refine (F n).add_mem ih ?_
    exact pow_ge_two_pow_mem_of_sq_mem F hsq hx n (k + 1) (Nat.le_succ_of_le hk)

private lemma PairFiltration.isJacobsonPair_of_isComplete {A : Type*} [Ring A] {I : Ideal A}
    (F : PairFiltration A I) (hsep : F.IsSeparated) (hcomp : F.IsComplete)
    (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    IsJacobsonPair A I := by
  intro a ha
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro r
  let x : A := r * a
  have hx : x ∈ I := I.mul_mem_left r ha
  have hcauchy : F.IsCauchy (geomPartialSum x) := by
    intro k
    refine ⟨2 ^ k, fun m hm n hn ↦ ?_⟩
    have heq : geomPartialSum x m - geomPartialSum x n =
        (geomPartialSum x m - geomPartialSum x (2 ^ k)) -
          (geomPartialSum x n - geomPartialSum x (2 ^ k)) := by
      abel
    rw [heq]
    exact (F k).sub_mem (geomPartialSum_sub_mem F hsq hx hm) (geomPartialSum_sub_mem F hsq hx hn)
  obtain ⟨l, hl⟩ := hcomp (geomPartialSum x) hcauchy
  have hleft : (1 + x) * l = 1 := by
    rw [← sub_eq_zero]
    have hmem : (1 + x) * l - 1 ∈ ⨅ k : ℕ, F k := by
      refine Ideal.mem_iInf.mpr fun k ↦ ?_
      obtain ⟨N, hN⟩ := hl k
      let M := max N (2 ^ k)
      have hM : geomPartialSum x M - l ∈ F k := hN M (le_max_left N (2 ^ k))
      have heq : (1 + x) * l - 1 =
          -((1 + x) * (geomPartialSum x M - l) + (-x) ^ (M + 1)) := by
        rw [mul_sub, one_add_mul_geomPartialSum x M]
        abel
      rw [heq]
      refine (F k).neg_mem ((F k).add_mem ((F k).mul_mem_left (1 + x) hM) ?_)
      exact pow_ge_two_pow_mem_of_sq_mem F hsq hx k (M + 1)
        (Nat.le_succ_of_le (le_max_right N (2 ^ k)))
    rwa [hsep, Ideal.mem_bot] at hmem
  have hright : l * (1 + x) = 1 := by
    rw [← sub_eq_zero]
    have hmem : l * (1 + x) - 1 ∈ ⨅ k : ℕ, F k := by
      refine Ideal.mem_iInf.mpr fun k ↦ ?_
      obtain ⟨N, hN⟩ := hl k
      let M := max N (2 ^ k)
      have hM : geomPartialSum x M - l ∈ F k := hN M (le_max_left N (2 ^ k))
      have heq : l * (1 + x) - 1 =
          -((geomPartialSum x M - l) * (1 + x) + (-x) ^ (M + 1)) := by
        rw [sub_mul, geomPartialSum_mul_one_add x M]
        abel
      rw [heq]
      refine (F k).neg_mem ((F k).add_mem ((F k).mul_mem_right (1 + x) hM) ?_)
      exact pow_ge_two_pow_mem_of_sq_mem F hsq hx k (M + 1)
        (Nat.le_succ_of_le (le_max_right N (2 ^ k)))
    rwa [hsep, Ideal.mem_bot] at hmem
  exact ⟨⟨1 + x, l, hleft, hright⟩, rfl⟩

private lemma coeff_ge_mem_of_mul_monic_add_mem {A : Type*} [Ring A]
    {K : Ideal A} [K.IsTwoSided] {P F₁ F₂ W : A[X]}
    (hF₂ : F₂.Monic) (hW : MemCoeffs (K : Set A) W)
    (hdegW : ∀ k ≥ F₁.natDegree, W.coeff (k + F₂.natDegree) = (P * F₂).coeff (k + F₂.natDegree)) :
    ∀ k ≥ F₁.natDegree, P.coeff k ∈ K := by
  suffices ∀ (m : ℕ) (k : ℕ), P.natDegree + 1 - k = m → F₁.natDegree ≤ k → P.coeff k ∈ K by
    intro k hk
    exact this (P.natDegree + 1 - k) k rfl hk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hm hk
    by_cases hgt : P.natDegree < k
    · rw [coeff_eq_zero_of_natDegree_lt hgt]
      exact K.zero_mem
    · have hk_le : k ≤ P.natDegree := not_lt.mp hgt
      have hWmem : (P * F₂).coeff (k + F₂.natDegree) ∈ K := by
        rw [← hdegW k hk]
        exact hW (k + F₂.natDegree)
      rw [coeff_mul] at hWmem
      have hmem_pair : (k, F₂.natDegree) ∈ Finset.antidiagonal (k + F₂.natDegree) :=
        Finset.mem_antidiagonal.mpr rfl
      have hsplit : ∑ uv ∈ Finset.antidiagonal (k + F₂.natDegree), P.coeff uv.1 * F₂.coeff uv.2 =
          P.coeff k + ∑ uv ∈ (Finset.antidiagonal (k + F₂.natDegree)).erase (k, F₂.natDegree),
            P.coeff uv.1 * F₂.coeff uv.2 := by
        rw [← Finset.add_sum_erase _ _ hmem_pair, hF₂.coeff_natDegree, mul_one]
      have hrest :
          ∑ uv ∈ (Finset.antidiagonal (k + F₂.natDegree)).erase (k, F₂.natDegree),
            P.coeff uv.1 * F₂.coeff uv.2 ∈ K := by
        refine K.sum_mem fun uv huv ↦ ?_
        have hne : uv ≠ (k, F₂.natDegree) := (Finset.mem_erase.mp huv).1
        have hsum : uv.1 + uv.2 = k + F₂.natDegree :=
          Finset.mem_antidiagonal.mp (Finset.mem_erase.mp huv).2
        rcases lt_trichotomy uv.2 F₂.natDegree with hlt | heq | hgt2
        · have huv1_gt : k < uv.1 := by omega
          have huv1_ge : F₁.natDegree ≤ uv.1 := le_trans hk huv1_gt.le
          have hlt_m : P.natDegree + 1 - uv.1 < m := by omega
          exact K.mul_mem_right _ (ih (P.natDegree + 1 - uv.1) hlt_m uv.1 rfl huv1_ge)
        · exfalso
          exact hne (Prod.ext (by omega) heq)
        · rw [coeff_eq_zero_of_natDegree_lt hgt2, mul_zero]
          exact K.zero_mem
      rw [hsplit] at hWmem
      have hsub := K.sub_mem hWmem hrest
      rwa [add_sub_cancel_right] at hsub

private lemma hensel_step {A : Type*} [Ring A] [Nontrivial A] {I : Ideal A} [I.IsTwoSided]
    (F : PairFiltration A I) (hcomm : F.IsCommutative)
    (hmulComm : ∀ (n : ℕ), ∀ x ∈ F n, ∀ a b : A, x * (a * b - b * a) ∈ F (n + 1))
    (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1))
    (hjac : IsJacobsonPair A I)
    {P F₁ F₂ : A[X]} (hP : P.Monic) (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    {f₁ f₂ : (A ⧸ I)[X]} (hcop : IsLeftCoprime f₁ f₂)
    (hPbar : P.map (Ideal.Quotient.mk I) = f₁ * f₂)
    (hF₁b : F₁.map (Ideal.Quotient.mk I) = f₁) (hF₂b : F₂.map (Ideal.Quotient.mk I) = f₂)
    (i : ℕ) (hstep : MemCoeffs (F i : Set A) (P - F₁ * F₂)) :
    ∃ F₁' F₂' : A[X],
      F₁'.Monic ∧ F₂'.Monic ∧
      F₁'.natDegree = F₁.natDegree ∧ F₂'.natDegree = F₂.natDegree ∧
      F₁'.map (Ideal.Quotient.mk I) = f₁ ∧ F₂'.map (Ideal.Quotient.mk I) = f₂ ∧
      MemCoeffs (F i : Set A) (F₁' - F₁) ∧ MemCoeffs (F i : Set A) (F₂' - F₂) ∧
      MemCoeffs (F (i + 1) : Set A) (P - F₁' * F₂') := by
  have hcopA : IsLeftCoprime F₁ F₂ :=
    (isLeftCoprime_iff_map_quotient hjac hF₁ hF₂).mpr (by simpa [hF₁b, hF₂b] using hcop)
  obtain ⟨H₁, H₂, hH⟩ := isLeftCoprime_iff_exists.mp hcopA
  let G : A[X] := P - F₁ * F₂
  let G₁ : A[X] := G * H₁
  let G₂ : A[X] := G * H₂
  have hG₁ : MemCoeffs (F i : Set A) G₁ := hstep.mul_right_of_isTwoSided (F i) H₁
  have hG₂ : MemCoeffs (F i : Set A) G₂ := hstep.mul_right_of_isTwoSided (F i) H₂
  have hG_eq : G₁ * F₁ + G₂ * F₂ = G := by
    dsimp [G₁, G₂]
    rw [mul_assoc, mul_assoc, ← mul_add, hH, mul_one]
  obtain ⟨Q, R₁, hQ, hR₁, hG₁_div, hR₁_deg⟩ :=
    exists_eq_mul_add_of_monic_of_mem_twoSidedIdeal (F i) hF₂ hG₁
  let Q₂ : A[X] := G₂ + Q * F₁
  have hQ₂ : MemCoeffs (F i : Set A) Q₂ :=
    MemCoeffs.add_of_addSubmonoidClass (F i) hG₂ (hQ.mul_right_of_isTwoSided (F i) F₁)
  let W : A[X] := R₁ * F₁ + Q₂ * F₂ - G
  have hW_eq : W = -(Q * (F₂ * F₁ - F₁ * F₂)) := by
    dsimp [W, Q₂]
    rw [← hG_eq, hG₁_div]
    noncomm_ring
  have hW : MemCoeffs (F (i + 1) : Set A) W := by
    have hcomm_mem : MemCoeffs (F (i + 1) : Set A) (Q * (F₁ * F₂ - F₂ * F₁)) :=
      memCoeffs_mul_commutator_of_memCoeffs (hmulComm i) F₂ F₁ hQ
    have heq_pos : W = Q * (F₁ * F₂ - F₂ * F₁) := by
      rw [hW_eq]
      noncomm_ring
    rw [heq_pos]
    exact hcomm_mem
  have hdegP : P.natDegree = F₁.natDegree + F₂.natDegree := by
    have hI_top : I ≠ ⊤ := fun htop ↦ (Ring.jacobson_lt_top A).ne (top_le_iff.mp (htop ▸ hjac))
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_top
    have hf₁ : f₁.Monic := hF₁b ▸ hF₁.map _
    have hf₂ : f₂.Monic := hF₂b ▸ hF₂.map _
    rw [← hP.natDegree_map (Ideal.Quotient.mk I), hPbar, hf₁.natDegree_mul hf₂,
      ← hF₁b, ← hF₂b, hF₁.natDegree_map (Ideal.Quotient.mk I),
      hF₂.natDegree_map (Ideal.Quotient.mk I)]
  have hG_deg : G.degree < ((F₁.natDegree + F₂.natDegree : ℕ) : WithBot ℕ) := by
    have h12 : (F₁ * F₂).Monic := hF₁.mul hF₂
    have hdeg12 : (F₁ * F₂).natDegree = F₁.natDegree + F₂.natDegree := hF₁.natDegree_mul hF₂
    rw [← hdegP, ← degree_eq_natDegree hP.ne_zero]
    refine degree_sub_lt_left ?_ hP.ne_zero ?_
    · rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree h12.ne_zero, hdegP, hdeg12]
    · rw [hP.leadingCoeff, h12.leadingCoeff]
  have hR₁F₁_deg : (R₁ * F₁).degree < ((F₁.natDegree + F₂.natDegree : ℕ) : WithBot ℕ) := by
    calc
      (R₁ * F₁).degree = R₁.degree + F₁.degree := hF₁.degree_mul
      _ < F₂.degree + F₁.degree := WithBot.add_lt_add_right (degree_ne_bot.mpr hF₁.ne_zero) hR₁_deg
      _ = ((F₁.natDegree + F₂.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hF₁.ne_zero, degree_eq_natDegree hF₂.ne_zero, ← Nat.cast_add,
          add_comm]
  have hQ₂_hi : ∀ k ≥ F₁.natDegree, Q₂.coeff k ∈ F (i + 1) := by
    refine coeff_ge_mem_of_mul_monic_add_mem hF₂ hW fun k hk ↦ ?_
    have hle : ((F₁.natDegree + F₂.natDegree : ℕ) : WithBot ℕ) ≤
        ((k + F₂.natDegree : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.add_le_add_right hk _)
    have h1 : (R₁ * F₁).coeff (k + F₂.natDegree) = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR₁F₁_deg hle)
    have h2 : G.coeff (k + F₂.natDegree) = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hG_deg hle)
    calc
      W.coeff (k + F₂.natDegree)
          = (R₁ * F₁ + Q₂ * F₂).coeff (k + F₂.natDegree) - G.coeff (k + F₂.natDegree) :=
        coeff_sub (R₁ * F₁ + Q₂ * F₂) G (k + F₂.natDegree)
      _ = (R₁ * F₁).coeff (k + F₂.natDegree) + (Q₂ * F₂).coeff (k + F₂.natDegree) -
            G.coeff (k + F₂.natDegree) := by
        rw [coeff_add (R₁ * F₁) (Q₂ * F₂) (k + F₂.natDegree)]
      _ = (Q₂ * F₂).coeff (k + F₂.natDegree) := by
        rw [h1, h2, zero_add, sub_zero]
  let R₂ : A[X] := ∑ k ∈ Finset.range F₁.natDegree, C (Q₂.coeff k) * X ^ k
  have hR₂_coeff_lt : ∀ {k : ℕ}, k < F₁.natDegree → R₂.coeff k = Q₂.coeff k := by
    intro k hk
    dsimp only [R₂]
    rw [finsetSum_coeff]
    simp [Finset.mem_range.mpr hk]
  have hR₂_coeff_ge : ∀ {k : ℕ}, F₁.natDegree ≤ k → R₂.coeff k = 0 := by
    intro k hk
    dsimp only [R₂]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : k ≠ j := (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)).symm
    simp [hne]
  have hR₂_deg : R₂.degree < F₁.degree := by
    rw [degree_eq_natDegree hF₁.ne_zero, degree_lt_iff_coeff_zero]
    exact fun k hk ↦ hR₂_coeff_ge hk
  have hR₂ : MemCoeffs (F i : Set A) R₂ := by
    intro k
    by_cases hk : k < F₁.natDegree
    · rw [hR₂_coeff_lt hk]
      exact hQ₂ k
    · rw [hR₂_coeff_ge (not_lt.mp hk)]
      exact (F i).zero_mem
  have hQ₂_sub_R₂ : MemCoeffs (F (i + 1) : Set A) (Q₂ - R₂) := by
    intro k
    rw [coeff_sub]
    by_cases hk : k < F₁.natDegree
    · rw [hR₂_coeff_lt hk, sub_self]
      exact (F (i + 1)).zero_mem
    · rw [hR₂_coeff_ge (not_lt.mp hk), sub_zero]
      exact hQ₂_hi k (not_lt.mp hk)
  let F₁' : A[X] := F₁ + R₂
  let F₂' : A[X] := F₂ + R₁
  have hF₁'_deg : F₁'.degree = F₁.degree := degree_add_eq_left_of_degree_lt hR₂_deg
  have hF₂'_deg : F₂'.degree = F₂.degree := degree_add_eq_left_of_degree_lt hR₁_deg
  have hF₁'_nat : F₁'.natDegree = F₁.natDegree := natDegree_eq_natDegree hF₁'_deg
  have hF₂'_nat : F₂'.natDegree = F₂.natDegree := natDegree_eq_natDegree hF₂'_deg
  have hF₁'_monic : F₁'.Monic := by
    dsimp [F₁']
    rw [Monic.def, add_comm F₁ R₂, leadingCoeff_add_of_degree_lt hR₂_deg, hF₁.leadingCoeff]
  have hF₂'_monic : F₂'.Monic := by
    dsimp [F₂']
    rw [Monic.def, add_comm F₂ R₁, leadingCoeff_add_of_degree_lt hR₁_deg, hF₂.leadingCoeff]
  have hR₂I : R₂.map (Ideal.Quotient.mk I) = 0 :=
    map_quotient_mk_eq_zero_iff.mpr
      (hR₂.mono fun x hx ↦ by rw [← F.zero_eq]; exact F.antitone (Nat.zero_le i) hx)
  have hR₁I : R₁.map (Ideal.Quotient.mk I) = 0 :=
    map_quotient_mk_eq_zero_iff.mpr
      (hR₁.mono fun x hx ↦ by rw [← F.zero_eq]; exact F.antitone (Nat.zero_le i) hx)
  have hF₁'b : F₁'.map (Ideal.Quotient.mk I) = f₁ := by
    dsimp [F₁']
    rw [Polynomial.map_add, hF₁b, hR₂I, add_zero]
  have hF₂'b : F₂'.map (Ideal.Quotient.mk I) = f₂ := by
    dsimp [F₂']
    rw [Polynomial.map_add, hF₂b, hR₁I, add_zero]
  have hP_next : MemCoeffs (F (i + 1) : Set A) (P - F₁' * F₂') := by
    have heq : P - F₁' * F₂' =
        ((Q₂ - R₂) * F₂ - W) + (R₁ * F₁ - F₁ * R₁) - R₂ * R₁ := by
      dsimp [F₁', F₂', W, G]
      noncomm_ring
    rw [heq]
    refine MemCoeffs.sub_of_addSubgroupClass (F (i + 1))
      (MemCoeffs.add_of_addSubmonoidClass (F (i + 1))
        (MemCoeffs.sub_of_addSubgroupClass (F (i + 1))
          (hQ₂_sub_R₂.mul_right_of_isTwoSided (F (i + 1)) F₂) hW)
        (by
          convert MemCoeffs.neg_of_addSubgroupClass (F (i + 1))
            (memCoeffs_commutator_of_memCoeffs (hcomm i) F₁ hR₁) using 2
          noncomm_ring))
      (MemCoeffs.mul_of_mul_mem (F (i + 1)) (fun {x y} hx hy ↦ hsq i x hx y hy) hR₂ hR₁)
  exact ⟨F₁', F₂', hF₁'_monic, hF₂'_monic, hF₁'_nat, hF₂'_nat, hF₁'b, hF₂'b,
    by simpa [F₁'] using hR₂, by simpa [F₂'] using hR₁, hP_next⟩

/-- **Theorem 2.7 (`\label{HenselianRings}`)**: if `(A, I)` is equipped with a filtration
`F : PairFiltration A I` such that `(A, I)` is `F`-commutative, `F`-separated, and `F`-complete,
with `I_n [A, A] ⊆ I_{n+1}` and `I_n^2 ⊆ I_{n+1}` for all `n`, then `(A, I)` is left Henselian. -/
theorem PairFiltration.isLeftHenselianPair {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (F : PairFiltration A I) (hcomm : F.IsCommutative) (hsep : F.IsSeparated)
    (hcomp : F.IsComplete)
    (hmulComm : ∀ (n : ℕ), ∀ x ∈ F n, ∀ a b : A, x * (a * b - b * a) ∈ F (n + 1))
    (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    IsLeftHenselianPair A I := by
  have hjac : IsJacobsonPair A I := F.isJacobsonPair_of_isComplete hsep hcomp hsq
  have hperf : IsPerfectPair A I := by
    rw [isPerfectPair_def, eq_bot_iff, ← hsep]
    exact le_iInf fun n ↦
      (iInf_le (fun k : ℕ ↦ commutatorIdeal A I k) n).trans
        (commutatorIdeal_le_of_isCommutative hcomm n)
  have hlufp : IsLeftUFP A I := hperf.isLeftUFP_of_isJacobsonPair hjac
  refine ⟨hjac, fun P hP f₁ f₂ hf₁ hf₂ hcop hPbar ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · refine ⟨⟨1, 1⟩, ⟨monic_one, monic_one, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩, fun p _ ↦ Subsingleton.elim _ _⟩
  · classical
    obtain ⟨F₁₀, hF₁₀_monic, hF₁₀_deg, hF₁₀_bar⟩ :=
      exists_monic_map_eq_of_surjective Ideal.Quotient.mk_surjective hf₁
    obtain ⟨F₂₀, hF₂₀_monic, hF₂₀_deg, hF₂₀_bar⟩ :=
      exists_monic_map_eq_of_surjective Ideal.Quotient.mk_surjective hf₂
    have h0_rem : MemCoeffs (F 0 : Set A) (P - F₁₀ * F₂₀) := by
      rw [F.zero_eq, ← map_quotient_mk_eq_zero_iff, Polynomial.map_sub, Polynomial.map_mul,
        hPbar, hF₁₀_bar, hF₂₀_bar, sub_self]
    let State := { p : A[X] × A[X] //
      p.1.Monic ∧ p.2.Monic ∧
      p.1.natDegree = f₁.natDegree ∧ p.2.natDegree = f₂.natDegree ∧
      p.1.map (Ideal.Quotient.mk I) = f₁ ∧ p.2.map (Ideal.Quotient.mk I) = f₂ }
    have hstep_fn : ∀ (i : ℕ) (s : State),
        MemCoeffs (F i : Set A) (P - s.1.1 * s.1.2) →
        ∃ s' : State,
          MemCoeffs (F i : Set A) (s'.1.1 - s.1.1) ∧
          MemCoeffs (F i : Set A) (s'.1.2 - s.1.2) ∧
          MemCoeffs (F (i + 1) : Set A) (P - s'.1.1 * s'.1.2) := by
      intro i ⟨⟨A₁, A₂⟩, hA₁, hA₂, hd₁, hd₂, hb₁, hb₂⟩ hrem
      obtain ⟨B₁, B₂, hB₁, hB₂, hd₁', hd₂', hb₁', hb₂', hdiff₁, hdiff₂, hrem'⟩ :=
        hensel_step F hcomm hmulComm hsq hjac hP hA₁ hA₂ hcop hPbar hb₁ hb₂ i hrem
      exact ⟨⟨⟨B₁, B₂⟩, hB₁, hB₂, hd₁'.trans hd₁, hd₂'.trans hd₂, hb₁', hb₂'⟩,
        hdiff₁, hdiff₂, hrem'⟩
    let s₀ : State :=
      ⟨⟨F₁₀, F₂₀⟩, hF₁₀_monic, hF₂₀_monic, hF₁₀_deg, hF₂₀_deg, hF₁₀_bar, hF₂₀_bar⟩
    let tower : ∀ i : ℕ, { s : State // MemCoeffs (F i : Set A) (P - s.1.1 * s.1.2) } :=
      Nat.rec ⟨s₀, h0_rem⟩ fun i prev ↦
        let h := hstep_fn i prev.1 prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.2⟩
    have hdiff₁ : ∀ i : ℕ, MemCoeffs (F i : Set A) ((tower (i + 1)).1.1.1 - (tower i).1.1.1) :=
      fun i ↦ (Classical.choose_spec (hstep_fn i (tower i).1 (tower i).2)).1
    have hdiff₂ : ∀ i : ℕ, MemCoeffs (F i : Set A) ((tower (i + 1)).1.1.2 - (tower i).1.1.2) :=
      fun i ↦ (Classical.choose_spec (hstep_fn i (tower i).1 (tower i).2)).2.1
    have hsub₁ : ∀ {n m : ℕ}, n ≤ m →
        MemCoeffs (F n : Set A) ((tower m).1.1.1 - (tower n).1.1.1) := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base =>
        rw [sub_self]
        exact memCoeffs_zero (F n).zero_mem
      | succ k hk ih =>
        have heq : (tower (k + 1)).1.1.1 - (tower n).1.1.1 =
            ((tower (k + 1)).1.1.1 - (tower k).1.1.1) + ((tower k).1.1.1 - (tower n).1.1.1) := by
          abel
        rw [heq]
        exact MemCoeffs.add_of_addSubmonoidClass (F n) ((hdiff₁ k).mono (F.antitone hk)) ih
    have hsub₂ : ∀ {n m : ℕ}, n ≤ m →
        MemCoeffs (F n : Set A) ((tower m).1.1.2 - (tower n).1.1.2) := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base =>
        rw [sub_self]
        exact memCoeffs_zero (F n).zero_mem
      | succ k hk ih =>
        have heq : (tower (k + 1)).1.1.2 - (tower n).1.1.2 =
            ((tower (k + 1)).1.1.2 - (tower k).1.1.2) + ((tower k).1.1.2 - (tower n).1.1.2) := by
          abel
        rw [heq]
        exact MemCoeffs.add_of_addSubmonoidClass (F n) ((hdiff₂ k).mono (F.antitone hk)) ih
    have hcauchy₁ : ∀ k : ℕ, F.IsCauchy (fun i ↦ (tower i).1.1.1.coeff k) := by
      intro k d
      refine ⟨d, fun m hm n hn ↦ ?_⟩
      have heq : (tower m).1.1.1.coeff k - (tower n).1.1.1.coeff k =
          ((tower m).1.1.1 - (tower d).1.1.1).coeff k -
            ((tower n).1.1.1 - (tower d).1.1.1).coeff k := by
        simp only [coeff_sub]
        abel
      rw [heq]
      exact (F d).sub_mem (hsub₁ hm k) (hsub₁ hn k)
    have hcauchy₂ : ∀ k : ℕ, F.IsCauchy (fun i ↦ (tower i).1.1.2.coeff k) := by
      intro k d
      refine ⟨d, fun m hm n hn ↦ ?_⟩
      have heq : (tower m).1.1.2.coeff k - (tower n).1.1.2.coeff k =
          ((tower m).1.1.2 - (tower d).1.1.2).coeff k -
            ((tower n).1.1.2 - (tower d).1.1.2).coeff k := by
        simp only [coeff_sub]
        abel
      rw [heq]
      exact (F d).sub_mem (hsub₂ hm k) (hsub₂ hn k)
    choose c₁ hc₁ using fun k : ℕ ↦ hcomp _ (hcauchy₁ k)
    choose c₂ hc₂ using fun k : ℕ ↦ hcomp _ (hcauchy₂ k)
    let F₁ : A[X] := ∑ k ∈ Finset.range (f₁.natDegree + 1), C (c₁ k) * X ^ k
    let F₂ : A[X] := ∑ k ∈ Finset.range (f₂.natDegree + 1), C (c₂ k) * X ^ k
    have hlim₁ : ∀ k : ℕ, F.Tendsto (fun i ↦ (tower i).1.1.1.coeff k) (F₁.coeff k) := by
      intro k
      dsimp only [F₁]
      rw [finsetSum_coeff]
      by_cases hk : k < f₁.natDegree + 1
      · simp [Finset.mem_range.mpr hk, hc₁ k]
      · have hzero : ∑ j ∈ Finset.range (f₁.natDegree + 1), (C (c₁ j) * X ^ j).coeff k = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : k ≠ j :=
            (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk))).symm
          simp [hne]
        rw [hzero]
        intro d
        refine ⟨0, fun i _ ↦ ?_⟩
        have hdeg_i : (tower i).1.1.1.natDegree < k := by
          rw [(tower i).1.2.2.2.1]
          omega
        have hc0 : (tower i).1.1.1.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hdeg_i
        dsimp only
        rw [hc0, sub_zero]
        exact (F d).zero_mem
    have hlim₂ : ∀ k : ℕ, F.Tendsto (fun i ↦ (tower i).1.1.2.coeff k) (F₂.coeff k) := by
      intro k
      dsimp only [F₂]
      rw [finsetSum_coeff]
      by_cases hk : k < f₂.natDegree + 1
      · simp [Finset.mem_range.mpr hk, hc₂ k]
      · have hzero : ∑ j ∈ Finset.range (f₂.natDegree + 1), (C (c₂ j) * X ^ j).coeff k = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : k ≠ j :=
            (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk))).symm
          simp [hne]
        rw [hzero]
        intro d
        refine ⟨0, fun i _ ↦ ?_⟩
        have hdeg_i : (tower i).1.1.2.natDegree < k := by
          rw [(tower i).1.2.2.2.2.1]
          omega
        have hc0 : (tower i).1.1.2.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hdeg_i
        dsimp only
        rw [hc0, sub_zero]
        exact (F d).zero_mem
    have hF₁_monic : F₁.Monic := by
      have hdeg_le : F₁.natDegree ≤ f₁.natDegree := by
        by_contra hlt
        push Not at hlt
        have hzero : F₁.coeff F₁.natDegree = 0 := by
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hlt_j : j < f₁.natDegree + 1 := Finset.mem_range.mp hj
          have hne : F₁.natDegree ≠ j := by omega
          simp [hne]
        exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hlt) hzero
      have htop : F₁.coeff f₁.natDegree = 1 := by
        refine F.tendsto_unique hsep (hlim₁ f₁.natDegree) fun d ↦ ⟨0, fun i _ ↦ ?_⟩
        have hdeg_i : (tower i).1.1.1.natDegree = f₁.natDegree := (tower i).1.2.2.2.1
        have h1 : (tower i).1.1.1.coeff f₁.natDegree = 1 := by
          convert (tower i).1.2.1.leadingCoeff using 1
          exact congr_arg _ hdeg_i.symm
        rw [h1, sub_self]
        exact (F d).zero_mem
      have hdeg_eq : F₁.natDegree = f₁.natDegree :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero (htop ▸ one_ne_zero))
      rw [Monic.def, leadingCoeff, hdeg_eq, htop]
    have hF₂_monic : F₂.Monic := by
      have hdeg_le : F₂.natDegree ≤ f₂.natDegree := by
        by_contra hlt
        push Not at hlt
        have hzero : F₂.coeff F₂.natDegree = 0 := by
          rw [finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hlt_j : j < f₂.natDegree + 1 := Finset.mem_range.mp hj
          have hne : F₂.natDegree ≠ j := by omega
          simp [hne]
        exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hlt) hzero
      have htop : F₂.coeff f₂.natDegree = 1 := by
        refine F.tendsto_unique hsep (hlim₂ f₂.natDegree) fun d ↦ ⟨0, fun i _ ↦ ?_⟩
        have hdeg_i : (tower i).1.1.2.natDegree = f₂.natDegree := (tower i).1.2.2.2.2.1
        have h1 : (tower i).1.1.2.coeff f₂.natDegree = 1 := by
          convert (tower i).1.2.2.1.leadingCoeff using 1
          exact congr_arg _ hdeg_i.symm
        rw [h1, sub_self]
        exact (F d).zero_mem
      have hdeg_eq : F₂.natDegree = f₂.natDegree :=
        le_antisymm hdeg_le (le_natDegree_of_ne_zero (htop ▸ one_ne_zero))
      rw [Monic.def, leadingCoeff, hdeg_eq, htop]
    have hF₁_bar : F₁.map (Ideal.Quotient.mk I) = f₁ := by
      ext k
      obtain ⟨N, hN⟩ := hlim₁ k 0
      have hI : (tower N).1.1.1.coeff k - F₁.coeff k ∈ I := by
        have h0 := hN N le_rfl
        rwa [F.zero_eq] at h0
      have hq : Ideal.Quotient.mk I ((tower N).1.1.1.coeff k) = Ideal.Quotient.mk I (F₁.coeff k) :=
        Ideal.Quotient.eq.mpr hI
      rw [coeff_map, ← hq, ← coeff_map, (tower N).1.2.2.2.2.2.1]
    have hF₂_bar : F₂.map (Ideal.Quotient.mk I) = f₂ := by
      ext k
      obtain ⟨N, hN⟩ := hlim₂ k 0
      have hI : (tower N).1.1.2.coeff k - F₂.coeff k ∈ I := by
        have h0 := hN N le_rfl
        rwa [F.zero_eq] at h0
      have hq : Ideal.Quotient.mk I ((tower N).1.1.2.coeff k) = Ideal.Quotient.mk I (F₂.coeff k) :=
        Ideal.Quotient.eq.mpr hI
      rw [coeff_map, ← hq, ← coeff_map, (tower N).1.2.2.2.2.2.2]
    have hP_eq : P = F₁ * F₂ := by
      ext n
      rw [← sub_eq_zero]
      have hmem : (P - F₁ * F₂).coeff n ∈ ⨅ d : ℕ, F d := by
        refine Ideal.mem_iInf.mpr fun d ↦ ?_
        have hex : ∀ uv ∈ Finset.antidiagonal n,
            ∃ N : ℕ, ∀ i ≥ N,
              (tower i).1.1.1.coeff uv.1 - F₁.coeff uv.1 ∈ F d ∧
              (tower i).1.1.2.coeff uv.2 - F₂.coeff uv.2 ∈ F d := by
          intro uv _
          obtain ⟨N₁, hN₁⟩ := hlim₁ uv.1 d
          obtain ⟨N₂, hN₂⟩ := hlim₂ uv.2 d
          exact ⟨max N₁ N₂, fun i hi ↦
            ⟨hN₁ i (le_trans (le_max_left _ _) hi), hN₂ i (le_trans (le_max_right _ _) hi)⟩⟩
        let N : ℕ × ℕ → ℕ := fun uv ↦
          if h : uv ∈ Finset.antidiagonal n then Classical.choose (hex uv h) else 0
        have hN : ∀ uv (h : uv ∈ Finset.antidiagonal n), ∀ i ≥ N uv,
            (tower i).1.1.1.coeff uv.1 - F₁.coeff uv.1 ∈ F d ∧
            (tower i).1.1.2.coeff uv.2 - F₂.coeff uv.2 ∈ F d := by
          intro uv huv
          have hNu : N uv = Classical.choose (hex uv huv) := dite_eq_left huv
          rw [hNu]
          exact Classical.choose_spec (hex uv huv)
        let M : ℕ := max d ((Finset.antidiagonal n).sup N)
        have hM_rem : (P - (tower M).1.1.1 * (tower M).1.1.2).coeff n ∈ F d :=
          F.antitone (le_max_left _ _) ((tower M).2 n)
        have hM_prod : ((tower M).1.1.1 * (tower M).1.1.2 - F₁ * F₂).coeff n ∈ F d := by
          rw [coeff_sub, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
          refine (F d).sum_mem fun uv huv ↦ ?_
          have hle : N uv ≤ M := le_trans (Finset.le_sup huv) (le_max_right _ _)
          obtain ⟨h1, h2⟩ := hN uv huv M hle
          have heq : (tower M).1.1.1.coeff uv.1 * (tower M).1.1.2.coeff uv.2 -
              F₁.coeff uv.1 * F₂.coeff uv.2 =
              ((tower M).1.1.1.coeff uv.1 - F₁.coeff uv.1) * (tower M).1.1.2.coeff uv.2 +
              F₁.coeff uv.1 * ((tower M).1.1.2.coeff uv.2 - F₂.coeff uv.2) := by
            rw [sub_mul, mul_sub, sub_add_sub_cancel]
          rw [heq]
          exact (F d).add_mem ((F d).mul_mem_right _ h1) ((F d).mul_mem_left _ h2)
        have htot : (P - F₁ * F₂).coeff n =
            (P - (tower M).1.1.1 * (tower M).1.1.2).coeff n +
              ((tower M).1.1.1 * (tower M).1.1.2 - F₁ * F₂).coeff n := by
          simp only [coeff_sub]
          abel
        rw [htot]
        exact (F d).add_mem hM_rem hM_prod
      rw [hsep, Ideal.mem_bot, coeff_sub] at hmem
      exact hmem
    refine ⟨⟨F₁, F₂⟩, ⟨hF₁_monic, hF₂_monic, hP_eq, hF₁_bar, hF₂_bar⟩, ?_⟩
    rintro ⟨G₁, G₂⟩ ⟨hG₁, hG₂, hPG, hG₁b, hG₂b⟩
    obtain ⟨e1, e2⟩ :=
      hlufp P hP f₁ f₂ hf₁ hf₂ hcop hPbar G₁ G₂ F₁ F₂ hG₁ hG₂ hF₁_monic hF₂_monic
        hPG hP_eq hG₁b hG₂b hF₁_bar hF₂_bar
    exact Prod.ext e1 e2

/-- Dual of Theorem 2.7 for right Henselian pairs: if `(A, I)` is equipped with a filtration
`F : PairFiltration A I` such that `(A, I)` is `F`-commutative, `F`-separated, and `F`-complete,
with `[A, A] I_n ⊆ I_{n+1}` and `I_n^2 ⊆ I_{n+1}` for all `n`, then `(A, I)` is right Henselian. -/
theorem PairFiltration.isRightHenselianPair {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (F : PairFiltration A I) (hcomm : F.IsCommutative) (hsep : F.IsSeparated)
    (hcomp : F.IsComplete)
    (hmulComm : ∀ (n : ℕ) (a b : A), ∀ x ∈ F n, (a * b - b * a) * x ∈ F (n + 1))
    (hsq : ∀ (n : ℕ), ∀ x ∈ F n, ∀ y ∈ F n, x * y ∈ F (n + 1)) :
    IsRightHenselianPair A I := by
  let J : Ideal Aᵐᵒᵖ := I.toTwoSided.op.asIdeal
  let Fop : PairFiltration Aᵐᵒᵖ J :=
    { ideal := fun n ↦ (F n).toTwoSided.op.asIdeal
      isTwoSided := fun _ ↦ inferInstance
      zero_eq := by simp [J, F.zero_eq]
      antitone := fun m n hmn x hx ↦ by
        have hx' : unop x ∈ F n := by simpa using hx
        simpa using F.antitone hmn hx' }
  have hcomm_op : Fop.IsCommutative := by
    intro n a x hx
    have hx' : unop x ∈ F n := by simpa [Fop] using hx
    have hc : unop a * unop x - unop x * unop a ∈ F (n + 1) := hcomm n (unop a) (unop x) hx'
    have hc' : unop (a * x - x * a) ∈ F (n + 1) := by
      have heq : unop (a * x - x * a) = -(unop a * unop x - unop x * unop a) := by
        rw [unop_sub, unop_mul, unop_mul, neg_sub]
      rw [heq]
      exact (F (n + 1)).neg_mem hc
    simpa [Fop] using hc'
  have hsep_op : Fop.IsSeparated := by
    rw [PairFiltration.isSeparated_def, eq_bot_iff]
    intro x hx
    have hmem : unop x ∈ ⨅ n : ℕ, F n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      have hn : x ∈ Fop n := Ideal.mem_iInf.mp hx n
      simpa [Fop] using hn
    rw [hsep, Ideal.mem_bot] at hmem
    exact unop_injective hmem
  have hcomp_op : Fop.IsComplete := by
    intro u hu
    have hu' : F.IsCauchy (fun n ↦ unop (u n)) := by
      intro k
      obtain ⟨N, hN⟩ := hu k
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : u m - u n ∈ Fop k := hN m hm n hn
      simpa [Fop] using hmn
    obtain ⟨l, hl⟩ := hcomp _ hu'
    refine ⟨op l, fun k ↦ ?_⟩
    obtain ⟨N, hN⟩ := hl k
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : unop (u n) - l ∈ F k := hN n hn
    simpa [Fop] using hn'
  have hmulComm_op : ∀ (n : ℕ), ∀ x ∈ Fop n, ∀ a b : Aᵐᵒᵖ, x * (a * b - b * a) ∈ Fop (n + 1) := by
    intro n x hx a b
    have hx' : unop x ∈ F n := by simpa [Fop] using hx
    have hc : (unop b * unop a - unop a * unop b) * unop x ∈ F (n + 1) :=
      hmulComm n (unop b) (unop a) (unop x) hx'
    simpa [Fop] using hc
  have hsq_op : ∀ (n : ℕ), ∀ x ∈ Fop n, ∀ y ∈ Fop n, x * y ∈ Fop (n + 1) := by
    intro n x hx y hy
    have hx' : unop x ∈ F n := by simpa [Fop] using hx
    have hy' : unop y ∈ F n := by simpa [Fop] using hy
    simpa [Fop] using hsq n (unop y) hy' (unop x) hx'
  have hleft_op : IsLeftHenselianPair Aᵐᵒᵖ J :=
    Fop.isLeftHenselianPair hcomm_op hsep_op hcomp_op hmulComm_op hsq_op
  let e : (A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ J := quotientMulOppositeRingEquiv I
  refine ⟨fun a ha ↦
    (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := op a)).mp
      (hleft_op.1 (by simpa [J] using ha)),
    fun P hP f₁ f₂ hf₁ hf₂ hcop hPbar ↦ ?_⟩
  let P' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op P)
  let f₁' : (Aᵐᵒᵖ ⧸ J)[X] := (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map (e : _ →+* _)
  let f₂' : (Aᵐᵒᵖ ⧸ J)[X] := (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map (e : _ →+* _)
  have hP' : P'.Monic := monic_mulOppositeRingEquiv_iff.mpr hP
  have hf₁' : f₁'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₂).map _
  have hf₂' : f₂'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₁).map _
  have hcop' : IsLeftCoprime f₁' f₂' :=
    ((isLeftCoprime_map_ringEquiv_iff e).mpr (isRightCoprime_iff_mulOpposite.mp hcop)).symm
  have hPbar' : P'.map (Ideal.Quotient.mk J) = f₁' * f₂' := by
    dsimp [P', f₁', f₂']
    rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hPbar, op_mul, map_mul,
      Polynomial.map_mul]
  obtain ⟨⟨G₁', G₂'⟩, ⟨hG₁', hG₂', hPG', hG₁b', hG₂b'⟩, _⟩ :=
    hleft_op.2 P' hP' f₁' f₂' hf₁' hf₂' hcop' hPbar'
  let F₁ : A[X] := unop ((mulOppositeRingEquiv A).symm G₂')
  let F₂ : A[X] := unop ((mulOppositeRingEquiv A).symm G₁')
  have hF₁_op : mulOppositeRingEquiv A (op F₁) = G₂' := by simp [F₁]
  have hF₂_op : mulOppositeRingEquiv A (op F₂) = G₁' := by simp [F₂]
  have hF₁ : F₁.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF₁_op] using hG₂')
  have hF₂ : F₂.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF₂_op] using hG₁')
  have hPF : P = F₁ * F₂ := by
    apply op_injective
    apply (mulOppositeRingEquiv A).injective
    dsimp [P'] at hPG'
    rw [hPG', ← hF₁_op, ← hF₂_op, ← map_mul, ← op_mul]
  have hF₁b : F₁.map (Ideal.Quotient.mk I) = f₁ := by
    apply op_injective
    apply (mulOppositeRingEquiv (A ⧸ I)).injective
    apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
    rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₁_op, hG₂b']
  have hF₂b : F₂.map (Ideal.Quotient.mk I) = f₂ := by
    apply op_injective
    apply (mulOppositeRingEquiv (A ⧸ I)).injective
    apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
    rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₂_op, hG₁b']
  have hrufp : IsRightUFP A I :=
    (isRightUFP_iff_mulOpposite A I).mpr hleft_op.isLeftUFP
  refine ⟨⟨F₁, F₂⟩, ⟨hF₁, hF₂, hPF, hF₁b, hF₂b⟩, ?_⟩
  rintro ⟨Q₁, Q₂⟩ ⟨hQ₁, hQ₂, hPQ, hQ₁b, hQ₂b⟩
  obtain ⟨e1, e2⟩ :=
    hrufp P hP f₁ f₂ hf₁ hf₂ hcop hPbar Q₁ Q₂ F₁ F₂ hQ₁ hQ₂ hF₁ hF₂
      hPQ hPF hQ₁b hQ₂b hF₁b hF₂b
  exact Prod.ext e1 e2

end Theorem27

end Papers.arxiv_2101_08098
