module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09129.Construction

import Mathlib.Data.Finset.SymmDiff

/-!
# Intersectivity, Minimal Intersectivity, and Main Theorem

This module formalizes Sections 4 and 5 and Theorem 1 of Bhawesh Mishra, *"Minimally Intersective
Polynomials with Arbitrarily Many Quadratic Factors"* (`arXiv:2102.09129`). For any admissible
sequence $a_1, \dots, a_n$ ($n \ge 4$), it proves that $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is
intersective (Section 4) and that removing any single quadratic factor $(X^2 - a_r)$ yields a
non-intersective polynomial, establishing minimal intersectivity of $f_n(X)$ (Section 5) as well
as existence, infinitude, and positive asymptotic density for $a_n$ (Theorem 1).

## Main declarations

* `oddIndexSubset`, `oddIndexSubset_subset_Icc`, `odd_card_oddIndexSubset`,
  `AdmissiblePrefix.isSquare_prod_oddIndexSubset_nat`, `isSquare_prod_oddIndexSubset`: the
  odd-cardinality subset $T \subseteq \{1, \dots, n - 1\}$ with square product
  $\prod_{j \in T} a_j$.
* `quadraticProductIntersectiveCond_of_admissibleSequence`,
  `isIntersective_quadFactorNatPoly_of_admissible`: Section 4 proof that $f_n(X)$ is intersective.
* `not_isIntersective_erase_of_le_sub_three`, `not_isIntersective_erase_sub_two`,
  `not_isIntersective_erase_sub_one`, `AdmissiblePrefix.not_isIntersective_prefix`,
  `not_isIntersective_erase_last`: Section 5 proofs that removing $(X^2 - a_r)$ for
  $1 \le r \le n - 3$, $r = n - 2$, $r = n - 1$, or $r = n$ destroys intersectivity.
* `isMinimallyIntersective_quadFactorNatPoly_of_admissible`: minimal intersectivity of $f_n(X)$
  for every admissible sequence.
* `AdmissiblePrefix.update_last_admissibleSequence`, `theorem_one_existence`,
  `theorem_one_infinite`, `theorem_one_admissible_subset_hasPosAsymptoticDensity`: Theorem 1
  (existence, infinitude, and positive asymptotic natural density of admissible choices for
  $a_n$).

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2102_09129

open PaperLib

/-! ### Section 4: Intersectivity of $f_n(X)$ -/

/-- The odd-cardinality index subset $T \subseteq \{1, \dots, n - 1\}$ used in Section 4:
$\{1, \dots, n - 1\}$ if $n$ is even, and $\{1, \dots, n - 3, n - 1\}$ if $n$ is odd. -/
def oddIndexSubset (n : ℕ) : Finset ℕ :=
  if Even n then Finset.Icc 1 (n - 1) else insert (n - 1) (Finset.Icc 1 (n - 3))

/-- Definitional unfolding of `oddIndexSubset`. -/
theorem oddIndexSubset_def (n : ℕ) :
    oddIndexSubset n =
      if Even n then Finset.Icc 1 (n - 1) else insert (n - 1) (Finset.Icc 1 (n - 3)) := rfl

/-- For $n \ge 4$, `oddIndexSubset n` is contained in $\{1, \dots, n - 1\}$. -/
theorem oddIndexSubset_subset_Icc_pred {n : ℕ} (hn : 4 ≤ n) :
    oddIndexSubset n ⊆ Finset.Icc 1 (n - 1) := by
  dsimp only [oddIndexSubset]
  split_ifs with hev
  · exact Finset.Subset.refl _
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj ⊢
    omega

/-- For $n \ge 4$, `oddIndexSubset n` is contained in $\{1, \dots, n\}$. -/
theorem oddIndexSubset_subset_Icc {n : ℕ} (hn : 4 ≤ n) :
    oddIndexSubset n ⊆ Finset.Icc 1 n :=
  (oddIndexSubset_subset_Icc_pred hn).trans (Finset.Icc_subset_Icc_right (by omega))

/-- For $n \ge 4$, `oddIndexSubset n` has odd cardinality ($n - 1$ when $n$ is even and $n - 2$
when $n$ is odd). -/
theorem odd_card_oddIndexSubset {n : ℕ} (hn : 4 ≤ n) :
    Odd (oddIndexSubset n).card := by
  dsimp only [oddIndexSubset]
  split_ifs with hev
  · rw [Nat.card_Icc]
    rcases hev with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega
  · have hnot : n - 1 ∉ Finset.Icc 1 (n - 3) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]
    rcases Nat.not_even_iff_odd.mp hev with ⟨k, rfl⟩
    refine ⟨k - 1, ?_⟩
    omega

private lemma isSquare_sqfreeCore_mul_self (P : ℕ) :
    IsSquare (Nat.sqfreeCore P * P) := by
  refine ⟨Nat.sqfreeRoot P * Nat.sqfreeCore P, ?_⟩
  calc Nat.sqfreeCore P * P
    _ = Nat.sqfreeCore P * (Nat.sqfreeRoot P ^ 2 * Nat.sqfreeCore P) := by
        rw [Nat.sqfreeRoot_sq_mul_sqfreeCore]
    _ = (Nat.sqfreeRoot P * Nat.sqfreeCore P) * (Nat.sqfreeRoot P * Nat.sqfreeCore P) := by ring

/-- For any admissible prefix, $\prod_{j \in T} a_j$ is a square in $\mathbb{N}$ for
$T = \mathrm{oddIndexSubset}(n)$. -/
theorem AdmissiblePrefix.isSquare_prod_oddIndexSubset_nat {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    IsSquare (∏ j ∈ oddIndexSubset n, a j) := by
  have hn : 4 ≤ n := hpre.1
  have hpen : a (n - 1) =
      if Even n then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 2), a j)
      else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 3), a j) := hpre.2.2.2.2.2
  dsimp only [oddIndexSubset]
  split_ifs with hev
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)] at hpen
    have hmem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have herase : (Finset.Icc 1 (n - 1)).erase (n - 1) = Finset.Icc 1 (n - 2) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.mul_prod_erase (Finset.Icc 1 (n - 1)) a hmem, herase, hpen]
    exact isSquare_sqfreeCore_mul_self _
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)] at hpen
    have hnot : n - 1 ∉ Finset.Icc 1 (n - 3) := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.prod_insert hnot, hpen]
    exact isSquare_sqfreeCore_mul_self _

/-- For any admissible sequence, $\prod_{j \in T} a_j$ is a square in $\mathbb{Z}$ for
$T = \mathrm{oddIndexSubset}(n)$. -/
theorem isSquare_prod_oddIndexSubset {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    IsSquare (∏ j ∈ oddIndexSubset n, (a j : ℤ)) := by
  rcases hseq.1.isSquare_prod_oddIndexSubset_nat with ⟨r, hr⟩
  refine ⟨(r : ℤ), ?_⟩
  have hcast : ((∏ j ∈ oddIndexSubset n, a j : ℕ) : ℤ) = ((r * r : ℕ) : ℤ) :=
    congrArg Nat.cast hr
  simpa [Nat.cast_prod, Nat.cast_mul] using hcast

/-- If $m \in \mathbb{N}$ is square-free, then $(m : \mathbb{Z})$ is square-free in $\mathbb{Z}$. -/
theorem squarefree_natCast_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Squarefree (m : ℤ) := by
  intro d hdvd
  have hdvd_nat : d.natAbs * d.natAbs ∣ m := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hunit_nat : IsUnit d.natAbs := hm d.natAbs hdvd_nat
  have h1 : d.natAbs = 1 := Nat.isUnit_iff.mp hunit_nat
  rcases Int.natAbs_eq d with hpos | hneg
  · rw [hpos, h1]; exact isUnit_one
  · rw [hneg, h1]; exact isUnit_one.neg

/-- Congruence invariance of the Legendre symbol: if $p \mid x - y$ in $\mathbb{Z}$, then
$(x / p) = (y / p)$. -/
theorem legendreSym_congr_dvd_sub {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hdvd : (p : ℤ) ∣ x - y) :
    @legendreSym p ⟨hp⟩ x = @legendreSym p ⟨hp⟩ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (x : ZMod p) = (y : ZMod p) :=
    sub_eq_zero.mp (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mpr hdvd)
  rw [legendreSym, legendreSym, hmod]

/-- If a prime $p$ divides $m \in \mathbb{N}$, then $(m / p) = 0$. -/
theorem legendreSym_eq_zero_of_dvd {p : ℕ} (hp : p.Prime) {m : ℕ} (hdvd : p ∣ m) :
    @legendreSym p ⟨hp⟩ (m : ℤ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((m : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mpr (Int.natCast_dvd.mpr hdvd)
  exact (legendreSym.eq_zero_iff p (m : ℤ)).mpr h0

private lemma legendreSym_p₁_last_of_even {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) (hev : Even n) :
    @legendreSym p₁ ⟨hseq.1.2.1.1⟩ (a n : ℤ) = 1 := by
  obtain ⟨hp₁, _, _, _, _, _, _, hc₁, _, _, _⟩ := hseq.1.2.1
  have hdvd : (p₁ : ℤ) ∣ (a n : ℤ) - c₁ := by
    have h := hseq.2.2.2.1
    rwa [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hev).elim)] at h
  exact (legendreSym_congr_dvd_sub hp₁ hdvd).trans (hc₁ hp₁)

/-- For an admissible prefix with odd $n$, the entry $a_{n-2}$ satisfies $(a_{n-2} / p_1) = 1$. -/
theorem AdmissiblePrefix.legendreSym_p₁_penult_sub_one_of_not_even {n p₁ p₂ : ℕ}
    {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a)
    (hev : ¬ Even n) :
    @legendreSym p₁ ⟨hpre.2.1.1⟩ (a (n - 2) : ℤ) = 1 := by
  obtain ⟨hp₁, _, _, _, _, _, _, hc₁, _, _, _⟩ := hpre.2.1
  have hdvd : (p₁ : ℤ) ∣ (a (n - 2) : ℤ) - c₁ := by
    have h := hpre.2.2.2.2.1.2.1
    rwa [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)] at h
  exact (legendreSym_congr_dvd_sub hp₁ hdvd).trans (hc₁ hp₁)

private lemma legendreSym_p₂_last {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    @legendreSym p₂ ⟨hseq.1.2.1.2.2.1⟩ (a n : ℤ) = 1 := by
  obtain ⟨_, _, hp₂, _, _, _, _, _, _, _, hc₂⟩ := hseq.1.2.1
  exact (legendreSym_congr_dvd_sub hp₂ hseq.2.2.2.2.1).trans (hc₂ hp₂)

/-- Section 4 verification of Proposition 1: every admissible sequence satisfies
`QuadraticProductIntersectiveCond` on $\{1, \dots, n\}$. -/
theorem quadraticProductIntersectiveCond_of_admissibleSequence {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    QuadraticProductIntersectiveCond (Finset.Icc 1 n) (fun i ↦ (a i : ℤ)) := by
  have hn : 4 ≤ n := hseq.1.1
  have hp₁ : p₁.Prime := hseq.1.2.1.1
  have hp₂ : p₂.Prime := hseq.1.2.1.2.2.1
  rw [quadraticProductIntersectiveCond_iff]
  refine ⟨⟨oddIndexSubset n, oddIndexSubset_subset_Icc hn, odd_card_oddIndexSubset hn,
    isSquare_prod_oddIndexSubset hseq, ?_⟩, ?_⟩
  · intro j hj p hp hp2 hpaj
    have hj_pred : j ∈ Finset.Icc 1 (n - 1) := oddIndexSubset_subset_Icc_pred hn hj
    have hj_bounds := Finset.mem_Icc.mp hj_pred
    have hpaj_nat : p ∣ a j := Int.natCast_dvd.mp hpaj
    by_cases hpp₁ : p = p₁
    · subst hpp₁
      by_cases hev : Even n
      · refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, ?_⟩
        exact legendreSym_p₁_last_of_even hseq hev
      · have hj_ne : n - 2 ≠ j := by
          have hj_odd := hj
          dsimp only [oddIndexSubset] at hj_odd
          rw [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)] at hj_odd
          simp only [Finset.mem_insert, Finset.mem_Icc] at hj_odd
          omega
        refine ⟨n - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj_ne, ?_⟩
        exact hseq.1.legendreSym_p₁_penult_sub_one_of_not_even hev
    · by_cases hpp₂ : p = p₂
      · subst hpp₂
        refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, ?_⟩
        exact legendreSym_p₂_last hseq
      · refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, ?_⟩
        exact hseq.2.2.2.2.2.1 p hp hp2 hpp₁ hpp₂ ⟨j, hj_pred, hpaj_nat⟩ hp
  · obtain ⟨m, hm⟩ := hseq.2.2.1
    have han_ge2 : 2 ≤ a n := hseq.two_le_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    refine ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, m, ?_, by linarith⟩
    intro hm0
    rw [hm0] at hm
    omega

/-- **Section 4 Theorem**: for any admissible sequence $a_1, \dots, a_n$, the polynomial
$f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is intersective. -/
theorem isIntersective_quadFactorNatPoly_of_admissible {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    (quadFactorNatPoly n a).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  rw [quadFactorNatPoly_def, quadFactorPoly_def, isIntersective_prod_X_sq_sub_iff]
  · exact quadraticProductIntersectiveCond_of_admissibleSequence hseq
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  · intro i hi
    exact squarefree_natCast_of_squarefree (hseq.squarefree_of_mem_Icc hi)
  · intro i hi
    have h2 := hseq.two_le_of_mem_Icc hi
    omega

/-! ### Section 5: Minimal Intersectivity of $f_n(X)$ -/

private lemma not_isSquare_subprod_insert_last {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) {S : Finset ℕ}
    (hS : S ⊆ insert n (Finset.Icc 1 (n - 2))) (hSne : S.Nonempty) :
    ¬ IsSquare (∏ j ∈ S, a j) := by
  have hn : 4 ≤ n := hseq.1.1
  let b : ℕ → ℕ := fun i ↦ if i = n - 1 then a n else a i
  have hsq_b : ∀ i ∈ Finset.Icc 1 (n - 1), Squarefree (b i) := by
    intro i hi
    dsimp only [b]
    split_ifs with hin1
    · exact hseq.2.1
    · exact hseq.1.squarefree_of_mem_Icc hi
  have hgt_b : ∀ m ∈ Finset.Icc 1 (n - 1), ∀ T ⊆ Finset.Icc 1 m,
      Nat.sqfreeCore (∏ j ∈ T.erase m, b j) < b m := by
    intro m hm T hT
    have hm_bounds := Finset.mem_Icc.mp hm
    rcases lt_or_eq_of_le hm_bounds.2 with hm_lt | rfl
    · have hbm : b m = a m := ite_eq_right_iff.mpr (fun h ↦ by omega)
      have hprod_eq : (∏ j ∈ T.erase m, b j) = ∏ j ∈ T.erase m, a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
        exact ite_eq_right_iff.mpr (fun h ↦ by omega)
      rw [hbm, hprod_eq]
      rcases eq_or_lt_of_le hm_bounds.1 with rfl | hm2
      · have herase : T.erase 1 = ∅ := by
          ext j
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hj1, hjT⟩
            have hj_b := Finset.mem_Icc.mp (hT hjT)
            omega
          · simp
        rw [herase, Finset.prod_empty, Nat.sqfreeCore_one]
        have h2 := hseq.1.two_le_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        omega
      · rcases lt_or_eq_of_le (by omega : m ≤ n - 2) with hm_mid | rfl
        · exact (hseq.1.2.2.2.1 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.2 T hT
        · exact hseq.1.2.2.2.2.1.2.2.2 T hT
    · have hbm : b (n - 1) = a n := ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
      have hprod_eq : (∏ j ∈ T.erase (n - 1), b j) = ∏ j ∈ T.erase (n - 1), a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne := (Finset.mem_erase.mp hj).1
        exact ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim)
      rw [hbm, hprod_eq]
      exact hseq.2.2.2.2.2.2 (T.erase (n - 1)) ((Finset.erase_subset _ _).trans hT)
  let σ : ℕ → ℕ := fun j ↦ if j = n then n - 1 else j
  let S' : Finset ℕ := S.image σ
  have hS'_sub : S' ⊆ Finset.Icc 1 (n - 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hjS, rfl⟩
    have hj := hS hjS
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj
    dsimp only [σ]
    split_ifs with hjn <;> simp only [Finset.mem_Icc] <;> omega
  have hS'_ne : S'.Nonempty := hSne.image σ
  have hinj_σ : Set.InjOn σ S := by
    intro j₁ hj₁ j₂ hj₂ hσ
    have hj₁' := hS hj₁
    have hj₂' := hS hj₂
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj₁' hj₂'
    dsimp only [σ] at hσ
    split_ifs at hσ with h1 h2 h2 <;> omega
  have hprod_S' : (∏ k ∈ S', b k) = ∏ j ∈ S, a j := by
    dsimp only [S']
    rw [Finset.prod_image hinj_σ]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' := hS hj
    simp only [Finset.mem_insert, Finset.mem_Icc] at hj'
    dsimp only [σ, b]
    split_ifs with hjn h2
    · rw [hjn]
    · omega
    · omega
    · rfl
  rw [← hprod_S']
  exact not_isSquare_subprod_of_gt_sqfreeCore b hsq_b hgt_b hS'_sub hS'_ne

/-- If two finite sets of positive integers have equal square-free cores of their products, then
the product over their symmetric difference is a square. -/
theorem isSquare_symmDiff_prod_of_sqfreeCore_eq {T' U : Finset ℕ} {a : ℕ → ℕ}
    (ha_pos : ∀ j ∈ T' ∪ U, 0 < a j)
    (hcore : Nat.sqfreeCore (∏ j ∈ T', a j) = Nat.sqfreeCore (∏ j ∈ U, a j)) :
    IsSquare (∏ j ∈ symmDiff T' U, a j) := by
  classical
  set P₁ : ℕ := ∏ j ∈ T', a j
  set P₂ : ℕ := ∏ j ∈ U, a j
  have hP₁P₂_sq : IsSquare (P₁ * P₂) := by
    refine ⟨Nat.sqfreeRoot P₁ * Nat.sqfreeRoot P₂ * Nat.sqfreeCore P₁, ?_⟩
    calc P₁ * P₂
      _ = (Nat.sqfreeRoot P₁ ^ 2 * Nat.sqfreeCore P₁) *
            (Nat.sqfreeRoot P₂ ^ 2 * Nat.sqfreeCore P₂) := by
          rw [Nat.sqfreeRoot_sq_mul_sqfreeCore, Nat.sqfreeRoot_sq_mul_sqfreeCore]
      _ = (Nat.sqfreeRoot P₁ ^ 2 * Nat.sqfreeCore P₁) *
            (Nat.sqfreeRoot P₂ ^ 2 * Nat.sqfreeCore P₁) := by
          rw [← hcore]
      _ = (Nat.sqfreeRoot P₁ * Nat.sqfreeRoot P₂ * Nat.sqfreeCore P₁) *
            (Nat.sqfreeRoot P₁ * Nat.sqfreeRoot P₂ * Nat.sqfreeCore P₁) := by ring
  have hP₁_split : P₁ = (∏ j ∈ T' \ U, a j) * (∏ j ∈ T' ∩ U, a j) := by
    dsimp only [P₁]
    rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T') (s₂ := U)),
      Finset.sdiff_inter_self_left]
  have hP₂_split : P₂ = (∏ j ∈ U \ T', a j) * (∏ j ∈ T' ∩ U, a j) := by
    dsimp only [P₂]
    have hcomm : T' ∩ U = U ∩ T' := Finset.inter_comm T' U
    rw [hcomm, ← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := U) (s₂ := T')),
      Finset.sdiff_inter_self_left]
  have hdisj_sdiff : Disjoint (T' \ U) (U \ T') :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hsymm_split : (∏ j ∈ symmDiff T' U, a j) =
      (∏ j ∈ T' \ U, a j) * (∏ j ∈ U \ T', a j) := by
    rw [Finset.symmDiff_def, Finset.prod_union hdisj_sdiff]
  set D : ℕ := ∏ j ∈ T' ∩ U, a j
  have hD_pos : 0 < D := Finset.prod_pos fun j hj ↦
    ha_pos j (Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hj))
  have hmul_eq : P₁ * P₂ = (∏ j ∈ symmDiff T' U, a j) * D ^ 2 := by
    rw [hP₁_split, hP₂_split, hsymm_split]
    dsimp only [D]
    ring
  rcases hP₁P₂_sq with ⟨y, hy⟩
  rw [hmul_eq, ← sq] at hy
  have hD_dvd_y : D ∣ y := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hy]
    exact dvd_mul_left (D ^ 2) _
  rcases hD_dvd_y with ⟨z, rfl⟩
  refine ⟨z, ?_⟩
  have hD2_pos : 0 < D ^ 2 := pow_pos hD_pos 2
  apply Nat.eq_of_mul_eq_mul_left hD2_pos
  calc D ^ 2 * (∏ j ∈ symmDiff T' U, a j)
    _ = (∏ j ∈ symmDiff T' U, a j) * D ^ 2 := mul_comm _ _
    _ = (D * z) ^ 2 := hy
    _ = D ^ 2 * (z * z) := by ring

private lemma not_isIntersective_erase_of_mem_oddIndexBase {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) {r : ℕ}
    (hrU : r ∈ if Even n then Finset.Icc 1 (n - 2) else Finset.Icc 1 (n - 3)) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase r,
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  let U : Finset ℕ := if Even n then Finset.Icc 1 (n - 2) else Finset.Icc 1 (n - 3)
  have hU_sub : U ⊆ Finset.Icc 1 (n - 2) := by
    dsimp only [U]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.Icc_subset_Icc_right (by omega)
  have hr_bounds := Finset.mem_Icc.mp (hU_sub hrU)
  have hr_mem_Icc : r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr_bounds.1, by omega⟩
  let s : Finset ℕ := (Finset.Icc 1 n).erase r
  have hs_sub : s ⊆ Finset.Icc 1 n := Finset.erase_subset r _
  have hs_ne : s.Nonempty := by
    refine Finset.card_pos.mp ?_
    dsimp only [s]
    rw [Finset.card_erase_of_mem hr_mem_Icc, Nat.card_Icc]
    omega
  rw [isIntersective_prod_X_sq_sub_iff s hs_ne (fun i ↦ (a i : ℤ))
    (fun i hi ↦ squarefree_natCast_of_squarefree (hseq.squarefree_of_mem_Icc (hs_sub hi)))
    (fun i hi ↦ by have := hseq.two_le_of_mem_Icc (hs_sub hi); omega)]
  rintro ⟨⟨T, hTs, hTodd, hTsq_int, _⟩, _⟩
  have hT_ne : T.Nonempty := Finset.card_pos.mp hTodd.pos
  have hT_sq : IsSquare (∏ j ∈ T, a j) := by
    rcases hTsq_int with ⟨z, hz⟩
    refine ⟨z.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hz
    rw [Int.natAbs_mul] at habs
    have hprod_abs : (∏ j ∈ T, (a j : ℤ)).natAbs = ∏ j ∈ T, a j := by
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    rwa [hprod_abs] at habs
  have hT_Icc : T ⊆ Finset.Icc 1 n := hTs.trans hs_sub
  have hn1_mem_T : n - 1 ∈ T := by
    by_contra hn1_not
    have hT_sub_ins : T ⊆ insert n (Finset.Icc 1 (n - 2)) := by
      intro j hj
      have hj_b := Finset.mem_Icc.mp (hT_Icc hj)
      have hj_ne : j ≠ n - 1 := fun h ↦ hn1_not (h ▸ hj)
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    exact not_isSquare_subprod_insert_last hseq hT_sub_ins hT_ne hT_sq
  have hn_not_T : n ∉ T := by
    intro hn_mem
    have hall := (prod_isSquare_iff_forall_eq_sqfreeCore T a
      (fun i hi ↦ hseq.squarefree_of_mem_Icc (hT_Icc hi))).mp hT_sq
    have heq_n := hall n hn_mem
    have herase_sub : T.erase n ⊆ Finset.Icc 1 (n - 1) := by
      intro j hj
      have hj_ne := (Finset.mem_erase.mp hj).1
      have hj_b := Finset.mem_Icc.mp (hT_Icc (Finset.mem_of_mem_erase hj))
      exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
    have hlt_n := hseq.2.2.2.2.2.2 (T.erase n) herase_sub
    omega
  let T' : Finset ℕ := T.erase (n - 1)
  have hT'_sub : T' ⊆ Finset.Icc 1 (n - 2) := by
    intro j hj
    have hj_ne := (Finset.mem_erase.mp hj).1
    have hj_T := Finset.mem_of_mem_erase hj
    have hj_b := Finset.mem_Icc.mp (hT_Icc hj_T)
    have hj_nen : j ≠ n := fun h ↦ hn_not_T (h ▸ hj_T)
    exact Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩
  have hr_not_T' : r ∉ T' := fun hr ↦
    (Finset.mem_erase.mp (hTs (Finset.mem_of_mem_erase hr))).1 rfl
  have hall := (prod_isSquare_iff_forall_eq_sqfreeCore T a
    (fun i hi ↦ hseq.squarefree_of_mem_Icc (hT_Icc hi))).mp hT_sq
  have hU_eq : a (n - 1) = Nat.sqfreeCore (∏ j ∈ U, a j) := by
    have hpen := hseq.1.2.2.2.2.2
    dsimp only [U]
    split_ifs at hpen ⊢ <;> exact hpen
  have hcore_eq : Nat.sqfreeCore (∏ j ∈ T', a j) = Nat.sqfreeCore (∏ j ∈ U, a j) :=
    (hall (n - 1) hn1_mem_T).symm.trans hU_eq
  have hsymm_sq : IsSquare (∏ j ∈ symmDiff T' U, a j) := by
    refine isSquare_symmDiff_prod_of_sqfreeCore_eq (fun j hj ↦ ?_) hcore_eq
    have hj_Icc : j ∈ Finset.Icc 1 n := by
      rcases Finset.mem_union.mp hj with hjT | hjU
      · exact Finset.Icc_subset_Icc_right (by omega) (hT'_sub hjT)
      · exact Finset.Icc_subset_Icc_right (by omega) (hU_sub hjU)
    exact Nat.pos_of_ne_zero (hseq.squarefree_of_mem_Icc hj_Icc).ne_zero
  have hsymm_sub : symmDiff T' U ⊆ insert n (Finset.Icc 1 (n - 2)) := by
    intro j hj
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_symmDiff.mp hj with ⟨hjT, _⟩ | ⟨hjU, _⟩
    · exact hT'_sub hjT
    · exact hU_sub hjU
  have hsymm_ne : (symmDiff T' U).Nonempty :=
    ⟨r, Finset.mem_symmDiff.mpr (Or.inr ⟨hrU, hr_not_T'⟩)⟩
  exact not_isSquare_subprod_insert_last hseq hsymm_sub hsymm_ne hsymm_sq

/-- If $s$ is nonempty, every $a_i$ ($i \in s$) is square-free, and $(a_i / p) \neq 1$ for some
prime $p$ and all $i \in s$, then $\prod_{i \in s} (X^2 - a_i)$ is not intersective. -/
theorem not_isIntersective_prod_X_sq_sub_of_legendreSym_ne_one
    {s : Finset ℕ} (hs : s.Nonempty) {a : ℕ → ℕ}
    (hsq : ∀ i ∈ s, Squarefree (a i))
    {p : ℕ} (hp : p.Prime)
    (hleg : ∀ i ∈ s, @legendreSym p ⟨hp⟩ (a i : ℤ) ≠ 1) :
    ¬ (∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  refine Polynomial.not_isIntersective_of_not_isModSolvable
    ⟨p ^ (2 * s.card), Nat.one_le_pow _ _ hp.pos, fun x hdvd ↦ ?_⟩
  rw [Polynomial.eval_prod] at hdvd
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    at hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hnot2 : ∀ i ∈ s, ∀ y : ℤ, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ y ^ 2 - (a i : ℤ)) :=
    fun i hi y ↦ not_dvd_sq_sub_sq_of_legendreSym_ne_one
      (squarefree_natCast_of_squarefree (hsq i hi)) (hleg i hi) y
  exact not_dvd_prod_sq_sub_pow s hs hp (fun i ↦ (a i : ℤ)) hnot2 x hdvd

/-- **Section 5 (Case 1, $1 \le r \le n - 3$)**: removing $(X^2 - a_r)$ from $f_n(X)$ yields a
non-intersective polynomial. -/
theorem not_isIntersective_erase_of_le_sub_three {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (n - 3)) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase r,
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  have hr_b := Finset.mem_Icc.mp hr
  have hrU : r ∈ if Even n then Finset.Icc 1 (n - 2) else Finset.Icc 1 (n - 3) := by
    split_ifs
    · exact Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩
    · exact hr
  exact not_isIntersective_erase_of_mem_oddIndexBase hseq hrU

/-- **Section 5 (Case 2, $r = n - 2$)**: removing $(X^2 - a_{n-2})$ from $f_n(X)$ yields a
non-intersective polynomial. -/
theorem not_isIntersective_erase_sub_two {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase (n - 2),
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  by_cases hev : Even n
  · have hrU : n - 2 ∈ if Even n then Finset.Icc 1 (n - 2) else Finset.Icc 1 (n - 3) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)]
      exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact not_isIntersective_erase_of_mem_oddIndexBase hseq hrU
  · let s : Finset ℕ := (Finset.Icc 1 n).erase (n - 2)
    have hs_ne : s.Nonempty :=
      ⟨1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    obtain ⟨hp₁, _, _, _, _, _, hb₁_leg, _, _, _, _⟩ := hseq.1.2.1
    refine not_isIntersective_prod_X_sq_sub_of_legendreSym_ne_one hs_ne
      (fun i hi ↦ hseq.squarefree_of_mem_Icc (Finset.mem_of_mem_erase hi)) hp₁ ?_
    intro i hi
    have hi_ne := (Finset.mem_erase.mp hi).1
    have hi_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
    rcases eq_or_lt_of_le hi_b.1 with hi1 | hi2
    · rw [← hi1, legendreSym_eq_zero_of_dvd hp₁ hseq.1.p₁_dvd_one]
      norm_num
    · rcases lt_or_eq_of_le hi_b.2 with hi_lt_n | hi_eq_n
      · rcases lt_or_eq_of_le (by omega : i ≤ n - 1) with hi_lt_pen | hi_eq_pen
        · have hdvd : (p₁ : ℤ) ∣ (a i : ℤ) - b₁ :=
            (hseq.1.2.2.2.1 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
          rw [legendreSym_congr_dvd_sub hp₁ hdvd]
          exact hb₁_leg hp₁
        · rw [hi_eq_pen, legendreSym_eq_zero_of_dvd hp₁ hseq.1.p₁_dvd_penult]
          norm_num
      · have hdvd : (p₁ : ℤ) ∣ (a n : ℤ) - b₁ := by
          have h := hseq.2.2.2.1
          rwa [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)] at h
        rw [hi_eq_n, legendreSym_congr_dvd_sub hp₁ hdvd]
        exact hb₁_leg hp₁

/-- **Section 5 (Case 3, $r = n - 1$)**: removing $(X^2 - a_{n-1})$ from $f_n(X)$ yields a
non-intersective polynomial. -/
theorem not_isIntersective_erase_sub_one {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase (n - 1),
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  let s : Finset ℕ := (Finset.Icc 1 n).erase (n - 1)
  have hs_sub : s ⊆ Finset.Icc 1 n := Finset.erase_subset _ _
  have hs_ne : s.Nonempty := by
    refine Finset.card_pos.mp ?_
    dsimp only [s]
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]
    omega
  rw [isIntersective_prod_X_sq_sub_iff s hs_ne (fun i ↦ (a i : ℤ))
    (fun i hi ↦ squarefree_natCast_of_squarefree (hseq.squarefree_of_mem_Icc (hs_sub hi)))
    (fun i hi ↦ by have := hseq.two_le_of_mem_Icc (hs_sub hi); omega)]
  rintro ⟨⟨T, hTs, hTodd, hTsq_int, _⟩, _⟩
  have hT_ne : T.Nonempty := Finset.card_pos.mp hTodd.pos
  have hT_sq : IsSquare (∏ j ∈ T, a j) := by
    rcases hTsq_int with ⟨z, hz⟩
    refine ⟨z.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hz
    rw [Int.natAbs_mul] at habs
    have hprod_abs : (∏ j ∈ T, (a j : ℤ)).natAbs = ∏ j ∈ T, a j := by
      rw [← Nat.cast_prod, Int.natAbs_natCast]
    rwa [hprod_abs] at habs
  have hT_ins : T ⊆ insert n (Finset.Icc 1 (n - 2)) := by
    intro j hj
    have hj_e := hTs hj
    have hj_ne := (Finset.mem_erase.mp hj_e).1
    have hj_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj_e)
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  exact not_isSquare_subprod_insert_last hseq hT_ins hT_ne hT_sq

/-- For any admissible prefix $a_1, \dots, a_{n-1}$, the prefix product
$\prod_{i=1}^{n-1} (X^2 - a_i)$ is not intersective. -/
theorem AdmissiblePrefix.not_isIntersective_prefix {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ¬ (∏ i ∈ Finset.Icc 1 (n - 1),
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hpre.1
  let s : Finset ℕ := Finset.Icc 1 (n - 1)
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hsq_s : ∀ i ∈ s, Squarefree (a i) := fun _ hi ↦ hpre.squarefree_of_mem_Icc hi
  obtain ⟨hp₁, _, hp₂, _, _, _, hb₁_leg, _, _, hb₂_leg, _⟩ := hpre.2.1
  by_cases hev : Even n
  · refine not_isIntersective_prod_X_sq_sub_of_legendreSym_ne_one hs_ne hsq_s hp₁ ?_
    intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    rcases eq_or_lt_of_le hi_b.1 with hi1 | hi2
    · rw [← hi1, legendreSym_eq_zero_of_dvd hp₁ hpre.p₁_dvd_one]
      norm_num
    · rcases lt_or_eq_of_le hi_b.2 with hi_lt_pen | hi_eq_pen
      · rcases lt_or_eq_of_le (by omega : i ≤ n - 2) with hi_mid | hi_eq_n2
        · have hdvd : (p₁ : ℤ) ∣ (a i : ℤ) - b₁ :=
            (hpre.2.2.2.1 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
          rw [legendreSym_congr_dvd_sub hp₁ hdvd]
          exact hb₁_leg hp₁
        · have hdvd : (p₁ : ℤ) ∣ (a (n - 2) : ℤ) - b₁ := by
            have h := hpre.2.2.2.2.1.2.1
            rwa [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)] at h
          rw [hi_eq_n2, legendreSym_congr_dvd_sub hp₁ hdvd]
          exact hb₁_leg hp₁
      · rw [hi_eq_pen, legendreSym_eq_zero_of_dvd hp₁ hpre.p₁_dvd_penult]
        norm_num
  · refine not_isIntersective_prod_X_sq_sub_of_legendreSym_ne_one hs_ne hsq_s hp₂ ?_
    intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    rcases eq_or_lt_of_le hi_b.1 with hi1 | hi2
    · rw [← hi1, legendreSym_eq_zero_of_dvd hp₂ hpre.p₂_dvd_one]
      norm_num
    · rcases lt_or_eq_of_le hi_b.2 with hi_lt_pen | hi_eq_pen
      · rcases lt_or_eq_of_le (by omega : i ≤ n - 2) with hi_mid | hi_eq_n2
        · have hdvd : (p₂ : ℤ) ∣ (a i : ℤ) - b₂ :=
            (hpre.2.2.2.1 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.1
          rw [legendreSym_congr_dvd_sub hp₂ hdvd]
          exact hb₂_leg hp₂
        · have hdvd : (p₂ : ℤ) ∣ (a (n - 2) : ℤ) - b₂ := hpre.2.2.2.2.1.2.2.1
          rw [hi_eq_n2, legendreSym_congr_dvd_sub hp₂ hdvd]
          exact hb₂_leg hp₂
      · rw [hi_eq_pen, legendreSym_eq_zero_of_dvd hp₂ hpre.p₂_dvd_penult]
        norm_num

/-- **Section 5 (Case 4, $r = n$)**: removing $(X^2 - a_n)$ from $f_n(X)$ yields a non-intersective
polynomial. -/
theorem not_isIntersective_erase_last {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ¬ (∏ i ∈ (Finset.Icc 1 n).erase n,
        (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).IsIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  have herase : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [herase]
  exact hseq.1.not_isIntersective_prefix

/-- If no factor $X^2 - a_i$ ($i \in s$) has a rational root, then neither does their product
$\prod_{i \in s} (X^2 - a_i)$. -/
theorem not_hasRationalRoot_prod_X_sq_sub {s : Finset ℕ} {a : ℕ → ℕ}
    (hno : ∀ i ∈ s, ¬ (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ)).HasRationalRoot) :
    ¬ (∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))).HasRationalRoot := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Polynomial.hasRationalRoot_iff]
    rintro ⟨q, hq⟩
    simp at hq
  | insert i s' hi ih =>
    rw [Finset.prod_insert hi, Polynomial.hasRationalRoot_mul_iff]
    rintro (h1 | h2)
    · exact hno i (Finset.mem_insert_self i s') h1
    · exact ih (fun j hj ↦ hno j (Finset.mem_insert_of_mem hj)) h2

/-- **Section 5 Theorem**: for every admissible sequence $a_1, \dots, a_n$ ($n \ge 4$), the
polynomial $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is minimally intersective. -/
theorem isMinimallyIntersective_quadFactorNatPoly_of_admissible {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    (quadFactorNatPoly n a).IsMinimallyIntersective := by
  have hn : 4 ≤ n := hseq.1.1
  have hint := isIntersective_quadFactorNatPoly_of_admissible hseq
  rw [quadFactorNatPoly_def, quadFactorPoly_def] at hint ⊢
  let s : Finset ℕ := Finset.Icc 1 n
  let g : ℕ → Polynomial ℤ := fun i ↦ Polynomial.X ^ 2 - Polynomial.C (a i : ℤ)
  have hmonic : ∀ i ∈ s, (g i).Monic := fun i _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hprim : (∏ i ∈ s, g i).IsPrimitive := (Polynomial.monic_prod_of_monic s g hmonic).isPrimitive
  have hno_rat_i : ∀ i ∈ s, ¬ (g i).HasRationalRoot := by
    intro i hi
    dsimp only [g]
    rw [Polynomial.hasRationalRoot_X_sq_sub_iff]
    rintro ⟨z, hz⟩
    have hsq_nat : IsSquare (a i) := by
      refine ⟨z.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hz
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at habs
    rcases hsq_nat with ⟨r, hr⟩
    have hunit : IsUnit r := hseq.squarefree_of_mem_Icc hi r (dvd_of_eq hr.symm)
    have hr1 : r = 1 := Nat.isUnit_iff.mp hunit
    have h2 := hseq.two_le_of_mem_Icc hi
    rw [hr, hr1, mul_one] at h2
    omega
  have hirr : ∀ i ∈ s, Irreducible ((g i).map (Int.castRingHom ℚ)) := by
    intro i hi
    have hdeg2 : (g i).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (a := (a i : ℤ))
    exact Polynomial.irreducible_map_rat_of_natDegree_le_three_of_not_hasRationalRoot
      (by omega) (by omega) (hno_rat_i i hi)
  rw [Polynomial.isMinimallyIntersective_prod_iff s g hprim hirr]
  refine ⟨hint, not_hasRationalRoot_prod_X_sq_sub hno_rat_i, ?_⟩
  intro r hr
  have hr_b := Finset.mem_Icc.mp hr
  by_cases hr_le : r ≤ n - 3
  · exact not_isIntersective_erase_of_le_sub_three hseq (Finset.mem_Icc.mpr ⟨hr_b.1, hr_le⟩)
  · by_cases hr_n2 : r = n - 2
    · subst hr_n2
      exact not_isIntersective_erase_sub_two hseq
    · by_cases hr_n1 : r = n - 1
      · subst hr_n1
        exact not_isIntersective_erase_sub_one hseq
      · have hr_n : r = n := by omega
        subst hr_n
        exact not_isIntersective_erase_last hseq

/-! ### Theorem 1: Existence, Infinitude, and Positive Asymptotic Density -/

/-- Updating the $n$-th entry of an admissible prefix $a_1, \dots, a_{n-1}$ by any admissible
final term $a_n$ produces a full admissible sequence. -/
theorem AdmissiblePrefix.update_last_admissibleSequence {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {aₙ : ℕ}
    (hlast : AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ) :
    AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ (Function.update a n aₙ) := by
  obtain ⟨hn, hbase, ha1, hmid, hpen, hlast_pre⟩ := hpre
  refine ⟨⟨hn, hbase, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.update_of_ne (by omega), ha1]
  · intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    rw [Function.update_of_ne (by omega)]
    obtain ⟨hsq_i, hp1_i, hp2_i, hgt_i⟩ := hmid i hi
    refine ⟨hsq_i, hp1_i, hp2_i, fun T hT ↦ ?_⟩
    have hprod_eq : (∏ j ∈ T.erase i, Function.update a n aₙ j) = ∏ j ∈ T.erase i, a j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ i := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
      exact Function.update_of_ne (by omega) _ _
    rw [hprod_eq]
    exact hgt_i T hT
  · rw [Function.update_of_ne (by omega)]
    obtain ⟨hsq_p, hp1_p, hp2_p, hgt_p⟩ := hpen
    refine ⟨hsq_p, hp1_p, hp2_p, fun T hT ↦ ?_⟩
    have hprod_eq :
        (∏ j ∈ T.erase (n - 2), Function.update a n aₙ j) = ∏ j ∈ T.erase (n - 2), a j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
      exact Function.update_of_ne (by omega) _ _
    rw [hprod_eq]
    exact hgt_p T hT
  · rw [Function.update_of_ne (by omega), hlast_pre]
    split_ifs with hev
    · congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp hj).2
      exact (Function.update_of_ne (show j ≠ n by omega) aₙ a).symm
    · congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - 3 := (Finset.mem_Icc.mp hj).2
      exact (Function.update_of_ne (show j ≠ n by omega) aₙ a).symm
  · rw [Function.update_self]
    obtain ⟨hsq, h8, hp₁_a, hp₂_a, hleg_all, hgt_all⟩ := hlast
    refine ⟨hsq, h8, hp₁_a, hp₂_a, fun q hq hq2 hqp₁ hqp₂ ⟨i, hi, hqi⟩ hq' ↦ ?_, fun T hT ↦ ?_⟩
    · have hi_b := Finset.mem_Icc.mp hi
      rw [Function.update_of_ne (by omega)] at hqi
      exact hleg_all q hq hq2 hqp₁ hqp₂ ⟨i, hi, hqi⟩ hq'
    · have hprod_eq : (∏ j ∈ T, Function.update a n aₙ j) = ∏ j ∈ T, a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (hT hj)).2
        exact Function.update_of_ne (by omega) _ _
      rw [hprod_eq]
      exact hgt_all T hT

/-- **Theorem 1 (existence)**: for every $n \ge 4$, there exist pairwise distinct square-free
natural numbers $a_1, \dots, a_n \ge 2$ such that $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is
minimally intersective. -/
theorem theorem_one_existence {n : ℕ} (hn : 4 ≤ n) :
    ∃ a : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 n, Squarefree (a i) ∧ 2 ≤ a i) ∧
      Set.InjOn a (Finset.Icc 1 n) ∧
      (quadFactorNatPoly n a).IsMinimallyIntersective := by
  obtain ⟨p₁, p₂, b₁, c₁, b₂, c₂, a, hseq⟩ := exists_admissibleSequence hn
  exact ⟨a, fun i hi ↦ ⟨hseq.squarefree_of_mem_Icc hi, hseq.two_le_of_mem_Icc hi⟩,
    hseq.injOn_Icc, isMinimallyIntersective_quadFactorNatPoly_of_admissible hseq⟩

/-- **Theorem 1 (infinitude)**: for every $n \ge 4$, there exist infinitely many distinct minimally
intersective polynomials of the form $f(X) = \prod_{i=1}^n (X^2 - a_i)$ with pairwise distinct
square-free natural numbers $a_1, \dots, a_n \ge 2$. -/
theorem theorem_one_infinite {n : ℕ} (hn : 4 ≤ n) :
    {f : Polynomial ℤ | ∃ a : ℕ → ℕ,
      (∀ i ∈ Finset.Icc 1 n, Squarefree (a i) ∧ 2 ≤ a i) ∧
      Set.InjOn a (Finset.Icc 1 n) ∧
      f = quadFactorNatPoly n a ∧
      f.IsMinimallyIntersective}.Infinite := by
  obtain ⟨p₁, p₂, b₁, c₁, b₂, c₂, hbase⟩ := exists_admissibleBaseParams
  obtain ⟨a, hpre⟩ := exists_admissiblePrefix hn hbase
  obtain ⟨δ, hδ_pos, hdens⟩ := admissibleLastTerm_hasPosAsymptoticDensity hpre
  have hinf_last : {aₙ : ℕ | AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ}.Infinite :=
    hdens.infinite_of_pos hδ_pos
  let g : ℕ → Polynomial ℤ := fun aₙ ↦ quadFactorNatPoly n (Function.update a n aₙ)
  let P : Polynomial ℤ :=
    ∏ i ∈ Finset.Icc 1 (n - 1), (Polynomial.X ^ 2 - Polynomial.C (a i : ℤ))
  have herase : (Finset.Icc 1 n).erase n = Finset.Icc 1 (n - 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hg_eq : ∀ z : ℕ, g z = (Polynomial.X ^ 2 - Polynomial.C (z : ℤ)) * P := by
    intro z
    dsimp only [g, P]
    rw [quadFactorNatPoly_def, quadFactorPoly_def,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
      Function.update_self, herase]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le := (Finset.mem_Icc.mp hi).2
    rw [Function.update_of_ne (by omega)]
  have hP_ne0 : P ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _
      (fun _ _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero)).ne_zero
  have hg_inj : Function.Injective g := by
    intro x y hxy
    rw [hg_eq x, hg_eq y] at hxy
    have hfac : Polynomial.X ^ 2 - Polynomial.C (x : ℤ) =
        Polynomial.X ^ 2 - Polynomial.C (y : ℤ) :=
      mul_right_cancel₀ hP_ne0 hxy
    have heval0 := congrArg (Polynomial.eval 0) hfac
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow two_ne_zero, zero_sub, neg_inj] at heval0
    exact Nat.cast_inj.mp heval0
  have hsub : g '' {aₙ : ℕ | AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ} ⊆
      {f : Polynomial ℤ | ∃ a' : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 n, Squarefree (a' i) ∧ 2 ≤ a' i) ∧
        Set.InjOn a' (Finset.Icc 1 n) ∧
        f = quadFactorNatPoly n a' ∧
        f.IsMinimallyIntersective} := by
    rintro f ⟨aₙ, haₙ, rfl⟩
    have hseq := hpre.update_last_admissibleSequence haₙ
    exact ⟨Function.update a n aₙ,
      fun i hi ↦ ⟨hseq.squarefree_of_mem_Icc hi, hseq.two_le_of_mem_Icc hi⟩,
      hseq.injOn_Icc, rfl, isMinimallyIntersective_quadFactorNatPoly_of_admissible hseq⟩
  exact (hinf_last.image hg_inj.injOn).mono hsub

/-- **Theorem 1 (positive asymptotic density of admissible subset)**: given any admissible prefix
$a_1, \dots, a_{n-1}$, the set of natural numbers $a_n$ for which
$f_n(X) = \prod_{i=1}^n (X^2 - a_i)$ is minimally intersective contains a subset of strictly
positive asymptotic natural density. -/
theorem theorem_one_admissible_subset_hasPosAsymptoticDensity {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    {a : ℕ → ℕ} (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ∃ S : Set ℕ,
      S ⊆ {aₙ : ℕ | (quadFactorNatPoly n (Function.update a n aₙ)).IsMinimallyIntersective} ∧
      ∃ δ > 0, ProbabilityTheory.HasAsymptoticDensity S δ := by
  refine ⟨{aₙ : ℕ | AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ}, fun aₙ haₙ ↦ ?_,
    admissibleLastTerm_hasPosAsymptoticDensity hpre⟩
  exact isMinimallyIntersective_quadFactorNatPoly_of_admissible
    (hpre.update_last_admissibleSequence haₙ)

end Papers.arxiv_2102_09129
