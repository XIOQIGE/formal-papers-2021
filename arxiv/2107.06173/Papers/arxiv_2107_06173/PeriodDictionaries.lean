module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.Defs
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Period-Set Dictionaries and Farey Vandermonde Full Row Rank

Formalizes the dictionary construction of Section VIII-B of Shah–Chakka–Reddy
(`arXiv:2107.06173v1`) over arbitrary finite positive integer period sets $S$ and the
canonical range $\{1, \dots, P_{\max}\}$: period-set indexing, generator blocks, the five
period-set dictionaries (Farey, RPT, CCPT$^{(1)}$, CCPT$^{(2)}$, OCCPT), and Vandermonde full
row rank / surjectivity of the Farey dictionary whenever $N \le \hat{N}$.

## Main declarations

* `Papers.arxiv_2107_06173.periodEmb`, `periodSumTotient`, `periodIndexEquiv`,
  `assemblePeriodDict`: order-preserving period enumeration and block concatenation.
* `Papers.arxiv_2107_06173.fareyGenBlock`, `rptGenBlock`: period-$p$ Farey and RPT blocks.
* `Papers.arxiv_2107_06173.fareyPeriodDict`, `rptPeriodDict`, `ccpt1PeriodDict`,
  `ccpt2PeriodDict`, `occptPeriodDict`, and their `{1, ..., Pmax}` specializations.
* `Papers.arxiv_2107_06173.fareyRoot`, `det_submatrix_fareyPeriodDict_ne_zero`,
  `rank_fareyPeriodDict`, `injective_conjTranspose_fareyPeriodDict_mulVec`,
  `surjective_fareyPeriodDict_mulVec`: Vandermonde rank and surjectivity for $N \le \hat{N}$.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section VIII-B
  (lines 1928–1955).
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Part 1: Period-set dictionaries -/

/-- Order-preserving enumeration of an arbitrary finite set of candidate periods $S$. -/
def periodEmb (S : Finset ℕ) : Fin S.card ↪o ℕ :=
  S.orderEmbOfFin rfl

theorem periodEmb_def (S : Finset ℕ) :
    periodEmb S = S.orderEmbOfFin rfl := by rfl

theorem periodEmb_mem (S : Finset ℕ) (i : Fin S.card) :
    periodEmb S i ∈ S :=
  Finset.orderEmbOfFin_mem S rfl i

theorem periodEmb_pos {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) (i : Fin S.card) :
    1 ≤ periodEmb S i :=
  hS _ (periodEmb_mem S i)

/-- Total column count $\hat{N} = \sum_{p \in S} \varphi(p)$ of a period-set dictionary. -/
def periodSumTotient (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, p.totient

theorem periodSumTotient_def (S : Finset ℕ) :
    periodSumTotient S = ∑ p ∈ S, p.totient := by rfl

/-- Sum of totients along the ordered periods of $S$ equals `periodSumTotient S`. -/
theorem sum_totient_periodEmb (S : Finset ℕ) :
    (∑ i : Fin S.card, (periodEmb S i).totient) = periodSumTotient S := by
  rw [periodSumTotient_def]
  refine Finset.sum_bij (fun i _ ↦ periodEmb S i)
    (fun i _ ↦ periodEmb_mem S i) (fun _ _ _ _ h ↦ (periodEmb S).injective h)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  have hmem : p ∈ Set.range (periodEmb S) := by
    rw [periodEmb_def, Finset.range_orderEmbOfFin]
    exact hp
  rcases hmem with ⟨i, rfl⟩
  exact ⟨i, Finset.mem_univ i, rfl⟩

/-- Canonical column equivalence between period-totient pairs $(i, j)$ and
$\mathrm{Fin}(\mathrm{periodSumTotient}\ S)$. -/
def periodIndexEquiv (S : Finset ℕ) :
    (Σ i : Fin S.card, Fin (periodEmb S i).totient) ≃ Fin (periodSumTotient S) :=
  finSigmaFinEquiv.trans (finCongr (sum_totient_periodEmb S))

theorem periodIndexEquiv_def (S : Finset ℕ) :
    periodIndexEquiv S = finSigmaFinEquiv.trans (finCongr (sum_totient_periodEmb S)) := by rfl

/-- Concatenates period blocks over $S$ into an $N \times \hat{N}$ dictionary matrix. -/
def assemblePeriodDict (N : ℕ) (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card, Matrix (Fin N) (Fin (periodEmb S i).totient) ℂ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  Matrix.of fun n J ↦
    let ij := (periodIndexEquiv S).symm J
    blocks ij.1 n ij.2

theorem assemblePeriodDict_def (N : ℕ) (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card, Matrix (Fin N) (Fin (periodEmb S i).totient) ℂ) :
    assemblePeriodDict N S blocks =
      Matrix.of fun n J ↦
        let ij := (periodIndexEquiv S).symm J
        blocks ij.1 n ij.2 := by rfl

@[simp]
theorem assemblePeriodDict_apply_equiv (N : ℕ) (S : Finset ℕ)
    (blocks : ∀ i : Fin S.card, Matrix (Fin N) (Fin (periodEmb S i).totient) ℂ)
    (n : Fin N) (i : Fin S.card) (j : Fin (periodEmb S i).totient) :
    assemblePeriodDict N S blocks n (periodIndexEquiv S ⟨i, j⟩) = blocks i n j := by
  rw [assemblePeriodDict_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Period-$p$ Farey generator block of size $N \times \varphi(p)$. -/
noncomputable def fareyGenBlock (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  Matrix.of fun n j ↦
    if hp : 1 ≤ p then dftAtom p (coprimeOrderEmb p hp j : ℤ) (n : ℤ) else 0

theorem fareyGenBlock_def (N p : ℕ) :
    fareyGenBlock N p =
      Matrix.of fun (n : Fin N) (j : Fin p.totient) ↦
        if hp : 1 ≤ p then dftAtom p (coprimeOrderEmb p hp j : ℤ) (n : ℤ) else 0 := by rfl

@[simp]
theorem fareyGenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    fareyGenBlock N p n j =
      if hp : 1 ≤ p then dftAtom p (coprimeOrderEmb p hp j : ℤ) (n : ℤ) else 0 := by rfl

/-- Period-$p$ RPT generator block of size $N \times \varphi(p)$. -/
noncomputable def rptGenBlock (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  Matrix.of fun n j ↦
    if _hp : 1 ≤ p then @ramanujanSeq p ⟨by omega⟩ ((n : ℤ) - (j : ℤ)) else 0

theorem rptGenBlock_def (N p : ℕ) :
    rptGenBlock N p =
      Matrix.of fun (n : Fin N) (j : Fin p.totient) ↦
        if _hp : 1 ≤ p then @ramanujanSeq p ⟨by omega⟩ ((n : ℤ) - (j : ℤ)) else 0 := by rfl

@[simp]
theorem rptGenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    rptGenBlock N p n j =
      if _hp : 1 ≤ p then @ramanujanSeq p ⟨by omega⟩ ((n : ℤ) - (j : ℤ)) else 0 := by rfl

/-- Farey dictionary matrix over period set $S$. -/
noncomputable def fareyPeriodDict (N : ℕ) (S : Finset ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  assemblePeriodDict N S (fun i ↦ fareyGenBlock N (periodEmb S i))

theorem fareyPeriodDict_def (N : ℕ) (S : Finset ℕ) :
    fareyPeriodDict N S =
      assemblePeriodDict N S (fun i ↦ fareyGenBlock N (periodEmb S i)) := by rfl

/-- RPT dictionary matrix over period set $S$. -/
noncomputable def rptPeriodDict (N : ℕ) (S : Finset ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  assemblePeriodDict N S (fun i ↦ rptGenBlock N (periodEmb S i))

theorem rptPeriodDict_def (N : ℕ) (S : Finset ℕ) :
    rptPeriodDict N S =
      assemblePeriodDict N S (fun i ↦ rptGenBlock N (periodEmb S i)) := by rfl

/-- CCPT$^{(1)}$ dictionary matrix over period set $S$. -/
noncomputable def ccpt1PeriodDict (N : ℕ) (S : Finset ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  assemblePeriodDict N S (fun i ↦ ccpt1GenBlock N (periodEmb S i))

theorem ccpt1PeriodDict_def (N : ℕ) (S : Finset ℕ) :
    ccpt1PeriodDict N S =
      assemblePeriodDict N S (fun i ↦ ccpt1GenBlock N (periodEmb S i)) := by rfl

/-- CCPT$^{(2)}$ dictionary matrix over period set $S$. -/
noncomputable def ccpt2PeriodDict (N : ℕ) (S : Finset ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  assemblePeriodDict N S (fun i ↦ ccpt2GenBlock N (periodEmb S i))

theorem ccpt2PeriodDict_def (N : ℕ) (S : Finset ℕ) :
    ccpt2PeriodDict N S =
      assemblePeriodDict N S (fun i ↦ ccpt2GenBlock N (periodEmb S i)) := by rfl

/-- OCCPT dictionary matrix over period set $S$. -/
noncomputable def occptPeriodDict (N : ℕ) (S : Finset ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient S)) ℂ :=
  assemblePeriodDict N S (fun i ↦ occptGenBlock N (periodEmb S i))

theorem occptPeriodDict_def (N : ℕ) (S : Finset ℕ) :
    occptPeriodDict N S =
      assemblePeriodDict N S (fun i ↦ occptGenBlock N (periodEmb S i)) := by rfl

/-- Farey dictionary over $\{1, \dots, P_{\max}\}$. -/
noncomputable def fareyDictionary (N Pmax : ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ :=
  fareyPeriodDict N (Finset.Icc 1 Pmax)

theorem fareyDictionary_def (N Pmax : ℕ) :
    fareyDictionary N Pmax = fareyPeriodDict N (Finset.Icc 1 Pmax) := by rfl

/-- RPT dictionary over $\{1, \dots, P_{\max}\}$. -/
noncomputable def rptDictionary (N Pmax : ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ :=
  rptPeriodDict N (Finset.Icc 1 Pmax)

theorem rptDictionary_def (N Pmax : ℕ) :
    rptDictionary N Pmax = rptPeriodDict N (Finset.Icc 1 Pmax) := by rfl

/-- CCPT$^{(1)}$ dictionary over $\{1, \dots, P_{\max}\}$. -/
noncomputable def ccpt1Dictionary (N Pmax : ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ :=
  ccpt1PeriodDict N (Finset.Icc 1 Pmax)

theorem ccpt1Dictionary_def (N Pmax : ℕ) :
    ccpt1Dictionary N Pmax = ccpt1PeriodDict N (Finset.Icc 1 Pmax) := by rfl

/-- CCPT$^{(2)}$ dictionary over $\{1, \dots, P_{\max}\}$. -/
noncomputable def ccpt2Dictionary (N Pmax : ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ :=
  ccpt2PeriodDict N (Finset.Icc 1 Pmax)

theorem ccpt2Dictionary_def (N Pmax : ℕ) :
    ccpt2Dictionary N Pmax = ccpt2PeriodDict N (Finset.Icc 1 Pmax) := by rfl

/-- OCCPT dictionary over $\{1, \dots, P_{\max}\}$. -/
noncomputable def occptDictionary (N Pmax : ℕ) :
    Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ :=
  occptPeriodDict N (Finset.Icc 1 Pmax)

theorem occptDictionary_def (N Pmax : ℕ) :
    occptDictionary N Pmax = occptPeriodDict N (Finset.Icc 1 Pmax) := by rfl

/-! ### Part 2: Vandermonde full row rank of the Farey dictionary -/

/-- Primitive root of unity $\exp(j 2 \pi k / p)$ attached to column $J$ of the Farey
dictionary. -/
noncomputable def fareyRoot (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    Fin (periodSumTotient S) → ℂ :=
  fun J ↦
    let ij := (periodIndexEquiv S).symm J
    let p := periodEmb S ij.1
    dftAtom p (coprimeOrderEmb p (periodEmb_pos hS ij.1) ij.2 : ℤ) 1

theorem fareyRoot_def (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    fareyRoot S hS = fun J ↦
      let ij := (periodIndexEquiv S).symm J
      let p := periodEmb S ij.1
      dftAtom p (coprimeOrderEmb p (periodEmb_pos hS ij.1) ij.2 : ℤ) 1 := by rfl

@[simp]
theorem fareyRoot_apply_equiv (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p)
    (i : Fin S.card) (j : Fin (periodEmb S i).totient) :
    fareyRoot S hS (periodIndexEquiv S ⟨i, j⟩) =
      dftAtom (periodEmb S i)
        (coprimeOrderEmb (periodEmb S i) (periodEmb_pos hS i) j : ℤ) 1 := by
  rw [fareyRoot_def]; dsimp only; rw [Equiv.symm_apply_apply]

/-- Every entry of `fareyPeriodDict N S` is the `n`-th power of `fareyRoot S hS J`. -/
theorem fareyPeriodDict_apply_eq_pow (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p)
    (n : Fin N) (J : Fin (periodSumTotient S)) :
    fareyPeriodDict N S n J = (fareyRoot S hS J) ^ (n : ℕ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  have hp := periodEmb_pos hS i
  rw [fareyPeriodDict_def, assemblePeriodDict_apply_equiv, fareyGenBlock_apply, dite_eq_left hp,
    fareyRoot_apply_equiv, dftAtom_def, dftAtom_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma dftAtom_eq_dftAtom_one_iff {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hk₁ : k₁ ∈ coprimeSet p₁) (hk₂ : k₂ ∈ coprimeSet p₂) :
    dftAtom p₁ (k₁ : ℤ) 1 = dftAtom p₂ (k₂ : ℤ) 1 ↔ p₁ = p₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 : (p₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (p₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (k₁ : ℂ) * 1 / (p₁ : ℂ) -
      2 * ↑Real.pi * Complex.I * (k₂ : ℂ) * 1 / (p₂ : ℂ)) = 1 := by
    rw [Complex.exp_sub]
    have h' : Complex.exp (2 * ↑Real.pi * Complex.I * (k₁ : ℂ) * 1 / (p₁ : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (k₂ : ℂ) * 1 / (p₂ : ℂ)) := by
      simpa [dftAtom_def] using h
    rw [h', div_self (Complex.exp_ne_zero _)]
  rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : (k₁ : ℂ) / (p₁ : ℂ) - (k₂ : ℂ) / (p₂ : ℂ) = (m : ℂ) := by
    refine mul_left_cancel₀ h2piI ?_
    calc 2 * ↑Real.pi * Complex.I * ((k₁ : ℂ) / (p₁ : ℂ) - (k₂ : ℂ) / (p₂ : ℂ))
        = 2 * ↑Real.pi * Complex.I * (k₁ : ℂ) * 1 / (p₁ : ℂ) -
            2 * ↑Real.pi * Complex.I * (k₂ : ℂ) * 1 / (p₂ : ℂ) := by ring
      _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
      _ = 2 * ↑Real.pi * Complex.I * (m : ℂ) := by ring
  have hmulC : (k₁ : ℂ) * (p₂ : ℂ) - (k₂ : ℂ) * (p₁ : ℂ) = (m : ℂ) * (p₁ : ℂ) * (p₂ : ℂ) := by
    have hmul := congr_arg (· * ((p₁ : ℂ) * (p₂ : ℂ))) hdiv
    field_simp at hmul ⊢; linear_combination hmul
  have hmulZ : (k₁ : ℤ) * (p₂ : ℤ) - (k₂ : ℤ) * (p₁ : ℤ) = m * (p₁ : ℤ) * (p₂ : ℤ) := by
    exact_mod_cast hmulC
  have hc₁ : IsCoprime (k₁ : ℤ) (p₁ : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (mem_coprimeSet_iff.mp hk₁).2
  have hc₂ : IsCoprime (k₂ : ℤ) (p₂ : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (mem_coprimeSet_iff.mp hk₂).2
  have hdvd12 : p₁ ∣ p₂ := by
    have hZ : (p₁ : ℤ) ∣ (k₁ : ℤ) * (p₂ : ℤ) :=
      ⟨(k₂ : ℤ) + m * (p₂ : ℤ), by linear_combination hmulZ⟩
    exact Int.ofNat_dvd.mp (hc₁.symm.dvd_of_dvd_mul_left hZ)
  have hdvd21 : p₂ ∣ p₁ := by
    have hZ : (p₂ : ℤ) ∣ (k₂ : ℤ) * (p₁ : ℤ) :=
      ⟨(k₁ : ℤ) - m * (p₁ : ℤ), by linear_combination -hmulZ⟩
    exact Int.ofNat_dvd.mp (hc₂.symm.dvd_of_dvd_mul_left hZ)
  obtain rfl : p₁ = p₂ := Nat.dvd_antisymm hdvd12 hdvd21
  refine ⟨rfl, ?_⟩
  rcases mem_coprimeSet_iff.mp hk₁ with ⟨⟨_, hk₁p⟩, _⟩
  rcases mem_coprimeSet_iff.mp hk₂ with ⟨⟨_, hk₂p⟩, _⟩
  rcases eq_or_lt_of_le hp₁ with rfl | hp2
  · omega
  · have hlt1 : k₁ < p₁ := lt_of_le_of_ne hk₁p (by
      rintro rfl; have := (mem_coprimeSet_iff.mp hk₁).2; rw [Nat.coprime_self] at this; omega)
    have hlt2 : k₂ < p₁ := lt_of_le_of_ne hk₂p (by
      rintro rfl; have := (mem_coprimeSet_iff.mp hk₂).2; rw [Nat.coprime_self] at this; omega)
    have hkm : (k₁ : ℤ) - (k₂ : ℤ) = m * (p₁ : ℤ) := by
      have hpZ : (p₁ : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hpZ (by linear_combination hmulZ)
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul] at hkm; omega

/-- Distinct columns of `fareyPeriodDict N S` correspond to distinct roots of unity. -/
theorem injective_fareyRoot (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    Function.Injective (fareyRoot S hS) := by
  intro J₁ J₂ heq
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (periodIndexEquiv S).surjective J₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (periodIndexEquiv S).surjective J₂
  rw [fareyRoot_apply_equiv, fareyRoot_apply_equiv,
    dftAtom_eq_dftAtom_one_iff (periodEmb_pos hS i₁) (periodEmb_pos hS i₂)
      (coprimeOrderEmb_mem _ j₁) (coprimeOrderEmb_mem _ j₂)] at heq
  obtain ⟨hp, hk⟩ := heq
  have hi : i₁ = i₂ := (periodEmb S).injective hp
  subst hi
  have hj : j₁ = j₂ := (coprimeOrderEmb _ (periodEmb_pos hS i₁)).injective hk
  subst hj; rfl

/-- When $N \le \hat{N}$, the leading $N \times N$ submatrix of `fareyPeriodDict N S` is a
nonsingular transposed Vandermonde matrix. -/
theorem det_submatrix_fareyPeriodDict_ne_zero {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    ((fareyPeriodDict N S).submatrix id (Fin.castLE hle)).det ≠ 0 := by
  let sub := (fareyPeriodDict N S).submatrix id (Fin.castLE hle)
  have hT : subᵀ = Matrix.vandermonde (fareyRoot S hS ∘ Fin.castLE hle) := by
    ext j n
    simp only [sub, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.vandermonde_apply, Function.comp_apply]
    exact fareyPeriodDict_apply_eq_pow N S hS n (Fin.castLE hle j)
  rw [← Matrix.det_transpose, hT, Matrix.det_vandermonde_ne_zero_iff]
  exact (injective_fareyRoot S hS).comp (Fin.castLE_injective hle)

/-- When $N \le \hat{N}$, `fareyPeriodDict N S` has full row rank $N$. -/
theorem rank_fareyPeriodDict {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    (fareyPeriodDict N S).rank = N := by
  have hle_rank : N ≤ (fareyPeriodDict N S).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨⟨id, Function.injective_id⟩, ⟨Fin.castLE hle, Fin.castLE_injective hle⟩,
        det_submatrix_fareyPeriodDict_ne_zero hS hle⟩
  have hrank_le : (fareyPeriodDict N S).rank ≤ N := by
    simpa [Fintype.card_fin] using Matrix.rank_le_height (fareyPeriodDict N S)
  exact le_antisymm hrank_le hle_rank

/-- When $N \le \hat{N}$, `(fareyPeriodDict N S)ᴴ.mulVec` is injective. -/
theorem injective_conjTranspose_fareyPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Injective (fareyPeriodDict N S)ᴴ.mulVec := by
  refine (Matrix.rank_eq_card_iff_mulVec_injective (fareyPeriodDict N S)ᴴ).mp ?_
  rw [Matrix.rank_conjTranspose_of_field, rank_fareyPeriodDict hS hle, Fintype.card_fin]

/-- When $N \le \hat{N}$, `(fareyPeriodDict N S).mulVec` is surjective. -/
theorem surjective_fareyPeriodDict_mulVec {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p) (hle : N ≤ periodSumTotient S) :
    Function.Surjective (fareyPeriodDict N S).mulVec := by
  have hpos : (fareyPeriodDict N S * (fareyPeriodDict N S)ᴴ).PosDef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.PosDef.conjTranspose_mul_self (fareyPeriodDict N S)ᴴ
        (injective_conjTranspose_fareyPeriodDict_mulVec hS hle)
  have hdet : IsUnit (fareyPeriodDict N S * (fareyPeriodDict N S)ᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  intro x
  refine ⟨(fareyPeriodDict N S)ᴴ *ᵥ ((fareyPeriodDict N S * (fareyPeriodDict N S)ᴴ)⁻¹ *ᵥ x), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end Papers.arxiv_2107_06173
