module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Rong Chen, "Congruence modulo
   4 for Andrews' integer partition with even parts below odd parts", arXiv:2110.12682,
   https://arxiv.org/abs/2110.12682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12682.Partitions

/-!
# Ternary Quadratic Forms $r_{1,1,3}$, $r_{1,3,3}$ and Modulo-4 Bridges

Formalization of the ternary quadratic form representation numbers $r_{1,1,3}(n)$ and
$r_{1,3,3}(n)$, the auxiliary theta-product sequences $a(n)$, $A(n)$, and $b(n)$, the
$4$-to-$1$ correspondence $4 A(n) = r_{1,1,3}(n)$ for $n \equiv 2 \pmod{12}$, and the modulo-$4$
congruence bridges $a(n) \equiv b(n) \pmod{4}$ and $\overline{\mathcal{EO}}(n) \equiv A(6n+2)
\pmod{4}$ from Sections 2, 3, and 4 of Dandan Chen and Rong Chen, *Congruence modulo 4 for
Andrews' integer partition with even parts below odd parts* (`arXiv:2110.12682v1`).

## Main declarations

* `Papers.arxiv_2110_12682.r113SolFinset`, `Papers.arxiv_2110_12682.r113`,
  `Papers.arxiv_2110_12682.r133SolFinset`, `Papers.arxiv_2110_12682.r133`,
  `Papers.arxiv_2110_12682.r133_three_mul`: ternary quadratic form solution sets and counts
  for $x^2 + y^2 + 3z^2 = n$ and $x^2 + 3y^2 + 3z^2 = n$, and $r_{1,3,3}(3n) = r_{1,1,3}(n)$.
* `Papers.arxiv_2110_12682.eoSmallASolFinset`, `Papers.arxiv_2110_12682.eoSmallACoeff`,
  `Papers.arxiv_2110_12682.eoSmallAInt`, `Papers.arxiv_2110_12682.eoSmallASeries`,
  `Papers.arxiv_2110_12682.eoSmallASeries_eq`, `Papers.arxiv_2110_12682.eoASolFinset`,
  `Papers.arxiv_2110_12682.eoACoeff`, `Papers.arxiv_2110_12682.eoAInt`,
  `Papers.arxiv_2110_12682.eoASeries`,
  `Papers.arxiv_2110_12682.eoASeries_eq`: sequences $a(n)$ and $A(n)$ and their generating
  series $f(q) = \varphi(q)\theta_{\mathrm{dp}}(q)^2$ and $F(q) = q^2 f(q^{12})$.
* `Papers.arxiv_2110_12682.eoSmallACoeff_eq_eoACoeff`,
  `Papers.arxiv_2110_12682.eoACoeff_eq_zero_of_emod_twelve_ne_two`,
  `Papers.arxiv_2110_12682.four_mul_eoACoeff`,
  `Papers.arxiv_2110_12682.four_mul_eoACoeff_eq_ite`, `Papers.arxiv_2110_12682.eoACoeff_two`:
  relations $a(n) = A(12n+2)$, $4A(n) = r_{1,1,3}(n)$ for $n \equiv 2 \pmod{12}$, and $A(2) = 1$.
* `Papers.arxiv_2110_12682.eoSmallBCoeff`, `Papers.arxiv_2110_12682.eoSmallBInt`,
  `Papers.arxiv_2110_12682.eoSmallBSeries`, `Papers.arxiv_2110_12682.eoSmallBSeries_eq_theta`,
  `Papers.arxiv_2110_12682.eoSmallACoeff_modEq_eoSmallBCoeff`,
  `Papers.arxiv_2110_12682.eoSmallAInt_modEq_eoSmallBInt`,
  `Papers.arxiv_2110_12682.eoBarCount_modEq_eoACoeff`,
  `Papers.arxiv_2110_12682.eoBarInt_modEq_eoAInt`: sequence $b(n)$ with generating series
  $J_1^2 J_2 = \varphi(-q) J_2^2$, Lemma 4.1 ($a(n) \equiv b(n) \pmod 4$), and Theorem 4.2
  ($\overline{\mathcal{EO}}(n) \equiv A(6n+2) \pmod 4$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.12682v1`):

* Section 1 (line 216) and Section 2 (lines 238–244): `r113SolFinset`, `r113`, `r133SolFinset`,
  `r133`, `r133_three_mul`.
* Section 3 (`\label{sec-TQF}`, lines 287–333,
  `\label{thm-A-squarefree}`(i)): `eoSmallASolFinset`, `eoSmallACoeff`, `eoSmallAInt`,
  `eoSmallASeries`, `eoSmallASeries_eq`, `eoASolFinset`, `eoACoeff`, `eoAInt`, `eoASeries`,
  `eoASeries_eq`, `eoSmallACoeff_eq_eoACoeff`, `eoACoeff_eq_zero_of_emod_twelve_ne_two`,
  `four_mul_eoACoeff`, `four_mul_eoACoeff_eq_ite`, `eoACoeff_two`.
* Section 4 (`\label{sec-proof}`, lines 444–490): `eoSmallBCoeff`, `eoSmallBInt`, `eoSmallBSeries`,
  `eoSmallBSeries_eq_theta`, `eoSmallACoeff_modEq_eoSmallBCoeff`, `eoSmallAInt_modEq_eoSmallBInt`,
  `eoBarCount_modEq_eoACoeff`, `eoBarInt_modEq_eoAInt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Ternary Quadratic Form Counts $r_{1,1,3}(n)$ and $r_{1,3,3}(n)$ -/

section TernaryForms

private lemma abs_le_of_sq_le_natCast {x : ℤ} {n : ℕ} (h : x ^ 2 ≤ (n : ℤ)) :
    -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have h1 : 2 * x - 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have h2 : -2 * x - 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x + 1)]
  constructor <;> omega

private lemma sq_le_three_sq_sub (x : ℤ) : x ^ 2 ≤ 3 * x ^ 2 - x := by
  have h : 0 ≤ x * (2 * x - 1) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · simp
    · exact mul_nonneg (by omega) (by omega)
  linarith

private lemma sq_le_six_add_one_sq (x : ℤ) : x ^ 2 ≤ (6 * x + 1) ^ 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · nlinarith [sq_nonneg (x + 1)]
  · norm_num
  · nlinarith

/-- Finite set of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to $x^2 + y^2 + 3z^2 = n$. -/
def r113SolFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)).filter
    fun p ↦ p.1 ^ 2 + p.2.1 ^ 2 + 3 * p.2.2 ^ 2 = (n : ℤ)

/-- Number $r_{1,1,3}(n)$ of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to
$x^2 + y^2 + 3z^2 = n$. -/
def r113 (n : ℕ) : ℕ := (r113SolFinset n).card

lemma r113_def (n : ℕ) : r113 n = (r113SolFinset n).card := rfl

@[simp, grind =]
lemma mem_r113SolFinset_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ r113SolFinset n ↔ p.1 ^ 2 + p.2.1 ^ 2 + 3 * p.2.2 ^ 2 = (n : ℤ) := by
  simp only [r113SolFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have hx : p.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hy : p.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]
  have hz : p.2.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  exact ⟨abs_le_of_sq_le_natCast hx, abs_le_of_sq_le_natCast hy, abs_le_of_sq_le_natCast hz⟩

@[simp, grind =]
theorem r113_zero : r113 0 = 1 := by decide

@[simp, grind =]
theorem r113_two : r113 2 = 4 := by decide

/-- Finite set of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to $x^2 + 3y^2 + 3z^2 = n$. -/
def r133SolFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)).filter
    fun p ↦ p.1 ^ 2 + 3 * p.2.1 ^ 2 + 3 * p.2.2 ^ 2 = (n : ℤ)

/-- Number $r_{1,3,3}(n)$ of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to
$x^2 + 3y^2 + 3z^2 = n$. -/
def r133 (n : ℕ) : ℕ := (r133SolFinset n).card

lemma r133_def (n : ℕ) : r133 n = (r133SolFinset n).card := rfl

@[simp, grind =]
lemma mem_r133SolFinset_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ r133SolFinset n ↔ p.1 ^ 2 + 3 * p.2.1 ^ 2 + 3 * p.2.2 ^ 2 = (n : ℤ) := by
  simp only [r133SolFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have hx : p.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hy : p.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]
  have hz : p.2.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  exact ⟨abs_le_of_sq_le_natCast hx, abs_le_of_sq_le_natCast hy, abs_le_of_sq_le_natCast hz⟩

@[simp, grind =]
theorem r133_zero : r133 0 = 1 := by decide

private lemma three_dvd_of_three_dvd_sq {x : ℤ} (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x := by
  obtain ⟨k, hk⟩ := h
  have hmod : (x % 3) ^ 2 % 3 = 0 := by
    have hx : 3 * (x / 3) + x % 3 = x := by omega
    have hsq : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) + (x % 3) ^ 2 := by
      calc x ^ 2 = (3 * (x / 3) + x % 3) ^ 2 := by rw [hx]
        _ = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) + (x % 3) ^ 2 := by ring
    omega
  have hr_nonneg : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hr_lt : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  interval_cases hr : x % 3 <;> simp_all

/-- Identity $r_{1,3,3}(3n) = r_{1,1,3}(n)$ via $(x, y, z) \mapsto (y, z, x/3)$ (`main.tex`
lines 238–244). -/
theorem r133_three_mul (n : ℕ) : r133 (3 * n) = r113 n := by
  rw [r133_def, r113_def]
  refine Finset.card_bij (fun p _ ↦ (p.2.1, p.2.2, p.1 / 3)) ?_ ?_ ?_
  · intro p hp
    rw [mem_r133SolFinset_iff, Nat.cast_mul, Nat.cast_ofNat] at hp
    rw [mem_r113SolFinset_iff]
    have hdvd : (3 : ℤ) ∣ p.1 := three_dvd_of_three_dvd_sq
      ⟨(n : ℤ) - p.2.1 ^ 2 - p.2.2 ^ 2, by linarith⟩
    have hx : 3 * (p.1 / 3) = p.1 := Int.mul_ediv_cancel' hdvd
    have hsq : p.1 ^ 2 = 9 * (p.1 / 3) ^ 2 := by
      calc p.1 ^ 2 = (3 * (p.1 / 3)) ^ 2 := by rw [hx]
        _ = 9 * (p.1 / 3) ^ 2 := by ring
    linarith
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_r133SolFinset_iff, Nat.cast_mul, Nat.cast_ofNat] at hp₁ hp₂
    have hd₁ : (3 : ℤ) ∣ p₁.1 := three_dvd_of_three_dvd_sq
      ⟨(n : ℤ) - p₁.2.1 ^ 2 - p₁.2.2 ^ 2, by linarith⟩
    have hd₂ : (3 : ℤ) ∣ p₂.1 := three_dvd_of_three_dvd_sq
      ⟨(n : ℤ) - p₂.2.1 ^ 2 - p₂.2.2 ^ 2, by linarith⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hy, hz, hdiv⟩
    ext
    · rw [← Int.mul_ediv_cancel' hd₁, ← Int.mul_ediv_cancel' hd₂, hdiv]
    · exact hy
    · exact hz
  · intro q hq
    rw [mem_r113SolFinset_iff] at hq
    refine ⟨(3 * q.2.2, q.1, q.2.1), ?_, ?_⟩
    · rw [mem_r133SolFinset_iff, Nat.cast_mul, Nat.cast_ofNat]; linarith
    · simp [Int.mul_ediv_cancel_left _ (show (3 : ℤ) ≠ 0 by decide)]

end TernaryForms

/-! ### Sequences $a(n)$ and $A(n)$ and Their Generating Series -/

section SequencesSmallAAndBigA

/-- Finite set of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to
$(3x^2 - x) + (3y^2 - y) + z^2 = n$, counting $a(n)$. -/
def eoSmallASolFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)).filter
    fun p ↦ (3 * p.1 ^ 2 - p.1) + (3 * p.2.1 ^ 2 - p.2.1) + p.2.2 ^ 2 = (n : ℤ)

/-- Coefficient $a(n)$ of $q^n$ in $f(q) = \left(\sum_{n \in \mathbb{Z}} q^{n^2}\right)
\left(\sum_{n \in \mathbb{Z}} q^{3n^2 - n}\right)^2$. -/
def eoSmallACoeff (n : ℕ) : ℕ := (eoSmallASolFinset n).card

lemma eoSmallACoeff_def (n : ℕ) : eoSmallACoeff n = (eoSmallASolFinset n).card := rfl

@[simp, grind =]
lemma mem_eoSmallASolFinset_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ eoSmallASolFinset n ↔
      (3 * p.1 ^ 2 - p.1) + (3 * p.2.1 ^ 2 - p.2.1) + p.2.2 ^ 2 = (n : ℤ) := by
  simp only [eoSmallASolFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have h1 := sq_le_three_sq_sub p.1
  have h2 := sq_le_three_sq_sub p.2.1
  have hx : p.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hy : p.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]
  have hz : p.2.2 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  exact ⟨abs_le_of_sq_le_natCast hx, abs_le_of_sq_le_natCast hy, abs_le_of_sq_le_natCast hz⟩

@[simp, grind =]
theorem eoSmallACoeff_zero : eoSmallACoeff 0 = 1 := by decide

/-- Zero-extension of $a(n)$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def eoSmallAInt (n : ℤ) : ℤ := Int.extendZero (fun k ↦ (eoSmallACoeff k : ℤ)) n

lemma eoSmallAInt_def (n : ℤ) :
    eoSmallAInt n = Int.extendZero (fun k ↦ (eoSmallACoeff k : ℤ)) n := rfl

@[simp, grind =]
lemma eoSmallAInt_natCast (n : ℕ) : eoSmallAInt (n : ℤ) = eoSmallACoeff n := by
  simp [eoSmallAInt_def]

@[simp, grind =]
lemma eoSmallAInt_of_neg {n : ℤ} (hn : n < 0) : eoSmallAInt n = 0 := by
  simp [eoSmallAInt_def, hn]

/-- Generating power series $f(X) = \sum_{n=0}^{\infty} a(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def eoSmallASeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ (eoSmallACoeff n : R)

lemma eoSmallASeries_def (R : Type*) [Semiring R] :
    eoSmallASeries R = mk fun n ↦ (eoSmallACoeff n : R) := rfl

@[simp, grind =]
lemma coeff_eoSmallASeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (eoSmallASeries R) = (eoSmallACoeff n : R) := coeff_mk n _

@[simp, grind =]
lemma constantCoeff_eoSmallASeries (R : Type*) [Semiring R] :
    constantCoeff (eoSmallASeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_eoSmallASeries, eoSmallACoeff_zero, Nat.cast_one]

@[simp, grind =]
lemma map_eoSmallASeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (eoSmallASeries R) = eoSmallASeries S := by
  ext n; simp

private lemma natAbs_sq_int (z : ℤ) : ((z.natAbs : ℤ) ^ 2) = z ^ 2 := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
  · conv_rhs => rw [h]
    ring

private lemma coeff_ramanujanPhi_int_eq_card (m : ℕ) :
    coeff m (ramanujanPhi ℤ) =
      (((Finset.Icc (-(m : ℤ)) m).filter fun z : ℤ ↦ z ^ 2 = (m : ℤ)).card : ℤ) := by
  have hsum : HasSum (fun z : ℤ ↦ coeff m ((X : ℤ⟦X⟧) ^ z.natAbs ^ 2))
      (coeff m (ramanujanPhi ℤ)) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    exact (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp (hasSum_ramanujanPhi (R := ℤ)) m
  have hfin : ∑ z ∈ Finset.Icc (-(m : ℤ)) m, coeff m ((X : ℤ⟦X⟧) ^ z.natAbs ^ 2) =
      (((Finset.Icc (-(m : ℤ)) m).filter fun z : ℤ ↦ z ^ 2 = (m : ℤ)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [coeff_X_pow]
    have hiff : z.natAbs ^ 2 = m ↔ z ^ 2 = (m : ℤ) := by
      have habs := natAbs_sq_int z
      constructor
      · intro h; rw [← habs]; exact_mod_cast h
      · intro h; rw [← habs] at h; exact Int.ofNat.inj h
    by_cases h1 : z.natAbs ^ 2 = m
    · have h2 : z ^ 2 = (m : ℤ) := hiff.mp h1
      simp only [h1.symm, h2, ↓reduceIte, Nat.cast_one]
    · have h2 : z ^ 2 ≠ (m : ℤ) := fun h ↦ h1 (hiff.mpr h)
      simp only [Ne.symm h1, h2, ↓reduceIte, Nat.cast_zero]
  rw [← hfin]
  refine hsum.unique (hasSum_sum_of_ne_finset_zero fun z hz ↦ ?_)
  rw [coeff_X_pow]
  have hne : z.natAbs ^ 2 ≠ m := fun h ↦ by
    apply hz; refine Finset.mem_Icc.mpr (abs_le_of_sq_le_natCast ?_)
    rw [← natAbs_sq_int z]; exact_mod_cast h.le
  exact ite_eq_right fun h ↦ absurd h.symm hne

private lemma coeff_thetaDoublePentagonal_int_eq_card (k : ℕ) :
    coeff k (thetaDoublePentagonal ℤ) =
      (((Finset.Icc (-(k : ℤ)) k).filter fun x : ℤ ↦ 3 * x ^ 2 - x = (k : ℤ)).card : ℤ) := by
  have hsum : HasSum (fun x : ℤ ↦ coeff k ((X : ℤ⟦X⟧) ^ (3 * x ^ 2 - x).toNat))
      (coeff k (thetaDoublePentagonal ℤ)) := by
    let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    exact (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp (hasSum_thetaDoublePentagonal (R := ℤ)) k
  have hfin : ∑ x ∈ Finset.Icc (-(k : ℤ)) k, coeff k ((X : ℤ⟦X⟧) ^ (3 * x ^ 2 - x).toNat) =
      (((Finset.Icc (-(k : ℤ)) k).filter fun x : ℤ ↦ 3 * x ^ 2 - x = (k : ℤ)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_X_pow]
    have hnn : 0 ≤ 3 * x ^ 2 - x := le_trans (sq_nonneg x) (sq_le_three_sq_sub x)
    have hiff : (3 * x ^ 2 - x).toNat = k ↔ 3 * x ^ 2 - x = (k : ℤ) := by
      constructor
      · intro h; rw [← Int.toNat_of_nonneg hnn, h]
      · intro h; rw [h, Int.toNat_natCast]
    split_ifs with h1 h2 h2
    · exact Nat.cast_one.symm
    · exact absurd (hiff.mp h1.symm) h2
    · exact absurd (hiff.mpr h2) (Ne.symm h1)
    · exact Nat.cast_zero.symm
  rw [← hfin]
  refine hsum.unique (hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_)
  rw [coeff_X_pow]
  have hnn : 0 ≤ 3 * x ^ 2 - x := le_trans (sq_nonneg x) (sq_le_three_sq_sub x)
  have hne : (3 * x ^ 2 - x).toNat ≠ k := fun h ↦ by
    apply hx; refine Finset.mem_Icc.mpr (abs_le_of_sq_le_natCast ?_)
    have h3 : 3 * x ^ 2 - x = (k : ℤ) := by rw [← Int.toNat_of_nonneg hnn, h]
    linarith [sq_le_three_sq_sub x]
  exact ite_eq_right fun h ↦ absurd h.symm hne

private lemma sum_triple_prod_factor (f g h : ℤ → ℕ) (S : Finset ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f z * (g x * h y)) =
      (∑ z ∈ S, f z) * ((∑ x ∈ S, g x) * (∑ y ∈ S, h y)) := by
  calc (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f z * (g x * h y))
      = ∑ x ∈ S, ∑ y ∈ S, (g x * h y) * ∑ z ∈ S, f z := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    _ = (∑ z ∈ S, f z) * ((∑ x ∈ S, g x) * (∑ y ∈ S, h y)) := by
        simp_rw [← Finset.sum_mul]
        rw [mul_comm]
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]

private lemma eoSmallASeries_int_eq :
    eoSmallASeries ℤ = ramanujanPhi ℤ * thetaDoublePentagonal ℤ ^ 2 := by
  ext n
  rw [coeff_eoSmallASeries, eoSmallACoeff_def, sq, coeff_mul]
  simp_rw [coeff_mul, coeff_ramanujanPhi_int_eq_card, coeff_thetaDoublePentagonal_int_eq_card]
  have hcard : (eoSmallASolFinset n).card =
      ∑ ab ∈ Finset.antidiagonal n,
        ((Finset.Icc (-(ab.1 : ℤ)) ab.1).filter fun z : ℤ ↦ z ^ 2 = (ab.1 : ℤ)).card *
          ∑ cd ∈ Finset.antidiagonal ab.2,
            ((Finset.Icc (-(cd.1 : ℤ)) cd.1).filter
              fun x : ℤ ↦ 3 * x ^ 2 - x = (cd.1 : ℤ)).card *
            ((Finset.Icc (-(cd.2 : ℤ)) cd.2).filter
              fun y : ℤ ↦ 3 * y ^ 2 - y = (cd.2 : ℤ)).card := by
    let B : Finset (ℤ × ℤ × ℤ) :=
      Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)
    have hsum_box : ∀ p ∈ B,
        (∑ ab ∈ Finset.antidiagonal n,
          (if p.2.2 ∈ (Finset.Icc (-(ab.1 : ℤ)) ab.1).filter (fun z : ℤ ↦ z ^ 2 = (ab.1 : ℤ))
            then 1 else 0) *
          ∑ cd ∈ Finset.antidiagonal ab.2,
            (if p.1 ∈ (Finset.Icc (-(cd.1 : ℤ)) cd.1).filter
                (fun x : ℤ ↦ 3 * x ^ 2 - x = (cd.1 : ℤ)) then 1 else 0) *
            (if p.2.1 ∈ (Finset.Icc (-(cd.2 : ℤ)) cd.2).filter
                (fun y : ℤ ↦ 3 * y ^ 2 - y = (cd.2 : ℤ)) then 1 else 0)) =
        if (3 * p.1 ^ 2 - p.1) + (3 * p.2.1 ^ 2 - p.2.1) + p.2.2 ^ 2 = (n : ℤ) then 1 else 0 := by
      intro p _
      have hn1 : 0 ≤ 3 * p.1 ^ 2 - p.1 := le_trans (sq_nonneg p.1) (sq_le_three_sq_sub p.1)
      have hn2 : 0 ≤ 3 * p.2.1 ^ 2 - p.2.1 := le_trans (sq_nonneg p.2.1) (sq_le_three_sq_sub p.2.1)
      have hnz : 0 ≤ p.2.2 ^ 2 := sq_nonneg p.2.2
      by_cases htot : (3 * p.1 ^ 2 - p.1) + (3 * p.2.1 ^ 2 - p.2.1) + p.2.2 ^ 2 = (n : ℤ)
      · simp only [htot, ↓reduceIte]
        set a0 := (p.2.2 ^ 2).toNat
        set c0 := (3 * p.1 ^ 2 - p.1).toNat
        set d0 := (3 * p.2.1 ^ 2 - p.2.1).toNat
        have ha0 : (a0 : ℤ) = p.2.2 ^ 2 := Int.toNat_of_nonneg hnz
        have hc0 : (c0 : ℤ) = 3 * p.1 ^ 2 - p.1 := Int.toNat_of_nonneg hn1
        have hd0 : (d0 : ℤ) = 3 * p.2.1 ^ 2 - p.2.1 := Int.toNat_of_nonneg hn2
        have hmem_ab : (a0, c0 + d0) ∈ Finset.antidiagonal n := by
          rw [Finset.mem_antidiagonal]; omega
        rw [Finset.sum_eq_single (a0, c0 + d0)]
        · have hmem_cd : (c0, d0) ∈ Finset.antidiagonal (c0 + d0) := Finset.mem_antidiagonal.mpr rfl
          have hmemz : p.2.2 ∈ (Finset.Icc (-(a0 : ℤ)) a0).filter
              (fun z : ℤ ↦ z ^ 2 = (a0 : ℤ)) := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨abs_le_of_sq_le_natCast (n := a0) (ha0 ▸ le_rfl), ha0.symm⟩
          rw [Finset.sum_eq_single (c0, d0)]
          · have hmemx : p.1 ∈ (Finset.Icc (-(c0 : ℤ)) c0).filter
                (fun x : ℤ ↦ 3 * x ^ 2 - x = (c0 : ℤ)) := by
              rw [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨abs_le_of_sq_le_natCast (n := c0) (hc0 ▸ sq_le_three_sq_sub p.1), hc0.symm⟩
            have hmemy : p.2.1 ∈ (Finset.Icc (-(d0 : ℤ)) d0).filter
                (fun y : ℤ ↦ 3 * y ^ 2 - y = (d0 : ℤ)) := by
              rw [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨abs_le_of_sq_le_natCast (n := d0) (hd0 ▸ sq_le_three_sq_sub p.2.1), hd0.symm⟩
            simp [hmemz, hmemx, hmemy]
          · intro cd _ hne
            have hne' : ¬ (3 * p.1 ^ 2 - p.1 = (cd.1 : ℤ) ∧
                3 * p.2.1 ^ 2 - p.2.1 = (cd.2 : ℤ)) := by
              rintro ⟨h1, h2⟩; apply hne; ext <;> omega
            rw [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
            intro h1; rw [ite_eq_right_iff]; intro h2
            rw [Finset.mem_filter] at h1 h2; exact absurd ⟨h1.2, h2.2⟩ hne'
          · intro hnot; exact absurd hmem_cd hnot
        · intro ab _ hne
          by_cases hz : p.2.2 ^ 2 = (ab.1 : ℤ)
          · have hab1 : ab.1 = a0 := by omega
            have hab2 : ab.2 ≠ c0 + d0 := fun h ↦ hne (Prod.ext hab1 h)
            simp only [Finset.mem_filter, hz, and_true]
            split_ifs
            · rw [one_mul]; refine Finset.sum_eq_zero fun cd hcd ↦ ?_
              rw [Finset.mem_antidiagonal] at hcd
              have hne' : ¬ (3 * p.1 ^ 2 - p.1 = (cd.1 : ℤ) ∧
                  3 * p.2.1 ^ 2 - p.2.1 = (cd.2 : ℤ)) := by rintro ⟨h1, h2⟩; omega
              rw [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
              intro h1; rw [ite_eq_right_iff]; intro h2
              exact absurd ⟨h1.2, h2.2⟩ hne'
            · simp
          · simp [Finset.mem_filter, hz]
        · intro hnot; exact absurd hmem_ab hnot
      · simp only [htot, ↓reduceIte]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hab
        by_cases hz : p.2.2 ^ 2 = (ab.1 : ℤ)
        · simp only [Finset.mem_filter, hz, and_true]; split_ifs
          · rw [one_mul]; refine Finset.sum_eq_zero fun cd hcd ↦ ?_
            rw [Finset.mem_antidiagonal] at hcd
            have hne' : ¬ (3 * p.1 ^ 2 - p.1 = (cd.1 : ℤ) ∧
                3 * p.2.1 ^ 2 - p.2.1 = (cd.2 : ℤ)) := by rintro ⟨h1, h2⟩; omega
            rw [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
            intro h1; rw [ite_eq_right_iff]; intro h2
            exact absurd ⟨h1.2, h2.2⟩ hne'
          · simp
        · simp [Finset.mem_filter, hz]
    rw [eoSmallASolFinset, Finset.card_filter,
      Finset.sum_congr rfl fun p hp ↦ (hsum_box p hp).symm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cd hcd ↦ ?_
    rw [Finset.mem_antidiagonal] at hcd
    dsimp only [B]
    simp_rw [Finset.sum_product]
    refine (sum_triple_prod_factor
      (fun z ↦ if z ∈ (Finset.Icc (-(ab.1 : ℤ)) ab.1).filter (fun z : ℤ ↦ z ^ 2 = (ab.1 : ℤ))
        then 1 else 0)
      (fun x ↦ if x ∈ (Finset.Icc (-(cd.1 : ℤ)) cd.1).filter
        (fun x : ℤ ↦ 3 * x ^ 2 - x = (cd.1 : ℤ)) then 1 else 0)
      (fun y ↦ if y ∈ (Finset.Icc (-(cd.2 : ℤ)) cd.2).filter
        (fun y : ℤ ↦ 3 * y ^ 2 - y = (cd.2 : ℤ)) then 1 else 0)
      (Finset.Icc (-(n : ℤ)) n)).trans ?_
    have hs1 : (Finset.Icc (-(ab.1 : ℤ)) ab.1).filter (fun z : ℤ ↦ z ^ 2 = (ab.1 : ℤ)) ⊆
        Finset.Icc (-(n : ℤ)) n := fun z hz ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hz; rw [Finset.mem_Icc]; omega
    have hs2 : (Finset.Icc (-(cd.1 : ℤ)) cd.1).filter (fun x : ℤ ↦ 3 * x ^ 2 - x = (cd.1 : ℤ)) ⊆
        Finset.Icc (-(n : ℤ)) n := fun x hx ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hx; rw [Finset.mem_Icc]; omega
    have hs3 : (Finset.Icc (-(cd.2 : ℤ)) cd.2).filter (fun y : ℤ ↦ 3 * y ^ 2 - y = (cd.2 : ℤ)) ⊆
        Finset.Icc (-(n : ℤ)) n := fun y hy ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hy; rw [Finset.mem_Icc]; omega
    rw [← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hs1, Finset.inter_eq_right.mpr hs2, Finset.inter_eq_right.mpr hs3]
  exact_mod_cast hcard

/-- Generating series identity $f(X) = \varphi(X) \theta_{\mathrm{dp}}(X)^2$ (`main.tex`
lines 288–290). -/
theorem eoSmallASeries_eq (R : Type*) [CommRing R] :
    eoSmallASeries R = ramanujanPhi R * thetaDoublePentagonal R ^ 2 := by
  have h := congrArg (map (Int.castRingHom R)) eoSmallASeries_int_eq
  have hphi : map (Int.castRingHom R) (ramanujanPhi ℤ) = ramanujanPhi R := by
    ext n; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]; split_ifs <;> simp
  have htdp : map (Int.castRingHom R) (thetaDoublePentagonal ℤ) = thetaDoublePentagonal R := by
    ext n; rw [thetaDoublePentagonal_def, thetaDoublePentagonal_def, coeff_map, coeff_expand,
      coeff_expand]
    split_ifs <;> simp
  simpa only [map_mul, map_pow, map_eoSmallASeries, hphi, htdp] using h

/-- Finite set of integral solutions $(x, y, z) \in \mathbb{Z}^3$ to
$(6x + 1)^2 + (6y + 1)^2 + 12z^2 = n$, counting $A(n)$. -/
def eoASolFinset (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)).filter
    fun p ↦ (6 * p.1 + 1) ^ 2 + (6 * p.2.1 + 1) ^ 2 + 12 * p.2.2 ^ 2 = (n : ℤ)

/-- Coefficient $A(n)$ of $q^n$ in $F(q) = q^2 f(q^{12}) =
\sum_{x, y, z \in \mathbb{Z}} q^{(6x+1)^2 + (6y+1)^2 + 12z^2}$. -/
def eoACoeff (n : ℕ) : ℕ := (eoASolFinset n).card

lemma eoACoeff_def (n : ℕ) : eoACoeff n = (eoASolFinset n).card := rfl

@[simp, grind =]
lemma mem_eoASolFinset_iff {n : ℕ} {p : ℤ × ℤ × ℤ} :
    p ∈ eoASolFinset n ↔ (6 * p.1 + 1) ^ 2 + (6 * p.2.1 + 1) ^ 2 + 12 * p.2.2 ^ 2 = (n : ℤ) := by
  simp only [eoASolFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have h1 := sq_le_six_add_one_sq p.1
  have h2 := sq_le_six_add_one_sq p.2.1
  have hx : p.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg (6 * p.2.1 + 1), sq_nonneg p.2.2]
  have hy : p.2.1 ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg (6 * p.1 + 1), sq_nonneg p.2.2]
  have hz : p.2.2 ^ 2 ≤ (n : ℤ) := by
    nlinarith [sq_nonneg (6 * p.1 + 1), sq_nonneg (6 * p.2.1 + 1)]
  exact ⟨abs_le_of_sq_le_natCast hx, abs_le_of_sq_le_natCast hy, abs_le_of_sq_le_natCast hz⟩

/-- Zero-extension of $A(n)$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
def eoAInt (n : ℤ) : ℤ := Int.extendZero (fun k ↦ (eoACoeff k : ℤ)) n

lemma eoAInt_def (n : ℤ) : eoAInt n = Int.extendZero (fun k ↦ (eoACoeff k : ℤ)) n := rfl

@[simp, grind =]
lemma eoAInt_natCast (n : ℕ) : eoAInt (n : ℤ) = eoACoeff n := by
  simp [eoAInt_def]

@[simp, grind =]
lemma eoAInt_of_neg {n : ℤ} (hn : n < 0) : eoAInt n = 0 := by
  simp [eoAInt_def, hn]

/-- Generating power series $F(X) = \sum_{n=0}^{\infty} A(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def eoASeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ (eoACoeff n : R)

lemma eoASeries_def (R : Type*) [Semiring R] :
    eoASeries R = mk fun n ↦ (eoACoeff n : R) := rfl

@[simp, grind =]
lemma coeff_eoASeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (eoASeries R) = (eoACoeff n : R) := coeff_mk n _

@[simp, grind =]
lemma map_eoASeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (eoASeries R) = eoASeries S := by
  ext n; simp

/-- Coefficient relation $a(n) = A(12n + 2)$. -/
theorem eoSmallACoeff_eq_eoACoeff (n : ℕ) : eoSmallACoeff n = eoACoeff (12 * n + 2) := by
  rw [eoSmallACoeff_def, eoACoeff_def]
  refine Finset.card_bij (fun p _ ↦ (-p.1, -p.2.1, p.2.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_eoSmallASolFinset_iff] at hp
    rw [mem_eoASolFinset_iff]; push_cast
    have hid : (6 * -p.1 + 1) ^ 2 + (6 * -p.2.1 + 1) ^ 2 + 12 * p.2.2 ^ 2 =
        12 * ((3 * p.1 ^ 2 - p.1) + (3 * p.2.1 ^ 2 - p.2.1) + p.2.2 ^ 2) + 2 := by ring
    linarith
  · rintro ⟨x1, y1, z1⟩ _ ⟨x2, y2, z2⟩ _ heq
    simp only [Prod.mk.injEq, neg_inj] at heq ⊢
    exact heq
  · intro q hq
    rw [mem_eoASolFinset_iff] at hq; push_cast at hq
    refine ⟨(-q.1, -q.2.1, q.2.2), ?_, by simp⟩
    rw [mem_eoSmallASolFinset_iff]
    have hid : (6 * q.1 + 1) ^ 2 + (6 * q.2.1 + 1) ^ 2 + 12 * q.2.2 ^ 2 =
        12 * ((3 * (-q.1) ^ 2 - (-q.1)) + (3 * (-q.2.1) ^ 2 - (-q.2.1)) + q.2.2 ^ 2) + 2 := by ring
    linarith

/-- Vanishing of $A(n)$ outside $n \equiv 2 \pmod{12}$ (`main.tex` line 299). -/
theorem eoACoeff_eq_zero_of_emod_twelve_ne_two {n : ℕ} (hn : n % 12 ≠ 2) : eoACoeff n = 0 := by
  rw [eoACoeff_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_eoASolFinset_iff] at hp
  have hid : (n : ℤ) =
      12 * ((3 * p.1 ^ 2 + p.1) + (3 * p.2.1 ^ 2 + p.2.1) + p.2.2 ^ 2) + 2 := by linarith
  omega

/-- Series relation $F(X) = X^2 f(X^{12})$ (`main.tex` line 293). -/
theorem eoASeries_eq (R : Type*) [CommRing R] :
    eoASeries R = (X : R⟦X⟧) ^ 2 * expand 12 (by decide) (eoSmallASeries R) := by
  ext n
  rw [coeff_eoASeries, coeff_X_pow_mul']
  split_ifs with hle
  · by_cases hd : 12 ∣ n - 2
    · obtain ⟨k, hk⟩ := hd
      have hn : n = 12 * k + 2 := by omega
      subst hn
      rw [show 12 * k + 2 - 2 = 12 * k by omega, coeff_expand_mul, coeff_eoSmallASeries,
        eoSmallACoeff_eq_eoACoeff]
    · rw [coeff_expand_of_not_dvd 12 (by decide) _ hd,
        eoACoeff_eq_zero_of_emod_twelve_ne_two (by omega), Nat.cast_zero]
  · rw [eoACoeff_eq_zero_of_emod_twelve_ne_two (by omega), Nat.cast_zero]

private lemma sq_emod_twelve_cases (x : ℤ) :
    (x ^ 2 % 12 = 1 ∧ (x % 6 = 1 ∨ x % 6 = 5)) ∨
      (x ^ 2 % 12 ≠ 1 ∧ (x ^ 2 % 12 = 0 ∨ x ^ 2 % 12 = 4 ∨ x ^ 2 % 12 = 9)) := by
  have hx : 6 * (x / 6) + x % 6 = x := by omega
  have hsq : x ^ 2 = 12 * (3 * (x / 6) ^ 2 + (x / 6) * (x % 6)) + (x % 6) ^ 2 := by
    calc x ^ 2 = (6 * (x / 6) + x % 6) ^ 2 := by rw [hx]
      _ = 12 * (3 * (x / 6) ^ 2 + (x / 6) * (x % 6)) + (x % 6) ^ 2 := by ring
  have hr0 : 0 ≤ x % 6 := Int.emod_nonneg x (by decide)
  have hr6 : x % 6 < 6 := Int.emod_lt_of_pos x (by decide)
  interval_cases hr : x % 6 <;>
    simp only [hsq, Int.mul_add_emod_self_left] <;> norm_num

private lemma three_sq_emod_twelve_cases (z : ℤ) :
    ((3 * z ^ 2) % 12 = 0 ∧ z % 2 = 0) ∨ ((3 * z ^ 2) % 12 = 3 ∧ z % 2 = 1) := by
  have hz : 2 * (z / 2) + z % 2 = z := by omega
  have hsq : 3 * z ^ 2 = 12 * ((z / 2) ^ 2 + (z / 2) * (z % 2)) + 3 * (z % 2) ^ 2 := by
    calc 3 * z ^ 2 = 3 * (2 * (z / 2) + z % 2) ^ 2 := by rw [hz]
      _ = 12 * ((z / 2) ^ 2 + (z / 2) * (z % 2)) + 3 * (z % 2) ^ 2 := by ring
  have hr0 : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  have hr2 : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
  interval_cases hr : z % 2 <;>
    simp only [hsq, Int.mul_add_emod_self_left] <;> norm_num

/-- Identity $4A(n) = r_{1,1,3}(n)$ for $n \equiv 2 \pmod{12}$. -/
theorem four_mul_eoACoeff {n : ℕ} (hn : n % 12 = 2) : 4 * eoACoeff n = r113 n := by
  rw [eoACoeff_def, r113_def]
  have h4 : 4 * (eoASolFinset n).card =
      ((Finset.univ : Finset (Bool × Bool)) ×ˢ eoASolFinset n).card := by
    rw [Finset.card_product]; simp
  rw [h4]
  let decode : (Bool × Bool) × (ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ :=
    fun s ↦ ((if s.1.1 then 1 else -1) * (6 * s.2.1 + 1),
      (if s.1.2 then 1 else -1) * (6 * s.2.2.1 + 1), 2 * s.2.2.2)
  refine Finset.card_bij (fun s _ ↦ decode s) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_product, mem_eoASolFinset_iff] at hs
    rw [mem_r113SolFinset_iff]
    dsimp only [decode]
    have hsx : ((if s.1.1 then (1 : ℤ) else -1) * (6 * s.2.1 + 1)) ^ 2 = (6 * s.2.1 + 1) ^ 2 := by
      cases s.1.1 <;> simp; ring
    have hsy : ((if s.1.2 then (1 : ℤ) else -1) * (6 * s.2.2.1 + 1)) ^ 2 =
        (6 * s.2.2.1 + 1) ^ 2 := by
      cases s.1.2 <;> simp; ring
    linarith [hs.2]
  · intro s₁ _ s₂ _ heq
    simp only [decode, Prod.mk.injEq] at heq
    obtain ⟨hx, hy, hz⟩ := heq
    have hsx : s₁.1.1 = s₂.1.1 := by
      have hm := congrArg (· % 6) hx
      cases hb1 : s₁.1.1 <;> cases hb2 : s₂.1.1 <;> simp [hb1, hb2] at hm <;> rfl
    have hsy : s₁.1.2 = s₂.1.2 := by
      have hm := congrArg (· % 6) hy
      cases hb1 : s₁.1.2 <;> cases hb2 : s₂.1.2 <;> simp [hb1, hb2] at hm <;> rfl
    rcases s₁ with ⟨⟨sx1, sy1⟩, ⟨x1, y1, z1⟩⟩
    rcases s₂ with ⟨⟨sx2, sy2⟩, ⟨x2, y2, z2⟩⟩
    dsimp only at hsx hsy hx hy hz
    subst hsx; subst hsy
    have hx' : x1 = x2 := by cases sx1 <;> simp at hx <;> omega
    have hy' : y1 = y2 := by cases sy1 <;> simp at hy <;> omega
    have hz' : z1 = z2 := by omega
    subst hx'; subst hy'; subst hz'; rfl
  · intro q hq
    rw [mem_r113SolFinset_iff] at hq
    have hmod : (q.1 ^ 2 + q.2.1 ^ 2 + 3 * q.2.2 ^ 2) % 12 = 2 := by omega
    have hx_cases := sq_emod_twelve_cases q.1
    have hy_cases := sq_emod_twelve_cases q.2.1
    have hz_cases := three_sq_emod_twelve_cases q.2.2
    have hcongr : (q.1 ^ 2 % 12 + q.2.1 ^ 2 % 12 + (3 * q.2.2 ^ 2) % 12) % 12 = 2 := by omega
    rcases hx_cases with ⟨_, hx6⟩ | ⟨_, hx_bad⟩
    · rcases hy_cases with ⟨_, hy6⟩ | ⟨_, hy_bad⟩
      · rcases hz_cases with ⟨_, hz2⟩ | ⟨hz_bad, _⟩
        · have hex_x : ∃ (sx : Bool) (x' : ℤ), (if sx then 1 else -1) * (6 * x' + 1) = q.1 := by
            rcases hx6 with hx1 | hx5
            · refine ⟨true, q.1 / 6, ?_⟩; simp; omega
            · refine ⟨false, (-q.1) / 6, ?_⟩; simp; omega
          have hex_y : ∃ (sy : Bool) (y' : ℤ), (if sy then 1 else -1) * (6 * y' + 1) = q.2.1 := by
            rcases hy6 with hy1 | hy5
            · refine ⟨true, q.2.1 / 6, ?_⟩; simp; omega
            · refine ⟨false, (-q.2.1) / 6, ?_⟩; simp; omega
          obtain ⟨sx, x', hx'⟩ := hex_x
          obtain ⟨sy, y', hy'⟩ := hex_y
          refine ⟨((sx, sy), (x', y', q.2.2 / 2)), ?_, ?_⟩
          · rw [Finset.mem_product, mem_eoASolFinset_iff]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h6x : (6 * x' + 1) ^ 2 = q.1 ^ 2 := by
              rw [← hx']; cases sx <;> simp; ring
            have h6y : (6 * y' + 1) ^ 2 = q.2.1 ^ 2 := by
              rw [← hy']; cases sy <;> simp; ring
            have h2z : 12 * (q.2.2 / 2) ^ 2 = 3 * q.2.2 ^ 2 := by
              have hdiv : 2 * (q.2.2 / 2) = q.2.2 := by omega
              calc 12 * (q.2.2 / 2) ^ 2 = 3 * (2 * (q.2.2 / 2)) ^ 2 := by ring
                _ = 3 * q.2.2 ^ 2 := by rw [hdiv]
            linarith
          · dsimp only [decode]; rw [hx', hy']; ext <;> simp; omega
        · omega
      · omega
    · omega

/-- Piece-wise form $4A(n) = \text{if } n \equiv 2 \pmod{12} \text{ then } r_{1,1,3}(n)
\text{ else } 0$. -/
theorem four_mul_eoACoeff_eq_ite (n : ℕ) :
    4 * eoACoeff n = if n % 12 = 2 then r113 n else 0 := by
  split_ifs with h
  · exact four_mul_eoACoeff h
  · rw [eoACoeff_eq_zero_of_emod_twelve_ne_two h, mul_zero]

/-- Base evaluation $A(2) = 1$ (Theorem 3.1(i)). -/
@[simp, grind =]
theorem eoACoeff_two : eoACoeff 2 = 1 := by
  rw [show (2 : ℕ) = 12 * 0 + 2 from rfl, ← eoSmallACoeff_eq_eoACoeff, eoSmallACoeff_zero]

end SequencesSmallAAndBigA

/-! ### Auxiliary Sequence $b(n)$ and Modulo-4 Bridges (Lemma 4.1 and Theorem 4.2) -/

section CongruenceBridges

/-- Coefficient $b(n)$ of $q^n$ in $J_1(q)^2 J_2(q) = \varphi(-q) J_2(q)^2$. -/
noncomputable def eoSmallBCoeff (n : ℕ) : ℤ := coeff n (jacobiJ ℤ 1 ^ 2 * jacobiJ ℤ 2)

lemma eoSmallBCoeff_def (n : ℕ) :
    eoSmallBCoeff n = coeff n (jacobiJ ℤ 1 ^ 2 * jacobiJ ℤ 2) := rfl

/-- Zero-extension of $b(n)$ from $\mathbb{N}$ to $\mathbb{Z}$. -/
noncomputable def eoSmallBInt (n : ℤ) : ℤ := Int.extendZero eoSmallBCoeff n

lemma eoSmallBInt_def (n : ℤ) : eoSmallBInt n = Int.extendZero eoSmallBCoeff n := rfl

@[simp, grind =]
lemma eoSmallBInt_natCast (n : ℕ) : eoSmallBInt (n : ℤ) = eoSmallBCoeff n := by
  simp [eoSmallBInt_def]

@[simp, grind =]
lemma eoSmallBInt_of_neg {n : ℤ} (hn : n < 0) : eoSmallBInt n = 0 := by
  simp [eoSmallBInt_def, hn]

/-- Generating power series $\sum_{n=0}^{\infty} b(n) X^n = J_1(X)^2 J_2(X) \in R\llbracket X
\rrbracket$. -/
noncomputable def eoSmallBSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  jacobiJ R 1 ^ 2 * jacobiJ R 2

lemma eoSmallBSeries_def (R : Type*) [CommRing R] :
    eoSmallBSeries R = jacobiJ R 1 ^ 2 * jacobiJ R 2 := rfl

@[simp, grind =]
lemma map_eoSmallBSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (eoSmallBSeries R) = eoSmallBSeries S := by
  rw [eoSmallBSeries_def, eoSmallBSeries_def, map_mul, map_pow, map_jacobiJ, map_jacobiJ]

@[simp, grind =]
lemma coeff_eoSmallBSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (eoSmallBSeries R) = (eoSmallBCoeff n : R) := by
  have h : coeff n (map (Int.castRingHom R) (eoSmallBSeries ℤ)) = (eoSmallBCoeff n : R) := by
    rw [coeff_map, eoSmallBCoeff_def]
    rfl
  rwa [map_eoSmallBSeries] at h

/-- Theta-product form $\sum_{n=0}^{\infty} b(n) X^n = \varphi(-X) J_2(X)^2$. -/
theorem eoSmallBSeries_eq_theta (R : Type*) [CommRing R] :
    eoSmallBSeries R = rescale (-1) (ramanujanPhi R) * jacobiJ R 2 ^ 2 := by
  calc eoSmallBSeries R
      = jacobiJ R 1 ^ 2 * jacobiJ R 2 := rfl
    _ = (rescale (-1) (ramanujanPhi R) * jacobiJ R 2) * jacobiJ R 2 := by
      rw [rescale_neg_one_ramanujanPhi_mul_jacobiJ_two]
    _ = rescale (-1) (ramanujanPhi R) * jacobiJ R 2 ^ 2 := by ring

private lemma ramanujanPhi_zmod_four_eq_rescale :
    ramanujanPhi (ZMod 4) = rescale (-1) (ramanujanPhi (ZMod 4)) := by
  ext n
  rw [coeff_rescale, coeff_ramanujanPhi]
  split_ifs with hn0 hsq
  · subst hn0; simp
  · rcases neg_one_pow_eq_or (ZMod 4) n with h | h <;> rw [h] <;> decide
  · simp

private lemma thetaDoublePentagonal_sq_zmod_four_eq :
    thetaDoublePentagonal (ZMod 4) ^ 2 = jacobiJ (ZMod 4) 2 ^ 2 := by
  have heven : ∀ n : ℕ, (2 : ℤ) ∣ coeff n (thetaDoublePentagonal ℤ - jacobiJ ℤ 2) := by
    intro n
    rw [map_sub, thetaDoublePentagonal_def, jacobiJ_def, coeff_expand, coeff_expand]
    split_ifs with hd
    · rw [coeff_mk]
      generalize coeff (n / 2) (pentagonalSeries ℤ) = x
      refine ⟨x * (x - 1) / 2, ?_⟩
      have h2 : Even (x * (x - 1)) := by
        rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; exact ⟨k * (2 * k - 1), by ring⟩
        · rw [hk]; exact ⟨(2 * k + 1) * k, by ring⟩
      obtain ⟨c, hc⟩ := h2
      have hmul : x ^ 2 - x = x * (x - 1) := by ring
      have hdiv : x * (x - 1) = 2 * (x * (x - 1) / 2) :=
        (Int.mul_ediv_cancel' ⟨c, by linarith⟩).symm
      exact hmul.trans hdiv
    · simp
  let g : ℤ⟦X⟧ := mk fun n ↦ coeff n (thetaDoublePentagonal ℤ - jacobiJ ℤ 2) / 2
  have hdiff : thetaDoublePentagonal ℤ - jacobiJ ℤ 2 = (2 : ℤ⟦X⟧) * g := by
    ext n
    rw [coeff_mul]
    have h0 : ∀ a ∈ Finset.antidiagonal n, a ≠ (0, n) →
        coeff a.1 (2 : ℤ⟦X⟧) * coeff a.2 g = 0 := by
      intro a ha hne
      rw [Finset.mem_antidiagonal] at ha
      have ha1 : a.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by omega))
      have hc : coeff a.1 (2 : ℤ⟦X⟧) = 0 := by
        rw [← map_ofNat C 2, coeff_C]; simp [ha1]
      rw [hc, zero_mul]
    rw [Finset.sum_eq_single (0, n) h0
      (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h)]
    have hc2 : coeff 0 (2 : ℤ⟦X⟧) = 2 := by rw [← map_ofNat C 2, coeff_C]; simp
    dsimp only [g]
    rw [hc2, coeff_mk, Int.mul_ediv_cancel' (heven n)]
  have hsq_int : thetaDoublePentagonal ℤ ^ 2 - jacobiJ ℤ 2 ^ 2 =
      (4 : ℤ⟦X⟧) * (g * (g + jacobiJ ℤ 2)) := by
    have hsum : thetaDoublePentagonal ℤ + jacobiJ ℤ 2 = (2 : ℤ⟦X⟧) * (g + jacobiJ ℤ 2) := by
      calc thetaDoublePentagonal ℤ + jacobiJ ℤ 2
          = (thetaDoublePentagonal ℤ - jacobiJ ℤ 2) + (2 : ℤ⟦X⟧) * jacobiJ ℤ 2 := by ring
        _ = (2 : ℤ⟦X⟧) * g + (2 : ℤ⟦X⟧) * jacobiJ ℤ 2 := by rw [hdiff]
        _ = (2 : ℤ⟦X⟧) * (g + jacobiJ ℤ 2) := by ring
    calc thetaDoublePentagonal ℤ ^ 2 - jacobiJ ℤ 2 ^ 2
        = (thetaDoublePentagonal ℤ - jacobiJ ℤ 2) * (thetaDoublePentagonal ℤ + jacobiJ ℤ 2) := by
            ring
      _ = ((2 : ℤ⟦X⟧) * g) * ((2 : ℤ⟦X⟧) * (g + jacobiJ ℤ 2)) := by rw [hdiff, hsum]
      _ = (4 : ℤ⟦X⟧) * (g * (g + jacobiJ ℤ 2)) := by ring
  have hmod4 := congrArg (map (Int.castRingHom (ZMod 4))) hsq_int
  have htdp : map (Int.castRingHom (ZMod 4)) (thetaDoublePentagonal ℤ) =
      thetaDoublePentagonal (ZMod 4) := by
    ext n; rw [thetaDoublePentagonal_def, thetaDoublePentagonal_def, coeff_map, coeff_expand,
      coeff_expand]
    split_ifs <;> simp
  have hfour : map (Int.castRingHom (ZMod 4)) (4 : ℤ⟦X⟧) = 0 := by
    rw [← map_ofNat C 4, map_C, map_ofNat, show (4 : ZMod 4) = 0 from rfl, map_zero]
  rw [map_sub, map_pow, map_pow, htdp, map_jacobiJ, map_mul, hfour, zero_mul,
    sub_eq_zero] at hmod4
  exact hmod4

/-- Generating-series congruence $f(X) \equiv \sum_{n=0}^{\infty} b(n) X^n \pmod 4$. -/
theorem eoSmallASeries_zmod_four_eq_eoSmallBSeries :
    eoSmallASeries (ZMod 4) = eoSmallBSeries (ZMod 4) := by
  rw [eoSmallASeries_eq, eoSmallBSeries_eq_theta, ← ramanujanPhi_zmod_four_eq_rescale,
    thetaDoublePentagonal_sq_zmod_four_eq]

/-- Lemma 4.1: $a(n) \equiv b(n) \pmod 4$ for every $n \in \mathbb{N}$.
-/
theorem eoSmallACoeff_modEq_eoSmallBCoeff (n : ℕ) :
    (eoSmallACoeff n : ℤ) ≡ eoSmallBCoeff n [ZMOD 4] := by
  have h := congrArg (coeff n) eoSmallASeries_zmod_four_eq_eoSmallBSeries
  rw [coeff_eoSmallASeries, coeff_eoSmallBSeries] at h
  exact (ZMod.intCast_eq_intCast_iff (eoSmallACoeff n : ℤ) (eoSmallBCoeff n) 4).mp
    (by simpa using h)

/-- Lemma 4.1: $a(n) \equiv b(n) \pmod 4$ for every $n \in \mathbb{Z}$.
-/
theorem eoSmallAInt_modEq_eoSmallBInt (n : ℤ) :
    eoSmallAInt n ≡ eoSmallBInt n [ZMOD 4] := by
  rcases lt_or_ge n 0 with hn | hn
  · simp [hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simpa using eoSmallACoeff_modEq_eoSmallBCoeff k

/-- Generating-series bridge $\sum_{n=0}^{\infty} \overline{\mathcal{EO}}(n) X^n \equiv
\sum_{n=0}^{\infty} b(n) X^{2n} \pmod 4$ (`main.tex` line 479). -/
theorem eoBarSeries_zmod_four_eq_expand_two :
    eoBarSeries (ZMod 4) = expand 2 (NeZero.ne 2) (eoSmallBSeries (ZMod 4)) := by
  rw [eoBarSeries_zmod_four, eoSmallBSeries_def, map_mul, map_pow, expand_jacobiJ, expand_jacobiJ]

/-- Theorem 4.2: $\overline{\mathcal{EO}}(n) \equiv A(6n + 2) \pmod 4$
for every $n \in \mathbb{N}$. -/
theorem eoBarCount_modEq_eoACoeff (n : ℕ) :
    eoBarCount n ≡ eoACoeff (6 * n + 2) [MOD 4] := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h6 : 6 * (2 * k) + 2 = 12 * k + 2 := by ring
    rw [h6, ← eoSmallACoeff_eq_eoACoeff]
    rw [← Int.natCast_modEq_iff]
    have hb : (eoBarCount (2 * k) : ℤ) ≡ eoSmallBCoeff k [ZMOD 4] := by
      have h := congrArg (coeff (2 * k)) eoBarSeries_zmod_four_eq_expand_two
      rw [coeff_eoBarSeries, coeff_expand_mul, coeff_eoSmallBSeries] at h
      exact (ZMod.intCast_eq_intCast_iff (eoBarCount (2 * k) : ℤ) (eoSmallBCoeff k) 4).mp
        (by simpa using h)
    exact hb.trans (eoSmallACoeff_modEq_eoSmallBCoeff k).symm
  · have hmod : (6 * (2 * k + 1) + 2) % 12 ≠ 2 := by omega
    rw [eoBarCount_odd, eoACoeff_eq_zero_of_emod_twelve_ne_two hmod]

/-- Theorem 4.2: $\overline{\mathcal{EO}}(n) \equiv A(6n + 2) \pmod 4$
for every $n \in \mathbb{Z}$. -/
theorem eoBarInt_modEq_eoAInt (n : ℤ) :
    eoBarInt n ≡ eoAInt (6 * n + 2) [ZMOD 4] := by
  rcases lt_or_ge n 0 with hn | hn
  · have h6 : 6 * n + 2 < 0 := by omega
    simp [hn, h6]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h6 : 6 * (k : ℤ) + 2 = ((6 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [eoBarInt_natCast, h6, eoAInt_natCast]
    exact Int.natCast_modEq_iff.mpr (eoBarCount_modEq_eoACoeff k)

end CongruenceBridges

end Papers.arxiv_2110_12682
