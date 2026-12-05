module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.OddOrderCycles
public import Papers.arxiv_2102_08508.CyclicFactorToeplitz
public import Papers.arxiv_2102_08508.BallotFactorGF
public import Papers.arxiv_2102_08508.FactorEulerianFormula

/-!
# Spiro's Refinement, Wang–Zhang Conjecture, and Stanley's Cyclic Factor Series

This module completes the formalization of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian
numbers and ballot permutations* (`arXiv:2102.08508v1`) under standard Lean axioms, proving:

* Theorem 1.2 (`\label{thm:Spiro}`): equality of ballot-descent and odd-order Spiro counts;
* Theorem 3.6 (`\label{pndxyz}`): $P(t, x, y) = t x^2 y\, B(t, x + x y)\, U(t, x, y)$;
* Theorem 1.4 (`\label{thm:WZ}`, Section 4): $b_{n,d}(1, j) + b_{n,d}(j, 1) = 2 p_{n,d}(1, j)$;
* Theorem 4.1 (`\label{RS}`): $P(t, x, y, z) = \frac{2 y}{1 - y z} (P(t, x, z) -
  P(t, x y z, 1 / y))$.

## Main declarations

* `Papers.«arxiv-2102.08508».wangZhaoExponent_eq_oddCyclicSpiroGF`,
  `Papers.«arxiv-2102.08508».ballotEulerianGF_eq_oddOrderSpiroGF`,
  `Papers.«arxiv-2102.08508».ballotEulerian_eq_oddOrderSpiroCount_nat`,
  `Papers.«arxiv-2102.08508».card_ballotPermFinset_descentCount_eq_oddOrder`: Theorem 1.2
  (`\label{thm:Spiro}`).
* `Papers.«arxiv-2102.08508».oddCycleSingleGF_eq_mul_ballotEulerianGF`: Theorem 3.6
  (`\label{pndxyz}`).
* `Papers.«arxiv-2102.08508».ballotFactorGF_eq_two_mul_oddCycleSingleGF`,
  `Papers.«arxiv-2102.08508».symmBallotFactor_eq_two_mul_oddCycleFactorCount_all`,
  `Papers.«arxiv-2102.08508».ballotFactorCount_one_add_symm_eq_two_mul_oddCycleFactorCount`:
  Theorem 1.4 (`\label{thm:WZ}`).
* `Papers.«arxiv-2102.08508».one_sub_y_z_mul_oddCycleFullGF`,
  `Papers.«arxiv-2102.08508».oddCycleFullGF_eq_div`,
  `Papers.«arxiv-2102.08508».toLaurentVar2Of4_oddCycleFullGF`: Theorem 4.1 (`\label{RS}`).

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 162–167 and
  223–231; Section 3.3, lines 733–772; Section 4, lines 774–841).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm
open scoped LaurentPolynomial

/-! ### 1. Theorem 1.2 (`\label{thm:Spiro}`) and Theorem 3.6 (`\label{pndxyz}`) -/

section Theorem12And36

/-- Equality of the Wang–Zhao ballot exponent and the odd-order single-cycle Spiro generating
function over any $\mathbb{Q}$-algebra. -/
theorem wangZhaoExponent_eq_oddCyclicSpiroGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    wangZhaoExponent R = oddCyclicSpiroGF R := by
  ext m
  rw [eq_fin2 m, coeff_wangZhaoExponent, coeff_oddCyclicSpiroGF_eq_eulerianSeq]
  by_cases h1 : m 1 = 1 ∧ m 0 = 0
  · simp [h1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h3 : 3 ≤ m 1 ∧ Odd (m 1) ∧ 1 ≤ m 0
    · obtain ⟨hn3, hodd, hd1⟩ := h3
      have ⟨k, hk⟩ := hodd
      have hcmp : 2 * m 0 < m 1 ↔ 2 * m 0 ≤ m 1 - 1 := by omega
      by_cases hlt : 2 * m 0 < m 1
      · have hle : 2 * m 0 ≤ m 1 - 1 := hcmp.mp hlt
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hn3, hodd, hd1, hlt⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨hn3, hodd, hd1, hle⟩).elim]
        push_cast
        rfl
      · have hnle : ¬ (2 * m 0 ≤ m 1 - 1) := mt hcmp.mpr hlt
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hlt,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hnle]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ h3,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ h3]

/-- Equality of the bivariate ballot and odd-order Spiro generating functions
$B(t, x) = \sum_{n, d} \lvert\{\sigma \in \mathscr{O}_n \mid M(\sigma) = d\}\rvert t^d x^n / n!$
over any $\mathbb{Q}$-algebra. -/
theorem ballotEulerianGF_eq_oddOrderSpiroGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotEulerianGF R = oddOrderSpiroGF R := by
  rw [ballotEulerianGF_eq_formalExp, oddOrderSpiroGF_eq_formalExp,
    wangZhaoExponent_eq_oddCyclicSpiroGF]

/-- Equality of ballot Eulerian numbers and odd-order Spiro counts $b(n, d) = \lvert\{\sigma \in
\mathscr{O}_n \mid M(\sigma) = d\}\rvert$ for all $n, d \in \mathbb{N}$. -/
theorem ballotEulerian_eq_oddOrderSpiroCount_nat (n d : ℕ) :
    ballotEulerian n d = oddOrderSpiroCount n d := by
  have hc := congr_arg (coeff (fin2 d n)) (ballotEulerianGF_eq_oddOrderSpiroGF ℚ)
  rw [coeff_ballotEulerianGF, coeff_oddOrderSpiroGF, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply] at hc
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (ballotEulerian n d : ℚ) = (oddOrderSpiroCount n d : ℚ) :=
    (div_eq_div_iff hfac hfac).mp hc |> fun h ↦ mul_right_cancel₀ hfac h
  exact_mod_cast hq

/-- Equality of ballot-descent and odd-order Spiro counts: for all $n, d \in \mathbb{N}$, the
number of ballot permutations of length $n$ with $d$ descents equals the number of odd-order
permutations $\pi$ of length $n$ with $M(\pi) = d$. -/
theorem card_ballotPermFinset_descentCount_eq_oddOrder (n d : ℕ) :
    ((ballotPermFinset n).filter fun σ ↦ σ.descentCount = d).card =
      ((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d).card := by
  rw [← ballotEulerian_natCast, ← oddOrderSpiroCount_def]
  exact ballotEulerian_eq_oddOrderSpiroCount_nat n d

/-- Factorization of the single-index cyclic factor series over any $\mathbb{Q}$-algebra:
$P(t, x, y) = t x^2 y\, B(t, x + x y)\, U(t, x, y)$. -/
theorem oddCycleSingleGF_eq_mul_ballotEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddCycleSingleGF R =
      X 0 * X 1 ^ 2 * X 2 * subst (substTXAddXY R) (ballotEulerianGF R) * oddSymmRefinedGF R := by
  rw [oddCycleSingleGF_eq_mul_oddOrderSpiroGF, ballotEulerianGF_eq_oddOrderSpiroGF]

end Theorem12And36

/-! ### 2. Theorem 1.4 (`\label{thm:WZ}`): Wang and Zhang's Conjecture -/

section Theorem14

private lemma finsupp_tail_apply {r : ℕ} (m : Fin (r + 1) →₀ ℕ) (i : Fin r) :
    m.tail i = m i.succ := rfl

private lemma finsupp_cons_one {r : ℕ} (a : ℕ) (m : Fin (r + 2) →₀ ℕ) :
    Finsupp.cons a m.tail 1 = m 1 := by
  change Finsupp.cons a m.tail (Fin.succ 0) = m (Fin.succ 0)
  rw [Finsupp.cons_succ]
  rfl

private lemma flipTX_mul_of_supp_le {r : ℕ} {R : Type*} [CommRing R]
    {F G : MvPowerSeries (Fin (r + 2)) R}
    (hF : ∀ m, coeff m F ≠ 0 → m 0 ≤ m 1) (hG : ∀ m, coeff m G ≠ 0 → m 0 ≤ m 1) :
    flipTX (F * G) = flipTX F * flipTX G := by
  ext m
  rw [coeff_flipTX, coeff_mul]
  by_cases hm : m 0 ≤ m 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim, coeff_mul]
    let m' : Fin (r + 2) →₀ ℕ := Finsupp.cons (m 1 - m 0) m.tail
    let S₁ := (Finset.antidiagonal m').filter fun p ↦ p.1 0 ≤ p.1 1 ∧ p.2 0 ≤ p.2 1
    let S₂ := (Finset.antidiagonal m).filter fun p ↦ p.1 0 ≤ p.1 1 ∧ p.2 0 ≤ p.2 1
    have hsub1 : ∑ p ∈ Finset.antidiagonal m', coeff p.1 F * coeff p.2 G =
        ∑ p ∈ S₁, coeff p.1 F * coeff p.2 G := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr
        ⟨hp, hF _ (left_ne_zero_of_mul hne), hG _ (right_ne_zero_of_mul hne)⟩)
    have hsub2 : ∑ p ∈ Finset.antidiagonal m, coeff p.1 (flipTX F) * coeff p.2 (flipTX G) =
        ∑ p ∈ S₂, coeff p.1 (flipTX F) * coeff p.2 (flipTX G) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      rw [coeff_flipTX, coeff_flipTX]
      by_cases h1 : p.1 0 ≤ p.1 1
      · have h2 : ¬ (p.2 0 ≤ p.2 1) := fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
    rw [hsub1, hsub2]
    let φ : (Fin (r + 2) →₀ ℕ) × (Fin (r + 2) →₀ ℕ) →
        (Fin (r + 2) →₀ ℕ) × (Fin (r + 2) →₀ ℕ) := fun p ↦
      (Finsupp.cons (p.1 1 - p.1 0) p.1.tail, Finsupp.cons (p.2 1 - p.2 0) p.2.tail)
    have hφ0 (p : (Fin (r + 2) →₀ ℕ) × (Fin (r + 2) →₀ ℕ)) :
        (φ p).1 0 = p.1 1 - p.1 0 ∧ (φ p).2 0 = p.2 1 - p.2 0 :=
      ⟨Finsupp.cons_zero _ _, Finsupp.cons_zero _ _⟩
    have hφ1 (p : (Fin (r + 2) →₀ ℕ) × (Fin (r + 2) →₀ ℕ)) :
        (φ p).1 1 = p.1 1 ∧ (φ p).2 1 = p.2 1 :=
      ⟨finsupp_cons_one _ _, finsupp_cons_one _ _⟩
    have hφ_succ (p : (Fin (r + 2) →₀ ℕ) × (Fin (r + 2) →₀ ℕ)) (s : Fin (r + 1)) :
        (φ p).1 s.succ = p.1 s.succ ∧ (φ p).2 s.succ = p.2 s.succ :=
      ⟨by simp [φ, finsupp_tail_apply], by simp [φ, finsupp_tail_apply]⟩
    refine Finset.sum_bij (fun p _ ↦ φ p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hanti, h1, h2⟩ := Finset.mem_filter.mp hp
      have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
      have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
      simp only [Finsupp.add_apply, m', Finsupp.cons_zero, finsupp_cons_one] at hp0 hp1
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Finsupp.ext fun i ↦ ?_), ?_⟩
      · refine Fin.cases ?_ (fun s ↦ ?_) i
        · simp only [Finsupp.add_apply, (hφ0 p).1, (hφ0 p).2]
          omega
        · have hs := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) s.succ
          simp only [Finsupp.add_apply, m', Finsupp.cons_succ, finsupp_tail_apply,
            (hφ_succ p s).1, (hφ_succ p s).2] at hs ⊢
          exact hs
      · exact ⟨by rw [(hφ0 p).1, (hφ1 p).1]; omega, by rw [(hφ0 p).2, (hφ1 p).2]; omega⟩
    · intro p hp q hq heq
      obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hfst := (Prod.mk.inj heq).1
      have hsnd := (Prod.mk.inj heq).2
      refine Prod.ext (Finsupp.ext fun i ↦ Fin.cases ?_ (fun s ↦ ?_) i)
        (Finsupp.ext fun i ↦ Fin.cases ?_ (fun s ↦ ?_) i)
      · have h0 := DFunLike.congr_fun hfst 0
        have h1 := DFunLike.congr_fun hfst 1
        rw [(hφ0 p).1, (hφ0 q).1] at h0
        rw [(hφ1 p).1, (hφ1 q).1] at h1
        omega
      · have hs := DFunLike.congr_fun hfst s.succ
        rwa [(hφ_succ p s).1, (hφ_succ q s).1] at hs
      · have h0 := DFunLike.congr_fun hsnd 0
        have h1 := DFunLike.congr_fun hsnd 1
        rw [(hφ0 p).2, (hφ0 q).2] at h0
        rw [(hφ1 p).2, (hφ1 q).2] at h1
        omega
      · have hs := DFunLike.congr_fun hsnd s.succ
        rwa [(hφ_succ p s).2, (hφ_succ q s).2] at hs
    · rintro q hq
      obtain ⟨hanti, hq1, hq2⟩ := Finset.mem_filter.mp hq
      refine ⟨φ q, Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (Finsupp.ext fun i ↦ ?_), ?_⟩,
        Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_)⟩
      · refine Fin.cases ?_ (fun s ↦ ?_) i
        · have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 0
          have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) 1
          simp only [Finsupp.add_apply, m', Finsupp.cons_zero, (hφ0 q).1, (hφ0 q).2] at h0 h1 ⊢
          omega
        · have hs := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hanti) s.succ
          simp only [Finsupp.add_apply, m', Finsupp.cons_succ, finsupp_tail_apply,
            (hφ_succ q s).1, (hφ_succ q s).2] at hs ⊢
          exact hs
      · exact ⟨by rw [(hφ0 q).1, (hφ1 q).1]; omega, by rw [(hφ0 q).2, (hφ1 q).2]; omega⟩
      · refine Fin.cases ?_ (fun s ↦ (hφ_succ q s).1) i
        rw [(hφ0 (φ q)).1, (hφ0 q).1, (hφ1 q).1]
        omega
      · refine Fin.cases ?_ (fun s ↦ (hφ_succ q s).2) i
        rw [(hφ0 (φ q)).2, (hφ0 q).2, (hφ1 q).2]
        omega
    · intro p hp
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      rw [coeff_flipTX, coeff_flipTX,
        ite_eq_left_iff.mpr fun h ↦ (h (by rw [(hφ0 p).1, (hφ1 p).1]; omega)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by rw [(hφ0 p).2, (hφ1 p).2]; omega)).elim]
      have hL1 : Finsupp.cons ((φ p).1 1 - (φ p).1 0) (φ p).1.tail = p.1 := by
        ext i; refine Fin.cases ?_ (fun s ↦ ?_) i
        · rw [Finsupp.cons_zero, (hφ0 p).1, (hφ1 p).1]; omega
        · rw [Finsupp.cons_succ, finsupp_tail_apply, (hφ_succ p s).1]
      have hL2 : Finsupp.cons ((φ p).2 1 - (φ p).2 0) (φ p).2.tail = p.2 := by
        ext i; refine Fin.cases ?_ (fun s ↦ ?_) i
        · rw [Finsupp.cons_zero, (hφ0 p).2, (hφ1 p).2]; omega
        · rw [Finsupp.cons_succ, finsupp_tail_apply, (hφ_succ p s).2]
      rw [hL1, hL2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp (by convert hp)
    have h0 := DFunLike.congr_fun hpadd 0
    have h1 := DFunLike.congr_fun hpadd 1
    simp only [Finsupp.add_apply] at h0 h1
    rw [coeff_flipTX, coeff_flipTX]
    by_cases h1le : p.1 0 ≤ p.1 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1le).elim,
        ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1le, zero_mul]

private lemma supp_le_mul {r : ℕ} {R : Type*} [Semiring R]
    {F G : MvPowerSeries (Fin (r + 2)) R}
    (hF : ∀ m, coeff m F ≠ 0 → m 0 ≤ m 1) (hG : ∀ m, coeff m G ≠ 0 → m 0 ≤ m 1) :
    ∀ m, coeff m (F * G) ≠ 0 → m 0 ≤ m 1 := by
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
  have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
  simp only [Finsupp.add_apply] at h0 h1
  have h1le := hF p.1 (left_ne_zero_of_mul hpne)
  have h2le := hG p.2 (right_ne_zero_of_mul hpne)
  omega

private lemma supp_le_X0_X1_sq_X2 (R : Type*) [CommRing R] :
    ∀ m : Fin 3 →₀ ℕ, coeff m (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) ≠ 0 → m 0 ≤ m 1 := by
  intro m hm
  have hmon : (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = monomial (fin3 1 2 1) 1 := by
    rw [X_pow_eq, show (X 0 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 0 1) 1 from rfl,
      show (X 2 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  rw [hmon, coeff_monomial] at hm
  split_ifs at hm with h
  · rw [h]; simp
  · exact (hm rfl).elim

private lemma flipTX_X0_X1_sq_X2 (R : Type*) [CommRing R] :
    flipTX (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = X 0 * X 1 ^ 2 * X 2 := by
  have hmon : (X 0 * X 1 ^ 2 * X 2 : MvPowerSeries (Fin 3) R) = monomial (fin3 1 2 1) 1 := by
    rw [X_pow_eq, show (X 0 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 0 1) 1 from rfl,
      show (X 2 : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  ext m
  rw [eq_fin3 m]
  generalize m 0 = d, m 1 = n, m 2 = j
  have hm0 : (fin3 d n j) (0 : Fin (1 + 2)) = d := fin3_apply_zero d n j
  have hm1 : (fin3 d n j) (1 : Fin (1 + 2)) = n := fin3_apply_one d n j
  have hcons : Finsupp.cons (n - d) (fin3 d n j).tail = fin3 (n - d) n j := by
    ext s
    refine Fin.cases (by simp) (fun t ↦ ?_) s
    rw [Finsupp.cons_succ]
    change (fin3 d n j) t.succ = fin3 (n - d) n j t.succ
    fin_cases t <;> simp
  rw [hmon, coeff_flipTX, hm0, hm1, hcons, coeff_monomial, coeff_monomial]
  by_cases hd : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
    by_cases heq : d = 1 ∧ n = 2 ∧ j = 1
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      rfl
    · have hneq1 : fin3 (n - d) n j ≠ fin3 1 2 1 := fun h ↦
        heq (by have h' := fin3_inj.mp h; exact ⟨by omega, h'.2.1, h'.2.2⟩)
      have hneq2 : fin3 d n j ≠ fin3 1 2 1 := fun h ↦ heq (fin3_inj.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneq1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hneq2]
  · have hneq2 : fin3 d n j ≠ fin3 1 2 1 := fun h ↦ hd (by have h' := fin3_inj.mp h; omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hneq2]

private lemma supp_le_subst_ballotEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∀ m, coeff m (subst (substTXAddXY R) (ballotEulerianGF R)) ≠ 0 → m 0 ≤ m 1 := by
  intro m hm
  rw [eq_fin3 m, coeff_subst_substTXAddXY, coeff_ballotEulerianGF] at hm
  by_contra hgt
  rcases eq_or_ne (m 1) 0 with hn0 | hn0
  · rw [hn0, Nat.cast_zero, ballotEulerian_zero_of_ne_zero (by omega)] at hm
    simp at hm
  · rw [ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)] at hm
    simp at hm

private lemma supp_le_oddSymmRefinedGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∀ m, coeff m (oddSymmRefinedGF R) ≠ 0 → m 0 ≤ m 1 := by
  intro m hm
  rw [eq_fin3 m, coeff_oddSymmRefinedGF] at hm
  split_ifs at hm with hb
  · omega
  · exact (hm rfl).elim

private lemma flipTX_oddCycleSingleGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    flipTX (oddCycleSingleGF R) =
      X 0 * X 1 ^ 2 * X 2 * flipTX (subst (substTXAddXY R) (ballotEulerianGF R)) *
        flipTX (oddSymmRefinedGF R) := by
  have hS := supp_le_subst_ballotEulerianGF R
  have hU := supp_le_oddSymmRefinedGF R
  have hM := supp_le_X0_X1_sq_X2 R
  rw [oddCycleSingleGF_eq_mul_ballotEulerianGF, mul_assoc (X 0 * X 1 ^ 2 * X 2),
    flipTX_mul_of_supp_le hM (supp_le_mul hS hU), flipTX_mul_of_supp_le hS hU,
    flipTX_X0_X1_sq_X2]
  ring

/-- Generating function identity $B(t, x, y) = 2\, P(t, x, y)$ over any $\mathbb{Q}$-algebra. -/
theorem ballotFactorGF_eq_two_mul_oddCycleSingleGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotFactorGF R = 2 * oddCycleSingleGF R := by
  symm
  refine eq_ballotFactorGF_of_mul_flipTX_add ?_ ?_
  · rw [two_mul, map_add, diagonalUpperOp_oddCycleSingleGF]
  · have hsub := hasSubst_substTXAddXY R
    have hEul := congr_arg (substAlgHom hsub) (t_sub_exp_mul_one_add_eulerianGF R)
    simp only [map_mul, map_sub, map_add, map_one, substAlgHom_apply,
      subst_X hsub, substTXAddXY_zero, subst_substTXAddXY_expTSubOneX] at hEul
    rw [← subst_ballotEulerianGF_mul_flipTX R, ← flipTX_subst_substTXAddXY] at hEul
    let S : MvPowerSeries (Fin 3) R := subst (substTXAddXY R) (ballotEulerianGF R)
    let U : MvPowerSeries (Fin 3) R := oddSymmRefinedGF R
    let D1 : MvPowerSeries (Fin 3) R := X 0 * expTSubOneXAddXY R - 1
    let D2 : MvPowerSeries (Fin 3) R := X 0 - expTSubOneXAddXY R
    let D : MvPowerSeries (Fin 3) R := D1 * D2 ^ 2
    have hD_unit : IsUnit D := isUnit_iff_constantCoeff.mpr (by
      rw [show constantCoeff D = -1 by simp [D, D1, D2]]
      exact isUnit_one.neg)
    apply hD_unit.mul_right_inj.mp
    have hflip2 : flipTX (2 * oddCycleSingleGF R) = 2 * flipTX (oddCycleSingleGF R) := by
      rw [two_mul, two_mul]
      ext m
      rw [coeff_flipTX, map_add, map_add, coeff_flipTX]
      split_ifs <;> simp
    have hLHS : (2 * oddCycleSingleGF R) * flipTX S +
        flipTX (2 * oddCycleSingleGF R) * S =
        (X 0 * X 1 ^ 2 * X 2) * (S * flipTX S) * (2 * (U + flipTX U)) := by
      rw [hflip2, flipTX_oddCycleSingleGF, oddCycleSingleGF_eq_mul_ballotEulerianGF]
      change (2 * (X 0 * X 1 ^ 2 * X 2 * S * U)) * flipTX S +
          (2 * (X 0 * X 1 ^ 2 * X 2 * flipTX S * flipTX U)) * S =
        (X 0 * X 1 ^ 2 * X 2) * (S * flipTX S) * (2 * (U + flipTX U))
      ring
    have hUeq : D1 * D2 * (2 * (U + flipTX U)) =
        X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
          (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) := by
      rw [two_mul_oddSymmRefinedGF_add_flipTX]
      exact denom_mul_hatSymmRefinedGF_sub_neg R
    have hD_LHS : D * ((2 * oddCycleSingleGF R) * flipTX S +
        flipTX (2 * oddCycleSingleGF R) * S) =
        D1 * (1 + X 0) * (X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 *
          formalExp ((X 0 - 1) * X 1) * (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) := by
      rw [hLHS]
      calc D * ((X 0 * X 1 ^ 2 * X 2) * (S * flipTX S) * (2 * (U + flipTX U)))
          = (X 0 * X 1 ^ 2 * X 2) * (D2 * (S * flipTX S)) * (D1 * D2 * (2 * (U + flipTX U))) := by
            simp only [D]; ring
        _ = (X 0 * X 1 ^ 2 * X 2) * D1 *
              (X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
                (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) := by
            rw [hEul, hUeq]
        _ = _ := by ring
    have hD_RHS : D * ((1 + X 0) * factorEulerianGF R) =
        D1 * (1 + X 0) * (X 0 * (X 0 - 1) ^ 2 * X 1 ^ 3 * X 2 ^ 2 *
          formalExp ((X 0 - 1) * X 1) * (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) := by
      calc D * ((1 + X 0) * factorEulerianGF R)
          = D1 * (1 + X 0) * (D2 ^ 2 * factorEulerianGF R) := by simp only [D]; ring
        _ = _ := by rw [sq_t_sub_exp_mul_factorEulerianGF R]
    exact hD_LHS.trans hD_RHS.symm

/-- Equality of symmetrized ballot factor counts and doubled odd-order cyclic factor counts:
for all $n, d \in \mathbb{Z}$ and $2 \le j \le n - 1$,
$b_{n,d}(1, j) + b_{n,d}(j, 1) = 2\, p_{n,d}(1, j)$. -/
theorem ballotFactorCount_one_add_symm_eq_two_mul_oddCycleFactorCount (n d j : ℤ)
    (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    ballotFactorCount n d 1 j + ballotFactorCount n d j 1 = 2 * oddCycleFactorCount n d 1 j := by
  by_cases hd0 : 0 ≤ d
  · lift n to ℕ using (by omega)
    lift d to ℕ using hd0
    lift j to ℕ using (by omega)
    have hc := congr_arg (coeff (fin3 d n j)) (ballotFactorGF_eq_two_mul_oddCycleSingleGF ℚ)
    rw [two_mul, map_add, ← two_mul, coeff_ballotFactorGF, coeff_oddCycleSingleGF,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hc
    have hfac1 : (((n - j - 1).factorial * (j - 2).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    rw [show ((j - 2).factorial * (n - j - 1).factorial : ℕ) =
        (n - j - 1).factorial * (j - 2).factorial by ring,
      mul_div_assoc', div_eq_div_iff hfac1 hfac1] at hc
    have hq : (symmBallotFactor n d j : ℚ) = 2 * (oddCycleFactorCount n d 1 j : ℚ) :=
      mul_right_cancel₀ hfac1 hc
    rw [← symmBallotFactor_def]
    exact_mod_cast hq
  · rw [ballotFactorCount_eq_zero_of_not_bounds (by omega),
      ballotFactorCount_eq_zero_of_not_bounds (by omega),
      oddCycleFactorCount_eq_zero_of_not_bounds (by omega)]

/-- Integer-indexed equality $b(n, d, j) = 2\, p_{n,d}(1, j)$ for all $n, d, j \in \mathbb{Z}$. -/
theorem symmBallotFactor_eq_two_mul_oddCycleFactorCount_all (n d j : ℤ) :
    symmBallotFactor n d j = 2 * oddCycleFactorCount n d 1 j := by
  by_cases hbd : 2 ≤ j ∧ j ≤ n - 1
  · rw [symmBallotFactor_def]
    exact ballotFactorCount_one_add_symm_eq_two_mul_oddCycleFactorCount n d j hbd.1 hbd.2
  · rw [symmBallotFactor_eq_zero_of_not_bounds (by omega),
      oddCycleFactorCount_eq_zero_of_not_bounds (by omega)]

end Theorem14

/-! ### 3. Theorem 4.1 (`\label{RS}`): Four-Variable Generating Function $P(t, x, y, z)$ -/

section Theorem41

private lemma coeff_one_sub_X2_mul_X3_mul {R : Type*} [CommRing R] (d n i j : ℕ)
    (H : MvPowerSeries (Fin 4) R) :
    coeff (fin4 d n i j) ((1 - X 2 * X 3) * H) =
      coeff (fin4 d n i j) H -
        if 1 ≤ i ∧ 1 ≤ j then coeff (fin4 d n (i - 1) (j - 1)) H else 0 := by
  have hmon : (X 2 * X 3 : MvPowerSeries (Fin 4) R) = monomial (fin4 0 0 1 1) 1 := by
    rw [show (X 2 : MvPowerSeries (Fin 4) R) = monomial (Finsupp.single 2 1) 1 from rfl,
      show (X 3 : MvPowerSeries (Fin 4) R) = monomial (Finsupp.single 3 1) 1 from rfl,
      monomial_mul_monomial, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  rw [sub_mul, one_mul, map_sub, hmon, coeff_monomial_mul]
  have hle : fin4 0 0 1 1 ≤ fin4 d n i j ↔ 1 ≤ i ∧ 1 ≤ j :=
    ⟨fun h ↦ ⟨by simpa using h 2, by simpa using h 3⟩,
      fun ⟨hi, hj⟩ s ↦ by fin_cases s <;> simp [hi, hj]⟩
  have hsub : fin4 d n i j - fin4 0 0 1 1 = fin4 d n (i - 1) (j - 1) := by
    ext s; fin_cases s <;> simp
  rw [hsub]
  by_cases h : 1 ≤ i ∧ 1 ≤ j
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' (hle.mpr h)).elim,
      ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, one_mul]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (hle.mp h') h,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

private lemma coeff_two_X2_mul {R : Type*} [CommRing R] (d n i j : ℕ)
    (H : MvPowerSeries (Fin 4) R) :
    coeff (fin4 d n i j) (2 * X 2 * H) =
      if 1 ≤ i then 2 * coeff (fin4 d n (i - 1) j) H else 0 := by
  have hmon : (X 2 : MvPowerSeries (Fin 4) R) = monomial (fin4 0 0 1 0) 1 := by
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  rw [mul_assoc, show (2 : MvPowerSeries (Fin 4) R) * (X 2 * H) =
      (X 2 * H) + (X 2 * H) by ring, map_add, hmon, coeff_monomial_mul]
  have hle : fin4 0 0 1 0 ≤ fin4 d n i j ↔ 1 ≤ i :=
    ⟨fun h ↦ by simpa using h 2, fun hi s ↦ by fin_cases s <;> simp [hi]⟩
  have hsub : fin4 d n i j - fin4 0 0 1 0 = fin4 d n (i - 1) j := by
    ext s; fin_cases s <;> simp
  rw [hsub]
  by_cases hi : 1 ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hle.mpr hi)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hi).elim, one_mul, two_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hle.mp h) hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero]

private lemma coeff_subst_substTXZ {R : Type*} [CommRing R] (G : MvPowerSeries (Fin 3) R)
    (d n i j : ℕ) :
    coeff (fin4 d n i j) (subst (substTXZ R) G) =
      if i = 0 then coeff (fin3 d n j) G else 0 := by
  rw [coeff_subst (hasSubst_substTXZ R)]
  have hprod : ∀ m : Fin 3 →₀ ℕ,
      (m.prod fun s e ↦ substTXZ R s ^ e) =
        monomial (fin4 (m 0) (m 1) 0 (m 2)) (1 : R) := fun m ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp only [substTXZ_zero, substTXZ_one, substTXZ_two, X_pow_eq,
      monomial_mul_monomial, one_mul]
    apply congr_arg (monomial · (1 : R)); ext s; fin_cases s <;> simp
  simp_rw [hprod, coeff_monomial, smul_eq_mul, fin4_inj]
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, finsum_eq_single _ (fin3 d n j)]
    · simp
    · intro m hm
      have hnot : ¬ (d = m 0 ∧ n = m 1 ∧ 0 = 0 ∧ j = m 2) := fun ⟨h0, h1, _, h2⟩ ↦
        hm (by rw [eq_fin3 m, h0, h1, h2])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 hi, mul_zero]

/-- Cleared-denominator identity for the four-variable cyclic factor series over any
$\mathbb{Q}$-algebra:
$$(1 - y z)\, P(t, x, y, z) = 2 y\, \left(P(t, x, z) - P(t, x y z, 1 / y)\right).$$ -/
theorem one_sub_y_z_mul_oddCycleFullGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - X 2 * X 3) * oddCycleFullGF R =
      2 * X 2 * (subst (substTXZ R) (oddCycleSingleGF R) - evalXYZInvY (oddCycleSingleGF R)) := by
  ext m
  rw [eq_fin4 m]
  generalize m 0 = d, m 1 = n, m 2 = i, m 3 = j
  rw [coeff_one_sub_X2_mul_X3_mul, coeff_two_X2_mul]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [coeff_oddCycleFullGF, ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega, sub_zero]
  · have hi1 : 1 ≤ i := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hi1).elim, map_sub, coeff_subst_substTXZ, coeff_evalXYZInvY]
    rcases eq_or_ne i 1 with rfl | hi2
    · have hsub0 : coeff (fin4 d n 0 (j - 1)) (oddCycleFullGF R) = 0 := by
        rw [coeff_oddCycleFullGF, ite_eq_right_iff.mpr fun _ ↦ by omega]
      have heval0 : coeff (fin3 d n n) (oddCycleSingleGF R) = 0 := by
        rw [coeff_oddCycleSingleGF, ite_eq_right_iff.mpr fun _ ↦ by omega]
      simp only [Nat.sub_self, Nat.sub_zero, ↓reduceIte, heval0, ite_self, sub_zero, hsub0]
      rw [coeff_oddCycleFullGF, coeff_oddCycleSingleGF]
      by_cases hj : 2 ≤ j ∧ j + 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by omega, hj.2⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        rw [show n + 1 - j - 2 = n - j - 1 by omega, show j - 1 - 1 = j - 2 by omega]
        have hmul : (2 : R) * (algebraMap ℚ R) ((oddCycleFactorCount n d 1 j : ℚ) /
            (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ)) =
            (algebraMap ℚ R) (((2 * oddCycleFactorCount n d 1 j : ℕ) : ℚ) /
              (((j - 2).factorial * (n - j - 1).factorial : ℕ) : ℚ)) := by
          rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
          congr 1
          push_cast
          ring
        exact hmul.symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, h.2.2⟩ hj,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]
    · have hi2' : 2 ≤ i := by omega
      rw [ite_eq_right_iff.mpr fun h : i - 1 = 0 ↦ absurd h (by omega), zero_sub]
      by_cases hjn : j = n
      · subst hjn
        rw [coeff_oddCycleFullGF, ite_eq_right_iff.mpr fun _ ↦ by omega, zero_sub]
        by_cases hj1 : 1 ≤ j
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hi1, hj1⟩).elim, coeff_oddCycleFullGF]
          by_cases hin : i ≤ j - 1
          · have hj3 : 3 ≤ j := by omega
            have hi_le : i - 1 ≤ j := by omega
            rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega, by omega⟩).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, hi_le⟩).elim, coeff_oddCycleSingleGF]
            let u := j - (i - 1)
            have hu_bd : 2 ≤ u ∧ u + 1 ≤ j := ⟨by omega, by omega⟩
            rw [ite_eq_left_iff.mpr fun h ↦ (h hu_bd).elim]
            have htp := oddCycleFactorCount_toeplitz (n := (j : ℤ)) (d := (d : ℤ))
              (i := ((i - 1 : ℕ) : ℤ)) (j := ((j - 1 : ℕ) : ℤ))
              (by omega) (by omega) (by omega)
            rw [show ((j - 1 : ℕ) : ℤ) - ((i - 1 : ℕ) : ℤ) + 1 = (u : ℤ) by omega] at htp
            rw [htp, show j - 1 - (i - 1) - 1 = u - 2 by omega,
              show j + (i - 1) - (j - 1) - 2 = j - u - 1 by omega]
            rw [mul_neg, neg_inj, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
            congr 1
            push_cast
            ring
          · rw [ite_eq_right_iff.mpr fun _ ↦ by omega, neg_zero]
            split_ifs with hb
            · rw [coeff_oddCycleSingleGF, ite_eq_right_iff.mpr fun _ ↦ by omega, neg_zero,
                mul_zero]
            · simp
        · have hj0 : j = 0 := by omega
          subst hj0
          simp
      · have hzeroR : (if j = n ∧ i - 1 ≤ n then coeff (fin3 d n (n - (i - 1)))
            (oddCycleSingleGF R) else 0) = 0 := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjn]
        rw [hzeroR, neg_zero, mul_zero]
        by_cases hbd1 : 1 ≤ i ∧ i < j ∧ j + 1 ≤ n
        · have hj1 : 1 ≤ j := by omega
          rw [coeff_oddCycleFullGF, ite_eq_left_iff.mpr fun h ↦ (h hbd1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨hi1, hj1⟩).elim, coeff_oddCycleFullGF,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega, by omega⟩).elim]
          have htp1 := oddCycleFactorCount_toeplitz (n := (n : ℤ)) (d := (d : ℤ))
            (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega) (by omega)
          have htp2 := oddCycleFactorCount_toeplitz (n := (n : ℤ)) (d := (d : ℤ))
            (i := ((i - 1 : ℕ) : ℤ)) (j := ((j - 1 : ℕ) : ℤ))
            (by omega) (by omega) (by omega)
          rw [show ((j - 1 : ℕ) : ℤ) - ((i - 1 : ℕ) : ℤ) + 1 = (j : ℤ) - (i : ℤ) + 1 by omega]
            at htp2
          rw [htp1, htp2, show j - 1 - (i - 1) - 1 = j - i - 1 by omega,
            show n + (i - 1) - (j - 1) - 2 = n + i - j - 2 by omega, sub_self]
        · rw [coeff_oddCycleFullGF, ite_eq_right_iff.mpr fun h ↦ absurd h hbd1, zero_sub]
          by_cases h1 : 1 ≤ i ∧ 1 ≤ j
          · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, coeff_oddCycleFullGF,
              ite_eq_right_iff.mpr fun _ ↦ by omega, neg_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, neg_zero]

/-- Rational identity for the four-variable cyclic factor series over any characteristic-zero
field:
$P(t, x, y, z) = \frac{2 y}{1 - y z} \left(P(t, x, z) - P(t, x y z, 1 / y)\right)$. -/
theorem oddCycleFullGF_eq_div (K : Type*) [Field K] [CharZero K] :
    oddCycleFullGF K =
      2 * X 2 * (subst (substTXZ K) (oddCycleSingleGF K) - evalXYZInvY (oddCycleSingleGF K)) *
        (1 - X 2 * X 3)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact one_sub_y_z_mul_oddCycleFullGF K

/-- `oddCycleFullGF R` has polynomial dependence in variable `2` ($y$) at each fixed
`(d, n, j)`. -/
theorem hasPolynomialVar2Of4_oddCycleFullGF (R : Type*) [Semiring R] [Algebra ℚ R] :
    HasPolynomialVar2Of4 (oddCycleFullGF R) :=
  (hasPolynomialVar2Of4_def _).mpr fun d n j ↦
    (Finset.finite_toSet (Finset.Iic j)).subset fun i hi ↦ by
      rw [Finset.mem_coe, Finset.mem_Iic]
      by_contra hgt
      apply hi
      rw [coeff_oddCycleFullGF, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma oddCycleSingleGF_supp_var2 (R : Type*) [Semiring R] [Algebra ℚ R] :
    ∀ d n j, coeff (fin3 d n j) (oddCycleSingleGF R) ≠ 0 → j ≤ n := by
  intro d n j hj
  rw [coeff_oddCycleSingleGF] at hj
  split_ifs at hj with hb
  · omega
  · exact (hj rfl).elim

private lemma hasPolynomialVar2Of4_substTXZ_oddCycleSingleGF (R : Type*) [CommRing R]
    [Algebra ℚ R] :
    HasPolynomialVar2Of4 (subst (substTXZ R) (oddCycleSingleGF R)) :=
  (hasPolynomialVar2Of4_def _).mpr fun d n j ↦
    (Finset.finite_toSet {0}).subset fun i hi ↦ by
      rw [Set.mem_ofPred_eq, coeff_subst_substTXZ] at hi
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hi0
      apply hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]

private lemma hasPolynomialVar2Of4_sub {R : Type*} [CommRing R] {H₁ H₂ : MvPowerSeries (Fin 4) R}
    (h₁ : HasPolynomialVar2Of4 H₁) (h₂ : HasPolynomialVar2Of4 H₂) :
    HasPolynomialVar2Of4 (H₁ - H₂) :=
  (hasPolynomialVar2Of4_def _).mpr fun d n j ↦
    (((hasPolynomialVar2Of4_def H₁).mp h₁ d n j).union
      ((hasPolynomialVar2Of4_def H₂).mp h₂ d n j)).subset fun i hi ↦ by
      rw [Set.mem_ofPred_eq, map_sub] at hi
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hi (by rw [hnot.1, hnot.2, sub_zero])

private lemma hasPolynomialVar2Of4_mul_left_X2 {R : Type*} [CommRing R]
    {H : MvPowerSeries (Fin 4) R} (hH : HasPolynomialVar2Of4 H) :
    HasPolynomialVar2Of4 (2 * X 2 * H) :=
  (hasPolynomialVar2Of4_def _).mpr fun d n j ↦
    (((hasPolynomialVar2Of4_def H).mp hH d n j).image (· + 1)).subset fun i hi ↦ by
      rw [Set.mem_ofPred_eq, coeff_two_X2_mul] at hi
      split_ifs at hi with hi1
      · refine ⟨i - 1, ?_, by dsimp; omega⟩
        rw [Set.mem_ofPred_eq]
        intro h0
        rw [h0, mul_zero] at hi
        exact hi rfl
      · exact (hi rfl).elim

private lemma hasPolynomialVar2Of4_one_sub_X2_mul_X3 {R : Type*} [CommRing R]
    {H : MvPowerSeries (Fin 4) R} (hH : HasPolynomialVar2Of4 H) :
    HasPolynomialVar2Of4 ((1 - X 2 * X 3) * H) :=
  (hasPolynomialVar2Of4_def _).mpr fun d n j ↦
    (((hasPolynomialVar2Of4_def H).mp hH d n j).union
      (((hasPolynomialVar2Of4_def H).mp hH d n (j - 1)).image (· + 1))).subset fun i hi ↦ by
      rw [Set.mem_ofPred_eq, coeff_one_sub_X2_mul_X3_mul] at hi
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_not, not_exists,
        not_and] at hnot
      apply hi
      rw [hnot.1, zero_sub]
      split_ifs with hij
      · have hz : coeff (fin4 d n (i - 1) (j - 1)) H = 0 := by
          by_contra hne; exact hnot.2 (i - 1) hne (by omega)
        rw [hz, neg_zero]
      · simp

private lemma coeff_T_mul_laurent {R : Type*} [CommRing R] (k : ℤ) (f : R[T;T⁻¹]) (w : ℤ) :
    (LaurentPolynomial.T k * f).coeff w = f.coeff (w - k) := by
  rw [mul_comm]
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T m a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

private lemma toLaurentVar2Of4_one_sub_X2_mul_X3 {R : Type*} [CommRing R]
    {H : MvPowerSeries (Fin 4) R} (hH : HasPolynomialVar2Of4 H) :
    toLaurentVar2Of4 (hasPolynomialVar2Of4_one_sub_X2_mul_X3 hH) =
      (1 - MvPowerSeries.C (LaurentPolynomial.T 1) * X 2) * toLaurentVar2Of4 hH := by
  ext m' w
  rw [eq_fin3 m']
  set d := m' 0; set n := m' 1; set j := m' 2
  conv_lhs => rw [coeff_toLaurentVar2Of4]
  conv_rhs =>
    rw [sub_mul, one_mul, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_toLaurentVar2Of4, mul_assoc, coeff_C_mul,
      show (X 2 : MvPowerSeries (Fin 3) R[T;T⁻¹]) = monomial (fin3 0 0 1) 1 by
        apply congr_arg (monomial · (1 : R[T;T⁻¹])); ext s; fin_cases s <;> simp,
      coeff_monomial_mul]
  have hle : fin3 0 0 1 ≤ fin3 d n j ↔ 1 ≤ j :=
    ⟨fun h ↦ by simpa using h 2, fun hj s ↦ by fin_cases s <;> simp [hj]⟩
  have hsub : fin3 d n j - fin3 0 0 1 = fin3 d n (j - 1) := by ext s; fin_cases s <;> simp
  rw [hsub]
  by_cases hj : 1 ≤ j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hle.mpr hj)).elim, one_mul,
      coeff_T_mul_laurent, coeff_toLaurentVar2Of4]
    by_cases hw0 : 0 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hw0).elim, coeff_one_sub_X2_mul_X3_mul]
      by_cases hw1 : 1 ≤ w
      · have hwn : 0 ≤ w - 1 := by omega
        have h1 : 1 ≤ w.toNat := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hwn).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, hj⟩).elim,
          show (w - 1).toNat = w.toNat - 1 by omega]
      · have h0 : w.toNat = 0 := by omega
        have hn1 : ¬ (0 ≤ w - 1) := by omega
        have hni : ¬ (1 ≤ w.toNat ∧ 1 ≤ j) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hni, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw0,
        ite_eq_right_iff.mpr fun _ ↦ by omega, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hle.mp h) hj, mul_zero,
      show (0 : R[T;T⁻¹]).coeff w = 0 by simp, sub_zero]
    by_cases hw0 : 0 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hw0).elim, coeff_one_sub_X2_mul_X3_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj, sub_zero]
    · simp [hw0]

private lemma toLaurentVar2Of4_two_X2_mul {R : Type*} [CommRing R]
    {H : MvPowerSeries (Fin 4) R} (hH : HasPolynomialVar2Of4 H) :
    toLaurentVar2Of4 (hasPolynomialVar2Of4_mul_left_X2 hH) =
      2 * MvPowerSeries.C (LaurentPolynomial.T 1) * toLaurentVar2Of4 hH := by
  ext m' w
  rw [eq_fin3 m']
  set d := m' 0; set n := m' 1; set j := m' 2
  conv_lhs => rw [coeff_toLaurentVar2Of4]
  conv_rhs =>
    rw [show (2 : MvPowerSeries (Fin 3) R[T;T⁻¹]) *
        MvPowerSeries.C (LaurentPolynomial.T 1) * toLaurentVar2Of4 hH =
        2 * (MvPowerSeries.C (LaurentPolynomial.T 1) * toLaurentVar2Of4 hH) by ring,
      two_mul, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, coeff_T_mul_laurent, coeff_toLaurentVar2Of4]
  by_cases hw1 : 1 ≤ w
  · have hw0 : 0 ≤ w := by omega
    have hwn : 0 ≤ w - 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim, ite_eq_left_iff.mpr fun h ↦ (h hwn).elim,
      coeff_two_X2_mul, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
      show (w - 1).toNat = w.toNat - 1 by omega, two_mul]
  · have hni : ¬ (1 ≤ w.toNat) := by omega
    have hn1 : ¬ (0 ≤ w - 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1, add_zero]
    by_cases hw0 : 0 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw0).elim, coeff_two_X2_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hni]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0]

private lemma toLaurentVar2Of4_sub_eq {R : Type*} [CommRing R]
    {H₁ H₂ : MvPowerSeries (Fin 4) R}
    (h₁ : HasPolynomialVar2Of4 H₁) (h₂ : HasPolynomialVar2Of4 H₂) :
    toLaurentVar2Of4 (hasPolynomialVar2Of4_sub h₁ h₂) =
      toLaurentVar2Of4 h₁ - toLaurentVar2Of4 h₂ := by
  ext m' w
  rw [eq_fin3 m', map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_toLaurentVar2Of4, coeff_toLaurentVar2Of4, coeff_toLaurentVar2Of4]
  split_ifs <;> simp

private lemma coeff_laurent_C {R : Type*} [CommRing R] (a : R) (w : ℤ) :
    (LaurentPolynomial.C a).coeff w = if w = 0 then a else 0 := by
  rw [← mul_one (LaurentPolynomial.C a), ← LaurentPolynomial.T_zero,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

private lemma toLaurentVar2Of4_substTXZ {R : Type*} [CommRing R] (G : MvPowerSeries (Fin 3) R)
    (hsub : HasPolynomialVar2Of4 (subst (substTXZ R) G)) :
    toLaurentVar2Of4 hsub = MvPowerSeries.map LaurentPolynomial.C G := by
  ext m' w
  rw [eq_fin3 m', coeff_toLaurentVar2Of4, coeff_map, coeff_laurent_C]
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [coeff_subst_substTXZ]
  · by_cases hw_pos : 0 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw_pos).elim, coeff_subst_substTXZ,
        ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_pos,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw0]

/-- Laurent-series ring formulation of the four-variable cyclic factor identity: under the
injective embedding `toLaurentVar2Of4`, $(1 - T z)\, P(t, x, T, z) = 2 T\, (P(t, x, z) -
\mathrm{laurentSubstXYZInvY}(P(t, x, T)))$. -/
theorem toLaurentVar2Of4_oddCycleFullGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - MvPowerSeries.C (LaurentPolynomial.T 1) * X 2) *
        toLaurentVar2Of4 (hasPolynomialVar2Of4_oddCycleFullGF R) =
      2 * MvPowerSeries.C (LaurentPolynomial.T 1) *
        (MvPowerSeries.map LaurentPolynomial.C (oddCycleSingleGF R) -
          laurentSubstXYZInvY R (toLaurentVar2 (hasPolynomialVar2_oddCycleSingleGF R))) := by
  have h1 := hasPolynomialVar2Of4_one_sub_X2_mul_X3 (hasPolynomialVar2Of4_oddCycleFullGF R)
  have hsub := hasPolynomialVar2Of4_substTXZ_oddCycleSingleGF R
  have hev := hasPolynomialVar2Of4_evalXYZInvY (oddCycleSingleGF R)
  have h2 := hasPolynomialVar2Of4_mul_left_X2 (hasPolynomialVar2Of4_sub hsub hev)
  have hL : toLaurentVar2Of4 h1 = toLaurentVar2Of4 h2 := by
    rw [toLaurentVar2Of4_inj]
    exact one_sub_y_z_mul_oddCycleFullGF R
  rw [toLaurentVar2Of4_one_sub_X2_mul_X3 (hasPolynomialVar2Of4_oddCycleFullGF R),
    toLaurentVar2Of4_two_X2_mul (hasPolynomialVar2Of4_sub hsub hev),
    toLaurentVar2Of4_sub_eq hsub hev, toLaurentVar2Of4_substTXZ _ hsub,
    toLaurentVar2Of4_evalXYZInvY (oddCycleSingleGF_supp_var2 R)
      (hasPolynomialVar2_oddCycleSingleGF R)] at hL
  exact hL

end Theorem41

/-! ### 4. Concrete Non-Vacuity Witnesses on `Perm (Fin 3)` -/

section NonVacuity

private lemma ballotNumber_three_eq : ballotNumber 3 = 3 := by
  have h2 := ballotNumber_succ_eq (n := 1) le_rfl
  have h3 := ballotNumber_succ_eq (n := 2) (by omega)
  norm_num at h2 h3
  omega

private lemma ballotEulerian_three_zero : ballotEulerian 3 0 = 1 := by
  change ballotEulerian (3 : ℕ) (0 : ℕ) = 1
  rw [ballotEulerian_natCast]
  have hset : (ballotPermFinset 3).filter (fun σ ↦ σ.descentCount = 0) = {1} := by
    ext σ
    simp only [Finset.mem_filter, mem_ballotPermFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hdes⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨isBallot_perm_one 3, by simp⟩⟩
    rw [descentCount_succ_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdes
    have h01 : σ 0 < σ 1 := lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ hdes (Finset.mem_univ 0) hlt)
      (fun heq ↦ absurd (σ.injective heq) (by decide))
    have h12 : σ 1 < σ 2 := lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ hdes (Finset.mem_univ 1) hlt)
      (fun heq ↦ absurd (σ.injective heq) (by decide))
    have hlt0 : (σ 0 : ℕ) < (σ 1 : ℕ) := h01
    have hlt1 : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
    have hb2 : (σ 2 : ℕ) < 3 := (σ 2).isLt
    ext x
    fin_cases x <;> simp <;> omega
  rw [hset, Finset.card_singleton]

private lemma ballotFactorCount_three_one_one_two : ballotFactorCount 3 1 1 2 = 1 := by
  change ballotFactorCount (3 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) = 1
  rw [ballotFactorCount_natCast (by omega) 1 le_rfl (by omega) (by omega) (by omega)]
  let σ₀ : Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have hs0 : σ₀ 0 = 0 := by decide
  have hs1 : σ₀ 1 = 2 := by decide
  have hs2 : σ₀ 2 = 1 := by decide
  have hmem : σ₀ ∈ (ballotPermFinset 3).filter fun σ ↦ σ.descentCount = 1 ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] := by
    refine Finset.mem_filter.mpr
      ⟨(mem_ballotPermFinset_iff σ₀).mpr ((isBallot_iff σ₀).mpr fun k ↦ ?_), ?_, ?_⟩
    · fin_cases k <;> dsimp only
      · simp
      · rw [show (⟨1, by omega⟩ : Fin 3) = (0 : Fin 2).succ from rfl, prefixHeight_succ,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixHeight_zero, zero_add]
        have hlt : σ₀ 0 < σ₀ 1 := by rw [hs0, hs1]; decide
        simp [hlt]
      · rw [show (⟨2, by omega⟩ : Fin 3) = (1 : Fin 2).succ from rfl, prefixHeight_succ,
          show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, prefixHeight_succ,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixHeight_zero, zero_add]
        have hlt01 : σ₀ 0 < σ₀ 1 := by rw [hs0, hs1]; decide
        have hnot12 : ¬ σ₀ 1 < σ₀ 2 := by rw [hs1, hs2]; decide
        simp [hlt01, hnot12]
    · rw [descentCount_succ_eq_card_filter]
      have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ σ₀ k.succ < σ₀ k.castSucc) = {1} := by
        ext k; fin_cases k <;> simp [hs0, hs1, hs2]
      rw [hfilt, Finset.card_singleton]
    · exact (hasWordFactor_triple_iff σ₀ 0 2 1).mpr ⟨0, by omega, by decide, by decide, by decide⟩
  have huniq : ∀ σ, σ ∈ (ballotPermFinset 3).filter (fun σ ↦ σ.descentCount = 1 ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]) → σ = σ₀ := by
    intro σ hσ
    obtain ⟨_, hwf⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨p, hp, h0, h1, h2⟩ := (hasWordFactor_triple_iff σ _ _ _).mp hwf
    have hp0 : p = 0 := by omega
    subst hp0
    have hv0 : σ 0 = 0 := by simpa using h0
    have hv1 : σ 1 = 2 := by simpa using h1
    have hv2 : σ 2 = 1 := by simpa using h2
    ext x
    fin_cases x
    · exact congr_arg Fin.val (hv0.trans hs0.symm)
    · exact congr_arg Fin.val (hv1.trans hs1.symm)
    · exact congr_arg Fin.val (hv2.trans hs2.symm)
  rw [Finset.card_eq_one]
  exact ⟨σ₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩⟩

private lemma ballotFactorCount_three_one_two_one : ballotFactorCount 3 1 2 1 = 1 := by
  change ballotFactorCount (3 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) = 1
  rw [ballotFactorCount_natCast (by omega) 1 (by omega) (by omega) le_rfl (by omega)]
  let σ₁ : Perm (Fin 3) := finRotate 3
  have hs0 : σ₁ 0 = 1 := by decide
  have hs1 : σ₁ 1 = 2 := by decide
  have hs2 : σ₁ 2 = 0 := by decide
  have hmem : σ₁ ∈ (ballotPermFinset 3).filter fun σ ↦ σ.descentCount = 1 ∧
      HasWordFactor σ [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] := by
    refine Finset.mem_filter.mpr
      ⟨(mem_ballotPermFinset_iff σ₁).mpr ((isBallot_iff σ₁).mpr fun k ↦ ?_), ?_, ?_⟩
    · fin_cases k <;> dsimp only
      · simp
      · rw [show (⟨1, by omega⟩ : Fin 3) = (0 : Fin 2).succ from rfl, prefixHeight_succ,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixHeight_zero, zero_add]
        have hlt : σ₁ 0 < σ₁ 1 := by rw [hs0, hs1]; decide
        simp [hlt]
      · rw [show (⟨2, by omega⟩ : Fin 3) = (1 : Fin 2).succ from rfl, prefixHeight_succ,
          show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, prefixHeight_succ,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, prefixHeight_zero, zero_add]
        have hlt01 : σ₁ 0 < σ₁ 1 := by rw [hs0, hs1]; decide
        have hnot12 : ¬ σ₁ 1 < σ₁ 2 := by rw [hs1, hs2]; decide
        simp [hlt01, hnot12]
    · rw [descentCount_succ_eq_card_filter]
      have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ σ₁ k.succ < σ₁ k.castSucc) = {1} := by
        ext k; fin_cases k <;> simp [hs0, hs1, hs2]
      rw [hfilt, Finset.card_singleton]
    · exact (hasWordFactor_triple_iff σ₁ 1 2 0).mpr ⟨0, by omega, by decide, by decide, by decide⟩
  have huniq : ∀ σ, σ ∈ (ballotPermFinset 3).filter (fun σ ↦ σ.descentCount = 1 ∧
      HasWordFactor σ [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]) → σ = σ₁ := by
    intro σ hσ
    obtain ⟨_, hwf⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨p, hp, h0, h1, h2⟩ := (hasWordFactor_triple_iff σ _ _ _).mp hwf
    have hp0 : p = 0 := by omega
    subst hp0
    have hv0 : σ 0 = 1 := by simpa using h0
    have hv1 : σ 1 = 2 := by simpa using h1
    have hv2 : σ 2 = 0 := by simpa using h2
    ext x
    fin_cases x
    · exact congr_arg Fin.val (hv0.trans hs0.symm)
    · exact congr_arg Fin.val (hv1.trans hs1.symm)
    · exact congr_arg Fin.val (hv2.trans hs2.symm)
  rw [Finset.card_eq_one]
  exact ⟨σ₁, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩⟩

private lemma oddCycleFactorCount_three_one_one_two : oddCycleFactorCount 3 1 1 2 = 1 := by
  change oddCycleFactorCount (3 : ℕ) (1 : ℕ) 1 (2 : ℕ) = 1
  have h := oddCycleFactorCount_one_eq_sum_oddOrderSpiroCount (n := 3) (d := 1) (j := 2)
    (by omega) le_rfl (by omega)
  simp only [show 2 - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, zero_add] at h
  have hfilt : (Finset.filter (fun m₂ ↦ Even m₂) {0}) = {0} := by decide
  rw [hfilt, Finset.sum_singleton, show (0 + 2) / 2 = 1 by rfl, show min 1 1 = 1 by rfl,
    show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton] at h
  have hz : symmRefinedEulerian 1 (-1) 1 = 0 :=
    symmRefinedEulerian_eq_zero_of_not_bounds (by omega)
  simpa [hz, symmRefinedEulerian_one_zero_one, oddOrderSpiroCount_zero_zero] using h

/-- Concrete non-vacuity check for ballot-descent vs. odd-order Spiro counts at $n = 3, d = 1$:
$b(3, 1) = 2$ equals $\lvert\{\sigma \in \mathscr{O}_3 \mid M(\sigma) = 1\}\rvert = 2$. -/
theorem nonvacuity_theorem12_n3_d1 :
    ballotEulerian 3 1 = 2 ∧ oddOrderSpiroCount 3 1 = 2 ∧
      ((ballotPermFinset 3).filter fun σ ↦ σ.descentCount = 1).card =
        ((oddOrderPermFinset 3).filter fun σ ↦ spiroStat σ = 1).card := by
  have hsum := sum_ballotEulerian 3
  rw [show Finset.range 4 = ({0, 1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hsum
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hsum
  rw [ballotNumber_three_eq, ballotEulerian_three_zero,
    ballotEulerian_eq_zero_of_two_mul_ge (n := 3) (d := 2) (by omega) (by omega),
    ballotEulerian_eq_zero_of_two_mul_ge (n := 3) (d := 3) (by omega) (by omega)] at hsum
  have hb31 : ballotEulerian 3 1 = 2 := by omega
  have ho31 : oddOrderSpiroCount 3 1 = 2 :=
    (ballotEulerian_eq_oddOrderSpiroCount_nat 3 1).symm.trans hb31
  exact ⟨hb31, ho31, card_ballotPermFinset_descentCount_eq_oddOrder 3 1⟩

/-- Concrete non-vacuity check for the ballot vs. odd-order cyclic factor identity at
$n = 3, d = 1, j = 2$: $b_{3,1}(1, 2) + b_{3,1}(2, 1) = 1 + 1 = 2 = 2 \cdot 1 = 2\, p_{3,1}(1, 2)$,
and nonzero coefficients at $t^1 x^3 y^2$ and $t^1 x^3 y^1 z^2$. -/
theorem nonvacuity_theorem14_n3_d1_j2 :
    ballotFactorCount 3 1 1 2 = 1 ∧ ballotFactorCount 3 1 2 1 = 1 ∧
      oddCycleFactorCount 3 1 1 2 = 1 ∧
      ballotFactorCount 3 1 1 2 + ballotFactorCount 3 1 2 1 = 2 * oddCycleFactorCount 3 1 1 2 ∧
      coeff (fin3 1 3 2) (ballotFactorGF ℚ) = 2 ∧
      coeff (fin4 1 3 1 2) (oddCycleFullGF ℚ) = 2 := by
  refine ⟨ballotFactorCount_three_one_one_two, ballotFactorCount_three_one_two_one,
    oddCycleFactorCount_three_one_one_two,
    ballotFactorCount_one_add_symm_eq_two_mul_oddCycleFactorCount 3 1 2 le_rfl (by omega),
    ?_, ?_⟩
  · rw [coeff_ballotFactorGF, ite_eq_left_iff.mpr fun _ ↦ by omega, Algebra.algebraMap_self,
      RingHom.id_apply]
    have hsum : (symmBallotFactor 3 1 2 : ℚ) = 2 := by
      rw [symmBallotFactor_def, ballotFactorCount_three_one_one_two,
        ballotFactorCount_three_one_two_one]
      norm_num
    simp [hsum]
  · rw [coeff_oddCycleFullGF, ite_eq_left_iff.mpr fun _ ↦ by omega, Algebra.algebraMap_self,
      RingHom.id_apply]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [oddCycleFactorCount_three_one_one_two]
    simp

end NonVacuity

end Papers.arxiv_2102_08508

end
