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

public import Papers.arxiv_2102_08508.LowestPointBijection

/-!
# Ballot Permutation Generating Function, Wang–Zhao Exponential Formula, and Theorem 1.1

This module formalizes the generating function identity of Wang–Zhao (`[WZ20a, Theorem 3.7]`),
Theorem 1.3 (`\label{Wang and Zhao}`), and Theorem 1.1 (`\label{thm:BDN}`) of Tongyuan Zhao,
Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».ballotEulerianGF_mul_flipTX`,
  `Papers.«arxiv-2102.08508».coeff_subst_substTXAddXY`,
  `Papers.«arxiv-2102.08508».flipTX_subst_substTXAddXY`,
  `Papers.«arxiv-2102.08508».subst_ballotEulerianGF_mul_flipTX`:
  $B(t, x) B(1/t, t x) = 1 + (1 + t) A(t, x)$ and its $(t, x + x y)$ substitution.
* `Papers.«arxiv-2102.08508».wangZhaoExponent`,
  `Papers.«arxiv-2102.08508».ballotEulerianGF_eq_formalExp`: Theorem 1.3
  (`\label{Wang and Zhao}`).
* `Papers.«arxiv-2102.08508».ballotNumber_eq_doubleFactorial`: Theorem 1.1 (`\label{thm:BDN}`).

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 133–142 and
  202–215; Section 4, lines 793–800): Theorem 1.1 (`\label{thm:BDN}`), Theorem 1.3
  (`\label{Wang and Zhao}`), and `[WZ20a, Theorem 3.7]`.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Generating Function Identity `[WZ20a, Theorem 3.7]` -/

section GeneratingFunctionWZ

private lemma coeff_X_zero_mul_fin2 {R : Type*} [CommSemiring R] (d n : ℕ)
    (F : MvPowerSeries (Fin 2) R) :
    coeff (fin2 d n) (X 0 * F) = if 1 ≤ d then coeff (fin2 (d - 1) n) F else 0 := by
  rw [mul_comm, X_def, coeff_mul_monomial]
  rcases d with _ | k
  · have hnle : ¬ Finsupp.single (0 : Fin 2) 1 ≤ fin2 0 n := fun h ↦ by
      have h0 := h 0; simp at h0
    simp [hnle]
  · have hle : Finsupp.single (0 : Fin 2) 1 ≤ fin2 (k + 1) n := fun i ↦ by fin_cases i <;> simp
    have hsub : fin2 (k + 1) n - Finsupp.single 0 1 = fin2 k n := by ext i; fin_cases i <;> simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hsub, mul_one]
    simp

private lemma coeff_flipTX_fin2 {R : Type*} [Semiring R] (d n : ℕ)
    (F : MvPowerSeries (Fin 2) R) :
    coeff (fin2 d n) (flipTX F) = if d ≤ n then coeff (fin2 (n - d) n) F else 0 := by
  rw [coeff_flipTX, fin2_apply_zero, fin2_apply_one]
  have htail : Finsupp.tail (fin2 d n) = Finsupp.single (0 : Fin 1) n :=
    Finsupp.ext fun j ↦ by fin_cases j; simp [Finsupp.tail, Fin.tail]
  rw [htail, cons_single_zero_eq_fin2]

private lemma ballotEulerianGF_mul_flipTX_rat :
    ballotEulerianGF ℚ * flipTX (ballotEulerianGF ℚ) = 1 + (1 + X 0) * eulerianGF ℚ := by
  ext m
  rw [eq_fin2 m]
  generalize m 0 = d, m 1 = n
  have hrhs : coeff (fin2 d n) (1 + (1 + X 0) * eulerianGF ℚ) =
      if n = 0 then (if d = 0 then 1 else 0)
      else ((eulerianSeq n d : ℚ) + (eulerianSeq n ((d : ℤ) - 1) : ℚ)) / n.factorial := by
    rw [show (1 + (1 + X 0) * eulerianGF ℚ : MvPowerSeries (Fin 2) ℚ) =
        1 + eulerianGF ℚ + X 0 * eulerianGF ℚ by ring]
    simp only [map_add, coeff_one, fin2_eq_zero_iff, coeff_eulerianGF, coeff_X_zero_mul_fin2,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, and_true, add_zero]
      split_ifs with hd1 <;> simp
    · have hn1 : 1 ≤ n := by omega
      simp only [hn, and_false, ↓reduceIte, hn1, zero_add]
      rcases d with _ | k
      · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, add_zero, Nat.cast_zero, zero_sub]
        rw [eulerianSeq_eq_zero_of_lt_zero_right _ (by omega : (-1 : ℤ) < 0)]
        simp
      · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
          show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, add_div]
  rw [hrhs, coeff_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · have hbij : ∑ p ∈ Finset.antidiagonal (fin2 d 0),
        coeff p.1 (ballotEulerianGF ℚ) * coeff p.2 (flipTX (ballotEulerianGF ℚ)) =
        ∑ ab ∈ Finset.antidiagonal d,
          (ballotEulerian 0 ab.1 : ℚ) * if ab.2 = 0 then 1 else 0 := by
      refine Finset.sum_bij (fun p _ ↦ (p.1 0, p.2 0)) ?_ ?_ ?_ ?_
      · intro p hp
        have h0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
        simpa using h0
      · intro p hp q hq hpq
        have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        have hq1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hq) 1
        simp only [Finsupp.add_apply, fin2_apply_one, Nat.add_eq_zero_iff] at hp1 hq1
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext (by ext i; fin_cases i <;> simp [hpq.1, hp1.1, hq1.1])
          (by ext i; fin_cases i <;> simp [hpq.2, hp1.2, hq1.2])
      · intro ab hab
        exact ⟨(fin2 ab.1 0, fin2 ab.2 0),
          by rw [Finset.mem_antidiagonal, fin2_add, Finset.mem_antidiagonal.mp hab, add_zero],
          by simp⟩
      · intro p hp
        have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        simp only [Finsupp.add_apply, fin2_apply_one, Nat.add_eq_zero_iff] at hp1
        have hp_fst : p.1 = fin2 (p.1 0) 0 := by conv_lhs => rw [eq_fin2 p.1, hp1.1]
        have hp_snd : p.2 = fin2 (p.2 0) 0 := by conv_lhs => rw [eq_fin2 p.2, hp1.2]
        rw [hp_fst, hp_snd, coeff_ballotEulerianGF, coeff_flipTX_fin2]
        simp
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hbij]
    rcases d with _ | k
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases eq_or_ne ab.2 0 with hb | hb
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hb).elim,
          ballotEulerian_zero_of_ne_zero (by omega), Nat.cast_zero, zero_mul]
      · simp [hb]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hn1 : 1 ≤ n := by omega
    have hconv := congr_arg (Nat.cast (R := ℚ)) (eulerianSeq_add_pred_eq_sum_ballotEulerian hn1 d)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hconv
    rw [hconv, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have hprod_antidiag : ∑ p ∈ Finset.antidiagonal (fin2 d n),
        coeff p.1 (ballotEulerianGF ℚ) * coeff p.2 (flipTX (ballotEulerianGF ℚ)) =
        ∑ l ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (d + 1),
          coeff (fin2 (d - b) (n - l)) (ballotEulerianGF ℚ) *
            coeff (fin2 b l) (flipTX (ballotEulerianGF ℚ)) := by
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_bij
        (fun x _ ↦ (fin2 (d - x.2) (n - x.1), fin2 x.2 x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hl, hb⟩ := Finset.mem_sigma.mp hx
        rw [Finset.mem_range] at hl hb
        rw [Finset.mem_antidiagonal, fin2_add, Nat.sub_add_cancel (by omega),
          Nat.sub_add_cancel (by omega)]
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq, fin2_inj] at hxy
        exact Sigma.ext hxy.2.2 (heq_of_eq hxy.2.1)
      · intro p hp
        have hd_eq := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
        have hn_eq := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
        simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hd_eq hn_eq
        refine ⟨⟨p.2 1, p.2 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
        ext i <;> fin_cases i <;> simp <;> omega
      · intro _ _; rfl
    rw [hprod_antidiag]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.cast_choose ℚ hln]
    have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_l : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_nl : ((n - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hinner : ∑ b ∈ Finset.range (d + 1),
        coeff (fin2 (d - b) (n - l)) (ballotEulerianGF ℚ) *
          coeff (fin2 b l) (flipTX (ballotEulerianGF ℚ)) =
        (∑ k ∈ Finset.range (l + 1),
          (ballotEulerian l k : ℚ) *
            (ballotEulerian ((n : ℤ) - l) ((d : ℤ) - l + k) : ℚ)) /
          ((l.factorial : ℚ) * ((n - l).factorial : ℚ)) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp_rw [← div_eq_mul_inv]
      rw [show ((n : ℤ) - (l : ℤ)) = ((n - l : ℕ) : ℤ) by omega]
      have hsum1 : ∑ b ∈ Finset.range (d + 1),
          coeff (fin2 (d - b) (n - l)) (ballotEulerianGF ℚ) *
            coeff (fin2 b l) (flipTX (ballotEulerianGF ℚ)) =
          ∑ b ∈ Finset.range (min d l + 1),
            ((ballotEulerian l (l - b : ℕ) : ℚ) *
              (ballotEulerian (n - l : ℕ) (d - b : ℕ) : ℚ)) /
              ((l.factorial : ℚ) * ((n - l).factorial : ℚ)) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : min d l + 1 ≤ d + 1))]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.mem_range] at hb
          rw [coeff_ballotEulerianGF, coeff_flipTX_fin2,
            ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, coeff_ballotEulerianGF]
          simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
        · intro b hb hnot
          rw [Finset.mem_range] at hb hnot
          rw [coeff_flipTX_fin2, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]
      rw [hsum1]; symm
      have hsum2 : ∑ k ∈ Finset.range (l + 1),
          ((ballotEulerian l k : ℚ) *
            (ballotEulerian (n - l : ℕ) ((d : ℤ) - l + k) : ℚ)) /
            ((l.factorial : ℚ) * ((n - l).factorial : ℚ)) =
          ∑ b ∈ Finset.range (l + 1),
            ((ballotEulerian l (l - b : ℕ) : ℚ) *
              (ballotEulerian (n - l : ℕ) ((d : ℤ) - b) : ℚ)) /
              ((l.factorial : ℚ) * ((n - l).factorial : ℚ)) := by
        conv_lhs => rw [← Finset.sum_flip]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbl : b ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        congr 4; omega
      rw [hsum2, ← Finset.sum_subset (Finset.range_mono (by omega : min d l + 1 ≤ l + 1))]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        congr 3
        exact congr_arg _ (by omega : (d : ℤ) - (b : ℤ) = ((d - b : ℕ) : ℤ))
      · intro b hb hnot
        rw [Finset.mem_range] at hb hnot
        rw [ballotEulerian_eq_zero_of_lt_zero_right ((n - l : ℕ) : ℤ)
          (d := (d : ℤ) - b) (by omega), Nat.cast_zero, mul_zero, zero_div]
    rw [hinner]
    field_simp

private lemma map_algebraMap_ballotEulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (ballotEulerianGF ℚ) = ballotEulerianGF R := by
  ext m; rw [eq_fin2 m, coeff_map, coeff_ballotEulerianGF, coeff_ballotEulerianGF]; rfl

private lemma map_algebraMap_eulerianGF (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (eulerianGF ℚ) = eulerianGF R := by
  ext m; rw [eq_fin2 m, coeff_map, coeff_eulerianGF, coeff_eulerianGF]; split_ifs <;> simp

private lemma map_algebraMap_flipTX {r : ℕ} (R : Type*) [CommRing R] [Algebra ℚ R]
    (F : MvPowerSeries (Fin (r + 2)) ℚ) :
    MvPowerSeries.map (algebraMap ℚ R) (flipTX F) =
      flipTX (MvPowerSeries.map (algebraMap ℚ R) F) := by
  ext m; rw [coeff_map, coeff_flipTX, coeff_flipTX]; split_ifs <;> simp

/-- Bivariate ballot generating function identity over any $\mathbb{Q}$-algebra:
$B(t, x)\, B(1/t, t x) = 1 + (1 + t) A(t, x)$. -/
theorem ballotEulerianGF_mul_flipTX (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotEulerianGF R * flipTX (ballotEulerianGF R) = 1 + (1 + X 0) * eulerianGF R := by
  have h := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) ballotEulerianGF_mul_flipTX_rat
  simpa [map_mul, map_add, map_algebraMap_ballotEulerianGF, map_algebraMap_flipTX,
    map_algebraMap_eulerianGF] using h

private lemma coeff_substTXAddXY_monomial {R : Type*} [CommRing R] (d n j a b : ℕ) :
    coeff (fin3 d n j) ((X 0 : MvPowerSeries (Fin 3) R) ^ a * (X 1 + X 1 * X 2) ^ b) =
      if a = d ∧ b = n then (b.choose j : R) else 0 := by
  have hpow : (X 0 : MvPowerSeries (Fin 3) R) ^ a * (X 1 + X 1 * X 2) ^ b =
      ∑ r ∈ Finset.range (b + 1),
        MvPowerSeries.C (b.choose r : R) * monomial (fin3 a b r) 1 := by
    have hxy : (X 1 + X 1 * X 2 : MvPowerSeries (Fin 3) R) ^ b =
        (X 1) ^ b * (1 + X 2) ^ b := by rw [← mul_pow]; ring_nf
    rw [hxy, add_comm 1 (X 2), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmon : (X 0 : MvPowerSeries (Fin 3) R) ^ a * X 1 ^ b * X 2 ^ r =
        monomial (fin3 a b r) 1 := by
      rw [X_pow_eq, X_pow_eq, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial,
        mul_one, mul_one, ← fin3_def]
    rw [hmon, mul_comm, map_natCast]
  rw [hpow, map_sum]
  simp only [coeff_C_mul, coeff_monomial, fin3_inj, mul_ite, mul_one, mul_zero]
  by_cases hab : a = d ∧ b = n
  · rcases hab with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim]
    by_cases hj : j ≤ b
    · rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        exact ite_eq_right_iff.mpr fun h ↦ (hr h.2.2.symm).elim
      · intro hj'
        exact absurd (Finset.mem_range.mpr (by omega)) hj'
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso; rw [Finset.mem_range] at hr; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hab ⟨h.1.symm, h.2.1.symm⟩).elim

/-- Explicit coefficient formula for `subst (substTXAddXY R) F`:
$[t^d x^n y^j] F(t, x + x y) = \binom{n}{j} [t^d x^n] F(t, x)$. -/
theorem coeff_subst_substTXAddXY {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (d n j : ℕ) :
    coeff (fin3 d n j) (subst (substTXAddXY R) F) =
      (n.choose j : R) * coeff (fin2 d n) F := by
  rw [coeff_subst (hasSubst_substTXAddXY R)]
  have hprod : ∀ m : Fin 2 →₀ ℕ,
      (m.prod fun s e ↦ substTXAddXY R s ^ e) =
        (X 0 : MvPowerSeries (Fin 3) R) ^ (m 0) * (X 1 + X 1 * X 2) ^ (m 1) := fun m ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  simp_rw [hprod, coeff_substTXAddXY_monomial, smul_eq_mul]
  rw [finsum_eq_single _ (fin2 d n)]
  · simp [mul_comm]
  · intro m hm
    have hnot : ¬ (m 0 = d ∧ m 1 = n) := fun ⟨h0, h1⟩ ↦ hm ((eq_fin2 m).trans (by rw [h0, h1]))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]

/-- Commutation of `flipTX` with $(t, x) \mapsto (t, x + x y)$ (`substTXAddXY`). -/
theorem flipTX_subst_substTXAddXY {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    flipTX (subst (substTXAddXY R) F) = subst (substTXAddXY R) (flipTX F) := by
  ext m
  rw [eq_fin3 m]
  generalize m 0 = d, m 1 = n, m 2 = j
  have htail : Finsupp.tail (fin3 d n j) = fin2 n j :=
    Finsupp.ext fun s ↦ by fin_cases s <;> simp [Finsupp.tail, Fin.tail]
  rw [coeff_flipTX, fin3_apply_zero, fin3_apply_one, htail, cons_fin2_eq_fin3,
    coeff_subst_substTXAddXY, coeff_subst_substTXAddXY, coeff_flipTX_fin2]
  by_cases hdn : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, ite_eq_left_iff.mpr fun h ↦ (h hdn).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn,
      ite_eq_right_iff.mpr fun h ↦ absurd h hdn, mul_zero]

/-- Substituted ballot generating function identity over any $\mathbb{Q}$-algebra:
$B(t, x + x y)\, B(1/t, t x (1 + y)) = 1 + (1 + t) A(t, x + x y)$. -/
theorem subst_ballotEulerianGF_mul_flipTX (R : Type*) [CommRing R] [Algebra ℚ R] :
    subst (substTXAddXY R) (ballotEulerianGF R) *
      subst (substTXAddXY R) (flipTX (ballotEulerianGF R)) =
        1 + (1 + X 0) * subst (substTXAddXY R) (eulerianGF R) := by
  have h := congr_arg (substAlgHom (hasSubst_substTXAddXY R)) (ballotEulerianGF_mul_flipTX R)
  simpa only [map_mul, map_add, map_one, substAlgHom_apply,
    subst_X (hasSubst_substTXAddXY R), substTXAddXY_zero] using h

end GeneratingFunctionWZ

/-! ### 2. Theorem 1.3 (Wang and Zhao Exponential Formula, `\label{Wang and Zhao}`) -/

section WangZhao

/-- Odd-degree Eulerian exponent series of the bivariate ballot generating function:
$$
x + 2 \sum_{k \ge 1} \sum_{d = 0}^{k - 1} A(2k, d)\, t^{d + 1} \frac{x^{2k + 1}}{(2k + 1)!}.
$$ -/
noncomputable def wangZhaoExponent (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries (Fin 2) R :=
  fun m ↦
    if m 1 = 1 ∧ m 0 = 0 then 1
    else if 3 ≤ m 1 ∧ Odd (m 1) ∧ 1 ≤ m 0 ∧ 2 * m 0 < m 1 then
      algebraMap ℚ R ((2 * eulerianSeq (m 1 - 1) (m 0 - 1) : ℚ) / (m 1).factorial)
    else 0

@[simp, grind =] theorem coeff_wangZhaoExponent (R : Type*) [CommRing R] [Algebra ℚ R]
    (d n : ℕ) :
    coeff (fin2 d n) (wangZhaoExponent R) =
      if n = 1 ∧ d = 0 then 1
      else if 3 ≤ n ∧ Odd n ∧ 1 ≤ d ∧ 2 * d < n then
        algebraMap ℚ R ((2 * eulerianSeq (n - 1) (d - 1) : ℚ) / n.factorial)
      else 0 := by
  rw [coeff_apply]; simp [wangZhaoExponent]

@[simp] theorem constantCoeff_wangZhaoExponent (R : Type*) [CommRing R] [Algebra ℚ R] :
    constantCoeff (wangZhaoExponent R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_wangZhaoExponent]; simp

private lemma coeff_pow_upper_diag {f : MvPowerSeries (Fin 2) ℚ}
    (hf : ∀ m, coeff m f ≠ 0 → 2 * m 0 < m 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ m, coeff m (f ^ k) ≠ 0 → 2 * m 0 < m 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · intro m hm; simpa using hf m (by simpa using hm)
    · intro m hm
      rw [pow_succ, coeff_mul] at hm
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have h1 := ih (by omega) p.1 (left_ne_zero_of_mul hpne)
      have h2 := hf p.2 (right_ne_zero_of_mul hpne)
      have hd := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have hn := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
      simp only [Finsupp.add_apply] at hd hn
      omega

private lemma coeff_pow_lower_diag {f : MvPowerSeries (Fin 2) ℚ}
    (hf : ∀ m, coeff m f ≠ 0 → m 1 < 2 * m 0) :
    ∀ k : ℕ, 1 ≤ k → ∀ m, coeff m (f ^ k) ≠ 0 → m 1 < 2 * m 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · intro m hm; simpa using hf m (by simpa using hm)
    · intro m hm
      rw [pow_succ, coeff_mul] at hm
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have h1 := ih (by omega) p.1 (left_ne_zero_of_mul hpne)
      have h2 := hf p.2 (right_ne_zero_of_mul hpne)
      have hd := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
      have hn := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
      simp only [Finsupp.add_apply] at hd hn
      omega

private lemma coeff_formalLog_ballot_support {m : Fin 2 →₀ ℕ}
    (hm : coeff m (formalLog (ballotEulerianGF ℚ)) ≠ 0) : 2 * m 0 < m 1 := by
  set g := ballotEulerianGF ℚ - 1
  have hg0 : constantCoeff g = 0 := by simp [g]
  have hg_supp : ∀ e, coeff e g ≠ 0 → 2 * e 0 < e 1 := fun e he ↦ by
    rw [eq_fin2 e] at he
    simp only [g, map_sub, coeff_ballotEulerianGF, coeff_one, fin2_eq_zero_iff] at he
    rcases eq_or_ne (e 1) 0 with hn0 | hn0
    · rcases eq_or_ne (e 0) 0 with hd0 | hd0
      · simp [hn0, hd0] at he
      · simp [hn0, hd0, ballotEulerian_zero_of_ne_zero (Int.natCast_ne_zero.mpr hd0)] at he
    · by_contra hge
      rw [ite_eq_right_iff.mpr fun h : e 0 = 0 ∧ e 1 = 0 ↦ (hn0 h.2).elim, sub_zero,
        Algebra.algebraMap_self, RingHom.id_apply,
        ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)] at he
      simp at he
  rw [formalLog_def, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg0)] at hm
  by_contra hge
  apply hm
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [PowerSeries.coeff_log]
  · have h0 : coeff m (g ^ k) = 0 := by
      by_contra hne; exact hge (coeff_pow_upper_diag hg_supp k (by omega) m hne)
    simp [h0]

private lemma coeff_formalLog_flip_ballot_support {m : Fin 2 →₀ ℕ}
    (hm : coeff m (formalLog (flipTX (ballotEulerianGF ℚ))) ≠ 0) : m 1 < 2 * m 0 := by
  set g : MvPowerSeries (Fin 2) ℚ := flipTX (ballotEulerianGF ℚ) - 1
  have hc_flip : constantCoeff (flipTX (ballotEulerianGF ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_flipTX_fin2]; simp
  have hg0 : constantCoeff g = 0 := by simp [g, hc_flip]
  have hg_supp : ∀ e, coeff e g ≠ 0 → e 1 < 2 * e 0 := fun e he ↦ by
    rw [eq_fin2 e] at he
    simp only [g, map_sub, coeff_flipTX_fin2, coeff_one, fin2_eq_zero_iff] at he
    rcases eq_or_ne (e 1) 0 with hn0 | hn0
    · rcases eq_or_ne (e 0) 0 with hd0 | hd0
      · simp [hn0, hd0] at he
      · simp [hn0, hd0] at he
    · by_contra hle
      by_cases hdn : e 0 ≤ e 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim,
          ite_eq_right_iff.mpr fun h : e 0 = 0 ∧ e 1 = 0 ↦ (hn0 h.2).elim, sub_zero,
          coeff_ballotEulerianGF, Algebra.algebraMap_self, RingHom.id_apply,
          ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)] at he
        simp at he
      · omega
  rw [formalLog_def, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg0)] at hm
  by_contra hge
  apply hm
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [PowerSeries.coeff_log]
  · have h0 : coeff m (g ^ k) = 0 := by
      by_contra hne; exact hge (coeff_pow_lower_diag hg_supp k (by omega) m hne)
    simp [h0]

private noncomputable def substTNegX (R : Type*) [CommRing R] :
    Fin 2 → MvPowerSeries (Fin 2) R := ![X 0, -X 1]

private lemma hasSubst_substTNegX (R : Type*) [CommRing R] : HasSubst (substTNegX R) where
  const_coeff s := by fin_cases s <;> simp [substTNegX]
  coeff_zero _ := Set.toFinite _

private lemma coeff_subst_substTNegX {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) (d n : ℕ) :
    coeff (fin2 d n) (subst (substTNegX R) F) = (-1 : R) ^ n * coeff (fin2 d n) F := by
  rw [coeff_subst (hasSubst_substTNegX R)]
  have hprod : ∀ m : Fin 2 →₀ ℕ,
      (m.prod fun s e ↦ substTNegX R s ^ e) =
        (-1 : R) ^ (m 1) • monomial (fin2 (m 0) (m 1)) (1 : R) := fun m ↦ by
    have hc : MvPowerSeries.C (σ := Fin 2) ((-1 : R) ^ m 1) = (-1) ^ m 1 := by simp
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [substTNegX, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm (X 0 ^ m 0), mul_assoc,
      X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one, ← fin2_def, smul_eq_C_mul, hc]
  simp_rw [hprod, map_smul, coeff_monomial, fin2_inj, smul_eq_mul]
  rw [finsum_eq_single _ (fin2 d n)]
  · simp [mul_comm]
  · intro m hm
    have hnot : ¬ (d = m 0 ∧ n = m 1) :=
      fun ⟨h0, h1⟩ ↦ hm ((eq_fin2 m).trans (by rw [← h0, ← h1]))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, mul_zero]

private lemma pderiv_one_formalLog_prod_rat :
    MvPowerSeries.pderiv 1 (formalLog (1 + (1 + X 0) * eulerianGF ℚ)) =
      1 + X 0 + X 0 * (eulerianGF ℚ + subst (substTNegX ℚ) (eulerianGF ℚ)) := by
  set U : MvPowerSeries (Fin 2) ℚ := 1 + (1 + X 0) * eulerianGF ℚ
  have hU0 : constantCoeff U = 1 := by simp [U]
  have hU_unit : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [hU0]; exact isUnit_one)
  have hrel1 := t_sub_exp_mul_one_add_eulerianGF ℚ
  have hexp_neg : subst (substTNegX ℚ) (expTSubOneX ℚ) = expOneSubTX ℚ := by
    rw [expTSubOneX_def, expOneSubTX_def,
      subst_formalExp (hasSubst_substTNegX ℚ) ⟨1, by simp⟩]
    congr 1
    rw [← coe_substAlgHom (hasSubst_substTNegX ℚ), map_mul, map_sub, map_one,
      coe_substAlgHom, subst_X (hasSubst_substTNegX ℚ), subst_X (hasSubst_substTNegX ℚ)]
    simp only [substTNegX, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hrel2 : (X 0 - expOneSubTX ℚ) * subst (substTNegX ℚ) (eulerianGF ℚ) =
      expOneSubTX ℚ - 1 := by
    have h := congr_arg (substAlgHom (hasSubst_substTNegX ℚ)) (t_sub_exp_mul_eulerianGF ℚ)
    simp only [map_mul, map_sub, map_one, substAlgHom_apply,
      subst_X (hasSubst_substTNegX ℚ), hexp_neg] at h
    simpa [substTNegX] using h
  have hp1 : MvPowerSeries.pderiv (1 : Fin 2) ((X 0 - expTSubOneX ℚ) * U) =
      MvPowerSeries.pderiv (1 : Fin 2) (X 0 * expTSubOneX ℚ - 1) := congr_arg _ hrel1
  have hpX0 : MvPowerSeries.pderiv (1 : Fin 2) (X 0 : MvPowerSeries (Fin 2) ℚ) = 0 := by
    rw [pderiv_X, Pi.single_eq_of_ne (by decide)]
  simp only [Derivation.leibniz, map_sub, hpX0, pderiv_one_expTSubOneX,
    Derivation.map_one_eq_zero, smul_eq_mul] at hp1
  have hpU : (X 0 - expTSubOneX ℚ) * MvPowerSeries.pderiv 1 U =
      (X 0 - 1) * expTSubOneX ℚ * (U + X 0) := by linear_combination hp1
  have hkey : (X 0 * expTSubOneX ℚ - 1) * expOneSubTX ℚ = X 0 - expOneSubTX ℚ := by
    calc (X 0 * expTSubOneX ℚ - 1) * expOneSubTX ℚ
        = X 0 * (expTSubOneX ℚ * expOneSubTX ℚ) - expOneSubTX ℚ := by ring
      _ = X 0 - expOneSubTX ℚ := by rw [expTSubOneX_mul_expOneSubTX, mul_one]
  have hprod_check :
      (X 0 - expTSubOneX ℚ) * (U * (1 + X 0 + X 0 * (eulerianGF ℚ +
        subst (substTNegX ℚ) (eulerianGF ℚ)))) =
      (X 0 - expTSubOneX ℚ) * MvPowerSeries.pderiv 1 U := by
    rw [hpU, ← mul_assoc, show (X 0 - expTSubOneX ℚ) * U = X 0 * expTSubOneX ℚ - 1 from hrel1]
    calc (X 0 * expTSubOneX ℚ - 1) *
          (1 + X 0 + X 0 * (eulerianGF ℚ + subst (substTNegX ℚ) (eulerianGF ℚ)))
        = (X 0 * expTSubOneX ℚ - 1) * (1 + X 0 + X 0 * eulerianGF ℚ) +
          X 0 * ((X 0 * expTSubOneX ℚ - 1) *
            (expOneSubTX ℚ * expTSubOneX ℚ) * subst (substTNegX ℚ) (eulerianGF ℚ)) := by
          rw [expOneSubTX_mul_expTSubOneX, mul_one]; ring
      _ = (X 0 * expTSubOneX ℚ - 1) * (1 + X 0 + X 0 * eulerianGF ℚ) +
          X 0 * expTSubOneX ℚ * ((X 0 - expOneSubTX ℚ) *
            subst (substTNegX ℚ) (eulerianGF ℚ)) := by
          rw [← mul_assoc (X 0 * expTSubOneX ℚ - 1), hkey]; ring
      _ = (X 0 * expTSubOneX ℚ - 1) * (1 + X 0 + X 0 * eulerianGF ℚ) +
          X 0 * expTSubOneX ℚ * (expOneSubTX ℚ - 1) := by rw [hrel2]
      _ = (X 0 * expTSubOneX ℚ - 1) * (1 + X 0) +
          X 0 * (X 0 * expTSubOneX ℚ - 1) * eulerianGF ℚ +
          X 0 * (expTSubOneX ℚ * expOneSubTX ℚ) - X 0 * expTSubOneX ℚ := by ring
      _ = (X 0 - 1) * expTSubOneX ℚ * (U + X 0) := by
          rw [expTSubOneX_mul_expOneSubTX]
          have he : expTSubOneX ℚ * eulerianGF ℚ = X 0 * eulerianGF ℚ - expTSubOneX ℚ + 1 := by
            linear_combination -(t_sub_exp_mul_eulerianGF ℚ)
          simp only [U]
          linear_combination he
  have hT_unit : IsUnit (X 0 - expTSubOneX ℚ) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hU_rhs := hT_unit.mul_right_inj.mp hprod_check
  have hlog := mul_pderiv_formalLog hU0 (1 : Fin 2)
  exact hU_unit.mul_right_inj.mp (hlog.trans hU_rhs.symm)

private lemma formalLog_ballotEulerianGF_rat :
    formalLog (ballotEulerianGF ℚ) = wangZhaoExponent ℚ := by
  set L₁ : MvPowerSeries (Fin 2) ℚ := formalLog (ballotEulerianGF ℚ)
  set L₂ : MvPowerSeries (Fin 2) ℚ := formalLog (flipTX (ballotEulerianGF ℚ))
  set U : MvPowerSeries (Fin 2) ℚ := 1 + (1 + X 0) * eulerianGF ℚ
  have hc_flip : constantCoeff (flipTX (ballotEulerianGF ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← fin2_zero, coeff_flipTX_fin2]; simp
  have hadd : L₁ + L₂ = formalLog U := by
    rw [← formalLog_mul (constantCoeff_ballotEulerianGF ℚ) hc_flip, ballotEulerianGF_mul_flipTX]
  ext m
  rw [eq_fin2 m]
  generalize m 0 = d, m 1 = n
  by_cases hlt : 2 * d < n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    have hL2 : coeff (fin2 d (k + 1)) L₂ = 0 := by
      by_contra hne
      have := coeff_formalLog_flip_ballot_support hne
      simp at this; omega
    have hsum_c : coeff (fin2 d (k + 1)) L₁ = coeff (fin2 d (k + 1)) (formalLog U) := by
      have hc := congr_arg (coeff (fin2 d (k + 1))) hadd
      rw [map_add, hL2, add_zero] at hc
      exact hc
    rw [hsum_c]
    have hp := congr_arg (coeff (fin2 d k)) pderiv_one_formalLog_prod_rat
    have hp_lhs : coeff (fin2 d k) (MvPowerSeries.pderiv 1 (formalLog U)) =
        coeff (fin2 d (k + 1)) (formalLog U) * ((k : ℚ) + 1) := by
      rw [coeff_pderiv]
      have h1 : fin2 d k + Finsupp.single 1 1 = fin2 d (k + 1) := by ext i; fin_cases i <;> simp
      simp [h1]
    rw [hp_lhs] at hp
    rw [coeff_wangZhaoExponent]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hd0 : d = 0 := by omega
      subst hd0
      simp only [and_self, ↓reduceIte]
      have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        fun h ↦ by simpa using DFunLike.congr_fun h 0
      rw [map_add, map_add, coeff_X_zero_mul_fin2] at hp
      simp only [Nat.cast_zero, zero_add, mul_one, coeff_one, coeff_X, fin2_zero,
        ↓reduceIte, h01, nonpos_iff_eq_zero, one_ne_zero, add_zero] at hp
      exact hp
    · have hk1 : 1 ≤ k := by omega
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega]
      simp only [map_add, coeff_one, fin2_eq_zero_iff, hk0, and_false, ↓reduceIte, coeff_X,
        coeff_X_zero_mul_fin2, zero_add] at hp
      have hX0_zero : (if fin2 d k = Finsupp.single 0 1 then (1 : ℚ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hk0 (by simpa using DFunLike.congr_fun h 1)).elim
      rw [hX0_zero, zero_add] at hp
      have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hfac_succ : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [ite_eq_right_iff.mpr fun _ ↦ by omega] at hp
        rw [ite_eq_right_iff.mpr fun _ ↦ by exfalso; omega]
        exact (mul_eq_zero.mp hp).resolve_right hk_ne
      · have hd1 : 1 ≤ d := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hd1).elim, coeff_subst_substTNegX,
          coeff_eulerianGF, ite_eq_left_iff.mpr fun h ↦ (h hk1).elim] at hp
        simp only [Algebra.algebraMap_self, RingHom.id_apply] at hp
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | hodd_k
        · have hodd_n : Odd (k + 1) := ⟨r, by omega⟩
          have hp' : coeff (fin2 d (k + 1)) (formalLog U) * ((k : ℚ) + 1) =
              2 * ((eulerianSeq k (d - 1 : ℕ) : ℚ) / k.factorial) := by
            have hpow : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow ⟨r, hr⟩
            rw [hpow, one_mul] at hp; linarith
          rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hodd_n, hd1, hlt⟩).elim,
            show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
            show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, hfac_succ]
          have hk_fac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          apply mul_right_cancel₀ hk_ne
          rw [hp']
          field_simp
        · have hp' : coeff (fin2 d (k + 1)) (formalLog U) * ((k : ℚ) + 1) = 0 := by
            have hpow : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd_k
            rw [hpow] at hp; linarith
          have hnot_odd : ¬ Odd (k + 1) := by
            obtain ⟨r, hr⟩ := hodd_k; rw [hr]; intro ⟨s, hs⟩; omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot_odd h.2.1).elim]
          exact (mul_eq_zero.mp hp').resolve_right hk_ne
  · have hL1 : coeff (fin2 d n) L₁ = 0 := by
      by_contra hne
      have := coeff_formalLog_ballot_support hne
      simp at this; omega
    rw [hL1, coeff_wangZhaoExponent, ite_eq_right_iff.mpr fun _ ↦ by exfalso; omega,
      ite_eq_right_iff.mpr fun _ ↦ by exfalso; omega]

private lemma map_algebraMap_wangZhaoExponent (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPowerSeries.map (algebraMap ℚ R) (wangZhaoExponent ℚ) = wangZhaoExponent R := by
  ext m
  rw [eq_fin2 m, coeff_map, coeff_wangZhaoExponent, coeff_wangZhaoExponent]
  split_ifs <;> simp

/-- Exponential formula for the bivariate ballot Eulerian generating function over any
$\mathbb{Q}$-algebra:
$$
B(t, x) = \exp\!\left(x + 2 \sum_{k \ge 1} \sum_{d = 0}^{k - 1}
  A(2k, d)\, t^{d + 1} \frac{x^{2k + 1}}{(2k + 1)!}\right).
$$ -/
theorem ballotEulerianGF_eq_formalExp (R : Type*) [CommRing R] [Algebra ℚ R] :
    ballotEulerianGF R = formalExp (wangZhaoExponent R) := by
  have hrat : ballotEulerianGF ℚ = formalExp (wangZhaoExponent ℚ) := by
    rw [← formalLog_ballotEulerianGF_rat, formalExp_formalLog (constantCoeff_ballotEulerianGF ℚ)]
  have h := congr_arg (MvPowerSeries.map (algebraMap ℚ R)) hrat
  rw [map_algebraMap_ballotEulerianGF,
    map_formalExp ⟨1, by simp⟩ (algebraMap ℚ R), map_algebraMap_wangZhaoExponent] at h
  exact h

end WangZhao

/-! ### 3. Theorem 1.1 (Bernardi–Duplantier–Nadeau, `\label{thm:BDN}`) -/

section BernardiDuplantierNadeau

private def SupportedDiag (F : MvPowerSeries (Fin 2) ℚ) : Prop :=
  ∀ m, coeff m F ≠ 0 → m 0 ≤ m 1

private noncomputable def evalTAtOne (F : MvPowerSeries (Fin 2) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ Finset.range (n + 1), coeff (fin2 d n) F

private lemma coeff_evalTAtOne (F : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (evalTAtOne F) = ∑ d ∈ Finset.range (n + 1), coeff (fin2 d n) F :=
  PowerSeries.coeff_mk n _

private lemma evalTAtOne_mul {F G : MvPowerSeries (Fin 2) ℚ}
    (hF : SupportedDiag F) (hG : SupportedDiag G) :
    evalTAtOne (F * G) = evalTAtOne F * evalTAtOne G := by
  ext n
  rw [coeff_evalTAtOne, PowerSeries.coeff_mul]
  simp_rw [coeff_evalTAtOne, coeff_mul, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hfilter : ∑ x ∈ (Finset.range (n + 1)).sigma (fun d ↦ Finset.antidiagonal (fin2 d n)),
        coeff x.2.1 F * coeff x.2.2 G =
      ∑ x ∈ ((Finset.range (n + 1)).sigma
        (fun d ↦ Finset.antidiagonal (fin2 d n))).filter
          (fun x ↦ x.2.1 0 ≤ x.2.1 1 ∧ x.2.2 0 ≤ x.2.2 1),
        coeff x.2.1 F * coeff x.2.2 G := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    by_contra hne
    exact hnot ⟨by assumption, hF _ (left_ne_zero_of_mul hne), hG _ (right_ne_zero_of_mul hne)⟩
  rw [hfilter]
  symm
  refine Finset.sum_bij
    (fun y _ ↦ ⟨y.2.1 + y.2.2, (fin2 y.2.1 y.1.1, fin2 y.2.2 y.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, d₁, d₂⟩ hy
    obtain ⟨hab, hd⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hd
    dsimp only at hab hd₁ hd₂
    rw [Finset.mem_antidiagonal] at hab
    rw [Finset.mem_range] at hd₁ hd₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega), ?_⟩, ?_⟩
    · rw [Finset.mem_antidiagonal]; dsimp; rw [fin2_add, hab]
    · simp; omega
  · rintro ⟨⟨a₁, a₂⟩, d₁, d₂⟩ _ ⟨⟨b₁, b₂⟩, e₁, e₂⟩ _ heq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, fin2_inj] at heq
    obtain ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
    rfl
  · rintro ⟨d, p₁, p₂⟩ hx
    obtain ⟨hsig, hle₁, hle₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hp⟩ := Finset.mem_sigma.mp hsig
    have h10 : p₁ 0 ≤ p₁ 1 := hle₁
    have h20 : p₂ 0 ≤ p₂ 1 := hle₂
    have hp0 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
    have hp1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 1
    simp only [Finsupp.add_apply, fin2_apply_zero, fin2_apply_one] at hp0 hp1
    refine ⟨⟨(p₁ 1, p₂ 1), (p₁ 0, p₂ 0)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_antidiagonal.mpr hp1, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega),
          Finset.mem_range.mpr (by dsimp; omega)⟩⟩, ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq]
    exact ⟨hp0, (eq_fin2 p₁).symm, (eq_fin2 p₂).symm⟩
  · intro _ _; rfl

private lemma supportedDiag_ballotEulerianGF : SupportedDiag (ballotEulerianGF ℚ) := by
  intro m hm
  rw [eq_fin2 m, coeff_ballotEulerianGF, Algebra.algebraMap_self, RingHom.id_apply] at hm
  rcases eq_or_ne (m 1) 0 with hn0 | hn0
  · by_contra hgt
    have hd0 : ((m 0 : ℕ) : ℤ) ≠ 0 := by omega
    rw [hn0, Nat.cast_zero, ballotEulerian_zero_of_ne_zero hd0] at hm
    simp at hm
  · by_contra hgt
    rw [ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)] at hm
    simp at hm

private lemma supportedDiag_pderiv_wangZhaoExponent :
    SupportedDiag (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ)) := by
  intro m hm
  rw [eq_fin2 m, coeff_pderiv] at hm
  have hadd : fin2 (m 0) (m 1) + Finsupp.single 1 1 = fin2 (m 0) (m 1 + 1) := by
    ext i; fin_cases i <;> simp
  rw [hadd, coeff_wangZhaoExponent] at hm
  split_ifs at hm with h1 h2
  · omega
  · omega
  · simp at hm

private lemma two_mul_sum_eulerian_half {k : ℕ} (hk : 1 ≤ k) :
    2 * ∑ j ∈ Finset.range k, (2 * k).eulerianNumber j = (2 * k).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have htot := Nat.sum_eulerianNumber (by omega : 1 ≤ 2 * (m + 1))
  rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, Finset.sum_range_add] at htot
  have hflip : ∑ i ∈ Finset.range (m + 1), ((m + 1) + (m + 1)).eulerianNumber ((m + 1) + i) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1) + (m + 1)).eulerianNumber j := by
    conv_lhs => rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub := eulerianSeq_sub (n := (((m + 1) + (m + 1) : ℕ) : ℤ)) (by omega) j
    rw [show (((m + 1) + (m + 1) : ℕ) : ℤ) - 1 - (j : ℤ) =
        (((m + 1) + (m - j) : ℕ) : ℤ) by omega,
      eulerianSeq_natCast, eulerianSeq_natCast] at hsub
    exact hsub
  rw [hflip, ← two_mul, show (m + 1) + (m + 1) = 2 * (m + 1) by omega] at htot
  exact htot

private lemma coeff_evalTAtOne_pderiv_wangZhaoExponent (n : ℕ) :
    PowerSeries.coeff n (evalTAtOne (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ))) =
      if Even n then 1 else 0 := by
  rw [coeff_evalTAtOne]
  have hterm : ∀ d : ℕ, coeff (fin2 d n) (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ)) =
      coeff (fin2 d (n + 1)) (wangZhaoExponent ℚ) * ((n : ℚ) + 1) := fun d ↦ by
    rw [coeff_pderiv]
    have hadd : fin2 d n + Finsupp.single 1 1 = fin2 d (n + 1) := by ext i; fin_cases i <;> simp
    simp [hadd]
  simp_rw [hterm, coeff_wangZhaoExponent, Algebra.algebraMap_self, RingHom.id_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hev : Even (k + k) := ⟨k, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
      have hfac_ne : ((k + k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_succ : ((k + k + 1).factorial : ℚ) =
          (((k + k : ℕ) : ℚ) + 1) * ((k + k).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsub_sum : ∑ d ∈ Finset.range (k + k + 1),
          (if k + k + 1 = 1 ∧ d = 0 then (1 : ℚ)
           else if 3 ≤ k + k + 1 ∧ Odd (k + k + 1) ∧ 1 ≤ d ∧ 2 * d < k + k + 1 then
             (2 * eulerianSeq ((k + k + 1 : ℕ) - 1) ((d : ℤ) - 1) : ℚ) / (k + k + 1).factorial
           else 0) * (((k + k : ℕ) : ℚ) + 1) =
          ∑ j ∈ Finset.range k,
            ((2 * (2 * k).eulerianNumber j : ℕ) : ℚ) / ((k + k).factorial : ℚ) := by
        rw [show k + k + 1 = 1 + (k + k) by omega, Finset.sum_range_add, Finset.sum_range_one]
        rw [ite_eq_right_iff.mpr fun _ ↦ by exfalso; omega,
          ite_eq_right_iff.mpr fun _ ↦ by exfalso; omega, zero_mul, zero_add]
        have hsub_r : Finset.range k ⊆ Finset.range (k + k) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub_r]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hcond1 : ¬(1 + (k + k) = 1 ∧ 1 + j = 0) := by omega
          have hcond2 : 3 ≤ 1 + (k + k) ∧ Odd (1 + (k + k)) ∧
              1 ≤ 1 + j ∧ 2 * (1 + j) < 1 + (k + k) :=
            ⟨by omega, ⟨k, by omega⟩, by omega, by omega⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond1,
            ite_eq_left_iff.mpr fun h ↦ (h hcond2).elim]
          have he1 : (((1 + (k + k) : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) := by omega
          have he2 : (((1 + j : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
          rw [he1, he2, eulerianSeq_natCast, show 1 + (k + k) = k + k + 1 by omega, hfac_succ]
          push_cast
          field_simp
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          have hcond1 : ¬(1 + (k + k) = 1 ∧ 1 + j = 0) := by omega
          have hcond2 : ¬(3 ≤ 1 + (k + k) ∧ Odd (1 + (k + k)) ∧
              1 ≤ 1 + j ∧ 2 * (1 + j) < 1 + (k + k)) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcond2, zero_mul]
      rw [hsub_sum]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [← Nat.cast_sum, ← Finset.mul_sum,
        two_mul_sum_eulerian_half hk1, show 2 * k = k + k by omega, div_self hfac_ne]
    · have hnev : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnev]
      have hnodd : ¬ Odd (2 * k + 1 + 1) := by intro ⟨r, hr⟩; omega
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hc1 : ¬(2 * k + 1 + 1 = 1 ∧ d = 0) := by omega
      have hc2 : ¬(3 ≤ 2 * k + 1 + 1 ∧ Odd (2 * k + 1 + 1) ∧ 1 ≤ d ∧ 2 * d < 2 * k + 1 + 1) :=
        fun h ↦ hnodd h.2.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc2, zero_mul]

private lemma coeff_one_sub_X_sq_mul (H : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * H) =
      PowerSeries.coeff n H - if 2 ≤ n then PowerSeries.coeff (n - 2) H else 0 := by
  rw [sub_mul, one_mul, map_sub, sq, mul_assoc]
  congr 1
  rcases n with _ | _ | r
  · simp
  · simp
  · simp

private lemma one_sub_X_sq_mul_evalTAtOne_pderiv_wangZhao :
    (1 - PowerSeries.X ^ 2) * evalTAtOne (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ)) = 1 := by
  ext n
  rw [coeff_one_sub_X_sq_mul, PowerSeries.coeff_one]
  rcases n with _ | _ | r
  · simp [coeff_evalTAtOne_pderiv_wangZhaoExponent]
  · simp [coeff_evalTAtOne_pderiv_wangZhaoExponent]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, show r + 2 - 2 = r by omega,
      coeff_evalTAtOne_pderiv_wangZhaoExponent, coeff_evalTAtOne_pderiv_wangZhaoExponent,
      ite_eq_right_iff.mpr fun h : r + 2 = 0 ↦ (Nat.succ_ne_zero _ h).elim]
    have hev : Even (r + 2) ↔ Even r := ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩,
      fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
    by_cases hr : Even r
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hev.mpr hr)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hr).elim, sub_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hev.mp h) hr,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr, sub_self]

private lemma coeff_evalTAtOne_ballotEulerianGF (n : ℕ) :
    PowerSeries.coeff n (evalTAtOne (ballotEulerianGF ℚ)) =
      (ballotNumber n : ℚ) / n.factorial := by
  rw [coeff_evalTAtOne]
  simp_rw [coeff_ballotEulerianGF, Algebra.algebraMap_self, RingHom.id_apply,
    div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [← Nat.cast_sum, sum_ballotEulerian]

private lemma coeff_evalTAtOne_pderiv_ballotEulerianGF (n : ℕ) :
    PowerSeries.coeff n (evalTAtOne (MvPowerSeries.pderiv 1 (ballotEulerianGF ℚ))) =
      (ballotNumber (n + 1) : ℚ) / n.factorial := by
  rw [coeff_evalTAtOne]
  have hterm : ∀ d : ℕ, coeff (fin2 d n) (MvPowerSeries.pderiv 1 (ballotEulerianGF ℚ)) =
      (ballotEulerian (n + 1 : ℕ) d : ℚ) / n.factorial := fun d ↦ by
    rw [coeff_pderiv]
    have hadd : fin2 d n + Finsupp.single 1 1 = fin2 d (n + 1) := by ext i; fin_cases i <;> simp
    have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [hadd, coeff_ballotEulerianGF, Algebra.algebraMap_self, RingHom.id_apply, hfac]
    simp only [fin2_apply_one]
    field_simp
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hzero : ballotEulerian (n + 1 : ℕ) (n + 1 : ℕ) = 0 :=
    ballotEulerian_eq_zero_of_two_mul_ge (by omega) (by omega)
  have hsum := sum_ballotEulerian (n + 1)
  rw [Finset.sum_range_succ, hzero, add_zero] at hsum
  rw [← Nat.cast_sum, hsum]

private lemma one_sub_X_sq_mul_evalTAtOne_pderiv_ballot :
    (1 - PowerSeries.X ^ 2) * evalTAtOne (MvPowerSeries.pderiv 1 (ballotEulerianGF ℚ)) =
      evalTAtOne (ballotEulerianGF ℚ) := by
  have hpderiv : MvPowerSeries.pderiv 1 (ballotEulerianGF ℚ) =
      ballotEulerianGF ℚ * MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ) := by
    conv_lhs => rw [ballotEulerianGF_eq_formalExp ℚ]
    rw [pderiv_formalExp (constantCoeff_wangZhaoExponent ℚ) 1,
      ← ballotEulerianGF_eq_formalExp ℚ]
  rw [hpderiv, evalTAtOne_mul supportedDiag_ballotEulerianGF
    supportedDiag_pderiv_wangZhaoExponent,
    show (1 - PowerSeries.X ^ 2) *
        (evalTAtOne (ballotEulerianGF ℚ) *
          evalTAtOne (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ))) =
      evalTAtOne (ballotEulerianGF ℚ) *
        ((1 - PowerSeries.X ^ 2) *
          evalTAtOne (MvPowerSeries.pderiv 1 (wangZhaoExponent ℚ))) by ring,
    one_sub_X_sq_mul_evalTAtOne_pderiv_wangZhao, mul_one]

/-- Second-order linear recurrence for the ballot numbers $b_n$:
$b_{n + 1} = b_n + n (n - 1)\, b_{n - 1}$ for all $n \ge 1$. -/
theorem ballotNumber_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    ballotNumber (n + 1) = ballotNumber n + n * (n - 1) * ballotNumber (n - 1) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hc := congr_arg (PowerSeries.coeff 1) one_sub_X_sq_mul_evalTAtOne_pderiv_ballot
    rw [coeff_one_sub_X_sq_mul, ite_eq_right_iff.mpr fun _ ↦ by omega, sub_zero,
      coeff_evalTAtOne_pderiv_ballotEulerianGF, coeff_evalTAtOne_ballotEulerianGF] at hc
    simp only [Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_inj] at hc
    omega
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
    have hc := congr_arg (PowerSeries.coeff (r + 2)) one_sub_X_sq_mul_evalTAtOne_pderiv_ballot
    rw [coeff_one_sub_X_sq_mul, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
      show r + 2 - 2 = r by omega,
      coeff_evalTAtOne_pderiv_ballotEulerianGF, coeff_evalTAtOne_pderiv_ballotEulerianGF,
      coeff_evalTAtOne_ballotEulerianGF] at hc
    have hfac_r : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hfac_r2 : ((r + 2).factorial : ℚ) =
        ((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac_r2] at hc
    have hq : (ballotNumber (r + 3) : ℚ) =
        (ballotNumber (r + 2) : ℚ) +
          ((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) * (ballotNumber (r + 1) : ℚ) := by
      have hc' := congr_arg (· * (((r + 2 : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) * r.factorial)) hc
      field_simp at hc'
      linarith
    simp only [show r + 2 - 1 = r + 1 by omega]
    exact_mod_cast hq

private lemma ballotNumber_eq_doubleFactorial_nat (n : ℕ) :
    ballotNumber n =
      if Even n then Int.doubleFactorial ((n : ℤ) - 1) ^ 2
      else Int.doubleFactorial n * Int.doubleFactorial ((n : ℤ) - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [ballotNumber_succ_eq (n := m + 1) (by omega), show m + 1 - 1 = m by omega,
        ih (m + 1) (by omega), ih m (by omega)]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev0 : Even (k + k) := ⟨k, rfl⟩
        have hnev1 : ¬ Even (k + k + 1) := by intro ⟨s, hs⟩; omega
        have hev2 : Even (k + k + 1 + 1) := ⟨k + 1, by omega⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnev1,
          ite_eq_left_iff.mpr fun h ↦ (h hev0).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hev2).elim]
        have hdf := Int.doubleFactorial_add_two (n := ((k + k : ℕ) : ℤ) - 1) (by omega)
        have ha : ((k + k : ℕ) : ℤ) - 1 + 2 = ((k + k + 1 : ℕ) : ℤ) := by omega
        have hb : (((k + k + 1 : ℕ) : ℤ)).toNat = k + k + 1 := Int.toNat_natCast _
        have hc1 : ((k + k + 1 : ℕ) : ℤ) - 2 = ((k + k : ℕ) : ℤ) - 1 := by omega
        have hc2 : ((k + k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + k + 1 : ℕ) : ℤ) := by omega
        rw [ha, hb] at hdf
        rw [hc1, hc2, hdf]
        ring
      · have hnev0 : ¬ Even (2 * k + 1) := by intro ⟨s, hs⟩; omega
        have hev1 : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        have hnev2 : ¬ Even (2 * k + 1 + 1 + 1) := by intro ⟨s, hs⟩; omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hev1).elim,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnev0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnev2]
        have hdf1 := Int.doubleFactorial_add_two (n := ((2 * k + 1 : ℕ) : ℤ) - 2) (by omega)
        have hdf2 := Int.doubleFactorial_add_two (n := ((2 * k + 1 : ℕ) : ℤ)) (by omega)
        have ha1 : ((2 * k + 1 : ℕ) : ℤ) - 2 + 2 = ((2 * k + 1 : ℕ) : ℤ) := by omega
        have hb1 : (((2 * k + 1 : ℕ) : ℤ)).toNat = 2 * k + 1 := Int.toNat_natCast _
        have ha2 : ((2 * k + 1 : ℕ) : ℤ) + 2 = ((2 * k + 1 + 1 + 1 : ℕ) : ℤ) := by omega
        have hb2 : (((2 * k + 1 + 1 + 1 : ℕ) : ℤ)).toNat = 2 * k + 1 + 1 + 1 :=
          Int.toNat_natCast _
        have hc1 : ((2 * k + 1 + 1 : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) := by omega
        have hc2 : ((2 * k + 1 + 1 + 1 : ℕ) : ℤ) - 2 = ((2 * k + 1 : ℕ) : ℤ) := by omega
        rw [ha1, hb1] at hdf1
        rw [ha2, hb2] at hdf2
        rw [hc1, hc2, hdf2, hdf1]
        ring

/-- Closed-form double-factorial evaluation of the ballot numbers $b_n$ (Bernardi, Duplantier, and
Nadeau): $b_n = ((n - 1)!!)^2$ for even $n$ and $b_n = n!!\, (n - 2)!!$ for odd $n$, where
$(-1)!! = 1$. -/
theorem ballotNumber_eq_doubleFactorial (n : ℕ) :
    (ballotNumber n : ℤ) =
      if Even n then Int.doubleFactorial ((n : ℤ) - 1) ^ 2
      else Int.doubleFactorial n * Int.doubleFactorial ((n : ℤ) - 2) :=
  congr_arg (Nat.cast (R := ℤ)) (ballotNumber_eq_doubleFactorial_nat n)

end BernardiDuplantierNadeau

end Papers.arxiv_2102_08508

end
