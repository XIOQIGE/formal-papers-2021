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

/-!
# Frequency-Domain Reinterpretation of Orthogonal CCPT

Formalizes Subsection VII-A of Shah, Chakka, and Reddy (`arXiv:2107.06173v1`): the irreducible
rational frequency sets $H_1(N)$ and $H_2(N)$, the frequency-reinterpreted $N \times N$ OCCPT
matrix $\mathbf{\hat{E}}$ and its column-permutation equivalence with $\mathbf{E}$, the
reinterpreted $N$-point OCCPT analysis/synthesis pair and mutual inversion, and the exact
correspondence between divisor-indexed OCCPT coefficients $(\beta_{0, k, p}, \beta_{1, k, p})$ and
frequency-indexed OCCPT coefficients $\beta(K)$.

## Main declarations

* `Papers.arxiv_2107_06173.occptRatSet1`, `occptRatSet2`, `occptRatSet1_eq_image`,
  `occptRatSet2_eq_image`: rational sets $H_1(N)$ and $H_2(N)$ (``, ``).
* `Papers.arxiv_2107_06173.occptFreqScale`, `occptFreqMatrix`, `exists_colPerm_occptFreqMatrix`:
  frequency-domain OCCPT scale $\hat{M}(N, K)$, reinterpreted matrix $\mathbf{\hat{E}}$, and
  column-permutation equivalence with `occptMatrix N`.
* `Papers.arxiv_2107_06173.occptFreqCoeff`, `occptFreqSynth`,
  `occptFreqSynth_occptFreqCoeff`, `occptFreqCoeff_occptFreqSynth`: reinterpreted OCCPT
  analysis/synthesis pair (``) and mutual inversion.
* `Papers.arxiv_2107_06173.occptCoeff0_eq_occptFreqCoeff_mod`, `occptCoeff0_one_one`,
  `occptCoeff0_eq_occptFreqCoeff`, `occptCoeff1_eq_occptFreqCoeff`: divisor-to-frequency
  coefficient correspondence (`Eq. 1200`).

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`), Subsection VII-A
  ``, ``, `` (lines 1121–1201).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix

/-! ### Subsection VII-A: Reinterpretation of OCCPT -/

/-- Lower-half irreducible rational frequency set $H_1(N)$ (``). -/
def occptRatSet1 (N : ℕ) : Finset ℚ :=
  N.divisors.biUnion fun p ↦
    ((Finset.Icc 0 (p / 2)).filter (Nat.Coprime · p)).image fun k : ℕ ↦ (k : ℚ) / (p : ℚ)

theorem occptRatSet1_def (N : ℕ) :
    occptRatSet1 N = N.divisors.biUnion fun p ↦
      ((Finset.Icc 0 (p / 2)).filter (Nat.Coprime · p)).image fun k : ℕ ↦ (k : ℚ) / (p : ℚ) := by
  rfl

/-- Upper-half irreducible rational frequency set $H_2(N)$ (``). -/
def occptRatSet2 (N : ℕ) : Finset ℚ :=
  (N.divisors.filter (2 < ·)).biUnion fun p ↦
    ((Finset.Icc (p / 2 + 1) (p - 1)).filter (Nat.Coprime · p)).image fun k : ℕ ↦ (k : ℚ) / (p : ℚ)

theorem occptRatSet2_def (N : ℕ) :
    occptRatSet2 N = (N.divisors.filter (2 < ·)).biUnion fun p ↦
      ((Finset.Icc (p / 2 + 1) (p - 1)).filter (Nat.Coprime · p)).image
        fun k : ℕ ↦ (k : ℚ) / (p : ℚ) := by rfl

/-- Equation `` (first part):
$H_1(N) = \{K / N \mid 0 \le K \le \lfloor N / 2 \rfloor\}$. -/
theorem occptRatSet1_eq_image (N : ℕ) [NeZero N] :
    occptRatSet1 N = (Finset.Icc 0 (N / 2)).image (fun K : ℕ ↦ (K : ℚ) / (N : ℚ)) := by
  have hNpos : 0 < N := NeZero.pos N
  ext q
  simp only [occptRatSet1, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc, zero_le, true_and, Nat.mem_divisors]
  constructor
  · rintro ⟨p, ⟨hpN, _⟩, k, ⟨hk, _⟩, rfl⟩
    set m := N / p; have hmul : p * m = N := Nat.mul_div_cancel' hpN
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hNpos hpN) (Nat.pos_of_dvd_of_pos hpN hNpos)
    have h2 : 2 * (k * m) ≤ N := by
      calc 2 * (k * m) = (2 * k) * m := by ring
        _ ≤ p * m := Nat.mul_le_mul_right m (by omega)
        _ = N := hmul
    refine ⟨k * m, by omega, ?_⟩
    rw [← hmul]; push_cast
    exact mul_div_mul_right (k : ℚ) (p : ℚ) (by exact_mod_cast Nat.ne_of_gt hmpos)
  · rintro ⟨K, hK, rfl⟩
    set d := Nat.gcd K N; have hdpos : 0 < d := Nat.gcd_pos_of_pos_right K hNpos
    set k := K / d; set p := N / d
    have hmulK : k * d = K := Nat.div_mul_cancel (Nat.gcd_dvd_left K N)
    have hmulN : p * d = N := Nat.div_mul_cancel (Nat.gcd_dvd_right K N)
    have hle : 2 * k ≤ p := Nat.le_of_mul_le_mul_right (by linarith [show 2 * K ≤ N by omega]) hdpos
    refine ⟨p, ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right K N), NeZero.ne N⟩, k,
      ⟨by omega, Nat.coprime_div_gcd_div_gcd hdpos⟩, ?_⟩
    rw [← hmulK, ← hmulN]; push_cast
    exact (mul_div_mul_right (k : ℚ) (p : ℚ) (by exact_mod_cast Nat.ne_of_gt hdpos)).symm

/-- Equation `` (second part):
$H_2(N) = \{K / N \mid \lfloor N / 2 \rfloor + 1 \le K \le N - 1\}$. -/
theorem occptRatSet2_eq_image (N : ℕ) [NeZero N] :
    occptRatSet2 N = (Finset.Icc (N / 2 + 1) (N - 1)).image (fun K : ℕ ↦ (K : ℚ) / (N : ℚ)) := by
  have hNpos : 0 < N := NeZero.pos N
  ext q
  simp only [occptRatSet2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨p, ⟨⟨hpN, _⟩, hp2⟩, k, ⟨⟨hk1, hk2⟩, _⟩, rfl⟩
    set m := N / p; have hmul : p * m = N := Nat.mul_div_cancel' hpN
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hNpos hpN) (by omega)
    have hNlt : N < 2 * (k * m) := by
      calc N = p * m := hmul.symm
        _ < (2 * k) * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
        _ = 2 * (k * m) := by ring
    have hklt : k * m < N := by
      calc k * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
        _ = N := hmul
    refine ⟨k * m, ⟨by omega, by omega⟩, ?_⟩
    rw [← hmul]; push_cast
    exact mul_div_mul_right (k : ℚ) (p : ℚ) (by exact_mod_cast Nat.ne_of_gt hmpos)
  · rintro ⟨K, ⟨hK1, hK2⟩, rfl⟩
    set d := Nat.gcd K N; have hdpos : 0 < d := Nat.gcd_pos_of_pos_right K hNpos
    set k := K / d; set p := N / d
    have hmulK : k * d = K := Nat.div_mul_cancel (Nat.gcd_dvd_left K N)
    have hmulN : p * d = N := Nat.div_mul_cancel (Nat.gcd_dvd_right K N)
    have hlt1 : p < 2 * k :=
      lt_of_mul_lt_mul_right (by linarith [show N < 2 * K by omega]) d.zero_le
    have hlt2 : k < p := lt_of_mul_lt_mul_right (by omega) d.zero_le
    refine ⟨p, ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right K N), NeZero.ne N⟩, by omega⟩, k,
      ⟨⟨by omega, by omega⟩, Nat.coprime_div_gcd_div_gcd hdpos⟩, ?_⟩
    rw [← hmulK, ← hmulN]; push_cast
    exact (mul_div_mul_right (k : ℚ) (p : ℚ) (by exact_mod_cast Nat.ne_of_gt hdpos)).symm

/-- Frequency-domain OCCPT scale $\hat{M}(N, K)$ (`lines 1165-1172`). -/
noncomputable def occptFreqScale (N K : ℕ) : ℝ :=
  if K = 0 ∨ (Even N ∧ K = N / 2) then 1 / 2 else 1

theorem occptFreqScale_def (N K : ℕ) :
    occptFreqScale N K = if K = 0 ∨ (Even N ∧ K = N / 2) then 1 / 2 else 1 := by rfl

/-- Frequency-reinterpreted $N \times N$ OCCPT matrix $\mathbf{\hat{E}}$ (`Eq. 1177-1178`). -/
noncomputable def occptFreqMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n K : Fin N ↦
    if (K : ℕ) ≤ N / 2 then
      ((2 * occptFreqScale N K * Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ)
    else ((-2 * Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ)

theorem occptFreqMatrix_def (N : ℕ) :
    occptFreqMatrix N = Matrix.of fun n K : Fin N ↦
      if (K : ℕ) ≤ N / 2 then
        ((2 * occptFreqScale N K * Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ)
      else ((-2 * Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by rfl

@[simp]
theorem occptFreqMatrix_apply (N : ℕ) (n K : Fin N) :
    occptFreqMatrix N n K =
      if (K : ℕ) ≤ N / 2 then
        ((2 * occptFreqScale N K * Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ)
      else ((-2 * Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by rfl

/-- Reinterpreted $N$-point OCCPT analysis coefficient $\beta(K)$ (``). -/
noncomputable def occptFreqCoeff (N : ℕ) (x : Fin N → ℂ) (K : Fin N) : ℂ :=
  if (K : ℕ) ≤ N / 2 then
    (N : ℂ)⁻¹ * ∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)
  else -(N : ℂ)⁻¹ * ∑ n : Fin N, x n * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)

theorem occptFreqCoeff_def (N : ℕ) (x : Fin N → ℂ) (K : Fin N) :
    occptFreqCoeff N x K =
      if (K : ℕ) ≤ N / 2 then
        (N : ℂ)⁻¹ * ∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)
      else
        -(N : ℂ)⁻¹ *
          ∑ n : Fin N, x n * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ) := by rfl

/-- Reinterpreted $N$-point OCCPT synthesis reconstruction of $x(n)$ from $\beta$ (`Eq. 1194`). -/
noncomputable def occptFreqSynth (N : ℕ) (β : Fin N → ℂ) (n : Fin N) : ℂ :=
  2 * (∑ K ∈ Finset.univ.filter (fun K : Fin N ↦ (K : ℕ) ≤ N / 2),
      (occptFreqScale N K : ℂ) * β K *
        (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)) -
    2 * (∑ K ∈ Finset.univ.filter (fun K : Fin N ↦ N / 2 + 1 ≤ (K : ℕ)),
      β K * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ))

theorem occptFreqSynth_def (N : ℕ) (β : Fin N → ℂ) (n : Fin N) :
    occptFreqSynth N β n =
      2 * (∑ K ∈ Finset.univ.filter (fun K : Fin N ↦ (K : ℕ) ≤ N / 2),
          (occptFreqScale N K : ℂ) * β K *
            (Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)) -
        2 * (∑ K ∈ Finset.univ.filter (fun K : Fin N ↦ N / 2 + 1 ≤ (K : ℕ)),
          β K * (Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ)) : ℂ)) := by rfl

private theorem two_mul_lt_of_mem_strictCoprimeHalfSet {p k : ℕ} (hp3 : 3 ≤ p)
    (hk : k ∈ strictCoprimeHalfSet p) : 2 * k < p := by
  rcases mem_strictCoprimeHalfSet_iff.mp hk with ⟨_, ⟨_, hk2⟩, hcop⟩
  by_cases heq : 2 * k = p
  · exact absurd (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩) (by omega)
  · omega

private theorem occptFreqCoeff_eq_weighted_sum (N : ℕ) (x : Fin N → ℂ) (K : Fin N) :
    occptFreqCoeff N x K =
      ((2 * (N : ℝ) * occptFreqScale N K : ℝ) : ℂ)⁻¹ *
        ∑ n : Fin N, x n * occptFreqMatrix N n K := by
  rw [occptFreqCoeff_def]
  by_cases hK : (K : ℕ) ≤ N / 2
  · have hM : occptFreqScale N K ≠ 0 := by rw [occptFreqScale_def]; split_ifs <;> norm_num
    have hM' : (occptFreqScale N K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    simp only [hK, ↓reduceIte, occptFreqMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; field_simp [hM']
  · have hM : occptFreqScale N K = 1 := by
      simp only [occptFreqScale_def,
        show ¬ ((K : ℕ) = 0 ∨ Even N ∧ (K : ℕ) = N / 2) by omega, ↓reduceIte]
    simp only [hK, ↓reduceIte, occptFreqMatrix_apply, hM, neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring

private theorem ccps1_eq_occptFreqMatrix_col {N p k : ℕ} [NeZero N] (hp : p ∈ N.divisors)
    (hk : k ∈ ccpsIndexSet p) (n : Fin N) :
    (ccps1 p k (n : ℤ) : ℂ) =
      occptFreqMatrix N n ⟨(N * k / p) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∧
    ccpsScale p = occptFreqScale N ((N * k / p) % N) := by
  have hpN : p ∣ N := Nat.dvd_of_mem_divisors hp
  have hppos : 0 < p := Nat.pos_of_mem_divisors hp
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpN
  have hmulR : (p : ℝ) * ((N / p : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hmul
  have hqpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hppos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hppos)
  have hq0 : ((N / p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
  rw [occptFreqMatrix_apply]
  rcases mem_ccpsIndexSet_iff.mp hk with ⟨hp2, rfl⟩ | ⟨hp2, hk3⟩
  · have hp12 : p = 1 ∨ p = 2 := by omega
    rcases hp12 with rfl | rfl
    · simp only [Nat.mul_one, Nat.div_one, Nat.mod_self, Nat.zero_le, ↓reduceIte,
        occptFreqScale_def, true_or, ccpsScale_one, ccps1_def, and_true]
      congr 1; norm_num
      have hang : 2 * Real.pi * (n : ℝ) = (n : ℕ) * (2 * Real.pi) := by ring
      rw [hang, Real.cos_nat_mul_two_pi]
    · have hev : Even N := even_iff_two_dvd.mpr hpN
      have hlt2 : N / 2 < N := by have := NeZero.pos N; omega
      simp only [Nat.mul_one, Nat.mod_eq_of_lt hlt2, le_refl, ↓reduceIte, occptFreqScale_def,
        hev, or_true, ccpsScale_two, ccps1_def, and_true]
      congr 1; norm_num; congr 1
      rw [← hmulR]; push_cast
      field_simp [hq0]
  · have hp3 : 3 ≤ p := by omega
    have hklt : 2 * k < p := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 hk3
    have hk1 : 1 ≤ k := (mem_strictCoprimeHalfSet_iff.mp hk3).2.1.1
    have hdiv : N * k / p = k * (N / p) := by
      conv_lhs => rw [← hmul]
      rw [show p * (N / p) * k = (k * (N / p)) * p by ring, Nat.mul_div_cancel _ hppos]
    have h2K : 2 * (k * (N / p)) < N := by
      calc 2 * (k * (N / p)) = (2 * k) * (N / p) := by ring
        _ < p * (N / p) := Nat.mul_lt_mul_of_pos_right hklt hqpos
        _ = N := hmul
    have hKhalf : ¬ (Even N ∧ k * (N / p) = N / 2) := by rintro ⟨⟨m, hm⟩, _⟩; omega
    simp only [hdiv, Nat.mod_eq_of_lt (show k * (N / p) < N by omega),
      show k * (N / p) ≤ N / 2 by omega, ↓reduceIte, occptFreqScale_def,
      show k * (N / p) ≠ 0 by positivity, hKhalf, or_self, ccpsScale_of_three_le hp3, ccps1_def,
      and_true]
    congr 1; norm_num; congr 1
    rw [← hmulR]; field_simp [hp0, hq0]

private theorem ccps2_eq_occptFreqMatrix_col {N p k : ℕ} [NeZero N] (hp : p ∈ N.divisors)
    (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (n : Fin N) :
    (ccps2 p k (n : ℤ) : ℂ) =
      occptFreqMatrix N n ⟨N * (p - k) / p, Nat.div_lt_of_lt_mul (by
        have : p - k < p := by have := (mem_strictCoprimeHalfSet_iff.mp hk).2.1.1; omega
        nlinarith [NeZero.pos N])⟩ := by
  have hpN : p ∣ N := Nat.dvd_of_mem_divisors hp
  have hppos : 0 < p := by omega
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpN
  have hmulR : (p : ℝ) * ((N / p : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hmul
  have hqpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hppos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hppos)
  have hq0 : ((N / p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
  have hklt : 2 * k < p := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 hk
  have hdiv : N * (p - k) / p = (p - k) * (N / p) := by
    conv_lhs => rw [← hmul]
    rw [show p * (N / p) * (p - k) = ((p - k) * (N / p)) * p by ring, Nat.mul_div_cancel _ hppos]
  have h2K : N < 2 * ((p - k) * (N / p)) := by
    calc N = p * (N / p) := hmul.symm
      _ < (2 * (p - k)) * (N / p) := Nat.mul_lt_mul_of_pos_right (by omega) hqpos
      _ = 2 * ((p - k) * (N / p)) := by ring
  rw [occptFreqMatrix_apply, ccps2_of_three_le hp3]
  simp only [hdiv, show ¬ ((p - k) * (N / p) ≤ N / 2) by omega, ↓reduceIte]
  congr 1
  have hang : 2 * Real.pi * (((p - k) * (N / p) : ℕ) : ℝ) * (n : ℝ) / (N : ℝ) =
      -(2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) + (n : ℕ) * (2 * Real.pi) := by
    rw [← hmulR]; push_cast [Nat.cast_sub (by omega : k ≤ p)]; field_simp [hp0, hq0]; ring
  rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; simp only [Int.cast_natCast]; ring

private def occptColResidue (p : ℕ) (j : Fin p.totient) : ℕ :=
  if hp3 : 3 ≤ p then
    if j.1 % 2 = 0 then ccsFreqAt p hp3 j else p - ccsFreqAt p hp3 j
  else if p = 1 then 0 else 1

private theorem occptColResidue_lt_and_coprime {p : ℕ} (hp : 1 ≤ p) (j : Fin p.totient) :
    occptColResidue p j < p ∧ Nat.Coprime (occptColResidue p j) p := by
  dsimp only [occptColResidue]
  split_ifs with hp3 _ hp1
  · have hmem := mem_strictCoprimeHalfSet_iff.mp (ccsFreqAt_mem hp3 j)
    exact ⟨by omega, hmem.2.2⟩
  · have hmem := mem_strictCoprimeHalfSet_iff.mp (ccsFreqAt_mem hp3 j)
    exact ⟨by omega, (Nat.coprime_self_sub_left (by omega)).mpr hmem.2.2⟩
  · subst hp1; exact ⟨by omega, by decide⟩
  · have hp2 : p = 2 := by omega
    subst hp2; exact ⟨by omega, by decide⟩

private def occptColToFreq (N : ℕ) [NeZero N] (J : Fin N) : Fin N :=
  let ij := (divisorIndexEquiv N).symm J
  let p := divisorOrderEmb N ij.1
  ⟨occptColResidue p ij.2 * (N / p), by
    have hpN : p ∣ N := divisorOrderEmb_dvd ij.1
    have hppos : 0 < p := divisorOrderEmb_pos ij.1
    have hlt := (occptColResidue_lt_and_coprime hppos ij.2).1
    have hqpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hppos
    calc occptColResidue p ij.2 * (N / p) < p * (N / p) := Nat.mul_lt_mul_of_pos_right hlt hqpos
      _ = N := Nat.mul_div_cancel' hpN⟩

private theorem gcd_mul_div_of_coprime {N p r : ℕ} (hp : p ∣ N) (hr : Nat.Coprime r p) :
    Nat.gcd (r * (N / p)) N = N / p := by
  set q := N / p; have hN : p * q = N := Nat.mul_div_cancel' hp
  rw [← hN, Nat.gcd_mul_right, hr.gcd_eq_one, one_mul]

/-- The reinterpreted OCCPT matrix $\mathbf{\hat{E}}$ is obtained from $\mathbf{E}$ by a column
permutation (`Eq. 1177-1178`). -/
theorem exists_colPerm_occptFreqMatrix (N : ℕ) [NeZero N] :
    ∃ σ : Fin N ≃ Fin N, occptFreqMatrix N = (occptMatrix N).submatrix id σ := by
  have hinj : Function.Injective (occptColToFreq N) := by
    intro J₁ J₂ hEq
    have hval := congrArg Fin.val hEq; dsimp only [occptColToFreq] at hval
    set ij₁ := (divisorIndexEquiv N).symm J₁; set ij₂ := (divisorIndexEquiv N).symm J₂
    have hp₁N := divisorOrderEmb_dvd ij₁.1; have hp₂N := divisorOrderEmb_dvd ij₂.1
    have hgcd₁ := gcd_mul_div_of_coprime hp₁N
      (occptColResidue_lt_and_coprime (divisorOrderEmb_pos ij₁.1) ij₁.2).2
    have hgcd₂ := gcd_mul_div_of_coprime hp₂N
      (occptColResidue_lt_and_coprime (divisorOrderEmb_pos ij₂.1) ij₂.2).2
    have hpeq : divisorOrderEmb N ij₁.1 = divisorOrderEmb N ij₂.1 := by
      rw [← Nat.div_div_self hp₁N (NeZero.ne N), ← hgcd₁, hval, hgcd₂,
        Nat.div_div_self hp₂N (NeZero.ne N)]
    have hieq := (divisorOrderEmb N).injective hpeq
    have hij : ij₁ = ij₂ := by
      rcases ij₁ with ⟨i₁, j₁⟩; rcases ij₂ with ⟨i₂, j₂⟩
      dsimp only at hieq; subst hieq; congr 1
      have hqpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (divisorOrderEmb_dvd i₁))
        (divisorOrderEmb_pos i₁)
      have hres := Nat.eq_of_mul_eq_mul_right hqpos hval
      by_cases hp3 : 3 ≤ divisorOrderEmb N i₁
      · dsimp only [occptColResidue] at hres; simp only [hp3, ↓reduceDIte] at hres
        have hk₁ := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 (ccsFreqAt_mem hp3 j₁)
        have hk₂ := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 (ccsFreqAt_mem hp3 j₂)
        have hpar : j₁.1 % 2 = j₂.1 % 2 := by
          by_cases he₁ : j₁.1 % 2 = 0 <;> by_cases he₂ : j₂.1 % 2 = 0 <;>
            simp only [he₁, he₂, ↓reduceIte] at hres <;> omega
        have hfreq : ccsFreqAt (divisorOrderEmb N i₁) hp3 j₁ =
            ccsFreqAt (divisorOrderEmb N i₁) hp3 j₂ := by
          by_cases he₁ : j₁.1 % 2 = 0
          · simp only [he₁, show j₂.1 % 2 = 0 by omega, ↓reduceIte] at hres; exact hres
          · simp only [he₁, show j₂.1 % 2 ≠ 0 by omega, ↓reduceIte] at hres; omega
        have hdiv := (ccsFreqAt_eq_iff hp3 j₁ j₂).mp hfreq; ext; omega
      · have htot : (divisorOrderEmb N i₁).totient = 1 := by
          have : divisorOrderEmb N i₁ = 1 ∨ divisorOrderEmb N i₁ = 2 := by
            have := divisorOrderEmb_pos i₁; omega
          rcases this with h | h <;> rw [h] <;> decide
        have hj₁ : j₁.1 < 1 := htot ▸ j₁.2; have hj₂ : j₂.1 < 1 := htot ▸ j₂.2; ext; omega
    exact (divisorIndexEquiv N).symm.injective hij
  let e : Fin N ≃ Fin N := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, ?_⟩
  ext n K; simp only [Matrix.submatrix_apply, id_eq]
  obtain ⟨⟨i, j⟩, hij⟩ := (divisorIndexEquiv N).surjective (e.symm K)
  have heK : occptColToFreq N (divisorIndexEquiv N ⟨i, j⟩) = K := by
    rw [hij]; exact e.apply_symm_apply K
  rw [← hij, occptMatrix_def, assembleNPM_apply_equiv, occptBlock_apply, occptGenBlock_apply, ← heK]
  have hpMem : divisorOrderEmb N i ∈ N.divisors := divisorOrderEmb_mem N i
  have hpN : divisorOrderEmb N i ∣ N := divisorOrderEmb_dvd i
  have hppos : 0 < divisorOrderEmb N i := divisorOrderEmb_pos i
  have hmul : divisorOrderEmb N i * (N / divisorOrderEmb N i) = N := Nat.mul_div_cancel' hpN
  have hcol : (occptColToFreq N (divisorIndexEquiv N ⟨i, j⟩)).1 =
      occptColResidue (divisorOrderEmb N i) j * (N / divisorOrderEmb N i) := by
    dsimp only [occptColToFreq]; rw [Equiv.symm_apply_apply]
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · simp only [hp3, ↓reduceDIte]
    by_cases hev : j.1 % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [(ccps1_eq_occptFreqMatrix_col hpMem
        (mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, ccsFreqAt_mem hp3 j⟩)) n).1]
      congr 1; ext; rw [hcol]; dsimp only [occptColResidue]
      simp only [hp3, ↓reduceDIte, hev, ↓reduceIte]
      have hdiv : N * ccsFreqAt (divisorOrderEmb N i) hp3 j / divisorOrderEmb N i =
          ccsFreqAt (divisorOrderEmb N i) hp3 j * (N / divisorOrderEmb N i) := by
        have h1 : N * ccsFreqAt (divisorOrderEmb N i) hp3 j =
            (ccsFreqAt (divisorOrderEmb N i) hp3 j * (N / divisorOrderEmb N i)) *
              divisorOrderEmb N i := by
          linear_combination ccsFreqAt (divisorOrderEmb N i) hp3 j * hmul.symm
        rw [h1, Nat.mul_div_cancel _ hppos]
      have hlt : ccsFreqAt (divisorOrderEmb N i) hp3 j * (N / divisorOrderEmb N i) < N := by
        have hklt := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 (ccsFreqAt_mem hp3 j)
        have hqpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hppos
        calc ccsFreqAt (divisorOrderEmb N i) hp3 j * (N / divisorOrderEmb N i)
            < divisorOrderEmb N i * (N / divisorOrderEmb N i) :=
              Nat.mul_lt_mul_of_pos_right (by omega) hqpos
          _ = N := hmul
      rw [hdiv, Nat.mod_eq_of_lt hlt]
    · simp only [hev, ↓reduceIte]
      rw [ccps2_eq_occptFreqMatrix_col hpMem hp3 (ccsFreqAt_mem hp3 j) n]
      congr 1; ext; rw [hcol]; dsimp only [occptColResidue]
      simp only [hp3, ↓reduceDIte, hev, ↓reduceIte]
      have h1 : N * (divisorOrderEmb N i - ccsFreqAt (divisorOrderEmb N i) hp3 j) =
          ((divisorOrderEmb N i - ccsFreqAt (divisorOrderEmb N i) hp3 j) *
            (N / divisorOrderEmb N i)) * divisorOrderEmb N i := by
        linear_combination (divisorOrderEmb N i - ccsFreqAt (divisorOrderEmb N i) hp3 j) * hmul.symm
      rw [h1, Nat.mul_div_cancel _ hppos]
  · simp only [hp3, ↓reduceDIte]
    have h1eq : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
    rw [h1eq, (ccps1_eq_occptFreqMatrix_col hpMem
      (mem_ccpsIndexSet_iff.mpr (Or.inl ⟨by omega, rfl⟩)) n).1]
    congr 1; ext; rw [hcol]; dsimp only [occptColResidue]
    simp only [hp3, ↓reduceDIte, Nat.mul_one]
    have hp12 : divisorOrderEmb N i = 1 ∨ divisorOrderEmb N i = 2 := by omega
    rcases hp12 with h1 | h2
    · simp [h1]
    · simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul]
      exact (Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)).symm

private theorem sum_exp_two_pi_I_mul_div (N : ℕ) [NeZero N] (m : ℤ) :
    (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hpow : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ)) = ζ ^ n := fun n ↦ by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum : (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ))) =
      ∑ n ∈ Finset.range N, ζ ^ n := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun n _ ↦ hpow n.1
  rw [hsum]
  by_cases hdvd : (N : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; field_simp [hN0]⟩
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩; apply hdvd
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (m : ℂ) = (N : ℂ) * (k : ℂ) :=
        mul_left_cancel₀ hpi (by linear_combination (div_eq_iff hN0).mp hk)
      exact ⟨k, by exact_mod_cast hmul⟩
    have hζN : ζ ^ N = 1 := by rw [← hpow N, Complex.exp_eq_one_iff]; exact ⟨m, by field_simp [hN0]⟩
    have hgeom : (∑ n ∈ Finset.range N, ζ ^ n) * (ζ - 1) = 0 := by rw [geom_sum_mul, hζN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private theorem sum_cos_two_pi_mul_div (N : ℕ) [NeZero N] (m : ℤ) :
    (∑ n : Fin N, Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ))) =
      if (N : ℤ) ∣ m then (N : ℝ) else 0 := by
  have hexp := congrArg Complex.re (sum_exp_two_pi_I_mul_div N m); rw [Complex.re_sum] at hexp
  have hterm : ∀ n : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ))).re =
        Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
    have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hexp; rw [hexp]; split_ifs <;> simp

private theorem sum_sin_two_pi_mul_div (N : ℕ) [NeZero N] (m : ℤ) :
    (∑ n : Fin N, Real.sin (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ))) = 0 := by
  have hexp := congrArg Complex.im (sum_exp_two_pi_I_mul_div N m); rw [Complex.im_sum] at hexp
  have hterm : ∀ n : Fin N,
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ))).im =
        Real.sin (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
    have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm] at hexp; rw [hexp]; split_ifs <;> simp

private theorem angle_add_int (N : ℕ) (a b : ℤ) (n : ℝ) :
    2 * Real.pi * ((a + b : ℤ) : ℝ) * n / (N : ℝ) =
      2 * Real.pi * (a : ℝ) * n / (N : ℝ) + 2 * Real.pi * (b : ℝ) * n / (N : ℝ) := by
  push_cast; ring

private theorem angle_sub_int (N : ℕ) (a b : ℤ) (n : ℝ) :
    2 * Real.pi * ((a - b : ℤ) : ℝ) * n / (N : ℝ) =
      2 * Real.pi * (a : ℝ) * n / (N : ℝ) - 2 * Real.pi * (b : ℝ) * n / (N : ℝ) := by
  push_cast; ring

private theorem sum_two_cos_mul_cos (N : ℕ) [NeZero N] (K₁ K₂ : ℤ) :
    (∑ n : Fin N, 2 * Real.cos (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
      (if (N : ℤ) ∣ K₁ + K₂ then (N : ℝ) else 0) +
        (if (N : ℤ) ∣ K₁ - K₂ then (N : ℝ) else 0) := by
  have h : ∀ n : Fin N, 2 * Real.cos (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
      Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * ((K₁ + K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) +
      Real.cos (2 * Real.pi * ((K₁ - K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
    rw [angle_add_int, angle_sub_int, Real.cos_add, Real.cos_sub]; ring
  simp_rw [h, Finset.sum_add_distrib, sum_cos_two_pi_mul_div]

private theorem sum_two_sin_mul_cos (N : ℕ) [NeZero N] (K₁ K₂ : ℤ) :
    (∑ n : Fin N, 2 * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) = 0 := by
  have h : ∀ n : Fin N, 2 * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
      Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ)) =
      Real.sin (2 * Real.pi * ((K₁ + K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) +
      Real.sin (2 * Real.pi * ((K₁ - K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
    rw [angle_add_int, angle_sub_int, Real.sin_add, Real.sin_sub]; ring
  simp_rw [h, Finset.sum_add_distrib, sum_sin_two_pi_mul_div, add_zero]

private theorem sum_two_sin_mul_sin (N : ℕ) [NeZero N] (K₁ K₂ : ℤ) :
    (∑ n : Fin N, 2 * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
        Real.sin (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
      (if (N : ℤ) ∣ K₁ - K₂ then (N : ℝ) else 0) -
        (if (N : ℤ) ∣ K₁ + K₂ then (N : ℝ) else 0) := by
  have h : ∀ n : Fin N, 2 * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ)) =
      Real.cos (2 * Real.pi * ((K₁ - K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) -
      Real.cos (2 * Real.pi * ((K₁ + K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
    rw [angle_add_int, angle_sub_int, Real.cos_add, Real.cos_sub]; ring
  simp_rw [h, Finset.sum_sub_distrib, sum_cos_two_pi_mul_div]

private noncomputable def occptFreqMatrixR (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n K : Fin N ↦
    if (K : ℕ) ≤ N / 2 then
      2 * occptFreqScale N K * Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ))
    else -2 * Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ))

private noncomputable def occptFreqAnalyMatrixR (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun K n : Fin N ↦
    if (K : ℕ) ≤ N / 2 then (N : ℝ)⁻¹ * Real.cos (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ))
    else -(N : ℝ)⁻¹ * Real.sin (2 * Real.pi * (K : ℝ) * (n : ℝ) / (N : ℝ))

private theorem occptFreqAnalyMatrixR_mul_occptFreqMatrixR (N : ℕ) [NeZero N] :
    occptFreqAnalyMatrixR N * occptFreqMatrixR N = 1 := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext K₁ K₂; rw [Matrix.mul_apply, Matrix.one_apply]
  dsimp only [occptFreqAnalyMatrixR, occptFreqMatrixR, Matrix.of_apply]
  have hdvd_sub : ((N : ℤ) ∣ (K₁ : ℤ) - (K₂ : ℤ)) ↔ K₁ = K₂ := by
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ by rw [h]; simp⟩
    have hc0 : c = 0 := by
      have : -(N : ℤ) < (K₁ : ℤ) - (K₂ : ℤ) := by omega
      have : (K₁ : ℤ) - (K₂ : ℤ) < (N : ℤ) := by omega
      nlinarith
    have hKeq : (K₁ : ℤ) = (K₂ : ℤ) := by rw [hc0, mul_zero] at hc; omega
    ext; omega
  by_cases hK₁ : (K₁ : ℕ) ≤ N / 2 <;> by_cases hK₂ : (K₂ : ℕ) ≤ N / 2
  · simp only [hK₁, hK₂, ↓reduceIte]
    have hfac : ∀ n : Fin N,
        (N : ℝ)⁻¹ * Real.cos (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
          (2 * occptFreqScale N K₂ * Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
        (N : ℝ)⁻¹ * occptFreqScale N K₂ *
          (2 * Real.cos (2 * Real.pi * ((K₁ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) *
            Real.cos (2 * Real.pi * ((K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ))) := fun n ↦ by
      simp only [Int.cast_natCast]; ring
    simp_rw [hfac, ← Finset.mul_sum, sum_two_cos_mul_cos]
    have hdvd_add : ((N : ℤ) ∣ (K₁ : ℤ) + (K₂ : ℤ)) ↔
        (K₁ = K₂ ∧ ((K₂ : ℕ) = 0 ∨ (Even N ∧ (K₂ : ℕ) = N / 2))) := by
      constructor
      · rintro ⟨c, hc⟩
        have hc01 : c = 0 ∨ c = 1 := by
          have : 0 ≤ c := by nlinarith [show (0 : ℤ) ≤ (K₁ : ℤ) + (K₂ : ℤ) by omega]
          have : c ≤ 1 := by nlinarith [show (K₁ : ℤ) + (K₂ : ℤ) ≤ (N : ℤ) by omega]
          omega
        rcases hc01 with rfl | rfl
        · exact ⟨by ext; omega, Or.inl (by omega)⟩
        · have heqN : (K₁ : ℕ) + (K₂ : ℕ) = N := by omega
          exact ⟨by ext; omega, Or.inr ⟨⟨(K₂ : ℕ), by omega⟩, by omega⟩⟩
      · rintro ⟨rfl, h0 | ⟨⟨m, hm⟩, hhalf⟩⟩
        · rw [h0]; simp
        · exact ⟨1, by omega⟩
    by_cases hEq : K₁ = K₂
    · subst hEq
      simp only [hdvd_sub, hdvd_add, true_and, ↓reduceIte, occptFreqScale_def]
      split_ifs <;> field_simp [hN0] <;> ring
    · simp [hEq, mt hdvd_sub.mp hEq, show ¬ ((N : ℤ) ∣ (K₁ : ℤ) + (K₂ : ℤ)) from
        fun h ↦ hEq (hdvd_add.mp h).1]
  · simp only [hK₁, hK₂, ↓reduceIte]
    have hfac : ∀ n : Fin N,
        (N : ℝ)⁻¹ * Real.cos (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
          (-2 * Real.sin (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
        -(N : ℝ)⁻¹ * (2 * Real.sin (2 * Real.pi * ((K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) *
          Real.cos (2 * Real.pi * ((K₁ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ))) := fun n ↦ by
      simp only [Int.cast_natCast]; ring
    simp_rw [hfac, ← Finset.mul_sum, sum_two_sin_mul_cos]
    simp [show K₁ ≠ K₂ from fun h ↦ hK₂ (h ▸ hK₁)]
  · simp only [hK₁, hK₂, ↓reduceIte]
    have hfac : ∀ n : Fin N,
        -(N : ℝ)⁻¹ * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
          (2 * occptFreqScale N K₂ * Real.cos (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
        -(N : ℝ)⁻¹ * occptFreqScale N K₂ *
          (2 * Real.sin (2 * Real.pi * ((K₁ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) *
            Real.cos (2 * Real.pi * ((K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ))) := fun n ↦ by
      simp only [Int.cast_natCast]; ring
    simp_rw [hfac, ← Finset.mul_sum, sum_two_sin_mul_cos]
    simp [show K₁ ≠ K₂ from fun h ↦ hK₁ (h ▸ hK₂)]
  · simp only [hK₁, hK₂, ↓reduceIte]
    have hfac : ∀ n : Fin N,
        -(N : ℝ)⁻¹ * Real.sin (2 * Real.pi * (K₁ : ℝ) * (n : ℝ) / (N : ℝ)) *
          (-2 * Real.sin (2 * Real.pi * (K₂ : ℝ) * (n : ℝ) / (N : ℝ))) =
        (N : ℝ)⁻¹ * (2 * Real.sin (2 * Real.pi * ((K₁ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ)) *
          Real.sin (2 * Real.pi * ((K₂ : ℤ) : ℝ) * (n : ℝ) / (N : ℝ))) := fun n ↦ by
      simp only [Int.cast_natCast]; ring
    simp_rw [hfac, ← Finset.mul_sum, sum_two_sin_mul_sin]
    have hnadd : ¬ ((N : ℤ) ∣ (K₁ : ℤ) + (K₂ : ℤ)) := by
      rintro ⟨c, hc⟩
      have : 1 < c := by nlinarith [show (N : ℤ) < (K₁ : ℤ) + (K₂ : ℤ) by omega]
      have : c < 2 := by nlinarith [show (K₁ : ℤ) + (K₂ : ℤ) < 2 * (N : ℤ) by omega]
      omega
    by_cases hEq : K₁ = K₂
    · subst hEq; simp [hnadd, hN0]
    · simp [hEq, mt hdvd_sub.mp hEq, hnadd]

private theorem occptFreqCoeff_eq_mulVec (N : ℕ) (x : Fin N → ℂ) :
    occptFreqCoeff N x = (occptFreqAnalyMatrixR N).map Complex.ofRealHom *ᵥ x := by
  ext K; rw [occptFreqCoeff_def, Matrix.mulVec, dotProduct]
  dsimp only [occptFreqAnalyMatrixR, Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe]
  split_ifs <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · push_cast; ring
  · push_cast; ring

private theorem occptFreqSynth_eq_mulVec (N : ℕ) (β : Fin N → ℂ) :
    occptFreqSynth N β = (occptFreqMatrixR N).map Complex.ofRealHom *ᵥ β := by
  ext n; rw [occptFreqSynth_def, Matrix.mulVec, dotProduct]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun K : Fin N ↦ (K : ℕ) ≤ N / 2)
    fun K ↦ ((occptFreqMatrixR N).map Complex.ofRealHom) n K * β K).symm
  have hfilt : Finset.univ.filter (fun K : Fin N ↦ ¬ (K : ℕ) ≤ N / 2) =
      Finset.univ.filter (fun K : Fin N ↦ N / 2 + 1 ≤ (K : ℕ)) := by ext K; simp
  rw [hpart, hfilt, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun K hK ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    dsimp only [occptFreqMatrixR, Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe]
    simp only [hK, ↓reduceIte]; push_cast; ring
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    dsimp only [occptFreqMatrixR, Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe]
    simp only [show ¬ (K : ℕ) ≤ N / 2 by omega, ↓reduceIte]; push_cast; ring

/-- Reinterpreted OCCPT synthesis inverts analysis (`Eq. 1186` & `Eq. 1194`). -/
theorem occptFreqSynth_occptFreqCoeff (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    occptFreqSynth N (occptFreqCoeff N x) = x := by
  rw [occptFreqSynth_eq_mulVec, occptFreqCoeff_eq_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, mul_eq_one_comm.mp (occptFreqAnalyMatrixR_mul_occptFreqMatrixR N),
    Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Reinterpreted OCCPT analysis inverts synthesis (`Eq. 1186` & `Eq. 1194`). -/
theorem occptFreqCoeff_occptFreqSynth (N : ℕ) [NeZero N] (β : Fin N → ℂ) :
    occptFreqCoeff N (occptFreqSynth N β) = β := by
  rw [occptFreqCoeff_eq_mulVec, occptFreqSynth_eq_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, occptFreqAnalyMatrixR_mul_occptFreqMatrixR N,
    Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Unified divisor-to-frequency correspondence (`Eq. 1200`) via $(N k / p) \bmod N$. -/
theorem occptCoeff0_eq_occptFreqCoeff_mod (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hk : k ∈ ccpsIndexSet p) :
    occptCoeff0 N x p k = occptFreqCoeff N x ⟨(N * k / p) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  rw [occptCoeff0_def, occptFreqCoeff_eq_weighted_sum]
  dsimp only
  rw [(ccps1_eq_occptFreqMatrix_col hp hk ⟨0, NeZero.pos N⟩).2]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [(ccps1_eq_occptFreqMatrix_col hp hk n).1]

/-- At divisor $p = 1$, $\beta_{0, 1, 1} = \beta(0)$ (`Eq. 1200`). -/
theorem occptCoeff0_one_one (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    occptCoeff0 N x 1 1 = occptFreqCoeff N x ⟨0, NeZero.pos N⟩ := by
  simpa using occptCoeff0_eq_occptFreqCoeff_mod N x (Nat.one_mem_divisors.mpr (NeZero.ne N))
    (mem_ccpsIndexSet_iff.mpr (Or.inl ⟨by decide, rfl⟩))

/-- Type-1 OCCPT coefficient correspondence (`Eq. 1200`) for $p \mid N$, $2 \le p$, and
$k \in \mathrm{ccpsIndexSet}(p)$: $\beta_{0, k, p} = \beta(N k / p)$. -/
theorem occptCoeff0_eq_occptFreqCoeff (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp2 : 2 ≤ p) (hk : k ∈ ccpsIndexSet p) :
    occptCoeff0 N x p k = occptFreqCoeff N x ⟨N * k / p, Nat.div_lt_of_lt_mul (by
      have hklt : k < p := by
        rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, hk3⟩
        · omega
        · have := (mem_strictCoprimeHalfSet_iff.mp hk3).2.1.2; omega
      nlinarith [NeZero.pos N])⟩ := by
  have hlt : N * k / p < N := Nat.div_lt_of_lt_mul (by
    have hklt : k < p := by
      rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, hk3⟩
      · omega
      · have := (mem_strictCoprimeHalfSet_iff.mp hk3).2.1.2; omega
    nlinarith [NeZero.pos N])
  rw [occptCoeff0_eq_occptFreqCoeff_mod N x hp hk]
  congr 1; ext; exact Nat.mod_eq_of_lt hlt

/-- Type-2 OCCPT coefficient correspondence (`Eq. 1200`) for $p \mid N$, $3 \le p$, and
$k \in \hat{U}_p$: $\beta_{1, k, p} = \beta(N (p - k) / p)$. -/
theorem occptCoeff1_eq_occptFreqCoeff (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    occptCoeff1 N x p k = occptFreqCoeff N x ⟨N * (p - k) / p, Nat.div_lt_of_lt_mul (by
      have : p - k < p := by have := (mem_strictCoprimeHalfSet_iff.mp hk).2.1.1; omega
      nlinarith [NeZero.pos N])⟩ := by
  rw [occptCoeff1_def, occptFreqCoeff_eq_weighted_sum]
  simp only [show ¬ (p ≤ 2) by omega, ↓reduceIte, ccpsScale_of_three_le hp3]
  have hpN := Nat.dvd_of_mem_divisors hp
  have hqpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) (by omega)
  have hklt := two_mul_lt_of_mem_strictCoprimeHalfSet hp3 hk
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hpN
  have hdiv : N * (p - k) / p = (p - k) * (N / p) := by
    conv_lhs => rw [← hmul]
    rw [show p * (N / p) * (p - k) = ((p - k) * (N / p)) * p by ring,
      Nat.mul_div_cancel _ (by omega)]
  have h2K : N < 2 * ((p - k) * (N / p)) := by
    calc N = p * (N / p) := hmul.symm
      _ < (2 * (p - k)) * (N / p) := Nat.mul_lt_mul_of_pos_right (by omega) hqpos
      _ = 2 * ((p - k) * (N / p)) := by ring
  have hM : occptFreqScale N (N * (p - k) / p) = 1 := by
    rw [occptFreqScale_def, hdiv]; split_ifs with h
    · rcases h with h0 | ⟨_, hh⟩ <;> omega
    · rfl
  change _ = ((2 * (N : ℝ) * occptFreqScale N (N * (p - k) / p) : ℝ) : ℂ)⁻¹ * _
  rw [hM]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ccps2_eq_occptFreqMatrix_col hp hp3 hk n]

end Papers.arxiv_2107_06173
