module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleCoalgebra

/-!
# Classification of Regular `q`-Cycle Coalgebras with `p_{11}^1 ≠ 0`

Following Section 4 (lines 1543–1789) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`),
this module classifies all regular `q`-cycle coalgebras `(C, p, d)` on `TruncPolyDual K n`
(`n ≥ 2`, `CharZero K`) satisfying `p_{11}^1 ≠ 0`:

1. Standing consequences: `p_{j0}^j = d_{j0}^j = 1` and `p_{j1}^j = d_{j1}^j = j * p_{11}^1`.
2. Vanishing of off-diagonal `(j, 0, k)` coefficients: `p_{j0}^k = d_{j0}^k = δ_{jk}`.
3. Equality `d_{b1}^c = p_{b1}^c` and `d_{1r}^1 = p_{1r}^1`.
4. Involutivity theorem: `d = p`, so `(C, p)` is a cycle coalgebra.
5. Recursive determination of all structure constants from `{p_{1k}^1}_{1 ≤ k < n}` and
   uniqueness, together with a genuine `n = 4` counterexample refuting the literal printed bound
   `1 ≤ h ≤ j` in `\eqref{formula de coeficientes dependiendo de p111}` and the sharp repaired
   recurrence with `1 ≤ h ≤ i`.
6. Classification corollary: every `q`-cycle coalgebra with `p_{11}^1 ≠ 0` is equivalent via a
   unique scaling isomorphism `scaleQCycleIso u p d` to a unique standard cycle coalgebra of
   degree `v₀ = 1`.

## Main declarations

* `Papers.arxiv_2107_08340.structCoeff_diag_zero_eq_one_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_one_diag_eq_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_zero_eq_zero_of_lt_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_zero_eq_delta_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_one_right_eq_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_one_left_eq_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.eq_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.isCycleCoalgebra_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_one_right_eq_mul`
* `Papers.arxiv_2107_08340.structCoeff_one_right_rec_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_rec_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.structCoeff_succ_rec_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.eq_of_structCoeff_one_eq_of_one_one_ne_zero`
* `Papers.arxiv_2107_08340.not_prop_4_5_literal_bound`
* `Papers.arxiv_2107_08340.existsUnique_scc_equiv_of_one_one_ne_zero`

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 4, lines 1543–1789):
  * `\eqref{formula para p1j1}` (lines 1550–1557):
    `structCoeff_diag_zero_eq_one_of_one_one_ne_zero`,
    `structCoeff_one_diag_eq_of_one_one_ne_zero`.
  * `` (Proposition 4.1, lines 1559–1578):
    `structCoeff_zero_eq_zero_of_lt_of_one_one_ne_zero`,
    `structCoeff_zero_eq_delta_of_one_one_ne_zero`.
  * `` (Proposition 4.2, lines 1584–1618):
    `structCoeff_one_right_eq_of_one_one_ne_zero`.
  * `` (Proposition 4.3, lines 1620–1649):
    `structCoeff_one_left_eq_of_one_one_ne_zero`.
  * `` (Theorem 4.4, lines 1651–1711):
    `eq_of_one_one_ne_zero`, `isCycleCoalgebra_of_one_one_ne_zero`.
  * `` (Proposition 4.5, lines 1713–1772):
    `structCoeff_one_right_eq_mul`, `structCoeff_one_right_rec_of_one_one_ne_zero`,
    `structCoeff_rec_of_one_one_ne_zero`, `structCoeff_succ_rec_of_one_one_ne_zero`,
    `eq_of_structCoeff_one_eq_of_one_one_ne_zero`, `not_prop_4_5_literal_bound`.
  * `` (Corollary 4.6, lines 1774–1789):
    `existsUnique_scc_equiv_of_one_one_ne_zero`.

## Formalization Notes

* In `main.tex` (`arXiv:2107.08340v1`), lines 1719 and 1756,
  `\eqref{formula de coeficientes dependiendo de p111}` prints the summation bound `1 ≤ h ≤ j`
  instead of `1 ≤ h ≤ i`. The literal `1 ≤ h ≤ j` bound is refuted on `TruncPolyDual ℚ 4`
  with `f = 1 + X + X^3` at `(i, j) = (3, 2)` in `not_prop_4_5_literal_bound`, and the sharp
  repaired recurrence with `1 ≤ h ≤ i` is proved in `structCoeff_rec_of_one_one_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Standing Consequences and Vanishing of Off-Diagonal `(j, 0, k)` Coefficients -/

section StandingAndZeroRight

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
  {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}

/-- Diagonal `(j, 0, j)` normalization `p_{j0}^j = d_{j0}^j = 1` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_diag_zero_eq_one_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {j : ℕ} (hj : j < n) :
    structCoeff p.toLinearMap j 0 j = 1 ∧ structCoeff d.toLinearMap j 0 j = 1 := by
  have h10 : structCoeff d.toLinearMap 1 0 1 = 1 ∧ structCoeff p.toLinearMap 1 0 1 = 1 := by
    rcases structCoeff_one_zero_eq_one_or_one_one_eq_zero hn hq with h | h
    · exact h
    · exact absurd h.2 hp11
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨_, _, _, _, hpdiag, hddiag, _, _⟩ := regularQMagma_summary hn hreg
  rw [hpdiag j hj, hddiag j hj, h10.2, h10.1, one_pow]
  exact ⟨rfl, rfl⟩

/-- Diagonal `(j, 1, j)` formula `p_{j1}^j = d_{j1}^j = j * p_{11}^1` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_one_diag_eq_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {j : ℕ} (hj : j < n) :
    structCoeff p.toLinearMap j 1 j = (j : K) * structCoeff p.toLinearMap 1 1 1 ∧
      structCoeff d.toLinearMap j 1 j = (j : K) * structCoeff p.toLinearMap 1 1 1 := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, hp10ne, hd10ne, _, _, _, _⟩ := regularQMagma_summary hn hreg
  have h10 := structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 (by omega : 1 < n)
  have heq11 := structCoeff_one_one_one_eq hn hq
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [hp0 0 1, hd0 0 1]; simp
  · rw [structCoeff_one_diag p hn hp10ne hjpos hj, structCoeff_one_diag d hn hd10ne hjpos hj,
      h10.1, h10.2, one_pow, mul_one, mul_one, heq11]
    exact ⟨rfl, rfl⟩

omit [CharZero K] in
private lemma structCoeff_zero_eq_zero_of_lt_aux
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n)
    (hm0 : ∀ u v, structCoeff m.toLinearMap u v 0 = if u + v = 0 then 1 else 0)
    (hmlt : ∀ u v w, u < w → structCoeff m.toLinearMap u v w = 0)
    (hmdiag : ∀ u < n, structCoeff m.toLinearMap u 0 u = 1)
    (hm11 : structCoeff m.toLinearMap 1 1 1 ≠ 0)
    (hsum : ∀ i < n, ∀ j < n,
      ∑ l ∈ Finset.range (j + 1),
          structCoeff m.toLinearMap j 0 l * structCoeff m.toLinearMap i l i =
        structCoeff m.toLinearMap i j i) :
    ∀ δ, 0 < δ → ∀ i, structCoeff m.toLinearMap (i + δ) 0 i = 0 := by
  intro δ
  induction δ using Nat.strongRecOn with
  | ind δ ihδ =>
    intro hδ
    have hbase : structCoeff m.toLinearMap (1 + δ) 0 1 = 0 := by
      by_cases hlt : 1 + δ < n
      · have hs := hsum 1 (by omega) (1 + δ) hlt
        rw [Finset.sum_range_succ, hmdiag (1 + δ) hlt, one_mul] at hs
        have hlt_sum :
            ∑ l ∈ Finset.range (1 + δ),
                structCoeff m.toLinearMap (1 + δ) 0 l * structCoeff m.toLinearMap 1 l 1 =
              structCoeff m.toLinearMap (1 + δ) 0 1 * structCoeff m.toLinearMap 1 1 1 := by
          refine Finset.sum_eq_single 1 (fun l hl hne ↦ ?_) (fun hm ↦ ?_)
          · rw [Finset.mem_range] at hl
            rcases Nat.eq_zero_or_pos l with rfl | hlpos
            · rw [hm0 (1 + δ) 0, ite_eq_right_iff.mpr (by omega), zero_mul]
            · have hdiff : 1 + δ = l + (1 + δ - l) := by omega
              rw [hdiff, ihδ (1 + δ - l) (by omega) (by omega) l, zero_mul]
          · exact absurd (Finset.mem_range.mpr (by omega)) hm
        rw [hlt_sum] at hs
        exact mul_right_cancel₀ hm11 (by linear_combination hs)
      · exact structCoeff_of_left_ge _ (Nat.le_of_not_lt hlt)
    intro i
    induction i with
    | zero =>
      rw [hm0 (0 + δ) 0, ite_eq_right_iff.mpr (by omega)]
    | succ i' ihi =>
      rcases i' with _ | i''
      · simpa using hbase
      · by_cases hlt : i'' + 2 + δ < n
        · have hadd := structCoeff_add_eq m hlt (by omega : 0 < n) 1 (i'' + 1)
          rw [show 1 + (i'' + 1) = i'' + 2 by omega] at hadd
          rw [hadd]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          have hab' := Finset.mem_antidiagonal.mp hab
          rcases Nat.eq_zero_or_pos ab.1 with ha0 | hapos
          · rw [ha0, hmlt 0 0 1 Nat.zero_lt_one, zero_mul]
          · by_cases hb : ab.2 < i'' + 1
            · rw [hmlt ab.2 0 (i'' + 1) hb, mul_zero]
            · by_cases ha1 : ab.1 = 1
              · have hb_eq : ab.2 = (i'' + 1) + δ := by omega
                rw [hb_eq, ihi, mul_zero]
              · by_cases ha_eq : ab.1 = 1 + δ
                · rw [ha_eq, hbase, zero_mul]
                · have ha_split : ab.1 = 1 + (ab.1 - 1) := by omega
                  rw [ha_split, ihδ (ab.1 - 1) (by omega) (by omega) 1, zero_mul]
        · exact structCoeff_of_left_ge _ (Nat.le_of_not_lt hlt)

/-- Vanishing `p_{i + δ, 0}^i = d_{i + δ, 0}^i = 0` for all `i` and `δ > 0` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_zero_eq_zero_of_lt_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {i δ : ℕ} (hδ : 0 < δ) :
    structCoeff p.toLinearMap (i + δ) 0 i = 0 ∧ structCoeff d.toLinearMap (i + δ) 0 i = 0 := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, _, _, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  have hd11 : structCoeff d.toLinearMap 1 1 1 ≠ 0 := by
    rwa [← structCoeff_one_one_one_eq hn hq]
  have hpdiag : ∀ u < n, structCoeff p.toLinearMap u 0 u = 1 :=
    fun u hu ↦ (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hu).1
  have hddiag : ∀ u < n, structCoeff d.toLinearMap u 0 u = 1 :=
    fun u hu ↦ (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hu).2
  exact ⟨structCoeff_zero_eq_zero_of_lt_aux p hn hp0 hplt hpdiag hp11
      (fun _ hu _ hv ↦ sum_structCoeff_zero_mul_diag_left hn hq hu hv) δ hδ i,
    structCoeff_zero_eq_zero_of_lt_aux d hn hd0 hdlt hddiag hd11
      (fun _ hu _ hv ↦ sum_structCoeff_zero_mul_diag_right hn hq hu hv) δ hδ i⟩

/-- Kronecker-delta identity `p_{j0}^k = d_{j0}^k = δ_{jk}` for `j < n` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_zero_eq_delta_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {j : ℕ} (hj : j < n) (k : ℕ) :
    structCoeff p.toLinearMap j 0 k = (if j = k then 1 else 0) ∧
      structCoeff d.toLinearMap j 0 k = (if j = k then 1 else 0) := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨_, _, _, _, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [hplt j 0 k hlt, hdlt j 0 k hlt]; simp [Nat.ne_of_lt hlt]
  · rw [(structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hj).1,
      (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hj).2]; simp
  · have hsplit : j = k + (j - k) := by omega
    have hzero := structCoeff_zero_eq_zero_of_lt_of_one_one_ne_zero hn hq hp11
      (i := k) (δ := j - k) (by omega)
    rw [← hsplit] at hzero
    rw [hzero.1, hzero.2]; simp [Nat.ne_of_gt hgt]

end StandingAndZeroRight

/-! ### 2. Equality in Degree One and Involutivity -/

section DegreeOneAndInvolutivity

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
  {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}

omit [CharZero K] in
private lemma structCoeff_one_right_succ_aux
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hmzero : ∀ u < n, ∀ v, structCoeff m.toLinearMap u 0 v = if u = v then 1 else 0)
    {b c : ℕ} (hb : b < n) (hbc : c + 1 ≤ b) (hn : 2 ≤ n) :
    structCoeff m.toLinearMap b 1 (c + 1) =
      structCoeff m.toLinearMap (b - 1) 1 c + structCoeff m.toLinearMap (b - c) 1 1 := by
  have hadd := structCoeff_add_eq m hb (by omega : 1 < n) 1 c
  rw [show 1 + c = c + 1 by omega] at hadd
  rw [hadd]
  simp_rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (1, b - 1)]
    · rw [hmzero 1 (by omega) 1]; simp
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      have hne1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
      rw [hmzero ab.1 (by omega) 1, ite_eq_right_iff.mpr fun h ↦ absurd h hne1, zero_mul]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
  · rw [Finset.sum_eq_single (b - c, c)]
    · rw [hmzero c (by omega) c]; simp
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      have hnec : ab.2 ≠ c := fun h2 ↦ hne (Prod.ext (by omega) h2)
      rw [hmzero ab.2 (by omega) c, ite_eq_right_iff.mpr fun h ↦ absurd h hnec, mul_zero]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

omit [CharZero K] in
private lemma structCoeff_one_right_eq_mul_aux
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hmzero : ∀ u < n, ∀ v, structCoeff m.toLinearMap u 0 v = if u = v then 1 else 0)
    (hn : 2 ≤ n) :
    ∀ l, 1 ≤ l → ∀ j, l ≤ j → j < n →
      structCoeff m.toLinearMap j 1 l = (l : K) * structCoeff m.toLinearMap (j - l + 1) 1 1 := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ l' ih =>
    intro _ j hlj hjn
    rcases l' with _ | l''
    · rw [Nat.sub_add_cancel hlj]; simp
    · rw [structCoeff_one_right_succ_aux m hmzero hjn hlj hn,
        ih (by omega) (j - 1) (by omega) (by omega)]
      have hidx : j - 1 - (l'' + 1) + 1 = j - (l'' + 2) + 1 := by omega
      have hidx2 : j - (l'' + 1) = j - (l'' + 2) + 1 := by omega
      rw [hidx, hidx2]
      push_cast; ring

private lemma Ico_one_succ (m : ℕ) : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

omit [CharZero K] in
private lemma ternarySumLHS_i_one_one {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h10 : ∀ u < n, ∀ v, c₁ u 0 v = if u = v then 1 else 0)
    (h20 : ∀ u < n, ∀ v, c₂ u 0 v = if u = v then 1 else 0)
    (h2zero : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0)
    (h3lt : ∀ u v w, u < w → c₃ u v w = 0)
    (hn : 2 ≤ n) {i : ℕ} (hi : i < n) :
    ternarySumLHS c₁ c₂ c₃ i 1 1 1 =
      c₂ 1 1 1 * c₃ i 1 1 + ∑ h ∈ Finset.Icc 1 i, c₁ i 1 h * c₃ h 1 1 := by
  rw [ternarySumLHS_def, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  congr 1
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        h10 i hi i, h2zero 1 1]
      simp
    · intro h _ hne
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [h10 i hi h, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne, zero_mul, zero_mul]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
  · have hrw : ∀ h ∈ Finset.range (i + 1),
        ∑ l ∈ Finset.range 2, c₁ i 1 h * c₂ 1 0 l * c₃ h l 1 = c₁ i 1 h * c₃ h 1 1 := by
      intro h _
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        h20 1 (by omega) 0, h20 1 (by omega) 1]
      simp
    rw [Finset.sum_congr rfl hrw]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos i), h3lt 0 1 1 Nat.zero_lt_one, mul_zero,
      zero_add, Ico_one_succ]

/-- Equality `d_{b1}^c = p_{b1}^c` for all `b, c` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_one_right_eq_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) (b c : ℕ) :
    structCoeff d.toLinearMap b 1 c = structCoeff p.toLinearMap b 1 c := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, _, _, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  obtain ⟨_, heq2, _⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have hdzero : ∀ u < n, ∀ v, structCoeff d.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).2
  suffices hmain : ∀ δ, ∀ c, 1 ≤ c → c + δ < n →
      structCoeff d.toLinearMap (c + δ) 1 c = structCoeff p.toLinearMap (c + δ) 1 c by
    by_cases hbn : b < n
    · by_cases hc0 : c = 0
      · subst hc0; rw [hd0 b 1, hp0 b 1]
      · by_cases hbc : b < c
        · rw [hdlt b 1 c hbc, hplt b 1 c hbc]
        · have hsplit : b = c + (b - c) := by omega
          rw [hsplit]
          exact hmain (b - c) c (by omega) (by omega)
    · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hbn),
        structCoeff_of_left_ge _ (Nat.le_of_not_lt hbn)]
  intro δ
  induction δ using Nat.strongRecOn with
  | ind δ ih =>
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · intro c _ hcn
      have hdiag := structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 (by omega : c < n)
      rw [add_zero, hdiag.2, hdiag.1]
    · have hbase : 1 + δ < n →
          structCoeff d.toLinearMap (1 + δ) 1 1 = structCoeff p.toLinearMap (1 + δ) 1 1 := by
        intro h1δ
        have h := heq2 (1 + δ) h1δ 1 (by omega) 1 (by omega)
        rw [ternarySumRHS_eq_ternarySumLHS,
          ternarySumLHS_i_one_one hpzero hpzero hp0 hdlt hn h1δ,
          ternarySumLHS_i_one_one hdzero hdzero hd0 hplt hn h1δ] at h
        have hsplitSum (f : ℕ → K) :
            ∑ x ∈ Finset.Icc 1 (1 + δ), f x =
              f 1 + f (1 + δ) + ∑ x ∈ Finset.Icc 2 δ, f x := by
          have h1 : Finset.Icc 1 (1 + δ) = insert (1 + δ) (Finset.Icc 1 δ) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h2 : Finset.Icc 1 δ = insert 1 (Finset.Icc 2 δ) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
          ring
        rw [hsplitSum, hsplitSum] at h
        have hmid :
            ∑ x ∈ Finset.Icc 2 δ,
                structCoeff p.toLinearMap (1 + δ) 1 x * structCoeff d.toLinearMap x 1 1 =
              ∑ x ∈ Finset.Icc 2 δ,
                structCoeff d.toLinearMap (1 + δ) 1 x * structCoeff p.toLinearMap x 1 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_Icc] at hx
          have h1 : structCoeff d.toLinearMap (1 + δ) 1 x =
              structCoeff p.toLinearMap (1 + δ) 1 x := by
            have := ih (1 + δ - x) (by omega) x (by omega) (by omega)
            rwa [show x + (1 + δ - x) = 1 + δ by omega] at this
          have h2 : structCoeff d.toLinearMap x 1 1 = structCoeff p.toLinearMap x 1 1 := by
            have := ih (x - 1) (by omega) 1 le_rfl (by omega)
            rwa [show 1 + (x - 1) = x by omega] at this
          rw [h1, h2]
        rw [hmid] at h
        have hdiag := structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 h1δ
        have hcoeff_ne : structCoeff p.toLinearMap (1 + δ) 1 (1 + δ) ≠ 0 := by
          rw [hdiag.1]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp11
        have hmul :
            structCoeff p.toLinearMap (1 + δ) 1 (1 + δ) * structCoeff d.toLinearMap (1 + δ) 1 1 =
              structCoeff p.toLinearMap (1 + δ) 1 (1 + δ) *
                structCoeff p.toLinearMap (1 + δ) 1 1 := by
          rw [hdiag.2, ← hdiag.1] at h
          linear_combination h
        exact mul_left_cancel₀ hcoeff_ne hmul
      intro c hc hcn
      rw [structCoeff_one_right_eq_mul_aux d hdzero hn c hc (c + δ) (by omega) hcn,
        structCoeff_one_right_eq_mul_aux p hpzero hn c hc (c + δ) (by omega) hcn,
        show c + δ - c + 1 = 1 + δ by omega, hbase (by omega)]

omit [CharZero K] in
private lemma ternarySumLHS_one_one_r {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h10 : ∀ u < n, ∀ v, c₁ u 0 v = if u = v then 1 else 0)
    (h1zero : ∀ u v, c₁ u v 0 = if u + v = 0 then 1 else 0)
    (h20 : ∀ u < n, ∀ v, c₂ u 0 v = if u = v then 1 else 0)
    (h2zero : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0)
    (hn : 2 ≤ n) {r : ℕ} (hr : r < n) :
    ternarySumLHS c₁ c₂ c₃ 1 1 r 1 =
      c₁ 1 1 1 * c₃ 1 r 1 + ∑ l ∈ Finset.Icc 1 r, c₂ r 1 l * c₃ 1 l 1 := by
  rw [ternarySumLHS_def, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  have hterm1 :
      ∑ h ∈ Finset.range 2, ∑ l ∈ Finset.range (r + 1), c₁ 1 0 h * c₂ r 1 l * c₃ h l 1 =
        ∑ l ∈ Finset.Icc 1 r, c₂ r 1 l * c₃ 1 l 1 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have h0 : ∑ l ∈ Finset.range (r + 1), c₁ 1 0 0 * c₂ r 1 l * c₃ 0 l 1 = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [h10 1 (by omega) 0]; simp
    rw [h0, zero_add]
    have h1 : ∀ l ∈ Finset.range (r + 1),
        c₁ 1 0 1 * c₂ r 1 l * c₃ 1 l 1 = c₂ r 1 l * c₃ 1 l 1 := by
      intro l _; rw [h10 1 (by omega) 1]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r),
      h2zero r 1, ite_eq_right_iff.mpr (by omega), zero_mul, zero_add, Ico_one_succ]
  have hterm2 :
      ∑ h ∈ Finset.range 2, ∑ l ∈ Finset.range (r + 1), c₁ 1 1 h * c₂ r 0 l * c₃ h l 1 =
        c₁ 1 1 1 * c₃ 1 r 1 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have h0 : ∑ l ∈ Finset.range (r + 1), c₁ 1 1 0 * c₂ r 0 l * c₃ 0 l 1 = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [h1zero 1 1]; simp
    rw [h0, zero_add, Finset.sum_eq_single r]
    · rw [h20 r hr r]; simp
    · intro l _ hne
      rw [h20 r hr l, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hm
  rw [hterm1, hterm2, add_comm]

omit [CharZero K] in
private lemma ternarySumLHS_one_r_one {c₁ c₂ c₃ : ℕ → ℕ → ℕ → K}
    (h2zero : ∀ u v, c₂ u v 0 = if u + v = 0 then 1 else 0)
    (h3lt : ∀ u v w, u < w → c₃ u v w = 0) (r : ℕ) :
    ternarySumLHS c₁ c₂ c₃ 1 r 1 1 =
      ∑ ab ∈ Finset.antidiagonal r, c₁ 1 ab.1 1 * c₂ 1 ab.2 1 * c₃ 1 1 1 := by
  rw [ternarySumLHS_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h2zero 1 ab.2, h3lt 0 1 1 Nat.zero_lt_one, Nat.add_eq_zero_iff, one_ne_zero, false_and,
    ↓reduceIte, mul_zero, zero_mul, zero_add]

/-- Equality `d_{1r}^1 = p_{1r}^1` for all `r` when `p_{11}^1 ≠ 0`. -/
theorem structCoeff_one_left_eq_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) (r : ℕ) :
    structCoeff d.toLinearMap 1 r 1 = structCoeff p.toLinearMap 1 r 1 := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, _, _, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  obtain ⟨_, heq2, _⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have hdzero : ∀ u < n, ∀ v, structCoeff d.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).2
  have heq11 := structCoeff_one_one_one_eq hn hq
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hrn : r < n
    · rcases r with _ | _ | r'
      · rw [hdzero 1 (by omega) 1, hpzero 1 (by omega) 1]
      · exact heq11.symm
      · set m := r' + 2
        have hm2 : 2 ≤ m := by omega
        have hA := heq2 1 (by omega) 1 (by omega) m hrn
        have hB := heq2 1 (by omega) m hrn 1 (by omega)
        rw [ternarySumRHS_eq_ternarySumLHS,
          ternarySumLHS_one_one_r hpzero hp0 hpzero hp0 hn hrn,
          ternarySumLHS_one_r_one hd0 hplt m] at hA
        rw [ternarySumRHS_eq_ternarySumLHS,
          ternarySumLHS_one_r_one hp0 hdlt m,
          ternarySumLHS_one_one_r hdzero hd0 hdzero hd0 hn hrn] at hB
        have hIcc (f : ℕ → K) :
            ∑ l ∈ Finset.Icc 1 m, f l = f m + ∑ l ∈ Finset.Icc 1 (m - 1), f l := by
          have hs : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp; omega)]
        rw [hIcc] at hA hB
        have hIcc_eq :
            ∑ l ∈ Finset.Icc 1 (m - 1),
                structCoeff p.toLinearMap m 1 l * structCoeff d.toLinearMap 1 l 1 =
              ∑ l ∈ Finset.Icc 1 (m - 1),
                structCoeff d.toLinearMap m 1 l * structCoeff p.toLinearMap 1 l 1 := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          rw [structCoeff_one_right_eq_of_one_one_ne_zero hn hq hp11 m l, ih l (by omega)]
        have hanti (c : ℕ → ℕ → ℕ → K) (hc10 : c 1 0 1 = 1) (s : K) :
            ∑ ab ∈ Finset.antidiagonal m, c 1 ab.1 1 * c 1 ab.2 1 * s =
              2 * (c 1 m 1 * s) +
                ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab ↦ ab.1 ≠ 0 ∧ ab.2 ≠ 0),
                  c 1 ab.1 1 * c 1 ab.2 1 * s := by
          have h0m : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
          have hm0 : (m, 0) ∈ (Finset.antidiagonal m).erase (0, m) := by
            rw [Finset.mem_erase, Finset.mem_antidiagonal]
            exact ⟨fun h ↦ by have := congrArg Prod.fst h; omega, add_zero m⟩
          have hfilt : ((Finset.antidiagonal m).erase (0, m)).erase (m, 0) =
              (Finset.antidiagonal m).filter (fun ab ↦ ab.1 ≠ 0 ∧ ab.2 ≠ 0) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_erase, Finset.mem_antidiagonal, Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2, hsum⟩
              exact ⟨hsum, fun ha ↦ h2 (Prod.ext ha (by omega)),
                fun hb ↦ h1 (Prod.ext (by omega) hb)⟩
            · rintro ⟨hsum, ha, hb⟩
              exact ⟨fun h ↦ hb (congrArg Prod.snd h), fun h ↦ ha (congrArg Prod.fst h), hsum⟩
          rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ hm0, hfilt, hc10]
          ring
        have hd101 : structCoeff d.toLinearMap 1 0 1 = 1 := by
          rw [hdzero 1 (by omega) 1]; simp
        have hp101 : structCoeff p.toLinearMap 1 0 1 = 1 := by
          rw [hpzero 1 (by omega) 1]; simp
        rw [hanti (structCoeff d.toLinearMap) hd101] at hA
        rw [hanti (structCoeff p.toLinearMap) hp101] at hB
        have hanti_eq :
            ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab ↦ ab.1 ≠ 0 ∧ ab.2 ≠ 0),
                structCoeff d.toLinearMap 1 ab.1 1 * structCoeff d.toLinearMap 1 ab.2 1 *
                  structCoeff p.toLinearMap 1 1 1 =
              ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab ↦ ab.1 ≠ 0 ∧ ab.2 ≠ 0),
                structCoeff p.toLinearMap 1 ab.1 1 * structCoeff p.toLinearMap 1 ab.2 1 *
                  structCoeff d.toLinearMap 1 1 1 := by
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
          rw [ih ab.1 (by omega), ih ab.2 (by omega), heq11]
        have hdiag := structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 hrn
        have hcomb :
            ((m - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 *
                (structCoeff d.toLinearMap 1 m 1 - structCoeff p.toLinearMap 1 m 1) = 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hIcc_eq, hanti_eq, hdiag.1, ← heq11] at hA
          rw [hdiag.2, ← heq11] at hB
          linear_combination hA + hB
        have hne : ((m - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp11
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hne)
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hrn),
        structCoeff_of_right_ge _ (Nat.le_of_not_lt hrn)]

/-- Involutivity of regular `q`-cycle coalgebras with `p_{11}^1 ≠ 0`: `d = p`. -/
theorem eq_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) :
    d = p := by
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, hd0, _, _, _, _, hplt, hdlt⟩ := regularQMagma_summary hn hreg
  obtain ⟨heq1, _, heq3⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
  have heq11 := structCoeff_one_one_one_eq hn hq
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have hdzero : ∀ u < n, ∀ v, structCoeff d.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).2
  suffices hmain : ∀ r, ∀ i k, i + k = r → i < n → k < n →
      ∀ j, structCoeff d.toLinearMap i k j = structCoeff p.toLinearMap i k j by
    exact coalgHom_ext_structCoeff fun i hi k hk j _ ↦ hmain (i + k) i k rfl hi hk j
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i k hik hi hk
    have hge2 : ∀ j, 2 ≤ j →
        structCoeff d.toLinearMap i k j = structCoeff p.toLinearMap i k j := by
      intro j hj
      have hsplit : j = 1 + (j - 1) := by omega
      rw [hsplit, structCoeff_comul_filtered d hi hk 1 (j - 1),
        structCoeff_comul_filtered p hi hk 1 (j - 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hx
      rw [ih (x.1.1 + x.2.1) (by omega) x.1.1 x.2.1 rfl (by omega) (by omega) 1,
        ih (x.1.2 + x.2.2) (by omega) x.1.2 x.2.2 rfl (by omega) (by omega) (j - 1)]
    intro j
    rcases j with _ | _ | j'
    · rw [hd0 i k, hp0 i k]
    · rcases i with _ | _ | i'
      · rw [hdlt 0 k 1 Nat.zero_lt_one, hplt 0 k 1 Nat.zero_lt_one]
      · exact structCoeff_one_left_eq_of_one_one_ne_zero hn hq hp11 k
      · rcases k with _ | _ | k'
        · rw [hdzero (i' + 2) hi 1, hpzero (i' + 2) hi 1]
        · exact structCoeff_one_right_eq_of_one_one_ne_zero hn hq hp11 (i' + 2) 1
        · set ii := i' + 2
          set kk := k' + 2
          have h1 := heq1 ii hi 1 (by omega) kk hk
          have h3 := heq3 ii hi 1 (by omega) kk hk
          have hLHS :
              ternarySumLHS (structCoeff p.toLinearMap) (structCoeff d.toLinearMap)
                  (structCoeff p.toLinearMap) ii 1 kk 1 -
                ternarySumLHS (structCoeff d.toLinearMap) (structCoeff p.toLinearMap)
                  (structCoeff d.toLinearMap) ii 1 kk 1 =
                ((ii + kk : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 *
                  (structCoeff p.toLinearMap ii kk 1 - structCoeff d.toLinearMap ii kk 1) := by
            rw [ternarySumLHS_def, ternarySumLHS_def, ← Finset.sum_sub_distrib]
            have hinner : ∀ ab ∈ Finset.antidiagonal 1,
                (∑ h ∈ Finset.range (ii + 1), ∑ l ∈ Finset.range (kk + 1),
                    structCoeff p.toLinearMap ii ab.1 h * structCoeff d.toLinearMap kk ab.2 l *
                      structCoeff p.toLinearMap h l 1) -
                  (∑ h ∈ Finset.range (ii + 1), ∑ l ∈ Finset.range (kk + 1),
                    structCoeff d.toLinearMap ii ab.1 h * structCoeff p.toLinearMap kk ab.2 l *
                      structCoeff d.toLinearMap h l 1) =
                  structCoeff p.toLinearMap ii ab.1 ii * structCoeff d.toLinearMap kk ab.2 kk *
                    (structCoeff p.toLinearMap ii kk 1 - structCoeff d.toLinearMap ii kk 1) := by
              intro ab hab
              have hab' := Finset.mem_antidiagonal.mp hab
              rw [← Finset.sum_sub_distrib]
              rw [Finset.sum_eq_single ii]
              · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single kk]
                · rw [ih (ii + ab.1) (by omega) ii ab.1 rfl hi (by omega) ii,
                    ih (kk + ab.2) (by omega) kk ab.2 rfl hk (by omega) kk]
                  ring
                · intro l hl hne
                  rw [Finset.mem_range] at hl
                  rw [ih (ii + ab.1) (by omega) ii ab.1 rfl hi (by omega) ii,
                    ih (kk + ab.2) (by omega) kk ab.2 rfl hk (by omega) l,
                    ih (ii + l) (by omega) ii l rfl hi (by omega) 1, sub_self]
                · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self kk)) hm
              · intro h hh hne
                rw [Finset.mem_range] at hh
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_eq_zero fun l hl ↦ ?_
                rw [Finset.mem_range] at hl
                rw [ih (ii + ab.1) (by omega) ii ab.1 rfl hi (by omega) h,
                  ih (kk + ab.2) (by omega) kk ab.2 rfl hk (by omega) l,
                  ih (h + l) (by omega) h l rfl (by omega) (by omega) 1, sub_self]
              · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ii)) hm
            rw [Finset.sum_congr rfl hinner, Finset.Nat.sum_antidiagonal_succ,
              Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
            have hpi0 := (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hi).1
            have hdk0 := (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hk).2
            have hpi1 := (structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 hi).1
            have hdk1 := (structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 hk).2
            rw [hpi0, hdk0, hpi1, hdk1]
            push_cast; ring
          have hRHS :
              ternarySumRHS (structCoeff p.toLinearMap) (structCoeff p.toLinearMap)
                  (structCoeff p.toLinearMap) ii 1 kk 1 -
                ternarySumRHS (structCoeff d.toLinearMap) (structCoeff d.toLinearMap)
                  (structCoeff d.toLinearMap) ii 1 kk 1 =
                structCoeff p.toLinearMap 1 1 1 *
                  (structCoeff p.toLinearMap ii kk 1 - structCoeff d.toLinearMap ii kk 1) := by
            rw [ternarySumRHS_eq_ternarySumLHS, ternarySumRHS_eq_ternarySumLHS,
              ternarySumLHS_def, ternarySumLHS_def, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single (kk, 0)]
            · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
              · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                  hp0 1 0, hd0 1 0, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
                  mul_zero, zero_mul, zero_add, hpzero 1 (by omega) 1, hdzero 1 (by omega) 1,
                  ↓reduceIte, heq11]
                ring
              · intro h hh hne
                rw [Finset.mem_range] at hh
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_eq_zero fun l hl ↦ ?_
                rw [Finset.mem_range] at hl
                have hcd : structCoeff d.toLinearMap ii kk h =
                    structCoeff p.toLinearMap ii kk h := by
                  rcases h with _ | _ | h'
                  · rw [hd0 ii kk, hp0 ii kk]
                  · exact absurd rfl hne
                  · exact hge2 (h' + 2) (by omega)
                rw [hcd]
                rcases l with _ | _ | l'
                · rw [hp0 1 0, hd0 1 0]; simp
                · rw [hpzero 1 (by omega) 1, hdzero 1 (by omega) 1,
                    structCoeff_one_right_eq_of_one_one_ne_zero hn hq hp11 h 1, sub_self]
                · omega
              · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
            · intro cd hcd hne
              have hcd' := Finset.mem_antidiagonal.mp hcd
              have hlt_c : cd.1 < kk := by
                have hne1 : cd.1 ≠ kk := fun h1 ↦ hne (Prod.ext h1 (by omega))
                omega
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun h hh ↦ ?_
              rw [Finset.mem_range] at hh
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              rw [Finset.mem_range] at hl
              rcases l with _ | _ | l'
              · rw [hp0 1 cd.2, hd0 1 cd.2]; simp
              · rw [ih (ii + cd.1) (by omega) ii cd.1 rfl hi (by omega) h,
                  structCoeff_one_left_eq_of_one_one_ne_zero hn hq hp11 cd.2,
                  structCoeff_one_right_eq_of_one_one_ne_zero hn hq hp11 h 1, sub_self]
              · omega
            · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero kk)) hm
          have hcomb :
              ((ii + kk - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 *
                (structCoeff p.toLinearMap ii kk 1 - structCoeff d.toLinearMap ii kk 1) = 0 := by
            rw [Nat.cast_sub (by omega : 1 ≤ ii + kk), Nat.cast_one]
            linear_combination -hLHS + hRHS + h1 - h3
          have hne : ((ii + kk - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp11
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hne)).symm
    · exact hge2 (j' + 2) (by omega)

/-- Every regular `q`-cycle coalgebra with `p_{11}^1 ≠ 0` is a cycle coalgebra. -/
theorem isCycleCoalgebra_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) :
    IsCycleCoalgebra p := by
  have hdp := eq_of_one_one_ne_zero hn hq hp11
  rw [isCycleCoalgebra_iff_isQCycleCoalgebra]
  rwa [hdp] at hq

end DegreeOneAndInvolutivity

/-! ### 3. Recursive Determination, Sharp Repair, Counterexample, and Classification -/

section RecursiveFormulasAndClassification

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
  {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}

/-- Linear scaling identity `p_{j1}^l = l * p_{j - l + 1, 1}^1` for `1 ≤ l ≤ j < n`. -/
theorem structCoeff_one_right_eq_mul
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {j l : ℕ}
    (hl : 1 ≤ l) (hlj : l ≤ j) (hj : j < n) :
    structCoeff p.toLinearMap j 1 l =
      (l : K) * structCoeff p.toLinearMap (j - l + 1) 1 1 :=
  structCoeff_one_right_eq_mul_aux p
    (fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1)
    hn l hl j hlj hj

/-- Recursive formula for `p_{j1}^1` in terms of `{p_{1k}^1}` (`1 < j < n`). -/
theorem structCoeff_one_right_rec_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {j : ℕ} (hj1 : 1 < j) (hjn : j < n) :
    structCoeff p.toLinearMap j 1 1 * structCoeff p.toLinearMap 1 1 1 =
      structCoeff p.toLinearMap 1 1 1 *
          (∑ a ∈ Finset.range j,
            structCoeff p.toLinearMap 1 a 1 * structCoeff p.toLinearMap 1 (j - a) 1) -
        ∑ l ∈ Finset.Icc 2 j,
          (l : K) * structCoeff p.toLinearMap (j - l + 1) 1 1 *
            structCoeff p.toLinearMap 1 l 1 := by
  have hcyc := isCycleCoalgebra_of_one_one_ne_zero hn hq hp11
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, _, hp10ne, _, _, _, hplt, _⟩ := regularQMagma_summary hn hreg
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have heq := (isCycleCoalgebra_iff_structCoeff_one hn hp10ne).mp hcyc
    1 (by omega) j hjn 1 (by omega)
  rw [ternarySumRHS_eq_ternarySumLHS,
    ternarySumLHS_one_r_one hp0 hplt j,
    ternarySumLHS_one_one_r hpzero hp0 hpzero hp0 hn hjn] at heq
  have hLHS :
      ∑ ab ∈ Finset.antidiagonal j,
          structCoeff p.toLinearMap 1 ab.1 1 * structCoeff p.toLinearMap 1 ab.2 1 *
            structCoeff p.toLinearMap 1 1 1 =
        structCoeff p.toLinearMap 1 1 1 * structCoeff p.toLinearMap 1 j 1 +
          structCoeff p.toLinearMap 1 1 1 *
            ∑ a ∈ Finset.range j,
              structCoeff p.toLinearMap 1 a 1 * structCoeff p.toLinearMap 1 (j - a) 1 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        structCoeff p.toLinearMap 1 a 1 * structCoeff p.toLinearMap 1 b 1 *
          structCoeff p.toLinearMap 1 1 1),
      Finset.sum_range_succ, Nat.sub_self, hpzero 1 (by omega) 1, ite_eq_left_iff.mpr (by omega),
      mul_one, Finset.mul_sum]
    have hsum :
        ∑ x ∈ Finset.range j,
            structCoeff p.toLinearMap 1 x 1 * structCoeff p.toLinearMap 1 (j - x) 1 *
              structCoeff p.toLinearMap 1 1 1 =
          ∑ x ∈ Finset.range j,
            structCoeff p.toLinearMap 1 1 1 *
              (structCoeff p.toLinearMap 1 x 1 * structCoeff p.toLinearMap 1 (j - x) 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hRHS :
      ∑ l ∈ Finset.Icc 1 j, structCoeff p.toLinearMap j 1 l * structCoeff p.toLinearMap 1 l 1 =
        structCoeff p.toLinearMap j 1 1 * structCoeff p.toLinearMap 1 1 1 +
          ∑ l ∈ Finset.Icc 2 j,
            (l : K) * structCoeff p.toLinearMap (j - l + 1) 1 1 *
              structCoeff p.toLinearMap 1 l 1 := by
    have hIcc : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [structCoeff_one_right_eq_mul hn hq hp11 (by omega) hl.2 hjn]
  rw [hLHS, hRHS] at heq
  linear_combination -heq

/-- Sharp repaired recursive formula for `p_{ij}^1` (`1 < i < n`, `1 < j < n`) with the
corrected upper bound `1 ≤ h ≤ i` in the first sum. -/
theorem structCoeff_rec_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) {i j : ℕ}
    (hi1 : 1 < i) (hin : i < n) (hj1 : 1 < j) (hjn : j < n) :
    structCoeff p.toLinearMap i j 1 * ((i + j - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 =
      (∑ x ∈ ((Finset.antidiagonal j ×ˢ Finset.Icc 1 i).filter fun x ↦ (x.1.1, x.2) ≠ (j, 1)),
          structCoeff p.toLinearMap i x.1.1 x.2 * structCoeff p.toLinearMap 1 x.1.2 1 *
            structCoeff p.toLinearMap x.2 1 1) -
        (∑ x ∈ ((Finset.antidiagonal 1 ×ˢ (Finset.Icc 1 i ×ˢ Finset.Icc 1 j)).filter
            fun x ↦ x.2 ≠ (i, j)),
          structCoeff p.toLinearMap i x.1.1 x.2.1 * structCoeff p.toLinearMap j x.1.2 x.2.2 *
            structCoeff p.toLinearMap x.2.1 x.2.2 1) := by
  have hcyc := isCycleCoalgebra_of_one_one_ne_zero hn hq hp11
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hp0, _, hp10ne, _, _, _, hplt, _⟩ := regularQMagma_summary hn hreg
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have heq := (isCycleCoalgebra_iff_structCoeff_one hn hp10ne).mp hcyc i hin j hjn 1 (by omega)
  rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_def, ternarySumLHS_def] at heq
  have hLHS :
      ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range 2,
          structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 l *
            structCoeff p.toLinearMap h l 1 =
        structCoeff p.toLinearMap i j 1 * structCoeff p.toLinearMap 1 1 1 +
          ∑ x ∈ ((Finset.antidiagonal j ×ˢ Finset.Icc 1 i).filter fun x ↦ (x.1.1, x.2) ≠ (j, 1)),
            structCoeff p.toLinearMap i x.1.1 x.2 * structCoeff p.toLinearMap 1 x.1.2 1 *
              structCoeff p.toLinearMap x.2 1 1 := by
    have hstep1 : ∀ ab ∈ Finset.antidiagonal j,
        ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range 2,
            structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 l *
              structCoeff p.toLinearMap h l 1 =
          ∑ h ∈ Finset.Icc 1 i,
            structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 1 *
              structCoeff p.toLinearMap h 1 1 := by
      intro ab _
      have hl : ∀ h ∈ Finset.range (i + 1),
          ∑ l ∈ Finset.range 2,
              structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 l *
                structCoeff p.toLinearMap h l 1 =
            structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap 1 ab.2 1 *
              structCoeff p.toLinearMap h 1 1 := by
        intro h _
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hp0 1 ab.2]
        simp
      rw [Finset.sum_congr rfl hl, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos i),
        hplt 0 1 1 Nat.zero_lt_one, mul_zero, zero_add, Ico_one_succ]
    rw [Finset.sum_congr rfl hstep1, ← Finset.sum_product']
    have hmem : ((j, 0), 1) ∈ Finset.antidiagonal j ×ˢ Finset.Icc 1 i := by
      simp [Nat.one_le_of_lt hi1]
    have hfilt : (Finset.antidiagonal j ×ˢ Finset.Icc 1 i).erase ((j, 0), 1) =
        (Finset.antidiagonal j ×ˢ Finset.Icc 1 i).filter fun x ↦ (x.1.1, x.2) ≠ (j, 1) := by
      ext ⟨⟨a, b⟩, h⟩
      simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_Icc,
        Finset.mem_filter, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, hab, hh⟩; exact ⟨⟨hab, hh⟩, fun ⟨ha, hh1⟩ ↦ hne ⟨⟨ha, by omega⟩, hh1⟩⟩
      · rintro ⟨⟨hab, hh⟩, hne⟩; exact ⟨fun ⟨⟨ha, _⟩, hh1⟩ ↦ hne ⟨ha, hh1⟩, hab, hh⟩
    rw [← Finset.add_sum_erase _ _ hmem, hfilt, hpzero 1 (by omega) 1,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  have hRHS :
      ∑ cd ∈ Finset.antidiagonal 1, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
          structCoeff p.toLinearMap i cd.1 h * structCoeff p.toLinearMap j cd.2 l *
            structCoeff p.toLinearMap h l 1 =
        ((i + j : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 * structCoeff p.toLinearMap i j 1 +
          ∑ x ∈ ((Finset.antidiagonal 1 ×ˢ (Finset.Icc 1 i ×ˢ Finset.Icc 1 j)).filter
              fun x ↦ x.2 ≠ (i, j)),
            structCoeff p.toLinearMap i x.1.1 x.2.1 * structCoeff p.toLinearMap j x.1.2 x.2.2 *
              structCoeff p.toLinearMap x.2.1 x.2.2 1 := by
    have hstep1 : ∀ cd ∈ Finset.antidiagonal 1,
        ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
            structCoeff p.toLinearMap i cd.1 h * structCoeff p.toLinearMap j cd.2 l *
              structCoeff p.toLinearMap h l 1 =
          ∑ hl ∈ Finset.Icc 1 i ×ˢ Finset.Icc 1 j,
            structCoeff p.toLinearMap i cd.1 hl.1 * structCoeff p.toLinearMap j cd.2 hl.2 *
              structCoeff p.toLinearMap hl.1 hl.2 1 := by
      intro cd _
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos i)]
      have h0 : ∑ l ∈ Finset.range (j + 1),
          structCoeff p.toLinearMap i cd.1 0 * structCoeff p.toLinearMap j cd.2 l *
            structCoeff p.toLinearMap 0 l 1 = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hplt 0 l 1 Nat.zero_lt_one, mul_zero]
      rw [h0, zero_add, Ico_one_succ]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos j), hp0 j cd.2,
        ite_eq_right_iff.mpr (by omega), mul_zero, zero_mul, zero_add, Ico_one_succ]
    rw [Finset.sum_congr rfl hstep1, ← Finset.sum_product']
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.antidiagonal 1 ×ˢ (Finset.Icc 1 i ×ˢ Finset.Icc 1 j))
      (fun x ↦ x.2 = (i, j))
      (fun x ↦ structCoeff p.toLinearMap i x.1.1 x.2.1 *
        structCoeff p.toLinearMap j x.1.2 x.2.2 * structCoeff p.toLinearMap x.2.1 x.2.2 1)
    rw [← hsplit]
    congr 1
    have hdiag_set :
        (Finset.antidiagonal 1 ×ˢ (Finset.Icc 1 i ×ˢ Finset.Icc 1 j)).filter
          (fun x ↦ x.2 = (i, j)) = {((0, 1), (i, j)), ((1, 0), (i, j))} := by
      ext ⟨⟨c, d'⟩, ⟨h, l⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hcd, _, _⟩, rfl, rfl⟩
        by_cases hc : c = 0
        · exact Or.inl ⟨⟨hc, by omega⟩, rfl, rfl⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, rfl, rfl⟩
      · rintro (⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩) <;>
          exact ⟨⟨by omega, ⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩, rfl, rfl⟩
    rw [hdiag_set, Finset.sum_pair fun h ↦ by have := congrArg (fun x ↦ x.1.1) h; simp at this]
    have hpi0 := (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hin).1
    have hpj0 := (structCoeff_diag_zero_eq_one_of_one_one_ne_zero hn hq hp11 hjn).1
    have hpi1 := (structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 hin).1
    have hpj1 := (structCoeff_one_diag_eq_of_one_one_ne_zero hn hq hp11 hjn).1
    rw [hpi0, hpj0, hpi1, hpj1]
    push_cast; ring
  rw [hLHS, hRHS] at heq
  rw [Nat.cast_sub (by omega : 1 ≤ i + j), Nat.cast_one]
  linear_combination -heq

omit [CharZero K] in
/-- Filtered comultiplicative recurrence for `p_{jk}^l` when `l > 1`. -/
theorem structCoeff_succ_rec_of_one_one_ne_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    {j k l : ℕ} (hj : j < n) (hk : k < n) (hl : 1 < l) :
    structCoeff p.toLinearMap j k l =
      ∑ x ∈ (Finset.antidiagonal j ×ˢ Finset.antidiagonal k).filter
          (fun x ↦ 1 ≤ x.1.1 + x.2.1 ∧ l - 1 ≤ x.1.2 + x.2.2),
        structCoeff p.toLinearMap x.1.1 x.2.1 1 *
          structCoeff p.toLinearMap x.1.2 x.2.2 (l - 1) := by
  have h := structCoeff_comul_filtered p hj hk 1 (l - 1)
  rwa [show 1 + (l - 1) = l by omega] at h

/-- Uniqueness of `q`-cycle coalgebras with `p_{11}^1 ≠ 0` from the parameters
`{p_{1k}^1}_{1 ≤ k < n}`. -/
theorem eq_of_structCoeff_one_eq_of_one_one_ne_zero
    {p' d' : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) (hq' : IsQCycleCoalgebra p' d')
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0)
    (h1 : ∀ k, 1 ≤ k → k < n →
      structCoeff p.toLinearMap 1 k 1 = structCoeff p'.toLinearMap 1 k 1) :
    p = p' ∧ d = d' := by
  have hp'11 : structCoeff p'.toLinearMap 1 1 1 ≠ 0 := by
    rwa [← h1 1 le_rfl (by omega)]
  have hdp := eq_of_one_one_ne_zero hn hq hp11
  have hdp' := eq_of_one_one_ne_zero hn hq' hp'11
  suffices hpp' : p = p' from ⟨hpp', by rw [hdp, hdp', hpp']⟩
  obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p d).mp hq
  obtain ⟨hreg', _⟩ := (isQCycleCoalgebra_iff p' d').mp hq'
  obtain ⟨hp0, _, _, _, _, _, hplt, _⟩ := regularQMagma_summary hn hreg
  obtain ⟨hp'0, _, _, _, _, _, hp'lt, _⟩ := regularQMagma_summary hn hreg'
  have hpzero : ∀ u < n, ∀ v, structCoeff p.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq hp11 hu v).1
  have hp'zero : ∀ u < n, ∀ v, structCoeff p'.toLinearMap u 0 v = if u = v then 1 else 0 :=
    fun _ hu v ↦ (structCoeff_zero_eq_delta_of_one_one_ne_zero hn hq' hp'11 hu v).1
  have h1all : ∀ k < n, structCoeff p.toLinearMap 1 k 1 = structCoeff p'.toLinearMap 1 k 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hpzero 1 (by omega) 1, hp'zero 1 (by omega) 1]
    · exact h1 k hkpos hk
  have hj11 : ∀ j < n, structCoeff p.toLinearMap j 1 1 = structCoeff p'.toLinearMap j 1 1 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hjn
      rcases j with _ | _ | j'
      · rw [hplt 0 1 1 Nat.zero_lt_one, hp'lt 0 1 1 Nat.zero_lt_one]
      · exact h1 1 le_rfl (by omega)
      · have hrec := structCoeff_one_right_rec_of_one_one_ne_zero hn hq hp11 (j := j' + 2)
          (by omega) hjn
        have hrec' := structCoeff_one_right_rec_of_one_one_ne_zero hn hq' hp'11 (j := j' + 2)
          (by omega) hjn
        have hRHS :
            structCoeff p.toLinearMap 1 1 1 *
                (∑ a ∈ Finset.range (j' + 2),
                  structCoeff p.toLinearMap 1 a 1 *
                    structCoeff p.toLinearMap 1 (j' + 2 - a) 1) -
              ∑ l ∈ Finset.Icc 2 (j' + 2),
                (l : K) * structCoeff p.toLinearMap (j' + 2 - l + 1) 1 1 *
                  structCoeff p.toLinearMap 1 l 1 =
              structCoeff p'.toLinearMap 1 1 1 *
                (∑ a ∈ Finset.range (j' + 2),
                  structCoeff p'.toLinearMap 1 a 1 *
                    structCoeff p'.toLinearMap 1 (j' + 2 - a) 1) -
              ∑ l ∈ Finset.Icc 2 (j' + 2),
                (l : K) * structCoeff p'.toLinearMap (j' + 2 - l + 1) 1 1 *
                  structCoeff p'.toLinearMap 1 l 1 := by
          rw [h1all 1 (by omega)]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.mem_range] at ha
            rw [h1all a (by omega), h1all (j' + 2 - a) (by omega)]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Finset.mem_Icc] at hl
            rw [ih (j' + 2 - l + 1) (by omega) (by omega), h1all l (by omega)]
        rw [hRHS, ← hrec', ← h1all 1 (by omega)] at hrec
        exact mul_right_cancel₀ hp11 hrec
  suffices hmain : ∀ r, ∀ i j, i + j = r → i < n → j < n →
      ∀ l, structCoeff p.toLinearMap i j l = structCoeff p'.toLinearMap i j l by
    exact coalgHom_ext_structCoeff fun i hi j hj l _ ↦ hmain (i + j) i j rfl hi hj l
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i j hij hi hj
    have hge2 : ∀ l, 2 ≤ l →
        structCoeff p.toLinearMap i j l = structCoeff p'.toLinearMap i j l := by
      intro l hl
      rw [structCoeff_succ_rec_of_one_one_ne_zero p hi hj (by omega),
        structCoeff_succ_rec_of_one_one_ne_zero p' hi hj (by omega)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hx
      rw [ih (x.1.1 + x.2.1) (by omega) x.1.1 x.2.1 rfl (by omega) (by omega) 1,
        ih (x.1.2 + x.2.2) (by omega) x.1.2 x.2.2 rfl (by omega) (by omega) (l - 1)]
    intro l
    rcases l with _ | _ | l'
    · rw [hp0 i j, hp'0 i j]
    · rcases i with _ | _ | i'
      · rw [hplt 0 j 1 Nat.zero_lt_one, hp'lt 0 j 1 Nat.zero_lt_one]
      · exact h1all j hj
      · rcases j with _ | _ | j'
        · rw [hpzero (i' + 2) hi 1, hp'zero (i' + 2) hi 1]
        · exact hj11 (i' + 2) hi
        · have hrec := structCoeff_rec_of_one_one_ne_zero hn hq hp11 (i := i' + 2) (j := j' + 2)
            (by omega) hi (by omega) hj
          have hrec' := structCoeff_rec_of_one_one_ne_zero hn hq' hp'11 (i := i' + 2)
            (j := j' + 2) (by omega) hi (by omega) hj
          have hRHS :
              (∑ x ∈ ((Finset.antidiagonal (j' + 2) ×ˢ Finset.Icc 1 (i' + 2)).filter
                  fun x ↦ (x.1.1, x.2) ≠ (j' + 2, 1)),
                structCoeff p.toLinearMap (i' + 2) x.1.1 x.2 *
                  structCoeff p.toLinearMap 1 x.1.2 1 * structCoeff p.toLinearMap x.2 1 1) -
              (∑ x ∈ ((Finset.antidiagonal 1 ×ˢ
                  (Finset.Icc 1 (i' + 2) ×ˢ Finset.Icc 1 (j' + 2))).filter
                  fun x ↦ x.2 ≠ (i' + 2, j' + 2)),
                structCoeff p.toLinearMap (i' + 2) x.1.1 x.2.1 *
                  structCoeff p.toLinearMap (j' + 2) x.1.2 x.2.2 *
                  structCoeff p.toLinearMap x.2.1 x.2.2 1) =
              (∑ x ∈ ((Finset.antidiagonal (j' + 2) ×ˢ Finset.Icc 1 (i' + 2)).filter
                  fun x ↦ (x.1.1, x.2) ≠ (j' + 2, 1)),
                structCoeff p'.toLinearMap (i' + 2) x.1.1 x.2 *
                  structCoeff p'.toLinearMap 1 x.1.2 1 * structCoeff p'.toLinearMap x.2 1 1) -
              (∑ x ∈ ((Finset.antidiagonal 1 ×ˢ
                  (Finset.Icc 1 (i' + 2) ×ˢ Finset.Icc 1 (j' + 2))).filter
                  fun x ↦ x.2 ≠ (i' + 2, j' + 2)),
                structCoeff p'.toLinearMap (i' + 2) x.1.1 x.2.1 *
                  structCoeff p'.toLinearMap (j' + 2) x.1.2 x.2.2 *
                  structCoeff p'.toLinearMap x.2.1 x.2.2 1) := by
            congr 1
            · refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal,
                Finset.mem_Icc, ne_eq, Prod.mk.injEq] at hx
              rw [h1all x.1.2 (by omega), hj11 x.2 (by omega)]
              by_cases ha : x.1.1 < j' + 2
              · rw [ih (i' + 2 + x.1.1) (by omega) (i' + 2) x.1.1 rfl hi (by omega) x.2]
              · have haeq : x.1.1 = j' + 2 := by omega
                have h2 : 2 ≤ x.2 := by
                  have hne1 : x.2 ≠ 1 := fun h1' ↦ hx.2 ⟨haeq, h1'⟩
                  omega
                rw [haeq, hge2 x.2 h2]
            · refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal,
                Finset.mem_Icc, ne_eq] at hx
              have hlt_hl : x.2.1 + x.2.2 < r := by
                by_contra hge
                exact hx.2 (Prod.ext (by omega) (by omega))
              rw [ih (i' + 2 + x.1.1) (by omega) (i' + 2) x.1.1 rfl hi (by omega) x.2.1,
                ih (j' + 2 + x.1.2) (by omega) (j' + 2) x.1.2 rfl hj (by omega) x.2.2,
                ih (x.2.1 + x.2.2) hlt_hl x.2.1 x.2.2 rfl (by omega) (by omega) 1]
          rw [hRHS, ← hrec', ← h1all 1 (by omega)] at hrec
          have hne : (((i' + 2) + (j' + 2) - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp11
          exact mul_right_cancel₀ hne (by linear_combination hrec)
    · exact hge2 (l' + 2) (by omega)

/-- Genuine counterexample on `TruncPolyDual K 4` over any characteristic-zero field `K`
(in particular any algebraically closed field of characteristic zero), using `f = 1 + X + X^3`
at `(i, j) = (3, 2)`, refuting the literal printed summation bound `1 ≤ h ≤ j` in the recursive
formula for `p_{ij}^1` (`1 < i, j < n`). -/
theorem not_prop_4_5_literal_bound :
    let f : PowerSeries K := 1 + X + X ^ 3
    let p := sccCoalgHom 4 f 1
    IsQCycleCoalgebra p p ∧ structCoeff p.toLinearMap 1 1 1 ≠ 0 ∧
      structCoeff p.toLinearMap 3 2 1 * ((3 + 2 - 1 : ℕ) : K) * structCoeff p.toLinearMap 1 1 1 ≠
        (∑ x ∈ ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 2).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1)),
            structCoeff p.toLinearMap 3 x.1.1 x.2 * structCoeff p.toLinearMap 1 x.1.2 1 *
              structCoeff p.toLinearMap x.2 1 1) -
          (∑ x ∈ ((Finset.antidiagonal 1 ×ˢ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 2)).filter
              fun x ↦ x.2 ≠ (3, 2)),
            structCoeff p.toLinearMap 3 x.1.1 x.2.1 * structCoeff p.toLinearMap 2 x.1.2 x.2.2 *
              structCoeff p.toLinearMap x.2.1 x.2.2 1) := by
  intro f p
  have hf : IsStandardParamSeries f 1 := by
    rw [isStandardParamSeries_iff]
    refine ⟨le_rfl, ?_, fun v hv0 hv1 ↦ by omega, ?_⟩ <;> simp [f]
  have hcyc : IsCycleCoalgebra p := isCycleCoalgebra_sccCoalgHom (by omega) hf
  have hq : IsQCycleCoalgebra p p := (isCycleCoalgebra_iff_isQCycleCoalgebra p).mp hcyc
  have hp1 : ∀ k < 4, structCoeff p.toLinearMap 1 k 1 = coeff k f :=
    fun k hk ↦ structCoeff_sccCoalgHom_one_one (by omega) hf hk
  have hp10 : structCoeff p.toLinearMap 1 0 1 = 1 := by rw [hp1 0 (by omega)]; simp [f]
  have hp11_eq : structCoeff p.toLinearMap 1 1 1 = 1 := by rw [hp1 1 (by omega)]; simp [f]
  have hp12 : structCoeff p.toLinearMap 1 2 1 = 0 := by rw [hp1 2 (by omega)]; simp [f, coeff_X]
  have hp13 : structCoeff p.toLinearMap 1 3 1 = 1 := by rw [hp1 3 (by omega)]; simp [f, coeff_X]
  have hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0 := by rw [hp11_eq]; exact one_ne_zero
  refine ⟨hq, hp11, ?_⟩
  have hrec := structCoeff_rec_of_one_one_ne_zero (by omega : 2 ≤ 4) hq hp11
    (i := 3) (j := 2) (by omega) (by omega) (by omega) (by omega)
  intro hlit
  have hdiff :
      (∑ x ∈ ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 3).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1)),
          structCoeff p.toLinearMap 3 x.1.1 x.2 * structCoeff p.toLinearMap 1 x.1.2 1 *
            structCoeff p.toLinearMap x.2 1 1) -
        (∑ x ∈ ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 2).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1)),
          structCoeff p.toLinearMap 3 x.1.1 x.2 * structCoeff p.toLinearMap 1 x.1.2 1 *
            structCoeff p.toLinearMap x.2 1 1) = 0 := by
    linear_combination hlit - hrec
  have hsub :
      ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 3).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1)) =
        ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 2).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1)) ∪
          (Finset.antidiagonal 2 ×ˢ {3}) := by
    ext ⟨⟨a, b⟩, h⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_Icc,
      Finset.mem_union, Finset.mem_singleton, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, h1, h3⟩, hne⟩
      by_cases hle : h ≤ 2
      · exact Or.inl ⟨⟨hab, h1, hle⟩, hne⟩
      · exact Or.inr ⟨hab, by omega⟩
    · rintro (⟨⟨hab, h1, h2⟩, hne⟩ | ⟨hab, rfl⟩)
      · exact ⟨⟨hab, h1, by omega⟩, hne⟩
      · exact ⟨⟨hab, by omega, le_rfl⟩, fun h' ↦ by omega⟩
  have hdisj : Disjoint
      ((Finset.antidiagonal 2 ×ˢ Finset.Icc 1 2).filter fun x ↦ (x.1.1, x.2) ≠ (2, 1))
      (Finset.antidiagonal 2 ×ˢ {3}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton] at hx1 hx2
    omega
  rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left, Finset.sum_product] at hdiff
  simp only [Finset.sum_singleton] at hdiff
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hdiff
  dsimp only at hdiff
  have hp303 : structCoeff p.toLinearMap 3 0 3 = 1 :=
    (structCoeff_diag_zero_eq_one_of_one_one_ne_zero (by omega) hq hp11 (by omega)).1
  have hp313 : structCoeff p.toLinearMap 3 1 3 = 3 := by
    rw [(structCoeff_one_diag_eq_of_one_one_ne_zero (by omega) hq hp11 (by omega)).1, hp11_eq]
    norm_num
  have hp211 : structCoeff p.toLinearMap 2 1 1 = 1 := by
    have h2 := structCoeff_one_right_rec_of_one_one_ne_zero (by omega) hq hp11 (j := 2)
      (by omega) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, Nat.reduceSub,
      hp10, hp11_eq, hp12] at h2
    push_cast at h2
    linear_combination h2
  have hp311 : structCoeff p.toLinearMap 3 1 1 = -2 := by
    have h3 := structCoeff_one_right_rec_of_one_one_ne_zero (by omega) hq hp11 (j := 3)
      (by omega) (by omega)
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide)] at h3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd, hp10, hp11_eq, hp12, hp13, hp211] at h3
    push_cast at h3
    linear_combination h3
  have hp323 : structCoeff p.toLinearMap 3 2 3 = 3 := by
    obtain ⟨hreg, _⟩ := (isQCycleCoalgebra_iff p p).mp hq
    obtain ⟨_, _, _, _, _, _, hplt, _⟩ := regularQMagma_summary (by omega) hreg
    have hadd1 := structCoeff_add_eq p (i := 3) (j := 2) (by omega) (by omega) 1 2
    rw [show 1 + 2 = 3 by rfl] at hadd1
    rw [hadd1, Finset.sum_eq_single (1, 2)]
    · have h2c : ∀ c < 3, structCoeff p.toLinearMap 2 c 2 =
          ∑ cd ∈ Finset.antidiagonal c,
            structCoeff p.toLinearMap 1 cd.1 1 * structCoeff p.toLinearMap 1 cd.2 1 := by
        intro c hc
        have hadd2 := structCoeff_add_eq p (i := 2) (j := c) (by omega) (by omega) 1 1
        rw [show 1 + 1 = 2 by rfl] at hadd2
        rw [hadd2, Finset.sum_eq_single (1, 1)]
        · intro ab hab hne
          have hab' := Finset.mem_antidiagonal.mp hab
          have hne1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
          refine Finset.sum_eq_zero fun cd _ ↦ ?_
          by_cases ha0 : ab.1 = 0
          · rw [ha0, hplt 0 cd.1 1 Nat.zero_lt_one, zero_mul]
          · rw [hplt ab.2 cd.2 1 (by omega), mul_zero]
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [h2c 2 (by omega), h2c 1 (by omega), h2c 0 (by omega)]
      simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hp10, hp11_eq, hp12]
      norm_num
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      have hne1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
      refine Finset.sum_eq_zero fun cd _ ↦ ?_
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hplt 0 cd.1 1 Nat.zero_lt_one, zero_mul]
      · rw [hplt ab.2 cd.2 2 (by omega), mul_zero]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
  rw [hp303, hp313, hp323, hp10, hp11_eq, hp12, hp311] at hdiff
  norm_num at hdiff

/-- Classification of regular `q`-cycle coalgebras with `p_{11}^1 ≠ 0`: every such `q`-cycle
coalgebra `(C, p, d)` is equivalent via a unique scaling isomorphism `scaleQCycleIso u p d` to a
unique standard cycle coalgebra of degree `v₀ = 1`. -/
theorem existsUnique_scc_equiv_of_one_one_ne_zero
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d)
    (hp11 : structCoeff p.toLinearMap 1 1 1 ≠ 0) :
    let u : Kˣ := Units.mk0 (structCoeff p.toLinearMap 1 1 1) hp11
    let p_params : ℕ → K := fun k ↦ structCoeff (scaleCoalgHom u p).toLinearMap 1 k 1
    let f₀ : PowerSeries K := sccParamPoly n 1 p_params
    IsStandardParamSeries f₀ 1 ∧
      scaleCoalgHom u p = sccCoalgHom n f₀ 1 ∧
      scaleCoalgHom u d = scaleCoalgHom u p ∧
      Nonempty (QCycleIso p d (sccCoalgHom n f₀ 1) (sccCoalgHom n f₀ 1)) ∧
      ∀ (v : Kˣ) (f : PowerSeries K), IsStandardParamSeries f 1 →
        scaleCoalgHom v p = sccCoalgHom n f 1 →
        v = u ∧ sccCoalgHom n f 1 = sccCoalgHom n f₀ 1 ∧
          ∀ k < n, coeff k f = coeff k f₀ := by
  intro u p_params f₀
  have hqs : IsQCycleCoalgebra (scaleCoalgHom u p) (scaleCoalgHom u d) :=
    (isQCycleCoalgebra_scale u p d).mpr hq
  have hp_scale11 : structCoeff (scaleCoalgHom u p).toLinearMap 1 1 1 = 1 := by
    rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def]
    have hexp : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, zpow_neg_one]
    exact inv_mul_cancel₀ hp11
  have hstd : IsStandardParamSeries f₀ 1 :=
    isStandardParamSeries_sccParamPoly le_rfl (by omega) hp_scale11
  have hcyc0 : IsCycleCoalgebra (sccCoalgHom n f₀ 1) :=
    isCycleCoalgebra_sccCoalgHom hn hstd
  have hq0 : IsQCycleCoalgebra (sccCoalgHom n f₀ 1) (sccCoalgHom n f₀ 1) :=
    (isCycleCoalgebra_iff_isQCycleCoalgebra _).mp hcyc0
  have heq : scaleCoalgHom u p = sccCoalgHom n f₀ 1 ∧
      scaleCoalgHom u d = sccCoalgHom n f₀ 1 := by
    refine eq_of_structCoeff_one_eq_of_one_one_ne_zero hn hqs hq0 (by rw [hp_scale11]; simp)
      fun k hk1 hkn ↦ ?_
    rw [structCoeff_sccCoalgHom_one_one hn hstd hkn, coeff_sccParamPoly]
    simp [show k ≠ 0 by omega, hk1, hkn, p_params]
  have hiso : QCycleIso p d (sccCoalgHom n f₀ 1) (sccCoalgHom n f₀ 1) := by
    have h0 := scaleQCycleIso u p d
    rw [heq.1, heq.2] at h0
    exact h0
  refine ⟨hstd, heq.1, by rw [heq.2, heq.1], ⟨hiso⟩, fun v f hf hv ↦ ?_⟩
  have hvu : v = u := by
    have h11 := congrArg (fun m ↦ structCoeff m.toLinearMap 1 1 1) hv
    rw [structCoeff_scaleCoalgHom, scaleStructCoeff_def,
      structCoeff_sccCoalgHom_one_one hn hf (by omega), hf.coeff_self] at h11
    have hexp : ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, zpow_neg_one] at h11
    apply Units.ext
    change (v : K) = structCoeff p.toLinearMap 1 1 1
    have := mul_left_cancel₀ (inv_ne_zero v.ne_zero)
      (h11.trans (inv_mul_cancel₀ v.ne_zero).symm)
    exact this.symm
  subst hvu
  have hhom : sccCoalgHom n f 1 = sccCoalgHom n f₀ 1 := hv.symm.trans heq.1
  refine ⟨rfl, hhom, fun k hk ↦ ?_⟩
  rw [← structCoeff_sccCoalgHom_one_one hn hf hk,
    ← structCoeff_sccCoalgHom_one_one hn hstd hk, hhom]

end RecursiveFormulasAndClassification

end Papers.arxiv_2107_08340

end

end
