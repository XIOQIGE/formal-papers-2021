module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Proving dualities for
   qMZVs with connected sums", arXiv:2111.00058, https://arxiv.org/abs/2111.00058. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_00058.Transport

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# General-$a$ Taylor Expansion of Connected Sums

This module formalizes index shifting, weak compositions, and the Taylor series expansion of
$Z_q(\mathbf{k}; \varnothing; x)$ around $x = a$ (for $a \le 1$, covering both $a = 1$ in the
proof of the $q$-Ohno relation and $a \in [0, 1]$ in the final Remark) from Section 3 of Benjamin
Brindle's *Proving dualities for $q$MZVs with connected sums* (`arXiv:2111.00058`):

1. **Index shifting and compositions** (`addIndex`, `isAdmissible_addIndex`,
   `compositionFinset`): entrywise addition $\mathbf{k} + \mathbf{c}$ preserving admissibility and
   the finite set of weak compositions $\mathbf{c} \in \mathbb{N}_0^r$ with $|\mathbf{c}| = n$.
2. **Generalized $q$-series at $x = a$** (`generalTaylorTerm`, `generalTaylorSeries`,
   `taylorCoeff`): convergence (`summable_generalTaylorTerm`), positivity
   (`generalTaylorSeries_pos`), summability of the power-series coefficients
   (`summable_taylorCoeff_mul_pow`), and the Taylor expansion identity `connectedSum_taylor_at`:
   $$Z_q(\mathbf{k}; \varnothing; x) = \sum_{n=0}^\infty \mathrm{taylorCoeff}(q, a, \mathbf{k}, n)
     (x - a)^n$$
   for $0 < q < 1$, $a \le 1$, $|x| < 1$, $|x - a| \le \frac{1 - q}{2 q}$, and SZ-admissible
   $\mathbf{k}$.
3. **Specialization at $a = 1$** (`generalTaylorSeries_one_pred`, `taylorCoeff_one_pred`,
   `generalTaylorSeries_one`): identification of the $a = 1$ Taylor coefficients with sums of
   Bradley--Zhao $q$MZVs $\zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{c})$.

## Main declarations

- `Papers.arxiv_2111_00058.addIndex`, `Papers.arxiv_2111_00058.isAdmissible_addIndex`,
  `Papers.arxiv_2111_00058.compositionFinset`
- `Papers.arxiv_2111_00058.generalTaylorTerm`, `Papers.arxiv_2111_00058.generalTaylorSeries`,
  `Papers.arxiv_2111_00058.taylorCoeff`
- `Papers.arxiv_2111_00058.summable_generalTaylorTerm`,
  `Papers.arxiv_2111_00058.generalTaylorSeries_pos`,
  `Papers.arxiv_2111_00058.hasSum_one_sub_pow_mul_inv`,
  `Papers.arxiv_2111_00058.summable_taylorCoeff_mul_pow`
- `Papers.arxiv_2111_00058.connectedSum_taylor_at`,
  `Papers.arxiv_2111_00058.generalTaylorSeries_one_pred`,
  `Papers.arxiv_2111_00058.taylorCoeff_one_pred`,
  `Papers.arxiv_2111_00058.generalTaylorSeries_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.00058`):
- Geometric expansion of $(1 - q^m x)^{-1}$ at $x = 1$ and $x = a$ (`main.tex:538-542`,
  `562-564`): `hasSum_one_sub_pow_mul_inv`
- Taylor expansion of $Z_q(\mathbf{k}; \varnothing; x)$ at $x = 1$ (`main.tex:546-553`) and at
  general $a \in [0, 1]$ (`main.tex:561-570`): `connectedSum_taylor_at`,
  `generalTaylorSeries_one_pred`, `taylorCoeff_one_pred`
- Final Remark on generalized $q$-series (`main.tex:572-579`): `generalTaylorTerm`,
  `generalTaylorSeries`, `summable_generalTaylorTerm`, `generalTaylorSeries_pos`,
  `generalTaylorSeries_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00058

open Filter Finset MultipleZeta TauCeti
open scoped Topology

/-! ### Index Shifting and Compositions -/

/-- Entrywise addition $\mathbf{k} + \mathbf{c}$ of a list `k : List ℕ` and an exponent tuple
`c : Fin k.length → ℕ`. -/
def addIndex (k : List ℕ) (c : Fin k.length → ℕ) : List ℕ :=
  List.ofFn fun i ↦ k[i] + c i

/-- Definitional expansion of `addIndex`. -/
theorem addIndex_def (k : List ℕ) (c : Fin k.length → ℕ) :
    addIndex k c = List.ofFn fun i ↦ k[i] + c i := by
  unfold addIndex
  rfl

/-- Length of `addIndex k c` equals `k.length`. -/
@[simp]
theorem addIndex_length (k : List ℕ) (c : Fin k.length → ℕ) :
    (addIndex k c).length = k.length := by
  simp [addIndex_def]

/-- Entry `i` of `addIndex k c` equals `k[i] + c ⟨i, hi⟩`. -/
@[simp]
theorem addIndex_get (k : List ℕ) (c : Fin k.length → ℕ) (i : ℕ) (hi : i < k.length) :
    (addIndex k c)[i]'(by simpa [addIndex_length] using hi) = k[i] + c ⟨i, hi⟩ := by
  simp [addIndex_def]

/-- `addIndex k c` agrees with `List.zipWith (· + ·) k (List.ofFn c)`. -/
theorem addIndex_eq_zipWith (k : List ℕ) (c : Fin k.length → ℕ) :
    addIndex k c = List.zipWith (· + ·) k (List.ofFn c) := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < k.length := by simpa using hi1
  simp [addIndex_def]

/-- Adding nonnegative entries `c : Fin k.length → ℕ` preserves admissibility. -/
theorem isAdmissible_addIndex {k : List ℕ} (hk : IsAdmissible k) (c : Fin k.length → ℕ) :
    IsAdmissible (addIndex k c) := by
  cases k with
  | nil => simp [addIndex_def]
  | cons k₁ ks =>
    have hk₁ : 2 ≤ k₁ := ((isAdmissible_cons k₁ ks).mp hk).1
    rw [isAdmissible_def]
    refine ⟨fun x hx ↦ ?_, fun hne ↦ ?_⟩
    · rw [addIndex_def, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      have hi : 1 ≤ (k₁ :: ks)[i] := hk.pos _ (List.getElem_mem _)
      omega
    · have hhead : (addIndex (k₁ :: ks) c)[0]'(by simp) = k₁ + c 0 := by
        simp [addIndex_def]
      rw [← List.head_eq_getElem_zero hne] at hhead
      omega

/-- The finite set of weak compositions `c : Fin r → ℕ` with coordinate sum `∑ j, c j = n`. -/
def compositionFinset (r n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (n + 1)).filter fun c ↦ ∑ j, c j = n

/-- Membership characterization for `compositionFinset`. -/
@[simp]
theorem mem_compositionFinset (r n : ℕ) (c : Fin r → ℕ) :
    c ∈ compositionFinset r n ↔ ∑ j, c j = n := by
  simp only [compositionFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : c j ≤ ∑ i, c i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-! ### Generalized Taylor Series at $x = a$ -/

/-- Individual summand of the generalized $q$-series appearing in the Taylor expansion of
$Z_q(\mathbf{k}; \varnothing; x)$ around $x = a$ (`main.tex:574-576`):
$$\prod_{j=1}^r \frac{q^{m_j c_j}}{(1 - a q^{m_j})^{c_j + 1}}
  \frac{q^{m_j k_j}}{(1 - q^{m_j})^{k_j}}.$$ -/
noncomputable def generalTaylorTerm (q a : ℝ) (k : List ℕ) (c : Fin k.length → ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) : ℝ :=
  ∏ j : Fin k.length,
    (q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1)) *
      (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j])

/-- Definitional expansion of `generalTaylorTerm`. -/
theorem generalTaylorTerm_def (q a : ℝ) (k : List ℕ) (c : Fin k.length → ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) :
    generalTaylorTerm q a k c m =
      ∏ j : Fin k.length,
        (q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1)) *
          (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) := by
  unfold generalTaylorTerm
  rfl

/-- Generalized $q$-series at parameter `a : ℝ` from the final Remark (`main.tex:574-576`). -/
noncomputable def generalTaylorSeries (q a : ℝ) (k : List ℕ) (c : Fin k.length → ℕ) : ℝ :=
  ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, generalTaylorTerm q a k c m

/-- Definitional expansion of `generalTaylorSeries`. -/
theorem generalTaylorSeries_def (q a : ℝ) (k : List ℕ) (c : Fin k.length → ℕ) :
    generalTaylorSeries q a k c =
      ∑' m : {m : Fin k.length → ℕ // StrictAnti m}, generalTaylorTerm q a k c m := by
  unfold generalTaylorSeries
  rfl

/-- Coefficient of `(x - a) ^ n` in the Taylor expansion of $Z_q(\mathbf{k}; \varnothing; x)$
around $x = a$. -/
noncomputable def taylorCoeff (q a : ℝ) (k : List ℕ) (n : ℕ) : ℝ :=
  ∑ c ∈ compositionFinset k.length n, generalTaylorSeries q a k c

/-- Definitional expansion of `taylorCoeff`. -/
theorem taylorCoeff_def (q a : ℝ) (k : List ℕ) (n : ℕ) :
    taylorCoeff q a k n =
      ∑ c ∈ compositionFinset k.length n, generalTaylorSeries q a k c := by
  unfold taylorCoeff
  rfl

private lemma one_sub_le_one_sub_mul_pow {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - q ≤ 1 - a * q ^ m := by
  have hqm : q ^ m ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
  have haqm : a * q ^ m ≤ 1 * q ^ m := mul_le_mul_of_nonneg_right ha1 (pow_nonneg hq0.le m)
  linarith

/-- Strict positivity of `generalTaylorTerm` for `0 < q < 1` and `a ≤ 1` (in particular
`a ∈ [0, 1]`). -/
theorem generalTaylorTerm_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (k : List ℕ) (c : Fin k.length → ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) :
    0 < generalTaylorTerm q a k c m := by
  rw [generalTaylorTerm_def]
  refine Finset.prod_pos fun j _ ↦ mul_pos ?_ ?_
  · have hden : 0 < 1 - a * q ^ (m.1 j + 1) :=
      (sub_pos.mpr hq1).trans_le (one_sub_le_one_sub_mul_pow hq0 hq1 ha1 (Nat.succ_pos _))
    exact div_pos (pow_pos hq0 _) (pow_pos hden _)
  · exact div_pos (pow_pos hq0 _)
      (pow_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))) _)

/-- Nonnegativity of `generalTaylorTerm` for `0 < q < 1` and `a ≤ 1`. -/
theorem generalTaylorTerm_nonneg {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (k : List ℕ) (c : Fin k.length → ℕ)
    (m : {m : Fin k.length → ℕ // StrictAnti m}) :
    0 ≤ generalTaylorTerm q a k c m :=
  (generalTaylorTerm_pos hq0 hq1 ha1 k c m).le

/-- Summability of `generalTaylorTerm` (`main.tex:574-577`) for every SZ-admissible index
$\mathbf{k}$ (in particular for $k_1 \ge 2, k_2, \dots, k_r \ge 1$), `0 < q < 1`, `a ≤ 1` (in
particular `a ∈ [0, 1]`), and `c : Fin k.length → ℕ`. -/
theorem summable_generalTaylorTerm {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) {k : List ℕ} (hk : IsSZAdmissible k)
    (c : Fin k.length → ℕ) :
    Summable (generalTaylorTerm q a k c) := by
  let C : ℝ := ∏ j : Fin k.length, (1 - q)⁻¹ ^ (c j + 1)
  refine Summable.of_nonneg_of_le (generalTaylorTerm_nonneg hq0 hq1 ha1 k c)
    (fun m ↦ ?_) ((summable_schlesingerZudilinTerm hq0 hq1 hk).mul_left C)
  rw [generalTaylorTerm_def, schlesingerZudilinTerm_def]
  dsimp only [C]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg
    (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg ((sub_pos.mpr hq1).trans_le
      (one_sub_le_one_sub_mul_pow hq0 hq1 ha1 (Nat.succ_pos _))).le _))
    (div_nonneg (pow_nonneg hq0.le _)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _))) fun j _ ↦ ?_
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 1 - q ≤ 1 - a * q ^ (m.1 j + 1) :=
    one_sub_le_one_sub_mul_pow hq0 hq1 ha1 (Nat.succ_pos _)
  have hpow_den : (1 - q) ^ (c j + 1) ≤ (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) :=
    pow_le_pow_left₀ h1q.le hden _
  have hfac : q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) ≤
      (1 - q)⁻¹ ^ (c j + 1) := by
    calc
      q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1)
          ≤ 1 / (1 - q) ^ (c j + 1) :=
        div_le_div₀ zero_le_one (pow_le_one₀ hq0.le hq1.le) (pow_pos h1q _) hpow_den
      _ = (1 - q)⁻¹ ^ (c j + 1) := by rw [one_div, inv_pow]
  have hsz_nn : 0 ≤ q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j] :=
    div_nonneg (pow_nonneg hq0.le _) (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)
  calc
    q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) *
        (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j])
        ≤ (1 - q)⁻¹ ^ (c j + 1) *
            (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) :=
      mul_le_mul_of_nonneg_right hfac hsz_nn

/-- Strict positivity of `generalTaylorSeries` for SZ-admissible `k`, `0 < q < 1`, and
`a ≤ 1` (in particular `a ∈ [0, 1]`). -/
theorem generalTaylorSeries_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) {k : List ℕ} (hk : IsSZAdmissible k)
    (c : Fin k.length → ℕ) :
    0 < generalTaylorSeries q a k c := by
  rw [generalTaylorSeries_def]
  let m₀ := strictAntiWitness k.length
  exact lt_of_lt_of_le (generalTaylorTerm_pos hq0 hq1 ha1 k c m₀)
    ((summable_generalTaylorTerm hq0 hq1 ha1 hk c).le_tsum m₀
      fun m _ ↦ generalTaylorTerm_nonneg hq0 hq1 ha1 k c m)

/-- Nonnegativity of `generalTaylorSeries` for `0 < q < 1` and `a ≤ 1`. -/
theorem generalTaylorSeries_nonneg {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (k : List ℕ) (c : Fin k.length → ℕ) :
    0 ≤ generalTaylorSeries q a k c := by
  rw [generalTaylorSeries_def]
  exact tsum_nonneg fun m ↦ generalTaylorTerm_nonneg hq0 hq1 ha1 k c m

/-- Nonnegativity of `taylorCoeff` for `0 < q < 1` and `a ≤ 1`. -/
theorem taylorCoeff_nonneg {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (k : List ℕ) (n : ℕ) :
    0 ≤ taylorCoeff q a k n := by
  rw [taylorCoeff_def]
  exact Finset.sum_nonneg fun c _ ↦ generalTaylorSeries_nonneg hq0 hq1 ha1 k c

/-- At $a = 1$, `generalTaylorSeries q 1 (k.map (· - 1)) d` agrees with
`bradleyZhaoQMZV q (addIndex k (fun i ↦ d (Fin.cast (List.length_map _).symm i)))`. -/
theorem generalTaylorSeries_one_pred (q : ℝ) {k : List ℕ} (hpos : ∀ c ∈ k, 1 ≤ c)
    (d : Fin (k.map (· - 1)).length → ℕ) :
    generalTaylorSeries q 1 (k.map (· - 1)) d =
      bradleyZhaoQMZV q (addIndex k fun i ↦ d (Fin.cast (List.length_map _).symm i)) := by
  let c : Fin k.length → ℕ := fun i ↦ d (Fin.cast (List.length_map _).symm i)
  have hlen : (k.map (· - 1)).length = (addIndex k c).length := by simp
  let e : {m : Fin (k.map (· - 1)).length → ℕ // StrictAnti m} ≃
      {m : Fin (addIndex k c).length → ℕ // StrictAnti m} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast hlen.symm i),
        fun _ _ hij ↦ m.2 (Fin.cast_strictMono hlen.symm hij)⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast hlen i),
        fun _ _ hij ↦ m.2 (Fin.cast_strictMono hlen hij)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [generalTaylorSeries_def, bradleyZhaoQMZV_def, ← e.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [generalTaylorTerm_def, bradleyZhaoTerm_def]
  symm
  have he_apply : ∀ m i, (e.symm m).1 i = m.1 (Fin.cast hlen i) := fun _ _ ↦ rfl
  refine Fintype.prod_equiv (finCongr hlen).symm
    (fun j : Fin (addIndex k c).length ↦
      q ^ ((m.1 j + 1) * ((addIndex k c)[j] - 1)) / (1 - q ^ (m.1 j + 1)) ^ (addIndex k c)[j])
    (fun i : Fin (k.map (· - 1)).length ↦
      (q ^ (((e.symm m).1 i + 1) * d i) / (1 - 1 * q ^ ((e.symm m).1 i + 1)) ^ (d i + 1)) *
        (q ^ (((e.symm m).1 i + 1) * (k.map (· - 1))[i]) /
          (1 - q ^ ((e.symm m).1 i + 1)) ^ (k.map (· - 1))[i]))
    fun j ↦ ?_
  have hj_lt : (j : ℕ) < k.length := by
    have hlt := j.isLt
    simp only [addIndex_length] at hlt
    exact hlt
  have hkj : 1 ≤ k[(j : ℕ)] := hpos _ (List.getElem_mem hj_lt)
  have hsub : c ⟨(j : ℕ), hj_lt⟩ + (k[(j : ℕ)] - 1) = (addIndex k c)[j] - 1 := by
    simp only [Fin.getElem_fin, addIndex_get k c (j : ℕ) hj_lt]
    omega
  have hadd : c ⟨(j : ℕ), hj_lt⟩ + 1 + (k[(j : ℕ)] - 1) = (addIndex k c)[j] := by
    simp only [Fin.getElem_fin, addIndex_get k c (j : ℕ) hj_lt]
    omega
  have hcast_j : Fin.cast hlen ((finCongr hlen).symm j) = j := Fin.ext rfl
  have hm_eq : (e.symm m).1 ((finCongr hlen).symm j) = m.1 j := by
    rw [he_apply, hcast_j]
  have hd_eq : d ((finCongr hlen).symm j) = c ⟨(j : ℕ), hj_lt⟩ := rfl
  have hk_map_eq : (k.map (· - 1))[(finCongr hlen).symm j] = k[(j : ℕ)] - 1 := by
    simp only [Fin.getElem_fin]
    exact List.getElem_map ..
  rw [hm_eq, hd_eq, hk_map_eq, one_mul, div_mul_div_comm, ← pow_add, ← pow_add, ← Nat.mul_add,
    hsub, hadd]

/-- At $a = 1$, `taylorCoeff q 1 (k.map (· - 1)) n` equals the $q$-Ohno sum
$\sum_{|\mathbf{c}| = n} \zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{c})$. -/
theorem taylorCoeff_one_pred (q : ℝ) {k : List ℕ} (hpos : ∀ c ∈ k, 1 ≤ c) (n : ℕ) :
    taylorCoeff q 1 (k.map (· - 1)) n =
      ∑ c ∈ compositionFinset k.length n, bradleyZhaoQMZV q (addIndex k c) := by
  rw [taylorCoeff_def]
  refine Finset.sum_bijective
    (fun (d : Fin (k.map (· - 1)).length → ℕ) (i : Fin k.length) ↦
      d (Fin.cast (List.length_map _).symm i))
    ⟨?_, ?_⟩ ?_ ?_
  · intro d₁ d₂ h
    ext j
    have h' := congrFun h (Fin.cast (List.length_map _) j)
    simpa using h'
  · intro c
    refine ⟨fun j ↦ c (Fin.cast (List.length_map _) j), ?_⟩
    ext i
    rfl
  · intro d
    simp only [mem_compositionFinset]
    rw [← Fintype.sum_equiv (finCongr (List.length_map _))
      (fun j ↦ d j) (fun i ↦ d (Fin.cast (List.length_map _).symm i)) (fun _ ↦ rfl)]
  · intro d _
    exact generalTaylorSeries_one_pred q hpos d

/-- Geometric series identity (`main.tex:538-542`, `562-564`): for `0 < q < 1`, `a ≤ 1`,
`m ≥ 1`, and `|x - a| ≤ (1 - q) / (2 * q)`,
$$\frac{1}{1 - q^m x} = \sum_{d=0}^\infty \frac{q^{m d}}{(1 - a q^m)^{d + 1}} (x - a)^d,$$
with absolute summability of the series. -/
theorem hasSum_one_sub_pow_mul_inv {q a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (hxa : |x - a| ≤ (1 - q) / (2 * q)) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun d : ℕ ↦ q ^ (m * d) / (1 - a * q ^ m) ^ (d + 1) * (x - a) ^ d)
      (1 - q ^ m * x)⁻¹ ∧
      Summable (fun d : ℕ ↦ ‖q ^ (m * d) / (1 - a * q ^ m) ^ (d + 1) * (x - a) ^ d‖) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden_ge : 1 - q ≤ 1 - a * q ^ m := one_sub_le_one_sub_mul_pow hq0 hq1 ha1 hm
  have hden_pos : 0 < 1 - a * q ^ m := h1q.trans_le hden_ge
  let r : ℝ := q ^ m * (x - a) / (1 - a * q ^ m)
  have hqm_le : q ^ m ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
  have hr_abs : |r| ≤ 1 / 2 := by
    rw [show r = q ^ m * (x - a) / (1 - a * q ^ m) from rfl, abs_div, abs_mul,
      abs_of_nonneg (pow_nonneg hq0.le m), abs_of_pos hden_pos]
    calc
      q ^ m * |x - a| / (1 - a * q ^ m)
          ≤ q * ((1 - q) / (2 * q)) / (1 - q) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul hqm_le hxa (abs_nonneg _) hq0.le) h1q hden_ge
      _ = 1 / 2 := by field_simp [hq0.ne', h1q.ne']
  have hr_lt : |r| < 1 := hr_abs.trans_lt (by norm_num)
  have hgeom : HasSum (fun d : ℕ ↦ r ^ d) (1 - r)⁻¹ := hasSum_geometric_of_abs_lt_one hr_lt
  have hterm_eq : ∀ d : ℕ, (1 - a * q ^ m)⁻¹ * r ^ d =
      q ^ (m * d) / (1 - a * q ^ m) ^ (d + 1) * (x - a) ^ d := fun d ↦ by
    dsimp only [r]
    rw [div_pow, mul_pow, ← pow_mul, pow_succ']
    field_simp [hden_pos.ne']
  have hval_eq : (1 - a * q ^ m)⁻¹ * (1 - r)⁻¹ = (1 - q ^ m * x)⁻¹ := by
    have hmul : (1 - a * q ^ m) * (1 - r) = 1 - q ^ m * x := by
      dsimp only [r]
      field_simp [hden_pos.ne']
      ring
    rw [← mul_inv, hmul]
  have hhas : HasSum (fun d : ℕ ↦ q ^ (m * d) / (1 - a * q ^ m) ^ (d + 1) * (x - a) ^ d)
      (1 - q ^ m * x)⁻¹ := by
    have h1 := hgeom.mul_left (1 - a * q ^ m)⁻¹
    simp_rw [hterm_eq, hval_eq] at h1
    exact h1
  have hnorm_geom : Summable (fun d : ℕ ↦ (1 - q)⁻¹ * (1 / 2 : ℝ) ^ d) :=
    (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left _
  have hnorm : Summable (fun d : ℕ ↦
      ‖q ^ (m * d) / (1 - a * q ^ m) ^ (d + 1) * (x - a) ^ d‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hnorm_geom
    rw [← hterm_eq d, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hden_pos), abs_pow]
    exact mul_le_mul (inv_anti₀ h1q hden_ge) (pow_le_pow_left₀ (abs_nonneg r) hr_abs d)
      (pow_nonneg (abs_nonneg r) d) (inv_nonneg.mpr h1q.le)
  exact ⟨hhas, hnorm⟩

private lemma hasSum_pi_fin_prod :
    ∀ (r : ℕ) (f : Fin r → ℕ → ℝ) (L : Fin r → ℝ),
      (∀ j, HasSum (f j) (L j)) → (∀ j, Summable fun d ↦ ‖f j d‖) →
      HasSum (fun c : Fin r → ℕ ↦ ∏ j, f j (c j)) (∏ j, L j) ∧
        Summable (fun c : Fin r → ℕ ↦ ‖∏ j, f j (c j)‖)
  | 0, f, L, _, _ => by
    refine ⟨?_, ?_⟩
    · have h0 : (fun c : Fin 0 → ℕ ↦ ∏ j : Fin 0, f j (c j)) =
          fun _ ↦ (1 : ℝ) := by ext; simp
      have hL : (∏ j : Fin 0, L j) = 1 := by simp
      rw [h0, hL]
      simp
    · exact (hasSum_fintype _).summable
  | r + 1, f, L, hsum, hnorm => by
    have ih := hasSum_pi_fin_prod r (fun j ↦ f j.succ) (fun j ↦ L j.succ)
      (fun j ↦ hsum j.succ) (fun j ↦ hnorm j.succ)
    let F : (Fin r → ℕ) → ℝ := fun cs ↦ ∏ j : Fin r, f j.succ (cs j)
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℕ)
    have he_eq : ∀ p : ℕ × (Fin r → ℕ),
        (∏ j : Fin (r + 1), f j (e p j)) = f 0 p.1 * F p.2 := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp only [e, F, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have hprod_norm : Summable fun p : ℕ × (Fin r → ℕ) ↦ ‖f 0 p.1 * F p.2‖ :=
      (hnorm 0).mul_norm ih.2
    have hprod_sum : Summable fun p : ℕ × (Fin r → ℕ) ↦ f 0 p.1 * F p.2 :=
      summable_mul_of_summable_norm (hnorm 0) ih.2
    have htsum_eq : ∑' p : ℕ × (Fin r → ℕ), f 0 p.1 * F p.2 = ∏ j : Fin (r + 1), L j := by
      rw [← tsum_mul_tsum_of_summable_norm (hnorm 0) ih.2, (hsum 0).tsum_eq, ih.1.tsum_eq,
        Fin.prod_univ_succ]
    have hhas : HasSum (fun c : Fin (r + 1) → ℕ ↦ ∏ j, f j (c j)) (∏ j, L j) := by
      rw [← e.hasSum_iff]
      dsimp only [Function.comp_def]
      simp_rw [he_eq]
      rw [← htsum_eq]
      exact hprod_sum.hasSum
    have hns : Summable (fun c : Fin (r + 1) → ℕ ↦ ‖∏ j, f j (c j)‖) := by
      rw [← e.summable_iff]
      dsimp only [Function.comp_def]
      simp_rw [he_eq]
      exact hprod_norm
    exact ⟨hhas, hns⟩

private lemma summable_generalTaylor_mul_pow {q a T : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (hT : |T| ≤ (1 - q) / (2 * q))
    {k : List ℕ} (hk : IsSZAdmissible k) :
    Summable fun p : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) ↦
      ‖generalTaylorTerm q a k p.2 p.1 * T ^ (∑ j, p.2 j)‖ := by
  let g1 : {m : Fin k.length → ℕ // StrictAnti m} → ℝ := schlesingerZudilinTerm q k
  let g2 : (Fin k.length → ℕ) → ℝ := fun c ↦ ∏ j : Fin k.length, (1 - q)⁻¹ * (1 / 2 : ℝ) ^ c j
  have hg1_sum : Summable g1 := summable_schlesingerZudilinTerm hq0 hq1 hk
  have hg2_sum : Summable g2 := by
    have h1 : ∀ _ : Fin k.length, HasSum (fun d : ℕ ↦ (1 - q)⁻¹ * (1 / 2 : ℝ) ^ d)
        ((1 - q)⁻¹ * 2) := fun _ ↦ by
      have hg := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
        (1 - q)⁻¹
      have h2eq : (1 - q)⁻¹ * (1 - 1 / 2 : ℝ)⁻¹ = (1 - q)⁻¹ * 2 := by norm_num
      rwa [h2eq] at hg
    have h2 : ∀ _ : Fin k.length, Summable fun d : ℕ ↦ ‖(1 - q)⁻¹ * (1 / 2 : ℝ) ^ d‖ :=
      fun _ ↦ by
        have hpos : ∀ d : ℕ, 0 ≤ (1 - q)⁻¹ * (1 / 2 : ℝ) ^ d := fun d ↦
          mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hq1).le) (by positivity)
        simp_rw [Real.norm_of_nonneg (hpos _)]
        exact (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left _
    exact (hasSum_pi_fin_prod k.length _ _ h1 h2).1.summable
  have hprod_sum : Summable fun p : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) ↦
      g1 p.1 * g2 p.2 :=
    Summable.mul_of_nonneg hg1_sum hg2_sum
      (fun m ↦ (schlesingerZudilinTerm_pos hq0 hq1 k m).le)
      (fun c ↦ Finset.prod_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hq1).le) (by positivity))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod_sum
  rcases p with ⟨m, c⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hterm_nn : 0 ≤ generalTaylorTerm q a k c m := generalTaylorTerm_nonneg hq0 hq1 ha1 k c m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hterm_nn, abs_pow,
    generalTaylorTerm_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  dsimp only [g1, g2]
  rw [schlesingerZudilinTerm_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (mul_nonneg
    (div_nonneg (pow_nonneg hq0.le _) (pow_nonneg (h1q.trans_le
      (one_sub_le_one_sub_mul_pow hq0 hq1 ha1 (Nat.succ_pos _))).le _))
    (div_nonneg (pow_nonneg hq0.le _)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)))
    (pow_nonneg (abs_nonneg T) _)) fun j _ ↦ ?_
  have hden_ge : 1 - q ≤ 1 - a * q ^ (m.1 j + 1) :=
    one_sub_le_one_sub_mul_pow hq0 hq1 ha1 (Nat.succ_pos _)
  have hden_pos : 0 < 1 - a * q ^ (m.1 j + 1) := h1q.trans_le hden_ge
  have hqm : q ^ (m.1 j + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
  have hfac1 : q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) *
      |T| ^ c j ≤ (1 - q)⁻¹ * (1 / 2 : ℝ) ^ c j := by
    have hpow_eq : q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) * |T| ^ c j =
        (1 - a * q ^ (m.1 j + 1))⁻¹ *
          (q ^ (m.1 j + 1) * |T| / (1 - a * q ^ (m.1 j + 1))) ^ c j := by
      rw [div_pow, mul_pow, ← pow_mul, pow_succ']
      field_simp [hden_pos.ne']
    have hbase : q ^ (m.1 j + 1) * |T| / (1 - a * q ^ (m.1 j + 1)) ≤ 1 / 2 := by
      calc
        q ^ (m.1 j + 1) * |T| / (1 - a * q ^ (m.1 j + 1))
            ≤ q * ((1 - q) / (2 * q)) / (1 - q) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hqm hT (abs_nonneg _) hq0.le) h1q hden_ge
        _ = 1 / 2 := by field_simp [hq0.ne', h1q.ne']
    have hbase_nn : 0 ≤ q ^ (m.1 j + 1) * |T| / (1 - a * q ^ (m.1 j + 1)) :=
      div_nonneg (mul_nonneg (pow_nonneg hq0.le _) (abs_nonneg _)) hden_pos.le
    rw [hpow_eq]
    exact mul_le_mul (inv_anti₀ h1q hden_ge) (pow_le_pow_left₀ hbase_nn hbase _)
      (pow_nonneg hbase_nn _) (inv_nonneg.mpr h1q.le)
  have hsz_nn : 0 ≤ q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j] :=
    div_nonneg (pow_nonneg hq0.le _) (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)
  calc
    q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) *
        (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) * |T| ^ c j
        = (q ^ ((m.1 j + 1) * c j) / (1 - a * q ^ (m.1 j + 1)) ^ (c j + 1) * |T| ^ c j) *
            (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) := by ring
    _ ≤ ((1 - q)⁻¹ * (1 / 2 : ℝ) ^ c j) *
          (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) :=
      mul_le_mul_of_nonneg_right hfac1 hsz_nn
    _ = (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) *
          ((1 - q)⁻¹ * (1 / 2 : ℝ) ^ c j) := by ring

private lemma tsum_pi_eq_tsum_compositionFinset {r : ℕ} {g : (Fin r → ℕ) → ℝ}
    (hg : Summable g) :
    ∑' c : Fin r → ℕ, g c = ∑' n : ℕ, ∑ c ∈ compositionFinset r n, g c := by
  let fiber : (Fin r → ℕ) → ℕ := fun c ↦ ∑ j, c j
  let e := Equiv.sigmaFiberEquiv fiber
  have hg_sig : Summable fun p : Σ n : ℕ, {c : Fin r → ℕ // fiber c = n} ↦ g p.2.1 :=
    e.summable_iff.mpr hg
  rw [← e.tsum_eq]
  have he_fun : (fun p : Σ n : ℕ, {c : Fin r → ℕ // fiber c = n} ↦ g (e p)) =
      fun p ↦ g p.2.1 := rfl
  rw [he_fun, hg_sig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  let esub : {c : Fin r → ℕ // fiber c = n} ≃ {c : Fin r → ℕ // c ∈ compositionFinset r n} :=
    Equiv.subtypeEquivRight fun c ↦ (mem_compositionFinset r n c).symm
  rw [← esub.symm.tsum_eq]
  exact Finset.tsum_subtype (compositionFinset r n) g

/-- Summability of `fun n ↦ ‖taylorCoeff q a k n‖ * ((1 - q) / (2 * q)) ^ n` for any
`0 < q < 1`, `a ≤ 1`, and SZ-admissible `k`. -/
theorem summable_taylorCoeff_mul_pow {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) {k : List ℕ} (hk : IsSZAdmissible k) :
    Summable (fun n : ℕ ↦ ‖taylorCoeff q a k n‖ * ((1 - q) / (2 * q)) ^ n) := by
  let δ₀ : ℝ := (1 - q) / (2 * q)
  have hδ₀_nn : 0 ≤ δ₀ := div_nonneg (sub_pos.mpr hq1).le (by positivity)
  have hnorm_sum := summable_generalTaylor_mul_pow hq0 hq1 ha1
    (by rw [abs_of_nonneg hδ₀_nn]) hk
  have hjoint : Summable fun p : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) ↦
      generalTaylorTerm q a k p.2 p.1 * δ₀ ^ (∑ j, p.2 j) := hnorm_sum.of_norm
  have hby_c : Summable fun c : Fin k.length → ℕ ↦
      generalTaylorSeries q a k c * δ₀ ^ (∑ j, c j) := by
    have h1 := hjoint.prod_symm.prod
    refine h1.congr fun c ↦ ?_
    dsimp only [Function.uncurry, Prod.swap]
    rw [generalTaylorSeries_def, tsum_mul_right]
  let fiber : (Fin k.length → ℕ) → ℕ := fun c ↦ ∑ j, c j
  have hsig : Summable fun p : Σ n : ℕ, {c : Fin k.length → ℕ // fiber c = n} ↦
      generalTaylorSeries q a k p.2.1 * δ₀ ^ fiber p.2.1 :=
    (Equiv.sigmaFiberEquiv fiber).summable_iff.mpr hby_c
  have hsum_n : Summable fun n : ℕ ↦
      ∑' c : {c : Fin k.length → ℕ // fiber c = n},
        generalTaylorSeries q a k c.1 * δ₀ ^ fiber c.1 := hsig.sigma
  refine hsum_n.congr fun n ↦ ?_
  let esub : {c : Fin k.length → ℕ // fiber c = n} ≃
      {c : Fin k.length → ℕ // c ∈ compositionFinset k.length n} :=
    Equiv.subtypeEquivRight fun c ↦ (mem_compositionFinset k.length n c).symm
  rw [← esub.symm.tsum_eq]
  change (∑' c : {c : Fin k.length → ℕ // c ∈ compositionFinset k.length n},
      generalTaylorSeries q a k c.1 * δ₀ ^ fiber c.1) =
    ‖taylorCoeff q a k n‖ * ((1 - q) / (2 * q)) ^ n
  have hsub_eq : (∑' c : {c : Fin k.length → ℕ // c ∈ compositionFinset k.length n},
      generalTaylorSeries q a k c.1 * δ₀ ^ fiber c.1) =
      (∑' c : {c : Fin k.length → ℕ // c ∈ compositionFinset k.length n},
        generalTaylorSeries q a k c.1 * δ₀ ^ n) := by
    refine tsum_congr fun c ↦ ?_
    have hc : fiber c.1 = n := (mem_compositionFinset k.length n c.1).mp c.2
    rw [hc]
  rw [hsub_eq, Finset.tsum_subtype (compositionFinset k.length n)
    (fun c ↦ generalTaylorSeries q a k c * δ₀ ^ n), ← Finset.sum_mul, ← taylorCoeff_def,
    Real.norm_of_nonneg (taylorCoeff_nonneg hq0 hq1 ha1 k n)]

/-- **General-$a$ Taylor expansion** (`main.tex:561-579`, and at $a = 1$ `main.tex:546-553`):
for `0 < q < 1`, `a ≤ 1` (in particular `a ∈ [0, 1]`), `|x| < 1`, `|x - a| ≤ (1 - q) / (2 * q)`,
and SZ-admissible `k`,
$$Z_q(\mathbf{k}; \varnothing; x) = \sum_{n=0}^\infty \mathrm{taylorCoeff}(q, a, \mathbf{k}, n)
  (x - a)^n.$$ -/
theorem connectedSum_taylor_at {q a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha1 : a ≤ 1) (hx : |x| < 1) (hxa : |x - a| ≤ (1 - q) / (2 * q))
    {k : List ℕ} (hk : IsSZAdmissible k) :
    connectedSum q k [] x = ∑' n : ℕ, taylorCoeff q a k n * (x - a) ^ n := by
  let G : {m : Fin k.length → ℕ // StrictAnti m} → (Fin k.length → ℕ) → ℝ :=
    fun m c ↦ generalTaylorTerm q a k c m * (x - a) ^ (∑ j, c j)
  have hjoint_norm := summable_generalTaylor_mul_pow hq0 hq1 ha1 hxa hk
  have hjoint : Summable (Function.uncurry G) := hjoint_norm.of_norm
  have hcomm : (∑' m, ∑' c, G m c) = ∑' c, ∑' m, G m c := hjoint.tsum_comm.symm
  have hlhs : (∑' m, ∑' c, G m c) = connectedSum q k [] x := by
    rw [connectedSum_def]
    dsimp only [List.length_nil]
    rw [← (strictAntiProdZeroEquiv k.length).symm.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    let f : Fin k.length → ℕ → ℝ := fun j d ↦
      (q ^ ((m.1 j + 1) * d) / (1 - a * q ^ (m.1 j + 1)) ^ (d + 1) * (x - a) ^ d) *
        (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j])
    let L : Fin k.length → ℝ := fun j ↦
      q ^ ((m.1 j + 1) * k[j]) / ((1 - q ^ (m.1 j + 1) * x) * (1 - q ^ (m.1 j + 1)) ^ k[j])
    have hf_sum : ∀ j : Fin k.length, HasSum (f j) (L j) := fun j ↦ by
      have hgeom :=
        (hasSum_one_sub_pow_mul_inv hq0 hq1 ha1 hxa (m := m.1 j + 1) (Nat.succ_pos _)).1
      have hmul := hgeom.mul_right (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j])
      have hL_eq : (1 - q ^ (m.1 j + 1) * x)⁻¹ *
          (q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]) = L j := by
        dsimp only [L]
        rw [inv_mul_eq_div, div_div, mul_comm ((1 - q ^ (m.1 j + 1)) ^ k[j])]
      rwa [hL_eq] at hmul
    have hf_norm : ∀ j : Fin k.length, Summable fun d ↦ ‖f j d‖ := fun j ↦ by
      have hnorm :=
        (hasSum_one_sub_pow_mul_inv hq0 hq1 ha1 hxa (m := m.1 j + 1) (Nat.succ_pos _)).2
      have hmul := hnorm.mul_right ‖q ^ ((m.1 j + 1) * k[j]) / (1 - q ^ (m.1 j + 1)) ^ k[j]‖
      refine hmul.congr fun d ↦ ?_
      dsimp only [f]
      rw [norm_mul (q ^ ((m.1 j + 1) * d) / (1 - a * q ^ (m.1 j + 1)) ^ (d + 1) * (x - a) ^ d)]
    have hprod := (hasSum_pi_fin_prod k.length f L hf_sum hf_norm).1.tsum_eq
    have hG_eq : ∀ c : Fin k.length → ℕ, G m c = ∏ j : Fin k.length, f j (c j) := fun c ↦ by
      dsimp only [G, f]
      rw [generalTaylorTerm_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hG_eq]
    rw [hprod, strictAntiProdZeroEquiv_symm_apply, connectedSumTerm_nil_right hq0 hq1 hx k m _]
  have hby_c : Summable fun c : Fin k.length → ℕ ↦
      generalTaylorSeries q a k c * (x - a) ^ (∑ j, c j) := by
    refine hjoint.prod_symm.prod.congr fun c ↦ ?_
    dsimp only [Function.uncurry, Prod.swap, G]
    rw [generalTaylorSeries_def, tsum_mul_right]
  have hrhs : (∑' c, ∑' m, G m c) = ∑' n : ℕ, taylorCoeff q a k n * (x - a) ^ n := by
    have h1 : (∑' c, ∑' m, G m c) = ∑' c, generalTaylorSeries q a k c * (x - a) ^ (∑ j, c j) :=
      tsum_congr fun c ↦ by rw [generalTaylorSeries_def, tsum_mul_right]
    rw [h1, tsum_pi_eq_tsum_compositionFinset hby_c]
    refine tsum_congr fun n ↦ ?_
    rw [taylorCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(mem_compositionFinset k.length n c).mp hc]
  exact (hlhs.symm.trans hcomm).trans hrhs

/-- Remark specialization (`main.tex:572-579`): at $a = 1$, for any $\mathbf{k}$ and
$\mathbf{c} \in \mathbb{N}_0^r$, `generalTaylorSeries` agrees with
$\zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{1} + \mathbf{c})$. -/
theorem generalTaylorSeries_one {q : ℝ} (k : List ℕ) (c : Fin k.length → ℕ) :
    generalTaylorSeries q 1 k c =
      bradleyZhaoQMZV q (addIndex (k.map (· + 1)) (c ∘ Fin.cast (List.length_map _))) := by
  let k1 := k.map (· + 1)
  let c1 : Fin k1.length → ℕ := c ∘ Fin.cast (List.length_map _)
  have hlen : k.length = (addIndex k1 c1).length := by simp [k1]
  let e : {m : Fin k.length → ℕ // StrictAnti m} ≃
      {m : Fin (addIndex k1 c1).length → ℕ // StrictAnti m} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast hlen.symm i),
        fun _ _ hij ↦ m.2 (Fin.cast_strictMono hlen.symm hij)⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast hlen i),
        fun _ _ hij ↦ m.2 (Fin.cast_strictMono hlen hij)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [generalTaylorSeries_def, bradleyZhaoQMZV_def, ← e.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [generalTaylorTerm_def, bradleyZhaoTerm_def]
  symm
  have he_apply : ∀ m i, (e.symm m).1 i = m.1 (Fin.cast hlen i) := fun _ _ ↦ rfl
  refine Fintype.prod_equiv (finCongr hlen).symm
    (fun j : Fin (addIndex k1 c1).length ↦
      q ^ ((m.1 j + 1) * ((addIndex k1 c1)[j] - 1)) /
        (1 - q ^ (m.1 j + 1)) ^ (addIndex k1 c1)[j])
    (fun i : Fin k.length ↦
      (q ^ (((e.symm m).1 i + 1) * c i) / (1 - 1 * q ^ ((e.symm m).1 i + 1)) ^ (c i + 1)) *
        (q ^ (((e.symm m).1 i + 1) * k[i]) / (1 - q ^ ((e.symm m).1 i + 1)) ^ k[i]))
    fun j ↦ ?_
  have hj_lt : (j : ℕ) < k.length := by
    have hlt := j.isLt
    simp only [addIndex_length, List.length_map, k1] at hlt
    exact hlt
  have hj_lt1 : (j : ℕ) < k1.length := by simpa [k1] using hj_lt
  have hcast_j : Fin.cast hlen ((finCongr hlen).symm j) = j := Fin.ext rfl
  have hm_eq : (e.symm m).1 ((finCongr hlen).symm j) = m.1 j := by rw [he_apply, hcast_j]
  have hc_eq : c ((finCongr hlen).symm j) = c1 ⟨(j : ℕ), hj_lt1⟩ := rfl
  have hk1_eq : k1[(j : ℕ)] = k[(j : ℕ)] + 1 := by simp [k1]
  have hsub : c1 ⟨(j : ℕ), hj_lt1⟩ + k[(j : ℕ)] = (addIndex k1 c1)[j] - 1 := by
    simp only [Fin.getElem_fin, addIndex_get k1 c1 (j : ℕ) hj_lt1, hk1_eq]
    omega
  have hadd : c1 ⟨(j : ℕ), hj_lt1⟩ + 1 + k[(j : ℕ)] = (addIndex k1 c1)[j] := by
    simp only [Fin.getElem_fin, addIndex_get k1 c1 (j : ℕ) hj_lt1, hk1_eq]
    omega
  rw [hm_eq, hc_eq, one_mul, div_mul_div_comm, ← pow_add, ← pow_add, ← Nat.mul_add,
    ← hsub, ← hadd]
  rfl

end Papers.arxiv_2111_00058
