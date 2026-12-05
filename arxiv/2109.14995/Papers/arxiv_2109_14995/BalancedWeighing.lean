module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14995.Defs
public import Papers.arxiv_2109_14995.Prelims
public import Papers.arxiv_2109_14995.KPSFamily

/-!
# Ternary Codes from Balanced Weighing Matrices

This module formalizes Section 4 of `arXiv:2109.14995` on equidistant and optimal constant-weight
ternary codes obtained from balanced weighing matrices `BW(v, k, l)` and their derived parts:

* Lemma `\ref{d}` (`balancedWeighing_code_distances`): every pair of distinct rows of `BW(v, k, l)`
  has constant ternary Hamming distance `(4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))`
  (`= 2 * k - 3 * (l / 2)`), and every pair of distinct rows of `|W|` has constant binary
  Hamming distance `2 * (k - k * (k - 1) / (v - 1))` (`= 2 * (k - l)`).
* Theorem `\ref{derived}` (`balancedWeighing_derived_code`,
  `maxHammingConstWeightCodeCard_balancedWeighing_derived`): the derived matrix of `BW(v, k, l)`
  achieves `A_3(v - 1, d, k - 1) = k`.
* Corollary `\ref{cor2}` (`maxHammingConstWeightCodeCard_kps_derived`):
  `A_3(18 * ((9 ^ (m + 1) - 1) / 8), 12 * 9 ^ m, 9 ^ (m + 1) - 1) = 9 ^ (m + 1)` for all `m : ℕ`,
  proved unconditionally from the KPS construction in `KPSFamily.lean`.
* Theorem `\ref{last}` (`balancedWeighing_code_bounds`, `balancedWeighing_johnson_upper`):
  whenever `v > (3 * k - 1) / 2`, `v ≤ A_3(v, d, k) < 2 * v`.
* Remark (`main.tex:417-420`) (`bw_19_9_4_derived_optimal`,
  `maxHammingConstWeightCodeCard_19_12_9_bounds`): `A_3(18, 12, 8) = 9` and
  `19 ≤ A_3(19, 12, 9) ≤ 30 < 38`.

## Main declarations

* `balancedWeighing_code_distances`
* `balancedWeighing_derived_code`, `maxHammingConstWeightCodeCard_balancedWeighing_derived`
* `maxHammingConstWeightCodeCard_kps_derived`
* `balancedWeighing_johnson_upper`, `balancedWeighing_code_bounds`
* `bw_19_9_4_derived_optimal`, `maxHammingConstWeightCodeCard_19_12_9_bounds`

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Lemma `\ref{d}` (`main.tex:368-378`): `balancedWeighing_code_distances`.
  * Theorem `\ref{derived}` (`main.tex:391-402`): `balancedWeighing_derived_code`,
    `maxHammingConstWeightCodeCard_balancedWeighing_derived`.
  * Corollary `\ref{cor2}` (`main.tex:404-406`): `maxHammingConstWeightCodeCard_kps_derived`.
  * Theorem `\ref{last}` (`main.tex:408-416`): `balancedWeighing_johnson_upper`,
    `balancedWeighing_code_bounds`.
  * Remark (`main.tex:417-420`): `bw_19_9_4_derived_optimal`,
    `maxHammingConstWeightCodeCard_19_12_9_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section ParameterIdentities

/-- In a balanced weighing matrix `BW(v, k, l)`, `v - 1` divides `k * (k - 1)` with quotient
`l`. -/
theorem IsBalancedWeighingMatrix.sub_one_dvd {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    v - 1 ∣ k * (k - 1) ∧ k * (k - 1) / (v - 1) = l := by
  have hv1 : 0 < v - 1 := by have := hW.two_le_order; omega
  have hmul : l * (v - 1) = k * (k - 1) := hW.lambda_mul_sub_one_eq
  refine ⟨⟨l, by rw [← hmul, mul_comm]⟩, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hv1]

/-- In a balanced weighing matrix `BW(v, k, l)`, `2 * (v - 1)` divides
`4 * k * (v - 1) - 3 * k * (k - 1)` with quotient `2 * k - 3 * (l / 2)`. -/
theorem IsBalancedWeighingMatrix.two_mul_sub_one_dvd {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    2 * (v - 1) ∣ 4 * k * (v - 1) - 3 * k * (k - 1) ∧
    (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1)) = 2 * k - 3 * (l / 2) := by
  have hv1 : 0 < v - 1 := by have := hW.two_le_order; omega
  have hmul : l * (v - 1) = k * (k - 1) := hW.lambda_mul_sub_one_eq
  have hev : 2 ∣ l := hW.even_lambda.two_dvd
  obtain ⟨r, rfl⟩ := hev
  have hlk : 2 * r < k := hW.lambda_lt_weight
  have hk1 : 1 ≤ k := by have := hW.two_le_weight; omega
  have hv1' : 1 ≤ v := by have := hW.two_le_order; omega
  have hkv : k < v := hW.lt_order
  have hsub : 4 * k * (v - 1) - 3 * k * (k - 1) = 2 * (v - 1) * (2 * k - 3 * r) := by
    have hmul_z : (2 * (r : ℤ)) * ((v : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) := by
      zify [hk1, hv1'] at hmul
      exact hmul
    zify [show 3 * k * (k - 1) ≤ 4 * k * (v - 1) by nlinarith,
      show 3 * r ≤ 2 * k by omega, hk1, hv1']
    linear_combination 3 * hmul_z
  refine ⟨⟨2 * k - 3 * r, hsub⟩, ?_⟩
  rw [hsub, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by decide)]

/-- The ternary Hamming distance parameter `(4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))`
of a balanced weighing matrix `BW(v, k, l)` is strictly positive. -/
theorem IsBalancedWeighingMatrix.ternaryDist_pos {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    0 < (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1)) := by
  rw [hW.two_mul_sub_one_dvd.2]
  have hlk := hW.lambda_lt_weight
  have hk2 := hW.two_le_weight
  omega

end ParameterIdentities

section BalancedWeighingDistances

/-- For a balanced weighing matrix `BW(v, k, l)`, the rows of `W` form an equidistant ternary
code of length `v`, cardinality `v`, constant weight `k`, and constant Hamming distance
`d3 = (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))` (`= 2 * k - 3 * (l / 2)`), while the
rows of `|W|` form an equidistant binary code of constant distance
`d2 = 2 * (k - k * (k - 1) / (v - 1))` (`= 2 * (k - l)`). -/
theorem balancedWeighing_code_distances {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    let d3 := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
    let d2 := 2 * (k - k * (k - 1) / (v - 1))
    d3 = 2 * k - 3 * (l / 2) ∧
    d2 = 2 * (k - l) ∧
    (matrixRowCode W).card = v ∧
    (∀ c ∈ matrixRowCode W, hammingNorm c = k) ∧
    (∀ x ∈ matrixRowCode W, ∀ y ∈ matrixRowCode W, x ≠ y → hammingDist x y = d3) ∧
    (∀ i j : Fin v, i ≠ j → hammingDist (fun t ↦ |W i t|) (fun t ↦ |W j t|) = d2) ∧
    (matrixRowCode W : Set (Fin v → Fin 3)).hammingMinDist = d3 := by
  intro d3 d2
  have h01 := hW.isWeighingMatrix.zeroOneNegOne
  have hd3_eq : d3 = 2 * k - 3 * (l / 2) := hW.two_mul_sub_one_dvd.2
  have hd2_eq : d2 = 2 * (k - l) := by simp only [d2, hW.sub_one_dvd.2]
  have hrow_dist : ∀ {i j : Fin v}, i ≠ j → hammingDist (W i) (W j) = d3 := by
    intro i j hij
    have hid := two_mul_hammingDist_of_dotProduct_zero (h01.row i) (h01.row j)
      (hW.isWeighingMatrix.row_dotProduct_ne hij)
    rw [hW.isWeighingMatrix.row_hammingNorm_eq i, hW.isWeighingMatrix.row_hammingNorm_eq j,
      hW.commonSupport_eq hij] at hid
    obtain ⟨r, hr⟩ := hW.even_lambda.two_dvd
    have hlk : l < k := hW.lambda_lt_weight
    rw [hd3_eq, hr, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hbin_dist : ∀ i j : Fin v, i ≠ j →
      hammingDist (fun t ↦ |W i t|) (fun t ↦ |W j t|) = d2 := by
    intro i j hij
    rw [hammingDist_abs_eq (h01.row i) (h01.row j), hW.isWeighingMatrix.row_hammingNorm_eq i,
      hW.isWeighingMatrix.row_hammingNorm_eq j, hW.commonSupport_eq hij, hd2_eq]
    have hlk := hW.lambda_lt_weight
    omega
  have hd3_pos : 0 < d3 := hW.ternaryDist_pos
  have hinj : Function.Injective (fun i : Fin v ↦ toFin3 ∘ W i) := by
    intro i j hij
    by_contra hne
    have h0 : hammingDist (toFin3 ∘ W i) (toFin3 ∘ W j) = 0 := by
      rw [show toFin3 ∘ W i = toFin3 ∘ W j from hij, hammingDist_self]
    rw [hammingDist_toFin3_comp (h01.row i) (h01.row j), hrow_dist hne] at h0
    omega
  have hcard : (matrixRowCode W).card = v := by
    classical
    rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have hwt : ∀ c ∈ matrixRowCode W, hammingNorm c = k := by
    intro c hc
    rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
    rw [hammingNorm_toFin3_comp (h01.row i)]
    exact hW.isWeighingMatrix.row_hammingNorm_eq i
  have hpair : ∀ x ∈ matrixRowCode W, ∀ y ∈ matrixRowCode W, x ≠ y → hammingDist x y = d3 := by
    intro x hx y hy hxy
    rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
    rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    rw [hammingDist_toFin3_comp (h01.row i) (h01.row j)]
    exact hrow_dist hij
  refine ⟨hd3_eq, hd2_eq, hcard, hwt, hpair, hbin_dist, ?_⟩
  have hv2 : 2 ≤ v := hW.two_le_order
  have hnt : (matrixRowCode W : Set (Fin v → Fin 3)).Nontrivial :=
    ⟨toFin3 ∘ W ⟨0, by omega⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨0, by omega⟩, rfl⟩),
      toFin3 ∘ W ⟨1, hv2⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨1, hv2⟩, rfl⟩),
      hinj.ne (by simp [Fin.ext_iff])⟩
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  have hxy_d : hammingDist x y = d3 :=
    hpair x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  rw [← hmin, hxy_d]

end BalancedWeighingDistances

section BalancedWeighingDerived

/-- The derived part of a normalized balanced weighing matrix `BW(v, k, l)` yields a `(v - 1, k, d)`
equidistant ternary code of constant weight `k - 1`, where
`d = (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))`. -/
theorem balancedWeighing_derived_code {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    ∃ (σ : Equiv.Perm (Fin v)) (s : Fin v → ℤ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      IsNormalForm k (Matrix.of fun i j ↦ s i * W (σ i) j) ∧
        let D : Matrix (Fin k) (Fin (v - 1)) ℤ :=
          normalFormDerived hW.lt_order.le (Matrix.of fun i j ↦ s i * W (σ i) j)
        let d := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
        (matrixRowCode D).card = k ∧
        (∀ c ∈ matrixRowCode D, hammingNorm c = k - 1) ∧
        (∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y → hammingDist x y = d) ∧
        (matrixRowCode D : Set (Fin (v - 1) → Fin 3)).hammingMinDist = d := by
  have hv1 : 1 ≤ v := by have := hW.two_le_order; omega
  obtain ⟨σ, s, hs, hnf⟩ := exists_normalForm_of_isWeighingMatrix hv1 hW.isWeighingMatrix
  let W' : Matrix (Fin v) (Fin v) ℤ := Matrix.of fun i j ↦ s i * W (σ i) j
  have hW'_weigh : IsWeighingMatrix W' k := ((isNormalForm_def k W').mp hnf).1
  have hcol0 := ((isNormalForm_def k W').mp hnf).2.choose_spec
  have hW' : IsBalancedWeighingMatrix v k l W' := hW.perm_negRows σ hs hW'_weigh
  let D : Matrix (Fin k) (Fin (v - 1)) ℤ := normalFormDerived hW.lt_order.le W'
  let d := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
  have hD01 : IsZeroOneNegOneMatrix D := normalFormDerived_zeroOneNegOne hW.lt_order.le hnf
  have hD_mul := normalFormDerived_mul_transpose hW.lt_order.le hnf
  have hkv : k ≤ v := hW.lt_order.le
  have hrow_dist : ∀ {i₁ i₂ : Fin k}, i₁ ≠ i₂ → hammingDist (D i₁) (D i₂) = d := by
    intro i₁ i₂ hne
    have hdot : D i₁ ⬝ᵥ D i₂ = -1 := by
      have h := congrFun (congrFun hD_mul i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.of_apply, zero_sub] at h
      exact h
    let r₁ : Fin v := ⟨v - k + i₁.val, by omega⟩
    let r₂ : Fin v := ⟨v - k + i₂.val, by omega⟩
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [r₁, r₂] at hv; omega))
    have hcomm_W' : commonSupport (W' r₁) (W' r₂) = l := hW'.commonSupport_eq hr_ne
    have hcol0_1 : W' r₁ ⟨0, hv1⟩ = 1 := by
      rw [hcol0 r₁]; simp [r₁, show ¬ (v - k + i₁.val < v - k) by omega]
    have hcol0_2 : W' r₂ ⟨0, hv1⟩ = 1 := by
      rw [hcol0 r₂]; simp [r₂, show ¬ (v - k + i₂.val < v - k) by omega]
    have hcomm_split : commonSupport (W' r₁) (W' r₂) = 1 + commonSupport (D i₁) (D i₂) := by
      rw [commonSupport_def, commonSupport_def, Finset.card_filter, Finset.card_filter]
      let e : Fin (1 + (v - 1)) ≃ Fin v := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_one]
      have he0 : e (Fin.castAdd (v - 1) 0) = ⟨0, hv1⟩ := Fin.ext rfl
      have hzero : (if W' r₁ (e (Fin.castAdd (v - 1) 0)) ≠ 0 ∧
          W' r₂ (e (Fin.castAdd (v - 1) 0)) ≠ 0 then 1 else 0) = 1 := by
        rw [he0, hcol0_1, hcol0_2]; simp
      rw [hzero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hej : e (Fin.natAdd 1 j) = ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
        ext; simp [e]; omega
      simp only [D, normalFormDerived_apply, hej, r₁, r₂]
    have hcomm_D : commonSupport (D i₁) (D i₂) = l - 1 := by omega
    have hid := two_mul_hammingDist_eq (hD01.row i₁) (hD01.row i₂)
    change 2 * (hammingDist (D i₁) (D i₂) : ℤ) =
      2 * (hammingNorm (D i₁) : ℤ) + 2 * (hammingNorm (D i₂) : ℤ) -
        3 * (commonSupport (D i₁) (D i₂) : ℤ) - D i₁ ⬝ᵥ D i₂ at hid
    have hw₁ := normalFormDerived_row_hammingNorm hW.lt_order.le hnf i₁
    have hw₂ := normalFormDerived_row_hammingNorm hW.lt_order.le hnf i₂
    have hk1 : 1 ≤ k := by have := hW.two_le_weight; omega
    have hl1 : 1 ≤ l := hW.lambda_pos
    rw [hw₁, hw₂, hcomm_D, hdot, Int.ofNat_sub hk1, Int.ofNat_sub hl1] at hid
    obtain ⟨r, hr⟩ := hW.even_lambda.two_dvd
    have hd_eq : d = 2 * k - 3 * (l / 2) := hW.two_mul_sub_one_dvd.2
    rw [hd_eq, hr, Nat.mul_div_cancel_left _ (by decide)]
    have hlk := hW.lambda_lt_weight
    omega
  have hd_pos : 0 < d := hW.ternaryDist_pos
  have hinj : Function.Injective (fun i : Fin k ↦ toFin3 ∘ D i) := by
    intro i₁ i₂ heq
    by_contra hne
    have h0 : hammingDist (toFin3 ∘ D i₁) (toFin3 ∘ D i₂) = 0 := by
      rw [show toFin3 ∘ D i₁ = toFin3 ∘ D i₂ from heq, hammingDist_self]
    rw [hammingDist_toFin3_comp (hD01.row i₁) (hD01.row i₂), hrow_dist hne] at h0
    omega
  have hcard : (matrixRowCode D).card = k := by
    classical
    rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  have hwt : ∀ c ∈ matrixRowCode D, hammingNorm c = k - 1 := by
    intro c hc
    rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
    rw [hammingNorm_toFin3_comp (hD01.row i)]
    exact normalFormDerived_row_hammingNorm hW.lt_order.le hnf i
  have hpair : ∀ x ∈ matrixRowCode D, ∀ y ∈ matrixRowCode D, x ≠ y → hammingDist x y = d := by
    intro x hx y hy hxy
    rcases mem_matrixRowCode_iff.mp hx with ⟨i₁, rfl⟩
    rcases mem_matrixRowCode_iff.mp hy with ⟨i₂, rfl⟩
    have hne : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
    rw [hammingDist_toFin3_comp (hD01.row i₁) (hD01.row i₂)]
    exact hrow_dist hne
  have hk2 := hW.two_le_weight
  have hnt : (matrixRowCode D : Set (Fin (v - 1) → Fin 3)).Nontrivial :=
    ⟨toFin3 ∘ D ⟨0, by omega⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨0, by omega⟩, rfl⟩),
      toFin3 ∘ D ⟨1, hk2⟩, Finset.mem_coe.mpr (mem_matrixRowCode_iff.mpr ⟨⟨1, hk2⟩, rfl⟩),
      hinj.ne (by simp [Fin.ext_iff])⟩
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  have hxy_d : hammingDist x y = d :=
    hpair x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  exact ⟨σ, s, hs, hnf, hcard, hwt, hpair, by rw [← hmin, hxy_d]⟩

/-- If `(v, k, l)` are the parameters of a balanced weighing matrix `BW(v, k, l)`, then for
`d = (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))`,
`A_3(v - 1, d, k - 1) = k`. -/
theorem maxHammingConstWeightCodeCard_balancedWeighing_derived {v k l : ℕ}
    {W : Matrix (Fin v) (Fin v) ℤ} (hW : IsBalancedWeighingMatrix v k l W) :
    let d := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
    TauCeti.maxHammingConstWeightCodeCard 3 (v - 1) d (k - 1) = k := by
  intro d
  obtain ⟨σ, s, -, _hnf, hcard, hwt, hpair, -⟩ := balancedWeighing_derived_code hW
  let D : Matrix (Fin k) (Fin (v - 1)) ℤ :=
    normalFormDerived hW.lt_order.le (Matrix.of fun i j ↦ s i * W (σ i) j)
  have hle_lower : k ≤ TauCeti.maxHammingConstWeightCodeCard 3 (v - 1) d (k - 1) := by
    calc k = (matrixRowCode D).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 (v - 1) d (k - 1) :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt
          (fun x hx y hy hxy ↦ (hpair x hx y hy hxy).ge)
          (Fintype.card_fin (v - 1)) (Fintype.card_fin 3)
  have hk2 := hW.two_le_weight
  have hv2 := hW.two_le_order
  have hkv := hW.lt_order
  have hmul_eq : 2 * (v - 1) * d = 4 * k * (v - 1) - 3 * k * (k - 1) :=
    Nat.mul_div_cancel' hW.two_mul_sub_one_dvd.1
  have hmul_eq_z : 2 * ((v - 1 : ℕ) : ℤ) * d =
      4 * (k : ℤ) * (v - 1 : ℕ) - 3 * k * (k - 1 : ℕ) := by
    have hle_le : 3 * k * (k - 1) ≤ 4 * k * (v - 1) := by
      have : k - 1 ≤ v - 1 := by omega
      nlinarith
    exact_mod_cast hmul_eq
  have hden_eq : 3 * ((k - 1 : ℕ) : ℤ) ^ 2 - 4 * ((v - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
      2 * ((v - 1 : ℕ) : ℤ) * d = 4 * ((v - 1 : ℕ) : ℤ) - 3 * ((k - 1 : ℕ) : ℤ) := by
    rw [hmul_eq_z, Int.ofNat_sub (by omega : 1 ≤ v), Int.ofNat_sub (by omega : 1 ≤ k)]
    ring
  have hden_pos : (0 : ℤ) < 3 * ((k - 1 : ℕ) : ℤ) ^ 2 -
      4 * ((v - 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) + 2 * ((v - 1 : ℕ) : ℤ) * d := by
    rw [hden_eq]; omega
  have hmul := restricted_johnson_bound_ternary_mul (n := v - 1) (d := d) (w := k - 1) hden_pos
  have hrhs_eq : 2 * ((v - 1 : ℕ) : ℤ) * d =
      (4 * ((v - 1 : ℕ) : ℤ) - 3 * ((k - 1 : ℕ) : ℤ)) * k := by
    rw [hmul_eq_z, Int.ofNat_sub (by omega : 1 ≤ v), Int.ofNat_sub (by omega : 1 ≤ k)]
    ring
  rw [hden_eq, hrhs_eq] at hmul
  have hle_upper : TauCeti.maxHammingConstWeightCodeCard 3 (v - 1) d (k - 1) ≤ k := by
    have hpos : (0 : ℤ) < 4 * ((v - 1 : ℕ) : ℤ) - 3 * ((k - 1 : ℕ) : ℤ) := by omega
    exact_mod_cast le_of_mul_le_mul_left hmul hpos
  exact le_antisymm hle_upper hle_lower

/-- For every `m : ℕ`,
`A_3(18 * ((9 ^ (m + 1) - 1) / 8), 12 * 9 ^ m, 9 ^ (m + 1) - 1) = 9 ^ (m + 1)`. -/
theorem maxHammingConstWeightCodeCard_kps_derived (m : ℕ) :
    TauCeti.maxHammingConstWeightCodeCard 3 (18 * ((9 ^ (m + 1) - 1) / 8))
      (12 * 9 ^ m) (9 ^ (m + 1) - 1) = 9 ^ (m + 1) := by
  have hbw := isBalancedWeighingMatrix_kpsBW m
  have hopt := maxHammingConstWeightCodeCard_balancedWeighing_derived hbw
  dsimp only at hopt
  have hd_eq : (4 * 9 ^ (m + 1) * (1 + 18 * ((9 ^ (m + 1) - 1) / 8) - 1) -
      3 * 9 ^ (m + 1) * (9 ^ (m + 1) - 1)) /
      (2 * (1 + 18 * ((9 ^ (m + 1) - 1) / 8) - 1)) = 12 * 9 ^ m := by
    rw [hbw.two_mul_sub_one_dvd.2]
    have hl : 4 * 9 ^ m / 2 = 2 * 9 ^ m := by omega
    rw [hl, pow_succ']
    omega
  have hlen_eq : 1 + 18 * ((9 ^ (m + 1) - 1) / 8) - 1 = 18 * ((9 ^ (m + 1) - 1) / 8) := by omega
  rw [hd_eq, hlen_eq] at hopt
  exact hopt

end BalancedWeighingDerived

section BalancedWeighingWholeCode

/-- Quantitative restricted Johnson upper bound for a balanced weighing matrix `BW(v, k, l)`:
`3 * (v - k) * A_3(v, d, k) ≤ v * (4 * v - 3 * k - 1)` and
`A_3(v, d, k) ≤ ⌊v * (4 * v - 3 * k - 1) / (3 * (v - k))⌋`. -/
theorem balancedWeighing_johnson_upper {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    let d := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
    3 * (v - k) * TauCeti.maxHammingConstWeightCodeCard 3 v d k ≤ v * (4 * v - 3 * k - 1) ∧
    TauCeti.maxHammingConstWeightCodeCard 3 v d k ≤
      Nat.floor (((v : ℝ) * (4 * v - 3 * k - 1)) / (3 * (v - k))) := by
  intro d
  have hv2 := hW.two_le_order
  have hk2 := hW.two_le_weight
  have hkv := hW.lt_order
  have hmul_eq : 2 * (v - 1) * d = 4 * k * (v - 1) - 3 * k * (k - 1) :=
    Nat.mul_div_cancel' hW.two_mul_sub_one_dvd.1
  have hmul_eq_z : 2 * ((v - 1 : ℕ) : ℤ) * d =
      4 * (k : ℤ) * (v - 1 : ℕ) - 3 * k * (k - 1 : ℕ) := by
    have hle : 3 * k * (k - 1) ≤ 4 * k * (v - 1) := by
      have : k - 1 ≤ v - 1 := by omega
      nlinarith
    exact_mod_cast hmul_eq
  have hden_mul : ((v - 1 : ℕ) : ℤ) * (3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d) =
      3 * k * ((v : ℤ) - k) := by
    rw [show ((v - 1 : ℕ) : ℤ) * (3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d) =
      ((v - 1 : ℕ) : ℤ) * (3 * (k : ℤ) ^ 2 - 4 * v * k) + (v : ℤ) * (2 * ((v - 1 : ℕ) : ℤ) * d)
      by ring, hmul_eq_z, Int.ofNat_sub (by omega : 1 ≤ v), Int.ofNat_sub (by omega : 1 ≤ k)]
    ring
  have hv1_pos : (0 : ℤ) < ((v - 1 : ℕ) : ℤ) := by omega
  have hnum_pos : (0 : ℤ) < 3 * (k : ℤ) * ((v : ℤ) - k) := by
    have : (0 : ℤ) < k := by omega
    have : (0 : ℤ) < (v : ℤ) - k := by omega
    positivity
  have hden_pos : (0 : ℤ) < 3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d := by
    by_contra hle
    have hle' : 3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d ≤ 0 := by linarith
    have hmul_le : ((v - 1 : ℕ) : ℤ) * (3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hv1_pos.le hle'
    linarith
  have hj := restricted_johnson_bound_ternary_mul (n := v) (d := d) (w := k) hden_pos
  have hj_scaled := mul_le_mul_of_nonneg_left hj hv1_pos.le
  have hlhs_eq : ((v - 1 : ℕ) : ℤ) *
      ((3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d) *
        (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ)) =
      (3 * (k : ℤ) * ((v : ℤ) - k)) * (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ) := by
    calc ((v - 1 : ℕ) : ℤ) * ((3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d) *
          (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ))
        = (((v - 1 : ℕ) : ℤ) * (3 * (k : ℤ) ^ 2 - 4 * v * k + 2 * v * d)) *
            (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ) := by ring
      _ = (3 * (k : ℤ) * ((v : ℤ) - k)) * (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ) := by
          rw [hden_mul]
  have hrhs_eq : ((v - 1 : ℕ) : ℤ) * (2 * (v : ℤ) * d) =
      (k : ℤ) * ((v : ℤ) * (4 * (v : ℤ) - 3 * k - 1)) := by
    rw [show ((v - 1 : ℕ) : ℤ) * (2 * (v : ℤ) * d) = (v : ℤ) * (2 * ((v - 1 : ℕ) : ℤ) * d) by ring,
      hmul_eq_z, Int.ofNat_sub (by omega : 1 ≤ v), Int.ofNat_sub (by omega : 1 ≤ k)]
    ring
  rw [hlhs_eq, hrhs_eq] at hj_scaled
  have hk_pos : (0 : ℤ) < k := by omega
  have hmul_z : 3 * ((v : ℤ) - k) * (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ) ≤
      (v : ℤ) * (4 * (v : ℤ) - 3 * k - 1) := by
    have hmul_k : (k : ℤ) * (3 * ((v : ℤ) - k) *
          (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℤ)) ≤
        (k : ℤ) * ((v : ℤ) * (4 * (v : ℤ) - 3 * k - 1)) := by linarith
    exact le_of_mul_le_mul_left hmul_k hk_pos
  have hmul_nat : 3 * (v - k) * TauCeti.maxHammingConstWeightCodeCard 3 v d k ≤
      v * (4 * v - 3 * k - 1) := by
    have hle_vk : k ≤ v := hkv.le
    have hle1 : 3 * k ≤ 4 * v := by omega
    have hle2 : 1 ≤ 4 * v - 3 * k := by omega
    zify [hle_vk, hle1, hle2]
    exact hmul_z
  refine ⟨hmul_nat, Nat.le_floor ?_⟩
  have hden_r : (0 : ℝ) < 3 * ((v : ℝ) - k) := by
    have : (k : ℝ) < v := by exact_mod_cast hkv
    linarith
  rw [le_div_iff₀ hden_r]
  have hmul_r : 3 * ((v : ℝ) - k) * (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℝ) ≤
      (v : ℝ) * (4 * v - 3 * k - 1) := by
    have h1 : ((v - k : ℕ) : ℝ) = (v : ℝ) - k := by exact_mod_cast Int.ofNat_sub hkv.le
    have h2 : ((4 * v - 3 * k - 1 : ℕ) : ℝ) = 4 * (v : ℝ) - 3 * k - 1 := by
      have hle1 : 3 * k ≤ 4 * v := by omega
      have hle2 : 1 ≤ 4 * v - 3 * k := by omega
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
      push_cast
      ring
    have hnat_r : (3 : ℝ) * ((v - k : ℕ) : ℝ) *
        (TauCeti.maxHammingConstWeightCodeCard 3 v d k : ℝ) ≤
        (v : ℝ) * ((4 * v - 3 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    rw [h1, h2] at hnat_r
    linarith
  linarith

/-- For parameters `(v, k, l)` of a balanced weighing matrix `BW(v, k, l)`, the restricted
Johnson upper bound `(v * (4 * v - 3 * k - 1)) / (3 * (v - k))` is strictly less than `2 * v` iff
`v > (3 * k - 1) / 2`. -/
theorem balancedWeighing_johnson_lt_twice_iff {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) :
    ((v : ℝ) * (4 * v - 3 * k - 1)) / (3 * ((v : ℝ) - k)) < 2 * v ↔
      (3 * (k : ℝ) - 1) / 2 < v := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by have := hW.two_le_order; omega : 0 < v)
  have hvk : (0 : ℝ) < (v : ℝ) - k := by
    have : (k : ℝ) < v := by exact_mod_cast hW.lt_order
    linarith
  have hden_pos : (0 : ℝ) < 3 * ((v : ℝ) - k) := by positivity
  rw [div_lt_iff₀ hden_pos]
  constructor
  · intro hlt
    have h1 : (4 * (v : ℝ) - 3 * k - 1) < 6 * ((v : ℝ) - k) := by nlinarith
    linarith
  · intro hgt
    have h1 : 4 * (v : ℝ) - 3 * k - 1 < 6 * ((v : ℝ) - k) := by linarith
    nlinarith

/-- If `(v, k, l)` are the parameters of a balanced weighing matrix `BW(v, k, l)` with
`(3 * k - 1) / 2 < v`, then for
`d3 = (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))`,
`v ≤ A_3(v, d3, k) < 2 * v`. -/
theorem balancedWeighing_code_bounds {v k l : ℕ} {W : Matrix (Fin v) (Fin v) ℤ}
    (hW : IsBalancedWeighingMatrix v k l W) (hv : (3 * (k : ℝ) - 1) / 2 < v) :
    let d3 := (4 * k * (v - 1) - 3 * k * (k - 1)) / (2 * (v - 1))
    v ≤ TauCeti.maxHammingConstWeightCodeCard 3 v d3 k ∧
    TauCeti.maxHammingConstWeightCodeCard 3 v d3 k < 2 * v := by
  intro d3
  obtain ⟨-, -, hcard, hwt, hpair, -, -⟩ := balancedWeighing_code_distances hW
  have hle_lower : v ≤ TauCeti.maxHammingConstWeightCodeCard 3 v d3 k := by
    calc v = (matrixRowCode W).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 v d3 k :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt
          (fun x hx y hy hxy ↦ (hpair x hx y hy hxy).ge)
          (Fintype.card_fin v) (Fintype.card_fin 3)
  have hupper := (balancedWeighing_johnson_upper hW).2
  have hlt_r := (balancedWeighing_johnson_lt_twice_iff hW).mpr hv
  have hlt_nat : TauCeti.maxHammingConstWeightCodeCard 3 v d3 k < 2 * v := by
    have hcast : (TauCeti.maxHammingConstWeightCodeCard 3 v d3 k : ℝ) ≤
        ((v : ℝ) * (4 * v - 3 * k - 1)) / (3 * ((v : ℝ) - k)) := by
      have ha_nonneg : 0 ≤ ((v : ℝ) * (4 * v - 3 * k - 1)) / (3 * ((v : ℝ) - k)) := by
        have hk_lt_v : (k : ℝ) < v := by exact_mod_cast hW.lt_order
        have hv1_r : (1 : ℝ) ≤ v := by exact_mod_cast (by have := hW.two_le_order; omega : 1 ≤ v)
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg v) (by linarith)) (by linarith)
      have hfloor := Nat.floor_le ha_nonneg
      have hup_r : (TauCeti.maxHammingConstWeightCodeCard 3 v d3 k : ℝ) ≤
          (Nat.floor (((v : ℝ) * (4 * v - 3 * k - 1)) / (3 * ((v : ℝ) - k))) : ℝ) := by
        exact_mod_cast hupper
      linarith
    have hlt' : (TauCeti.maxHammingConstWeightCodeCard 3 v d3 k : ℝ) < ((2 * v : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hlt'
  exact ⟨hle_lower, hlt_nat⟩

end BalancedWeighingWholeCode

section RemarkBW19

/-- From `BW(19, 9, 4)`, the derived part yields an optimal constant-weight `8`, equidistant
`d = 12` ternary code of length `18` and `A_3(18, 12, 8) = 9`. -/
theorem bw_19_9_4_derived_optimal :
    (∃ W : Matrix (Fin 19) (Fin 19) ℤ, IsBalancedWeighingMatrix 19 9 4 W) ∧
    TauCeti.maxHammingConstWeightCodeCard 3 18 12 8 = 9 := by
  refine ⟨exists_bw_19_9_4, ?_⟩
  have h := maxHammingConstWeightCodeCard_kps_derived 0
  have h1 : 18 * ((9 ^ (0 + 1) - 1) / 8) = 18 := by norm_num
  have h2 : 12 * 9 ^ 0 = 12 := by norm_num
  have h3 : 9 ^ (0 + 1) - 1 = 8 := by norm_num
  have h4 : 9 ^ (0 + 1) = 9 := by norm_num
  rw [h1, h2, h3, h4] at h
  exact h

/-- For `BW(19, 9, 4)`, `19 ≤ A_3(19, 12, 9) ≤ 30 < 38`, where the restricted Johnson bound
gives the upper bound `30`. -/
theorem maxHammingConstWeightCodeCard_19_12_9_bounds :
    19 ≤ TauCeti.maxHammingConstWeightCodeCard 3 19 12 9 ∧
    TauCeti.maxHammingConstWeightCodeCard 3 19 12 9 ≤ 30 ∧
    TauCeti.maxHammingConstWeightCodeCard 3 19 12 9 < 38 := by
  obtain ⟨W, hW⟩ := exists_bw_19_9_4
  have hbounds := balancedWeighing_code_bounds hW (by norm_num)
  have hupper := (balancedWeighing_johnson_upper hW).1
  dsimp only at hbounds hupper
  have hd_eq : (4 * 9 * (19 - 1) - 3 * 9 * (9 - 1)) / (2 * (19 - 1)) = 12 := by decide
  rw [hd_eq] at hbounds hupper
  omega

end RemarkBW19

end Papers.arxiv_2109_14995
