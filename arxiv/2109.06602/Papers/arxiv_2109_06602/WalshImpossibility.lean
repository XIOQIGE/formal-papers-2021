module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, "$$\varepsilon
   $$-Isometric Dimension Reduction for Incompressible Subsets of $$\ell _p$$",
   arXiv:2109.06602, https://arxiv.org/abs/2109.06602, DOI:
   https://doi.org/10.1007/s00454-023-00587-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06602.EmbeddingDefs

import PaperLib.Analysis.BooleanFunction.SpectralCalculus

/-!
# Impossibility of Linear Dimension Reduction in `B_{ℓ_p}` via Walsh Matrices

Formalization of Section 3 of Alexandros Eskenazis,
*$\varepsilon$-isometric dimension reduction for incompressible subsets of $\ell_p$*
(`quasi-dimension.tex`).

We construct, for every `0 < p` and `m ≥ 1`, the `(2 ^ (m + 1) + 1)`-point subset
`Papers.arxiv_2109_06602.walshSampleSet p hp m hm` of the unit ball of
`ℓ_p = lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` consisting of `0`, the first `2 ^ m` coordinate
basis vectors, and the `2 ^ m` normalized Walsh rows, and prove that for all `p ≠ 2` (covering
both the quasi-Banach regime `0 < p < 1` and the Banach regimes `1 ≤ p < 2` and `2 < p`), any
linear `(ω, Ω)`-embedding of its span into `PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)` forces
`d ≥ (ω 1 / Ω 1) ^ (2 * p / |p - 2|) * 2 ^ m`.

## Main declarations

- `Papers.arxiv_2109_06602.walshSampleSet`, `Papers.arxiv_2109_06602.walshSampleSet_card`,
  `Papers.arxiv_2109_06602.zero_mem_walshSampleSet`,
  `Papers.arxiv_2109_06602.single_mem_walshSampleSet`,
  `Papers.arxiv_2109_06602.norm_le_one_of_mem_walshSampleSet`:
  the Walsh sample configuration in `ℓ_p` (`0 < p`, `1 ≤ m`), its cardinality `2 ^ (m + 1) + 1`,
  canonical member inclusions, and unit-ball bound `‖x‖ ≤ 1`.
- `Papers.arxiv_2109_06602.no_linear_lp_embedding_walshSampleSet`,
  `Papers.arxiv_2109_06602.exists_walsh_no_linear_lp_embedding`,
  `Papers.arxiv_2109_06602.exists_walsh_no_linear_lp_embedding_closedBall`:
  quantitative linear dimension lower bounds for all `0 < p` with `p ≠ 2` and the Banach
  `Metric.closedBall 0 1` specialization for `1 ≤ p`.
- `Papers.arxiv_2109_06602.not_admitsLinearLpEpsIsometricDimReduction`:
  qualitative impossibility of linear `(ε, r)`-isometric dimension reduction in `B_{ℓ_p}` for
  every `1 ≤ p` with `p ≠ 2`, `0 < r`, and `0 < ε < 1`.
- `Papers.arxiv_2109_06602.walsh_lp_three_witness`,
  `Papers.arxiv_2109_06602.walsh_lp_half_witness`:
  non-degenerate witnesses in the Banach (`p = 3`) and quasi-Banach (`p = 1 / 2`) regimes.

## Source correspondence

- `quasi-dimension.tex`:
  - `\label{thm:no-Lp}` (Sec. 1.5 and Sec. 3): `walshSampleSet`, `walshSampleSet_card`,
    `norm_le_one_of_mem_walshSampleSet`, `no_linear_lp_embedding_walshSampleSet`,
    `exists_walsh_no_linear_lp_embedding`, `exists_walsh_no_linear_lp_embedding_closedBall`,
    `not_admitsLinearLpEpsIsometricDimReduction`.

## Formalization Notes

None.
-/

public section

open Metric
open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2109_06602

section WalshConstruction

private noncomputable def eCube (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  (BooleanFunction.boolCubeEquivFin m).symm

private noncomputable def eSub (m : ℕ) : Fin (2 ^ m) ≃ Finset (Fin m) :=
  (BooleanFunction.boolCubeEquivFin m).symm.trans
    (BooleanFunction.boolSupportOrderIso (Fin m)).toEquiv

private noncomputable def walshEntry (m : ℕ) (i j : Fin (2 ^ m)) : ℝ :=
  BooleanFunction.walshChar (eSub m i) (eCube m j)

private lemma walshEntry_eq_one_or_neg_one (m : ℕ) (i j : Fin (2 ^ m)) :
    walshEntry m i j = 1 ∨ walshEntry m i j = -1 :=
  BooleanFunction.walshChar_eq_one_or_neg_one (eSub m i) (eCube m j)

private lemma abs_walshEntry (m : ℕ) (i j : Fin (2 ^ m)) : |walshEntry m i j| = 1 :=
  BooleanFunction.abs_walshChar (eSub m i) (eCube m j)

private lemma walshEntry_sq (m : ℕ) (i j : Fin (2 ^ m)) : walshEntry m i j ^ 2 = 1 :=
  BooleanFunction.walshChar_sq (eSub m i) (eCube m j)

private lemma walshEntry_ne_zero (m : ℕ) (i j : Fin (2 ^ m)) : walshEntry m i j ≠ 0 := by
  rcases walshEntry_eq_one_or_neg_one m i j with h | h <;> rw [h] <;> norm_num

private lemma sum_walshEntry_col (m : ℕ) (i k : Fin (2 ^ m)) :
    ∑ j : Fin (2 ^ m), walshEntry m i j * walshEntry m k j =
      if i = k then (2 : ℝ) ^ m else 0 := by
  have h1 : (∑ j : Fin (2 ^ m), walshEntry m i j * walshEntry m k j) =
      ∑ x : Fin m → Bool,
        BooleanFunction.walshChar (eSub m i) x * BooleanFunction.walshChar (eSub m k) x :=
    Fintype.sum_equiv (eCube m) _ _ fun _ ↦ rfl
  have h2 : (∑ x : Fin m → Bool,
        BooleanFunction.walshChar (eSub m i) x * BooleanFunction.walshChar (eSub m k) x) =
      if eSub m i = eSub m k then (2 : ℝ) ^ Fintype.card (Fin m) else 0 := by
    convert BooleanFunction.sum_walshChar_mul_walshChar (eSub m i) (eSub m k)
  rw [h1, h2, Fintype.card_fin]
  simp only [(eSub m).apply_eq_iff_eq]

private lemma sum_walshEntry_row (m : ℕ) (j k : Fin (2 ^ m)) :
    ∑ i : Fin (2 ^ m), walshEntry m i j * walshEntry m i k =
      if j = k then (2 : ℝ) ^ m else 0 := by
  have hinv := BooleanFunction.fourier_inversion
    (fun z : Fin m → Bool ↦ if z = eCube m j then (2 : ℝ) ^ m else 0) (eCube m k)
  have hcoeff : ∀ S : Finset (Fin m),
      BooleanFunction.fourierCoeff
        (fun z : Fin m → Bool ↦ if z = eCube m j then (2 : ℝ) ^ m else 0) S =
      BooleanFunction.walshChar S (eCube m j) := fun S ↦ by
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, Fintype.card_fin]
    have hsum : (∑ x : Fin m → Bool,
        (if x = eCube m j then (2 : ℝ) ^ m else 0) * BooleanFunction.walshChar S x) =
        (2 : ℝ) ^ m * BooleanFunction.walshChar S (eCube m j) := by
      rw [Finset.sum_eq_single (eCube m j) (fun z _ hz ↦ by simp [hz])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    have hsum' : (∑ x : Fin m → Bool,
        (if x = eCube m j then (2 : ℝ) ^ m else 0) * BooleanFunction.walshChar S x) /
        (2 : ℝ) ^ m = BooleanFunction.walshChar S (eCube m j) := by
      convert congrArg (· / (2 : ℝ) ^ m) hsum using 1
      rw [mul_div_cancel_left₀ _ (by positivity)]
    convert hsum'
  simp_rw [hcoeff] at hinv
  have hsum : (∑ i : Fin (2 ^ m), walshEntry m i j * walshEntry m i k) =
      ∑ S : Finset (Fin m),
        BooleanFunction.walshChar S (eCube m j) * BooleanFunction.walshChar S (eCube m k) :=
    Fintype.sum_equiv (eSub m) _ _ fun _ ↦ rfl
  rw [hsum, ← hinv]
  simp only [(eCube m).apply_eq_iff_eq, eq_comm]

private noncomputable def basisVec (p : ℝ) (j : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  lp.single (ENNReal.ofReal p) j (1 : ℝ)

private lemma coeFn_basisVec (p : ℝ) (j k : ℕ) :
    (basisVec p j : ℕ → ℝ) k = if k = j then 1 else 0 := by
  rw [basisVec, lp.coeFn_single, Pi.single_apply]

private lemma norm_basisVec {p : ℝ} (hp : 0 < p) (j : ℕ) : ‖basisVec p j‖ = 1 := by
  have h := lp.norm_single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal_pos.mpr hp) j (1 : ℝ)
  rw [basisVec, h, norm_one]

private lemma basisVec_injective (p : ℝ) :
    Function.Injective (fun j : ℕ ↦ basisVec p j) := by
  intro j₁ j₂ h
  have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ↦ (f : ℕ → ℝ) j₁) h
  simp only [coeFn_basisVec, ↓reduceIte] at hk
  by_contra hne
  rw [ite_eq_right (fun heq ↦ absurd heq hne)] at hk
  norm_num at hk

private lemma zero_ne_basisVec (p : ℝ) (j : ℕ) : (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) ≠
    basisVec p j := by
  intro h
  have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ↦ (f : ℕ → ℝ) j) h
  simp [coeFn_basisVec] at hk

private noncomputable def walshVec (p : ℝ) (m : ℕ) (i : Fin (2 ^ m)) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  ∑ j : Fin (2 ^ m), walshEntry m i j • basisVec p (j : ℕ)

private lemma coeFn_walshVec (p : ℝ) (m : ℕ) (i : Fin (2 ^ m)) (k : ℕ) :
    (walshVec p m i : ℕ → ℝ) k =
      if hk : k < 2 ^ m then walshEntry m i ⟨k, hk⟩ else 0 := by
  rw [walshVec, lp.coeFn_sum, Finset.sum_apply]
  simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, coeFn_basisVec]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk
      have hne : k ≠ (j : ℕ) := fun heq ↦ hjk (Fin.ext heq.symm)
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hne : k ≠ (j : ℕ) := fun heq ↦ hk (heq ▸ j.isLt)
      simp [hne]

private lemma norm_walshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) :
    ‖walshVec p m i‖ = (2 : ℝ) ^ ((m : ℝ) / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [lp.norm_eq_tsum_rpow hp']
  have hterm : ∀ k ∉ Finset.range (2 ^ m),
      ‖(walshVec p m i : ℕ → ℝ) k‖ ^ (ENNReal.ofReal p).toReal = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [coeFn_walshVec, dite_eq_right (not_lt.mpr hk), _root_.norm_zero, Real.zero_rpow hp'.ne']
  rw [tsum_eq_sum hterm]
  have hsum : (∑ k ∈ Finset.range (2 ^ m),
      ‖(walshVec p m i : ℕ → ℝ) k‖ ^ (ENNReal.ofReal p).toReal) = (2 : ℝ) ^ m := by
    calc ∑ k ∈ Finset.range (2 ^ m), ‖(walshVec p m i : ℕ → ℝ) k‖ ^ (ENNReal.ofReal p).toReal
        = ∑ _k ∈ Finset.range (2 ^ m), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [coeFn_walshVec, dite_eq_left (Finset.mem_range.mp hk),
            Real.norm_eq_abs, abs_walshEntry, Real.one_rpow]
      _ = (2 : ℝ) ^ m := by simp
  rw [hsum, ENNReal.toReal_ofReal hp.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]

private noncomputable def unitWalshVec (p : ℝ) (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  ⟨fun k ↦ if hk : k < 2 ^ m then (2 : ℝ) ^ (-(m : ℝ) / p) * walshEntry m i ⟨k, hk⟩ else 0, by
    have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
    refine (memℓp_gen_iff hp').mpr ?_
    refine summable_of_ne_finset_zero (s := Finset.range (2 ^ m)) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [dite_eq_right (not_lt.mpr hk), _root_.norm_zero, Real.zero_rpow hp'.ne']⟩

private lemma unitWalshVec_eq_smul {p : ℝ} (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) :
    unitWalshVec p hp m i = (2 : ℝ) ^ (-(m : ℝ) / p) • walshVec p m i := by
  ext k
  change (if hk : k < 2 ^ m then (2 : ℝ) ^ (-(m : ℝ) / p) * walshEntry m i ⟨k, hk⟩ else 0) =
    (2 : ℝ) ^ (-(m : ℝ) / p) * (walshVec p m i : ℕ → ℝ) k
  rw [coeFn_walshVec]
  split_ifs <;> ring

private lemma coeFn_unitWalshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) (k : ℕ) :
    (unitWalshVec p hp m i : ℕ → ℝ) k =
      if hk : k < 2 ^ m then (2 : ℝ) ^ (-(m : ℝ) / p) * walshEntry m i ⟨k, hk⟩ else 0 := rfl

private lemma norm_unitWalshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) :
    ‖unitWalshVec p hp m i‖ = 1 := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [unitWalshVec_eq_smul, lp.norm_const_smul hp0, norm_walshVec hp, Real.norm_of_nonneg
    (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hzero : -(m : ℝ) / p + (m : ℝ) / p = 0 := by ring
  rw [hzero, Real.rpow_zero]

private lemma unitWalshVec_injective {p : ℝ} (hp : 0 < p) (m : ℕ) :
    Function.Injective (unitWalshVec p hp m) := by
  intro i₁ i₂ h
  have hc : (2 : ℝ) ^ (-(m : ℝ) / p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hentry : ∀ j : Fin (2 ^ m), walshEntry m i₁ j = walshEntry m i₂ j := fun j ↦ by
    have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ↦ (f : ℕ → ℝ) j) h
    simp only [coeFn_unitWalshVec, dite_eq_left j.isLt] at hk
    exact mul_left_cancel₀ hc hk
  have hsum : ∑ j : Fin (2 ^ m), walshEntry m i₁ j * walshEntry m i₂ j = (2 : ℝ) ^ m := by
    calc ∑ j : Fin (2 ^ m), walshEntry m i₁ j * walshEntry m i₂ j
        = ∑ j : Fin (2 ^ m), walshEntry m i₁ j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hentry j, sq]
      _ = ∑ _j : Fin (2 ^ m), (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ walshEntry_sq m i₁ j
      _ = (2 : ℝ) ^ m := by simp
  rw [sum_walshEntry_col] at hsum
  by_contra hne
  rw [ite_eq_right hne] at hsum
  exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ m).ne hsum

private lemma zero_ne_unitWalshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (i : Fin (2 ^ m)) :
    (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) ≠ unitWalshVec p hp m i := by
  intro h
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ↦ (f : ℕ → ℝ) 0) h
  simp only [lp.coeFn_zero, Pi.zero_apply, coeFn_unitWalshVec, dite_eq_left hpos] at hk
  exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
    (walshEntry_ne_zero m i ⟨0, hpos⟩) hk.symm

private lemma basisVec_ne_unitWalshVec {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m)
    (j i : Fin (2 ^ m)) : basisVec p (j : ℕ) ≠ unitWalshVec p hp m i := by
  intro h
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  let k : Fin (2 ^ m) := ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hkj : (k : ℕ) ≠ (j : ℕ) := by dsimp [k]; split_ifs with h0 <;> omega
  have hk := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) ↦ (f : ℕ → ℝ) k) h
  simp only [coeFn_basisVec, ite_eq_right hkj, coeFn_unitWalshVec, dite_eq_left k.isLt] at hk
  exact mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne'
    (walshEntry_ne_zero m i k) hk.symm

end WalshConstruction

section SampleSetAPI

/-- The `(2 ^ (m + 1) + 1)`-point Walsh sample configuration in `ℓ_p` (`0 < p`, `1 ≤ m`),
consisting of `0`, the first `2 ^ m` standard basis vectors, and the `2 ^ m` normalized Walsh
rows. -/
noncomputable def walshSampleSet (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
  let s0 : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) := {0}
  let sE : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    Finset.univ.map
      ⟨fun j : Fin (2 ^ m) ↦ basisVec p (j : ℕ),
        fun _ _ h ↦ Fin.ext (basisVec_injective p h)⟩
  let sU : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) :=
    Finset.univ.map ⟨unitWalshVec p hp m, unitWalshVec_injective hp m⟩
  have h0E : Disjoint s0 sE := by
    rw [Finset.disjoint_singleton_left, Finset.mem_map]
    rintro ⟨j, _, hj⟩
    exact zero_ne_basisVec p (j : ℕ) hj.symm
  have h0EU : Disjoint (s0.disjUnion sE h0E) sU := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    rw [Finset.mem_map] at hxU
    obtain ⟨i, _, hi⟩ := hxU
    rw [Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_map] at hx
    rcases hx with rfl | ⟨j, _, hj⟩
    · exact zero_ne_unitWalshVec hp m i hi.symm
    · exact basisVec_ne_unitWalshVec hp hm j i (hj.trans hi.symm)
  (s0.disjUnion sE h0E).disjUnion sU h0EU

/-- Exact cardinality `(walshSampleSet p hp m hm).card = 2 ^ (m + 1) + 1`. -/
theorem walshSampleSet_card (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    (walshSampleSet p hp m hm).card = 2 ^ (m + 1) + 1 := by
  unfold walshSampleSet
  dsimp only
  rw [Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_singleton, Finset.card_map,
    Finset.card_map, Finset.card_fin, pow_succ']
  omega

/-- Every point of `walshSampleSet p hp m hm` has `ℓ_p` norm at most `1`. -/
theorem norm_le_one_of_mem_walshSampleSet {p : ℝ} {hp : 0 < p} {m : ℕ} {hm : 1 ≤ m}
    {x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)} (hx : x ∈ walshSampleSet p hp m hm) :
    ‖x‖ ≤ 1 := by
  unfold walshSampleSet at hx
  dsimp only at hx
  rw [Finset.mem_disjUnion, Finset.mem_disjUnion, Finset.mem_singleton, Finset.mem_map,
    Finset.mem_map] at hx
  rcases hx with (rfl | ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩
  · simp
  · exact (norm_basisVec hp (j : ℕ)).le
  · exact (norm_unitWalshVec hp m i).le

/-- Zero belongs to `walshSampleSet p hp m hm`. -/
theorem zero_mem_walshSampleSet (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) ∈ walshSampleSet p hp m hm := by
  unfold walshSampleSet
  dsimp only
  rw [Finset.mem_disjUnion, Finset.mem_disjUnion, Finset.mem_singleton]
  exact Or.inl (Or.inl rfl)

/-- Every standard coordinate basis vector `lp.single (ENNReal.ofReal p) (j : ℕ) 1` for
`j : Fin (2 ^ m)` belongs to `walshSampleSet p hp m hm`. -/
theorem single_mem_walshSampleSet (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (j : Fin (2 ^ m)) :
    lp.single (ENNReal.ofReal p) (j : ℕ) (1 : ℝ) ∈ walshSampleSet p hp m hm := by
  unfold walshSampleSet
  dsimp only
  rw [Finset.mem_disjUnion, Finset.mem_disjUnion, Finset.mem_map]
  exact Or.inl (Or.inr ⟨j, Finset.mem_univ j, rfl⟩)

private lemma basisVec_mem_walshSampleSet (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (j : Fin (2 ^ m)) : basisVec p (j : ℕ) ∈ walshSampleSet p hp m hm :=
  single_mem_walshSampleSet p hp m hm j

private lemma unitWalshVec_mem_walshSampleSet (p : ℝ) (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin (2 ^ m)) : unitWalshVec p hp m i ∈ walshSampleSet p hp m hm := by
  unfold walshSampleSet
  dsimp only
  rw [Finset.mem_disjUnion, Finset.mem_map]
  exact Or.inr ⟨i, Finset.mem_univ i, rfl⟩

end SampleSetAPI

section NormInequalities

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    {r : ℝ} (hr : 1 ≤ r) : ∑ i ∈ s, b i ^ r ≤ (∑ i ∈ s, b i) ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hS_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hbi : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hS0.symm
    rw [← hS0, Real.zero_rpow hr_pos.ne']
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hbi i hi, Real.zero_rpow hr_pos.ne']).le
  · have hterm : ∀ i ∈ s, (b i / ∑ j ∈ s, b j) ^ r ≤ b i / ∑ j ∈ s, b j := fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (hb i hi) hS_pos.le)
        ((div_le_one hS_pos).mpr (Finset.single_le_sum hb hi)) hr
    have hdiv : (∑ i ∈ s, b i ^ r) / (∑ j ∈ s, b j) ^ r ≤ 1 := by
      calc (∑ i ∈ s, b i ^ r) / (∑ j ∈ s, b j) ^ r
          = ∑ i ∈ s, b i ^ r / (∑ j ∈ s, b j) ^ r := Finset.sum_div _ _ _
        _ = ∑ i ∈ s, (b i / ∑ j ∈ s, b j) ^ r :=
            Finset.sum_congr rfl fun i hi ↦ (Real.div_rpow (hb i hi) hS_pos.le _).symm
        _ ≤ ∑ i ∈ s, b i / ∑ j ∈ s, b j := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, b i) / ∑ j ∈ s, b j := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos r)).mp hdiv

private lemma sum_sq_le_sum_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (a : Fin d → ℝ) :
    ∑ s : Fin d, (a s) ^ 2 ≤ (∑ s : Fin d, |a s| ^ p) ^ (2 / p) := by
  have hr : 1 ≤ 2 / p := (one_le_div hp).mpr hp2
  have h := sum_rpow_le_rpow_sum Finset.univ (fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p) hr
  refine le_trans ?_ h
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).le
  rw [← Real.rpow_mul (abs_nonneg (a s)), mul_div_cancel₀ 2 hp.ne', Real.rpow_two, sq_abs]

private lemma sum_rpow_le_sum_sq {d : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (a : Fin d → ℝ) :
    (∑ s : Fin d, |a s| ^ p) ^ (2 / p) ≤ ∑ s : Fin d, (a s) ^ 2 := by
  have hp : 0 < p := zero_lt_two.trans_le hp2
  have hr : 1 ≤ p / 2 := (one_le_div zero_lt_two).mpr hp2
  have h := sum_rpow_le_rpow_sum Finset.univ (fun s _ ↦ sq_nonneg (a s)) hr
  have hleft : ∑ s : Fin d, |a s| ^ p ≤ (∑ s : Fin d, (a s) ^ 2) ^ (p / 2) := by
    refine le_trans (Finset.sum_congr rfl fun s _ ↦ ?_).le h
    rw [← sq_abs (a s), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (a s)),
      mul_div_cancel₀ p two_ne_zero]
  calc (∑ s : Fin d, |a s| ^ p) ^ (2 / p)
      ≤ ((∑ s : Fin d, (a s) ^ 2) ^ (p / 2)) ^ (2 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p)
          hleft (by positivity)
    _ = ∑ s : Fin d, (a s) ^ 2 := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun s _ ↦ sq_nonneg (a s)),
          show p / 2 * (2 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

private lemma jensen_sum_rpow_le_sum_sq {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (a : Fin d → ℝ) :
    (d : ℝ) ^ (-((2 - p) / p)) * (∑ s : Fin d, |a s| ^ p) ^ (2 / p) ≤ ∑ s : Fin d, (a s) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_sum : ∑ _s : Fin d, (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d ↦ (d : ℝ)⁻¹)
    (fun s : Fin d ↦ |a s| ^ p) (fun _ _ ↦ by positivity) hw_sum
    (fun s _ ↦ Real.rpow_nonneg (abs_nonneg (a s)) p) ((one_le_div hp).mpr hp2)
  have hj' : (d : ℝ) ^ (-(2 / p)) * (∑ s : Fin d, |a s| ^ p) ^ (2 / p) ≤
      (d : ℝ)⁻¹ * ∑ s : Fin d, (a s) ^ 2 := by
    refine le_of_eq ?_ |>.trans (hj.trans_eq ?_)
    · rw [← Finset.mul_sum, Real.mul_rpow (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _), Real.inv_rpow hd_pos.le,
        ← Real.rpow_neg hd_pos.le]
    · rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg (a s)), mul_div_cancel₀ 2 hp.ne', Real.rpow_two, sq_abs]
  have hmul := mul_le_mul_of_nonneg_left hj' hd_pos.le
  rw [← mul_assoc (d : ℝ) (d : ℝ)⁻¹ _, mul_inv_cancel₀ hd_pos.ne', one_mul, ← mul_assoc] at hmul
  have hd_exp : (d : ℝ) * (d : ℝ) ^ (-(2 / p)) = (d : ℝ) ^ (-((2 - p) / p)) := by
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    congr 1
    field_simp [hp.ne']
    ring
  rwa [hd_exp] at hmul

private lemma jensen_sum_sq_le_sum_rpow {d : ℕ} (hd : 0 < d) {p : ℝ} (hp2 : 2 ≤ p)
    (a : Fin d → ℝ) :
    ∑ s : Fin d, (a s) ^ 2 ≤ (d : ℝ) ^ ((p - 2) / p) * (∑ s : Fin d, |a s| ^ p) ^ (2 / p) := by
  have hp : 0 < p := zero_lt_two.trans_le hp2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_sum : ∑ _s : Fin d, (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin d ↦ (d : ℝ)⁻¹)
    (fun s : Fin d ↦ (a s) ^ 2) (fun _ _ ↦ by positivity) hw_sum (fun s _ ↦ sq_nonneg (a s))
    ((one_le_div zero_lt_two).mpr hp2)
  have hj' : ((d : ℝ)⁻¹ * ∑ s : Fin d, (a s) ^ 2) ^ (p / 2) ≤
      (d : ℝ)⁻¹ * ∑ s : Fin d, |a s| ^ p := by
    refine le_of_eq ?_ |>.trans (hj.trans_eq ?_)
    · rw [← Finset.mul_sum]
    · rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← sq_abs (a s), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (a s)),
        mul_div_cancel₀ p two_ne_zero]
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _)
    hj' (by positivity : 0 ≤ 2 / p)
  rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hd_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    show p / 2 * (2 / p) = 1 by field_simp [hp.ne'], Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hd_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hd_pos.le
  rw [← mul_assoc (d : ℝ) (d : ℝ)⁻¹ _, mul_inv_cancel₀ hd_pos.ne', one_mul, ← mul_assoc] at hmul
  have hd_exp : (d : ℝ) * (d : ℝ) ^ (-(2 / p)) = (d : ℝ) ^ ((p - 2) / p) := by
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    congr 1
    field_simp [hp.ne']
    ring
  rwa [hd_exp] at hmul

private lemma piLp_norm_rpow_eq_sum {d : ℕ} {p : ℝ} (hp : 0 < p)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖v‖ ^ p = ∑ s : Fin d, |v.ofLp s| ^ p := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  rfl

private lemma piLp_norm_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) : 0 ≤ ‖v‖ := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  rw [PiLp.norm_eq_sum hp']
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

private lemma piLp_norm_sq_eq_sum_rpow {d : ℕ} {p : ℝ} (hp : 0 < p)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
    ‖v‖ ^ 2 = (∑ s : Fin d, |v.ofLp s| ^ p) ^ (2 / p) := by
  rw [← piLp_norm_rpow_eq_sum hp v, ← Real.rpow_two ‖v‖, ← Real.rpow_mul (piLp_norm_nonneg hp v),
    mul_div_cancel₀ 2 hp.ne', Real.rpow_two]

end NormInequalities

section ParsevalAndMain

private noncomputable def spanBasisVec {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (j : Fin (2 ^ m)) :
    Submodule.span ℝ (walshSampleSet p hp m hm : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) :=
  ⟨basisVec p (j : ℕ), Submodule.subset_span (basisVec_mem_walshSampleSet p hp m hm j)⟩

private noncomputable def spanUnitWalshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin (2 ^ m)) :
    Submodule.span ℝ (walshSampleSet p hp m hm : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) :=
  ⟨unitWalshVec p hp m i, Submodule.subset_span (unitWalshVec_mem_walshSampleSet p hp m hm i)⟩

private noncomputable def spanWalshVec {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin (2 ^ m)) :
    Submodule.span ℝ (walshSampleSet p hp m hm : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) :=
  ∑ j : Fin (2 ^ m), walshEntry m i j • spanBasisVec hp m hm j

private lemma parseval_walshSampleSet {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m)
    (ω Ω : ℝ → ℝ) (hω : 0 < ω 1) (d : ℕ)
    (T : Submodule.span ℝ (walshSampleSet p hp m hm :
        Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) →ₗ[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))
    (hT : ∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hx : x ∈ walshSampleSet p hp m hm)
      (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hy : y ∈ walshSampleSet p hp m hm),
      ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
        ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) :
    0 < d ∧ ω 1 ≤ Ω 1 ∧
    (∀ j : Fin (2 ^ m), ω 1 ≤ ‖T (spanBasisVec hp m hm j)‖ ∧
      ‖T (spanBasisVec hp m hm j)‖ ≤ Ω 1) ∧
    (∀ i : Fin (2 ^ m), ω 1 ≤ ‖T (spanUnitWalshVec hp m hm i)‖ ∧
      ‖T (spanUnitWalshVec hp m hm i)‖ ≤ Ω 1) ∧
    (∀ i : Fin (2 ^ m),
      (∑ s : Fin d, |(T (spanWalshVec hp m hm i)).ofLp s| ^ p) ^ (2 / p) =
        (2 : ℝ) ^ (2 * (m : ℝ) / p) * ‖T (spanUnitWalshVec hp m hm i)‖ ^ 2) ∧
    ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 =
      (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
  have hz_mem : (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) ∈ walshSampleSet p hp m hm :=
    zero_mem_walshSampleSet p hp m hm
  have hT0 : T ⟨0, Submodule.subset_span hz_mem⟩ = 0 := map_zero T
  have he_bounds : ∀ j : Fin (2 ^ m),
      ω 1 ≤ ‖T (spanBasisVec hp m hm j)‖ ∧ ‖T (spanBasisVec hp m hm j)‖ ≤ Ω 1 := by
    intro j
    have h := hT (basisVec p (j : ℕ)) (basisVec_mem_walshSampleSet p hp m hm j) 0 hz_mem
    rwa [sub_zero, norm_basisVec hp (j : ℕ), hT0, sub_zero] at h
  have hu_bounds : ∀ i : Fin (2 ^ m),
      ω 1 ≤ ‖T (spanUnitWalshVec hp m hm i)‖ ∧ ‖T (spanUnitWalshVec hp m hm i)‖ ≤ Ω 1 := by
    intro i
    have h := hT (unitWalshVec p hp m i) (unitWalshVec_mem_walshSampleSet p hp m hm i) 0 hz_mem
    rwa [sub_zero, norm_unitWalshVec hp m i, hT0, sub_zero] at h
  have hj0 : Fin (2 ^ m) := ⟨0, Nat.pow_pos (by omega)⟩
  have hωΩ : ω 1 ≤ Ω 1 := (he_bounds hj0).1.trans (he_bounds hj0).2
  have hd_pos : 0 < d := by
    by_contra hd0
    rw [not_lt, Nat.le_zero] at hd0
    subst hd0
    have hnorm0 : ‖T (spanBasisVec hp m hm hj0)‖ = 0 := by
      have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
      rw [PiLp.norm_eq_sum hp', Finset.univ_eq_empty, Finset.sum_empty,
        Real.zero_rpow (one_div_ne_zero hp'.ne')]
    linarith [(he_bounds hj0).1]
  have hw_u : ∀ i : Fin (2 ^ m),
      spanWalshVec hp m hm i = (2 : ℝ) ^ ((m : ℝ) / p) • spanUnitWalshVec hp m hm i := fun i ↦ by
    apply Subtype.ext
    simp only [spanWalshVec, spanBasisVec, spanUnitWalshVec, Submodule.coe_sum,
      Submodule.coe_smul]
    change walshVec p m i = (2 : ℝ) ^ ((m : ℝ) / p) • unitWalshVec p hp m i
    rw [unitWalshVec_eq_smul, smul_smul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h0 : (m : ℝ) / p + -(m : ℝ) / p = 0 := by ring
    rw [h0, Real.rpow_zero, one_smul]
  have hw_norm : ∀ i : Fin (2 ^ m),
      (∑ s : Fin d, |(T (spanWalshVec hp m hm i)).ofLp s| ^ p) ^ (2 / p) =
        (2 : ℝ) ^ (2 * (m : ℝ) / p) * ‖T (spanUnitWalshVec hp m hm i)‖ ^ 2 := fun i ↦ by
    have hTw : T (spanWalshVec hp m hm i) =
        (2 : ℝ) ^ ((m : ℝ) / p) • T (spanUnitWalshVec hp m hm i) := by
      rw [hw_u i, map_smul]
    have hsum : ∑ s : Fin d, |(T (spanWalshVec hp m hm i)).ofLp s| ^ p =
        (2 : ℝ) ^ (m : ℝ) * ∑ s : Fin d, |(T (spanUnitWalshVec hp m hm i)).ofLp s| ^ p := by
      calc ∑ s : Fin d, |(T (spanWalshVec hp m hm i)).ofLp s| ^ p
          = ∑ s : Fin d, ((2 : ℝ) ^ ((m : ℝ) / p)) ^ p *
              |(T (spanUnitWalshVec hp m hm i)).ofLp s| ^ p := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hTw, PiLp.smul_apply, smul_eq_mul, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
              Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _)]
        _ = (2 : ℝ) ^ (m : ℝ) *
              ∑ s : Fin d, |(T (spanUnitWalshVec hp m hm i)).ofLp s| ^ p := by
            rw [← Finset.mul_sum, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              div_mul_cancel₀ _ hp.ne']
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← piLp_norm_sq_eq_sum_rpow hp (T (spanUnitWalshVec hp m hm i))]
    congr 2; ring
  have hparseval : ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 =
      (2 : ℝ) ^ m *
        ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
    have hcoord : ∀ i : Fin (2 ^ m), ∀ s : Fin d,
        (T (spanWalshVec hp m hm i)).ofLp s =
          ∑ j : Fin (2 ^ m), walshEntry m i j * (T (spanBasisVec hp m hm j)).ofLp s := by
      intro i s
      have hTw : T (spanWalshVec hp m hm i) =
          ∑ j : Fin (2 ^ m), walshEntry m i j • T (spanBasisVec hp m hm j) := by
        simp only [spanWalshVec, map_sum, map_smul]
      rw [hTw, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
    have hcol_s : ∀ s : Fin d, ∑ i : Fin (2 ^ m), ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 =
        (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m), ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
      intro s
      calc ∑ i : Fin (2 ^ m), ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2
          = ∑ i : Fin (2 ^ m),
              (∑ j : Fin (2 ^ m), walshEntry m i j * (T (spanBasisVec hp m hm j)).ofLp s) *
              (∑ k : Fin (2 ^ m), walshEntry m i k * (T (spanBasisVec hp m hm k)).ofLp s) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcoord i s, sq]
        _ = ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m), ∑ k : Fin (2 ^ m),
              (walshEntry m i j * walshEntry m i k) *
                ((T (spanBasisVec hp m hm j)).ofLp s * (T (spanBasisVec hp m hm k)).ofLp s) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ m), ∑ k : Fin (2 ^ m),
              (walshEntry m i j * walshEntry m i k) *
                ((T (spanBasisVec hp m hm j)).ofLp s * (T (spanBasisVec hp m hm k)).ofLp s) :=
            Finset.sum_comm
        _ = ∑ j : Fin (2 ^ m), ∑ k : Fin (2 ^ m), ∑ i : Fin (2 ^ m),
              (walshEntry m i j * walshEntry m i k) *
                ((T (spanBasisVec hp m hm j)).ofLp s * (T (spanBasisVec hp m hm k)).ofLp s) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin (2 ^ m), ∑ k : Fin (2 ^ m),
              (if j = k then (2 : ℝ) ^ m else 0) *
                ((T (spanBasisVec hp m hm j)).ofLp s * (T (spanBasisVec hp m hm k)).ofLp s) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_mul, sum_walshEntry_row]
        _ = (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m), ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
              (fun hm ↦ absurd (Finset.mem_univ _) hm)]
            simp [sq]
    rw [Finset.sum_comm]
    calc ∑ s : Fin d, ∑ i : Fin (2 ^ m), ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2
        = ∑ s : Fin d, (2 : ℝ) ^ m *
            ∑ j : Fin (2 ^ m), ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 :=
          Finset.sum_congr rfl fun s _ ↦ hcol_s s
      _ = (2 : ℝ) ^ m * ∑ s : Fin d,
            ∑ j : Fin (2 ^ m), ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m),
            ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
          rw [Finset.sum_comm]
  exact ⟨hd_pos, hωΩ, he_bounds, hu_bounds, hw_norm, hparseval⟩

private lemma rpow_cancel_bound {c d q : ℝ} {m : ℕ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 < q)
    (h : c ^ (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * q) ≤ d ^ q) :
    c ^ (2 * q⁻¹) * (2 : ℝ) ^ m ≤ d := by
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg (by norm_num) _)) h (inv_pos.mpr hq).le
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul hc, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_assoc (m : ℝ) q q⁻¹, mul_inv_cancel₀ hq.ne', mul_one, Real.rpow_natCast,
    ← Real.rpow_mul hd, mul_inv_cancel₀ hq.ne', Real.rpow_one] at hpow
  exact hpow

/-- Quantitative Walsh impossibility theorem on `walshSampleSet p hp m hm` for every `0 < p`
with `p ≠ 2` and every `m ≥ 1`. -/
theorem no_linear_lp_embedding_walshSampleSet {p : ℝ} (hp : 0 < p) (hp2 : p ≠ 2)
    (m : ℕ) (hm : 1 ≤ m) (ω Ω : ℝ → ℝ) (hω : 0 < ω 1) (d : ℕ)
    (T : Submodule.span ℝ (walshSampleSet p hp m hm :
        Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) →ₗ[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ))
    (hT : ∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hx : x ∈ walshSampleSet p hp m hm)
      (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hy : y ∈ walshSampleSet p hp m hm),
      ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
        ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) :
    (ω 1 / Ω 1) ^ (2 * p / |p - 2|) * (2 : ℝ) ^ m ≤ (d : ℝ) := by
  obtain ⟨hd_pos, hωΩ, he_bounds, hu_bounds, hw_norm, hparseval⟩ :=
    parseval_walshSampleSet hp m hm ω Ω hω d T hT
  have hΩ_pos : 0 < Ω 1 := hω.trans_le hωΩ
  have hc_nn : 0 ≤ ω 1 / Ω 1 := div_nonneg hω.le hΩ_pos.le
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases lt_or_gt_of_ne hp2 with hplt | hpgt
  · have hq_pos : 0 < (2 - p) / p := div_pos (sub_pos.mpr hplt) hp
    have habs : |p - 2| = 2 - p := (abs_of_neg (sub_neg.mpr hplt)).trans (by ring)
    have hE_ub : ∀ j : Fin (2 ^ m),
        ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 ≤ Ω 1 ^ 2 := fun j ↦ by
      have h1 := sum_sq_le_sum_rpow hp hplt.le (T (spanBasisVec hp m hm j)).ofLp
      rw [← piLp_norm_sq_eq_sum_rpow hp] at h1
      exact h1.trans (pow_le_pow_left₀ (piLp_norm_nonneg hp _) (he_bounds j).2 2)
    have hW_lb : ∀ i : Fin (2 ^ m),
        (d : ℝ) ^ (-((2 - p) / p)) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2 ≤
          ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 := fun i ↦ by
      have h1 := jensen_sum_rpow_le_sum_sq hd_pos hp hplt.le (T (spanWalshVec hp m hm i)).ofLp
      rw [hw_norm i] at h1
      calc (d : ℝ) ^ (-((2 - p) / p)) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2
          = (d : ℝ) ^ (-((2 - p) / p)) * ((2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2) := by ring
        _ ≤ (d : ℝ) ^ (-((2 - p) / p)) *
              ((2 : ℝ) ^ (2 * (m : ℝ) / p) * ‖T (spanUnitWalshVec hp m hm i)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω.le (hu_bounds i).1 2)
                (Real.rpow_nonneg (by norm_num) _))
              (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        _ ≤ ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 := h1
    have hRHS : (2 : ℝ) ^ m *
          ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 ≤
        ((2 : ℝ) ^ m) ^ 2 * Ω 1 ^ 2 := by
      have hsum : ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 ≤
          (2 : ℝ) ^ m * Ω 1 ^ 2 := by
        calc ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2
            ≤ ∑ _j : Fin (2 ^ m), Ω 1 ^ 2 := Finset.sum_le_sum fun j _ ↦ hE_ub j
          _ = (2 : ℝ) ^ m * Ω 1 ^ 2 := by simp
      calc (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m), _
          ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * Ω 1 ^ 2) :=
            mul_le_mul_of_nonneg_left hsum h2m_pos.le
        _ = ((2 : ℝ) ^ m) ^ 2 * Ω 1 ^ 2 := by ring
    have hLHS : (2 : ℝ) ^ m * ((d : ℝ) ^ (-((2 - p) / p)) * (2 : ℝ) ^ (2 * (m : ℝ) / p) *
          ω 1 ^ 2) ≤
        ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 := by
      calc (2 : ℝ) ^ m * ((d : ℝ) ^ (-((2 - p) / p)) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2)
          = ∑ _i : Fin (2 ^ m),
              ((d : ℝ) ^ (-((2 - p) / p)) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2) := by simp
        _ ≤ ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hW_lb i
    have hcomb := hLHS.trans (hparseval.le.trans hRHS)
    have hdiv : (ω 1 / Ω 1) ^ (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((2 - p) / p)) ≤
        (d : ℝ) ^ ((2 - p) / p) := by
      have hd_rpow_pos : 0 < (d : ℝ) ^ ((2 - p) / p) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd_pos) _
      have h2exp : (2 : ℝ) ^ (2 * (m : ℝ) / p) / (2 : ℝ) ^ m =
          (2 : ℝ) ^ ((m : ℝ) * ((2 - p) / p)) := by
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; field_simp [hp.ne']
      have hinv : (d : ℝ) ^ (-((2 - p) / p)) = ((d : ℝ) ^ ((2 - p) / p))⁻¹ :=
        Real.rpow_neg (Nat.cast_nonneg d) _
      rw [hinv] at hcomb
      have h1 : (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2 ≤
          ((d : ℝ) ^ ((2 - p) / p)) * ((2 : ℝ) ^ m * Ω 1 ^ 2) := by
        refine (div_le_iff₀' hd_rpow_pos).mp ?_
        have hc' : ((d : ℝ) ^ ((2 - p) / p))⁻¹ *
            ((2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2) ≤ (2 : ℝ) ^ m * Ω 1 ^ 2 := by
          exact (mul_le_mul_iff_left₀ h2m_pos).mp (by
            calc ((d : ℝ) ^ ((2 - p) / p))⁻¹ *
                  ((2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2) * (2 : ℝ) ^ m
                = (2 : ℝ) ^ m * (((d : ℝ) ^ ((2 - p) / p))⁻¹ *
                  (2 : ℝ) ^ (2 * (m : ℝ) / p) * ω 1 ^ 2) := by ring
              _ ≤ ((2 : ℝ) ^ m) ^ 2 * Ω 1 ^ 2 := hcomb
              _ = ((2 : ℝ) ^ m * Ω 1 ^ 2) * (2 : ℝ) ^ m := by ring)
        rwa [inv_mul_eq_div] at hc'
      rw [Real.rpow_two, div_pow]
      calc (ω 1 ^ 2 / Ω 1 ^ 2) * (2 : ℝ) ^ ((m : ℝ) * ((2 - p) / p))
          = (ω 1 ^ 2 * (2 : ℝ) ^ (2 * (m : ℝ) / p)) / ((2 : ℝ) ^ m * Ω 1 ^ 2) := by
            rw [← h2exp]; ring
        _ ≤ (d : ℝ) ^ ((2 - p) / p) :=
            (div_le_iff₀ (mul_pos h2m_pos (sq_pos_of_pos hΩ_pos))).mpr (by linarith [h1])
    have hfin := rpow_cancel_bound hc_nn (Nat.cast_nonneg d) hq_pos hdiv
    refine hfin.trans_eq' ?_
    rw [habs]
    congr 2
    field_simp [hq_pos.ne']
  · have hq_pos : 0 < (p - 2) / p := div_pos (sub_pos.mpr hpgt) hp
    have habs : |p - 2| = p - 2 := abs_of_pos (sub_pos.mpr hpgt)
    have hE_lb : ∀ j : Fin (2 ^ m),
        ω 1 ^ 2 ≤ ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := fun j ↦ by
      have h1 := sum_rpow_le_sum_sq hpgt.le (T (spanBasisVec hp m hm j)).ofLp
      rw [← piLp_norm_sq_eq_sum_rpow hp] at h1
      exact (pow_le_pow_left₀ hω.le (he_bounds j).1 2).trans h1
    have hW_ub : ∀ i : Fin (2 ^ m),
        ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 ≤
          (d : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2 := fun i ↦ by
      have h1 := jensen_sum_sq_le_sum_rpow hd_pos hpgt.le (T (spanWalshVec hp m hm i)).ofLp
      rw [hw_norm i] at h1
      calc ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2
          ≤ (d : ℝ) ^ ((p - 2) / p) *
              ((2 : ℝ) ^ (2 * (m : ℝ) / p) * ‖T (spanUnitWalshVec hp m hm i)‖ ^ 2) := h1
        _ ≤ (d : ℝ) ^ ((p - 2) / p) * ((2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (piLp_norm_nonneg hp _) (hu_bounds i).2 2)
                (Real.rpow_nonneg (by norm_num) _))
              (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        _ = (d : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2 := by ring
    have hRHS : ((2 : ℝ) ^ m) ^ 2 * ω 1 ^ 2 ≤
        (2 : ℝ) ^ m *
          ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
      have hsum : (2 : ℝ) ^ m * ω 1 ^ 2 ≤
          ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 := by
        calc (2 : ℝ) ^ m * ω 1 ^ 2 = ∑ _j : Fin (2 ^ m), ω 1 ^ 2 := by simp
          _ ≤ ∑ j : Fin (2 ^ m), ∑ s : Fin d, ((T (spanBasisVec hp m hm j)).ofLp s) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hE_lb j
      calc ((2 : ℝ) ^ m) ^ 2 * ω 1 ^ 2 = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * ω 1 ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ m * ∑ j : Fin (2 ^ m), _ :=
          mul_le_mul_of_nonneg_left hsum h2m_pos.le
    have hLHS : ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2 ≤
        (2 : ℝ) ^ m * ((d : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) := by
      calc ∑ i : Fin (2 ^ m), ∑ s : Fin d, ((T (spanWalshVec hp m hm i)).ofLp s) ^ 2
          ≤ ∑ _i : Fin (2 ^ m),
              ((d : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hW_ub i
        _ = (2 : ℝ) ^ m * ((d : ℝ) ^ ((p - 2) / p) * (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) := by
            simp
    have hcomb := hRHS.trans (hparseval.symm.le.trans hLHS)
    have hdiv : (ω 1 / Ω 1) ^ (2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) * ((p - 2) / p)) ≤
        (d : ℝ) ^ ((p - 2) / p) := by
      have h2exp : (2 : ℝ) ^ m / (2 : ℝ) ^ (2 * (m : ℝ) / p) =
          (2 : ℝ) ^ ((m : ℝ) * ((p - 2) / p)) := by
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; field_simp [hp.ne']
      have h1 : (2 : ℝ) ^ m * ω 1 ^ 2 ≤
          (d : ℝ) ^ ((p - 2) / p) * ((2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) := by
        exact (mul_le_mul_iff_left₀ h2m_pos).mp (by
          calc (2 : ℝ) ^ m * ω 1 ^ 2 * (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 * ω 1 ^ 2 := by ring
            _ ≤ (2 : ℝ) ^ m * ((d : ℝ) ^ ((p - 2) / p) *
                (2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) := hcomb
            _ = (d : ℝ) ^ ((p - 2) / p) *
                ((2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) * (2 : ℝ) ^ m := by ring)
      rw [Real.rpow_two, div_pow]
      calc (ω 1 ^ 2 / Ω 1 ^ 2) * (2 : ℝ) ^ ((m : ℝ) * ((p - 2) / p))
          = ((2 : ℝ) ^ m * ω 1 ^ 2) / ((2 : ℝ) ^ (2 * (m : ℝ) / p) * Ω 1 ^ 2) := by
            rw [← h2exp]; ring
        _ ≤ (d : ℝ) ^ ((p - 2) / p) := (div_le_iff₀
            (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sq_pos_of_pos hΩ_pos))).mpr h1
    have hfin := rpow_cancel_bound hc_nn (Nat.cast_nonneg d) hq_pos hdiv
    refine hfin.trans_eq' ?_
    rw [habs]
    congr 2
    field_simp [hq_pos.ne']

/-- Impossibility of linear `(ω, Ω)`-dimension reduction in `ℓ_p` for all `0 < p` with `p ≠ 2`.
For arbitrarily large `n = 2 ^ (m + 1) + 1`, there exists an `n`-point subset `S` in the closed
unit ball of `ℓ_p` such that any linear operator on `span ℝ S` into `ℓ_p^d` satisfying the
`(ω, Ω)`-distance bounds must have `d ≥ (ω 1 / Ω 1) ^ (2 * p / |p - 2|) * ((n - 1) / 2)`. -/
theorem exists_walsh_no_linear_lp_embedding {p : ℝ} (hp : 0 < p) (hp2 : p ≠ 2)
    (ω Ω : ℝ → ℝ) (hω : 0 < ω 1) (N : ℕ) :
    ∃ (n : ℕ), N ≤ n ∧ ∃ (S : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))),
      S.card = n ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ (d : ℕ)
        (T : Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) →ₗ[ℝ]
          PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
        (∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hx : x ∈ S)
          (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hy : y ∈ S),
          ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
            ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) →
        (ω 1 / Ω 1) ^ (2 * p / |p - 2|) * (((n : ℝ) - 1) / 2) ≤ (d : ℝ) := by
  let m : ℕ := max 1 N
  have hm : 1 ≤ m := le_max_left 1 N
  let n : ℕ := 2 ^ (m + 1) + 1
  have hn : N ≤ n := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    have hle : N ≤ m := le_max_right 1 N
    have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    exact le_trans hle (le_trans hlt.le (le_trans hpow (Nat.le_add_right _ 1)))
  refine ⟨n, hn, walshSampleSet p hp m hm, walshSampleSet_card p hp m hm,
    fun x hx ↦ norm_le_one_of_mem_walshSampleSet hx, fun d T hT ↦ ?_⟩
  have hbound := no_linear_lp_embedding_walshSampleSet hp hp2 m hm ω Ω hω d T hT
  have hn_half : (((n : ℝ) - 1) / 2) = (2 : ℝ) ^ m := by
    dsimp [n]
    push_cast
    rw [pow_succ']
    ring
  rwa [hn_half]

/-- Banach-space specialization of `exists_walsh_no_linear_lp_embedding` for `1 ≤ p`
with unit-ball membership expressed via `Metric.closedBall 0 1`. -/
theorem exists_walsh_no_linear_lp_embedding_closedBall
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≠ 2)
    (ω Ω : ℝ → ℝ) (hω : 0 < ω 1) (N : ℕ) :
    ∃ (n : ℕ), N ≤ n ∧ ∃ (S : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))),
      S.card = n ∧
      (∀ x ∈ S, x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) 1) ∧
      ∀ (d : ℕ)
        (T : Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) →ₗ[ℝ]
          PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
        (∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hx : x ∈ S)
          (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hy : y ∈ S),
          ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
            ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) →
        (ω 1 / Ω 1) ^ (2 * p / |p - 2|) * (((n : ℝ) - 1) / 2) ≤ (d : ℝ) := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp Fact.out
  have hp : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨n, hn, S, hcard, hnorm, hdim⟩ :=
    exists_walsh_no_linear_lp_embedding hp hp2 ω Ω hω N
  exact ⟨n, hn, S, hcard, fun x hx ↦ mem_closedBall_zero_iff.mpr (hnorm x hx), hdim⟩

end ParsevalAndMain

/-- For every `1 ≤ p` with `p ≠ 2`, `0 < r`, and `0 < ε < 1`, the closed unit ball of `ℓ_p`
does not admit linear `(ε, r)`-isometric dimension reduction. -/
theorem not_admitsLinearLpEpsIsometricDimReduction (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp2 : p ≠ 2) {r ε : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ AdmitsLinearLpEpsIsometricDimReduction (ENNReal.ofReal p) ε r := by
  classical
  intro hAdmit
  rw [admitsLinearLpEpsIsometricDimReduction_iff] at hAdmit
  obtain ⟨k, hk1, hk_lim, hk_map⟩ := hAdmit
  let ω : ℝ → ℝ := fun t ↦ (max 0 (t ^ r - ε)) ^ (1 / r)
  let Ω : ℝ → ℝ := fun t ↦ (t ^ r + ε) ^ (1 / r)
  have hω1 : ω 1 = (1 - ε) ^ (1 / r) := by
    simp only [ω, Real.one_rpow]
    rw [max_eq_right (sub_nonneg.mpr hε1.le)]
  have hΩ1 : Ω 1 = (1 + ε) ^ (1 / r) := by
    simp only [Ω, Real.one_rpow]
  have hω_pos : 0 < ω 1 := by
    rw [hω1]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hε1) _
  have hΩ_pos : 0 < Ω 1 := by
    rw [hΩ1]
    exact Real.rpow_pos_of_pos (by linarith) _
  let c : ℝ := (ω 1 / Ω 1) ^ (2 * p / |p - 2|)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hω_pos hΩ_pos) _
  rw [Metric.tendsto_atTop] at hk_lim
  obtain ⟨N₀, hN₀⟩ := hk_lim (1 / 2) (by norm_num)
  let N : ℕ := max 5 (max N₀ (Nat.ceil ((4 / c) ^ 2) + 1))
  obtain ⟨n, hnN, S, hcard, hball, hlower⟩ :=
    exists_walsh_no_linear_lp_embedding_closedBall p hp2 ω Ω hω_pos N
  have hn5 : 5 ≤ n := (le_max_left _ _).trans hnN
  have hnN0 : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnN
  have hn_ceil : Nat.ceil ((4 / c) ^ 2) + 1 ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hnN
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let x : Fin n → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) := fun i ↦ (e i : _)
  have hx_ball : ∀ i : Fin n, x i ∈ Metric.closedBall 0 1 := fun i ↦ hball (e i) (e i).2
  obtain ⟨d, hdk, T, hT⟩ := hk_map n x hx_ball
  have hrange : Set.range x = (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) := by
    ext z
    simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨?_, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp [x]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  have hspan : Submodule.span ℝ (Set.range x) =
      Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) :=
    congrArg (Submodule.span ℝ) hrange
  let T' : Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))) →ₗ[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
    T.comp (LinearEquiv.ofEq _ _ hspan.symm).toLinearMap
  have hT' : ∀ (u : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hu : u ∈ S)
      (v : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)) (hv : v ∈ S),
      ω ‖u - v‖ ≤ ‖T' ⟨u, Submodule.subset_span hu⟩ - T' ⟨v, Submodule.subset_span hv⟩‖ ∧
        ‖T' ⟨u, Submodule.subset_span hu⟩ - T' ⟨v, Submodule.subset_span hv⟩‖ ≤ Ω ‖u - v‖ := by
    intro u hu v hv
    let i : Fin n := e.symm ⟨u, hu⟩
    let j : Fin n := e.symm ⟨v, hv⟩
    have hxi : x i = u := by simp [x, i]
    have hxj : x j = v := by simp [x, j]
    have hTi : T' ⟨u, Submodule.subset_span hu⟩ =
        T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
      dsimp [T']
      congr 1
      apply Subtype.ext
      exact hxi.symm
    have hTj : T' ⟨v, Submodule.subset_span hv⟩ =
        T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩ := by
      dsimp [T']
      congr 1
      apply Subtype.ext
      exact hxj.symm
    rw [hTi, hTj, ← hxi, ← hxj]
    obtain ⟨hlo, hhi⟩ := hT i j
    have ha_nn : 0 ≤ ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
        T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ := norm_nonneg _
    have hlo_max : max 0 (‖x i - x j‖ ^ r - ε) ≤
        ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
          T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r :=
      max_le (Real.rpow_nonneg ha_nn r) hlo
    have h1 : ω ‖x i - x j‖ ≤
        ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
          T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ := by
      dsimp [ω]
      calc (max 0 (‖x i - x j‖ ^ r - ε)) ^ (1 / r)
          ≤ (‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
              T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow (le_max_left _ _) hlo_max (by positivity)
        _ = _ := by rw [one_div, Real.rpow_rpow_inv ha_nn hr.ne']
    have h2 : ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
          T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ≤ Ω ‖x i - x j‖ := by
      dsimp [Ω]
      calc ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
              T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖
          = (‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
              T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r) ^ (1 / r) := by
            rw [one_div, Real.rpow_rpow_inv ha_nn hr.ne']
        _ ≤ (‖x i - x j‖ ^ r + ε) ^ (1 / r) :=
            Real.rpow_le_rpow (Real.rpow_nonneg ha_nn r) hhi (by positivity)
    exact ⟨h1, h2⟩
  have hd_lower : c * (((n : ℝ) - 1) / 2) ≤ (d : ℝ) := hlower d T' hT'
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast (hk1 n)
  have hlog_lt : Real.log (k n : ℝ) < Real.log (Real.sqrt (n : ℝ)) := by
    have hdist := hN₀ n hnN0
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have h1 := (div_lt_iff₀ hlog_n_pos).mp hdist.2
    rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
    linarith
  have hk_lt_sqrt : (k n : ℝ) < Real.sqrt (n : ℝ) :=
    (Real.log_lt_log_iff hk_pos (Real.sqrt_pos.mpr hn_pos)).mp hlog_lt
  have h4c_lt_sqrt : 4 / c < Real.sqrt (n : ℝ) := by
    have hn_gt : (4 / c) ^ 2 < (n : ℝ) := by
      have hceil : (4 / c) ^ 2 ≤ Nat.ceil ((4 / c) ^ 2) := Nat.le_ceil _
      have hle : (Nat.ceil ((4 / c) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ceil
      linarith
    calc 4 / c = Real.sqrt ((4 / c) ^ 2) := (Real.sqrt_sq (div_pos (by norm_num) hc_pos).le).symm
      _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  have hsqrt_lt_lower : Real.sqrt (n : ℝ) < c * (((n : ℝ) - 1) / 2) := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hhalf : (n : ℝ) / 4 ≤ ((n : ℝ) - 1) / 2 := by linarith
    have h1 : 1 < (c / 4) * Real.sqrt (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h4c_lt_sqrt (div_pos hc_pos (by norm_num : (0 : ℝ) < 4))
      rwa [show c / 4 * (4 / c) = 1 by field_simp [hc_pos.ne']] at hmul
    calc Real.sqrt (n : ℝ) = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
      _ < ((c / 4) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_lt_mul_of_pos_right h1 hsqrt_pos
      _ = c * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / 4) := by ring
      _ = c * ((n : ℝ) / 4) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ ≤ c * (((n : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_left hhalf hc_pos.le
  have hdk_r : (d : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hdk
  linarith

section Witnesses

private lemma exists_ne_zero_dist_walshSampleSet {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    ∃ x ∈ walshSampleSet p hp m hm, ∃ y ∈ walshSampleSet p hp m hm, x ≠ y ∧ 0 < ‖x - y‖ := by
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  refine ⟨basisVec p 0, basisVec_mem_walshSampleSet p hp m hm ⟨0, hpos⟩,
    0, zero_mem_walshSampleSet p hp m hm,
    (zero_ne_basisVec p 0).symm, ?_⟩
  rw [sub_zero, norm_basisVec hp 0]
  exact zero_lt_one

local instance instFactOneLeOfRealThree : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩

/-- Non-degenerate Banach witness (`p = 3`, `m = 2`, `n = 9`): `walshSampleSet` has cardinality
`9`, lies in `Metric.closedBall 0 1`, contains points at positive distance, and forces
`4 * (ω 1 / Ω 1) ^ 6 ≤ d` for `ω t = max 0 (t - 1 / 2)` and `Ω t = t + 1 / 2`. -/
theorem walsh_lp_three_witness :
    let S := walshSampleSet 3 (by norm_num) 2 (by norm_num)
    let ω : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
    let Ω : ℝ → ℝ := fun t ↦ t + 1 / 2
    S.card = 9 ∧
    (∀ x ∈ S, x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 3)) 1) ∧
    (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ 0 < dist x y) ∧
    (∀ (d : ℕ)
      (T : Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 3))) →ₗ[ℝ]
        PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ)),
      (∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 3)) (hx : x ∈ S)
        (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 3)) (hy : y ∈ S),
        ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
          ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) →
      4 * (ω 1 / Ω 1) ^ 6 ≤ (d : ℝ)) := by
  let S := walshSampleSet 3 (by norm_num) 2 (by norm_num)
  let ω : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
  let Ω : ℝ → ℝ := fun t ↦ t + 1 / 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [S] using walshSampleSet_card 3 (by norm_num) 2 (by norm_num)
  · intro x hx
    exact mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_walshSampleSet hx)
  · obtain ⟨x, hx, y, hy, hxy, hnorm⟩ :=
      exists_ne_zero_dist_walshSampleSet (by norm_num : (0 : ℝ) < 3) 2 (by norm_num)
    exact ⟨x, hx, y, hy, hxy, by rwa [dist_eq_norm]⟩
  · intro d T hT
    have hω : 0 < ω 1 := by simp [ω]; norm_num
    have hbound := no_linear_lp_embedding_walshSampleSet (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) ≠ 2) 2 (by norm_num) ω Ω hω d T hT
    have hexp : (2 * (3 : ℝ) / |(3 : ℝ) - 2|) = (6 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at hbound
    have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
    rw [h4, mul_comm] at hbound
    exact hbound

/-- Non-degenerate quasi-Banach witness (`p = 1 / 2`, `m = 2`, `0 < p < 1`): verifies that
`exists_walsh_no_linear_lp_embedding` applies in the `0 < p < 1` quasi-Banach regime and yields
a positive linear-in-`n` dimension lower bound (together with the `m = 2`, `9`-point sample). -/
theorem walsh_lp_half_witness :
    let ω : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
    let Ω : ℝ → ℝ := fun t ↦ t + 1 / 2
    (∃ (n : ℕ), 9 ≤ n ∧ ∃ (S : Finset (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2)))),
      S.card = n ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      0 < (ω 1 / Ω 1) ^ (2 * (1 / 2 : ℝ) / |(1 / 2 : ℝ) - 2|) * (((n : ℝ) - 1) / 2) ∧
      ∀ (d : ℕ)
        (T : Submodule.span ℝ (S : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2)))) →ₗ[ℝ]
          PiLp (ENNReal.ofReal (1 / 2)) (fun _ : Fin d ↦ ℝ)),
        (∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2))) (hx : x ∈ S)
          (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2))) (hy : y ∈ S),
          ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
            ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) →
        (ω 1 / Ω 1) ^ (2 * (1 / 2 : ℝ) / |(1 / 2 : ℝ) - 2|) * (((n : ℝ) - 1) / 2) ≤ (d : ℝ)) ∧
    (let S₂ := walshSampleSet (1 / 2) (by norm_num) 2 (by norm_num);
      S₂.card = 9 ∧ (∀ x ∈ S₂, ‖x‖ ≤ 1) ∧
      (∃ x ∈ S₂, ∃ y ∈ S₂, x ≠ y ∧ 0 < ‖x - y‖) ∧
      0 < 4 * (ω 1 / Ω 1) ^ (2 / 3 : ℝ) ∧
      ∀ (d : ℕ)
        (T : Submodule.span ℝ (S₂ : Set (lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2)))) →ₗ[ℝ]
          PiLp (ENNReal.ofReal (1 / 2)) (fun _ : Fin d ↦ ℝ)),
        (∀ (x : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2))) (hx : x ∈ S₂)
          (y : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2))) (hy : y ∈ S₂),
          ω ‖x - y‖ ≤ ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ∧
            ‖T ⟨x, Submodule.subset_span hx⟩ - T ⟨y, Submodule.subset_span hy⟩‖ ≤ Ω ‖x - y‖) →
        4 * (ω 1 / Ω 1) ^ (2 / 3 : ℝ) ≤ (d : ℝ)) := by
  let ω : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
  let Ω : ℝ → ℝ := fun t ↦ t + 1 / 2
  have hω : 0 < ω 1 := by simp [ω]; norm_num
  have hΩ : 0 < Ω 1 := by simp [Ω]; norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn, S, hcard, hnorm, hdim⟩ := exists_walsh_no_linear_lp_embedding
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 2) ω Ω hω 9
    have hn_pos : 0 < ((n : ℝ) - 1) / 2 := by
      have : (9 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hc_pos : 0 < (ω 1 / Ω 1) ^ (2 * (1 / 2 : ℝ) / |(1 / 2 : ℝ) - 2|) * (((n : ℝ) - 1) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hω hΩ) _) hn_pos
    exact ⟨n, hn, S, hcard, hnorm, hc_pos, hdim⟩
  · refine ⟨walshSampleSet_card (1 / 2) (by norm_num) 2 (by norm_num),
      fun x hx ↦ norm_le_one_of_mem_walshSampleSet hx,
      exists_ne_zero_dist_walshSampleSet (by norm_num : (0 : ℝ) < 1 / 2) 2 (by norm_num),
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hω hΩ) _), fun d T hT ↦ ?_⟩
    have hbound := no_linear_lp_embedding_walshSampleSet (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 2) 2 (by norm_num) ω Ω hω d T hT
    have hexp : 2 * (1 / 2 : ℝ) / |(1 / 2 : ℝ) - 2| = 2 / 3 := by norm_num
    rw [hexp] at hbound
    have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
    rw [h4, mul_comm] at hbound
    exact hbound

end Witnesses

end Papers.arxiv_2109_06602

end
