module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.ConvectionSkew

/-!
# Dimension `n = 5` Counterexample to the Section 6 `H¹` Trilinear Pairing

This module constructs an explicit, compile-verified counterexample under standard Lean axioms
showing that the Section 6 `H¹` trilinear convection pairing `\eqref{eq:mik54}`–`\eqref{eq:mik55}`
of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and
Navier-Stokes Systems* (`arXiv:2111.04170`, `stat-torus-paper5.tex`,
lines 819–846) does not extend continuously to `\mathbf{H}^1_#` in dimension `n ≥ 5`.

Specifically, `erratum_sec6_5d_trilinear_counterexample` constructs smooth, mean-zero periodic
fields `v₁ ∈ \dot{\mathbf{H}}^1_{#\sigma}` and `v₂, v₃ ∈ \dot{\mathbf{H}}^1_#` on `𝕋⁵` for
which the trilinear pairing grows as `N^{1/2}` relative to `‖v₁‖ ‖v₂‖ ‖v₃‖`, matching the sharp
`n ≤ 4` domain established in `Papers/arxiv_2111_04170/ConvectionSkew.lean`.

## Source correspondence

* `stat-torus-paper5.tex` (``,
  `\eqref{eq:mik54}`–`\eqref{eq:mik55}`, lines 819–846): `smoothConvPairing5`,
  `erratum_sec6_5d_trilinear_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_04170

/-- Trilinear convection pairing `⟨(v₁ · ∇) v₂, v₃⟩_{𝕋}` on Fourier coefficients in `n = 5`
(coinciding with `∫_{𝕋⁵} ((v₁ · ∇) v₂) · v₃ dx` on smooth finite-mode fields). -/
@[expose] noncomputable def smoothConvPairing5 (v₁ v₂ v₃ : VecTorusSobolev 5 1) : ℝ :=
  ∑' ξ : Fin 5 → ℤ, ∑ k : Fin 5, ∑ j : Fin 5,
    (star (∑' m : Fin 5 → ℤ, (v₁ j).coeff (ξ - m) * (v₃ k).coeff m) *
      ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ k).coeff ξ)).re

private noncomputable def boxSymmCoeff (S : Finset (Fin 5 → ℤ))
    (c : (Fin 5 → ℤ) → ℂ) (ξ : Fin 5 → ℤ) : ℂ :=
  (if ξ ∈ S then c ξ else 0) + (if -ξ ∈ S then star (c (-ξ)) else 0)

private noncomputable def boxSymmBox5 (s : ℝ) (S : Finset (Fin 5 → ℤ))
    (c : (Fin 5 → ℤ) → ℂ) : PeriodicBox.PeriodicBoxSobolev (unitBox 5) s where
  coeff := boxSymmCoeff S c
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun ξ hξ ↦ ?_
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hξ
    have h2 : -ξ ∉ S := fun hm ↦ hξ.2 (-ξ) hm (neg_neg ξ)
    simp [boxSymmCoeff, hξ.1, h2]

private noncomputable def boxSymmTorus5 (s : ℝ) (S : Finset (Fin 5 → ℤ))
    (c : (Fin 5 → ℤ) → ℂ) : TorusSobolev 5 s where
  toBox := boxSymmBox5 s S c
  conj_coeff ξ := by
    change boxSymmCoeff S c (-ξ) = star (boxSymmCoeff S c ξ)
    simp only [boxSymmCoeff, neg_neg, star_add]
    have h1 : star (if ξ ∈ S then c ξ else 0) = if ξ ∈ S then star (c ξ) else 0 := by
      by_cases h : ξ ∈ S <;> simp [h]
    have h2 : star (if -ξ ∈ S then star (c (-ξ)) else 0) = if -ξ ∈ S then c (-ξ) else 0 := by
      by_cases h : -ξ ∈ S <;> simp [h]
    rw [h1, h2, add_comm]

@[simp] private lemma boxSymmTorus5_coeff (s : ℝ) (S : Finset (Fin 5 → ℤ))
    (c : (Fin 5 → ℤ) → ℂ) (ξ : Fin 5 → ℤ) :
    (boxSymmTorus5 s S c).coeff ξ = boxSymmCoeff S c ξ :=
  rfl

private def boxFin5 (lo hi : Fin 5 → ℤ) : Finset (Fin 5 → ℤ) :=
  Fintype.piFinset fun j : Fin 5 ↦ Finset.Icc (lo j) (hi j)

private lemma mem_boxFin5 {lo hi : Fin 5 → ℤ} {ξ : Fin 5 → ℤ} :
    ξ ∈ boxFin5 lo hi ↔ ∀ j : Fin 5, lo j ≤ ξ j ∧ ξ j ≤ hi j := by
  simp [boxFin5]

private def box5_1 (N : ℕ) : Finset (Fin 5 → ℤ) :=
  boxFin5 (fun _ ↦ (N : ℤ)) (fun _ ↦ 5 * (N : ℤ))

private def box5_2 (N : ℕ) : Finset (Fin 5 → ℤ) :=
  boxFin5 ![7 * (N : ℤ), 5 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ)]
    ![8 * (N : ℤ), 6 * (N : ℤ), 4 * (N : ℤ), 4 * (N : ℤ), 4 * (N : ℤ)]

private def box5_3 (N : ℕ) : Finset (Fin 5 → ℤ) :=
  boxFin5 ![5 * (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ)]
    ![6 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ)]

private lemma box5_pos0 {lo hi : Fin 5 → ℤ} (hpos : 0 < lo 0) {ξ : Fin 5 → ℤ}
    (hξ : ξ ∈ boxFin5 lo hi) : 0 < ξ 0 :=
  lt_of_lt_of_le hpos (mem_boxFin5.1 hξ 0).1

private lemma box5_neg_not_mem {lo hi : Fin 5 → ℤ} (hpos : 0 < lo 0) {ξ : Fin 5 → ℤ}
    (hξ : ξ ∈ boxFin5 lo hi) : -ξ ∉ boxFin5 lo hi := by
  intro hneg
  have h1 := box5_pos0 hpos hξ
  have h2 := box5_pos0 hpos hneg
  simp only [Pi.neg_apply] at h2
  omega

private lemma box5_zero_not_mem {lo hi : Fin 5 → ℤ} (hpos : 0 < lo 0) :
    (0 : Fin 5 → ℤ) ∉ boxFin5 lo hi := by
  intro h0
  have h1 := box5_pos0 hpos h0
  simp at h1

private noncomputable def counter5V1Raw (N : ℕ) (s : ℝ) : Fin 5 → TorusSobolev 5 s
  | 0 => boxSymmTorus5 s (box5_1 N) (fun ξ ↦ Complex.I * (ξ 1 : ℂ))
  | 1 => boxSymmTorus5 s (box5_1 N) (fun ξ ↦ -(Complex.I * (ξ 0 : ℂ)))
  | 2 => 0
  | 3 => 0
  | 4 => 0

private noncomputable def counter5V1 (N : ℕ) (hN : 0 < N) : DivFreeTorusSobolev 5 1 :=
  ⟨fun j ↦ ⟨counter5V1Raw N 1 j, mem_meanZeroSubmodule.2 <| by
    have h0 : (0 : Fin 5 → ℤ) ∉ box5_1 N := box5_zero_not_mem (by exact_mod_cast hN)
    fin_cases j <;> simp [counter5V1Raw, boxSymmCoeff, h0]⟩,
  mem_divFreeSubmodule.2 fun ξ ↦ by
    have hpos1 : (0 : ℤ) < (fun _ : Fin 5 ↦ (N : ℤ)) 0 := by dsimp; exact_mod_cast hN
    simp only [Fin.sum_univ_five, counter5V1Raw, TorusSobolev.zero_coeff, MulZeroClass.mul_zero,
      add_zero, boxSymmTorus5_coeff]
    by_cases hξ : ξ ∈ box5_1 N
    · have hneg : -ξ ∉ box5_1 N := box5_neg_not_mem hpos1 hξ
      simp only [boxSymmCoeff, hξ, hneg, ↓reduceIte, add_zero]
      ring
    · by_cases hneg : -ξ ∈ box5_1 N
      · simp only [boxSymmCoeff, hξ, hneg, ↓reduceIte, zero_add, Pi.neg_apply, Int.cast_neg,
          Complex.star_def, map_neg, map_mul, Complex.conj_I, map_intCast]
        ring
      · simp [boxSymmCoeff, hξ, hneg]⟩

private noncomputable def counter5V2Raw (N : ℕ) (s : ℝ) : Fin 5 → TorusSobolev 5 s
  | 0 => 0
  | 1 => 0
  | 2 => boxSymmTorus5 s (box5_2 N) (fun _ ↦ 1)
  | 3 => 0
  | 4 => 0

private noncomputable def counter5V2 (N : ℕ) (hN : 0 < N) : MeanZeroVecTorusSobolev 5 1 :=
  fun j ↦ ⟨counter5V2Raw N 1 j, mem_meanZeroSubmodule.2 <| by
    have h0 : (0 : Fin 5 → ℤ) ∉ box5_2 N := box5_zero_not_mem (by
      change 0 < 7 * (N : ℤ); omega)
    fin_cases j <;> simp [counter5V2Raw, boxSymmCoeff, h0]⟩

private noncomputable def counter5V3Raw (N : ℕ) (s : ℝ) : Fin 5 → TorusSobolev 5 s
  | 0 => 0
  | 1 => 0
  | 2 => boxSymmTorus5 s (box5_3 N) (fun _ ↦ 1)
  | 3 => 0
  | 4 => 0

private noncomputable def counter5V3 (N : ℕ) (hN : 0 < N) : MeanZeroVecTorusSobolev 5 1 :=
  fun j ↦ ⟨counter5V3Raw N 1 j, mem_meanZeroSubmodule.2 <| by
    have h0 : (0 : Fin 5 → ℤ) ∉ box5_3 N := box5_zero_not_mem (by
      change 0 < 5 * (N : ℤ); omega)
    fin_cases j <;> simp [counter5V3Raw, boxSymmCoeff, h0]⟩

private lemma box5_sub_mem_box1 {N : ℕ} {ξ m : Fin 5 → ℤ}
    (hξ : ξ ∈ box5_2 N) (hm : m ∈ box5_3 N) : ξ - m ∈ box5_1 N := by
  dsimp only [box5_1, box5_2, box5_3] at hξ hm ⊢
  rw [mem_boxFin5] at hξ hm ⊢
  intro j
  have hξj := hξ j
  have hmj := hm j
  fin_cases j <;> simp [Pi.sub_apply] at hξj hmj ⊢ <;> omega

private lemma box5_unit_card_ge {N : ℕ} {lo hi : Fin 5 → ℤ}
    (hdiff : ∀ j : Fin 5, hi j - lo j = (N : ℤ)) :
    (N : ℝ) ^ 5 ≤ ((boxFin5 lo hi).card : ℝ) := by
  have hcard : (boxFin5 lo hi).card = (N + 1) ^ 5 := by
    rw [boxFin5, Fintype.card_piFinset]
    have hj (j : Fin 5) : (Finset.Icc (lo j) (hi j)).card = N + 1 := by
      rw [Int.card_Icc]; have := hdiff j; omega
    simp_rw [hj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have h1 : (N : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  have h5 : (N : ℝ) ^ 5 ≤ ((N : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 5
  exact_mod_cast h5

private lemma box5_2_card_ge {N : ℕ} : (N : ℝ) ^ 5 ≤ ((box5_2 N).card : ℝ) :=
  box5_unit_card_ge fun j ↦ by fin_cases j <;> simp <;> omega

private lemma box5_3_card_ge {N : ℕ} : (N : ℝ) ^ 5 ≤ ((box5_3 N).card : ℝ) :=
  box5_unit_card_ge fun j ↦ by fin_cases j <;> simp <;> omega

private lemma box5_1_card_le {N : ℕ} (hN : 0 < N) :
    ((box5_1 N).card : ℝ) ≤ (5 * (N : ℝ)) ^ 5 := by
  have hcard : (box5_1 N).card = (4 * N + 1) ^ 5 := by
    rw [box5_1, boxFin5, Fintype.card_piFinset]
    have hj : (Finset.Icc (N : ℤ) (5 * (N : ℤ))).card = 4 * N + 1 := by
      rw [Int.card_Icc]; omega
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hj]
  rw [hcard]
  have h1 : 4 * (N : ℝ) + 1 ≤ 5 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h5 : (4 * (N : ℝ) + 1) ^ 5 ≤ (5 * (N : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
  exact_mod_cast h5

private lemma box5_unit_card_le {N : ℕ} {lo hi : Fin 5 → ℤ}
    (hdiff : ∀ j : Fin 5, hi j - lo j = (N : ℤ)) (hN : 0 < N) :
    ((boxFin5 lo hi).card : ℝ) ≤ (2 * (N : ℝ)) ^ 5 := by
  have hcard : (boxFin5 lo hi).card = (N + 1) ^ 5 := by
    rw [boxFin5, Fintype.card_piFinset]
    have hj (j : Fin 5) : (Finset.Icc (lo j) (hi j)).card = N + 1 := by
      rw [Int.card_Icc]; have := hdiff j; omega
    simp_rw [hj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h5 : ((N : ℝ) + 1) ^ 5 ≤ (2 * (N : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  exact_mod_cast h5

private lemma smoothConvPairing5_counter5_lower (N : ℕ) (hN : 0 < N) :
    18 * Real.pi * (N : ℝ) ^ 12 ≤
      smoothConvPairing5 (fun j ↦ ((counter5V1 N hN).1 j : TorusSobolev 5 1))
        (fun j ↦ ((counter5V2 N hN) j : TorusSobolev 5 1))
        (fun j ↦ ((counter5V3 N hN) j : TorusSobolev 5 1)) := by
  let v₁ := fun j ↦ ((counter5V1 N hN).1 j : TorusSobolev 5 1)
  let v₂ := fun j ↦ ((counter5V2 N hN) j : TorusSobolev 5 1)
  let v₃ := fun j ↦ ((counter5V3 N hN) j : TorusSobolev 5 1)
  let S₂ := box5_2 N ∪ (box5_2 N).image Neg.neg
  let S₃ := box5_3 N ∪ (box5_3 N).image Neg.neg
  have hpos1 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hpos2 :
      (0 : ℤ) < ![7 * (N : ℤ), 5 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ)] 0 := by
    change 0 < 7 * (N : ℤ); omega
  have hpos3 : (0 : ℤ) < ![5 * (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ)] 0 := by
    change 0 < 5 * (N : ℤ); omega
  have hv2_supp : ∀ ξ ∉ S₂, ∀ k, (v₂ k).coeff ξ = 0 := by
    intro ξ hξ k
    simp only [S₂, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hξ
    have hneg : -ξ ∉ box5_2 N := fun hm ↦ hξ.2 (-ξ) hm (neg_neg ξ)
    fin_cases k <;> simp [v₂, counter5V2, counter5V2Raw, boxSymmCoeff, hξ.1, hneg]
  have hv3_supp : ∀ m ∉ S₃, ∀ k, (v₃ k).coeff m = 0 := by
    intro m hm k
    simp only [S₃, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hm
    have hneg : -m ∉ box5_3 N := fun h ↦ hm.2 (-m) h (neg_neg m)
    fin_cases k <;> simp [v₃, counter5V3, counter5V3Raw, boxSymmCoeff, hm.1, hneg]
  have hpair_eq :
      smoothConvPairing5 v₁ v₂ v₃ =
        ∑ ξ ∈ S₂, ∑ m ∈ S₃,
          ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
            (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re) := by
    rw [smoothConvPairing5]
    have houter : ∀ ξ ∉ S₂, (∑ k : Fin 5, ∑ j : Fin 5,
        (star (∑' m, (v₁ j).coeff (ξ - m) * (v₃ k).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ k).coeff ξ)).re) = 0 := by
      intro ξ hξ
      simp [hv2_supp ξ hξ]
    rw [tsum_eq_sum houter]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hk_only : (∑ k : Fin 5, ∑ j : Fin 5,
        (star (∑' m, (v₁ j).coeff (ξ - m) * (v₃ k).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ k).coeff ξ)).re) =
        ∑ j : Fin 5,
          (star (∑' m, (v₁ j).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ 2).coeff ξ)).re := by
      simp [Fin.sum_univ_five, v₂, counter5V2, counter5V2Raw]
    rw [hk_only]
    have hj_only : (∑ j : Fin 5,
        (star (∑' m, (v₁ j).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (v₂ 2).coeff ξ)).re) =
        (star (∑' m, (v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
        (star (∑' m, (v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re := by
      simp [Fin.sum_univ_five, v₁, counter5V1, counter5V1Raw]
    rw [hj_only]
    have hm0 : (∑' m, (v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) =
        ∑ m ∈ S₃, (v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m :=
      tsum_eq_sum fun m hm ↦ by simp [hv3_supp m hm 2]
    have hm1 : (∑' m, (v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) =
        ∑ m ∈ S₃, (v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m :=
      tsum_eq_sum fun m hm ↦ by simp [hv3_supp m hm 2]
    rw [hm0, hm1, star_sum, star_sum, Finset.sum_mul, Finset.sum_mul, Complex.re_sum,
      Complex.re_sum, ← Finset.sum_add_distrib]
  have hdisj2 : Disjoint (box5_2 N) ((box5_2 N).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro ξ h1 h2
    rw [Finset.mem_image] at h2
    obtain ⟨ξ', hξ', rfl⟩ := h2
    exact box5_neg_not_mem hpos2 hξ' (by simpa [box5_2] using h1)
  have hdisj3 : Disjoint (box5_3 N) ((box5_3 N).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_image] at h2
    obtain ⟨m', hm', rfl⟩ := h2
    exact box5_neg_not_mem hpos3 hm' (by simpa [box5_3] using h1)
  have hterm_ge (ξ m : Fin 5 → ℤ) (hξ : ξ ∈ box5_2 N) (hm : m ∈ box5_3 N) :
      18 * Real.pi * (N : ℝ) ^ 2 ≤
        (star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
          (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re := by
    have hsub := box5_sub_mem_box1 hξ hm
    have hsub_neg : -(ξ - m) ∉ box5_1 N := box5_neg_not_mem hpos1 hsub
    have hξ_neg : -ξ ∉ box5_2 N := box5_neg_not_mem hpos2 hξ
    have hm_neg : -m ∉ box5_3 N := box5_neg_not_mem hpos3 hm
    have hv10 : (v₁ 0).coeff (ξ - m) = Complex.I * ((ξ - m) 1 : ℂ) := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (ξ - m) = _
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, hsub, hsub_neg, ↓reduceIte, add_zero]
    have hv11 : (v₁ 1).coeff (ξ - m) = -(Complex.I * ((ξ - m) 0 : ℂ)) := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (ξ - m) = _
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, hsub, hsub_neg, ↓reduceIte, add_zero]
    have hv2 : (v₂ 2).coeff ξ = 1 := by
      change (boxSymmTorus5 1 (box5_2 N) _).coeff ξ = 1
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, hξ, hξ_neg, ↓reduceIte, add_zero]
    have hv3 : (v₃ 2).coeff m = 1 := by
      change (boxSymmTorus5 1 (box5_3 N) _).coeff m = 1
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, hm, hm_neg, ↓reduceIte, add_zero]
    rw [hv10, hv11, hv2, hv3]
    have hre0 :
        (star (Complex.I * ((ξ - m) 1 : ℂ) * 1) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * 1)).re =
          2 * Real.pi * (((ξ 1 : ℝ) - (m 1 : ℝ)) * (ξ 0 : ℝ)) := by
      simp only [mul_one, Pi.sub_apply, Int.cast_sub, map_mul, Complex.star_def, Complex.conj_I,
        map_sub, map_intCast]
      have hcalc : -Complex.I * ((ξ 1 : ℂ) - (m 1 : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ)) =
          ((2 * Real.pi * (((ξ 1 : ℝ) - (m 1 : ℝ)) * (ξ 0 : ℝ)) : ℝ) : ℂ) := by
        push_cast
        calc -Complex.I * ((ξ 1 : ℂ) - (m 1 : ℂ)) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ))
            = -(Complex.I * Complex.I) * (2 * Real.pi : ℂ) *
                (((ξ 1 : ℂ) - (m 1 : ℂ)) * (ξ 0 : ℂ)) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      rw [hcalc, Complex.ofReal_re]
    have hre1 :
        (star (-(Complex.I * ((ξ - m) 0 : ℂ)) * 1) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * 1)).re =
          -(2 * Real.pi * (((ξ 0 : ℝ) - (m 0 : ℝ)) * (ξ 1 : ℝ))) := by
      simp only [mul_one, Pi.sub_apply, Int.cast_sub, map_neg, map_mul, Complex.star_def,
        Complex.conj_I, map_sub, map_intCast]
      have hcalc : -(-Complex.I * ((ξ 0 : ℂ) - (m 0 : ℂ))) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ)) =
          ((-(2 * Real.pi * (((ξ 0 : ℝ) - (m 0 : ℝ)) * (ξ 1 : ℝ))) : ℝ) : ℂ) := by
        push_cast
        calc -(-Complex.I * ((ξ 0 : ℂ) - (m 0 : ℂ))) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ))
            = (Complex.I * Complex.I) * (2 * Real.pi : ℂ) *
                (((ξ 0 : ℂ) - (m 0 : ℂ)) * (ξ 1 : ℂ)) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      rw [hcalc, Complex.ofReal_re]
    rw [hre0, hre1]
    have hcomb :
        2 * Real.pi * (((ξ 1 : ℝ) - (m 1 : ℝ)) * (ξ 0 : ℝ)) +
          -(2 * Real.pi * (((ξ 0 : ℝ) - (m 0 : ℝ)) * (ξ 1 : ℝ))) =
          2 * Real.pi * ((m 0 : ℝ) * (ξ 1 : ℝ) - (m 1 : ℝ) * (ξ 0 : ℝ)) := by ring
    rw [hcomb]
    have hξ0_le : (ξ 0 : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast (mem_boxFin5.1 hξ 0).2
    have hξ1_ge : 5 * (N : ℝ) ≤ (ξ 1 : ℝ) := by exact_mod_cast (mem_boxFin5.1 hξ 1).1
    have hm0_ge : 5 * (N : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast (mem_boxFin5.1 hm 0).1
    have hm1_le : (m 1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (mem_boxFin5.1 hm 1).2
    have hm1_nn : 0 ≤ (m 1 : ℝ) := by
      have hm1_1 := (mem_boxFin5.1 hm 1).1
      change (N : ℤ) ≤ m 1 at hm1_1
      have : (0 : ℤ) ≤ m 1 := by omega
      exact_mod_cast this
    have hξ0_nn : 0 ≤ (ξ 0 : ℝ) := by
      have hξ0_1 := (mem_boxFin5.1 hξ 0).1
      change 7 * (N : ℤ) ≤ ξ 0 at hξ0_1
      have : (0 : ℤ) ≤ ξ 0 := by omega
      exact_mod_cast this
    have h1 : 25 * (N : ℝ) ^ 2 ≤ (m 0 : ℝ) * (ξ 1 : ℝ) := by nlinarith
    have h2 : (m 1 : ℝ) * (ξ 0 : ℝ) ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hquad_pos_neg : ∀ ξ ∈ box5_2 N, ∀ m ∈ (box5_3 N).image Neg.neg,
      (star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
        (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re = 0 := by
    intro ξ hξ m hm
    rw [Finset.mem_image] at hm
    obtain ⟨m', hm', rfl⟩ := hm
    have hξ0 := (mem_boxFin5.1 hξ 0).1
    have hm0 := (mem_boxFin5.1 hm' 0).1
    have h1 : ξ - -m' ∉ box5_1 N := by
      intro hmem; have := (mem_boxFin5.1 hmem 0).2
      simp only [Pi.sub_apply, Pi.neg_apply] at this
      change 7 * (N : ℤ) ≤ ξ 0 at hξ0; change 5 * (N : ℤ) ≤ m' 0 at hm0; omega
    have h2 : -(ξ - -m') ∉ box5_1 N := by
      intro hmem; have := (mem_boxFin5.1 hmem 0).1
      simp only [Pi.neg_apply, Pi.sub_apply] at this
      change 7 * (N : ℤ) ≤ ξ 0 at hξ0; change 5 * (N : ℤ) ≤ m' 0 at hm0; omega
    have hv10_0 : (v₁ 0).coeff (ξ - -m') = 0 := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (ξ - -m') = 0
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, h1, h2, ↓reduceIte, add_zero]
    have hv11_0 : (v₁ 1).coeff (ξ - -m') = 0 := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (ξ - -m') = 0
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, h1, h2, ↓reduceIte, add_zero]
    rw [hv10_0, hv11_0]
    simp
  have hquad_neg_pos : ∀ ξ ∈ (box5_2 N).image Neg.neg, ∀ m ∈ box5_3 N,
      (star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
        (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re = 0 := by
    intro ξ hξ m hm
    rw [Finset.mem_image] at hξ
    obtain ⟨ξ', hξ', rfl⟩ := hξ
    have hξ0 := (mem_boxFin5.1 hξ' 0).1
    have hm0 := (mem_boxFin5.1 hm 0).1
    have h1 : -ξ' - m ∉ box5_1 N := by
      intro hmem; have := (mem_boxFin5.1 hmem 0).1
      simp only [Pi.sub_apply, Pi.neg_apply] at this
      change 7 * (N : ℤ) ≤ ξ' 0 at hξ0; change 5 * (N : ℤ) ≤ m 0 at hm0; omega
    have h2 : -(-ξ' - m) ∉ box5_1 N := by
      intro hmem; have := (mem_boxFin5.1 hmem 0).2
      simp only [Pi.neg_apply, Pi.sub_apply] at this
      change 7 * (N : ℤ) ≤ ξ' 0 at hξ0; change 5 * (N : ℤ) ≤ m 0 at hm0; omega
    have hv10_0 : (v₁ 0).coeff (-ξ' - m) = 0 := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (-ξ' - m) = 0
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, h1, h2, ↓reduceIte, add_zero]
    have hv11_0 : (v₁ 1).coeff (-ξ' - m) = 0 := by
      change (boxSymmTorus5 1 (box5_1 N) _).coeff (-ξ' - m) = 0
      simp only [boxSymmTorus5_coeff, boxSymmCoeff, h1, h2, ↓reduceIte, add_zero]
    rw [hv10_0, hv11_0]
    simp
  have hquad_neg_neg : ∀ ξ ∈ (box5_2 N).image Neg.neg, ∀ m ∈ (box5_3 N).image Neg.neg,
      0 ≤ (star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
        (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re := by
    intro ξ hξ m hm
    rw [Finset.mem_image] at hξ hm
    obtain ⟨ξ', hξ', rfl⟩ := hξ
    obtain ⟨m', hm', rfl⟩ := hm
    have hterm := hterm_ge ξ' m' hξ' hm'
    have hc10 : (v₁ 0).coeff (-ξ' - -m') = star ((v₁ 0).coeff (ξ' - m')) := by
      rw [show -ξ' - -m' = -(ξ' - m') by abel]
      exact (v₁ 0).conj_coeff (ξ' - m')
    have hc11 : (v₁ 1).coeff (-ξ' - -m') = star ((v₁ 1).coeff (ξ' - m')) := by
      rw [show -ξ' - -m' = -(ξ' - m') by abel]
      exact (v₁ 1).conj_coeff (ξ' - m')
    have hc2 : (v₂ 2).coeff (-ξ') = star ((v₂ 2).coeff ξ') := (v₂ 2).conj_coeff ξ'
    have hc3 : (v₃ 2).coeff (-m') = star ((v₃ 2).coeff m') := (v₃ 2).conj_coeff m'
    rw [hc10, hc11, hc2, hc3]
    have hre_conj : ∀ z : ℂ, (star z).re = z.re := fun z ↦ by simp
    have h0 :
        (star (star ((v₁ 0).coeff (ξ' - m')) * star ((v₃ 2).coeff m')) *
            ((2 * Real.pi : ℂ) * Complex.I * ((-ξ') 0 : ℂ) * star ((v₂ 2).coeff ξ'))).re =
          (star ((v₁ 0).coeff (ξ' - m') * (v₃ 2).coeff m') *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ' 0 : ℂ) * (v₂ 2).coeff ξ')).re := by
      conv_lhs => rw [← hre_conj]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_neg, map_intCast]
      ring
    have h1 :
        (star (star ((v₁ 1).coeff (ξ' - m')) * star ((v₃ 2).coeff m')) *
            ((2 * Real.pi : ℂ) * Complex.I * ((-ξ') 1 : ℂ) * star ((v₂ 2).coeff ξ'))).re =
          (star ((v₁ 1).coeff (ξ' - m') * (v₃ 2).coeff m') *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ' 1 : ℂ) * (v₂ 2).coeff ξ')).re := by
      conv_lhs => rw [← hre_conj]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_neg, map_intCast]
      ring
    rw [h0, h1]
    have hnn : 0 ≤ 18 * Real.pi * (N : ℝ) ^ 2 := by positivity
    exact hnn.trans hterm
  rw [hpair_eq]
  simp only [S₂, Finset.sum_union hdisj2]
  simp_rw [S₃, Finset.sum_union hdisj3]
  rw [Finset.sum_add_distrib]
  conv_rhs => arg 2; rw [Finset.sum_add_distrib]
  have h00 :
      18 * Real.pi * (N : ℝ) ^ 12 ≤
        ∑ ξ ∈ box5_2 N, ∑ m ∈ box5_3 N,
          ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
            (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re) := by
    have hsum_le :
        (∑ ξ ∈ box5_2 N, ∑ m ∈ box5_3 N, 18 * Real.pi * (N : ℝ) ^ 2) ≤
          ∑ ξ ∈ box5_2 N, ∑ m ∈ box5_3 N,
            ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
                ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
              (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
                ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re) :=
      Finset.sum_le_sum fun ξ hξ ↦ Finset.sum_le_sum fun m hm ↦ hterm_ge ξ m hξ hm
    refine le_trans ?_ hsum_le
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc2 : (N : ℝ) ^ 5 ≤ ((box5_2 N).card : ℝ) := box5_2_card_ge
    have hc3 : (N : ℝ) ^ 5 ≤ ((box5_3 N).card : ℝ) := box5_3_card_ge
    have hpi : 0 ≤ 18 * Real.pi * (N : ℝ) ^ 2 := by positivity
    calc 18 * Real.pi * (N : ℝ) ^ 12
        = (N : ℝ) ^ 5 * ((N : ℝ) ^ 5 * (18 * Real.pi * (N : ℝ) ^ 2)) := by ring
      _ ≤ ((box5_2 N).card : ℝ) * (((box5_3 N).card : ℝ) * (18 * Real.pi * (N : ℝ) ^ 2)) := by
            gcongr
  have h01 :
      (∑ ξ ∈ box5_2 N, ∑ m ∈ (box5_3 N).image Neg.neg,
        ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
          (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re)) = 0 :=
    Finset.sum_eq_zero fun ξ hξ ↦ Finset.sum_eq_zero fun m hm ↦ hquad_pos_neg ξ hξ m hm
  have h10 :
      (∑ ξ ∈ (box5_2 N).image Neg.neg, ∑ m ∈ box5_3 N,
        ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
          (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re)) = 0 :=
    Finset.sum_eq_zero fun ξ hξ ↦ Finset.sum_eq_zero fun m hm ↦ hquad_neg_pos ξ hξ m hm
  have h11 :
      0 ≤ ∑ ξ ∈ (box5_2 N).image Neg.neg, ∑ m ∈ (box5_3 N).image Neg.neg,
        ((star ((v₁ 0).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) * (v₂ 2).coeff ξ)).re +
          (star ((v₁ 1).coeff (ξ - m) * (v₃ 2).coeff m) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ 1 : ℂ) * (v₂ 2).coeff ξ)).re) :=
    Finset.sum_nonneg fun ξ hξ ↦ Finset.sum_nonneg fun m hm ↦ hquad_neg_neg ξ hξ m hm
  linarith

private lemma box5_one_add_intNormSq_le {lo hi : Fin 5 → ℤ}
    (hnn : ∀ i : Fin 5, 0 ≤ lo i) {ξ : Fin 5 → ℤ} (hξ : ξ ∈ boxFin5 lo hi) :
    1 + intNormSq ξ ≤ 1 + ∑ i : Fin 5, (hi i : ℝ) ^ 2 := by
  rw [intNormSq_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  have hξi := mem_boxFin5.1 hξ i
  have hlo : (0 : ℝ) ≤ (ξ i : ℝ) := by exact_mod_cast le_trans (hnn i) hξi.1
  have hhi : (ξ i : ℝ) ≤ (hi i : ℝ) := by exact_mod_cast hξi.2
  exact pow_le_pow_left₀ hlo hhi 2

private lemma norm_boxSymmTorus5_le (lo hi : Fin 5 → ℤ) (hpos : 0 < lo 0)
    (c : (Fin 5 → ℤ) → ℂ) {Cξ W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw : ∀ ξ ∈ boxFin5 lo hi, 1 + intNormSq ξ ≤ W)
    (hc : ∀ ξ ∈ boxFin5 lo hi, ‖c ξ‖ ≤ Cξ)
    (hcard : 2 * ((boxFin5 lo hi).card : ℝ) * (W * Cξ ^ 2) ≤ B ^ 2) :
    ‖boxSymmTorus5 1 (boxFin5 lo hi) c‖ ≤ B := by
  let S := boxFin5 lo hi ∪ (boxFin5 lo hi).image Neg.neg
  have hsq : ‖boxSymmTorus5 1 (boxFin5 lo hi) c‖ ^ 2 ≤ B ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hsupp : ∀ ξ ∉ S,
        (1 + intNormSq ξ) ^ (1 : ℝ) *
          ‖(boxSymmTorus5 1 (boxFin5 lo hi) c).coeff ξ‖ ^ 2 = 0 := by
      intro ξ hξ
      simp only [S, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hξ
      have hneg : -ξ ∉ boxFin5 lo hi := fun hm ↦ hξ.2 (-ξ) hm (neg_neg ξ)
      simp [boxSymmCoeff, hξ.1, hneg]
    rw [tsum_eq_sum hsupp]
    have hterm (ξ : Fin 5 → ℤ) (hξ : ξ ∈ S) :
        (1 + intNormSq ξ) ^ (1 : ℝ) *
            ‖(boxSymmTorus5 1 (boxFin5 lo hi) c).coeff ξ‖ ^ 2 ≤ W * Cξ ^ 2 := by
      have hmem : ξ ∈ boxFin5 lo hi ∨ -ξ ∈ boxFin5 lo hi := by
        simp only [S, Finset.mem_union, Finset.mem_image] at hξ
        rcases hξ with h | ⟨η, hη, rfl⟩
        · exact Or.inl h
        · exact Or.inr (by simpa using hη)
      have hw_le : (1 + intNormSq ξ) ^ (1 : ℝ) ≤ W := by
        rw [Real.rpow_one]
        rcases hmem with h | h
        · exact hw ξ h
        · rw [← intNormSq_neg ξ]; exact hw (-ξ) h
      have hc_le : ‖(boxSymmTorus5 1 (boxFin5 lo hi) c).coeff ξ‖ ^ 2 ≤ Cξ ^ 2 := by
        have hnorm : ‖(boxSymmTorus5 1 (boxFin5 lo hi) c).coeff ξ‖ ≤ Cξ := by
          rcases hmem with h | h
          · have hneg := box5_neg_not_mem hpos h
            simp only [boxSymmTorus5_coeff, boxSymmCoeff, h, hneg, ↓reduceIte, add_zero]
            exact hc ξ h
          · have hnot : ξ ∉ boxFin5 lo hi := fun h' ↦ box5_neg_not_mem hpos h' h
            simp only [boxSymmTorus5_coeff, boxSymmCoeff, h, hnot, ↓reduceIte, zero_add,
              norm_star]
            exact hc (-ξ) h
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      exact mul_le_mul hw_le hc_le (sq_nonneg _) hW
    have hS_card : (S.card : ℝ) ≤ 2 * ((boxFin5 lo hi).card : ℝ) := by
      have h1 : S.card ≤ (boxFin5 lo hi).card + ((boxFin5 lo hi).image Neg.neg).card :=
        Finset.card_union_le _ _
      have h2 : ((boxFin5 lo hi).image Neg.neg).card ≤ (boxFin5 lo hi).card :=
        Finset.card_image_le
      exact_mod_cast (by omega : S.card ≤ 2 * (boxFin5 lo hi).card)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ W * Cξ ^ 2 := mul_nonneg hW (sq_nonneg Cξ)
    exact (mul_le_mul_of_nonneg_right hS_card hnn).trans hcard
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hB)

private lemma norm_counter5V1_le (N : ℕ) (hN : 0 < N) :
    ‖counter5V1 N hN‖ ≤ 4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ) := by
  have hpos1 : (0 : ℤ) < (fun _ : Fin 5 ↦ (N : ℤ)) 0 := by dsimp; exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hw (ξ : Fin 5 → ℤ) (hξ : ξ ∈ box5_1 N) : 1 + intNormSq ξ ≤ 126 * (N : ℝ) ^ 2 := by
    have h1 := box5_one_add_intNormSq_le (fun _ ↦ by positivity) hξ
    simp only [Fin.sum_univ_five, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
    linarith
  have hcard :
      2 * ((box5_1 N).card : ℝ) * (126 * (N : ℝ) ^ 2 * (5 * (N : ℝ)) ^ 2) ≤
        (4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ)) ^ 2 := by
    have hc := box5_1_card_le hN
    have hpow : (4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ)) ^ 2 = 20250000 * (N : ℝ) ^ 9 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    have hle : 2 * ((box5_1 N).card : ℝ) * (126 * (N : ℝ) ^ 2 * (5 * (N : ℝ)) ^ 2) ≤
        19687500 * (N : ℝ) ^ 9 := by
      have h1 : 2 * ((box5_1 N).card : ℝ) ≤ 2 * (5 * (N : ℝ)) ^ 5 := by gcongr
      have hnn : 0 ≤ 126 * (N : ℝ) ^ 2 * (5 * (N : ℝ)) ^ 2 := by positivity
      calc 2 * ((box5_1 N).card : ℝ) * (126 * (N : ℝ) ^ 2 * (5 * (N : ℝ)) ^ 2)
          ≤ 2 * (5 * (N : ℝ)) ^ 5 * (126 * (N : ℝ) ^ 2 * (5 * (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hnn
        _ = 19687500 * (N : ℝ) ^ 9 := by ring
    rw [hpow]
    nlinarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) 9]
  have hcomp (j : Fin 5) :
      ‖((counter5V1 N hN).1 j : TorusSobolev 5 1)‖ ≤
        4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ) := by
    fin_cases j
    · refine norm_boxSymmTorus5_le _ _ hpos1 _ (by positivity) (by positivity) hw
        (fun ξ hξ ↦ ?_) hcard
      have hi := mem_boxFin5.1 hξ 1
      have hlo : (0 : ℝ) ≤ (ξ 1 : ℝ) := by exact_mod_cast le_trans (by positivity) hi.1
      have hhi : (ξ 1 : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hi.2
      simpa [Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg hlo] using hhi
    · refine norm_boxSymmTorus5_le _ _ hpos1 _ (by positivity) (by positivity) hw
        (fun ξ hξ ↦ ?_) hcard
      have hi := mem_boxFin5.1 hξ 0
      have hlo : (0 : ℝ) ≤ (ξ 0 : ℝ) := by exact_mod_cast le_trans (by positivity) hi.1
      have hhi : (ξ 0 : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hi.2
      simpa [Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg hlo] using hhi
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp

private lemma norm_counter5V2_le (N : ℕ) (hN : 0 < N) :
    ‖counter5V2 N hN‖ ≤ 100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
  let lo2 : Fin 5 → ℤ := ![7 * (N : ℤ), 5 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ), 3 * (N : ℤ)]
  let hi2 : Fin 5 → ℤ := ![8 * (N : ℤ), 6 * (N : ℤ), 4 * (N : ℤ), 4 * (N : ℤ), 4 * (N : ℤ)]
  have hpos2 : (0 : ℤ) < lo2 0 := by change 0 < 7 * (N : ℤ); omega
  have hnn2 : ∀ i : Fin 5, 0 ≤ lo2 i := fun i ↦ by fin_cases i <;> simp [lo2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hw (ξ : Fin 5 → ℤ) (hξ : ξ ∈ boxFin5 lo2 hi2) : 1 + intNormSq ξ ≤ 149 * (N : ℝ) ^ 2 := by
    have h1 := box5_one_add_intNormSq_le hnn2 hξ
    simp only [Fin.sum_univ_five, hi2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
    linarith
  have hdiff : ∀ i : Fin 5, hi2 i - lo2 i = (N : ℤ) := fun i ↦ by
    fin_cases i <;> simp [lo2, hi2] <;> omega
  have hcard :
      2 * ((boxFin5 lo2 hi2).card : ℝ) * (149 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) ≤
        (100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) ^ 2 := by
    have hc := box5_unit_card_le hdiff hN
    have hpow : (100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) ^ 2 = 10000 * (N : ℝ) ^ 7 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    have hle : 2 * ((boxFin5 lo2 hi2).card : ℝ) * (149 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) ≤
        9536 * (N : ℝ) ^ 7 := by
      have h1 : 2 * ((boxFin5 lo2 hi2).card : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ 5 := by gcongr
      calc 2 * ((boxFin5 lo2 hi2).card : ℝ) * (149 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2)
          ≤ 2 * (2 * (N : ℝ)) ^ 5 * (149 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 9536 * (N : ℝ) ^ 7 := by ring
    rw [hpow]
    nlinarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) 7]
  have hcomp (j : Fin 5) :
      ‖((counter5V2 N hN) j : TorusSobolev 5 1)‖ ≤
        100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
    fin_cases j
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · exact norm_boxSymmTorus5_le lo2 hi2 hpos2 (fun _ ↦ 1) (by positivity) (by positivity) hw
        (fun _ _ ↦ by norm_num) hcard
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp

private lemma norm_counter5V3_le (N : ℕ) (hN : 0 < N) :
    ‖counter5V3 N hN‖ ≤ 60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
  let lo3 : Fin 5 → ℤ := ![5 * (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ), (N : ℤ)]
  let hi3 : Fin 5 → ℤ := ![6 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ), 2 * (N : ℤ)]
  have hpos3 : (0 : ℤ) < lo3 0 := by change 0 < 5 * (N : ℤ); omega
  have hnn3 : ∀ i : Fin 5, 0 ≤ lo3 i := fun i ↦ by fin_cases i <;> simp [lo3]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hw (ξ : Fin 5 → ℤ) (hξ : ξ ∈ boxFin5 lo3 hi3) : 1 + intNormSq ξ ≤ 53 * (N : ℝ) ^ 2 := by
    have h1 := box5_one_add_intNormSq_le hnn3 hξ
    simp only [Fin.sum_univ_five, hi3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
    linarith
  have hdiff : ∀ i : Fin 5, hi3 i - lo3 i = (N : ℤ) := fun i ↦ by
    fin_cases i <;> simp [lo3, hi3] <;> omega
  have hcard :
      2 * ((boxFin5 lo3 hi3).card : ℝ) * (53 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) ≤
        (60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) ^ 2 := by
    have hc := box5_unit_card_le hdiff hN
    have hpow : (60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) ^ 2 = 3600 * (N : ℝ) ^ 7 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    have hle : 2 * ((boxFin5 lo3 hi3).card : ℝ) * (53 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) ≤
        3392 * (N : ℝ) ^ 7 := by
      have h1 : 2 * ((boxFin5 lo3 hi3).card : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ 5 := by gcongr
      calc 2 * ((boxFin5 lo3 hi3).card : ℝ) * (53 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2)
          ≤ 2 * (2 * (N : ℝ)) ^ 5 * (53 * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3392 * (N : ℝ) ^ 7 := by ring
    rw [hpow]
    nlinarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) 7]
  have hcomp (j : Fin 5) :
      ‖((counter5V3 N hN) j : TorusSobolev 5 1)‖ ≤
        60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
    fin_cases j
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · exact norm_boxSymmTorus5_le lo3 hi3 hpos3 (fun _ ↦ 1) (by positivity) (by positivity) hw
        (fun _ _ ↦ by norm_num) hcard
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
    · change ‖(0 : TorusSobolev 5 1)‖ ≤ _; rw [norm_zero]; positivity
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp

/-- **Counterexample to Section 6 `H¹` trilinear continuity in dimension `n = 5`**:
for smooth mean-zero fields `v₁ ∈ \dot{\mathbf{H}}^1_{#\sigma}` and
`v₂, v₃ ∈ \dot{\mathbf{H}}^1_#`, no uniform constant `C > 0` satisfies
`|⟨(v₁ · ∇) v₂, v₃⟩_{𝕋}| ≤ C ‖v₁‖_{\mathbf{H}^1} ‖v₂‖_{\mathbf{H}^1} ‖v₃‖_{\mathbf{H}^1}`,
hence `\eqref{eq:mik54}`–`\eqref{eq:mik55}` require `n ≤ 4` on `\mathbf{H}^1_#`. -/
theorem erratum_sec6_5d_trilinear_counterexample :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (v₁ : DivFreeTorusSobolev 5 1) (v₂ v₃ : MeanZeroVecTorusSobolev 5 1),
        (∀ j, IsMeanZeroSmoothPeriodic (v₁.1 j)) →
        (∀ j, IsMeanZeroSmoothPeriodic (v₂ j)) →
        (∀ j, IsMeanZeroSmoothPeriodic (v₃ j)) →
        |smoothConvPairing5 (fun j ↦ (v₁.1 j : TorusSobolev 5 1))
          (fun j ↦ (v₂ j : TorusSobolev 5 1))
          (fun j ↦ (v₃ j : TorusSobolev 5 1))| ≤
          C * ‖v₁‖ * ‖v₂‖ * ‖v₃‖ := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((1000000 * C + 1) ^ 2)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [Nat.cast_zero] at hN_gt
    nlinarith [sq_nonneg (1000000 * C + 1)]
  have hsm1 : ∀ j, IsMeanZeroSmoothPeriodic ((counter5V1 N hN_pos).1 j) := by
    intro j; rw [isMeanZeroSmoothPeriodic_def, isSmoothPeriodic_def]; intro r
    refine ⟨counter5V1Raw N r j, funext fun ξ ↦ by fin_cases j <;> rfl⟩
  have hsm2 : ∀ j, IsMeanZeroSmoothPeriodic ((counter5V2 N hN_pos) j) := by
    intro j; rw [isMeanZeroSmoothPeriodic_def, isSmoothPeriodic_def]; intro r
    refine ⟨counter5V2Raw N r j, funext fun ξ ↦ by fin_cases j <;> rfl⟩
  have hsm3 : ∀ j, IsMeanZeroSmoothPeriodic ((counter5V3 N hN_pos) j) := by
    intro j; rw [isMeanZeroSmoothPeriodic_def, isSmoothPeriodic_def]; intro r
    refine ⟨counter5V3Raw N r j, funext fun ξ ↦ by fin_cases j <;> rfl⟩
  have hle := hbound (counter5V1 N hN_pos) (counter5V2 N hN_pos) (counter5V3 N hN_pos)
    hsm1 hsm2 hsm3
  have hlow := smoothConvPairing5_counter5_lower N hN_pos
  have hn1 := norm_counter5V1_le N hN_pos
  have hn2 := norm_counter5V2_le N hN_pos
  have hn3 := norm_counter5V3_le N hN_pos
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq_N : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_nn
  have hrhs_le :
      C * ‖counter5V1 N hN_pos‖ * ‖counter5V2 N hN_pos‖ * ‖counter5V3 N hN_pos‖ ≤
        C * (27000000 * (N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) := by
    have hprod :
        ‖counter5V1 N hN_pos‖ * ‖counter5V2 N hN_pos‖ * ‖counter5V3 N hN_pos‖ ≤
          (4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ)) *
            (100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) *
            (60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) := by
      gcongr
    have hrew :
        (4500 * (N : ℝ) ^ 4 * Real.sqrt (N : ℝ)) *
            (100 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) *
            (60 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) =
          27000000 * (N : ℝ) ^ 10 * (Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
      ring
    rw [hrew, hsq_N] at hprod
    have hprod' :
        ‖counter5V1 N hN_pos‖ * ‖counter5V2 N hN_pos‖ * ‖counter5V3 N hN_pos‖ ≤
          27000000 * (N : ℝ) ^ 11 * Real.sqrt (N : ℝ) := by
      refine hprod.trans_eq ?_; ring
    calc C * ‖counter5V1 N hN_pos‖ * ‖counter5V2 N hN_pos‖ * ‖counter5V3 N hN_pos‖
        = C * (‖counter5V1 N hN_pos‖ * ‖counter5V2 N hN_pos‖ * ‖counter5V3 N hN_pos‖) := by ring
      _ ≤ C * (27000000 * (N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod' hC_pos.le
  have hpi_le : 18 * Real.pi * (N : ℝ) ^ 12 ≤
      C * (27000000 * (N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) :=
    hlow.trans ((le_abs_self _).trans (hle.trans hrhs_le))
  have hN_pos_r : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos_r
  have hfac_pos : 0 < (N : ℝ) ^ 11 * Real.sqrt (N : ℝ) := by positivity
  have hdiv :
      (18 * Real.pi * Real.sqrt (N : ℝ)) * ((N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) ≤
        (27000000 * C) * ((N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) := by
    calc (18 * Real.pi * Real.sqrt (N : ℝ)) * ((N : ℝ) ^ 11 * Real.sqrt (N : ℝ))
        = 18 * Real.pi * (N : ℝ) ^ 11 * (Real.sqrt (N : ℝ) ^ 2) := by ring
      _ = 18 * Real.pi * (N : ℝ) ^ 12 := by rw [hsq_N]; ring
      _ ≤ C * (27000000 * (N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) := hpi_le
      _ = (27000000 * C) * ((N : ℝ) ^ 11 * Real.sqrt (N : ℝ)) := by ring
  have hle_sqrt : 18 * Real.pi * Real.sqrt (N : ℝ) ≤ 27000000 * C :=
    le_of_mul_le_mul_right hdiv hfac_pos
  have hsqrt_gt : 1000000 * C + 1 < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]; exact hN_gt
  nlinarith [Real.two_le_pi]

end Papers.arxiv_2111_04170
