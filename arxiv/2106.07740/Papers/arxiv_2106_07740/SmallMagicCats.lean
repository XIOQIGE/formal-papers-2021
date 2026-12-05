module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_07740.Cat5Cases
public import Papers.arxiv_2106_07740.EquatorialAndGeneral
public import Papers.arxiv_2106_07740.ReedMullerCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix Lemma 2 (`χ(cat_5) > 2`), Table 1, and Non-Vacuity Witnesses

This module finishes Appendix A and Table 1 of Qassim–Pashayan–Gosset (2021),
`main.tex` lines 163–173 and 360–419:

* **Appendix Lemma 2** (`main.tex:360-419`): `χ(cat_5) > 2`, combining `cat5_rule_out_b_zero`,
  `cat5_rule_out_orthogonal`, and the non-orthogonal `a = 0, b = 1` case (`3/4 ∉ {0, 1/4, 1/2, 1}`
  and `722 ≠ 782`).
* Exact values `χ(cat_5) = χ(cat_6) = 3` and **Table 1** (`table1_small_stabilizer_ranks`).
* Non-vacuity witnesses for Theorem 4 (`repetitionCode_six_witness`) and the Reed–Muller
  stabilizer-state criterion (`reedMuller_two_four_witness`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_sm (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma inv_sqrt2_sq_sm :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma cat5_nonorth_gamma_cases {x y : ℝ}
    (hpos : 0 < x ^ 2 + y ^ 2) (hle : x ^ 2 + y ^ 2 ≤ 1)
    (hx_mem : |x| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 0 ∨
      |x| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1 / 4 ∨
      |x| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1 / 2 ∨
      |x| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1)
    (hy_mem : |y| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 0 ∨
      |y| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1 / 4 ∨
      |y| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1 / 2 ∨
      |y| / (2 * (1 + x ^ 2 + y ^ 2 + x / 2)) = 1) :
    (x = -1 / 2 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
  set D : ℝ := 1 + x ^ 2 + y ^ 2 + x / 2 with hD
  have h2D : 0 < 2 * D := by nlinarith [hD, sq_nonneg (x + 1 / 4)]
  have hx_le1 : |x| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg y]
  have hy_le1 : |y| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1), sq_nonneg x]
  have hx_lt_half : |x| / (2 * D) < 1 / 2 := by
    rw [div_lt_iff₀ h2D]
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; nlinarith [hD, sq_nonneg (x - 1 / 4), sq_nonneg y]
    · rw [abs_of_neg h]; nlinarith [hD, sq_nonneg (x + 3 / 4), sq_nonneg y]
  have hy_lt_half : |y| / (2 * D) < 1 / 2 := by
    rw [div_lt_iff₀ h2D]
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]; nlinarith [hD, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 2)]
    · rw [abs_of_neg h]; nlinarith [hD, sq_nonneg (x + 1 / 4), sq_nonneg (y + 1 / 2)]
  have hx_small : |x| / (2 * D) = 0 ∨ |x| / (2 * D) = 1 / 4 := by
    rcases hx_mem with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · linarith
    · linarith
  have hy_small : |y| / (2 * D) = 0 ∨ |y| / (2 * D) = 1 / 4 := by
    rcases hy_mem with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · linarith
    · linarith
  rcases hx_small with hx | hx <;> rcases hy_small with hy | hy
  · have hx0 : x = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right (ne_of_gt h2D))
    have hy0 : y = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (ne_of_gt h2D))
    rw [hx0, hy0] at hpos; norm_num at hpos
  · have hx0 : x = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right (ne_of_gt h2D))
    have hy' : 2 * |y| = 1 + y ^ 2 := by
      have := (div_eq_iff (ne_of_gt h2D)).mp hy; simp only [D, hx0] at this; linarith
    right; refine ⟨hx0, ?_⟩
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hy'; left; nlinarith [sq_nonneg (y - 1)]
    · rw [abs_of_neg h] at hy'; right; nlinarith [sq_nonneg (y + 1)]
  · have hy0 : y = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (ne_of_gt h2D))
    have hx' : 2 * |x| = 1 + x ^ 2 + x / 2 := by
      have := (div_eq_iff (ne_of_gt h2D)).mp hx; simp only [D, hy0] at this; linarith
    left; refine ⟨?_, hy0⟩
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx'; exfalso; nlinarith [sq_nonneg (x - 3 / 4)]
    · rw [abs_of_neg h] at hx'
      have hfac : (x + 1 / 2) * (x + 2) = 0 := by linarith
      have hx2 : 0 < x + 2 := by linarith [abs_le.mp hx_le1]
      have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hx2)
      linarith
  · have hx' : 2 * |x| = D := by have := (div_eq_iff (ne_of_gt h2D)).mp hx; linarith
    have hy' : 2 * |y| = D := by have := (div_eq_iff (ne_of_gt h2D)).mp hy; linarith
    have hsq_eq : y ^ 2 = x ^ 2 := by nlinarith [sq_abs x, sq_abs y]
    exfalso
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx'; nlinarith [hD, sq_nonneg (x - 3 / 8)]
    · rw [abs_of_neg h] at hx'; nlinarith [hD, sq_nonneg (x + 5 / 8)]

section AppendixLemma2

/-- **Appendix Lemma 2** (`main.tex:360-419`): `χ(cat_5) > 2`. -/
theorem lemma_cat5_rank_gt_two : 2 < stabilizerRank (magicCat 5) := by
  by_contra hle2
  push Not at hle2
  have hge2 : 2 ≤ stabilizerRank (magicCat 5) := by
    let f0 : Fin 5 → ZMod 2 × ZMod 2 := fun i ↦ if i.val < 2 then (1, 0) else (0, 0)
    have hnorm0 : ‖pauliExpectation (magicCat 5) f0‖ = 1 / 2 := by
      rw [norm_pauliExpectation_magicCat5]
      have hZ : (Finset.univ.filter fun i : Fin 5 ↦ f0 i = (0, 1)).card = 0 := by decide
      have hXY : (Finset.univ.filter fun i : Fin 5 ↦ (f0 i).1 = 1).card = 2 := by decide
      simp [hZ, hXY]
    refine two_le_stabilizerRank_of_pauliExpectation (norm_magicCat (by omega)) (f := f0) ?_ ?_
    · rw [hnorm0]; norm_num
    · rw [hnorm0]; norm_num
  have hrank2 : stabilizerRank (magicCat 5) = 2 := by omega
  obtain ⟨Φ, c, hΦ, hsum⟩ := exists_decomp_of_stabilizerRank (magicCat 5)
  have huniv2 : (Finset.univ : Finset (Fin (stabilizerRank (magicCat 5)))) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  rw [huniv2, Finset.sum_pair (by intro h; have hval := congrArg Fin.val h; dsimp at hval; omega)]
    at hsum
  have hΦ0 : IsStabilizerState (Φ ⟨0, by omega⟩) := hΦ ⟨0, by omega⟩
  have hΦ1 : IsStabilizerState (Φ ⟨1, by omega⟩) := hΦ ⟨1, by omega⟩
  have hswap_ex : ∃ (φ₁ φ₂ : QubitHilbert (Fin 5)) (d₁ d₂ : ℂ),
      IsStabilizerState φ₁ ∧ IsStabilizerState φ₂ ∧ ‖d₂‖ ≤ ‖d₁‖ ∧
        magicCat 5 = d₁ • φ₁ + d₂ • φ₂ := by
    by_cases hcmp : ‖c ⟨1, by omega⟩‖ ≤ ‖c ⟨0, by omega⟩‖
    · exact ⟨Φ ⟨0, by omega⟩, Φ ⟨1, by omega⟩, c ⟨0, by omega⟩, c ⟨1, by omega⟩,
        hΦ0, hΦ1, hcmp, hsum⟩
    · exact ⟨Φ ⟨1, by omega⟩, Φ ⟨0, by omega⟩, c ⟨1, by omega⟩, c ⟨0, by omega⟩,
        hΦ1, hΦ0, le_of_not_ge hcmp, by rw [add_comm]; exact hsum⟩
  obtain ⟨φ₁, φ₂, d₁, d₂, hφ₁, hφ₂, hnorm_le, hdecomp⟩ := hswap_ex
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hdecomp
    have hle1 : stabilizerRank (magicCat 5) ≤ 1 := by
      rw [hdecomp]; exact (stabilizerRank_smul_le _ _).trans
        (le_of_eq (stabilizerRank_eq_one_of_isStabilizerState hφ₂))
    omega
  have hd₂_ne : d₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hdecomp
    have hle1 : stabilizerRank (magicCat 5) ≤ 1 := by
      rw [hdecomp]; exact (stabilizerRank_smul_le _ _).trans
        (le_of_eq (stabilizerRank_eq_one_of_isStabilizerState hφ₁))
    omega
  obtain ⟨C, a, b, ω, hC, ha_cases0, hab_le, hω, hC1, hC2⟩ :=
    lemma_two_stabilizer_canonical_form hφ₁ hφ₂
  have ha_le : a ≤ 1 := by rcases ha_cases0 with rfl | rfl <;> omega
  let ψ : QubitHilbert (Fin 5) := Matrix.toEuclideanLin C (magicCat 5)
  let α : ℂ := d₁
  let γ : ℂ := (d₂ * ω) / d₁
  have hα_ne : α ≠ 0 := hd₁_ne
  have hγ_ne : γ ≠ 0 := div_ne_zero
    (mul_ne_zero hd₂_ne (by intro h; rw [h, norm_zero] at hω; norm_num at hω)) hα_ne
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
  have hγ_le1 : ‖γ‖ ≤ 1 := by
    simp only [γ, norm_div, norm_mul, hω, mul_one]
    exact (div_le_one (norm_pos_iff.mpr hd₁_ne)).mpr hnorm_le
  have hψ_eq : ψ = α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 a b) := by
    simp only [ψ, hdecomp, map_add, map_smul, hC1, hC2, smul_add, smul_smul, α, γ]
    congr 1; congr 1
    exact (mul_div_cancel₀ _ hα_ne).symm
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [show ψ = Matrix.toEuclideanLin C (magicCat 5) from rfl,
      norm_toEuclideanLin_of_mem_unitary hC.mem_unitaryGroup, norm_magicCat (by omega)]
  have hspec_eq : absPauliSpectrum ψ = absPauliSpectrum (magicCat 5) :=
    absPauliSpectrum_clifford hC (magicCat 5)
  have hmem_spec : ∀ f : Fin 5 → ZMod 2 × ZMod 2,
      ‖pauliExpectation ψ f‖ = 0 ∨ ‖pauliExpectation ψ f‖ = 1 / 4 ∨
        ‖pauliExpectation ψ f‖ = 1 / 2 ∨ ‖pauliExpectation ψ f‖ = 1 := fun f ↦ by
    have hm : ‖pauliExpectation ψ f‖ ∈ absPauliSpectrum (magicCat 5) := by
      rw [← hspec_eq, absPauliSpectrum_eq, Multiset.mem_map]
      exact ⟨f, Finset.mem_univ f, rfl⟩
    rw [absPauliSpectrum_eq, Multiset.mem_map] at hm
    obtain ⟨g, _, hg⟩ := hm
    rw [← hg]; exact norm_pauliExpectation_magicCat5_mem g
  have hcnt1 : (absPauliSpectrum ψ).count 1 = 2 := by
    rw [hspec_eq]; exact count_one_absPauliSpectrum_magicCat5
  have hcnt0 : (absPauliSpectrum ψ).count 0 = 782 := by
    rw [hspec_eq]; exact count_zero_absPauliSpectrum_magicCat5
  -- Step 1: Prove `b ≤ 1` from `2^b ≤ count 1 = 2`.
  have hb_le1 : b ≤ 1 := by
    let S : Finset (Fin 5 → ZMod 2 × ZMod 2) :=
      Finset.univ.filter fun f ↦
        (∀ i : Fin 5, (f i).1 = 0) ∧ ∀ i : Fin 5, ¬ (a ≤ i.val ∧ i.val < a + b) → (f i).2 = 0
    have hS_sub : S ⊆ Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
        ‖pauliExpectation ψ f‖ = 1 := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      rw [Finset.mem_filter]; refine ⟨mem_univ f, ?_⟩
      have hfix : (hermitianPauli f).toLin ψ = ψ := by
        rw [hψ_eq, map_smul, map_add, map_smul]
        have hP0 : (hermitianPauli f).toLin (ket (0 : Fin 5 → ZMod 2)) = ket 0 := by
          ext x; rw [pauliOp_toLin_apply, ket_apply, ket_apply]
          have hph : (hermitianPauli f).phase = 0 := by
            simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, zero_add]
            exact Finset.sum_eq_zero fun i _ ↦ by simp [hf'.1 i]
          have hx0 : (hermitianPauli f).xVec = 0 := funext fun i ↦ by
            simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def]; exact hf'.1 i
          rw [hph, hx0, ZMod.val_zero, pow_zero, one_mul, add_zero]
          by_cases hx : x = 0
          · subst hx; simp
          · simp [hx]
        have hP2 : (hermitianPauli f).toLin (canonicalTwoStabState 5 a b) =
            canonicalTwoStabState 5 a b := by
          ext x; rw [pauliOp_toLin_apply, canonicalTwoStabState_apply, canonicalTwoStabState_apply]
          have hph : (hermitianPauli f).phase = 0 := by
            simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, zero_add]
            exact Finset.sum_eq_zero fun i _ ↦ by simp [hf'.1 i]
          have hx0 : (hermitianPauli f).xVec = 0 := funext fun i ↦ by
            simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def]; exact hf'.1 i
          rw [hph, hx0, ZMod.val_zero, pow_zero, one_mul, add_zero]
          simp only [Pi.zero_apply, add_zero]
          split_ifs with hc
          · have hp : ∏ i : Fin 5, (-1 : ℂ) ^ ((hermitianPauli f).zVec i * x i).val = 1 :=
              Finset.prod_eq_one fun i _ ↦ by
                by_cases hmid : a ≤ i.val ∧ i.val < a + b
                · rw [hc.2 i hmid.1 hmid.2, mul_zero, ZMod.val_zero, pow_zero]
                · have hz0 : (hermitianPauli f).zVec i = 0 := by
                    simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def]; exact hf'.2 i hmid
                  rw [hz0, zero_mul, ZMod.val_zero, pow_zero]
            rw [hp, one_mul]
          · simp
        rw [hP0, hP2]
      rw [pauliExpectation_eq, hfix, inner_self_eq_norm_sq_to_K, hψ_norm]; simp
    have hS_card : S.card = 2 ^ b := by
      let mid : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ a ≤ i.val ∧ i.val < a + b
      have hmid_card : mid.card = b := by
        refine (Finset.card_bij (fun (i : Fin 5) _ ↦ i.val -
          a) ?_ ?_ ?_).trans (Finset.card_range b)
        · intro i hi; simp only [Finset.mem_range]; have := (Finset.mem_filter.mp hi).2; omega
        · intro i hi j hj h
          have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2
          exact Fin.ext (by omega)
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨⟨a + k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩
      have hbij : S.card = Fintype.card (mid → ZMod 2) := by
        refine Finset.card_bij (fun f _ i ↦ (f i.1).2) (fun _ _ ↦ mem_univ _) ?_ ?_
        · intro f₁ hf₁ f₂ hf₂ h
          have a1 := (Finset.mem_filter.mp hf₁).2
          have a2 := (Finset.mem_filter.mp hf₂).2
          ext i
          · rw [a1.1 i, a2.1 i]
          · by_cases hi : i ∈ mid
            · exact congrFun h ⟨i, hi⟩
            · have hni : ¬ (a ≤ i.val ∧ i.val < a + b) := fun hc ↦
                hi (Finset.mem_filter.mpr ⟨mem_univ i, hc⟩)
              rw [a1.2 i hni, a2.2 i hni]
        · intro g _
          refine ⟨fun i ↦ if h : i ∈ mid then (0, g ⟨i, h⟩) else (0, 0), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, mem_univ, true_and]
            refine ⟨fun i ↦ by split_ifs <;> rfl, fun i hi ↦ ?_⟩
            have hni : i ∉ mid := fun hm ↦ hi (Finset.mem_filter.mp hm).2
            simp [hni]
          · ext ⟨i, hi⟩; simp [hi]
      rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe, hmid_card]
    have h2b_le : 2 ^ b ≤ 2 := by
      calc
        2 ^ b = S.card := hS_card.symm
        _ ≤ (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
              ‖pauliExpectation ψ f‖ = 1).card := Finset.card_le_card hS_sub
        _ = (absPauliSpectrum ψ).count 1 := (absPauliSpectrum_count_eq_card ψ 1).symm
        _ = 2 := hcnt1
    have : b < 2 := by
      by_contra hge
      have : 4 ≤ 2 ^ b := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  -- Step 2: Rule out `b = 0` by showing `count 1 = 1 ≠ 2`.
  have hb_eq1 : b = 1 := by
    by_contra hne1
    have hb0 : b = 0 := by omega
    subst hb0
    exact cat5_rule_out_b_zero ha_le hα_ne hγ_ne hγ_le1 hψ_eq hψ_norm hcnt1
  subst hb_eq1
  -- Step 3: Split into orthogonal (`a = 1, b = 1`) and non-orthogonal (`a = 0, b = 1`).
  have ha_cases : a = 1 ∨ a = 0 := by omega
  rcases ha_cases with rfl | rfl
  · exact cat5_rule_out_orthogonal hγ_pos hγ_le1 hψ_eq hψ_norm hmem_spec hcnt0
  · -- Case `a = 0, b = 1`: `ψ = α (|0^5⟩ + γ |0+^4⟩)`.
    have hinner0 : ⟪ket (0 : Fin 5 → ZMod 2), canonicalTwoStabState 5 0 1⟫_ℂ = (4 : ℂ)⁻¹ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 5 → ZMod 2)]
      · rw [ket_apply, canonicalTwoStabState_apply]
        have h4 : (Real.sqrt ((2 : ℝ) ^ (5 - 0 - 1)) : ℂ) = 4 := by
          have : Real.sqrt ((2 : ℝ) ^ (5 - 0 - 1)) = 4 := by
            rw [show (2 : ℝ) ^ (5 - 0 - 1) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          exact_mod_cast this
        simp [h4]
      · intro x _ hx; rw [ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
    set D : ℝ := 1 + ‖γ‖ ^ 2 + γ.re / 2 with hD
    have hD_pos : 0 < D := by
      have hre : -‖γ‖ ≤ γ.re := by linarith [neg_abs_le γ.re, Complex.abs_re_le_norm γ]
      nlinarith [hD, sq_nonneg (‖γ‖ - 1 / 4)]
    have hα_sq : ‖α‖ ^ 2 = D⁻¹ := by
      have hn2 : ‖canonicalTwoStabState 5 0 1‖ = 1 :=
        (isStabilizerState_canonicalTwoStabState (by omega : 0 + 1 ≤ 5)).norm_eq_one
      have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
      have h0_eq : ⟪ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 0 1,
          ket 0 + γ • canonicalTwoStabState 5 0 1⟫_ℂ = (D : ℂ) := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
          inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K, norm_ket, hn2,
          ← inner_conj_symm (canonicalTwoStabState 5 0 1) (ket 0), hinner0]
        have hγ2 : γ * (starRingEnd ℂ) γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← mul_assoc, hγ2, map_inv₀, map_ofNat]
        simp only [D]; push_cast
        have hre : γ + (starRingEnd ℂ) γ = 2 * (γ.re : ℂ) := by
          simpa [Complex.ofReal_mul] using Complex.add_conj γ
        linear_combination (4 : ℂ)⁻¹ * hre
      rw [hψ_eq, inner_smul_left, inner_smul_right, h0_eq, ← mul_assoc,
        mul_comm ((starRingEnd ℂ) α),
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hreal : ‖α‖ ^ 2 * D = 1 := by exact_mod_cast h1
      field_simp [ne_of_gt hD_pos]; linarith
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hZ1X2 : ‖pauliExpectation ψ
        (fun i ↦ if i = 1 then (0, 1) else if i = 2 then (1, 0) else (0, 0))‖ =
        |γ.re| / (2 * D) := by
      have hform := pauliExpectation_two_stab_formula (a := 0) (b := 1) α γ
        (fun i ↦ if i = 1 then (0, 1) else if i = 2 then (1, 0) else (0, 0))
      rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
        inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
        inner_hermitianPauli_prodState] at hform
      rw [hform]
      simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        show (0 : Fin 5) ≠ 1 by decide,
        show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
        show (4 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide,
        show (3 : Fin 5) ≠ 2 by decide,
        show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte,
        Nat.not_lt_zero, show (0 : ℕ) < 0 + 1 by omega, show ¬ (1 : ℕ) < 0 + 1 by omega,
        show ¬ (2 : ℕ) < 0 + 1 by omega, show ¬ (3 : ℕ) < 0 + 1 by omega,
        show ¬ (4 : ℕ) < 0 + 1 by omega,
        single_std_pauli_00, single_std_pauli_pp, single_std_pauli_0p,
        Prod.mk.injEq, h01, h10, and_false, false_and, and_self]
      simp only [mul_zero, zero_add, add_zero, mul_one, one_mul]
      have h4 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) := by
        rw [inv_sqrt2_sq_sm, mul_assoc, inv_sqrt2_sq_sm]; norm_num
      rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹), hα_sq]
      field_simp [ne_of_gt hD_pos]; ring
    have hY1 : ‖pauliExpectation ψ (fun i ↦ if i = 1 then (1, 1) else (0, 0))‖ =
        |γ.im| / (2 * D) := by
      have hform := pauliExpectation_two_stab_formula (a := 0) (b := 1) α γ
        (fun i ↦ if i = 1 then (1, 1) else (0, 0))
      rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
        inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
        inner_hermitianPauli_prodState] at hform
      rw [hform]
      simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        show (0 : Fin 5) ≠ 1 by decide,
        show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
        show (4 : Fin 5) ≠ 1 by decide, ↓reduceIte,
        Nat.not_lt_zero, show (0 : ℕ) < 0 + 1 by omega, show ¬ (1 : ℕ) < 0 + 1 by omega,
        show ¬ (2 : ℕ) < 0 + 1 by omega, show ¬ (3 : ℕ) < 0 + 1 by omega,
        show ¬ (4 : ℕ) < 0 + 1 by omega,
        single_std_pauli_00, single_std_pauli_pp, single_std_pauli_0p,
        Prod.mk.injEq, h01, h10, and_self]
      simp only [mul_zero, zero_add, add_zero, mul_one, one_mul]
      have h4 : (((Real.sqrt 2 : ℂ)⁻¹) * -Complex.I) * ((Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) =
          ((4⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
        have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) = (4 : ℂ)⁻¹ := by
          rw [inv_sqrt2_sq_sm]; norm_num
        push_cast; linear_combination -Complex.I * hsq
      rw [h4, show γ * (((4⁻¹ : ℝ) : ℂ) * -Complex.I) = (γ * -Complex.I) * ((4⁻¹ : ℝ) : ℂ) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹), hα_sq]
      field_simp [ne_of_gt hD_pos]; ring
    have hr2_eq : ‖γ‖ ^ 2 = γ.re ^ 2 + γ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hZ1X2_mem := hmem_spec (fun i ↦ if i = 1 then (0, 1) else if i = 2 then (1, 0) else (0, 0))
    have hY1_mem := hmem_spec (fun i ↦ if i = 1 then (1, 1) else (0, 0))
    rw [hZ1X2] at hZ1X2_mem; rw [hY1] at hY1_mem
    have hD_def : D = 1 + γ.re ^ 2 + γ.im ^ 2 + γ.re / 2 := by simp only [D, hr2_eq]; ring
    rw [hD_def] at hZ1X2_mem hY1_mem
    have hγ_cand : (γ.re = -1 / 2 ∧ γ.im = 0) ∨ (γ.re = 0 ∧ (γ.im = 1 ∨ γ.im = -1)) :=
      cat5_nonorth_gamma_cases (by nlinarith [sq_pos_of_pos hγ_pos])
        (by nlinarith [hγ_le1, norm_nonneg γ]) hZ1X2_mem hY1_mem
    rcases hγ_cand with ⟨hre, him⟩ | ⟨hre, him⟩
    · -- Rule out `γ = -1/2` via `⟨ψ | Z_1 | ψ⟩ = 3/4 ∉ {0, 1/4, 1/2, 1}`!
      have hZ1 : ‖pauliExpectation ψ (fun i ↦ if i = 1 then (0, 1) else (0, 0))‖ = 3 / 4 := by
        have hform := pauliExpectation_two_stab_formula (a := 0) (b := 1) α γ
          (fun i ↦ if i = 1 then (0, 1) else (0, 0))
        rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
          inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
          inner_hermitianPauli_prodState] at hform
        rw [hform]
        simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
          show (0 : Fin 5) ≠ 1 by decide,
          show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
          show (4 : Fin 5) ≠ 1 by decide, ↓reduceIte,
          Nat.not_lt_zero, show (0 : ℕ) < 0 + 1 by omega, show ¬ (1 : ℕ) < 0 + 1 by omega,
          show ¬ (2 : ℕ) < 0 + 1 by omega, show ¬ (3 : ℕ) < 0 + 1 by omega,
          show ¬ (4 : ℕ) < 0 + 1 by omega,
          single_std_pauli_00, single_std_pauli_pp, single_std_pauli_0p,
          Prod.mk.injEq, h01, h10, false_and, and_self]
        simp only [mul_zero, add_zero, mul_one, one_mul]
        have h4 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) := by
          rw [inv_sqrt2_sq_sm, mul_assoc, inv_sqrt2_sq_sm]; norm_num
        rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
        have hD1 : D = 1 := by simp only [D, hr2_eq, hre, him]; norm_num
        rw [hα_sq, hD1]; norm_num
      have hZ1_mem := hmem_spec (fun i ↦ if i = 1 then (0, 1) else (0, 0))
      rw [hZ1] at hZ1_mem
      rcases hZ1_mem with h | h | h | h <;> norm_num at h
    · -- Rule out `γ = ±i`: zero count is `722 ≠ 782`!
      have hγ_norm1 : ‖γ‖ ^ 2 = 1 := by
        rw [hr2_eq, hre]; rcases him with h | h <;> rw [h] <;> norm_num
      have hcnt0_722 : (absPauliSpectrum ψ).count 0 = 722 := by
        rw [absPauliSpectrum_count_eq_card]
        let nzPred : (Fin 5 → ZMod 2 × ZMod 2) → Prop := fun f ↦
          (f 0).1 = 0 ∧
            ((∀ i : Fin 5, 1 ≤ i.val → (f i).1 = 0) ∨
             (∀ i : Fin 5, 1 ≤ i.val → (f i).2 = 0) ∨
             Odd (Finset.univ.filter fun i : Fin 5 ↦ 1 ≤ i.val ∧ f i = (1, 1)).card)
        have hnz_iff : ∀ f : Fin 5 → ZMod 2 × ZMod 2,
            pauliExpectation ψ f ≠ 0 ↔ nzPred f := fun f ↦ by
          have hform := pauliExpectation_two_stab_formula (a := 0) (b := 1) α γ f
          rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
            inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
            inner_hermitianPauli_prodState, hγ_norm1] at hform
          have hαc_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hα_ne)))
          rw [hform, mul_ne_zero_iff, and_iff_right hαc_ne, Complex.ofReal_one, one_mul]
          by_cases hf0 : (f 0).1 = 0
          · simp only [nzPred, hf0, true_and]
            have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) =
                if ∀ i : Fin 5, 1 ≤ i.val → (f i).1 = 0 then 1 else 0 := by
              split_ifs with h
              · refine Finset.prod_eq_one fun i _ ↦ ?_
                rw [single_std_pauli_00]
                fin_cases i
                · simp [hf0]
                · simp [h 1 (by decide)]
                · simp [h 2 (by decide)]
                · simp [h 3 (by decide)]
                · simp [h 4 (by decide)]
              · push Not at h; obtain ⟨i, _, hi⟩ := h
                exact Finset.prod_eq_zero (mem_univ i) (by rw [single_std_pauli_00]; simp [hi])
            have hd2 : (∏ i : Fin 5,
                ⟪if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus,
                  (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus)⟫_ℂ) =
                if ∀ i : Fin 5, 1 ≤ i.val → (f i).2 = 0 then 1 else 0 := by
              split_ifs with h
              · refine Finset.prod_eq_one fun i _ ↦ ?_
                fin_cases i
                · simp [single_std_pauli_00, hf0]
                · simp [single_std_pauli_pp, h 1 (by decide)]
                · simp [single_std_pauli_pp, h 2 (by decide)]
                · simp [single_std_pauli_pp, h 3 (by decide)]
                · simp [single_std_pauli_pp, h 4 (by decide)]
              · push Not at h; obtain ⟨i, hi_ge, hi⟩ := h
                have hnot1 : ¬ i.val < 0 + 1 := by omega
                exact Finset.prod_eq_zero (mem_univ i) (by
                  simp [hnot1, single_std_pauli_pp, hi])
            let nY := (Finset.univ.filter fun i : Fin 5 ↦ 1 ≤ i.val ∧ f i = (1, 1)).card
            have hcross : (∏ i : Fin 5,
                ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                  (if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus)⟫_ℂ) =
                ((4⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ nY := by
              rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin 5))]
              have h0 : ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f 0)).toLin
                  (if (0 : Fin 5).val < 0 then ket1 else if (0 : Fin 5).val < 0 +
                    1 then ket0 else ketPlus)⟫_ℂ = 1 := by
                simp [single_std_pauli_00, hf0]
              rw [h0, one_mul]
              have hfac : ∀ i ∈ Finset.univ.erase (0 : Fin 5),
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus)⟫_ℂ =
                    ((Real.sqrt 2 : ℂ)⁻¹) * (if f i = (1, 1) then -Complex.I else 1) :=
                      fun i hi ↦ by
                have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                have hnot1 : ¬ i.val < 0 + 1 := by omega
                simp [hnot1, single_std_pauli_0p]
              rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
              have h4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ (5 - 1) = ((4⁻¹ : ℝ) : ℂ) := by
                rw [show (5 - 1 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq, inv_sqrt2_sq_sm]; norm_num
              rw [h4]; congr 1
              rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (0 : Fin 5))
                (fun i : Fin 5 ↦ f i = (1, 1))]
              have hfil_eq : (Finset.univ.erase (0 : Fin 5)).filter (fun i : Fin 5 ↦ f i = (1, 1)) =
                  Finset.univ.filter fun i : Fin 5 ↦ 1 ≤ i.val ∧ f i = (1, 1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_erase, mem_univ, and_true, true_and]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by intro h; subst h; omega,
                  h2⟩⟩
              have ha : (∏ i ∈ (Finset.univ.erase (0 : Fin 5)).filter (fun i : Fin 5 ↦ f i =
                (1, 1)),
                  if f i = (1, 1) then (-Complex.I) else 1) = (-Complex.I) ^ nY := by
                calc
                  _ = ∏ _i ∈ (Finset.univ.erase (0 : Fin 5)).filter (fun i : Fin 5 ↦ f i = (1, 1)),
                        (-Complex.I) := Finset.prod_congr rfl fun i hi ↦ by
                        simp [(Finset.mem_filter.mp hi).2]
                  _ = (-Complex.I) ^ ((Finset.univ.erase (0 : Fin 5)).filter
                        (fun i : Fin 5 ↦ f i = (1, 1))).card := Finset.prod_const _
                  _ = _ := by rw [hfil_eq]
              have hb : (∏ i ∈ (Finset.univ.erase (0 : Fin 5)).filter (fun i : Fin 5 ↦ ¬ f i =
                (1, 1)),
                  if f i = (1, 1) then (-Complex.I) else 1) = 1 :=
                Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              rw [ha, hb, mul_one]
            rw [hd1, hd2, hcross, show γ * (((4⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ nY) =
                (γ * (-Complex.I) ^ nY) * ((4⁻¹ : ℝ) : ℂ) by ring,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            have hγ_eq : γ = (γ.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
            have hre_cross : (γ * (-Complex.I) ^ nY).re =
                if Odd nY then γ.im * (-1 : ℝ) ^ (nY / 2) else 0 := by
              rw [hγ_eq]
              have hnY_le : nY ≤ 5 := by
                simpa [nY] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 5 ↦ 1 ≤ i.val ∧
                  f i = (1, 1))
              set k := nY
              interval_cases k
              · simp
              · simp [show Odd 1 from ⟨0, rfl⟩]
              · rw [neg_sq, Complex.I_sq]; simp
              · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, neg_sq, Complex.I_sq, pow_one]
                simp [show Odd 3 from ⟨1, rfl⟩]
              · have h4i : (-Complex.I : ℂ) ^ 4 = 1 := by
                  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
                rw [h4i]; simp [show ¬ Odd 4 by decide]
              · have h5i : (-Complex.I : ℂ) ^ 5 = -Complex.I := by
                  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one,
                    show (-Complex.I : ℂ) ^ 4 = 1 by
                      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num,
                    one_mul]
                rw [h5i]; simp [show Odd 5 from ⟨2, rfl⟩]
            rw [hre_cross]
            by_cases hodd : Odd nY
            · have hposY : 0 < nY := by rcases hodd with ⟨k, hk⟩; omega
              obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hposY
              have hi₀' := (Finset.mem_filter.mp hi₀).2
              have hnot1 : ¬ ∀ i : Fin 5, 1 ≤ i.val → (f i).1 = 0 := fun h ↦ by
                have := h i₀ hi₀'.1; simp [hi₀'.2] at this
              have hnot2 : ¬ ∀ i : Fin 5, 1 ≤ i.val → (f i).2 = 0 := fun h ↦ by
                have := h i₀ hi₀'.1; simp [hi₀'.2] at this
              simp only [hodd, hnot1, hnot2, ↓reduceIte, add_zero, zero_add]
              have hnz : (2 : ℂ) * ((γ.im * (-1 : ℝ) ^ (nY / 2) * (4⁻¹ : ℝ) : ℝ) : ℂ) ≠ 0 := by
                refine mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (mul_ne_zero
                  (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) (by norm_num)))
                rcases him with h | h <;> rw [h] <;> norm_num
              exact iff_of_true hnz (Or.inr (Or.inr hodd))
            · simp only [hodd, ↓reduceIte, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
              split_ifs with h1 h2 h2
              · exact iff_of_true (by norm_num) (Or.inl h1)
              · rw [add_zero]; exact iff_of_true one_ne_zero (Or.inl h1)
              · rw [zero_add]; exact iff_of_true one_ne_zero (Or.inr (Or.inl h2))
              · rw [add_zero]
                exact iff_of_false (not_not.mpr rfl) fun hor ↦ by
                  rcases hor with hl | hr | ho
                  · exact h1 hl
                  · exact h2 hr
                  · exact hodd ho
          · simp only [nzPred, hf0, false_and, iff_false, not_not]
            have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) =
              0 :=
              Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [single_std_pauli_00, hf0])
            have hd2 : (∏ i : Fin 5,
                ⟪if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus,
                  (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
              Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [single_std_pauli_00, hf0])
            have hcross : (∏ i : Fin 5,
                ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                  (if i.val < 0 then ket1 else if i.val < 0 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
              Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [single_std_pauli_00, hf0])
            rw [hd1, hd2, hcross]; simp
        -- Count `nzPred`: `2 * (31 + 120) = 302`, so zero count is `1024 - 302 = 722`.
        let e4 : (Fin 5 → ZMod 2 × ZMod 2) ≃ (ZMod 2 × ZMod 2) × (Fin 4 → ZMod 2 × ZMod 2) :=
          { toFun := fun f ↦ (f 0, fun j ↦ f ⟨j.val + 1, by omega⟩)
            invFun := fun t i ↦ if i = 0 then t.1 else t.2 ⟨i.val - 1, by omega⟩
            left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
            right_inv := fun ⟨a, g⟩ ↦ by ext <;> rfl }
        let p0_iz : Finset (ZMod 2 × ZMod 2) := {(0, 0), (0, 1)}
        let tailNZ : Finset (Fin 4 → ZMod 2 × ZMod 2) :=
          Finset.univ.filter fun g ↦
            (∀ j : Fin 4, (g j).1 = 0) ∨ (∀ j : Fin 4, (g j).2 = 0) ∨
              Odd (Finset.univ.filter fun j : Fin 4 ↦ g j = (1, 1)).card
        have hcard_tail : tailNZ.card = 151 := by
          let e22 : (Fin 4 → ZMod 2 × ZMod 2) ≃
              (Fin 2 → ZMod 2 × ZMod 2) × (Fin 2 → ZMod 2 × ZMod 2) :=
            { toFun := fun g ↦ (fun j ↦ g ⟨j.val, by omega⟩, fun j ↦ g ⟨j.val + 2, by omega⟩)
              invFun := fun t j ↦ if h : j.val < 2 then t.1 ⟨j.val, h⟩ else
                t.2 ⟨j.val - 2, by omega⟩
              left_inv := fun g ↦ funext fun j ↦ by fin_cases j <;> rfl
              right_inv := fun ⟨a, b⟩ ↦ by ext j <;> fin_cases j <;> rfl }
          let pA2 : Finset (Fin 2 → ZMod 2 × ZMod 2) :=
            Finset.univ.filter fun g ↦ ∀ j : Fin 2, (g j).1 = 0
          let pB2 : Finset (Fin 2 → ZMod 2 × ZMod 2) :=
            Finset.univ.filter fun g ↦ ∀ j : Fin 2, (g j).2 = 0
          let pO2 : Finset (Fin 2 → ZMod 2 × ZMod 2) :=
            Finset.univ.filter fun g ↦ Odd (Finset.univ.filter fun j : Fin 2 ↦ g j = (1, 1)).card
          let pE2 : Finset (Fin 2 → ZMod 2 × ZMod 2) :=
            Finset.univ.filter fun g ↦ ¬ Odd (Finset.univ.filter fun j : Fin 2 ↦ g j = (1, 1)).card
          let A4 := pA2 ×ˢ pA2
          let B4 := pB2 ×ˢ pB2
          let C4 := (pO2 ×ˢ pE2) ∪ (pE2 ×ˢ pO2)
          have hcnt_split : ∀ g : Fin 4 → ZMod 2 × ZMod 2,
              (Finset.univ.filter fun j : Fin 4 ↦ g j = (1, 1)).card =
                (Finset.univ.filter fun j : Fin 2 ↦ g ⟨j.val, by omega⟩ = (1, 1)).card +
                (Finset.univ.filter fun j : Fin 2 ↦ g ⟨j.val + 2, by omega⟩ = (1, 1)).card := by
            intro g
            let L := Finset.univ.filter fun j : Fin 4 ↦ j.val < 2 ∧ g j = (1, 1)
            let R := Finset.univ.filter fun j : Fin 4 ↦ 2 ≤ j.val ∧ g j = (1, 1)
            have hun : (Finset.univ.filter fun j : Fin 4 ↦ g j = (1, 1)) = L ∪ R := by
              ext j; simp only [L, R, Finset.mem_union, Finset.mem_filter, mem_univ, true_and]
              constructor
              · intro hj; by_cases h2 : j.val < 2
                · exact Or.inl ⟨h2, hj⟩
                · exact Or.inr ⟨by omega, hj⟩
              · rintro (⟨_, hj⟩ | ⟨_, hj⟩) <;> exact hj
            have hdisj : Disjoint L R := by
              rw [Finset.disjoint_left]; intro j h1 h2
              have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
              omega
            have hL : L.card =
                (Finset.univ.filter fun j : Fin 2 ↦ g ⟨j.val, by omega⟩ = (1, 1)).card := by
              refine Finset.card_bij (fun (j : Fin 4) hj ↦
                  (⟨j.val, (Finset.mem_filter.mp hj).2.1⟩ : Fin 2)) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
              · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := 2)) h)
              · intro j hj
                exact ⟨⟨j.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            have hR : R.card =
                (Finset.univ.filter fun j : Fin 2 ↦ g ⟨j.val + 2, by omega⟩ = (1, 1)).card := by
              refine Finset.card_bij (fun (j : Fin 4) hj ↦
                  (⟨j.val - 2, by have := (Finset.mem_filter.mp hj).2.1; omega⟩ : Fin 2)) ?_ ?_ ?_
              · intro j hj
                have h := (Finset.mem_filter.mp hj).2
                exact Finset.mem_filter.mpr ⟨mem_univ _, by
                  simpa [show j.val - 2 + 2 = j.val by omega] using h.2⟩
              · intro a ha b hb h
                have h1 := (Finset.mem_filter.mp ha).2.1; have h2 := (Finset.mem_filter.mp hb).2.1
                exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                exact ⟨⟨j.val + 2, by omega⟩,
                  Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩,
                  Fin.ext rfl⟩
            rw [hun, Finset.card_union_of_disjoint hdisj, hL, hR]
          have hbij2 : tailNZ.card = ((A4 ∪ B4) ∪ C4).card := by
            refine Finset.card_bij (fun g _ ↦ e22 g) ?_ (fun _ _ _ _ h ↦ e22.injective h) ?_
            · intro g hg
              have hp := (Finset.mem_filter.mp hg).2
              change (fun j : Fin 2 ↦ g ⟨j.val, by omega⟩,
                  fun j : Fin 2 ↦ g ⟨j.val + 2, by omega⟩) ∈ (A4 ∪ B4) ∪ C4
              simp only [Finset.mem_union, Finset.mem_product, A4, B4, C4, pA2, pB2, pO2, pE2,
                Finset.mem_filter, mem_univ, true_and]
              rcases hp with h1 | h2 | h3
              · left; left; exact ⟨fun j ↦ h1 _, fun j ↦ h1 _⟩
              · left; right; exact ⟨fun j ↦ h2 _, fun j ↦ h2 _⟩
              · right; rw [hcnt_split g, Nat.odd_add] at h3
                by_cases ho : Odd (Finset.univ.filter fun j : Fin 2 ↦ g ⟨j.val, by omega⟩ =
                    (1, 1)).card
                · left; exact ⟨ho, Nat.not_odd_iff_even.mpr (h3.mp ho)⟩
                · right; exact ⟨ho, by_contra fun he ↦ ho (h3.mpr (Nat.not_odd_iff_even.mp he))⟩
            · intro t ht
              refine ⟨e22.symm t, ?_, e22.apply_symm_apply t⟩
              simp only [Finset.mem_union, Finset.mem_product, A4, B4, C4, pA2, pB2, pO2, pE2,
                Finset.mem_filter, mem_univ, true_and] at ht
              rw [Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩
              change (∀ j : Fin 4, (if h : j.val < 2 then t.1 ⟨j.val, h⟩ else
                  t.2 ⟨j.val - 2, by omega⟩).1 = 0) ∨
                (∀ j : Fin 4, (if h : j.val < 2 then t.1 ⟨j.val, h⟩ else
                  t.2 ⟨j.val - 2, by omega⟩).2 = 0) ∨
                Odd (Finset.univ.filter fun j : Fin 4 ↦
                  (if h : j.val < 2 then t.1 ⟨j.val, h⟩ else t.2 ⟨j.val - 2, by omega⟩) =
                    (1, 1)).card
              rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; intro j; split_ifs with hj
                · exact h1 _
                · exact h2 _
              · right; left; intro j; split_ifs with hj
                · exact h1 _
                · exact h2 _
              · right; right
                rw [hcnt_split (fun j ↦ if h : j.val < 2 then t.1 ⟨j.val, h⟩ else
                  t.2 ⟨j.val - 2, by omega⟩), Nat.odd_add]
                have hL : (Finset.univ.filter fun j : Fin 2 ↦
                    (if h : (⟨j.val, by omega⟩ : Fin 4).val < 2 then t.1 ⟨j.val, h⟩ else
                      t.2 ⟨j.val - 2, by omega⟩) = (1, 1)) =
                    Finset.univ.filter fun j : Fin 2 ↦ t.1 j = (1, 1) := by
                  ext j; simp [show j.val ≤ 1 by omega]
                have hR : (Finset.univ.filter fun j : Fin 2 ↦
                    (if h : (⟨j.val + 2, by omega⟩ : Fin 4).val < 2 then t.1 ⟨j.val + 2, h⟩ else
                      t.2 ⟨j.val + 2 - 2, by omega⟩) = (1, 1)) =
                    Finset.univ.filter fun j : Fin 2 ↦ t.2 j = (1, 1) := by
                  ext j; simp
                rw [hL, hR]; exact iff_of_true h1 (Nat.not_odd_iff_even.mp h2)
              · right; right
                rw [hcnt_split (fun j ↦ if h : j.val < 2 then t.1 ⟨j.val, h⟩ else
                  t.2 ⟨j.val - 2, by omega⟩), Nat.odd_add]
                have hL : (Finset.univ.filter fun j : Fin 2 ↦
                    (if h : (⟨j.val, by omega⟩ : Fin 4).val < 2 then t.1 ⟨j.val, h⟩ else
                      t.2 ⟨j.val - 2, by omega⟩) = (1, 1)) =
                    Finset.univ.filter fun j : Fin 2 ↦ t.1 j = (1, 1) := by
                  ext j; simp [show j.val ≤ 1 by omega]
                have hR : (Finset.univ.filter fun j : Fin 2 ↦
                    (if h : (⟨j.val + 2, by omega⟩ : Fin 4).val < 2 then t.1 ⟨j.val + 2, h⟩ else
                      t.2 ⟨j.val + 2 - 2, by omega⟩) = (1, 1)) =
                    Finset.univ.filter fun j : Fin 2 ↦ t.2 j = (1, 1) := by
                  ext j; simp
                rw [hL, hR]; exact iff_of_false h1 (Nat.not_even_iff_odd.mpr h2)
          have hdisj_AB_C : Disjoint (A4 ∪ B4) C4 := by
            rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
            simp only [Finset.mem_union, Finset.mem_product, A4, B4, C4, pA2, pB2, pO2, pE2,
              Finset.mem_filter, mem_univ, true_and] at h1 h2
            have hnoY : ∀ w : Fin 2 → ZMod 2 × ZMod 2,
                ((∀ j, (w j).1 = 0) ∨ (∀ j, (w j).2 = 0)) →
                ¬ Odd (Finset.univ.filter fun j : Fin 2 ↦ w j = (1, 1)).card := by
              intro w hw hodd
              have hpos : 0 < (Finset.univ.filter fun j : Fin 2 ↦ w j = (1, 1)).card := by
                rcases hodd with ⟨k, hk⟩; omega
              obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
              have hj' := (Finset.mem_filter.mp hj).2
              rcases hw with h | h <;> have := h j <;> simp [hj'] at this
            rcases h2 with ⟨ho, _⟩ | ⟨_, ho⟩
            · exact hnoY u
                (by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]) ho
            · exact hnoY v
                (by rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]) ho
          have hdisj_C : Disjoint (pO2 ×ˢ pE2) (pE2 ×ˢ pO2) := by
            rw [Finset.disjoint_left]; intro ⟨u, _⟩ h1 h2
            simp only [Finset.mem_product, pO2, pE2, Finset.mem_filter, mem_univ, true_and] at h1 h2
            exact h2.1 h1.1
          have hinter_AB : A4 ∩ B4 = {(0, 0)} := by
            ext ⟨u, v⟩
            simp only [Finset.mem_inter, Finset.mem_product, A4, B4, pA2, pB2, Finset.mem_filter,
              mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hu1, hv1⟩, ⟨hu2, hv2⟩⟩
              exact ⟨funext fun j ↦ Prod.ext (hu1 j) (hu2 j),
                funext fun j ↦ Prod.ext (hv1 j) (hv2 j)⟩
            · rintro ⟨rfl, rfl⟩; simp
          have hAB_card : (A4 ∪ B4).card = 31 := by
            have h := Finset.card_union_add_card_inter A4 B4
            have hA : A4.card = 16 := by
              simp only [A4, Finset.card_product, show pA2.card = 4 by decide]
            have hB : B4.card = 16 := by
              simp only [B4, Finset.card_product, show pB2.card = 4 by decide]
            rw [hinter_AB, Finset.card_singleton, hA, hB] at h
            omega
          have hC_card : C4.card = 120 := by
            rw [Finset.card_union_of_disjoint hdisj_C]
            simp only [Finset.card_product, show pO2.card = 6 by decide,
              show pE2.card = 10 by decide]
          rw [hbij2, Finset.card_union_of_disjoint hdisj_AB_C, hAB_card, hC_card]
        have hnz_card : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
            ‖pauliExpectation ψ f‖ ≠ 0).card = 302 := by
          have h1 : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
              ‖pauliExpectation ψ f‖ ≠ 0) = Finset.univ.filter nzPred := by
            ext f; simp only [Finset.mem_filter, mem_univ, true_and, norm_ne_zero_iff]
            exact hnz_iff f
          rw [h1]
          have hbij : (Finset.univ.filter nzPred).card = (p0_iz ×ˢ tailNZ).card := by
            refine Finset.card_bij (fun f _ ↦ e4 f) ?_ (fun _ _ _ _ h ↦ e4.injective h) ?_
            · intro f hf
              have hp := (Finset.mem_filter.mp hf).2
              change (f 0, fun j : Fin 4 ↦ f ⟨j.val + 1, by omega⟩) ∈ p0_iz ×ˢ tailNZ
              simp only [Finset.mem_product, p0_iz, tailNZ, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_filter, mem_univ, true_and]
              refine ⟨?_, ?_⟩
              · have hp0 := hp.1
                rcases pauli_pair_cases (f 0) with e | e | e | e <;> simp [e] at hp0 ⊢
              · rcases hp.2 with h1 | h2 | h3
                · left; intro j; exact h1 ⟨j.val + 1, by omega⟩ (by dsimp; omega)
                · right; left; intro j; exact h2 ⟨j.val + 1, by omega⟩ (by dsimp; omega)
                · right; right
                  have hceq : (Finset.univ.filter fun j : Fin 4 ↦ f ⟨j.val + 1, by omega⟩ =
                    (1, 1)).card =
                      (Finset.univ.filter fun i : Fin 5 ↦ 1 ≤ i.val ∧ f i = (1, 1)).card := by
                    refine Finset.card_bij (fun (j : Fin 4) _ ↦ (⟨j.val +
                      1, by omega⟩ : Fin 5)) ?_ ?_ ?_
                    · intro j hj; simp only [Finset.mem_filter, mem_univ, true_and] at hj ⊢
                      exact ⟨by omega, hj⟩
                    · intro a _ b _ h
                      exact Fin.ext (by have hval := congrArg Fin.val h; dsimp at hval; omega)
                    · intro i hi; simp only [Finset.mem_filter, mem_univ, true_and] at hi
                      exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by
                        simpa [show i.val - 1 + 1 = i.val by omega] using hi.2⟩,
                        Fin.ext (by dsimp; omega)⟩
                  rwa [hceq]
            · intro t ht
              refine ⟨e4.symm t, ?_, e4.apply_symm_apply t⟩
              simp only [Finset.mem_product, p0_iz, tailNZ, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_filter, mem_univ, true_and] at ht ⊢
              change nzPred (fun i ↦ if i = 0 then t.1 else t.2 ⟨i.val - 1, by omega⟩)
              simp only [nzPred]
              refine ⟨by rcases ht.1 with h | h <;> simp [h], ?_⟩
              rcases ht.2 with h1 | h2 | h3
              · left; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                simp only [hi0, ↓reduceIte]; exact h1 ⟨i.val - 1, by omega⟩
              · right; left; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                simp only [hi0, ↓reduceIte]; exact h2 ⟨i.val - 1, by omega⟩
              · right; right
                have hceq : (Finset.univ.filter fun i : Fin 5 ↦
                      1 ≤ i.val ∧ (if i = 0 then t.1 else t.2 ⟨i.val - 1, by omega⟩) =
                        (1, 1)).card =
                    (Finset.univ.filter fun j : Fin 4 ↦ t.2 j = (1, 1)).card := by
                  refine Finset.card_bij (fun (i : Fin 5) hi ↦
                      (⟨i.val - 1, by have :=
                        (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin 4)) ?_ ?_ ?_
                  · intro i hi
                    have h := (Finset.mem_filter.mp hi).2
                    have hne0 : i ≠ 0 := by intro h0; subst h0; omega
                    simp only [hne0, ↓reduceIte] at h
                    exact Finset.mem_filter.mpr ⟨mem_univ _, h.2⟩
                  · intro a ha b hb h
                    have ha1 := (Finset.mem_filter.mp ha).2.1
                    have hb1 := (Finset.mem_filter.mp hb).2.1
                    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                  · intro j hj
                    refine ⟨⟨j.val +
                      1, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega, ?_⟩,
                      Fin.ext rfl⟩
                    have hne0 : (⟨j.val + 1, by omega⟩ : Fin 5) ≠ 0 := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simpa [hne0] using (Finset.mem_filter.mp hj).2
                rwa [hceq]
          rw [hbij, Finset.card_product, show p0_iz.card = 2 by decide, hcard_tail]
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 5 → ZMod 2 × ZMod 2)))
          (p := fun f ↦ ‖pauliExpectation ψ f‖ = 0)
        have hcard_univ : (Finset.univ : Finset (Fin 5 → ZMod 2 × ZMod 2)).card = 1024 := by
          simp [Fintype.card_prod, ZMod.card]
        have hnz_eq : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
            ¬ ‖pauliExpectation ψ f‖ = 0).card = 302 := hnz_card
        rw [hcard_univ, hnz_eq] at htot
        omega
      omega

/-- Exact value `χ(cat_5) = 3` (`main.tex:309, 329`). -/
theorem stabilizerRank_magicCat_five_eq : stabilizerRank (magicCat 5) = 3 := by
  have hle : stabilizerRank (magicCat 5) ≤ 3 :=
    (stabilizerRank_magicCat_le_succ 5).trans stabilizerRank_magicCat_six_le
  have hgt := lemma_cat5_rank_gt_two
  omega

/-- Exact value `χ(cat_6) = 3` (`main.tex:178, 329`). -/
theorem stabilizerRank_magicCat_six_eq : stabilizerRank (magicCat 6) = 3 := by
  have hle := stabilizerRank_magicCat_six_le
  have hge : 3 ≤ stabilizerRank (magicCat 6) := by
    rw [← stabilizerRank_magicCat_five_eq]; exact stabilizerRank_magicCat_le_succ 5
  omega

end AppendixLemma2

/-! ### 4. Table 1 summary and non-vacuity witnesses -/

section Table1AndWitnesses

/-- **Table 1** (`main.tex:163-173`): all exact values and upper bounds for `χ(cat_m)` and
`χ(T^{⊗ m})` (`2 ≤ m ≤ 8`). -/
theorem table1_small_stabilizer_ranks :
    stabilizerRank (magicCat 2) = 1 ∧
    stabilizerRank (magicCat 3) = 2 ∧
    stabilizerRank (magicCat 4) = 2 ∧
    stabilizerRank (magicCat 5) = 3 ∧
    stabilizerRank (magicCat 6) = 3 ∧
    stabilizerRank (magicCat 7) ≤ 6 ∧
    stabilizerRank (magicCat 8) ≤ 6 ∧
    stabilizerRank (tensorPow magicT 2) = 2 ∧
    stabilizerRank (tensorPow magicT 3) ≤ 3 ∧
    stabilizerRank (tensorPow magicT 4) ≤ 4 ∧
    stabilizerRank (tensorPow magicT 5) ≤ 6 ∧
    stabilizerRank (tensorPow magicT 6) ≤ 6 ∧
    stabilizerRank (tensorPow magicT 7) ≤ 12 ∧
    stabilizerRank (tensorPow magicT 8) ≤ 12 := by
  refine ⟨stabilizerRank_magicCat_two, stabilizerRank_magicCat_three_eq,
    stabilizerRank_magicCat_four_eq, stabilizerRank_magicCat_five_eq,
    stabilizerRank_magicCat_six_eq, stabilizerRank_magicCat_seven_le,
    stabilizerRank_magicCat_eight_le, stabilizerRank_magicT_two,
    stabilizerRank_magicT_three_le, ?_, ?_, stabilizerRank_magicT_six_le, ?_, ?_⟩
  · exact (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
      (by rw [stabilizerRank_magicCat_four_eq])
  · exact (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
      (by rw [stabilizerRank_magicCat_five_eq])
  · exact (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
      (by have := stabilizerRank_magicCat_seven_le; omega)
  · exact (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
      (by have := stabilizerRank_magicCat_eight_le; omega)

/-- Non-vacuity witness for **Theorem 4** (`code bound thm`): the 6-bit repetition code `L_6`
satisfies `2 * finrank L_6 < 6` and `|L̂_6⟩ = |cat_6⟩`, yielding `χ(L̂_6) = 3`. -/
theorem repetitionCode_six_witness :
    ∃ L : TauCeti.LinearCode (ZMod 2) (Fin 6),
      2 * Module.finrank (ZMod 2) L < 6 ∧
      magicCodeState L = magicCat 6 ∧
      stabilizerRank (magicCodeState L) = 3 := by
  let L : TauCeti.LinearCode (ZMod 2) (Fin 6) :=
    Submodule.span (ZMod 2) {(fun _ : Fin 6 ↦ (1 : ZMod 2))}
  have h1_ne : (fun _ : Fin 6 ↦ (1 : ZMod 2)) ≠ 0 := by decide
  have hfr : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton h1_ne
  have hLset : (Set.toFinite (L : Set (Fin 6 → ZMod 2))).toFinset = {0, fun _ ↦ 1} := by
    ext x
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, L, Submodule.mem_span_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rcases zmod2_cases_sm a with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hEq : magicCodeState L = magicCat 6 := by
    rw [magicCodeState_eq, hfr, pow_one, hLset, Finset.sum_pair h1_ne.symm, magicCat_eq,
      magicBasisState_zero]
    congr 2
    ext y; simp [magicBasisState_apply, tensorPow_apply]
  refine ⟨L, by omega, hEq, ?_⟩
  rw [hEq]; exact stabilizerRank_magicCat_six_eq

/-- Non-vacuity witness for `isStabilizerState_magicCodeState_reedMuller`: the Reed–Muller code
`R_{2,4}` (`a = 2, b = 4`, `⌈4 / (4 - 2 - 1)⌉ = 4 ≥ 4`) yields a genuine stabilizer state on
16 qubits. -/
theorem reedMuller_two_four_witness :
    2 + 1 < 4 ∧ 4 ≤ Nat.ceil ((4 : ℝ) / ((4 - 2 - 1 : ℕ) : ℝ)) ∧
      IsStabilizerState (magicCodeState (Cslib.Code.reedMuller (ZMod 2) 4 2)) := by
  have hceil : 4 ≤ Nat.ceil ((4 : ℝ) / ((4 - 2 - 1 : ℕ) : ℝ)) := by norm_num
  exact ⟨by omega, hceil, isStabilizerState_magicCodeState_reedMuller (by omega) hceil⟩

end Table1AndWitnesses

end Papers.arxiv_2106_07740
