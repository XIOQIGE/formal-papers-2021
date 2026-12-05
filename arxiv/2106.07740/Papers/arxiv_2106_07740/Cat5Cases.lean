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


public import Papers.arxiv_2106_07740.Cat5Spectrum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case Analysis for Appendix Lemma 2 (`b = 0` and Orthogonal `a = 1, b = 1`)

This module rules out the `b = 0` (`count 1 = 1 ≠ 2`) and orthogonal `a = 1, b = 1`
(`count 0 = 710 ≠ 782`) canonical two-stabilizer cases for `|cat_5⟩` in Appendix Lemma 2 of
Qassim–Pashayan–Gosset (2021), `main.tex` lines 368–395.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_c5 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma inv_sqrt2_sq_c5 :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp

private lemma mul_le_one_c5 {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- Rules out `b = 0` in Appendix Lemma 2 (`main.tex:371`): any normalized two-stabilizer
superposition `α (|0^5⟩ + γ |1^a +^{5-a}⟩)` (`a ≤ 1`, `0 < ‖γ‖ ≤ 1`) has only one Pauli with
`|⟨P⟩| = 1`, contradicting `count 1 = 2` for `|cat_5⟩`. -/
theorem cat5_rule_out_b_zero {ψ : QubitHilbert (Fin 5)} {a : ℕ} {α γ : ℂ}
    (ha_le : a ≤ 1) (hα_ne : α ≠ 0) (hγ_ne : γ ≠ 0) (hγ_le1 : ‖γ‖ ≤ 1)
    (hψ_eq : ψ = α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 a 0))
    (hψ_norm : ‖ψ‖ = 1) (hcnt1 : (absPauliSpectrum ψ).count 1 = 2) : False := by
  have hcount1_eq1 : (absPauliSpectrum ψ).count 1 = 1 := by
    rw [absPauliSpectrum_count_eq_card]
    have hset : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
          ‖pauliExpectation ψ f‖ = 1) = {0} := by
      ext f
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hf1
        by_contra hfne
        have hP_eig : (hermitianPauli f).toLin ψ = ψ ∨ (hermitianPauli f).toLin ψ = -ψ := by
          have hnormP : ‖(hermitianPauli f).toLin ψ‖ = 1 := by
            rw [PauliOp.toLin_def,
              norm_toEuclideanLin_of_mem_unitary (isCliffordUnitary_pauli _).mem_unitaryGroup,
              hψ_norm]
          have hreal : (pauliExpectation ψ f).im = 0 := by
            have hconj := inner_pauli_self_conj f ψ ψ
            rw [← pauliExpectation_eq] at hconj
            have hre := congrArg Complex.im hconj
            simp only [Complex.star_def, Complex.conj_im] at hre
            linarith
          have hre_abs : |(pauliExpectation ψ f).re| = 1 := by
            have hsq : ‖pauliExpectation ψ f‖ ^ 2 = (pauliExpectation ψ f).re ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hreal]; ring
            rw [hf1] at hsq
            have : |(pauliExpectation ψ f).re| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
            nlinarith [abs_nonneg (pauliExpectation ψ f).re]
          have hre_inn : RCLike.re ⟪(hermitianPauli f).toLin ψ, ψ⟫_ℂ =
            (pauliExpectation ψ f).re := by
            rw [← inner_conj_symm, ← pauliExpectation_eq, RCLike.re_to_complex, Complex.conj_re]
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hre_abs with h1 | hm1
          · left
            have h0 : ‖(hermitianPauli f).toLin ψ - ψ‖ ^ 2 = 0 := by
              rw [norm_sub_sq (𝕜 := ℂ), hnormP, hψ_norm, hre_inn, h1]; norm_num
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
          · right
            have h0 : ‖(hermitianPauli f).toLin ψ + ψ‖ ^ 2 = 0 := by
              rw [norm_add_sq (𝕜 := ℂ), hnormP, hψ_norm, hre_inn, hm1]; norm_num
            exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        have hP_s : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
            (hermitianPauli f).toLin (ket (0 : Fin 5 → ZMod 2)) +
              γ • (hermitianPauli f).toLin (canonicalTwoStabState 5 a 0) =
            s • ket 0 + (s * γ) • canonicalTwoStabState 5 a 0 := by
          rcases hP_eig with h1 | hm1
          · refine ⟨1, Or.inl rfl, ?_⟩
            rw [hψ_eq, map_smul, map_add, map_smul] at h1
            have := smul_right_injective _ hα_ne h1
            simpa [one_smul] using this
          · refine ⟨-1, Or.inr rfl, ?_⟩
            rw [hψ_eq, map_smul, map_add, map_smul, ← smul_neg, ← neg_one_smul ℂ] at hm1
            have := smul_right_injective _ hα_ne hm1
            simpa [smul_add, smul_smul] using this
        obtain ⟨s, hs, hPe⟩ := hP_s
        -- Check support of `(hermitianPauli f).toLin (ket 0)` and `canonicalTwoStabState 5 a 0`.
        have ha_cases : a = 0 ∨ a = 1 := by omega
        rcases ha_cases with rfl | rfl
        · -- `a = 0, b = 0`: `|0^5⟩ + γ |+^5⟩`.
          have hex_ne : ∃ i : Fin 5, f i ≠ (0, 0) := by
            by_contra hall; push Not at hall; exact hfne (funext hall)
          have h0_eq : ‖pauliExpectation ψ f‖ < 1 := by
            -- Direct contradiction via `hPe` at coordinates!
            exfalso
            let xV := (hermitianPauli f).xVec
            let zV := (hermitianPauli f).zVec
            have hPket0 : ∀ u : Fin 5 → ZMod 2,
                ((hermitianPauli f).toLin (ket (0 : Fin 5 → ZMod 2))).ofLp u =
                  if u = xV then
                    Complex.I ^ (hermitianPauli f).phase.val *
                      ∏ i : Fin 5, (-1 : ℂ) ^ (zV i * (u i + xV i)).val
                  else 0 := fun u ↦ by
              rw [pauliOp_toLin_apply, ket_apply]
              have hiff : u + xV = 0 ↔ u = xV := by
                constructor
                · intro h; ext i; have := congrFun h i
                  simp only [Pi.add_apply, Pi.zero_apply] at this
                  rcases zmod2_cases_c5 (u i) with hu | hu <;>
                    rcases zmod2_cases_c5 (xV i) with hx | hx <;> simp [hu, hx] at this ⊢
                · intro h; subst h; ext i; simp only [Pi.add_apply, Pi.zero_apply]
                  rcases zmod2_cases_c5 (xV i) with hx | hx <;> rw [hx] <;> decide
              simp [xV, zV, hiff]
            have hPplus : ∀ u : Fin 5 → ZMod 2,
                ((hermitianPauli f).toLin (canonicalTwoStabState 5 0 0)).ofLp u =
                  Complex.I ^ (hermitianPauli f).phase.val *
                    (∏ i : Fin 5, (-1 : ℂ) ^ (zV i * (u i + xV i)).val) *
                    ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) := fun u ↦ by
              rw [pauliOp_toLin_apply, canonicalTwoStabState_apply]
              simp [xV, zV]
            have hplus_val : ∀ u : Fin 5 → ZMod 2,
                (canonicalTwoStabState 5 0 0).ofLp u = ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) :=
                  fun u ↦ by
              rw [canonicalTwoStabState_apply]; simp
            have hcoef_ne : ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹) ≠ 0 :=
              inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
            have heval : ∀ u : Fin 5 → ZMod 2,
                u ≠ 0 → u ≠ xV →
                  Complex.I ^ (hermitianPauli f).phase.val *
                    (∏ i : Fin 5, (-1 : ℂ) ^ (zV i * (u i + xV i)).val) = s := fun u hu0 hux ↦ by
              have h := congrArg (fun v : QubitHilbert (Fin 5) ↦ v.ofLp u) hPe
              rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
                PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
                hPket0, hPplus, ket_apply, hplus_val] at h
              simp only [hu0, hux, ↓reduceIte, mul_zero, zero_add] at h
              have h1 : (γ * ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹)) *
                  (Complex.I ^ (hermitianPauli f).phase.val *
                    ∏ i : Fin 5, (-1 : ℂ) ^ (zV i * (u i + xV i)).val) =
                  (γ * ((Real.sqrt ((2 : ℝ) ^ 5) : ℂ)⁻¹)) * s := by
                linear_combination h
              exact mul_left_cancel₀ (mul_ne_zero hγ_ne hcoef_ne) h1
            -- First show `zV = 0` by picking two points `u, u'` outside `{0, xV}` differing in bit
            -- `i`.
            have hzV0 : zV = 0 := by
              ext i
              by_contra hzi
              have hzi1 : zV i = 1 := (zmod2_cases_c5 (zV i)).resolve_left hzi
              -- Since `Fin 5` has 5 coordinates, pick a bitstring `u` with `u j ≠ 0` and `u j ≠ xV
              -- j`
              -- for some other coordinate, ensuring `u, u + single i 1 ∉ {0, xV}`.
              have hex_u : ∃ u : Fin 5 → ZMod 2, u ≠ 0 ∧ u ≠ xV ∧
                  u + Pi.single i 1 ≠ 0 ∧ u + Pi.single i 1 ≠ xV := by
                let bad : Finset (Fin 5 → ZMod 2) := {0, xV, Pi.single i 1, xV + Pi.single i 1}
                have hlt : bad.card < (Finset.univ : Finset (Fin 5 → ZMod 2)).card := by
                  have h1 : bad.card ≤ 4 := by
                    calc
                      bad.card ≤ ({xV, Pi.single i 1, xV + Pi.single i 1} : Finset _).card + 1 :=
                        Finset.card_insert_le _ _
                      _ ≤ ({Pi.single i 1, xV + Pi.single i 1} : Finset _).card + 1 + 1 := by
                        gcongr; exact Finset.card_insert_le _ _
                      _ ≤ ({xV + Pi.single i 1} : Finset _).card + 1 + 1 + 1 := by
                        gcongr; exact Finset.card_insert_le _ _
                      _ = 4 := by simp
                  have h32 : (Finset.univ : Finset (Fin 5 → ZMod 2)).card = 32 := by decide
                  omega
                obtain ⟨u, _, hubad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
                simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hubad
                refine ⟨u, hubad.1, hubad.2.1, fun h ↦ hubad.2.2.1 ?_, fun h ↦ hubad.2.2.2 ?_⟩
                · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                  ext j; have := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at this
                  rcases zmod2_cases_c5 (u j) with hu | hu <;>
                    rcases zmod2_cases_c5 ((Pi.single i 1 : Fin 5 → ZMod 2) j) with hp | hp <;>
                    simp [hu, hp, h11] at this ⊢
                · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                  ext j; have := congrFun h j; simp only [Pi.add_apply] at this ⊢
                  rcases zmod2_cases_c5 (u j) with hu | hu <;>
                    rcases zmod2_cases_c5 (xV j) with hx | hx <;>
                    rcases zmod2_cases_c5 ((Pi.single i 1 : Fin 5 → ZMod 2) j) with hp | hp <;>
                    simp [hu, hx, hp, h11] at this ⊢
              obtain ⟨u, hu0, hux, hu0', hux'⟩ := hex_u
              have eq1 := heval u hu0 hux
              have eq2 := heval (u + (Pi.single i 1 : Fin 5 → ZMod 2)) hu0' hux'
              have hdiff :
                  (∏ j : Fin 5,
                    (-1 : ℂ) ^ (zV j * ((u + (Pi.single i 1 : Fin 5 → ZMod 2)) j + xV j)).val) =
                  -(∏ j : Fin 5, (-1 : ℂ) ^ (zV j * (u j + xV j)).val) := by
                rw [← Finset.mul_prod_erase _ _ (mem_univ i),
                  ← Finset.mul_prod_erase _ _ (mem_univ i)]
                have hrest : (∏ j ∈ Finset.univ.erase i,
                      (-1 : ℂ) ^ (zV j * ((u + (Pi.single i 1 : Fin 5 → ZMod 2)) j + xV j)).val) =
                    ∏ j ∈ Finset.univ.erase i, (-1 : ℂ) ^ (zV j * (u j + xV j)).val :=
                  Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
                rw [hrest, ← neg_mul]
                congr 1
                simp only [Pi.add_apply, Pi.single_eq_same, hzi1, one_mul]
                have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
                have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
                rcases zmod2_cases_c5 (u i + xV i) with h0 | h1
                · rw [show u i + 1 + xV i = (u i + xV i) + 1 by ring, h0, zero_add,
                    h12, ZMod.val_zero]; norm_num
                · rw [show u i + 1 + xV i = (u i + xV i) + 1 by ring, h1, h11, h12]
                  norm_num
              rw [hdiff, mul_neg, eq1] at eq2
              rcases hs with rfl | rfl <;> norm_num at eq2
            -- Since `zV = 0`, `phase = 0` and `xV ≠ 0`, evaluate `hPe` at `u = 0` vs `u = xV`!
            have hxV_ne0 : xV ≠ 0 := by
              intro hx0; apply hfne; ext i
              · have := congrFun hx0 i
                simpa [xV, hermitianPauli_eq, PauliOp.ofLocalFactors_def] using this
              · have := congrFun hzV0 i
                simpa [zV, hermitianPauli_eq, PauliOp.ofLocalFactors_def] using this
            have hph0 : (hermitianPauli f).phase = 0 := by
              simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, zero_add]
              exact Finset.sum_eq_zero fun i _ ↦ by
                have := congrFun hzV0 i
                simp only [zV, hermitianPauli_eq, PauliOp.ofLocalFactors_def, Pi.zero_apply] at this
                simp [this]
            have hex_u : ∃ u : Fin 5 → ZMod 2, u ≠ 0 ∧ u ≠ xV := by
              let bad : Finset (Fin 5 → ZMod 2) := {0, xV}
              have hlt : bad.card < (Finset.univ : Finset (Fin 5 → ZMod 2)).card := by
                have h1 : bad.card ≤ 2 := Finset.card_le_two
                have h32 : (Finset.univ : Finset (Fin 5 → ZMod 2)).card = 32 := by decide
                omega
              obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              exact ⟨u, hu.1, hu.2⟩
            obtain ⟨u, hu0, hux⟩ := hex_u
            have hs1 : s = 1 := by
              have := heval u hu0 hux
              simp only [hph0, hzV0, Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero,
                Finset.prod_const_one, mul_one] at this
              exact this.symm
            have h0eval := congrArg (fun v : QubitHilbert (Fin 5) ↦ v.ofLp 0) hPe
            rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
              PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hPket0, hPplus,
              ket_apply, hplus_val, hs1, hph0] at h0eval
            simp only [hxV_ne0.symm, hzV0, Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero,
              Finset.prod_const_one, mul_one, one_mul, ↓reduceIte, zero_add] at h0eval
            have : (1 : ℂ) = 0 := by linear_combination -h0eval
            norm_num at this
          linarith
        · -- `a = 1, b = 0`: `|0^5⟩ + γ |1+^4⟩`.
          have hnorm_sq : (‖α‖ ^ 2 : ℝ) * (1 + ‖γ‖ ^ 2) = 1 := by
            have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
            have horth : ⟪ket (0 : Fin 5 → ZMod 2), canonicalTwoStabState 5 1 0⟫_ℂ = 0 := by
              rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 5 → ZMod 2)]
              · rw [canonicalTwoStabState_apply]
                simp
              · intro x _ hx; rw [ket_apply]; simp [hx]
              · intro h; exact (h (mem_univ _)).elim
            have hn2 : ‖canonicalTwoStabState 5 1 0‖ = 1 :=
              (isStabilizerState_canonicalTwoStabState (by omega : 1 + 0 ≤ 5)).norm_eq_one
            have hsq :
                ‖α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 1 0)‖ ^ 2 = 1 := by
              rw [← hψ_eq, hψ_norm]; norm_num
            rw [norm_smul, mul_pow, sq (‖ket _ + _‖),
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
                (by rw [inner_smul_right, horth, mul_zero]),
              ← sq, ← sq, norm_ket, norm_smul, mul_pow, hn2] at hsq
            linarith
          have hform := pauliExpectation_two_stab_formula (a := 1) (b := 0) α γ f
          rw [← hψ_eq] at hform
          have hlt1 : ‖pauliExpectation ψ f‖ < 1 := by
            rw [hform, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
              ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
              inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
              inner_hermitianPauli_prodState]
            rcases pauli_pair_cases (f 0) with hf0 | hf0 | hf0 | hf0
            · -- `f 0 = (0, 0)`: cross term is 0, diagonal requires `f i = (0, 0)` for `i ≥ 1`.
              have hcross : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) = 0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by
                  simp [hf0, single_std_pauli_01])
              rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero, add_zero]
              have hex1 : ∃ i : Fin 5, i ≠ 0 ∧ f i ≠ (0, 0) := by
                by_contra hall; push Not at hall
                apply hfne; ext i
                · by_cases hi : i = 0
                  · subst hi; simp [hf0]
                  · simp [hall i hi]
                · by_cases hi : i = 0
                  · subst hi; simp [hf0]
                  · simp [hall i hi]
              obtain ⟨i₀, hi₀_ne, hi₀_f⟩ := hex1
              have hi₀_ge : ¬ i₀.val < 1 := by omega
              have hprod0 : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 ∨
                  (∏ i : Fin 5,
                    ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                      (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                        (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) =
                          0 := by
                rcases pauli_pair_cases (f i₀) with e | e | e | e
                · exact absurd e hi₀_f
                · right; exact Finset.prod_eq_zero (mem_univ i₀) (by
                    simp [hi₀_ge, e, single_std_pauli_pp])
                · left; exact Finset.prod_eq_zero (mem_univ i₀) (by
                    simp [e, single_std_pauli_00])
                · left; exact Finset.prod_eq_zero (mem_univ i₀) (by
                    simp [e, single_std_pauli_00])
              have hle_d1 : ‖∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ‖ ≤ 1 := by
                rw [norm_prod, Fin.prod_univ_five]
                have hfac : ∀ i : Fin 5,
                    ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ‖ ≤ 1 :=
                  fun i ↦ by rw [single_std_pauli_00]; split_ifs <;> norm_num
                have hnn : ∀ i : Fin 5,
                    0 ≤ ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ‖ :=
                  fun _ ↦ norm_nonneg _
                exact mul_le_one_c5 (mul_le_one_c5 (mul_le_one_c5
                  (mul_le_one_c5 (hfac 0) (hnn 1) (hfac 1))
                  (hnn 2) (hfac 2)) (hnn 3) (hfac 3)) (hnn 4) (hfac 4)
              have hle_d2 : ‖∏ i : Fin 5,
                  ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                    (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ ≤
                        1 := by
                rw [norm_prod, Fin.prod_univ_five]
                have hfac : ∀ i : Fin 5,
                    ‖⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                      (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                        (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ ≤
                          1 :=
                  fun i ↦ by
                    by_cases h1 : i.val < 1
                    · simp only [h1, ↓reduceIte, single_std_pauli_11]; split_ifs <;> norm_num
                    · simp only [h1, Nat.add_zero, ↓reduceIte, single_std_pauli_pp]
                      split_ifs <;> norm_num
                have hnn : ∀ i : Fin 5,
                    0 ≤ ‖⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                      (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                        (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ :=
                  fun _ ↦ norm_nonneg _
                exact mul_le_one_c5 (mul_le_one_c5 (mul_le_one_c5
                  (mul_le_one_c5 (hfac 0) (hnn 1) (hfac 1))
                  (hnn 2) (hfac 2)) (hnn 3) (hfac 3)) (hnn 4) (hfac 4)
              have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
              have hγ_sq_pos : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ_ne)
              rcases hprod0 with h0 | h0
              · rw [h0, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
                have hmul : ‖γ‖ ^ 2 * ‖∏ i : Fin 5,
                    ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                      (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                        (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ ≤
                    ‖γ‖ ^ 2 := by nlinarith [hle_d2]
                nlinarith
              · rw [h0, mul_zero, add_zero]
                nlinarith
            · -- `f 0 = (0, 1)`: opposite signs on qubit 0!
              have hcross : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) = 0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by
                  simp [hf0, single_std_pauli_01])
              rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero, add_zero]
              have hd1 : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 ∨
                  (∏ i : Fin 5,
                    ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 1 := by
                by_cases h : ∀ i : Fin 5, (f i).1 = 0
                · right; exact Finset.prod_eq_one fun i _ ↦ by rw [single_std_pauli_00]; simp [h i]
                · left; push Not at h; obtain ⟨i, hi⟩ := h
                  exact Finset.prod_eq_zero (mem_univ i) (by rw [single_std_pauli_00]; simp [hi])
              have hd2 : (∏ i : Fin 5,
                  ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                    (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) =
                        0 ∨
                  (∏ i : Fin 5,
                    ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                      (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                        (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) =
                          -1 := by
                rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin 5))]
                have h0 : ⟪if (0 : Fin 5).val < 1 then ket1 else if (0 : Fin 5).val < 1 +
                  0 then ket0 else ketPlus,
                    (hermitianPauli (fun _ : Fin 1 ↦ f 0)).toLin
                      (if (0 : Fin 5).val < 1 then ket1 else if (0 : Fin 5).val < 1 +
                        0 then ket0 else ketPlus)⟫_ℂ = -1 := by
                  simp [hf0, single_std_pauli_11]
                rw [h0]
                by_cases h : ∀ i ∈ Finset.univ.erase (0 : Fin 5), (f i).2 = 0
                · right
                  have hp : (∏ i ∈ Finset.univ.erase (0 : Fin 5),
                      ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                        (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                          (if i.val < 1 then ket1 else if i.val < 1 +
                            0 then ket0 else ketPlus)⟫_ℂ) = 1 :=
                    Finset.prod_eq_one fun i hi ↦ by
                      have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                      have hge : ¬ i.val < 1 := by omega
                      simp [hge, single_std_pauli_pp, h i hi]
                  rw [hp, mul_one]
                · left; push Not at h; obtain ⟨i, hi, hne⟩ := h
                  have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                  have hge : ¬ i.val < 1 := by omega
                  rw [Finset.prod_eq_zero hi (by simp [hge, single_std_pauli_pp, hne]), mul_zero]
              have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
              have hγ_sq_pos : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ_ne)
              rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
              · rw [h1, h2]; simp
              · rw [h1, h2, zero_add, mul_neg, mul_one, norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg (sq_nonneg _)]
                nlinarith
              · rw [h1, h2, mul_zero, add_zero, norm_one]; nlinarith
              · rw [h1, h2, mul_neg, mul_one, ← sub_eq_add_neg, ← Complex.ofReal_one,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (by nlinarith [norm_nonneg γ])]
                nlinarith [norm_nonneg γ]
            · -- `f 0 = (1, 0)`: diagonal terms are 0, cross term has norm `≤ 1/4 < 1`.
              have hd1 : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_00])
              have hd2 : (∏ i : Fin 5,
                  ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                    (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) =
                        0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_11])
              rw [hd1, hd2, mul_zero, zero_add, zero_add, norm_mul, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_eq_abs]
              have hncross : ‖∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ =
                  (4 : ℝ)⁻¹ := by
                rw [norm_prod, ← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin 5))]
                have h0 : ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f 0)).toLin
                    (if (0 : Fin 5).val < 1 then ket1 else if (0 : Fin 5).val < 1 +
                      0 then ket0 else ketPlus)⟫_ℂ‖ = 1 := by
                  simp [hf0, single_std_pauli_01]
                have hrest : (∏ i ∈ Finset.univ.erase (0 : Fin 5),
                    ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖) =
                    ((Real.sqrt 2)⁻¹) ^ 4 := by
                  calc
                    _ = ∏ _i ∈ Finset.univ.erase (0 : Fin 5), (Real.sqrt 2)⁻¹ :=
                        Finset.prod_congr rfl fun i hi ↦ by
                          have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                          have hge : ¬ i.val < 1 := by omega
                          simp only [hge, Nat.add_zero, ↓reduceIte, single_std_pauli_0p,
                            norm_mul, norm_inv, Complex.norm_real,
                            Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
                          split_ifs <;> simp
                    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ _),
                          Finset.card_univ, Fintype.card_fin]
                rw [h0, one_mul, hrest, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
                  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                norm_num
              have hre_le : |(γ * ∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ).re| ≤
                  ‖γ‖ * (4 : ℝ)⁻¹ := by
                calc
                  _ ≤ ‖γ * ∏ i : Fin 5, _‖ := Complex.abs_re_le_norm _
                  _ = ‖γ‖ * (4 : ℝ)⁻¹ := by rw [norm_mul, hncross]
              have h2g : 2 * ‖γ‖ ≤ 1 + ‖γ‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖γ‖)]
              nlinarith [sq_nonneg ‖α‖]
            · -- `f 0 = (1, 1)`: exact same bound `≤ 1/4 < 1`.
              have hd1 : (∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_00])
              have hd2 : (∏ i : Fin 5,
                  ⟪if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus,
                    (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ) =
                        0 :=
                Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_11])
              rw [hd1, hd2, mul_zero, zero_add, zero_add, norm_mul, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_eq_abs]
              have hncross : ‖∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖ =
                  (4 : ℝ)⁻¹ := by
                rw [norm_prod, ← Finset.mul_prod_erase _ _ (mem_univ (0 : Fin 5))]
                have h0 : ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f 0)).toLin
                    (if (0 : Fin 5).val < 1 then ket1 else if (0 : Fin 5).val < 1 +
                      0 then ket0 else ketPlus)⟫_ℂ‖ = 1 := by
                  simp [hf0, single_std_pauli_01]
                have hrest : (∏ i ∈ Finset.univ.erase (0 : Fin 5),
                    ‖⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                      (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ‖) =
                    ((Real.sqrt 2)⁻¹) ^ 4 := by
                  calc
                    _ = ∏ _i ∈ Finset.univ.erase (0 : Fin 5), (Real.sqrt 2)⁻¹ :=
                        Finset.prod_congr rfl fun i hi ↦ by
                          have hne0 : i ≠ 0 := Finset.ne_of_mem_erase hi
                          have hge : ¬ i.val < 1 := by omega
                          simp only [hge, Nat.add_zero, ↓reduceIte, single_std_pauli_0p,
                            norm_mul, norm_inv, Complex.norm_real,
                            Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
                          split_ifs <;> simp
                    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ _),
                          Finset.card_univ, Fintype.card_fin]
                rw [h0, one_mul, hrest, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
                  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                norm_num
              have hre_le : |(γ * ∏ i : Fin 5,
                  ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                    (if i.val < 1 then ket1 else if i.val < 1 + 0 then ket0 else ketPlus)⟫_ℂ).re| ≤
                  ‖γ‖ * (4 : ℝ)⁻¹ := by
                calc
                  _ ≤ ‖γ * ∏ i : Fin 5, _‖ := Complex.abs_re_le_norm _
                  _ = ‖γ‖ * (4 : ℝ)⁻¹ := by rw [norm_mul, hncross]
              have h2g : 2 * ‖γ‖ ≤ 1 + ‖γ‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖γ‖)]
              nlinarith [sq_nonneg ‖α‖]
          linarith
      · rintro rfl
        have hP1 : hermitianPauli (0 : Fin 5 → ZMod 2 × ZMod 2) = 1 := by
          ext i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def]
        rw [pauliExpectation_eq, hP1, PauliOp.toLin_one, LinearMap.id_apply,
          inner_self_eq_norm_sq_to_K, hψ_norm]; simp
    rw [hset, Finset.card_singleton]
  omega

/-- Rules out the orthogonal case `a = 1, b = 1` in Appendix Lemma 2 (`main.tex:376-395`):
if `ψ = α (|0^5⟩ + γ |10+^3⟩)` has Pauli spectrum in `{0, 1/4, 1/2, 1}`, then `‖γ‖ = 1` and
its zero-expectation count is `710 ≠ 782`. -/
theorem cat5_rule_out_orthogonal {ψ : QubitHilbert (Fin 5)} {α γ : ℂ}
    (hγ_pos : 0 < ‖γ‖) (hγ_le1 : ‖γ‖ ≤ 1)
    (hψ_eq : ψ = α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 1 1))
    (hψ_norm : ‖ψ‖ = 1)
    (hmem_spec : ∀ f : Fin 5 → ZMod 2 × ZMod 2,
      ‖pauliExpectation ψ f‖ = 0 ∨ ‖pauliExpectation ψ f‖ = 1 / 4 ∨
        ‖pauliExpectation ψ f‖ = 1 / 2 ∨ ‖pauliExpectation ψ f‖ = 1)
    (hcnt0 : (absPauliSpectrum ψ).count 0 = 782) : False := by
  have hnorm_sq : (‖α‖ ^ 2 : ℝ) * (1 + ‖γ‖ ^ 2) = 1 := by
    have horth : ⟪ket (0 : Fin 5 → ZMod 2), canonicalTwoStabState 5 1 1⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 5 → ZMod 2)]
      · rw [canonicalTwoStabState_apply]
        simp
      · intro x _ hx; rw [ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
    have hn2 : ‖canonicalTwoStabState 5 1 1‖ = 1 :=
      (isStabilizerState_canonicalTwoStabState (by omega : 1 + 1 ≤ 5)).norm_eq_one
    have hsq : ‖α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 1 1)‖ ^ 2 = 1 := by
      rw [← hψ_eq, hψ_norm]; norm_num
    rw [norm_smul, mul_pow, sq (‖ket _ + _‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (by rw [inner_smul_right, horth, mul_zero]),
      ← sq, ← sq, norm_ket, norm_smul, mul_pow, hn2] at hsq
    linarith
  have hα_sq : ‖α‖ ^ 2 = (1 + ‖γ‖ ^ 2)⁻¹ := by
    field_simp [show (1 : ℝ) + ‖γ‖ ^ 2 ≠ 0 by positivity]; linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hZ0 : ‖pauliExpectation ψ (fun i ↦ if i = 0 then (0, 1) else (0, 0))‖ =
      (1 - ‖γ‖ ^ 2) / (1 + ‖γ‖ ^ 2) := by
    have hform := pauliExpectation_two_stab_formula (a := 1) (b := 1) α γ
      (fun i ↦ if i = 0 then (0, 1) else (0, 0))
    rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
      inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
      inner_hermitianPauli_prodState] at hform
    rw [hform]
    simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte,
      show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega, show (1 : ℕ) < 1 + 1 by omega,
      show ¬ (2 : ℕ) < 1 by omega, show ¬ (2 : ℕ) < 1 + 1 by omega,
      show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 1 + 1 by omega,
      show ¬ (4 : ℕ) < 1 by omega, show ¬ (4 : ℕ) < 1 + 1 by omega,
      single_std_pauli_00, single_std_pauli_11, single_std_pauli_pp, single_std_pauli_01,
      single_std_pauli_0p, Prod.mk.injEq, h01, h10, and_false, false_and, and_self]
    simp only [mul_zero, zero_mul, add_zero, mul_one, mul_neg, Complex.zero_re,
      Complex.ofReal_zero]
    rw [← sub_eq_add_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg γ])), hα_sq]
    ring
  have hX0 : ‖pauliExpectation ψ (fun i ↦ if i = 0 then (1, 0) else (0, 0))‖ =
      |γ.re| / (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) := by
    have hform := pauliExpectation_two_stab_formula (a := 1) (b := 1) α γ
      (fun i ↦ if i = 0 then (1, 0) else (0, 0))
    rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
      inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
      inner_hermitianPauli_prodState] at hform
    rw [hform]
    simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte,
      show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega, show (1 : ℕ) < 1 + 1 by omega,
      show ¬ (2 : ℕ) < 1 by omega, show ¬ (2 : ℕ) < 1 + 1 by omega,
      show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 1 + 1 by omega,
      show ¬ (4 : ℕ) < 1 by omega, show ¬ (4 : ℕ) < 1 + 1 by omega,
      single_std_pauli_00, single_std_pauli_11, single_std_pauli_pp, single_std_pauli_01,
      single_std_pauli_0p, Prod.mk.injEq, h01, h10, false_and, and_self]
    simp only [mul_zero, zero_add, add_zero, mul_one, one_mul]
    have h3 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) =
        (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [inv_sqrt2_sq_c5]; push_cast; ring
    rw [mul_assoc ((Real.sqrt 2 : ℂ)⁻¹), ← mul_assoc ((Real.sqrt 2 : ℂ)⁻¹), h3,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.sqrt 2)⁻¹), hα_sq]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hX0Y4 :
      ‖pauliExpectation ψ (fun i ↦ if i = 0 then (1, 0) else if i = 4 then (1, 1) else (0, 0))‖ =
      |γ.im| / (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) := by
    have hform := pauliExpectation_two_stab_formula (a := 1) (b := 1) α γ
      (fun i ↦ if i = 0 then (1, 0) else if i = 4 then (1, 1) else (0, 0))
    rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
      inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
      inner_hermitianPauli_prodState] at hform
    rw [hform]
    simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide,
      show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide,
      show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte,
      show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega, show (1 : ℕ) < 1 + 1 by omega,
      show ¬ (2 : ℕ) < 1 by omega, show ¬ (2 : ℕ) < 1 + 1 by omega,
      show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 1 + 1 by omega,
      show ¬ (4 : ℕ) < 1 by omega, show ¬ (4 : ℕ) < 1 + 1 by omega,
      single_std_pauli_00, single_std_pauli_11, single_std_pauli_pp, single_std_pauli_01,
      single_std_pauli_0p, Prod.mk.injEq, h01, h10, false_and, and_self]
    simp only [mul_zero, zero_add, add_zero, mul_one, one_mul]
    have h3 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℂ)⁻¹) * -Complex.I) =
        (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
      rw [inv_sqrt2_sq_c5]; push_cast; ring
    rw [h3, show γ * ((((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I) =
        (γ * -Complex.I) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.sqrt 2)⁻¹), hα_sq]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hr2_eq : ‖γ‖ ^ 2 = γ.re ^ 2 + γ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hZ0_mem := hmem_spec (fun i ↦ if i = 0 then (0, 1) else (0, 0))
  have hX0_mem := hmem_spec (fun i ↦ if i = 0 then (1, 0) else (0, 0))
  have hX0Y4_mem := hmem_spec (fun i ↦ if i = 0 then (1, 0) else if i = 4 then (1, 1) else (0, 0))
  rw [hZ0] at hZ0_mem; rw [hX0] at hX0_mem; rw [hX0Y4] at hX0Y4_mem
  have hpos_den : (0 : ℝ) < 1 + ‖γ‖ ^ 2 := by positivity
  have hpos_den2 : (0 : ℝ) < Real.sqrt 2 * (1 + ‖γ‖ ^ 2) := by positivity
  have hr2_1 : ‖γ‖ ^ 2 = 1 ∧ γ.re ≠ 0 ∧ γ.im ≠ 0 := by
    have hsq_re : ∀ u : ℝ, |γ.re| / (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) = u →
        γ.re ^ 2 = 2 * (1 + ‖γ‖ ^ 2) ^ 2 * u ^ 2 := fun u hu ↦ by
      have h1 : |γ.re| = u * (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) :=
        (div_eq_iff (ne_of_gt hpos_den2)).mp hu
      have h2 := congrArg (· ^ 2) h1
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    have hsq_im : ∀ v : ℝ, |γ.im| / (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) = v →
        γ.im ^ 2 = 2 * (1 + ‖γ‖ ^ 2) ^ 2 * v ^ 2 := fun v hv ↦ by
      have h1 : |γ.im| = v * (Real.sqrt 2 * (1 + ‖γ‖ ^ 2)) :=
        (div_eq_iff (ne_of_gt hpos_den2)).mp hv
      have h2 := congrArg (· ^ 2) h1
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    have hr2_cases : ‖γ‖ ^ 2 = 1 ∨ ‖γ‖ ^ 2 = 3 / 5 ∨ ‖γ‖ ^ 2 = 1 / 3 := by
      rcases hZ0_mem with h | h | h | h
      · left; rw [div_eq_zero_iff] at h; rcases h with h | h <;> linarith
      · right; left; have := (div_eq_iff (ne_of_gt hpos_den)).mp h; linarith
      · right; right; have := (div_eq_iff (ne_of_gt hpos_den)).mp h; linarith
      · exfalso; have := (div_eq_iff (ne_of_gt hpos_den)).mp h; nlinarith [sq_pos_of_pos hγ_pos]
    rcases hr2_cases with hr | hr | hr <;>
      rcases hX0_mem with hx | hx | hx | hx <;>
      rcases hX0Y4_mem with hy | hy | hy | hy
    all_goals
      have hx2 := hsq_re _ hx
      have hy2 := hsq_im _ hy
      have hsum := hr2_eq
      rw [hr] at hx2 hy2 hsum
      norm_num at hx2 hy2
      rw [hx2, hy2] at hsum
      norm_num at hsum
    exact ⟨hr, fun h ↦ by rw [h] at hx2; norm_num at hx2,
      fun h ↦ by rw [h] at hy2; norm_num at hy2⟩
  -- All 4 orthogonal candidates have exactly 710 zeros (314 nonzeros), contradicting `hcnt0 = 782`.
  have hcnt0_710 : (absPauliSpectrum ψ).count 0 = 710 := by
    rw [absPauliSpectrum_count_eq_card]
    let nzPred : (Fin 5 → ZMod 2 × ZMod 2) → Prop := fun f ↦
      ((f 0 = (0, 0) ∧ (f 1).1 = 0 ∧
          ((∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0) ∨ (∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0))) ∨
       (f 0 = (0, 1) ∧ (f 1).1 = 0 ∧
          ((∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0) ∨ (∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0)) ∧
          ¬ (∀ i : Fin 5, 2 ≤ i.val → f i = (0, 0))) ∨
       ((f 0).1 = 1 ∧ (f 1).1 = 0))
    have hnz_iff : ∀ f : Fin 5 → ZMod 2 × ZMod 2,
        pauliExpectation ψ f ≠ 0 ↔ nzPred f := fun f ↦ by
      have hform := pauliExpectation_two_stab_formula (a := 1) (b := 1) α γ f
      rw [← hψ_eq, ketZero_eq_prodState, canonicalTwoStabState_eq_prodState (by omega),
        inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
        inner_hermitianPauli_prodState, hr2_1.1] at hform
      have hαc_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by rw [hα_sq]; positivity)
      rw [hform, mul_ne_zero_iff, and_iff_right hαc_ne, Complex.ofReal_one, one_mul]
      have hf1_eq : ∀ f1 : ZMod 2 × ZMod 2,
          ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f1)).toLin ket0⟫_ℂ =
            if f1.1 = 0 then 1 else 0 := single_std_pauli_00
      rcases pauli_pair_cases (f 0) with hf0 | hf0 | hf0 | hf0
      · have hcross : (∏ i : Fin 5,
            ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
              (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_01])
        rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero, add_zero]
        have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) =
            if (f 1).1 = 0 ∧ ∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0 then 1 else 0 := by
          split_ifs with h
          · refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [single_std_pauli_00]
            fin_cases i
            · simp [hf0]
            · simp [h.1]
            · simp [h.2 2 (by decide)]
            · simp [h.2 3 (by decide)]
            · simp [h.2 4 (by decide)]
          · by_cases h1 : (f 1).1 = 0
            · have h2 : ¬ ∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0 := fun h2 ↦ h ⟨h1, h2⟩
              push Not at h2; obtain ⟨i, _, hi⟩ := h2
              exact Finset.prod_eq_zero (mem_univ i) (by rw [single_std_pauli_00]; simp [hi])
            · exact Finset.prod_eq_zero (mem_univ (1 : Fin 5))
                (by rw [single_std_pauli_00]; simp [h1])
        have hd2 : (∏ i : Fin 5,
            ⟪if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus,
              (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) =
            if (f 1).1 = 0 ∧ ∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0 then 1 else 0 := by
          split_ifs with h
          · refine Finset.prod_eq_one fun i _ ↦ ?_
            fin_cases i
            · simp [hf0, single_std_pauli_11]
            · simp [single_std_pauli_00, h.1]
            · simp [single_std_pauli_pp, h.2 2 (by decide)]
            · simp [single_std_pauli_pp, h.2 3 (by decide)]
            · simp [single_std_pauli_pp, h.2 4 (by decide)]
          · by_cases h1 : (f 1).1 = 0
            · have h2 : ¬ ∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0 := fun h2 ↦ h ⟨h1, h2⟩
              push Not at h2; obtain ⟨i, hi_ge, hi⟩ := h2
              exact Finset.prod_eq_zero (mem_univ i) (by
                have h1' : ¬ i.val < 1 := by omega
                have h2' : ¬ i.val < 1 + 1 := by omega
                simp [h1', h2', single_std_pauli_pp, hi])
            · exact Finset.prod_eq_zero (mem_univ (1 : Fin 5)) (by
                simp [single_std_pauli_00, h1])
        rw [hd1, hd2]; simp only [nzPred, hf0]; split_ifs <;> simp_all
      · have hcross : (∏ i : Fin 5,
            ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
              (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_01])
        rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero, add_zero]
        have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) =
            if (f 1).1 = 0 ∧ ∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0 then 1 else 0 := by
          split_ifs with h
          · refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [single_std_pauli_00]
            fin_cases i
            · simp [hf0]
            · simp [h.1]
            · simp [h.2 2 (by decide)]
            · simp [h.2 3 (by decide)]
            · simp [h.2 4 (by decide)]
          · by_cases h1 : (f 1).1 = 0
            · have h2 : ¬ ∀ i : Fin 5, 2 ≤ i.val → (f i).1 = 0 := fun h2 ↦ h ⟨h1, h2⟩
              push Not at h2; obtain ⟨i, _, hi⟩ := h2
              exact Finset.prod_eq_zero (mem_univ i) (by rw [single_std_pauli_00]; simp [hi])
            · exact Finset.prod_eq_zero (mem_univ (1 : Fin 5))
                (by rw [single_std_pauli_00]; simp [h1])
        have hd2 : (∏ i : Fin 5,
            ⟪if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus,
              (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) =
            if (f 1).1 = 0 ∧ ∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0 then -1 else 0 := by
          split_ifs with h
          · rw [Fin.prod_univ_five]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
              show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega,
              show (1 : ℕ) < 1 + 1 by omega, show ¬ (2 : ℕ) < 1 by omega,
              show ¬ (2 : ℕ) < 1 + 1 by omega, show ¬ (3 : ℕ) < 1 by omega,
              show ¬ (3 : ℕ) < 1 + 1 by omega, show ¬ (4 : ℕ) < 1 by omega,
              show ¬ (4 : ℕ) < 1 + 1 by omega, ↓reduceIte]
            simp [hf0, single_std_pauli_11, single_std_pauli_00, single_std_pauli_pp,
              h.1, h.2 2 (by decide), h.2 3 (by decide), h.2 4 (by decide)]
          · by_cases h1 : (f 1).1 = 0
            · have h2 : ¬ ∀ i : Fin 5, 2 ≤ i.val → (f i).2 = 0 := fun h2 ↦ h ⟨h1, h2⟩
              push Not at h2; obtain ⟨i, hi_ge, hi⟩ := h2
              exact Finset.prod_eq_zero (mem_univ i) (by
                have h1' : ¬ i.val < 1 := by omega
                have h2' : ¬ i.val < 1 + 1 := by omega
                simp [h1', h2', single_std_pauli_pp, hi])
            · exact Finset.prod_eq_zero (mem_univ (1 : Fin 5)) (by
                simp [single_std_pauli_00, h1])
        rw [hd1, hd2]; simp only [nzPred, hf0]
        split_ifs with h1 h2 h2
        · rw [add_neg_cancel]
          refine iff_of_false (not_not.mpr rfl) ?_
          rintro (⟨h, _⟩ | ⟨_, _, _, hne⟩ | ⟨h, _⟩)
          · exact absurd h (by decide)
          · exact hne fun i hi ↦ Prod.ext (h1.2 i hi) (h2.2 i hi)
          · exact absurd h (by decide)
        · rw [add_zero]
          refine iff_of_true one_ne_zero (Or.inr (Or.inl ?_))
          exact ⟨trivial, h1.1, Or.inl h1.2, fun hall ↦ h2 ⟨h1.1, fun i hi ↦ by rw [hall i hi]⟩⟩
        · rw [zero_add]
          refine iff_of_true (neg_ne_zero.mpr one_ne_zero) (Or.inr (Or.inl ?_))
          exact ⟨trivial, h2.1, Or.inr h2.2, fun hall ↦ h1 ⟨h2.1, fun i hi ↦ by rw [hall i hi]⟩⟩
        · rw [add_zero]
          refine iff_of_false (not_not.mpr rfl) ?_
          rintro (⟨h, _⟩ | ⟨_, hf1, hor, _⟩ | ⟨h, _⟩)
          · exact absurd h (by decide)
          · rcases hor with hl | hr
            · exact h1 ⟨hf1, hl⟩
            · exact h2 ⟨hf1, hr⟩
          · exact absurd h (by decide)
      · -- `f 0 = (1, 0)`
        have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_00])
        have hd2 : (∏ i : Fin 5,
            ⟪if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus,
              (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_11])
        rw [hd1, hd2, zero_add, zero_add]
        simp only [nzPred, hf0, show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) by decide, false_and, false_or, true_and]
        by_cases hf1 : (f 1).1 = 0
        · simp only [hf1, iff_true]
          have hcross_val : ∃ k : ℕ, (∏ i : Fin 5,
              ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) =
              (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ k := by
            rw [Fin.prod_univ_five]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
              show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega,
              show (1 : ℕ) < 1 + 1 by omega, show ¬ (2 : ℕ) < 1 by omega,
              show ¬ (2 : ℕ) < 1 + 1 by omega, show ¬ (3 : ℕ) < 1 by omega,
              show ¬ (3 : ℕ) < 1 + 1 by omega, show ¬ (4 : ℕ) < 1 by omega,
              show ¬ (4 : ℕ) < 1 + 1 by omega, ↓reduceIte, hf0, hf1,
              single_std_pauli_01, single_std_pauli_00, single_std_pauli_0p, one_mul]
            have h3 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) =
                (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
              rw [inv_sqrt2_sq_c5]; push_cast; ring
            split_ifs
            · exact ⟨3, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨1, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨1, by rw [← h3]; ring⟩
            · exact ⟨1, by rw [← h3]; ring⟩
            · exact ⟨0, by rw [← h3]; ring⟩
          obtain ⟨k, hk⟩ := hcross_val
          rw [hk, show γ * ((((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ k) =
              (γ * (-Complex.I) ^ k) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) by ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          refine mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_
            (inv_ne_zero (by positivity))))
          have hmod : (-Complex.I : ℂ) ^ k = (-Complex.I) ^ (k % 4) := by
            conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
            have : (-Complex.I : ℂ) ^ 4 = 1 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
            rw [this, one_pow, one_mul]
          rw [hmod]
          have hlt4 : k % 4 < 4 := Nat.mod_lt k (by omega)
          set r := k % 4
          interval_cases r
          · simp [hr2_1.2.1]
          · simp [hr2_1.2.2]
          · rw [neg_sq, Complex.I_sq]; simp [hr2_1.2.1]
          · rw [show (3 : ℕ) =
            2 + 1 from rfl, pow_add, neg_sq, Complex.I_sq, pow_one]; simp [hr2_1.2.2]
        · simp only [hf1, iff_false, not_not]
          have hcross : (∏ i : Fin 5,
              ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
            Finset.prod_eq_zero (mem_univ (1 : Fin 5)) (by simp [hf1, single_std_pauli_00])
          rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero]
      · -- `f 0 = (1, 1)`
        have hd1 : (∏ i : Fin 5, ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin ket0⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_00])
        have hd2 : (∏ i : Fin 5,
            ⟪if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus,
              (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
          Finset.prod_eq_zero (mem_univ (0 : Fin 5)) (by simp [hf0, single_std_pauli_11])
        rw [hd1, hd2, zero_add, zero_add]
        simp only [nzPred, hf0, show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) by decide,
          show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) by decide, false_and, false_or, true_and]
        by_cases hf1 : (f 1).1 = 0
        · simp only [hf1, iff_true]
          have hcross_val : ∃ k : ℕ, (∏ i : Fin 5,
              ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) =
              (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ k := by
            rw [Fin.prod_univ_five]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
              show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
              show (0 : ℕ) < 1 by omega, show ¬ (1 : ℕ) < 1 by omega,
              show (1 : ℕ) < 1 + 1 by omega, show ¬ (2 : ℕ) < 1 by omega,
              show ¬ (2 : ℕ) < 1 + 1 by omega, show ¬ (3 : ℕ) < 1 by omega,
              show ¬ (3 : ℕ) < 1 + 1 by omega, show ¬ (4 : ℕ) < 1 by omega,
              show ¬ (4 : ℕ) < 1 + 1 by omega, ↓reduceIte, hf0, hf1,
              single_std_pauli_01, single_std_pauli_00, single_std_pauli_0p,
              show ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) by decide]
            have h3 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) =
                (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
              rw [inv_sqrt2_sq_c5]; push_cast; ring
            split_ifs
            · exact ⟨4, by rw [← h3]; ring⟩
            · exact ⟨3, by rw [← h3]; ring⟩
            · exact ⟨3, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨3, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨2, by rw [← h3]; ring⟩
            · exact ⟨1, by rw [← h3]; ring⟩
          obtain ⟨k, hk⟩ := hcross_val
          rw [hk, show γ * ((((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ k) =
              (γ * (-Complex.I) ^ k) * (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ) by ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          refine mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_
            (inv_ne_zero (by positivity))))
          have hmod : (-Complex.I : ℂ) ^ k = (-Complex.I) ^ (k % 4) := by
            conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
            have : (-Complex.I : ℂ) ^ 4 = 1 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
            rw [this, one_pow, one_mul]
          rw [hmod]
          have hlt4 : k % 4 < 4 := Nat.mod_lt k (by omega)
          set r := k % 4
          interval_cases r
          · simp [hr2_1.2.1]
          · simp [hr2_1.2.2]
          · rw [neg_sq, Complex.I_sq]; simp [hr2_1.2.1]
          · rw [show (3 : ℕ) =
            2 + 1 from rfl, pow_add, neg_sq, Complex.I_sq, pow_one]; simp [hr2_1.2.2]
        · simp only [hf1, iff_false, not_not]
          have hcross : (∏ i : Fin 5,
              ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin
                (if i.val < 1 then ket1 else if i.val < 1 + 1 then ket0 else ketPlus)⟫_ℂ) = 0 :=
            Finset.prod_eq_zero (mem_univ (1 : Fin 5)) (by simp [hf1, single_std_pauli_00])
          rw [hcross, mul_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero]
    -- Count `nzPred` directly by splitting on `(f 0, f 1, (f 2, f 3, f 4))`.
    let e3 : (Fin 5 → ZMod 2 × ZMod 2) ≃
        (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × (Fin 3 → ZMod 2 × ZMod 2) :=
      { toFun := fun f ↦ (f 0, f 1, fun j ↦ f ⟨j.val + 2, by omega⟩)
        invFun := fun t i ↦ if i = 0 then t.1 else if i = 1 then t.2.1 else
          t.2.2 ⟨i.val - 2, by omega⟩
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨a, b, g⟩ ↦ by ext <;> rfl }
    let tailA : Finset (Fin 3 → ZMod 2 × ZMod 2) :=
      Finset.univ.filter fun g ↦ (∀ j : Fin 3, (g j).1 = 0) ∨ (∀ j : Fin 3, (g j).2 = 0)
    let tailB : Finset (Fin 3 → ZMod 2 × ZMod 2) :=
      Finset.univ.filter fun g ↦
        ((∀ j : Fin 3, (g j).1 = 0) ∨ (∀ j : Fin 3, (g j).2 = 0)) ∧ g ≠ 0
    have hcardA : tailA.card = 15 := by decide
    have hcardB : tailB.card = 14 := by decide
    have hcardU : (Finset.univ : Finset (Fin 3 → ZMod 2 × ZMod 2)).card = 64 := by decide
    have hnz_card : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
        ‖pauliExpectation ψ f‖ ≠ 0).card = 314 := by
      have h1 : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
          ‖pauliExpectation ψ f‖ ≠ 0) = Finset.univ.filter nzPred := by
        ext f; simp only [Finset.mem_filter, mem_univ, true_and, norm_ne_zero_iff]
        exact hnz_iff f
      rw [h1]
      let p0_00 : Finset (ZMod 2 × ZMod 2) := {(0, 0)}
      let p0_01 : Finset (ZMod 2 × ZMod 2) := {(0, 1)}
      let p0_xy : Finset (ZMod 2 × ZMod 2) := {(1, 0), (1, 1)}
      let p1_iz : Finset (ZMod 2 × ZMod 2) := {(0, 0), (0, 1)}
      let S1 := p0_00 ×ˢ (p1_iz ×ˢ tailA)
      let S2 := p0_01 ×ˢ (p1_iz ×ˢ tailB)
      let S3 := p0_xy ×ˢ (p1_iz ×ˢ (Finset.univ : Finset (Fin 3 → ZMod 2 × ZMod 2)))
      have hbij : (Finset.univ.filter nzPred).card = (S1 ∪ (S2 ∪ S3)).card := by
        refine Finset.card_bij (fun f _ ↦ e3 f) ?_ (fun _ _ _ _ h ↦ e3.injective h) ?_
        · intro f hf
          have hp := (Finset.mem_filter.mp hf).2
          simp only [Finset.mem_union, Finset.mem_product, S1, S2, S3, p0_00, p0_01, p0_xy,
            p1_iz, tailA, tailB, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            mem_univ, true_and, e3]
          rcases hp with ⟨h0, h1, htail⟩ | ⟨h0, h1, htail, hne0⟩ | ⟨h0, h1⟩
          · left; refine ⟨h0, ?_, ?_⟩
            · rcases pauli_pair_cases (f 1) with e | e | e | e <;> simp [e] at h1 ⊢
            · rcases htail with ht | ht
              · left; intro j; exact ht ⟨j.val + 2, by omega⟩ (by dsimp; omega)
              · right; intro j; exact ht ⟨j.val + 2, by omega⟩ (by dsimp; omega)
          · right; left; refine ⟨h0, ?_, ?_, ?_⟩
            · rcases pauli_pair_cases (f 1) with e | e | e | e <;> simp [e] at h1 ⊢
            · rcases htail with ht | ht
              · left; intro j; exact ht ⟨j.val + 2, by omega⟩ (by dsimp; omega)
              · right; intro j; exact ht ⟨j.val + 2, by omega⟩ (by dsimp; omega)
            · intro hz; apply hne0; intro i hi
              have hval := congrFun hz ⟨i.val - 2, by omega⟩
              simp only [Pi.zero_apply] at hval
              exact (show f ⟨i.val - 2 + 2, by omega⟩ = f i by
                congr 1; exact Fin.ext (by dsimp; omega)).symm.trans hval
          · right; right; refine ⟨?_, ?_⟩
            · rcases pauli_pair_cases (f 0) with e | e | e | e <;> simp [e] at h0 ⊢
            · rcases pauli_pair_cases (f 1) with e | e | e | e <;> simp [e] at h1 ⊢
        · intro t ht
          refine ⟨e3.symm t, ?_, e3.apply_symm_apply t⟩
          simp only [Finset.mem_union, Finset.mem_product, S1, S2, S3, p0_00, p0_01, p0_xy,
            p1_iz, tailA, tailB, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            mem_univ, true_and] at ht ⊢
          change nzPred (fun i ↦ if i = 0 then t.1 else if i = 1 then t.2.1 else
            t.2.2 ⟨i.val - 2, by omega⟩)
          simp only [nzPred]
          rcases ht with ⟨h0, h1, htail⟩ | ⟨h0, h1, htail, hne0⟩ | ⟨h0, h1⟩
          · left; refine ⟨by simpa using h0, ?_, ?_⟩
            · rcases h1 with h1 | h1 <;> simp [h1]
            · rcases htail with ht | ht
              · left; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                have hi1 : i ≠ 1 := by intro h; subst h; omega
                simp only [hi0, hi1, ↓reduceIte]; exact ht ⟨i.val - 2, by omega⟩
              · right; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                have hi1 : i ≠ 1 := by intro h; subst h; omega
                simp only [hi0, hi1, ↓reduceIte]; exact ht ⟨i.val - 2, by omega⟩
          · right; left; refine ⟨by simpa using h0, ?_, ?_, ?_⟩
            · rcases h1 with h1 | h1 <;> simp [h1]
            · rcases htail with ht | ht
              · left; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                have hi1 : i ≠ 1 := by intro h; subst h; omega
                simp only [hi0, hi1, ↓reduceIte]; exact ht ⟨i.val - 2, by omega⟩
              · right; intro i hi
                have hi0 : i ≠ 0 := by intro h; subst h; omega
                have hi1 : i ≠ 1 := by intro h; subst h; omega
                simp only [hi0, hi1, ↓reduceIte]; exact ht ⟨i.val - 2, by omega⟩
            · intro hall; apply hne0; funext j
              have h := hall ⟨j.val + 2, by omega⟩ (by dsimp; omega)
              have hi0 : (⟨j.val + 2, by omega⟩ : Fin 5) ≠ 0 := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              have hi1 : (⟨j.val + 2, by omega⟩ : Fin 5) ≠ 1 := by
                intro he; have := congrArg Fin.val he; dsimp at this; omega
              simp only [hi0, hi1, ↓reduceIte] at h
              exact h
          · right; right; refine ⟨?_, ?_⟩
            · rcases h0 with h0 | h0 <;> simp [h0]
            · rcases h1 with h1 | h1 <;> simp [h1]
      have hd12 : Disjoint S1 (S2 ∪ S3) := by
        rw [Finset.disjoint_left]; intro ⟨a, _, _⟩ h1 h2
        simp only [S1, S2, S3, p0_00, p0_01, p0_xy, Finset.mem_union, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2 with h2 | h2 <;> simp [h1.1] at h2
      have hd23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]; intro ⟨a, _, _⟩ h1 h2
        simp only [S2, S3, p0_01, p0_xy, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton] at h1 h2
        simp [h1.1] at h2
      rw [hbij, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd23]
      simp only [S1, S2, S3, Finset.card_product, hcardA, hcardB, hcardU,
        show p0_00.card = 1 by decide, show p0_01.card = 1 by decide,
        show p0_xy.card = 2 by decide, show p1_iz.card = 2 by decide]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5 → ZMod 2 × ZMod 2)))
      (p := fun f ↦ ‖pauliExpectation ψ f‖ = 0)
    have hcard_univ : (Finset.univ : Finset (Fin 5 → ZMod 2 × ZMod 2)).card = 1024 := by
      simp [Fintype.card_prod, ZMod.card]
    have hnz_eq : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
        ¬ ‖pauliExpectation ψ f‖ = 0).card = 314 := hnz_card
    rw [hcard_univ, hnz_eq] at htot
    omega
  omega

end Papers.arxiv_2106_07740
