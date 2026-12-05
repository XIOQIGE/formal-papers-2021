module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.LinearInterpSymbol

/-!
# Linear Interpolation Projector: Lemma 5.2 and Uniform Gram Positivity

Formalization of Lemma 5.2 (`\label{lemma:verify_p_bolten}`), the closed-form Gram matrix of
$\mathbf{p}_{L_r}(\theta)$, the `r = 2` Gram discrepancy witness, and uniform strict positive
definiteness (Section 5.2 lines 1492–1549 and Section 5.5 line 1786) of Bolten, Donatelli, Ferrari,
and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `linInterpSymbol_zero_mulVec_one`, `linInterpSymbol_pi_mulVec_one`,
  `conjTranspose_linInterpSymbol_zero_mulVec_one`: Lemma 5.2 (`\label{lemma:verify_p_bolten}`)
  action of $\mathbf{p}_{L_r}(0)$, $\mathbf{p}_{L_r}(\pi)$, and $\mathbf{p}_{L_r}(0)^H$ on
  $\mathbf{1}_r$.
* `floquetShift`, `conjTranspose_linInterpSymbol_mul_self_add`,
  `exists_linInterpSymbol_gram_two_discrepancy`, `eight_mul_norm_sq_le_re_linInterpSymbol_gram`,
  `posDef_linInterpSymbol_gram`, `injective_circulantProjector_linInterpSymbol`: exact Gram matrix,
  `r = 2` discrepancy witness, coercive bound $8 \|v\|_2^2$, and uniform Condition `(i)` positivity.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{lemma:verify_p_bolten}` & lines 1536–1549: `linInterpSymbol_zero_mulVec_one`,
  `linInterpSymbol_pi_mulVec_one`, `conjTranspose_linInterpSymbol_zero_mulVec_one`,
  `conjTranspose_linInterpSymbol_mul_self_add`, `eight_mul_norm_sq_le_re_linInterpSymbol_gram`,
  `posDef_linInterpSymbol_gram`, `injective_circulantProjector_linInterpSymbol`.
* Section 5.5 (line 1786): `exists_linInterpSymbol_gram_two_discrepancy`.

## Formalization notes

* Line 1786 (Section 5.5): at $r = 2$, the Gram matrix has off-diagonal entries
  $2 + 2e^{\pm 2i\theta}$ (equal to $4 \ne 2$ at $\theta = 0$,
  `exists_linInterpSymbol_gram_two_discrepancy`), rather than constant `2`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 3. Action on All-Ones Vector, Exact Gram Matrix, and Uniform Positivity -/

section OnesAndGram

private lemma star_linInterpCoeff_apply (s : ℤ) (r : ℕ) (α β : Fin r) :
    star (linInterpCoeff s r α β) = linInterpCoeff s r α β := by
  simp only [linInterpCoeff_apply]; split_ifs <;> simp

private lemma sum_tentStencil_mul_three_periods (r : ℕ) [NeZero r] (β : Fin r) (g : ℤ → ℂ) :
    (∑ s ∈ ({-1, 0, 1} : Finset ℤ), ∑ α : Fin r,
      tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) *
        g (s * (r : ℤ) + (α.val : ℤ))) =
      let c := 2 * (β.val : ℤ) + 1 - (r : ℤ)
      g (c - 1) + 2 * g c + g (c + 1) := by
  have hr : 0 < r := NeZero.pos r; have hβ := β.isLt
  let c : ℤ := 2 * (β.val : ℤ) + 1 - (r : ℤ)
  have hbij : (∑ s ∈ ({-1, 0, 1} : Finset ℤ), ∑ α : Fin r,
      tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - c) * g (s * (r : ℤ) + (α.val : ℤ))) =
      ∑ m ∈ Finset.Ico (-(r : ℤ)) (2 * (r : ℤ)), tentStencil (m - c) * g m := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ p.1 * (r : ℤ) + (p.2.val : ℤ)) ?_ ?_ ?_ ?_
    · rintro ⟨s, α⟩ hp; have := α.isLt; rw [Finset.mem_product] at hp; rcases hp with ⟨hs, _⟩
      rw [Finset.mem_Ico]; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    · rintro ⟨s₁, α₁⟩ hp₁ ⟨s₂, α₂⟩ hp₂ heq; have := α₁.isLt; have := α₂.isLt
      rw [Finset.mem_product] at hp₁ hp₂; rcases hp₁ with ⟨hs₁, _⟩; rcases hp₂ with ⟨hs₂, _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
      change s₁ * (r : ℤ) + (α₁.val : ℤ) = s₂ * (r : ℤ) + (α₂.val : ℤ) at heq
      have hs_eq : s₁ = s₂ := by
        rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;> omega
      subst hs_eq; congr 1; exact Fin.ext (by omega)
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm0 : m < 0
      · refine ⟨(-1, ⟨(m + (r : ℤ)).toNat, by omega⟩), by simp, ?_⟩; dsimp only; omega
      · by_cases hmr : m < (r : ℤ)
        · refine ⟨(0, ⟨m.toNat, by omega⟩), by simp, ?_⟩; dsimp only; omega
        · refine ⟨(1, ⟨(m - (r : ℤ)).toNat, by omega⟩), by simp, ?_⟩; dsimp only; omega
    · rintro ⟨s, α⟩ _; rfl
  change (∑ s ∈ ({-1, 0, 1} : Finset ℤ), ∑ α : Fin r,
    tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - c) * g (s * (r : ℤ) + (α.val : ℤ))) =
    g (c - 1) + 2 * g c + g (c + 1)
  rw [hbij]
  have hsub : ({c - 1, c, c + 1} : Finset ℤ) ⊆ Finset.Ico (-(r : ℤ)) (2 * (r : ℤ)) := by
    intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Ico]; dsimp only [c] at hm; rcases hm with rfl | rfl | rfl <;> omega
  have hm1 : c - 1 ∉ ({c, c + 1} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; dsimp only [c]; omega
  have hm2 : c ∉ ({c + 1} : Finset ℤ) := by simp only [Finset.mem_singleton]; dsimp only [c]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
    simp only [tentStencil_def, sub_self, show c - 1 - c = -1 by ring, show c + 1 - c = 1 by ring,
      ↓reduceIte, one_ne_zero, neg_eq_zero, or_true, true_or, one_mul]; ring
  · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    dsimp only [c] at hm ⊢
    have hz : tentStencil (m - (2 * (β.val : ℤ) + 1 - (r : ℤ))) = 0 := by
      simp only [tentStencil_def]; split_ifs <;> first | rfl | omega
    rw [hz, zero_mul]

private lemma split_fin_two_mul_sum {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin (2 * m) → M) :
    ∑ β : Fin (2 * m), g β =
      (∑ j : Fin m, g ⟨j.val, by omega⟩) + ∑ j : Fin m, g ⟨j.val + m, by omega⟩ := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    (finSumFinEquiv (m := m) (n := m)).trans (finCongr (Nat.two_mul m).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg g (Fin.ext (by simp [e, Nat.add_comm]))

private lemma sum_linInterpCoeff_zero_row {r : ℕ} [NeZero r] (α : Fin r) :
    ∑ β : Fin r, linInterpCoeff 0 r α β = 2 := by
  have hr : 0 < r := NeZero.pos r; have hα := α.isLt
  rcases (Nat.succ_le_of_lt hr).eq_or_lt with hr1 | hr2
  · subst hr1; rw [Fin.sum_univ_one]; fin_cases α; simp [linInterpCoeff_apply]
  · have hrew : ∀ β : Fin r, linInterpCoeff 0 r α β =
        tentStencil (((α.val + r - 1 : ℕ) : ℤ) - 2 * (β.val : ℤ)) := fun β ↦ by
      rw [linInterpCoeff_eq_tentStencil]; congr 1; omega
    simp_rw [hrew]; exact sum_tentStencil_two_mul (by omega)

private lemma sum_linInterpCoeff_pm_one_row {r : ℕ} [NeZero r] (α : Fin r) :
    (∑ β : Fin r, linInterpCoeff (-1) r α β) + (∑ β : Fin r, linInterpCoeff 1 r α β) = 2 := by
  have hr : 0 < r := NeZero.pos r; have hα := α.isLt
  have hs1 : ∑ β : Fin r, linInterpCoeff 1 r α β = if α.val = 0 then 1 else 0 := by
    rw [linInterpCoeff_one, Finset.sum_eq_single (⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ : Fin r)]
    · by_cases hα0 : α.val = 0
      · rw [show α = 0 from Fin.ext hα0]; simp
      · simp [hα0, show (0 : Fin r) ≠ α from fun h ↦ hα0 (congrArg Fin.val h).symm]
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hsm1 : ∑ β : Fin r, linInterpCoeff (-1) r α β = if α.val = 0 then 1 else 2 := by
    by_cases hα0 : α.val = 0
    · rw [Finset.sum_eq_single (0 : Fin r)]
      · rw [linInterpCoeff_apply_eq_tent]; dsimp only; simp only [Fin.val_zero, hα0, ↓reduceIte]
        split_ifs <;> first | rfl | omega
      · intro β _ hβ; have hne : β.val ≠ 0 := fun h ↦ hβ (Fin.ext h); clear hβ
        rw [linInterpCoeff_apply_eq_tent]; dsimp only; split_ifs <;> first | rfl | omega
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [hα0, ↓reduceIte]
      have hrew : ∀ β : Fin r, linInterpCoeff (-1) r α β =
          tentStencil (((α.val - 1 : ℕ) : ℤ) - 2 * (β.val : ℤ)) := fun β ↦ by
        rw [linInterpCoeff_eq_tentStencil]; congr 1; omega
      simp_rw [hrew]; exact sum_tentStencil_two_mul (by omega)
  rw [hsm1, hs1]; by_cases hα0 : α.val = 0 <;> simp [hα0]; norm_num

/-- At $\theta = 0$, the all-ones vector is an eigenvector of `linInterpSymbol r 0` with eigenvalue
`4`: $\mathbf{p}_{L_r}(0) \mathbf{1}_r = 4 \mathbf{1}_r$. -/
theorem linInterpSymbol_zero_mulVec_one (r : ℕ) :
    linInterpSymbol r 0 *ᵥ (fun _ ↦ 1) = (4 : ℂ) • (fun _ ↦ 1) := by
  ext α; rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact α.elim0
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, linInterpSymbol_apply,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Finset.sum_add_distrib]
    rw [add_assoc, sum_linInterpCoeff_zero_row α, sum_linInterpCoeff_pm_one_row α]; norm_num

private lemma exp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show -Complex.I * (Real.pi : ℂ) =
      (Real.pi : ℂ) * Complex.I - (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, div_one]

/-- At $\theta = \pi$, `linInterpSymbol r Real.pi` annihilates the all-ones vector:
$\mathbf{p}_{L_r}(\pi) \mathbf{1}_r = \mathbf{0}_r$. -/
theorem linInterpSymbol_pi_mulVec_one (r : ℕ) :
    linInterpSymbol r Real.pi *ᵥ (fun _ ↦ 1) = 0 := by
  ext α; rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact α.elim0
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, linInterpSymbol_apply,
      exp_neg_I_pi, exp_I_pi, neg_one_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    rw [sub_sub, sum_linInterpCoeff_zero_row α, sum_linInterpCoeff_pm_one_row α, sub_self]

/-- At $\theta = 0$, the all-ones vector is an eigenvector of `(linInterpSymbol r 0)ᴴ` with
eigenvalue `4`: $\mathbf{p}_{L_r}(0)^{\mathrm{H}} \mathbf{1}_r = 4 \mathbf{1}_r$. -/
theorem conjTranspose_linInterpSymbol_zero_mulVec_one (r : ℕ) :
    (linInterpSymbol r 0)ᴴ *ᵥ (fun _ ↦ 1) = (4 : ℂ) • (fun _ ↦ 1) := by
  ext β; rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact β.elim0
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, conjTranspose_apply,
      linInterpSymbol_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, star_add,
      star_linInterpCoeff_apply]
    have hrew : (∑ α : Fin r, (linInterpCoeff 0 r α β + linInterpCoeff (-1) r α β +
        linInterpCoeff 1 r α β)) = ∑ s ∈ ({-1, 0, 1} : Finset ℤ), ∑ α : Fin r,
          tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) * 1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [linInterpCoeff_eq_tentStencil, mul_one]; ring
    rw [hrew, sum_tentStencil_mul_three_periods r β (fun _ ↦ 1)]; norm_num

private lemma exp_I_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [show Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma exp_neg_I_add_pi (θ : ℝ) :
    Complex.exp (-Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [show -Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      -Complex.I * (θ : ℂ) + ((Real.pi : ℂ) * Complex.I - (2 * ↑Real.pi * Complex.I)) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, div_one]; ring

private lemma star_exp_I (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma star_exp_neg_I (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

private lemma sum_conjTranspose_linInterpCoeff_mul_self (r : ℕ) [NeZero r] :
    (linInterpCoeff (-1) r)ᴴ * linInterpCoeff (-1) r +
      (linInterpCoeff 0 r)ᴴ * linInterpCoeff 0 r +
      (linInterpCoeff 1 r)ᴴ * linInterpCoeff 1 r =
      (6 : ℂ) • 1 + shiftMatrix r 1 ℂ + shiftMatrix r (-1) ℂ := by
  ext β₁ β₂
  let c₂ : ℤ := 2 * (β₂.val : ℤ) + 1 - (r : ℤ)
  have hsum : ((linInterpCoeff (-1) r)ᴴ * linInterpCoeff (-1) r +
        (linInterpCoeff 0 r)ᴴ * linInterpCoeff 0 r +
        (linInterpCoeff 1 r)ᴴ * linInterpCoeff 1 r) β₁ β₂ =
      ∑ s ∈ ({-1, 0, 1} : Finset ℤ), ∑ α : Fin r,
        tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - (2 * (β₁.val : ℤ) + 1 - (r : ℤ))) *
          tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - c₂) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← add_assoc]
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
      linInterpCoeff_eq_tentStencil, star_tentStencil, c₂]
  rw [hsum, sum_tentStencil_mul_three_periods r β₁ (fun m ↦ tentStencil (m - c₂))]
  dsimp only
  let δ : ℤ := (β₁.val : ℤ) - (β₂.val : ℤ)
  have hc0 : (2 * (β₁.val : ℤ) + 1 - (r : ℤ)) - c₂ = 2 * δ := by dsimp only [c₂, δ]; ring
  have hcm1 : (2 * (β₁.val : ℤ) + 1 - (r : ℤ)) - 1 - c₂ = 2 * δ - 1 := by linarith [hc0]
  have hcp1 : (2 * (β₁.val : ℤ) + 1 - (r : ℤ)) + 1 - c₂ = 2 * δ + 1 := by linarith [hc0]
  rw [hcm1, hc0, hcp1]
  have h0_iff : (β₁ = β₂) ↔ δ = 0 := by rw [Fin.ext_iff]; dsimp only [δ]; omega
  simp only [tentStencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    shiftMatrix_apply, h0_iff]
  change _ = 6 * (if δ = 0 then 1 else 0) + (if δ = 1 then 1 else 0) + (if δ = -1 then 1 else 0)
  rcases eq_or_ne δ 0 with hδ0 | hδ0
  · rw [hδ0]; norm_num
  · rcases eq_or_ne δ 1 with hδ1 | hδ1
    · rw [hδ1]; norm_num
    · rcases eq_or_ne δ (-1) with hδm1 | hδm1
      · rw [hδm1]; norm_num
      · dsimp only [δ] at hδ0 hδ1 hδm1 ⊢
        simp only [hδ0, hδ1, hδm1,
          show 2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) - 1 ≠ 0 by omega,
          show ¬ (2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) - 1 = 1 ∨
            2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) - 1 = -1) by omega,
          show 2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) ≠ 0 by omega,
          show ¬ (2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) = 1 ∨
            2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) = -1) by omega,
          show 2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) + 1 ≠ 0 by omega,
          show ¬ (2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) + 1 = 1 ∨
            2 * ((β₁.val : ℤ) - (β₂.val : ℤ)) + 1 = -1) by omega, ↓reduceIte]
        norm_num

private lemma conjTranspose_linInterpCoeff_neg_one_mul_one (r : ℕ) [NeZero r] :
    (linInterpCoeff (-1) r)ᴴ * linInterpCoeff 1 r =
      single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 := by
  ext β₁ β₂
  rw [linInterpCoeff_one, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin r)]
  · rw [conjTranspose_apply, star_linInterpCoeff_apply, linInterpCoeff_apply_eq_tent]; dsimp only
    have h0 : (0 : Fin r).val = 0 := Nat.zero_mod r
    simp only [h0, Nat.cast_zero, single_apply, Fin.ext_iff]
    rw [show -1 * (r : ℤ) + 0 - (2 * (β₁.val : ℤ) + 1 - (r : ℤ)) = -2 * (β₁.val : ℤ) - 1 by ring]
    by_cases hβ₁ : 0 = β₁.val
    · simp [← hβ₁]
    · simp only [hβ₁, false_and, ↓reduceIte,
        show -2 * (β₁.val : ℤ) - 1 ≠ 0 by omega,
        show ¬ (-2 * (β₁.val : ℤ) - 1 = 1 ∨ -2 * (β₁.val : ℤ) - 1 = -1) by omega, zero_mul]
  · intro α _ hα; simp [Ne.symm hα]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Exact closed-form Gram matrix identity for all `r ≥ 1` and `θ : ℝ`:
$\mathbf{p}_{L_r}(\theta)^{\mathrm{H}}\mathbf{p}_{L_r}(\theta) +
\mathbf{p}_{L_r}(\theta + \pi)^{\mathrm{H}}\mathbf{p}_{L_r}(\theta + \pi) =
12 I_r + 2 J_r^{(1)} + 2 J_r^{(-1)} + 2 e^{2i\theta} E_{0, r-1} + 2 e^{-2i\theta} E_{r-1, 0}$. -/
theorem conjTranspose_linInterpSymbol_mul_self_add (r : ℕ) [NeZero r] (θ : ℝ) :
    (linInterpSymbol r θ)ᴴ * linInterpSymbol r θ +
      (linInterpSymbol r (θ + Real.pi))ᴴ * linInterpSymbol r (θ + Real.pi) =
      (12 : ℂ) • 1 + (2 : ℂ) • shiftMatrix r 1 ℂ + (2 : ℂ) • shiftMatrix r (-1) ℂ +
        (2 * Complex.exp (2 * Complex.I * (θ : ℂ))) •
          single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 +
        (2 * Complex.exp (-2 * Complex.I * (θ : ℂ))) •
          single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1 := by
  let X := linInterpCoeff 0 r; let A := linInterpCoeff (-1) r; let B := linInterpCoeff 1 r
  let z := Complex.exp (Complex.I * (θ : ℂ)); let w := Complex.exp (-Complex.I * (θ : ℂ))
  let Y := w • A + z • B
  have hp0 : linInterpSymbol r θ = X + Y := by
    simp only [linInterpSymbol_def, X, Y, A, B, z, w, add_assoc]
  have hp1 : linInterpSymbol r (θ + Real.pi) = X - Y := by
    simp only [linInterpSymbol_def, exp_neg_I_add_pi, exp_I_add_pi, neg_smul, X, Y, A, B, z, w]
    abel
  have hpara : (X + Y)ᴴ * (X + Y) + (X - Y)ᴴ * (X - Y) = (2 : ℂ) • (Xᴴ * X + Yᴴ * Y) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, two_smul]; abel
  have hzw : z * w = 1 := by
    dsimp only [z, w]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hwz : w * z = 1 := by rw [mul_comm, hzw]
  have hzz : z * z = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    dsimp only [z]; rw [← Complex.exp_add]; congr 1; ring
  have hww : w * w = Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
    dsimp only [w]; rw [← Complex.exp_add]; congr 1; ring
  have hY : Yᴴ * Y = Aᴴ * A + Bᴴ * B +
      Complex.exp (2 * Complex.I * (θ : ℂ)) • (Aᴴ * B) +
      Complex.exp (-2 * Complex.I * (θ : ℂ)) • (Bᴴ * A) := by
    dsimp only [Y]
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_exp_neg_I, star_exp_I]
    change (z • Aᴴ + w • Bᴴ) * (w • A + z • B) = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzw, hwz, hzz, hww, one_smul]; abel
  have hAB : Aᴴ * B = single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 :=
    conjTranspose_linInterpCoeff_neg_one_mul_one r
  have hBA : Bᴴ * A = single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1 := by
    have h := congrArg conjTranspose hAB; rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
    rw [h]; ext i j; simp only [conjTranspose_apply, single_apply]
    split_ifs with h1 h2 <;> simp_all
  have hdiag : Xᴴ * X + (Aᴴ * A + Bᴴ * B) =
      (6 : ℂ) • 1 + shiftMatrix r 1 ℂ + shiftMatrix r (-1) ℂ := by
    calc Xᴴ * X + (Aᴴ * A + Bᴴ * B) = Aᴴ * A + Xᴴ * X + Bᴴ * B := by abel
      _ = _ := sum_conjTranspose_linInterpCoeff_mul_self r
  rw [hp0, hp1, hpara, hY, hAB, hBA]
  have htot : Xᴴ * X + (Aᴴ * A + Bᴴ * B +
      Complex.exp (2 * Complex.I * (θ : ℂ)) •
        single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 +
      Complex.exp (-2 * Complex.I * (θ : ℂ)) •
        single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1) =
      (Xᴴ * X + (Aᴴ * A + Bᴴ * B)) +
      Complex.exp (2 * Complex.I * (θ : ℂ)) •
        single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 +
      Complex.exp (-2 * Complex.I * (θ : ℂ)) •
        single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1 := by abel
  rw [htot, hdiag]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Compiling discrepancy witness for the `r = 2` Gram matrix formula: at $\theta = 0$, entry
`(0, 1)` of $\mathbf{p}_{L_2}(0)^{\mathrm{H}}\mathbf{p}_{L_2}(0) +
\mathbf{p}_{L_2}(\pi)^{\mathrm{H}}\mathbf{p}_{L_2}(\pi)$ equals `4 ≠ 2`, refuting the constant
matrix `[[12, 2], [2, 12]]`. -/
theorem exists_linInterpSymbol_gram_two_discrepancy :
    ∃ θ : ℝ, θ = 0 ∧
      ((linInterpSymbol 2 θ)ᴴ * linInterpSymbol 2 θ +
        (linInterpSymbol 2 (θ + Real.pi))ᴴ * linInterpSymbol 2 (θ + Real.pi)) 0 1 = 4 ∧
      (linInterpSymbol 2 θ)ᴴ * linInterpSymbol 2 θ +
        (linInterpSymbol 2 (θ + Real.pi))ᴴ * linInterpSymbol 2 (θ + Real.pi) ≠
        of fun i j : Fin 2 ↦ if i = j then 12 else 2 := by
  have h01 : ((linInterpSymbol 2 0)ᴴ * linInterpSymbol 2 0 +
      (linInterpSymbol 2 (0 + Real.pi))ᴴ * linInterpSymbol 2 (0 + Real.pi)) 0 1 = 4 := by
    rw [conjTranspose_linInterpSymbol_mul_self_add 2 0]; simp [shiftMatrix_apply]; norm_num
  refine ⟨0, rfl, h01, fun heq ↦ ?_⟩
  have hval := congr_fun₂ heq 0 1; rw [h01] at hval; simp at hval

/-- Quasiperiodic $r \times r$ Floquet cyclic shift matrix $J_r^{{(1)}} + z E_{{0, r-1}}$. -/
def floquetShift (r : ℕ) [NeZero r] (z : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  shiftMatrix r 1 ℂ + z • single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1

/-- Unfolded definition of `floquetShift`. -/
theorem floquetShift_def (r : ℕ) [NeZero r] (z : ℂ) :
    floquetShift r z =
      shiftMatrix r 1 ℂ + z • single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 := by rfl

/-- Entrywise formula for `floquetShift`. -/
theorem floquetShift_apply (r : ℕ) [NeZero r] (z : ℂ) (α β : Fin r) :
    floquetShift r z α β =
      if β.val + 1 < r then (if α.val = β.val + 1 then 1 else 0)
      else (if α.val = 0 then z else 0) := by
  have hr : 0 < r := NeZero.pos r; have hα := α.isLt; have hβ := β.isLt
  simp only [floquetShift, Matrix.add_apply, shiftMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    single_apply, Fin.ext_iff, Fin.val_zero]
  by_cases hlt : β.val + 1 < r
  · simp [hlt, show r - 1 ≠ β.val by omega,
      show ((α.val : ℤ) - (β.val : ℤ) = 1) ↔ α.val = β.val + 1 by omega]
  · simp only [hlt, show r - 1 = β.val by omega, show (α.val : ℤ) - (β.val : ℤ) ≠ 1 by omega,
      and_true, ↓reduceIte, zero_add]
    by_cases hα0 : α.val = 0 <;> simp [hα0, eq_comm]

/-- Conjugate transpose of `floquetShift`. -/
theorem conjTranspose_floquetShift (r : ℕ) [NeZero r] (z : ℂ) :
    (floquetShift r z)ᴴ = shiftMatrix r (-1) ℂ +
      star z • single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1 := by
  ext α β; simp only [floquetShift, conjTranspose_add, shiftMatrix_conjTranspose,
    conjTranspose_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2; simp only [conjTranspose_apply, single_apply]; split_ifs with h1 h2 <;> simp_all

private lemma conjTranspose_floquetShift_mul_self (r : ℕ) [NeZero r] {z : ℂ}
    (hz : star z * z = 1) : (floquetShift r z)ᴴ * floquetShift r z = 1 := by
  ext β₁ β₂; have := β₁.isLt; have := β₂.isLt; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hlt₁ : β₁.val + 1 < r
  · rw [Finset.sum_eq_single (⟨β₁.val + 1, hlt₁⟩ : Fin r)]
    · simp only [conjTranspose_apply, floquetShift_apply, hlt₁, ↓reduceIte, star_one, one_mul,
        Fin.ext_iff]
      by_cases hlt₂ : β₂.val + 1 < r <;>
        simp only [hlt₂, Nat.succ_ne_zero, ↓reduceIte] <;> (split_ifs <;> first | rfl | omega)
    · intro α _ hα
      simp [conjTranspose_apply, floquetShift_apply, hlt₁,
        show α.val ≠ β₁.val + 1 from fun h ↦ hα (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [Finset.sum_eq_single (0 : Fin r)]
    · simp only [conjTranspose_apply, floquetShift_apply, hlt₁, ↓reduceIte, Fin.val_zero,
        Fin.ext_iff]
      by_cases hlt₂ : β₂.val + 1 < r
      · simp [hlt₂, show β₁.val ≠ β₂.val by omega]
      · simp only [hlt₂, ↓reduceIte, show β₁.val = β₂.val by omega]; exact hz
    · intro α _ hα
      simp [conjTranspose_apply, floquetShift_apply, hlt₁,
        show α.val ≠ 0 from fun h ↦ hα (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Right unitarity of `floquetShift r z` when `z * star z = 1`. -/
theorem floquetShift_mul_conjTranspose (r : ℕ) [NeZero r] {z : ℂ} (hz : z * star z = 1) :
    floquetShift r z * (floquetShift r z)ᴴ = 1 :=
  mul_eq_one_comm.mpr (conjTranspose_floquetShift_mul_self r (by rw [mul_comm, hz]))

private lemma gram_eq_eight_add_two_floquetShift (r : ℕ) [NeZero r] (θ : ℝ) :
    (linInterpSymbol r θ)ᴴ * linInterpSymbol r θ +
      (linInterpSymbol r (θ + Real.pi))ᴴ * linInterpSymbol r (θ + Real.pi) =
      (8 : ℂ) • 1 + (2 : ℂ) •
        ((1 + floquetShift r (Complex.exp (2 * Complex.I * (θ : ℂ))))ᴴ *
          (1 + floquetShift r (Complex.exp (2 * Complex.I * (θ : ℂ))))) := by
  let z := Complex.exp (2 * Complex.I * (θ : ℂ))
  have hstar : star z = Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
    dsimp only [z]; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  have hz : star z * z = 1 := by
    rw [hstar]; dsimp only [z]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  let U := floquetShift r z
  have hexp : (1 + U)ᴴ * (1 + U) = (2 : ℂ) • 1 + U + Uᴴ := by
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, conjTranspose_floquetShift_mul_self r hz,
      two_smul]; abel
  rw [conjTranspose_linInterpSymbol_mul_self_add,
    show floquetShift r (Complex.exp (2 * Complex.I * (θ : ℂ))) = U from rfl, hexp]
  have hU_adj : Uᴴ = shiftMatrix r (-1) ℂ + Complex.exp (-2 * Complex.I * (θ : ℂ)) •
      single ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 0 1 := by
    dsimp only [U]; rw [conjTranspose_floquetShift, hstar]
  rw [hU_adj]; dsimp only [U, floquetShift, z]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma star_dotProduct_self_re {n : ℕ} (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Uniform coercive lower bound for all `r : ℕ`, `θ : ℝ`, and `v : Fin r → ℂ`:
$8 \|v\|_2^2 \le \mathrm{Re}\big(v^{\mathrm{H}} (\mathbf{p}_{L_r}(\theta)^{\mathrm{H}}
\mathbf{p}_{L_r}(\theta) + \mathbf{p}_{L_r}(\theta + \pi)^{\mathrm{H}}
\mathbf{p}_{L_r}(\theta + \pi)) v\big)$. -/
theorem eight_mul_norm_sq_le_re_linInterpSymbol_gram (r : ℕ) (θ : ℝ) (v : Fin r → ℂ) :
    8 * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (((linInterpSymbol r θ)ᴴ * linInterpSymbol r θ +
        (linInterpSymbol r (θ + Real.pi))ᴴ * linInterpSymbol r (θ + Real.pi)) *ᵥ v)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Subsingleton.elim (WithLp.toLp 2 v) 0]
  · have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    rw [gram_eq_eight_add_two_floquetShift r θ]
    set B := 1 + floquetShift r (Complex.exp (2 * Complex.I * (θ : ℂ)))
    have hB : star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    rw [RCLike.re_to_complex, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, hB, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, star_dotProduct_self_re]
    linarith [sq_nonneg ‖WithLp.toLp 2 (B *ᵥ v)‖]

/-- Uniform strict positive definiteness of
$\mathbf{p}_{L_r}(\theta)^{\mathrm{H}}\mathbf{p}_{L_r}(\theta) +
\mathbf{p}_{L_r}(\theta + \pi)^{\mathrm{H}}\mathbf{p}_{L_r}(\theta + \pi)$ for all `r : ℕ` and
`θ : ℝ`. -/
theorem posDef_linInterpSymbol_gram (r : ℕ) (θ : ℝ) :
    PosDef ((linInterpSymbol r θ)ᴴ * linInterpSymbol r θ +
      (linInterpSymbol r (θ + Real.pi))ᴴ * linInterpSymbol r (θ + Real.pi)) := by
  have hpsd := (posSemidef_conjTranspose_mul_self (linInterpSymbol r θ)).add
    (posSemidef_conjTranspose_mul_self (linInterpSymbol r (θ + Real.pi)))
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  have hnorm_pos : 0 < ‖WithLp.toLp 2 v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0))
  have hre := eight_mul_norm_sq_le_re_linInterpSymbol_gram r θ v
  exact RCLike.pos_iff.mpr ⟨by linarith,
    (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).2⟩

/-- Full column rank of the block-circulant cutting projector associated with `linInterpSymbol r`
for every `k ≥ 1` and `r : ℕ`. -/
theorem injective_circulantProjector_linInterpSymbol (k : ℕ) [NeZero k] (r : ℕ) :
    Function.Injective (circulantProjector k (linInterpSymbol r)).mulVec :=
  (injective_circulantProjector_mulVec_iff k (linInterpSymbol r)).mpr fun _ ↦
    posDef_linInterpSymbol_gram r _

end OnesAndGram

end Papers.arxiv_2101_06434
