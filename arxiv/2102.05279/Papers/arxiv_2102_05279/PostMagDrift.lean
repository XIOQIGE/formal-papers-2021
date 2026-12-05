module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.PostMagCoupling

/-!
# Post-Magnetization Couplings: Drift, Supermartingale Property, and Non-Laziness

This module proves parts (ii) and (iii) and the path-space supermartingale property of Lemma
`\thlabel{postmagcoupling}` from Section 4 of Heejune Kim, *Cutoff phenomenon of the Glauber
dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`).

## Main declarations

- **Part (ii) drift `-R^{(i)} / n`**:
  `vecExpect_postMagMatrix_coordDiffR_sub`, `vecExpect_postMagAbsorbedMatrix_coordDiffR_sub`.
- **Supermartingale property for `|R^{(i)}|`**:
  `vecExpect_postMagAbsorbedMatrix_abs_coordDiffR_le`,
  `supermartingale_abs_coordDiffR_postMagAbsorbedKernel`.
- **Part (iii) uniform non-laziness lower bound `partProp sizes i / 352`**:
  `partProp_div_le_sum_postMagMatrix_coordDiffR_ne`,
  `partProp_div_le_sum_postMagAbsorbedMatrix_coordDiffR_ne`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- `\thlabel{postmagcoupling}` part (ii): `vecExpect_postMagMatrix_coordDiffR_sub`,
  `vecExpect_postMagAbsorbedMatrix_coordDiffR_sub`.
- `\thlabel{postmagcoupling}` supermartingale of $|R^{(i)}|$ (line 940):
  `vecExpect_postMagAbsorbedMatrix_abs_coordDiffR_le`,
  `supermartingale_abs_coordDiffR_postMagAbsorbedKernel`.
- `\thlabel{postmagcoupling}` part (iii): `partProp_div_le_sum_postMagMatrix_coordDiffR_ne`,
  `partProp_div_le_sum_postMagAbsorbedMatrix_coordDiffR_ne`.

## Source notes

None. (Note: in `\thlabel{postmagcoupling}` of `arXiv:2102.05279`, the non-laziness lower bound
$p_i / 352$ in part (iii) holds uniformly for all `β : ℝ` since `1 / 2 ≤ max (rPlus β x)
(rMinus β x)`, while the `supermartingale` property of `|R^{(i)}|` uses the absorbed coupling
`postMagAbsorbedKernel` when $R^{(i)}$ hits $0$, matching line 940 of
`main.tex`.)
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section PostMagDrift

private lemma sum_sitePairStep_mul_delta {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes)
    (σ σ' : Config sizes) (i j : Fin m) (v w : Fin (sizes j)) (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
    ∑ q : Config sizes × Config sizes,
        sitePairStep sizes β σ σ' j v w q.1 q.2 *
          (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
      if j = i then
        (totalVertices sizes : ℝ)⁻¹ *
          ((if ref ⟨j, w⟩ = true then 1 else 0) - (if ref ⟨j, v⟩ = true then 1 else 0)) *
            (rPlus β (meanField sizes σ j) - (if σ ⟨j, v⟩ = true then 1 else 0))
      else 0 := by
  let qT : Config sizes × Config sizes :=
    (Function.update σ ⟨j, v⟩ true, Function.update σ' ⟨j, w⟩ true)
  let qF : Config sizes × Config sizes :=
    (Function.update σ ⟨j, v⟩ false, Function.update σ' ⟨j, w⟩ false)
  have hne : qT ≠ qF := by
    intro h; have h1 := congrFun (congrArg Prod.fst h) ⟨j, v⟩
    simp [qT, qF] at h1
  have hsplit (q : Config sizes × Config sizes) :
      sitePairStep sizes β σ σ' j v w q.1 q.2 *
          (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
        (totalVertices sizes : ℝ)⁻¹ *
          ((if q = qT then rPlus β (meanField sizes σ j) *
              (coordDiffR sizes ref qT.1 qT.2 i - coordDiffR sizes ref σ σ' i) else 0) +
            (if q = qF then rMinus β (meanField sizes σ j) *
              (coordDiffR sizes ref qF.1 qF.2 i - coordDiffR sizes ref σ σ' i) else 0)) := by
    rw [sitePairStep_def]
    by_cases h1 : q = qT
    · subst h1
      have h1a : qT.1 = Function.update σ ⟨j, v⟩ true ∧
          qT.2 = Function.update σ' ⟨j, w⟩ true := ⟨rfl, rfl⟩
      have h2a : ¬ (qT.1 = Function.update σ ⟨j, v⟩ false ∧
          qT.2 = Function.update σ' ⟨j, w⟩ false) := fun h ↦ hne (Prod.ext h.1 h.2)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1a), ite_eq_right_of_eq_false _ _ (eq_false h2a),
        ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hne)]; ring
    · by_cases h2 : q = qF
      · subst h2
        have h1a : ¬ (qF.1 = Function.update σ ⟨j, v⟩ true ∧
            qF.2 = Function.update σ' ⟨j, w⟩ true) := fun h ↦ hne (Prod.ext h.1 h.2).symm
        have h2a : qF.1 = Function.update σ ⟨j, v⟩ false ∧
            qF.2 = Function.update σ' ⟨j, w⟩ false := ⟨rfl, rfl⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1a), ite_eq_left_of_eq_true _ _ (eq_true h2a),
          ite_eq_right_of_eq_false _ _ (eq_false hne.symm),
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]; ring
      · have h1a : ¬ (q.1 = Function.update σ ⟨j, v⟩ true ∧
            q.2 = Function.update σ' ⟨j, w⟩ true) := fun h ↦ h1 (Prod.ext h.1 h.2)
        have h2a : ¬ (q.1 = Function.update σ ⟨j, v⟩ false ∧
            q.2 = Function.update σ' ⟨j, w⟩ false) := fun h ↦ h2 (Prod.ext h.1 h.2)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1a),
          ite_eq_right_of_eq_false _ _ (eq_false h2a),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2)]; ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, qT, qF,
    coordDiffR_update_pair sizes ref i j v w hvw true,
    coordDiffR_update_pair sizes ref i j v w hvw false]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, add_sub_cancel_left, Bool.false_eq_true]
    have hr := rPlus_add_rMinus β (meanField sizes σ j)
    cases σ ⟨j, v⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]; ring
    · simp only [↓reduceIte]
      have hrm : rMinus β (meanField sizes σ j) = 1 - rPlus β (meanField sizes σ j) := by linarith
      rw [hrm]; ring
  · simp [hji]

private lemma sum_site_delta_eq_neg_coordDiffR {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref : Config sizes) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m) :
    ∑ v : Fin (sizes i),
      ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
        (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
          ((totalVertices sizes : ℝ)⁻¹ *
            ((if ref ⟨i, w⟩ = true then 1 else 0) - (if ref ⟨i, v⟩ = true then 1 else 0)) *
            (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0))) =
      -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) := by
  have hpos_eq : posSpinCount sizes σ' i = posSpinCount sizes σ i := by
    exact_mod_cast (congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hmag i)).symm
  have hneg_eq : negSpinCount sizes σ' i = negSpinCount sizes σ i := by
    rw [negSpinCount_def, negSpinCount_def, hpos_eq]
  have h_inv_diff (v : Fin (sizes i)) :
      (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
          (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
            ((totalVertices sizes : ℝ)⁻¹ *
              ((if ref ⟨i, w⟩ = true then 1 else 0) - (if ref ⟨i, v⟩ = true then 1 else 0)) *
              (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)))) =
        (totalVertices sizes : ℝ)⁻¹ *
          (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)) *
          ((matchedCount sizes σ σ' i v : ℝ)⁻¹ *
            (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
              (if ref ⟨i, w⟩ = true then (1 : ℝ) else 0)) -
            (if ref ⟨i, v⟩ = true then 1 else 0)) := by
    rw [← Finset.mul_sum]
    have hconst :
        ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (totalVertices sizes : ℝ)⁻¹ *
              ((if ref ⟨i, w⟩ = true then 1 else 0) - (if ref ⟨i, v⟩ = true then 1 else 0)) *
              (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)) =
          (totalVertices sizes : ℝ)⁻¹ *
            (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)) *
            ((∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (if ref ⟨i, w⟩ = true then (1 : ℝ) else 0)) -
              (matchedCount sizes σ σ' i v : ℝ) * (if ref ⟨i, v⟩ = true then 1 else 0)) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, ← matchedCount_def]; ring
    rw [hconst]
    have hm0 : (matchedCount sizes σ σ' i v : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (matchedCount_pos_of_mag_eq sizes hmag i v)).ne'
    have hmc : (matchedCount sizes σ σ' i v : ℝ)⁻¹ * (matchedCount sizes σ σ' i v : ℝ) = 1 :=
      inv_mul_cancel₀ hm0
    calc (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
          ((totalVertices sizes : ℝ)⁻¹ * (rPlus β (meanField sizes σ i) -
            (if σ ⟨i, v⟩ = true then 1 else 0)) *
            ((∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                if ref ⟨i, w⟩ = true then (1 : ℝ) else 0) -
              (matchedCount sizes σ σ' i v : ℝ) * (if ref ⟨i, v⟩ = true then 1 else 0)))
        = (totalVertices sizes : ℝ)⁻¹ *
            (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)) *
            ((matchedCount sizes σ σ' i v : ℝ)⁻¹ *
              (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                if ref ⟨i, w⟩ = true then (1 : ℝ) else 0) -
              ((matchedCount sizes σ σ' i v : ℝ)⁻¹ * (matchedCount sizes σ σ' i v : ℝ)) *
                (if ref ⟨i, v⟩ = true then 1 else 0)) := by ring
      _ = _ := by rw [hmc, one_mul]
  simp_rw [h_inv_diff]
  have hsum_ref_pos :
      (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = true ∧ ref ⟨i, w⟩ = true).card =
        coordU sizes ref σ' i := rfl
  have hsum_ref_neg :
      (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = false ∧ ref ⟨i, w⟩ = true).card =
        posSpinCount sizes ref i - coordU sizes ref σ' i := by rw [← card_quadB]; rfl
  have hterm_b (v : Fin (sizes i)) :
      (totalVertices sizes : ℝ)⁻¹ *
        (rPlus β (meanField sizes σ i) - (if σ ⟨i, v⟩ = true then 1 else 0)) *
        ((matchedCount sizes σ σ' i v : ℝ)⁻¹ *
          (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            if ref ⟨i, w⟩ = true then (1 : ℝ) else 0) -
          (if ref ⟨i, v⟩ = true then 1 else 0)) =
      if σ ⟨i, v⟩ = true then
        (totalVertices sizes : ℝ)⁻¹ * (rPlus β (meanField sizes σ i) - 1) *
          ((posSpinCount sizes σ i : ℝ)⁻¹ * (coordU sizes ref σ' i : ℝ) -
            (if ref ⟨i, v⟩ = true then 1 else 0))
      else
        (totalVertices sizes : ℝ)⁻¹ * rPlus β (meanField sizes σ i) *
          ((negSpinCount sizes σ i : ℝ)⁻¹ *
            ((posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ' i : ℝ)) -
            (if ref ⟨i, v⟩ = true then 1 else 0)) := by
    cases hv : σ ⟨i, v⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hm : (matchedCount sizes σ σ' i v : ℝ) = (negSpinCount sizes σ i : ℝ) := by
        simpa [hv] using matchedCount_eq_pos_or_neg sizes hmag i v
      have hs : (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = false),
          if ref ⟨i, w⟩ = true then (1 : ℝ) else 0) =
          (posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ' i : ℝ) := by
        rw [Finset.sum_boole, Finset.filter_filter, hsum_ref_neg,
          Nat.cast_sub (coordU_le_posSpinCount sizes ref σ' i)]
      rw [hm, hs]
    · simp only [↓reduceIte]
      have hm : (matchedCount sizes σ σ' i v : ℝ) = (posSpinCount sizes σ i : ℝ) := by
        simpa [hv] using matchedCount_eq_pos_or_neg sizes hmag i v
      have hs : (∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = true),
          if ref ⟨i, w⟩ = true then (1 : ℝ) else 0) = (coordU sizes ref σ' i : ℝ) := by
        rw [Finset.sum_boole, Finset.filter_filter, hsum_ref_pos]
      rw [hm, hs]
  simp_rw [hterm_b, Finset.sum_ite]
  have h1 :
      ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true),
          (totalVertices sizes : ℝ)⁻¹ * (rPlus β (meanField sizes σ i) - 1) *
            ((posSpinCount sizes σ i : ℝ)⁻¹ * (coordU sizes ref σ' i : ℝ) -
              if ref ⟨i, v⟩ = true then 1 else 0) =
        (totalVertices sizes : ℝ)⁻¹ * (rPlus β (meanField sizes σ i) - 1) *
          coordDiffR sizes ref σ σ' i := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← posSpinCount_eq_card_filter, Finset.sum_boole, Finset.filter_filter]
    change _ * ((posSpinCount sizes σ i : ℝ) * ((posSpinCount sizes σ i : ℝ)⁻¹ * _) -
      (coordU sizes ref σ i : ℝ)) = _
    by_cases hp0 : posSpinCount sizes σ i = 0
    · have hu0 : coordU sizes ref σ i = 0 := by
        have h' : coordU sizes ref σ i ≤ posSpinCount sizes σ i := by
          rw [coordU_def, posSpinCount_eq_card_filter]
          exact Finset.card_le_card fun _ hv ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
        omega
      have hu'0 : coordU sizes ref σ' i = 0 := by
        have h' : coordU sizes ref σ' i ≤ posSpinCount sizes σ' i := by
          rw [coordU_def, posSpinCount_eq_card_filter]
          exact Finset.card_le_card fun _ hv ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
        omega
      simp [hp0, hu0, hu'0, coordDiffR_def]
    · have hp_ne : (posSpinCount sizes σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      rw [← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul, ← coordDiffR_def]
  have h2 :
      ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ ¬σ ⟨i, v⟩ = true),
          (totalVertices sizes : ℝ)⁻¹ * rPlus β (meanField sizes σ i) *
            ((negSpinCount sizes σ i : ℝ)⁻¹ *
                ((posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ' i : ℝ)) -
              if ref ⟨i, v⟩ = true then 1 else 0) =
        (totalVertices sizes : ℝ)⁻¹ * rPlus β (meanField sizes σ i) *
          (-(coordDiffR sizes ref σ σ' i)) := by
    have hfilt : (Finset.univ.filter fun v : Fin (sizes i) ↦ ¬σ ⟨i, v⟩ = true) =
        Finset.univ.filter fun v ↦ σ ⟨i, v⟩ = false := by
      ext v; cases σ ⟨i, v⟩ <;> simp
    rw [hfilt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← negSpinCount_eq_card_filter, Finset.sum_boole, Finset.filter_filter]
    have hB :
        (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = true).card =
          posSpinCount sizes ref i - coordU sizes ref σ i := by rw [← card_quadB]; rfl
    rw [hB, Nat.cast_sub (coordU_le_posSpinCount sizes ref σ i)]
    by_cases hn0 : negSpinCount sizes σ i = 0
    · have hB0 : (quadB sizes ref σ i).card = 0 := by
        have := Finset.card_le_card (s := quadB sizes ref σ i)
          (t := Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false)
          fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
        rw [← negSpinCount_eq_card_filter, hn0] at this; omega
      have hB'0 : (quadB sizes ref σ' i).card = 0 := by
        have := Finset.card_le_card (s := quadB sizes ref σ' i)
          (t := Finset.univ.filter fun v : Fin (sizes i) ↦ σ' ⟨i, v⟩ = false)
          fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
        rw [← negSpinCount_eq_card_filter, hneg_eq, hn0] at this; omega
      rw [card_quadB] at hB0 hB'0
      have hU1 : coordU sizes ref σ i = posSpinCount sizes ref i := by
        have := coordU_le_posSpinCount sizes ref σ i; omega
      have hU2 : coordU sizes ref σ' i = posSpinCount sizes ref i := by
        have := coordU_le_posSpinCount sizes ref σ' i; omega
      simp [hn0, hU1, hU2, coordDiffR_def]
    · have hn_ne : (negSpinCount sizes σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, coordDiffR_def]; ring
  rw [h1, h2]; ring

/-- **Part (ii) of Lemma `\thlabel{postmagcoupling}` for `postMagMatrix`**: expected one-step
increment of `coordDiffR sizes ref · · i` equals `-coordDiffR sizes ref σ σ' i / n`. -/
theorem vecExpect_postMagMatrix_coordDiffR_sub {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref : Config sizes) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m) :
    vecExpect (postMagMatrix sizes β (σ, σ'))
        (fun q ↦ coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
      -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) := by
  rw [vecExpect_apply, postMagMatrix_def]
  simp only [Matrix.of_apply, hmag, ↓reduceIte]
  have hswap :
      ∑ q : Config sizes × Config sizes,
          (∑ j : Fin m, ∑ v : Fin (sizes j),
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
                (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                  sitePairStep sizes β σ σ' j v w q.1 q.2) *
            (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
        ∑ j : Fin m, ∑ v : Fin (sizes j),
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
            (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
              ∑ q : Config sizes × Config sizes,
                sitePairStep sizes β σ σ' j v w q.1 q.2 *
                  (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hswap]
  have hinner (j : Fin m) :
      ∑ v : Fin (sizes j),
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
            (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
              ∑ q : Config sizes × Config sizes,
                sitePairStep sizes β σ σ' j v w q.1 q.2 *
                  (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
        if j = i then -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) else 0 := by
    have hstep (v w : Fin (sizes j))
        (hw : w ∈ Finset.univ.filter fun w ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
        (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
            ∑ q : Config sizes × Config sizes,
              sitePairStep sizes β σ σ' j v w q.1 q.2 *
                (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
          if j = i then
            (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
              ((totalVertices sizes : ℝ)⁻¹ *
                ((if ref ⟨j, w⟩ = true then 1 else 0) - (if ref ⟨j, v⟩ = true then 1 else 0)) *
                (rPlus β (meanField sizes σ j) - (if σ ⟨j, v⟩ = true then 1 else 0)))
          else 0 := by
      rw [sum_sitePairStep_mul_delta sizes β ref σ σ' i j v w (Finset.mem_filter.mp hw).2]
      split_ifs <;> ring
    have hcong :
        ∑ v : Fin (sizes j),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
              (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                ∑ q : Config sizes × Config sizes,
                  sitePairStep sizes β σ σ' j v w q.1 q.2 *
                    (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
          ∑ v : Fin (sizes j),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
              if j = i then
                (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                  ((totalVertices sizes : ℝ)⁻¹ *
                    ((if ref ⟨j, w⟩ = true then 1 else 0) - (if ref ⟨j, v⟩ = true then 1 else 0)) *
                    (rPlus β (meanField sizes σ j) - (if σ ⟨j, v⟩ = true then 1 else 0)))
              else 0 :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w hw ↦ hstep v w hw
    rw [hcong]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; exact sum_site_delta_eq_neg_coordDiffR sizes β ref hmag j
    · simp [hji]
  simp_rw [hinner]; simp

/-- **Part (ii) of Lemma `\thlabel{postmagcoupling}` for `postMagAbsorbedMatrix`**: expected
one-step increment of `coordDiffR sizes ref · · i` equals `-coordDiffR sizes ref σ σ' i / n`. -/
theorem vecExpect_postMagAbsorbedMatrix_coordDiffR_sub {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref : Config sizes) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m) :
    vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
        (fun q ↦ coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
      -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) := by
  by_cases hR : coordDiffR sizes ref σ σ' i = 0
  · rw [hR, neg_zero, zero_div, vecExpect_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : configToMagState sizes q.1 = configToMagState sizes q.2 ∧
        coordDiffR sizes ref q.1 q.2 i = 0
    · simp [hq.2]
    · have hne : configToMagState sizes q.1 ≠ configToMagState sizes q.2 ∨
          coordDiffR sizes ref q.1 q.2 i ≠ 0 := by tauto
      rw [postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hmag i hR hne, zero_mul]
  · rw [vecExpect_apply, postMagAbsorbedMatrix_def]
    simp only [Matrix.of_apply, hmag, ↓reduceIte]
    have hswap :
        ∑ q : Config sizes × Config sizes,
            (∑ j : Fin m, ∑ v : Fin (sizes j),
                if coordDiffR sizes ref σ σ' j = 0 then
                  sitePairStep sizes β σ σ' j v (zeroDiffBlockPerm sizes ref σ σ' j v) q.1 q.2
                else
                  ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
                    (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                      sitePairStep sizes β σ σ' j v w q.1 q.2) *
              (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) =
          ∑ j : Fin m, ∑ v : Fin (sizes j),
            if coordDiffR sizes ref σ σ' j = 0 then
              ∑ q : Config sizes × Config sizes,
                sitePairStep sizes β σ σ' j v (zeroDiffBlockPerm sizes ref σ σ' j v) q.1 q.2 *
                  (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i)
            else
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
                (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                  ∑ q : Config sizes × Config sizes,
                    sitePairStep sizes β σ σ' j v w q.1 q.2 *
                      (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hRj : coordDiffR sizes ref σ σ' j = 0
      · simp [hRj]
      · simp only [hRj, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hswap]
    have hinner (j : Fin m) :
        (∑ v : Fin (sizes j),
          if coordDiffR sizes ref σ σ' j = 0 then
            ∑ q : Config sizes × Config sizes,
              sitePairStep sizes β σ σ' j v (zeroDiffBlockPerm sizes ref σ σ' j v) q.1 q.2 *
                (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i)
          else
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
              (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                ∑ q : Config sizes × Config sizes,
                  sitePairStep sizes β σ σ' j v w q.1 q.2 *
                    (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i)) =
          if j = i then -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) else 0 := by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, hR]
        have hstep (v w : Fin (sizes j))
            (hw : w ∈ Finset.univ.filter fun w ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
            (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                ∑ q : Config sizes × Config sizes,
                  sitePairStep sizes β σ σ' j v w q.1 q.2 *
                    (coordDiffR sizes ref q.1 q.2 j - coordDiffR sizes ref σ σ' j) =
              (matchedCount sizes σ σ' j v : ℝ)⁻¹ *
                ((totalVertices sizes : ℝ)⁻¹ *
                  ((if ref ⟨j, w⟩ = true then 1 else 0) - (if ref ⟨j, v⟩ = true then 1 else 0)) *
                  (rPlus β (meanField sizes σ j) - (if σ ⟨j, v⟩ = true then 1 else 0))) := by
          rw [sum_sitePairStep_mul_delta sizes β ref σ σ' j j v w (Finset.mem_filter.mp hw).2]; simp
        rw [Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w hw ↦ hstep v w hw]
        exact sum_site_delta_eq_neg_coordDiffR sizes β ref hmag j
      · simp only [hji, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hRj : coordDiffR sizes ref σ σ' j = 0
        · simp only [hRj, ↓reduceIte]
          rw [sum_sitePairStep_mul_delta sizes β ref σ σ' i j v
            (zeroDiffBlockPerm sizes ref σ σ' j v) (zeroDiffBlockPerm_spec sizes ref hmag hRj v).2]
          simp [hji]
        · simp only [hRj, ↓reduceIte]; refine Finset.sum_eq_zero fun w hw ↦ ?_
          rw [sum_sitePairStep_mul_delta sizes β ref σ σ' i j v w (Finset.mem_filter.mp hw).2]
          simp [hji]
    simp_rw [hinner]; simp

/-- **Supermartingale one-step contraction for `|coordDiffR|`** under `postMagAbsorbedMatrix`. -/
theorem vecExpect_postMagAbsorbedMatrix_abs_coordDiffR_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m) :
    vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
        (fun q ↦ |coordDiffR sizes ref q.1 q.2 i|) =
      (1 - (totalVertices sizes : ℝ)⁻¹) * |coordDiffR sizes ref σ σ' i| ∧
      vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
        (fun q ↦ |coordDiffR sizes ref q.1 q.2 i|) ≤ |coordDiffR sizes ref σ σ' i| := by
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hP := isStochasticMatrix_postMagAbsorbedMatrix hn β ref
  have hdrift := vecExpect_postMagAbsorbedMatrix_coordDiffR_sub sizes β ref hmag i
  have hsame_sign : ∀ q : Config sizes × Config sizes,
      postMagAbsorbedMatrix sizes β ref (σ, σ') q ≠ 0 →
      (0 ≤ coordDiffR sizes ref σ σ' i → 0 ≤ coordDiffR sizes ref q.1 q.2 i) ∧
        (coordDiffR sizes ref σ σ' i ≤ 0 → coordDiffR sizes ref q.1 q.2 i ≤ 0) := by
    intro q hq_ne
    have hstep_bound : |coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i| ≤ 1 := by
      rw [postMagAbsorbedMatrix_def, Matrix.of_apply] at hq_ne
      simp only [hmag, ↓reduceIte] at hq_ne
      by_contra hgt; apply hq_ne
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hsub (w : Fin (sizes j)) (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
          sitePairStep sizes β σ σ' j v w q.1 q.2 = 0 := by
        rw [sitePairStep_def]
        have hbt (b : Bool) : ¬ (q.1 = Function.update σ ⟨j, v⟩ b ∧
            q.2 = Function.update σ' ⟨j, w⟩ b) := by
          rintro ⟨hq1, hq2⟩; apply hgt
          have hqeq : coordDiffR sizes ref q.1 q.2 i =
              coordDiffR sizes ref (Function.update σ ⟨j, v⟩ b)
                (Function.update σ' ⟨j, w⟩ b) i := by rw [hq1, hq2]
          rw [hqeq, coordDiffR_update_pair sizes ref i j v w hvw b, add_sub_cancel_left]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            cases ref ⟨j, w⟩ <;> cases ref ⟨j, v⟩ <;> cases b <;> cases σ ⟨j, v⟩ <;> norm_num
          · simp [hji]
        simp [hbt true, hbt false]
      split_ifs with hRj
      · exact hsub _ (zeroDiffBlockPerm_spec sizes ref hmag hRj v).2
      · refine Finset.sum_eq_zero fun w hw ↦ ?_; rw [hsub w (Finset.mem_filter.mp hw).2, mul_zero]
    have hint0 : ∃ z : ℤ, coordDiffR sizes ref σ σ' i = z :=
      ⟨(coordU sizes ref σ' i : ℤ) - (coordU sizes ref σ i : ℤ), by simp [coordDiffR_def]⟩
    have hint1 : ∃ z : ℤ, coordDiffR sizes ref q.1 q.2 i = z :=
      ⟨(coordU sizes ref q.2 i : ℤ) - (coordU sizes ref q.1 i : ℤ), by simp [coordDiffR_def]⟩
    rcases hint0 with ⟨z₀, hz₀⟩; rcases hint1 with ⟨z₁, hz₁⟩
    rw [hz₀, hz₁] at hstep_bound ⊢
    have hzd : |z₁ - z₀| ≤ 1 := by exact_mod_cast hstep_bound
    have hzd2 : -1 ≤ z₁ - z₀ ∧ z₁ - z₀ ≤ 1 := abs_le.mp hzd
    constructor
    · intro h0; have hz0_ge : 0 ≤ z₀ := by exact_mod_cast h0
      by_cases hz : z₀ = 0
      · have h0r : coordDiffR sizes ref σ σ' i = 0 := by rw [hz₀, hz]; simp
        by_contra hneg
        have hz1_ne : z₁ ≠ 0 := by
          have : ¬ (0 ≤ (z₁ : ℝ)) := hneg
          intro heq; apply this; rw [heq]; norm_num
        exact hq_ne (postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hmag i h0r
          (Or.inr (by rw [hz₁]; exact_mod_cast hz1_ne)))
      · exact_mod_cast (by omega : 0 ≤ z₁)
    · intro h0; have hz0_le : z₀ ≤ 0 := by exact_mod_cast h0
      by_cases hz : z₀ = 0
      · have h0r : coordDiffR sizes ref σ σ' i = 0 := by rw [hz₀, hz]; simp
        by_contra hpos
        have hz1_ne : z₁ ≠ 0 := by
          have : ¬ ((z₁ : ℝ) ≤ 0) := hpos
          intro heq; apply this; rw [heq]; norm_num
        exact hq_ne (postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hmag i h0r
          (Or.inr (by rw [hz₁]; exact_mod_cast hz1_ne)))
      · exact_mod_cast (by omega : z₁ ≤ 0)
  have heq_abs :
      vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
          (fun q ↦ |coordDiffR sizes ref q.1 q.2 i|) =
        (1 - (totalVertices sizes : ℝ)⁻¹) * |coordDiffR sizes ref σ σ' i| := by
    have hexp_self :
        vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
            (fun q ↦ coordDiffR sizes ref q.1 q.2 i) =
          (1 - (totalVertices sizes : ℝ)⁻¹) * coordDiffR sizes ref σ σ' i := by
      have hrow := hP.row_sum (σ, σ')
      rw [vecExpect_apply] at hdrift ⊢
      have hsub :
          (∑ q : Config sizes × Config sizes, postMagAbsorbedMatrix sizes β ref (σ, σ') q *
              (coordDiffR sizes ref q.1 q.2 i - coordDiffR sizes ref σ σ' i)) =
            (∑ q : Config sizes × Config sizes, postMagAbsorbedMatrix sizes β ref (σ, σ') q *
                coordDiffR sizes ref q.1 q.2 i) -
              (∑ q : Config sizes × Config sizes, postMagAbsorbedMatrix sizes β ref (σ, σ') q *
                coordDiffR sizes ref σ σ' i) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hconst : ∑ q : Config sizes × Config sizes,
          postMagAbsorbedMatrix sizes β ref (σ, σ') q * coordDiffR sizes ref σ σ' i =
          coordDiffR sizes ref σ σ' i := by rw [← Finset.sum_mul, hrow, one_mul]
      rw [hsub, hconst] at hdrift
      have hdiv : -(coordDiffR sizes ref σ σ' i) / (totalVertices sizes : ℝ) =
          -((totalVertices sizes : ℝ)⁻¹ * coordDiffR sizes ref σ σ' i) := by ring
      linarith
    rcases le_total 0 (coordDiffR sizes ref σ σ' i) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have hcong :
          vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
              (fun q ↦ |coordDiffR sizes ref q.1 q.2 i|) =
            vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
              (fun q ↦ coordDiffR sizes ref q.1 q.2 i) := by
        rw [vecExpect_apply, vecExpect_apply]
        exact Finset.sum_congr rfl fun q _ ↦ by
          by_cases h0 : postMagAbsorbedMatrix sizes β ref (σ, σ') q = 0
          · simp [h0]
          · rw [abs_of_nonneg ((hsame_sign q h0).1 hpos)]
      rw [hcong, hexp_self]
    · rw [abs_of_nonpos hneg]
      have hcong :
          vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
              (fun q ↦ |coordDiffR sizes ref q.1 q.2 i|) =
            -vecExpect (postMagAbsorbedMatrix sizes β ref (σ, σ'))
              (fun q ↦ coordDiffR sizes ref q.1 q.2 i) := by
        rw [vecExpect_apply, vecExpect_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by
          by_cases h0 : postMagAbsorbedMatrix sizes β ref (σ, σ') q = 0
          · simp [h0]
          · rw [abs_of_nonpos ((hsame_sign q h0).2 hneg)]; ring
      rw [hcong, hexp_self]; ring
  refine ⟨heq_abs, ?_⟩
  rw [heq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [inv_pos.mpr hn_pos])

/-- Path-space **supermartingale property** for `t ↦ |coordDiffR sizes ref (ω t).1 (ω t).2 i|`
under `markovChainLaw (Measure.dirac (σ₀, σ₀')) (postMagAbsorbedKernel hn β ref)` whenever
`0 < totalVertices sizes` and `configToMagState sizes σ₀ = configToMagState sizes σ₀'`. -/
theorem supermartingale_abs_coordDiffR_postMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) {σ₀ σ₀' : Config sizes}
    (hmag : configToMagState sizes σ₀ = configToMagState sizes σ₀') (i : Fin m) :
    Supermartingale (fun t (ω : ℕ → Config sizes × Config sizes) ↦
        |coordDiffR sizes ref (ω t).1 (ω t).2 i|)
      Filtration.piLE
      (markovChainLaw (Measure.dirac (σ₀, σ₀')) (postMagAbsorbedKernel hn β ref)) := by
  set μ := markovChainLaw (Measure.dirac (σ₀, σ₀')) (postMagAbsorbedKernel hn β ref)
  set f : ℕ → (ℕ → Config sizes × Config sizes) → ℝ :=
    fun t ω ↦ |coordDiffR sizes ref (ω t).1 (ω t).2 i|
  have hadp : StronglyAdapted Filtration.piLE f := fun t ↦
    ((measurable_of_finite fun p : Config sizes × Config sizes ↦
      |coordDiffR sizes ref p.1 p.2 i|).comp
        (Filtration.adapted_piLE
          (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)).stronglyMeasurable
  have hbound : ∃ C : ℝ, ∀ t ω, ‖f t ω‖ ≤ C :=
    ⟨(sizes i : ℝ), fun t ω ↦ by
      rw [Real.norm_eq_abs, abs_abs, coordDiffR_def, abs_le]
      have h1 : (coordU sizes ref (ω t).1 i : ℝ) ≤ (sizes i : ℝ) := by
        exact_mod_cast coordU_le_sizes sizes ref (ω t).1 i
      have h2 : (coordU sizes ref (ω t).2 i : ℝ) ≤ (sizes i : ℝ) := by
        exact_mod_cast coordU_le_sizes sizes ref (ω t).2 i
      exact ⟨by linarith, by linarith⟩⟩
  rcases hbound with ⟨C, hC⟩
  have hadp_pi (t : ℕ) : Measurable (f t) :=
    (measurable_of_finite fun p : Config sizes × Config sizes ↦
      |coordDiffR sizes ref p.1 p.2 i|).comp (measurable_pi_apply t)
  have hint : ∀ t, Integrable (f t) μ := fun t ↦
    Integrable.of_bound (hadp_pi t).stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ (hC t))
  refine supermartingale_nat hadp hint fun t ↦ ?_
  have hcond : μ[f (t + 1) | Filtration.piLE t] =ᵐ[μ] fun ω ↦
      ∫ p, |coordDiffR sizes ref p.1 p.2 i| ∂(postMagAbsorbedKernel hn β ref (ω t)) := by
    have hshift_int : Integrable
        (fun y : ℕ → Config sizes × Config sizes ↦ |coordDiffR sizes ref (y 1).1 (y 1).2 i|)
        (markovChainLaw (((postMagAbsorbedKernel hn β ref ^ t :
            Kernel (Config sizes × Config sizes) (Config sizes × Config sizes)) ∘ₘ
          Measure.dirac (σ₀, σ₀'))) (postMagAbsorbedKernel hn β ref)) :=
      Integrable.of_bound (hadp_pi 1).stronglyMeasurable.aestronglyMeasurable C
        (ae_of_all _ (hC 1))
    have h := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac (σ₀, σ₀'))
      (postMagAbsorbedKernel hn β ref) t
      (f := fun y : ℕ → Config sizes × Config sizes ↦ |coordDiffR sizes ref (y 1).1 (y 1).2 i|)
      hshift_int
    have hfun : (fun x : ℕ → Config sizes × Config sizes ↦
        |coordDiffR sizes ref ((shift (Config sizes × Config sizes))^[t] x 1).1
          ((shift (Config sizes × Config sizes))^[t] x 1).2 i|) = f (t + 1) := by
      ext x; simp [f, add_comm]
    rw [hfun] at h
    refine h.trans (ae_of_all _ fun ω ↦ ?_)
    have hmap : (markovChainLaw (Measure.dirac (ω t)) (postMagAbsorbedKernel hn β ref)).map
        (fun y ↦ y 1) = postMagAbsorbedKernel hn β ref (ω t) := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.comp_eq_comp_const_apply]
      exact (Measure.dirac_bind (Kernel.measurable _) (ω t) : _)
    have hstep := integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.stronglyMeasurable (measurable_of_finite fun p : Config sizes × Config sizes ↦
        |coordDiffR sizes ref p.1 p.2 i|)).aestronglyMeasurable
      (μ := markovChainLaw (Measure.dirac (ω t)) (postMagAbsorbedKernel hn β ref))
    rw [hmap] at hstep; exact hstep.symm
  have hmag_t : ∀ᵐ ω ∂μ, configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 :=
    markovChainLaw_ae_eq_of_absorbing (postMagAbsorbedKernel hn β ref)
      {p | configToMagState sizes p.1 = configToMagState sizes p.2}
      (fun p hp q hq ↦ by
        rw [postMagAbsorbedKernel_apply_singleton,
          postMagAbsorbedMatrix_eq_zero_of_mag_ne sizes β ref hp hq, ENNReal.ofReal_zero])
      _ (by rw [Measure.dirac_apply]; simp [hmag]) t
  filter_upwards [hcond, hmag_t] with ω hω hmt
  rw [hω]
  have hint_p : Integrable (fun p : Config sizes × Config sizes ↦
      |coordDiffR sizes ref p.1 p.2 i|) (postMagAbsorbedKernel hn β ref (ω t)) :=
    Integrable.of_bound (Measurable.stronglyMeasurable
      (measurable_of_finite _)).aestronglyMeasurable (sizes i : ℝ) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs, coordDiffR_def, abs_le]
        have h1 : (coordU sizes ref p.1 i : ℝ) ≤ (sizes i : ℝ) := by
          exact_mod_cast coordU_le_sizes sizes ref p.1 i
        have h2 : (coordU sizes ref p.2 i : ℝ) ≤ (sizes i : ℝ) := by
          exact_mod_cast coordU_le_sizes sizes ref p.2 i
        exact ⟨by linarith, by linarith⟩)
  rw [integral_fintype hint_p]
  have hreal : (∑ p : Config sizes × Config sizes,
        (postMagAbsorbedKernel hn β ref (ω t)).real {p} • |coordDiffR sizes ref p.1 p.2 i|) =
      vecExpect (postMagAbsorbedMatrix sizes β ref (ω t))
        (fun p ↦ |coordDiffR sizes ref p.1 p.2 i|) := by
    rw [vecExpect_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, Measure.real_def, postMagAbsorbedKernel_apply_singleton,
      ENNReal.toReal_ofReal ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg _ _)]
  rw [hreal]; exact (vecExpect_postMagAbsorbedMatrix_abs_coordDiffR_le hn β ref hmt i).2

private lemma partProp_div_le_sum_site_quadrant {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ref σ σ' : Config sizes} {i : Fin m}
    (hi_pos : 0 < (sizes i : ℝ)) (s b : Bool) (r : ℝ)
    (hr_eq : r = if b then rPlus β (meanField sizes σ i) else rMinus β (meanField sizes σ i))
    (S_v S_w : Finset (Fin (sizes i)))
    (hS_v : ∀ v ∈ S_v, σ ⟨i, v⟩ = s) (hS_w : ∀ w ∈ S_w, σ' ⟨i, w⟩ = s)
    (hdiff : ∀ v ∈ S_v, ∀ w ∈ S_w, ref ⟨i, w⟩ ≠ ref ⟨i, v⟩) (hbs : b ≠ s)
    (hcard_v : (sizes i : ℝ) / 16 ≤ (S_v.card : ℝ))
    (hcard_w : (sizes i : ℝ) / 16 ≤ (S_w.card : ℝ))
    (hm_le : ∀ v ∈ S_v, (matchedCount sizes σ σ' i v : ℝ) ≤ 11 * (sizes i : ℝ) / 8)
    (hm_pos : ∀ v ∈ S_v, 0 < (matchedCount sizes σ σ' i v : ℝ)) :
    ((sizes i : ℝ) / 16) * ((sizes i : ℝ) / 16) *
        ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r)) ≤
      ∑ v ∈ S_v,
        ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
          (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
            ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
                coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
              sitePairStep sizes β σ σ' i v w q.1 q.2 := by
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := by
    rw [hr_eq]; split_ifs
    · exact rPlus_pos β _
    · exact rMinus_pos β _
  have h11_pos : 0 < 11 * (sizes i : ℝ) / 8 := by positivity
  have hnonneg_w (v w : Fin (sizes i)) :
      0 ≤ (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
        ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
            coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
          sitePairStep sizes β σ σ' i v w q.1 q.2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sitePairStep_nonneg sizes β _ _ _ _ _ _ _)
  have hper_vw : ∀ v ∈ S_v, ∀ w ∈ S_w,
      (11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r) ≤
        (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
          ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
              coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
            sitePairStep sizes β σ σ' i v w q.1 q.2 := by
    intro v hv w hw
    have hvw : σ' ⟨i, w⟩ = σ ⟨i, v⟩ := (hS_w w hw).trans (hS_v v hv).symm
    have hdisj : coordDiffR sizes ref (Function.update σ ⟨i, v⟩ b)
        (Function.update σ' ⟨i, w⟩ b) i ≠ coordDiffR sizes ref σ σ' i := by
      rw [coordDiffR_update_pair sizes ref i i v w hvw b]; simp only [↓reduceIte]
      have href_ne := hdiff v hv w hw
      have hsv : σ ⟨i, v⟩ = s := hS_v v hv
      cases hrv : ref ⟨i, v⟩ <;> cases hrw : ref ⟨i, w⟩ <;> cases hs : s <;>
        cases hb : b <;> simp_all
    have hmem : (Function.update σ ⟨i, v⟩ b, Function.update σ' ⟨i, w⟩ b) ∈
        Finset.univ.filter fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩
    have hstep : (totalVertices sizes : ℝ)⁻¹ * r ≤
        ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
            coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
          sitePairStep sizes β σ σ' i v w q.1 q.2 := by
      have hterm : (totalVertices sizes : ℝ)⁻¹ * r ≤
          sitePairStep sizes β σ σ' i v w
            (Function.update σ ⟨i, v⟩ b) (Function.update σ' ⟨i, w⟩ b) := by
        rw [sitePairStep_def]; cases b
        · simp only [hr_eq, Bool.false_eq_true, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          refine le_add_of_nonneg_of_le ?_ (by simp)
          split_ifs
          · exact (rPlus_pos β _).le
          · exact le_rfl
        · simp only [hr_eq, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          refine le_add_of_le_of_nonneg (by simp) ?_
          split_ifs
          · exact (rMinus_pos β _).le
          · exact le_rfl
      exact hterm.trans (Finset.single_le_sum
        (f := fun q : Config sizes × Config sizes ↦ sitePairStep sizes β σ σ' i v w q.1 q.2)
        (fun q _ ↦ sitePairStep_nonneg sizes β σ σ' i v w q.1 q.2) hmem)
    have hinv : (11 * (sizes i : ℝ) / 8)⁻¹ ≤ (matchedCount sizes σ σ' i v : ℝ)⁻¹ :=
      (inv_le_inv₀ h11_pos (hm_pos v hv)).mpr (hm_le v hv)
    exact mul_le_mul hinv hstep (by positivity) (by positivity)
  have hsum_le :
      (S_v.card : ℝ) * (S_w.card : ℝ) *
          ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r)) ≤
        ∑ v ∈ S_v,
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
              ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
                  coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
                sitePairStep sizes β σ σ' i v w q.1 q.2 := by
    calc (S_v.card : ℝ) * (S_w.card : ℝ) *
            ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r))
        = ∑ _v ∈ S_v, ∑ _w ∈ S_w,
            ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ v ∈ S_v, ∑ w ∈ S_w,
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
              ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
                  coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
                sitePairStep sizes β σ σ' i v w q.1 q.2 :=
          Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hper_vw v hv w hw
      _ ≤ _ := by
          refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro w hw; exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, (hS_w w hw).trans (hS_v v hv).symm⟩
          · intro w _ _; exact hnonneg_w v w
  have hprod_lb : ((sizes i : ℝ) / 16) * ((sizes i : ℝ) / 16) *
        ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r)) ≤
      (S_v.card : ℝ) * (S_w.card : ℝ) *
        ((11 * (sizes i : ℝ) / 8)⁻¹ * ((totalVertices sizes : ℝ)⁻¹ * r)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hcard_v hcard_w (by positivity) (Nat.cast_nonneg _)) (by positivity)
  exact hprod_lb.trans hsum_le

private noncomputable def nonLazyBlockSum {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref σ σ' : Config sizes) (i : Fin m) : ℝ :=
  ∑ v : Fin (sizes i),
    ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
      (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
        ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
            coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
          sitePairStep sizes β σ σ' i v w q.1 q.2

private lemma nonLazyBlockSum_eq_sum_filter {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref σ σ' : Config sizes) (i : Fin m) :
    nonLazyBlockSum sizes β ref σ σ' i =
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        ∑ v : Fin (sizes i),
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w q.1 q.2 := by
  dsimp only [nonLazyBlockSum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]

private lemma partProp_div_le_sum_site_nonlazy {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ref σ σ' : Config sizes}
    (href : IsGoodConfig sizes ref) (hmag : configToMagState sizes σ = configToMagState sizes σ')
    {i : Fin m} (hσ : InThetaBlock sizes ref i σ) (hσ' : InThetaBlock sizes ref i σ') :
    partProp sizes i / 352 ≤ nonLazyBlockSum sizes β ref σ σ' i := by
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  by_cases hi0 : sizes i = 0
  · have hpart0 : partProp sizes i / 352 = 0 := by simp [partProp_def, hi0]
    rw [hpart0]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sitePairStep_nonneg sizes β _ _ _ _ _ _ _)
  have hi_pos : (0 : ℝ) < (sizes i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
  have hub := inThetaBlock_upper_bounds hn href hσ
  have hsum_u : (posSpinCount sizes σ i : ℝ) = (coordU sizes ref σ i : ℝ) +
      ((negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ)) := by
    rw [posSpinCount_eq_coordU_add sizes ref σ i, Nat.cast_add,
      Nat.cast_sub (coordV_le_negSpinCount sizes ref σ i)]
  have hsum_v : (negSpinCount sizes σ i : ℝ) =
      ((posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ i : ℝ)) +
        (coordV sizes ref σ i : ℝ) := by
    rw [negSpinCount_eq_sub_add_coordV sizes ref σ i, Nat.cast_add,
      Nat.cast_sub (coordU_le_posSpinCount sizes ref σ i)]
  have hu_pos : 0 < (posSpinCount sizes σ i : ℝ) := by linarith [hσ.1, hσ.2.2.2]
  have hv_pos : 0 < (negSpinCount sizes σ i : ℝ) := by linarith [hσ.2.1, hσ.2.2.1]
  have hu_le : (posSpinCount sizes σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 8 := by
    linarith [hub.1, hub.2.2.2]
  have hv_le : (negSpinCount sizes σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 8 := by
    linarith [hub.2.1, hub.2.2.1]
  let S_D := Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = false
  let S_B := Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = false ∧ ref ⟨i, w⟩ = true
  let S_A := Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = true
  let S_C := Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = true ∧ ref ⟨i, w⟩ = false
  have hdisj : Disjoint S_D S_A := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    rw [a] at b; exact Bool.noConfusion b
  have hnonneg_v (v : Fin (sizes i)) :
      0 ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
        (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
          ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
              coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
            sitePairStep sizes β σ σ' i v w q.1 q.2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sitePairStep_nonneg sizes β _ _ _ _ _ _ _)
  have hD_lb := partProp_div_le_sum_site_quadrant (ref := ref) hn β hi_pos false true
    (rPlus β (meanField sizes σ i)) (by simp) S_D S_B
    (fun v hv ↦ (Finset.mem_filter.mp hv).2.1) (fun w hw ↦ (Finset.mem_filter.mp hw).2.1)
    (fun v hv w hw ↦ by
      rw [(Finset.mem_filter.mp hv).2.2, (Finset.mem_filter.mp hw).2.2]; decide)
    (by decide) (by simpa [S_D, ← coordV_def] using hσ.2.2.1)
    (by
      have hcard : S_B.card = posSpinCount sizes ref i - coordU sizes ref σ' i := by
        rw [← card_quadB]; rfl
      rw [hcard, Nat.cast_sub (coordU_le_posSpinCount sizes ref σ' i)]; exact hσ'.2.1)
    (fun v hv ↦ by
      have hm := matchedCount_eq_pos_or_neg sizes hmag i v
      rw [(Finset.mem_filter.mp hv).2.1] at hm; simpa [hm] using hv_le)
    (fun v hv ↦ by
      have hm := matchedCount_eq_pos_or_neg sizes hmag i v
      rw [(Finset.mem_filter.mp hv).2.1] at hm; simpa [hm] using hv_pos)
  have hA_lb := partProp_div_le_sum_site_quadrant (ref := ref) hn β hi_pos true false
    (rMinus β (meanField sizes σ i)) (by simp) S_A S_C
    (fun v hv ↦ (Finset.mem_filter.mp hv).2.1) (fun w hw ↦ (Finset.mem_filter.mp hw).2.1)
    (fun v hv w hw ↦ by
      rw [(Finset.mem_filter.mp hv).2.2, (Finset.mem_filter.mp hw).2.2]; decide)
    (by decide) (by simpa [S_A, ← coordU_def] using hσ.1)
    (by
      have hcard : S_C.card = negSpinCount sizes ref i - coordV sizes ref σ' i := by
        rw [← card_quadC]; rfl
      rw [hcard, Nat.cast_sub (coordV_le_negSpinCount sizes ref σ' i)]; exact hσ'.2.2.2)
    (fun v hv ↦ by
      have hm := matchedCount_eq_pos_or_neg sizes hmag i v
      rw [(Finset.mem_filter.mp hv).2.1] at hm; simpa [hm] using hu_le)
    (fun v hv ↦ by
      have hm := matchedCount_eq_pos_or_neg sizes hmag i v
      rw [(Finset.mem_filter.mp hv).2.1] at hm; simpa [hm] using hu_pos)
  have hsplit_sum :
      (∑ v ∈ S_D,
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
              ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
                  coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
                sitePairStep sizes β σ σ' i v w q.1 q.2) +
        (∑ v ∈ S_A,
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
              ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
                  coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
                sitePairStep sizes β σ σ' i v w q.1 q.2) ≤
      nonLazyBlockSum sizes β ref σ σ' i := by
    rw [nonLazyBlockSum, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hnonneg_v v
  have hsi : (sizes i : ℝ) ≠ 0 := hi_pos.ne'
  have hni : (totalVertices sizes : ℝ) ≠ 0 := hn_pos.ne'
  have hr_sum := rPlus_add_rMinus β (meanField sizes σ i)
  have hconst_eq : partProp sizes i / 352 =
      ((sizes i : ℝ) / 16) * ((sizes i : ℝ) / 16) *
        ((11 * (sizes i : ℝ) / 8)⁻¹ *
          ((totalVertices sizes : ℝ)⁻¹ * rPlus β (meanField sizes σ i))) +
      ((sizes i : ℝ) / 16) * ((sizes i : ℝ) / 16) *
        ((11 * (sizes i : ℝ) / 8)⁻¹ *
          ((totalVertices sizes : ℝ)⁻¹ * rMinus β (meanField sizes σ i))) := by
    rw [partProp_def, ← mul_add, ← mul_add, ← mul_add, hr_sum]
    field_simp [hsi, hni]; norm_num
  rw [hconst_eq]; exact (add_le_add hD_lb hA_lb).trans hsplit_sum

/-- **Part (iii) of Lemma `\thlabel{postmagcoupling}` for `postMagMatrix`**: uniform one-step
non-laziness lower bound `partProp sizes i / 352` for changing `coordDiffR sizes ref · · i`. -/
theorem partProp_div_le_sum_postMagMatrix_coordDiffR_ne {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ref σ σ' : Config sizes}
    (href : IsGoodConfig sizes ref) (hmag : configToMagState sizes σ = configToMagState sizes σ')
    {i : Fin m} (hσ : InThetaBlock sizes ref i σ) (hσ' : InThetaBlock sizes ref i σ') :
    partProp sizes i / 352 ≤
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        postMagMatrix sizes β (σ, σ') q := by
  refine (partProp_div_le_sum_site_nonlazy hn β href hmag hσ hσ').trans ?_
  rw [nonLazyBlockSum_eq_sum_filter, postMagMatrix_def]
  simp only [Matrix.of_apply, hmag, ↓reduceIte]
  refine Finset.sum_le_sum fun q _ ↦ Finset.single_le_sum
    (f := fun j ↦ ∑ v : Fin (sizes j),
      ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
        (matchedCount sizes σ σ' j v : ℝ)⁻¹ * sitePairStep sizes β σ σ' j v w q.1 q.2)
    (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sitePairStep_nonneg sizes β _ _ _ _ _ _ _))
    (Finset.mem_univ i)

/-- **Part (iii) of Lemma `\thlabel{postmagcoupling}` for `postMagAbsorbedMatrix`**: uniform
one-step non-laziness lower bound `partProp sizes i / 352` for changing
`coordDiffR sizes ref · · i`. -/
theorem partProp_div_le_sum_postMagAbsorbedMatrix_coordDiffR_ne {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {ref σ σ' : Config sizes}
    (href : IsGoodConfig sizes ref) (hmag : configToMagState sizes σ = configToMagState sizes σ')
    {i : Fin m} (hσ : InThetaBlock sizes ref i σ) (hσ' : InThetaBlock sizes ref i σ')
    (hR : coordDiffR sizes ref σ σ' i ≠ 0) :
    partProp sizes i / 352 ≤
      ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
          coordDiffR sizes ref q.1 q.2 i ≠ coordDiffR sizes ref σ σ' i),
        postMagAbsorbedMatrix sizes β ref (σ, σ') q := by
  refine (partProp_div_le_sum_site_nonlazy hn β href hmag hσ hσ').trans ?_
  rw [nonLazyBlockSum_eq_sum_filter, postMagAbsorbedMatrix_def]
  simp only [Matrix.of_apply, hmag, ↓reduceIte]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hterm_i :
      (∑ v : Fin (sizes i),
        ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
          (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w q.1 q.2) =
      ∑ v : Fin (sizes i),
        if coordDiffR sizes ref σ σ' i = 0 then
          sitePairStep sizes β σ σ' i v (zeroDiffBlockPerm sizes ref σ σ' i v) q.1 q.2
        else
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
            (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w q.1 q.2 := by
    simp [hR]
  rw [hterm_i]
  refine Finset.single_le_sum (f := fun j ↦ ∑ v : Fin (sizes j),
    if coordDiffR sizes ref σ σ' j = 0 then
      sitePairStep sizes β σ σ' j v (zeroDiffBlockPerm sizes ref σ σ' j v) q.1 q.2
    else
      ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes j) ↦ σ' ⟨j, w⟩ = σ ⟨j, v⟩),
        (matchedCount sizes σ σ' j v : ℝ)⁻¹ * sitePairStep sizes β σ σ' j v w q.1 q.2)
    (fun j _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · exact sitePairStep_nonneg sizes β _ _ _ _ _ _ _
      · exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (sitePairStep_nonneg sizes β _ _ _ _ _ _ _))
    (Finset.mem_univ i)

end PostMagDrift

end Papers.arxiv_2102_05279
