module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.DenseLogDVertSlices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Dense-Regime Vertex-Truncation Step Bound (`thm:informal-logd`)

Frobenius bounds for unconditioned left slices (`leftSlice n d D_V r`) and unconditioned
middle-intersection chain slices (`chainSlice n d D_V C j r_C r'_C`), together with the
simultaneous Markov high-probability operator-norm bound for
`∑ j ∈ Finset.range (2 * d + 1), (-1)^(j+1) • augTVert n d D_V C j k p ω`
in the dense/almost-dense regime (no sparsity conditioning or `p ≪ 1/D_V^2` required).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators


/-! ### Unconditioned `augTVert` Factorization and High-Probability Bound -/

private lemma dense_mat_sum_triple_mul {α β γ ι : Type*} [Fintype ι]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (f : α → Matrix ι ι ℝ) (g : β → Matrix ι ι ℝ) (h : γ → Matrix ι ι ℝ) :
    ∑ x ∈ (s₁ ×ˢ s₂) ×ˢ s₃, f x.1.1 * g x.1.2 * (h x.2)ᵀ =
      (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ c ∈ s₃, h c)ᵀ := by
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_sum, Finset.mul_sum]
  calc ∑ b ∈ s₂, ∑ c ∈ s₃, f a * g b * (h c)ᵀ
      = ∑ c ∈ s₃, ∑ b ∈ s₂, f a * g b * (h c)ᵀ := Finset.sum_comm
    _ = ∑ c ∈ s₃, f a * (∑ b ∈ s₂, g b) * (h c)ᵀ :=
        Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]

private lemma dense_augChainMat_apply_eq_zero_of_ne {n d D_V C : ℕ} {k p : ℝ}
    (ω : NonDiagEdge n → Bool) :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      ∀ (I J : SubsetsLe n d),
        I.1 ≠ (chainRibbon ps T₀).A ∨ J.1 ≠ (chainRibbon ps T₀).B →
        augChainMat n d k p ω ps T₀ I J = 0
  | 0, _, T₀, ⟨rfl, hT₀, _⟩, I, J, hne => by
      classical
      have hT₀sk := (Finset.mem_filter.mp hT₀).2.2
      simp only [augChainMat_nil, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hR).2.1
      have hA : R.A = T₀.A := congrArg Ribbon.A hsk
      have hB : R.B = T₀.B := congrArg Ribbon.B hsk
      have h0 : R.subMatrix d p ω I J = 0 := by
        simp only [AugRibbon.subMatrix_apply, hA, hB]
        exact ite_eq_right fun h ↦ hne.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2)
      rw [h0, mul_zero]
  | j + 1, _, T₀, ⟨G₀, G'₀, rest₀, rfl, _, _, _, _, _, _, _, _⟩, I, J, hne => by
      simp only [augChainMat_cons,
        chainRibbon_cons_A, chainRibbon_cons_B] at hne ⊢
      rcases hne with hI | hJ
      · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun K _ ↦ ?_
        have h1 : (∑ K' : SubsetsLe n d,
              ((AugRibbon.mFactor p G₀ * ribbonCoeff k p G₀) *
                (augLeftOfMid G₀).subMatrix d p ω I K') *
              augChainMat n d k p ω rest₀ T₀ K' K) = 0 := by
          refine Finset.sum_eq_zero fun K' _ ↦ ?_
          have h0 : (augLeftOfMid G₀).subMatrix d p ω I K' = 0 := by
            simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
              augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
            exact ite_eq_right fun h ↦ hI h.1
          rw [h0, mul_zero, zero_mul]
        rw [h1, zero_mul]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun K _ ↦ ?_
        have h0 : (augLeftOfMid G'₀).subMatrix d p ω J K = 0 := by
          simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
            augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
          exact ite_eq_right fun h ↦ hJ h.1
        rw [h0, mul_zero, mul_zero]

/-- Unconditioned factorization of `∑_{j=0}^{2d} (-1)^{j+1} • augTVert j` into left and chain
slices (no sparsity hypothesis needed). -/
theorem augTVert_sum_eq_slices (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω =
      ∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) •
        ∑ t ∈ (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
            (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
              D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2),
          leftSlice n d D_V t.1.1 k p ω * chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
            (leftSlice n d D_V t.1.2 k p ω)ᵀ := by
  classical
  have hsplit_range : ∑ j ∈ Finset.range (2 * d + 1),
        ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω =
      ∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω := by
    have h0_mem : (0 : ℕ) ∈ Finset.range (2 * d + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0_mem, augTVert_zero_eq_zero, smul_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsplit_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  congr 1; simp only [augTVert_eq]
  let lefts := validLeftMidSkeletons n d D_V
  let chains := validMidIntChainsSk n d D_V C j
  let term : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun x₀ ↦
    ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
        (augLeftOfMid x₀.1.1).subMatrix d p ω) *
      augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 *
      ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
        (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ
  let badFull := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x₀ ↦
    D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
    D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd)
  have hdrop : ∑ x₀ ∈ ((lefts ×ˢ chains) ×ˢ lefts).filter (fun x₀ ↦
        x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
        (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
        (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
          D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd))), term x₀ =
      ∑ x₀ ∈ badFull, term x₀ := by
    refine Finset.sum_subset (fun x₀ hx₀ ↦ by
      obtain ⟨h1, _, _, h3⟩ := Finset.mem_filter.mp hx₀
      exact Finset.mem_filter.mpr ⟨h1, h3⟩) fun x₀ hx₀ hnot ↦ ?_
    obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hx₀
    have hc₀ := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
    have hval := mem_validMidIntChainsSk.mp hc₀
    have hne : x₀.1.1.B ≠ (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∨
        (chainRibbon x₀.1.2.1 x₀.1.2.2).B ≠ x₀.2.B := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_filter.mpr ⟨hprod, h.1, h.2, hgt⟩)
    ext I J
    simp only [term, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun K₂ _ ↦ ?_
    by_cases hK₂ : K₂.1 = x₀.2.B
    · have h1 : (∑ K₁ : SubsetsLe n d,
          (AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) *
            (augLeftOfMid x₀.1.1).subMatrix d p ω I K₁ *
            augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 K₁ K₂) = 0 := by
        refine Finset.sum_eq_zero fun K₁ _ ↦ ?_
        by_cases hK₁ : K₁.1 = x₀.1.1.B
        · have hch0 : augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 K₁ K₂ = 0 :=
            dense_augChainMat_apply_eq_zero_of_ne ω hval K₁ K₂ (by
              rcases hne with h1 | h2
              · exact Or.inl (hK₁.symm ▸ h1)
              · exact Or.inr (fun h ↦ h2 (h.symm.trans hK₂)))
          rw [hch0, mul_zero]
        · have hL0 : (augLeftOfMid x₀.1.1).subMatrix d p ω I K₁ = 0 := by
            simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
              augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
            exact ite_eq_right fun h ↦ hK₁ h.2
          rw [hL0, mul_zero, zero_mul]
      rw [h1, zero_mul]
    · have hR0 : (augLeftOfMid x₀.2).subMatrix d p ω J K₂ = 0 := by
        simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
          augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
        exact ite_eq_right fun h ↦ hK₂ h.2
      rw [hR0, mul_zero, mul_zero]
  refine (Finset.sum_congr (s₂ := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x₀ ↦
      x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
      (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
      (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
        D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd)))
    (by ext x₀; simp [lefts, chains]) fun _ _ ↦ rfl).trans ?_
  rw [hdrop]
  let idxOf : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n →
      (ℕ × ℕ) × (ℕ × ℕ) := fun x₀ ↦
    ((x₀.1.1.V.card - x₀.1.1.B.card, x₀.2.V.card - x₀.2.B.card),
     (properVertsList (x₀.1.2.1.map Prod.fst), properVertsList (x₀.1.2.1.map Prod.snd)))
  let badIdx := (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
    (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
      D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2)
  have hne_list : ∀ c₀ ∈ chains, c₀.1 ≠ [] := fun c₀ hc₀ ↦ by
    have hlen := isValidMidIntChainSk_length (mem_validMidIntChainsSk.mp hc₀)
    intro h; rw [h] at hlen; simp at hlen; omega
  have hpv_split : ∀ (L : Ribbon n) (Gs : List (Ribbon n)), Gs ≠ [] →
      properVertsWith L Gs = (L.V.card - L.B.card) + properVertsList Gs := by
    intro L Gs hne; cases Gs with
    | nil => exact (hne rfl).elim
    | cons G rest => rfl
  have hmaps : ∀ x₀ ∈ badFull, idxOf x₀ ∈ badIdx := fun ⟨⟨L₀, ⟨ps, T₀⟩⟩, L'₀⟩ hx₀ ↦ by
    obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨hLc, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hLc
    have hLV : L₀.V.card ≤ D_V :=
      (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hLm).1).1).2.2.2
    have hL'V : L'₀.V.card ≤ D_V :=
      (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'm).1).1).2.2.2
    have hval := mem_validMidIntChainsSk.mp hcm
    have ⟨hV1, hV2⟩ : properVertsList (ps.map Prod.fst) ≤ D_V ∧
        properVertsList (ps.map Prod.snd) ≤ D_V := by
      cases hjEq : j with
      | zero => omega
      | succ m =>
        rw [hjEq] at hval
        obtain ⟨_, _, _, rfl, _, _, _, _, h1, h2, _, _⟩ := hval
        exact ⟨h1, h2⟩
    have hne1 : ps.map Prod.fst ≠ [] := by simp [hne_list (ps, T₀) hcm]
    have hne2 : ps.map Prod.snd ≠ [] := by simp [hne_list (ps, T₀) hcm]
    rw [hpv_split _ _ hne1, hpv_split _ _ hne2] at hgt
    simp only [idxOf, badIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hgt⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨⟨r₁, r₂⟩, ⟨r_C, r'_C⟩⟩ ht ↦ ?_
  simp only [leftSlice_eq, chainSlice_eq]
  let L₁ := lefts.filter fun L₀ ↦ L₀.V.card - L₀.B.card = r₁
  let L₂ := lefts.filter fun L₀ ↦ L₀.V.card - L₀.B.card = r₂
  let C_t := chains.filter fun c₀ ↦
    properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C
  have hfib_eq : badFull.filter (fun x₀ ↦ idxOf x₀ = ((r₁, r₂), (r_C, r'_C))) =
      (L₁ ×ˢ C_t) ×ˢ L₂ := by
    ext ⟨⟨L, c⟩, L'⟩
    simp only [badFull, L₁, L₂, C_t, idxOf, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
      exact ⟨⟨⟨h1, h4⟩, ⟨h2, h6, h7⟩⟩, ⟨h3, h5⟩⟩
    · rintro ⟨⟨⟨h1, h4⟩, ⟨h2, h6, h7⟩⟩, ⟨h3, h5⟩⟩
      have hne1 : c.1.map Prod.fst ≠ [] := by simp [hne_list c h2]
      have hne2 : c.1.map Prod.snd ≠ [] := by simp [hne_list c h2]
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
      rw [hpv_split _ _ hne1, hpv_split _ _ hne2, h4, h5, h6, h7]
      exact (Finset.mem_filter.mp ht).2
  rw [hfib_eq]
  exact dense_mat_sum_triple_mul L₁ C_t L₂
    (fun L₀ ↦ (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω)
    (fun c₀ ↦ augChainMat n d k p ω c₀.1 c₀.2)
    (fun L'₀ ↦ (AugRibbon.mFactor p L'₀ * ribbonCoeff k p L'₀) • (augLeftOfMid L'₀).subMatrix d p ω)

private lemma dense_vert_sum_factor {d D_V : ℕ} (c : ℝ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (2 * d),
      ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
        (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
        c * (f t.1.1 * g j t.2.1 t.2.2 * f t.1.2) =
    c * (∑ r ∈ Finset.range (D_V + 1), f r) ^ 2 *
      ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1),
        ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C := by
  have hinner : ∀ j : ℕ,
      ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
        (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
        c * (f t.1.1 * g j t.2.1 t.2.2 * f t.1.2) =
      c * (∑ r ∈ Finset.range (D_V + 1), f r) ^ 2 *
        ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C := by
    intro j
    rw [← Finset.mul_sum, sq, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]; rw [mul_assoc]; congr 1
    calc ∑ r₁ ∈ Finset.range (D_V + 1), ∑ r₂ ∈ Finset.range (D_V + 1),
          ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1),
            f r₁ * g j r_C r'_C * f r₂
        = ∑ r₁ ∈ Finset.range (D_V + 1), f r₁ *
            (∑ r₂ ∈ Finset.range (D_V + 1), f r₂ *
              (∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C)) := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r_C _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r'_C _ ↦ by ring
      _ = (∑ r₁ ∈ Finset.range (D_V + 1), f r₁) *
            ((∑ r₂ ∈ Finset.range (D_V + 1), f r₂) *
              ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = _ := by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum]

private lemma dense_vert_det_close {d D_V : ℕ} {ε B_v M_b X_L X_C : ℝ}
    (hDV : 1 ≤ D_V) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv : 0 ≤ B_v) (hMb_ge1 : 1 ≤ M_b)
    (hXL_nn : 0 ≤ X_L) (hXC_nn : 0 ≤ X_C)
    (hXL : X_L ≤ (2 / ε) * ((D_V : ℝ) * M_b ^ d))
    (hXC : X_C ≤ (2 / ε) * ((2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * M_b ^ d)) :
    B_v ^ (-(D_V : ℝ)) * (1 + X_L) ^ 2 * X_C ≤
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        M_b ^ (3 * d) := by
  set T_L := (2 / ε) * ((D_V : ℝ) * M_b ^ d)
  set T_C := (2 / ε) * ((2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * M_b ^ d)
  have h1 : (1 : ℝ) ≤ 2 / ε := by rw [one_le_div hε]; linarith
  have h2 : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
  have h3 : (1 : ℝ) ≤ M_b ^ d := one_le_pow₀ hMb_ge1
  have hTL_ge1 : (1 : ℝ) ≤ T_L :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)
  have h1XL : 1 + X_L ≤ 2 * T_L := by linarith
  have hDV_le : (D_V : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h4 : (D_V : ℝ) ^ 2 * (((D_V + 1 : ℕ) : ℝ)) ^ 2 ≤ (((D_V + 1 : ℕ) : ℝ)) ^ 4 := by
    have : (D_V : ℝ) ^ 2 ≤ (((D_V + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le 2
    nlinarith [sq_nonneg (((D_V + 1 : ℕ) : ℝ))]
  calc B_v ^ (-(D_V : ℝ)) * (1 + X_L) ^ 2 * X_C
      ≤ B_v ^ (-(D_V : ℝ)) * (2 * T_L) ^ 2 * T_C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1XL 2)
          (by positivity)) hXC hXC_nn (by positivity)
    _ = B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * ((D_V : ℝ) ^ 2 * (((D_V + 1 : ℕ) : ℝ)) ^ 2) / ε ^ 3) *
          (M_b ^ d) ^ 3 := by
        dsimp only [T_L, T_C]; field_simp [hε.ne']; ring
    _ ≤ B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) * M_b ^ (3 * d) := by
        rw [← pow_mul, mul_comm d 3]
        have hstep : 64 * (d : ℝ) * ((D_V : ℝ) ^ 2 * (((D_V + 1 : ℕ) : ℝ)) ^ 2) / ε ^ 3 ≤
            64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
          (by positivity)

/-- **Unconditioned simultaneous Markov bound for `∑ j, (-1)^(j+1) • augTVert j`**:
with failure probability strictly less than `ε`,
`matOpNorm (∑ j ∈ Finset.range (2 * d + 1), (-1)^(j+1) • augTVert j) ≤
  B_v^{-D_V} * (64 * d * (D_V + 1)^4 / ε^3) * (2^10 * B_v * d * (D_V + 1)^2 * n^4)^{3 d}`. -/
theorem dense_augTVert_sum_bound {n d D_V C : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hdDV : d ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
        M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d) <
        matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
          ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω)
      then (1 : ℝ) else 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hBv_pos : 0 < B_v := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD1_ge1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
  have hdecay_L : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hpow : (2 : ℝ) ^ (2 * D_V + 6) ≤ (2 : ℝ) ^ (4 * D_V + 40) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd_ge1) (one_le_pow₀ hD1_ge1)
    have hstep : (2 : ℝ) ^ (2 * D_V + 6) ≤
        (2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 := by
      calc (2 : ℝ) ^ (2 * D_V + 6) ≤ (2 : ℝ) ^ (4 * D_V + 40) * 1 := by linarith
        _ ≤ (2 : ℝ) ^ (4 * D_V + 40) * ((d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = _ := by ring
    refine le_trans ?_ hdecay
    have hnn : 0 ≤ B_v * (M_m ^ 2 * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by positivity
    calc B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))
        = (2 : ℝ) ^ (2 * D_V + 6) *
            (B_v * (M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) := by
          ring
      _ ≤ ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6) *
            (B_v * (M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hstep hnn
      _ = _ := by ring
  set M_b : ℝ := 2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
  have hMb_ge1 : (1 : ℝ) ≤ M_b := by
    dsimp only [M_b]
    have h1 : (1 : ℝ) ≤ 2 ^ 10 * B_v := by linarith
    have h2 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1_ge1) (one_le_pow₀ hn_ge1)
    have h3 : (1 : ℝ) ≤ 2 ^ 10 * B_v * (d : ℝ) := one_le_mul_of_one_le_of_one_le h1 hd_ge1
    calc (1 : ℝ) ≤ (2 ^ 10 * B_v * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) :=
          one_le_mul_of_one_le_of_one_le h3 h2
      _ = _ := by ring
  let X_L : (NonDiagEdge n → Bool) → ℝ := fun ω ↦
    ∑ r ∈ Finset.Icc 1 D_V, B_v ^ (r : ℝ) * matOpNorm (leftSlice n d D_V r k p ω)
  let X_C : (NonDiagEdge n → Bool) → ℝ := fun ω ↦
    ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1),
      B_v ^ ((max r_C r'_C : ℕ) : ℝ) * matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω)
  let μ_L : ℝ := (D_V : ℝ) * M_b ^ d
  let μ_C : ℝ := (2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * M_b ^ d
  let T_L : ℝ := (2 / ε) * μ_L
  let T_C : ℝ := (2 / ε) * μ_C
  have hEXL : Cslib.BitString.bernoulliAverage p X_L ≤ μ_L := by
    have hsum : Cslib.BitString.bernoulliAverage p X_L =
        ∑ r ∈ Finset.Icc 1 D_V, B_v ^ (r : ℝ) *
          Cslib.BitString.bernoulliAverage p (fun ω ↦ matOpNorm (leftSlice n d D_V r k p ω)) := by
      dsimp only [X_L]; unfold Cslib.BitString.bernoulliAverage
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsum]
    have hterm : ∀ r ∈ Finset.Icc 1 D_V,
        B_v ^ (r : ℝ) * Cslib.BitString.bernoulliAverage p
            (fun ω ↦ matOpNorm (leftSlice n d D_V r k p ω)) ≤ M_b ^ d := fun r hr ↦ by
      have h1 := bernoulliAverage_le_sqrt_sq hp0.le hp1.le
        (f := fun ω ↦ matOpNorm (leftSlice n d D_V r k p ω)) (fun _ ↦ matOpNorm_nonneg _)
      have h2 : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            (matOpNorm (leftSlice n d D_V r k p ω)) ^ 2) ≤
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (leftSlice n d D_V r k p ω * (leftSlice n d D_V r k p ω)ᵀ)) :=
        Real.sqrt_le_sqrt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
          simpa using matOpNorm_pow_two_mul_le_trace_pow
            (leftSlice n d D_V r k p ω) (q := 1) le_rfl)
      have h3 := dense_leftSlice_frob_bound hn hd hDV (Finset.mem_Icc.mp hr).1 hp0 hp12 hnp_ge1
        hk hBv_ge1 hMm_ge1 hMm hdecay_L
      have hB_cancel : B_v ^ (r : ℝ) * B_v ^ (-(r : ℝ)) = 1 := by
        rw [← Real.rpow_add hBv_pos, add_neg_cancel, Real.rpow_zero]
      calc B_v ^ (r : ℝ) * Cslib.BitString.bernoulliAverage p
              (fun ω ↦ matOpNorm (leftSlice n d D_V r k p ω))
          ≤ B_v ^ (r : ℝ) * (B_v ^ (-(r : ℝ)) * M_b ^ d) :=
            mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (by positivity)
        _ = (B_v ^ (r : ℝ) * B_v ^ (-(r : ℝ))) * M_b ^ d := by ring
        _ = M_b ^ d := by rw [hB_cancel, one_mul]
    calc _ ≤ ∑ _r ∈ Finset.Icc 1 D_V, M_b ^ d := Finset.sum_le_sum hterm
      _ = μ_L := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hEXC : Cslib.BitString.bernoulliAverage p X_C ≤ μ_C := by
    have hsum : Cslib.BitString.bernoulliAverage p X_C =
        ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1),
          ∑ r'_C ∈ Finset.range (D_V + 1),
            B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
              (fun ω ↦ matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω)) := by
      dsimp only [X_C]; unfold Cslib.BitString.bernoulliAverage
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_C _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r'_C _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsum]
    have hCbase : B_v * Real.sqrt (2 * (n : ℝ)) ≤ M_b := by
      have hsq : Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) ^ 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 8 := le_self_pow₀ hn_ge1 (by omega)
        calc 2 * (n : ℝ) ≤ 4 * (n : ℝ) ^ 8 := by linarith
          _ = (2 * (n : ℝ) ^ 4) ^ 2 := by ring
      have h2_le : (2 : ℝ) * (n : ℝ) ^ 4 ≤
          2 ^ 10 * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
        have h1 : (2 : ℝ) ≤ 2 ^ 10 * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 :=
            one_le_mul_of_one_le_of_one_le hd_ge1 (one_le_pow₀ hD1_ge1)
          nlinarith
        calc (2 : ℝ) * (n : ℝ) ^ 4 ≤
              (2 ^ 10 * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
      calc B_v * Real.sqrt (2 * (n : ℝ)) ≤ B_v * (2 * (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hsq hBv_pos.le
        _ ≤ B_v * (2 ^ 10 * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h2_le hBv_pos.le
        _ = M_b := by dsimp only [M_b]; ring
    have hterm : ∀ j ∈ Finset.Icc 1 (2 * d), ∀ r_C ∈ Finset.range (D_V + 1),
        ∀ r'_C ∈ Finset.range (D_V + 1),
        B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
            (fun ω ↦ matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω)) ≤ M_b ^ d :=
      fun j hj r_C _ r'_C _ ↦ by
        have h1 := bernoulliAverage_le_sqrt_sq hp0.le hp1.le
          (f := fun ω ↦ matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω))
          (fun _ ↦ matOpNorm_nonneg _)
        have h2 : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
              (matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω)) ^ 2) ≤
            Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
              Matrix.trace (chainSlice n d D_V C j r_C r'_C k p ω *
                (chainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) :=
          Real.sqrt_le_sqrt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
            simpa using matOpNorm_pow_two_mul_le_trace_pow
              (chainSlice n d D_V C j r_C r'_C k p ω) (q := 1) le_rfl)
        have h3 := dense_chainSlice_frob_bound (C := C) (r_C := r_C) (r'_C := r'_C) hn hd hDV
          (Finset.mem_Icc.mp hj).1 hp0 hp12 hnp_ge1 hk hBv_ge1 hMm_ge1 hMm hdecay
        have hB_cancel : B_v ^ ((max r_C r'_C : ℕ) : ℝ) *
            B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) = 1 := by
          rw [← Real.rpow_add hBv_pos, add_neg_cancel, Real.rpow_zero]
        calc B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
                (fun ω ↦ matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω))
            ≤ B_v ^ ((max r_C r'_C : ℕ) : ℝ) *
                (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) :=
              mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (by positivity)
          _ = (B_v ^ ((max r_C r'_C : ℕ) : ℝ) * B_v ^ (-((max r_C r'_C : ℕ) : ℝ))) *
                (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by ring
          _ = (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by rw [hB_cancel, one_mul]
          _ ≤ M_b ^ d := pow_le_pow_left₀ (by positivity) hCbase d
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * d), ∑ _r ∈ Finset.range (D_V + 1),
            ∑ _r' ∈ Finset.range (D_V + 1), M_b ^ d :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun r hr ↦
            Finset.sum_le_sum fun r' hr' ↦ hterm j hj r hr r' hr'
      _ = μ_C := by
          simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, μ_C]
          push_cast; ring
  have hprob_L : Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_L < X_L ω then (1 : ℝ) else 0) <
      ε / 2 :=
    bernoulliAverage_markov_lt hp0.le hp1.le (fun ω ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (by positivity) (matOpNorm_nonneg _)) (t := T_L) (by
      have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
      dsimp only [T_L, μ_L]; positivity) (by positivity)
      (hEXL.trans_eq (by dsimp only [T_L]; field_simp [hε.ne']))
  have hprob_C : Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_C < X_C ω then (1 : ℝ) else 0) <
      ε / 2 :=
    bernoulliAverage_markov_lt hp0.le hp1.le (fun ω ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (matOpNorm_nonneg _)) (t := T_C) (by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      dsimp only [T_C, μ_C]; positivity) (by positivity)
      (hEXC.trans_eq (by dsimp only [T_C]; field_simp [hε.ne']))
  have hdet : ∀ ω : NonDiagEdge n → Bool, X_L ω ≤ T_L → X_C ω ≤ T_C →
      matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
          ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) ≤
        B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          M_b ^ (3 * d) := fun ω hXL hXC ↦ by
    have hL0_le1 : matOpNorm (leftSlice n d D_V 0 k p ω) ≤ 1 := by
      rw [leftSlice_zero_eq_indepProj hdDV k p ω]; exact matOpNorm_indepProjMatrix_le_one n d ω
    have hsumL_le : ∑ r ∈ Finset.range (D_V + 1),
          B_v ^ (r : ℝ) * matOpNorm (leftSlice n d D_V r k p ω) ≤ 1 + X_L ω := by
      have h0mem : (0 : ℕ) ∈ Finset.range (D_V + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem, Nat.cast_zero, Real.rpow_zero, one_mul]
      have herase : (Finset.range (D_V + 1)).erase 0 = Finset.Icc 1 D_V := by
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [herase]; linarith
    let badIdx := (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
      (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
        D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2)
    have hnorm_le : matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
          ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) ≤
        B_v ^ (-(D_V : ℝ)) * (1 + X_L ω) ^ 2 * X_C ω := by
      rw [augTVert_sum_eq_slices]
      calc matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) • ∑ t ∈ badIdx,
              leftSlice n d D_V t.1.1 k p ω * chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (leftSlice n d D_V t.1.2 k p ω)ᵀ)
          ≤ ∑ j ∈ Finset.Icc 1 (2 * d), matOpNorm (((-1 : ℝ) ^ (j + 1)) • ∑ t ∈ badIdx,
              leftSlice n d D_V t.1.1 k p ω * chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (leftSlice n d D_V t.1.2 k p ω)ᵀ) := matOpNorm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 (2 * d), matOpNorm (∑ t ∈ badIdx,
              leftSlice n d D_V t.1.1 k p ω * chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (leftSlice n d D_V t.1.2 k p ω)ᵀ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [matOpNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d), ∑ t ∈ badIdx,
              matOpNorm (leftSlice n d D_V t.1.1 k p ω *
                chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (leftSlice n d D_V t.1.2 k p ω)ᵀ) :=
            Finset.sum_le_sum fun j _ ↦ matOpNorm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d), ∑ t ∈ badIdx,
              B_v ^ (-(D_V : ℝ)) *
                ((B_v ^ (t.1.1 : ℝ) * matOpNorm (leftSlice n d D_V t.1.1 k p ω)) *
                 (B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) *
                    matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω)) *
                 (B_v ^ (t.1.2 : ℝ) * matOpNorm (leftSlice n d D_V t.1.2 k p ω))) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
            have hgt := (Finset.mem_filter.mp ht).2
            have hmul1 : matOpNorm (leftSlice n d D_V t.1.1 k p ω *
                  chainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                  (leftSlice n d D_V t.1.2 k p ω)ᵀ) ≤
                matOpNorm (leftSlice n d D_V t.1.1 k p ω) *
                  matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                  matOpNorm (leftSlice n d D_V t.1.2 k p ω) := by
              have h1 := matOpNorm_mul_le
                (leftSlice n d D_V t.1.1 k p ω * chainSlice n d D_V C j t.2.1 t.2.2 k p ω)
                (leftSlice n d D_V t.1.2 k p ω)ᵀ
              have h2 := matOpNorm_mul_le (leftSlice n d D_V t.1.1 k p ω)
                (chainSlice n d D_V C j t.2.1 t.2.2 k p ω)
              rw [matOpNorm_transpose] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (matOpNorm_nonneg _))
            have hexp : (D_V : ℝ) ≤ (t.1.1 : ℝ) + ((max t.2.1 t.2.2 : ℕ) : ℝ) + (t.1.2 : ℝ) := by
              have : D_V ≤ t.1.1 + max t.2.1 t.2.2 + t.1.2 := by rcases hgt with h | h <;> omega
              exact_mod_cast this
            have hBv_ge : (1 : ℝ) ≤ B_v ^ (-(D_V : ℝ)) * B_v ^ (t.1.1 : ℝ) *
                B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) * B_v ^ (t.1.2 : ℝ) := by
              rw [← Real.rpow_add hBv_pos, ← Real.rpow_add hBv_pos, ← Real.rpow_add hBv_pos]
              exact Real.one_le_rpow hBv_ge1 (by linarith)
            calc _ ≤ matOpNorm (leftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                    matOpNorm (leftSlice n d D_V t.1.2 k p ω) := hmul1
              _ = 1 * (matOpNorm (leftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                    matOpNorm (leftSlice n d D_V t.1.2 k p ω)) := (one_mul _).symm
              _ ≤ (B_v ^ (-(D_V : ℝ)) * B_v ^ (t.1.1 : ℝ) *
                    B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) * B_v ^ (t.1.2 : ℝ)) *
                    (matOpNorm (leftSlice n d D_V t.1.1 k p ω) *
                      matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                      matOpNorm (leftSlice n d D_V t.1.2 k p ω)) :=
                  mul_le_mul_of_nonneg_right hBv_ge (mul_nonneg (mul_nonneg (matOpNorm_nonneg _)
                    (matOpNorm_nonneg _)) (matOpNorm_nonneg _))
              _ = _ := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d),
              ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
                (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
                B_v ^ (-(D_V : ℝ)) *
                  ((B_v ^ (t.1.1 : ℝ) * matOpNorm (leftSlice n d D_V t.1.1 k p ω)) *
                   (B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) *
                      matOpNorm (chainSlice n d D_V C j t.2.1 t.2.2 k p ω)) *
                   (B_v ^ (t.1.2 : ℝ) * matOpNorm (leftSlice n d D_V t.1.2 k p ω))) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun t _ _ ↦
                mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _))
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _)))
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _)))
        _ = B_v ^ (-(D_V : ℝ)) *
              (∑ r ∈ Finset.range (D_V + 1),
                B_v ^ (r : ℝ) * matOpNorm (leftSlice n d D_V r k p ω)) ^ 2 * X_C ω :=
            dense_vert_sum_factor (B_v ^ (-(D_V : ℝ)))
              (fun r ↦ B_v ^ (r : ℝ) * matOpNorm (leftSlice n d D_V r k p ω))
              (fun j r_C r'_C ↦ B_v ^ ((max r_C r'_C : ℕ) : ℝ) *
                matOpNorm (chainSlice n d D_V C j r_C r'_C k p ω))
        _ ≤ B_v ^ (-(D_V : ℝ)) * (1 + X_L ω) ^ 2 * X_C ω := by
            have hLnn : 0 ≤ ∑ r ∈ Finset.range (D_V + 1),
                B_v ^ (r : ℝ) * matOpNorm (leftSlice n d D_V r k p ω) :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _)
            have hCnn : 0 ≤ X_C ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hLnn hsumL_le 2) (by positivity)) hCnn
    exact hnorm_le.trans (dense_vert_det_close hDV hε hε1 hBv_pos.le hMb_ge1
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (matOpNorm_nonneg _)) hXL hXC)
  have h1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
            M_b ^ (3 * d) <
          matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
            ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_L < X_L ω then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_C < X_C ω then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases hgt : B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        M_b ^ (3 * d) <
      matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
        ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω)
    · have hor : T_L < X_L ω ∨ T_C < X_C ω := by
        by_contra h; push Not at h; linarith [hdet ω h.1 h.2]
      rw [ite_eq_left hgt]; rcases hor with hL | hC
      · rw [ite_eq_left hL]; split_ifs <;> norm_num
      · rw [ite_eq_left hC]; split_ifs <;> norm_num
    · rw [ite_eq_right hgt]; split_ifs <;> norm_num
  linarith only [h1, hprob_L, hprob_C]

end Papers.arxiv_2111_09250
