module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_11875.PicardEstimates
public import Papers.arxiv_2107_11875.Series

/-!
# Iterated Picard Maps, Chain Invariance, and $n$-Step Contraction Estimates

This file formalizes the iterative Picard estimates from Section 3 of
`arXiv:2107.11875v2`:
- Equidistant partitions of `[α, β]` (`picardPartition`) and monotone-chain Picard iterations
  (`picardChainIter`), together with scale-embedding invariance across arbitrary strictly
  increasing chains (`picardChainIter_le_embed_ae`, `picardChainIter_last_ae_eq`).
- The $n$-th Picard iterate $\mathcal{T}^n$ (`picardIter`), Corollary 9
  (`picardIter_mem_processSpace`), and single-step left/right decompositions
  (`picardIter_succ_left_ae`, `picardIter_succ_right_ae`, `picardIter_embed_ae`).
- Lemma 11 (`picardIter_integral_sub_norm_rpow_le`, `picardIter_norm_sub_rpow_le`).
- Corollary 12 (Eqs. (15)–(16): `picardIter_norm_sub_succ_rpow_le`,
  `picardIter_norm_sub_succ_le`).
- Lemma 13 (`picardIter_norm_sub_le_sum`, `picardIter_norm_sub_le_sum_Icc`).

## Main declarations

- `Papers.arxiv_2107_11875.picardPartition`, `Papers.arxiv_2107_11875.picardChainIter`,
  `Papers.arxiv_2107_11875.picardChainIter_last_ae_eq`.
- `Papers.arxiv_2107_11875.picardIter`, `Papers.arxiv_2107_11875.picardIter_mem_processSpace`,
  `Papers.arxiv_2107_11875.picardIter_succ_left_ae`,
  `Papers.arxiv_2107_11875.picardIter_succ_right_ae`,
  `Papers.arxiv_2107_11875.picardIter_embed_ae`.
- `Papers.arxiv_2107_11875.picardIter_integral_sub_norm_rpow_le`,
  `Papers.arxiv_2107_11875.picardIter_norm_sub_rpow_le`.
- `Papers.arxiv_2107_11875.picardIter_norm_sub_succ_rpow_le`,
  `Papers.arxiv_2107_11875.picardIter_norm_sub_succ_le`.
- `Papers.arxiv_2107_11875.picardIter_norm_sub_le_sum`,
  `Papers.arxiv_2107_11875.picardIter_norm_sub_le_sum_Icc`.

## Source correspondence

- Corollary 9: `picardIter_mem_processSpace`.
- Lemma 11 (Eqs. (13)–(14)): `picardIter_integral_sub_norm_rpow_le`, `picardIter_norm_sub_rpow_le`.
- Corollary 12 (Eqs. (15)–(16)): `picardIter_norm_sub_succ_rpow_le`,
  `picardIter_norm_sub_succ_le`.
- Lemma 13 (Eq. (17)):
  `picardIter_norm_sub_le_sum`, `picardIter_norm_sub_le_sum_Icc`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

section PicardIteration

private lemma picardLipConst_nonneg {p L T : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 ≤ picardLipConst p L T := by
  rw [picardLipConst_def]
  have h1 : 0 ≤ p * (p - 1) / 2 := by nlinarith
  positivity

private lemma norm_embed_eq_of_eq {a b : ℝ} (X : NormedSpace.HilbertScale a b)
    {α β : Set.Icc a b} (h : α = β) (x : X.space α) :
    ‖X.embed (le_of_eq h) x‖ = ‖x‖ := by
  cases h
  rw [X.embed_refl, ContinuousLinearMap.id_apply]

private lemma hilbert_embed_apply_refl {a b : ℝ} (X : NormedSpace.HilbertScale a b)
    {α : Set.Icc a b} (h : α ≤ α) (x : X.space α) :
    X.embed h x = x := by
  rw [X.embed_refl, ContinuousLinearMap.id_apply]

private lemma processNorm_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0} {p : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u v : ℝ≥0 → Ω → E} (huv : ∀ t ≤ T, u t =ᵐ[P] v t) :
    processNorm P T p u = processNorm P T p v := by
  simp only [processNorm_def]
  congr 1
  refine Set.image_congr fun t ht ↦ ?_
  rw [integral_congr_ae ((huv t ht).mono fun ω hω ↦ by rw [hω])]

/-! ### Equidistant partitions of scale intervals -/

/-- The `k`-th node of the equidistant `n`-subdivision of `[α, β]` in `Set.Icc a b` (using
`max n 1` in the denominator so it is well-defined for every `n : ℕ`). -/
noncomputable def picardPartition {a b : ℝ} {α β : Set.Icc a b} (hαβ : α ≤ β)
    (n : ℕ) (k : Fin (n + 1)) : Set.Icc a b :=
  ⟨(α : ℝ) + (k : ℝ) * ((β : ℝ) - (α : ℝ)) / ((max n 1 : ℕ) : ℝ), by
    have hdiff : 0 ≤ (β : ℝ) - (α : ℝ) := sub_nonneg.mpr hαβ
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden_pos : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le : (k : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ k.isLt).trans (le_max_left n 1)
    constructor
    · have hterm : 0 ≤ (k : ℝ) * ((β : ℝ) - (α : ℝ)) / ((max n 1 : ℕ) : ℝ) := by positivity
      linarith [α.2.1]
    · have hfrac : (k : ℝ) * ((β : ℝ) - (α : ℝ)) / ((max n 1 : ℕ) : ℝ) ≤ (β : ℝ) - (α : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        exact (mul_le_mul_of_nonneg_right hk_le hdiff).trans_eq (mul_comm _ _)
      linarith [β.2.2]⟩

@[simp]
theorem picardPartition_zero {a b : ℝ} {α β : Set.Icc a b} (hαβ : α ≤ β) (n : ℕ) :
    picardPartition hαβ n 0 = α := by
  ext
  simp [picardPartition]

theorem picardPartition_last {a b : ℝ} {α β : Set.Icc a b} (hαβ : α ≤ β)
    {n : ℕ} (hn : 0 < n) :
    picardPartition hαβ n (Fin.last n) = β := by
  ext
  have hmax : max n 1 = n := Nat.max_eq_left hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [picardPartition, hmax, mul_div_cancel_left₀ _ hn_ne]

theorem picardPartition_strictMono {a b : ℝ} {α β : Set.Icc a b} (hαβ : α < β)
    {n : ℕ} (hn : 0 < n) :
    StrictMono (picardPartition hαβ.le n) := by
  intro i j hij
  rw [Subtype.mk_lt_mk]
  simp only [picardPartition]
  have hdiff : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hden : 0 < ((max n 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  gcongr

theorem picardPartition_step {a b : ℝ} {α β : Set.Icc a b} (hαβ : α ≤ β)
    {n : ℕ} (hn : 0 < n) (k : Fin n) :
    ((picardPartition hαβ n k.succ : Set.Icc a b) : ℝ) -
      ((picardPartition hαβ n k.castSucc : Set.Icc a b) : ℝ) =
      ((β : ℝ) - (α : ℝ)) / (n : ℝ) := by
  have hmax : max n 1 = n := Nat.max_eq_left hn
  simp only [picardPartition, hmax, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-! ### Monotone-chain Picard iteration and chain invariance -/

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}

/-- Picard iteration along an arbitrary strictly increasing chain `ψ : Fin (n + 1) → Set.Icc a b`.
At `k = 0` it returns `u`; at `k + 1` it applies `picardMap` from `ψ k` to `ψ (k + 1)`. -/
noncomputable def picardChainIter
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) (u : ℝ≥0 → Ω → X.space (ψ 0)) :
    ∀ k : Fin (n + 1), ℝ≥0 → Ω → X.space (ψ k)
  | ⟨0, _⟩ => u
  | ⟨k + 1, hk⟩ =>
    picardMap ℱ P W e T f B u₀
      (hα₀.trans (hψ.monotone (Fin.zero_le ⟨k + 1, hk⟩)))
      (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
      (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u ⟨k, Nat.lt_of_succ_lt hk⟩)

@[simp]
theorem picardChainIter_zero
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) (u : ℝ≥0 → Ω → X.space (ψ 0)) :
    picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u 0 = u := by
  unfold picardChainIter
  rfl

theorem picardChainIter_succ
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) (u : ℝ≥0 → Ω → X.space (ψ 0)) (k : Fin n) :
    picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k.succ =
      picardMap ℱ P W e T f B u₀
        (hα₀.trans (hψ.monotone (Fin.zero_le k.succ)))
        (hψ Fin.castSucc_lt_succ)
        (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k.castSucc) := by
  rcases k with ⟨k, hk⟩
  conv_lhs => unfold picardChainIter
  rfl

/-- Every step of `picardChainIter` lies in the corresponding process space `Z_{ψ k, T}^p`. -/
theorem picardChainIter_mem_processSpace
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) {u : ℝ≥0 → Ω → X.space (ψ 0)}
    (hu : IsInProcessSpace ℱ P T p (X.space (ψ 0)) u) (k : Fin (n + 1)) :
    IsInProcessSpace ℱ P T p (X.space (ψ k))
      (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k) := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from rfl, picardChainIter_zero]
    exact hu
  | succ m ih =>
    let k₀ : Fin n := ⟨m, Nat.succ_lt_succ_iff.mp hm⟩
    rw [show (⟨m + 1, hm⟩ : Fin (n + 1)) = k₀.succ from rfl, picardChainIter_succ]
    exact picardMap_mem_processSpace hW e T hp hf hB u₀ _
      (hψ Fin.castSucc_lt_succ)
      (ih (Nat.lt_of_succ_lt hm))

/-- Monotone comparison of `picardChainIter`: if `ψ₁ k ≤ ψ₂ k` for all `k` and the initial
processes match under `X.embed`, then all iterates match almost everywhere at every `t ≤ T`. -/
theorem picardChainIter_le_embed_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} {ψ₁ ψ₂ : Fin (n + 1) → Set.Icc a b}
    (hψ₁ : StrictMono ψ₁) (hψ₂ : StrictMono ψ₂) (hψ₁₂ : ∀ k, ψ₁ k ≤ ψ₂ k)
    (hα₀ : α₀ ≤ ψ₁ 0)
    {u₁ : ℝ≥0 → Ω → X.space (ψ₁ 0)} {u₂ : ℝ≥0 → Ω → X.space (ψ₂ 0)}
    (hu₁ : IsInProcessSpace ℱ P T p (X.space (ψ₁ 0)) u₁)
    (hu₂ : IsInProcessSpace ℱ P T p (X.space (ψ₂ 0)) u₂)
    (hu_eq : ∀ t ≤ T, ∀ᵐ ω ∂P, X.embed (hψ₁₂ 0) (u₁ t ω) = u₂ t ω)
    (k : Fin (n + 1)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed (hψ₁₂ k) (picardChainIter ℱ P W e T f B u₀ ψ₁ hψ₁ hα₀ u₁ k t ω) =
        picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (hψ₁₂ 0)) u₂ k t ω := by
  obtain ⟨m, hm⟩ := k
  induction m generalizing t with
  | zero =>
    rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from rfl, picardChainIter_zero, picardChainIter_zero]
    exact hu_eq t ht
  | succ m ih =>
    let k_fin : Fin n := ⟨m, Nat.succ_lt_succ_iff.mp hm⟩
    let k₀ : Fin (n + 1) := k_fin.castSucc
    let k₁ : Fin (n + 1) := k_fin.succ
    have hstep₁ : ψ₁ k₀ < ψ₁ k₁ := hψ₁ Fin.castSucc_lt_succ
    have hstep₂ : ψ₂ k₀ < ψ₂ k₁ := hψ₂ Fin.castSucc_lt_succ
    have hk₀_mem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ₁ hψ₁ hα₀ hu₁ k₀
    have hk₀_mem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ₂ hψ₂
      (hα₀.trans (hψ₁₂ 0)) hu₂ k₀
    have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans (hψ₁.monotone (Fin.zero_le k₁))) hstep₁ (hψ₁₂ k₁) hk₀_mem₁
    have hdom := picardMap_embed_ae hW e T hp hf hB u₀
      (hα₀.trans ((hψ₁₂ 0).trans (hψ₂.monotone (Fin.zero_le k₁))))
      (hψ₁₂ k₀) hstep₂ hk₀_mem₁ hk₀_mem₂
      (fun s hs ↦ ih hs (Nat.lt_of_succ_lt hm)) ht
    filter_upwards [hcod, hdom] with ω hω1 hω2
    rw [show (⟨m + 1, hm⟩ : Fin (n + 1)) = k_fin.succ from rfl,
      picardChainIter_succ, picardChainIter_succ]
    exact (hω1 t ht).trans hω2

/-- **Chain invariance of `picardChainIter`**: any two strictly increasing chains of the same
length `n` with the same endpoints `α` and `β` yield almost everywhere identical iterates at every
time `t ≤ T` (proved via the upper-envelope chain `k ↦ max (ψ₁ k) (ψ₂ k)`). -/
theorem picardChainIter_last_ae_eq
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ α β : Set.Icc a b} (u₀ : X.space α₀) (hα₀ : α₀ ≤ α)
    {n : ℕ} {ψ₁ ψ₂ : Fin (n + 1) → Set.Icc a b}
    (hψ₁ : StrictMono ψ₁) (hψ₂ : StrictMono ψ₂)
    (hψ₁_0 : ψ₁ 0 = α) (hψ₂_0 : ψ₂ 0 = α)
    (hψ₁_last : ψ₁ (Fin.last n) = β) (hψ₂_last : ψ₂ (Fin.last n) = β)
    {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed (le_of_eq hψ₁_last)
        (picardChainIter ℱ P W e T f B u₀ ψ₁ hψ₁ (hα₀.trans (le_of_eq hψ₁_0.symm))
          (fun s ω ↦ X.embed (le_of_eq hψ₁_0.symm) (u s ω)) (Fin.last n) t ω) =
      X.embed (le_of_eq hψ₂_last)
        (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm))
          (fun s ω ↦ X.embed (le_of_eq hψ₂_0.symm) (u s ω)) (Fin.last n) t ω) := by
  let ψ_max : Fin (n + 1) → Set.Icc a b := fun k ↦ max (ψ₁ k) (ψ₂ k)
  have hψ_max : StrictMono ψ_max := fun i j hij ↦ max_lt_max (hψ₁ hij) (hψ₂ hij)
  have hψ_max_0 : ψ_max 0 = α := by simp [ψ_max, hψ₁_0, hψ₂_0]
  have hψ_max_last : ψ_max (Fin.last n) = β := by simp [ψ_max, hψ₁_last, hψ₂_last]
  have hu₁ : IsInProcessSpace ℱ P T p (X.space (ψ₁ 0))
      (fun s ω ↦ X.embed (le_of_eq hψ₁_0.symm) (u s ω)) :=
    hu.embed_hilbert (le_of_eq hψ₁_0.symm) (by linarith : 0 < p)
  have hu₂ : IsInProcessSpace ℱ P T p (X.space (ψ₂ 0))
      (fun s ω ↦ X.embed (le_of_eq hψ₂_0.symm) (u s ω)) :=
    hu.embed_hilbert (le_of_eq hψ₂_0.symm) (by linarith : 0 < p)
  have hu_max : IsInProcessSpace ℱ P T p (X.space (ψ_max 0))
      (fun s ω ↦ X.embed (le_of_eq hψ_max_0.symm) (u s ω)) :=
    hu.embed_hilbert (le_of_eq hψ_max_0.symm) (by linarith : 0 < p)
  have hle₁ : ∀ k, ψ₁ k ≤ ψ_max k := fun k ↦ le_max_left _ _
  have hle₂ : ∀ k, ψ₂ k ≤ ψ_max k := fun k ↦ le_max_right _ _
  have hae₁ := picardChainIter_le_embed_ae hW e T hp hf hB u₀ hψ₁ hψ_max hle₁
    (hα₀.trans (le_of_eq hψ₁_0.symm)) hu₁ hu_max
    (fun s _ ↦ Eventually.of_forall fun ω ↦ by
      rw [← ContinuousLinearMap.comp_apply, X.embed_comp]) (Fin.last n) ht
  have hae₂ := picardChainIter_le_embed_ae hW e T hp hf hB u₀ hψ₂ hψ_max hle₂
    (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₂ hu_max
    (fun s _ ↦ Eventually.of_forall fun ω ↦ by
      rw [← ContinuousLinearMap.comp_apply, X.embed_comp]) (Fin.last n) ht
  filter_upwards [hae₁, hae₂] with ω hω1 hω2
  have h1 : X.embed (le_of_eq hψ₁_last)
      (picardChainIter ℱ P W e T f B u₀ ψ₁ hψ₁ (hα₀.trans (le_of_eq hψ₁_0.symm))
        (fun s ω ↦ X.embed (le_of_eq hψ₁_0.symm) (u s ω)) (Fin.last n) t ω) =
      X.embed (le_of_eq hψ_max_last)
        (picardChainIter ℱ P W e T f B u₀ ψ_max hψ_max (hα₀.trans (le_of_eq hψ_max_0.symm))
          (fun s ω ↦ X.embed (le_of_eq hψ_max_0.symm) (u s ω)) (Fin.last n) t ω) := by
    rw [← hω1, ← ContinuousLinearMap.comp_apply, X.embed_comp]
  have h2 : X.embed (le_of_eq hψ₂_last)
      (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm))
        (fun s ω ↦ X.embed (le_of_eq hψ₂_0.symm) (u s ω)) (Fin.last n) t ω) =
      X.embed (le_of_eq hψ_max_last)
        (picardChainIter ℱ P W e T f B u₀ ψ_max hψ_max (hα₀.trans (le_of_eq hψ_max_0.symm))
          (fun s ω ↦ X.embed (le_of_eq hψ_max_0.symm) (u s ω)) (Fin.last n) t ω) := by
    rw [← hω2, ← ContinuousLinearMap.comp_apply, X.embed_comp]
  exact h1.trans h2.symm

/-! ### The $n$-th Picard iterate $\mathcal{T}^n$ and Corollary 9 -/

/-- The `n`-th Picard iterate $\mathcal{T}^n : Z_{\alpha, T}^p \to Z_{\beta, T}^p$ for
`α < β` along the equidistant `n`-partition of `[α, β]`. For `n = 0`, it is the canonical scale
embedding `fun t ω ↦ X.embed hαβ.le (u t ω)`. -/
noncomputable def picardIter
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β) :
    ℕ → (ℝ≥0 → Ω → X.space α) → (ℝ≥0 → Ω → X.space β)
  | 0, u => fun t ω ↦ X.embed hαβ.le (u t ω)
  | n + 1, u =>
    fun t ω ↦
      X.embed (le_of_eq (picardPartition_last hαβ.le (Nat.succ_pos n)))
        (picardChainIter ℱ P W e T f B u₀
          (picardPartition hαβ.le (n + 1))
          (picardPartition_strictMono hαβ (Nat.succ_pos n))
          (hα₀.trans (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm))
          (fun s ω' ↦ X.embed (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm) (u s ω'))
          (Fin.last (n + 1)) t ω)

theorem picardIter_zero
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β)
    (u : ℝ≥0 → Ω → X.space α) :
    picardIter ℱ P W e T f B u₀ hα₀ hαβ 0 u = fun t ω ↦ X.embed hαβ.le (u t ω) := by
  unfold picardIter
  rfl

theorem picardIter_succ_eq
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β)
    (n : ℕ) (u : ℝ≥0 → Ω → X.space α) (t : ℝ≥0) (ω : Ω) :
    picardIter ℱ P W e T f B u₀ hα₀ hαβ (n + 1) u t ω =
      X.embed (le_of_eq (picardPartition_last hαβ.le (Nat.succ_pos n)))
        (picardChainIter ℱ P W e T f B u₀
          (picardPartition hαβ.le (n + 1))
          (picardPartition_strictMono hαβ (Nat.succ_pos n))
          (hα₀.trans (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm))
          (fun s ω' ↦ X.embed (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm) (u s ω'))
          (Fin.last (n + 1)) t ω) := by
  unfold picardIter
  rfl

/-- For any `α < β`, `n : ℕ`, and `u ∈ Z_{α, T}^p` (`2 ≤ p`), the `n`-th Picard iterate
$\mathcal{T}^n(u)$ lies in $Z_{\beta, T}^p$. -/
theorem picardIter_mem_processSpace
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β) (n : ℕ)
    {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    IsInProcessSpace ℱ P T p (X.space β) (picardIter ℱ P W e T f B u₀ hα₀ hαβ n u) := by
  have hp0 : 0 < p := by linarith
  cases n with
  | zero =>
    rw [picardIter_zero]
    exact hu.embed_hilbert hαβ.le hp0
  | succ n =>
    simp only [funext₂ (picardIter_succ_eq ℱ P W e T f B u₀ hα₀ hαβ n u)]
    have hu0 := hu.embed_hilbert (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm) hp0
    have hchain := picardChainIter_mem_processSpace hW e T hp hf hB u₀
      (picardPartition hαβ.le (n + 1))
      (picardPartition_strictMono hαβ (Nat.succ_pos n))
      (hα₀.trans (le_of_eq (picardPartition_zero hαβ.le (n + 1)).symm))
      hu0 (Fin.last (n + 1))
    exact hchain.embed_hilbert (le_of_eq (picardPartition_last hαβ.le (Nat.succ_pos n))) hp0

private lemma hilbert_cast_picardChainIter
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) (u : ℝ≥0 → Ω → X.space (ψ 0))
    {i j : Fin (n + 1)} (h : i = j) (t : ℝ≥0) (ω : Ω) :
    X.embed (le_of_eq (congrArg ψ h))
        (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u i t ω) =
      picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u j t ω := by
  cases h
  exact hilbert_embed_apply_refl X _ _

/-- For `n = 1`, `picardIter ... 1 u` agrees almost everywhere with `picardMap ... u`. -/
theorem picardIter_one_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β)
    {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      picardIter ℱ P W e T f B u₀ hα₀ hαβ 1 u t ω =
        picardMap ℱ P W e T f B u₀ (hα₀.trans hαβ.le) hαβ u t ω := by
  let ψ := picardPartition hαβ.le 1
  have hψ : StrictMono ψ := picardPartition_strictMono hαβ Nat.one_pos
  have hψ0 : ψ 0 = α := picardPartition_zero hαβ.le 1
  have hψ1 : ψ (Fin.last 1) = β := picardPartition_last hαβ.le Nat.one_pos
  let u₀_dom : ℝ≥0 → Ω → X.space (ψ 0) := fun s ω' ↦ X.embed (le_of_eq hψ0.symm) (u s ω')
  have hu₀_dom : IsInProcessSpace ℱ P T p (X.space (ψ 0)) u₀_dom :=
    hu.embed_hilbert (le_of_eq hψ0.symm) (by linarith : 0 < p)
  have hstep : ψ (0 : Fin 1).castSucc < ψ (0 : Fin 1).succ := hψ Fin.castSucc_lt_succ
  have hβ_eq : ψ (0 : Fin 1).succ = β := (congrArg ψ (Fin.succ_last 0)).trans hψ1
  have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
    (hα₀.trans (le_of_eq hψ0.symm) |>.trans (hψ.monotone (Fin.zero_le (0 : Fin 1).succ)))
    hstep (le_of_eq hβ_eq)
    (picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ
      (hα₀.trans (le_of_eq hψ0.symm)) hu₀_dom (0 : Fin 1).castSucc)
  have hdom := picardMap_embed_ae hW e T hp hf hB u₀ (hα₀.trans hαβ.le)
    (le_of_eq ((congrArg ψ Fin.castSucc_zero).trans hψ0))
    (lt_of_eq_of_lt (hψ0.symm.trans (congrArg ψ Fin.castSucc_zero).symm)
      (lt_of_lt_of_le hstep (le_of_eq hβ_eq)))
    (picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ
      (hα₀.trans (le_of_eq hψ0.symm)) hu₀_dom (0 : Fin 1).castSucc)
    hu
    (fun s _ ↦ Eventually.of_forall fun ω' ↦ by
      have hcast := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ hψ
        (hα₀.trans (le_of_eq hψ0.symm)) u₀_dom (Fin.castSucc_zero (n := 1)) s ω'
      rw [picardChainIter_zero] at hcast
      have h1 := congrArg (X.embed (le_of_eq hψ0)) hcast
      dsimp only [u₀_dom] at h1
      rw [← ContinuousLinearMap.comp_apply, X.embed_comp] at h1
      rw [← ContinuousLinearMap.comp_apply, X.embed_comp, hilbert_embed_apply_refl X] at h1
      exact h1) ht
  filter_upwards [hcod, hdom] with ω hωc hωd
  rw [picardIter_succ_eq]
  have hlast1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hcast_last := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ hψ
    (hα₀.trans (le_of_eq hψ0.symm)) u₀_dom hlast1 t ω
  have hlast' :
      X.embed (le_of_eq hψ1)
        (picardChainIter ℱ P W e T f B u₀ ψ hψ (hα₀.trans (le_of_eq hψ0.symm)) u₀_dom
          (Fin.last 1) t ω) =
      X.embed (le_of_eq hβ_eq)
        (picardChainIter ℱ P W e T f B u₀ ψ hψ (hα₀.trans (le_of_eq hψ0.symm)) u₀_dom
          (0 : Fin 1).succ t ω) := by
    have h1 := congrArg (X.embed (le_of_eq hβ_eq)) hcast_last
    rw [← ContinuousLinearMap.comp_apply, X.embed_comp] at h1
    exact h1
  rw [hlast', picardChainIter_succ]
  exact (hωc t ht).trans hωd

private lemma picardChainIter_castSucc_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 2) → Set.Icc a b) (hψ : StrictMono ψ)
    {φ : Fin (n + 1) → Set.Icc a b} (hφ : StrictMono φ) (hψφ : ∀ j, ψ j.castSucc = φ j)
    (hα₀ : α₀ ≤ ψ 0) {u : ℝ≥0 → Ω → X.space (ψ 0)}
    (hu : IsInProcessSpace ℱ P T p (X.space (ψ 0)) u)
    {uφ : ℝ≥0 → Ω → X.space (φ 0)} (huφ : IsInProcessSpace ℱ P T p (X.space (φ 0)) uφ)
    (hu_eq : ∀ s ≤ T, ∀ᵐ ω ∂P,
      X.embed (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0))) (u s ω) = uφ s ω)
    (k : Fin (n + 1)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed (le_of_eq (hψφ k)) (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k.castSucc t ω) =
        picardChainIter ℱ P W e T f B u₀ φ hφ
          (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0)))) uφ k t ω := by
  induction k using Fin.induction generalizing t with
  | zero =>
    filter_upwards [hu_eq t ht] with ω hω
    have hcast := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u
      (Fin.castSucc_zero (n := n + 1)) t ω
    rw [picardChainIter_zero] at hcast
    rw [picardChainIter_zero, ← hω, ← hcast, ← ContinuousLinearMap.comp_apply, X.embed_comp]
  | succ k₀ ih =>
    have hstep₁ : ψ k₀.castSucc.castSucc < ψ k₀.castSucc.succ := hψ Fin.castSucc_lt_succ
    have hstep₂ : φ k₀.castSucc < φ k₀.succ := hφ Fin.castSucc_lt_succ
    have hk₀_mem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hu
      k₀.castSucc.castSucc
    have hk₀_mem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ φ hφ
      (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0)))) huφ k₀.castSucc
    have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans (hψ.monotone (Fin.zero_le k₀.castSucc.succ))) hstep₁
      (le_of_eq ((congrArg ψ (Fin.castSucc_succ k₀)).symm.trans (hψφ k₀.succ))) hk₀_mem₁
    have hdom := picardMap_embed_ae hW e T hp hf hB u₀
      (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0))) |>.trans
        (hφ.monotone (Fin.zero_le k₀.succ)))
      (le_of_eq (hψφ k₀.castSucc)) hstep₂ hk₀_mem₁ hk₀_mem₂ (fun s hs ↦ ih hs) ht
    filter_upwards [hcod, hdom] with ω hω1 hω2
    have hcast := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u
      (Fin.castSucc_succ k₀) t ω
    rw [picardChainIter_succ] at hcast
    rw [picardChainIter_succ, ← hω2, ← hω1 t ht, ← hcast, ← ContinuousLinearMap.comp_apply,
      X.embed_comp]

/-- Right single-step decomposition of `picardIter`: for `α < δ < β` and any `n : ℕ`,
`picardIter ... hαβ (n + 1) u` agrees almost everywhere at each `t ≤ T` with
`picardMap ... hδβ (picardIter ... hαδ n u)`. -/
theorem picardIter_succ_right_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α δ β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαδ : α < δ) (hδβ : δ < β)
    (n : ℕ) {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      picardIter ℱ P W e T f B u₀ hα₀ (hαδ.trans hδβ) (n + 1) u t ω =
        picardMap ℱ P W e T f B u₀ ((hα₀.trans hαδ.le).trans hδβ.le) hδβ
          (picardIter ℱ P W e T f B u₀ hα₀ hαδ n u) t ω := by
  cases n with
  | zero =>
    have h1 := picardIter_one_ae hW e T hp hf hB u₀ hα₀ (hαδ.trans hδβ) hu ht
    have h2 := picardMap_embed_ae hW e T hp hf hB u₀
      ((hα₀.trans hαδ.le).trans hδβ.le) hαδ.le hδβ
      hu (hu.embed_hilbert hαδ.le (by linarith : 0 < p))
      (fun s _ ↦ Eventually.of_forall fun ω ↦ rfl) ht
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, hω2, picardIter_zero]
  | succ m =>
    let ψ₂ : Fin (m + 3) → Set.Icc a b :=
      Fin.snoc (picardPartition hαδ.le (m + 1)) β
    have hψ₂ : StrictMono ψ₂ := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [ψ₂, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
          picardPartition_last hαδ.le (Nat.succ_pos m)]
        exact hδβ
      · simp only [ψ₂, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact picardPartition_strictMono hαδ (Nat.succ_pos m) Fin.castSucc_lt_succ
    have hψ₂_0 : ψ₂ 0 = α := by
      rw [show (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc from rfl]
      simp only [ψ₂, Fin.snoc_castSucc, picardPartition_zero]
    have hψ₂_last : ψ₂ (Fin.last (m + 2)) = β := Fin.snoc_last _ _
    have hae := picardChainIter_last_ae_eq hW e T hp hf hB u₀ hα₀
      (picardPartition_strictMono (hαδ.trans hδβ) (Nat.succ_pos (m + 1))) hψ₂
      (picardPartition_zero (hαδ.trans hδβ).le (m + 2)) hψ₂_0
      (picardPartition_last (hαδ.trans hδβ).le (Nat.succ_pos (m + 1))) hψ₂_last hu ht
    have hψφ : ∀ k : Fin (m + 2), ψ₂ k.castSucc = picardPartition hαδ.le (m + 1) k :=
      fun k ↦ Fin.snoc_castSucc _ _ k
    let u₁ : ℝ≥0 → Ω → X.space (picardPartition hαδ.le (m + 1) 0) :=
      fun s ω' ↦ X.embed (le_of_eq (picardPartition_zero hαδ.le (m + 1)).symm) (u s ω')
    let u₂ : ℝ≥0 → Ω → X.space (ψ₂ 0) :=
      fun s ω' ↦ X.embed (le_of_eq hψ₂_0.symm) (u s ω')
    have hu₁ := hu.embed_hilbert (le_of_eq (picardPartition_zero hαδ.le (m + 1)).symm)
      (by linarith : 0 < p)
    have hu₂ := hu.embed_hilbert (le_of_eq hψ₂_0.symm) (by linarith : 0 < p)
    have hpref_ae := picardChainIter_castSucc_ae hW e T hp hf hB u₀ ψ₂ hψ₂
      (picardPartition_strictMono hαδ (Nat.succ_pos m)) hψφ
      (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₂ hu₁
      (fun s _ ↦ Eventually.of_forall fun ω ↦ by
        simp only [← ContinuousLinearMap.comp_apply, X.embed_comp])
      (Fin.last (m + 1)) ht
    have hmem_cast := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ₂ hψ₂
      (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₂ (Fin.last (m + 1)).castSucc
    have hstep_last : ψ₂ (Fin.last (m + 1)).castSucc < ψ₂ (Fin.last (m + 1)).succ :=
      hψ₂ Fin.castSucc_lt_succ
    have hcod_last := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans (le_of_eq hψ₂_0.symm) |>.trans
        (hψ₂.monotone (Fin.zero_le (Fin.last (m + 1)).succ)))
      hstep_last (le_of_eq ((congrArg ψ₂ (Fin.succ_last (m + 1))).trans hψ₂_last)) hmem_cast
    have hpart_last : picardPartition hαδ.le (m + 1) (Fin.last (m + 1)) = δ :=
      picardPartition_last hαδ.le (Nat.succ_pos m)
    have hmap_ae := picardMap_embed_ae hW e T hp hf hB u₀
      ((hα₀.trans hαδ.le).trans hδβ.le)
      (le_of_eq ((hψφ (Fin.last (m + 1))).trans hpart_last)) hδβ
      hmem_cast (picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ hαδ (m + 1) hu)
      (fun s hs ↦ by
        have hpae := picardChainIter_castSucc_ae hW e T hp hf hB u₀ ψ₂ hψ₂
          (picardPartition_strictMono hαδ (Nat.succ_pos m)) hψφ
          (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₂ hu₁
          (fun r _ ↦ Eventually.of_forall fun ω ↦ by
            simp only [← ContinuousLinearMap.comp_apply, X.embed_comp])
          (Fin.last (m + 1)) hs
        filter_upwards [hpae] with ω hω
        rw [picardIter_succ_eq]
        rw [← hω, ← ContinuousLinearMap.comp_apply, X.embed_comp]) ht
    filter_upwards [hae, hcod_last, hmap_ae] with ω hω1 hωc hωm
    rw [picardIter_succ_eq, hω1]
    have hlast_cast :
        X.embed (le_of_eq hψ₂_last)
          (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm)) u₂
            (Fin.last (m + 2)) t ω) =
        X.embed (le_of_eq ((congrArg ψ₂ (Fin.succ_last (m + 1))).trans hψ₂_last))
          (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm)) u₂
            (Fin.last (m + 1)).succ t ω) := by
      have h := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂
        (hα₀.trans (le_of_eq hψ₂_0.symm)) u₂ (Fin.succ_last (m + 1)).symm t ω
      rw [← h, ← ContinuousLinearMap.comp_apply, X.embed_comp]
    rw [hlast_cast, picardChainIter_succ]
    exact (hωc t ht).trans hωm

private lemma picardChainIter_cons_succ_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 2) → Set.Icc a b) (hψ : StrictMono ψ)
    {φ : Fin (n + 1) → Set.Icc a b} (hφ : StrictMono φ) (hψφ : ∀ j, ψ j.succ = φ j)
    (hα₀ : α₀ ≤ ψ 0) {u : ℝ≥0 → Ω → X.space (ψ 0)}
    (hu : IsInProcessSpace ℱ P T p (X.space (ψ 0)) u)
    (hα₀φ : α₀ ≤ φ 0) {w : ℝ≥0 → Ω → X.space (φ 0)}
    (hw : IsInProcessSpace ℱ P T p (X.space (φ 0)) w)
    (hw_eq : ∀ s ≤ T, ∀ᵐ ω ∂P,
      X.embed (le_of_eq (hψφ 0))
        (picardMap ℱ P W e T f B u₀
          (hα₀.trans (hψ.monotone (Fin.zero_le (0 : Fin (n + 1)).succ)))
          (hψ Fin.castSucc_lt_succ)
          (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u (0 : Fin (n + 1)).castSucc) s ω) =
        w s ω)
    (k : Fin (n + 1)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed (le_of_eq (hψφ k)) (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k.succ t ω) =
        picardChainIter ℱ P W e T f B u₀ φ hφ hα₀φ w k t ω := by
  induction k using Fin.induction generalizing t with
  | zero =>
    filter_upwards [hw_eq t ht] with ω hω
    rw [picardChainIter_succ, picardChainIter_zero]
    exact hω
  | succ k₀ ih =>
    have hstep₁ : ψ k₀.succ.castSucc < ψ k₀.succ.succ := hψ Fin.castSucc_lt_succ
    have hstep₂ : φ k₀.castSucc < φ k₀.succ := hφ Fin.castSucc_lt_succ
    have hmem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hu
      k₀.succ.castSucc
    have hmem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ φ hφ hα₀φ hw k₀.castSucc
    have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans (hψ.monotone (Fin.zero_le k₀.succ.succ))) hstep₁ (le_of_eq (hψφ k₀.succ)) hmem₁
    have hdom := picardMap_embed_ae hW e T hp hf hB u₀
      (hα₀φ.trans (hφ.monotone (Fin.zero_le k₀.succ)))
      (le_of_eq ((congrArg ψ (Fin.castSucc_succ k₀)).trans (hψφ k₀.castSucc)))
      hstep₂ hmem₁ hmem₂
      (fun s hs ↦ by
        filter_upwards [ih hs] with ω hω
        have hcast := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u
          (Fin.castSucc_succ k₀) s ω
        rw [← hω, ← hcast, ← ContinuousLinearMap.comp_apply, X.embed_comp]) ht
    filter_upwards [hcod, hdom] with ω hω1 hω2
    rw [picardChainIter_succ, picardChainIter_succ]
    exact (hω1 t ht).trans hω2

/-- Left single-step decomposition of `picardIter`: for `α < δ < β` and any `n : ℕ`,
`picardIter ... hαβ (n + 1) u` agrees almost everywhere at each `t ≤ T` with
`picardIter ... hδβ n (picardMap ... hαδ u)`. -/
theorem picardIter_succ_left_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α δ β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαδ : α < δ) (hδβ : δ < β)
    (n : ℕ) {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      picardIter ℱ P W e T f B u₀ hα₀ (hαδ.trans hδβ) (n + 1) u t ω =
        picardIter ℱ P W e T f B u₀ (hα₀.trans hαδ.le) hδβ n
          (picardMap ℱ P W e T f B u₀ (hα₀.trans hαδ.le) hαδ u) t ω := by
  cases n with
  | zero =>
    have h1 := picardIter_one_ae hW e T hp hf hB u₀ hα₀ (hαδ.trans hδβ) hu ht
    have h2 := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans hαδ.le) hαδ hδβ.le hu
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1, ← hω2 t ht, picardIter_zero]
  | succ m =>
    let ψ₂ : Fin (m + 3) → Set.Icc a b :=
      Fin.cons α (picardPartition hδβ.le (m + 1))
    have hψ₂ : StrictMono ψ₂ := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [ψ₂, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
          picardPartition_zero]
        exact hαδ
      · rw [Fin.castSucc_succ]
        simp only [ψ₂, Fin.cons_succ]
        exact picardPartition_strictMono hδβ (Nat.succ_pos m) Fin.castSucc_lt_succ
    have hψ₂_0 : ψ₂ 0 = α := rfl
    have hψ₂_last : ψ₂ (Fin.last (m + 2)) = β := by
      rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ from (Fin.succ_last (m + 1)).symm]
      simp only [ψ₂, Fin.cons_succ, picardPartition_last hδβ.le (Nat.succ_pos m)]
    have hae := picardChainIter_last_ae_eq hW e T hp hf hB u₀ hα₀
      (picardPartition_strictMono (hαδ.trans hδβ) (Nat.succ_pos (m + 1))) hψ₂
      (picardPartition_zero (hαδ.trans hδβ).le (m + 2)) hψ₂_0
      (picardPartition_last (hαδ.trans hδβ).le (Nat.succ_pos (m + 1))) hψ₂_last hu ht
    have hψφ : ∀ j : Fin (m + 2), ψ₂ j.succ = picardPartition hδβ.le (m + 1) j :=
      fun j ↦ Fin.cons_succ _ _ j
    let u₀_dom : ℝ≥0 → Ω → X.space (ψ₂ 0) :=
      fun s ω' ↦ X.embed (le_of_eq hψ₂_0.symm) (u s ω')
    have hu₀_dom := hu.embed_hilbert (le_of_eq hψ₂_0.symm) (by linarith : 0 < p)
    let w : ℝ≥0 → Ω → X.space (picardPartition hδβ.le (m + 1) 0) :=
      fun s ω' ↦ X.embed (le_of_eq (picardPartition_zero hδβ.le (m + 1)).symm)
        (picardMap ℱ P W e T f B u₀ (hα₀.trans hαδ.le) hαδ u s ω')
    have hw :=
      (picardMap_mem_processSpace hW e T hp hf hB u₀ (hα₀.trans hαδ.le) hαδ hu).embed_hilbert
        (le_of_eq (picardPartition_zero hδβ.le (m + 1)).symm) (by linarith : 0 < p)
    have hpart0 : picardPartition hδβ.le (m + 1) 0 = δ := picardPartition_zero hδβ.le (m + 1)
    have hcod0 := embedProcess_picardMap_ae hW e T hp hf hB u₀ (hα₀.trans hαδ.le) hαδ
      (le_of_eq hpart0.symm) hu
    have hdom0 (s : ℝ≥0) (hs : s ≤ T) := picardMap_embed_ae hW e T hp hf hB u₀
      (hα₀.trans (le_of_eq hψ₂_0.symm) |>.trans
        (hψ₂.monotone (Fin.zero_le (0 : Fin (m + 2)).succ)) |>.trans (le_of_eq (hψφ 0)))
      (le_of_eq ((congrArg ψ₂ (Fin.castSucc_zero (n := m + 2))).trans hψ₂_0))
      (lt_of_eq_of_lt (hψ₂_0.symm.trans (congrArg ψ₂ (Fin.castSucc_zero (n := m + 2))).symm)
        (lt_of_lt_of_le (hψ₂ (Fin.castSucc_lt_succ (i := (0 : Fin (m + 2)))))
          (le_of_eq (hψφ 0))))
      (picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ₂ hψ₂
        (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₀_dom (0 : Fin (m + 2)).castSucc)
      hu
      (fun s _ ↦ Eventually.of_forall fun ω ↦ by
        have hcast := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂
          (hα₀.trans (le_of_eq hψ₂_0.symm)) u₀_dom (Fin.castSucc_zero (n := m + 2)) s ω
        rw [picardChainIter_zero] at hcast
        have h1 := congrArg (X.embed (le_of_eq hψ₂_0)) hcast
        dsimp only [u₀_dom] at h1
        rw [← ContinuousLinearMap.comp_apply, X.embed_comp] at h1
        rw [← ContinuousLinearMap.comp_apply, X.embed_comp, hilbert_embed_apply_refl X] at h1
        exact h1) hs
    have hw_eq : ∀ s ≤ T, ∀ᵐ ω ∂P,
        X.embed (le_of_eq (hψφ 0))
          (picardMap ℱ P W e T f B u₀
            (hα₀.trans (le_of_eq hψ₂_0.symm) |>.trans
              (hψ₂.monotone (Fin.zero_le (0 : Fin (m + 2)).succ)))
            (hψ₂ Fin.castSucc_lt_succ)
            (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm)) u₀_dom
              (0 : Fin (m + 2)).castSucc) s ω) = w s ω := by
      intro s hs
      have hcod_step := embedProcess_picardMap_ae hW e T hp hf hB u₀
        (hα₀.trans (le_of_eq hψ₂_0.symm) |>.trans
          (hψ₂.monotone (Fin.zero_le (0 : Fin (m + 2)).succ)))
        (hψ₂ Fin.castSucc_lt_succ) (le_of_eq (hψφ 0))
        (picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ₂ hψ₂
          (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₀_dom (0 : Fin (m + 2)).castSucc)
      filter_upwards [hcod0, hcod_step, hdom0 s hs] with ω hωc0 hωcs hωd0
      rw [hωcs s hs, hωd0]
      exact (hωc0 s hs).symm
    have hae_suf := picardChainIter_cons_succ_ae hW e T hp hf hB u₀ ψ₂ hψ₂
      (picardPartition_strictMono hδβ (Nat.succ_pos m)) hψφ
      (hα₀.trans (le_of_eq hψ₂_0.symm)) hu₀_dom
      ((hα₀.trans hαδ.le).trans (le_of_eq hpart0.symm)) hw hw_eq (Fin.last (m + 1)) ht
    filter_upwards [hae, hae_suf] with ω hω1 hω2
    rw [picardIter_succ_eq, hω1]
    have hlast_eq :
        X.embed (le_of_eq hψ₂_last)
          (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm)) u₀_dom
            (Fin.last (m + 2)) t ω) =
        X.embed (le_of_eq ((congrArg ψ₂ (Fin.succ_last (m + 1))).trans hψ₂_last))
          (picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂ (hα₀.trans (le_of_eq hψ₂_0.symm)) u₀_dom
            (Fin.last (m + 1)).succ t ω) := by
      have h := hilbert_cast_picardChainIter ℱ P W e T f B u₀ ψ₂ hψ₂
        (hα₀.trans (le_of_eq hψ₂_0.symm)) u₀_dom (Fin.succ_last (m + 1)).symm t ω
      rw [← h, ← ContinuousLinearMap.comp_apply, X.embed_comp]
    rw [hlast_eq, picardIter_succ_eq]
    have hcons' := congrArg (X.embed (le_of_eq (picardPartition_last hδβ.le (Nat.succ_pos m))))
      hω2
    rw [← ContinuousLinearMap.comp_apply, X.embed_comp] at hcons'
    exact hcons'

/-- Codomain scale compatibility of `picardIter`: for `α < β₁ ≤ β₂` and any `n : ℕ`,
embedding `picardIter ... hαβ₁ n u` into `X.space β₂` agrees almost everywhere at each `t ≤ T`
with `picardIter ... hαβ₂ n u`. -/
theorem picardIter_embed_ae
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β₁ β₂ : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ₁ : α < β₁) (h₁₂ : β₁ ≤ β₂)
    (n : ℕ) {u : ℝ≥0 → Ω → X.space α} (hu : IsInProcessSpace ℱ P T p (X.space α) u)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed h₁₂ (picardIter ℱ P W e T f B u₀ hα₀ hαβ₁ n u t ω) =
        picardIter ℱ P W e T f B u₀ hα₀ (lt_of_lt_of_le hαβ₁ h₁₂) n u t ω := by
  cases n with
  | zero =>
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [picardIter_zero, ← ContinuousLinearMap.comp_apply, X.embed_comp]
  | succ m =>
    let δ : Set.Icc a b := ⟨((α : ℝ) + (β₁ : ℝ)) / 2, by
      have hαβ₁' : (α : ℝ) < (β₁ : ℝ) := hαβ₁
      constructor <;> linarith [α.2.1, β₁.2.2]⟩
    have hαδ : α < δ := by
      change (α : ℝ) < (δ : ℝ)
      have hαβ₁' : (α : ℝ) < (β₁ : ℝ) := hαβ₁
      dsimp only [δ]; linarith
    have hδβ₁ : δ < β₁ := by
      change (δ : ℝ) < (β₁ : ℝ)
      have hαβ₁' : (α : ℝ) < (β₁ : ℝ) := hαβ₁
      dsimp only [δ]; linarith
    have hδβ₂ : δ < β₂ := lt_of_lt_of_le hδβ₁ h₁₂
    have hr1 := picardIter_succ_right_ae hW e T hp hf hB u₀ hα₀ hαδ hδβ₁ m hu ht
    have hr2 := picardIter_succ_right_ae hW e T hp hf hB u₀ hα₀ hαδ hδβ₂ m hu ht
    have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
      ((hα₀.trans hαδ.le).trans hδβ₁.le) hδβ₁ h₁₂
      (picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ hαδ m hu)
    filter_upwards [hr1, hr2, hcod] with ω hω1 hω2 hωc
    rw [hω1, hω2, hωc t ht]

/-! ### $n$-Step Contraction and Telescoping Cauchy Estimates -/

/-- Pointwise $L^p$ moment contraction for `n`-step Picard iterates: for any `n : ℕ`, `α < β`,
and `ξ₁, ξ₂ ∈ Z_{α, T}^p`, at every `t ≤ T`, `𝔼[‖𝒯ⁿ(ξ₁)(t) - 𝒯ⁿ(ξ₂)(t)‖_{X_β}^p]` is bounded
by `(n^(n*p/q) / n!) * (L̂(T) * t / (β - α)^(p/q))^n * ‖ξ₁ - ξ₂‖_{Z_α}^p`. -/
theorem picardIter_integral_sub_norm_rpow_le
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β) (n : ℕ)
    {ξ₁ ξ₂ : ℝ≥0 → Ω → X.space α}
    (hξ₁ : IsInProcessSpace ℱ P T p (X.space α) ξ₁)
    (hξ₂ : IsInProcessSpace ℱ P T p (X.space α) ξ₂)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₁ t ω -
        picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₂ t ω‖ ^ p ∂P ≤
      ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
        (picardLipConst p (max Lf LB) T * (t : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n *
        processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have hdiff_mem := hξ₁.sub hp1 hξ₂
  have hdiff_mem' := hdiff_mem
  rw [isInProcessSpace_def] at hdiff_mem'
  cases n with
  | zero =>
    simp only [picardIter_zero, Nat.cast_zero, zero_mul, zero_div, Real.rpow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, one_mul]
    have hint_u : Integrable (fun ω ↦ ‖ξ₁ t ω - ξ₂ t ω‖ ^ p) P := by
      have h := (hdiff_mem'.2.1 t ht).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp0.le] using h
    have hint_le : ∫ ω, ‖X.embed hαβ.le (ξ₁ t ω) - X.embed hαβ.le (ξ₂ t ω)‖ ^ p ∂P ≤
        ∫ ω, ‖ξ₁ t ω - ξ₂ t ω‖ ^ p ∂P := by
      refine integral_mono ?_ hint_u fun ω ↦ ?_
      · exact (hint_u.mono'
          (((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp
            (X.embed hαβ.le).continuous).comp_aestronglyMeasurable
            (hdiff_mem'.2.1 t ht).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            dsimp only [Function.comp_apply]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) (X.norm_embed_le hαβ.le _) hp0.le)).congr
          (Eventually.of_forall fun ω ↦ by simp only [Function.comp_apply, map_sub])
      · rw [← map_sub]
        exact Real.rpow_le_rpow (norm_nonneg _) (X.norm_embed_le hαβ.le _) hp0.le
    exact hint_le.trans (integral_norm_rpow_le_processNorm_rpow hp0 hdiff_mem ht)
  | succ m =>
    let n := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let ψ := picardPartition hαβ.le n
    have hψ := picardPartition_strictMono hαβ hn_pos
    let hα₀' := hα₀.trans (le_of_eq (picardPartition_zero hαβ.le n).symm)
    let u₁₀ : ℝ≥0 → Ω → X.space (ψ 0) :=
      fun s ω ↦ X.embed (le_of_eq (picardPartition_zero hαβ.le n).symm) (ξ₁ s ω)
    let u₂₀ : ℝ≥0 → Ω → X.space (ψ 0) :=
      fun s ω ↦ X.embed (le_of_eq (picardPartition_zero hαβ.le n).symm) (ξ₂ s ω)
    have hu₁₀ := hξ₁.embed_hilbert (le_of_eq (picardPartition_zero hαβ.le n).symm) hp0
    have hu₂₀ := hξ₂.embed_hilbert (le_of_eq (picardPartition_zero hαβ.le n).symm) hp0
    let M : ℝ := processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p
    let C_step : ℝ := picardLipConst p (max Lf LB) T *
      ((n : ℝ) / ((β : ℝ) - (α : ℝ))) ^ (p / q)
    have hdiff_ba : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
    have hC_step_nonneg : 0 ≤ C_step :=
      mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) (Real.rpow_nonneg (by positivity) _)
    let g : ℕ → ℝ → ℝ := fun k s ↦
      if hk : k ≤ n then
        ∫ ω, ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀
            ⟨k, Nat.lt_succ_of_le hk⟩ s.toNNReal ω -
          picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
            ⟨k, Nat.lt_succ_of_le hk⟩ s.toNNReal ω‖ ^ p ∂P
      else 0
    have hg0 : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), g 0 s ≤ M := by
      intro s hs
      have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp only [g, Nat.zero_le, ↓reduceDIte]
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 from rfl,
        picardChainIter_zero, picardChainIter_zero]
      dsimp only [u₁₀, u₂₀]
      simp_rw [← map_sub, norm_embed_eq_of_eq X (picardPartition_zero hαβ.le n).symm]
      exact integral_norm_rpow_le_processNorm_rpow hp0 hdiff_mem hs_nn
    have hg_step : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ),
        IntegrableOn (g k) (Set.Icc 0 s) ∧ g (k + 1) s ≤ C_step * ∫ r in Set.Icc 0 s, g k r := by
      intro k s hs
      have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      by_cases hk : k + 1 ≤ n
      · have hk0 : k ≤ n := Nat.le_of_succ_le hk
        let k_fin : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
        have hmem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀' hu₁₀
          k_fin.castSucc
        have hmem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀' hu₂₀
          k_fin.castSucc
        have hdiff_k := hmem₁.sub hp1 hmem₂
        have hint : IntegrableOn (g k) (Set.Icc 0 s) := by
          have heq_g : g k = fun r : ℝ ↦
              ∫ ω, ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc r.toNNReal ω -
                picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
                  k_fin.castSucc r.toNNReal ω‖ ^ p ∂P := by
            ext r; simp [g, hk0, k_fin]
          rw [heq_g]
          have hdiff_k' := hdiff_k
          rw [isInProcessSpace_def] at hdiff_k'
          have hprog_p : IsStronglyProgressiveOn ℱ T (fun r ω ↦
              ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc r ω -
                picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀ k_fin.castSucc r ω‖ ^ p) := by
            intro r hr
            exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
              (hdiff_k'.1 r hr)
          have hprod : StronglyMeasurable
              (Function.uncurry fun ω (r : ℝ) ↦
                (Set.Icc (0 : ℝ) T).indicator (fun r ↦
                  ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc r.toNNReal ω -
                    picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
                      k_fin.castSucc r.toNNReal ω‖ ^ p) r) :=
            hprog_p.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
          have hsub_s : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) T :=
            Set.Icc_subset_Icc_right hs.2
          refine (integrableOn_const (C := processNorm P T p (fun r ω ↦
              picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc r ω -
                picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀ k_fin.castSucc r ω) ^ p)
            (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
          · exact ((hprod.integral_prod_left (μ := P)).aestronglyMeasurable.mono_measure
              Measure.restrict_le_self).congr
              ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
                dsimp only [Function.uncurry_apply_pair]
                rw [integral_congr_ae (Eventually.of_forall fun ω ↦
                  Set.indicator_of_mem (hsub_s hr) _)])
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
            have hr_nn : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub_s hr).2
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
            exact integral_norm_rpow_le_processNorm_rpow hp0 hdiff_k hr_nn
        refine ⟨hint, ?_⟩
        have hstep_gap : ((ψ k_fin.succ : Set.Icc a b) : ℝ) -
            ((ψ k_fin.castSucc : Set.Icc a b) : ℝ) = ((β : ℝ) - (α : ℝ)) / (n : ℝ) :=
          picardPartition_step hαβ.le hn_pos k_fin
        have hconst_eq :
            picardLipConst p (max Lf LB) T /
              (((ψ k_fin.succ : Set.Icc a b) : ℝ) -
                ((ψ k_fin.castSucc : Set.Icc a b) : ℝ)) ^ (p / q) = C_step := by
          rw [hstep_gap]
          dsimp only [C_step]
          rw [Real.div_rpow hdiff_ba.le hn_real_pos.le, div_div_eq_mul_div, mul_div_assoc,
            ← Real.div_rpow hn_real_pos.le hdiff_ba.le]
        have heq_gk : ∀ r ∈ Set.Icc (0 : ℝ) s.toNNReal,
            (∫ ω, ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc r.toNNReal ω -
              picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
                k_fin.castSucc r.toNNReal ω‖ ^ p ∂P) = g k r := by
          intro r _; simp [g, hk0, k_fin]
        have hs_coe : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
        have hest := picardMap_integral_sub_norm_rpow_le hW e T hp hf hB u₀
          (hα₀'.trans (hψ.monotone (Fin.zero_le k_fin.succ)))
          (hψ Fin.castSucc_lt_succ) hmem₁ hmem₂ hs_nn
        have hg_succ : g (k + 1) s =
            ∫ ω, ‖picardMap ℱ P W e T f B u₀
              (hα₀'.trans (hψ.monotone (Fin.zero_le k_fin.succ)))
              (hψ Fin.castSucc_lt_succ)
              (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin.castSucc) s.toNNReal ω -
              picardMap ℱ P W e T f B u₀
              (hα₀'.trans (hψ.monotone (Fin.zero_le k_fin.succ)))
              (hψ Fin.castSucc_lt_succ)
              (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀ k_fin.castSucc)
                s.toNNReal ω‖ ^ p ∂P := by
          simp only [g, hk, ↓reduceDIte, k_fin, Fin.succ_mk, picardChainIter]
          rfl
        rw [hg_succ]
        refine hest.trans_eq ?_
        rw [hconst_eq, hs_coe]
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
        rw [← hs_coe] at hr
        exact heq_gk r hr
      · have hg_k1 : g (k + 1) s = 0 := by simp [g, hk]
        rw [hg_k1]
        by_cases hk0 : k ≤ n
        · let k_fin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk0⟩
          have hmem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀' hu₁₀ k_fin
          have hmem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀' hu₂₀ k_fin
          have hdiff_k := hmem₁.sub hp1 hmem₂
          have hint : IntegrableOn (g k) (Set.Icc 0 s) := by
            have heq_g : g k = fun r : ℝ ↦
                ∫ ω, ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin r.toNNReal ω -
                  picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
                    k_fin r.toNNReal ω‖ ^ p ∂P := by
              ext r; simp [g, hk0, k_fin]
            rw [heq_g]
            have hdiff_k' := hdiff_k; rw [isInProcessSpace_def] at hdiff_k'
            have hprog_p : IsStronglyProgressiveOn ℱ T (fun r ω ↦
                ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin r ω -
                  picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀ k_fin r ω‖ ^ p) := by
              intro r hr
              exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
                (hdiff_k'.1 r hr)
            have hprod : StronglyMeasurable
                (Function.uncurry fun ω (r : ℝ) ↦
                  (Set.Icc (0 : ℝ) T).indicator (fun r ↦
                    ‖picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin r.toNNReal ω -
                      picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀
                        k_fin r.toNNReal ω‖ ^ p) r) :=
              hprog_p.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
            have hsub_s : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right hs.2
            refine (integrableOn_const (C := processNorm P T p (fun r ω ↦
                picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₁₀ k_fin r ω -
                  picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀' u₂₀ k_fin r ω) ^ p)
              (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
            · exact ((hprod.integral_prod_left (μ := P)).aestronglyMeasurable.mono_measure
                Measure.restrict_le_self).congr
                ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
                  dsimp only [Function.uncurry_apply_pair]
                  rw [integral_congr_ae (Eventually.of_forall fun ω ↦
                    Set.indicator_of_mem (hsub_s hr) _)])
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
              have hr_nn : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub_s hr).2
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
              exact integral_norm_rpow_le_processNorm_rpow hp0 hdiff_k hr_nn
          refine ⟨hint, mul_nonneg hC_step_nonneg (integral_nonneg fun r ↦ ?_)⟩
          simp only [g, hk0, ↓reduceDIte]
          exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
        · have hg_k : g k = 0 := by ext r; simp only [g, hk0, ↓reduceDIte, Pi.zero_apply]
          rw [hg_k]
          exact ⟨integrableOn_zero, by simp⟩
    have hbound := iteratedIntegral_bound hC_step_nonneg hg0 hg_step n (t : ℝ) ⟨t.2, ht⟩
    have hgn : g n (t : ℝ) =
        ∫ ω, ‖picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₁ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₂ t ω‖ ^ p ∂P := by
      simp only [g, le_rfl, ↓reduceDIte, Real.toNNReal_coe]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [n]
      rw [picardIter_succ_eq, picardIter_succ_eq, ← map_sub,
        norm_embed_eq_of_eq X (picardPartition_last hαβ.le hn_pos)]
      rfl
    rw [hgn] at hbound
    refine hbound.trans_eq ?_
    have hpow_rearr : (C_step * (t : ℝ)) ^ n =
        (n : ℝ) ^ ((n : ℝ) * p / q) *
          (picardLipConst p (max Lf LB) T * (t : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n := by
      dsimp only [C_step]
      have h1 : picardLipConst p (max Lf LB) T * ((n : ℝ) / ((β : ℝ) - (α : ℝ))) ^ (p / q) *
          (t : ℝ) = ((n : ℝ) ^ (p / q)) *
          (picardLipConst p (max Lf LB) T * (t : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) := by
        rw [Real.div_rpow hn_real_pos.le hdiff_ba.le]
        ring
      rw [h1, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p / q)) n,
        ← Real.rpow_mul hn_real_pos.le]
      congr 2
      ring
    rw [hpow_rearr]
    ring

/-- Process-norm $Z_{\beta, T}^p$ contraction for `n`-step Picard iterates: for any `n : ℕ`,
`α < β`, and `ξ₁, ξ₂ ∈ Z_{α, T}^p`,
`‖𝒯ⁿ(ξ₁) - 𝒯ⁿ(ξ₂)‖_{Z_β}^p ≤ (n^(n*p/q) / n!) * (L̂(T) * T / (β - α)^(p/q))^n *`
`‖ξ₁ - ξ₂‖_{Z_α}^p`. -/
theorem picardIter_norm_sub_rpow_le
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ α) (hαβ : α < β) (n : ℕ)
    {ξ₁ ξ₂ : ℝ≥0 → Ω → X.space α}
    (hξ₁ : IsInProcessSpace ℱ P T p (X.space α) ξ₁)
    (hξ₂ : IsInProcessSpace ℱ P T p (X.space α) ξ₂) :
    processNorm P T p (fun t ω ↦ picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₁ t ω -
        picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₂ t ω) ^ p ≤
      ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
        (picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n *
        processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have hdiff_ba : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  let R : ℝ := ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
      (picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n *
      processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ (n : ℝ) ^ ((n : ℝ) * p / q) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h2 : 0 ≤ (picardLipConst p (max Lf LB) T * (T : ℝ) /
        ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n :=
      pow_nonneg (div_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2)
        (Real.rpow_nonneg hdiff_ba.le _)) n
    have h3 : 0 ≤ processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p :=
      Real.rpow_nonneg (processNorm_nonneg _ _ _ _) p
    positivity
  have hnorm_le : processNorm P T p (fun t ω ↦ picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₁ t ω -
      picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₂ t ω) ≤ R ^ (1 / p) := by
    refine processNorm_le_of_forall_integral_le P T hp0 (Real.rpow_nonneg hR_nn _) fun t ht ↦ ?_
    rw [← Real.rpow_mul hR_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    refine (picardIter_integral_sub_norm_rpow_le hW e T hp hf hB u₀ hα₀ hαβ n hξ₁ hξ₂
      ht).trans ?_
    have h1 : 0 ≤ (n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ) :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ processNorm P T p (fun s ω ↦ ξ₁ s ω - ξ₂ s ω) ^ p :=
      Real.rpow_nonneg (processNorm_nonneg _ _ _ _) p
    have ht_le : picardLipConst p (max Lf LB) T * (t : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q) ≤
        picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q) := by
      gcongr
      exact picardLipConst_nonneg hp1 hL_nn T.2
    have hpow_le := pow_le_pow_left₀
      (div_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) t.2)
        (Real.rpow_nonneg hdiff_ba.le _))
      ht_le n
    dsimp only [R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1) h2
  calc processNorm P T p (fun t ω ↦ picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₁ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ hαβ n ξ₂ t ω) ^ p
      ≤ (R ^ (1 / p)) ^ p := Real.rpow_le_rpow (processNorm_nonneg _ _ _ _) hnorm_le hp0.le
    _ = R := by rw [← Real.rpow_mul hR_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Consecutive-iterate $p$-th power bound: for any `n : ℕ`, `α_* ≤ α < β`, and
`ξ ∈ Z_{α_*, T}^p`, the consecutive iterates `𝒯ⁿ(ξ)` and `𝒯ⁿ⁺¹(ξ)` in $Z_{\beta, T}^p$ satisfy
`‖𝒯ⁿ(ξ) - 𝒯ⁿ⁺¹(ξ)‖_{Z_β}^p ≤`
`(n^(n*p/q) / n!) * (L̂(T) * T / (β - α)^(p/q))^n * ‖ξ - 𝒯(ξ)‖_{Z_α}^p`. -/
theorem picardIter_norm_sub_succ_rpow_le
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ αStar α β : Set.Icc a b} (u₀ : X.space α₀) (hα₀ : α₀ ≤ αStar)
    (hαStar : αStar < α) (hαβ : α < β) (n : ℕ)
    {ξ : ℝ≥0 → Ω → X.space αStar} (hξ : IsInProcessSpace ℱ P T p (X.space αStar) ξ) :
    processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) (n + 1) ξ t ω) ^ p ≤
      ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
        (picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n *
        processNorm P T p (fun s ω ↦
          X.embed hαStar.le (ξ s ω) -
            picardMap ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαStar ξ s ω) ^ p := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  let ξ₁ : ℝ≥0 → Ω → X.space α := fun s ω ↦ X.embed hαStar.le (ξ s ω)
  let ξ₂ : ℝ≥0 → Ω → X.space α := picardMap ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαStar ξ
  have hξ₁ : IsInProcessSpace ℱ P T p (X.space α) ξ₁ := hξ.embed_hilbert hαStar.le hp0
  have hξ₂ : IsInProcessSpace ℱ P T p (X.space α) ξ₂ :=
    picardMap_mem_processSpace hW e T hp hf hB u₀ (hα₀.trans hαStar.le) hαStar hξ
  have hae1 : ∀ t ≤ T, ∀ᵐ ω ∂P,
      picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω =
        picardIter ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαβ n ξ₁ t ω := by
    intro t ht
    cases n with
    | zero =>
      refine Eventually.of_forall fun ω ↦ ?_
      simp only [picardIter_zero, ξ₁, ← ContinuousLinearMap.comp_apply, X.embed_comp]
    | succ m =>
      let ψ₂ : Fin (m + 2) → Set.Icc a b := picardPartition hαβ.le (m + 1)
      have hψ₂ := picardPartition_strictMono hαβ (Nat.succ_pos m)
      have hle_ψ : ∀ k : Fin (m + 2),
          picardPartition (hαStar.trans hαβ).le (m + 1) k ≤ ψ₂ k := by
        intro k
        rw [Subtype.mk_le_mk]
        simp only [picardPartition]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hden : 0 < ((max (m + 1) 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk_le : (k : ℝ) / ((max (m + 1) 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hden]
          exact_mod_cast (Nat.le_of_lt_succ k.isLt).trans (le_max_left _ _)
        have hα_le : (αStar : ℝ) ≤ (α : ℝ) := hαStar.le
        have h1 : (αStar : ℝ) + (k : ℝ) * ((β : ℝ) - (αStar : ℝ)) /
            ((max (m + 1) 1 : ℕ) : ℝ) =
            (αStar : ℝ) * (1 - (k : ℝ) / ((max (m + 1) 1 : ℕ) : ℝ)) +
              (β : ℝ) * ((k : ℝ) / ((max (m + 1) 1 : ℕ) : ℝ)) := by ring
        have h2 : (α : ℝ) + (k : ℝ) * ((β : ℝ) - (α : ℝ)) / ((max (m + 1) 1 : ℕ) : ℝ) =
            (α : ℝ) * (1 - (k : ℝ) / ((max (m + 1) 1 : ℕ) : ℝ)) +
              (β : ℝ) * ((k : ℝ) / ((max (m + 1) 1 : ℕ) : ℝ)) := by ring
        rw [h1, h2]
        nlinarith
      have hae_ch := picardChainIter_le_embed_ae hW e T hp hf hB u₀
        (picardPartition_strictMono (hαStar.trans hαβ) (Nat.succ_pos m)) hψ₂ hle_ψ
        (hα₀.trans (le_of_eq (picardPartition_zero (hαStar.trans hαβ).le (m + 1)).symm))
        (hξ.embed_hilbert (le_of_eq (picardPartition_zero (hαStar.trans hαβ).le (m + 1)).symm) hp0)
        (hξ₁.embed_hilbert (le_of_eq (picardPartition_zero hαβ.le (m + 1)).symm) hp0)
        (fun s _ ↦ Eventually.of_forall fun ω ↦ by
          simp only [ξ₁, ← ContinuousLinearMap.comp_apply, X.embed_comp]) (Fin.last (m + 1)) ht
      filter_upwards [hae_ch] with ω hω
      have hω' := congrArg (X.embed (le_of_eq (picardPartition_last hαβ.le (Nat.succ_pos m)))) hω
      rw [picardIter_succ_eq, picardIter_succ_eq]
      rw [← ContinuousLinearMap.comp_apply, X.embed_comp] at hω'
      exact hω'
  have hae2 (t : ℝ≥0) (ht : t ≤ T) :=
    picardIter_succ_left_ae hW e T hp hf hB u₀ hα₀ hαStar hαβ n hξ ht
  have hnorm_eq :
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) (n + 1) ξ t ω) =
      processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαβ n ξ₁ t ω -
          picardIter ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαβ n ξ₂ t ω) := by
    refine processNorm_congr_ae fun t ht ↦ ?_
    filter_upwards [hae1 t ht, hae2 t ht] with ω h1 h2
    rw [h1, h2]
  rw [hnorm_eq]
  exact picardIter_norm_sub_rpow_le hW e T hp hf hB u₀ (hα₀.trans hαStar.le) hαβ n hξ₁ hξ₂

/-- Consecutive-iterate $Z_{\beta, T}^p$ norm bound: taking `1 / p`-th powers of
`picardIter_norm_sub_succ_rpow_le` expresses `‖𝒯ⁿ(ξ) - 𝒯ⁿ⁺¹(ξ)‖_{Z_β}` directly via
`ovsyannikovTerm`. -/
theorem picardIter_norm_sub_succ_le
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ αStar α β : Set.Icc a b} (u₀ : X.space α₀) (hα₀ : α₀ ≤ αStar)
    (hαStar : αStar < α) (hαβ : α < β) (n : ℕ)
    {ξ : ℝ≥0 → Ω → X.space αStar} (hξ : IsInProcessSpace ℱ P T p (X.space αStar) ξ) :
    processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) (n + 1) ξ t ω) ≤
      ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - (α : ℝ)) (1 / q) n *
        processNorm P T p (fun s ω ↦
          X.embed hαStar.le (ξ s ω) -
            picardMap ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαStar ξ s ω) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have hdiff_ba : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hpow := picardIter_norm_sub_succ_rpow_le hW e T hp hf hB u₀ hα₀ hαStar hαβ n hξ
  have h1p := Real.rpow_le_rpow
    (Real.rpow_nonneg (processNorm_nonneg _ _ _ _) p) hpow (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (processNorm_nonneg _ _ _ _), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at h1p
  refine h1p.trans_eq ?_
  have hA_nn : 0 ≤ ((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
      (picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _))
      (pow_nonneg (div_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2)
        (Real.rpow_nonneg hdiff_ba.le _)) n)
  rw [Real.mul_rpow hA_nn (Real.rpow_nonneg (processNorm_nonneg _ _ _ _) p),
    ← Real.rpow_mul (processNorm_nonneg _ _ _ _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  congr 1
  rw [ovsyannikovTerm_def]
  have hf1_nn : 0 ≤ (n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _)
  have hf2_base_nn : 0 ≤ picardLipConst p (max Lf LB) T * (T : ℝ) / ((β : ℝ) - (α : ℝ)) ^ (p / q) :=
    div_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2)
      (Real.rpow_nonneg hdiff_ba.le _)
  have hf2_nn : 0 ≤ (picardLipConst p (max Lf LB) T * (T : ℝ) /
      ((β : ℝ) - (α : ℝ)) ^ (p / q)) ^ n :=
    pow_nonneg hf2_base_nn n
  have hLT_nn : 0 ≤ picardLipConst p (max Lf LB) T * (T : ℝ) :=
    mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2
  rw [Real.mul_rpow hf1_nn hf2_nn,
    Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_natCast ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p)) n,
    ← Real.rpow_mul hLT_nn,
    ← Real.rpow_natCast (picardLipConst p (max Lf LB) T * (T : ℝ) /
      ((β : ℝ) - (α : ℝ)) ^ (p / q)) n,
    ← Real.rpow_mul hf2_base_nn,
    Real.div_rpow hLT_nn (Real.rpow_nonneg hdiff_ba.le _),
    ← Real.rpow_mul hdiff_ba.le]
  have he1 : (n : ℝ) * p / q * (1 / p) = 1 / q * (n : ℝ) := by field_simp [hp0.ne']
  have he2 : 1 / p * (n : ℝ) = (n : ℝ) * (1 / p) := by ring
  have he3 : p / q * ((n : ℝ) * (1 / p)) = 1 / q * (n : ℝ) := by field_simp [hp0.ne']
  rw [he1, he2, he3]
  ring

/-- Telescoping `Finset.Ico n m` Cauchy estimate: for any `α_* < α < β`, `ξ ∈ Z_{α_*, T}^p`, and
`n ≤ m`, `‖𝒯ⁿ(ξ) - 𝒯ᵐ(ξ)‖_{Z_β} ≤ ‖ξ - 𝒯(ξ)‖_{Z_α} *`
`∑ k ∈ Finset.Ico n m, ovsyannikovTerm p (L̂(T)T)^(1/p) (β - α) (1/q) k`. -/
theorem picardIter_norm_sub_le_sum
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ αStar α β : Set.Icc a b} (u₀ : X.space α₀) (hα₀ : α₀ ≤ αStar)
    (hαStar : αStar < α) (hαβ : α < β) {n m : ℕ} (hnm : n ≤ m)
    {ξ : ℝ≥0 → Ω → X.space αStar} (hξ : IsInProcessSpace ℱ P T p (X.space αStar) ξ) :
    processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) m ξ t ω) ≤
      processNorm P T p (fun s ω ↦
          X.embed hαStar.le (ξ s ω) -
            picardMap ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαStar ξ s ω) *
        ∑ k ∈ Finset.Ico n m,
          ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
            ((β : ℝ) - (α : ℝ)) (1 / q) k := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  induction m, hnm using Nat.le_induction with
  | base =>
    simp only [sub_self, Finset.Ico_self, Finset.sum_empty, mul_zero]
    exact (processNorm_zero P T hp0).le
  | succ k hnk ih =>
    have hsplit : (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) (k + 1) ξ t ω) =
        fun t ω ↦
          (picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
            picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) k ξ t ω) +
          (picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) k ξ t ω -
            picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) (k + 1) ξ t ω) := by
      ext t ω; abel
    rw [hsplit]
    have htri := processNorm_add_le hp1
      ((picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ (hαStar.trans hαβ) n hξ).sub hp1
        (picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ (hαStar.trans hαβ) k hξ))
      ((picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ (hαStar.trans hαβ) k hξ).sub hp1
        (picardIter_mem_processSpace hW e T hp hf hB u₀ hα₀ (hαStar.trans hαβ) (k + 1) hξ))
    have hstep := picardIter_norm_sub_succ_le hW e T hp hf hB u₀ hα₀ hαStar hαβ k hξ
    rw [Finset.sum_Ico_succ_top hnk, mul_add]
    linarith

/-- Telescoping `Finset.Icc n m` Cauchy estimate for iterates `𝒯ⁿ(ξ)` and `𝒯ᵐ(ξ)` in
$Z_{\beta, T}^p$. -/
theorem picardIter_norm_sub_le_sum_Icc
    [TopologicalSpace.SeparableSpace ℋ]
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ αStar α β : Set.Icc a b} (u₀ : X.space α₀) (hα₀ : α₀ ≤ αStar)
    (hαStar : αStar < α) (hαβ : α < β) {n m : ℕ} (hnm : n ≤ m)
    {ξ : ℝ≥0 → Ω → X.space αStar} (hξ : IsInProcessSpace ℱ P T p (X.space αStar) ξ) :
    processNorm P T p (fun t ω ↦
        picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) n ξ t ω -
          picardIter ℱ P W e T f B u₀ hα₀ (hαStar.trans hαβ) m ξ t ω) ≤
      processNorm P T p (fun s ω ↦
          X.embed hαStar.le (ξ s ω) -
            picardMap ℱ P W e T f B u₀ (hα₀.trans hαStar.le) hαStar ξ s ω) *
        ∑ k ∈ Finset.Icc n m,
          ovsyannikovTerm p ((picardLipConst p (max Lf LB) T * (T : ℝ)) ^ (1 / p))
            ((β : ℝ) - (α : ℝ)) (1 / q) k := by
  have hp1 : 1 ≤ p := by linarith
  have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
  have hdiff_ba : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  refine (picardIter_norm_sub_le_sum hW e T hp hf hB u₀ hα₀ hαStar hαβ hnm hξ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (processNorm_nonneg _ _ _ _)
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun k _ _ ↦ ?_
  exact ovsyannikovTerm_nonneg
    (Real.rpow_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hL_nn T.2) T.2) _) hdiff_ba k

end PicardIteration

end Papers.arxiv_2107_11875

end
