module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03497.Defs

/-!
# Level-Set Sandwich Inclusions and Bilinear Error Covers

This module formalizes the level-set sandwich inclusions (`eq222` and `eq33`) and the bilinear
error-set decompositions (`eq34`, `eq35`, `eq36`) for `strongMaximal`, `centeredStrongMaximal`,
and `multilinearStrongMaximal` from Qin–Wu–Xue (`arXiv:2104.03497`, v1,
`QWX-210408-2.tex`:264–271, 528–598) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_03497

open MeasureTheory Set
open scoped ENNReal

private lemma enorm_le_add_three {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : |a| ≤ b + c + d) : ‖a‖ₑ ≤ ‖b + c + d‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (abs_of_nonneg (by linarith)).symm)

private lemma op_le_add_three {n : ℕ} (M : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ≥0∞)
    (hmono : ∀ {u v : (Fin n → ℝ) → ℝ}, (∀ᵐ y ∂volume, ‖u y‖ₑ ≤ ‖v y‖ₑ) → ∀ x, M u x ≤ M v x)
    (hadd : ∀ {u v : (Fin n → ℝ) → ℝ}, AEMeasurable (fun y ↦ ‖u y‖ₑ) volume →
      ∀ x, M (u + v) x ≤ M u x + M v x)
    {u g₁ g₂ g₃ : (Fin n → ℝ) → ℝ} (hg₁_nn : ∀ y, 0 ≤ g₁ y) (hg₂_nn : ∀ y, 0 ≤ g₂ y)
    (hg₃_nn : ∀ y, 0 ≤ g₃ y) (hg₁_m : AEStronglyMeasurable g₁ volume)
    (hg₂_m : AEStronglyMeasurable g₂ volume) (hbound : ∀ y, |u y| ≤ g₁ y + g₂ y + g₃ y)
    (x : Fin n → ℝ) : M u x ≤ M g₁ x + M g₂ x + M g₃ x :=
  (hmono (.of_forall fun y ↦
      enorm_le_add_three (hg₁_nn y) (hg₂_nn y) (hg₃_nn y) (hbound y)) x).trans
    ((hadd (hg₁_m.add hg₂_m).aemeasurable.eNorm x).trans
      (add_le_add (hadd hg₁_m.aemeasurable.eNorm x) le_rfl))

private lemma levelSet_sdiff_of_le_add_three {α : Type*} {M₀ M₁ M₃ M₄ : α → ℝ≥0∞}
    (hle : ∀ x, M₁ x ≤ M₀ x + M₃ x + M₄ x) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    {x | ENNReal.ofReal ((1 + 2 * δ) * lam) < M₁ x} \
      ({x | ENNReal.ofReal (δ * lam) < M₃ x} ∪ {x | ENNReal.ofReal (δ * lam) < M₄ x}) ⊆
      {x | ENNReal.ofReal lam < M₀ x} := by
  rintro x ⟨hx1, hx34⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hx34 ⊢
  by_contra h0; push Not at h0
  refine hx1.not_ge ((hle x).trans ((add_le_add (add_le_add h0 hx34.1) hx34.2).trans_eq ?_))
  rw [← ENNReal.ofReal_add hlam (mul_nonneg hδ hlam),
    ← ENNReal.ofReal_add (add_nonneg hlam (mul_nonneg hδ hlam)) (mul_nonneg hδ hlam)]
  congr 1; ring

private lemma levelSet_subset_union_of_le_add_three {α : Type*} {M₀ M₁ M₂ M₃ : α → ℝ≥0∞}
    (hle : ∀ x, M₀ x ≤ M₁ x + M₂ x + M₃ x) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hδ1 : 2 * δ ≤ 1) :
    {x | ENNReal.ofReal lam < M₀ x} ⊆
      {x | ENNReal.ofReal ((1 - 2 * δ) * lam) < M₁ x} ∪
        {x | ENNReal.ofReal (δ * lam) < M₂ x} ∪ {x | ENNReal.ofReal (δ * lam) < M₃ x} := by
  intro x hx0; simp only [Set.mem_union, Set.mem_ofPred_eq] at hx0 ⊢
  by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨h1, h2⟩, h3⟩
  have h1m : 0 ≤ (1 - 2 * δ) * lam := mul_nonneg (by linarith) hlam
  refine hx0.not_ge ((hle x).trans ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_))
  rw [← ENNReal.ofReal_add h1m (mul_nonneg hδ hlam),
    ← ENNReal.ofReal_add (add_nonneg h1m (mul_nonneg hδ hlam)) (mul_nonneg hδ hlam)]
  congr 1; ring

/-- Lower level-set sandwich inclusion (`eq222`) for `strongMaximal`. -/
theorem strongMaximal_levelSet_sdiff_subset {n : ℕ} {f f₁ f₃ f₄ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y) (hf₄_nn : ∀ y, 0 ≤ f₄ y)
    (hf_meas : AEStronglyMeasurable f volume) (hf₃_meas : AEStronglyMeasurable f₃ volume)
    (hlow : ∀ y, f₁ y - f₃ y - f₄ y ≤ |f y|) {lam ε : ℝ} (hlam : 0 < lam) :
    {x | ENNReal.ofReal ((1 + 2 * Real.sqrt ε) * lam) < strongMaximal f₁ x} \
      ({x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₃ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₄ x}) ⊆
      {x | ENNReal.ofReal lam < strongMaximal f x} :=
  levelSet_sdiff_of_le_add_three (fun x ↦ by
    have hcongr : strongMaximal (fun y ↦ |f y|) x = strongMaximal f x :=
      congr_fun (strongMaximal_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs])) x
    exact hcongr ▸ op_le_add_three strongMaximal (fun h ↦ strongMaximal_mono_ae h)
      (fun hm ↦ strongMaximal_add_le hm) (fun y ↦ abs_nonneg (f y)) hf₃_nn hf₄_nn
      hf_meas.norm hf₃_meas (fun y ↦ by rw [abs_of_nonneg (hf₁_nn y)]; linarith [hlow y]) x)
    hlam.le (Real.sqrt_nonneg ε)

/-- Upper level-set sandwich inclusion (`eq222`) for `strongMaximal`. -/
theorem strongMaximal_levelSet_subset_union {n : ℕ} {f f₁ f₂ f₃ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₂_nn : ∀ y, 0 ≤ f₂ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y)
    (hf₁_meas : AEStronglyMeasurable f₁ volume) (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hup : ∀ y, |f y| ≤ f₁ y + f₂ y + f₃ y) {lam ε : ℝ} (hlam : 0 < lam)
    (hε1 : 2 * Real.sqrt ε < 1) :
    {x | ENNReal.ofReal lam < strongMaximal f x} ⊆
      {x | ENNReal.ofReal ((1 - 2 * Real.sqrt ε) * lam) < strongMaximal f₁ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₂ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < strongMaximal f₃ x} :=
  levelSet_subset_union_of_le_add_three (op_le_add_three strongMaximal
    (fun h ↦ strongMaximal_mono_ae h) (fun hm ↦ strongMaximal_add_le hm)
    hf₁_nn hf₂_nn hf₃_nn hf₁_meas hf₂_meas hup) hlam.le (Real.sqrt_nonneg ε) hε1.le

/-- Lower level-set sandwich inclusion (`eq222`) for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_levelSet_sdiff_subset {n : ℕ} {f f₁ f₃ f₄ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y) (hf₄_nn : ∀ y, 0 ≤ f₄ y)
    (hf_meas : AEStronglyMeasurable f volume) (hf₃_meas : AEStronglyMeasurable f₃ volume)
    (hlow : ∀ y, f₁ y - f₃ y - f₄ y ≤ |f y|) {lam ε : ℝ} (hlam : 0 < lam) :
    {x | ENNReal.ofReal ((1 + 2 * Real.sqrt ε) * lam) < centeredStrongMaximal f₁ x} \
      ({x | ENNReal.ofReal (Real.sqrt ε * lam) < centeredStrongMaximal f₃ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < centeredStrongMaximal f₄ x}) ⊆
      {x | ENNReal.ofReal lam < centeredStrongMaximal f x} :=
  levelSet_sdiff_of_le_add_three (fun x ↦ by
    have hcongr : centeredStrongMaximal (fun y ↦ |f y|) x = centeredStrongMaximal f x :=
      congr_fun (centeredStrongMaximal_congr_ae (.of_forall fun y ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs])) x
    exact hcongr ▸ op_le_add_three centeredStrongMaximal (fun h ↦ centeredStrongMaximal_mono_ae h)
      (fun hm ↦ centeredStrongMaximal_add_le hm) (fun y ↦ abs_nonneg (f y)) hf₃_nn hf₄_nn
      hf_meas.norm hf₃_meas (fun y ↦ by rw [abs_of_nonneg (hf₁_nn y)]; linarith [hlow y]) x)
    hlam.le (Real.sqrt_nonneg ε)

/-- Upper level-set sandwich inclusion (`eq222`) for `centeredStrongMaximal`. -/
theorem centeredStrongMaximal_levelSet_subset_union {n : ℕ} {f f₁ f₂ f₃ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₂_nn : ∀ y, 0 ≤ f₂ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y)
    (hf₁_meas : AEStronglyMeasurable f₁ volume) (hf₂_meas : AEStronglyMeasurable f₂ volume)
    (hup : ∀ y, |f y| ≤ f₁ y + f₂ y + f₃ y) {lam ε : ℝ} (hlam : 0 < lam)
    (hε1 : 2 * Real.sqrt ε < 1) :
    {x | ENNReal.ofReal lam < centeredStrongMaximal f x} ⊆
      {x | ENNReal.ofReal ((1 - 2 * Real.sqrt ε) * lam) < centeredStrongMaximal f₁ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < centeredStrongMaximal f₂ x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam) < centeredStrongMaximal f₃ x} :=
  levelSet_subset_union_of_le_add_three (op_le_add_three centeredStrongMaximal
    (fun h ↦ centeredStrongMaximal_mono_ae h) (fun hm ↦ centeredStrongMaximal_add_le hm)
    hf₁_nn hf₂_nn hf₃_nn hf₁_meas hf₂_meas hup) hlam.le (Real.sqrt_nonneg ε) hε1.le

private lemma multilinear_two_le_expand {n : ℕ} {u v a₁ a₂ a₃ b₁ b₂ b₃ : (Fin n → ℝ) → ℝ}
    (ha₁_nn : ∀ y, 0 ≤ a₁ y) (ha₂_nn : ∀ y, 0 ≤ a₂ y) (ha₃_nn : ∀ y, 0 ≤ a₃ y)
    (hb₁_nn : ∀ y, 0 ≤ b₁ y) (hb₂_nn : ∀ y, 0 ≤ b₂ y) (hb₃_nn : ∀ y, 0 ≤ b₃ y)
    (ha₁_m : AEStronglyMeasurable a₁ volume) (ha₂_m : AEStronglyMeasurable a₂ volume)
    (hb₁_m : AEStronglyMeasurable b₁ volume) (hb₂_m : AEStronglyMeasurable b₂ volume)
    (hu : ∀ y, |u y| ≤ a₁ y + a₂ y + a₃ y) (hv : ∀ y, |v y| ≤ b₁ y + b₂ y + b₃ y)
    (x : Fin n → ℝ) :
    multilinearStrongMaximal ![u, v] x ≤ multilinearStrongMaximal ![a₁, b₁] x +
      (multilinearStrongMaximal ![a₁, b₂] x + multilinearStrongMaximal ![a₁, b₃] x +
        multilinearStrongMaximal ![a₂, b₁] x + multilinearStrongMaximal ![a₃, b₁] x) +
      (multilinearStrongMaximal ![a₂, b₂] x + multilinearStrongMaximal ![a₂, b₃] x +
        multilinearStrongMaximal ![a₃, b₂] x + multilinearStrongMaximal ![a₃, b₃] x) := by
  have hadd0 {p₁ p₂ q : (Fin n → ℝ) → ℝ} (hp : AEStronglyMeasurable p₁ volume) :
      multilinearStrongMaximal ![p₁ + p₂, q] x ≤
        multilinearStrongMaximal ![p₁, q] x + multilinearStrongMaximal ![p₂, q] x := by
    have h0 : ∀ g, Function.update ![p₁, q] 0 g = ![g, q] := fun g ↦ by ext i; fin_cases i <;> rfl
    simpa [h0] using multilinearStrongMaximal_add_le_of_update ![p₁, q] 0 hp.aemeasurable.eNorm x
  have hadd1 {p q₁ q₂ : (Fin n → ℝ) → ℝ} (hq : AEStronglyMeasurable q₁ volume) :
      multilinearStrongMaximal ![p, q₁ + q₂] x ≤
        multilinearStrongMaximal ![p, q₁] x + multilinearStrongMaximal ![p, q₂] x := by
    have h1 : ∀ g, Function.update ![p, q₁] 1 g = ![p, g] := fun g ↦ by ext i; fin_cases i <;> rfl
    simpa [h1] using multilinearStrongMaximal_add_le_of_update ![p, q₁] 1 hq.aemeasurable.eNorm x
  have hmono : multilinearStrongMaximal ![u, v] x ≤
      multilinearStrongMaximal ![a₁ + a₂ + a₃, b₁ + b₂ + b₃] x :=
    multilinearStrongMaximal_mono_ae (fun j ↦ .of_forall fun y ↦ by
      fin_cases j
      · exact enorm_le_add_three (ha₁_nn y) (ha₂_nn y) (ha₃_nn y) (hu y)
      · exact enorm_le_add_three (hb₁_nn y) (hb₂_nn y) (hb₃_nn y) (hv y)) x
  have hrow (c : (Fin n → ℝ) → ℝ) : multilinearStrongMaximal ![c, b₁ + b₂ + b₃] x ≤
      multilinearStrongMaximal ![c, b₁] x + multilinearStrongMaximal ![c, b₂] x +
        multilinearStrongMaximal ![c, b₃] x :=
    (hadd1 (hb₁_m.add hb₂_m)).trans (add_le_add (hadd1 hb₁_m) le_rfl)
  have hsplit := hmono.trans ((hadd0 (ha₁_m.add ha₂_m)).trans (add_le_add (hadd0 ha₁_m) le_rfl))
  exact (hsplit.trans (add_le_add (add_le_add (hrow a₁) (hrow a₂)) (hrow a₃))).trans_eq (by ring)

/-- Lower bilinear level-set sandwich inclusion (`eq33`). -/
theorem bilinearStrongMaximal_levelSet_sdiff_subset {n : ℕ}
    {f f₁ f₃ f₄ g g₁ g₃ g₄ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y) (hf₄_nn : ∀ y, 0 ≤ f₄ y)
    (hg₁_nn : ∀ y, 0 ≤ g₁ y) (hg₃_nn : ∀ y, 0 ≤ g₃ y) (hg₄_nn : ∀ y, 0 ≤ g₄ y)
    (hf_m : AEStronglyMeasurable f volume) (hf₃_m : AEStronglyMeasurable f₃ volume)
    (hg_m : AEStronglyMeasurable g volume) (hg₃_m : AEStronglyMeasurable g₃ volume)
    (hf_low : ∀ y, f₁ y - f₃ y - f₄ y ≤ |f y|) (hg_low : ∀ y, g₁ y - g₃ y - g₄ y ≤ |g y|)
    (lam ε : ℝ) :
    {x | ENNReal.ofReal ((1 + 2 * Real.sqrt ε) * lam ^ 2) <
        multilinearStrongMaximal ![f₁, g₁] x} \
      ({x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f, g₃] x + multilinearStrongMaximal ![f, g₄] x +
            multilinearStrongMaximal ![f₃, g] x + multilinearStrongMaximal ![f₄, g] x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₃, g₃] x + multilinearStrongMaximal ![f₃, g₄] x +
            multilinearStrongMaximal ![f₄, g₃] x + multilinearStrongMaximal ![f₄, g₄] x}) ⊆
      {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x} := by
  refine levelSet_sdiff_of_le_add_three (fun x ↦ ?_) (sq_nonneg lam) (Real.sqrt_nonneg ε)
  have hexp := multilinear_two_le_expand (fun y ↦ abs_nonneg (f y)) hf₃_nn hf₄_nn
    (fun y ↦ abs_nonneg (g y)) hg₃_nn hg₄_nn hf_m.norm hf₃_m hg_m.norm hg₃_m
    (fun y ↦ by rw [abs_of_nonneg (hf₁_nn y)]; linarith [hf_low y])
    (fun y ↦ by rw [abs_of_nonneg (hg₁_nn y)]; linarith [hg_low y]) x
  have h1 (u v : (Fin n → ℝ) → ℝ) :
      multilinearStrongMaximal ![fun y ↦ |u y|, v] x = multilinearStrongMaximal ![u, v] x :=
    congr_fun (multilinearStrongMaximal_congr_ae fun j ↦ .of_forall fun y ↦ by
      fin_cases j
      · dsimp; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      · rfl) x
  have h2 (u v : (Fin n → ℝ) → ℝ) :
      multilinearStrongMaximal ![u, fun y ↦ |v y|] x = multilinearStrongMaximal ![u, v] x :=
    congr_fun (multilinearStrongMaximal_congr_ae fun j ↦ .of_forall fun y ↦ by
      fin_cases j
      · rfl
      · dsimp; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]) x
  simpa [h1, h2] using hexp

/-- Upper bilinear level-set sandwich inclusion (`eq33`). -/
theorem bilinearStrongMaximal_levelSet_subset_union {n : ℕ}
    {f f₁ f₂ f₃ g g₁ g₂ g₃ : (Fin n → ℝ) → ℝ}
    (hf₁_nn : ∀ y, 0 ≤ f₁ y) (hf₂_nn : ∀ y, 0 ≤ f₂ y) (hf₃_nn : ∀ y, 0 ≤ f₃ y)
    (hg₁_nn : ∀ y, 0 ≤ g₁ y) (hg₂_nn : ∀ y, 0 ≤ g₂ y) (hg₃_nn : ∀ y, 0 ≤ g₃ y)
    (hf₁_m : AEStronglyMeasurable f₁ volume) (hf₂_m : AEStronglyMeasurable f₂ volume)
    (hg₁_m : AEStronglyMeasurable g₁ volume) (hg₂_m : AEStronglyMeasurable g₂ volume)
    (hf_up : ∀ y, |f y| ≤ f₁ y + f₂ y + f₃ y) (hg_up : ∀ y, |g y| ≤ g₁ y + g₂ y + g₃ y)
    {lam ε : ℝ} (hε1 : 2 * Real.sqrt ε < 1) :
    {x | ENNReal.ofReal (lam ^ 2) < multilinearStrongMaximal ![f, g] x} ⊆
      {x | ENNReal.ofReal ((1 - 2 * Real.sqrt ε) * lam ^ 2) <
          multilinearStrongMaximal ![f₁, g₁] x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₁, g₂] x + multilinearStrongMaximal ![f₁, g₃] x +
            multilinearStrongMaximal ![f₂, g₁] x + multilinearStrongMaximal ![f₃, g₁] x} ∪
        {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
          multilinearStrongMaximal ![f₂, g₂] x + multilinearStrongMaximal ![f₂, g₃] x +
            multilinearStrongMaximal ![f₃, g₂] x + multilinearStrongMaximal ![f₃, g₃] x} :=
  levelSet_subset_union_of_le_add_three
    (multilinear_two_le_expand hf₁_nn hf₂_nn hf₃_nn hg₁_nn hg₂_nn hg₃_nn
      hf₁_m hf₂_m hg₁_m hg₂_m hf_up hg_up)
    (sq_nonneg lam) (Real.sqrt_nonneg ε) hε1.le

private lemma ofReal_lt_four_sum {a₁ a₂ a₃ a₄ : ℝ≥0∞} {t : ℝ}
    (h : ENNReal.ofReal t < a₁ + a₂ + a₃ + a₄) :
    ENNReal.ofReal (t / 4) < a₁ ∨ ENNReal.ofReal (t / 4) < a₂ ∨
      ENNReal.ofReal (t / 4) < a₃ ∨ ENNReal.ofReal (t / 4) < a₄ := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩
  refine h.not_ge ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_)
  rcases le_or_gt t 0 with ht0 | ht0
  · simp [ENNReal.ofReal_of_nonpos (by linarith : t / 4 ≤ 0)]
  · have ht4 : 0 ≤ t / 4 := by positivity
    rw [← ENNReal.ofReal_add ht4 ht4, ← ENNReal.ofReal_add (by positivity) ht4,
      ← ENNReal.ofReal_add (by positivity) ht4]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma bilinear_lt_mul_split {n : ℕ} {u v : (Fin n → ℝ) → ℝ} {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a * b = t) {x : Fin n → ℝ}
    (h : ENNReal.ofReal t < multilinearStrongMaximal ![u, v] x) :
    ENNReal.ofReal a < strongMaximal u x ∨ ENNReal.ofReal b < strongMaximal v x := by
  by_contra hnot; push Not at hnot
  refine h.not_ge ((multilinearStrongMaximal_two_le_mul u v x).trans ?_)
  rw [← hab, ENNReal.ofReal_mul ha]; exact mul_le_mul' hnot.1 hnot.2

/-- Union cover for pure bilinear error terms (`eq34` analogue). -/
theorem bilinearStrongMaximal_error_sq_subset {n : ℕ} {u₁ u₂ v₁ v₂ : (Fin n → ℝ) → ℝ}
    {lam ε : ℝ} (hlam : 0 ≤ lam) :
    {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![u₁, v₁] x + multilinearStrongMaximal ![u₁, v₂] x +
          multilinearStrongMaximal ![u₂, v₁] x + multilinearStrongMaximal ![u₂, v₂] x} ⊆
      {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * lam / 2) < strongMaximal u₁ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * lam / 2) < strongMaximal u₂ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * lam / 2) < strongMaximal v₁ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * lam / 2) < strongMaximal v₂ x} := by
  intro x hx; have hq : 0 ≤ Real.sqrt (Real.sqrt ε) * lam / 2 := by positivity
  have hsq : (Real.sqrt (Real.sqrt ε) * lam / 2) * (Real.sqrt (Real.sqrt ε) * lam / 2) =
      Real.sqrt ε * lam ^ 2 / 4 := by
    calc _ = (Real.sqrt (Real.sqrt ε) * Real.sqrt (Real.sqrt ε)) * lam ^ 2 / 4 := by ring
      _ = Real.sqrt ε * lam ^ 2 / 4 := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg ε)]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  rcases ofReal_lt_four_sum hx with h | h | h | h <;>
    rcases bilinear_lt_mul_split hq hsq h with hL | hR <;> tauto

/-- Union cover for cross bilinear error terms (`eq35` and `eq36`). -/
theorem bilinearStrongMaximal_error_cross_subset {n : ℕ}
    {u v u₂ u₃ v₂ v₃ : (Fin n → ℝ) → ℝ} {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) :
    {x | ENNReal.ofReal (Real.sqrt ε * lam ^ 2) <
        multilinearStrongMaximal ![u, v₂] x + multilinearStrongMaximal ![u, v₃] x +
          multilinearStrongMaximal ![u₂, v] x + multilinearStrongMaximal ![u₃, v] x} ⊆
      {x | ENNReal.ofReal (lam / (2 * Real.sqrt (Real.sqrt ε))) < strongMaximal u x} ∪
        {x | ENNReal.ofReal (lam / (2 * Real.sqrt (Real.sqrt ε))) < strongMaximal v x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2) <
            strongMaximal v₂ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2) <
            strongMaximal v₃ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2) <
            strongMaximal u₂ x} ∪
        {x | ENNReal.ofReal (Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2) <
            strongMaximal u₃ x} := by
  intro x hx; have hε4 : 0 < Real.sqrt (Real.sqrt ε) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε)
  have hA : 0 ≤ lam / (2 * Real.sqrt (Real.sqrt ε)) := by positivity
  have hB : 0 ≤ Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2 := by positivity
  have hprod : (lam / (2 * Real.sqrt (Real.sqrt ε))) *
      (Real.sqrt (Real.sqrt ε) * Real.sqrt ε * lam / 2) = Real.sqrt ε * lam ^ 2 / 4 := by
    have hne : Real.sqrt (Real.sqrt ε) ≠ 0 := hε4.ne'; field_simp; norm_num
  have hprod2 := (mul_comm _ _).trans hprod
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  rcases ofReal_lt_four_sum hx with h | h | h | h
  · rcases bilinear_lt_mul_split hA hprod h with hL | hR <;> tauto
  · rcases bilinear_lt_mul_split hA hprod h with hL | hR <;> tauto
  · rcases bilinear_lt_mul_split hB hprod2 h with hL | hR <;> tauto
  · rcases bilinear_lt_mul_split hB hprod2 h with hL | hR <;> tauto

end Papers.arxiv_2104_03497
