module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.GameRestriction

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variance-to-Restricted-Dynamic Game Reduction

Formalizes the generic variance-to-restricted-dynamic reduction from Subsection 3.2
(`classRestrictedDynamicWins_of_classVarianceWins`): lifts a `ClassVarianceWins 𝓜 a Δ m` winning
strategy to a `ClassRestrictedDynamicWins 𝓜 a δ n` strategy by recursively nesting `m`-bit
variance subgames to depth `l` (`n = m * l`), using exact leaf catching and `1 + δ` uniform bounds
to transfer subgame variance to full-block variance and contradict
`sum_strIntegral_condVarVec_stringsOfLength_mul_le`.

## Main declarations

- `Papers.arxiv_2112_14416.classRestrictedDynamicWins_of_classVarianceWins`

## Source correspondence

Corresponds to `partialsided5.tex`, Claim `\label{singclaim966}`
(lines 318–474).
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 1. Measure, Supermartingale, Game-Enumeration, and Variance Transfer Helpers -/

private lemma two_pow_mul_inv' (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma vecL1Norm_le_of_le' {k : ℕ} {u v : Fin k → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hle : ∀ j, u j ≤ v j) : vecL1Norm u ≤ vecL1Norm v := by
  rw [vecL1Norm_eq_sum_of_nonneg hu, vecL1Norm_eq_sum_of_nonneg fun j ↦ (hu j).trans (hle j)]
  exact Finset.sum_le_sum fun j _ ↦ hle j

private lemma dedup_length_eq_card' (A : List (List Bool)) : A.dedup.length = A.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]; congr 1; ext x; simp

private lemma mem_playedStrings_append_singleton {k : ℕ} {h : GameHistory k} {σ : List Bool}
    {M : Fin k → List Bool → ℝ} {x : List Bool} :
    x ∈ playedStrings (h ++ [(σ, M)]) ↔ x ∈ playedStrings h ∨ x = σ := by simp

private lemma append_le_last' {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j)) {h₁ h₂ : GameHistory k}
    (hmem : ∀ j, (h₁ ++ h₂).map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hne₁ : h₁ ≠ []) (hne₁₂ : h₁ ++ h₂ ≠ []) (j : Fin k) (τ : List Bool) :
    (h₁.getLast hne₁).2 j τ ≤ ((h₁ ++ h₂).getLast hne₁₂).2 j τ := by
  have hpos := List.length_pos_of_ne_nil hne₁
  have hle := ((hnd j).isNondecreasingList (hmem j)).le_getLast (i := h₁.length - 1)
    (mt List.map_eq_nil_iff.mp hne₁₂) (by rw [List.length_map, List.length_append]; omega) τ
  rw [List.getElem_map, List.getElem_append_left (by omega), List.getLast_map] at hle
  rwa [List.getLast_eq_getElem hne₁]

private lemma canWinFrom_bind_enum {k : ℕ} {Allowed : List (List Bool) → List Bool → Prop}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond : GameHistory k → Prop} {CostOK : List (List Bool) → Prop}
    {α : Type*} {P : α → Prop} {Inv : List α → GameHistory k → Prop}
    (hStep : ∀ (x : α) (done : List α) (h_c : GameHistory k), P x → Inv done h_c → x ∉ done →
      CanWinFrom Allowed ValidMove (fun h' ↦ WinCond h' ∨ Inv (x :: done) h') CostOK h_c)
    {xs done : List α} (hnd : xs.Nodup) (hP : ∀ x ∈ xs, P x) (hdj : ∀ x ∈ xs, x ∉ done)
    {h_c : GameHistory k} (hInv : Inv done h_c)
    (hEnd : ∀ h_end, Inv (xs.reverse ++ done) h_end →
      CanWinFrom Allowed ValidMove WinCond CostOK h_end) :
    CanWinFrom Allowed ValidMove WinCond CostOK h_c := by
  induction xs generalizing done h_c with
  | nil => exact hEnd h_c (by simpa using hInv)
  | cons x rest ih =>
    refine canWinFrom_bind (hStep x done h_c (hP x List.mem_cons_self) hInv
      (hdj x List.mem_cons_self)) fun h' hw' hcost' ↦ ?_
    rcases hw' with hw | hInv'
    · exact CanWinFrom.win hw hcost'
    · have hnd' := List.nodup_cons.mp hnd
      refine ih hnd'.2 (fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)) (fun y hy hm ↦ ?_) hInv'
        fun h_end he ↦ hEnd h_end (by simpa [List.reverse_cons, List.append_assoc] using he)
      exact (List.mem_cons.mp hm).elim (fun e ↦ hnd'.1 (e ▸ hy)) (hdj y (List.mem_cons_of_mem _ hy))

private lemma supermartingale_sum_block_ge {ι : Type*} [Fintype ι]
    {M : ι → List Bool → ℝ} (hsm : ∀ j, IsSupermartingale (M j)) {ρ : List Bool} {d : ℕ} {c : ℝ}
    (hcov : ∀ v ∈ stringsOfLength d, c ≤ ∑ j : ι, M j (ρ ++ v)) : c ≤ ∑ j : ι, M j ρ := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hsum_le : ∑ v ∈ stringsOfLength d, ∑ j : ι, M j (ρ ++ v) ≤ (2 : ℝ) ^ d * ∑ j : ι, M j ρ := by
    rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
      simpa [List.append_nil] using (isSupermartingale_shift (hsm j) ρ).sum_stringsOfLength_le d
  have hsum_ge : (2 : ℝ) ^ d * c ≤ ∑ v ∈ stringsOfLength d, ∑ j : ι, M j (ρ ++ v) := by
    calc (2 : ℝ) ^ d * c = ∑ _v ∈ stringsOfLength d, c := by
          rw [Finset.sum_const, card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ hcov v hv
  nlinarith

private lemma supermartingale_vecL1Norm_block_ge {k : ℕ}
    {M : Fin k → List Bool → ℝ} (hsm : ∀ j, IsSupermartingale (M j)) {ρ : List Bool} {d : ℕ} {c : ℝ}
    (hcov : ∀ v ∈ stringsOfLength d, c ≤ vecL1Norm (fun j ↦ M j (ρ ++ v))) :
    c ≤ vecL1Norm (fun j ↦ M j ρ) := by
  rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg ρ]
  refine supermartingale_sum_block_ge hsm (d := d) fun v hv ↦ ?_
  simpa [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg (ρ ++ v)] using hcov v hv

private lemma sum_mul_sq_sub_mean_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i * (f i - (∑ j ∈ s, w j * f j) / (∑ k ∈ s, w k)) ^ 2 ≤
      ∑ i ∈ s, w i * (f i - c) ^ 2 := by
  let S := ∑ k ∈ s, w k; let μ := (∑ j ∈ s, w j * f j) / S
  have hsplit : ∀ i ∈ s, w i * (f i - c) ^ 2 =
      w i * (f i - μ) ^ 2 + 2 * (μ - c) * (w i * f i - w i * μ) + w i * (μ - c) ^ 2 :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hzero : ∑ i ∈ s, (w i * f i - w i * μ) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hμS : S * μ = ∑ j ∈ s, w j * f j := mul_div_cancel₀ _ hw
    change (∑ j ∈ s, w j * f j) - S * μ = 0; linarith
  rw [hzero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg hw_nn) (sq_nonneg _))

private lemma strSetMeasure_stringsOfLength (m : ℕ) :
    strSetMeasure (stringsOfLength m : Set (List Bool)) = 1 := by
  rw [strSetMeasure_finset_eq_sum (IsPrefixFree.of_length_eq m fun _ h ↦ mem_stringsOfLength.mp h),
    Finset.sum_congr rfl (fun σ hσ ↦ by rw [mem_stringsOfLength.mp hσ]), Finset.sum_const,
    card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv']

private lemma filter_stringsOfLength_prefix_eq {m r : ℕ} {τ : List Bool} (hτ : τ.length = m * r) :
    (stringsOfLength (m * (r + 1))).filter (fun σ ↦ τ <+: σ) =
      (stringsOfLength m).image (τ ++ ·) := by
  ext σ; simp only [Finset.mem_filter, mem_stringsOfLength, Finset.mem_image]
  refine ⟨fun ⟨hl, ⟨u, hu⟩⟩ ↦ ⟨u, ?_, hu⟩,
    fun ⟨u, hu, h⟩ ↦ h ▸ ⟨by rw [List.length_append, hτ, hu]; ring, List.prefix_append _ _⟩⟩
  rw [← hu, List.length_append, hτ, Nat.mul_add, Nat.mul_one] at hl; omega

private lemma condVarVec_image_append {k : ℕ} (M : Fin k → List Bool → ℝ) (τ : List Bool)
    {B : Finset (List Bool)} (hB : IsPrefixFree (B : Set (List Bool))) :
    condVarVec M (B.image (τ ++ ·)) = condVarVec (fun j u ↦ M j (τ ++ u)) B := by
  have hinj : Function.Injective (τ ++ ·) := fun _ _ h ↦ List.append_cancel_left h
  have hBτ : IsPrefixFree ((B.image (τ ++ ·) : Finset (List Bool)) : Set (List Bool)) := by
    rintro σ₁ h₁ σ₂ h₂ hp
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    rw [List.prefix_append_right_inj] at hp; rw [hB u₁ hu₁ u₂ hu₂ hp]
  have hm_eq : strSetMeasure ((B.image (τ ++ ·) : Finset (List Bool)) : Set (List Bool)) =
      (2 : ℝ)⁻¹ ^ τ.length * strSetMeasure (B : Set (List Bool)) := by
    rw [strSetMeasure_finset_eq_sum hBτ, strSetMeasure_finset_eq_sum hB,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [List.length_append, pow_add]
  have hint_eq : ∀ f : List Bool → ℝ, strIntegral (B.image (τ ++ ·)) f =
      (2 : ℝ)⁻¹ ^ τ.length * strIntegral B (fun u ↦ f (τ ++ u)) := fun f ↦ by
    rw [strIntegral_def, strIntegral_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [List.length_append, pow_add]; ring
  have hpow_ne : (2 : ℝ)⁻¹ ^ τ.length ≠ 0 := pow_ne_zero _ (by norm_num)
  have hce_eq : ∀ j : Fin k,
      condExpVec M (B.image (τ ++ ·)) j = condExpVec (fun j u ↦ M j (τ ++ u)) B j := fun j ↦ by
    rw [condExpVec_apply, condExpVec_apply, hint_eq (M j), hm_eq, mul_div_mul_left _ _ hpow_ne]
  simp only [condVarVec_def]; rw [hm_eq, hint_eq]
  have hcongr : strIntegral B (fun u ↦ vecL2Sq (fun j ↦ M j (τ ++ u) -
      condExpVec M (B.image (τ ++ ·)) j)) = strIntegral B (fun u ↦ vecL2Sq (fun j ↦
      M j (τ ++ u) - condExpVec (fun j u ↦ M j (τ ++ u)) B j)) := by
    congr 1; funext u; simp only [vecL2Sq_def, hce_eq]
  rw [hcongr, mul_div_mul_left _ _ hpow_ne]

private lemma vecL2Sq_le_sq_sum_of_nonneg {k : ℕ} {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j) :
    vecL2Sq v ≤ (∑ j : Fin k, v j) ^ 2 := by
  rw [vecL2Sq_def, sq, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ hv i) (Finset.mem_univ j)) (hv j)

private lemma condVarVec_neg {k : ℕ} (M : Fin k → List Bool → ℝ) (B : Finset (List Bool)) :
    condVarVec (fun j σ ↦ -M j σ) B = condVarVec M B := by
  have hce : ∀ j, condExpVec (fun j σ ↦ -M j σ) B j = -condExpVec M B j := fun j ↦ by
    simp only [condExpVec_apply, strIntegral_def, neg_mul, Finset.sum_neg_distrib, neg_div]
  simp only [condVarVec_def]; congr 1; rw [strIntegral_def, strIntegral_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1; simp only [vecL2Sq_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hce j]; ring

private lemma condVarVec_stringsOfLength_ge_of_shift_dom {k m : ℕ} {Δ δ : ℝ}
    (hΔ : 0 < Δ) (_hδ_nn : 0 ≤ δ) (hδ_sq : 2 * δ ^ 2 ≤ Δ / 2)
    {M_mid M_end : Fin k → List Bool → ℝ} {τ : List Bool} {A_in : Finset (List Bool)}
    (hA_sub : A_in ⊆ stringsOfLength m) (hA_ne : A_in.Nonempty)
    (hsm_mid : ∀ j, IsSupermartingale (M_mid j)) (hsm_end : ∀ j, IsSupermartingale (M_end j))
    (hdom : ∀ j u, u.length = m → M_mid j (τ ++ u) ≤ M_end j (τ ++ u))
    (hcatch : ∀ u ∈ A_in, 1 ≤ vecL1Norm (fun j ↦ M_mid j (τ ++ u)))
    (hvar : Δ ≤ condVarVec (fun j u ↦ M_mid j (τ ++ u)) A_in)
    (hbnd : ∀ u, u.length = m → vecL1Norm (fun j ↦ M_end j (τ ++ u)) ≤ 1 + δ) :
    (2 : ℝ)⁻¹ ^ m * (Δ / 4) ≤ condVarVec (fun j u ↦ M_end j (τ ++ u)) (stringsOfLength m) := by
  have hApf : IsPrefixFree (A_in : Set (List Bool)) :=
    IsPrefixFree.of_length_eq m fun u hu ↦ mem_stringsOfLength.mp (hA_sub hu)
  have hmA_pos : 0 < strSetMeasure (A_in : Set (List Bool)) := strSetMeasure_finset_pos hApf hA_ne
  let D : Fin k → List Bool → ℝ := fun j u ↦ M_end j (τ ++ u) - M_mid j (τ ++ u)
  have hD_nn : ∀ j, ∀ u ∈ A_in, 0 ≤ D j u := fun j u hu ↦
    sub_nonneg.mpr (hdom j u (mem_stringsOfLength.mp (hA_sub hu)))
  have hD_l2 : ∀ u ∈ A_in, vecL2Sq (fun j ↦ D j u) ≤ δ ^ 2 := fun u hu ↦ by
    have h1 : 1 ≤ ∑ j : Fin k, M_mid j (τ ++ u) := by
      simpa [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm_mid j).nonneg (τ ++ u)] using hcatch u hu
    have h2 : ∑ j : Fin k, M_end j (τ ++ u) ≤ 1 + δ := by
      simpa [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm_end j).nonneg (τ ++ u)] using
        hbnd u (mem_stringsOfLength.mp (hA_sub hu))
    exact (vecL2Sq_le_sq_sum_of_nonneg (fun j ↦ hD_nn j u hu)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hD_nn j u hu)
        (by rw [Finset.sum_sub_distrib]; linarith) 2)
  have hD_var : condVarVec D A_in ≤ δ ^ 2 := by
    have hint := (strIntegral_le_strIntegral hD_l2).trans_eq <| by
      rw [strIntegral_const, ← strSetMeasure_finset_eq_sum hApf]
    exact (condVarVec_le_avg_l2Sq D hApf hA_ne).trans
      ((div_le_div_of_nonneg_right hint hmA_pos.le).trans_eq (mul_div_cancel_right₀ _ hmA_pos.ne'))
  have hadd := condVarVec_add_le (fun j u ↦ M_end j (τ ++ u)) (fun j u ↦ -D j u) hApf hA_ne
  have heq_mid : condVarVec (fun j u ↦ M_end j (τ ++ u) + -D j u) A_in =
      condVarVec (fun j u ↦ M_mid j (τ ++ u)) A_in := by
    congr 1; funext j u; dsimp only [D]; ring
  rw [heq_mid, condVarVec_neg] at hadd
  have hEnd_A : Δ / 4 ≤ condVarVec (fun j u ↦ M_end j (τ ++ u)) A_in := by linarith
  have hmA_ge : (2 : ℝ)⁻¹ ^ m ≤ strSetMeasure (A_in : Set (List Bool)) := by
    rw [strSetMeasure_finset_eq_sum hApf, Finset.sum_congr rfl (fun u hu ↦ by
      rw [mem_stringsOfLength.mp (hA_sub hu)]), Finset.sum_const, nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ A_in.card by exact_mod_cast hA_ne.card_pos)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)
  have hsplit : strSetMeasure (A_in : Set (List Bool)) *
        condVarVec (fun j u ↦ M_end j (τ ++ u)) A_in ≤
      condVarVec (fun j u ↦ M_end j (τ ++ u)) (stringsOfLength m) := by
    let B := stringsOfLength m
    rw [condVarVec_eq_sum_coords, condVarVec_eq_sum_coords, strSetMeasure_stringsOfLength m]
    simp_rw [div_one]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_div_cancel₀ _ hmA_pos.ne']
    have hwsum : ∑ u ∈ A_in, (2 : ℝ)⁻¹ ^ u.length = strSetMeasure (A_in : Set (List Bool)) :=
      (strSetMeasure_finset_eq_sum hApf).symm
    have hμ_eq : condExpVec (fun j u ↦ M_end j (τ ++ u)) A_in j =
        (∑ u ∈ A_in, (2 : ℝ)⁻¹ ^ u.length * M_end j (τ ++ u)) /
          ∑ u ∈ A_in, (2 : ℝ)⁻¹ ^ u.length := by
      rw [condExpVec_apply, hwsum, strIntegral_def]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    have hs1 : strIntegral A_in (fun u ↦ (M_end j (τ ++ u) -
        condExpVec (fun j u ↦ M_end j (τ ++ u)) A_in j) ^ 2) =
        ∑ u ∈ A_in, (2 : ℝ)⁻¹ ^ u.length * (M_end j (τ ++ u) -
          (∑ v ∈ A_in, (2 : ℝ)⁻¹ ^ v.length * M_end j (τ ++ v)) /
            ∑ v ∈ A_in, (2 : ℝ)⁻¹ ^ v.length) ^ 2 := by
      rw [← hμ_eq, strIntegral_def]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    have hs2 : ∑ u ∈ A_in, (2 : ℝ)⁻¹ ^ u.length * (M_end j (τ ++ u) -
          condExpVec (fun j u ↦ M_end j (τ ++ u)) B j) ^ 2 ≤
        strIntegral B (fun u ↦ (M_end j (τ ++ u) -
          condExpVec (fun j u ↦ M_end j (τ ++ u)) B j) ^ 2) := by
      rw [strIntegral_def]
      exact (Finset.sum_congr rfl fun u _ ↦ mul_comm _ _).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (by positivity))
    rw [hs1]
    exact (sum_mul_sq_sub_mean_le A_in (fun u ↦ (2 : ℝ)⁻¹ ^ u.length)
      (fun u ↦ M_end j (τ ++ u)) (condExpVec (fun j u ↦ M_end j (τ ++ u)) B j)
      (fun _ _ ↦ by positivity) (by rw [hwsum]; exact hmA_pos.ne')).trans hs2
  exact (mul_le_mul hmA_ge hEnd_A (by linarith) (strSetMeasure_nonneg _)).trans hsplit
/-! ### 2. Variance-to-Restricted-Dynamic Reduction -/

private abbrev DynAllowed (n : ℕ) (A : List (List Bool)) (σ : List Bool) : Prop :=
  σ.length = n ∧ σ ∉ A

private abbrev DynValid {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ))) (n : ℕ) (δ : ℝ)
    (h : GameHistory k) (σ : List Bool) (M : Fin k → List Bool → ℝ) : Prop :=
  (∀ j, histCoord h M j ∈ 𝓜 j) ∧
  (∀ x ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j x)) ∧
  (∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ)

private abbrev DynWin {k : ℕ} (n : ℕ) (a : ℝ) (h : GameHistory k) : Prop :=
  ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
    (1 / a) * (1 - wordListMeasure n (playedStrings h))

private abbrev DynCost (n : ℕ) (A : List (List Bool)) : Prop := wordListMeasure n A < 1

private def VarWitness {k : ℕ} (m : ℕ) (M : Fin k → List Bool → ℝ)
    (u : List Bool) (Δ : ℝ) : Prop :=
  ∃ (M_mid : Fin k → List Bool → ℝ) (A_in : Finset (List Bool)),
    A_in ⊆ stringsOfLength m ∧ A_in.Nonempty ∧ (∀ j, IsSupermartingale (M_mid j)) ∧
    (∀ j v, v.length = m → M_mid j (u ++ v) ≤ M j (u ++ v)) ∧
    (∀ v ∈ A_in, 1 ≤ vecL1Norm (fun j ↦ M_mid j (u ++ v))) ∧
    Δ ≤ condVarVec (fun j v ↦ M_mid j (u ++ v)) A_in

private lemma VarWitness.mono {k m : ℕ} {M₁ M₂ : Fin k → List Bool → ℝ}
    {u : List Bool} {Δ : ℝ} (hle : ∀ j ρ, M₁ j ρ ≤ M₂ j ρ)
    (h : VarWitness m M₁ u Δ) : VarWitness m M₂ u Δ := by
  rcases h with ⟨M_mid, A_in, hsub, hne, hsm, hdom, hcatch, hvar⟩
  exact ⟨M_mid, A_in, hsub, hne, hsm, fun j v hv ↦ (hdom j v hv).trans (hle j (u ++ v)),
    hcatch, hvar⟩

private def GoodVarDynHist {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (n : ℕ) (δ : ℝ) (h : GameHistory k) : Prop :=
  (∀ x ∈ playedStrings h, x.length = n) ∧ (playedStrings h).Nodup ∧
  (playedStrings h).length < 2 ^ n ∧ (h ≠ [] → ∀ j, h.map (fun p ↦ p.2 j) ∈ 𝓜 j) ∧
  (∀ hne : h ≠ [], ∀ x ∈ playedStrings h, 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j x)) ∧
  (∀ hne : h ≠ [], ∀ ρ : List Bool, ρ.length ≤ n →
    vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ) ≤ 1 + δ)

private lemma GoodVarDynHist.costOK {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {n : ℕ} {δ : ℝ} {h : GameHistory k} (hg : GoodVarDynHist 𝓜 n δ h) :
    wordListMeasure n (playedStrings h) < 1 := by
  rcases hg with ⟨_, hnd, hlt, _⟩; rw [wordListMeasure_def, hnd.dedup]
  have h1 : ((playedStrings h).length : ℝ) < (2 ^ n : ℕ) := by exact_mod_cast hlt
  calc ((playedStrings h).length : ℝ) * (2 : ℝ)⁻¹ ^ n
      < ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv']

private lemma GoodVarDynHist.step_costOK {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {n : ℕ} {δ : ℝ} {h : GameHistory k} (hg : GoodVarDynHist 𝓜 n δ h)
    (hlt1 : (playedStrings h).length < 2 ^ n - 1) {σ : List Bool} (hnot : σ ∉ playedStrings h) :
    wordListMeasure n (σ :: playedStrings h) < 1 := by
  rw [wordListMeasure_cons_of_not_mem hnot, wordListMeasure_def, hg.2.1.dedup]
  have hlt2 : ((playedStrings h).length : ℝ) + 1 < (2 ^ n : ℕ) := by
    exact_mod_cast (by omega : (playedStrings h).length + 1 < 2 ^ n)
  calc ((playedStrings h).length : ℝ) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n
      = (((playedStrings h).length : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by ring
    _ < ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := mul_lt_mul_of_pos_right hlt2 (by positivity)
    _ = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv']

private lemma GoodVarDynHist.step {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {n : ℕ} {δ : ℝ} {h : GameHistory k} (hg : GoodVarDynHist 𝓜 n δ h)
    {σ : List Bool} (hσlen : σ.length = n) (hnot : σ ∉ playedStrings h)
    (hlt1 : (playedStrings h).length < 2 ^ n - 1) {M : Fin k → List Bool → ℝ}
    (h𝓜 : ∀ j, histCoord h M j ∈ 𝓜 j)
    (hcatch : ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
    (hbnd : ∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ) :
    GoodVarDynHist 𝓜 n δ (h ++ [(σ, M)]) := by
  rcases hg with ⟨hlen, hnd, _, _, _, _⟩
  refine ⟨fun x hx ↦ (mem_playedStrings_append_singleton.mp hx).elim (hlen x) (· ▸ hσlen),
    by simpa using hnd.append (List.nodup_singleton σ) (by simp [hnot]), by simp; omega,
    fun _ j ↦ by simpa [histCoord_def] using h𝓜 j, fun _ x hx ↦ ?_,
    fun _ ρ hρ ↦ by simpa [List.getLast_append_singleton] using hbnd ρ hρ⟩
  rw [mem_playedStrings_append_singleton] at hx
  simpa [List.getLast_append_singleton] using
    hcatch x (hx.elim (List.mem_cons_of_mem _) (· ▸ List.mem_cons_self))

private lemma GoodVarDynHist.mono_last {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j)) {n : ℕ} {δ : ℝ} {h h' : GameHistory k}
    (hext : ∃ h_ext, h' = h ++ h_ext) (hg' : GoodVarDynHist 𝓜 n δ h')
    (hne : h ≠ []) (hne' : h' ≠ []) (j : Fin k) (ρ : List Bool) :
    (h.getLast hne).2 j ρ ≤ (h'.getLast hne').2 j ρ := by
  rcases hext with ⟨h_ext, rfl⟩; exact append_le_last' hnd (hg'.2.2.2.1 hne') hne hne' j ρ

private def NearFullRes {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (m l n : ℕ) (δ Δ : ℝ) (τ : List Bool) (h h' : GameHistory k) : Prop :=
  GoodVarDynHist 𝓜 n δ h' ∧ (playedStrings h').length = 2 ^ n - 1 ∧
  (∃ h_ext : GameHistory k, h' = h ++ h_ext) ∧
  (∀ x ∈ playedStrings h', x ∈ playedStrings h ∨ τ <+: x) ∧
  ∃ hne' : h' ≠ [], ∀ r < l, ∀ w ∈ stringsOfLength (m * r), τ <+: w →
    (∃ σ : List Bool, σ.length = n ∧ σ ∉ playedStrings h' ∧ ¬ w <+: σ) →
    VarWitness m (h'.getLast hne').2 w Δ

private def FilledAndVar {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (m l n : ℕ) (δ Δ : ℝ) (τ : List Bool) (h h' : GameHistory k) : Prop :=
  GoodVarDynHist 𝓜 n δ h' ∧ (playedStrings h').length < 2 ^ n - 1 ∧
  (∃ h_ext : GameHistory k, h' = h ++ h_ext) ∧
  (∀ x ∈ playedStrings h', x ∈ playedStrings h ∨ τ <+: x) ∧
  (∀ x : List Bool, x.length = n → τ <+: x → x ∈ playedStrings h') ∧
  ∃ hne' : h' ≠ [], ∀ r < l, ∀ w ∈ stringsOfLength (m * r), τ <+: w →
    VarWitness m (h'.getLast hne').2 w Δ

private lemma exists_unused_word_of_measure_lt_one {m : ℕ} {A : List (List Bool)}
    (hmeas : wordListMeasure m A < 1) : ∃ u : List Bool, u.length = m ∧ u ∉ A := by
  by_contra! hall
  have hcard : 2 ^ m ≤ A.dedup.length := by
    rw [dedup_length_eq_card', ← card_stringsOfLength m]
    exact Finset.card_le_card fun u hu ↦ List.mem_toFinset.mpr (hall u (mem_stringsOfLength.mp hu))
  have h1 : 1 ≤ wordListMeasure m A := by
    rw [wordListMeasure_def]
    calc 1 = ((2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := by
          rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv']
      _ ≤ (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  linarith

private lemma two_distinct_unplayed_absurd {n : ℕ} {A : List (List Bool)}
    (hA : ∀ x ∈ A, x.length = n) (hnd : A.Nodup) (hlen : A.length = 2 ^ n - 1)
    {σ₁ σ₂ : List Bool} (h₁ : σ₁.length = n) (h₂ : σ₂.length = n)
    (hm₁ : σ₁ ∉ A) (hm₂ : σ₂ ∉ A) (hne : σ₁ ≠ σ₂) : False := by
  have hsub : A.toFinset ⊆ (stringsOfLength n \ {σ₁, σ₂}) := fun x hx ↦ by
    refine Finset.mem_sdiff.mpr ⟨mem_stringsOfLength.mpr (hA x (List.mem_toFinset.mp hx)), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> exact absurd (List.mem_toFinset.mp hx) (by assumption)
  have hle : A.toFinset.card ≤ 2 ^ n - 2 := (Finset.card_le_card hsub).trans_eq <| by
    rw [Finset.card_sdiff_of_subset (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_stringsOfLength.mpr (by assumption)),
      card_stringsOfLength, Finset.card_pair hne]
  rw [List.toFinset_card_of_nodup hnd] at hle
  have h2pow : 2 ≤ 2 ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [List.length_eq_zero_iff] at h₁ h₂; subst h₁ h₂; exact absurd rfl hne
    · exact Nat.le_self_pow hn.ne' 2
  omega

private lemma unplayed_card_eq_one_exists {n : ℕ} {A : List (List Bool)}
    (hnd : A.Nodup) (hlen : A.length = 2 ^ n - 1) :
    ∃ σ : List Bool, σ.length = n ∧ σ ∉ A := by
  have hcard : A.toFinset.card < (stringsOfLength n).card := by
    rw [List.toFinset_card_of_nodup hnd, card_stringsOfLength, hlen]
    exact Nat.sub_lt (Nat.one_le_pow n 2 (by norm_num)) (by norm_num)
  obtain ⟨σ, hσS, hσA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨σ, mem_stringsOfLength.mp hσS, fun hm ↦ hσA (List.mem_toFinset.mpr hm)⟩

private lemma condWordMeasure_block_eq {n m remLen : ℕ} {τ : List Bool}
    (hn : n = τ.length + m + remLen) {A : List (List Bool)}
    (hA : ∀ x ∈ A, x.length = n) {B : List (List Bool)} (hB : ∀ u ∈ B, u.length = m)
    (htake : ∀ x ∈ A, τ <+: x → x.take (τ.length + m) ∈ B.map (τ ++ ·))
    (hcov : ∀ u ∈ B, ∀ v : List Bool, v.length = remLen → τ ++ u ++ v ∈ A) :
    condWordMeasure n A τ = wordListMeasure m B := by
  let F := B.toFinset.biUnion fun u ↦ (stringsOfLength remLen).image (fun v ↦ τ ++ u ++ v)
  have hfilt : (A.filter fun x ↦ decide (τ <+: x)).toFinset = F := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, F, Finset.mem_biUnion,
      Finset.mem_image, mem_stringsOfLength]
    refine ⟨fun ⟨hxA, hτx⟩ ↦ ?_, fun ⟨u, huB, v, hvlen, h⟩ ↦
      h ▸ ⟨hcov u huB v hvlen, by rw [List.append_assoc]; exact List.prefix_append _ _⟩⟩
    obtain ⟨u, huB, huEq⟩ := List.mem_map.mp (htake x hxA hτx)
    refine ⟨u, huB, x.drop (τ.length + m), by rw [List.length_drop, hA x hxA, hn]; omega, ?_⟩
    rw [List.append_assoc, ← List.append_assoc τ u _, huEq, List.take_append_drop]
  have hdisj : Set.PairwiseDisjoint (B.toFinset : Set (List Bool))
      (fun u ↦ (stringsOfLength remLen).image (fun v ↦ τ ++ u ++ v)) := by
    intro u₁ hu₁ u₂ hu₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨v₂, _, hvEq⟩ := Finset.mem_image.mp h2
    rw [List.append_assoc, List.append_assoc] at hvEq
    have htk := congr_arg (List.take m) (List.append_cancel_left hvEq)
    rw [List.take_left' (hB u₁ (List.mem_toFinset.mp hu₁)),
      List.take_left' (hB u₂ (List.mem_toFinset.mp hu₂))] at htk
    exact hne htk.symm
  have hcard : F.card = B.toFinset.card * 2 ^ remLen := (Finset.card_biUnion hdisj).trans
    ((Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h),
        card_stringsOfLength]).trans (by rw [Finset.sum_const, smul_eq_mul]))
  rw [condWordMeasure_def, wordListMeasure_def, wordListMeasure_def, dedup_length_eq_card',
    dedup_length_eq_card', hfilt, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hn, pow_add,
    pow_add]
  have h1 := two_pow_mul_inv' τ.length; have h2 := two_pow_mul_inv' remLen
  calc (2 : ℝ) ^ τ.length * ((B.toFinset.card : ℝ) * (2 : ℝ) ^ remLen *
        ((2 : ℝ)⁻¹ ^ τ.length * (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ remLen))
      = ((2 : ℝ) ^ τ.length * (2 : ℝ)⁻¹ ^ τ.length) *
          ((2 : ℝ) ^ remLen * (2 : ℝ)⁻¹ ^ remLen) * ((B.toFinset.card : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
          ring
    _ = (B.toFinset.card : ℝ) * (2 : ℝ)⁻¹ ^ m := by rw [h1, h2, one_mul, one_mul]

private lemma take_drop_prefix_of_ge {α : Type*} {τ w : List α} {m : ℕ}
    (hpref : τ <+: w) (hlen : τ.length + m ≤ w.length) :
    ((w.drop τ.length).take m).length = m ∧ τ ++ (w.drop τ.length).take m <+: w := by
  have hd_len : m ≤ (w.drop τ.length).length := by rw [List.length_drop]; omega
  refine ⟨by rw [List.length_take, Nat.min_eq_left hd_len], ?_⟩
  obtain ⟨r, rfl⟩ := hpref; rw [List.drop_left]
  exact (List.prefix_append_right_inj _).mpr (List.take_prefix m r)

private lemma mul_step_prefix_le {m l lvl r k_len : ℕ} (hm : 1 ≤ m)
    (hk : k_len + m * (lvl + 1) = m * l) (hr : r < l) (hlt : k_len < m * r) :
    1 ≤ lvl ∧ k_len + m ≤ m * r := by
  have hle_lvl : lvl + 1 ≤ l := Nat.le_of_mul_le_mul_left (by omega) hm
  have hlen_k : k_len = m * (l - (lvl + 1)) := by
    rw [Nat.mul_sub_left_distrib, show m * l = k_len + m * (lvl + 1) from hk.symm]; omega
  have hlvl_pos : 1 ≤ lvl := by
    by_contra! hl0; have hz : lvl = 0 := by omega
    have hmr : m * r + m ≤ m * l :=
      (show m * r + m = m * (r + 1) by ring) ▸ Nat.mul_le_mul_left m hr
    rw [hz, Nat.zero_add, Nat.mul_one] at hk; omega
  have hl_ge : l - lvl ≤ r := by
    by_contra! hlt_r
    have hmul : m * r + m ≤ m * (l - lvl) :=
      (show m * r + m = m * (r + 1) by ring) ▸ Nat.mul_le_mul_left m hlt_r
    rw [show l - lvl = l - (lvl + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, ← hlen_k] at hmul
    omega
  have h2 : k_len + m = m * (l - lvl) := by
    rw [Nat.mul_sub_left_distrib, show m * l = k_len + m * (lvl + 1) from hk.symm,
      Nat.mul_add, Nat.mul_one]; omega
  exact ⟨hlvl_pos, h2 ▸ Nat.mul_le_mul_left m hl_ge⟩

private lemma not_prefix_playedStrings_of_not_done {k m : ℕ} {τ u : List Bool}
    {done : List (List Bool)} {h_cur : GameHistory k}
    (hdone_len : ∀ u' ∈ done, u'.length = m) (hcur_take : ∀ x ∈ playedStrings h_cur,
      τ <+: x → ∃ u' ∈ done, τ ++ u' <+: x)
    (hu_len : u.length = m) (hu_nd : u ∉ done) :
    ∀ x ∈ playedStrings h_cur, ¬ τ ++ u <+: x := fun x hx hpx ↦ by
  obtain ⟨u', hu'd, hpu'⟩ := hcur_take x hx ((List.prefix_append _ _).trans hpx)
  have h1 := List.prefix_iff_eq_take.mp hpu'; rw [List.length_append, hdone_len u' hu'd] at h1
  have h2 := List.prefix_iff_eq_take.mp hpx; rw [List.length_append, hu_len] at h2
  exact hu_nd ((List.append_cancel_left (h1.trans h2.symm)) ▸ hu'd)

private lemma not_mem_playedStrings_of_diff_prefix {k m : ℕ} {τ u u' r : List Bool}
    {h_cur h' : GameHistory k} (hu_len : u.length = m) (hu'_len : u'.length = m)
    (hu'u : u' ≠ u) (hu'_nd : ∀ x ∈ playedStrings h_cur, ¬ τ ++ u' <+: x)
    (hdisj' : ∀ x ∈ playedStrings h', x ∈ playedStrings h_cur ∨ τ ++ u <+: x) :
    τ ++ u' ++ r ∉ playedStrings h' := fun hmem ↦ by
  rcases hdisj' _ hmem with hcur_m | hp_u
  · exact hu'_nd _ hcur_m (List.prefix_append _ _)
  · have htake := (List.prefix_iff_eq_take.mp hp_u).symm
    rw [List.length_append, hu_len, List.take_left' (by rw [List.length_append, hu'_len])] at htake
    exact hu'u (List.append_cancel_left htake)

private lemma nearFullRes_up {k m l lvl n : ℕ} {δ Δ : ℝ} (hm : 1 ≤ m)
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {τ u : List Bool} {done : List (List Bool)} {h h_cur h' : GameHistory k} (hn : n = m * l)
    (hlen : τ.length + m * (lvl + 1) = n) (hcur_ext : ∃ h_ext0, h_cur = h ++ h_ext0)
    (hcur_disj : ∀ x ∈ playedStrings h_cur, x ∈ playedStrings h ∨ τ <+: x)
    (hdone_len : ∀ u' ∈ done, u'.length = m)
    (hdone_cov : ∀ u' ∈ done, ∀ v : List Bool, v.length = m * lvl →
      τ ++ u' ++ v ∈ playedStrings h_cur)
    (hdone_var : ∀ u' ∈ done, ∀ hne_c : h_cur ≠ [], ∀ r < l, ∀ w ∈ stringsOfLength (m * r),
      τ ++ u' <+: w → VarWitness m (h_cur.getLast hne_c).2 w Δ)
    (hcur_take : ∀ x ∈ playedStrings h_cur, τ <+: x → ∃ u' ∈ done, τ ++ u' <+: x)
    (hu_len : u.length = m) (_hu_nd : u ∉ done)
    (hroot_or : (∀ hne' : h' ≠ [], VarWitness m (h'.getLast hne').2 τ Δ) ∨
      ∃ u_unused : List Bool, u_unused.length = m ∧ u_unused ≠ u ∧ u_unused ∉ done)
    (hnf : NearFullRes 𝓜 m l n δ Δ (τ ++ u) h_cur h') :
    NearFullRes 𝓜 m l n δ Δ τ h h' := by
  obtain ⟨hGood', hfull', ⟨h_ext, hh'⟩, hdisj', hne', hvar'⟩ := hnf
  obtain ⟨h_ext0, hh_cur⟩ := hcur_ext
  refine ⟨hGood', hfull', ⟨h_ext0 ++ h_ext, by rw [hh', hh_cur, List.append_assoc]⟩,
    fun x hx ↦ (hdisj' x hx).elim (hcur_disj x)
      (fun hp ↦ Or.inr ((List.prefix_append _ _).trans hp)),
    hne', fun r hr w hw hτw ⟨σ₀, hσ₀_len, hσ₀_not, hwσ⟩ ↦ ?_⟩
  have hwl : w.length = m * r := mem_stringsOfLength.mp hw
  rcases eq_or_lt_of_le hτw.length_le with hweq | hwlt
  · have htw := hτw.eq_of_length hweq; subst htw
    rcases hroot_or with hroot | ⟨u_un, hu_un_len, hu_un_ne, hu_un_nd⟩
    · exact hroot hne'
    · have hσ_in_len : (τ ++ u_un ++ List.replicate (m * lvl) false).length = n := by
        simp [hu_un_len]; linarith [show m * (lvl + 1) = m + m * lvl by ring]
      have hσ_in_not := not_mem_playedStrings_of_diff_prefix (r := List.replicate (m * lvl) false)
        hu_len hu_un_len hu_un_ne
        (not_prefix_playedStrings_of_not_done hdone_len hcur_take hu_un_len hu_un_nd) hdisj'
      exact False.elim (two_distinct_unplayed_absurd hGood'.1 hGood'.2.1 hfull' hσ₀_len
        hσ_in_len hσ₀_not hσ_in_not fun hEq ↦
          hwσ (hEq ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)))
  · obtain ⟨hlvl_pos, hτm_le⟩ := mul_step_prefix_le hm (hlen.trans hn) hr (hwl ▸ hwlt)
    obtain ⟨hu'_len, hτu'_w⟩ := take_drop_prefix_of_ge hτw (hwl ▸ hτm_le)
    let u' := (w.drop τ.length).take m
    by_cases hu'u : u' = u
    · exact hvar' r hr w hw (hu'u ▸ hτu'_w) ⟨σ₀, hσ₀_len, hσ₀_not, hwσ⟩
    · by_cases hu'd : u' ∈ done
      · have hne_c : h_cur ≠ [] := fun h0 ↦ by
          have := hdone_cov u' hu'd (List.replicate (m * lvl) false) (by simp); simp [h0] at this
        exact (hdone_var u' hu'd hne_c r hr w hw hτu'_w).mono
          (GoodVarDynHist.mono_last hnd ⟨h_ext, hh'⟩ hGood' hne_c hne')
      · have hσ_len : ∀ b : Bool, (τ ++ u' ++ List.replicate (m * lvl) b).length = n := fun b ↦ by
          rw [List.length_append, List.length_append, hu'_len, List.length_replicate]
          linarith [show m * (lvl + 1) = m + m * lvl by ring]
        have hnot_u' := not_prefix_playedStrings_of_not_done hdone_len hcur_take hu'_len hu'd
        have hne12 : τ ++ u' ++ List.replicate (m * lvl) false ≠
            τ ++ u' ++ List.replicate (m * lvl) true := fun hEq ↦ by
          have h0 := congr_arg (fun l : List Bool ↦ l[0]?) (List.append_cancel_left hEq)
          simp [Nat.mul_pos hm hlvl_pos] at h0
        exact False.elim (two_distinct_unplayed_absurd hGood'.1 hGood'.2.1 hfull' (hσ_len false)
          (hσ_len true) (not_mem_playedStrings_of_diff_prefix hu_len hu'_len hu'u hnot_u' hdisj')
          (not_mem_playedStrings_of_diff_prefix hu_len hu'_len hu'u hnot_u' hdisj') hne12)

private lemma fillLevel_restricted {k m l : ℕ} (hm : 1 ≤ m)
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a δ Δ : ℝ} (ha : 0 < a) (hwin : ClassVarianceWins 𝓜 a Δ m) :
    let n := m * l
    ∀ (lvl : ℕ) (τ : List Bool) (h : GameHistory k),
      τ.length + m * lvl = n → GoodVarDynHist 𝓜 n δ h → (playedStrings h).length < 2 ^ n - 1 →
      (∀ x ∈ playedStrings h, ¬ τ <+: x) →
      CanWinFrom (DynAllowed n) (DynValid 𝓜 n δ) (fun h' ↦ DynWin n a h' ∨
        NearFullRes 𝓜 m l n δ Δ τ h h' ∨ FilledAndVar 𝓜 m l n δ Δ τ h h') (DynCost n) h := by
  intro n lvl; induction lvl with
  | zero =>
    intro τ h hlen hGood hlt1 hdisj
    have hτlen : τ.length = n := by simpa using hlen
    have hnot : τ ∉ playedStrings h := fun hm' ↦ hdisj τ hm' (List.prefix_refl τ)
    refine CanWinFrom.step τ ⟨hτlen, hnot⟩ (hGood.step_costOK hlt1 hnot) fun M hM ↦ ?_
    let h' := h ++ [(τ, M)]; have hGood' := hGood.step hτlen hnot hlt1 hM.1 hM.2.1 hM.2.2
    have hne' : h' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hdisj' : ∀ x ∈ playedStrings h', x ∈ playedStrings h ∨ τ <+: x := fun x hx ↦
      (mem_playedStrings_append_singleton.mp hx).imp id fun e ↦ by rw [e]
    have hvac : ∀ r < l, ∀ w ∈ stringsOfLength (m * r), ¬ τ <+: w := fun r hr w hw hp ↦ by
      have hle := hp.length_le; rw [hτlen, mem_stringsOfLength.mp hw] at hle
      have hlt : m * r < m * l := Nat.mul_lt_mul_of_pos_left hr hm; omega
    have hlen_le : (playedStrings h').length ≤ 2 ^ n - 1 := by simp [h']; omega
    by_cases hfull : (playedStrings h').length = 2 ^ n - 1
    · exact CanWinFrom.win (Or.inr (Or.inl ⟨hGood', hfull, ⟨[(τ, M)], rfl⟩, hdisj', hne',
        fun r hr w hw hp _ ↦ False.elim (hvac r hr w hw hp)⟩)) hGood'.costOK
    · refine CanWinFrom.win (Or.inr (Or.inr ⟨hGood', Nat.lt_of_le_of_ne hlen_le hfull,
        ⟨[(τ, M)], rfl⟩, hdisj', fun x hxlen hτx ↦ ?_, hne',
        fun r hr w hw hp ↦ False.elim (hvac r hr w hw hp)⟩)) hGood'.costOK
      obtain ⟨r, rfl⟩ := hτx
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero <| by
        rw [List.length_append, hτlen] at hxlen; omega
      simp [hr0]
  | succ lvl ih =>
    intro τ h hlen hGood hlt1 hdisj
    let SimInv (h_sim h_cur : GameHistory k) : Prop :=
      GoodVarDynHist 𝓜 n δ h_cur ∧ (playedStrings h_cur).length < 2 ^ n - 1 ∧
      (∃ h_ext : GameHistory k, h_cur = h ++ h_ext) ∧
      (∀ x ∈ playedStrings h_cur, x ∈ playedStrings h ∨ τ <+: x) ∧
      (∀ u ∈ playedStrings h_sim, u.length = m) ∧
      (∀ x ∈ playedStrings h_cur,
        τ <+: x → x.take (τ.length + m) ∈ (playedStrings h_sim).map (τ ++ ·)) ∧
      (∀ u ∈ playedStrings h_sim, ∀ v : List Bool, v.length = m * lvl →
        τ ++ u ++ v ∈ playedStrings h_cur) ∧
      (∀ hne_c : h_cur ≠ [], ∀ u ∈ playedStrings h_sim, ∀ r < l, ∀ w ∈ stringsOfLength (m * r),
        τ ++ u <+: w → VarWitness m (h_cur.getLast hne_c).2 w Δ) ∧
      (∀ j, List.Sublist (h_sim.map fun p ↦ p.2 j)
        (h_cur.map fun p ↦ fun v ↦ p.2 j (τ ++ v))) ∧
      (h_sim ≠ [] → ∃ hne_s : h_sim ≠ [], ∃ hne_c : h_cur ≠ [],
        (h_sim.getLast hne_s).2 = fun j v ↦ (h_cur.getLast hne_c).2 j (τ ++ v)) ∧
      (∀ hne_c : h_cur ≠ [], ∀ u ∈ playedStrings h_sim,
        1 ≤ vecL1Norm (fun j ↦ (h_cur.getLast hne_c).2 j (τ ++ u)))
    let FillRestInv (done : List (List Bool)) (h_cur : GameHistory k) : Prop :=
      GoodVarDynHist 𝓜 n δ h_cur ∧ (playedStrings h_cur).length < 2 ^ n - 1 ∧
      (∃ h_ext : GameHistory k, h_cur = h ++ h_ext) ∧
      (∀ x ∈ playedStrings h_cur, x ∈ playedStrings h ∨ τ <+: x) ∧
      (∀ u ∈ done, u.length = m) ∧
      (∀ u ∈ done, ∀ v : List Bool, v.length = m * lvl → τ ++ u ++ v ∈ playedStrings h_cur) ∧
      (∀ x ∈ playedStrings h_cur, τ <+: x → ∃ u ∈ done, τ ++ u <+: x) ∧
      (∃ hne_c : h_cur ≠ [], VarWitness m (h_cur.getLast hne_c).2 τ Δ ∧
        ∀ u ∈ done, ∀ r < l, ∀ w ∈ stringsOfLength (m * r), τ ++ u <+: w →
          VarWitness m (h_cur.getLast hne_c).2 w Δ)
    have hlen_sub : ∀ u : List Bool, u.length = m → (τ ++ u).length + m * lvl = n := fun u hu ↦ by
      rw [List.length_append, hu]; linarith [show m * (lvl + 1) = m + m * lvl by ring]
    let OutCond := fun h' ↦ DynWin n a h' ∨ NearFullRes 𝓜 m l n δ Δ τ h h' ∨
      FilledAndVar 𝓜 m l n δ Δ τ h h'
    suffices ∀ h_sim : GameHistory k,
        CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
          (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
            ∀ τ ∈ σ :: playedStrings h', 1 ≤ vecL1Norm (fun j ↦ M j τ))
          (fun h' ↦ ∃ hne : h' ≠ [], 1 - vecL1Norm (fun j ↦ (h'.getLast hne).2 j []) ≤
              (1 / a) * (1 - wordListMeasure m (playedStrings h')) ∨
            Δ ≤ condVarVec (h'.getLast hne).2 (playedStrings h').toFinset)
          (fun A ↦ wordListMeasure m A < 1) h_sim →
        ∀ h_cur : GameHistory k, SimInv h_sim h_cur →
          CanWinFrom (DynAllowed n) (DynValid 𝓜 n δ) OutCond (DynCost n) h_cur from
      this [] (classVarianceWins_iff.mp hwin) h ⟨hGood, hlt1, ⟨[], by simp⟩, fun _ ↦ Or.inl,
        by simp, fun x hx hτx ↦ False.elim (hdisj x hx hτx), by simp, by simp,
        fun _ ↦ List.nil_sublist _, fun h0 ↦ False.elim (h0 rfl), by simp⟩
    intro h_sim hwin_sim; induction hwin_sim with
    | @win h_sim hw_s _ =>
      intro h_cur ⟨hGood_c, hlt1_c, hcur_ext, hcur_disj, hsim_len, hcur_take, hsim_cov, hsim_var,
        _, hsim_last, _⟩
      obtain ⟨hne_s, htype⟩ := hw_s; obtain ⟨_, hne_c, hlast_eq⟩ := hsim_last hne_s
      rcases htype with htype_a | htype_b
      · have hcond_eq := condWordMeasure_block_eq
          (by linarith [show m * (lvl + 1) = m + m * lvl by ring])
          hGood_c.1 hsim_len hcur_take hsim_cov
        have hatt : ReceivesAttention h_cur a n τ := receivesAttention_iff.mpr ⟨hne_c, by
          rw [hcond_eq, show (fun j ↦ (h_cur.getLast hne_c).2 j τ) =
            fun j ↦ (h_sim.getLast hne_s).2 j [] from funext fun j ↦ by
              simp only [hlast_eq, List.append_nil]]
          exact htype_a, by rwa [hcond_eq]⟩
        exact canWinFrom_mono (fun _ _ h' ↦ h') (fun _ _ _ h' ↦ h') (fun _ hw ↦ Or.inl hw)
          (fun _ hc ↦ hc) (canWinFrom_of_receivesAttention_restricted hsm hnd ha (by omega)
            hGood_c.1 hGood_c.2.2.2.1 hGood_c.2.2.2.2.1 hatt)
      · have hA_sub : (playedStrings h_sim).toFinset ⊆ stringsOfLength m := fun u hu ↦
          mem_stringsOfLength.mpr (hsim_len u (List.mem_toFinset.mp hu))
        have hA_ne : (playedStrings h_sim).toFinset.Nonempty := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil h_sim hne_s
          exact ⟨p.1, List.mem_toFinset.mpr (mem_playedStrings.mpr ⟨p.2, hp⟩)⟩
        have hM_sm : ∀ j, IsSupermartingale ((h_cur.getLast hne_c).2 j) := fun j ↦
          (hsm j).isSupermartingale (hGood_c.2.2.2.1 hne_c j)
            (List.mem_map.mpr ⟨h_cur.getLast hne_c, List.getLast_mem hne_c, rfl⟩)
        have hvw_τ : VarWitness m (h_cur.getLast hne_c).2 τ Δ :=
          ⟨(h_cur.getLast hne_c).2, (playedStrings h_sim).toFinset, hA_sub, hA_ne, hM_sm,
            fun _ _ _ ↦ le_rfl, fun u hu ↦ supermartingale_vecL1Norm_block_ge hM_sm (d := m * lvl)
              fun v hv ↦ hGood_c.2.2.2.2.1 hne_c _ (hsim_cov u (List.mem_toFinset.mp hu) v
                (mem_stringsOfLength.mp hv)),
            by rwa [show (fun j v ↦ (h_cur.getLast hne_c).2 j (τ ++ v)) =
              (h_sim.getLast hne_s).2 from hlast_eq.symm]⟩
        let rem₀ := (wordsOfLength m).filter (fun u ↦ !decide (u ∈ playedStrings h_sim))
        refine canWinFrom_bind_enum (P := (·.length = m)) (Inv := FillRestInv) (xs := rem₀)
          (fun u done h_c hu_len ⟨hGc, hltc, hcext, hcdisj, hdlen, hdcov, hctake,
            hne_c', hroot_var, hdvar⟩ hu_nd ↦ ?_) ((nodup_wordsOfLength m).filter _)
          (fun u hu ↦ mem_wordsOfLength.mp (List.mem_filter.mp hu).1)
          (fun u hu ↦ by
            simp only [rem₀, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hu
            exact hu.2)
          ⟨hGood_c, hlt1_c, hcur_ext, hcur_disj, hsim_len, hsim_cov, fun x hx hτx ↦
            let ⟨u, hu, huEq⟩ := List.mem_map.mp (hcur_take x hx hτx)
            ⟨u, hu, huEq ▸ List.take_prefix _ _⟩, hne_c, hvw_τ, hsim_var hne_c⟩ fun h_end he ↦ ?_
        · have hdisj_u := not_prefix_playedStrings_of_not_done hdlen hctake hu_len hu_nd
          refine canWinFrom_bind (ih (τ ++ u) h_c (hlen_sub u hu_len) hGc hltc hdisj_u)
            fun h' hw' hcost' ↦ ?_
          rcases hw' with hw_dyn | hnf | hfil
          · exact CanWinFrom.win (Or.inl (Or.inl hw_dyn)) hcost'
          · exact CanWinFrom.win (Or.inl (Or.inr (Or.inl (nearFullRes_up hm hnd rfl hlen hcext
              hcdisj hdlen hdcov (fun u' hu' _ r hr w hw hpw ↦ hdvar u' hu' r hr w hw hpw) hctake
              hu_len hu_nd (Or.inl fun hne' ↦ hroot_var.mono
                (GoodVarDynHist.mono_last hnd hnf.2.2.1 hnf.1 hne_c' hne')) hnf)))) hnf.1.costOK
          · obtain ⟨hGood', hlt1', ⟨h_ext', hh'⟩, hdisj', hcov', hne', hvar'⟩ := hfil
            obtain ⟨h_ext0, hh_c⟩ := hcext
            have hmono := GoodVarDynHist.mono_last hnd ⟨h_ext', hh'⟩ hGood' hne_c' hne'
            refine CanWinFrom.win (Or.inr ⟨hGood', hlt1', ⟨h_ext0 ++ h_ext',
              by rw [hh', hh_c, List.append_assoc]⟩, fun x hx ↦ (hdisj' x hx).elim (hcdisj x)
                (fun hp ↦ Or.inr ((List.prefix_append _ _).trans hp)),
              fun u' hu' ↦ (List.mem_cons.mp hu').elim (fun e ↦ by rw [e]; exact hu_len) (hdlen u'),
              fun u' hu' v hv ↦ ?_, fun x hx hτx ↦ ?_, hne', hroot_var.mono hmono,
              fun u' hu' r hr w hw hτu'w ↦ (List.mem_cons.mp hu').elim
                (fun e ↦ hvar' r hr w hw (e ▸ hτu'w))
                (fun hu'd ↦ (hdvar u' hu'd r hr w hw hτu'w).mono hmono)⟩) hGood'.costOK
            · rcases List.mem_cons.mp hu' with rfl | hu'd
              · exact hcov' (τ ++ u' ++ v)
                  (by rw [List.length_append, List.length_append, hu_len, hv]
                      linarith [show m * (lvl + 1) = m + m * lvl by ring])
                  (List.prefix_append _ _)
              · rw [hh', playedStrings_append, List.mem_append]; exact Or.inl (hdcov u' hu'd v hv)
            · rcases hdisj' x hx with hcm | hpu
              · let ⟨u', hu'd, hpu'⟩ := hctake x hcm hτx
                exact ⟨u', List.mem_cons_of_mem _ hu'd, hpu'⟩
              · exact ⟨u, List.mem_cons_self, hpu⟩
        · obtain ⟨hGood_e, hlt1_e, hext_e, hdisj_e, _, hcov_e, _, hne_e, hroot_var, hvar_e⟩ := he
          have hAll : ∀ u : List Bool, u.length = m → u ∈ rem₀.reverse ++ playedStrings h_sim :=
            fun u hu ↦ by
              by_cases hm' : u ∈ playedStrings h_sim
              · exact List.mem_append_right _ hm'
              · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filter.mpr
                  ⟨mem_wordsOfLength.mpr hu, by simp [hm']⟩))
          refine CanWinFrom.win (Or.inr (Or.inr ⟨hGood_e, hlt1_e, hext_e, hdisj_e,
            fun x hxlen hτx ↦ ?_, hne_e, fun r hr w hw hτw ↦ ?_⟩)) hGood_e.costOK
          · have hx_ge : τ.length + m ≤ x.length := by
              rw [hxlen, ← hlen]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) _
            obtain ⟨hu_len, hτu_x⟩ := take_drop_prefix_of_ge hτx hx_ge
            let u := (x.drop τ.length).take m; let v := x.drop (τ.length + m)
            have hv_len : v.length = m * lvl := by
              rw [List.length_drop, hxlen, ← hlen, show m * (lvl + 1) = m + m * lvl by ring]; omega
            obtain ⟨r, hr_x⟩ := hτu_x
            have hr_eq : r = v := by
              dsimp only [v]; rw [← hr_x, List.drop_left' (by rw [List.length_append, hu_len])]
            have hcov_uv := hcov_e u (hAll u hu_len) v hv_len
            rwa [← hr_eq, hr_x] at hcov_uv
          · rcases eq_or_lt_of_le hτw.length_le with hweq | hwlt
            · rw [← hτw.eq_of_length hweq]; exact hroot_var
            · have hwl := mem_stringsOfLength.mp hw
              obtain ⟨_, hτm_le⟩ := mul_step_prefix_le hm hlen hr (hwl ▸ hwlt)
              obtain ⟨hu_len, hτu_w⟩ := take_drop_prefix_of_ge hτw (hwl ▸ hτm_le)
              exact hvar_e _ (hAll _ hu_len) r hr w hw hτu_w
    | @step h_sim u ha_s hc_s _ ih_s =>
      intro h_cur ⟨hGood_c, hlt1_c, hcur_ext, hcur_disj, hsim_len, hcur_take, hsim_cov, hsim_var,
        hsim_sub, _, hsim_catch⟩
      have hdisj_u : ∀ x ∈ playedStrings h_cur, ¬ (τ ++ u) <+: x := fun x hx hpx ↦ by
        obtain ⟨u', hu', hu'Eq⟩ := List.mem_map.mp
          (hcur_take x hx ((List.prefix_append _ _).trans hpx))
        have hp := List.prefix_iff_eq_take.mp hpx; rw [List.length_append, ha_s.1] at hp
        exact ha_s.2 ((List.append_cancel_left (hp.trans hu'Eq.symm)) ▸ hu')
      refine canWinFrom_bind (ih (τ ++ u) h_cur (hlen_sub u ha_s.1) hGood_c hlt1_c hdisj_u)
        fun h' hw' hcost' ↦ ?_
      rcases hw' with hw_dyn | hnf | hfil
      · exact CanWinFrom.win (Or.inl hw_dyn) hcost'
      · refine CanWinFrom.win (Or.inr (Or.inl ?_)) hnf.1.costOK
        obtain ⟨u_un, hu_un_len, hu_un_not⟩ := exists_unused_word_of_measure_lt_one hc_s
        exact nearFullRes_up hm hnd rfl hlen hcur_ext hcur_disj hsim_len hsim_cov
          (fun u' hu' hne r hr w hw hpw ↦ hsim_var hne u' hu' r hr w hw hpw)
          (fun x hx hτx ↦ let ⟨u', hu', hu'Eq⟩ := List.mem_map.mp (hcur_take x hx hτx)
            ⟨u', hu', hu'Eq ▸ List.take_prefix _ _⟩)
          ha_s.1 ha_s.2 (Or.inr ⟨u_un, hu_un_len, fun e ↦ hu_un_not (e ▸ List.mem_cons_self),
            fun hm' ↦ hu_un_not (List.mem_cons_of_mem _ hm')⟩) hnf
      · obtain ⟨hGood', hlt1', ⟨h_ext', hh'⟩, hdisj', hcov', hne', hvar'⟩ := hfil
        obtain ⟨h_ext0, hh_c⟩ := hcur_ext
        let M' : Fin k → List Bool → ℝ := (h'.getLast hne').2
        let M_shift : Fin k → List Bool → ℝ := fun j v ↦ M' j (τ ++ v)
        have hsub_next : ∀ j, List.Sublist (histCoord h_sim M_shift j)
            (h'.map fun p v ↦ p.2 j (τ ++ v)) := fun j ↦ by
          rw [histCoord_def, hh', List.map_append]
          have hne_ext : h_ext' ≠ [] := fun h0 ↦ by
            have hmem := hcov' (τ ++ u ++ List.replicate (m * lvl) false)
              (by rw [List.length_append, List.length_append, ha_s.1, List.length_replicate]
                  linarith [show m * (lvl + 1) = m + m * lvl by ring])
              (List.prefix_append (τ ++ u) _)
            rw [hh', h0, List.append_nil] at hmem; exact hdisj_u _ hmem (List.prefix_append _ _)
          have hmem_last : M_shift j ∈ h_ext'.map (fun p v ↦ p.2 j (τ ++ v)) := by
            have hget : M' j = (h_ext'.getLast hne_ext).2 j := by
              simp [M', hh', List.getLast_append_of_ne_nil _ hne_ext]
            rw [show M_shift j = fun v ↦ (h_ext'.getLast hne_ext).2 j (τ ++ v) by
              funext v; simp [M_shift, hget]]
            exact List.mem_map.mpr ⟨h_ext'.getLast hne_ext, List.getLast_mem hne_ext, rfl⟩
          exact (hsim_sub j).append (List.singleton_sublist.mpr hmem_last)
        have h𝓜_s : ∀ j, histCoord h_sim M_shift j ∈ 𝓜 j := fun j ↦ (hSub j).mem_of_sublist
          (histCoord_ne_nil h_sim M_shift j) (hsub_next j) (by
            simpa [List.map_map, Function.comp_def] using (hHom j).shift (hGood'.2.2.2.1 hne' j) τ)
        have hM'_sm : ∀ j, IsSupermartingale (M' j) := fun j ↦ (hsm j).isSupermartingale
          (hGood'.2.2.2.1 hne' j) (List.mem_map.mpr ⟨h'.getLast hne', List.getLast_mem hne', rfl⟩)
        have hcatch_u : 1 ≤ vecL1Norm (fun j ↦ M_shift j u) :=
          supermartingale_vecL1Norm_block_ge hM'_sm (d := m * lvl) fun v hv ↦
            hGood'.2.2.2.2.1 hne' _ (hcov' _ (by
              rw [List.length_append, List.length_append, ha_s.1, mem_stringsOfLength.mp hv]
              linarith [show m * (lvl + 1) = m + m * lvl by ring]) (List.prefix_append (τ ++ u) v))
        have hcatch_old : ∀ u' ∈ playedStrings h_sim, 1 ≤ vecL1Norm (fun j ↦ M_shift j u') :=
          fun u' hu' ↦ by
            have hne_c : h_cur ≠ [] := fun h0 ↦ by
              have := hsim_cov u' hu' (List.replicate (m * lvl) false) (by simp); simp [h0] at this
            exact (hsim_catch hne_c u' hu').trans (vecL1Norm_le_of_le'
              (fun j ↦ ((hsm j).isSupermartingale (hGood_c.2.2.2.1 hne_c j)
                (List.mem_map.mpr ⟨h_cur.getLast hne_c, List.getLast_mem hne_c, rfl⟩)).nonneg _)
              fun j ↦ GoodVarDynHist.mono_last hnd ⟨h_ext', hh'⟩ hGood' hne_c hne' j (τ ++ u'))
        have hps_next : playedStrings (h_sim ++ [(u, M_shift)]) = playedStrings h_sim ++ [u] := by
          simp
        refine ih_s M_shift ⟨h𝓜_s, fun u' hu' ↦
            (List.mem_cons.mp hu').elim (· ▸ hcatch_u) (hcatch_old u')⟩ h'
          ⟨hGood', hlt1', ⟨h_ext0 ++ h_ext', by rw [hh', hh_c, List.append_assoc]⟩,
            fun x hx ↦ (hdisj' x hx).elim (hcur_disj x)
              (fun hp ↦ Or.inr ((List.prefix_append _ _).trans hp)),
            fun u' hu' ↦ by
              rw [hps_next, List.mem_append, List.mem_singleton] at hu'
              exact hu'.elim (hsim_len u') (· ▸ ha_s.1),
            fun x hx hτx ↦ by
              rw [hps_next, List.map_append, List.map_singleton, List.mem_append,
                List.mem_singleton]
              rcases hdisj' x hx with hcur_m | hp_u
              · exact Or.inl (hcur_take x hcur_m hτx)
              · right; have ht := List.prefix_iff_eq_take.mp hp_u
                rw [List.length_append, ha_s.1] at ht; exact ht.symm,
            fun u' hu' v hv ↦ by
              rw [hps_next, List.mem_append, List.mem_singleton] at hu'
              rcases hu' with hu' | rfl
              · rw [hh', playedStrings_append, List.mem_append]; exact Or.inl (hsim_cov u' hu' v hv)
              · exact hcov' (τ ++ u' ++ v) (by
                  rw [List.length_append, List.length_append, ha_s.1, hv]
                  linarith [show m * (lvl + 1) = m + m * lvl by ring]) (List.prefix_append _ _),
            fun hne'' u' hu' r hr w hw hpu' ↦ by
              rw [hps_next, List.mem_append, List.mem_singleton] at hu'
              rcases hu' with hu' | rfl
              · have hne_c : h_cur ≠ [] := fun h0 ↦ by
                  have := hsim_cov u' hu' (List.replicate (m * lvl) false) (by simp)
                  simp [h0] at this
                exact (hsim_var hne_c u' hu' r hr w hw hpu').mono
                  (GoodVarDynHist.mono_last hnd ⟨h_ext', hh'⟩ hGood' hne_c hne'')
              · exact hvar' r hr w hw hpu',
            fun j ↦ by simpa [histCoord_def, M_shift] using hsub_next j,
            fun _ ↦ ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hne', by
              simp [M_shift, M']⟩,
            fun hne'' u' hu' ↦ by
              rw [hps_next, List.mem_append, List.mem_singleton] at hu'
              exact hu'.elim (fun hm' ↦ by simpa [M_shift, M'] using hcatch_old u' hm')
                (fun e ↦ e ▸ by simpa [M_shift, M'] using hcatch_u)⟩

/-- **Variance-to-restricted-dynamic reduction (Claim 3.13, `singclaim966`)**: if Alice wins the
variance game `ClassVarianceWins 𝓜 a Δ m` (`a, Δ > 0`), then there exist `n : ℕ` and `δ > 0`
such that Alice wins the restricted dynamic game `ClassRestrictedDynamicWins 𝓜 a δ n`. -/
theorem classRestrictedDynamicWins_of_classVarianceWins {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) {m : ℕ} (hwin : ClassVarianceWins 𝓜 a Δ m) :
    ∃ n : ℕ, ∃ δ > 0, ClassRestrictedDynamicWins 𝓜 a δ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [classVarianceWins_iff] at hwin
    cases hwin with
    | win hw _ => exact absurd rfl hw.choose
    | step σ ha_s hc_s _ =>
      have hσ : σ = [] := List.eq_nil_of_length_eq_zero ha_s.1
      subst hσ; simp [wordListMeasure_def] at hc_s
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, 1, one_pos, classRestrictedDynamicWins_iff.mpr (CanWinFrom.step [false]
      ⟨rfl, by simp⟩ (by simp [wordListMeasure_def]; norm_num) fun M ⟨_, hcatch, _⟩ ↦ ?_)⟩
    have h1 := hcatch [false] List.mem_cons_self; simp [vecL1Norm_def] at h1; linarith
  let δ : ℝ := min 1 (Real.sqrt (Δ / 4))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hδ_sq : 2 * δ ^ 2 ≤ Δ / 2 := by
    have h2 := pow_le_pow_left₀ hδ_pos.le (min_le_right 1 (Real.sqrt (Δ / 4))) 2
    rw [Real.sq_sqrt (by positivity)] at h2; linarith
  let c_var : ℝ := (1 / 2) * ((2 : ℝ)⁻¹ ^ m * (Δ / 4))
  have hc_var_pos : 0 < c_var := by positivity
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt ((8 * (k : ℝ) + 4) * 2 / c_var + 1)
  let l : ℕ := max 2 l₀; let n : ℕ := m * l
  have hl_gt : (8 * (k : ℝ) + 4) * 2 < ((l : ℝ) - 1) * c_var := (div_lt_iff₀ hc_var_pos).mp
    (by linarith [show (l₀ : ℝ) ≤ (l : ℝ) from by exact_mod_cast le_max_right 2 l₀])
  refine ⟨n, δ, hδ_pos, classRestrictedDynamicWins_iff.mpr ?_⟩
  have h0_lt : 0 < 2 ^ n - 1 := by
    have hn2 : 2 ≤ n := (show 2 = 1 * 2 by ring) ▸ Nat.mul_le_mul hm (le_max_left 2 l₀)
    have : 4 ≤ 2 ^ n := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hn2
    omega
  have hGood0 : GoodVarDynHist 𝓜 n δ ([] : GameHistory k) :=
    ⟨by simp, by simp, by simp [Nat.pos_of_ne_zero (pow_ne_zero n two_ne_zero)],
      fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl)⟩
  refine canWinFrom_bind (fillLevel_restricted hm hsm hnd hHom hSub ha hwin l [] [] (by simp)
    hGood0 (show (playedStrings ([] : GameHistory k)).length < 2 ^ n - 1 by simpa using h0_lt)
    (by simp)) fun h' hw' hcost' ↦ ?_
  rcases hw' with hw_dyn | hnf | hfil
  · exact CanWinFrom.win hw_dyn hcost'
  · obtain ⟨hGood', hfull', _, _, hne', hvar'⟩ := hnf
    let M_end := (h'.getLast hne').2
    by_cases htop : 1 ≤ vecL1Norm (fun j ↦ M_end j [])
    · exact CanWinFrom.win ⟨hne', le_trans (by linarith) (mul_nonneg (by positivity)
        (by linarith [hGood'.costOK]))⟩ hGood'.costOK
    · have htop_le : vecL1Norm (fun j ↦ M_end j []) ≤ 1 := le_of_not_ge htop
      have hM_sm : ∀ j, IsSupermartingale (M_end j) := fun j ↦ (hsm j).isSupermartingale
        (hGood'.2.2.2.1 hne' j) (List.mem_map.mpr ⟨h'.getLast hne', List.getLast_mem hne', rfl⟩)
      have hbnd_2 : ∀ (j : Fin k) (ρ : List Bool), ρ.length ≤ n → M_end j ρ ≤ 2 := fun j ρ hρ ↦ by
        have hnn : ∀ i : Fin k, 0 ≤ M_end i ρ := fun i ↦ (hM_sm i).nonneg ρ
        have hsum : ∑ i : Fin k, M_end i ρ ≤ 1 + δ :=
          (vecL1Norm_eq_sum_of_nonneg hnn) ▸ hGood'.2.2.2.2.2 hne' ρ hρ
        linarith [Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j),
          min_le_left 1 (Real.sqrt (Δ / 4))]
      have hbot : 1 - (2 : ℝ)⁻¹ ^ n ≤
          strIntegral (stringsOfLength n) (fun σ ↦ vecL1Norm (fun j ↦ M_end j σ)) := by
        have hsub : (playedStrings h').toFinset ⊆ stringsOfLength n := fun σ hσ ↦
          mem_stringsOfLength.mpr (hGood'.1 σ (List.mem_toFinset.mp hσ))
        have hcard : ((playedStrings h').toFinset.card : ℝ) = (2 : ℝ) ^ n - 1 := by
          rw [List.toFinset_card_of_nodup hGood'.2.1, hfull',
            Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_one]
        calc 1 - (2 : ℝ)⁻¹ ^ n = ((2 : ℝ) ^ n - 1) * (2 : ℝ)⁻¹ ^ n := by
              rw [sub_mul, two_pow_mul_inv', one_mul]
          _ = ∑ σ ∈ (playedStrings h').toFinset, 1 * (2 : ℝ)⁻¹ ^ σ.length := by
              rw [← hcard]; simp_rw [one_mul]; rw [Finset.sum_congr rfl fun σ hσ ↦ by
                rw [hGood'.1 σ (List.mem_toFinset.mp hσ)], Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ σ ∈ (playedStrings h').toFinset,
                vecL1Norm (fun j ↦ M_end j σ) * (2 : ℝ)⁻¹ ^ σ.length :=
              Finset.sum_le_sum fun σ hσ ↦ mul_le_mul_of_nonneg_right
                (hGood'.2.2.2.2.1 hne' σ (List.mem_toFinset.mp hσ)) (by positivity)
          _ ≤ strIntegral (stringsOfLength n) (fun σ ↦ vecL1Norm (fun j ↦ M_end j σ)) := by
              rw [strIntegral_def]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                mul_nonneg (vecL1Norm_nonneg _) (by positivity)
      have hpow_le : (l : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left l hm))))
          (by positivity)).trans_eq (two_pow_mul_inv' n)
      have htot_2 : ∑ r ∈ Finset.range l, strIntegral (stringsOfLength (m * r))
          (fun ρ ↦ condVarVec M_end
            ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ))) ≤ (8 * (k : ℝ) + 4) * 2 :=
        (sum_strIntegral_condVarVec_stringsOfLength_mul_le (by positivity)
          hM_sm hbot htop_le hbnd_2).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      obtain ⟨σ_last, hσl_len, hσl_not⟩ := unplayed_card_eq_one_exists hGood'.2.1 hfull'
      have hstep_lb : ∀ r ∈ Finset.Ico 1 l, c_var ≤ strIntegral (stringsOfLength (m * r))
          (fun ρ ↦ condVarVec M_end
            ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ))) := by
        intro r hr; obtain ⟨hr1, hrl⟩ := Finset.mem_Ico.mp hr; let bad := σ_last.take (m * r)
        have hgood_var : ∀ ρ ∈ (stringsOfLength (m * r)).erase bad,
            (2 : ℝ)⁻¹ ^ m * (Δ / 4) ≤ condVarVec M_end
              ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ)) := by
          intro ρ hρ; obtain ⟨hρne, hρS⟩ := Finset.mem_erase.mp hρ
          have hρlen : ρ.length = m * r := mem_stringsOfLength.mp hρS
          have hnot_pref : ¬ ρ <+: σ_last := fun hp ↦ hρne (by
            have := List.prefix_iff_eq_take.mp hp; rwa [hρlen] at this)
          obtain ⟨M_mid, A_in, hA_sub, hA_ne, hsm_mid, hdom, hcatch, hvar⟩ :=
            hvar' r hrl ρ hρS List.nil_prefix ⟨σ_last, hσl_len, hσl_not, hnot_pref⟩
          have hcv := condVarVec_stringsOfLength_ge_of_shift_dom hΔ hδ_pos.le hδ_sq hA_sub hA_ne
            hsm_mid hM_sm hdom hcatch hvar fun u hu ↦ hGood'.2.2.2.2.2 hne' (ρ ++ u) (by
              rw [List.length_append, hρlen, hu]; calc m * r + m = m * (r + 1) := by ring
                _ ≤ m * l := Nat.mul_le_mul_left m hrl)
          rwa [filter_stringsOfLength_prefix_eq hρlen, condVarVec_image_append M_end ρ
            (IsPrefixFree.of_length_eq m fun _ h ↦ mem_stringsOfLength.mp h)]
        have hsub_er := Finset.erase_subset bad (stringsOfLength (m * r))
        have hcard_er : (2 : ℝ) ^ (m * r) - 1 ≤
            (((stringsOfLength (m * r)).erase bad).card : ℝ) := by
          have hc : ((2 ^ (m * r) - 1 : ℕ) : ℝ) ≤
              (((stringsOfLength (m * r)).erase bad).card : ℝ) := by
            exact_mod_cast (by simpa [card_stringsOfLength] using
              Finset.pred_card_le_card_erase (s := stringsOfLength (m * r)) (a := bad))
          rwa [Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
            Nat.cast_one] at hc
        have hpow_le_half : (2 : ℝ)⁻¹ ^ (m * r) ≤ 1 / 2 := (pow_le_pow_of_le_one (by positivity)
          (by norm_num) (Nat.mul_pos hm hr1)).trans_eq (by norm_num)
        calc c_var ≤ (1 - (2 : ℝ)⁻¹ ^ (m * r)) * ((2 : ℝ)⁻¹ ^ m * (Δ / 4)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ((2 : ℝ) ^ (m * r) * (2 : ℝ)⁻¹ ^ (m * r) - (2 : ℝ)⁻¹ ^ (m * r)) *
                ((2 : ℝ)⁻¹ ^ m * (Δ / 4)) := by rw [two_pow_mul_inv']
          _ = ((2 : ℝ) ^ (m * r) - 1) * (2 : ℝ)⁻¹ ^ (m * r) * ((2 : ℝ)⁻¹ ^ m * (Δ / 4)) := by ring
          _ ≤ (((stringsOfLength (m * r)).erase bad).card : ℝ) * (2 : ℝ)⁻¹ ^ (m * r) *
                ((2 : ℝ)⁻¹ ^ m * (Δ / 4)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_er (by positivity)) (by positivity)
          _ = ∑ ρ ∈ (stringsOfLength (m * r)).erase bad,
                ((2 : ℝ)⁻¹ ^ m * (Δ / 4)) * (2 : ℝ)⁻¹ ^ ρ.length := by
              rw [Finset.sum_congr rfl fun ρ hρ ↦ by rw [mem_stringsOfLength.mp (hsub_er hρ)],
                Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ ρ ∈ (stringsOfLength (m * r)).erase bad,
                condVarVec M_end ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ)) *
                  (2 : ℝ)⁻¹ ^ ρ.length :=
              Finset.sum_le_sum fun ρ hρ ↦
                mul_le_mul_of_nonneg_right (hgood_var ρ hρ) (by positivity)
          _ ≤ strIntegral (stringsOfLength (m * r)) (fun ρ ↦ condVarVec M_end
                ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ))) := by
              rw [strIntegral_def]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun _ _ _ ↦
                mul_nonneg (condVarVec_nonneg _ _) (by positivity)
      have hsum_lb : ((l : ℝ) - 1) * c_var ≤ ∑ r ∈ Finset.range l,
          strIntegral (stringsOfLength (m * r)) (fun ρ ↦ condVarVec M_end
            ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ))) :=
        calc ((l : ℝ) - 1) * c_var = ∑ _r ∈ Finset.Ico 1 l, c_var := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                Nat.cast_sub (le_trans (by decide) (le_max_left 2 l₀)), Nat.cast_one]
          _ ≤ ∑ r ∈ Finset.Ico 1 l, strIntegral (stringsOfLength (m * r)) (fun ρ ↦ condVarVec M_end
                ((stringsOfLength (m * (r + 1))).filter (fun σ ↦ ρ <+: σ))) :=
              Finset.sum_le_sum hstep_lb
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_range.mpr
              (Finset.mem_Ico.mp hr).2)
              fun _ _ _ ↦ strIntegral_nonneg fun _ _ ↦ condVarVec_nonneg _ _
      linarith
  · obtain ⟨hGood', hlt1', _, _, hcov', _⟩ := hfil
    have hcard : 2 ^ n ≤ (playedStrings h').length :=
      calc 2 ^ n = (stringsOfLength n).card := (card_stringsOfLength n).symm
        _ ≤ (playedStrings h').toFinset.card := Finset.card_le_card fun x hx ↦
            List.mem_toFinset.mpr (hcov' x (mem_stringsOfLength.mp hx) List.nil_prefix)
        _ = (playedStrings h').length := List.toFinset_card_of_nodup hGood'.2.1
    dsimp only [n] at hcard; omega
end Papers.arxiv_2112_14416
