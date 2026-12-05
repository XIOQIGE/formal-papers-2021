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

public import Papers.arxiv_2112_14416.GameVarianceReduction

/-!
# Multi-Coordinate Variance and Catching Reductions

Formalizes the multi-coordinate induction reducing `k`-coordinate `ClassVarianceWins` and
`ClassCatchWins` games to `1`-coordinate variance games `ClassVarianceWins ![𝓜 j] a Δ m`
(Subsection 3.3 `\label{singsec100}` Strategy `$k=k$` and Section 4 Claim 4.7
`\label{singgenclaim0}`).

1. **Variance-game coordinate isolation**: if `condVarVec` stays below `Δ`, all coordinates remain
   within `Δ_hat` of their values on `σ₀`, allowing Phase 1 (`Fin.tail 𝓜` on the second half-block)
   followed by Phase 2 (`![𝓜 0]` on unplayed first-half blocks) to force a type-(a) win.
2. **Multi-coordinate theorems (`classCatchWins_of_fin_one`, `classVarianceWins_of_fin_one`)**:
   induces on `k` via `classRestrictedDynamicWins_of_classVarianceWins` and
   `classCatchWins_of_forall_restricted`.

## Main declarations

- `Papers.arxiv_2112_14416.classCatchWins_of_fin_one`
- `Papers.arxiv_2112_14416.classVarianceWins_of_fin_one`

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `partialsided5.tex`: Lemma `\label{singlem966}` (lines 489–494), Strategy `$k=k$` in Section
  `\label{singsec100}` (lines 553–635).
- `generalizebetting3combine.tex`: Claim `\label{singgenclaim0}` (lines 168–183).
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 1. Local Measure, Supermartingale, and Oscillation Helpers -/

private lemma two_pow_mul_inv' (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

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

private lemma supermartingale_root_ge_of_avoid_zero {m : ℕ} {f : List Bool → ℝ}
    (hf : IsSupermartingale f) {d : ℝ} (hd : 0 ≤ d)
    (hcov : ∀ r : List Bool, r.length = m → r ≠ List.replicate m false →
      ∃ r', r' <+: r ∧ d ≤ f r') : (1 - (2 : ℝ)⁻¹ ^ m) * d ≤ f [] := by
  classical
  let z0 := List.replicate m false
  let S := ((Finset.range (m + 1)).biUnion stringsOfLength).filter (fun v ↦ d ≤ f v ∨ v = z0)
  let F := S.filter (fun v ↦ ∀ w ∈ S, w <+: v → w = v)
  have hF_sub : F ⊆ S := Finset.filter_subset _ _
  have hF_pf : IsPrefixFree (F : Set (List Bool)) := fun u hu v hv huv ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 u (hF_sub (Finset.mem_coe.mp hu)) huv
  have hF_cov : (⋃ v ∈ (F : Set (List Bool)), PiNat.wordCylinder v) = Set.univ := by
    ext X; simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop, Finset.mem_coe]
    let r := prefixWord X m; have hr_len : r.length = m := length_prefixWord X m
    have hexS : ∃ u ∈ S, u <+: r := by
      by_cases hrz : r = z0
      · exact ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m,
          Finset.mem_range.mpr (Nat.lt_succ_self _), mem_stringsOfLength.mpr (by simp [z0])⟩,
          Or.inr rfl⟩, hrz ▸ List.prefix_refl z0⟩
      · obtain ⟨v, hv_pref, hvd⟩ := hcov r hr_len hrz
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v.length,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [r, hr_len] using hv_pref.length_le)),
          mem_stringsOfLength.mpr rfl⟩, Or.inl hvd⟩, hv_pref⟩
    obtain ⟨u₀, hu₀S, hu₀_pref⟩ := hexS
    obtain ⟨v, hvP, hv_min⟩ := (S.filter (· <+: r)).exists_min_image List.length
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hu₀_pref⟩⟩
    obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hvP
    exact ⟨v, Finset.mem_filter.mpr ⟨hvS, fun w hwS hwv ↦ hwv.eq_of_length (le_antisymm
      hwv.length_le (hv_min w (Finset.mem_filter.mpr ⟨hwS, hwv.trans hvr⟩)))⟩,
      (mem_wordCylinder_iff_isPrefix (by simpa [r, hr_len] using hvr.length_le)).mpr hvr⟩
  have hsum1 : ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length = 1 := by
    rw [← strSetMeasure_finset_eq_sum hF_pf, strSetMeasure_of_biUnion_eq_univ hF_cov]
  have hsum_er : 1 - (2 : ℝ)⁻¹ ^ m ≤ ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length := by
    by_cases hz : z0 ∈ F
    · have hadd := Finset.add_sum_erase F (fun v ↦ (2 : ℝ)⁻¹ ^ v.length) hz
      rw [hsum1] at hadd; simp only [z0, List.length_replicate] at hadd; linarith
    · rw [Finset.erase_eq_of_notMem hz, hsum1]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m by positivity]
  calc (1 - (2 : ℝ)⁻¹ ^ m) * d
      ≤ (∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length) * d := mul_le_mul_of_nonneg_right hsum_er hd
    _ = ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length * d := Finset.sum_mul _ _ _
    _ ≤ ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length * f v := Finset.sum_le_sum fun v hv ↦ by
        obtain ⟨hne, hvF⟩ := Finset.mem_erase.mp hv
        exact mul_le_mul_of_nonneg_left
          ((Finset.mem_filter.mp (hF_sub hvF)).2.resolve_right hne) (by positivity)
    _ ≤ ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * f v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun v _ _ ↦ mul_nonneg (by positivity) (hf.nonneg v)
    _ ≤ f [] := hf.sum_two_inv_pow_mul_le hF_pf

private lemma coord_diff_le_of_condVarVec_lt {k m : ℕ} {M : Fin k → List Bool → ℝ}
    {B : Finset (List Bool)} (hB : B ⊆ stringsOfLength m) {η : ℝ} (hη : 0 ≤ η)
    (hvar : condVarVec M B < (2 : ℝ)⁻¹ ^ m * η ^ 2) {σ₁ σ₂ : List Bool}
    (h₁ : σ₁ ∈ B) (h₂ : σ₂ ∈ B) (j : Fin k) : |M j σ₁ - M j σ₂| < 2 * η := by
  have hm_pos := strSetMeasure_finset_pos
    (IsPrefixFree.of_length_eq m fun _ hu ↦ mem_stringsOfLength.mp (hB hu)) ⟨σ₁, h₁⟩
  have hpt : ∀ σ ∈ B, |M j σ - condExpVec M B j| < η := fun σ hσ ↦ by
    have hterm : (2 : ℝ)⁻¹ ^ m * (M j σ - condExpVec M B j) ^ 2 ≤
        strIntegral B (fun x ↦ vecL2Sq (fun i ↦ M i x - condExpVec M B i)) := by
      rw [strIntegral_def, ← mem_stringsOfLength.mp (hB hσ)]
      refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦
        mul_nonneg (vecL2Sq_nonneg _) (by positivity)) hσ)
      rw [vecL2Sq_def, mul_comm]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦
        sq_nonneg (M i σ - condExpVec M B i)) (Finset.mem_univ j)) (by positivity)
    have hsq_le : (2 : ℝ)⁻¹ ^ m * (M j σ - condExpVec M B j) ^ 2 ≤ condVarVec M B := by
      rw [condVarVec_def]
      exact hterm.trans ((le_div_iff₀ hm_pos).mpr (mul_le_of_le_one_right
        (strIntegral_nonneg fun _ _ ↦ vecL2Sq_nonneg _) (strSetMeasure_le_one _)))
    have hsq_lt : (M j σ - condExpVec M B j) ^ 2 < η ^ 2 := by
      nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity]
    rwa [← abs_of_nonneg hη, ← sq_lt_sq]
  calc |M j σ₁ - M j σ₂|
      = |(M j σ₁ - condExpVec M B j) - (M j σ₂ - condExpVec M B j)| := by ring_nf
    _ ≤ |M j σ₁ - condExpVec M B j| + |M j σ₂ - condExpVec M B j| := abs_sub _ _
    _ < η + η := add_lt_add (hpt σ₁ h₁) (hpt σ₂ h₂)
    _ = 2 * η := by ring

private lemma wordListMeasure_le_add_of_take_subset {n₁ n₂ : ℕ}
    {A_out A_in : List (List Bool)} {σ₀ : List Bool} (_hσ₀ : σ₀.length = n₁ + n₂)
    (hA : ∀ x ∈ A_out, x = σ₀ ∨ (x.length = n₁ + n₂ ∧ x.take n₁ ∈ A_in)) :
    wordListMeasure (n₁ + n₂) A_out ≤ (2 : ℝ)⁻¹ ^ (n₁ + n₂) + wordListMeasure n₁ A_in := by
  let extSet : Finset (List Bool) :=
    insert σ₀ (A_in.toFinset.biUnion fun ρ ↦ (stringsOfLength n₂).image (ρ ++ ·))
  have hsub : A_out.toFinset ⊆ extSet := fun x hx ↦ by
    rcases hA x (List.mem_toFinset.mp hx) with rfl | ⟨hlen, htake⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x.take n₁,
        List.mem_toFinset.mpr htake, Finset.mem_image.mpr ⟨x.drop n₁,
          mem_stringsOfLength.mpr (by rw [List.length_drop, hlen]; omega),
          List.take_append_drop n₁ x⟩⟩)
  have hcard : A_out.dedup.length ≤ 1 + A_in.dedup.length * 2 ^ n₂ := by
    rw [dedup_length_eq_card', dedup_length_eq_card']
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le σ₀ _).trans ?_)
    have hbi : (A_in.toFinset.biUnion fun ρ ↦ (stringsOfLength n₂).image (ρ ++ ·)).card ≤
        A_in.toFinset.card * 2 ^ n₂ := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq (by simp [card_stringsOfLength]))
    omega
  rw [wordListMeasure_def, wordListMeasure_def, pow_add]
  have hcast : (A_out.dedup.length : ℝ) ≤ 1 + (A_in.dedup.length : ℝ) * (2 : ℝ) ^ n₂ := by
    exact_mod_cast hcard
  calc (A_out.dedup.length : ℝ) * ((2 : ℝ)⁻¹ ^ n₁ * (2 : ℝ)⁻¹ ^ n₂)
      ≤ (1 + (A_in.dedup.length : ℝ) * (2 : ℝ) ^ n₂) * ((2 : ℝ)⁻¹ ^ n₁ * (2 : ℝ)⁻¹ ^ n₂) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n₁ * (2 : ℝ)⁻¹ ^ n₂ +
          (A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n₁ * ((2 : ℝ) ^ n₂ * (2 : ℝ)⁻¹ ^ n₂) := by ring
    _ = (2 : ℝ)⁻¹ ^ n₁ * (2 : ℝ)⁻¹ ^ n₂ + (A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n₁ := by
        rw [two_pow_mul_inv', mul_one]

/-! ### 2. Multi-Coordinate Variance and Catching Reductions -/

private abbrev VarAllowed (m : ℕ) (A : List (List Bool)) (σ : List Bool) : Prop :=
  σ.length = m ∧ σ ∉ A

private abbrev VarValid {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (h : GameHistory k) (σ : List Bool) (M : Fin k → List Bool → ℝ) : Prop :=
  (∀ j, histCoord h M j ∈ 𝓜 j) ∧ ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)

private abbrev VarWin {k : ℕ} (m : ℕ) (a Δ : ℝ) (h : GameHistory k) : Prop :=
  ∃ hne : h ≠ [],
    1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
      Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset

private abbrev VarCost (m : ℕ) (A : List (List Bool)) : Prop := wordListMeasure m A < 1

private lemma classVarianceWins_zero (𝓜 : Fin 0 → Set (List (List Bool → ℝ))) (a : ℝ) :
    ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins 𝓜 a Δ m := by
  refine ⟨1, 1, one_pos, classVarianceWins_iff.mpr (CanWinFrom.step [false] ⟨rfl, by simp⟩
    (by simp [wordListMeasure_def]; norm_num) fun M ⟨_, hcatch⟩ ↦ ?_)⟩
  have h1 := hcatch [false] List.mem_cons_self; simp [vecL1Norm_def] at h1; linarith

private lemma classCatchWins_zero (𝓜 : Fin 0 → Set (List (List Bool → ℝ))) (c ε : ℝ)
    (hε : 0 < ε) : ∃ n : ℕ, ClassCatchWins 𝓜 c 1 n ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨n, classCatchWins_iff.mpr (CanWinFrom.step (List.replicate n false)
    ⟨List.length_replicate, by simp⟩ ?_ fun M ⟨_, hc⟩ ↦ ?_)⟩
  · rw [playedStrings_nil, wordListMeasure_def, dedup_length_eq_card']
    have hcard : ([List.replicate n false] : List (List Bool)).toFinset.card = 1 := by simp
    rw [hcard, Nat.cast_one, one_mul]
    exact hn.le
  · obtain ⟨_, _, h1⟩ := hc (List.replicate n false) List.mem_cons_self
    simp [vecL1Norm_def] at h1; linarith

private lemma classCatchWins_coord0 {k' : ℕ} {𝓜 : Fin (k' + 1) → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hsingle : ∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜 0] a Δ m) :
    ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins ![𝓜 0] c 1 n ε :=
  classCatchWins_of_forall_restricted (fun j ↦ by rw [Fin.eq_zero j]; exact hsm 0)
    (fun j ↦ by rw [Fin.eq_zero j]; exact hnd 0) (fun j ↦ by rw [Fin.eq_zero j]; exact hHom 0)
    (fun j ↦ by rw [Fin.eq_zero j]; exact hScale 0) (fun j ↦ by rw [Fin.eq_zero j]; exact hSub 0)
    fun a ha ↦ let ⟨_, _, hΔ, hw⟩ := hsingle a ha
      classRestrictedDynamicWins_of_classVarianceWins
        (fun j ↦ by rw [Fin.eq_zero j]; exact hsm 0) (fun j ↦ by rw [Fin.eq_zero j]; exact hnd 0)
        (fun j ↦ by rw [Fin.eq_zero j]; exact hHom 0)
        (fun j ↦ by rw [Fin.eq_zero j]; exact hSub 0) ha hΔ hw

private lemma low_var_coord_bounds {k' m : ℕ} {M₀ M_cur : Fin (k' + 1) → List Bool → ℝ}
    {σ₀ : List Bool} {A : List (List Bool)} {Δ_hat : ℝ} (hΔ : 0 ≤ Δ_hat)
    (hA_len : ∀ x ∈ A, x.length = m) (hσ₀_mem : σ₀ ∈ A)
    (hle₀ : ∀ j : Fin (k' + 1), M₀ j σ₀ ≤ M_cur j σ₀)
    (h1_σ₀ : 1 ≤ ∑ j : Fin (k' + 1), M₀ j σ₀)
    (hvar : condVarVec M_cur A.toFinset <
      (2 : ℝ)⁻¹ ^ m * (Δ_hat / (2 * ((k' + 1 : ℕ) : ℝ))) ^ 2)
    {x : List Bool} (hx : x ∈ A) :
    M₀ 0 σ₀ - Δ_hat ≤ M_cur 0 x ∧ 1 - M₀ 0 σ₀ - Δ_hat ≤ ∑ i : Fin k', M_cur i.succ x := by
  let η : ℝ := Δ_hat / (2 * ((k' + 1 : ℕ) : ℝ))
  have hη : 0 ≤ η := by positivity
  have hdiff : ∀ j : Fin (k' + 1), |M_cur j x - M_cur j σ₀| < 2 * η := fun j ↦
    coord_diff_le_of_condVarVec_lt (fun y hy ↦ mem_stringsOfLength.mpr
      (hA_len y (List.mem_toFinset.mp hy))) hη hvar (List.mem_toFinset.mpr hx)
      (List.mem_toFinset.mpr hσ₀_mem) j
  have hpt : ∀ j : Fin (k' + 1), M₀ j σ₀ - 2 * η ≤ M_cur j x := fun j ↦ by
    have ha := (abs_lt.mp (hdiff j)).1; linarith [hle₀ j]
  have hk_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
  have h2η_le : 2 * η ≤ Δ_hat := by
    rw [show 2 * η = Δ_hat / ((k' + 1 : ℕ) : ℝ) by dsimp only [η]; ring]
    exact div_le_self hΔ (by exact_mod_cast Nat.succ_pos k')
  refine ⟨by linarith [hpt 0], ?_⟩
  have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k'))) ↦ hpt i.succ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum_ge
  have hk2η : (k' : ℝ) * (2 * η) ≤ Δ_hat := by
    rw [show (k' : ℝ) * (2 * η) = ((k' : ℝ) / ((k' + 1 : ℕ) : ℝ)) * Δ_hat by
      dsimp only [η]; ring]
    exact mul_le_of_le_one_left hΔ ((div_le_one hk_pos).mpr (by exact_mod_cast Nat.le_succ k'))
  rw [Fin.sum_univ_succ] at h1_σ₀; linarith

private def GoodStepInv {k : ℕ} (M₀ : Fin k → List Bool → ℝ) (σ₀ : List Bool) (m : ℕ)
    (𝓜 : Fin k → Set (List (List Bool → ℝ))) (h : GameHistory k) : Prop :=
  h ≠ [] ∧ (∀ x ∈ playedStrings h, x.length = m) ∧ σ₀ ∈ playedStrings h ∧
  (∀ j, h.map (fun p ↦ p.2 j) ∈ 𝓜 j) ∧
  (∀ hne : h ≠ [], ∀ τ ∈ playedStrings h, 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j τ)) ∧
  (∀ hne : h ≠ [], ∀ j τ, M₀ j τ ≤ (h.getLast hne).2 j τ)

private lemma GoodStepInv.step {k m : ℕ} {M₀ : Fin k → List Bool → ℝ} {σ₀ : List Bool}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {h : GameHistory k} (hg : GoodStepInv M₀ σ₀ m 𝓜 h) {σ : List Bool} (hσ : σ.length = m)
    {M : Fin k → List Bool → ℝ} (h𝓜 : ∀ j, histCoord h M j ∈ 𝓜 j)
    (hcatch : ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) :
    GoodStepInv M₀ σ₀ m 𝓜 (h ++ [(σ, M)]) := by
  rcases hg with ⟨hne, hlen, hσ₀, _, _, hle₀⟩
  refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
    fun x hx ↦ (mem_playedStrings_append_singleton.mp hx).elim (hlen x) (· ▸ hσ),
    by simp [hσ₀], fun j ↦ by simpa [histCoord_def] using h𝓜 j, fun _ τ hτ ↦ ?_,
    fun _ j τ ↦ ?_⟩
  · rw [mem_playedStrings_append_singleton] at hτ
    simpa [List.getLast_append_singleton] using
      hcatch τ (hτ.elim (List.mem_cons_of_mem _) (· ▸ List.mem_cons_self))
  · simp only [List.getLast_append_singleton]
    refine (hle₀ hne j τ).trans ?_
    simpa using append_le_last' hnd (h₂ := [(σ, M)])
      (fun j ↦ by simpa [histCoord_def] using h𝓜 j) hne
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) j τ

private lemma GoodStepInv.mono_last {k m : ℕ} {M₀ : Fin k → List Bool → ℝ} {σ₀ : List Bool}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {h₁ h₂ : GameHistory k} (hext : ∃ h_ext, h₂ = h₁ ++ h_ext)
    (hg₂ : GoodStepInv M₀ σ₀ m 𝓜 h₂) (hne₁ : h₁ ≠ []) (hne₂ : h₂ ≠ []) (j : Fin k)
    (τ : List Bool) : (h₁.getLast hne₁).2 j τ ≤ (h₂.getLast hne₂).2 j τ := by
  rcases hext with ⟨h_ext, rfl⟩; exact append_le_last' hnd hg₂.2.2.2.1 hne₁ hne₂ j τ

private lemma canWinFrom_coord0_subgame {k' m_half : ℕ}
    {𝓜 : Fin (k' + 1) → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a Δ_hat c ε : ℝ} (hc_le1 : c ≤ 1) (hΔ_nn : 0 ≤ Δ_hat)
    {M₀ : Fin (k' + 1) → List Bool → ℝ} {σ₀ : List Bool}
    (h1_σ₀ : 1 ≤ ∑ j : Fin (k' + 1), M₀ j σ₀) (hs₀ : 0 < M₀ 0 σ₀ - Δ_hat)
    (hwin0 : ClassCatchWins ![𝓜 0] (c * (M₀ 0 σ₀ - Δ_hat)) (M₀ 0 σ₀ - Δ_hat) m_half ε)
    {ρ : List Bool} (hρ : ρ.length = m_half)
    {h_cur : GameHistory (k' + 1)} (hg : GoodStepInv M₀ σ₀ (m_half + m_half) 𝓜 h_cur)
    (hDisj : ∀ τ ∈ playedStrings h_cur, ¬ ρ <+: τ)
    (hcost_lt : wordListMeasure (m_half + m_half) (playedStrings h_cur) +
      (2 : ℝ)⁻¹ ^ m_half * ε < 1) :
    let m := m_half + m_half
    let Δ := (2 : ℝ)⁻¹ ^ m * (Δ_hat / (2 * ((k' + 1 : ℕ) : ℝ))) ^ 2
    CanWinFrom (VarAllowed m) (VarValid 𝓜)
      (fun h' ↦ VarWin m a Δ h' ∨
        (GoodStepInv M₀ σ₀ m 𝓜 h' ∧ (∃ h_ext, h' = h_cur ++ h_ext) ∧
          wordListMeasure m (playedStrings h') ≤
            wordListMeasure m (playedStrings h_cur) + (2 : ℝ)⁻¹ ^ m_half * ε ∧
          (∀ x ∈ playedStrings h', x ∈ playedStrings h_cur ∨ ρ <+: x) ∧
          ∀ hne' : h' ≠ [], ∃ r', r' <+: ρ ∧ c * (M₀ 0 σ₀ - Δ_hat) ≤ (h'.getLast hne').2 0 r'))
      (VarCost m) h_cur := by
  intro m Δ; let s₀ := M₀ 0 σ₀ - Δ_hat
  let proj0 : GameHistory (k' + 1) → GameHistory 1 := List.map fun p ↦ (p.1, ![p.2 0])
  have hps_proj : ∀ h : GameHistory (k' + 1), playedStrings (proj0 h) = playedStrings h :=
    fun h ↦ by simp [proj0, playedStrings_def, Function.comp_def]
  have hε_nn : 0 ≤ ε := by
    cases classCatchWins_iff.mp hwin0 with
    | win _ hc => exact (wordListMeasure_nonneg _ _).trans hc
    | step _ _ hc _ => exact (wordListMeasure_nonneg _ _).trans hc
  let CostOK_out : List (List Bool) → Prop := fun A ↦
    wordListMeasure m A ≤ wordListMeasure m (playedStrings h_cur) + (2 : ℝ)⁻¹ ^ m_half * ε
  let Phase2Out : GameHistory (k' + 1) → Prop := fun h' ↦
    GoodStepInv M₀ σ₀ m 𝓜 h' ∧ (∃ h_ext, h' = h_cur ++ h_ext) ∧
      wordListMeasure m (playedStrings h') ≤
        wordListMeasure m (playedStrings h_cur) + (2 : ℝ)⁻¹ ^ m_half * ε ∧
      (∀ x ∈ playedStrings h', x ∈ playedStrings h_cur ∨ ρ <+: x) ∧
      ∀ hne' : h' ≠ [], ∃ r', r' <+: ρ ∧ c * s₀ ≤ (h'.getLast hne').2 0 r'
  have hforce := canWinFrom_subgame_force (k := 1) (𝓜 := ![𝓜 0])
    (fun j ↦ by rw [Fin.eq_zero j]; exact hHom 0)
    (fun j ↦ by rw [Fin.eq_zero j]; exact hSub 0) hρ (proj0 h_cur)
    (by simpa [hps_proj] using hDisj) (fun A hA ↦ by simpa [CostOK_out, hps_proj] using hA)
    (classCatchWins_iff.mp hwin0)
  suffices ∀ h₁ : GameHistory 1,
      CanWinFrom (VarAllowed m)
        (fun h σ M ↦ (∀ j : Fin 1, histCoord h M j ∈ ![𝓜 0] j) ∧
          ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ s₀ ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h' ↦ ∃ h_sub : GameHistory 1, h' = proj0 h_cur ++ h_sub ∧
          (∀ p ∈ h_sub, ρ <+: p.1) ∧
          wordListMeasure m (playedStrings h_sub) ≤ (2 : ℝ)⁻¹ ^ m_half * ε ∧
          ((∃ hne : h' ≠ [], ∃ ρ', ρ' <+: ρ ∧ s₀ ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j ρ')) ∨
            ((∃ hne : shiftHistory ρ h_sub ≠ [],
                c * s₀ ≤ vecL1Norm (fun j ↦ ((shiftHistory ρ h_sub).getLast hne).2 j [])) ∧
              wordListMeasure m_half (playedStrings (shiftHistory ρ h_sub)) ≤ ε)))
        CostOK_out h₁ →
      ∀ h_cur' : GameHistory (k' + 1), h₁ = proj0 h_cur' →
        GoodStepInv M₀ σ₀ m 𝓜 h_cur' → (∃ h_ext, h_cur' = h_cur ++ h_ext) →
        CostOK_out (playedStrings h_cur') →
        CanWinFrom (VarAllowed m) (VarValid 𝓜) (fun h' ↦ VarWin m a Δ h' ∨ Phase2Out h')
          (VarCost m) h_cur' from
    this (proj0 h_cur) (by simpa only [m, s₀, CostOK_out, inv_pow] using hforce) h_cur rfl hg
      ⟨[], by simp⟩ (le_add_of_nonneg_right (mul_nonneg (by positivity) hε_nn))
  intro h₁ hw₁; induction hw₁ with
  | @win h₁ hw _ =>
    intro h_cur' hh_eq hg' hext' hcost'
    obtain ⟨h_sub₁, hh₁, hpref₁, _, hres⟩ := hw
    have hlt1 : wordListMeasure m (playedStrings h_cur') < 1 :=
      (show wordListMeasure m (playedStrings h_cur') ≤ _ from hcost').trans_lt hcost_lt
    have hdisj' : ∀ x ∈ playedStrings h_cur', x ∈ playedStrings h_cur ∨ ρ <+: x := fun x hx ↦ by
      rw [← hps_proj h_cur', ← hh_eq, hh₁, playedStrings_append, hps_proj, List.mem_append] at hx
      exact hx.elim Or.inl fun hsub ↦ let ⟨M₁, hM₁⟩ := mem_playedStrings.mp hsub
        Or.inr (hpref₁ (x, M₁) hM₁)
    refine CanWinFrom.win (Or.inr ⟨hg', hext', hcost', hdisj', fun hne' ↦ ?_⟩) hlt1
    have hsm0 : IsSupermartingale ((h_cur'.getLast hne').2 0) :=
      (hsm 0).isSupermartingale (hg'.2.2.2.1 0) (List.mem_map.mpr ⟨_, List.getLast_mem hne', rfl⟩)
    rcases hres with ⟨hne₁, ρ', hρ'p, hρ'n⟩ | ⟨⟨hne_s, hw_s⟩, _⟩
    · have hlast0 : (h₁.getLast hne₁).2 0 = (h_cur'.getLast hne').2 0 := by
        subst hh_eq; simp [proj0]
      have hnorm : vecL1Norm (fun j : Fin 1 ↦ (h₁.getLast hne₁).2 j ρ') =
          (h_cur'.getLast hne').2 0 ρ' := by
        simp [vecL1Norm_def, hlast0, abs_of_nonneg (hsm0.nonneg ρ')]
      exact ⟨ρ', hρ'p, (mul_le_of_le_one_left hs₀.le hc_le1).trans (hnorm ▸ hρ'n)⟩
    · have hsub_ne : h_sub₁ ≠ [] := fun h0 ↦ by simp [h0] at hne_s
      have h1 : (proj0 h_cur').getLast (mt List.map_eq_nil_iff.mp hne') =
          ((h_cur'.getLast hne').1, ![(h_cur'.getLast hne').2 0]) := List.getLast_map _
      have h2 : (proj0 h_cur').getLast (mt List.map_eq_nil_iff.mp hne') =
          (proj0 h_cur ++ h_sub₁).getLast (List.append_ne_nil_of_right_ne_nil _ hsub_ne) := by
        simp only [← hh_eq, hh₁]
      rw [List.getLast_append_of_ne_nil _ hsub_ne] at h2
      have hlast0 : (h_sub₁.getLast hsub_ne).2 0 = (h_cur'.getLast hne').2 0 := by
        simpa using congrArg (fun p : List Bool × (Fin 1 → List Bool → ℝ) ↦ p.2 0)
          (h2.symm.trans h1)
      have hnorm : vecL1Norm (fun j : Fin 1 ↦ ((shiftHistory ρ h_sub₁).getLast hne_s).2 j []) =
          (h_cur'.getLast hne').2 0 ρ := by
        simp [vecL1Norm_def, shiftHistory_def, hlast0, abs_of_nonneg (hsm0.nonneg ρ)]
      exact ⟨ρ, List.prefix_refl ρ, hnorm ▸ hw_s⟩
  | @step h₁ σ ha hc _ ih =>
    intro h_cur' hh_eq hg' hext' _
    have ha' : σ.length = m ∧ σ ∉ playedStrings h_cur' := by simpa [hh_eq, hps_proj] using ha
    have hc_cost : CostOK_out (σ :: playedStrings h_cur') := by simpa [hh_eq, hps_proj] using hc
    have hlt1 : wordListMeasure m (σ :: playedStrings h_cur') < 1 :=
      (show wordListMeasure m (σ :: playedStrings h_cur') ≤ _ from hc_cost).trans_lt hcost_lt
    refine CanWinFrom.step σ ha' hlt1 fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    let h_next := h_cur' ++ [(σ, M)]
    have hg_next : GoodStepInv M₀ σ₀ m 𝓜 h_next := hg'.step hnd ha'.1 h𝓜 hcatch
    have hcost_next : CostOK_out (playedStrings h_next) := by
      simpa only [CostOK_out, h_next, playedStrings_append, playedStrings_cons, playedStrings_nil,
        wordListMeasure_append_singleton] using hc_cost
    have hlt_next : wordListMeasure m (playedStrings h_next) < 1 :=
      (show wordListMeasure m (playedStrings h_next) ≤ _ from hcost_next).trans_lt hcost_lt
    by_cases hvar : Δ ≤ condVarVec M (playedStrings h_next).toFinset
    · exact CanWinFrom.win (Or.inl ⟨hg_next.1, Or.inr (by simpa [h_next] using hvar)⟩) hlt_next
    · have hvar_lt := lt_of_not_ge hvar
      have hM_low : ∀ x ∈ playedStrings h_next, s₀ ≤ M 0 x := fun x hx ↦
        (low_var_coord_bounds hΔ_nn hg_next.2.1 hg_next.2.2.1
          (fun j ↦ by simpa [h_next] using hg_next.2.2.2.2.2 hg_next.1 j σ₀) h1_σ₀
          hvar_lt hx).1
      let M₁ : Fin 1 → List Bool → ℝ := ![M 0]
      have hValid₁ : (∀ j : Fin 1, histCoord h₁ M₁ j ∈ ![𝓜 0] j) ∧
          ∀ τ ∈ σ :: playedStrings h₁, ∃ τ', τ' <+: τ ∧ s₀ ≤ vecL1Norm (fun j ↦ M₁ j τ') := by
        refine ⟨fun j ↦ ?_, fun τ hτ ↦ ?_⟩
        · rw [Fin.eq_zero j]; subst hh_eq
          simpa [proj0, histCoord_def, M₁, Function.comp_def] using h𝓜 0
        · have hτ_next : τ ∈ playedStrings h_next := by
            rw [hh_eq, hps_proj] at hτ
            rw [mem_playedStrings_append_singleton]
            exact (List.mem_cons.mp hτ).elim Or.inr Or.inl
          have hM_sm0 : IsSupermartingale (M 0) :=
            (hsm 0).isSupermartingale (h𝓜 0) (M := M 0) (by simp [histCoord_def])
          exact ⟨τ, List.prefix_refl τ, by
            simpa [vecL1Norm_def, M₁, abs_of_nonneg (hM_sm0.nonneg τ)] using hM_low τ hτ_next⟩
      obtain ⟨h_ext, hh_c⟩ := hext'
      exact ih M₁ hValid₁ h_next (by simp [proj0, hh_eq, h_next, M₁]) hg_next
        ⟨h_ext ++ [(σ, M)], by dsimp only [h_next]; rw [hh_c, List.append_assoc]⟩ hcost_next

private lemma phase1_tail_sim {k' m_half : ℕ} (hm : 4 ≤ m_half)
    {𝓜 : Fin (k' + 1) → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a Δ_hat c ε s₁ : ℝ} (hΔ_nn : 0 ≤ Δ_hat)
    (hcost_bnd : (2 : ℝ)⁻¹ ^ (m_half + m_half) + ε < 1)
    {M₀ : Fin (k' + 1) → List Bool → ℝ} {σ₀ : List Bool}
    (hσ₀_len : σ₀.length = m_half + m_half)
    (hσ₀_drop : σ₀.drop m_half = List.replicate m_half false)
    (h1_σ₀ : 1 ≤ ∑ j : Fin (k' + 1), M₀ j σ₀)
    (hs₁_eq : s₁ = 1 - M₀ 0 σ₀ - Δ_hat) (_hs₁ : 0 < s₁)
    (hwin1 : ClassCatchWins (Fin.tail 𝓜) (c * s₁) s₁ m_half ε)
    {h_start : GameHistory (k' + 1)} (hg₀ : GoodStepInv M₀ σ₀ (m_half + m_half) 𝓜 h_start)
    (hps₀ : playedStrings h_start = [σ₀]) :
    let m := m_half + m_half
    let Δ := (2 : ℝ)⁻¹ ^ m * (Δ_hat / (2 * ((k' + 1 : ℕ) : ℝ))) ^ 2
    CanWinFrom (VarAllowed m) (VarValid 𝓜)
      (fun h' ↦ VarWin m a Δ h' ∨
        (GoodStepInv M₀ σ₀ m 𝓜 h' ∧ ∃ A_tilde : List (List Bool),
          (∀ ρ ∈ A_tilde, ρ.length = m_half) ∧ wordListMeasure m_half A_tilde ≤ ε ∧
          (∀ x ∈ playedStrings h', x = σ₀ ∨ (x.length = m ∧ x.take m_half ∈ A_tilde)) ∧
          (∀ ρ ∈ A_tilde, ∀ u ∈ stringsOfLength m_half, ρ ++ u ∈ playedStrings h') ∧
          ∀ hne' : h' ≠ [], c * s₁ ≤ ∑ i : Fin k', (h'.getLast hne').2 i.succ []))
      (VarCost m) h_start := by
  intro m Δ
  let Phase1Out : GameHistory (k' + 1) → Prop := fun h' ↦
    GoodStepInv M₀ σ₀ m 𝓜 h' ∧ ∃ A_tilde : List (List Bool),
      (∀ ρ ∈ A_tilde, ρ.length = m_half) ∧ wordListMeasure m_half A_tilde ≤ ε ∧
      (∀ x ∈ playedStrings h', x = σ₀ ∨ (x.length = m ∧ x.take m_half ∈ A_tilde)) ∧
      (∀ ρ ∈ A_tilde, ∀ u ∈ stringsOfLength m_half, ρ ++ u ∈ playedStrings h') ∧
      ∀ hne' : h' ≠ [], c * s₁ ≤ ∑ i : Fin k', (h'.getLast hne').2 i.succ []
  let SimInv (h_sim : GameHistory k') (h_cur : GameHistory (k' + 1)) : Prop :=
    GoodStepInv M₀ σ₀ m 𝓜 h_cur ∧ (∀ ρ ∈ playedStrings h_sim, ρ.length = m_half) ∧
    (∀ x ∈ playedStrings h_cur, x = σ₀ ∨ (x.length = m ∧ x.take m_half ∈ playedStrings h_sim)) ∧
    (∀ ρ ∈ playedStrings h_sim, ∀ u ∈ stringsOfLength m_half, ρ ++ u ∈ playedStrings h_cur) ∧
    (∀ i : Fin k', List.Sublist (h_sim.map fun p ↦ p.2 i) (h_cur.map fun p ↦ p.2 i.succ)) ∧
    (h_sim ≠ [] → ∃ hne_s : h_sim ≠ [], ∃ hne_c : h_cur ≠ [],
      ∀ i : Fin k', (h_sim.getLast hne_s).2 i = (h_cur.getLast hne_c).2 i.succ)
  suffices ∀ h_sim : GameHistory k',
      CanWinFrom (fun A ρ ↦ ρ.length = m_half ∧ ρ ∉ A)
        (fun h ρ M ↦ (∀ i, histCoord h M i ∈ (Fin.tail 𝓜) i) ∧
          ∀ τ ∈ ρ :: playedStrings h, ∃ τ', τ' <+: τ ∧ s₁ ≤ vecL1Norm (fun i ↦ M i τ'))
        (fun h ↦ ∃ hne : h ≠ [], c * s₁ ≤ vecL1Norm (fun i ↦ (h.getLast hne).2 i []))
        (fun A ↦ wordListMeasure m_half A ≤ ε) h_sim →
      ∀ h_cur : GameHistory (k' + 1), SimInv h_sim h_cur →
        CanWinFrom (VarAllowed m) (VarValid 𝓜) (fun h' ↦ VarWin m a Δ h' ∨ Phase1Out h')
          (VarCost m) h_cur from
    this [] (classCatchWins_iff.mp hwin1) h_start ⟨hg₀, by simp, fun x hx ↦ by
      rw [hps₀, List.mem_singleton] at hx; exact Or.inl hx,
      by simp, fun _ ↦ List.nil_sublist _, fun h ↦ False.elim (h rfl)⟩
  intro h_sim hwin_s; induction hwin_s with
  | @win h_sim hw hc =>
    intro h_cur ⟨hg_c, hlen_s, htake_c, hcov_c, _, hlast_c⟩
    obtain ⟨hne_s, hw_s⟩ := hw; obtain ⟨_, hne_c, hlast_eq⟩ := hlast_c hne_s
    have hcost_c : wordListMeasure m (playedStrings h_cur) < 1 :=
      (wordListMeasure_le_add_of_take_subset hσ₀_len htake_c).trans_lt (by linarith)
    refine CanWinFrom.win (Or.inr ⟨hg_c, playedStrings h_sim, hlen_s, hc, htake_c, hcov_c,
      fun _ ↦ ?_⟩) hcost_c
    have hsm_s : ∀ i : Fin k', IsSupermartingale ((h_sim.getLast hne_s).2 i) := fun i ↦ by
      rw [hlast_eq i]; exact (hsm i.succ).isSupermartingale (hg_c.2.2.2.1 i.succ)
        (List.mem_map.mpr ⟨_, List.getLast_mem hne_c, rfl⟩)
    have hnorm : vecL1Norm (fun i ↦ (h_sim.getLast hne_s).2 i []) =
        ∑ i : Fin k', (h_cur.getLast hne_c).2 i.succ [] := by
      rw [vecL1Norm_eq_sum_of_nonneg fun i ↦ (hsm_s i).nonneg []]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlast_eq i]
    simpa [hnorm] using hw_s
  | @step h_sim ρ ha_s hc_s _ ih_s =>
    intro h_cur ⟨hg_c, hlen_s, htake_c, hcov_c, hsub_c, _⟩
    let rem₀ := (wordsOfLength m_half).filter (fun u ↦ !decide (ρ ++ u = σ₀))
    have hne_rem : rem₀ ≠ [] := List.ne_nil_of_mem (a := List.replicate m_half true)
      (List.mem_filter.mpr ⟨mem_wordsOfLength.mpr (by simp), by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro heq
        have hd := congr_arg (List.drop m_half) heq; rw [List.drop_left' ha_s.1, hσ₀_drop] at hd
        have h0 := congr_arg (fun l : List Bool ↦ l[0]?) hd; simp [show 0 < m_half by omega] at h0⟩)
    let StepInv (done : List (List Bool)) (h_c : GameHistory (k' + 1)) : Prop :=
      GoodStepInv M₀ σ₀ m 𝓜 h_c ∧
      (∃ h_ext : GameHistory (k' + 1), h_c = h_cur ++ h_ext ∧ (done ≠ [] → h_ext ≠ [])) ∧
      (∀ u ∈ done, u.length = m_half ∧ ρ ++ u ∈ playedStrings h_c) ∧
      (∀ x ∈ playedStrings h_c, x = σ₀ ∨ (x.length = m ∧
        (x.take m_half ∈ playedStrings h_sim ∨ (x.take m_half = ρ ∧ x.drop m_half ∈ done)))) ∧
      (∀ ρ' ∈ playedStrings h_sim, ∀ u ∈ stringsOfLength m_half, ρ' ++ u ∈ playedStrings h_c) ∧
      (∀ i : Fin k', List.Sublist (h_sim.map fun p ↦ p.2 i) (h_c.map fun p ↦ p.2 i.succ))
    refine canWinFrom_bind_enum (P := fun u ↦ u.length = m_half ∧ ρ ++ u ≠ σ₀) (Inv := StepInv)
      (xs := rem₀) (fun u done h_c ⟨hu_len, hu_ne⟩ ⟨hg_cur, ⟨h_ext, hh_ext, hext_ne⟩,
        hdone_cov, hc_take, hc_cov, hc_sub⟩ hu_nd ↦ ?_) ((nodup_wordsOfLength m_half).filter _)
      (fun u hu ↦ by
        simp only [rem₀, List.mem_filter, mem_wordsOfLength, Bool.not_eq_true',
          decide_eq_false_iff_not] at hu
        exact hu)
      (fun u hu ↦ by simp only [List.not_mem_nil, not_false_eq_true])
      ⟨hg_c, ⟨[], by simp, fun h ↦ absurd rfl h⟩, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun x hx ↦ (htake_c x hx).imp id fun ⟨hl, ht⟩ ↦ ⟨hl, Or.inl ht⟩,
        hcov_c, hsub_c⟩ fun h_end he ↦ ?_
    · have hallow : VarAllowed m (playedStrings h_c) (ρ ++ u) :=
        ⟨by rw [List.length_append, ha_s.1, hu_len], fun hmem ↦ by
          rcases hc_take (ρ ++ u) hmem with heq | ⟨_, htk⟩
          · exact hu_ne heq
          · rw [List.take_left' ha_s.1, List.drop_left' ha_s.1] at htk
            exact htk.elim ha_s.2 fun ⟨_, hd⟩ ↦ hu_nd hd⟩
      have hcost : VarCost m ((ρ ++ u) :: playedStrings h_c) := by
        have hle := wordListMeasure_le_add_of_take_subset
          (A_out := (ρ ++ u) :: playedStrings h_c) (A_in := ρ :: playedStrings h_sim)
          hσ₀_len fun x hx ↦ (List.mem_cons.mp hx).elim
            (fun e ↦ Or.inr ⟨by rw [e, List.length_append, ha_s.1, hu_len],
              by rw [e, List.take_left' ha_s.1]; exact List.mem_cons_self⟩)
            (fun hx ↦ (hc_take x hx).imp id fun ⟨hl, htk⟩ ↦
              ⟨hl, htk.elim (List.mem_cons_of_mem _) fun ⟨ht, _⟩ ↦ ht ▸ List.mem_cons_self⟩)
        dsimp only [VarCost, m] at hle ⊢; linarith
      refine CanWinFrom.step (ρ ++ u) hallow hcost fun M ⟨h𝓜, hcatch⟩ ↦ ?_
      let h_next := h_c ++ [(ρ ++ u, M)]
      have hcost_next : VarCost m (playedStrings h_next) := by
        simpa [VarCost, h_next, wordListMeasure_append_singleton] using hcost
      refine CanWinFrom.win (Or.inr ⟨hg_cur.step hnd hallow.1 h𝓜 hcatch,
        ⟨h_ext ++ [(ρ ++ u, M)], by rw [hh_ext, List.append_assoc],
          fun _ ↦ List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩,
        fun u' hu' ↦ (List.mem_cons.mp hu').elim (fun e ↦ ⟨e ▸ hu_len, by simp [e]⟩)
          (fun hud ↦ ⟨(hdone_cov u' hud).1, by simp [(hdone_cov u' hud).2]⟩),
        fun x hx ↦ ?_, fun ρ' hρ' u' hu' ↦ by simp [hc_cov ρ' hρ' u' hu'],
        fun i ↦ by rw [List.map_append]; exact (hc_sub i).trans (List.sublist_append_left _ _)⟩)
        hcost_next
      rw [mem_playedStrings_append_singleton] at hx
      rcases hx with hx | rfl
      · exact (hc_take x hx).imp id fun ⟨hl, htk⟩ ↦
          ⟨hl, htk.imp id fun ⟨ht, hd⟩ ↦ ⟨ht, List.mem_cons_of_mem _ hd⟩⟩
      · exact Or.inr ⟨by rw [List.length_append, ha_s.1, hu_len],
          Or.inr ⟨List.take_left' ha_s.1, List.drop_left' ha_s.1 ▸ List.mem_cons_self⟩⟩
    · obtain ⟨hg_e, ⟨h_ext, hh_ext, hext_ne⟩, hdone_cov, he_take, he_cov, _⟩ := he
      have hcost_e : VarCost m (playedStrings h_end) := by
        have hle := wordListMeasure_le_add_of_take_subset
          (A_out := playedStrings h_end) (A_in := ρ :: playedStrings h_sim) hσ₀_len
          fun x hx ↦ (he_take x hx).imp id fun ⟨hl, htk⟩ ↦
            ⟨hl, htk.elim (List.mem_cons_of_mem _) fun ⟨ht, _⟩ ↦ ht ▸ List.mem_cons_self⟩
        dsimp only [VarCost, m] at hle ⊢; linarith
      let M_e := (h_end.getLast hg_e.1).2
      by_cases hvar : Δ ≤ condVarVec M_e (playedStrings h_end).toFinset
      · exact CanWinFrom.win (Or.inl ⟨hg_e.1, Or.inr hvar⟩) hcost_e
      · have hvar_lt := lt_of_not_ge hvar
        have hM_tail : ∀ x ∈ playedStrings h_end, s₁ ≤ ∑ i : Fin k', M_e i.succ x := fun x hx ↦ by
          rw [hs₁_eq]; exact (low_var_coord_bounds hΔ_nn hg_e.2.1 hg_e.2.2.1
            (fun j ↦ hg_e.2.2.2.2.2 hg_e.1 j σ₀) h1_σ₀ hvar_lt hx).2
        have hM_sm_tail : ∀ i : Fin k', IsSupermartingale (M_e i.succ) := fun i ↦
          (hsm i.succ).isSupermartingale (hg_e.2.2.2.1 i.succ)
            (List.mem_map.mpr ⟨_, List.getLast_mem hg_e.1, rfl⟩)
        have hcov_ρ : ∀ u ∈ stringsOfLength m_half, ρ ++ u ∈ playedStrings h_end := fun u hu ↦ by
          by_cases heq : ρ ++ u = σ₀
          · rw [heq]; exact hg_e.2.2.1
          · exact (hdone_cov u (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filter.mpr
              ⟨mem_wordsOfLength.mpr (mem_stringsOfLength.mp hu), by simp [heq]⟩)))).2
        have hext_ne' : h_ext ≠ [] := hext_ne (by simpa using hne_rem)
        have hsub_next : ∀ i : Fin k', List.Sublist (histCoord h_sim (fun j ↦ M_e j.succ) i)
            (h_end.map fun p ↦ p.2 i.succ) := fun i ↦ by
          rw [histCoord_def, hh_ext, List.map_append]
          have hm_last : M_e i.succ ∈ h_ext.map (fun p ↦ p.2 i.succ) := by
            rw [show M_e i.succ = (h_ext.getLast hext_ne').2 i.succ by
              simp [M_e, hh_ext, List.getLast_append_of_ne_nil _ hext_ne']]
            exact List.mem_map.mpr ⟨_, List.getLast_mem hext_ne', rfl⟩
          exact (hsub_c i).append (List.singleton_sublist.mpr hm_last)
        have h𝓜_s : ∀ i : Fin k', histCoord h_sim (fun j ↦ M_e j.succ) i ∈ (Fin.tail 𝓜) i :=
          fun i ↦ (hSub i.succ).mem_of_sublist (histCoord_ne_nil _ _ _) (hsub_next i)
            (hg_e.2.2.2.1 i.succ)
        have hcatch_s : ∀ τ ∈ ρ :: playedStrings h_sim,
            ∃ τ', τ' <+: τ ∧ s₁ ≤ vecL1Norm (fun i ↦ M_e i.succ τ') := fun τ hτ ↦
          ⟨τ, List.prefix_refl τ, by
            rw [vecL1Norm_eq_sum_of_nonneg fun i ↦ (hM_sm_tail i).nonneg τ]
            exact supermartingale_sum_block_ge hM_sm_tail (d := m_half) fun u hu ↦
              (List.mem_cons.mp hτ).elim (fun e ↦ hM_tail _ (e ▸ hcov_ρ u hu))
                (fun hτ' ↦ hM_tail _ (he_cov τ hτ' u hu))⟩
        refine ih_s (fun i ↦ M_e i.succ) ⟨h𝓜_s, hcatch_s⟩ h_end ⟨hg_e, fun ρ' hρ' ↦ ?_,
          fun x hx ↦ ?_, fun ρ' hρ' u hu ↦ ?_, fun i ↦ by simpa [histCoord_def] using hsub_next i,
          fun _ ↦ ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hg_e.1,
            fun i ↦ by simp [M_e]⟩⟩
        · rw [mem_playedStrings_append_singleton] at hρ'; exact hρ'.elim (hlen_s ρ') (· ▸ ha_s.1)
        · rw [mem_playedStrings_append_singleton]
          exact (he_take x hx).imp id fun ⟨hl, htk⟩ ↦ ⟨hl, htk.imp id fun ⟨ht, _⟩ ↦ ht⟩
        · rw [mem_playedStrings_append_singleton] at hρ'
          exact hρ'.elim (fun hρ' ↦ he_cov ρ' hρ' u hu) (· ▸ hcov_ρ u hu)

private lemma classVarianceWins_succ_of_catch {k' : ℕ}
    {𝓜 : Fin (k' + 1) → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (h0 : ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins ![𝓜 0] c 1 n ε)
    (htail : ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins (Fin.tail 𝓜) c 1 n ε) :
    ∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins 𝓜 a Δ m := by
  intro a ha
  let ε : ℝ := 1 / 8; let Δ_hat : ℝ := min (1 / 8) (1 / (16 * a))
  let c : ℝ := max (1 / 2) (1 - 1 / (8 * a))
  have hΔ_pos : 0 < Δ_hat := lt_min (by norm_num) (by positivity)
  have hΔ_le8 : Δ_hat ≤ 1 / 8 := min_le_left _ _
  have hΔ_lea : Δ_hat ≤ 1 / (16 * a) := min_le_right _ _
  have hc_ge : 1 / 2 ≤ c := le_max_left _ _
  have hc_lt1 : c < 1 := max_lt (by norm_num) (by linarith [show 0 < 1 / (8 * a) by positivity])
  have hc_lea : 1 - 1 / (8 * a) ≤ c := le_max_right _ _
  obtain ⟨n₀, hwin0_base⟩ := h0 c ε hc_lt1 (by norm_num)
  obtain ⟨n₁, hwin1_base⟩ := htail c ε hc_lt1 (by norm_num)
  obtain ⟨N_pow, hN_lt⟩ := exists_pow_lt_of_lt_one
    (show 0 < Δ_hat / 2 by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let m_half : ℕ := max 4 (max n₀ (max n₁ N_pow)); let m : ℕ := m_half + m_half
  let Δ : ℝ := (2 : ℝ)⁻¹ ^ m * (Δ_hat / (2 * ((k' + 1 : ℕ) : ℝ))) ^ 2
  have hm4 : 4 ≤ m_half := le_max_left _ _
  have hpow_half : (2 : ℝ)⁻¹ ^ m_half ≤ Δ_hat / 2 := (pow_le_pow_of_le_one (by positivity)
    (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))).trans hN_lt.le
  have hpow_m : (2 : ℝ)⁻¹ ^ m ≤ 1 / 256 := (pow_le_pow_of_le_one (by positivity) (by norm_num)
    (show 8 ≤ m by omega)).trans_eq (by norm_num)
  have hcost_bnd : (2 : ℝ)⁻¹ ^ m + ε < 1 := by dsimp only [ε]; linarith
  have hwin0_len : ClassCatchWins ![𝓜 0] c 1 m_half ε :=
    classCatchWins_mono_length (fun j ↦ by rw [Fin.eq_zero j]; exact hsm 0)
      (fun j ↦ by rw [Fin.eq_zero j]; exact hSub 0)
      (le_trans (le_max_left _ _) (le_max_right _ _)) hwin0_base
  have hwin1_len : ClassCatchWins (Fin.tail 𝓜) c 1 m_half ε :=
    classCatchWins_mono_length (fun i ↦ hsm i.succ) (fun i ↦ hSub i.succ)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hwin1_base
  refine ⟨m, Δ, by positivity, classVarianceWins_iff.mpr ?_⟩
  let ρ₀ := List.replicate m_half false; let σ₀ := ρ₀ ++ ρ₀
  have hρ₀_len : ρ₀.length = m_half := List.length_replicate
  have hσ₀_len : σ₀.length = m := by simp [σ₀, ρ₀, m]
  have hσ₀_drop : σ₀.drop m_half = ρ₀ := List.drop_left' hρ₀_len
  have hσ₀_take : σ₀.take m_half = ρ₀ := List.take_left' hρ₀_len
  refine CanWinFrom.step σ₀ ⟨hσ₀_len, by simp⟩ ?_ fun M₀ ⟨h𝓜₀, hcatch₀⟩ ↦ ?_
  · rw [playedStrings_nil, wordListMeasure_def, dedup_length_eq_card']
    have hcard : ([σ₀] : List (List Bool)).toFinset.card = 1 := by simp
    rw [hcard, Nat.cast_one, one_mul]; linarith
  let h₀ : GameHistory (k' + 1) := [(σ₀, M₀)]
  have hg₀ : GoodStepInv M₀ σ₀ m 𝓜 h₀ := ⟨List.cons_ne_nil _ _, fun x hx ↦ by
    rw [show playedStrings h₀ = [σ₀] by simp [h₀], List.mem_singleton] at hx; exact hx ▸ hσ₀_len,
    by simp [h₀], fun j ↦ by simpa [h₀, histCoord_def] using h𝓜₀ j,
    fun _ τ hτ ↦ by simpa [h₀] using hcatch₀ τ (by simpa [h₀] using hτ),
    fun _ j τ ↦ by simp [h₀]⟩
  have hM₀_sm : ∀ j : Fin (k' + 1), IsSupermartingale (M₀ j) := fun j ↦
    (hsm j).isSupermartingale (h𝓜₀ j) (by simp [histCoord_def])
  have h1_σ₀ : 1 ≤ ∑ j : Fin (k' + 1), M₀ j σ₀ := by
    simpa [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hM₀_sm j).nonneg σ₀] using
      hcatch₀ σ₀ List.mem_cons_self
  let c₀ : ℝ := M₀ 0 σ₀; let s₀ : ℝ := c₀ - Δ_hat; let s₁ : ℝ := 1 - c₀ - Δ_hat
  have finish_win : ∀ (h_fin : GameHistory (k' + 1)) (hg_f : GoodStepInv M₀ σ₀ m 𝓜 h_fin),
      wordListMeasure m (playedStrings h_fin) ≤ 1 / 2 →
      (∀ hne : h_fin ≠ [], condVarVec (h_fin.getLast hne).2 (playedStrings h_fin).toFinset < Δ →
        c - (5 / 2) * Δ_hat ≤ vecL1Norm (fun j ↦ (h_fin.getLast hne).2 j [])) →
      CanWinFrom (VarAllowed m) (VarValid 𝓜) (VarWin m a Δ) (VarCost m) h_fin := by
    intro h_fin hg_f hmeas_f hnorm_f
    have hlt1 : wordListMeasure m (playedStrings h_fin) < 1 := hmeas_f.trans_lt (by norm_num)
    by_cases hvar : Δ ≤ condVarVec (h_fin.getLast hg_f.1).2 (playedStrings h_fin).toFinset
    · exact CanWinFrom.win ⟨hg_f.1, Or.inr hvar⟩ hlt1
    · refine CanWinFrom.win ⟨hg_f.1, Or.inl ?_⟩ hlt1
      have hlb := hnorm_f hg_f.1 (lt_of_not_ge hvar)
      have h1a : (1 / a) * (1 / 2) ≤ (1 / a) * (1 - wordListMeasure m (playedStrings h_fin)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 1 / (8 * a) + (5 / 2) * (1 / (16 * a)) ≤ (1 / a) * (1 / 2) := by
        rw [show 1 / (8 * a) + (5 / 2) * (1 / (16 * a)) = (9 / 32) * (1 / a) by ring,
          show (1 / a) * (1 / 2) = (16 / 32) * (1 / a) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
  have afterPhase1 : ∀ (h_mid : GameHistory (k' + 1)) (A_tilde : List (List Bool)),
      GoodStepInv M₀ σ₀ m 𝓜 h_mid → (∀ ρ ∈ A_tilde, ρ.length = m_half) →
      wordListMeasure m_half A_tilde ≤ ε →
      (∀ x ∈ playedStrings h_mid, x = σ₀ ∨ (x.length = m ∧ x.take m_half ∈ A_tilde)) →
      (∀ ρ ∈ A_tilde, ∀ u ∈ stringsOfLength m_half, ρ ++ u ∈ playedStrings h_mid) →
      (∀ hne : h_mid ≠ [], max 0 (c * s₁) ≤ ∑ i : Fin k', (h_mid.getLast hne).2 i.succ []) →
      CanWinFrom (VarAllowed m) (VarValid 𝓜) (VarWin m a Δ) (VarCost m) h_mid := by
    intro h_mid A_tilde hg_mid hA_len hA_meas hmid_take hmid_cov htail_lb
    by_cases hs₀_pos : 0 < s₀
    · have hwin0_sc : ClassCatchWins ![𝓜 0] (c * s₀) s₀ m_half ε := by
        simpa only [one_mul] using
          classCatchWins_scale (fun j ↦ by rw [Fin.eq_zero j]; exact hScale 0) hs₀_pos hwin0_len
      let rem₀ := (wordsOfLength m_half).filter (fun ρ ↦ !decide (ρ ∈ A_tilde ∨ ρ = ρ₀))
      let Phase2Inv (done : List (List Bool)) (h_cur : GameHistory (k' + 1)) : Prop :=
        GoodStepInv M₀ σ₀ m 𝓜 h_cur ∧ (∃ h_ext, h_cur = h_mid ++ h_ext) ∧
        (∀ ρ ∈ done, ρ.length = m_half) ∧ (∀ x ∈ playedStrings h_cur, x = σ₀ ∨
          (x.length = m ∧ (x.take m_half ∈ A_tilde ∨ x.take m_half ∈ done))) ∧
        wordListMeasure m (playedStrings h_cur) ≤
          (2 : ℝ)⁻¹ ^ m + ε + (done.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ m_half * ε ∧
        (∀ hne : h_cur ≠ [], ∀ ρ ∈ done, ∃ r', r' <+: ρ ∧ c * s₀ ≤ (h_cur.getLast hne).2 0 r')
      refine canWinFrom_bind_enum (P := fun ρ ↦ ρ.length = m_half ∧ ρ ∉ A_tilde ∧ ρ ≠ ρ₀)
        (Inv := Phase2Inv) (xs := rem₀) (fun ρ done h_cur ⟨hρ_len, hρ_A, hρ_ne0⟩
          ⟨hg_cur, hext_m, hdone_len, htake_c, hmeas_c, hdone_lb⟩ hρ_nd ↦ ?_)
        ((nodup_wordsOfLength m_half).filter _)
        (fun ρ hρ ↦ by
          simp only [rem₀, List.mem_filter, mem_wordsOfLength, Bool.not_eq_true',
            decide_eq_false_iff_not, not_or] at hρ
          exact hρ)
        (fun _ _ ↦ List.not_mem_nil) ⟨hg_mid, ⟨[], by simp⟩, by simp,
          fun x hx ↦ (hmid_take x hx).imp id fun ⟨hl, ht⟩ ↦ ⟨hl, Or.inl ht⟩,
          by have hle : wordListMeasure m (playedStrings h_mid) ≤
               (2 : ℝ)⁻¹ ^ (m_half + m_half) + wordListMeasure m_half A_tilde :=
               wordListMeasure_le_add_of_take_subset hσ₀_len hmid_take
             simp only [List.dedup_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
             exact hle.trans (add_le_add (le_of_eq (by simp [m])) hA_meas),
          fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩ fun h_end he ↦ ?_
      · have hDisj : ∀ τ ∈ playedStrings h_cur, ¬ ρ <+: τ := fun τ hτ hp ↦ by
          have h1 := List.prefix_iff_eq_take.mp hp
          rcases htake_c τ hτ with rfl | ⟨_, htk⟩
          · rw [hρ_len, hσ₀_take] at h1; exact hρ_ne0 h1
          · rw [hρ_len] at h1
            exact htk.elim (fun ha' ↦ hρ_A (h1 ▸ ha')) (fun hd' ↦ hρ_nd (h1 ▸ hd'))
        have hdone_ins : done.dedup.length + 1 ≤ 2 ^ m_half := by
          rw [dedup_length_eq_card', ← card_stringsOfLength m_half, ← Finset.card_insert_of_notMem
            (show ρ ∉ done.toFinset by simpa using hρ_nd)]
          exact Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨mem_stringsOfLength.mpr hρ_len, fun x hx ↦
              mem_stringsOfLength.mpr (hdone_len x (List.mem_toFinset.mp hx))⟩)
        have hcost_lt : wordListMeasure m (playedStrings h_cur) + (2 : ℝ)⁻¹ ^ m_half * ε < 1 := by
          have hcast_le : ((done.dedup.length : ℝ) + 1) ≤ (2 ^ m_half : ℕ) := by
            exact_mod_cast hdone_ins
          have hcast := (mul_le_mul_of_nonneg_right hcast_le
            (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m_half)).trans_eq
              (by rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv'])
          nlinarith [show (0 : ℝ) ≤ ε by norm_num]
        refine canWinFrom_bind (canWinFrom_coord0_subgame (a := a) hsm hnd hHom hSub hc_lt1.le
          hΔ_pos.le h1_σ₀ hs₀_pos hwin0_sc hρ_len hg_cur hDisj hcost_lt) fun h' hw' hcost' ↦ ?_
        rcases hw' with hw_win | ⟨hg', ⟨h_ext', hh'⟩, hmeas', hdisj', hρ_lb'⟩
        · exact CanWinFrom.win (Or.inl hw_win) hcost'
        · refine CanWinFrom.win (Or.inr ⟨hg', ?_, fun u hu ↦ (List.mem_cons.mp hu).elim
            (· ▸ hρ_len) (hdone_len u), fun x hx ↦ (hdisj' x hx).elim (fun hxc ↦
              (htake_c x hxc).imp id fun ⟨hl, ht⟩ ↦ ⟨hl, ht.imp id (List.mem_cons_of_mem _)⟩)
              (fun hp ↦ Or.inr ⟨hg'.2.1 x hx, Or.inr (List.mem_cons.mpr (Or.inl (by
                have ht := List.prefix_iff_eq_take.mp hp; exact (hρ_len ▸ ht).symm)))⟩),
            ?_, fun hne' u hu ↦ ?_⟩) hcost'
          · rcases hext_m with ⟨h_ext0, rfl⟩
            exact ⟨h_ext0 ++ h_ext', by rw [hh', List.append_assoc]⟩
          · rw [List.dedup_cons_of_notMem hρ_nd, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
          · rcases List.mem_cons.mp hu with rfl | hu_d
            · exact hρ_lb' hne'
            · obtain ⟨r', hr'p, hr'lb⟩ := hdone_lb hg_cur.1 u hu_d
              exact ⟨r', hr'p,
                hr'lb.trans (GoodStepInv.mono_last hnd ⟨h_ext', hh'⟩ hg' hg_cur.1 hne' 0 r')⟩
      · obtain ⟨hg_e, hext_m, hdone_len, _, hmeas_c, hdone_lb⟩ := he
        have hdone_card : (rem₀.reverse ++ []).dedup.length ≤ 2 ^ m_half := by
          rw [dedup_length_eq_card', ← card_stringsOfLength m_half]
          exact Finset.card_le_card fun ρ hρ ↦
            mem_stringsOfLength.mpr (hdone_len ρ (List.mem_toFinset.mp hρ))
        have hdone_meas : ((rem₀.reverse ++ []).dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ m_half * ε ≤ ε := by
          have hcast_le : ((rem₀.reverse ++ []).dedup.length : ℝ) ≤ (2 ^ m_half : ℕ) := by
            exact_mod_cast hdone_card
          have h1 := (mul_le_mul_of_nonneg_right hcast_le
            (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m_half)).trans_eq
              (by rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv'])
          nlinarith [show (0 : ℝ) ≤ ε by norm_num]
        have hmeas_le_half : wordListMeasure m (playedStrings h_end) ≤ 1 / 2 := by
          dsimp only [ε] at hmeas_c hdone_meas; linarith
        refine finish_win h_end hg_e hmeas_le_half fun hne hvar ↦ ?_
        let M_fin := (h_end.getLast hne).2
        have hM_sm : ∀ j, IsSupermartingale (M_fin j) := fun j ↦
          (hsm j).isSupermartingale (hg_e.2.2.2.1 j)
            (List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩)
        have hcov0 : ∀ ρ : List Bool, ρ.length = m_half → ρ ≠ ρ₀ →
            ∃ r', r' <+: ρ ∧ c * s₀ ≤ M_fin 0 r' := fun ρ hρ hne0 ↦ by
          by_cases hA : ρ ∈ A_tilde
          · refine ⟨ρ, List.prefix_refl ρ, (mul_le_of_le_one_left hs₀_pos.le hc_lt1.le).trans ?_⟩
            have hs_ge := supermartingale_sum_block_ge (ι := Fin 1) (M := ![M_fin 0])
              (fun j ↦ by rw [Fin.eq_zero j]; exact hM_sm 0) (ρ := ρ) (d := m_half) (c := s₀)
              fun u hu ↦ by
                have hmem_cur : ρ ++ u ∈ playedStrings h_end := by
                  rcases hext_m with ⟨h_ext, rfl⟩; simp [hmid_cov ρ hA u hu]
                have hpt : s₀ ≤ M_fin 0 (ρ ++ u) := (low_var_coord_bounds hΔ_pos.le hg_e.2.1
                  hg_e.2.2.1 (fun j ↦ hg_e.2.2.2.2.2 hne j σ₀) h1_σ₀ hvar hmem_cur).1
                simpa using hpt
            simpa using hs_ge
          · exact hdone_lb hne ρ (List.mem_append_left _ (List.mem_reverse.mpr
              (List.mem_filter.mpr ⟨mem_wordsOfLength.mpr hρ, by simp [hA, hne0]⟩)))
        have h0_ge := supermartingale_root_ge_of_avoid_zero (hM_sm 0)
          (mul_nonneg (by linarith) hs₀_pos.le) hcov0
        have htail_ge : max 0 (c * s₁) ≤ ∑ i : Fin k', M_fin i.succ [] :=
          (htail_lb hg_mid.1).trans (Finset.sum_le_sum fun i _ ↦
            GoodStepInv.mono_last hnd hext_m hg_e hg_mid.1 hne i.succ [])
        rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hM_sm j).nonneg [], Fin.sum_univ_succ]
        by_cases hs₁_pos : 0 < s₁
        · have hcs₀_le1 : c * s₀ ≤ 1 := (mul_le_mul hc_lt1.le
            (by dsimp only [s₀, s₁] at *; linarith) hs₀_pos.le zero_le_one).trans_eq (one_mul 1)
          have herr0 : (2 : ℝ)⁻¹ ^ m_half * (c * s₀) ≤ Δ_hat / 2 :=
            (mul_le_mul_of_nonneg_left hcs₀_le1 (by positivity)).trans (by linarith)
          have hcs1_eq : c * s₀ + c * s₁ = c * (1 - 2 * Δ_hat) := by dsimp only [s₀, s₁]; ring
          have h2c : c * (1 - 2 * Δ_hat) ≥ c - 2 * Δ_hat := by nlinarith
          have hmax : c * s₁ ≤ ∑ i : Fin k', M_fin i.succ [] :=
            (le_max_right 0 (c * s₁)).trans htail_ge
          linarith
        · have hs₁_le0 : s₁ ≤ 0 := le_of_not_gt hs₁_pos
          have hs₀_ge : 1 - 2 * Δ_hat ≤ s₀ := by dsimp only [s₀, s₁] at *; linarith
          have hmul1 : (1 - (2 : ℝ)⁻¹ ^ m_half) * (c * (1 - 2 * Δ_hat)) ≤
              (1 - (2 : ℝ)⁻¹ ^ m_half) * (c * s₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₀_ge (by linarith)) (by linarith)
          have hprod1 : c * (1 - 2 * Δ_hat) ≤ 1 := (mul_le_mul hc_lt1.le
            (by linarith) (by linarith) zero_le_one).trans_eq (one_mul 1)
          have herr : (2 : ℝ)⁻¹ ^ m_half * (c * (1 - 2 * Δ_hat)) ≤ Δ_hat / 2 :=
            (mul_le_mul_of_nonneg_left hprod1 (by positivity)).trans (by linarith)
          have htail_nn : 0 ≤ ∑ i : Fin k', M_fin i.succ [] := (le_max_left _ _).trans htail_ge
          nlinarith
    · have hs₀_le0 : s₀ ≤ 0 := le_of_not_gt hs₀_pos
      have hmeas_le : wordListMeasure m (playedStrings h_mid) ≤ 1 / 2 := by
        have hle := wordListMeasure_le_add_of_take_subset hσ₀_len hmid_take
        dsimp only [ε] at hle hA_meas; linarith
      refine finish_win h_mid hg_mid hmeas_le fun hne _ ↦ ?_
      let M_fin := (h_mid.getLast hne).2
      have hM_sm : ∀ j, IsSupermartingale (M_fin j) := fun j ↦ (hsm j).isSupermartingale
        (hg_mid.2.2.2.1 j) (List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩)
      have htail_ge : c * s₁ ≤ ∑ i : Fin k', M_fin i.succ [] :=
        (le_max_right 0 (c * s₁)).trans (htail_lb hne)
      rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hM_sm j).nonneg [], Fin.sum_univ_succ]
      nlinarith [(hM_sm 0).nonneg [], show 1 - 2 * Δ_hat ≤ s₁ by dsimp only [s₀, s₁] at *; linarith]
  by_cases hs₁_pos : 0 < s₁
  · have hwin1_sc : ClassCatchWins (Fin.tail 𝓜) (c * s₁) s₁ m_half ε := by
      simpa only [one_mul] using
        classCatchWins_scale (𝓜 := Fin.tail 𝓜) (fun i ↦ hScale i.succ) hs₁_pos hwin1_len
    refine canWinFrom_bind (phase1_tail_sim (a := a) hm4 hsm hnd hSub hΔ_pos.le hcost_bnd
      hσ₀_len hσ₀_drop h1_σ₀ rfl hs₁_pos hwin1_sc hg₀ (by simp)) fun h_mid hw_mid hcost_mid ↦ ?_
    rcases hw_mid with hw_win | ⟨hg_mid, A_tilde, hA_len, hA_meas, hmid_take, hmid_cov, htail_lb⟩
    · exact CanWinFrom.win hw_win hcost_mid
    · exact afterPhase1 h_mid A_tilde hg_mid hA_len hA_meas hmid_take hmid_cov fun hne ↦
        max_le (Finset.sum_nonneg fun i _ ↦ ((hsm i.succ).isSupermartingale
          (hg_mid.2.2.2.1 i.succ) (List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩)).nonneg [])
          (htail_lb hne)
  · have hs₁_le0 : s₁ ≤ 0 := le_of_not_gt hs₁_pos
    refine afterPhase1 h₀ [] hg₀ (by simp) (by simp [wordListMeasure_def]; norm_num)
      (fun x hx ↦ Or.inl (by simpa [h₀] using hx)) (by simp) fun hne ↦ ?_
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs₁_le0)]
    exact Finset.sum_nonneg fun i _ ↦ ((hsm i.succ).isSupermartingale (hg₀.2.2.2.1 i.succ)
      (List.mem_map.mpr ⟨_, List.getLast_mem hne, rfl⟩)).nonneg []

/-- **Multi-coordinate catching reduction (Claim 4.7, `singgenclaim0`)**: if each coordinate
class `![𝓜 j]` individually wins the variance game for every `a > 0`, then the product tuple wins
`ClassCatchWins 𝓜 c 1 n ε` for all `c < 1` and `ε > 0`. -/
theorem classCatchWins_of_fin_one {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hsingle : ∀ (j : Fin k) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜 j] a Δ m) :
    ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins 𝓜 c 1 n ε := by
  induction k with
  | zero => exact fun c ε _ hε ↦ classCatchWins_zero 𝓜 c ε hε
  | succ k' ih =>
    have h0 := classCatchWins_coord0 hsm hnd hHom hScale hSub (hsingle 0)
    have htail := ih (fun i ↦ hsm i.succ) (fun i ↦ hnd i.succ) (fun i ↦ hHom i.succ)
      (fun i ↦ hScale i.succ) (fun i ↦ hSub i.succ) (fun i ↦ hsingle i.succ)
    exact classCatchWins_of_forall_restricted hsm hnd hHom hScale hSub fun a ha ↦
      let ⟨_, _, hΔ, hwin⟩ := classVarianceWins_succ_of_catch hsm hnd hHom hScale hSub h0 htail a ha
      classRestrictedDynamicWins_of_classVarianceWins hsm hnd hHom hSub ha hΔ hwin

/-- **Multi-coordinate variance reduction (Claim 4.7, `singgenclaim0`)**: if each coordinate
class `![𝓜 j]` individually wins the variance game for every `a > 0`, then the product tuple wins
`ClassVarianceWins 𝓜 a Δ m` for every `a > 0`. -/
theorem classVarianceWins_of_fin_one {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hsingle : ∀ (j : Fin k) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜 j] a Δ m) :
    ∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins 𝓜 a Δ m := by
  cases k with
  | zero => exact fun a _ ↦ classVarianceWins_zero 𝓜 a
  | succ k' =>
    have h0 := classCatchWins_coord0 hsm hnd hHom hScale hSub (hsingle 0)
    have htail := classCatchWins_of_fin_one (fun i ↦ hsm i.succ) (fun i ↦ hnd i.succ)
      (fun i ↦ hHom i.succ) (fun i ↦ hScale i.succ) (fun i ↦ hSub i.succ) (fun i ↦ hsingle i.succ)
    exact classVarianceWins_succ_of_catch hsm hnd hHom hScale hSub h0 htail

end Papers.arxiv_2112_14416
