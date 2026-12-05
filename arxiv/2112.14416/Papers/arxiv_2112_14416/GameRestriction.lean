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

public import Papers.arxiv_2112_14416.GameNestingDynamic

/-!
# Restriction Reduction from Restricted Dynamic Games to Dynamic and Catching Games

Formalizes the restriction-removal reduction (Claims 2.13 / 3.10, `singclaim4` / `singclaim964`):

- **Prefix-cut lower bound (`one_sub_delta_le_vecL1Norm_of_diff`)**: if every word in `2^nHat`
  except `0^nHat` has a prefix beyond `ρ` with vector `L¹` norm at least `1`, then
  `1 - 2⁻¹ ^ nHat ≤ ‖M(ρ)‖₁`.
- **Restriction removal (`classDynamicWinsStrict_of_restricted`)**: lifts any winning strategy for
  the restricted dynamic game `ClassRestrictedDynamicWins 𝓜 a δ nTilde` (`a, δ > 0`) to a strict
  dynamic winning strategy `ClassDynamicWinsStrict 𝓜 (a / 2) n`, reserving `ρ ++ 0^nHat` on each
  expanded block and transferring violations of Restriction Rules I or II to winning attention.
- **Corollaries**: `classCatchWins_of_forall_restricted` combines restriction removal with
  strict-to-closed cost, dynamic-to-catching, and iterated amplification to produce `(c, 1, n, ε)`
  catching wins for all `c < 1` and `ε > 0`.

## Main declarations

- `Papers.arxiv_2112_14416.classDynamicWinsStrict_of_restricted`
- `Papers.arxiv_2112_14416.classCatchWins_of_forall_restricted`

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `singlesidedcombine.tex`: Section `\label{singsec1}`, Claim `\label{singclaim4}`, Remark
  `\label{singrem2}` (`lines 574–745`).
- `partialsided5.tex`: Claim `\label{singclaim964}` (`lines 241–250`).
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

private lemma vecL1Norm_const_mul_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin k → ℝ) :
    vecL1Norm (fun j ↦ c * v j) = c * vecL1Norm v := by
  simp only [vecL1Norm_def, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

private lemma vecL1Norm_le_of_le' {k : ℕ} {u v : Fin k → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hle : ∀ j, u j ≤ v j) : vecL1Norm u ≤ vecL1Norm v := by
  rw [vecL1Norm_eq_sum_of_nonneg hu, vecL1Norm_eq_sum_of_nonneg fun j ↦ (hu j).trans (hle j)]
  exact Finset.sum_le_sum fun j _ ↦ hle j

private lemma dedup_length_eq_card' (A : List (List Bool)) : A.dedup.length = A.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]; congr 1; ext x; simp

private lemma wordListMeasure_le_of_take_subset' {n m : ℕ} {A_out A_in : List (List Bool)}
    (hA : ∀ τ ∈ A_out, τ.length = n + m ∧ τ.take n ∈ A_in) :
    wordListMeasure (n + m) A_out ≤ wordListMeasure n A_in := by
  let extSet : Finset (List Bool) :=
    A_in.toFinset.biUnion fun σ ↦ (stringsOfLength m).image (σ ++ ·)
  have hsub : A_out.toFinset ⊆ extSet := fun τ hτ ↦ by
    obtain ⟨hlen, htake⟩ := hA τ (List.mem_toFinset.mp hτ)
    refine Finset.mem_biUnion.mpr ⟨τ.take n, List.mem_toFinset.mpr htake,
      Finset.mem_image.mpr ⟨τ.drop n, mem_stringsOfLength.mpr ?_, List.take_append_drop n τ⟩⟩
    rw [List.length_drop, hlen]; omega
  have hcard : A_out.dedup.length ≤ A_in.dedup.length * 2 ^ m := by
    rw [dedup_length_eq_card', dedup_length_eq_card']
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq
      (by simp [card_stringsOfLength])
  have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [wordListMeasure_def, wordListMeasure_def, pow_add]
  calc (A_out.dedup.length : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m)
      ≤ ((A_in.dedup.length * 2 ^ m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n := by
        push_cast; linear_combination ((A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n) * hpow

private lemma prefix_split_of_prefix_append' {α : Type*} {ρ u τ : List α}
    (hpref : τ <+: ρ ++ u) : τ <+: ρ ∨ ∃ v, v <+: u ∧ τ = ρ ++ v := by
  by_cases hlen : τ.length ≤ ρ.length
  · left; rw [List.prefix_iff_eq_take] at hpref
    rw [hpref, List.take_append_of_le_length hlen]; exact List.take_prefix _ _
  · right; have hge : ρ.length ≤ τ.length := Nat.le_of_not_ge hlen
    have hρτ : ρ <+: τ := by
      rw [List.prefix_iff_eq_take] at hpref ⊢
      have ht := congr_arg (List.take ρ.length) hpref
      rw [List.take_take, Nat.min_eq_left hge, List.take_append_of_le_length le_rfl,
        List.take_length] at ht
      exact ht.symm
    obtain ⟨v, hv⟩ := hρτ; obtain ⟨w, hw⟩ := hpref
    rw [← hv, List.append_assoc] at hw
    exact ⟨v, ⟨w, List.append_cancel_left hw⟩, hv.symm⟩

private lemma one_sub_delta_le_vecL1Norm_of_diff {k nHat : ℕ}
    {M : Fin k → List Bool → ℝ} (hsm : ∀ j, IsSupermartingale (M j))
    {ρ : List Bool}
    (hcatch : ∀ r : List Bool, r.length = nHat → r ≠ List.replicate nHat false →
      ∃ τ', τ' <+: ρ ++ r ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
    (hnopref : ∀ ρHat, ρHat <+: ρ → vecL1Norm (fun j ↦ M j ρHat) < 1) :
    1 - (2 : ℝ)⁻¹ ^ nHat ≤ vecL1Norm (fun j ↦ M j ρ) := by
  classical
  let z0 : List Bool := List.replicate nHat false
  let S : Finset (List Bool) :=
    ((Finset.range (nHat + 1)).biUnion stringsOfLength).filter
      (fun v ↦ 1 ≤ vecL1Norm (fun j ↦ M j (ρ ++ v)) ∨ v = z0)
  let F : Finset (List Bool) := S.filter (fun v ↦ ∀ w ∈ S, w <+: v → w = v)
  have hF_sub : F ⊆ S := Finset.filter_subset _ _
  have hF_pf : IsPrefixFree (F : Set (List Bool)) := fun u hu v hv huv ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 u (hF_sub (Finset.mem_coe.mp hu)) huv
  have hF_cov : (⋃ v ∈ (F : Set (List Bool)), PiNat.wordCylinder v) = Set.univ := by
    ext X
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop, Finset.mem_coe]
    let r := prefixWord X nHat
    have hr_len : r.length = nHat := length_prefixWord X nHat
    have hexS : ∃ u ∈ S, u <+: r := by
      by_cases hrz : r = z0
      · refine ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨nHat,
          Finset.mem_range.mpr (Nat.lt_succ_self _), mem_stringsOfLength.mpr (by simp [z0])⟩,
          Or.inr rfl⟩, hrz ▸ List.prefix_refl z0⟩
      · obtain ⟨τ', hτ'_pref, hτ'_norm⟩ := hcatch r hr_len hrz
        rcases prefix_split_of_prefix_append' hτ'_pref with hρHat | ⟨v, hv_pref, rfl⟩
        · exact False.elim ((hnopref τ' hρHat).not_ge hτ'_norm)
        · have hv_len : v.length ≤ nHat := by simpa [r, hr_len] using hv_pref.length_le
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v.length,
            Finset.mem_range.mpr (Nat.lt_succ_of_le hv_len), mem_stringsOfLength.mpr rfl⟩,
            Or.inl hτ'_norm⟩, hv_pref⟩
    let P := S.filter (fun w ↦ w <+: r)
    obtain ⟨u₀, hu₀S, hu₀_pref⟩ := hexS
    obtain ⟨v, hvP, hv_min⟩ := P.exists_min_image List.length
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hu₀_pref⟩⟩
    obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hvP
    have hvF : v ∈ F := Finset.mem_filter.mpr ⟨hvS, fun w hwS hwv ↦
      hwv.eq_of_length (le_antisymm hwv.length_le
        (hv_min w (Finset.mem_filter.mpr ⟨hwS, hwv.trans hvr⟩)))⟩
    have hv_len : v.length ≤ nHat := by simpa [r, hr_len] using hvr.length_le
    exact ⟨v, hvF, (mem_wordCylinder_iff_isPrefix hv_len).mpr hvr⟩
  have hsum1 : ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length = 1 := by
    rw [← strSetMeasure_finset_eq_sum hF_pf, strSetMeasure_of_biUnion_eq_univ hF_cov]
  have hsum_le : ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * vecL1Norm (fun j ↦ M j (ρ ++ v)) ≤
      vecL1Norm (fun j ↦ M j ρ) := by
    rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg ρ]
    calc ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * vecL1Norm (fun j ↦ M j (ρ ++ v))
        = ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * ∑ j : Fin k, M j (ρ ++ v) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg (ρ ++ v)]
      _ = ∑ j : Fin k, ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * M j (ρ ++ v) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ j : Fin k, M j ρ :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa using (isSupermartingale_shift (hsm j) ρ).sum_two_inv_pow_mul_le hF_pf
  have hF_erase : ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length ≤
      ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * vecL1Norm (fun j ↦ M j (ρ ++ v)) := by
    calc ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length
        = ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length * 1 := by simp
      _ ≤ ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length * vecL1Norm (fun j ↦ M j (ρ ++ v)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨hne, hvF⟩ := Finset.mem_erase.mp hv
          have hv1 : 1 ≤ vecL1Norm (fun j ↦ M j (ρ ++ v)) :=
            (Finset.mem_filter.mp (hF_sub hvF)).2.resolve_right hne
          exact mul_le_mul_of_nonneg_left hv1 (by positivity)
      _ ≤ ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length * vecL1Norm (fun j ↦ M j (ρ ++ v)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            mul_nonneg (by positivity) (vecL1Norm_nonneg _)
  have hsum_er : 1 - (2 : ℝ)⁻¹ ^ nHat ≤ ∑ v ∈ F.erase z0, (2 : ℝ)⁻¹ ^ v.length := by
    by_cases hz : z0 ∈ F
    · have hadd := Finset.add_sum_erase F (fun v ↦ (2 : ℝ)⁻¹ ^ v.length) hz
      rw [hsum1] at hadd
      simp only [z0, List.length_replicate] at hadd; linarith
    · rw [Finset.erase_eq_of_notMem hz, hsum1]
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ nHat by positivity]
  exact hsum_er.trans (hF_erase.trans hsum_le)

private lemma condWordMeasure_lt_one_of_avoid_zero {nTilde nHat : ℕ} {A : List (List Bool)}
    (hA : ∀ τ ∈ A, τ.length = nTilde + nHat ∧ τ.drop nTilde ≠ List.replicate nHat false)
    {u : List Bool} (hu : u.length ≤ nTilde) :
    condWordMeasure (nTilde + nHat) A u < 1 := by
  rw [condWordMeasure_lt_one_iff (fun τ hτ ↦ (hA τ hτ).1) (hu.trans (Nat.le_add_right _ _))]
  let τ₀ := u ++ List.replicate (nTilde - u.length) false ++ List.replicate nHat false
  refine ⟨τ₀, by simp [τ₀]; omega, List.prefix_append_of_prefix (List.prefix_append _ _), ?_⟩
  intro hmem
  have hd := (hA τ₀ hmem).2
  have hlen_pre : (u ++ List.replicate (nTilde - u.length) false).length = nTilde := by
    simp; omega
  have hdrop : τ₀.drop nTilde = List.replicate nHat false := by
    dsimp only [τ₀]; exact List.drop_left' hlen_pre
  exact hd hdrop

/-- **Restriction removal (Claims 2.13 / 3.10, `singclaim4` / `singclaim964`)**:
if Alice has a winning strategy for `ClassRestrictedDynamicWins 𝓜 a δ nTilde` (`a, δ > 0`), then
there exists `n : ℕ` (`n > nTilde`) such that Alice has a winning strategy for
`ClassDynamicWinsStrict 𝓜 (a / 2) n`. -/
theorem classDynamicWinsStrict_of_restricted {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {nTilde : ℕ}
    (hwin : ClassRestrictedDynamicWins 𝓜 a δ nTilde) :
    ∃ n : ℕ, ClassDynamicWinsStrict 𝓜 (a / 2) n := by
  classical
  let boundΔ : ℝ := min (1 / 2) (min (δ / (2 * (1 + δ))) ((2 : ℝ)⁻¹ ^ nTilde / a))
  have hbound_pos : 0 < boundΔ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨nHat, hnHat_lt⟩ : ∃ nHat : ℕ, (2 : ℝ)⁻¹ ^ nHat < boundΔ :=
    exists_pow_lt_of_lt_one hbound_pos (by norm_num)
  have hnHat_pos : 1 ≤ nHat := by
    by_contra! h0
    have hz : nHat = 0 := by omega
    subst hz; have hle := hnHat_lt.trans_le (min_le_left _ _); norm_num at hle
  let Δ : ℝ := (2 : ℝ)⁻¹ ^ nHat
  let s : ℝ := 1 - Δ
  have hΔ_δ : Δ < δ / (2 * (1 + δ)) :=
    hnHat_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_a : Δ < (2 : ℝ)⁻¹ ^ nTilde / a :=
    hnHat_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs_pos : 0 < s := by
    have hΔ_half : Δ < 1 / 2 := hnHat_lt.trans_le (min_le_left _ _)
    dsimp only [s]; linarith
  have hs_le : s ≤ 1 := by dsimp only [s]; linarith [show (0 : ℝ) ≤ Δ by positivity]
  have hs_inv_lt : s⁻¹ < 1 + δ := by
    rw [inv_lt_iff_one_lt_mul₀ hs_pos]
    have hmul : Δ * (1 + δ) < δ / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + δ))).mp hΔ_δ; linarith
    dsimp only [s]; linarith
  let n : ℕ := nTilde + nHat
  refine ⟨n, ?_⟩
  rw [classRestrictedDynamicWins_iff] at hwin
  rw [classDynamicWinsStrict_iff]
  let ValidDyn : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop :=
    fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ')
  let WinDyn : GameHistory k → Prop := fun h ↦ ∃ hne : h ≠ [],
    1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
      (1 / (a / 2)) * (1 - wordListMeasure n (playedStrings h))
  let CostDyn : List (List Bool) → Prop := fun A ↦ wordListMeasure n A < 1
  have hValid_sm : ∀ h σ M, ValidDyn h σ M → ∀ j, IsSupermartingale (M j) := fun h σ M hM j ↦
    (hsm j).isSupermartingale (hM.1 j) (by simp [histCoord_def])
  have hValid_mono : ∀ h σ M, ValidDyn h σ M → ∀ hne : h ≠ [], ∀ j τ,
      (h.getLast hne).2 j τ ≤ M j τ := fun h σ M hM hne j τ ↦ by
    have hnd_L := (hnd j).isNondecreasingList (hM.1 j)
    have hpos : 0 < h.length := List.length_pos_of_ne_nil hne
    have hidx : h.length - 1 < (histCoord h M j).length := by rw [histCoord_length]; omega
    have hle := hnd_L.le_getLast (histCoord_ne_nil h M j) hidx τ
    have hL : (histCoord h M j)[h.length - 1] = (h.getLast hne).2 j := by
      simp only [histCoord_def]
      rw [List.getElem_append_left (by rw [List.length_map]; omega),
        List.getElem_map, List.getLast_eq_getElem]
    have hR : (histCoord h M j).getLast (histCoord_ne_nil h M j) = M j := by simp [histCoord_def]
    rwa [hL, hR] at hle
  let Inv (h_in h_out : GameHistory k) : Prop :=
    (h_in ≠ [] → h_out ≠ []) ∧
    (∀ ρ ∈ playedStrings h_in, ρ.length = nTilde) ∧
    (∀ τ ∈ playedStrings h_out,
      τ.length = n ∧ τ.take nTilde ∈ playedStrings h_in ∧
      τ.drop nTilde ≠ List.replicate nHat false) ∧
    (∀ j, List.Sublist (h_in.map fun p ↦ fun τ ↦ s * p.2 j τ)
      (h_out.map fun p ↦ p.2 j)) ∧
    (h_in ≠ [] → ∃ hne_in : h_in ≠ [], ∃ hne_out : h_out ≠ [],
      (h_in.getLast hne_in).2 = fun j τ ↦ s⁻¹ * (h_out.getLast hne_out).2 j τ) ∧
    (h_out ≠ [] → ∀ j, h_out.map (fun p ↦ p.2 j) ∈ 𝓜 j) ∧
    (∀ hne : h_out ≠ [], ∀ τ ∈ playedStrings h_out,
      ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_out.getLast hne).2 j τ')) ∧
    (∀ hne : h_out ≠ [], ∀ ρ' ∈ playedStrings h_in,
      s ≤ vecL1Norm (fun j ↦ (h_out.getLast hne).2 j ρ'))
  suffices ∀ h_in : GameHistory k,
      CanWinFrom (fun A σ ↦ σ.length = nTilde ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
          (∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
          (∀ u : List Bool, u.length ≤ nTilde → vecL1Norm (fun j ↦ M j u) ≤ 1 + δ))
        (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure nTilde (playedStrings h)))
        (fun A ↦ wordListMeasure nTilde A < 1) h_in →
      ∀ h_out : GameHistory k, Inv h_in h_out →
        CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A) ValidDyn WinDyn CostDyn h_out from
    this [] hwin [] ⟨fun h ↦ False.elim (h rfl), by simp, by simp,
      fun _ ↦ List.Sublist.refl _, fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl),
      fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl)⟩
  intro h_in hwin_in
  induction hwin_in with
  | @win h_in hw hc =>
    intro h_out ⟨_, hlen_in, htake_out, _, hlast_out, _, _, _⟩
    obtain ⟨hne_in, hdyn⟩ := hw
    obtain ⟨_, hne_out, hlast_eq⟩ := hlast_out hne_in
    have hμ_le : wordListMeasure n (playedStrings h_out) ≤
        wordListMeasure nTilde (playedStrings h_in) :=
      wordListMeasure_le_of_take_subset' fun τ hτ ↦
        ⟨(htake_out τ hτ).1, (htake_out τ hτ).2.1⟩
    have hμ_out_lt : wordListMeasure n (playedStrings h_out) < 1 := hμ_le.trans_lt hc
    have hμ_sub : (2 : ℝ)⁻¹ ^ nTilde ≤ 1 - wordListMeasure nTilde (playedStrings h_in) := by
      linarith [wordListMeasure_le_sub_of_lt_one hc]
    have hΔ_le : Δ ≤ (1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in)) := by
      have h1 : Δ ≤ (2 : ℝ)⁻¹ ^ nTilde / a := hΔ_a.le
      have h2 : (2 : ℝ)⁻¹ ^ nTilde / a = (1 / a) * (2 : ℝ)⁻¹ ^ nTilde := by ring
      have h3 : (1 / a) * (2 : ℝ)⁻¹ ^ nTilde ≤
          (1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in)) :=
        mul_le_mul_of_nonneg_left hμ_sub (by positivity)
      linarith
    have hnorm_scaled : vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j []) =
        s⁻¹ * vecL1Norm (fun j ↦ (h_out.getLast hne_out).2 j []) := by
      rw [hlast_eq]; exact vecL1Norm_const_mul_nonneg (inv_pos.mpr hs_pos).le _
    have hnorm_out : vecL1Norm (fun j ↦ (h_out.getLast hne_out).2 j []) =
        s * vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j []) := by
      rw [hnorm_scaled, mul_inv_cancel_left₀ hs_pos.ne']
    have hwin_out : 1 - vecL1Norm (fun j ↦ (h_out.getLast hne_out).2 j []) ≤
        (1 / (a / 2)) * (1 - wordListMeasure n (playedStrings h_out)) := by
      rw [hnorm_out]
      calc 1 - s * vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j [])
          = Δ + s * (1 - vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j [])) := by
              dsimp only [s]; ring
        _ ≤ Δ + 1 * ((1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in))) := by
              have hle1 := wordListMeasure_le_one_of_subset hlen_in
              have h0_dyn : 0 ≤ (1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in)) :=
                mul_nonneg (by positivity) (by linarith)
              have hprod : s * (1 - vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j [])) ≤
                  1 * ((1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in))) := by
                rcases le_total 0 (1 - vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j [])) with
                  hpos | hneg
                · exact mul_le_mul hs_le hdyn hpos zero_le_one
                · exact (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hneg).trans (by linarith)
              linarith
        _ ≤ (1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in)) +
              (1 / a) * (1 - wordListMeasure nTilde (playedStrings h_in)) := by linarith
        _ = (1 / (a / 2)) * (1 - wordListMeasure nTilde (playedStrings h_in)) := by ring
        _ ≤ (1 / (a / 2)) * (1 - wordListMeasure n (playedStrings h_out)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact CanWinFrom.win ⟨hne_out, hwin_out⟩ hμ_out_lt
  | @step h_in ρ ha _ _ ih =>
    intro h_out ⟨hne_map, hlen_in, htake_out, hsub_out, _, hmem_out, hcatch_out, hprev_catch⟩
    let rem₀ : List (List Bool) :=
      (wordsOfLength nHat).filter (fun r ↦ !decide (r = List.replicate nHat false))
    have hne_rem : rem₀ ≠ [] := by
      refine List.ne_nil_of_mem (a := List.replicate nHat true)
        (List.mem_filter.mpr ⟨mem_wordsOfLength.mpr (by simp), ?_⟩)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq
      have h0 := congr_arg (fun l : List Bool ↦ l[0]?) heq
      have hlt : 0 < nHat := hnHat_pos
      simp [hlt] at h0
    obtain ⟨r₀, rest, hrem₀⟩ : ∃ r₀ rest, rem₀ = r₀ :: rest := by
      cases hr : rem₀ with
      | nil => exact absurd hr hne_rem
      | cons r₀ rest => exact ⟨r₀, rest, rfl⟩
    have hnodup_rem : (r₀ :: rest).Nodup := hrem₀ ▸ (nodup_wordsOfLength nHat).filter _
    let mkStep (r' : List Bool) (done : List (List Bool)) (h_cur : GameHistory k)
        (hr_len : r'.length = nHat) (hr_ne : r' ≠ List.replicate nHat false) (hr_nd : r' ∉ done)
        (hcur_spec : ∀ τ ∈ playedStrings h_cur, τ.length = n ∧
          (τ.take nTilde ∈ playedStrings h_in ∨ (τ.take nTilde = ρ ∧ τ.drop nTilde ∈ done)) ∧
          τ.drop nTilde ≠ List.replicate nHat false) :
        ((ρ ++ r').length = n ∧ ρ ++ r' ∉ playedStrings h_cur) ∧
          CostDyn ((ρ ++ r') :: playedStrings h_cur) := by
      refine ⟨⟨by rw [List.length_append, ha.1, hr_len], fun hmem ↦ ?_⟩, ?_⟩
      · obtain ⟨_, htake, _⟩ := hcur_spec (ρ ++ r') hmem
        rw [List.take_left' ha.1, List.drop_left' ha.1] at htake
        exact htake.elim ha.2 fun ⟨_, hd⟩ ↦ hr_nd hd
      · refine condWordMeasure_lt_one_of_avoid_zero (nTilde := nTilde) (nHat := nHat)
          (u := []) (fun τ hτ ↦ ?_) (Nat.zero_le nTilde) |> fun h ↦ by
            simpa only [condWordMeasure_nil_word] using h
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact ⟨by rw [List.length_append, ha.1, hr_len],
            by rw [List.drop_left' ha.1]; exact hr_ne⟩
        · exact ⟨(hcur_spec τ hτ).1, (hcur_spec τ hτ).2.2⟩
    suffices ∀ rest' : List (List Bool), ∀ (r₀' : List Bool) (done : List (List Bool))
        (h_cur : GameHistory k),
        (r₀' :: rest').Nodup →
        (∀ r ∈ r₀' :: rest', r.length = nHat ∧ r ≠ List.replicate nHat false ∧ r ∉ done) →
        (∀ r : List Bool, r.length = nHat → r ≠ List.replicate nHat false →
          r ∈ done ∨ r ∈ r₀' :: rest') →
        (h_in ≠ [] → h_cur ≠ []) →
        (∀ τ ∈ playedStrings h_cur, τ.length = n ∧
          (τ.take nTilde ∈ playedStrings h_in ∨ (τ.take nTilde = ρ ∧ τ.drop nTilde ∈ done)) ∧
          τ.drop nTilde ≠ List.replicate nHat false) →
        (∀ r ∈ done, ρ ++ r ∈ playedStrings h_cur) →
        (∀ j, List.Sublist (h_in.map fun p ↦ fun τ ↦ s * p.2 j τ)
          (h_cur.map fun p ↦ p.2 j)) →
        (h_cur ≠ [] → ∀ j, h_cur.map (fun p ↦ p.2 j) ∈ 𝓜 j) →
        (∀ hne : h_cur ≠ [], ∀ τ ∈ playedStrings h_cur,
          ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_cur.getLast hne).2 j τ')) →
        (∀ hne : h_cur ≠ [], ∀ ρ' ∈ playedStrings h_in,
          s ≤ vecL1Norm (fun j ↦ (h_cur.getLast hne).2 j ρ')) →
        CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A) ValidDyn WinDyn CostDyn h_cur from
      this rest r₀ [] h_out hnodup_rem
        (fun r hr ↦ by
          have hr' : r ∈ rem₀ := hrem₀ ▸ hr
          simp only [rem₀, List.mem_filter, mem_wordsOfLength, Bool.not_eq_true',
            decide_eq_false_iff_not] at hr'
          exact ⟨hr'.1, hr'.2, List.not_mem_nil⟩)
        (fun r hr_len hr_ne ↦ Or.inr (hrem₀ ▸ List.mem_filter.mpr
          ⟨mem_wordsOfLength.mpr hr_len, by simp [hr_ne]⟩))
        hne_map
        (fun τ hτ ↦ ⟨(htake_out τ hτ).1, Or.inl (htake_out τ hτ).2.1, (htake_out τ hτ).2.2⟩)
        (fun _ h ↦ False.elim (List.not_mem_nil h))
        hsub_out hmem_out hcatch_out hprev_catch
    intro rest'
    induction rest' with
    | nil =>
      intro r₀' done h_cur _ hspec hAll hne_cur hcur_spec hcur_done hcur_sub hcur_mem hcur_catch
        hcur_prev
      obtain ⟨hr₀_len, hr₀_ne, hr₀_nd⟩ := hspec r₀' List.mem_cons_self
      obtain ⟨hallow, hcost⟩ := mkStep r₀' done h_cur hr₀_len hr₀_ne hr₀_nd hcur_spec
      refine CanWinFrom.step (ρ ++ r₀') hallow hcost fun M hM_valid ↦ ?_
      let h_fin := h_cur ++ [(ρ ++ r₀', M)]
      have hne_fin : h_fin ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hlast_fin : (h_fin.getLast hne_fin).2 = M := by simp [h_fin]
      have hps_fin : playedStrings h_fin = playedStrings h_cur ++ [ρ ++ r₀'] := by simp [h_fin]
      have hfin_spec : ∀ τ ∈ playedStrings h_fin, τ.length = n ∧
          (τ.take nTilde ∈ ρ :: playedStrings h_in) ∧
          τ.drop nTilde ≠ List.replicate nHat false := by
        intro τ hτ
        rw [hps_fin, List.mem_append, List.mem_singleton] at hτ
        rcases hτ with hτ | rfl
        · obtain ⟨hl, htk, hdp⟩ := hcur_spec τ hτ
          exact ⟨hl, htk.elim (List.mem_cons_of_mem _) fun ⟨ht, _⟩ ↦ ht ▸ List.mem_cons_self, hdp⟩
        · exact ⟨by rw [List.length_append, ha.1, hr₀_len],
            by rw [List.take_left' ha.1]; exact List.mem_cons_self,
            by rw [List.drop_left' ha.1]; exact hr₀_ne⟩
      have hfin_mem : h_fin ≠ [] → ∀ j, h_fin.map (fun p ↦ p.2 j) ∈ 𝓜 j := fun _ j ↦ by
        simpa [h_fin, histCoord_def] using hM_valid.1 j
      have hfin_catch : ∀ hne : h_fin ≠ [], ∀ τ ∈ playedStrings h_fin,
          ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_fin.getLast hne).2 j τ') := by
        intro hne τ hτ
        have hτ' : τ ∈ (ρ ++ r₀') :: playedStrings h_cur := by
          rw [hps_fin, List.mem_append, List.mem_singleton] at hτ
          exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
        simpa [List.getLast_append_singleton, h_fin] using hM_valid.2 τ hτ'
      by_cases hatt : ∃ u : List Bool, u.length ≤ nTilde ∧ 1 ≤ vecL1Norm (fun j ↦ M j u)
      · obtain ⟨u, hu_len, hu_norm⟩ := hatt
        have hcond_lt : condWordMeasure n (playedStrings h_fin) u < 1 :=
          condWordMeasure_lt_one_of_avoid_zero (fun τ hτ ↦ ⟨(hfin_spec τ hτ).1,
            (hfin_spec τ hτ).2.2⟩) hu_len
        have hatt_u : ReceivesAttention h_fin (a / 2) n u :=
          receivesAttention_iff.mpr ⟨hne_fin, by
            rw [hlast_fin]
            have hle1 : condWordMeasure n (playedStrings h_fin) u ≤ 1 := hcond_lt.le
            have hnn : 0 ≤ (1 / (a / 2)) * (1 - condWordMeasure n (playedStrings h_fin) u) :=
              mul_nonneg (by positivity) (by linarith)
            linarith, hcond_lt⟩
        exact canWinFrom_of_receivesAttention hsm hnd (by positivity)
          (hu_len.trans (Nat.le_add_right _ _)) (fun τ hτ ↦ (hfin_spec τ hτ).1)
          hfin_mem hfin_catch hatt_u
      · have hnopref_all : ∀ u : List Bool, u.length ≤ nTilde →
            vecL1Norm (fun j ↦ M j u) < 1 := fun u hu ↦ by
          by_contra! hle
          exact hatt ⟨u, hu, hle⟩
        have hM_sm : ∀ j, IsSupermartingale (M j) := hValid_sm h_cur (ρ ++ r₀') M hM_valid
        have hcatch_r : ∀ r : List Bool, r.length = nHat → r ≠ List.replicate nHat false →
            ∃ τ', τ' <+: ρ ++ r ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ') := by
          intro r hr_len hr_ne
          rcases hAll r hr_len hr_ne with hrd | hrr
          · exact hM_valid.2 (ρ ++ r) (List.mem_cons_of_mem _ (hcur_done r hrd))
          · rw [List.mem_singleton] at hrr; rw [hrr]
            exact hM_valid.2 (ρ ++ r₀') List.mem_cons_self
        have hρ_ge : s ≤ vecL1Norm (fun j ↦ M j ρ) :=
          one_sub_delta_le_vecL1Norm_of_diff hM_sm hcatch_r
            (fun ρHat hpref ↦ hnopref_all ρHat (hpref.length_le.trans ha.1.le))
        let M_scaled : Fin k → List Bool → ℝ := fun j τ ↦ s⁻¹ * M j τ
        have hsub_fin : ∀ j, List.Sublist ((histCoord h_in M_scaled j).map fun f τ ↦ s * f τ)
            (h_fin.map fun p ↦ p.2 j) := fun j ↦ by
          have h1 : (histCoord h_in M_scaled j).map (fun f τ ↦ s * f τ) =
              (h_in.map fun p ↦ fun τ ↦ s * p.2 j τ) ++ [M j] := by
            simp only [histCoord_def, List.map_append, List.map_cons, List.map_nil, List.map_map,
              Function.comp_def, M_scaled, mul_inv_cancel_left₀ hs_pos.ne']
          rw [h1, show h_fin.map (fun p ↦ p.2 j) =
              (h_cur.map fun p ↦ p.2 j) ++ [M j] by simp [h_fin]]
          exact (hcur_sub j).append (List.Sublist.refl [M j])
        have h𝓜_in : ∀ j, histCoord h_in M_scaled j ∈ 𝓜 j := fun j ↦ by
          have hraw : (histCoord h_in M_scaled j).map (fun f τ ↦ s * f τ) ∈ 𝓜 j :=
            (hSub j).mem_of_sublist (mt List.map_eq_nil_iff.mp (histCoord_ne_nil h_in M_scaled j))
              (hsub_fin j) (hfin_mem hne_fin j)
          have hsc := (hScale j).const_mul hraw (inv_pos.mpr hs_pos)
          simpa [List.map_map, Function.comp_def, inv_mul_cancel_left₀ hs_pos.ne'] using hsc
        have hprev_M : ∀ ρ' ∈ playedStrings h_in, s ≤ vecL1Norm (fun j ↦ M j ρ') := by
          intro ρ' hρ'
          have hne_in : h_in ≠ [] := fun h0 ↦ by simp [h0] at hρ'
          have hne_c : h_cur ≠ [] := hne_cur hne_in
          have hle_last := hcur_prev hne_c ρ' hρ'
          have hmono := vecL1Norm_le_of_le'
            (fun j ↦ ((hsm j).isSupermartingale (hcur_mem hne_c j)
              (List.mem_map.mpr ⟨h_cur.getLast hne_c, List.getLast_mem hne_c, rfl⟩)).nonneg ρ')
            (fun j ↦ hValid_mono h_cur (ρ ++ r₀') M hM_valid hne_c j ρ')
          exact hle_last.trans hmono
        have hcatch_in : ∀ τ ∈ ρ :: playedStrings h_in,
            1 ≤ vecL1Norm (fun j ↦ M_scaled j τ) := fun τ hτ ↦ by
          have hle_s : s ≤ vecL1Norm (fun j ↦ M j τ) :=
            (List.mem_cons.mp hτ).elim (fun e ↦ e ▸ hρ_ge) (hprev_M τ)
          dsimp only [M_scaled]
          rw [vecL1Norm_const_mul_nonneg (inv_pos.mpr hs_pos).le]
          calc 1 = s⁻¹ * s := (inv_mul_cancel₀ hs_pos.ne').symm
            _ ≤ s⁻¹ * vecL1Norm (fun j ↦ M j τ) :=
                mul_le_mul_of_nonneg_left hle_s (inv_pos.mpr hs_pos).le
        have hbdd_in : ∀ u : List Bool, u.length ≤ nTilde →
            vecL1Norm (fun j ↦ M_scaled j u) ≤ 1 + δ := fun u hu ↦ by
          dsimp only [M_scaled]
          rw [vecL1Norm_const_mul_nonneg (inv_pos.mpr hs_pos).le]
          have hlt := hnopref_all u hu
          calc s⁻¹ * vecL1Norm (fun j ↦ M j u) ≤ s⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hs_pos).le
            _ = s⁻¹ := mul_one _
            _ ≤ 1 + δ := hs_inv_lt.le
        refine ih M_scaled ⟨h𝓜_in, hcatch_in, hbdd_in⟩ h_fin
          ⟨fun _ ↦ hne_fin, fun ρ' hρ' ↦ ?_, fun τ hτ ↦ ?_, fun j ↦ ?_,
            fun _ ↦ ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hne_fin,
              by simp [h_fin, M_scaled]⟩, hfin_mem, hfin_catch, fun hne ρ' hρ' ↦ ?_⟩
        · simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
            List.mem_singleton] at hρ'
          exact hρ'.elim (hlen_in ρ') (fun e ↦ e ▸ ha.1)
        · obtain ⟨hl, htk, hdp⟩ := hfin_spec τ hτ
          refine ⟨hl, ?_, hdp⟩
          simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
            List.mem_singleton]
          exact (List.mem_cons.mp htk).elim Or.inr Or.inl
        · simpa [histCoord_def, Function.comp_def] using hsub_fin j
        · simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
            List.mem_singleton] at hρ'
          rw [show (h_fin.getLast hne).2 = M by simp [h_fin]]
          exact hρ'.elim (hprev_M ρ') (fun e ↦ e ▸ hρ_ge)
    | cons r₁ rest' ih_loop =>
      intro r₀' done h_cur hnodup hspec hAll hne_cur hcur_spec hcur_done hcur_sub hcur_mem
        hcur_catch hcur_prev
      obtain ⟨hr₀_len, hr₀_ne, hr₀_nd⟩ := hspec r₀' List.mem_cons_self
      obtain ⟨hallow, hcost⟩ := mkStep r₀' done h_cur hr₀_len hr₀_ne hr₀_nd hcur_spec
      refine CanWinFrom.step (ρ ++ r₀') hallow hcost fun M hM_valid ↦ ?_
      let h_next := h_cur ++ [(ρ ++ r₀', M)]
      have hne_next : h_next ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hps_next : playedStrings h_next = playedStrings h_cur ++ [ρ ++ r₀'] := by simp [h_next]
      have hnext_mem : h_next ≠ [] → ∀ j, h_next.map (fun p ↦ p.2 j) ∈ 𝓜 j := fun _ j ↦ by
        simpa [h_next, histCoord_def] using hM_valid.1 j
      have hnext_catch : ∀ hne : h_next ≠ [], ∀ τ ∈ playedStrings h_next,
          ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_next.getLast hne).2 j τ') := by
        intro hne τ hτ
        have hτ' : τ ∈ (ρ ++ r₀') :: playedStrings h_cur := by
          rw [hps_next, List.mem_append, List.mem_singleton] at hτ
          exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
        simpa [List.getLast_append_singleton, h_next] using hM_valid.2 τ hτ'
      refine ih_loop r₁ (r₀' :: done) h_next (List.nodup_cons.mp hnodup).2 (fun r hr ↦ ?_)
        (fun r hr_len hr_ne ↦ ?_) (fun _ ↦ hne_next) (fun τ hτ ↦ ?_) (fun r hr ↦ ?_)
        (fun j ↦ by
          rw [show h_next.map (fun p ↦ p.2 j) = (h_cur.map fun p ↦ p.2 j) ++ [M j] by
            simp [h_next]]
          exact (hcur_sub j).trans (List.sublist_append_left _ _))
        hnext_mem hnext_catch fun hne ρ' hρ' ↦ ?_
      · obtain ⟨hl, hne', hnd'⟩ := hspec r (List.mem_cons_of_mem _ hr)
        refine ⟨hl, hne', fun hm ↦ (List.mem_cons.mp hm).elim
          (fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hr)) hnd'⟩
      · rcases hAll r hr_len hr_ne with hd | hrem
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · exact (List.mem_cons.mp hrem).elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self)) Or.inr
      · rw [hps_next, List.mem_append, List.mem_singleton] at hτ
        rcases hτ with hτ | rfl
        · obtain ⟨hl, htk, hdp⟩ := hcur_spec τ hτ
          exact ⟨hl, htk.imp id fun ⟨ht, hd⟩ ↦ ⟨ht, List.mem_cons_of_mem _ hd⟩, hdp⟩
        · exact ⟨by rw [List.length_append, ha.1, hr₀_len],
            Or.inr ⟨List.take_left' ha.1, List.drop_left' ha.1 ▸ List.mem_cons_self⟩,
            by rw [List.drop_left' ha.1]; exact hr₀_ne⟩
      · rw [hps_next, List.mem_append, List.mem_singleton]
        exact (List.mem_cons.mp hr).elim (fun h ↦ Or.inr (by rw [h]))
          (fun h ↦ Or.inl (hcur_done r h))
      · have hne_c : h_cur ≠ [] := hne_cur (fun h0 ↦ by simp [h0] at hρ')
        have hle_last := hcur_prev hne_c ρ' hρ'
        have hmono := vecL1Norm_le_of_le'
          (fun j ↦ ((hsm j).isSupermartingale (hcur_mem hne_c j)
            (List.mem_map.mpr ⟨h_cur.getLast hne_c, List.getLast_mem hne_c, rfl⟩)).nonneg ρ')
          (fun j ↦ hValid_mono h_cur (ρ ++ r₀') M hM_valid hne_c j ρ')
        rw [show (h_next.getLast hne).2 = M by simp [h_next]]
        exact hle_last.trans hmono

/-- Combined reduction: if for every `a > 0` there exist `n : ℕ` and `δ > 0` with
`ClassRestrictedDynamicWins 𝓜 a δ n`, then Alice wins `ClassCatchWins 𝓜 c 1 n' ε` for all
`c < 1` and `ε > 0`. -/
theorem classCatchWins_of_forall_restricted {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j))
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hres : ∀ a : ℝ, 0 < a → ∃ n : ℕ, ∃ δ > 0, ClassRestrictedDynamicWins 𝓜 a δ n) :
    ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins 𝓜 c 1 n ε := by
  refine classCatchWins_of_iterated_step hsm hnd hHom hScale hSub fun a ha ↦ ?_
  obtain ⟨nTilde, δ, hδ, hwin_r⟩ := hres (2 * (2 * a)) (by positivity)
  obtain ⟨nHat, hwin_s⟩ := classDynamicWinsStrict_of_restricted hsm hnd hScale hSub
    (by positivity) hδ hwin_r
  have hwin_d := classDynamicWins_of_strict hwin_s
  rw [show (2 * (2 * a)) / 2 = 2 * a by ring] at hwin_d
  let ε₀ : ℝ := (2 : ℝ)⁻¹ ^ nHat
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨ε₀ / (2 * a), by positivity, fun γ hγ₀ hγ₁ ↦ ?_⟩
  let δ' : ℝ := γ / 2
  have hδ'₀ : 0 < δ' := by positivity
  have hδ'₁ : δ' ≤ ε₀ / (2 * (2 * a)) := by
    have : γ / 2 ≤ (ε₀ / (2 * a)) / 2 := by linarith
    simpa [δ', div_div, mul_comm, mul_assoc] using this
  obtain ⟨n, hwin_c⟩ := classCatchWins_of_classDynamicWins hsm hnd hHom hSub
    (by positivity : 0 < 2 * a) hwin_d hδ'₀ hδ'₁
  refine ⟨n, ?_⟩
  simpa [δ', show 1 - 2 * (γ / 2) = 1 - γ by ring,
    show 1 - (2 * a) * (γ / 2) = 1 - a * γ by ring] using hwin_c

end Papers.arxiv_2112_14416
