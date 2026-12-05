module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.BlockDiag

/-!
# Almost-Disjoint Block-Diagonal Products of Compounded Matrices

Formalizes `\label{claim:almostAllDisjoint}` of Section 3 (`\label{sec:mainProofIf}`) of
`solutions-systems-draft_06.tex`: proper solutions of
`Matrix.blockDiagonal' (fun a ↦ C_{j a})` in `[n]` are asymptotic to the product of block proper
solution counts for leading compounded blocks `C_a = A_{P_a} ×_{M_a} A_{Q_a}`.

## Main declarations

* `emptyCompounded`, `emptyGluingDims`, `emptyGluingBlock`,
  `emptyGluingEquivs`, `almost_all_disjoint_emptyGluing`,
  `almost_all_disjoint_blockDiagonal'`, `threeAPMatrix_almost_all_disjoint_blockDiagonal'`:
  `\label{claim:almostAllDisjoint}` in both iterated empty-gluing and `Matrix.blockDiagonal'`
  forms, together with its joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`.
* `erratum_almostAllDisjoint_line846_counterexample`: compiling counterexample refuting the
  unconditional `+ 1` / `+ 2` punctured-rank inequalities at `.tex` line 846–847 on a valid
  nonempty leading triple (`R₀ = {0}`, `M₀ : 0 ↦ 0`).

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:mainProofIf}`:
* `\label{claim:almostAllDisjoint}`: `almost_all_disjoint_blockDiagonal'`,
  `almost_all_disjoint_emptyGluing`.

## Source notes

* In `\label{claim:almostAllDisjoint}` (`.tex` line 846), the punctured-rank sum claims `+ 2`
  unconditionally, whereas when `Q_1 = ∅` or `Q_2 ∩ (\im M_t)^c = ∅` only `+ 1` holds; `+ 1` still
  yields the `O(n^{-1}) = o(1)` error in `almost_all_disjoint_blockDiagonal'`
  (`erratum_almostAllDisjoint_line846_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Filter Matrix
open scoped BigOperators Finset Matrix Nat Topology

section AlmostAllDisjoint
private lemma intRank_compl_sdiff_add_card_ge_of_zeroForcedCols_eq_empty {r m : ℕ}
    (B : Matrix (Fin r) (Fin m) ℤ) (R S : Finset (Fin m))
    (hzero : zeroForcedCols B R = ∅) (hS : S ⊆ Rᶜ) :
    intRank (colSubmatrix B Rᶜ) + (if S.Nonempty then 1 else 0) ≤
      intRank (colSubmatrix B (Rᶜ \ S)) + #S := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨j, hjS⟩ := hSne; have hjRc : j ∈ Rᶜ := hS hjS
    have hle := intRank_colSubmatrix_le_add_card_sdiff B (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxj ↦ (Finset.mem_sdiff.mp hx).2 (hxj ▸ hjS), (Finset.mem_sdiff.mp hx).1⟩ :
      Rᶜ \ S ⊆ Rᶜ.erase j)
    rw [show (Rᶜ.erase j) \ (Rᶜ \ S) = S.erase j by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨⟨hxne, hxRc⟩, hnot⟩ ↦ ⟨hxne, by_contra fun hxS ↦ hnot ⟨hxRc, hxS⟩⟩,
          fun ⟨hxne, hxS⟩ ↦ ⟨⟨hxne, hS hxS⟩, fun h ↦ h.2 hxS⟩⟩,
      intRank_erase_compl_eq_of_zeroForcedCols_eq_empty B R hzero hjRc,
      Finset.card_erase_of_mem hjS] at hle
    have hSne' : S.Nonempty := ⟨j, hjS⟩
    have hpos := Finset.Nonempty.card_pos hSne'; rw [ite_eq_left hSne']; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
    rw [Finset.sdiff_empty, ite_eq_right Finset.not_nonempty_empty, add_zero]
    exact Nat.le_add_right _ _
private lemma filter_lt_add_card_compl_eq_card_compounded {m₁ m₂ : ℕ}
    (R : Finset (Fin m₁)) (M : ↥R ↪ Fin m₂) (S : Finset (Fin (m₁ + m₂ - #R))) :
    let S₁ := Finset.univ.filter fun i : Fin m₁ ↦ compLeftEmb R M i ∈ S
    let S₂ := Finset.univ.filter fun j : Fin m₂ ↦ compRightEmb R M j ∈ S
    #S₁ + #((compRightImg R M)ᶜ ∩ S₂) = #S ∧
      (S.Nonempty → S₁.Nonempty ∨ ((compRightImg R M)ᶜ ∩ S₂).Nonempty) := by
  classical
  intro S₁ S₂
  have hc1 : #S₁ = #(S.filter (fun k ↦ k.1 < m₁)) := by
    rw [← Finset.card_image_of_injective S₁ (compLeftEmb R M).injective,
      show S₁.image (compLeftEmb R M) = S.filter (fun k ↦ k.1 < m₁) by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S₁]
        exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hi, compLeftEmb_lt_mA R M i⟩, fun ⟨hkS, hklt⟩ ↦
          let ⟨i, hi, _⟩ := exists_compLeftEmb_of_lt R M k hklt; ⟨i, hi.symm ▸ hkS, hi⟩⟩]
  have hc2 : #((compRightImg R M)ᶜ ∩ S₂) = #(S.filter (fun k ↦ m₁ ≤ k.1)) := by
    rw [← Finset.card_image_of_injective _ (compRightEmb R M).injective,
      show ((compRightImg R M)ᶜ ∩ S₂).image (compRightEmb R M) = S.filter (fun k ↦ m₁ ≤ k.1) by
        ext k; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and, S₂]
        refine ⟨fun ⟨j, ⟨hjimg, hjS⟩, heq⟩ ↦ heq ▸ ⟨hjS, (compRightEmb_ge_mA_iff R M j).mpr hjimg⟩,
          fun ⟨hkS, hkle⟩ ↦ ?_⟩
        have hRm₁ : #R ≤ m₁ := (Finset.card_le_univ R).trans_eq (Finset.card_fin m₁)
        obtain ⟨j, hj, -⟩ := exists_compRightEmb_of_le R M k (le_trans (Nat.sub_le _ _) hkle)
        exact ⟨j, ⟨(compRightEmb_ge_mA_iff R M j).mp (hj.symm ▸ hkle), hj.symm ▸ hkS⟩, hj⟩]
  have hd : Disjoint (S.filter (fun k ↦ k.1 < m₁)) (S.filter (fun k ↦ m₁ ≤ k.1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hu : S.filter (fun k ↦ k.1 < m₁) ∪ S.filter (fun k ↦ m₁ ≤ k.1) = S := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hk ↦ (Nat.lt_or_ge k.1 m₁).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩)⟩
  refine ⟨by rw [hc1, hc2, ← Finset.card_union_of_disjoint hd, hu], fun ⟨k, hk⟩ ↦ ?_⟩
  rcases Nat.lt_or_ge k.1 m₁ with hlt | hle
  · left; exact Finset.card_pos.mp (hc1 ▸ Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hlt⟩⟩)
  · right; exact Finset.card_pos.mp (hc2 ▸ Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hle⟩⟩)
private lemma intRank_colSubmatrix_compl_compounded_ge {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {P Q : Finpartition (Finset.univ : Finset (Fin m))}
    (R : Finset (Fin #P.parts)) (M : ↥R ↪ Fin #Q.parts)
    (hP : P ∈ posPartSet A) (hQ : Q ∈ posPartSet A)
    (hzero : zeroForcedCols (contractedMatrix A Q) (compRightImg R M) = ∅)
    (hcolDrop : colDropRank (contractedMatrix A P) R =
      colDropRank (contractedMatrix A Q) (compRightImg R M))
    (hrk : intRank (compounded (contractedMatrix A P) (contractedMatrix A Q) R M) =
      2 * intRank A - colDropRank (contractedMatrix A P) R)
    {S : Finset (Fin (#P.parts + #Q.parts - #R))} (hS : S.Nonempty) :
    intRank (compounded (contractedMatrix A P) (contractedMatrix A Q) R M) + 1 ≤
      intRank (colSubmatrix (compounded (contractedMatrix A P) (contractedMatrix A Q) R M) Sᶜ) +
        #S := by
  classical
  let B₁ := contractedMatrix A P; let B₂ := contractedMatrix A Q
  let S₁ := Finset.univ.filter fun i : Fin #P.parts ↦ compLeftEmb R M i ∈ S
  let S₂ := Finset.univ.filter fun j : Fin #Q.parts ↦ compRightEmb R M j ∈ S
  let T₂ := (compRightImg R M)ᶜ ∩ S₂; have hlb := compMatRankLB B₁ B₂ R M S; dsimp only at hlb
  rw [show (compRightImg R M)ᶜ \ S₂ = (compRightImg R M)ᶜ \ T₂ by
    ext j; simp only [T₂, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]; tauto] at hlb
  have hP_pos : IsPositive B₁ := (mem_posPartSet.mp hP).2
  have hP_rk : intRank B₁ = intRank A := mem_validPartSet.mp (mem_posPartSet.mp hP).1
  have hQ_rk : intRank B₂ = intRank A := mem_validPartSet.mp (mem_posPartSet.mp hQ).1
  have h1 : intRank B₁ + (if S₁.Nonempty then 1 else 0) ≤ intRank (colSubmatrix B₁ S₁ᶜ) + #S₁ := by
    by_cases h1ne : S₁.Nonempty
    · have hpos1 : 1 ≤ #S₁ := Finset.Nonempty.card_pos h1ne
      have hle := hP_pos.intRank_le_compl_add_sub_one h1ne; rw [ite_eq_left h1ne]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h1ne; rw [h1ne,
        ite_eq_right Finset.not_nonempty_empty, Finset.compl_empty,
        intRank_colSubmatrix_univ, Finset.card_empty, add_zero]
  have h2 := intRank_compl_sdiff_add_card_ge_of_zeroForcedCols_eq_empty B₂ (compRightImg R M) T₂
    hzero Finset.inter_subset_left
  obtain ⟨hcard_eq, hdisj_ne⟩ := filter_lt_add_card_compl_eq_card_compounded R M S
  have h12 : (if S₁.Nonempty then 1 else 0) + (if T₂.Nonempty then 1 else 0) ≥ 1 := by
    rcases hdisj_ne hS with h | h <;> [rw [ite_eq_left h]; rw [ite_eq_left h]] <;> omega
  have hcd := colDropRank_def B₂ (compRightImg R M)
  have hsub_le := intRank_colSubmatrix_le B₂ (compRightImg R M)ᶜ
  have hrk2 : intRank B₁ + intRank (colSubmatrix B₂ (compRightImg R M)ᶜ) =
      intRank (compounded B₁ B₂ R M) := by
    dsimp only [B₁, B₂] at hP_rk hQ_rk hcd hsub_le ⊢; rw [hrk, hcolDrop, hcd, hQ_rk, hP_rk]; omega
  dsimp only [B₁, B₂, S₁, S₂, T₂] at h1 h2 hlb hrk2 hcard_eq h12 ⊢; omega
private noncomputable def matchOption {m₁ m₂ : ℕ} (x₁ : Fin m₁ → ℤ) (x₂ : Fin m₂ → ℤ) :
    Fin m₁ → Option (Fin m₂) := by
  classical exact fun i ↦ if h : ∃ q : Fin m₂, x₂ q = x₁ i then some h.choose else none
private lemma matchOption_eq_some_iff {m₁ m₂ : ℕ} {x₁ : Fin m₁ → ℤ} {x₂ : Fin m₂ → ℤ}
    (hx₂ : Function.Injective x₂) {i : Fin m₁} {q : Fin m₂} :
    matchOption x₁ x₂ i = some q ↔ x₁ i = x₂ q := by
  classical unfold matchOption; split_ifs with h
  · exact ⟨fun hq ↦ ((Option.some.inj hq) ▸ h.choose_spec).symm,
      fun hxq ↦ congrArg some (hx₂ (h.choose_spec.trans hxq))⟩
  · exact ⟨fun hno ↦ absurd hno (by simp), fun hxq ↦ absurd ⟨q, hxq.symm⟩ h⟩
private lemma isPartialInj_matchOption {m₁ m₂ : ℕ} {x₁ : Fin m₁ → ℤ} {x₂ : Fin m₂ → ℤ}
    (hx₁ : Function.Injective x₁) (hx₂ : Function.Injective x₂) :
    ∀ i₁ i₂ q, matchOption x₁ x₂ i₁ = some q → matchOption x₁ x₂ i₂ = some q → i₁ = i₂ :=
  fun _ _ _ h1 h2 ↦ hx₁ (((matchOption_eq_some_iff hx₂).mp h1).trans
    ((matchOption_eq_some_iff hx₂).mp h2).symm)
private lemma exists_isSome_matchOption_of_not_disjoint {m₁ m₂ : ℕ}
    {x₁ : Fin m₁ → ℤ} {x₂ : Fin m₂ → ℤ}
    (hnd : ¬ Disjoint (Finset.univ.image x₁) (Finset.univ.image x₂)) :
    ∃ i, (matchOption x₁ x₂ i).isSome := by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd; rw [Finset.mem_image] at hz1 hz2
  obtain ⟨i, -, rfl⟩ := hz1; obtain ⟨q, -, hq⟩ := hz2
  classical unfold matchOption; exact ⟨i, by simp [show ∃ q', x₂ q' = x₁ i from ⟨q, hq⟩]⟩
private def optionDom {m₁ m₂ : ℕ} (f : Fin m₁ → Option (Fin m₂)) : Finset (Fin m₁) :=
  Finset.univ.filter fun i ↦ (f i).isSome
private def optionEmb {m₁ m₂ : ℕ} (f : Fin m₁ → Option (Fin m₂))
    (hinj : ∀ i₁ i₂ q, f i₁ = some q → f i₂ = some q → i₁ = i₂) : ↥(optionDom f) ↪ Fin m₂ where
  toFun i := Option.get (f i.1) (by simpa [optionDom] using i.2)
  inj' i₁ i₂ heq := by
    obtain ⟨q₁, hq₁⟩ := Option.isSome_iff_exists.mp (by simpa [optionDom] using i₁.2)
    obtain ⟨q₂, hq₂⟩ := Option.isSome_iff_exists.mp (by simpa [optionDom] using i₂.2)
    have hqeq : q₁ = q₂ := (by simp [hq₁] : Option.get (f i₁.1) _ = q₁).symm.trans
      (heq.trans (by simp [hq₂]))
    exact Subtype.ext (hinj i₁.1 i₂.1 q₁ hq₁ (hqeq ▸ hq₂))
private lemma card_overlap_pair_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    {P₁ Q₁ P₂ Q₂ : Finpartition (Finset.univ : Finset (Fin m))}
    (R₁ : Finset (Fin #P₁.parts)) (M₁ : ↥R₁ ↪ Fin #Q₁.parts)
    (R₂ : Finset (Fin #P₂.parts)) (M₂ : ↥R₂ ↪ Fin #Q₂.parts)
    (hP₂ : P₂ ∈ posPartSet A) (hQ₂ : Q₂ ∈ posPartSet A)
    (hzero₂ : zeroForcedCols (contractedMatrix A Q₂) (compRightImg R₂ M₂) = ∅)
    (hcolDrop₂ : colDropRank (contractedMatrix A P₂) R₂ =
      colDropRank (contractedMatrix A Q₂) (compRightImg R₂ M₂))
    (hrk₂ : intRank (compounded (contractedMatrix A P₂) (contractedMatrix A Q₂) R₂ M₂) =
      2 * intRank A - colDropRank (contractedMatrix A P₂) R₂) (n : ℕ) (hn : 1 ≤ n) :
    let C₁ := compounded (contractedMatrix A P₁) (contractedMatrix A Q₁) R₁ M₁
    let C₂ := compounded (contractedMatrix A P₂) (contractedMatrix A Q₂) R₂ M₂
    let ℓ₁ := #P₁.parts + #Q₁.parts - #R₁; let ℓ₂ := #P₂.parts + #Q₂.parts - #R₂
    let badPairs :=
      (properSolFinset C₁ (Fin.append b b) n ×ˢ properSolFinset C₂ (Fin.append b b) n).filter
        fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
    (#badPairs : ℝ) * (n : ℝ) ≤
      ((ℓ₂ + 1 : ℕ) : ℝ) ^ ℓ₁ * (n : ℝ) ^ ((ℓ₁ - intRank C₁) + (ℓ₂ - intRank C₂)) := by
  classical
  intro C₁ C₂ ℓ₁ ℓ₂ badPairs
  let validF := (Finset.univ : Finset (Fin ℓ₁ → Option (Fin ℓ₂))).filter fun f ↦
    (∃ i, (f i).isSome) ∧ ∀ i₁ i₂ q, f i₁ = some q → f i₂ = some q → i₁ = i₂
  have hsub : badPairs ⊆ validF.biUnion fun f ↦
      badPairs.filter fun p ↦ matchOption p.1 p.2 = f := fun p hp ↦ by
    have hpm := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_product, mem_properSolFinset, mem_properSolFinset] at hpm
    exact Finset.mem_biUnion.mpr ⟨matchOption p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      exists_isSome_matchOption_of_not_disjoint (Finset.mem_filter.mp hp).2,
      isPartialInj_matchOption hpm.1.2.1 hpm.2.2.1⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hnat_bound : ∀ f ∈ validF, #(badPairs.filter fun p ↦ matchOption p.1 p.2 = f) * n ≤
      n ^ ((ℓ₁ - intRank C₁) + (ℓ₂ - intRank C₂)) := fun f hf ↦ by
    have hf_prop := (Finset.mem_filter.mp hf).2
    let S₁ := optionDom f; let M' := optionEmb f hf_prop.2; let S₂ := compRightImg S₁ M'
    have hS₁ne : S₁.Nonempty :=
      let ⟨i, hi⟩ := hf_prop.1; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hS₂ne : S₂.Nonempty :=
      let ⟨i, hi⟩ := hS₁ne; ⟨M' ⟨i, hi⟩, (mem_compRightImg S₁ M' _).mpr ⟨⟨i, hi⟩, rfl⟩⟩
    let D := compounded C₁ C₂ S₁ M'; let bb := Fin.append (Fin.append b b) (Fin.append b b)
    let e :=
      compoundedProperSolEquiv C₁ C₂ S₁ M' (Fin.append b b) (Fin.append b b) (intInterval n : Set ℤ)
    let hmem (p : (Fin ℓ₁ → ℤ) × (Fin ℓ₂ → ℤ))
        (hp : p ∈ badPairs.filter (fun p ↦ matchOption p.1 p.2 = f)) :
        p.1 ∈ properSolSet C₁ (Fin.append b b) ∧ p.2 ∈ properSolSet C₂ (Fin.append b b) ∧
          (∀ i, p.1 i ∈ (intInterval n : Set ℤ)) ∧ (∀ j, p.2 j ∈ (intInterval n : Set ℤ)) ∧
          ∀ i k, p.1 i = p.2 k ↔ ∃ hi : i ∈ S₁, M' ⟨i, hi⟩ = k := by
      have hp_f := (Finset.mem_filter.mp hp).2
      have hp_bp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.mem_product, mem_properSolFinset, mem_properSolFinset] at hp_bp
      refine ⟨⟨hp_bp.1.1, hp_bp.1.2.1⟩, ⟨hp_bp.2.1, hp_bp.2.2.1⟩,
        fun i ↦ mem_intInterval.mpr (hp_bp.1.2.2 i),
        fun j ↦ mem_intInterval.mpr (hp_bp.2.2.2 j), fun i k ↦ ?_⟩
      rw [← matchOption_eq_some_iff hp_bp.2.2.1, hp_f]; constructor
      · intro hfi; have his : (f i).isSome = true := by simp [hfi]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩, ?_⟩
        change Option.get (f i) _ = k; simp [hfi]
      · rintro ⟨_, rfl⟩; exact (Option.some_get _).symm
    let mapPair : ((Fin ℓ₁ → ℤ) × (Fin ℓ₂ → ℤ)) → (Fin (ℓ₁ + ℓ₂ - #S₁) → ℤ) := fun p ↦
      if hp : p ∈ badPairs.filter (fun p ↦ matchOption p.1 p.2 = f)
      then (e.symm ⟨p, hmem p hp⟩).1 else 0
    have hcard_le :
        #(badPairs.filter fun p ↦ matchOption p.1 p.2 = f) ≤ #(properSolFinset D bb n) :=
      Finset.card_le_card_of_injOn mapPair (fun p hp ↦ by
        have hp' := Finset.mem_coe.mp hp; have hy := (e.symm ⟨p, hmem p hp'⟩).2
        rw [Finset.mem_coe, show mapPair p = (e.symm ⟨p, hmem p hp'⟩).1 from dite_eq_left hp',
          mem_properSolFinset]; exact ⟨hy.1.1, hy.1.2, fun k ↦ mem_intInterval.mp (hy.2 k)⟩)
        fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have hp₁' := Finset.mem_coe.mp hp₁; have hp₂' := Finset.mem_coe.mp hp₂
          rw [show mapPair p₁ = (e.symm ⟨p₁, hmem p₁ hp₁'⟩).1 from dite_eq_left hp₁',
            show mapPair p₂ = (e.symm ⟨p₂, hmem p₂ hp₂'⟩).1 from dite_eq_left hp₂'] at heq
          exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    have hD_le := card_properSolFinset_le D bb n; rw [Fintype.card_fin] at hD_le
    have hC_ge := intRank_compounded_ge C₁ C₂ S₁ M'
    have hS₂_ge :=
      intRank_colSubmatrix_compl_compounded_ge R₂ M₂ hP₂ hQ₂ hzero₂ hcolDrop₂ hrk₂ hS₂ne
    have hS_eq := card_compRightImg S₁ M'
    have hD_le_cols : intRank D ≤ ℓ₁ + ℓ₂ - #S₁ := by
      simpa [Fintype.card_fin] using intRank_le_card_cols D
    have hC₁_le : intRank C₁ ≤ ℓ₁ := by simpa [Fintype.card_fin] using intRank_le_card_cols C₁
    have hC₂_le : intRank C₂ ≤ ℓ₂ := by simpa [Fintype.card_fin] using intRank_le_card_cols C₂
    have hS₁_le : #S₁ ≤ ℓ₁ := (Finset.card_le_univ S₁).trans_eq (Finset.card_fin ℓ₁)
    dsimp only [D, S₂, C₁, C₂, ℓ₁, ℓ₂] at hD_le hC_ge hS₂_ge hS_eq hD_le_cols hC₁_le hC₂_le hS₁_le ⊢
    have h1_le : 1 ≤ (#P₁.parts + #Q₁.parts - #R₁ -
          intRank (compounded (contractedMatrix A P₁) (contractedMatrix A Q₁) R₁ M₁)) +
        (#P₂.parts + #Q₂.parts - #R₂ -
          intRank (compounded (contractedMatrix A P₂) (contractedMatrix A Q₂) R₂ M₂)) := by omega
    have hexp_le : (#P₁.parts + #Q₁.parts - #R₁) + (#P₂.parts + #Q₂.parts - #R₂) - #S₁ -
        intRank (compounded (compounded (contractedMatrix A P₁) (contractedMatrix A Q₁) R₁ M₁)
          (compounded (contractedMatrix A P₂) (contractedMatrix A Q₂) R₂ M₂) S₁ M') ≤
        (#P₁.parts + #Q₁.parts - #R₁ -
          intRank (compounded (contractedMatrix A P₁) (contractedMatrix A Q₁) R₁ M₁)) +
        (#P₂.parts + #Q₂.parts - #R₂ -
          intRank (compounded (contractedMatrix A P₂) (contractedMatrix A Q₂) R₂ M₂)) - 1 := by
      omega
    calc #(badPairs.filter fun p ↦ matchOption p.1 p.2 = f) * n
        ≤ #(properSolFinset D bb n) * n := Nat.mul_le_mul_right n hcard_le
      _ ≤ n ^ ((ℓ₁ - intRank C₁) + (ℓ₂ - intRank C₂) - 1) * n :=
          Nat.mul_le_mul_right n (hD_le.trans (Nat.pow_le_pow_right hn hexp_le))
      _ = n ^ ((ℓ₁ - intRank C₁) + (ℓ₂ - intRank C₂)) := by
          rw [← pow_succ, Nat.sub_add_cancel h1_le]
  have hsum_nat : #badPairs * n ≤ #validF * n ^ ((ℓ₁ - intRank C₁) + (ℓ₂ - intRank C₂)) :=
    ((Nat.mul_le_mul_right n ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans_eq
      (Finset.sum_mul ..)).trans <| (Finset.sum_le_sum fun f hf ↦ hnat_bound f hf).trans_eq <| by
        rw [Finset.sum_const, smul_eq_mul]
  exact_mod_cast hsum_nat.trans (Nat.mul_le_mul_right _
    ((Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_option])))

/-- **Almost-all-disjoint block-diagonal solution asymptotic (`\label{claim:almostAllDisjoint}`):**
for any finite family `j : Fin t → ι` of leading compounded blocks
`C_a = A_{P_a} ×_{M_a} A_{Q_a}` with positive factors, no zero-forced columns outside `im M_a`,
matching column-drop ranks, exact rank `2 * rk(A) - r_{R_a}(A_{P_a})`, and `Ω(n^{ℓ_a - rk(C_a)})`
proper solutions, the proper solution count of `blockDiagonal' (fun a ↦ C_{j a})` in `[n]` is
asymptotic to `∏ a, #(properSolFinset (C_{j a}) (Fin.append b b) n)` as `n → ∞`. -/
theorem almost_all_disjoint_blockDiagonal' {r m t : ℕ} {ι : Type*}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    (P Q : ι → Finpartition (Finset.univ : Finset (Fin m)))
    (R : ∀ i, Finset (Fin #(P i).parts)) (M : ∀ i, ↥(R i) ↪ Fin #(Q i).parts)
    (hP : ∀ i, P i ∈ posPartSet A) (hQ : ∀ i, Q i ∈ posPartSet A)
    (hzero : ∀ i, zeroForcedCols (contractedMatrix A (Q i)) (compRightImg (R i) (M i)) = ∅)
    (hcolDrop : ∀ i, colDropRank (contractedMatrix A (P i)) (R i) =
      colDropRank (contractedMatrix A (Q i)) (compRightImg (R i) (M i)))
    (hrk : ∀ i, intRank (compounded (contractedMatrix A (P i)) (contractedMatrix A (Q i))
      (R i) (M i)) = 2 * intRank A - colDropRank (contractedMatrix A (P i)) (R i))
    (hLB : ∀ i, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (#(P i).parts + #(Q i).parts - #(R i) -
        intRank (compounded (contractedMatrix A (P i)) (contractedMatrix A (Q i)) (R i) (M i))) ≤
        (#(properSolFinset (compounded (contractedMatrix A (P i)) (contractedMatrix A (Q i))
          (R i) (M i)) (Fin.append b b) n) : ℝ)) (j : Fin t → ι) :
    Tendsto (fun n : ℕ ↦
      (#(properSolFinset (blockDiagonal' fun a : Fin t ↦ compounded (contractedMatrix A (P (j a)))
            (contractedMatrix A (Q (j a))) (R (j a)) (M (j a)))
          (fun ⟨_, l⟩ ↦ Fin.append b b l) n) : ℝ) /
        ∏ a : Fin t, (#(properSolFinset (compounded (contractedMatrix A (P (j a)))
            (contractedMatrix A (Q (j a))) (R (j a)) (M (j a)))
          (Fin.append b b) n) : ℝ)) atTop (𝓝 1) := by
  classical
  let ℓ : ι → ℕ := fun i ↦ #(P i).parts + #(Q i).parts - #(R i)
  let C : ∀ i, Matrix (Fin (r + r)) (Fin (ℓ i)) ℤ := fun i ↦
    compounded (contractedMatrix A (P i)) (contractedMatrix A (Q i)) (R i) (M i)
  let B : ∀ a : Fin t, Matrix (Fin (r + r)) (Fin (ℓ (j a))) ℤ := fun a ↦ C (j a)
  let bFam : (Σ _ : Fin t, Fin (r + r)) → ℤ := fun ⟨_, l⟩ ↦ Fin.append b b l
  choose c hc N₀ hN₀ using fun a : Fin t ↦ hLB (j a)
  let cProd := ∏ a : Fin t, c a; have hcProd_pos : 0 < cProd := Finset.prod_pos fun a _ ↦ hc a
  let Nmax := max 1 (Finset.univ.sup N₀); let E := ∑ a : Fin t, (ℓ (j a) - intRank (C (j a)))
  let K : ℝ := ∑ a₁ : Fin t, ∑ a₂ : Fin t, ((ℓ (j a₂) + 1 : ℕ) : ℝ) ^ ℓ (j a₁)
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _
  let prodLB (n : ℕ) : ℝ := ∏ a : Fin t, (#(properSolFinset (C (j a)) (Fin.append b b) n) : ℝ)
  have hdenom_lb : ∀ n ≥ Nmax, cProd * (n : ℝ) ^ E ≤ prodLB n := fun n hn ↦ by
    rw [show cProd * (n : ℝ) ^ E = ∏ a : Fin t, (c a * (n : ℝ) ^ (ℓ (j a) - intRank (C (j a))))
      by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]]
    exact Finset.prod_le_prod₀ (fun a _ ↦ mul_nonneg (hc a).le (pow_nonneg (Nat.cast_nonneg n) _))
      fun a _ ↦ hN₀ a n ((Finset.le_sup (f := N₀) (Finset.mem_univ a)).trans
        ((le_max_right 1 _).trans hn))
  have hmain_bound : ∀ n ≥ Nmax, 1 - K / (cProd * (n : ℝ)) ≤
      (#(properSolFinset (blockDiagonal' B) bFam n) : ℝ) / prodLB n ∧
      (#(properSolFinset (blockDiagonal' B) bFam n) : ℝ) / prodLB n ≤ 1 := by
    intro n hn; have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let prodSet := Fintype.piFinset fun a : Fin t ↦ properSolFinset (C (j a)) (Fin.append b b) n
    let disjSet := prodSet.filter fun x ↦
      Pairwise fun a₁ a₂ ↦ Disjoint (Finset.univ.image (x a₁)) (Finset.univ.image (x a₂))
    let badSet := prodSet.filter fun x ↦
      ¬ Pairwise fun a₁ a₂ ↦ Disjoint (Finset.univ.image (x a₁)) (Finset.univ.image (x a₂))
    have hdisj_eq : #(properSolFinset (blockDiagonal' B) bFam n) = #disjSet := by
      rw [← Fintype.card_coe (properSolFinset (blockDiagonal' B) bFam n),
        ← Fintype.card_coe disjSet]
      exact Fintype.card_congr ((properSolFinsetBlockDiagonalEquiv B bFam n).trans
        (Equiv.subtypeEquivRight fun x ↦ by
          simp only [Set.mem_ofPred_eq, Finset.mem_filter, Fintype.mem_piFinset, prodSet, disjSet]
          rfl))
    let pairBad (a₁ a₂ : Fin t) := prodSet.filter fun x ↦
      ¬ Disjoint (Finset.univ.image (x a₁)) (Finset.univ.image (x a₂))
    have hbad_sub : badSet ⊆ (Finset.univ ×ˢ Finset.univ).biUnion fun p : Fin t × Fin t ↦
        if p.1 < p.2 then pairBad p.1 p.2 else ∅ := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      obtain ⟨a₁, a₂, hne, hnd⟩ : ∃ a₁ a₂ : Fin t, a₁ ≠ a₂ ∧
          ¬ Disjoint (Finset.univ.image (x a₁)) (Finset.univ.image (x a₂)) := by
        by_contra hno; exact hx.2 fun a₁ a₂ hne ↦ by_contra fun hnd ↦ hno ⟨a₁, a₂, hne, hnd⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.mem_biUnion.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, by rw [ite_eq_left hlt]; exact Finset.mem_filter.mpr ⟨hx.1, hnd⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(a₂, a₁), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, by
            rw [ite_eq_left hlt]; exact Finset.mem_filter.mpr ⟨hx.1, fun h ↦ hnd h.symm⟩⟩
    have hpair_bound : ∀ a₁ a₂ : Fin t, a₁ < a₂ →
        (#(pairBad a₁ a₂) : ℝ) * (n : ℝ) ≤ ((ℓ (j a₂) + 1 : ℕ) : ℝ) ^ ℓ (j a₁) * (n : ℝ) ^ E :=
      fun a₁ a₂ hlt ↦ by
        let pairFin := (properSolFinset (C (j a₁)) (Fin.append b b) n ×ˢ
          properSolFinset (C (j a₂)) (Fin.append b b) n).filter
          fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
        let restFin := Fintype.piFinset fun a : ↥({a₁, a₂} : Finset (Fin t))ᶜ ↦
          properSolFinset (C (j a.1)) (Fin.append b b) n
        have hcard_le : #(pairBad a₁ a₂) ≤ #pairFin * #restFin := by
          rw [← Finset.card_product]; refine Finset.card_le_card_of_injOn
            (fun x ↦ ((x a₁, x a₂), fun a : ↥({a₁, a₂} : Finset (Fin t))ᶜ ↦ x a.1)) (fun x hx ↦ by
              rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hx
              rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
                Fintype.mem_piFinset]; exact ⟨⟨⟨hx.1 a₁, hx.1 a₂⟩, hx.2⟩, fun a ↦ hx.1 a.1⟩)
            fun x₁ _ x₂ _ heq ↦ by
              ext a k; by_cases ha1 : a = a₁
              · subst ha1; exact congrFun (congrArg (fun q : (_ × _) × _ ↦ q.1.1) heq) k
              · by_cases ha2 : a = a₂
                · subst ha2; exact congrFun (congrArg (fun q : (_ × _) × _ ↦ q.1.2) heq) k
                · exact congrFun (congrFun (congrArg Prod.snd heq)
                    ⟨a, Finset.mem_compl.mpr (by simp [ha1, ha2])⟩) k
        have hrest_real : (#restFin : ℝ) ≤
            (n : ℝ) ^ (∑ a ∈ ({a₁, a₂} : Finset (Fin t))ᶜ, (ℓ (j a) - intRank (C (j a)))) := by
          have hr : (#restFin : ℝ) ≤ ((∏ a ∈ ({a₁, a₂} : Finset (Fin t))ᶜ,
              n ^ (ℓ (j a) - intRank (C (j a))) : ℕ) : ℝ) := by
            exact_mod_cast (by
              rw [Fintype.card_piFinset, Finset.prod_coe_sort ({a₁, a₂} : Finset (Fin t))ᶜ
                fun a ↦ #(properSolFinset (C (j a)) (Fin.append b b) n)]
              exact Finset.prod_le_prod fun a _ ↦ by
                simpa [C] using card_properSolFinset_le (C (j a)) (Fin.append b b) n :
              #restFin ≤ ∏ a ∈ ({a₁, a₂} : Finset (Fin t))ᶜ, n ^ (ℓ (j a) - intRank (C (j a))))
          push_cast at hr; simpa [Finset.prod_pow_eq_pow_sum] using hr
        have hE_split : (ℓ (j a₁) - intRank (C (j a₁))) + (ℓ (j a₂) - intRank (C (j a₂))) +
            ∑ a ∈ ({a₁, a₂} : Finset (Fin t))ᶜ, (ℓ (j a) - intRank (C (j a))) = E := by
          have hc := Finset.sum_compl_add_sum ({a₁, a₂} : Finset (Fin t))
            fun a ↦ ℓ (j a) - intRank (C (j a))
          rw [Finset.sum_pair hlt.ne] at hc; dsimp only [E]; omega
        refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le :
            (#(pairBad a₁ a₂) : ℝ) ≤ (#pairFin : ℝ) * (#restFin : ℝ)) hn_pos.le).trans ?_
        rw [show ((#pairFin : ℝ) * (#restFin : ℝ)) * (n : ℝ) =
            ((#pairFin : ℝ) * (n : ℝ)) * (#restFin : ℝ) by ring]
        refine (mul_le_mul (card_overlap_pair_le (R₁ := R (j a₁)) (M₁ := M (j a₁))
          (R₂ := R (j a₂)) (M₂ := M (j a₂)) (b := b) (hP (j a₂)) (hQ (j a₂))
          (hzero (j a₂)) (hcolDrop (j a₂)) (hrk (j a₂)) n hn1) hrest_real (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (Nat.cast_nonneg n) _))).trans_eq ?_
        rw [mul_assoc, ← pow_add, hE_split]
    have hbad_le : (#badSet : ℝ) * (n : ℝ) ≤ K * (n : ℝ) ^ E := by
      have h1 : (#badSet : ℝ) * (n : ℝ) ≤ (∑ p ∈ Finset.univ ×ˢ Finset.univ,
          (#(if p.1 < p.2 then pairBad p.1 p.2 else ∅) : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast
          (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le) hn_pos.le
      rw [Finset.sum_product, Finset.sum_mul,
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _] at h1
      have hK_eq : K * (n : ℝ) ^ E = ∑ a₁ : Fin t, ∑ a₂ : Fin t,
          ((ℓ (j a₂) + 1 : ℕ) : ℝ) ^ ℓ (j a₁) * (n : ℝ) ^ E := by
        dsimp only [K]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      refine h1.trans (hK_eq ▸ Finset.sum_le_sum fun a₁ _ ↦ Finset.sum_le_sum fun a₂ _ ↦ ?_)
      by_cases hlt : a₁ < a₂; · rw [ite_eq_left hlt]; exact hpair_bound a₁ a₂ hlt
      · rw [ite_eq_right hlt, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg n) _)
    have hdenom_pos : 0 < prodLB n :=
      lt_of_lt_of_le (mul_pos hcProd_pos (pow_pos hn_pos E)) (hdenom_lb n hn)
    have hbad_div : (#badSet : ℝ) / prodLB n ≤ K / (cProd * (n : ℝ)) := by
      rw [div_le_div_iff₀ hdenom_pos (mul_pos hcProd_pos hn_pos), mul_left_comm (#badSet : ℝ)]
      exact ((mul_le_mul_of_nonneg_left hbad_le hcProd_pos.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (hdenom_lb n hn) hK_nn)
    have hsum_real : (#disjSet : ℝ) + (#badSet : ℝ) = prodLB n := by
      dsimp only [prodLB]
      exact_mod_cast (Finset.card_filter_add_card_filter_not _).trans (Fintype.card_piFinset _)
    rw [hdisj_eq, show (#disjSet : ℝ) = prodLB n - (#badSet : ℝ) from eq_sub_of_add_eq hsum_real,
      sub_div, div_self hdenom_pos.ne']
    exact ⟨sub_le_sub_left hbad_div 1, sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hdenom_pos.le)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop hcProd_pos tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ K / (cProd * (n : ℝ))) atTop (𝓝 0)))
    tendsto_const_nhds (eventually_atTop.mpr ⟨Nmax, fun n hn ↦ (hmain_bound n hn).1⟩)
    (eventually_atTop.mpr ⟨Nmax, fun n hn ↦ (hmain_bound n hn).2⟩)

private lemma exists_ne_zero_sol_contracted_bot_threeAPMatrix :
    let P₀ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
    let B := contractedMatrix threeAPMatrix P₀
    let hP₀ : #P₀.parts = 3 := by simp [P₀]
    let R₀ : Finset (Fin #P₀.parts) := {Fin.cast hP₀.symm 0}
    ∃ y : ↥R₀ᶜ → ℤ, colSubmatrix B R₀ᶜ *ᵥ y = 0 ∧ ∀ j, y j ≠ 0 := by
  intro P₀ B hP₀ R₀
  obtain ⟨y₀, hy₀, hynz⟩ := isAbundant_threeAPMatrix.exists_ne_zero_sol_colSubmatrix_erase 0
  let e : Fin #P₀.parts ≃ Fin 3 := finCongr hP₀
  have hmem_erase : ∀ j : ↥R₀ᶜ, e j.1 ∈ Finset.univ.erase (0 : Fin 3) := by
    intro j
    refine Finset.mem_erase.mpr ⟨fun heq ↦ Finset.mem_compl.mp j.2 ?_, Finset.mem_univ _⟩
    have hj0 : j.1 = Fin.cast hP₀.symm 0 := by
      apply e.injective
      simpa [e] using heq
    simp [R₀, hj0]
  let eErase : ↥R₀ᶜ ≃ ↥(Finset.univ.erase (0 : Fin 3)) :=
    { toFun := fun j ↦ ⟨e j.1, hmem_erase j⟩
      invFun := fun u ↦ ⟨e.symm u.1, Finset.mem_compl.mpr fun hmem ↦ by
        have h0 := (Finset.mem_erase.mp u.2).1
        have h1 : e.symm u.1 = Fin.cast hP₀.symm 0 := Finset.mem_singleton.mp hmem
        apply h0
        simpa [e] using congrArg e h1⟩
      left_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1)
      right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1) }
  refine ⟨fun j ↦ y₀ (eErase j), ?_, fun j ↦ hynz (eErase j)⟩
  ext a
  have hB : ∀ j : Fin #P₀.parts, B a j = threeAPMatrix a (e j) := fun j ↦ by
    have happly := congrFun (congrFun (contractedMatrix_bot threeAPMatrix) a) (e j)
    simpa [B, P₀, e, reindex_apply] using happly
  have ha := congrFun hy₀ a
  simp only [mulVec, dotProduct, colSubmatrix_apply, Pi.zero_apply] at ha ⊢
  rw [← eErase.sum_comp fun u ↦ threeAPMatrix a u.1 * y₀ u] at ha
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ha
  rw [hB j.1]
  rfl

/-- Empty-overlap compounding `A ×_{∅} B` (denoted `A \dot{\times} B` in `.tex:389`). -/
noncomputable def emptyCompounded {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ) :
    Matrix (Fin (rA + rB)) (Fin (mA + mB - #(∅ : Finset (Fin mA)))) ℤ :=
  compounded A B ∅ ⟨fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
    fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)⟩

/-- Row and column dimensions of the `t`-fold iterated empty gluing of an `rB × mB` matrix. -/
def emptyGluingDims (rB mB : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (rB, mB)
  | t + 2 =>
      let prev := emptyGluingDims rB mB (t + 1)
      (prev.1 + rB, prev.2 + mB - #(∅ : Finset (Fin prev.2)))

/-- Iterated left-to-right empty-gluing `B \dot{\times} \cdots \dot{\times} B` (`t` copies,
matching `A(i_1, ..., i_u)` in `.tex:825`). -/
noncomputable def emptyGluingBlock {rB mB : ℕ} (B : Matrix (Fin rB) (Fin mB) ℤ) :
    (t : ℕ) → Matrix (Fin (emptyGluingDims rB mB t).1) (Fin (emptyGluingDims rB mB t).2) ℤ
  | 0 => ![]
  | 1 => B
  | t + 2 => emptyCompounded (emptyGluingBlock B (t + 1)) B

private lemma emptyCompounded_top_castAdd {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (a : Fin rA) (k : Fin (mA + mB - #(∅ : Finset (Fin mA)))) :
    emptyCompounded A B (Fin.castAdd rB a) k =
      if hk : k.1 < mA then A a ⟨k.1, hk⟩ else 0 := by
  let M₀ : ↥(∅ : Finset (Fin mA)) ↪ Fin mB :=
    ⟨fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
     fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)⟩
  by_cases hk : k.1 < mA
  · rw [dite_eq_left hk]
    have hle : (compLeftEmb (∅ : Finset (Fin mA)) M₀ ⟨k.1, hk⟩).1 = k.1 := by
      rw [compLeftEmb_val_of_notMem _ _ (Finset.notMem_empty _)]
      exact leftComplOrderIso_symm_val_eq (∅ : Finset (Fin mA))
        (by rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin, Nat.sub_zero])
        (fun _ ↦ Finset.mem_compl.mpr (Finset.notMem_empty _)) (fun _ _ h ↦ h)
        (a := ⟨k.1, hk⟩) (i := (⟨k.1, hk⟩ : Fin mA)) rfl
    have hkeq : k = compLeftEmb (∅ : Finset (Fin mA)) M₀ ⟨k.1, hk⟩ := Fin.ext hle.symm
    change compounded A B (∅ : Finset (Fin mA)) M₀ (Fin.castAdd rB a) k = A a ⟨k.1, hk⟩
    conv_lhs => rw [hkeq]
    exact compounded_top_compLeftEmb A B (∅ : Finset (Fin mA)) M₀ a ⟨k.1, hk⟩
  · rw [dite_eq_right hk]
    exact compounded_top_ge A B (∅ : Finset (Fin mA)) M₀ a (Nat.le_of_not_lt hk)

private lemma emptyCompounded_bot_natAdd {rA mA rB mB : ℕ}
    (A : Matrix (Fin rA) (Fin mA) ℤ) (B : Matrix (Fin rB) (Fin mB) ℤ)
    (b : Fin rB) (k : Fin (mA + mB - #(∅ : Finset (Fin mA)))) :
    emptyCompounded A B (Fin.natAdd rA b) k =
      if hk : mA ≤ k.1 then B b ⟨k.1 - mA, by
        have hklt : k.1 < mA + mB - #(∅ : Finset (Fin mA)) := k.2
        simp only [Finset.card_empty, tsub_zero] at hklt
        omega⟩ else 0 := by
  let M₀ : ↥(∅ : Finset (Fin mA)) ↪ Fin mB :=
    ⟨fun p ↦ False.elim (Finset.notMem_empty p.1 p.2),
     fun p ↦ False.elim (Finset.notMem_empty p.1 p.2)⟩
  by_cases hk : mA ≤ k.1
  · rw [dite_eq_left hk]
    have hklt : k.1 < mA + mB - #(∅ : Finset (Fin mA)) := k.2
    simp only [Finset.card_empty, tsub_zero] at hklt
    let j : Fin mB := ⟨k.1 - mA, by omega⟩
    have hj_not : j ∉ compRightImg (∅ : Finset (Fin mA)) M₀ := by
      rw [mem_compRightImg]
      rintro ⟨p, _⟩
      exact Finset.notMem_empty p.1 p.2
    have himg0 : compRightImg (∅ : Finset (Fin mA)) M₀ = (∅ : Finset (Fin mB)) := by
      ext x; simp [M₀]
    have hre : (compRightEmb (∅ : Finset (Fin mA)) M₀ j).1 = k.1 := by
      rw [compRightEmb_val_of_notMem _ _ hj_not,
        rightComplOrderIso_symm_val_eq_leftComplOrderIso himg0 (Finset.notMem_empty j),
        leftComplOrderIso_symm_val_eq (∅ : Finset (Fin mB))
          (by rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin, Nat.sub_zero])
          (fun _ ↦ Finset.mem_compl.mpr (Finset.notMem_empty _)) (fun _ _ h ↦ h)
          (a := j) (i := j) rfl]
      dsimp only [j]
      omega
    have hkeq : k = compRightEmb (∅ : Finset (Fin mA)) M₀ j := Fin.ext hre.symm
    change compounded A B (∅ : Finset (Fin mA)) M₀ (Fin.natAdd rA b) k = B b j
    conv_lhs => rw [hkeq]
    exact compounded_bot_compRightEmb A B (∅ : Finset (Fin mA)) M₀ b j
  · rw [dite_eq_right hk]
    have hlt : k.1 < mA - #(∅ : Finset (Fin mA)) := by
      simp only [Finset.card_empty, tsub_zero]
      omega
    exact compounded_bot_lt A B (∅ : Finset (Fin mA)) M₀ b hlt

/-- Row and column equivalences identifying `emptyGluingBlock B t` with `Fin t × Fin rB` and
`Fin t × Fin mB`. -/
def emptyGluingEquivs (rB mB : ℕ) :
    (t : ℕ) →
      (Fin (emptyGluingDims rB mB t).1 ≃ Fin t × Fin rB) ×
      (Fin (emptyGluingDims rB mB t).2 ≃ Fin t × Fin mB)
  | 0 =>
    ( { toFun := fun i ↦ Fin.elim0 i
        invFun := fun ⟨t, _⟩ ↦ Fin.elim0 t
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun ⟨t, _⟩ ↦ Fin.elim0 t },
      { toFun := fun j ↦ Fin.elim0 j
        invFun := fun ⟨t, _⟩ ↦ Fin.elim0 t
        left_inv := fun j ↦ Fin.elim0 j
        right_inv := fun ⟨t, _⟩ ↦ Fin.elim0 t } )
  | 1 =>
    ( { toFun := fun i ↦ (0, i)
        invFun := fun ⟨_, i⟩ ↦ i
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨t, i⟩ ↦ by fin_cases t; rfl },
      { toFun := fun j ↦ (0, j)
        invFun := fun ⟨_, j⟩ ↦ j
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨t, j⟩ ↦ by fin_cases t; rfl } )
  | t + 2 =>
    let ih := emptyGluingEquivs rB mB (t + 1)
    let prev := emptyGluingDims rB mB (t + 1)
    have hcols : prev.2 + mB - #(∅ : Finset (Fin prev.2)) = prev.2 + mB := by simp
    let eR1 : Fin (prev.1 + rB) ≃ Fin (t + 1) × Fin rB ⊕ Fin rB :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr ih.1 (Equiv.refl (Fin rB)))
    let eR2 : Fin (t + 1) × Fin rB ⊕ Fin rB ≃ Fin (t + 2) × Fin rB :=
      { toFun := Sum.elim (fun ⟨c, i⟩ ↦ (c.castSucc, i)) (fun i ↦ (Fin.last (t + 1), i))
        invFun := fun ⟨c, i⟩ ↦ Fin.lastCases (Sum.inr i) (fun c' ↦ Sum.inl (c', i)) c
        left_inv := by
          rintro (⟨c, i⟩ | i)
          · simp
          · simp
        right_inv := fun ⟨c, i⟩ ↦ by
          induction c using Fin.lastCases with
          | last => simp
          | cast c' => simp }
    let eC1 : Fin (prev.2 + mB - #(∅ : Finset (Fin prev.2))) ≃ Fin (t + 1) × Fin mB ⊕ Fin mB :=
      ((finCongr hcols).trans finSumFinEquiv.symm).trans
        (Equiv.sumCongr ih.2 (Equiv.refl (Fin mB)))
    let eC2 : Fin (t + 1) × Fin mB ⊕ Fin mB ≃ Fin (t + 2) × Fin mB :=
      { toFun := Sum.elim (fun ⟨c, j⟩ ↦ (c.castSucc, j)) (fun j ↦ (Fin.last (t + 1), j))
        invFun := fun ⟨c, j⟩ ↦ Fin.lastCases (Sum.inr j) (fun c' ↦ Sum.inl (c', j)) c
        left_inv := by
          rintro (⟨c, j⟩ | j)
          · simp
          · simp
        right_inv := fun ⟨c, j⟩ ↦ by
          induction c using Fin.lastCases with
          | last => simp
          | cast c' => simp }
    (eR1.trans eR2, eC1.trans eC2)

private def prodSigmaEquiv (α β : Type*) : α × β ≃ Σ _ : α, β where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma emptyGluingEquivs_symm_row_castSucc (rB mB t : ℕ) (c' : Fin (t + 1)) (i : Fin rB) :
    (emptyGluingEquivs rB mB (t + 2)).1.symm (c'.castSucc, i) =
      Fin.castAdd rB ((emptyGluingEquivs rB mB (t + 1)).1.symm (c', i)) := by
  change finSumFinEquiv (Equiv.sumCongr (emptyGluingEquivs rB mB (t + 1)).1.symm (Equiv.refl _)
    (Fin.lastCases (Sum.inr i) (fun c ↦ Sum.inl (c, i)) c'.castSucc)) = _
  rw [Fin.lastCases_castSucc]
  rfl

private lemma emptyGluingEquivs_symm_row_last (rB mB t : ℕ) (i : Fin rB) :
    (emptyGluingEquivs rB mB (t + 2)).1.symm (Fin.last (t + 1), i) =
      Fin.natAdd (emptyGluingDims rB mB (t + 1)).1 i := by
  change finSumFinEquiv (Equiv.sumCongr (emptyGluingEquivs rB mB (t + 1)).1.symm (Equiv.refl _)
    (Fin.lastCases (Sum.inr i) (fun c ↦ Sum.inl (c, i)) (Fin.last (t + 1)))) = _
  rw [Fin.lastCases_last]
  rfl

private lemma emptyGluingEquivs_symm_col_castSucc_val (rB mB t : ℕ) (c' : Fin (t + 1))
    (j : Fin mB) :
    ((emptyGluingEquivs rB mB (t + 2)).2.symm (c'.castSucc, j)).1 =
      ((emptyGluingEquivs rB mB (t + 1)).2.symm (c', j)).1 := by
  have hcols : (emptyGluingDims rB mB (t + 1)).2 + mB -
      #(∅ : Finset (Fin (emptyGluingDims rB mB (t + 1)).2)) =
      (emptyGluingDims rB mB (t + 1)).2 + mB := by simp
  change ((finCongr hcols).symm (finSumFinEquiv
    (Equiv.sumCongr (emptyGluingEquivs rB mB (t + 1)).2.symm (Equiv.refl _)
      (Fin.lastCases (Sum.inr j) (fun c ↦ Sum.inl (c, j)) c'.castSucc)))).1 = _
  rw [Fin.lastCases_castSucc]
  rfl

private lemma emptyGluingEquivs_symm_col_last_val (rB mB t : ℕ) (j : Fin mB) :
    ((emptyGluingEquivs rB mB (t + 2)).2.symm (Fin.last (t + 1), j)).1 =
      (emptyGluingDims rB mB (t + 1)).2 + j.1 := by
  have hcols : (emptyGluingDims rB mB (t + 1)).2 + mB -
      #(∅ : Finset (Fin (emptyGluingDims rB mB (t + 1)).2)) =
      (emptyGluingDims rB mB (t + 1)).2 + mB := by simp
  change ((finCongr hcols).symm (finSumFinEquiv
    (Equiv.sumCongr (emptyGluingEquivs rB mB (t + 1)).2.symm (Equiv.refl _)
      (Fin.lastCases (Sum.inr j) (fun c ↦ Sum.inl (c, j)) (Fin.last (t + 1)))))).1 = _
  rw [Fin.lastCases_last]
  rfl

private lemma emptyGluingBlock_reindex {rB mB : ℕ} (B : Matrix (Fin rB) (Fin mB) ℤ) (t : ℕ) :
    (emptyGluingBlock B t).reindex
        ((emptyGluingEquivs rB mB t).1.trans (prodSigmaEquiv (Fin t) (Fin rB)))
        ((emptyGluingEquivs rB mB t).2.trans (prodSigmaEquiv (Fin t) (Fin mB))) =
      blockDiagonal' (fun _ : Fin t ↦ B) := by
  induction t with
  | zero =>
    ext ⟨c, _⟩ _
    exact Fin.elim0 c
  | succ t ih =>
    cases t with
    | zero =>
      ext ⟨c₁, i₁⟩ ⟨c₂, j₂⟩
      fin_cases c₁; fin_cases c₂
      rfl
    | succ t =>
      ext ⟨c₁, i₁⟩ ⟨c₂, j₂⟩
      rw [reindex_apply, blockDiagonal'_apply]
      dsimp only
      by_cases hc : c₁ = c₂
      · subst hc
        rw [dite_eq_left rfl, cast_eq]
        induction c₁ using Fin.lastCases with
        | last =>
          have hge : (emptyGluingDims rB mB (t + 1)).2 ≤
              ((emptyGluingEquivs rB mB (t + 2)).2.symm (Fin.last (t + 1), j₂)).1 := by
            rw [emptyGluingEquivs_symm_col_last_val]; exact Nat.le_add_right _ _
          have hrow : (emptyGluingEquivs rB mB (t + 2)).1.symm (Fin.last (t + 1), i₁) =
              Fin.natAdd (emptyGluingDims rB mB (t + 1)).1 i₁ :=
            emptyGluingEquivs_symm_row_last rB mB t i₁
          change emptyCompounded (emptyGluingBlock B (t + 1)) B
              ((emptyGluingEquivs rB mB (t + 2)).1.symm (Fin.last (t + 1), i₁))
              ((emptyGluingEquivs rB mB (t + 2)).2.symm (Fin.last (t + 1), j₂)) = B i₁ j₂
          rw [hrow]
          refine (emptyCompounded_bot_natAdd (emptyGluingBlock B (t + 1)) B i₁ _).trans ?_
          rw [dite_eq_left hge]
          congr 1
          ext
          dsimp only [Fin.val_mk]
          rw [emptyGluingEquivs_symm_col_last_val, add_tsub_cancel_left]
        | cast c₁' =>
          have hc_eq : ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₁'.castSucc, j₂)).1 =
              ((emptyGluingEquivs rB mB (t + 1)).2.symm (c₁', j₂)).1 :=
            emptyGluingEquivs_symm_col_castSucc_val rB mB t c₁' j₂
          have hlt : ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₁'.castSucc, j₂)).1 <
              (emptyGluingDims rB mB (t + 1)).2 := by
            rw [hc_eq]; exact ((emptyGluingEquivs rB mB (t + 1)).2.symm (c₁', j₂)).2
          have hrow : (emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁) =
              Fin.castAdd rB ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) :=
            emptyGluingEquivs_symm_row_castSucc rB mB t c₁' i₁
          change emptyCompounded (emptyGluingBlock B (t + 1)) B
              ((emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁))
              ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₁'.castSucc, j₂)) = B i₁ j₂
          rw [hrow]
          refine (emptyCompounded_top_castAdd (emptyGluingBlock B (t + 1)) B
            ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) _).trans ?_
          rw [dite_eq_left hlt]
          have hcol_eq : (⟨((emptyGluingEquivs rB mB (t + 2)).2.symm (c₁'.castSucc, j₂)).1, hlt⟩ :
              Fin (emptyGluingDims rB mB (t + 1)).2) =
              (emptyGluingEquivs rB mB (t + 1)).2.symm (c₁', j₂) := Fin.ext hc_eq
          rw [hcol_eq]
          have hih := congrFun (congrFun ih ⟨c₁', i₁⟩) ⟨c₁', j₂⟩
          simpa [reindex_apply, blockDiagonal'_apply, prodSigmaEquiv] using hih
      · rw [dite_eq_right hc]
        induction c₁ using Fin.lastCases with
        | last =>
          induction c₂ using Fin.lastCases with
          | last => exact absurd rfl hc
          | cast c₂' =>
            have hlt : ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)).1 <
                (emptyGluingDims rB mB (t + 1)).2 := by
              rw [emptyGluingEquivs_symm_col_castSucc_val]
              exact ((emptyGluingEquivs rB mB (t + 1)).2.symm (c₂', j₂)).2
            have hrow : (emptyGluingEquivs rB mB (t + 2)).1.symm (Fin.last (t + 1), i₁) =
                Fin.natAdd (emptyGluingDims rB mB (t + 1)).1 i₁ :=
              emptyGluingEquivs_symm_row_last rB mB t i₁
            change emptyCompounded (emptyGluingBlock B (t + 1)) B
                ((emptyGluingEquivs rB mB (t + 2)).1.symm (Fin.last (t + 1), i₁))
                ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)) = 0
            rw [hrow]
            refine (emptyCompounded_bot_natAdd (emptyGluingBlock B (t + 1)) B i₁ _).trans ?_
            exact dite_eq_right (Nat.not_le_of_lt hlt)
        | cast c₁' =>
          induction c₂ using Fin.lastCases with
          | last =>
            have hge : (emptyGluingDims rB mB (t + 1)).2 ≤
                ((emptyGluingEquivs rB mB (t + 2)).2.symm (Fin.last (t + 1), j₂)).1 := by
              rw [emptyGluingEquivs_symm_col_last_val]; exact Nat.le_add_right _ _
            have hrow : (emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁) =
                Fin.castAdd rB ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) :=
              emptyGluingEquivs_symm_row_castSucc rB mB t c₁' i₁
            change emptyCompounded (emptyGluingBlock B (t + 1)) B
                ((emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁))
                ((emptyGluingEquivs rB mB (t + 2)).2.symm (Fin.last (t + 1), j₂)) = 0
            rw [hrow]
            refine (emptyCompounded_top_castAdd (emptyGluingBlock B (t + 1)) B
              ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) _).trans ?_
            exact dite_eq_right (Nat.not_lt_of_ge hge)
          | cast c₂' =>
            have hc' : c₁' ≠ c₂' := fun h ↦ hc (congrArg Fin.castSucc h)
            have hc_eq : ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)).1 =
                ((emptyGluingEquivs rB mB (t + 1)).2.symm (c₂', j₂)).1 :=
              emptyGluingEquivs_symm_col_castSucc_val rB mB t c₂' j₂
            have hlt : ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)).1 <
                (emptyGluingDims rB mB (t + 1)).2 := by
              rw [hc_eq]; exact ((emptyGluingEquivs rB mB (t + 1)).2.symm (c₂', j₂)).2
            have hrow : (emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁) =
                Fin.castAdd rB ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) :=
              emptyGluingEquivs_symm_row_castSucc rB mB t c₁' i₁
            change emptyCompounded (emptyGluingBlock B (t + 1)) B
                ((emptyGluingEquivs rB mB (t + 2)).1.symm (c₁'.castSucc, i₁))
                ((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)) = 0
            rw [hrow]
            refine (emptyCompounded_top_castAdd (emptyGluingBlock B (t + 1)) B
              ((emptyGluingEquivs rB mB (t + 1)).1.symm (c₁', i₁)) _).trans ?_
            rw [dite_eq_left hlt]
            have hcol_eq : (⟨((emptyGluingEquivs rB mB (t + 2)).2.symm (c₂'.castSucc, j₂)).1, hlt⟩ :
                Fin (emptyGluingDims rB mB (t + 1)).2) =
                (emptyGluingEquivs rB mB (t + 1)).2.symm (c₂', j₂) := Fin.ext hc_eq
            rw [hcol_eq]
            have hih := congrFun (congrFun ih ⟨c₁', i₁⟩) ⟨c₂', j₂⟩
            simpa [reindex_apply, blockDiagonal'_apply, hc', prodSigmaEquiv] using hih

/-- **Iterated empty-gluing form of `\label{claim:almostAllDisjoint}`:** for a leading
compounded block `C = A_P ×_M A_Q` and its `t`-fold iterated empty gluing
`A(t) = C \dot{\times} \cdots \dot{\times} C` (`.tex:825`), the proper solution count of `A(t)`
in `[n]` is asymptotic to `#(properSolFinset C (Fin.append b b) n) ^ t` as `n → ∞`. -/
theorem almost_all_disjoint_emptyGluing {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    (P Q : Finpartition (Finset.univ : Finset (Fin m)))
    (R : Finset (Fin #P.parts)) (M : ↥R ↪ Fin #Q.parts)
    (hP : P ∈ posPartSet A) (hQ : Q ∈ posPartSet A)
    (hzero : zeroForcedCols (contractedMatrix A Q) (compRightImg R M) = ∅)
    (hcolDrop : colDropRank (contractedMatrix A P) R =
      colDropRank (contractedMatrix A Q) (compRightImg R M))
    (hrk : intRank (compounded (contractedMatrix A P) (contractedMatrix A Q) R M) =
      2 * intRank A - colDropRank (contractedMatrix A P) R)
    (hLB : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (#P.parts + #Q.parts - #R -
        intRank (compounded (contractedMatrix A P) (contractedMatrix A Q) R M)) ≤
        (#(properSolFinset (compounded (contractedMatrix A P) (contractedMatrix A Q) R M)
          (Fin.append b b) n) : ℝ)) (t : ℕ) :
    let C := compounded (contractedMatrix A P) (contractedMatrix A Q) R M
    Tendsto (fun n : ℕ ↦
      (#(properSolFinset (emptyGluingBlock C t)
          (fun i ↦ Fin.append b b
            ((emptyGluingEquivs (r + r) (#P.parts + #Q.parts - #R) t).1 i).2) n) : ℝ) /
        (#(properSolFinset C (Fin.append b b) n) : ℝ) ^ t) atTop (𝓝 1) := by
  intro C
  have hmain := almost_all_disjoint_blockDiagonal' (fun _ : Unit ↦ P) (fun _ ↦ Q)
    (fun _ ↦ R) (fun _ ↦ M) (fun _ ↦ hP) (fun _ ↦ hQ) (fun _ ↦ hzero) (fun _ ↦ hcolDrop)
    (fun _ ↦ hrk) (fun _ ↦ hLB) (fun _ : Fin t ↦ ())
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmain
  refine hmain.congr fun n ↦ ?_
  congr 2
  classical
  let ℓ := #P.parts + #Q.parts - #R
  let eR : Fin (emptyGluingDims (r + r) ℓ t).1 ≃ (Σ _ : Fin t, Fin (r + r)) :=
    (emptyGluingEquivs (r + r) ℓ t).1.trans (prodSigmaEquiv (Fin t) (Fin (r + r)))
  let eC : Fin (emptyGluingDims (r + r) ℓ t).2 ≃ (Σ _ : Fin t, Fin ℓ) :=
    (emptyGluingEquivs (r + r) ℓ t).2.trans (prodSigmaEquiv (Fin t) (Fin ℓ))
  have hre : (emptyGluingBlock C t).reindex eR eC = blockDiagonal' fun _ : Fin t ↦ C :=
    emptyGluingBlock_reindex C t
  let S₁ := properSolFinset (blockDiagonal' fun _ : Fin t ↦ C)
    (fun x : (Σ _ : Fin t, Fin (r + r)) ↦ Fin.append b b x.2) n
  let S₂ := properSolFinset (emptyGluingBlock C t)
    (fun i ↦ Fin.append b b ((emptyGluingEquivs (r + r) ℓ t).1 i).2) n
  have hcard : #S₂ = #S₁ := by
    rw [← Fintype.card_coe S₂, ← Fintype.card_coe S₁]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨fun p ↦ x.1 (eC.symm p), by
          have hx := mem_properSolFinset.mp x.2
          refine mem_properSolFinset.mpr ⟨?_, fun p₁ p₂ hp ↦ ?_, fun p ↦ hx.2.2 _⟩
          · ext ⟨a, i⟩
            have h1 := congrFun hx.1 (eR.symm ⟨a, i⟩)
            have h2 : ((blockDiagonal' fun _ : Fin t ↦ C) *ᵥ fun p ↦ x.1 (eC.symm p)) ⟨a, i⟩ =
                ((emptyGluingBlock C t) *ᵥ x.1) (eR.symm ⟨a, i⟩) := by
              rw [← hre, mulVec, mulVec]
              simp only [dotProduct, reindex_apply]
              have hsum := eC.symm.sum_comp
                (fun j ↦ emptyGluingBlock C t (eR.symm ⟨a, i⟩) j * x.1 j)
              simpa [eC] using hsum
            have h3 : Fin.append b b ((emptyGluingEquivs (r + r) ℓ t).1 (eR.symm ⟨a, i⟩)).2 =
                Fin.append b b i := by
              change Fin.append b b ((emptyGluingEquivs (r + r) ℓ t).1
                ((emptyGluingEquivs (r + r) ℓ t).1.symm (a, i))).2 = Fin.append b b i
              rw [Equiv.apply_symm_apply]
            exact h2.trans (h1.trans h3)
          · exact eC.symm.injective (hx.2.1 hp)⟩
        invFun := fun y ↦ ⟨fun j ↦ y.1 (eC j), by
          have hy := mem_properSolFinset.mp y.2
          refine mem_properSolFinset.mpr ⟨?_, fun j₁ j₂ hj ↦ ?_, fun j ↦ hy.2.2 _⟩
          · ext i
            have h1 := congrFun hy.1 (eR i)
            have h2 : ((emptyGluingBlock C t) *ᵥ fun j ↦ y.1 (eC j)) i =
                ((blockDiagonal' fun _ : Fin t ↦ C) *ᵥ y.1) (eR i) := by
              rw [← hre, mulVec, mulVec]
              simp only [dotProduct, reindex_apply]
              have hsum := eC.symm.sum_comp
                (fun j ↦ emptyGluingBlock C t i j * y.1 (eC j))
              have hstep : ∑ x_1 : Σ _ : Fin t, Fin ℓ,
                  emptyGluingBlock C t i (eC.symm x_1) * y.1 (eC (eC.symm x_1)) =
                  ∑ x_1 : Σ _ : Fin t, Fin ℓ,
                  emptyGluingBlock C t (eR.symm (eR i)) (eC.symm x_1) * y.1 x_1 := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [eC.apply_symm_apply, eR.symm_apply_apply]
              exact hsum.symm.trans hstep
            exact h2.trans h1
          · exact eC.injective (hy.2.1 hj)⟩
        left_inv := fun x ↦ Subtype.ext (funext fun j ↦ congrArg x.1 (eC.symm_apply_apply j))
        right_inv := fun y ↦ Subtype.ext (funext fun p ↦ congrArg y.1 (eC.apply_symm_apply p)) }
  exact hcard.symm

/-- Joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`: all hypotheses of
`almost_all_disjoint_blockDiagonal'` hold for `P = Q = ⊥` and nonempty `R₀ = {0}`. -/
theorem threeAPMatrix_almost_all_disjoint_blockDiagonal' (t : ℕ) :
    let P₀ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
    let B := contractedMatrix threeAPMatrix P₀
    let hP₀ : #P₀.parts = 3 := by simp [P₀]
    let R₀ : Finset (Fin #P₀.parts) := {Fin.cast hP₀.symm 0}
    let M₀ : ↥R₀ ↪ Fin #P₀.parts := Function.Embedding.subtype _
    R₀.Nonempty ∧
      Tendsto (fun n : ℕ ↦
        (#(properSolFinset (blockDiagonal' fun _ : Fin t ↦ compounded B B R₀ M₀)
            (fun ⟨_, l⟩ ↦ Fin.append (0 : Fin 1 → ℤ) 0 l) n) : ℝ) /
          ∏ _a : Fin t, (#(properSolFinset (compounded B B R₀ M₀)
            (Fin.append (0 : Fin 1 → ℤ) 0) n) : ℝ)) atTop (𝓝 1) := by
  intro P₀ B hP₀ R₀ M₀
  have hpos : P₀ ∈ posPartSet threeAPMatrix := bot_mem_posPartSet isPositive_threeAPMatrix
  have hBpos : IsPositive B := (mem_posPartSet.mp hpos).2
  have hR₀_ne : R₀.Nonempty := Finset.singleton_nonempty _
  have himg : compRightImg R₀ M₀ = R₀ := compRightImg_subtype R₀
  have hy := exists_ne_zero_sol_contracted_bot_threeAPMatrix
  have hzero₀ : zeroForcedCols B R₀ = ∅ := (zeroForcedCols_eq_empty_iff B R₀).mpr fun j ↦
    let ⟨y, hy0, hynz⟩ := hy; ⟨y, hy0, hynz j⟩
  have hcol_drop : colDropRank B R₀ = 0 := by
    rw [colDropRank_def]
    have hcomp : R₀ᶜ = Finset.univ.erase (Fin.cast hP₀.symm 0) := by ext j; simp [R₀]
    rw [hcomp, hBpos.intRank_erase_eq _, Nat.sub_self]
  have hrk : intRank (compounded B B R₀ M₀) = 2 * intRank threeAPMatrix - colDropRank B R₀ := by
    change intRank (compoundedSelf B R₀) = _
    rw [intRank_compoundedSelf, show intRank (colSubmatrix B R₀ᶜ) = intRank B from by
      have hcomp : R₀ᶜ = Finset.univ.erase (Fin.cast hP₀.symm 0) := by ext j; simp [R₀]
      rw [hcomp, hBpos.intRank_erase_eq _], intRank_contractedMatrix_bot, hcol_drop]
    omega
  refine ⟨hR₀_ne, ?_⟩
  refine almost_all_disjoint_blockDiagonal' (fun _ : Unit ↦ P₀) (fun _ ↦ P₀) (fun _ ↦ R₀)
    (fun _ ↦ M₀) (fun _ ↦ hpos) (fun _ ↦ hpos) (fun _ ↦ by rw [himg]; exact hzero₀)
    (fun _ ↦ by rw [himg]) (fun _ ↦ hrk) (fun _ ↦ ?_) (fun _ ↦ ())
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset hBpos
    (b := (0 : Fin 1 → ℤ)) ⟨0, by simp [mem_solSet]⟩ R₀
  refine ⟨c, hc0, N₀, fun n hn ↦ ?_⟩; have h0 := hN₀ n hn
  rw [show compoundSuperset B R₀ = R₀ by rw [compoundSuperset_def, hzero₀, Finset.union_empty]]
    at h0
  change _ ≤ (#(properSolFinset (compoundedSelf B R₀) (Fin.append 0 0) n) : ℝ)
  have hcomp_eq : #P₀.parts + #P₀.parts - #R₀ - intRank (compoundedSelf B R₀) =
      2 * #P₀.parts - intRank B - intRank (colSubmatrix B R₀ᶜ) - #R₀ := by
    rw [intRank_compoundedSelf]; omega
  rwa [← hcomp_eq] at h0

/-- **Counterexample to the `.tex:846` rank bound (`\label{claim:almostAllDisjoint}`):**
for `A = threeAPMatrix = !![1, -2, 1]`, `P = Q = ⊥`, the valid nonempty leading triple
`R₀ = {0}`, `M₀ : 0 ↦ 0` (`C = B ×_{M₀} B`, `ℓ = 5`,
`zeroForcedCols B (compRightImg R₀ M₀) = ∅`), and single overlapping column `S = {0}` matched
with `Q_ovl = {3}` (`M : 0 ↦ 3`), we have `Q₁ = ∅` and `Q₂ = {1}`, so
`rk(B^{Q₁ᶜ}) = 1 < 2 = rk(B) - #Q₁ + 1` and the compounded rank `rk(C ×_M C) = 4` is strictly
smaller than the line-846/847 lower bound `5`. -/
theorem erratum_almostAllDisjoint_line846_counterexample :
    let P₀ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
    let B := contractedMatrix threeAPMatrix P₀
    let hP₀ : #P₀.parts = 3 := by simp [P₀]
    let R₀ : Finset (Fin #P₀.parts) := {Fin.cast hP₀.symm 0}
    let M₀ : ↥R₀ ↪ Fin #P₀.parts := Function.Embedding.subtype _
    let C := compounded B B R₀ M₀
    let ℓ : ℕ := #P₀.parts + #P₀.parts - #R₀
    have hℓ : ℓ = 5 := by simp [ℓ, R₀, hP₀]
    let S : Finset (Fin ℓ) := {Fin.cast hℓ.symm 0}
    let Q_ovl : Finset (Fin ℓ) := {Fin.cast hℓ.symm 3}
    let M : ↥S ↪ Fin ℓ :=
      ⟨fun _ ↦ Fin.cast hℓ.symm 3, fun a b _ ↦ Subtype.ext
        ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    let Q₁ : Finset (Fin #P₀.parts) := Finset.univ.filter fun i ↦ compLeftEmb R₀ M₀ i ∈ Q_ovl
    let Q₂ : Finset (Fin #P₀.parts) := Finset.univ.filter fun j ↦ compRightEmb R₀ M₀ j ∈ Q_ovl
    R₀.Nonempty ∧ zeroForcedCols B (compRightImg R₀ M₀) = ∅ ∧
      intRank C = 2 ∧
      Q₁ = ∅ ∧ Q₂ = {Fin.cast hP₀.symm 1} ∧ #Q_ovl = 1 ∧
      intRank (colSubmatrix B Q₁ᶜ) = 1 ∧
      intRank (colSubmatrix B Q₁ᶜ) < intRank B - #Q₁ + 1 ∧
      intRank (compounded C C S M) = 4 ∧
      intRank (compounded C C S M) <
        intRank C + (intRank B - #Q₁ + 1) +
          (intRank (colSubmatrix B (compRightImg R₀ M₀)ᶜ) - #Q₂ + 1) ∧
      intRank (compounded C C S M) <
        intRank C + 2 * intRank threeAPMatrix - #Q_ovl + 2 -
          colDropRank B (compRightImg R₀ M₀) := by
  intro P₀ B hP₀ R₀ M₀ C ℓ hℓ S Q_ovl M Q₁ Q₂
  have hR₀_ne : R₀.Nonempty := Finset.singleton_nonempty _
  have himg : compRightImg R₀ M₀ = R₀ := compRightImg_subtype R₀
  have hBpos : IsPositive B := (mem_posPartSet.mp (bot_mem_posPartSet isPositive_threeAPMatrix)).2
  have hBrk : intRank B = 1 := by
    simp only [B, P₀, intRank_contractedMatrix_bot, intRank_threeAPMatrix]
  have hy := exists_ne_zero_sol_contracted_bot_threeAPMatrix
  have hzero₀ : zeroForcedCols B (compRightImg R₀ M₀) = ∅ := by
    rw [himg]
    exact (zeroForcedCols_eq_empty_iff B R₀).mpr fun j ↦ let ⟨y, hy0, hynz⟩ := hy; ⟨y, hy0, hynz j⟩
  have hCpos : IsPositive C := isPositive_compoundedSelf hBpos hy
  have hB_erase0 : intRank (colSubmatrix B R₀ᶜ) = 1 := by
    have hcomp : R₀ᶜ = Finset.univ.erase (Fin.cast hP₀.symm 0) := by ext j; simp [R₀]
    rw [hcomp, hBpos.intRank_erase_eq _, hBrk]
  have hCrk : intRank C = 2 := by
    change intRank (compoundedSelf B R₀) = 2
    rw [intRank_compoundedSelf, hBrk, hB_erase0]
  have hQ₁ : Q₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    dsimp only [Q_ovl] at hmem
    rw [Finset.mem_singleton] at hmem
    have hlt := compLeftEmb_lt_mA R₀ M₀ i
    rw [hmem, Fin.val_cast] at hlt
    change 3 < #P₀.parts at hlt
    omega
  let j₁ : Fin #P₀.parts := Fin.cast hP₀.symm 1
  have hj₁_img : compRightEmb R₀ M₀ j₁ = Fin.cast hℓ.symm 3 := by
    have hj₁_not : j₁ ∉ compRightImg R₀ M₀ := by
      rw [himg]
      intro hmem
      have heq := Finset.mem_singleton.mp hmem
      have hval := congrArg Fin.val heq
      simp [j₁] at hval
    have hval := compRightEmb_val_of_notMem R₀ M₀ hj₁_not
    let k := (rightComplOrderIso R₀ M₀).symm ⟨j₁, Finset.mem_compl.mpr hj₁_not⟩
    have hord_0 : k.1 = 0 := by
      by_contra hk0
      have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      let z0 : Fin (#P₀.parts - #R₀) := ⟨0, hk_pos.trans k.isLt⟩
      have hlt_fin : z0 < k := hk_pos
      have hlt := (rightComplOrderIso R₀ M₀).lt_iff_lt.mpr hlt_fin
      rw [OrderIso.apply_symm_apply] at hlt
      let w0 : Fin #P₀.parts := ((rightComplOrderIso R₀ M₀) z0).1
      have hw0_not : w0 ∉ compRightImg R₀ M₀ := Finset.mem_compl.mp
        ((rightComplOrderIso R₀ M₀) z0).2
      have hw0_ne0 : w0 ≠ Fin.cast hP₀.symm 0 := by
        intro hw0
        apply hw0_not
        rw [himg, hw0]
        exact Finset.mem_singleton_self _
      have hw0_lt : w0.1 < j₁.1 := hlt
      have hj₁_val : j₁.1 = 1 := by simp [j₁]
      have hw0_val : w0.1 = 0 := by omega
      apply hw0_ne0
      ext
      simp [hw0_val]
    ext
    rw [hval]
    change #P₀.parts + k.1 = (Fin.cast hℓ.symm 3).1
    rw [hord_0, hP₀]
    simp
  have hQ₂ : Q₂ = {j₁} := by
    ext j
    dsimp only [Q₂, Q_ovl]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ (compRightEmb R₀ M₀).injective (hj.trans hj₁_img.symm),
      fun hj ↦ hj ▸ hj₁_img⟩
  have hcomp_rk : intRank (compounded C C S M) = 4 := by
    have hle : intRank (compounded C C S M) ≤ 4 :=
      (intRank_le_card_rows _).trans_eq (Fintype.card_fin _)
    have hMimg : compRightImg S M = Q_ovl := by
      ext k
      simp only [mem_compRightImg, Finset.mem_singleton, Q_ovl]
      exact ⟨fun ⟨_, ha⟩ ↦ ha.symm,
        fun hk ↦ ⟨⟨Fin.cast hℓ.symm 0, Finset.mem_singleton_self _⟩, hk.symm⟩⟩
    have hC_erase : intRank (colSubmatrix C Q_ovlᶜ) = 2 := by
      have hcomp : Q_ovlᶜ = Finset.univ.erase (Fin.cast hℓ.symm 3) := by ext k; simp [Q_ovl]
      rw [hcomp, hCpos.intRank_erase_eq _, hCrk]
    have hlb := compMatRankLB C C S M ∅
    dsimp only at hlb
    have hE1 : (Finset.univ.filter fun i : Fin ℓ ↦
        compLeftEmb S M i ∈ (∅ : Finset _)) = ∅ := by ext i; simp
    have hE2 : (Finset.univ.filter fun j : Fin ℓ ↦
        compRightEmb S M j ∈ (∅ : Finset _)) = ∅ := by ext j; simp
    rw [hE1, hE2, hMimg, Finset.compl_empty, Finset.compl_empty, Finset.sdiff_empty,
      intRank_colSubmatrix_univ, intRank_colSubmatrix_univ, hCrk, hC_erase] at hlb
    omega
  have hB_Q₁ : intRank (colSubmatrix B Q₁ᶜ) = 1 := by
    rw [hQ₁, Finset.compl_empty, intRank_colSubmatrix_univ, hBrk]
  have hB_img : intRank (colSubmatrix B (compRightImg R₀ M₀)ᶜ) = 1 := by
    rw [himg, hB_erase0]
  have hcd_img : colDropRank B (compRightImg R₀ M₀) = 0 := by
    rw [himg, colDropRank_def, hB_erase0, hBrk, Nat.sub_self]
  refine ⟨hR₀_ne, hzero₀, hCrk, hQ₁, hQ₂, Finset.card_singleton _, hB_Q₁, ?_, hcomp_rk, ?_, ?_⟩
  · rw [hB_Q₁, hBrk, hQ₁, Finset.card_empty]; omega
  · rw [hcomp_rk, hCrk, hBrk, hB_img, hQ₁, hQ₂, Finset.card_empty, Finset.card_singleton]
    omega
  · rw [hcomp_rk, hCrk, intRank_threeAPMatrix, Finset.card_singleton, hcd_img]; omega

end AlmostAllDisjoint

end Papers.arxiv_2111_03526
