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

public import Papers.arxiv_2111_09250.MiddleBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Bounds for Left Shapes (`well-conditioned-L.tex`)

Trivial left-ribbon identities, level-projector invariance, left-shape separator/edge lower bounds,
and pointwise core spectral-norm and high-excess Frobenius bounds for `9`-sparse permissible left
shapes (`well-conditioned-L.tex:17-90`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Trivial Left Ribbons and Projection Identities -/

/-- A trivial ribbon `trivialRibbon S.1` lies in `validLeftMidSkeletons n d D_V` (`d ≤ D_V`). -/
theorem trivialRibbon_mem_validLeftMidSkeletons {n d D_V : ℕ} (hd : d ≤ D_V) (S : SubsetsLe n d) :
    trivialRibbon S.1 ∈ validLeftMidSkeletons n d D_V := by
  classical
  have hprop : (trivialRibbon S.1).IsProper := Ribbon.isProper_iff.mpr Multiset.nodup_zero
  have hVle : (trivialRibbon S.1).V.card ≤ D_V := S.2.trans hd
  have hleft : (trivialRibbon S.1).IsLeft := by
    refine ⟨hprop, fun T hT ↦ ?_, fun _ h ↦ (Multiset.notMem_zero _ h).elim,
      fun x _ hx ↦ (hx (by simpa using ‹x ∈ (trivialRibbon S.1).V›)).elim⟩
    constructor
    · intro hTmvs
      have hsub : S.1 ⊆ T := by
        intro a ha
        obtain ⟨z, hz, hzT⟩ := hTmvs.1 a ha a ha SimpleGraph.Walk.nil
        have hza : z = a := by simpa using hz
        exact hza ▸ hzT
      exact Finset.Subset.antisymm hT hsub
    · rintro rfl
      refine ⟨fun a ha b _ w ↦ ⟨a, SimpleGraph.Walk.start_mem_support w, ha⟩, ?_⟩
      change S.1.card = mvsCard (trivialRibbon S.1).simpleGraph S.1 S.1
      apply le_antisymm
      · obtain ⟨T₀, hT₀sep, hT₀card⟩ := exists_mvs (trivialRibbon S.1).simpleGraph S.1 S.1
        rw [← hT₀card]
        refine Finset.card_le_card fun a ha ↦ ?_
        obtain ⟨z, hz, hzT⟩ := hT₀sep a ha a ha SimpleGraph.Walk.nil
        have hza : z = a := by simpa using hz
        exact hza ▸ hzT
      · exact mvsCard_le_card fun a ha b _ w ↦ ⟨a, SimpleGraph.Walk.start_mem_support w, ha⟩
  have hsk : (trivialRibbon S.1).IsMidSkeleton :=
    ⟨hprop, by ext e; simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr ⟨hprop, S.2, S.2, hVle⟩, hleft⟩, hsk⟩

/-- Trivial augmented left ribbons have `leftCondWeight = 1` whenever `d ≤ D_V`. -/
theorem leftCondWeight_trivial {n d D_V : ℕ} (hd : d ≤ D_V) (k p : ℝ) (S : SubsetsLe n d) :
    leftCondWeight n d D_V k p (augLeftOfMid (trivialRibbon S.1)) = 1 := by
  classical
  set L₀ := trivialRibbon S.1
  set U := augLeftOfMid L₀
  have hL₀m : L₀ ∈ validLeftMidSkeletons n d D_V := trivialRibbon_mem_validLeftMidSkeletons hd S
  have hUm : U ∈ augLeftSet n d D_V := Finset.mem_image_of_mem augLeftOfMid hL₀m
  have hUsp : U.IsSparse 9 := by
    simp only [AugRibbon.isSparse_iff, AugRibbon.nonABEdges_eq]
    have hE : U.toRibbon.edgeSupport = ∅ := by simp [U, L₀,
      Ribbon.edgeSupport_eq]
    rw [hE, Finset.empty_inter, Finset.card_empty]
    exact Nat.zero_le _
  have hnosup : ∀ R ∈ augLeftSet n d D_V, U.IsSubRibbon R → R = U := by
    intro R hR hsub
    obtain ⟨L₁, hL₁m, rfl⟩ := Finset.mem_image.mp hR
    have hL₁sk := (Finset.mem_filter.mp hL₁m).2
    have hV : L₁.V = S.1 := hsub.1.symm
    have hA : L₁.A = S.1 := hsub.2.1.symm
    have hB : L₁.B = S.1 := hsub.2.2.1.symm
    have hE0 : L₁.E = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun e he ↦ ?_
      have he_mid : e ∈ L₁.midEdges := hL₁sk.2 ▸ Multiset.mem_toFinset.mpr he
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hu : u ∈ L₁.A ∩ L₁.B := by
          rw [hA, hB, Finset.inter_self, ← hV]
          exact L₁.hE _ he u (Sym2.mem_mk_left u v)
        exact (Finset.mem_filter.mp he_mid).2.2.2 u (Sym2.mem_mk_left u v) hu
    have hL₁eq : L₁ = L₀ := Ribbon.ext hV hE0 hA hB
    rw [hL₁eq]
  have hcond := condWeight_eq_self_of_no_proper_super (s_base := 7) (s_res := 2) (Keep := KeepLeft)
    (p := p) (𝒮 := augLeftSet n d D_V) (stdWeight k p) hUm hUsp (augLeftSet_valid hUm).2.2.1
    (fun _ hR ↦ (augLeftSet_valid hR).1) hnosup
  change condWeight 7 2 KeepLeft p (augLeftSet n d D_V) (stdWeight k p) U = 1
  rw [hcond]
  simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]
  simp only [U, L₀, augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E,
    trivialRibbon_V, trivialRibbon_E, trivialRibbon_A,
    trivialRibbon_B, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
    AugRibbon.toRibbon_B, Finset.inter_self,
    Finset.union_self, Finset.sdiff_self, Finset.card_empty, zero_mul, Nat.cast_zero, add_zero,
    Multiset.card_zero, pow_zero, mul_one]
  have h1 : (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
      (S.1.card.choose 2 : ℝ) = 0 := by ring
  have h2 : (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
  rw [h1, h2, Real.rpow_zero, Real.rpow_zero, one_mul]

/-- Summing `subMatrix` over trivial augmented left ribbons of size `j` equals `π_j`. -/
theorem sum_trivial_augLeft_eq_indepProjMatrixCard {n d D_V j : ℕ} (hd : d ≤ D_V)
    (p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∑ R ∈ @Finset.filter _ (fun R : AugRibbon n ↦
        R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧ R.B.card = j) (Classical.decPred _)
        (augLeftSet n d D_V),
      R.subMatrix d p ω = indepProjMatrixCard n d j ω := by
  classical
  let 𝒯 : Finset (AugRibbon n) := (augLeftSet n d D_V).filter fun R ↦
    R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧ R.B.card = j
  let 𝒮_j : Finset (SubsetsLe n d) := Finset.univ.filter fun S : SubsetsLe n d ↦ S.1.card = j
  have h𝒯_eq : 𝒯 = 𝒮_j.image fun S ↦ augLeftOfMid (trivialRibbon S.1) := by
    ext R
    simp only [𝒯, 𝒮_j, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hR, _, ⟨hVA, hVB, hE0⟩, hBj⟩
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hR
      change L₀.V = L₀.A at hVA
      change L₀.V = L₀.B at hVB
      change L₀.E = 0 at hE0
      change L₀.B.card = j at hBj
      have hAd : L₀.A.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.1
      refine ⟨⟨L₀.V, hVA.symm ▸ hAd⟩, ?_, ?_⟩
      · change L₀.V.card = j; rw [hVB]; exact hBj
      · have hL₀eq : trivialRibbon L₀.V = L₀ := Ribbon.ext rfl hE0.symm hVA hVB
        rw [hL₀eq]
    · rintro ⟨S, hSj, rfl⟩
      have hL₀m := trivialRibbon_mem_validLeftMidSkeletons hd S
      refine ⟨Finset.mem_image_of_mem _ hL₀m, ?_, ⟨rfl, rfl, rfl⟩, hSj⟩
      simp only [AugRibbon.isSparse_iff, AugRibbon.nonABEdges_eq]
      have hE : (augLeftOfMid (trivialRibbon S.1)).toRibbon.edgeSupport = ∅ := by
        simp [Ribbon.edgeSupport_eq]
      rw [hE, Finset.empty_inter, Finset.card_empty]
      exact Nat.zero_le _
  refine (Finset.sum_congr (s₂ := 𝒯) (by ext R; simp [𝒯]) fun _ _ ↦ rfl).trans ?_
  rw [h𝒯_eq, Finset.sum_image]
  · ext I J
    simp only [Matrix.sum_apply, AugRibbon.subMatrix_apply,
      indepProjMatrixCard_eq_diagonal,
      Matrix.diagonal_apply, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E,
        augLeftOfMid_F_miss, augLeftOfMid_Q_quasi, trivialRibbon_E,
        trivialRibbon_A, trivialRibbon_B, pBiasedCharMultiset_zero,
      Multiset.map_zero, Multiset.prod_zero, one_mul, mul_one]
    by_cases hIJ : I = J
    · subst hIJ
      by_cases hIj : I.1.card = j
      · rw [ite_eq_left rfl, ite_eq_left hIj, Finset.sum_eq_single I]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          congr 1; ext e
          simp [Ribbon.bdEdges_eq, Ribbon.abEdges_eq, mem_edgesInside, crossEdges_eq]
        · intro S _ hne
          rw [ite_eq_right (fun h : I.1 = S.1 ∧ I.1 = S.1 ↦ hne (Subtype.ext h.1.symm))]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIj⟩)).elim
      · rw [ite_eq_left rfl, ite_eq_right hIj]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hSj := (Finset.mem_filter.mp hS).2
        rw [ite_eq_right fun h : I.1 = S.1 ∧ I.1 = S.1 ↦ hIj (h.1.symm ▸ hSj)]
    · rw [ite_eq_right hIJ]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [ite_eq_right fun h : I.1 = S.1 ∧ J.1 = S.1 ↦ hIJ (Subtype.ext (h.1.trans h.2.symm))]
  · intro S₁ _ S₂ _ hEq
    exact Subtype.ext (congrArg AugRibbon.V hEq)

/-- Level-`i` projector invariance on the left for any permissible augmented ribbon `R` with
`R.A.card = i`. -/
theorem indepProjMatrixCard_mul_subMatrix {n d i : ℕ} (p : ℝ) {R : AugRibbon n}
    (hperm : R.IsPermissible) (hAi : R.A.card = i) (ω : NonDiagEdge n → Bool) :
    indepProjMatrixCard n d i ω * R.subMatrix d p ω = R.subMatrix d p ω := by
  have hpi := (AugRibbon.permissible_has_pi (d := d) p hperm ω).1
  ext I J
  have hIJ := congrFun (congrFun hpi I) J
  simp only [indepProjMatrixCard_eq_diagonal, indepProjMatrix_eq_diagonal, Matrix.diagonal_mul,
    AugRibbon.subMatrix_apply
    ] at hIJ ⊢
  by_cases h : I.1 = R.A ∧ J.1 = R.B
  · rw [ite_eq_left h] at hIJ ⊢
    rw [ite_eq_left (h.1.symm ▸ hAi)]
    exact hIJ
  · rw [ite_eq_right h, mul_zero]

/-- Orthogonality of `subMatrix * subMatrixᵀ` across distinct right-boundary sizes `R₁.B.card ≠
R₂.B.card`. -/
theorem subMatrix_mul_transpose_eq_zero_of_card_ne {n d : ℕ} (p : ℝ) {R₁ R₂ : AugRibbon n}
    (hne : R₁.B.card ≠ R₂.B.card) (ω : NonDiagEdge n → Bool) :
    R₁.subMatrix d p ω * (R₂.subMatrix d p ω)ᵀ = 0 := by
  ext I K
  simp only [Matrix.mul_apply, Matrix.transpose_apply, AugRibbon.subMatrix_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases h1 : I.1 = R₁.A ∧ J.1 = R₁.B
  · by_cases h2 : K.1 = R₂.A ∧ J.1 = R₂.B
    · exact (hne (by rw [← h1.2, h2.2])).elim
    · rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

/-- Level-`i` projector invariance for an augmented shape's `subGraphMatrix` when every ribbon in
its orbit is permissible and `α.U.card = i`. -/
theorem indepProjMatrixCard_mul_subGraphMatrix {n d i : ℕ} (p : ℝ) {α : AugShape}
    (hperm : ∀ R ∈ α.ribbons n, R.IsPermissible) (hUi : α.U.card = i) (ω : NonDiagEdge n → Bool) :
    indepProjMatrixCard n d i ω * α.subGraphMatrix n d p ω = α.subGraphMatrix n d p ω := by
  classical
  rw [α.subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hR
  exact indepProjMatrixCard_mul_subMatrix p (hperm _ hR)
    (by change (α.U.map φ).card = i; rw [Finset.card_map, hUi]) ω

/-- Operator norm of `indepProjMatrixCard n d j ω` is at most `1`. -/
theorem matOpNorm_indepProjMatrixCard_le_one (n d j : ℕ) (ω : NonDiagEdge n → Bool) :
    matOpNorm (indepProjMatrixCard n d j ω) ≤ 1 := by
  rw [matOpNorm_le_iff _ (by norm_num)]
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hval : (Matrix.toEuclideanLin (indepProjMatrixCard n d j ω) x) S =
      (if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0) * x S := by
    change ((indepProjMatrixCard n d j ω) *ᵥ x.ofLp) S = _
    simp [indepProjMatrixCard_eq_diagonal, Matrix.mulVec_diagonal]
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have hc_le : |(if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0)| ≤ 1 := by
    split_ifs
    · rw [indSetIndicator_eq_ite]; split_ifs <;> norm_num
    · norm_num
  have hsq : |(if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (if S.1.card = j then indSetIndicator (edgesInside S.1) ω else 0)]
  nlinarith [sq_nonneg |x S|]

/-! ### Left-Shape Separator & Edge Lower Bounds (`well-conditioned-L.tex:78-79`) -/

/-- For any left ribbon `R`, `|V_α| ≤ |T|` and `|V_α| ≤ |U_α|` for every vertex separator `T` of
`α := AugShape.ofRibbon R`. -/
theorem ofRibbon_left_sep_ge {n : ℕ} {R : AugRibbon n} (hL : R.toRibbon.IsLeft)
    {T : Finset (Fin (AugShape.ofRibbon R).v)}
    (hTsep : IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V T) :
    (AugShape.ofRibbon R).V.card ≤ T.card ∧
      (AugShape.ofRibbon R).V.card ≤ (AugShape.ofRibbon R).U.card := by
  have hBmvs : IsMinVertexSep R.toRibbon.simpleGraph R.A R.B R.B :=
    (hL.2.1 R.B R.hB).mpr rfl
  have hAsep : IsVertexSep R.toRibbon.simpleGraph R.A R.B R.A :=
    fun a ha _ _ w ↦ ⟨a, SimpleGraph.Walk.start_mem_support w, ha⟩
  have hTsep' : IsVertexSep R.toRibbon.simpleGraph R.A R.B (T.map (ofRibbonEmbed R)) :=
    (ofRibbon_isVertexSep_iff R T).mp hTsep
  constructor
  · rw [ofRibbon_V_card R]
    have h1 := mvsCard_le_card hTsep'
    rw [Finset.card_map, ← hBmvs.2] at h1
    exact h1
  · rw [ofRibbon_V_card R, ofRibbon_U_card R]
    have h1 := mvsCard_le_card hAsep
    rw [← hBmvs.2] at h1
    exact h1

/-- **Left-shape edge lower bound (`well-conditioned-L.tex:78`)**:
for any proper left ribbon `R` and any vertex separator `T` of `α := AugShape.ofRibbon R`,
`(|V(α)| : ℤ) - |T| + |V_α| - |U_α| ≤ |E(α)| - |E(T)|`. -/
theorem ofRibbon_left_edge_lb {n : ℕ} {R : AugRibbon n} (hL : R.toRibbon.IsLeft)
    {T : Finset (Fin (AugShape.ofRibbon R).v)}
    (hTsep : IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V T) :
    ((AugShape.ofRibbon R).v : ℤ) - (T.card : ℤ) +
        ((AugShape.ofRibbon R).V.card : ℤ) - ((AugShape.ofRibbon R).U.card : ℤ) ≤
      ((AugShape.ofRibbon R).E.card : ℤ) - (((AugShape.ofRibbon R).sepEdges T).card : ℤ) := by
  classical
  let φ := ofRibbonEmbed R
  let S := T.map φ
  have hSV : S ⊆ R.V := by
    rw [← ofRibbon_map_univ R]; exact Finset.map_subset_map.mpr (Finset.subset_univ T)
  have hSsep : IsVertexSep R.toRibbon.simpleGraph R.A R.B S :=
    (ofRibbon_isVertexSep_iff R T).mp hTsep
  have hBmvs : IsMinVertexSep R.toRibbon.simpleGraph R.A R.B R.B :=
    (hL.2.1 R.B R.hB).mpr rfl
  let A_avoid : Finset (Fin n) := R.A.filter fun a ↦ ∀ s ∈ S, ¬ R.toRibbon.simpleGraph.Reachable a s
  let seed : Finset (Fin n) := S ∪ A_avoid
  -- Step 1: `R.A \ A_avoid` separates `R.A` from `R.B`, so `|A_avoid| ≤ |R.A| - |R.B|`.
  have hA_hit_sep : IsVertexSep R.toRibbon.simpleGraph R.A R.B (R.A \ A_avoid) := by
    intro a ha b hb w
    obtain ⟨s, hs, hsS⟩ := hSsep a ha b hb w
    refine ⟨a, SimpleGraph.Walk.start_mem_support w, Finset.mem_sdiff.mpr ⟨ha, fun hav ↦ ?_⟩⟩
    exact (Finset.mem_filter.mp hav).2 s hsS ⟨w.takeUntil s hs⟩
  have hBmvs_le : R.B.card ≤ (R.A \ A_avoid).card := by
    rw [hBmvs.2]; exact mvsCard_le_card hA_hit_sep
  have hA_avoid_le : A_avoid.card + R.B.card ≤ R.A.card := by
    have hsplit : (R.A \ A_avoid).card + A_avoid.card = R.A.card :=
      Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun a ↦ ∀ s ∈ S, ¬ R.toRibbon.simpleGraph.Reachable a s) R.A)
    omega
  -- Step 2: Every `b ∈ R.B` reaches `R.A` (since `R.B` is an MVS).
  have hB_reach_A : ∀ b ∈ R.B, ∃ a ∈ R.A, R.toRibbon.simpleGraph.Reachable b a := by
    intro b hb
    by_contra hno; push Not at hno
    have hsep : IsVertexSep R.toRibbon.simpleGraph R.A R.B (R.B.erase b) := by
      intro a ha b' hb' w
      by_cases hbb' : b' = b
      · exact (hno a ha ⟨(hbb' ▸ w).reverse⟩).elim
      · exact ⟨b', SimpleGraph.Walk.end_mem_support w, Finset.mem_erase.mpr ⟨hbb', hb'⟩⟩
    have hcard := mvsCard_le_card hsep
    rw [← hBmvs.2, Finset.card_erase_of_mem hb] at hcard
    have hpos : 0 < R.B.card := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  -- Step 3: Every `v ∈ R.V` reaches `seed = S ∪ A_avoid`.
  have hreach_seed : ∀ v ∈ R.V, ∃ k : ℕ, ∃ u ∈ seed,
      ∃ w : R.toRibbon.simpleGraph.Walk v u, w.length = k := by
    intro v hv
    by_cases hvS : ∃ s ∈ S, R.toRibbon.simpleGraph.Reachable v s
    · obtain ⟨s, hs, ⟨w⟩⟩ := hvS
      exact ⟨w.length, s, Finset.mem_union_left _ hs, w, rfl⟩
    · push Not at hvS
      have hvB : v ∉ R.B := by
        intro hvB
        obtain ⟨a, ha, ⟨w⟩⟩ := hB_reach_A v hvB
        obtain ⟨s, hs, hsS⟩ := hSsep a ha v hvB w.reverse
        exact hvS s hsS ⟨(w.reverse.dropUntil s hs).reverse⟩
      obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hv hvB)
      have ha_av : a ∈ A_avoid := Finset.mem_filter.mpr ⟨ha, fun s hs hras ↦
        hvS s hs (SimpleGraph.Reachable.trans ⟨w.reverse⟩ hras)⟩
      exact ⟨w.reverse.length, a, Finset.mem_union_right _ ha_av, w.reverse, rfl⟩
  -- Step 4: BFS parent edge injects `R.V \ seed` into edges not contained in `S`.
  let dist : Fin n → ℕ := fun v ↦
    if h : v ∈ R.V then Nat.find (hreach_seed v h) else 0
  have hdist_zero_of_mem : ∀ v ∈ R.V, v ∈ seed → dist v = 0 := fun v hv hvseed ↦ by
    dsimp only [dist]; rw [dite_eq_left hv]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreach_seed v hv)
      ⟨v, hvseed, SimpleGraph.Walk.nil, rfl⟩)
  have hdist_step : ∀ v ∈ R.V \ seed, ∃ u ∈ R.V,
      R.toRibbon.simpleGraph.Adj v u ∧ dist u < dist v := by
    intro v hv
    obtain ⟨hvV, hvnot⟩ := Finset.mem_sdiff.mp hv
    have hspec := Nat.find_spec (hreach_seed v hvV)
    obtain ⟨t, htseed, w, hwlen⟩ := hspec
    cases w with
    | nil => exact (hvnot htseed).elim
    | @cons _ u _ hvu w' =>
      have huV : u ∈ R.V := R.hE _ (Ribbon.simpleGraph_adj.mp hvu).2 u (Sym2.mem_mk_right _ _)
      refine ⟨u, huV, hvu, ?_⟩
      dsimp only [dist]
      rw [dite_eq_left huV, dite_eq_left hvV]
      have hule : Nat.find (hreach_seed u huV) ≤ w'.length :=
        Nat.find_min' (hreach_seed u huV) ⟨t, htseed, w', rfl⟩
      simp only [SimpleGraph.Walk.length_cons] at hwlen
      omega
  let nonSepE : Finset (NonDiagEdge n) :=
    R.toRibbon.edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S
  let parentEdge : {v // v ∈ R.V \ seed} → {e // e ∈ nonSepE} := fun ⟨v, hv⟩ ↦
    let u := Classical.choose (hdist_step v hv)
    let hadj := (Classical.choose_spec (hdist_step v hv)).2.1
    ⟨⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hadj.ne⟩,
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadj).2,
        fun hall ↦ (Finset.mem_sdiff.mp hv).2
          (Finset.mem_union_left _ (hall v (Sym2.mem_mk_left v u)))⟩⟩
  have hinj : Function.Injective parentEdge := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    set u₁ := Classical.choose (hdist_step v₁ hv₁)
    set u₂ := Classical.choose (hdist_step v₂ hv₂)
    have hsym : s(v₁, u₁) = s(v₂, u₂) :=
      congrArg (fun x : {e // e ∈ nonSepE} ↦ x.1.1) hEq
    have hlt₁ : dist u₁ < dist v₁ := (Classical.choose_spec (hdist_step v₁ hv₁)).2.2
    have hlt₂ : dist u₂ < dist v₂ := (Classical.choose_spec (hdist_step v₂ hv₂)).2.2
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · rw [h1, h2] at hlt₁; omega
  have hcard_le : (R.V \ seed).card ≤ nonSepE.card := by
    have h1 := Fintype.card_le_of_injective parentEdge hinj
    rwa [Fintype.card_coe, Fintype.card_coe] at h1
  have hseed_sub : seed ⊆ R.V :=
    Finset.union_subset hSV ((Finset.filter_subset _ R.A).trans R.hA)
  have hseed_le : seed.card ≤ S.card + A_avoid.card := Finset.card_union_le S A_avoid
  have hVsdiff : (R.V \ seed).card + seed.card = R.V.card :=
    Finset.card_sdiff_add_card_eq_card hseed_sub
  -- Step 5: Translate `nonSepE.card` back to `(AugShape.ofRibbon R).E.card - (sepEdges T).card`.
  have hEcard : (AugShape.ofRibbon R).E.card = (AugShape.ofRibbon R).edgeSupport.card :=
    (Multiset.toFinset_card_of_nodup ((ofRibbon_E_nodup R).mpr hL.1)).symm
  have hmap_nonsep :
      ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).map
          (mapNonDiagEdgeEmb φ) = nonSepE := by
    ext ed
    simp only [nonSepE, Finset.mem_map, Finset.mem_filter, ← ofRibbon_map_edgeSupport R]
    constructor
    · rintro ⟨e₀, ⟨he₀, hnot⟩, rfl⟩
      refine ⟨⟨e₀, he₀, rfl⟩, fun hall ↦ hnot fun x hx ↦ ?_⟩
      have hmemS : φ x ∈ S := hall (φ x) ((mem_mapNonDiagEdge_iff φ e₀ (φ x)).mpr ⟨x, hx, rfl⟩)
      obtain ⟨y, hyT, hEq⟩ := Finset.mem_map.mp hmemS
      exact (φ.injective hEq) ▸ hyT
    · rintro ⟨⟨e₀, he₀, rfl⟩, hnot⟩
      refine ⟨e₀, ⟨he₀, fun hall ↦ hnot fun y hy ↦ ?_⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ y).mp hy
      exact Finset.mem_map_of_mem φ (hall x hx)
  have hsplit : ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).card +
      ((AugShape.ofRibbon R).sepEdges T).card = (AugShape.ofRibbon R).edgeSupport.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := (AugShape.ofRibbon R).edgeSupport) (p := fun e ↦ ∀ x ∈ e.1, x ∈ T)
    have hsep_card : ((AugShape.ofRibbon R).sepEdges T).card =
        ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ∀ x ∈ e.1, x ∈ T).card := by
      rw [AugShape.sepEdges_eq]; congr 1; ext e; simp
    omega
  have hnonsep_eq : nonSepE.card =
      ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).card := by
    rw [← hmap_nonsep, Finset.card_map]
  have hSv : (AugShape.ofRibbon R).v = R.V.card := (ofRibbon_map_fields R).1
  have hSU : (AugShape.ofRibbon R).U.card = R.A.card := ofRibbon_U_card R
  have hSVc : (AugShape.ofRibbon R).V.card = R.B.card := ofRibbon_V_card R
  have hScard : S.card = T.card := Finset.card_map φ
  omega

/-! ### Pointwise Core & High-Excess Bounds for Nontrivial Left Shapes -/

/-- Helper: separator supremum bound for a proper left ribbon `R`. -/
private lemma left_sup_bound {n D_V : ℕ} {k p : ℝ} (hn : 1 ≤ n) (hDV : 1 ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    {R : AugRibbon n} (hL : R.toRibbon.IsLeft)
    (hα_iso : (AugShape.ofRibbon R).isolatedVerts = ∅) :
    let α := AugShape.ofRibbon R
    let a : ℕ := α.v - α.U.card
    let Δ : ℕ := α.U.card - α.V.card
    (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
      Finset.sup' α.separators α.separators_nonempty (fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) ≤
      (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
        (2 * Real.sqrt k) ^ Δ := by
  intro α a Δ
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2p_pos : 0 < 2 * p := by positivity
  have h2p_le1 : 2 * p ≤ 1 := by linarith
  have hsqrt2p_pos : 0 < Real.sqrt (2 * p) := Real.sqrt_pos.mpr h2p_pos
  have hsqrt2p_le1 : Real.sqrt (2 * p) ≤ 1 := Real.sqrt_le_one.mpr h2p_le1
  have hsqrt_p_le : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hU_le_v : α.U.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.U
  have hsep_ex := ofRibbon_left_sep_ge hL (T := α.V)
    (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)
  have hV_le_U : α.V.card ≤ α.U.card := hsep_ex.2
  have hw_eq : α.vertexExcess = (a : ℝ) + (Δ : ℝ) / 2 := by
    simp only [AugShape.vertexExcess_eq]
    have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sub hU_le_v]
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [Δ]; rw [Nat.cast_sub hV_le_U]
    push_cast; linarith
  have hmul_sup : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
      Finset.sup' α.separators α.separators_nonempty (fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) =
      Finset.sup' α.separators α.separators_nonempty fun T ↦
        (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
          ((n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by
    apply le_antisymm
    · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (k / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ α.E.card by positivity) with h0 | hpos
      · obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
        have h0L : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
            Finset.sup' α.separators α.separators_nonempty (fun T ↦
              (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) = 0 := by rw [← h0, zero_mul]
        have h0R : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
            ((n : ℝ) ^ (((α.v - T₀.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T₀).card) = 0 := by rw [← h0, zero_mul]
        rw [h0L, ← h0R]
        exact Finset.le_sup' (f := fun T ↦
          (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
            ((n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card)) hT₀
      · rw [← le_div_iff₀' hpos, Finset.sup'_le_iff]
        intro T hT
        rw [le_div_iff₀' hpos]
        exact Finset.le_sup' (f := fun T ↦
          (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
            ((n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card)) hT
    · rw [Finset.sup'_le_iff]
      intro T hT
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT) (by positivity)
  rw [hmul_sup, Finset.sup'_le_iff]
  intro T hT
  have hTsep : IsVertexSep α.toShape.simpleGraph α.U α.V T :=
    (AugShape.mem_separators α T).mp hT
  have hV_le_T : α.V.card ≤ T.card := (ofRibbon_left_sep_ge hL hTsep).1
  have hT_le_v : T.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  set b : ℕ := T.card - α.V.card
  have hsepE_le : (α.sepEdges T).card ≤ α.E.card := by
    have h1 : α.E.card = α.edgeSupport.card :=
      (Multiset.toFinset_card_of_nodup ((ofRibbon_E_nodup R).mpr hL.1)).symm
    rw [h1]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hE_diff : (a : ℤ) - (b : ℤ) ≤ ((α.E.card - (α.sepEdges T).card : ℕ) : ℤ) := by
    have hlb := ofRibbon_left_edge_lb hL hTsep
    change (α.v : ℤ) - (T.card : ℤ) + (α.V.card : ℤ) - (α.U.card : ℤ) ≤
      (α.E.card : ℤ) - ((α.sepEdges T).card : ℤ) at hlb
    dsimp only [a, b]
    omega
  have hcomb : (α.sepCombExp T : ℝ) = (a : ℝ) + (b : ℝ) := by
    rw [sepCombExp_eq_vertexExcess_add α hTsep, hw_eq]
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [Δ]; rw [Nat.cast_sub hV_le_U]
    have hbR : (b : ℝ) = (T.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [b]; rw [Nat.cast_sub hV_le_T]
    push_cast; linarith
  have hcomb_nat : α.sepCombExp T = a + b := by exact_mod_cast hcomb
  have hvT_eq : ((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) =
      (a : ℝ) + (Δ : ℝ) - (b : ℝ) := by
    rw [hα_iso, Finset.card_empty, add_zero, Nat.cast_sub hT_le_v]
    have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sub hU_le_v]
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [Δ]; rw [Nat.cast_sub hV_le_U]
    have hbR : (b : ℝ) = (T.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [b]; rw [Nat.cast_sub hV_le_T]
    linarith
  have hsqrt_cancel : (Real.sqrt (p / (1 - p))) ^ α.E.card *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card =
      (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) := by
    have hinv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv, inv_pow, ← pow_sub₀ _ (Real.sqrt_pos.mpr (div_pos hp0 h1p)).ne' hsepE_le]
  have hp_pow_le : (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) ≤
      (Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹ := by
    calc (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card)
        ≤ (Real.sqrt (2 * p)) ^ (α.E.card - (α.sepEdges T).card) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_p_le _
      _ = (Real.sqrt (2 * p)) ^ ((α.E.card - (α.sepEdges T).card : ℕ) : ℤ) :=
          (zpow_natCast _ _).symm
      _ ≤ (Real.sqrt (2 * p)) ^ ((a : ℤ) - (b : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hsqrt2p_pos hsqrt2p_le1 hE_diff
      _ = (Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹ := by
          rw [zpow_sub₀ hsqrt2p_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hn_split : (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) =
      (Real.sqrt (n : ℝ)) ^ a * (Real.sqrt (n : ℝ)) ^ Δ * ((Real.sqrt (n : ℝ)) ^ b)⁻¹ := by
    rw [hvT_eq, show ((a : ℝ) + (Δ : ℝ) - (b : ℝ)) / 2 =
        (a : ℝ) / 2 + (Δ : ℝ) / 2 - (b : ℝ) / 2 by ring,
      Real.rpow_sub hn_pos, Real.rpow_add hn_pos, div_eq_mul_inv]
    have hsq : ∀ m : ℕ, (n : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ m := fun m ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hsq a, hsq Δ, hsq b]
  have h4_split : (4 : ℝ) ^ α.vertexExcess = (4 : ℝ) ^ a * (2 : ℝ) ^ Δ := by
    rw [hw_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((Δ : ℝ) / 2) = (Δ : ℝ) by ring, Real.rpow_natCast]
  have hkn_split : (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ Δ =
      (k / (n : ℝ)) ^ a * (Real.sqrt k) ^ Δ := by
    rw [hw_eq]
    rcases eq_or_lt_of_le hk with rfl | hkpos
    · rw [zero_div]
      cases Δ with
      | zero => simp
      | succ m =>
        have hpos_exp : (0 : ℝ) < (a : ℝ) + ((m + 1 : ℕ) : ℝ) / 2 := by positivity
        rw [Real.zero_rpow hpos_exp.ne', zero_mul, Real.sqrt_zero, zero_pow (Nat.succ_ne_zero m),
          mul_zero]
    · have hkn_pos : 0 < k / (n : ℝ) := div_pos hkpos hn_pos
      rw [Real.rpow_add hkn_pos, Real.rpow_natCast, mul_assoc]
      congr 1
      have h1 : (k / (n : ℝ)) ^ ((Δ : ℝ) / 2) = (Real.sqrt (k / (n : ℝ))) ^ Δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hkn_pos.le]; congr 1; ring
      rw [h1, ← mul_pow, Real.sqrt_div hk, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
  have hb_le1 : ((5 * (D_V : ℝ)) / Real.sqrt (2 * (n : ℝ) * p)) ^ b ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact hsep_cancel
  have hsqrt_prod : Real.sqrt (2 * (n : ℝ) * p) = Real.sqrt (n : ℝ) * Real.sqrt (2 * p) := by
    rw [show 2 * (n : ℝ) * p = (n : ℝ) * (2 * p) by ring, Real.sqrt_mul hn_pos.le]
  calc (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
        ((n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card)
      = ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (n : ℝ)) ^ Δ) *
          ((Real.sqrt (p / (1 - p))) ^ α.E.card *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) *
          ((Real.sqrt (n : ℝ)) ^ a * ((Real.sqrt (n : ℝ)) ^ b)⁻¹) *
          ((4 : ℝ) ^ a * (2 : ℝ) ^ Δ) *
          ((5 * (D_V : ℝ)) ^ a * (5 * (D_V : ℝ)) ^ b) := by
        rw [hn_split, h4_split, hcomb_nat, pow_add]; ring
    _ ≤ ((k / (n : ℝ)) ^ a * (Real.sqrt k) ^ Δ) *
          ((Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹) *
          ((Real.sqrt (n : ℝ)) ^ a * ((Real.sqrt (n : ℝ)) ^ b)⁻¹) *
          ((4 : ℝ) ^ a * (2 : ℝ) ^ Δ) *
          ((5 * (D_V : ℝ)) ^ a * (5 * (D_V : ℝ)) ^ b) := by
        rw [hkn_split, hsqrt_cancel]
        gcongr
    _ = (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
          (2 * Real.sqrt k) ^ Δ *
          ((5 * (D_V : ℝ)) / Real.sqrt (2 * (n : ℝ) * p)) ^ b := by
        have hkn_rw : (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ a =
            (k / (n : ℝ)) ^ a * (Real.sqrt (n : ℝ)) ^ a * (Real.sqrt (2 * p)) ^ a := by
          rw [hsqrt_prod, show k * (Real.sqrt (n : ℝ) * Real.sqrt (2 * p)) / (n : ℝ) =
              (k / (n : ℝ)) * Real.sqrt (n : ℝ) * Real.sqrt (2 * p) by ring, mul_pow, mul_pow]
        have hinv_b : ((5 * (D_V : ℝ)) / Real.sqrt (2 * (n : ℝ) * p)) ^ b =
            (5 * (D_V : ℝ)) ^ b * ((Real.sqrt (n : ℝ)) ^ b)⁻¹ * ((Real.sqrt (2 * p)) ^ b)⁻¹ := by
          rw [hsqrt_prod, div_pow, mul_pow (Real.sqrt (n : ℝ)), div_eq_mul_inv, mul_inv]; ring
        have h45 : (4 * (5 * (D_V : ℝ))) ^ a = (4 : ℝ) ^ a * (5 * (D_V : ℝ)) ^ a :=
          mul_pow (4 : ℝ) (5 * (D_V : ℝ)) a
        rw [mul_pow (4 * (5 * (D_V : ℝ))), h45, hkn_rw, hinv_b, mul_pow (2 : ℝ)]
        ring
    _ ≤ (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
          (2 * Real.sqrt k) ^ Δ * 1 := by gcongr
    _ = _ := mul_one _

/-- **Pointwise core spectral-norm bound for a nontrivial `9`-sparse permissible left ribbon**:
with failure probability strictly less than `ε / c(α)`,
`|leftCondWeight R| * ‖M_α‖ / |Aut(α)| ≤ W_L^{(|U_α| - |V_α|) / 2} / (4 * c(α))`. -/
theorem nontrivial_left_core_single {n d D_V C : ℕ} {k p ε M_m W_L : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hWL_ge1 : 1 ≤ W_L)
    (hWL : (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 * k ≤ W_L)
    (hdecay : (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {R : AugRibbon n} (hR : R ∈ augLeftSet n d D_V) (hRsp : R.IsSparse 9)
    (hRnt : ¬ R.toRibbon.IsTrivial)
    (hcore : (AugShape.ofRibbon R).nonABVerts.card ≤ C * d ∨
      (AugShape.ofRibbon R).E.card ≤ (AugShape.ofRibbon R).nonABVerts.card + C * d) :
    let α := AugShape.ofRibbon R
    let wR := leftCondWeight n d D_V k p R
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if W_L ^ (((α.U.card - α.V.card : ℕ) : ℝ) / 2) / (4 * cFunction d D_V C 10 α) <
          |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ)
      then (1 : ℝ) else 0) < ε / cFunction d D_V C 10 α := by
  classical
  intro α wR
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hD_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hBmax_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  have hBmax_nn : (0 : ℝ) ≤ cBase d C := by linarith
  obtain ⟨L₀, hL₀m, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀m
  obtain ⟨hL₀p, hL₀L⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨_, hAd, hBd, hVle⟩ := mem_properRibbonsLe.mp hL₀p
  have hRperm : (augLeftOfMid L₀).IsPermissible := augLeftOfMid_isPermissible hL₀L hL₀sk
  have hα_perm : α.IsPermissibleShape d := ofRibbon_isPermissibleShape_of_left hL₀m
  have hRsp10 : (augLeftOfMid L₀).IsSparse 10 :=
    le_trans hRsp (Nat.mul_le_mul_right _ (by omega))
  have hα_sp : α.IsSparse 10 := (ofRibbon_isSparse _).mpr hRsp10
  have hα_disj := ofRibbon_disj_F_Q hRperm
  have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
  have hα_v_le : α.v ≤ D_V := by rw [(ofRibbon_map_fields _).1]; exact hVle
  have hα_U : α.U.card ≤ d := hα_perm.2.1
  have hα_V : α.V.card ≤ d := hα_perm.2.2.1
  have hv1 : 1 ≤ α.nonABVerts.card := by
    rw [ofRibbon_nonABVerts_card]
    by_contra hlt
    have h0 : (augLeftOfMid L₀).nonABVerts = ∅ := Finset.card_eq_zero.mp (by omega)
    have hVA : L₀.V = L₀.A := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxA
      have hxnab : x ∈ (augLeftOfMid L₀).nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) L₀.hA
    have hVB : L₀.V = L₀.B := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxB
      have hxnab : x ∈ (augLeftOfMid L₀).nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxB (Finset.mem_inter.mp h).2⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) L₀.hB
    have hE0 : L₀.E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦
      hRperm.2.2.2.1 e (hRperm.2.1 (mem_edgesInside.mpr fun v hv ↦ by
        change v ∈ L₀.A; rw [← hVA]; exact L₀.hE e he v hv)) he
    exact hRnt ⟨hVA, hVB, hE0⟩
  have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
    have h1 : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by exact_mod_cast hv1
    linarith [α.vertexExcess_ge.2]
  have hw_le_DV : α.vertexExcess ≤ (D_V : ℝ) := by
    simp only [AugShape.vertexExcess_eq]
    have : (α.v : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hα_v_le
    linarith [show (0 : ℝ) ≤ ((α.U.card + α.V.card : ℕ) : ℝ) / 2 by positivity]
  have hc_pos : 0 < cFunction d D_V C 10 α := cFunction_pos hd hDV (by omega) α
  have hc_le : cFunction d D_V C 10 α ≤ 40 * (cBase d C) ^ α.vertexExcess :=
    cFunction_le_core hd hC hα_perm hα_sp hv1 hcore
  have hε'_pos : 0 < ε / cFunction d D_V C 10 α := div_pos hε hc_pos
  have hprob := proper_epsilon_norm_bound (n := n) (d := d) (D_SoS := d) (D_V := D_V)
    hn hd hDV hDV_log hp0 hp12 hε'_pos α hα_perm.1 hα_disj.1 hα_disj.2 hα_U hα_V (by omega)
  dsimp only at hprob
  set B : ℝ := 2 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) *
    Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
    Finset.sup' α.separators α.separators_nonempty fun T ↦
      (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
  set a : ℕ := α.v - α.U.card
  set Δ : ℕ := α.U.card - α.V.card
  have hU_le_v : α.U.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.U
  have hV_le_U : α.V.card ≤ α.U.card :=
    (ofRibbon_left_sep_ge (R := augLeftOfMid L₀) (by change L₀.IsLeft; exact hL₀L) (T := α.V)
      (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)).2
  have hw_eq : α.vertexExcess = (a : ℝ) + (Δ : ℝ) / 2 := by
    simp only [AugShape.vertexExcess_eq]
    have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sub hU_le_v]
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := by
      dsimp only [Δ]; rw [Nat.cast_sub hV_le_U]
    push_cast; linarith
  have hdet : |wR| * B / (Fintype.card α.autGroup : ℝ) ≤
      W_L ^ ((Δ : ℝ) / 2) / (4 * cFunction d D_V C 10 α) := by
    have hstd_nn : 0 ≤ stdWeight k p (augLeftOfMid L₀) := by
      simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
    have hwR_le : |wR| ≤ 2 * stdWeight k p (augLeftOfMid L₀) := by
      have hdiff := leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hR hRsp
      rw [abs_of_nonneg hstd_nn] at hdiff
      have h1 : |wR| - stdWeight k p (augLeftOfMid L₀) ≤
          |wR - stdWeight k p (augLeftOfMid L₀)| := by
        simpa [abs_of_nonneg hstd_nn] using
          abs_sub_abs_le_abs_sub wR (stdWeight k p (augLeftOfMid L₀))
      nlinarith
    have hm_le : AugRibbon.mFactor p L₀ ≤ M_m ^ (2 * α.vertexExcess) := by
      have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 L₀ hAd hBd
      have hnab : ((L₀.V \ (L₀.A ∩ L₀.B)).card : ℝ) ≤ 2 * α.vertexExcess := by
        have h2 : (L₀.V \ (L₀.A ∩ L₀.B)).card = α.nonABVerts.card := by
          rw [ofRibbon_nonABVerts_card]; rfl
        rw [h2]; linarith [α.vertexExcess_ge.2]
      exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
        (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
    have hroot_le : (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) ≤
        (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * (cBase d C) ^ ((1 / 2 : ℝ)) := by
      have hdiv_eq : 1 / (ε / cFunction d D_V C 10 α) = cFunction d D_V C 10 α / ε := by
        field_simp [hε.ne', hc_pos.ne']
      rw [hdiv_eq]
      have hfrac_le : cFunction d D_V C 10 α / ε ≤ (40 / ε) * (cBase d C) ^ α.vertexExcess := by
        calc cFunction d D_V C 10 α / ε ≤ (40 * (cBase d C) ^ α.vertexExcess) / ε :=
              div_le_div_of_nonneg_right hc_le hε.le
          _ = (40 / ε) * (cBase d C) ^ α.vertexExcess := by ring
      calc (cFunction d D_V C 10 α / ε) ^ (1 / (2 * (D_V : ℝ)))
          ≤ ((40 / ε) * (cBase d C) ^ α.vertexExcess) ^ (1 / (2 * (D_V : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hfrac_le (by positivity)
        _ = (40 / ε) ^ (1 / (2 * (D_V : ℝ))) *
              ((cBase d C) ^ α.vertexExcess) ^ (1 / (2 * (D_V : ℝ))) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hBmax_nn _)
        _ = (40 / ε) ^ (1 / (2 * (D_V : ℝ))) *
              (cBase d C) ^ (α.vertexExcess / (2 * (D_V : ℝ))) := by
            rw [← Real.rpow_mul hBmax_nn, mul_one_div]
        _ ≤ (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * (cBase d C) ^ ((1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBmax_ge1 (by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              linarith)) (by positivity)
    have haut_le : Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
          (Fintype.card α.autGroup : ℝ) ≤ (d : ℝ) ^ (2 * α.vertexExcess) := by
      have h1 := AugShape.midshape_aut_bound hd hα_perm.hasPermissibleIndicators hα_U hα_V
      have hexp : ((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤
          2 * α.vertexExcess := by
        linarith [α.vertexExcess_ge.2, card_interior_le_vertexExcess α]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp)
    have hcoeff_eq : ribbonCoeff k p L₀ =
        (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
      simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
    have hsup_le := left_sup_bound (R := augLeftOfMid L₀) hn hDV hp0 hp12 hk hsep_cancel
      (by change L₀.IsLeft; exact hL₀L) hα_iso
    rw [le_div_iff₀ (by positivity)]
    set B_c := cBase d C
    set C0 : ℝ := 640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))
    have hC0_ge1 : 1 ≤ C0 := by
      have h1 : (1 : ℝ) ≤ 40 / ε := by rw [one_le_div hε]; linarith
      have h2 : (1 : ℝ) ≤ (40 / ε) ^ (1 / (2 * (D_V : ℝ))) := Real.one_le_rpow h1 (by positivity)
      dsimp only [C0]; linarith
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
      have h0 : 0 ≤ (n : ℝ) ^ (((α.v - T₀.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T₀).card := by positivity
      have hsup := h0.trans (Finset.le_sup' (f := fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀)
      positivity
    have hsup_nn : 0 ≤ (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
        Finset.sup' α.separators α.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
      obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
      have h0 : 0 ≤ (n : ℝ) ^ (((α.v - T₀.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T₀).card := by positivity
      exact mul_nonneg (by positivity) (h0.trans (Finset.le_sup' (f := fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀))
    have hstep1 : |wR| * B / (Fintype.card α.autGroup : ℝ) * (4 * cFunction d D_V C 10 α) ≤
        C0 * B_c ^ (1 / 2 : ℝ) * B_c ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
          (d : ℝ) ^ (2 * α.vertexExcess) *
          (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
          (2 * Real.sqrt k) ^ Δ := by
      have hm_nn : 0 ≤ AugRibbon.mFactor p L₀ := by simp only [AugRibbon.mFactor_eq]; positivity
      have hr1 : 4 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) ≤
          4 * ((40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot_le (by norm_num)
      have hr2 := mul_le_mul hr1 hm_le hm_nn (by positivity)
      have hr3 := mul_le_mul hr2 haut_le (by positivity) (by positivity)
      have hr4 := mul_le_mul hr3 hsup_le hsup_nn (by positivity)
      have hcore1 : |wR| * B / (Fintype.card α.autGroup : ℝ) ≤
          4 * ((40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ)) *
            M_m ^ (2 * α.vertexExcess) * (d : ℝ) ^ (2 * α.vertexExcess) *
            ((4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
              (2 * Real.sqrt k) ^ Δ) := by
        calc |wR| * B / (Fintype.card α.autGroup : ℝ)
            ≤ (2 * stdWeight k p (augLeftOfMid L₀)) * B / (Fintype.card α.autGroup : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwR_le hB_nn) haut_pos.le
          _ = 4 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) *
                AugRibbon.mFactor p L₀ *
                (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                  (Fintype.card α.autGroup : ℝ)) *
                ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                  Finset.sup' α.separators α.separators_nonempty fun T ↦
                    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                      (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by
                simp only [stdWeight_eq]; rw [show (augLeftOfMid L₀).toRibbon = L₀ from rfl,
                  hcoeff_eq]
                dsimp only [B]; ring
          _ ≤ _ := hr4
      have h4c : 4 * cFunction d D_V C 10 α ≤ 160 * B_c ^ α.vertexExcess := by linarith
      calc |wR| * B / (Fintype.card α.autGroup : ℝ) * (4 * cFunction d D_V C 10 α)
          ≤ (4 * ((40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ)) *
              M_m ^ (2 * α.vertexExcess) * (d : ℝ) ^ (2 * α.vertexExcess) *
              ((4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
                (2 * Real.sqrt k) ^ Δ)) * (160 * B_c ^ α.vertexExcess) :=
            mul_le_mul hcore1 h4c (by positivity) (by positivity)
        _ = _ := by dsimp only [C0]; ring
    have hrpow_split : ∀ {x : ℝ}, 0 < x → x ^ (2 * α.vertexExcess) = (x ^ 2) ^ a * x ^ Δ := by
      intro x hx
      rw [hw_eq, show 2 * ((a : ℝ) + (Δ : ℝ) / 2) = ((2 * a : ℕ) : ℝ) + (Δ : ℝ) by
        push_cast; ring, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_natCast, pow_mul]
    have hC0_pow : C0 ≤ (C0 ^ 2) ^ a * C0 ^ Δ := by
      calc C0 = (C0 ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast C0 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (C0 ^ 2) ^ α.vertexExcess :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hC0_ge1) hw_ge_half
        _ = C0 ^ (2 * α.vertexExcess) := by
            rw [← Real.rpow_natCast C0 2, ← Real.rpow_mul (by positivity)]; simp
        _ = (C0 ^ 2) ^ a * C0 ^ Δ := hrpow_split (by linarith)
    have hB_pow : B_c ^ (1 / 2 : ℝ) * B_c ^ α.vertexExcess ≤ (B_c ^ 2) ^ a * B_c ^ Δ := by
      have hhalf : B_c ^ (1 / 2 : ℝ) ≤ B_c ^ α.vertexExcess :=
        Real.rpow_le_rpow_of_exponent_le hBmax_ge1 hw_ge_half
      calc B_c ^ (1 / 2 : ℝ) * B_c ^ α.vertexExcess
          ≤ B_c ^ α.vertexExcess * B_c ^ α.vertexExcess :=
            mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = B_c ^ (2 * α.vertexExcess) := by
            rw [← Real.rpow_add (by linarith : 0 < B_c), two_mul]
        _ = (B_c ^ 2) ^ a * B_c ^ Δ := hrpow_split (by linarith)
    have hMm_split : M_m ^ (2 * α.vertexExcess) = (M_m ^ 2) ^ a * M_m ^ Δ :=
      hrpow_split (by linarith)
    have hd_split : (d : ℝ) ^ (2 * α.vertexExcess) = ((d : ℝ) ^ 2) ^ a * (d : ℝ) ^ Δ :=
      hrpow_split (by positivity)
    have ha_le1 : (C0 ^ 2 * (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * B_c ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) ^ a ≤ 1 :=
      pow_le_one₀ (by positivity) hdecay
    have hΔ_le : (C0 * M_m * (d : ℝ) * B_c * (2 * Real.sqrt k)) ^ Δ ≤ W_L ^ ((Δ : ℝ) / 2) := by
      have hbase : C0 * M_m * (d : ℝ) * B_c * (2 * Real.sqrt k) ≤ Real.sqrt W_L := by
        rw [Real.le_sqrt (by positivity) (by linarith)]
        have hsq : (C0 * M_m * (d : ℝ) * B_c * (2 * Real.sqrt k)) ^ 2 =
            (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * B_c) ^ 2 * k := by
          have h2k : (2 * Real.sqrt k) ^ 2 = 4 * k := by rw [mul_pow, Real.sq_sqrt hk]; norm_num
          dsimp only [C0]
          rw [mul_pow, h2k]
          ring
        rw [hsq]; exact hWL
      have hWL_rw : W_L ^ ((Δ : ℝ) / 2) = (Real.sqrt W_L) ^ Δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; ring
      rw [hWL_rw]
      exact pow_le_pow_left₀ (by positivity) hbase Δ
    calc |wR| * B / (Fintype.card α.autGroup : ℝ) * (4 * cFunction d D_V C 10 α)
        ≤ C0 * (B_c ^ (1 / 2 : ℝ) * B_c ^ α.vertexExcess) * M_m ^ (2 * α.vertexExcess) *
            (d : ℝ) ^ (2 * α.vertexExcess) *
            (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
            (2 * Real.sqrt k) ^ Δ := by
          linarith
      _ ≤ ((C0 ^ 2) ^ a * C0 ^ Δ) * ((B_c ^ 2) ^ a * B_c ^ Δ) *
            ((M_m ^ 2) ^ a * M_m ^ Δ) * (((d : ℝ) ^ 2) ^ a * (d : ℝ) ^ Δ) *
            (4 * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
            (2 * Real.sqrt k) ^ Δ := by
          rw [hMm_split, hd_split]
          gcongr
      _ = (C0 ^ 2 * (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * B_c ^ 2 *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) ^ a *
          (C0 * M_m * (d : ℝ) * B_c * (2 * Real.sqrt k)) ^ Δ := by
          simp only [mul_pow]; ring
      _ ≤ 1 * W_L ^ ((Δ : ℝ) / 2) := mul_le_mul ha_le1 hΔ_le (by positivity) (by norm_num)
      _ = W_L ^ ((Δ : ℝ) / 2) := one_mul _
  refine lt_of_le_of_lt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_) hprob
  by_cases hlt : W_L ^ (((α.U.card - α.V.card : ℕ) : ℝ) / 2) / (4 * cFunction d D_V C 10 α) <
      |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ)
  · have hB_lt : B < matOpNorm (α.subGraphMatrix n d p ω) := by
      by_contra hle; push Not at hle
      have : |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ) ≤
          W_L ^ ((Δ : ℝ) / 2) / (4 * cFunction d D_V C 10 α) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
          haut_pos.le).trans hdet
      linarith
    rw [ite_eq_left hlt, ite_eq_left hB_lt]
  · rw [ite_eq_right hlt]; split_ifs <;> norm_num

/-- **Pointwise high-excess Frobenius bound for a `9`-sparse permissible left ribbon**:
when `C * d < |nonABVerts|` and `|nonABVerts| + C * d < |E(α)|`,
`|leftCondWeight R| * √(E[tr(M_α M_αᵀ)]) / |Aut(α)| ≤ δ_frob / c(α)`. -/
theorem nontrivial_left_frob_single {n d D_V C : ℕ} {k p M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (_hδ : 0 ≤ δ_frob)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay : 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {R : AugRibbon n} (hR : R ∈ augLeftSet n d D_V) (hRsp : R.IsSparse 9)
    (hlarge : C * d < (AugShape.ofRibbon R).nonABVerts.card)
    (hhigh : (AugShape.ofRibbon R).nonABVerts.card + C * d < (AugShape.ofRibbon R).E.card) :
    let α := AugShape.ofRibbon R
    let wR := leftCondWeight n d D_V k p R
    |wR| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
      (Fintype.card α.autGroup : ℝ) ≤ δ_frob / cFunction d D_V C 10 α := by
  classical
  intro α wR
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨L₀, hL₀m, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀m
  obtain ⟨hL₀p, hL₀L⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hL₀p
  have hRperm : (augLeftOfMid L₀).IsPermissible := augLeftOfMid_isPermissible hL₀L hL₀sk
  have hα_perm : α.IsPermissibleShape d := ofRibbon_isPermissibleShape_of_left hL₀m
  have hα_disj := ofRibbon_disj_F_Q hRperm
  have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
  have hBmax_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  change C * d < α.nonABVerts.card at hlarge
  change α.nonABVerts.card + C * d < α.E.card at hhigh
  have hc_pos : 0 < cFunction d D_V C 10 α := cFunction_pos hd hDV (by omega) α
  have hc_le := cFunction_le_high (D_V := D_V) hd hC hα_perm hlarge hhigh
  have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
    have h1 : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by
      exact_mod_cast (show 1 ≤ α.nonABVerts.card by omega)
    linarith [α.vertexExcess_ge.2]
  have hfrob := frobenius_permissible_decay (n := n) (d := d) (D_SoS := d)
    hn hd hp0 hp12 hk α hα_perm hα_disj.1 hα_iso
  have hstd_nn : 0 ≤ stdWeight k p (augLeftOfMid L₀) := by
    simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
  have hwR_le : |wR| ≤ 2 * stdWeight k p (augLeftOfMid L₀) := by
    have hdiff := leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hR hRsp
    rw [abs_of_nonneg hstd_nn] at hdiff
    have h1 : |wR| - stdWeight k p (augLeftOfMid L₀) ≤ |wR - stdWeight k p (augLeftOfMid L₀)| := by
      simpa [abs_of_nonneg hstd_nn] using
        abs_sub_abs_le_abs_sub wR (stdWeight k p (augLeftOfMid L₀))
    nlinarith
  have hm_le : AugRibbon.mFactor p L₀ ≤ M_m ^ (2 * α.vertexExcess) := by
    have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 L₀ hAd hBd
    have hnab : ((L₀.V \ (L₀.A ∩ L₀.B)).card : ℝ) ≤ 2 * α.vertexExcess := by
      have h2 : (L₀.V \ (L₀.A ∩ L₀.B)).card = α.nonABVerts.card := by
        rw [ofRibbon_nonABVerts_card]; rfl
      rw [h2]; linarith [α.vertexExcess_ge.2]
    exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
  have hcoeff_eq : ribbonCoeff k p L₀ =
      (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
    simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
  have hUV_le_d : (α.U ∩ α.V).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans hα_perm.2.1
  have hE_excess : (α.E.card - α.nonABVerts.card - C * d) + (C - 1) * d ≤ α.E.card - α.v := by
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp only [AugShape.nonABVerts_eq]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hUV_le_v : (α.U ∩ α.V).card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∩ α.V)
    have : C * d = (C - 1) * d + d := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
    omega
  have hEv_ge : α.v ≤ α.E.card := by
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp only [AugShape.nonABVerts_eq]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hUV_le_v : (α.U ∩ α.V).card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∩ α.V)
    have : d ≤ C * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hEp_le : (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) ≤
      (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) := by
    have hz : ((α.E.card : ℤ) - (α.v : ℤ)) = ((α.E.card - α.v : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast, ← pow_add]
    exact (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le_1 hE_excess).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2p _)
  have hUV_half : ((α.U.card + α.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
    have : α.U.card + α.V.card ≤ 2 * d := by have := hα_perm.2.1; have := hα_perm.2.2.1; omega
    have hR : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
    linarith
  have hnp_UV : (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) ≤
      (Real.sqrt ((n : ℝ) * p)) ^ d := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * p) := Real.one_le_sqrt.mpr hnp_ge1
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 hUV_half
  have h2_v : (Real.sqrt 2) ^ α.v ≤ (2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d := by
    have hv_eq : (α.v : ℝ) = α.vertexExcess + ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
      simp only [AugShape.vertexExcess_eq]; ring
    have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    rw [← Real.rpow_natCast (Real.sqrt 2), hv_eq, Real.rpow_add (by positivity)]
    have h1 : (Real.sqrt 2) ^ α.vertexExcess ≤ (2 : ℝ) ^ α.vertexExcess :=
      Real.rpow_le_rpow (by positivity) (by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by linarith)
    have h2 : (Real.sqrt 2) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) ≤ (Real.sqrt 2) ^ d := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hsq2_ge1 hUV_half
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hint_le : (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card ≤
      (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((2 * d : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ 2 * d by omega))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 (card_interior_le_vertexExcess α)
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
  rw [le_div_iff₀ hc_pos]
  have h8_pow : (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
      (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have h80_pow : (80 : ℝ) ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess := by
    calc (80 : ℝ) = ((80 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge_half
  have hcomb_w : ((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
        (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
        (cBase d C) ^ α.vertexExcess *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess ≤ 1 := by
    have hMm2 : M_m ^ (2 * α.vertexExcess) = (M_m ^ 2) ^ α.vertexExcess := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; simp only [Nat.cast_ofNat]
    rw [hMm2, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_one (by positivity) ?_ (by linarith)
    linarith
  set S_tr : ℝ := Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
    Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)))
  have hfrob_step : |wR| * S_tr / (Fintype.card α.autGroup : ℝ) ≤
      2 * M_m ^ (2 * α.vertexExcess) *
        ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) := by
    calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ)
        ≤ (2 * stdWeight k p (augLeftOfMid L₀)) * S_tr / (Fintype.card α.autGroup : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwR_le (Real.sqrt_nonneg _))
            haut_pos.le
      _ = 2 * AugRibbon.mFactor p L₀ *
            (((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
              S_tr / (Fintype.card α.autGroup : ℝ)) := by
          simp only [stdWeight_eq]; rw [show (augLeftOfMid L₀).toRibbon = L₀ from rfl,
            hcoeff_eq]; ring
      _ ≤ 2 * M_m ^ (2 * α.vertexExcess) * _ := by
          have hm_nn : 0 ≤ AugRibbon.mFactor p L₀ := by simp only [AugRibbon.mFactor_eq]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hfrob
            (by positivity) (by positivity)
  calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ) * cFunction d D_V C 10 α
      ≤ (2 * M_m ^ (2 * α.vertexExcess) *
          ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
            (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
            (Real.sqrt 2) ^ α.v *
            (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card)) *
        (40 * (cBase d C) ^ α.vertexExcess *
          (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d)) :=
        mul_le_mul hfrob_step hc_le hc_pos.le (by positivity)
    _ ≤ (2 * M_m ^ (2 * α.vertexExcess) *
          ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt ((n : ℝ) * p)) ^ d *
            ((Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) *
              (Real.sqrt (2 * p)) ^ ((C - 1) * d)) *
            ((2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d) *
            (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess)) *
        (40 * (cBase d C) ^ α.vertexExcess *
          (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d)) := by
        gcongr
    _ = ((80 : ℝ) * M_m ^ (2 * α.vertexExcess) * (2 : ℝ) ^ α.vertexExcess *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess * (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
        ((8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
          (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d)) *
        ((Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)) := by
        rw [mul_pow]; ring
    _ ≤ (((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
          (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
          (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
        ((8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
          (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d)) *
        ((Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d * (Real.sqrt (2 * p)) ^ ((C - 1) * d)) := by
        gcongr
    _ ≤ 1 * 1 * δ_frob := by
        exact mul_le_mul (mul_le_mul hcomb_w h8_pow (by positivity) (by norm_num)) hδ_bound
          (by positivity) (by norm_num)
    _ = δ_frob := by ring


end Papers.arxiv_2111_09250
