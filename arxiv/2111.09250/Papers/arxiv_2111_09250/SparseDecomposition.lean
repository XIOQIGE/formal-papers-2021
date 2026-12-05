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

public import Papers.arxiv_2111_09250.SparseFamilies

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Ribbon Decomposition (`psdness.tex` §6.4, `lem:ribbon-decomposition-sparse`)

Conditioned middle-intersection chain matrices `sparseAugChainMat`, `sparseAugDecompF`,
fiberwise chain conditioning `sum_chain_vab_eq_sparse`, `augDecompF_eq_sparse`,
`sparseAugDecompF_zero_split`, and `sparse_ribbon_decomposition`
(`lem:ribbon-decomposition-sparse`, `psdness.tex:830-852`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Left, middle-intersection & middle-ribbon conditioned weights -/

/-- Perturbation bound for `leftCondWeight`: `|λ'_L(U) - m(U)λ(U)| ≤ 8 D_V^4 p |m(U)λ(U)|`. -/
theorem leftCondWeight_sub_abs_le {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1) {U : AugRibbon n}
    (hU : U ∈ augLeftSet n d D_V) (hUsp : U.IsSparse 9) :
    |leftCondWeight n d D_V k p U - stdWeight k p U| ≤
      8 * (D_V : ℝ) ^ 4 * p * |stdWeight k p U| :=
  condWeight_sub_abs_le (s_base := 7) (s_res := 2) (Keep := KeepLeft) hp0 hp12 hsmall hU hUsp
    (augLeftSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augLeftSet_valid hR).1, (augLeftSet_valid hR).2.2.1,
      fun F hF ↦ ((augLeftSet_valid hR).2.2.2 F hF).1⟩)

/-- `leftCondWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem leftCondWeight_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (U : AugRibbon n) :
    leftCondWeight n d D_V k p (U.mapPerm σ) = leftCondWeight n d D_V k p U :=
  condWeight_mapPerm 7 2 p σ (KeepLeft_mapPerm σ) (mem_augLeftSet_mapPerm σ)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- Conditioned weight `λ'_{G; I_L}(U)` for `10`-sparse middle-intersection pieces. -/
noncomputable def midIntCondWeight (n d D_V C : ℕ) (I_L : Finset (Fin n)) (k p : ℝ)
    (U : AugRibbon n) : ℝ :=
  condWeight 7 3 (KeepMidInt I_L) p (augMidIntSet n d D_V C I_L) (stdWeight k p) U

/-- Perturbation bound for `midIntCondWeight`. -/
theorem midIntCondWeight_sub_abs_le {n d D_V C : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMidIntSet n d D_V C I_L) (hUsp : U.IsSparse 10) :
    |midIntCondWeight n d D_V C I_L k p U - stdWeight k p U| ≤
      8 * (D_V : ℝ) ^ 4 * p * |stdWeight k p U| :=
  condWeight_sub_abs_le (s_base := 7) (s_res := 3) (Keep := KeepMidInt I_L) hp0 hp12 hsmall hU hUsp
    (augMidIntSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMidIntSet_valid hR).1, (augMidIntSet_valid hR).2.2.1,
      fun F hF ↦ ((augMidIntSet_valid hR).2.2.2 F hF).1⟩)

/-- `midIntCondWeight` is `Equiv.Perm (Fin n)`-equivariant jointly in `(I_L, U)`. -/
theorem midIntCondWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (I_L : Finset (Fin n))
    (k p : ℝ) (U : AugRibbon n) :
    midIntCondWeight n d D_V C (I_L.map σ.toEmbedding) k p (U.mapPerm σ) =
      midIntCondWeight n d D_V C I_L k p U :=
  condWeight_mapPerm 7 3 p σ (KeepMidInt_mapPerm σ I_L) (mem_augMidIntSet_mapPerm σ I_L)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- Conditioned weight `λ'_M(U)` for `10`-sparse permissible middle ribbons. -/
noncomputable def middleCondWeight (n d D_V C : ℕ) (k p : ℝ) (U : AugRibbon n) : ℝ :=
  condWeight 7 3 KeepMiddle p (augMiddleSet n d D_V C) (stdWeight k p) U

/-- Perturbation bound for `middleCondWeight`. -/
theorem middleCondWeight_sub_abs_le {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1) {U : AugRibbon n}
    (hU : U ∈ augMiddleSet n d D_V C) (hUsp : U.IsSparse 10) :
    |middleCondWeight n d D_V C k p U - stdWeight k p U| ≤
      8 * (D_V : ℝ) ^ 4 * p * |stdWeight k p U| :=
  condWeight_sub_abs_le (s_base := 7) (s_res := 3) (Keep := KeepMiddle) hp0 hp12 hsmall hU hUsp
    (augMiddleSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMiddleSet_valid hR).1, (augMiddleSet_valid hR).2.2.1,
      fun F hF ↦ ((augMiddleSet_valid hR).2.2.2 F hF).1⟩)

/-- `middleCondWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem middleCondWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (U : AugRibbon n) :
    middleCondWeight n d D_V C k p (U.mapPerm σ) = middleCondWeight n d D_V C k p U :=
  condWeight_mapPerm 7 3 p σ (KeepMiddle_mapPerm σ) (mem_augMiddleSet_mapPerm σ)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- On a trivial middle ribbon (`V = A = B, E = 0`), `middleCondWeight = 1` (since no strict
superribbon in `augMiddleSet` can have any edges outside `A = B`). -/
theorem middleCondWeight_trivial {n d D_V C : ℕ} (hd : d ≤ D_V) (k p : ℝ)
    (S : SubsetsLe n d) {U : AugRibbon n} (hU : U ∈ permMiddleOfMidSet (trivialRibbon S.1)) :
    middleCondWeight n d D_V C k p U = 1 := by
  classical
  have htriv_sk : (trivialRibbon S.1).IsMidSkeleton :=
    ⟨Ribbon.isProper_iff.mpr Multiset.nodup_zero,
      by ext e; simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]⟩
  have htriv_mid : (trivialRibbon S.1).IsMiddle := by
    have hmvs : IsMinVertexSep (trivialRibbon S.1).simpleGraph S.1 S.1 S.1 := by
      refine ⟨isVertexSep_left _ _ _, le_antisymm ?_ (mvsCard_le_left _ _ _)⟩
      obtain ⟨W, hW⟩ := exists_mvs (trivialRibbon S.1).simpleGraph S.1 S.1
      rw [← hW.2]
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨z, hz, hzW⟩ := hW.1 x hx x hx SimpleGraph.Walk.nil
      exact (show z = x by simpa using hz) ▸ hzW
    exact ⟨⟨hmvs, fun _ _ ↦ isVertexSep_left _ _ _⟩, ⟨hmvs, fun _ _ ↦ isVertexSep_left _ _ _⟩⟩
  have hT₀mem : trivialRibbon S.1 ∈ (validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
      T₀.midEdges.card ≤ T₀.V.card + C * d :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨htriv_sk.1, S.2, S.2, S.2.trans hd⟩, htriv_mid, htriv_sk⟩,
      by simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]⟩
  have hUmem : U ∈ augMiddleSet n d D_V C := Finset.mem_biUnion.mpr ⟨trivialRibbon S.1, hT₀mem, hU⟩
  have hUsk := (mem_permMiddleOfMidSet_props htriv_sk hU).2.1
  have hUV : U.V = S.1 := congrArg Ribbon.V hUsk
  have hUA : U.A = S.1 := congrArg Ribbon.A hUsk
  have hUB : U.B = S.1 := congrArg Ribbon.B hUsk
  have hUperm := mem_permMiddleOfMidSet_isPermissible htriv_sk hU
  have hUE0 : U.E = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro e he
    have heA : e ∈ edgesInside U.A := mem_edgesInside.mpr fun v hv ↦ hUA.symm ▸ hUV ▸ U.hE e he v hv
    exact hUperm.2.2.2.1 e (hUperm.2.1 heA) he
  have hUsp : U.IsSparse 10 := by
    simp only [AugRibbon.isSparse_iff, AugRibbon.nonABEdges_eq]
    have : U.toRibbon.edgeSupport = ∅ := by simp [Ribbon.edgeSupport_eq, hUE0]
    rw [this, Finset.empty_inter, Finset.card_empty]; exact Nat.zero_le _
  have hnosup : ∀ R ∈ augMiddleSet n d D_V C, U.IsSubRibbon R → R = U := by
    intro R hR hsub
    obtain ⟨T₁, hT₁, hRperm⟩ := Finset.mem_biUnion.mp hR
    have hRperm' := mem_permMiddleOfMidSet_isPermissible
      (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2.2 hRperm
    have hRE0 : R.E = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro e he
      have heA : e ∈ edgesInside R.A := mem_edgesInside.mpr fun v hv ↦ by
        rw [← hsub.2.1, hUA, ← hUV, hsub.1]; exact R.hE e he v hv
      exact hRperm'.2.2.2.1 e (hRperm'.2.1 heA) he
    apply AugRibbon.ext
    · exact hsub.1.symm
    · exact hsub.2.1.symm
    · exact hsub.2.2.1.symm
    · rw [hRE0, hUE0]
    · exact hsub.2.2.2.1.symm
    · exact hsub.2.2.2.2.1.symm
  rw [middleCondWeight, condWeight_eq_self_of_no_proper_super (stdWeight k p) hUmem hUsp
    (augMiddleSet_valid hUmem).2.2.1 (fun R hR ↦ (augMiddleSet_valid hR).1) hnosup]
  -- Evaluate `stdWeight k p U = 1`!
  simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]
  simp only [AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
    AugRibbon.toRibbon_B, hUV, hUA, hUB, hUE0, Finset.inter_self, Finset.union_self,
    Finset.sdiff_self, Finset.card_empty, zero_mul, Nat.cast_zero, add_zero, Multiset.card_zero,
    pow_zero, mul_one]
  have h1 : (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
      (S.1.card.choose 2 : ℝ) = 0 := by ring
  have h2 : (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
  rw [h1, h2, Real.rpow_zero, Real.rpow_zero, one_mul]

/-! ### Conditioned middle-intersection chains & `sparse_ribbon_decomposition` -/

/-- Sparse conditioned chain matrix (`10`-sparse pieces with equivariant weights). -/
@[expose] noncomputable def sparseAugChainMat (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    List (Ribbon n × Ribbon n) → Ribbon n → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ
  | [], T₀ => by
      classical
      exact ∑ U ∈ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10),
        middleCondWeight n d D_V C k p U • U.subMatrix d p ω
  | (G₀, G'₀) :: rest₀, T₀ =>
      let Tk := chainRibbon rest₀ T₀
      let IL := leftIntersectVerts G₀ Tk G'₀
      let IR := rightIntersectVerts G₀ Tk G'₀
      (midIntCondWeight n d D_V C IL k p (augLeftOfMid G₀) •
          (augLeftOfMid G₀).subMatrix d p ω) *
        sparseAugChainMat n d D_V C k p ω rest₀ T₀ *
        (midIntCondWeight n d D_V C IR k p (augLeftOfMid G'₀) •
          (augLeftOfMid G'₀).subMatrix d p ω)ᵀ

/-- Valid mid-skeleton chains whose every intersection pair `(G₀, G'₀)` is `10`-sparse. -/
@[expose] noncomputable def sparseValidMidIntChainsSk (n d D_V C j : ℕ) :
    Finset (List (Ribbon n × Ribbon n) × Ribbon n) := by
  classical
  exact (validMidIntChainsSk n d D_V C j).filter fun c₀ ↦
    ∀ q ∈ c₀.1, (augLeftOfMid q.1).IsSparse 10 ∧ (augLeftOfMid q.2).IsSparse 10

/-- Base equation for `sparseAugChainMat`. -/
theorem sparseAugChainMat_nil (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool)
    (T₀ : Ribbon n) :
    sparseAugChainMat n d D_V C k p ω [] T₀ =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _) (permMiddleOfMidSet T₀),
        middleCondWeight n d D_V C k p U • U.subMatrix d p ω := rfl

/-- Step equation for `sparseAugChainMat`. -/
theorem sparseAugChainMat_cons (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool)
    (G₀ G'₀ : Ribbon n) (rest₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    sparseAugChainMat n d D_V C k p ω ((G₀, G'₀) :: rest₀) T₀ =
      (midIntCondWeight n d D_V C (leftIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀) k p
          (augLeftOfMid G₀) • (augLeftOfMid G₀).subMatrix d p ω) *
        sparseAugChainMat n d D_V C k p ω rest₀ T₀ *
        (midIntCondWeight n d D_V C (rightIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀) k p
          (augLeftOfMid G'₀) • (augLeftOfMid G'₀).subMatrix d p ω)ᵀ := rfl

/-- Filter formula for `sparseValidMidIntChainsSk`. -/
theorem sparseValidMidIntChainsSk_eq (n d D_V C j : ℕ) :
    sparseValidMidIntChainsSk n d D_V C j =
      @Finset.filter _ (fun c₀ : List (Ribbon n × Ribbon n) × Ribbon n ↦
        ∀ q ∈ c₀.1, (augLeftOfMid q.1).IsSparse 10 ∧ (augLeftOfMid q.2).IsSparse 10)
        (Classical.decPred _) (validMidIntChainsSk n d D_V C j) := by
  classical unfold sparseValidMidIntChainsSk; ext; simp

/-- Sparse conditioned middle-intersection matrix `F_j^{sparse}` (`psdness.tex:832`). -/
@[expose] noncomputable def sparseAugDecompF (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ c₀ ∈ sparseValidMidIntChainsSk n d D_V C j, sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2

/-- Sum formula for `sparseAugDecompF`. -/
theorem sparseAugDecompF_eq_sum (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF n d D_V C j k p ω =
      ∑ c₀ ∈ sparseValidMidIntChainsSk n d D_V C j,
        sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 := rfl

/-- **Fiberwise chain-conditioning identity**: summing `augChainMat` over all chains in
`validMidIntChainsSk j` with a fixed vertex-boundary skeleton `vSk` equals the corresponding sum of
`sparseAugChainMat` over `sparseValidMidIntChainsSk j` on any locally `7`-sparse graph `ω`. -/
theorem sum_chain_vab_eq_sparse {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    ∀ (j : ℕ) (vSk : List (VAB n × VAB n) × VAB n),
      ∑ c₀ ∈ @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) (Classical.decPred _)
          (validMidIntChainsSk n d D_V C j),
          augChainMat n d k p ω c₀.1 c₀.2 =
        ∑ c₀ ∈ @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) (Classical.decPred _)
          (sparseValidMidIntChainsSk n d D_V C j),
          sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2
  | 0, (vs, vT) => by
      classical
      have hLf : @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) (Classical.decPred _)
          (validMidIntChainsSk n d D_V C 0) =
          (validMidIntChainsSk n d D_V C 0).filter fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT) := by
        ext; simp
      have hRf : @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) (Classical.decPred _)
          (sparseValidMidIntChainsSk n d D_V C 0) =
          (sparseValidMidIntChainsSk n d D_V C 0).filter fun c₀ ↦
            chainVAB c₀.1 c₀.2 = (vs, vT) := by
        ext; simp
      rw [hLf, hRf]
      by_cases hvs : vs = []
      · subst hvs
        set base := (validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
          T₀.midEdges.card ≤ T₀.V.card + C * d
        set baseV := base.filter fun T₀ ↦ T₀.vab = vT
        -- Identify both sides with sums over `𝒮_v := (augMiddleSet n d D_V C).filter (vab = vT)`!
        set 𝒮_v := (augMiddleSet n d D_V C).filter fun R ↦ R.vab = vT
        have hdisj : ∀ T₁ ∈ baseV, ∀ T₂ ∈ baseV, T₁ ≠ T₂ →
            Disjoint (permMiddleOfMidSet T₁) (permMiddleOfMidSet T₂) := by
          intro T₁ hT₁ T₂ hT₂ hne
          rw [Finset.disjoint_left]
          intro R h1 h2
          have hsk1 := (mem_permMiddleOfMidSet_props
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1).2.2 h1).2.1
          have hsk2 := (mem_permMiddleOfMidSet_props
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1).2.2 h2).2.1
          exact hne (hsk1.symm.trans hsk2)
        have h𝒮_eq : 𝒮_v = baseV.biUnion permMiddleOfMidSet := by
          ext R
          simp only [𝒮_v, augMiddleSet_eq, baseV, base, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨T₀, hT₀, hR⟩, hRv⟩
            have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀.1).2.2 hR).2.1
            have hTv : T₀.vab = vT := by
              rw [← hRv]
              exact Prod.ext (congrArg Ribbon.V hsk).symm
                (Prod.ext (congrArg Ribbon.A hsk).symm (congrArg Ribbon.B hsk).symm)
            exact ⟨T₀, ⟨hT₀, hTv⟩, hR⟩
          · rintro ⟨T₀, ⟨hT₀, hTv⟩, hR⟩
            have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀.1).2.2 hR).2.1
            have hRv : R.vab = vT := by
              rw [← hTv]
              exact Prod.ext (congrArg Ribbon.V hsk)
                (Prod.ext (congrArg Ribbon.A hsk) (congrArg Ribbon.B hsk))
            exact ⟨⟨T₀, hT₀, hR⟩, hRv⟩
        have hLHS : ∑ c₀ ∈ (validMidIntChainsSk n d D_V C 0).filter
              (fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)), augChainMat n d k p ω c₀.1 c₀.2 =
            ∑ R ∈ 𝒮_v, stdWeight k p R • R.subMatrix d p ω := by
          rw [h𝒮_eq, Finset.sum_biUnion (fun T₁ h₁ T₂ h₂ hne ↦ hdisj T₁ h₁ T₂ h₂ hne)]
          refine Finset.sum_bij (fun c₀ _ ↦ c₀.2) ?_ ?_ ?_ ?_
          · intro ⟨ps, T₀⟩ hc
            obtain ⟨hcm, hcv⟩ := Finset.mem_filter.mp hc
            obtain ⟨rfl, hT₀, hcap⟩ := mem_validMidIntChainsSk.mp hcm
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₀, hcap⟩, congrArg Prod.snd hcv⟩
          · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hT
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h1).1
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h2).1
            exact Prod.ext rfl hT
          · intro T₀ hT₀
            obtain ⟨hT₀b, hTv⟩ := Finset.mem_filter.mp hT₀
            obtain ⟨hT₀v, hcap⟩ := Finset.mem_filter.mp hT₀b
            exact ⟨([], T₀), Finset.mem_filter.mpr
              ⟨mem_validMidIntChainsSk.mpr ⟨rfl, hT₀v, hcap⟩, Prod.ext rfl hTv⟩, rfl⟩
          · intro ⟨ps, T₀⟩ hc
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc).1
            rfl
        have hRHS : ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C 0).filter
              (fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)),
              sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 =
            ∑ U ∈ 𝒮_v.filter (AugRibbon.IsSparse 10),
              middleCondWeight n d D_V C k p U • U.subMatrix d p ω := by
          have hsp_eq : 𝒮_v.filter (AugRibbon.IsSparse 10) =
              baseV.biUnion fun T₀ ↦ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10) := by
            rw [h𝒮_eq]; ext R
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨⟨a, ha, hR⟩, hsp⟩ ↦ ⟨a, ha, hR, hsp⟩,
              fun ⟨a, ha, hR, hsp⟩ ↦ ⟨⟨a, ha, hR⟩, hsp⟩⟩
          rw [hsp_eq, Finset.sum_biUnion (fun T₁ h₁ T₂ h₂ hne ↦
            (hdisj T₁ h₁ T₂ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          refine Finset.sum_bij (fun c₀ _ ↦ c₀.2) ?_ ?_ ?_ ?_
          · intro ⟨ps, T₀⟩ hc
            obtain ⟨hcs, hcv⟩ := Finset.mem_filter.mp hc
            obtain ⟨rfl, hT₀, hcap⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hcs).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₀, hcap⟩, congrArg Prod.snd hcv⟩
          · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hT
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
            exact Prod.ext rfl hT
          · intro T₀ hT₀
            obtain ⟨hT₀b, hTv⟩ := Finset.mem_filter.mp hT₀
            obtain ⟨hT₀v, hcap⟩ := Finset.mem_filter.mp hT₀b
            exact ⟨([], T₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨mem_validMidIntChainsSk.mpr ⟨rfl, hT₀v, hcap⟩, fun _ h ↦ (List.not_mem_nil h).elim⟩,
              Prod.ext rfl hTv⟩, rfl⟩
          · intro ⟨ps, T₀⟩ hc
            obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
            rfl
        rw [hLHS, hRHS]
        have hcond := condition_family_eq (d := d) (s_base := 7) (s_res := 3) (Keep := KeepMiddle)
          hp0 hp1 hsparse (stdWeight k p) (𝒮 := 𝒮_v) fun R hR ↦ by
            obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
            obtain ⟨hp, hV, hne, hres⟩ := augMiddleSet_valid hRm
            exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
              Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
        rw [hcond]
        refine Finset.sum_congr (by ext U; simp only [Finset.mem_filter]) fun U hU ↦ ?_
        have hUv := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
        congr 1
        exact condWeight_filter_vab 7 3 KeepMiddle p (augMiddleSet n d D_V C) (stdWeight k p)
          (fun R hR ↦ (augMiddleSet_valid hR).1) vT hUv
      · have hL0 : ((validMidIntChainsSk n d D_V C 0).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) = ∅ := by
          ext ⟨ps, T₀⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc hcv
          obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp hc
          exact hvs (congrArg Prod.fst hcv).symm
        have hR0 : ((sparseValidMidIntChainsSk n d D_V C 0).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) = ∅ := by
          ext ⟨ps, T₀⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc hcv
          obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc).1
          exact hvs (congrArg Prod.fst hcv).symm
        rw [hL0, hR0, Finset.sum_empty, Finset.sum_empty]
  | j + 1, (vs, vT) => by
      classical
      have hLf : @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) (Classical.decPred _)
          (validMidIntChainsSk n d D_V C (j + 1)) =
          (validMidIntChainsSk n d D_V C (j + 1)).filter fun c₀ ↦
            chainVAB c₀.1 c₀.2 = (vs, vT) := by
        ext; simp
      have hRf : @Finset.filter _ (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vs, vT)) (Classical.decPred _)
          (sparseValidMidIntChainsSk n d D_V C (j + 1)) =
          (sparseValidMidIntChainsSk n d D_V C (j + 1)).filter fun c₀ ↦
            chainVAB c₀.1 c₀.2 = (vs, vT) := by
        ext; simp
      rw [hLf, hRf]
      cases vs with
      | nil =>
        have hL0 : ((validMidIntChainsSk n d D_V C (j + 1)).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)) = ∅ := by
          ext ⟨ps, T₀⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc hcv
          obtain ⟨_, _, _, rfl, _⟩ := mem_validMidIntChainsSk.mp hc
          have := congrArg Prod.fst hcv; simp [chainVAB_eq] at this
        have hR0 : ((sparseValidMidIntChainsSk n d D_V C (j + 1)).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)) = ∅ := by
          ext ⟨ps, T₀⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hc hcv
          obtain ⟨_, _, _, rfl, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc).1
          have := congrArg Prod.fst hcv; simp [chainVAB_eq] at this
        rw [hL0, hR0, Finset.sum_empty, Finset.sum_empty]
      | cons vp vrest =>
        -- Check whether the fiber is nonempty; if empty, both sides are `0`!
        by_cases hne : ((validMidIntChainsSk n d D_V C (j + 1)).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vp :: vrest, vT)).Nonempty
        · obtain ⟨⟨ps_ref, T_ref⟩, href⟩ := hne
          obtain ⟨href_v, href_vab⟩ := Finset.mem_filter.mp href
          obtain ⟨G_ref, G'_ref, rest_ref, rfl, hrest_ref, hG_ref, hG'_ref, hmid_ref,
            hV1_ref, hV2_ref, _, _⟩ := mem_validMidIntChainsSk.mp href_v
          -- `Tk.V, Tk.A, Tk.B` depend ONLY on `chainVAB rest₀ T₀ = (vrest, vT)`!
          have hchainVAB_det : ∀ (ps₁ ps₂ : List (Ribbon n × Ribbon n)) (T₁ T₂ : Ribbon n),
              chainVAB ps₁ T₁ = chainVAB ps₂ T₂ →
              (chainRibbon ps₁ T₁).vab = (chainRibbon ps₂ T₂).vab := by
            intro ps₁
            induction ps₁ with
            | nil =>
              intro ps₂ T₁ T₂ hEq
              cases ps₂ with
              | nil => exact congrArg Prod.snd hEq
              | cons _ _ => have := congrArg Prod.fst hEq; simp [chainVAB_eq] at this
            | cons p₁ r₁ ih =>
              intro ps₂ T₁ T₂ hEq
              cases ps₂ with
              | nil => have := congrArg Prod.fst hEq; simp [chainVAB_eq] at this
              | cons p₂ r₂ =>
                have h1 := congrArg Prod.fst hEq
                have h2 := congrArg Prod.snd hEq
                simp only [chainVAB_eq, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
                have hsub := ih r₂ T₁ T₂ (Prod.ext h1.2 h2)
                have hV1 : p₁.1.V = p₂.1.V := congrArg Prod.fst h1.1.1
                have hA1 : p₁.1.A = p₂.1.A := congrArg (fun x ↦ x.2.1) h1.1.1
                have hV2 : p₁.2.V = p₂.2.V := congrArg Prod.fst h1.1.2
                have hA2 : p₁.2.A = p₂.2.A := congrArg (fun x ↦ x.2.1) h1.1.2
                have hVT : (chainRibbon r₁ T₁).V = (chainRibbon r₂ T₂).V := congrArg Prod.fst hsub
                change (p₁.1.V ∪ (chainRibbon r₁ T₁).V ∪ p₁.2.V, p₁.1.A, p₁.2.A) =
                  (p₂.1.V ∪ (chainRibbon r₂ T₂).V ∪ p₂.2.V, p₂.1.A, p₂.2.A)
                rw [hV1, hVT, hV2, hA1, hA2]
          have hpv_with : ∀ (xs : List (Ribbon n)) (x y : Ribbon n) (ys : List (Ribbon n)),
              x.vab = y.vab → xs.map Ribbon.vab = ys.map Ribbon.vab →
              properVertsWith x xs = properVertsWith y ys := by
            intro xs
            induction xs with
            | nil =>
              intro x y ys hxy h
              cases ys with
              | nil =>
                have hV : x.V = y.V := congrArg Prod.fst hxy
                simp [hV]
              | cons _ _ => simp at h
            | cons x' xs' ih =>
              intro x y ys hxy h
              cases ys with
              | nil => simp at h
              | cons y' ys' =>
                simp only [List.map_cons, List.cons.injEq] at h
                have hV : x.V = y.V := congrArg Prod.fst hxy
                have hB : x.B = y.B := congrArg (fun z ↦ z.2.2) hxy
                simp only [properVertsWith_cons, hV, hB, ih x' y' ys' h.1 h.2]
          have hpv_det : ∀ (L₁ L₂ : List (Ribbon n)),
              L₁.map Ribbon.vab = L₂.map Ribbon.vab →
              properVertsList L₁ = properVertsList L₂ := by
            intro L₁ L₂ h
            cases L₁ with
            | nil => cases L₂ <;> simp_all
            | cons x xs =>
              cases L₂ with
              | nil => simp at h
              | cons y ys =>
                simp only [List.map_cons, List.cons.injEq] at h
                exact hpv_with xs x y ys h.1 h.2
          set Tk_ref := chainRibbon rest_ref T_ref
          set IL := leftIntersectVerts G_ref Tk_ref G'_ref
          set IR := rightIntersectVerts G_ref Tk_ref G'_ref
          set fibG := (augMidIntSet n d D_V C IL).filter fun R ↦ R.vab = vp.1
          set fibG' := (augMidIntSet n d D_V C IR).filter fun R ↦ R.vab = vp.2
          set fibRest := (validMidIntChainsSk n d D_V C j).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vrest, vT)
          set fibRestSp := (sparseValidMidIntChainsSk n d D_V C j).filter
            fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vrest, vT)
          have h_ref_vab : G_ref.vab = vp.1 ∧ G'_ref.vab = vp.2 ∧
              chainVAB rest_ref T_ref = (vrest, vT) := by
            simp only [chainVAB_eq, List.map_cons, Prod.mk.injEq, List.cons.injEq] at href_vab
            exact ⟨congrArg Prod.fst href_vab.1.1, congrArg Prod.snd href_vab.1.1,
              Prod.ext href_vab.1.2 href_vab.2⟩
          -- For ANY `(G₀, G'₀, rest₀, T₀)` with matching `vab`, `IL`, `IR`, `properVertsList`,
          -- and `B = Tk.A`, `Tk.B = G'₀.B`, `(IL.Nonempty ∨ IR.Nonempty)` ALL coincide with ref!
          have hpiece_valid : ∀ (G₀ G'₀ : Ribbon n) (c₀ : List (Ribbon n × Ribbon n) × Ribbon n),
              G₀.vab = vp.1 → G'₀.vab = vp.2 → chainVAB c₀.1 c₀.2 = (vrest, vT) →
              (leftIntersectVerts G₀ (chainRibbon c₀.1 c₀.2) G'₀ = IL ∧
               rightIntersectVerts G₀ (chainRibbon c₀.1 c₀.2) G'₀ = IR ∧
               (IsValidMidIntChainSk n d D_V C (j + 1) ((G₀, G'₀) :: c₀.1) c₀.2 ↔
                 augLeftOfMid G₀ ∈ fibG ∧ augLeftOfMid G'₀ ∈ fibG' ∧ c₀ ∈ fibRest)) := by
            intro G₀ G'₀ ⟨rest₀, T₀⟩ hGv hG'v hcv
            have hTk := hchainVAB_det rest₀ rest_ref T₀ T_ref (hcv.trans h_ref_vab.2.2.symm)
            have hGV : G₀.V = G_ref.V := congrArg Prod.fst (hGv.trans h_ref_vab.1.symm)
            have hGA : G₀.A = G_ref.A := congrArg (fun z ↦ z.2.1) (hGv.trans h_ref_vab.1.symm)
            have hGB : G₀.B = G_ref.B := congrArg (fun z ↦ z.2.2) (hGv.trans h_ref_vab.1.symm)
            have hG'V : G'₀.V = G'_ref.V := congrArg Prod.fst (hG'v.trans h_ref_vab.2.1.symm)
            have hG'A : G'₀.A = G'_ref.A := congrArg (fun z ↦ z.2.1) (hG'v.trans h_ref_vab.2.1.symm)
            have hG'B : G'₀.B = G'_ref.B := congrArg (fun z ↦ z.2.2) (hG'v.trans h_ref_vab.2.1.symm)
            have hTV : (chainRibbon rest₀ T₀).V = Tk_ref.V := congrArg Prod.fst hTk
            have hTA : (chainRibbon rest₀ T₀).A = Tk_ref.A := congrArg (fun z ↦ z.2.1) hTk
            have hTB : (chainRibbon rest₀ T₀).B = Tk_ref.B := congrArg (fun z ↦ z.2.2) hTk
            have hILeq : leftIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀ = IL := by
              simp only [IL, leftIntersectVerts_eq, hGV, hGB, hTV, hG'V]
            have hIReq : rightIntersectVerts G₀ (chainRibbon rest₀ T₀) G'₀ = IR := by
              simp only [IR, rightIntersectVerts_eq, hG'V, hG'B, hGV, hTV]
            refine ⟨hILeq, hIReq, ?_⟩
            have hPV1 : properVertsList (G₀ :: rest₀.map Prod.fst) =
                properVertsList (G_ref :: rest_ref.map Prod.fst) := by
              apply hpv_det
              have h1 := congrArg (fun x ↦ x.1.map Prod.fst) (hcv.trans h_ref_vab.2.2.symm)
              simp only [chainVAB_eq, List.map_map, Function.comp_def] at h1
              simp only [List.map_cons, List.map_map, Function.comp_def,
                hGv.trans h_ref_vab.1.symm, h1]
            have hPV2 : properVertsList (G'₀ :: rest₀.map Prod.snd) =
                properVertsList (G'_ref :: rest_ref.map Prod.snd) := by
              apply hpv_det
              have h2 := congrArg (fun x ↦ x.1.map Prod.snd) (hcv.trans h_ref_vab.2.2.symm)
              simp only [chainVAB_eq, List.map_map, Function.comp_def] at h2
              simp only [List.map_cons, List.map_map, Function.comp_def,
                hG'v.trans h_ref_vab.2.1.symm, h2]
            constructor
            · rintro ⟨_, _, _, hEq, hrest_v, hG_m, hG'_m, hmid, _, _, hE1, hE2⟩
              simp only [List.cons.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                  ⟨G₀, Finset.mem_filter.mpr ⟨hG_m, hILeq ▸ hmid.2.2.2.2.1, hE1⟩, rfl⟩, hGv⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                  ⟨G'₀, Finset.mem_filter.mpr ⟨hG'_m, hIReq ▸ hmid.2.2.2.2.2.1, hE2⟩, rfl⟩, hG'v⟩,
                Finset.mem_filter.mpr ⟨mem_validMidIntChainsSk.mpr hrest_v, hcv⟩⟩
            · rintro ⟨hGm, hG'm, hrm⟩
              obtain ⟨G₁, hG₁, hG₁eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hGm).1
              have hGeq : G₁ = G₀ := congrArg AugRibbon.toRibbon hG₁eq
              subst G₁
              obtain ⟨G'₁, hG'₁, hG'₁eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hG'm).1
              have hG'eq : G'₁ = G'₀ := congrArg AugRibbon.toRibbon hG'₁eq
              subst G'₁
              obtain ⟨hG_m, hG_mvs, hE1⟩ := Finset.mem_filter.mp hG₁
              obtain ⟨hG'_m, hG'_mvs, hE2⟩ := Finset.mem_filter.mp hG'₁
              have hrest_v := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hrm).1
              have hGL := (Finset.mem_filter.mp (Finset.mem_filter.mp hG_m).1).2
              have hG'L := (Finset.mem_filter.mp (Finset.mem_filter.mp hG'_m).1).2
              refine ⟨G₀, G'₀, rest₀, rfl, hrest_v, hG_m, hG'_m,
                ⟨hGL, hG'L, by rw [hGB, hTA]; exact hmid_ref.2.2.1,
                 by rw [hTB, hG'B]; exact hmid_ref.2.2.2.1,
                 hILeq.symm ▸ hG_mvs, hIReq.symm ▸ hG'_mvs,
                 by rw [hILeq, hIReq]; exact hmid_ref.2.2.2.2.2.2⟩,
                hPV1 ▸ hV1_ref, hPV2 ▸ hV2_ref, hE1, hE2⟩
          -- Factor LHS as `(∑ R ∈ fibG, ...) * (∑ c ∈ fibRest, ...) * (∑ R' ∈ fibG', ...ᵀ)`!
          have hLHS_fac : ∑ c₀ ∈ (validMidIntChainsSk n d D_V C (j + 1)).filter
                (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vp :: vrest, vT)),
                augChainMat n d k p ω c₀.1 c₀.2 =
              (∑ R ∈ fibG, stdWeight k p R • R.subMatrix d p ω) *
              (∑ c ∈ fibRest, augChainMat n d k p ω c.1 c.2) *
              (∑ R' ∈ fibG', stdWeight k p R' • R'.subMatrix d p ω)ᵀ := by
            rw [Matrix.transpose_sum, Finset.sum_mul, Finset.sum_mul]
            have h3 : (∑ R ∈ fibG, stdWeight k p R • R.subMatrix d p ω) *
                  (∑ c ∈ fibRest, augChainMat n d k p ω c.1 c.2) *
                  (∑ R' ∈ fibG', (stdWeight k p R' • R'.subMatrix d p ω)ᵀ) =
                ∑ x ∈ (fibG ×ˢ fibRest) ×ˢ fibG',
                  (stdWeight k p x.1.1 • x.1.1.subMatrix d p ω) *
                    augChainMat n d k p ω x.1.2.1 x.1.2.2 *
                    (stdWeight k p x.2 • x.2.subMatrix d p ω)ᵀ := by
              rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun R _ ↦ ?_
              rw [Finset.mul_sum]
              trans ∑ R' ∈ fibG', ∑ c ∈ fibRest,
                (stdWeight k p R • R.subMatrix d p ω) * augChainMat n d k p ω c.1 c.2 *
                  (stdWeight k p R' • R'.subMatrix d p ω)ᵀ
              · refine Finset.sum_congr rfl fun R' _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
              · exact Finset.sum_comm
            rw [← Finset.sum_mul, ← Finset.sum_mul, h3]
            refine Finset.sum_bij (fun c₀ _ ↦ match c₀.1 with
              | [] => ((augLeftOfMid G_ref, (rest_ref, T_ref)), augLeftOfMid G'_ref)
              | (G₀, G'₀) :: rest₀ => ((augLeftOfMid G₀, (rest₀, c₀.2)), augLeftOfMid G'₀))
              ?_ ?_ ?_ ?_
            · intro ⟨ps, T₀⟩ hc
              obtain ⟨hcv, hvab⟩ := Finset.mem_filter.mp hc
              obtain ⟨G₀, G'₀, rest₀, rfl, _⟩ := mem_validMidIntChainsSk.mp hcv
              simp only [chainVAB_eq, List.map_cons, Prod.mk.injEq, List.cons.injEq] at hvab
              obtain ⟨_, _, hiff⟩ := hpiece_valid G₀ G'₀ (rest₀, T₀)
                (congrArg Prod.fst hvab.1.1) (congrArg Prod.snd hvab.1.1)
                (Prod.ext hvab.1.2 hvab.2)
              obtain ⟨h1, h2, h3'⟩ := hiff.mp (mem_validMidIntChainsSk.mp hcv)
              exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h3'⟩, h2⟩
            · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hEq
              obtain ⟨G₁, G'₁, r₁, rfl, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h1).1
              obtain ⟨G₂, G'₂, r₂, rfl, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h2).1
              simp only [Prod.mk.injEq] at hEq
              have hG : G₁ = G₂ := congrArg AugRibbon.toRibbon hEq.1.1
              have hG' : G'₁ = G'₂ := congrArg AugRibbon.toRibbon hEq.2
              rcases hEq.1.2 with ⟨rfl, rfl⟩
              subst hG; subst hG'; rfl
            · intro ⟨⟨R, c⟩, R'⟩ hx
              obtain ⟨hx1, hR'm⟩ := Finset.mem_product.mp hx
              obtain ⟨hRm, hcm⟩ := Finset.mem_product.mp hx1
              obtain ⟨G₀, hG₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hRm).1
              obtain ⟨G'₀, hG'₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR'm).1
              have hGv : G₀.vab = vp.1 := (Finset.mem_filter.mp hRm).2
              have hG'v : G'₀.vab = vp.2 := (Finset.mem_filter.mp hR'm).2
              have hcv := (Finset.mem_filter.mp hcm).2
              obtain ⟨_, _, hiff⟩ := hpiece_valid G₀ G'₀ c hGv hG'v hcv
              have hval := hiff.mpr ⟨hRm, hR'm, hcm⟩
              refine ⟨((G₀, G'₀) :: c.1, c.2), Finset.mem_filter.mpr
                ⟨mem_validMidIntChainsSk.mpr hval, ?_⟩, rfl⟩
              have h1 : (c.1.map fun q ↦ (q.1.vab, q.2.vab)) = vrest := congrArg Prod.fst hcv
              have h2 : c.2.vab = vT := congrArg Prod.snd hcv
              simp only [chainVAB_eq, List.map_cons, hGv, hG'v, Prod.mk.eta, h1, h2]
            · intro ⟨ps, T₀⟩ hc
              obtain ⟨G₀, G'₀, rest₀, rfl, _⟩ :=
                mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc).1
              rfl
          -- Factor RHS over sparse triples!
          have hRHS_fac : ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C (j + 1)).filter
                (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vp :: vrest, vT)),
                sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 =
              (∑ U ∈ fibG.filter (AugRibbon.IsSparse 10),
                midIntCondWeight n d D_V C IL k p U • U.subMatrix d p ω) *
              (∑ c ∈ fibRestSp, sparseAugChainMat n d D_V C k p ω c.1 c.2) *
              (∑ U' ∈ fibG'.filter (AugRibbon.IsSparse 10),
                midIntCondWeight n d D_V C IR k p U' • U'.subMatrix d p ω)ᵀ := by
            rw [Matrix.transpose_sum]
            have h3 : (∑ U ∈ fibG.filter (AugRibbon.IsSparse 10),
                  midIntCondWeight n d D_V C IL k p U • U.subMatrix d p ω) *
                (∑ c ∈ fibRestSp, sparseAugChainMat n d D_V C k p ω c.1 c.2) *
                (∑ U' ∈ fibG'.filter (AugRibbon.IsSparse 10),
                  (midIntCondWeight n d D_V C IR k p U' • U'.subMatrix d p ω)ᵀ) =
              ∑ x ∈ ((fibG.filter (AugRibbon.IsSparse 10)) ×ˢ fibRestSp) ×ˢ
                  (fibG'.filter (AugRibbon.IsSparse 10)),
                (midIntCondWeight n d D_V C IL k p x.1.1 • x.1.1.subMatrix d p ω) *
                  sparseAugChainMat n d D_V C k p ω x.1.2.1 x.1.2.2 *
                  (midIntCondWeight n d D_V C IR k p x.2 • x.2.subMatrix d p ω)ᵀ := by
              rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun U _ ↦ ?_
              rw [Finset.mul_sum]
              trans ∑ U' ∈ fibG'.filter (AugRibbon.IsSparse 10), ∑ c ∈ fibRestSp,
                (midIntCondWeight n d D_V C IL k p U • U.subMatrix d p ω) *
                  sparseAugChainMat n d D_V C k p ω c.1 c.2 *
                  (midIntCondWeight n d D_V C IR k p U' • U'.subMatrix d p ω)ᵀ
              · refine Finset.sum_congr rfl fun U' _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
              · exact Finset.sum_comm
            rw [h3]
            refine Finset.sum_bij (fun c₀ _ ↦ match c₀.1 with
              | [] => ((augLeftOfMid G_ref, (rest_ref, T_ref)), augLeftOfMid G'_ref)
              | (G₀, G'₀) :: rest₀ => ((augLeftOfMid G₀, (rest₀, c₀.2)), augLeftOfMid G'₀))
              ?_ ?_ ?_ ?_
            · intro ⟨ps, T₀⟩ hc
              obtain ⟨hcs, hvab⟩ := Finset.mem_filter.mp hc
              obtain ⟨hcv, hsp⟩ := Finset.mem_filter.mp hcs
              obtain ⟨G₀, G'₀, rest₀, rfl, _⟩ := mem_validMidIntChainsSk.mp hcv
              simp only [chainVAB_eq, List.map_cons, Prod.mk.injEq, List.cons.injEq] at hvab
              obtain ⟨_, _, hiff⟩ := hpiece_valid G₀ G'₀ (rest₀, T₀)
                (congrArg Prod.fst hvab.1.1) (congrArg Prod.snd hvab.1.1)
                (Prod.ext hvab.1.2 hvab.2)
              obtain ⟨h1, h2, h3'⟩ := hiff.mp (mem_validMidIntChainsSk.mp hcv)
              have hsp0 := hsp (G₀, G'₀) (List.mem_cons_self ..)
              have hspRest : (rest₀, T₀) ∈ fibRestSp := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h3').1,
                  fun q hq ↦ hsp q (List.mem_cons_of_mem _ hq)⟩,
                 (Finset.mem_filter.mp h3').2⟩
              exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨h1, hsp0.1⟩, hspRest⟩, Finset.mem_filter.mpr ⟨h2, hsp0.2⟩⟩
            · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hEq
              obtain ⟨G₁, G'₁, r₁, rfl, _⟩ := mem_validMidIntChainsSk.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
              obtain ⟨G₂, G'₂, r₂, rfl, _⟩ := mem_validMidIntChainsSk.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
              simp only [Prod.mk.injEq] at hEq
              have hG : G₁ = G₂ := congrArg AugRibbon.toRibbon hEq.1.1
              have hG' : G'₁ = G'₂ := congrArg AugRibbon.toRibbon hEq.2
              rcases hEq.1.2 with ⟨rfl, rfl⟩
              subst hG; subst hG'; rfl
            · intro ⟨⟨U, c⟩, U'⟩ hx
              obtain ⟨hx1, hU'm⟩ := Finset.mem_product.mp hx
              obtain ⟨hUm, hcm⟩ := Finset.mem_product.mp hx1
              obtain ⟨hUf, hUsp⟩ := Finset.mem_filter.mp hUm
              obtain ⟨hU'f, hU'sp⟩ := Finset.mem_filter.mp hU'm
              obtain ⟨hcs, hcv⟩ := Finset.mem_filter.mp hcm
              obtain ⟨hcv_r, hsp_r⟩ := Finset.mem_filter.mp hcs
              obtain ⟨G₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hUf).1
              obtain ⟨G'₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU'f).1
              have hGv : G₀.vab = vp.1 := (Finset.mem_filter.mp hUf).2
              have hG'v : G'₀.vab = vp.2 := (Finset.mem_filter.mp hU'f).2
              obtain ⟨_, _, hiff⟩ := hpiece_valid G₀ G'₀ c hGv hG'v hcv
              have hval := hiff.mpr ⟨hUf, hU'f, Finset.mem_filter.mpr ⟨hcv_r, hcv⟩⟩
              refine ⟨((G₀, G'₀) :: c.1, c.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨mem_validMidIntChainsSk.mpr hval, fun q hq ↦ ?_⟩, ?_⟩, rfl⟩
              · rcases List.mem_cons.mp hq with rfl | hq'
                · exact ⟨hUsp, hU'sp⟩
                · exact hsp_r q hq'
              · have h1 : (c.1.map fun q ↦ (q.1.vab, q.2.vab)) = vrest := congrArg Prod.fst hcv
                have h2 : c.2.vab = vT := congrArg Prod.snd hcv
                simp only [chainVAB_eq, List.map_cons, hGv, hG'v, Prod.mk.eta, h1, h2]
            · intro ⟨ps, T₀⟩ hc
              obtain ⟨hcs, hvab⟩ := Finset.mem_filter.mp hc
              obtain ⟨G₀, G'₀, rest₀, rfl, _⟩ :=
                mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hcs).1
              simp only [chainVAB_eq, List.map_cons, Prod.mk.injEq, List.cons.injEq] at hvab
              obtain ⟨hILeq, hIReq, _⟩ := hpiece_valid G₀ G'₀ (rest₀, T₀)
                (congrArg Prod.fst hvab.1.1) (congrArg Prod.snd hvab.1.1)
                (Prod.ext hvab.1.2 hvab.2)
              simp only [sparseAugChainMat, hILeq, hIReq]
          -- Apply `condition_family_eq` to `fibG` and `fibG'`, and IH to `fibRest`!
          have hG_cond : ∑ R ∈ fibG, stdWeight k p R • R.subMatrix d p ω =
              ∑ U ∈ fibG.filter (AugRibbon.IsSparse 10),
                midIntCondWeight n d D_V C IL k p U • U.subMatrix d p ω := by
            have h := condition_family_eq (d := d) (s_base := 7) (s_res := 3)
              (Keep := KeepMidInt IL)
              hp0 hp1 hsparse (stdWeight k p) (𝒮 := fibG) fun R hR ↦ by
                obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
                obtain ⟨hp, hV, hne', hres⟩ := augMidIntSet_valid hRm
                exact ⟨hp, hV, hne', fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
                  Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
            rw [h]
            refine Finset.sum_congr (by ext U; simp only [Finset.mem_filter]) fun U hU ↦ ?_
            have hUv := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
            congr 1
            exact condWeight_filter_vab 7 3 (KeepMidInt IL) p (augMidIntSet n d D_V C IL)
              (stdWeight k p) (fun R hR ↦ (augMidIntSet_valid hR).1) vp.1 hUv
          have hG'_cond : ∑ R' ∈ fibG', stdWeight k p R' • R'.subMatrix d p ω =
              ∑ U' ∈ fibG'.filter (AugRibbon.IsSparse 10),
                midIntCondWeight n d D_V C IR k p U' • U'.subMatrix d p ω := by
            have h := condition_family_eq (d := d) (s_base := 7) (s_res := 3)
              (Keep := KeepMidInt IR)
              hp0 hp1 hsparse (stdWeight k p) (𝒮 := fibG') fun R hR ↦ by
                obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
                obtain ⟨hp, hV, hne', hres⟩ := augMidIntSet_valid hRm
                exact ⟨hp, hV, hne', fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
                  Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
            rw [h]
            refine Finset.sum_congr (by ext U; simp only [Finset.mem_filter]) fun U hU ↦ ?_
            have hUv := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
            congr 1
            exact condWeight_filter_vab 7 3 (KeepMidInt IR) p (augMidIntSet n d D_V C IR)
              (stdWeight k p) (fun R hR ↦ (augMidIntSet_valid hR).1) vp.2 hUv
          have hRest_ih : ∑ c₀ ∈ (validMidIntChainsSk n d D_V C j).filter
                (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vrest, vT)), augChainMat n d k p ω c₀.1 c₀.2 =
              ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C j).filter
                (fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vrest, vT)),
                sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 :=
            (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
              ((sum_chain_vab_eq_sparse (d := d) (C := C) (k := k) hp0 hp1 hsparse j
                (vrest, vT)).trans (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl))
          rw [hLHS_fac, hRHS_fac, hG_cond, hG'_cond, hRest_ih]
        · have hL0 : ((validMidIntChainsSk n d D_V C (j + 1)).filter
              fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vp :: vrest, vT)) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hne
          have hR0 : ((sparseValidMidIntChainsSk n d D_V C (j + 1)).filter
              fun c₀ ↦ chainVAB c₀.1 c₀.2 = (vp :: vrest, vT)) = ∅ := by
            refine Finset.subset_empty.mp fun x hx ↦ ?_
            rw [← hL0]
            exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
          rw [hL0, hR0, Finset.sum_empty, Finset.sum_empty]

/-- **Middle-intersection chain conditioning identity**: on any locally `7`-sparse graph `ω`,
`augDecompF j = sparseAugDecompF j` for every depth `j`. -/
theorem augDecompF_eq_sparse {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    augDecompF n d D_V C j k p ω = sparseAugDecompF n d D_V C j k p ω := by
  classical
  unfold sparseAugDecompF; simp only [augDecompF_eq_sum]
  let vSks := (validMidIntChainsSk n d D_V C j).image fun c₀ ↦ chainVAB c₀.1 c₀.2
  have hL : ∑ c₀ ∈ validMidIntChainsSk n d D_V C j, augChainMat n d k p ω c₀.1 c₀.2 =
      ∑ vSk ∈ vSks, ∑ c₀ ∈ (validMidIntChainsSk n d D_V C j).filter
        (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk), augChainMat n d k p ω c₀.1 c₀.2 :=
    (Finset.sum_fiberwise_of_maps_to (fun c₀ hc₀ ↦ Finset.mem_image_of_mem _ hc₀) _).symm
  have hR : ∑ c₀ ∈ sparseValidMidIntChainsSk n d D_V C j,
        sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 =
      ∑ vSk ∈ vSks, ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C j).filter
        (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk), sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 :=
    (Finset.sum_fiberwise_of_maps_to (fun c₀ hc₀ ↦
      Finset.mem_image_of_mem _ (Finset.mem_filter.mp hc₀).1) _).symm
  rw [hL, hR]
  exact Finset.sum_congr rfl fun vSk _ ↦
    (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
      ((sum_chain_vab_eq_sparse hp0 hp1 hsparse j vSk).trans
        (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl))

/-- Nontrivial sparse middle-ribbon part of `sparseAugDecompF 0`. -/
@[expose] noncomputable def sparseAugDecompF0Nontrivial (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ T₀ ∈ (validMiddleMidSkeletons n d D_V).filter
      (fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial),
    sparseAugChainMat n d D_V C k p ω [] T₀

/-- Sum formula for `sparseAugDecompF0Nontrivial`. -/
theorem sparseAugDecompF0Nontrivial_eq_sum (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF0Nontrivial n d D_V C k p ω =
      ∑ T₀ ∈ @Finset.filter _
          (fun T₀ : Ribbon n ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial)
          (Classical.decPred _) (validMiddleMidSkeletons n d D_V),
        sparseAugChainMat n d D_V C k p ω [] T₀ := by
  classical unfold sparseAugDecompF0Nontrivial; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Splitting `sparseAugDecompF 0`**: on any graph `ω` with `d ≤ D_V`, the trivial middle ribbons
have `middleCondWeight = 1` and sum identically to `indepProjMatrix n d ω`. -/
theorem sparseAugDecompF_zero_split {n d D_V C : ℕ} (hd : d ≤ D_V) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF n d D_V C 0 k p ω =
      indepProjMatrix n d ω + sparseAugDecompF0Nontrivial n d D_V C k p ω := by
  classical
  have hbase_eq : sparseValidMidIntChainsSk n d D_V C 0 =
      validMidIntChainsSk n d D_V C 0 := by
    ext ⟨ps, T₀⟩
    simp only [sparseValidMidIntChainsSk, Finset.mem_filter, and_iff_left_iff_imp]
    intro hc
    obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp hc
    exact fun _ h ↦ (List.not_mem_nil h).elim
  -- Compare with `augDecompF_zero_split`: trivial terms agree term-by-term!
  have htriv_agree : ∀ T₀ ∈ (validMiddleMidSkeletons n d D_V).filter
      (fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ T₀.IsTrivial),
      sparseAugChainMat n d D_V C k p ω [] T₀ = augChainMat n d k p ω [] T₀ := by
    intro T₀ hT₀
    obtain ⟨hT₀v, _, hVA, hVB, hE0⟩ := Finset.mem_filter.mp hT₀
    have hAd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.1
    have hEqT : T₀ = trivialRibbon T₀.V := by
      apply Ribbon.ext
      · rfl
      · exact hE0
      · exact hVA.symm
      · exact hVB.symm
    rw [hEqT]
    set S : SubsetsLe n d := ⟨T₀.V, hVA ▸ hAd⟩
    have htriv_sk : (trivialRibbon S.1).IsMidSkeleton :=
      ⟨Ribbon.isProper_iff.mpr Multiset.nodup_zero,
        by ext e; simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]⟩
    simp only [sparseAugChainMat, augChainMat_nil]
    have hfilt_eq : (permMiddleOfMidSet (trivialRibbon S.1)).filter (AugRibbon.IsSparse 10) =
        permMiddleOfMidSet (trivialRibbon S.1) := by
      rw [Finset.filter_eq_self]
      intro U hU
      have hUsk := (mem_permMiddleOfMidSet_props htriv_sk hU).2.1
      have hUperm := mem_permMiddleOfMidSet_isPermissible htriv_sk hU
      have hUE0 : U.E = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
        have hUV : U.V = S.1 := congrArg Ribbon.V hUsk
        have hUA : U.A = S.1 := congrArg Ribbon.A hUsk
        have heA : e ∈ edgesInside U.A := mem_edgesInside.mpr fun v hv ↦
          hUA.symm ▸ hUV ▸ U.hE e he v hv
        exact hUperm.2.2.2.1 e (hUperm.2.1 heA) he
      simp only [AugRibbon.isSparse_iff, AugRibbon.nonABEdges_eq]
      have : U.toRibbon.edgeSupport = ∅ := by simp [Ribbon.edgeSupport_eq, hUE0]
      rw [this, Finset.empty_inter, Finset.card_empty]; exact Nat.zero_le _
    rw [hfilt_eq]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    congr 1
    rw [middleCondWeight_trivial hd k p S hU]
    have hUsk := (mem_permMiddleOfMidSet_props htriv_sk hU).2.1
    have hUV : U.V = S.1 := congrArg Ribbon.V hUsk
    have hUA : U.A = S.1 := congrArg Ribbon.A hUsk
    have hUB : U.B = S.1 := congrArg Ribbon.B hUsk
    have hUperm := mem_permMiddleOfMidSet_isPermissible htriv_sk hU
    have hUE0 : U.E = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
      have heA : e ∈ edgesInside U.A := mem_edgesInside.mpr fun v hv ↦
        hUA.symm ▸ hUV ▸ U.hE e he v hv
      exact hUperm.2.2.2.1 e (hUperm.2.1 heA) he
    symm
    simp only [AugRibbon.mFactor_eq, ribbonCoeff_eq]
    simp only [AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
      AugRibbon.toRibbon_B, hUV, hUA, hUB, hUE0, Finset.inter_self, Finset.union_self,
      Finset.sdiff_self, Finset.card_empty, zero_mul, Nat.cast_zero, add_zero, Multiset.card_zero,
      pow_zero, mul_one]
    have h1 : (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
        (S.1.card.choose 2 : ℝ) = 0 := by ring
    have h2 : (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
    rw [h1, h2, Real.rpow_zero, Real.rpow_zero, one_mul]
  have hsplit := augDecompF_zero_split (C := C) hd k p ω
  have hdiff : sparseAugDecompF n d D_V C 0 k p ω - sparseAugDecompF0Nontrivial n d D_V C k p ω =
      augDecompF n d D_V C 0 k p ω - augDecompF0Nontrivial n d D_V C k p ω := by
    unfold sparseAugDecompF sparseAugDecompF0Nontrivial; simp only [augDecompF_eq_sum,
      augDecompF0Nontrivial_eq_sum]
    rw [hbase_eq]
    simp only [validMidIntChainsSk_zero]
    set base := (validMiddleMidSkeletons n d D_V).filter
      fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d
    have himg : @Finset.image _ _ (Classical.decEq _)
        (fun T₀ : Ribbon n ↦ (([] : List (Ribbon n × Ribbon n)), T₀)) base =
        base.image (fun T₀ : Ribbon n ↦ (([] : List (Ribbon n × Ribbon n)), T₀)) := by ext; simp
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2),
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    set triv := (validMiddleMidSkeletons n d D_V).filter
      fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ T₀.IsTrivial
    set nontriv := (validMiddleMidSkeletons n d D_V).filter
      fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial
    have hpart : base = triv ∪ nontriv := by
      ext T₀; simp only [base, triv, nontriv, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint triv nontriv :=
      Finset.disjoint_left.mpr fun T₀ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hnontriv : @Finset.filter _
        (fun T₀ : Ribbon n ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial)
        (Classical.decPred _) (validMiddleMidSkeletons n d D_V) = nontriv := by
      ext T₀; simp [nontriv]
    rw [hnontriv, hpart, Finset.sum_union hdisj, Finset.sum_union hdisj, add_sub_cancel_right,
      add_sub_cancel_right]
    exact Finset.sum_congr rfl htriv_agree
  rw [hsplit, add_sub_cancel_right] at hdiff
  rw [← hdiff, sub_add_cancel]

/-- **Lemma (`lem:ribbon-decomposition-sparse`, `psdness.tex:830-852`)**:
on any locally `7`-sparse graph `ω` (`0 < k / n`, `0 < p < 1`),
`renormalizedMomentMatrix = Π^{1/2} * (L^{sparse} * (∑ (-1)^j F_j^{sparse}) * (L^{sparse})ᵀ +
truncVert_aug + truncEdge_aug) * Π^{1/2}`. -/
theorem sparse_ribbon_decomposition {n d D_V C : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    renormalizedMomentMatrix n d D_V k p ω =
      rescaledIndepProjSqrt n d p ω *
        (sparseAugLeftSumMatrix n d D_V k p ω *
            (∑ j ∈ Finset.range (2 * d + 1),
              ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω) *
            (sparseAugLeftSumMatrix n d D_V k p ω)ᵀ +
          augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω) *
        rescaledIndepProjSqrt n d p ω := by
  rw [augmented_ribbon_decomposition (C := C) hkn hp0 hp1 ω,
    augLeftSumMatrix_eq_sparse hp0 hp1 hsparse]
  have hF : (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) =
      ∑ j ∈ Finset.range (2 * d + 1),
        ((-1 : ℝ) ^ j) • sparseAugDecompF n d D_V C j k p ω :=
    Finset.sum_congr rfl fun j _ ↦ by rw [augDecompF_eq_sparse hp0 hp1 hsparse]
  rw [hF]

end Papers.arxiv_2111_09250
