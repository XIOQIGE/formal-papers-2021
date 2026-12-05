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

public import Papers.arxiv_2111_09250.MidSkeleton

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permissible Augmented Ribbon Fibers (`psdness.tex` §6.3)

Half-scaling conjugation (`halfScaleMat`, `halfScaleMatInv`) and fiberwise grouping of left
and middle Fourier ribbons into permissible augmented ribbons (`augLeftOfMid`, `augMiddleOfMid`,
`sum_left_fiber_eq_aug`, `halfScale_leftSumMatrix_mul_pi`, `sum_middle_fiber_eq_aug`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Half-scaling diagonal matrices and permissible left-ribbon grouping -/

/-- Invertible diagonal scaling matrix `S_half[I, I] = (1 - p)^{-C(|I|, 2) / 2}`. -/
@[expose]
noncomputable def halfScaleMat (n d : ℕ) (p : ℝ) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦ ((1 - p)⁻¹) ^ ((S.1.card.choose 2 : ℝ) / 2)

/-- Inverse of `halfScaleMat`: `S_half⁻¹[I, I] = (1 - p)^{C(|I|, 2) / 2}`. -/
@[expose]
noncomputable def halfScaleMatInv (n d : ℕ) (p : ℝ) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.diagonal fun S ↦ (1 - p) ^ ((S.1.card.choose 2 : ℝ) / 2)

/-- `halfScaleMat * halfScaleMatInv = 1` for `p < 1`. -/
theorem halfScaleMat_mul_inv {n d : ℕ} {p : ℝ} (hp1 : p < 1) :
    halfScaleMat n d p * halfScaleMatInv n d p = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  simp only [halfScaleMat, halfScaleMatInv, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext S
  rw [Real.inv_rpow h1p.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos h1p _).ne']

/-- `halfScaleMatInv * halfScaleMat = 1` for `p < 1`. -/
theorem halfScaleMatInv_mul {n d : ℕ} {p : ℝ} (hp1 : p < 1) :
    halfScaleMatInv n d p * halfScaleMat n d p = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  simp only [halfScaleMat, halfScaleMatInv, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext S
  rw [Real.inv_rpow h1p.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h1p _).ne']

/-- `halfScaleMat` is symmetric. -/
theorem halfScaleMat_transpose (n d : ℕ) (p : ℝ) :
    (halfScaleMat n d p)ᵀ = halfScaleMat n d p := by
  simp [halfScaleMat]

/-- `halfScaleMatInv` is symmetric. -/
theorem halfScaleMatInv_transpose (n d : ℕ) (p : ℝ) :
    (halfScaleMatInv n d p)ᵀ = halfScaleMatInv n d p := by
  simp [halfScaleMatInv]

/-- `halfScaleMat * π = Π^{1/2}` and `π * halfScaleMat = Π^{1/2}` for `p < 1`. -/
theorem halfScaleMat_mul_indepProj {n d : ℕ} {p : ℝ} (hp1 : p < 1) (ω : NonDiagEdge n → Bool) :
    halfScaleMat n d p * indepProjMatrix n d ω = rescaledIndepProjSqrt n d p ω ∧
    indepProjMatrix n d ω * halfScaleMat n d p = rescaledIndepProjSqrt n d p ω := by
  have h1p : 0 ≤ (1 - p)⁻¹ := inv_nonneg.mpr (by linarith)
  have hpow : ∀ k : ℕ, ((1 - p)⁻¹) ^ ((k : ℝ) / 2) = Real.sqrt (1 - p)⁻¹ ^ k := fun k ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1p]
    congr 1; ring
  constructor
  · simp only [halfScaleMat, indepProjMatrix_eq_diagonal, rescaledIndepProjSqrt_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
    congr 1; funext S; rw [hpow]
  · simp only [halfScaleMat, indepProjMatrix_eq_diagonal, rescaledIndepProjSqrt_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
    congr 1; funext S; rw [hpow, mul_comm]

/-- Left/right `halfScaleMatInv`/`halfScaleMat` conjugation on a single ribbon matrix. -/
theorem halfScaleMat_conj_left {n d : ℕ} {p : ℝ} (R : Ribbon n) (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * R.subMatrix d p ω * halfScaleMat n d p =
      ((1 - p) ^ ((R.A.card.choose 2 : ℝ) / 2) * ((1 - p)⁻¹) ^ ((R.B.card.choose 2 : ℝ) / 2)) •
        R.subMatrix d p ω := by
  ext I J
  simp only [halfScaleMatInv, halfScaleMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Ribbon.subMatrix_apply]
  by_cases h : I.1 = R.A ∧ J.1 = R.B
  · rw [ite_eq_left h, h.1, h.2]; ring
  · rw [ite_eq_right h]; ring

/-- Both-sides `halfScaleMatInv` conjugation on a single ribbon matrix. -/
theorem halfScaleMatInv_conj_both {n d : ℕ} {p : ℝ} (R : Ribbon n) (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * R.subMatrix d p ω * halfScaleMatInv n d p =
      ((1 - p) ^ ((R.A.card.choose 2 : ℝ) / 2) * (1 - p) ^ ((R.B.card.choose 2 : ℝ) / 2)) •
        R.subMatrix d p ω := by
  ext I J
  simp only [halfScaleMatInv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Ribbon.subMatrix_apply]
  by_cases h : I.1 = R.A ∧ J.1 = R.B
  · rw [ite_eq_left h, h.1, h.2]; ring
  · rw [ite_eq_right h]; ring

/-- Permissible augmented ribbon associated to a left mid-skeleton `L₀`. -/
@[expose, simps]
def augLeftOfMid {n : ℕ} (L₀ : Ribbon n) : AugRibbon n where
  V := L₀.V
  A := L₀.A
  B := L₀.B
  E := L₀.E
  F_miss := L₀.bdEdges ∪ L₀.abEdges
  Q_quasi := 0
  hA := L₀.hA
  hB := L₀.hB
  hE := L₀.hE
  hF := fun e he v hv ↦ by
    have hsub : L₀.bdEdges ∪ L₀.abEdges ⊆ edgesInside L₀.V := by
      rw [← L₀.edgesInside_V_partition.2.2.2]
      exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
        Finset.subset_union_right
    exact mem_edgesInside.mp (hsub he) v hv
  hQ := fun _ h ↦ (Multiset.notMem_zero _ h).elim

/-- `augLeftOfMid L₀` is permissible whenever `L₀` is a left mid-skeleton. -/
theorem augLeftOfMid_isPermissible {n : ℕ} {L₀ : Ribbon n} (hL : L₀.IsLeft)
    (hsk : L₀.IsMidSkeleton) : (augLeftOfMid L₀).IsPermissible := by
  have hconn : ∀ v ∈ L₀.V, ∃ u ∈ L₀.A ∪ L₀.B, L₀.simpleGraph.Reachable v u := fun v hv ↦ by
    by_cases hvB : v ∈ L₀.B
    · exact ⟨v, Finset.mem_union_right _ hvB, SimpleGraph.Reachable.refl v⟩
    · obtain ⟨a, haA, w, _⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hv hvB)
      exact ⟨a, Finset.mem_union_left _ haA, ⟨w.reverse⟩⟩
  refine ⟨hconn, Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_right.trans Finset.subset_union_left, fun e heF heE ↦ ?_,
    fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩
  have heM : e ∈ L₀.allMidEdges := by
    have heS : e ∈ L₀.midEdges := hsk.2 ▸ Multiset.mem_toFinset.mpr heE
    have hfilt := Finset.mem_filter.mp heS
    exact Finset.mem_filter.mpr ⟨mem_edgesInside.mpr fun v hv ↦ L₀.hE e heE v hv, hfilt.2⟩
  rcases Finset.mem_union.mp heF with hB | hAB
  · exact Finset.disjoint_left.mp L₀.edgesInside_V_partition.1 heM hB
  · exact Finset.disjoint_left.mp L₀.edgesInside_V_partition.2.1 heM hAB

/-- Finite set of all valid left mid-skeletons. -/
@[expose] noncomputable def validLeftMidSkeletons (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  exact (validLeftRibbons n d D_V).filter fun L₀ ↦ L₀.IsMidSkeleton

/-- Membership characterization for `validLeftMidSkeletons`. -/
theorem mem_validLeftMidSkeletons {n d D_V : ℕ} {L₀ : Ribbon n} :
    L₀ ∈ validLeftMidSkeletons n d D_V ↔ L₀ ∈ validLeftRibbons n d D_V ∧ L₀.IsMidSkeleton := by
  classical simp [validLeftMidSkeletons]

/-- Every valid left ribbon's mid-skeleton belongs to `validLeftMidSkeletons`. -/
theorem midSkeleton_mem_validLeftMidSkeletons {n d D_V : ℕ} {L : Ribbon n}
    (hL : L ∈ validLeftRibbons n d D_V) : L.midSkeleton ∈ validLeftMidSkeletons n d D_V := by
  classical
  obtain ⟨hLp, hLleft⟩ := Finset.mem_filter.mp hL
  obtain ⟨hprop, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hLp
  have hsk := L.midSkeleton_isMidSkeleton
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_properRibbonsLe.mpr ⟨hsk.1, hAd, hBd, hDV⟩,
      (Ribbon.isLeft_iff_midSkeleton hprop hLleft.2.2.1).mp hLleft⟩, hsk⟩

/-- Helper: extract `R₁.V = R₂.V` from `R₁.midSkeleton = R₂`. -/
private lemma midSkeleton_eq_V {n : ℕ} {R₁ R₂ : Ribbon n} (h : R₁.midSkeleton = R₂) :
    R₁.V = R₂.V := by
  have h' := congrArg Ribbon.V h; exact h'

/-- Helper: extract `R₁.A = R₂.A` from `R₁.midSkeleton = R₂`. -/
private lemma midSkeleton_eq_A {n : ℕ} {R₁ R₂ : Ribbon n} (h : R₁.midSkeleton = R₂) :
    R₁.A = R₂.A := by
  have h' := congrArg Ribbon.A h; exact h'

/-- Helper: extract `R₁.B = R₂.B` from `R₁.midSkeleton = R₂`. -/
private lemma midSkeleton_eq_B {n : ℕ} {R₁ R₂ : Ribbon n} (h : R₁.midSkeleton = R₂) :
    R₁.B = R₂.B := by
  have h' := congrArg Ribbon.B h; exact h'

/-- Helper: two ribbons with the same mid-skeleton have the same `disconnComps`. -/
private lemma disconnComps_eq_of_midSkeleton {n : ℕ} {R₁ R₂ : Ribbon n}
    (h : R₁.midSkeleton = R₂) (hsk : R₂.IsMidSkeleton) :
    R₁.disconnComps = R₂.disconnComps := by
  have hV := midSkeleton_eq_V h
  have hA := midSkeleton_eq_A h
  have hB := midSkeleton_eq_B h
  have hsk2 : R₂.midSkeleton = R₂ := by
    ext x
    · rfl
    · simp only [Ribbon.midSkeleton_E
      ]
      rw [← hsk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsk.1)]
    · rfl
    · rfl
  have hconn : R₁.connFromOuter = R₂.connFromOuter := by
    ext v; simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, h, hsk2, hV, hA, hB]
  have hdv : R₁.disconnVerts = R₂.disconnVerts := by
    simp only [Ribbon.disconnVerts_eq, hV, hA, hB, hconn]
  ext C
  simp only [Ribbon.disconnComps_eq, Finset.mem_image, hdv]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext w; simp only [Finset.mem_filter, h, hsk2]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext w; simp only [Finset.mem_filter, h, hsk2]

/-- Grouping identity for a single left mid-skeleton fiber `L.midSkeleton = L₀`. -/
theorem sum_left_fiber_eq_aug {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {L₀ : Ribbon n} (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) (ω : NonDiagEdge n → Bool) :
    ∑ L ∈ @Finset.filter _ (fun L ↦ L.midSkeleton = L₀) (Classical.decPred _)
        (validLeftRibbons n d D_V),
        halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω) *
          indepProjMatrix n d ω * halfScaleMat n d p =
      (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨hL₀val, hL₀sk⟩ := Finset.mem_filter.mp hL₀
  obtain ⟨hL₀p, hL₀left⟩ := Finset.mem_filter.mp hL₀val
  obtain ⟨_, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hL₀p
  let avail := (edgesInside L₀.A \ edgesInside L₀.B) ∪ L₀.abEdges
  have hdisj_mid_avail : Disjoint L₀.midEdges avail := by
    rw [Finset.disjoint_left]; intro e heM heAv
    have heAM : e ∈ L₀.allMidEdges := Finset.mem_filter.mpr
      ⟨mem_edgesInside.mpr fun v hv ↦ L₀.hE e (Multiset.mem_toFinset.mp
        (Finset.mem_filter.mp heM).1) v hv, (Finset.mem_filter.mp heM).2⟩
    rcases Finset.mem_union.mp heAv with hA | hAB
    · exact Finset.disjoint_left.mp L₀.edgesInside_V_partition.1 heAM
        (Finset.mem_union_left _ (Finset.mem_sdiff.mp hA).1)
    · exact Finset.disjoint_left.mp L₀.edgesInside_V_partition.2.1 heAM hAB
  have hdisj_AB : Disjoint (edgesInside L₀.A \ edgesInside L₀.B) L₀.abEdges :=
    L₀.edgesInside_V_partition.2.2.1.mono_left
      (Finset.sdiff_subset.trans Finset.subset_union_left)
  have havail_sub_V : avail ⊆ edgesInside L₀.V := by
    rw [← L₀.edgesInside_V_partition.2.2.2]
    exact Finset.union_subset
      ((Finset.sdiff_subset.trans Finset.subset_union_left).trans
        (Finset.subset_union_right.trans Finset.subset_union_left))
      Finset.subset_union_right
  have hfiber : ∑ L ∈ (validLeftRibbons n d D_V).filter (fun L ↦ L.midSkeleton = L₀),
        halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω) *
          indepProjMatrix n d ω * halfScaleMat n d p =
      ∑ H ∈ avail.powerset,
        ((Real.sqrt (p / (1 - p))) ^ H.card * pBiasedCharSet p H ω) •
          (halfScaleMatInv n d p * (ribbonCoeff k p L₀ • L₀.subMatrix d p ω) *
            indepProjMatrix n d ω * halfScaleMat n d p) := by
    refine Finset.sum_bij (fun L _ ↦ L.edgeSupport \ L₀.midEdges) ?_ ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLv, hLsk⟩ := Finset.mem_filter.mp hL
      have hLleft := (Finset.mem_filter.mp hLv).2
      have hV := midSkeleton_eq_V hLsk
      have hA := midSkeleton_eq_A hLsk
      have hB := midSkeleton_eq_B hLsk
      rw [Finset.mem_powerset]
      intro e he
      obtain ⟨heE, henotM⟩ := Finset.mem_sdiff.mp he
      have heV : e ∈ edgesInside L₀.V := mem_edgesInside.mpr fun v hv ↦
        hV ▸ L.hE e (Multiset.mem_toFinset.mp heE) v hv
      rw [← L₀.edgesInside_V_partition.2.2.2] at heV
      have henotB : e ∉ edgesInside L₀.B := fun heB ↦
        hLleft.2.2.1 e (Multiset.mem_toFinset.mp heE) (hB ▸ mem_edgesInside.mp heB)
      rcases Finset.mem_union.mp heV with hMB | hAB
      · rcases Finset.mem_union.mp hMB with hM | hBd
        · have heML : e ∈ L.midEdges := by
            have hf := (Finset.mem_filter.mp hM).2
            exact Finset.mem_filter.mpr ⟨heE, hA.symm ▸ hf.1, hB.symm ▸ hf.2.1,
              hA.symm ▸ hB.symm ▸ hf.2.2⟩
          have hEqM : L.midEdges = L₀.midEdges := by
            have h := congrArg Ribbon.edgeSupport hLsk; rw [hL₀sk.2] at h
            simpa [Ribbon.edgeSupport_eq] using h
          exact (henotM (hEqM ▸ heML)).elim
        · rcases Finset.mem_union.mp hBd with hAe | hBe
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hAe, henotB⟩)
          · exact (henotB hBe).elim
      · exact Finset.mem_union_right _ hAB
    · intro L₁ hL₁ L₂ hL₂ hEq
      obtain ⟨hL₁v, hL₁sk⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂v, hL₂sk⟩ := Finset.mem_filter.mp hL₂
      have hV₁ := midSkeleton_eq_V hL₁sk
      have hV₂ := midSkeleton_eq_V hL₂sk
      have hA₁ := midSkeleton_eq_A hL₁sk
      have hA₂ := midSkeleton_eq_A hL₂sk
      have hB₁ := midSkeleton_eq_B hL₁sk
      have hB₂ := midSkeleton_eq_B hL₂sk
      have hM₁ : L₀.midEdges ⊆ L₁.edgeSupport := by
        have h := congrArg Ribbon.edgeSupport hL₁sk; rw [hL₀sk.2] at h
        have hEqM : L₁.midEdges = L₀.midEdges := by
          simpa [Ribbon.edgeSupport_eq] using h
        rw [← hEqM]; exact Finset.filter_subset _ _
      have hM₂ : L₀.midEdges ⊆ L₂.edgeSupport := by
        have h := congrArg Ribbon.edgeSupport hL₂sk; rw [hL₀sk.2] at h
        have hEqM : L₂.midEdges = L₀.midEdges := by
          simpa [Ribbon.edgeSupport_eq] using h
        rw [← hEqM]; exact Finset.filter_subset _ _
      have hEeq : L₁.edgeSupport = L₂.edgeSupport := by
        rw [← Finset.sdiff_union_of_subset hM₁, ← Finset.sdiff_union_of_subset hM₂, hEq]
      have hp₁ := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hL₁v).1).1
      have hp₂ := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hL₂v).1).1
      ext x
      · simp [hV₁, hV₂]
      · have hE₁ : L₁.E = L₁.edgeSupport.val := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hp₁)]
        have hE₂ : L₂.E = L₂.edgeSupport.val := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hp₂)]
        rw [hE₁, hE₂, hEeq]
      · simp [hA₁, hA₂]
      · simp [hB₁, hB₂]
    · intro H hH
      have hHsub : H ⊆ avail := Finset.mem_powerset.mp hH
      let Enew := L₀.midEdges ∪ H
      have hEnew_sub : Enew ⊆ edgesInside L₀.V := Finset.union_subset
        (fun e he ↦ mem_edgesInside.mpr fun v hv ↦ L₀.hE e (Multiset.mem_toFinset.mp
          (Finset.mem_filter.mp he).1) v hv) (hHsub.trans havail_sub_V)
      let L : Ribbon n :=
        { V := L₀.V, E := Enew.val, A := L₀.A, B := L₀.B, hA := L₀.hA, hB := L₀.hB,
          hE := fun _ he v hv ↦ mem_edgesInside.mp (hEnew_sub (Finset.mem_def.mpr he)) v hv }
      have hLprop : L.IsProper := Ribbon.isProper_iff.mpr Enew.nodup
      have hLnoB : ∀ e ∈ L.E, ¬ ∀ x ∈ e.1, x ∈ L.B := fun e he hall ↦ by
        rcases Finset.mem_union.mp (Finset.mem_def.mpr he) with hM | hHe
        · exact (Finset.mem_filter.mp hM).2.2.1 hall
        · rcases Finset.mem_union.mp (hHsub hHe) with hA | hAB
          · exact (Finset.mem_sdiff.mp hA).2 (mem_edgesInside.mpr hall)
          · exact Finset.disjoint_left.mp L₀.edgesInside_V_partition.2.2.1
              (Finset.mem_union_right _ (mem_edgesInside.mpr hall)) hAB
      have hLmid : L.midEdges = L₀.midEdges := by
        ext e
        simp only [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq, L, Multiset.mem_toFinset,
          Finset.mem_val,
          Enew, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hM | hHe, h1, h2, h3⟩
          · exact hM
          · exfalso
            rcases Finset.mem_union.mp (hHsub hHe) with hA | hAB
            · exact h1 (mem_edgesInside.mp (Finset.mem_sdiff.mp hA).1)
            · obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp hAB; exact h3 u hue hu
        · intro hM; exact ⟨Or.inl hM, hM.2⟩
      have hLsk : L.midSkeleton = L₀ := by
        ext x
        · rfl
        · simp only [Ribbon.midSkeleton_E,
          hLmid]
          rw [← hL₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hL₀sk.1)]
        · rfl
        · rfl
      have hLleft : L.IsLeft :=
        (Ribbon.isLeft_iff_midSkeleton hLprop hLnoB).mpr (hLsk.symm ▸ hL₀left)
      refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hLprop, hAd, hBd, hDV⟩, hLleft⟩, hLsk⟩, ?_⟩
      have hEsupp : L.edgeSupport = L₀.midEdges ∪ H := by
        ext e; simp [L, Enew, Ribbon.edgeSupport_eq]
      rw [hEsupp, Finset.union_sdiff_cancel_left (hdisj_mid_avail.mono_right hHsub)]
    · intro L hL
      obtain ⟨hLv, hLsk⟩ := Finset.mem_filter.mp hL
      have hp := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hLv).1).1
      have hV := midSkeleton_eq_V hLsk
      have hA := midSkeleton_eq_A hLsk
      have hB := midSkeleton_eq_B hLsk
      have hEqM : L.midEdges = L₀.midEdges := by
        have h := congrArg Ribbon.edgeSupport hLsk; rw [hL₀sk.2] at h
        simpa [Ribbon.edgeSupport_eq] using h
      have hMsub : L₀.midEdges ⊆ L.edgeSupport := hEqM ▸ Finset.filter_subset _ _
      set H := L.edgeSupport \ L₀.midEdges
      have hdisj : Disjoint L₀.midEdges H := Finset.disjoint_sdiff
      have hEunion : L₀.midEdges ∪ H = L.edgeSupport := Finset.union_sdiff_of_subset hMsub
      have hEcard : L.E.card = L₀.E.card + H.card := by
        have h1 : L.E.card = L.edgeSupport.card := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hp)]
        have h2 : L₀.E.card = L₀.midEdges.card := by
          rw [← hL₀sk.2, Ribbon.edgeSupport_eq,
            Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hL₀sk.1)]
        rw [h1, h2, ← hEunion, Finset.card_union_of_disjoint hdisj]
      have hcoeff : ribbonCoeff k p L =
          (Real.sqrt (p / (1 - p))) ^ H.card * ribbonCoeff k p L₀ := by
        simp only [ribbonCoeff_eq, hV, hA, hB, hEcard, pow_add]; ring
      have hmat : L.subMatrix d p ω = pBiasedCharSet p H ω • L₀.subMatrix d p ω := by
        ext I J
        simp only [Ribbon.subMatrix_apply, Matrix.smul_apply, smul_eq_mul, hA, hB]
        by_cases hIJ : I.1 = L₀.A ∧ J.1 = L₀.B
        · rw [ite_eq_left hIJ, ite_eq_left hIJ]
          have hE1 : L.E = L.edgeSupport.val := by
            rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hp)]
          have hE0 : L₀.E = L₀.midEdges.val := by
            rw [← hL₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hL₀sk.1)]
          rw [hE1, hE0, pBiasedCharMultiset_coe, pBiasedCharMultiset_coe, ← hEunion,
            pBiasedCharSet_union_of_disjoint p hdisj, mul_comm]
        · rw [ite_eq_right hIJ, ite_eq_right hIJ, mul_zero]
      rw [hcoeff, hmat, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1; ring
  rw [hfiber, ← Finset.sum_smul, sum_powerset_pBiasedCharSet hp0 hp1 avail ω]
  have hpi_comm : halfScaleMatInv n d p * (ribbonCoeff k p L₀ • L₀.subMatrix d p ω) *
        indepProjMatrix n d ω * halfScaleMat n d p =
      (ribbonCoeff k p L₀ * (1 - p) ^ ((L₀.A.card.choose 2 : ℝ) / 2) *
          ((1 - p)⁻¹) ^ ((L₀.B.card.choose 2 : ℝ) / 2)) •
        (L₀.subMatrix d p ω * indepProjMatrix n d ω) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      show indepProjMatrix n d ω * halfScaleMat n d p =
          halfScaleMat n d p * indepProjMatrix n d ω by
        rw [(halfScaleMat_mul_indepProj hp1 ω).1, (halfScaleMat_mul_indepProj hp1 ω).2],
      ← Matrix.mul_assoc, halfScaleMat_conj_left, Matrix.smul_mul, smul_smul]
    congr 1; ring
  rw [hpi_comm, smul_smul]
  have havail_card : (avail.card : ℝ) =
      (L₀.A.card.choose 2 : ℝ) - ((L₀.A ∩ L₀.B).card.choose 2 : ℝ) +
        (((L₀.V \ (L₀.A ∪ L₀.B)).card * (L₀.A ∩ L₀.B).card : ℕ) : ℝ) := by
    have hc1 : avail.card = (edgesInside L₀.A \ edgesInside L₀.B).card + L₀.abEdges.card :=
      Finset.card_union_of_disjoint hdisj_AB
    have hR : ((edgesInside L₀.A \ edgesInside L₀.B).card : ℝ) +
        ((L₀.A ∩ L₀.B).card.choose 2 : ℝ) = (L₀.A.card.choose 2 : ℝ) := by
      exact_mod_cast L₀.card_edgesInside_A_sdiff_B
    rw [hc1, L₀.card_abEdges, Nat.cast_add, Nat.mul_comm]; linarith
  have hexp_eq : (1 / (1 - p)) ^ avail.card *
        ((1 - p) ^ ((L₀.A.card.choose 2 : ℝ) / 2) *
          ((1 - p)⁻¹) ^ ((L₀.B.card.choose 2 : ℝ) / 2)) =
      AugRibbon.mFactor p L₀ := by
    rw [one_div, ← Real.rpow_natCast, havail_card,
      show (1 - p) ^ ((L₀.A.card.choose 2 : ℝ) / 2) =
          ((1 - p)⁻¹) ^ (-((L₀.A.card.choose 2 : ℝ) / 2)) by
        rw [Real.rpow_neg (inv_nonneg.mpr h1p.le), Real.inv_rpow h1p.le, inv_inv],
      ← Real.rpow_add (inv_pos.mpr h1p), ← Real.rpow_add (inv_pos.mpr h1p), AugRibbon.mFactor_eq]
    congr 1; ring
  ext I J
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Ribbon.subMatrix_apply,
    indepProjMatrix_eq_diagonal, AugRibbon.subMatrix_apply, augLeftOfMid,
      Multiset.map_zero,
    Multiset.prod_zero, mul_one]
  by_cases hIJ : I.1 = L₀.A ∧ J.1 = L₀.B
  · rw [ite_eq_left hIJ, ite_eq_left hIJ, hIJ.2]
    have hind : indSetIndicator avail ω * indSetIndicator (edgesInside L₀.B) ω =
        indSetIndicator (L₀.bdEdges ∪ L₀.abEdges) ω := by
      rw [indSetIndicator_union]
      congr 1; ext e
      simp only [avail, Ribbon.bdEdges_eq, Finset.mem_union, Finset.mem_sdiff]; tauto
    calc (1 / (1 - p)) ^ avail.card * indSetIndicator avail ω *
          (ribbonCoeff k p L₀ * (1 - p) ^ ((L₀.A.card.choose 2 : ℝ) / 2) *
            ((1 - p)⁻¹) ^ ((L₀.B.card.choose 2 : ℝ) / 2)) *
          (pBiasedCharMultiset p L₀.E ω * indSetIndicator (edgesInside L₀.B) ω)
        = ((1 / (1 - p)) ^ avail.card *
            ((1 - p) ^ ((L₀.A.card.choose 2 : ℝ) / 2) *
              ((1 - p)⁻¹) ^ ((L₀.B.card.choose 2 : ℝ) / 2))) *
          ribbonCoeff k p L₀ *
          (pBiasedCharMultiset p L₀.E ω *
            (indSetIndicator avail ω * indSetIndicator (edgesInside L₀.B) ω)) := by ring
      _ = _ := by rw [hexp_eq, hind]
  · simp [ite_eq_right hIJ]

/-- Transpose twin of `sum_left_fiber_eq_aug`. -/
theorem sum_left_fiber_transpose_eq_aug {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {L₀ : Ribbon n} (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) (ω : NonDiagEdge n → Bool) :
    ∑ L ∈ @Finset.filter _ (fun L ↦ L.midSkeleton = L₀) (Classical.decPred _)
        (validLeftRibbons n d D_V),
        halfScaleMat n d p * indepProjMatrix n d ω *
          (ribbonCoeff k p L • (L.subMatrix d p ω)ᵀ) * halfScaleMatInv n d p =
      ((AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω)ᵀ := by
  classical
  have h := congrArg Matrix.transpose (sum_left_fiber_eq_aug (d := d) (D_V := D_V) (k := k)
    hp0 hp1 hL₀ ω)
  rw [Matrix.transpose_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, halfScaleMat_transpose,
    halfScaleMatInv_transpose, indepProjMatrix_eq_diagonal, Matrix.diagonal_transpose,
      Matrix.mul_assoc]

/-- Sum of permissible augmented left ribbons (`L` in `psdness.tex:599`). -/
@[expose] noncomputable def augLeftSumMatrix (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ L₀ ∈ validLeftMidSkeletons n d D_V,
    (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω

/-- Sum formula for `augLeftSumMatrix`. -/
theorem augLeftSumMatrix_eq_sum (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augLeftSumMatrix n d D_V k p ω =
      ∑ L₀ ∈ validLeftMidSkeletons n d D_V,
        (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω := rfl

/-- **Left-ribbon grouping identity (`psdness.tex:599-600`)**:
`S_half⁻¹ * L_mat * π * S_half = augLeftSumMatrix`. -/
theorem halfScale_leftSumMatrix_mul_pi {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * leftSumMatrix n d D_V k p ω * indepProjMatrix n d ω *
        halfScaleMat n d p =
      augLeftSumMatrix n d D_V k p ω := by
  classical
  unfold augLeftSumMatrix; simp only [leftSumMatrix_eq]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have hmaps : ∀ L ∈ validLeftRibbons n d D_V, L.midSkeleton ∈ validLeftMidSkeletons n d D_V := by
    intro L hL
    obtain ⟨hLp, hLleft⟩ := Finset.mem_filter.mp hL
    obtain ⟨hprop, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hLp
    have hsk := L.midSkeleton_isMidSkeleton
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨hsk.1, hAd, hBd, hDV⟩,
        (Ribbon.isLeft_iff_midSkeleton hprop hLleft.2.2.1).mp hLleft⟩, hsk⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun L₀ hL₀ ↦ sum_left_fiber_eq_aug hp0 hp1 hL₀ ω

/-- `augLeftSumMatrix` is invariant under left and right multiplication by `π`. -/
theorem augLeftSumMatrix_mul_pi (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * augLeftSumMatrix n d D_V k p ω = augLeftSumMatrix n d D_V k p ω ∧
    augLeftSumMatrix n d D_V k p ω * indepProjMatrix n d ω = augLeftSumMatrix n d D_V k p ω := by
  classical
  unfold augLeftSumMatrix
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L₀ hL₀ ↦ ?_
    obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
    rw [Matrix.mul_smul,
      (AugRibbon.permissible_has_pi p (augLeftOfMid_isPermissible (Finset.mem_filter.mp hL₀v).2
        hL₀sk) ω).1]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun L₀ hL₀ ↦ ?_
    obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
    rw [Matrix.smul_mul,
      (AugRibbon.permissible_has_pi p (augLeftOfMid_isPermissible (Finset.mem_filter.mp hL₀v).2
        hL₀sk) ω).2]

/-! ### Permissible middle ribbons and middle-fiber grouping (`psdness.tex:555-616`) -/

/-- Permissible augmented middle ribbon obtained from a middle mid-skeleton `T₀` and a choice
`chosen` of one connecting edge `e_C ∈ crossEdges (T₀.A ∩ T₀.B) C` for each disconnected component
`C ∈ T₀.disconnComps`. -/
@[expose] noncomputable def augMiddleOfMid {n : ℕ} (T₀ : Ribbon n)
    (chosen : ∀ C : Finset (Fin n), C ∈ T₀.disconnComps → NonDiagEdge n)
    (hchosen : ∀ C (hC : C ∈ T₀.disconnComps), chosen C hC ∈ crossEdges (T₀.A ∩ T₀.B) C) :
    AugRibbon n := by
  classical
  let extraEdges : Finset (NonDiagEdge n) :=
    T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ chosen C hC
  have hextra_sub : extraEdges ⊆ T₀.abEdges := by
    intro e he
    obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp he
    rw [← T₀.abEdges_partition.2.2]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hchosen C hC⟩)
  have hab_sub_V : T₀.abEdges ⊆ edgesInside T₀.V :=
    T₀.edgesInside_V_partition.2.2.2 ▸ Finset.subset_union_right
  have hbd_sub_V : T₀.bdEdges ⊆ edgesInside T₀.V :=
    T₀.edgesInside_V_partition.2.2.2 ▸
      Finset.subset_union_right.trans Finset.subset_union_left
  exact
    { V := T₀.V
      A := T₀.A
      B := T₀.B
      E := (T₀.midEdges ∪ extraEdges).val
      F_miss := T₀.bdEdges ∪ crossEdges (T₀.A ∩ T₀.B) T₀.connFromOuter
      Q_quasi := T₀.disconnComps.attach.val.map fun ⟨C, hC⟩ ↦
        (crossEdges (T₀.A ∩ T₀.B) C).erase (chosen C hC)
      hA := T₀.hA
      hB := T₀.hB
      hE := fun _ he v hv ↦ by
        rcases Finset.mem_union.mp (Finset.mem_def.mpr he) with hM | hEx
        · exact T₀.hE _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hM).1) v hv
        · exact mem_edgesInside.mp (hab_sub_V (hextra_sub hEx)) v hv
      hF := fun e he v hv ↦ by
        rcases Finset.mem_union.mp he with hB | hC
        · exact mem_edgesInside.mp (hbd_sub_V hB) v hv
        · exact mem_edgesInside.mp (hab_sub_V
            (T₀.abEdges_partition.2.2 ▸ Finset.mem_union_left _ hC)) v hv
      hQ := fun S hS e he v hv ↦ by
        obtain ⟨⟨C, hC⟩, _, rfl⟩ := Multiset.mem_map.mp hS
        have heC : e ∈ crossEdges (T₀.A ∩ T₀.B) C := Finset.mem_of_mem_erase he
        exact mem_edgesInside.mp (hab_sub_V (T₀.abEdges_partition.2.2 ▸
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, heC⟩))) v hv }

/-- Vertex set of `augMiddleOfMid`. -/
@[simp]
theorem augMiddleOfMid_V {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).V = T₀.V := rfl

/-- Left boundary of `augMiddleOfMid`. -/
@[simp]
theorem augMiddleOfMid_A {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).A = T₀.A := rfl

/-- Right boundary of `augMiddleOfMid`. -/
@[simp]
theorem augMiddleOfMid_B {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).B = T₀.B := rfl

/-- Edge multiset of `augMiddleOfMid`. -/
theorem augMiddleOfMid_E {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).E =
      (T₀.midEdges ∪ T₀.disconnComps.attach.image fun ⟨C, hC⟩ ↦ chosen C hC).val := rfl

/-- Missing-edge set of `augMiddleOfMid`. -/
theorem augMiddleOfMid_F_miss {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).F_miss =
      T₀.bdEdges ∪ crossEdges (T₀.A ∩ T₀.B) T₀.connFromOuter := rfl

/-- Quasi-edge multiset of `augMiddleOfMid`. -/
theorem augMiddleOfMid_Q_quasi {n : ℕ} (T₀ : Ribbon n) (chosen hchosen) :
    (augMiddleOfMid T₀ chosen hchosen).Q_quasi =
      T₀.disconnComps.attach.val.map fun ⟨C, hC⟩ ↦
        (crossEdges (T₀.A ∩ T₀.B) C).erase (chosen C hC) := rfl

/-- Every `augMiddleOfMid` is permissible (`def:permissible-ribbon`). -/
theorem augMiddleOfMid_isPermissible {n : ℕ} (T₀ : Ribbon n) (hsk : T₀.IsMidSkeleton)
    (chosen : ∀ C : Finset (Fin n), C ∈ T₀.disconnComps → NonDiagEdge n)
    (hchosen : ∀ C (hC : C ∈ T₀.disconnComps), chosen C hC ∈ crossEdges (T₀.A ∩ T₀.B) C) :
    (augMiddleOfMid T₀ chosen hchosen).IsPermissible := by
  classical
  set R := augMiddleOfMid T₀ chosen hchosen
  have hdisj_part := T₀.abEdges_partition
  have hmid_eq : R.toRibbon.midEdges = T₀.midEdges := by
    ext e
    simp only [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq,
      AugRibbon.toRibbon_E, AugRibbon.toRibbon_A, AugRibbon.toRibbon_B, R, augMiddleOfMid,
      Multiset.mem_toFinset, Finset.mem_val, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hM | hEx, h1, h2, h3⟩
      · exact hM
      · obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hEx
        obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (hchosen C hC)
        exact (h3 u hue hu).elim
    · intro hM; exact ⟨Or.inl hM, hM.2⟩
  have hsk_eq : R.toRibbon.midSkeleton = T₀ := by
    ext x
    · rfl
    · simp only [Ribbon.midSkeleton_E,
      hmid_eq]
      rw [← hsk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsk.1)]
    · rfl
    · rfl
  have hdc_eq : R.toRibbon.disconnComps = T₀.disconnComps :=
    disconnComps_eq_of_midSkeleton hsk_eq hsk
  have hconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u := by
    change ∀ v ∈ R.toRibbon.V,
      ∃ u ∈ R.toRibbon.A ∪ R.toRibbon.B, R.toRibbon.simpleGraph.Reachable v u
    rw [Ribbon.connected_iff_disconnComps_hit]
    intro C hC
    have hCT₀ : C ∈ T₀.disconnComps := hdc_eq ▸ hC
    refine ⟨chosen C hCT₀, Finset.mem_inter.mpr ⟨?_, hchosen C hCT₀⟩⟩
    simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
      R, augMiddleOfMid, Multiset.mem_toFinset,
      Finset.mem_val, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    exact Or.inr ⟨C, hCT₀, rfl⟩
  refine ⟨hconn, Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_right.trans Finset.subset_union_left, ?_, ?_⟩
  · intro e heF heE
    simp only [R, augMiddleOfMid, Finset.mem_val, Finset.mem_union] at heF heE
    rcases heE with hM | hEx
    · have heAM : e ∈ T₀.allMidEdges := Finset.mem_filter.mpr
        ⟨mem_edgesInside.mpr fun v hv ↦ T₀.hE e (Multiset.mem_toFinset.mp
          (Finset.mem_filter.mp hM).1) v hv, (Finset.mem_filter.mp hM).2⟩
      rcases heF with hBd | hConn
      · exact Finset.disjoint_left.mp T₀.edgesInside_V_partition.1 heAM hBd
      · exact Finset.disjoint_left.mp T₀.edgesInside_V_partition.2.1 heAM
          (hdisj_part.2.2 ▸ Finset.mem_union_left _ hConn)
    · obtain ⟨⟨C, hC⟩, _, rfl⟩ := Finset.mem_image.mp hEx
      have heC := hchosen C hC
      rcases heF with hBd | hConn
      · exact Finset.disjoint_left.mp T₀.edgesInside_V_partition.2.2.1 hBd
          (hdisj_part.2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, heC⟩))
      · exact Finset.disjoint_left.mp hdisj_part.1 hConn
          (Finset.mem_biUnion.mpr ⟨C, hC, heC⟩)
  · intro S hS e heS heE
    simp only [R, augMiddleOfMid, Multiset.mem_map, Finset.mem_val, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_union] at hS heE
    obtain ⟨C, hC, rfl⟩ := hS
    have heC : e ∈ crossEdges (T₀.A ∩ T₀.B) C := Finset.mem_of_mem_erase heS
    have hne : e ≠ chosen C hC := Finset.ne_of_mem_erase heS
    rcases heE with hM | hEx
    · have heAM : e ∈ T₀.allMidEdges := Finset.mem_filter.mpr
        ⟨mem_edgesInside.mpr fun v hv ↦ T₀.hE e (Multiset.mem_toFinset.mp
          (Finset.mem_filter.mp hM).1) v hv, (Finset.mem_filter.mp hM).2⟩
      exact Finset.disjoint_left.mp T₀.edgesInside_V_partition.2.1 heAM
        (hdisj_part.2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, heC⟩))
    · obtain ⟨⟨C', hC'⟩, _, rfl⟩ := Finset.mem_image.mp hEx
      by_cases hEq : C = C'
      · subst hEq; exact hne rfl
      · exact Finset.disjoint_left.mp (hdisj_part.2.1 hC hC' hEq) heC (hchosen C' hC')

/-- Finite set of all permissible augmented middle ribbons derived from a fixed middle mid-skeleton
`T₀`. -/
@[expose] noncomputable def permMiddleOfMidSet {n : ℕ} (T₀ : Ribbon n) : Finset (AugRibbon n) :=
  @Finset.image _ _ (Classical.decEq _)
    (fun x : {f // f ∈ Fintype.piFinset fun C : {C // C ∈ T₀.disconnComps} ↦
        crossEdges (T₀.A ∩ T₀.B) C.1} ↦
      augMiddleOfMid T₀ (fun C hC ↦ x.1 ⟨C, hC⟩)
        (fun C hC ↦ Fintype.mem_piFinset.mp x.2 ⟨C, hC⟩))
    (Fintype.piFinset fun C : {C // C ∈ T₀.disconnComps} ↦
      crossEdges (T₀.A ∩ T₀.B) C.1).attach

/-- Image formula for `permMiddleOfMidSet`. -/
theorem permMiddleOfMidSet_eq {n : ℕ} (T₀ : Ribbon n) :
    permMiddleOfMidSet T₀ =
      @Finset.image _ _ (Classical.decEq _)
        (fun x : {f // f ∈ Fintype.piFinset fun C : {C // C ∈ T₀.disconnComps} ↦
            crossEdges (T₀.A ∩ T₀.B) C.1} ↦
          augMiddleOfMid T₀ (fun C hC ↦ x.1 ⟨C, hC⟩)
            (fun C hC ↦ Fintype.mem_piFinset.mp x.2 ⟨C, hC⟩))
        (Fintype.piFinset fun C : {C // C ∈ T₀.disconnComps} ↦
          crossEdges (T₀.A ∩ T₀.B) C.1).attach := rfl

/-- Membership characterization for `permMiddleOfMidSet`. -/
theorem mem_permMiddleOfMidSet {n : ℕ} {T₀ : Ribbon n} {R : AugRibbon n} :
    R ∈ permMiddleOfMidSet T₀ ↔
      ∃ (f : {C // C ∈ T₀.disconnComps} → NonDiagEdge n)
        (hf : ∀ C (hC : C ∈ T₀.disconnComps), f ⟨C, hC⟩ ∈ crossEdges (T₀.A ∩ T₀.B) C),
        augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩) hf = R := by
  unfold permMiddleOfMidSet
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨⟨f, hf⟩, _, rfl⟩
    exact ⟨f, fun C hC ↦ Fintype.mem_piFinset.mp hf ⟨C, hC⟩, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, Fintype.mem_piFinset.mpr fun C ↦ hf C.1 C.2⟩, Finset.mem_attach _ _, rfl⟩

/-- Every ribbon in `permMiddleOfMidSet T₀` is permissible whenever `T₀.IsMidSkeleton`. -/
theorem mem_permMiddleOfMidSet_isPermissible {n : ℕ} {T₀ : Ribbon n} (hsk : T₀.IsMidSkeleton)
    {R : AugRibbon n} (hR : R ∈ permMiddleOfMidSet T₀) : R.IsPermissible := by
  obtain ⟨f, hf, rfl⟩ := mem_permMiddleOfMidSet.mp hR
  exact augMiddleOfMid_isPermissible T₀ hsk _ _

/-- Finite set of all middle mid-skeletons (`T₀.IsMiddle`, `T₀.IsMidSkeleton`, `|A|, |B| ≤ d`,
`|V| ≤ D_V`). -/
@[expose] noncomputable def validMiddleMidSkeletons (n d D_V : ℕ) : Finset (Ribbon n) := by
  classical
  exact (properRibbonsLe n d D_V).filter fun T₀ ↦ T₀.IsMiddle ∧ T₀.IsMidSkeleton

/-- Membership characterization for `validMiddleMidSkeletons`. -/
theorem mem_validMiddleMidSkeletons {n d D_V : ℕ} {T₀ : Ribbon n} :
    T₀ ∈ validMiddleMidSkeletons n d D_V ↔
      T₀ ∈ properRibbonsLe n d D_V ∧ T₀.IsMiddle ∧ T₀.IsMidSkeleton := by
  classical simp [validMiddleMidSkeletons]

/-- **Middle-ribbon grouping identity** for any fixed middle mid-skeleton `T₀`: summing over all
valid middle ribbons `T` with `T.midSkeleton = T₀` yields the sum over `permMiddleOfMidSet T₀`. -/
theorem sum_middle_fiber_eq_aug {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {T₀ : Ribbon n} (hT₀ : T₀ ∈ validMiddleMidSkeletons n d D_V) (ω : NonDiagEdge n → Bool) :
    ∑ T ∈ @Finset.filter _ (fun T ↦ T.midSkeleton = T₀) (Classical.decPred _)
        (validMiddleRibbons n d D_V),
        halfScaleMatInv n d p * (ribbonCoeff k p T • T.subMatrix d p ω) *
          halfScaleMatInv n d p =
      ∑ R ∈ permMiddleOfMidSet T₀,
        (AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon) • R.subMatrix d p ω := by
  classical
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨hT₀p, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀
  obtain ⟨_, hAd, hBd, hDV⟩ := mem_properRibbonsLe.mp hT₀p
  let connE := crossEdges (T₀.A ∩ T₀.B) T₀.connFromOuter
  let compE : {C // C ∈ T₀.disconnComps} → Finset (NonDiagEdge n) :=
    fun C ↦ crossEdges (T₀.A ∩ T₀.B) C.1
  let allChoices := Fintype.piFinset fun C : {C // C ∈ T₀.disconnComps} ↦
    (compE C).powerset.erase ∅
  let allTriples := (T₀.bdEdges.powerset ×ˢ connE.powerset) ×ˢ allChoices
  have hpart := T₀.abEdges_partition
  have hVpart := T₀.edgesInside_V_partition
  have hmid_sub_all : T₀.midEdges ⊆ T₀.allMidEdges := fun e he ↦
    Finset.mem_filter.mpr ⟨mem_edgesInside.mpr fun v hv ↦ T₀.hE e (Multiset.mem_toFinset.mp
      (Finset.mem_filter.mp he).1) v hv, (Finset.mem_filter.mp he).2⟩
  let mkEdges : (Finset (NonDiagEdge n) × Finset (NonDiagEdge n)) ×
      (∀ C : {C // C ∈ T₀.disconnComps}, Finset (NonDiagEdge n)) → Finset (NonDiagEdge n) :=
    fun x ↦ T₀.midEdges ∪ x.1.1 ∪ x.1.2 ∪ Finset.univ.biUnion x.2
  have hdisj_parts : ∀ x ∈ allTriples,
      Disjoint T₀.midEdges x.1.1 ∧
      Disjoint (T₀.midEdges ∪ x.1.1) x.1.2 ∧
      Disjoint (T₀.midEdges ∪ x.1.1 ∪ x.1.2) (Finset.univ.biUnion x.2) ∧
      ((Finset.univ : Finset {C // C ∈ T₀.disconnComps}) :
        Set {C // C ∈ T₀.disconnComps}).PairwiseDisjoint x.2 := by
    intro ⟨⟨Hbd, Hc⟩, f⟩ hx
    obtain ⟨hx1, hxf⟩ := Finset.mem_product.mp hx
    obtain ⟨hxbd, hxc⟩ := Finset.mem_product.mp hx1
    have hbd_s : Hbd ⊆ T₀.bdEdges := Finset.mem_powerset.mp hxbd
    have hc_s : Hc ⊆ connE := Finset.mem_powerset.mp hxc
    have hf_s : ∀ C, f C ⊆ compE C := fun C ↦
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Fintype.mem_piFinset.mp hxf C))
    have hbi_sub : Finset.univ.biUnion f ⊆
        T₀.disconnComps.biUnion fun C ↦ crossEdges (T₀.A ∩ T₀.B) C := by
      intro e he
      obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨C.1, C.2, hf_s C heC⟩
    have hc_ab : connE ⊆ T₀.abEdges := hpart.2.2 ▸ Finset.subset_union_left
    have hbi_ab : Finset.univ.biUnion f ⊆ T₀.abEdges :=
      hbi_sub.trans (hpart.2.2 ▸ Finset.subset_union_right)
    refine ⟨hVpart.1.mono hmid_sub_all hbd_s,
      Finset.disjoint_union_left.mpr ⟨hVpart.2.1.mono hmid_sub_all (hc_s.trans hc_ab),
        hVpart.2.2.1.mono hbd_s (hc_s.trans hc_ab)⟩,
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hVpart.2.1.mono hmid_sub_all hbi_ab,
          hVpart.2.2.1.mono hbd_s hbi_ab⟩, hpart.1.mono hc_s hbi_sub⟩,
      fun C₁ _ C₂ _ hne ↦ (hpart.2.1 C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))).mono
        (hf_s C₁) (hf_s C₂)⟩
  have hbij : ∑ T ∈ (validMiddleRibbons n d D_V).filter (fun T ↦ T.midSkeleton = T₀),
        halfScaleMatInv n d p * (ribbonCoeff k p T • T.subMatrix d p ω) *
          halfScaleMatInv n d p =
      ∑ x ∈ allTriples,
        ((Real.sqrt (p / (1 - p))) ^ x.1.1.card * pBiasedCharSet p x.1.1 ω *
          ((Real.sqrt (p / (1 - p))) ^ x.1.2.card * pBiasedCharSet p x.1.2 ω) *
          ∏ C : {C // C ∈ T₀.disconnComps},
            ((Real.sqrt (p / (1 - p))) ^ (x.2 C).card * pBiasedCharSet p (x.2 C) ω)) •
          (halfScaleMatInv n d p * (ribbonCoeff k p T₀ • T₀.subMatrix d p ω) *
            halfScaleMatInv n d p) := by
    refine Finset.sum_bij
      (fun T _ ↦ ((T.edgeSupport ∩ T₀.bdEdges, T.edgeSupport ∩ connE),
        fun C : {C // C ∈ T₀.disconnComps} ↦ T.edgeSupport ∩ compE C)) ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTmidv, hTsk⟩ := Finset.mem_filter.mp hT
      have hTconn := (Finset.mem_filter.mp (Finset.mem_filter.mp hTmidv).1).2
      have hdc_eq : T.disconnComps = T₀.disconnComps :=
        disconnComps_eq_of_midSkeleton hTsk hT₀sk
      have hA_eq := midSkeleton_eq_A hTsk
      have hB_eq := midSkeleton_eq_B hTsk
      have hhit := (Ribbon.connected_iff_disconnComps_hit T).mp hTconn
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩, Fintype.mem_piFinset.mpr fun C ↦ ?_⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      have hne := hhit C.1 (hdc_eq.symm ▸ C.2)
      rw [hA_eq, hB_eq] at hne; exact hne.ne_empty
    · intro T₁ hT₁ T₂ hT₂ hEq
      obtain ⟨hT₁m, hT₁sk⟩ := Finset.mem_filter.mp hT₁
      obtain ⟨hT₂m, hT₂sk⟩ := Finset.mem_filter.mp hT₂
      have hV₁ := midSkeleton_eq_V hT₁sk
      have hV₂ := midSkeleton_eq_V hT₂sk
      have hA₁ := midSkeleton_eq_A hT₁sk
      have hA₂ := midSkeleton_eq_A hT₂sk
      have hB₁ := midSkeleton_eq_B hT₁sk
      have hB₂ := midSkeleton_eq_B hT₂sk
      have hM₁ : T₁.midEdges = T₀.midEdges := by
        have h := congrArg Ribbon.edgeSupport hT₁sk
        rw [hT₀sk.2] at h
        simpa [Ribbon.edgeSupport_eq] using h
      have hM₂ : T₂.midEdges = T₀.midEdges := by
        have h := congrArg Ribbon.edgeSupport hT₂sk
        rw [hT₀sk.2] at h
        simpa [Ribbon.edgeSupport_eq] using h
      have hEq1 : T₁.edgeSupport ∩ T₀.bdEdges = T₂.edgeSupport ∩ T₀.bdEdges :=
        congrArg (fun x ↦ x.1.1) hEq
      have hEq2 : T₁.edgeSupport ∩ connE = T₂.edgeSupport ∩ connE :=
        congrArg (fun x ↦ x.1.2) hEq
      have hEq3 : ∀ C : {C // C ∈ T₀.disconnComps},
          T₁.edgeSupport ∩ compE C = T₂.edgeSupport ∩ compE C :=
        fun C ↦ congrFun (congrArg Prod.snd hEq) C
      have hdecomp_E : ∀ (T : Ribbon n), T.V = T₀.V → T.A = T₀.A → T.B = T₀.B →
          T.midEdges = T₀.midEdges →
          T.edgeSupport = T₀.midEdges ∪ (T.edgeSupport ∩ T₀.bdEdges) ∪
            (T.edgeSupport ∩ connE) ∪
            Finset.univ.biUnion (fun C : {C // C ∈ T₀.disconnComps} ↦
              T.edgeSupport ∩ compE C) := by
        intro T hVT hAT hBT hMT
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Subtype.exists]
        constructor
        · intro he
          have heV : e ∈ edgesInside T₀.V := mem_edgesInside.mpr fun v hv ↦
            hVT ▸ T.hE e (Multiset.mem_toFinset.mp he) v hv
          rw [← hVpart.2.2.2] at heV
          rcases Finset.mem_union.mp heV with hMB | hAB
          · rcases Finset.mem_union.mp hMB with hM | hBd
            · have hf := (Finset.mem_filter.mp hM).2
              exact Or.inl (Or.inl (Or.inl (hMT ▸ Finset.mem_filter.mpr
                ⟨he, hAT.symm ▸ hf.1, hBT.symm ▸ hf.2.1, hAT.symm ▸ hBT.symm ▸ hf.2.2⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨he, hBd⟩))
          · rw [← hpart.2.2] at hAB
            rcases Finset.mem_union.mp hAB with hC | hbi
            · exact Or.inl (Or.inr ⟨he, hC⟩)
            · obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp hbi
              exact Or.inr ⟨C, hC, he, heC⟩
        · rintro (((hM | ⟨he, _⟩) | ⟨he, _⟩) | ⟨_, _, he, _⟩)
          · exact Finset.filter_subset _ _ (hMT.symm ▸ hM)
          · exact he
          · exact he
          · exact he
      have hEeq : T₁.edgeSupport = T₂.edgeSupport := by
        rw [hdecomp_E T₁ hV₁ hA₁ hB₁ hM₁, hdecomp_E T₂ hV₂ hA₂ hB₂ hM₂, hEq1, hEq2]
        congr 1; exact Finset.biUnion_congr rfl fun C _ ↦ hEq3 C
      have hp₁ := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT₁m).1).1).1
      have hp₂ := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT₂m).1).1).1
      ext x
      · simp [hV₁, hV₂]
      · have hE₁ : T₁.E = T₁.edgeSupport.val := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hp₁)]
        have hE₂ : T₂.E = T₂.edgeSupport.val := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hp₂)]
        rw [hE₁, hE₂, hEeq]
      · simp [hA₁, hA₂]
      · simp [hB₁, hB₂]
    · intro x hx
      obtain ⟨hx1, hxf⟩ := Finset.mem_product.mp hx
      obtain ⟨hxbd, hxc⟩ := Finset.mem_product.mp hx1
      have hbd_s : x.1.1 ⊆ T₀.bdEdges := Finset.mem_powerset.mp hxbd
      have hc_s : x.1.2 ⊆ connE := Finset.mem_powerset.mp hxc
      have hf_s : ∀ C, x.2 C ⊆ compE C := fun C ↦
        Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Fintype.mem_piFinset.mp hxf C))
      have hEsub : mkEdges x ⊆ edgesInside T₀.V := by
        rw [← hVpart.2.2.2]
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset
          (hmid_sub_all.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (hbd_s.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
          ((hc_s.trans (hpart.2.2 ▸ Finset.subset_union_left)).trans Finset.subset_union_right)) ?_
        intro e he
        obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_union_right _ (hpart.2.2 ▸ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C.1, C.2, hf_s C heC⟩))
      let T : Ribbon n :=
        { V := T₀.V, E := (mkEdges x).val, A := T₀.A, B := T₀.B, hA := T₀.hA, hB := T₀.hB,
          hE := fun _ he v hv ↦ mem_edgesInside.mp (hEsub (Finset.mem_def.mpr he)) v hv }
      have hTprop : T.IsProper := Ribbon.isProper_iff.mpr (mkEdges x).nodup
      have hTEsupp : T.edgeSupport = mkEdges x := by ext e; simp [T, Ribbon.edgeSupport_eq]
      have hTmid : T.midEdges = T₀.midEdges := by
        ext e
        rw [Ribbon.midEdges_eq, Finset.mem_filter, hTEsupp]
        simp only [mkEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨((hM | hBd) | hC) | ⟨C, hC, heC⟩, h1, h2, h3⟩
          · exact hM
          · exfalso
            rcases Finset.mem_union.mp (hbd_s hBd) with hA | hB
            · exact h1 (mem_edgesInside.mp hA)
            · exact h2 (mem_edgesInside.mp hB)
          · exfalso; obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (hc_s hC); exact h3 u hue hu
          · exfalso
            obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (hf_s ⟨C, hC⟩ heC); exact h3 u hue hu
        · intro hM; exact ⟨Or.inl (Or.inl (Or.inl hM)), (Finset.mem_filter.mp hM).2⟩
      have hTsk : T.midSkeleton = T₀ := by
        ext y
        · rfl
        · simp only [Ribbon.midSkeleton_E,
          hTmid]
          rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)]
        · rfl
        · rfl
      have hTmiddle : T.IsMiddle := (Ribbon.isMiddle_iff_midSkeleton T).mpr (hTsk.symm ▸ hT₀mid)
      have hTconn : ∀ v ∈ T.V, ∃ u ∈ T.A ∪ T.B, T.simpleGraph.Reachable v u := by
        rw [Ribbon.connected_iff_disconnComps_hit]
        intro C hC
        have hCT₀ : C ∈ T₀.disconnComps :=
          (disconnComps_eq_of_midSkeleton hTsk hT₀sk).symm ▸ hC
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
          (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hxf ⟨C, hCT₀⟩)).1
        refine ⟨e, Finset.mem_inter.mpr ⟨?_, hf_s ⟨C, hCT₀⟩ he⟩⟩
        rw [hTEsupp]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, hCT₀⟩, Finset.mem_univ _, he⟩)
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_properRibbonsLe.mpr ⟨hTprop, hAd, hBd, hDV⟩, hTconn⟩, hTmiddle⟩, hTsk⟩, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun C ↦ ?_)
      · ext e; rw [hTEsupp]; simp only [Finset.mem_inter, mkEdges, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨((hM | hB) | hC) | ⟨C', heC'⟩, heBd⟩
          · exact (Finset.disjoint_left.mp hVpart.1 (hmid_sub_all hM) heBd).elim
          · exact hB
          · exact (Finset.disjoint_left.mp hVpart.2.2.1 heBd
              (hpart.2.2 ▸ Finset.mem_union_left _ (hc_s hC))).elim
          · exact (Finset.disjoint_left.mp hVpart.2.2.1 heBd
              (hpart.2.2 ▸ Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨C'.1, C'.2, hf_s C' heC'⟩))).elim
        · intro he; exact ⟨Or.inl (Or.inl (Or.inr he)), hbd_s he⟩
      · ext e; rw [hTEsupp]; simp only [Finset.mem_inter, mkEdges, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨((hM | hB) | hC) | ⟨C', heC'⟩, heConn⟩
          · exact (Finset.disjoint_left.mp hVpart.2.1 (hmid_sub_all hM)
              (hpart.2.2 ▸ Finset.mem_union_left _ heConn)).elim
          · exact (Finset.disjoint_left.mp hVpart.2.2.1 (hbd_s hB)
              (hpart.2.2 ▸ Finset.mem_union_left _ heConn)).elim
          · exact hC
          · exact (Finset.disjoint_left.mp hpart.1 heConn
              (Finset.mem_biUnion.mpr ⟨C'.1, C'.2, hf_s C' heC'⟩)).elim
        · intro he; exact ⟨Or.inl (Or.inr he), hc_s he⟩
      · ext e; rw [hTEsupp]; simp only [Finset.mem_inter, mkEdges, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨((hM | hB) | hC) | ⟨C', heC'⟩, heC⟩
          · exact (Finset.disjoint_left.mp hVpart.2.1 (hmid_sub_all hM)
              (hpart.2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C.1, C.2, heC⟩))).elim
          · exact (Finset.disjoint_left.mp hVpart.2.2.1 (hbd_s hB)
              (hpart.2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C.1, C.2, heC⟩))).elim
          · exact (Finset.disjoint_left.mp hpart.1 (hc_s hC)
              (Finset.mem_biUnion.mpr ⟨C.1, C.2, heC⟩)).elim
          · by_cases hEq : C = C'
            · rwa [hEq]
            · exact (Finset.disjoint_left.mp (hpart.2.1 C.2 C'.2 (fun h ↦ hEq (Subtype.ext h)))
                heC (hf_s C' heC')).elim
        · intro he; exact ⟨Or.inr ⟨C, he⟩, hf_s C he⟩
    · intro T hT
      obtain ⟨hTmv, hTsk⟩ := Finset.mem_filter.mp hT
      have hTp := (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hTmv).1).1).1
      have hV := midSkeleton_eq_V hTsk
      have hA := midSkeleton_eq_A hTsk
      have hB := midSkeleton_eq_B hTsk
      have hMT : T.midEdges = T₀.midEdges := by
        have h := congrArg Ribbon.edgeSupport hTsk; rw [hT₀sk.2] at h
        simpa [Ribbon.edgeSupport_eq] using h
      let x := ((T.edgeSupport ∩ T₀.bdEdges, T.edgeSupport ∩ connE),
        fun C : {C // C ∈ T₀.disconnComps} ↦ T.edgeSupport ∩ compE C)
      have hx_mem : x ∈ allTriples := by
        have hTconn := (Finset.mem_filter.mp (Finset.mem_filter.mp hTmv).1).2
        have hdc_eq : T.disconnComps = T₀.disconnComps :=
          disconnComps_eq_of_midSkeleton hTsk hT₀sk
        refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
           Finset.mem_powerset.mpr Finset.inter_subset_right⟩, Fintype.mem_piFinset.mpr fun C ↦ ?_⟩
        have hne := (Ribbon.connected_iff_disconnComps_hit T).mp hTconn C.1 (hdc_eq.symm ▸ C.2)
        rw [hA, hB] at hne
        exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      obtain ⟨hd1, hd2, hd3, hd4⟩ := hdisj_parts x hx_mem
      have hEsupp : T.edgeSupport = mkEdges x := by
        ext e; simp only [mkEdges, x, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · intro he
          have heV : e ∈ edgesInside T₀.V := mem_edgesInside.mpr fun v hv ↦
            hV ▸ T.hE e (Multiset.mem_toFinset.mp he) v hv
          rw [← hVpart.2.2.2] at heV
          rcases Finset.mem_union.mp heV with hMB | hAB
          · rcases Finset.mem_union.mp hMB with hM | hBd
            · have hf := (Finset.mem_filter.mp hM).2
              exact Or.inl (Or.inl (Or.inl (hMT ▸ Finset.mem_filter.mpr
                ⟨he, hA.symm ▸ hf.1, hB.symm ▸ hf.2.1, hA.symm ▸ hB.symm ▸ hf.2.2⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨he, hBd⟩))
          · rw [← hpart.2.2] at hAB
            rcases Finset.mem_union.mp hAB with hC | hbi
            · exact Or.inl (Or.inr ⟨he, hC⟩)
            · obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.mp hbi
              exact Or.inr ⟨C, hC, he, heC⟩
        · rintro (((hM | ⟨he, _⟩) | ⟨he, _⟩) | ⟨_, _, he, _⟩)
          · exact Finset.filter_subset _ _ (hMT.symm ▸ hM)
          · exact he
          · exact he
          · exact he
      have hEcard : T.E.card =
          T₀.E.card + x.1.1.card + x.1.2.card + ∑ C, (x.2 C).card := by
        have h1 : T.E.card = T.edgeSupport.card := by
          rw [Ribbon.edgeSupport_eq, Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hTp)]
        have h2 : T₀.E.card = T₀.midEdges.card := by
          rw [← hT₀sk.2, Ribbon.edgeSupport_eq,
            Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hT₀sk.1)]
        rw [h1, h2, hEsupp]
        dsimp only [mkEdges]
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, Finset.card_biUnion hd4]
      have hchar_bi : pBiasedCharSet p (Finset.univ.biUnion x.2) ω =
          ∏ C, pBiasedCharSet p (x.2 C) ω := by
        rw [pBiasedCharSet_eq_prod, Finset.prod_biUnion hd4]
        exact Finset.prod_congr rfl fun C _ ↦ (pBiasedCharSet_eq_prod _ _ _).symm
      have hcoeff : ribbonCoeff k p T =
          (Real.sqrt (p / (1 - p))) ^ x.1.1.card * (Real.sqrt (p / (1 - p))) ^ x.1.2.card *
            (∏ C, (Real.sqrt (p / (1 - p))) ^ (x.2 C).card) * ribbonCoeff k p T₀ := by
        simp only [ribbonCoeff_eq, hV, hA, hB, hEcard, pow_add, Finset.prod_pow_eq_pow_sum]; ring
      have hmat : T.subMatrix d p ω =
          (pBiasedCharSet p x.1.1 ω * pBiasedCharSet p x.1.2 ω *
            ∏ C, pBiasedCharSet p (x.2 C) ω) • T₀.subMatrix d p ω := by
        ext I J
        simp only [Ribbon.subMatrix_apply, Matrix.smul_apply, smul_eq_mul, hA, hB]
        by_cases hIJ : I.1 = T₀.A ∧ J.1 = T₀.B
        · rw [ite_eq_left hIJ, ite_eq_left hIJ]
          have hE1 : T.E = T.edgeSupport.val := by
            rw [Ribbon.edgeSupport_eq, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hTp)]
          have hE0 : T₀.E = T₀.midEdges.val := by
            rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)]
          rw [hE1, hE0, pBiasedCharMultiset_coe, pBiasedCharMultiset_coe, hEsupp]
          dsimp only [mkEdges]
          rw [pBiasedCharSet_union_of_disjoint p hd3, pBiasedCharSet_union_of_disjoint p hd2,
            pBiasedCharSet_union_of_disjoint p hd1, hchar_bi]
          ring
        · rw [ite_eq_right hIJ, ite_eq_right hIJ, mul_zero]
      rw [hcoeff, hmat, smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, Finset.prod_mul_distrib]
      congr 1; ring
  rw [hbij, ← Finset.sum_smul]
  have hscalar : ∑ x ∈ allTriples,
        ((Real.sqrt (p / (1 - p))) ^ x.1.1.card * pBiasedCharSet p x.1.1 ω *
          ((Real.sqrt (p / (1 - p))) ^ x.1.2.card * pBiasedCharSet p x.1.2 ω) *
          ∏ C : {C // C ∈ T₀.disconnComps},
            ((Real.sqrt (p / (1 - p))) ^ (x.2 C).card * pBiasedCharSet p (x.2 C) ω)) =
      ((1 / (1 - p)) ^ T₀.bdEdges.card * indSetIndicator T₀.bdEdges ω) *
        ((1 / (1 - p)) ^ connE.card * indSetIndicator connE ω) *
        ∏ C : {C // C ∈ T₀.disconnComps},
          ((1 / (1 - p)) ^ (compE C).card *
            ∑ e ∈ compE C, Real.sqrt (p / (1 - p)) * pBiasedChar p (ω e) *
              quasiIndicator p ((compE C).erase e) ω) := by
    simp only [allTriples, allChoices, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_powerset_pBiasedCharSet hp0 hp1 T₀.bdEdges ω,
      sum_powerset_pBiasedCharSet hp0 hp1 connE ω]
    congr 1
    rw [← Finset.prod_univ_sum
      (f := fun _ s ↦ Real.sqrt (p / (1 - p)) ^ s.card * pBiasedCharSet p s ω)]
    exact Finset.prod_congr rfl fun C _ ↦
      sum_nonempty_pBiasedCharSet_eq_quasiIndicator hp0 hp1 (compE C) ω
  rw [hscalar, Finset.prod_mul_distrib, Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_smul]
  have hcomp_card_sum : connE.card + ∑ C : {C // C ∈ T₀.disconnComps}, (compE C).card =
      T₀.abEdges.card := by
    have hbi_card : (T₀.disconnComps.biUnion fun C ↦ crossEdges (T₀.A ∩ T₀.B) C).card =
        ∑ C : {C // C ∈ T₀.disconnComps}, (compE C).card := by
      rw [Finset.card_biUnion hpart.2.1, ← Finset.sum_attach]; rfl
    rw [← hbi_card, ← Finset.card_union_of_disjoint hpart.1, hpart.2.2]
  have h1p_combine : (1 / (1 - p)) ^ T₀.bdEdges.card * (1 / (1 - p)) ^ connE.card *
        (∏ C : {C // C ∈ T₀.disconnComps}, (1 / (1 - p)) ^ (compE C).card) *
        ((1 - p) ^ ((T₀.A.card.choose 2 : ℝ) / 2) * (1 - p) ^ ((T₀.B.card.choose 2 : ℝ) / 2)) =
      AugRibbon.mFactor p T₀ := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add, add_assoc, hcomp_card_sum, one_div,
      ← Real.rpow_natCast,
      show (1 - p) ^ ((T₀.A.card.choose 2 : ℝ) / 2) =
          ((1 - p)⁻¹) ^ (-((T₀.A.card.choose 2 : ℝ) / 2)) by
        rw [Real.rpow_neg (inv_nonneg.mpr h1p.le), Real.inv_rpow h1p.le, inv_inv],
      show (1 - p) ^ ((T₀.B.card.choose 2 : ℝ) / 2) =
          ((1 - p)⁻¹) ^ (-((T₀.B.card.choose 2 : ℝ) / 2)) by
        rw [Real.rpow_neg (inv_nonneg.mpr h1p.le), Real.inv_rpow h1p.le, inv_inv],
      ← Real.rpow_add (inv_pos.mpr h1p), ← Real.rpow_add (inv_pos.mpr h1p), AugRibbon.mFactor_eq]
    congr 1
    have hbdR : (T₀.bdEdges.card : ℝ) + ((T₀.A ∩ T₀.B).card.choose 2 : ℝ) =
        (T₀.A.card.choose 2 : ℝ) + (T₀.B.card.choose 2 : ℝ) := by exact_mod_cast T₀.card_bdEdges
    have habR : (T₀.abEdges.card : ℝ) =
        (((T₀.V \ (T₀.A ∪ T₀.B)).card * (T₀.A ∩ T₀.B).card : ℕ) : ℝ) := by
      rw [T₀.card_abEdges, Nat.mul_comm]
    rw [Nat.cast_add, habR]; linarith
  have huniq_e : ∀ (f : ∀ C : {C // C ∈ T₀.disconnComps}, NonDiagEdge n)
      (hf : f ∈ Fintype.piFinset compE) (C : {C // C ∈ T₀.disconnComps})
      (e : NonDiagEdge n),
      e ∈ compE C → e ∈ (augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩)
        (fun C hC ↦ Fintype.mem_piFinset.mp hf ⟨C, hC⟩)).E → e = f C := by
    intro f hf C e heC heE
    simp only [augMiddleOfMid, Finset.mem_val, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at heE
    rcases heE with hM | ⟨C', hC', rfl⟩
    · exact (Finset.disjoint_left.mp hVpart.2.1 (hmid_sub_all hM)
        (hpart.2.2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C.1, C.2, heC⟩))).elim
    · by_cases hEqC : C.1 = C'
      · rw [show C = ⟨C', hC'⟩ from Subtype.ext hEqC]
      · exact (Finset.disjoint_left.mp (hpart.2.1 C.2 hC' hEqC) heC
          (Fintype.mem_piFinset.mp hf ⟨C', hC'⟩)).elim
  unfold permMiddleOfMidSet
  symm
  refine Finset.sum_bij (fun R hR ↦ fun C ↦ Classical.choose (show ∃ e ∈ compE C, e ∈ R.E by
    obtain ⟨⟨f, hf⟩, _, hEq⟩ := Finset.mem_image.mp hR
    refine ⟨f C, Fintype.mem_piFinset.mp hf C, ?_⟩
    rw [← hEq]; simp only [augMiddleOfMid, Finset.mem_val, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩))) ?_ ?_ ?_ ?_
  · intro R hR
    exact Fintype.mem_piFinset.mpr fun C ↦ (Classical.choose_spec (show ∃ e ∈ compE C, e ∈ R.E by
      obtain ⟨⟨f, hf⟩, _, hEq⟩ := Finset.mem_image.mp hR
      refine ⟨f C, Fintype.mem_piFinset.mp hf C, ?_⟩
      rw [← hEq]; simp only [augMiddleOfMid, Finset.mem_val, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩))).1
  · intro R₁ hR₁ R₂ hR₂ hEq
    obtain ⟨⟨f₁, hf₁⟩, _, rfl⟩ := Finset.mem_image.mp hR₁
    obtain ⟨⟨f₂, hf₂⟩, _, rfl⟩ := Finset.mem_image.mp hR₂
    have hf_eq : f₁ = f₂ := funext fun C ↦ by
      have h1 := Classical.choose_spec (show ∃ e ∈ compE C,
        e ∈ (augMiddleOfMid T₀ (fun C hC ↦ f₁ ⟨C, hC⟩)
          (fun C hC ↦ Fintype.mem_piFinset.mp hf₁ ⟨C, hC⟩)).E from
        ⟨f₁ C, Fintype.mem_piFinset.mp hf₁ C, by
          simp only [augMiddleOfMid, Finset.mem_val, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩)⟩)
      have h2 := Classical.choose_spec (show ∃ e ∈ compE C,
        e ∈ (augMiddleOfMid T₀ (fun C hC ↦ f₂ ⟨C, hC⟩)
          (fun C hC ↦ Fintype.mem_piFinset.mp hf₂ ⟨C, hC⟩)).E from
        ⟨f₂ C, Fintype.mem_piFinset.mp hf₂ C, by
          simp only [augMiddleOfMid, Finset.mem_val, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩)⟩)
      rw [← huniq_e f₁ hf₁ C _ h1.1 h1.2, congrFun hEq C, huniq_e f₂ hf₂ C _ h2.1 h2.2]
    subst hf_eq; rfl
  · intro f hf
    let R := augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩)
      (fun C hC ↦ Fintype.mem_piFinset.mp hf ⟨C, hC⟩)
    refine ⟨R, Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩, funext fun C ↦ ?_⟩
    have hsp := Classical.choose_spec (show ∃ e ∈ compE C, e ∈ R.E from
      ⟨f C, Fintype.mem_piFinset.mp hf C, by
        simp only [R, augMiddleOfMid, Finset.mem_val, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩)⟩)
    exact huniq_e f hf C _ hsp.1 hsp.2
  · intro R hR
    obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hR
    set R := augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩)
      (fun C hC ↦ Fintype.mem_piFinset.mp hf ⟨C, hC⟩)
    have hch_eq : (fun C : {C // C ∈ T₀.disconnComps} ↦
        Classical.choose (show ∃ e ∈ compE C, e ∈ R.E from
          ⟨f C, Fintype.mem_piFinset.mp hf C, by
            simp only [R, augMiddleOfMid, Finset.mem_val, Finset.mem_union]
            exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩)⟩)) = f :=
      funext fun C ↦ by
        have hsp := Classical.choose_spec (show ∃ e ∈ compE C, e ∈ R.E from
          ⟨f C, Fintype.mem_piFinset.mp hf C, by
            simp only [R, augMiddleOfMid, Finset.mem_val, Finset.mem_union]
            exact Or.inr (Finset.mem_image.mpr ⟨C, Finset.mem_attach _ C, rfl⟩)⟩)
        exact huniq_e f hf C _ hsp.1 hsp.2
    rw [hch_eq]
    have hf_inj : Function.Injective f := fun C₁ C₂ hEq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.2.1 C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h)))
        (Fintype.mem_piFinset.mp hf C₁) (hEq ▸ Fintype.mem_piFinset.mp hf C₂)
    let extraE : Finset (NonDiagEdge n) := T₀.disconnComps.attach.image f
    have hdisj_M_ex : Disjoint T₀.midEdges extraE := by
      rw [Finset.disjoint_left]; intro e heM heEx
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp heEx
      exact Finset.disjoint_left.mp hVpart.2.1 (hmid_sub_all heM)
        (hpart.2.2 ▸ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C.1, C.2, Fintype.mem_piFinset.mp hf C⟩))
    have hEcard : R.toRibbon.E.card = T₀.E.card + T₀.disconnComps.card := by
      have h0 : T₀.E.card = T₀.midEdges.card := by
        rw [← hT₀sk.2, Ribbon.edgeSupport_eq,
          Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hT₀sk.1)]
      have hex_c : extraE.card = T₀.disconnComps.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
      change (T₀.midEdges ∪ extraE).card = T₀.E.card + T₀.disconnComps.card
      rw [Finset.card_union_of_disjoint hdisj_M_ex, h0, hex_c]
    have hcoeff_R : ribbonCoeff k p R.toRibbon =
        (Real.sqrt (p / (1 - p))) ^ T₀.disconnComps.card * ribbonCoeff k p T₀ := by
      simp only [ribbonCoeff_eq, hEcard, pow_add]; simp only [AugRibbon.toRibbon_V,
        AugRibbon.toRibbon_A, AugRibbon.toRibbon_B, R, augMiddleOfMid]
      ring
    have hm_R : AugRibbon.mFactor p R.toRibbon = AugRibbon.mFactor p T₀ := rfl
    have hchar_R : pBiasedCharMultiset p R.E ω =
        pBiasedCharMultiset p T₀.E ω *
          ∏ C : {C // C ∈ T₀.disconnComps}, pBiasedChar p (ω (f C)) := by
      have hE0 : T₀.E = T₀.midEdges.val := by
        rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)]
      have hRE : R.E = (T₀.midEdges ∪ extraE).val := rfl
      rw [hRE, pBiasedCharMultiset_coe, pBiasedCharSet_union_of_disjoint p hdisj_M_ex,
        ← pBiasedCharMultiset_coe, ← hE0, pBiasedCharSet_eq_prod]
      congr 1
      exact Finset.prod_image fun a _ b _ h ↦ hf_inj h
    have hQ_R : (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod =
        ∏ C : {C // C ∈ T₀.disconnComps}, quasiIndicator p ((compE C).erase (f C)) ω := by
      change ((T₀.disconnComps.attach.val.map fun C ↦ (compE C).erase (f C)).map
        fun S ↦ quasiIndicator p S ω).prod = _
      rw [Multiset.map_map]
      rfl
    have hF_R : indSetIndicator R.F_miss ω =
        indSetIndicator T₀.bdEdges ω * indSetIndicator connE ω :=
      (indSetIndicator_union T₀.bdEdges connE ω).symm
    have hprod_split :
        ∏ C : {C // C ∈ T₀.disconnComps},
          (Real.sqrt (p / (1 - p)) * pBiasedChar p (ω (f C)) *
            quasiIndicator p ((compE C).erase (f C)) ω) =
        (Real.sqrt (p / (1 - p))) ^ T₀.disconnComps.card *
          (∏ C : {C // C ∈ T₀.disconnComps}, pBiasedChar p (ω (f C))) *
          (∏ C : {C // C ∈ T₀.disconnComps}, quasiIndicator p ((compE C).erase (f C)) ω) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
    dsimp only
    rw [hm_R, hcoeff_R, Matrix.mul_smul, Matrix.smul_mul, halfScaleMatInv_conj_both,
      smul_smul, smul_smul, hprod_split]
    ext I J
    simp only [Matrix.smul_apply, smul_eq_mul, AugRibbon.subMatrix_apply,
      Ribbon.subMatrix_apply]
    have hRA : R.A = T₀.A := rfl
    have hRB : R.B = T₀.B := rfl
    rw [hRA, hRB]
    by_cases hIJ : I.1 = T₀.A ∧ J.1 = T₀.B
    · rw [ite_eq_left hIJ, ite_eq_left hIJ, hchar_R, hF_R, hQ_R, ← h1p_combine]
      ring
    · simp [ite_eq_right hIJ]

/-- Mid-skeleton map on middle-intersection chains. -/
@[expose]
def chainMidSkeleton {n : ℕ} (pairs : List (Ribbon n × Ribbon n)) (T : Ribbon n) :
    List (Ribbon n × Ribbon n) × Ribbon n :=
  (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton), T.midSkeleton)

/-- Formula for `chainMidSkeleton`. -/
theorem chainMidSkeleton_eq {n : ℕ} (pairs : List (Ribbon n × Ribbon n)) (T : Ribbon n) :
    chainMidSkeleton pairs T =
      (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton), T.midSkeleton) := rfl

/-- `chainRibbon` vertex/boundary sets are invariant under replacing every piece by its
mid-skeleton. -/
theorem chainRibbon_midSkeleton_VAB {n : ℕ} (pairs : List (Ribbon n × Ribbon n)) (T : Ribbon n) :
    (chainRibbon (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)) T.midSkeleton).V =
      (chainRibbon pairs T).V ∧
    (chainRibbon (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)) T.midSkeleton).A =
      (chainRibbon pairs T).A ∧
    (chainRibbon (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)) T.midSkeleton).B =
      (chainRibbon pairs T).B := by
  induction pairs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p rest ih =>
    simp only [List.map_cons, chainRibbon_cons_V,
      chainRibbon_cons_A, chainRibbon_cons_B, ih.1]
    exact ⟨rfl, rfl, rfl⟩

/-- `properVertsWith` is invariant under replacing every piece by its mid-skeleton. -/
theorem properVertsWith_map_midSkeleton {n : ℕ} (L : Ribbon n) (Gs : List (Ribbon n)) :
    properVertsWith L.midSkeleton (Gs.map Ribbon.midSkeleton) = properVertsWith L Gs := by
  induction Gs generalizing L with
  | nil => rfl
  | cons G rest ih =>
    simp only [List.map_cons, properVertsWith_cons, ih]; rfl

/-- `properVertsList` is invariant under replacing every piece by its mid-skeleton. -/
theorem properVertsList_map_midSkeleton {n : ℕ} (Gs : List (Ribbon n)) :
    properVertsList (Gs.map Ribbon.midSkeleton) = properVertsList Gs := by
  cases Gs with
  | nil => rfl
  | cons G rest =>
    simp only [List.map_cons, properVertsList_cons,
      properVertsWith_map_midSkeleton]

end Papers.arxiv_2111_09250
