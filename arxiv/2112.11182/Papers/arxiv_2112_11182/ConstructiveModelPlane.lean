module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11182.ConstructiveModel

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Soundness Model: Perpendicularity, Continuity Axioms, and Witnesses

This module completes the constructive Euclidean plane soundness proof on
`ConstructiveReal × ConstructiveReal` (`main.tex`, Section 6), establishing `U11`–`U13`,
continuity and construction axioms `C1`–`C5`, `instance constructiveRealPlaneModel`, and
constructive non-vacuity witnesses `cr_steiner_lehmus_witness` and
`cr_steiner_lehmus_conclusion_nontrivial`.
-/

public section

namespace Papers.arxiv_2112_11182

theorem cr_axU11 (a b c x y : ConstructiveReal × ConstructiveReal)
    (ha : @segCong _ constructiveRealGeoSpace a x a y)
    (hb : @segCong _ constructiveRealGeoSpace b x b y)
    (hc : @segCong _ constructiveRealGeoSpace c x c y)
    (hxy : @ptApart _ constructiveRealGeoSpace x y) :
    @col _ constructiveRealGeoSpace a b c := by
  rw [cr_col_iff]
  have ha2 : crEquiv (crDistSq a x) (crDistSq a y) := (cr_segCong_iff_sq a x a y).1 ha
  have hb2 : crEquiv (crDistSq b x) (crDistSq b y) := (cr_segCong_iff_sq b x b y).1 hb
  have hc2 : crEquiv (crDistSq c x) (crDistSq c y) := (cr_segCong_iff_sq c x c y).1 hc
  have hxy2 : crGt (crDistSq x y) crZero := (cr_ptApart_iff_sq x y).1 hxy
  have hdot1 : crEquiv (crDot (crVecSub x y) (crVecSub b a)) crZero := by
    have hid : crEquiv (crMul (crOfRat 2) (crDot (crVecSub x y) (crVecSub b a)))
        (crSub (crSub (crDistSq b y) (crDistSq b x)) (crSub (crDistSq a y) (crDistSq a x))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.const 2) (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                               (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5)))))
        (.sub
          (.sub
            (.add (.mul (.sub (.var 6) (.var 2)) (.sub (.var 6) (.var 2)))
                  (.mul (.sub (.var 7) (.var 3)) (.sub (.var 7) (.var 3))))
            (.add (.mul (.sub (.var 6) (.var 0)) (.sub (.var 6) (.var 0)))
                  (.mul (.sub (.var 7) (.var 1)) (.sub (.var 7) (.var 1)))))
          (.sub
            (.add (.mul (.sub (.var 4) (.var 2)) (.sub (.var 4) (.var 2)))
                  (.mul (.sub (.var 5) (.var 3)) (.sub (.var 5) (.var 3))))
            (.add (.mul (.sub (.var 4) (.var 0)) (.sub (.var 4) (.var 0)))
                  (.mul (.sub (.var 5) (.var 1)) (.sub (.var 5) (.var 1))))))
        ![x.1, x.2, y.1, y.2, a.1, a.2, b.1, b.2] fun v ↦ by simp; ring
    have h0 : crEquiv (crSub (crSub (crDistSq b y) (crDistSq b x))
        (crSub (crDistSq a y) (crDistSq a x))) crZero :=
      (((hb2.symm.crSub (crEquiv_refl _)).trans (crSub_self _)).crSub
        ((ha2.symm.crSub (crEquiv_refl _)).trans (crSub_self _))).trans (crSub_self _)
    exact crEquiv_zero_of_mul_eq_zero (crGt_ofRat_pos (by norm_num)) (hid.trans h0)
  have hdot2 : crEquiv (crDot (crVecSub x y) (crVecSub c a)) crZero := by
    have hid : crEquiv (crMul (crOfRat 2) (crDot (crVecSub x y) (crVecSub c a)))
        (crSub (crSub (crDistSq c y) (crDistSq c x)) (crSub (crDistSq a y) (crDistSq a x))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.const 2) (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                               (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5)))))
        (.sub
          (.sub
            (.add (.mul (.sub (.var 6) (.var 2)) (.sub (.var 6) (.var 2)))
                  (.mul (.sub (.var 7) (.var 3)) (.sub (.var 7) (.var 3))))
            (.add (.mul (.sub (.var 6) (.var 0)) (.sub (.var 6) (.var 0)))
                  (.mul (.sub (.var 7) (.var 1)) (.sub (.var 7) (.var 1)))))
          (.sub
            (.add (.mul (.sub (.var 4) (.var 2)) (.sub (.var 4) (.var 2)))
                  (.mul (.sub (.var 5) (.var 3)) (.sub (.var 5) (.var 3))))
            (.add (.mul (.sub (.var 4) (.var 0)) (.sub (.var 4) (.var 0)))
                  (.mul (.sub (.var 5) (.var 1)) (.sub (.var 5) (.var 1))))))
        ![x.1, x.2, y.1, y.2, a.1, a.2, c.1, c.2] fun v ↦ by simp; ring
    have h0 : crEquiv (crSub (crSub (crDistSq c y) (crDistSq c x))
        (crSub (crDistSq a y) (crDistSq a x))) crZero :=
      (((hc2.symm.crSub (crEquiv_refl _)).trans (crSub_self _)).crSub
        ((ha2.symm.crSub (crEquiv_refl _)).trans (crSub_self _))).trans (crSub_self _)
    exact crEquiv_zero_of_mul_eq_zero (crGt_ofRat_pos (by norm_num)) (hid.trans h0)
  have hlag : crEquiv (crMul (crDistSq x y) (crSq (crDet a b c)))
      (crAdd
        (crSq (crSub (crMul (crSub c.2 a.2) (crDot (crVecSub x y) (crVecSub b a)))
                     (crMul (crSub b.2 a.2) (crDot (crVecSub x y) (crVecSub c a)))))
        (crSq (crSub (crMul (crSub b.1 a.1) (crDot (crVecSub x y) (crVecSub c a)))
                     (crMul (crSub c.1 a.1) (crDot (crVecSub x y) (crVecSub b a)))))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul
        (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
              (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
        (.mul (.sub (.mul (.sub (.var 6) (.var 4)) (.sub (.var 9) (.var 5)))
                    (.mul (.sub (.var 7) (.var 5)) (.sub (.var 8) (.var 4))))
              (.sub (.mul (.sub (.var 6) (.var 4)) (.sub (.var 9) (.var 5)))
                    (.mul (.sub (.var 7) (.var 5)) (.sub (.var 8) (.var 4))))))
      (.add
        (.mul
          (.sub
            (.mul (.sub (.var 9) (.var 5))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5)))))
            (.mul (.sub (.var 7) (.var 5))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 8) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 9) (.var 5))))))
          (.sub
            (.mul (.sub (.var 9) (.var 5))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5)))))
            (.mul (.sub (.var 7) (.var 5))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 8) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 9) (.var 5)))))))
        (.mul
          (.sub
            (.mul (.sub (.var 6) (.var 4))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 8) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 9) (.var 5)))))
            (.mul (.sub (.var 8) (.var 4))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5))))))
          (.sub
            (.mul (.sub (.var 6) (.var 4))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 8) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 9) (.var 5)))))
            (.mul (.sub (.var 8) (.var 4))
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 6) (.var 4)))
                    (.mul (.sub (.var 1) (.var 3)) (.sub (.var 7) (.var 5))))))))
      ![x.1, x.2, y.1, y.2, a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring
  have hterm1 : crEquiv (crSub (crMul (crSub c.2 a.2) (crDot (crVecSub x y) (crVecSub b a)))
      (crMul (crSub b.2 a.2) (crDot (crVecSub x y) (crVecSub c a)))) crZero :=
    ((((crEquiv_refl _).crMul hdot1).trans (crMul_zero _)).crSub
      (((crEquiv_refl _).crMul hdot2).trans (crMul_zero _))).trans (crSub_self _)
  have hterm2 : crEquiv (crSub (crMul (crSub b.1 a.1) (crDot (crVecSub x y) (crVecSub c a)))
      (crMul (crSub c.1 a.1) (crDot (crVecSub x y) (crVecSub b a)))) crZero :=
    ((((crEquiv_refl _).crMul hdot2).trans (crMul_zero _)).crSub
      (((crEquiv_refl _).crMul hdot1).trans (crMul_zero _))).trans (crSub_self _)
  have hsum0 : crEquiv (crAdd (crSq _) (crSq _)) crZero :=
    (((hterm1.crSq).trans (crMul_zero _)).crAdd ((hterm2.crSq).trans (crMul_zero _))).trans
      (crAdd_zero crZero)
  have hdet_sq0 := crEquiv_zero_of_mul_eq_zero hxy2 (hlag.trans hsum0)
  exact (crEquiv_zero_of_sq_add_sq_zero ((hdet_sq0.crAdd (crMul_zero crZero)).trans
    (crAdd_zero crZero))).1

theorem cr_axU12 (a b x y z : ConstructiveReal × ConstructiveReal)
    (hx : @ConstructiveGeoSpace.left _ constructiveRealGeoSpace x a b)
    (hy : @ConstructiveGeoSpace.left _ constructiveRealGeoSpace y a b)
    (hbet : @bet _ constructiveRealGeoSpace x z y) :
    @ConstructiveGeoSpace.left _ constructiveRealGeoSpace z a b := by
  change crGt (crDet x a b) crZero at hx
  change crGt (crDet y a b) crZero at hy
  change crGt (crDet z a b) crZero
  set d₁ := crDet x a b
  set d₂ := crDet y a b
  set m := crMin d₁ d₂
  have hm_pos : crGt m crZero := crGt_min hx hy
  set M := crAdd (crDist a b) crOne
  have hM_gt : crGt M (crDist a b) :=
    (crAdd_zero (crDist a b)).crGt_right (crGt_add_left (crDist a b) (crGt_ofRat_pos (by norm_num)))
  have hM_pos : crGt M crZero := crGt_of_crGt_crGe hM_gt (crDist_nonneg a b)
  set twoM := crMul (crOfRat 2) M
  have h2M_pos : crGt twoM crZero := crGt_mul_pos (crGt_ofRat_pos (by norm_num)) hM_pos
  obtain ⟨N, hN⟩ := h2M_pos
  have hN' : twoM.seq N > 4 := by simpa [crZero_seq] using hN
  set ε := crDivAt m twoM N hN'
  have hε_pos : crGt ε crZero := crGt_mul_pos hm_pos (crInvAt_pos hN')
  rcases crGt_cotrans hε_pos (crDist x y) with hsmall | hpos
  · have hxz_le : crGe (crDist x y) (crDist z x) :=
      (crDist_symm z x).symm.crGe_right hbet.2.1
    have hzx_lt : crGt ε (crDist z x) := crGt_of_crGt_crGe hsmall hxz_le
    have hdiff_bd : crGe (crMul ε M) (crAbs (crSub (crDet z a b) d₁)) := by
      have h1 : crGe (crMul ε (crDist a b)) (crMul (crDist z x) (crDist a b)) :=
        (crMul_comm (crDist a b) ε).crGe_left ((crMul_comm (crDist a b) (crDist z x)).crGe_right
          (crGe_mul_of_nonneg_left (crDist_nonneg a b) (crGe_of_crGt hzx_lt)))
      have h2 : crGe (crMul ε M) (crMul ε (crDist a b)) :=
        crGe_mul_of_nonneg_left (crGe_of_crGt hε_pos) (crGe_of_crGt hM_gt)
      exact crGe_trans (crGe_trans h2 h1) (crAbs_crDet_sub_le z x a b)
    have hεM_eq : crEquiv (crMul (crOfRat 2) (crMul ε M)) m := by
      have h1 : crEquiv (crMul (crOfRat 2) (crMul (crMul m (crInvAt twoM N hN')) M))
          (crMul m (crMul twoM (crInvAt twoM N hN'))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.const 2) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
          (.mul (.var 0) (.mul (.mul (.const 2) (.var 2)) (.var 1)))
          ![m, crInvAt twoM N hN', M] fun v ↦ by simp; ring
      exact h1.trans (((crEquiv_refl m).crMul (crMul_invAt hN')).trans (crMul_one m))
    have hhalf_d1 : crGe (crMul (crOfRat (1 / 2)) d₁) (crMul ε M) := by
      have h2m : crGe (crMul (crOfRat 2) (crMul (crOfRat (1 / 2)) d₁))
          (crMul (crOfRat 2) (crMul ε M)) :=
        (CRPoly.crEquiv_of_evalRat_eq (.mul (.const 2) (.mul (.const (1 / 2)) (.var 0))) (.var 0)
          ![d₁] fun v ↦ by simp).symm.crGe_left
          (hεM_eq.symm.crGe_right (crMin_le_left d₁ d₂))
      exact crGe_mul_cancel_left (crGt_ofRat_pos (by norm_num)) h2m
    have hd_sub_le : crGe (crMul (crOfRat (1 / 2)) d₁) (crSub d₁ (crDet z a b)) := by
      have hneg : crEquiv (crSub d₁ (crDet z a b)) (crNeg (crSub (crDet z a b) d₁)) :=
        CRPoly.crEquiv_of_evalRat_eq (.sub (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 0)))
          ![d₁, crDet z a b] fun v ↦ by simp
      exact crGe_trans hhalf_d1 (crGe_trans hdiff_bd
        (hneg.symm.crGe_right (crAbs_ge_neg (crSub (crDet z a b) d₁))))
    have hz_ge : crGe (crDet z a b) (crMul (crOfRat (1 / 2)) d₁) := by
      have hid : crEquiv (crSub (crDet z a b) (crMul (crOfRat (1 / 2)) d₁))
          (crSub (crMul (crOfRat (1 / 2)) d₁) (crSub d₁ (crDet z a b))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.var 1) (.mul (.const (1 / 2)) (.var 0)))
          (.sub (.mul (.const (1 / 2)) (.var 0)) (.sub (.var 0) (.var 1)))
          ![d₁, crDet z a b] fun v ↦ by simp; ring
      exact (crGe_sub_iff _ _).2 (hid.symm.crGe_left ((crGe_sub_iff _ _).1 hd_sub_le))
    exact crGt_of_crGe_crGt hz_ge (crGt_mul_pos (crGt_ofRat_pos (by norm_num)) hx)
  · obtain ⟨t, ht0, ht1, hz_eq⟩ := (cr_bet_iff_lerp_exists hpos).1 hbet
    have hlin : crEquiv (crDet z a b) (crAdd (crMul (crSub crOne t) d₁) (crMul t d₂)) :=
      (hz_eq.crDet₁).trans (crDet_lerp_first t x y a b)
    have hlb : crGe (crAdd (crMul (crSub crOne t) d₁) (crMul t d₂))
        (crAdd (crMul (crSub crOne t) m) (crMul t m)) :=
      crGe_add_ge
        (crGe_mul_of_nonneg_left ((crGe_sub_iff crOne t).1 ht1) (crMin_le_left d₁ d₂))
        (crGe_mul_of_nonneg_left ht0 (crMin_le_right d₁ d₂))
    have hm_eq : crEquiv (crAdd (crMul (crSub crOne t) m) (crMul t m)) m :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 1))) (.var 1)
        ![t, m] fun v ↦ by simp; ring
    exact hlin.symm.crGt_left (crGt_of_crGe_crGt hlb (hm_eq.symm.crGt_left hm_pos))

theorem cr_axU13 (a b c y : ConstructiveReal × ConstructiveReal)
    (hnc : @ptSegApart _ constructiveRealGeoSpace a b c)
    (hyb : @ptApart _ constructiveRealGeoSpace y b)
    (hcol : @col _ constructiveRealGeoSpace y a b) :
    @ptSegApart _ constructiveRealGeoSpace y b c := by
  rw [cr_ptSegApart_iff] at hnc ⊢
  rw [cr_col_iff] at hcol
  have habs_det : crGt (crAbs (crDet a b c)) crZero := (crAbs_gt_zero_iff _).2 hnc
  have hba_pos : crGt (crDist b a) crZero := by
    rw [cr_ptApart_iff] at *
    have hleft : crGt (crDet b a c) crZero ∨ crGt (crDet b c a) crZero := by
      rcases hnc with h | h
      · exact Or.inr ((crDet_cycle a b c).symm.crGt_left h)
      · have heq : crEquiv (crDet b a c) (crNeg (crDet a b c)) :=
          CRPoly.crEquiv_of_evalRat_eq
            (.sub (.mul (.sub (.var 0) (.var 2)) (.sub (.var 5) (.var 3)))
                  (.mul (.sub (.var 1) (.var 3)) (.sub (.var 4) (.var 2))))
            (.neg (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
                        (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))))
            ![a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring
        exact Or.inl (heq.symm.crGt_left h)
    rcases hleft with h | h
    · have hid := crDet_sq_add_dot_sq b a c
      have hdet_sq : crGt (crSq (crDet b a c)) crZero := crGt_mul_pos h h
      have hle : crGe (crAdd (crSq (crDet b a c)) (crSq (crDot (crVecSub a b) (crVecSub c a))))
          (crSq (crDet b a c)) :=
        (crAdd_zero _).crGe_right (crGe_add_left _ (crGe_sq_nonneg _))
      have hprod : crGt (crMul (crDistSq b a) (crDistSq a c)) crZero :=
        hid.crGt_left (crGt_of_crGe_crGt hle hdet_sq)
      exact (crSqrt_gt_zero_iff (crDistSq_nonneg b a)).2
        (crGt_of_mul_gt_zero (crDistSq_nonneg b a) (crDistSq_nonneg a c) hprod).1
    · have _hc := cr_axU8 b c a h
      have hid := crDet_sq_add_dot_sq c b a
      have hdet_sq : crGt (crSq (crDet c b a)) crZero := by
        have hneg : crEquiv (crDet c b a) (crNeg (crDet b c a)) :=
          CRPoly.crEquiv_of_evalRat_eq
            (.sub (.mul (.sub (.var 2) (.var 4)) (.sub (.var 1) (.var 5)))
                  (.mul (.sub (.var 3) (.var 5)) (.sub (.var 0) (.var 4))))
            (.neg (.sub (.mul (.sub (.var 4) (.var 2)) (.sub (.var 1) (.var 3)))
                        (.mul (.sub (.var 5) (.var 3)) (.sub (.var 0) (.var 2)))))
            ![a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring
        have hneg_pos : crGt crZero (crDet c b a) :=
          (crGt_neg_iff (crDet c b a) crZero).1
            (crNeg_zero_equiv.symm.crGt_right
              (((hneg.crNeg).trans (crNeg_neg (crDet b c a))).symm.crGt_left h))
        have hneg' : crGt (crNeg (crDet c b a)) crZero :=
          crNeg_zero_equiv.crGt_right ((crGt_neg_iff _ _).2 hneg_pos)
        exact (CRPoly.crEquiv_of_evalRat_eq
          (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.var 0) (.var 0))
          ![crDet c b a] fun v ↦ by simp).crGt_left
          (crGt_mul_pos hneg' hneg')
      have hle : crGe (crAdd (crSq (crDet c b a)) (crSq (crDot (crVecSub b c) (crVecSub a b))))
          (crSq (crDet c b a)) :=
        (crAdd_zero _).crGe_right (crGe_add_left _ (crGe_sq_nonneg _))
      have hprod : crGt (crMul (crDistSq c b) (crDistSq b a)) crZero :=
        hid.crGt_left (crGt_of_crGe_crGt hle hdet_sq)
      exact (crSqrt_gt_zero_iff (crDistSq_nonneg b a)).2
        (crGt_of_mul_gt_zero (crDistSq_nonneg c b) (crDistSq_nonneg b a) hprod).2
  have hba_sq_pos : crGt (crDistSq b a) crZero :=
    (crSqrt_gt_zero_iff (crDistSq_nonneg b a)).1 hba_pos
  obtain ⟨N, hN⟩ := hba_sq_pos
  have hN' : (crDistSq b a).seq N > 4 := by simpa [crZero_seq] using hN
  have hdet_bya : crEquiv (crDet b y a) crZero := (crDet_cycle b y a).symm.trans hcol
  let t := crDivAt (crDot (crVecSub y b) (crVecSub a b)) (crDistSq b a) N hN'
  have hy_eq : crPtEq y (crLerp t b a) := crPt_eq_lerp_of_col hdet_bya hN'
  have hyb' : crGt (crDist b y) crZero := (crDist_symm y b).crGt_left ((cr_ptApart_iff y b).1 hyb)
  have hd_eq : crEquiv (crDist b y) (crMul (crAbs t) (crDist b a)) :=
    (hy_eq.crDist_right).trans (crDist_lerp_left t b a)
  have ht_abs_pos : crGt (crAbs t) crZero :=
    (crGt_of_mul_gt_zero (crAbs_nonneg t) (crDist_nonneg b a) (hd_eq.crGt_left hyb')).1
  have hdet_mul : crEquiv (crDet y b c) (crMul t (crDet a b c)) :=
    (hy_eq.crDet₁).trans (CRPoly.crEquiv_of_evalRat_eq
      (.sub
        (.mul (.sub (.var 3) (.add (.mul (.sub (.const 1) (.var 0)) (.var 3))
                                   (.mul (.var 0) (.var 1))))
              (.sub (.var 6) (.add (.mul (.sub (.const 1) (.var 0)) (.var 4))
                                   (.mul (.var 0) (.var 2)))))
        (.mul (.sub (.var 4) (.add (.mul (.sub (.const 1) (.var 0)) (.var 4))
                                   (.mul (.var 0) (.var 2))))
              (.sub (.var 5) (.add (.mul (.sub (.const 1) (.var 0)) (.var 3))
                                   (.mul (.var 0) (.var 1))))))
      (.mul (.var 0)
        (.sub (.mul (.sub (.var 3) (.var 1)) (.sub (.var 6) (.var 2)))
              (.mul (.sub (.var 4) (.var 2)) (.sub (.var 5) (.var 1)))))
      ![t, a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring)
  rcases (crAbs_gt_zero_iff t).1 ht_abs_pos with ht_pos | ht_neg
  · rcases hnc with hd_pos | hd_neg
    · exact Or.inl (hdet_mul.symm.crGt_left (crGt_mul_pos ht_pos hd_pos))
    · have hneg_eq : crEquiv (crNeg (crDet y b c)) (crMul t (crNeg (crDet a b c))) :=
        (hdet_mul.crNeg).trans (CRPoly.crEquiv_of_evalRat_eq
          (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.neg (.var 1)))
          ![t, crDet a b c] fun v ↦ by simp)
      exact Or.inr (hneg_eq.symm.crGt_left (crGt_mul_pos ht_pos hd_neg))
  · rcases hnc with hd_pos | hd_neg
    · have hneg_eq : crEquiv (crNeg (crDet y b c)) (crMul (crNeg t) (crDet a b c)) :=
        (hdet_mul.crNeg).trans (CRPoly.crEquiv_of_evalRat_eq
          (.neg (.mul (.var 0) (.var 1))) (.mul (.neg (.var 0)) (.var 1))
          ![t, crDet a b c] fun v ↦ by simp)
      exact Or.inr (hneg_eq.symm.crGt_left (crGt_mul_pos ht_neg hd_pos))
    · have hpos_eq : crEquiv (crDet y b c) (crMul (crNeg t) (crNeg (crDet a b c))) :=
        hdet_mul.trans (CRPoly.crEquiv_of_evalRat_eq
          (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.neg (.var 1)))
          ![t, crDet a b c] fun v ↦ by simp)
      exact Or.inl (hpos_eq.symm.crGt_left (crGt_mul_pos ht_neg hd_neg))

theorem cr_axC1 (a b c : ConstructiveReal × ConstructiveReal)
    (hab : @ptApart _ constructiveRealGeoSpace a b) :
    @ptApart _ constructiveRealGeoSpace a c ∨ @ptApart _ constructiveRealGeoSpace b c := by
  simp only [cr_ptApart_iff] at hab ⊢
  have htri : crGe (crAdd (crDist a c) (crDist b c)) (crDist a b) :=
    ((crEquiv_refl (crDist a c)).crAdd (crDist_symm c b)).crGe_left (crDist_triangle a c b)
  have hsum : crGt (crAdd (crDist a c) (crDist b c)) crZero := crGt_of_crGe_crGt htri hab
  rcases crGt_cotrans hsum (crDist a c) with hbc | hac
  · right
    have h1 := crGt_add_right hbc (crNeg (crDist a c))
    have hL : crEquiv (crAdd (crAdd (crDist a c) (crDist b c)) (crNeg (crDist a c))) (crDist b c) :=
      CRPoly.crEquiv_of_evalRat_eq (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.var 1)
        ![crDist a c, crDist b c] fun v ↦ by simp
    exact (crAdd_neg (crDist a c)).crGt_right (hL.crGt_left h1)
  · exact Or.inl hac

theorem cr_axC2 (a b u v : ConstructiveReal × ConstructiveReal)
    (hu : @ConstructiveGeoSpace.left _ constructiveRealGeoSpace u a b)
    (hv : @ConstructiveGeoSpace.left _ constructiveRealGeoSpace v b a) :
    ∃ x : ConstructiveReal × ConstructiveReal,
      @col _ constructiveRealGeoSpace a b x ∧ @bet _ constructiveRealGeoSpace u x v := by
  set d₁ := crDet u a b
  set d₂ := crDet v b a
  have hd1 : crGt d₁ crZero := hu
  have hd2 : crGt d₂ crZero := hv
  set d₁₂ := crAdd d₁ d₂
  have hd12 : crGt d₁₂ crZero :=
    (crZero_add crZero).crGt_right (crGt_add_nonneg hd1 (crGe_of_crGt hd2))
  have ⟨N, hN⟩ := hd12
  have hN' : d₁₂.seq N > 4 := by simpa [crZero_seq] using hN
  set t := crDivAt d₁ d₁₂ N hN'
  have ht0 : crGe t crZero := crGe_mul_nonneg (crGe_of_crGt hd1) (crGe_of_crGt (crInvAt_pos hN'))
  have hprod_t : crEquiv (crMul d₁₂ t) d₁ := by
    have h1 : crEquiv (crMul d₁₂ (crMul d₁ (crInvAt d₁₂ N hN')))
        (crMul d₁ (crMul d₁₂ (crInvAt d₁₂ N hN'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2))) ![d₁₂, d₁, crInvAt d₁₂ N hN']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl d₁).crMul (crMul_invAt hN')).trans (crMul_one d₁))
  have ht1 : crGe crOne t := by
    have hge : crGe d₁₂ d₁ :=
      (crAdd_zero d₁).crGe_right (crGe_add_left d₁ (crGe_of_crGt hd2))
    exact crGe_mul_cancel_left hd12 ((crMul_one d₁₂).symm.crGe_left (hprod_t.symm.crGe_right hge))
  refine ⟨crLerp t u v, ?_, cr_bet_of_lerp ht0 ht1 ⟨crEquiv_refl _, crEquiv_refl _⟩⟩
  rw [cr_col_iff]
  have hlin : crEquiv (crDet a b (crLerp t u v))
      (crSub (crMul (crSub crOne t) d₁) (crMul t d₂)) := by
    have h1 := crDet_lerp_third t a b u v
    have hdu : crEquiv (crDet a b u) d₁ := crDet_cycle u a b
    have hdv : crEquiv (crDet a b v) (crNeg d₂) := by
      have hid : crEquiv (crDet a b v) (crNeg (crDet v b a)) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
                (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0))))
          (.neg (.sub (.mul (.sub (.var 2) (.var 4)) (.sub (.var 1) (.var 5)))
                      (.mul (.sub (.var 3) (.var 5)) (.sub (.var 0) (.var 4)))))
          ![a.1, a.2, b.1, b.2, v.1, v.2] fun v ↦ by simp; ring
      exact hid
    have h2 : crEquiv (crAdd (crMul (crSub crOne t) (crDet a b u)) (crMul t (crDet a b v)))
        (crSub (crMul (crSub crOne t) d₁) (crMul t d₂)) :=
      ((crEquiv_refl _).crMul hdu).crAdd ((crEquiv_refl _).crMul hdv) |>.trans
        (CRPoly.crEquiv_of_evalRat_eq
          (.add (.var 0) (.mul (.var 1) (.neg (.var 2))))
          (.sub (.var 0) (.mul (.var 1) (.var 2)))
          ![crMul (crSub crOne t) d₁, t, d₂] fun v ↦ by simp; ring)
    exact h1.trans h2
  have hmul : crEquiv (crMul d₁₂ (crSub (crMul (crSub crOne t) d₁) (crMul t d₂))) crZero := by
    have hid : crEquiv (crMul d₁₂ (crSub (crMul (crSub crOne t) d₁) (crMul t d₂)))
        (crSub (crMul (crSub d₁₂ (crMul d₁₂ t)) d₁) (crMul (crMul d₁₂ t) d₂)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.var 0) (.sub (.mul (.sub (.const 1) (.var 1)) (.var 2)) (.mul (.var 1) (.var 3))))
        (.sub (.mul (.sub (.var 0) (.mul (.var 0) (.var 1))) (.var 2))
              (.mul (.mul (.var 0) (.var 1)) (.var 3)))
        ![d₁₂, t, d₁, d₂] fun v ↦ by simp; ring
    have hsub : crEquiv (crSub (crMul (crSub d₁₂ (crMul d₁₂ t)) d₁) (crMul (crMul d₁₂ t) d₂))
        (crSub (crMul (crSub (crAdd d₁ d₂) d₁) d₁) (crMul d₁ d₂)) :=
      (((crEquiv_refl d₁₂).crSub hprod_t).crMul (crEquiv_refl d₁)).crSub
        (hprod_t.crMul (crEquiv_refl d₂))
    have h0 : crEquiv (crSub (crMul (crSub (crAdd d₁ d₂) d₁) d₁) (crMul d₁ d₂)) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq
        (.sub (.mul (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 0)) (.mul (.var 0) (.var 1)))
        (.const 0) ![d₁, d₂] fun v ↦ by simp; ring).trans
        crZero_equiv_ofRat.symm
    exact hid.trans (hsub.trans h0)
  exact hlin.trans (crEquiv_zero_of_mul_eq_zero hd12 hmul)

theorem cr_axC3 :
    ∃ a b : ConstructiveReal × ConstructiveReal, @ptApart _ constructiveRealGeoSpace a b := by
  refine ⟨(crZero, crZero), (crOne, crZero), ?_⟩
  rw [cr_ptApart_iff_sq]
  have h1 : crEquiv (crDistSq (crZero, crZero) (crOne, crZero)) crOne :=
    (crZero_equiv_ofRat.crSub (crEquiv_refl crOne) |>.crSq).crAdd
      ((crZero_equiv_ofRat.crSub crZero_equiv_ofRat).crSq) |>.trans
      (CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.sub (.const 0) (.const 1)) (.sub (.const 0) (.const 1)))
              (.mul (.sub (.const 0) (.const 0)) (.sub (.const 0) (.const 0))))
        (.const 1) Fin.elim0 fun _ ↦ by simp)
  exact h1.symm.crGt_left (crGt_ofRat_pos (by norm_num))

theorem cr_axC4 (a b c d : ConstructiveReal × ConstructiveReal)
    (hab : @ptApart _ constructiveRealGeoSpace a b)
    (hbet : @bet _ constructiveRealGeoSpace c b d) :
    ∃ u : ConstructiveReal × ConstructiveReal,
      @segCong _ constructiveRealGeoSpace c u c d ∧
      @bet _ constructiveRealGeoSpace a b u ∧
      (@ptApart _ constructiveRealGeoSpace b d → @ptApart _ constructiveRealGeoSpace b u) := by
  set L := crDist a b
  have hL : crGt L crZero := (cr_ptApart_iff a b).1 hab
  have ⟨NL, hNL⟩ := hL
  have hNL' : L.seq NL > 4 := by simpa [crZero_seq] using hNL
  set vx := crDivAt (crSub b.1 a.1) L NL hNL'
  set vy := crDivAt (crSub b.2 a.2) L NL hNL'
  have hL_vx : crEquiv (crMul L vx) (crSub b.1 a.1) := by
    have h1 : crEquiv (crMul L (crMul (crSub b.1 a.1) (crInvAt L NL hNL')))
        (crMul (crSub b.1 a.1) (crMul L (crInvAt L NL hNL'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2))) ![L, crSub b.1 a.1, crInvAt L NL hNL']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl _).crMul (crMul_invAt hNL')).trans (crMul_one _))
  have hL_vy : crEquiv (crMul L vy) (crSub b.2 a.2) := by
    have h1 : crEquiv (crMul L (crMul (crSub b.2 a.2) (crInvAt L NL hNL')))
        (crMul (crSub b.2 a.2) (crMul L (crInvAt L NL hNL'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2))) ![L, crSub b.2 a.2, crInvAt L NL hNL']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl _).crMul (crMul_invAt hNL')).trans (crMul_one _))
  have hv_unit : crEquiv (crAdd (crSq vx) (crSq vy)) crOne := by
    have hid : crEquiv (crMul (crSq L) (crSub (crAdd (crSq vx) (crSq vy)) crOne))
        (crSub (crAdd (crSq (crMul L vx)) (crSq (crMul L vy))) (crSq L)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 0))
          (.sub (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.const 1)))
        (.sub (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                    (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
              (.mul (.var 0) (.var 0)))
        ![L, vx, vy] fun v ↦ by simp; ring
    have hrep : crEquiv (crSub (crAdd (crSq (crMul L vx)) (crSq (crMul L vy))) (crSq L))
        (crSub (crDistSq a b) (crSq L)) :=
      (((hL_vx.crSq).crAdd (hL_vy.crSq)).trans (crDistSq_symm b a)).crSub (crEquiv_refl (crSq L))
    have h0 := crEquiv_zero_of_mul_eq_zero (crGt_mul_pos hL hL)
      (hid.trans (hrep.trans (((crDist_sq a b).symm.crSub (crEquiv_refl _)).trans (crSub_self _))))
    exact crEquiv_of_crSub_zero h0
  set wx := crSub b.1 c.1
  set wy := crSub b.2 c.2
  set R := crDist c d
  have hw_sq : crEquiv (crAdd (crSq wx) (crSq wy)) (crDistSq c b) := crDistSq_symm b c
  have hR_ge : crGe R (crDist c b) := hbet.2.1
  have hR2_ge : crGe (crSq R) (crDistSq c b) :=
    (crDist_sq c b).crGe_right ((crSq_ge_iff (crDist_nonneg c d) (crDist_nonneg c b)).1 hR_ge)
  set dot := crAdd (crMul wx vx) (crMul wy vy)
  set Rdiff := crSub (crSq R) (crDistSq c b)
  have hRdiff_nn : crGe Rdiff crZero := (crGe_sub_iff (crSq R) (crDistSq c b)).1 hR2_ge
  set disc := crAdd (crSq dot) Rdiff
  have hdisc_ge : crGe disc (crSq dot) :=
    (crAdd_zero _).crGe_right (crGe_add_left (crSq dot) hRdiff_nn)
  have hdisc_nn : crGe disc crZero := crGe_trans hdisc_ge (crGe_sq_nonneg dot)
  set sqr := crSqrt disc
  have hsqr_sq : crEquiv (crSq sqr) disc := crSqrt_sq hdisc_nn
  set s := crSub sqr dot
  have hsqr_ge_abs : crGe sqr (crAbs dot) :=
    (crSqrt_ge_iff hdisc_nn (crGe_sq_nonneg dot)).2 hdisc_ge
      |> fun h' ↦ (crSqrt_sq_eq_abs dot).crGe_right h'
  have hs_nn : crGe s crZero :=
    (crGe_sub_iff sqr dot).1 (crGe_trans hsqr_ge_abs (crAbs_ge_self dot))
  set u : ConstructiveReal × ConstructiveReal := (crAdd b.1 (crMul s vx), crAdd b.2 (crMul s vy))
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [cr_segCong_iff_sq]
    have hexp : crEquiv (crDistSq c u)
        (crAdd (crAdd (crAdd (crSq wx) (crSq wy)) (crMul (crOfRat 2) (crMul s dot)))
               (crMul (crSq s) (crAdd (crSq vx) (crSq vy)))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add
          (.mul (.sub (.var 0) (.add (.var 2) (.mul (.var 6) (.var 4))))
                (.sub (.var 0) (.add (.var 2) (.mul (.var 6) (.var 4)))))
          (.mul (.sub (.var 1) (.add (.var 3) (.mul (.var 6) (.var 5))))
                (.sub (.var 1) (.add (.var 3) (.mul (.var 6) (.var 5))))))
        (.add
          (.add
            (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 2) (.var 0)))
                  (.mul (.sub (.var 3) (.var 1)) (.sub (.var 3) (.var 1))))
            (.mul (.const 2) (.mul (.var 6)
              (.add (.mul (.sub (.var 2) (.var 0)) (.var 4))
                    (.mul (.sub (.var 3) (.var 1)) (.var 5))))))
          (.mul (.mul (.var 6) (.var 6))
            (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))))
        ![c.1, c.2, b.1, b.2, vx, vy, s] fun v ↦ by simp; ring
    have hrep : crEquiv
        (crAdd (crAdd (crAdd (crSq wx) (crSq wy)) (crMul (crOfRat 2) (crMul s dot)))
               (crMul (crSq s) (crAdd (crSq vx) (crSq vy))))
        (crAdd (crSq R) (crSub (crSq sqr) disc)) := by
      have h1 : crEquiv
          (crAdd (crAdd (crAdd (crSq wx) (crSq wy)) (crMul (crOfRat 2) (crMul s dot)))
                 (crMul (crSq s) (crAdd (crSq vx) (crSq vy))))
          (crAdd (crAdd (crDistSq c b) (crMul (crOfRat 2) (crMul (crSub sqr dot) dot)))
                 (crMul (crSq (crSub sqr dot)) crOne)) :=
        ((hw_sq.crAdd (crEquiv_refl _)).crAdd ((crEquiv_refl _).crMul hv_unit))
      have h2 : crEquiv
          (crAdd (crAdd (crDistSq c b) (crMul (crOfRat 2) (crMul (crSub sqr dot) dot)))
                 (crMul (crSq (crSub sqr dot)) crOne))
          (crAdd (crSq R) (crSub (crSq sqr) (crAdd (crSq dot) (crSub (crSq R) (crDistSq c b))))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.add
            (.add (.var 0) (.mul (.const 2) (.mul (.sub (.var 3) (.var 2)) (.var 2))))
            (.mul (.mul (.sub (.var 3) (.var 2)) (.sub (.var 3) (.var 2))) (.const 1)))
          (.add (.var 1) (.sub (.mul (.var 3) (.var 3))
            (.add (.mul (.var 2) (.var 2)) (.sub (.var 1) (.var 0)))))
          ![crDistSq c b, crSq R, dot, sqr] fun v ↦ by simp; ring
      exact h1.trans h2
    exact hexp.trans (hrep.trans (((crEquiv_refl _).crAdd
      ((hsqr_sq.crSub (crEquiv_refl _)).trans (crSub_self _))).trans
      ((crAdd_zero (crSq R)).trans (crDist_sq c d))))
  · set denom := crAdd L s
    have hdenom : crGt denom crZero :=
      (crZero_add crZero).crGt_right (crGt_add_nonneg hL hs_nn)
    have ⟨Nd, hNd⟩ := hdenom
    have hNd' : denom.seq Nd > 4 := by simpa [crZero_seq] using hNd
    set t' := crDivAt L denom Nd hNd'
    have ht'0 : crGe t' crZero :=
      crGe_mul_nonneg (crGe_of_crGt hL) (crGe_of_crGt (crInvAt_pos hNd'))
    have hprod_t' : crEquiv (crMul denom t') L := by
      have h1 : crEquiv (crMul denom (crMul L (crInvAt denom Nd hNd')))
          (crMul L (crMul denom (crInvAt denom Nd hNd'))) :=
        CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
          (.mul (.var 1) (.mul (.var 0) (.var 2))) ![denom, L, crInvAt denom Nd hNd']
          fun v ↦ by simp; ring
      exact h1.trans (((crEquiv_refl L).crMul (crMul_invAt hNd')).trans (crMul_one L))
    have ht'1 : crGe crOne t' :=
      crGe_mul_cancel_left hdenom ((crMul_one denom).symm.crGe_left
        (hprod_t'.symm.crGe_right ((crAdd_zero L).crGe_right (crGe_add_left L hs_nn))))
    have hcoord0 : crEquiv b.1 (crLerp t' a u).1 := by
      have hid : crEquiv (crMul denom (crSub b.1 (crLerp t' a u).1))
          (crSub (crMul denom b.1)
            (crAdd (crMul (crSub denom (crMul denom t')) a.1)
              (crMul (crMul denom t') (crAdd b.1 (crMul s vx))))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.var 0) (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 2)) (.var 3))
            (.mul (.var 2) (.add (.var 1) (.mul (.var 4) (.var 5)))))))
          (.sub (.mul (.var 0) (.var 1))
            (.add (.mul (.sub (.var 0) (.mul (.var 0) (.var 2))) (.var 3))
              (.mul (.mul (.var 0) (.var 2)) (.add (.var 1) (.mul (.var 4) (.var 5))))))
          ![denom, b.1, t', a.1, s, vx] fun v ↦ by simp; ring
      have hrep : crEquiv
          (crSub (crMul (crAdd L s) b.1)
            (crAdd (crMul (crSub denom (crMul denom t')) a.1)
              (crMul (crMul denom t') (crAdd b.1 (crMul s vx)))))
          (crSub (crMul (crAdd L s) b.1)
            (crAdd (crMul (crSub (crAdd L s) L) a.1)
              (crMul L (crAdd b.1 (crMul s vx))))) :=
        (crEquiv_refl _).crSub
          ((((crEquiv_refl denom).crSub hprod_t').crMul (crEquiv_refl a.1)).crAdd
            (hprod_t'.crMul (crEquiv_refl _)))
      have hfac : crEquiv
          (crSub (crMul (crAdd L s) b.1)
            (crAdd (crMul (crSub (crAdd L s) L) a.1)
              (crMul L (crAdd b.1 (crMul s vx)))))
          (crMul s (crSub (crSub b.1 a.1) (crMul L vx))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.mul (.add (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 3))
              (.mul (.var 0) (.add (.var 2) (.mul (.var 1) (.var 4))))))
          (.mul (.var 1) (.sub (.sub (.var 2) (.var 3)) (.mul (.var 0) (.var 4))))
          ![L, s, b.1, a.1, vx] fun v ↦ by simp; ring
      have h0 : crEquiv (crMul s (crSub (crSub b.1 a.1) (crMul L vx))) crZero :=
        ((crEquiv_refl s).crMul (((crEquiv_refl _).crSub hL_vx).trans (crSub_self _))).trans
          (crMul_zero s)
      exact crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hdenom
        (hid.trans (hrep.trans (hfac.trans h0))))
    have hcoord1 : crEquiv b.2 (crLerp t' a u).2 := by
      have hid : crEquiv (crMul denom (crSub b.2 (crLerp t' a u).2))
          (crSub (crMul denom b.2)
            (crAdd (crMul (crSub denom (crMul denom t')) a.2)
              (crMul (crMul denom t') (crAdd b.2 (crMul s vy))))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.var 0) (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 2)) (.var 3))
            (.mul (.var 2) (.add (.var 1) (.mul (.var 4) (.var 5)))))))
          (.sub (.mul (.var 0) (.var 1))
            (.add (.mul (.sub (.var 0) (.mul (.var 0) (.var 2))) (.var 3))
              (.mul (.mul (.var 0) (.var 2)) (.add (.var 1) (.mul (.var 4) (.var 5))))))
          ![denom, b.2, t', a.2, s, vy] fun v ↦ by simp; ring
      have hrep : crEquiv
          (crSub (crMul (crAdd L s) b.2)
            (crAdd (crMul (crSub denom (crMul denom t')) a.2)
              (crMul (crMul denom t') (crAdd b.2 (crMul s vy)))))
          (crSub (crMul (crAdd L s) b.2)
            (crAdd (crMul (crSub (crAdd L s) L) a.2)
              (crMul L (crAdd b.2 (crMul s vy))))) :=
        (crEquiv_refl _).crSub
          ((((crEquiv_refl denom).crSub hprod_t').crMul (crEquiv_refl a.2)).crAdd
            (hprod_t'.crMul (crEquiv_refl _)))
      have hfac : crEquiv
          (crSub (crMul (crAdd L s) b.2)
            (crAdd (crMul (crSub (crAdd L s) L) a.2)
              (crMul L (crAdd b.2 (crMul s vy)))))
          (crMul s (crSub (crSub b.2 a.2) (crMul L vy))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.mul (.add (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.sub (.add (.var 0) (.var 1)) (.var 0)) (.var 3))
              (.mul (.var 0) (.add (.var 2) (.mul (.var 1) (.var 4))))))
          (.mul (.var 1) (.sub (.sub (.var 2) (.var 3)) (.mul (.var 0) (.var 4))))
          ![L, s, b.2, a.2, vy] fun v ↦ by simp; ring
      have h0 : crEquiv (crMul s (crSub (crSub b.2 a.2) (crMul L vy))) crZero :=
        ((crEquiv_refl s).crMul (((crEquiv_refl _).crSub hL_vy).trans (crSub_self _))).trans
          (crMul_zero s)
      exact crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hdenom
        (hid.trans (hrep.trans (hfac.trans h0))))
    exact cr_bet_of_lerp ht'0 ht'1 ⟨hcoord0, hcoord1⟩
  · intro hbd
    have hR_gt : crGt R (crDist c b) := cr_axU6 c b d hbet hbd
    have hR2_gt : crGt (crSq R) (crDistSq c b) :=
      (crDist_sq c b).crGt_right ((crSq_gt_iff (crDist_nonneg c d) (crDist_nonneg c b)).1 hR_gt)
    have hRdiff_pos : crGt Rdiff crZero := (crGt_sub_iff (crSq R) (crDistSq c b)).1 hR2_gt
    have hdisc_gt : crGt disc (crSq dot) :=
      (crAdd_zero (crSq dot)).crGt_right (crGt_add_left (crSq dot) hRdiff_pos)
    have hsqr_gt_abs : crGt sqr (crAbs dot) :=
      (crSqrt_sq_eq_abs dot).crGt_right ((crSqrt_gt_iff hdisc_nn (crGe_sq_nonneg dot)).2 hdisc_gt)
    have hs_pos : crGt s crZero :=
      (crGt_sub_iff sqr dot).1 (crGt_of_crGt_crGe hsqr_gt_abs (crAbs_ge_self dot))
    rw [cr_ptApart_iff_sq]
    have hbu2 : crEquiv (crDistSq b u) (crSq s) := by
      have hid : crEquiv (crDistSq b u) (crMul (crSq s) (crAdd (crSq vx) (crSq vy))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.add (.mul (.sub (.var 0) (.add (.var 0) (.mul (.var 2) (.var 3))))
                      (.sub (.var 0) (.add (.var 0) (.mul (.var 2) (.var 3)))))
                (.mul (.sub (.var 1) (.add (.var 1) (.mul (.var 2) (.var 4))))
                      (.sub (.var 1) (.add (.var 1) (.mul (.var 2) (.var 4))))))
          (.mul (.mul (.var 2) (.var 2))
            (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4))))
          ![b.1, b.2, s, vx, vy] fun v ↦ by simp; ring
      exact hid.trans (((crEquiv_refl _).crMul hv_unit).trans (crMul_one _))
    exact hbu2.symm.crGt_left (crGt_mul_pos hs_pos hs_pos)

theorem cr_axC5 (a b c d : ConstructiveReal × ConstructiveReal)
    (hac : @ptApart _ constructiveRealGeoSpace a c)
    (hcirc : ∃ p q : ConstructiveReal × ConstructiveReal,
      @segCong _ constructiveRealGeoSpace a b a p ∧
      @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace c d c p ∧
      @segCong _ constructiveRealGeoSpace c d c q ∧
      @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace a b a q) :
    ∃ u : ConstructiveReal × ConstructiveReal,
      @segCong _ constructiveRealGeoSpace a b a u ∧
      @segCong _ constructiveRealGeoSpace c d c u ∧
      @ConstructiveGeoSpace.left _ constructiveRealGeoSpace u a c := by
  obtain ⟨p, q, hab_ap, hcd_cp, hcd_cq, hab_aq⟩ := hcirc
  have hab_ap' : crEquiv (crDist a b) (crDist a p) := (cr_segCong_iff a b a p).1 hab_ap
  have hcd_cq' : crEquiv (crDist c d) (crDist c q) := (cr_segCong_iff c d c q).1 hcd_cq
  set R₁ := crDist a b
  set R₂ := crDist c d
  set L := crDist a c
  have hL : crGt L crZero := (cr_ptApart_iff a c).1 hac
  have htri1 : crGt (crAdd R₁ R₂) L := by
    have h1 : crGe (crAdd (crDist a p) (crDist c p)) L :=
      ((crEquiv_refl _).crAdd (crDist_symm p c)).crGe_left (crDist_triangle a p c)
    have h2 : crGt (crAdd R₁ R₂) (crAdd (crDist a p) (crDist c p)) :=
      ((hab_ap'.symm).crAdd (crEquiv_refl R₂)).crGt_left (crGt_add_left (crDist a p) hcd_cp)
    exact crGt_of_crGt_crGe h2 h1
  have htri2 : crGt (crAdd L R₂) R₁ := by
    have h1 : crGe (crAdd L (crDist c p)) (crDist a p) := crDist_triangle a c p
    have h2 : crGt (crAdd L R₂) (crAdd L (crDist c p)) := crGt_add_left L hcd_cp
    exact hab_ap'.symm.crGt_right (crGt_of_crGt_crGe h2 h1)
  have htri3 : crGt (crAdd L R₁) R₂ := by
    have h1 : crGe (crAdd L (crDist a q)) (crDist c q) :=
      ((crDist_symm c a).crAdd (crEquiv_refl _)).crGe_left (crDist_triangle c a q)
    have h2 : crGt (crAdd L R₁) (crAdd L (crDist a q)) := crGt_add_left L hab_aq
    exact hcd_cq'.symm.crGt_right (crGt_of_crGt_crGe h2 h1)
  have ⟨NL, hNL⟩ := hL
  have hNL' : L.seq NL > 4 := by simpa [crZero_seq] using hNL
  set twoL := crMul (crOfRat 2) L
  have h2L : crGt twoL crZero := crGt_mul_pos (crGt_ofRat_pos (by norm_num)) hL
  have ⟨N2L, hN2L⟩ := h2L
  have hN2L' : twoL.seq N2L > 4 := by simpa [crZero_seq] using hN2L
  set e1x := crDivAt (crSub c.1 a.1) L NL hNL'
  set e1y := crDivAt (crSub c.2 a.2) L NL hNL'
  have hL_e1x : crEquiv (crMul L e1x) (crSub c.1 a.1) := by
    have h1 : crEquiv (crMul L (crMul (crSub c.1 a.1) (crInvAt L NL hNL')))
        (crMul (crSub c.1 a.1) (crMul L (crInvAt L NL hNL'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2))) ![L, crSub c.1 a.1, crInvAt L NL hNL']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl _).crMul (crMul_invAt hNL')).trans (crMul_one _))
  have hL_e1y : crEquiv (crMul L e1y) (crSub c.2 a.2) := by
    have h1 : crEquiv (crMul L (crMul (crSub c.2 a.2) (crInvAt L NL hNL')))
        (crMul (crSub c.2 a.2) (crMul L (crInvAt L NL hNL'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2))) ![L, crSub c.2 a.2, crInvAt L NL hNL']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl _).crMul (crMul_invAt hNL')).trans (crMul_one _))
  have he1_unit : crEquiv (crAdd (crSq e1x) (crSq e1y)) crOne := by
    have hid : crEquiv (crMul (crSq L) (crSub (crAdd (crSq e1x) (crSq e1y)) crOne))
        (crSub (crAdd (crSq (crMul L e1x)) (crSq (crMul L e1y))) (crSq L)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 0))
          (.sub (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.const 1)))
        (.sub (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                    (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
              (.mul (.var 0) (.var 0)))
        ![L, e1x, e1y] fun v ↦ by simp; ring
    have hrep : crEquiv (crSub (crAdd (crSq (crMul L e1x)) (crSq (crMul L e1y))) (crSq L))
        (crSub (crDistSq a c) (crSq L)) :=
      (((hL_e1x.crSq).crAdd (hL_e1y.crSq)).trans (crDistSq_symm c a)).crSub (crEquiv_refl (crSq L))
    exact crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero (crGt_mul_pos hL hL)
      (hid.trans (hrep.trans (((crDist_sq a c).symm.crSub (crEquiv_refl _)).trans (crSub_self _)))))
  set x := crDivAt (crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L)) twoL N2L hN2L'
  have h2Lx : crEquiv (crMul twoL x) (crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L)) := by
    have h1 : crEquiv (crMul twoL (crMul _ (crInvAt twoL N2L hN2L')))
        (crMul (crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L))
          (crMul twoL (crInvAt twoL N2L hN2L'))) :=
      CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2)))
        ![twoL, crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L), crInvAt twoL N2L hN2L']
        fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl _).crMul (crMul_invAt hN2L')).trans (crMul_one _))
  set y2 := crSub (crSq R₁) (crSq x)
  have hy2_pos : crGt y2 crZero := by
    have hf1 : crGt (crAdd (crSub R₂ R₁) L) crZero := by
      have hid : crEquiv (crAdd (crSub R₂ R₁) L) (crSub (crAdd L R₂) R₁) :=
        CRPoly.crEquiv_of_evalRat_eq (.add (.sub (.var 1) (.var 0)) (.var 2))
          (.sub (.add (.var 2) (.var 1)) (.var 0)) ![R₁, R₂, L]
          fun v ↦ by simp; ring
      exact hid.symm.crGt_left ((crGt_sub_iff (crAdd L R₂) R₁).1 htri2)
    have hf2 : crGt (crSub (crAdd R₂ R₁) L) crZero := by
      have hid : crEquiv (crSub (crAdd R₂ R₁) L) (crSub (crAdd R₁ R₂) L) :=
        (crAdd_comm R₂ R₁).crSub (crEquiv_refl L)
      exact hid.symm.crGt_left ((crGt_sub_iff (crAdd R₁ R₂) L).1 htri1)
    have hf3 : crGt (crSub (crAdd R₁ L) R₂) crZero := by
      have hid : crEquiv (crSub (crAdd R₁ L) R₂) (crSub (crAdd L R₁) R₂) :=
        (crAdd_comm R₁ L).crSub (crEquiv_refl R₂)
      exact hid.symm.crGt_left ((crGt_sub_iff (crAdd L R₁) R₂).1 htri3)
    have hf4 : crGt (crAdd (crAdd R₁ L) R₂) crZero :=
      (crZero_add crZero).crGt_right (crGt_add_nonneg
        ((crZero_add crZero).crGt_right
          ((crAdd_comm L R₁).crGt_left (crGt_add_nonneg hL (crDist_nonneg a b))))
        (crDist_nonneg c d))
    have hprod_pos : crGt (crMul (crMul (crMul (crAdd (crSub R₂ R₁) L) (crSub (crAdd R₂ R₁) L))
        (crSub (crAdd R₁ L) R₂)) (crAdd (crAdd R₁ L) R₂)) crZero :=
      crGt_mul_pos (crGt_mul_pos (crGt_mul_pos hf1 hf2) hf3) hf4
    have hfac : crEquiv (crMul (crSq twoL) y2)
        (crMul (crMul (crMul (crAdd (crSub R₂ R₁) L) (crSub (crAdd R₂ R₁) L))
          (crSub (crAdd R₁ L) R₂)) (crAdd (crAdd R₁ L) R₂)) := by
      have hid : crEquiv (crMul (crSq twoL) (crSub (crSq R₁) (crSq x)))
          (crSub (crMul (crSq twoL) (crSq R₁)) (crSq (crMul twoL x))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.mul (.var 0) (.var 0)) (.sub (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
          (.sub (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
          ![twoL, R₁, x] fun v ↦ by simp; ring
      have hrep : crEquiv (crSub (crMul (crSq twoL) (crSq R₁)) (crSq (crMul twoL x)))
          (crSub (crMul (crSq (crMul (crOfRat 2) L)) (crSq R₁))
                 (crSq (crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L)))) :=
        (crEquiv_refl _).crSub (h2Lx.crSq)
      have halg : crEquiv
          (crSub (crMul (crSq (crMul (crOfRat 2) L)) (crSq R₁))
                 (crSq (crAdd (crSub (crSq R₁) (crSq R₂)) (crSq L))))
          (crMul (crMul (crMul (crAdd (crSub R₂ R₁) L) (crSub (crAdd R₂ R₁) L))
            (crSub (crAdd R₁ L) R₂)) (crAdd (crAdd R₁ L) R₂)) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub
            (.mul (.mul (.mul (.const 2) (.var 2)) (.mul (.const 2) (.var 2)))
                  (.mul (.var 0) (.var 0)))
            (.mul (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                        (.mul (.var 2) (.var 2)))
                  (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                        (.mul (.var 2) (.var 2)))))
          (.mul (.mul (.mul (.add (.sub (.var 1) (.var 0)) (.var 2))
                            (.sub (.add (.var 1) (.var 0)) (.var 2)))
                      (.sub (.add (.var 0) (.var 2)) (.var 1)))
                (.add (.add (.var 0) (.var 2)) (.var 1)))
          ![R₁, R₂, L] fun v ↦ by simp; ring
      exact hid.trans (hrep.trans halg)
    have hmul_gt : crGt (crMul (crSq twoL) y2) (crMul (crSq twoL) crZero) :=
      (crMul_zero (crSq twoL)).symm.crGt_right (hfac.symm.crGt_left hprod_pos)
    exact crGt_mul_cancel_left (crGt_mul_pos h2L h2L) hmul_gt
  set y := crSqrt y2
  have hy_pos : crGt y crZero := (crSqrt_gt_zero_iff (crGe_of_crGt hy2_pos)).2 hy2_pos
  have hy_sq : crEquiv (crSq y) y2 := crSqrt_sq (crGe_of_crGt hy2_pos)
  set z : ConstructiveReal × ConstructiveReal :=
    (crSub (crAdd a.1 (crMul x e1x)) (crMul y e1y),
     crAdd (crAdd a.2 (crMul x e1y)) (crMul y e1x))
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [cr_segCong_iff_sq]
    have hexp : crEquiv (crDistSq a z)
        (crMul (crAdd (crSq x) (crSq y)) (crAdd (crSq e1x) (crSq e1y))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add
          (.mul
            (.sub (.var 0) (.sub (.add (.var 0) (.mul (.var 2) (.var 4))) (.mul (.var 3) (.var 5))))
            (.sub (.var 0) (.sub (.add (.var 0) (.mul (.var 2) (.var 4)))
              (.mul (.var 3) (.var 5)))))
          (.mul
            (.sub (.var 1) (.add (.add (.var 1) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))))
            (.sub (.var 1) (.add (.add (.var 1) (.mul (.var 2) (.var 5)))
              (.mul (.var 3) (.var 4))))))
        (.mul (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))
              (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5))))
        ![a.1, a.2, x, y, e1x, e1y] fun v ↦ by simp; ring
    have hxy_r1 : crEquiv (crAdd (crSq x) (crSq y)) (crSq R₁) :=
      ((crEquiv_refl _).crAdd hy_sq).trans (CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.var 0) (.var 0)) (.sub (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))))
        (.mul (.var 1) (.var 1)) ![x, R₁] fun v ↦ by simp)
    exact ((hexp.trans ((hxy_r1.crMul he1_unit).trans (crMul_one (crSq R₁)))).trans
      (crDist_sq a b)).symm
  · rw [cr_segCong_iff_sq]
    have hcz_mul : crEquiv (crMul (crSq L) (crDistSq c z)) (crMul (crSq L) (crSq R₂)) := by
      have hid1 : crEquiv (crMul (crSq L) (crDistSq c z))
          (crAdd
            (crSq (crSub (crSub (crMul L c.1) (crMul L a.1))
              (crSub (crMul x (crMul L e1x)) (crMul y (crMul L e1y)))))
            (crSq (crSub (crSub (crMul L c.2) (crMul L a.2))
              (crAdd (crMul x (crMul L e1y)) (crMul y (crMul L e1x)))))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.mul (.var 0) (.var 0))
            (.add
              (.mul (.sub (.var 3) (.sub (.add (.var 1) (.mul (.var 5) (.var 7)))
                                         (.mul (.var 6) (.var 8))))
                    (.sub (.var 3) (.sub (.add (.var 1) (.mul (.var 5) (.var 7)))
                                         (.mul (.var 6) (.var 8)))))
              (.mul (.sub (.var 4) (.add (.add (.var 2) (.mul (.var 5) (.var 8)))
                                         (.mul (.var 6) (.var 7))))
                    (.sub (.var 4) (.add (.add (.var 2) (.mul (.var 5) (.var 8)))
                                         (.mul (.var 6) (.var 7)))))))
          (.add
            (.mul (.sub (.sub (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 1)))
                        (.sub (.mul (.var 5) (.mul (.var 0) (.var 7)))
                              (.mul (.var 6) (.mul (.var 0) (.var 8)))))
                  (.sub (.sub (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 1)))
                        (.sub (.mul (.var 5) (.mul (.var 0) (.var 7)))
                              (.mul (.var 6) (.mul (.var 0) (.var 8))))))
            (.mul (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 0) (.var 2)))
                        (.add (.mul (.var 5) (.mul (.var 0) (.var 8)))
                              (.mul (.var 6) (.mul (.var 0) (.var 7)))))
                  (.sub (.sub (.mul (.var 0) (.var 4)) (.mul (.var 0) (.var 2)))
                        (.add (.mul (.var 5) (.mul (.var 0) (.var 8)))
                              (.mul (.var 6) (.mul (.var 0) (.var 7)))))))
          ![L, a.1, a.2, c.1, c.2, x, y, e1x, e1y] fun v ↦ by simp; ring
      have hrep1 : crEquiv
          (crAdd
            (crSq (crSub (crSub (crMul L c.1) (crMul L a.1))
              (crSub (crMul x (crMul L e1x)) (crMul y (crMul L e1y)))))
            (crSq (crSub (crSub (crMul L c.2) (crMul L a.2))
              (crAdd (crMul x (crMul L e1y)) (crMul y (crMul L e1x))))))
          (crMul (crSq L) (crMul (crAdd (crSq (crSub L x)) (crSq y))
            (crAdd (crSq e1x) (crSq e1y)))) := by
        have hstep : crEquiv
            (crAdd
              (crSq (crSub (crSub (crMul L c.1) (crMul L a.1))
                (crSub (crMul x (crMul L e1x)) (crMul y (crMul L e1y)))))
              (crSq (crSub (crSub (crMul L c.2) (crMul L a.2))
                (crAdd (crMul x (crMul L e1y)) (crMul y (crMul L e1x))))))
            (crAdd
              (crSq (crSub (crMul L (crSub c.1 a.1))
                (crSub (crMul x (crSub c.1 a.1)) (crMul y (crSub c.2 a.2)))))
              (crSq (crSub (crMul L (crSub c.2 a.2))
                (crAdd (crMul x (crSub c.2 a.2)) (crMul y (crSub c.1 a.1)))))) :=
          (((CRPoly.crEquiv_of_evalRat_eq
              (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
              (.mul (.var 0) (.sub (.var 1) (.var 2))) ![L, c.1, a.1]
              fun v ↦ by simp; ring).crSub
              (((crEquiv_refl x).crMul hL_e1x).crSub ((crEquiv_refl y).crMul hL_e1y))).crSq).crAdd
            (((CRPoly.crEquiv_of_evalRat_eq
              (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
              (.mul (.var 0) (.sub (.var 1) (.var 2))) ![L, c.2, a.2]
              fun v ↦ by simp; ring).crSub
              (((crEquiv_refl x).crMul hL_e1y).crAdd ((crEquiv_refl y).crMul hL_e1x))).crSq)
        have hfac : crEquiv
            (crAdd
              (crSq (crSub (crMul L (crSub c.1 a.1))
                (crSub (crMul x (crSub c.1 a.1)) (crMul y (crSub c.2 a.2)))))
              (crSq (crSub (crMul L (crSub c.2 a.2))
                (crAdd (crMul x (crSub c.2 a.2)) (crMul y (crSub c.1 a.1))))))
            (crMul (crAdd (crSq (crSub L x)) (crSq y)) (crDistSq a c)) :=
          CRPoly.crEquiv_of_evalRat_eq
            (.add
              (.mul (.sub (.mul (.var 4) (.sub (.var 2) (.var 0)))
                          (.sub (.mul (.var 5) (.sub (.var 2) (.var 0)))
                                (.mul (.var 6) (.sub (.var 3) (.var 1)))))
                    (.sub (.mul (.var 4) (.sub (.var 2) (.var 0)))
                          (.sub (.mul (.var 5) (.sub (.var 2) (.var 0)))
                                (.mul (.var 6) (.sub (.var 3) (.var 1))))))
              (.mul (.sub (.mul (.var 4) (.sub (.var 3) (.var 1)))
                          (.add (.mul (.var 5) (.sub (.var 3) (.var 1)))
                                (.mul (.var 6) (.sub (.var 2) (.var 0)))))
                    (.sub (.mul (.var 4) (.sub (.var 3) (.var 1)))
                          (.add (.mul (.var 5) (.sub (.var 3) (.var 1)))
                                (.mul (.var 6) (.sub (.var 2) (.var 0)))))))
            (.mul (.add (.mul (.sub (.var 4) (.var 5)) (.sub (.var 4) (.var 5)))
                        (.mul (.var 6) (.var 6)))
                  (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
                        (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3)))))
            ![a.1, a.2, c.1, c.2, L, x, y] fun v ↦ by simp; ring
        have hunit2 : crEquiv (crMul (crAdd (crSq (crSub L x)) (crSq y)) (crDistSq a c))
            (crMul (crSq L) (crMul (crAdd (crSq (crSub L x)) (crSq y))
              (crAdd (crSq e1x) (crSq e1y)))) :=
          ((crEquiv_refl _).crMul (crDist_sq a c).symm).trans
            ((CRPoly.crEquiv_of_evalRat_eq
              (.mul (.var 0) (.mul (.var 1) (.var 1)))
              (.mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.const 1)))
              ![crAdd (crSq (crSub L x)) (crSq y), L] fun v ↦ by simp; ring).trans
              ((crEquiv_refl _).crMul ((crEquiv_refl _).crMul he1_unit.symm)))
        exact hstep.trans (hfac.trans hunit2)
      have hmid : crEquiv (crMul (crSq L) (crMul (crAdd (crSq (crSub L x)) (crSq y))
          (crAdd (crSq e1x) (crSq e1y)))) (crMul (crSq L) (crSq R₂)) := by
        have h1 : crEquiv (crAdd (crSq (crSub L x)) (crSq y)) (crSq R₂) := by
          have hy_r : crEquiv (crAdd (crSq (crSub L x)) (crSq y))
              (crSub (crAdd (crSq L) (crSq R₁)) (crMul twoL x)) :=
            ((crEquiv_refl _).crAdd hy_sq).trans (CRPoly.crEquiv_of_evalRat_eq
              (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
                    (.sub (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
              (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                    (.mul (.mul (.const 2) (.var 0)) (.var 2)))
              ![L, R₁, x] fun v ↦ by simp; ring)
          have hsub_eq : crEquiv (crSub (crAdd (crSq L) (crSq R₁)) (crMul twoL x)) (crSq R₂) :=
            ((crEquiv_refl _).crSub h2Lx).trans (CRPoly.crEquiv_of_evalRat_eq
              (.sub (.add (.mul (.var 2) (.var 2)) (.mul (.var 0) (.var 0)))
                    (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                          (.mul (.var 2) (.var 2))))
              (.mul (.var 1) (.var 1)) ![R₁, R₂, L] fun v ↦ by simp; ring)
          exact hy_r.trans hsub_eq
        exact (crEquiv_refl (crSq L)).crMul ((h1.crMul he1_unit).trans (crMul_one (crSq R₂)))
      exact hid1.trans (hrep1.trans hmid)
    have hsub0 : crEquiv (crMul (crSq L) (crSub (crDistSq c z) (crSq R₂))) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.sub (.var 1) (.var 2)))
        (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        ![crSq L, crDistSq c z, crSq R₂] fun v ↦ by simp; ring).trans
        ((hcz_mul.crSub (crEquiv_refl _)).trans (crSub_self _))
    have hcz_sq : crEquiv (crDistSq c z) (crSq R₂) :=
      crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero (crGt_mul_pos hL hL) hsub0)
    exact (hcz_sq.trans (crDist_sq c d)).symm
  · change crGt (crDet z a c) crZero
    have hdet_mul : crEquiv (crMul L (crDet z a c))
        (crMul (crSq L) (crMul y (crAdd (crSq e1x) (crSq e1y)))) := by
      have hid : crEquiv (crMul L (crDet z a c))
          (crSub
            (crMul (crSub a.1 z.1) (crMul L (crSub c.2 a.2)))
            (crMul (crSub a.2 z.2) (crMul L (crSub c.1 a.1)))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.mul (.var 0)
            (.sub
              (.mul (.sub (.var 1) (.var 5)) (.sub (.var 4) (.var 6)))
              (.mul (.sub (.var 2) (.var 6)) (.sub (.var 3) (.var 5)))))
          (.sub
            (.mul (.sub (.var 1) (.var 5)) (.mul (.var 0) (.sub (.var 4) (.var 2))))
            (.mul (.sub (.var 2) (.var 6)) (.mul (.var 0) (.sub (.var 3) (.var 1)))))
          ![L, a.1, a.2, c.1, c.2, z.1, z.2] fun v ↦ by simp; ring
      have hrep : crEquiv
          (crSub
            (crMul (crSub a.1 z.1) (crMul L (crSub c.2 a.2)))
            (crMul (crSub a.2 z.2) (crMul L (crSub c.1 a.1))))
          (crSub
            (crMul (crSub a.1 z.1) (crMul L (crMul L e1y)))
            (crMul (crSub a.2 z.2) (crMul L (crMul L e1x)))) :=
        ((crEquiv_refl _).crMul ((crEquiv_refl L).crMul hL_e1y.symm)).crSub
          ((crEquiv_refl _).crMul ((crEquiv_refl L).crMul hL_e1x.symm))
      have hfac : crEquiv
          (crSub
            (crMul (crSub a.1 (crSub (crAdd a.1 (crMul x e1x)) (crMul y e1y)))
              (crMul L (crMul L e1y)))
            (crMul (crSub a.2 (crAdd (crAdd a.2 (crMul x e1y)) (crMul y e1x)))
              (crMul L (crMul L e1x))))
          (crMul (crSq L) (crMul y (crAdd (crSq e1x) (crSq e1y)))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub
            (.mul (.sub (.var 1) (.sub (.add (.var 1) (.mul (.var 3) (.var 5)))
                                       (.mul (.var 4) (.var 6))))
                  (.mul (.var 0) (.mul (.var 0) (.var 6))))
            (.mul (.sub (.var 2) (.add (.add (.var 2) (.mul (.var 3) (.var 6)))
                                       (.mul (.var 4) (.var 5))))
                  (.mul (.var 0) (.mul (.var 0) (.var 5)))))
          (.mul (.mul (.var 0) (.var 0))
            (.mul (.var 4) (.add (.mul (.var 5) (.var 5)) (.mul (.var 6) (.var 6)))))
          ![L, a.1, a.2, x, y, e1x, e1y] fun v ↦ by simp; ring
      exact hid.trans (hrep.trans hfac)
    have hrhs : crGt (crMul (crSq L) (crMul y (crAdd (crSq e1x) (crSq e1y)))) crZero :=
      crGt_mul_pos (crGt_mul_pos hL hL)
        (crGt_mul_pos hy_pos (he1_unit.symm.crGt_left (crGt_ofRat_pos (by norm_num))))
    have hmul_pos : crGt (crMul L (crDet z a c)) (crMul L crZero) :=
      (crMul_zero L).symm.crGt_right (hdet_mul.symm.crGt_left hrhs)
    exact crGt_mul_cancel_left hL hmul_pos

/-- Constructive soundness of all 18 axioms (`U1`–`U13`, `C1`–`C5`) on Bickford's constructive real
plane `ConstructiveReal × ConstructiveReal` (`main.tex`, Section 6), proved directly over
`ConstructiveReal` without bouncing through Mathlib's classical `ℝ`. -/
instance constructiveRealPlaneModel :
    ConstructiveEuclideanPlane (ConstructiveReal × ConstructiveReal) where
  toConstructiveGeoSpace := constructiveRealGeoSpace
  axU1 := cr_axU1
  axU2 := cr_axU2
  axU3 := cr_axU3
  axU4 _ _ _ _ _ _ h1 h2 := crGt_of_crGt_crGe h1 h2
  axU5 _ _ _ _ _ _ h1 h2 := crGt_of_crGe_crGt h1 h2
  axU6 := cr_axU6
  axU7 a b c h := (crDet_cycle a b c).symm.crGt_left h
  axU8 := cr_axU8
  axU9 := cr_axU9
  axU10 := cr_axU10
  axU11 := cr_axU11
  axU12 := cr_axU12
  axU13 := cr_axU13
  axC1 := cr_axC1
  axC2 := cr_axC2
  axC3 := cr_axC3
  axC4 := cr_axC4
  axC5 := cr_axC5

/-! ### Constructive Intended-Domain Witnesses on `ConstructiveReal × ConstructiveReal` -/

private theorem crDistSq_rat_eq (x₁ y₁ x₂ y₂ r : ℚ) (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    crEquiv (crDist (crOfRat x₁, crOfRat y₁) (crOfRat x₂, crOfRat y₂)) (crOfRat r) := by
  refine (crSq_cong_iff (crDist_nonneg _ _) (crGe_ofRat_nonneg hr)).2 ?_
  have h1 := crDist_sq (crOfRat x₁, crOfRat y₁) (crOfRat x₂, crOfRat y₂)
  have h2 : crEquiv (crDistSq (crOfRat x₁, crOfRat y₁) (crOfRat x₂, crOfRat y₂))
      (crOfRat (r ^ 2)) :=
    (CRPoly.crEquiv_of_evalRat_eq
      (.add (.mul (.sub (.const x₁) (.const x₂)) (.sub (.const x₁) (.const x₂)))
            (.mul (.sub (.const y₁) (.const y₂)) (.sub (.const y₁) (.const y₂))))
      (.const ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) Fin.elim0
      fun _ ↦ by simp; ring).trans
      (by rw [hsq]; exact crEquiv_refl _)
  have h3 : crEquiv (crOfRat (r ^ 2)) (crSq (crOfRat r)) :=
    CRPoly.crEquiv_of_evalRat_eq (.const (r ^ 2)) (.mul (.const r) (.const r)) Fin.elim0
      fun _ ↦ by simp; ring
  exact h1.trans (h2.trans h3)

/-- Constructive joint non-vacuity witness on `ConstructiveReal × ConstructiveReal` (with
`constructiveRealPlaneModel`): the 5-5-6 isosceles triangle `a = (-3, 0)`, `b = (0, 4)`,
`c = (3, 0)` with internal angle bisector feet `x = (-15/11, 24/11)` and `y = (15/11, 24/11)`
satisfies every hypothesis of both `steiner_lehmus` and `parallelogram_exists`. -/
theorem cr_steiner_lehmus_witness :
    ∃ a b c x y : ConstructiveReal × ConstructiveReal,
      ptSegApart a b c ∧ sbet a x b ∧ sbet c y b ∧
      segCong a y c x ∧ angleCong x a y c a y ∧ angleCong y c x a c x ∧
      segCong a b c b := by
  let a : ConstructiveReal × ConstructiveReal := (crOfRat (-3), crOfRat 0)
  let b : ConstructiveReal × ConstructiveReal := (crOfRat 0, crOfRat 4)
  let c : ConstructiveReal × ConstructiveReal := (crOfRat 3, crOfRat 0)
  let x : ConstructiveReal × ConstructiveReal := (crOfRat (-15 / 11), crOfRat (24 / 11))
  let y : ConstructiveReal × ConstructiveReal := (crOfRat (15 / 11), crOfRat (24 / 11))
  have hnc : ptSegApart a b c := by
    rw [cr_ptSegApart_iff]
    right
    have hid : crEquiv (crNeg (crDet a b c)) (crOfRat 24) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.neg (.sub (.mul (.sub (.const 0) (.const (-3))) (.sub (.const 0) (.const 0)))
                    (.mul (.sub (.const 4) (.const 0)) (.sub (.const 3) (.const (-3))))))
        (.const 24) Fin.elim0 fun _ ↦ by simp; norm_num
    exact hid.symm.crGt_left (crGt_ofRat_pos (by norm_num))
  have hbet_axb : bet a x b := by
    refine cr_bet_of_lerp (t := crOfRat (6 / 11)) (crGe_ofRat_nonneg (by norm_num))
      (by
        have h : crEquiv (crSub crOne (crOfRat (6 / 11))) (crOfRat (5 / 11)) :=
          CRPoly.crEquiv_of_evalRat_eq (.sub (.const 1) (.const (6 / 11))) (.const (5 / 11))
            Fin.elim0 fun _ ↦ by simp; norm_num
        exact (crGe_sub_iff _ _).2 (h.symm.crGe_left (crGe_ofRat_nonneg (by norm_num))))
      ⟨CRPoly.crEquiv_of_evalRat_eq (.const (-15 / 11))
          (.add (.mul (.sub (.const 1) (.const (6 / 11))) (.const (-3)))
                (.mul (.const (6 / 11)) (.const 0))) Fin.elim0
          fun _ ↦ by simp; norm_num,
       CRPoly.crEquiv_of_evalRat_eq (.const (24 / 11))
          (.add (.mul (.sub (.const 1) (.const (6 / 11))) (.const 0))
                (.mul (.const (6 / 11)) (.const 4))) Fin.elim0
          fun _ ↦ by simp; norm_num⟩
  have hbet_cyb : bet c y b := by
    refine cr_bet_of_lerp (t := crOfRat (6 / 11)) (crGe_ofRat_nonneg (by norm_num))
      (by
        have h : crEquiv (crSub crOne (crOfRat (6 / 11))) (crOfRat (5 / 11)) :=
          CRPoly.crEquiv_of_evalRat_eq (.sub (.const 1) (.const (6 / 11))) (.const (5 / 11))
            Fin.elim0 fun _ ↦ by simp; norm_num
        exact (crGe_sub_iff _ _).2 (h.symm.crGe_left (crGe_ofRat_nonneg (by norm_num))))
      ⟨CRPoly.crEquiv_of_evalRat_eq (.const (15 / 11))
          (.add (.mul (.sub (.const 1) (.const (6 / 11))) (.const 3))
                (.mul (.const (6 / 11)) (.const 0))) Fin.elim0
          fun _ ↦ by simp; norm_num,
       CRPoly.crEquiv_of_evalRat_eq (.const (24 / 11))
          (.add (.mul (.sub (.const 1) (.const (6 / 11))) (.const 0))
                (.mul (.const (6 / 11)) (.const 4))) Fin.elim0
          fun _ ↦ by simp; norm_num⟩
  have hpt_rat : ∀ x₁ y₁ x₂ y₂ : ℚ, x₁ ≠ x₂ ∨ y₁ ≠ y₂ →
      ptApart (crOfRat x₁, crOfRat y₁) (crOfRat x₂, crOfRat y₂) := by
    intro x₁ y₁ x₂ y₂ hne
    rw [cr_ptApart_iff_sq]
    have hsq_pos : 0 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
      rcases hne with h | h
      · have hx : 0 < (x₁ - x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 h)
        exact add_pos_of_pos_of_nonneg hx (sq_nonneg _)
      · have hy : 0 < (y₁ - y₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 h)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) hy
    have heq : crEquiv (crDistSq (crOfRat x₁, crOfRat y₁) (crOfRat x₂, crOfRat y₂))
        (crOfRat ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.sub (.const x₁) (.const x₂)) (.sub (.const x₁) (.const x₂)))
              (.mul (.sub (.const y₁) (.const y₂)) (.sub (.const y₁) (.const y₂))))
        (.const ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) Fin.elim0
        fun _ ↦ by simp; ring
    exact heq.symm.crGt_left (crGt_ofRat_pos hsq_pos)
  have hap_ax : ptApart a x := hpt_rat (-3) 0 (-15 / 11) (24 / 11) (Or.inl (by norm_num))
  have hap_xb : ptApart x b := hpt_rat (-15 / 11) (24 / 11) 0 4 (Or.inl (by norm_num))
  have hap_cy : ptApart c y := hpt_rat 3 0 (15 / 11) (24 / 11) (Or.inl (by norm_num))
  have hap_yb : ptApart y b := hpt_rat (15 / 11) (24 / 11) 0 4 (Or.inl (by norm_num))
  have hap_ay : ptApart a y := hpt_rat (-3) 0 (15 / 11) (24 / 11) (Or.inl (by norm_num))
  have hap_cx : ptApart c x := hpt_rat 3 0 (-15 / 11) (24 / 11) (Or.inl (by norm_num))
  have hap_ac : ptApart a c := hpt_rat (-3) 0 3 0 (Or.inl (by norm_num))
  have hay_cx : segCong a y c x := by
    rw [cr_segCong_iff_sq]
    exact CRPoly.crEquiv_of_evalRat_eq
      (.add (.mul (.sub (.const (-3)) (.const (15 / 11))) (.sub (.const (-3)) (.const (15 / 11))))
            (.mul (.sub (.const 0) (.const (24 / 11))) (.sub (.const 0) (.const (24 / 11)))))
      (.add (.mul (.sub (.const 3) (.const (-15 / 11))) (.sub (.const 3) (.const (-15 / 11))))
            (.mul (.sub (.const 0) (.const (24 / 11))) (.sub (.const 0) (.const (24 / 11)))))
      Fin.elim0 fun _ ↦ by simp; norm_num
  have hbisA : angleCong x a y c a y := by
    let a' : ConstructiveReal × ConstructiveReal := (crOfRat (3 / 5), crOfRat (24 / 5))
    refine ⟨ptApart_symm hap_ax, hap_ay, ptApart_symm hap_ac, hap_ay,
      a', y, c, y, ?_, bet_self_right a y, bet_self_right a c, bet_self_right a y,
      ?_, segCong_refl a y, ?_⟩
    · refine cr_bet_of_lerp (t := crOfRat (5 / 11)) (crGe_ofRat_nonneg (by norm_num))
        (by
          have h : crEquiv (crSub crOne (crOfRat (5 / 11))) (crOfRat (6 / 11)) :=
            CRPoly.crEquiv_of_evalRat_eq (.sub (.const 1) (.const (5 / 11))) (.const (6 / 11))
              Fin.elim0 fun _ ↦ by simp; norm_num
          exact (crGe_sub_iff _ _).2 (h.symm.crGe_left (crGe_ofRat_nonneg (by norm_num))))
        ⟨CRPoly.crEquiv_of_evalRat_eq (.const (-15 / 11))
            (.add (.mul (.sub (.const 1) (.const (5 / 11))) (.const (-3)))
                  (.mul (.const (5 / 11)) (.const (3 / 5)))) Fin.elim0
            fun _ ↦ by simp; norm_num,
         CRPoly.crEquiv_of_evalRat_eq (.const (24 / 11))
            (.add (.mul (.sub (.const 1) (.const (5 / 11))) (.const 0))
                  (.mul (.const (5 / 11)) (.const (24 / 5)))) Fin.elim0
            fun _ ↦ by simp⟩
    · rw [cr_segCong_iff]
      exact (crDistSq_rat_eq (-3) 0 (3 / 5) (24 / 5) 6 (by norm_num) (by norm_num)).trans
        (crDistSq_rat_eq (-3) 0 3 0 6 (by norm_num) (by norm_num)).symm
    · rw [cr_segCong_iff]
      exact (crDistSq_rat_eq (3 / 5) (24 / 5) (15 / 11) (24 / 11) (30 / 11)
        (by norm_num) (by norm_num)).trans
        (crDistSq_rat_eq 3 0 (15 / 11) (24 / 11) (30 / 11) (by norm_num) (by norm_num)).symm
  have hbisC : angleCong y c x a c x := by
    let c' : ConstructiveReal × ConstructiveReal := (crOfRat (-3 / 5), crOfRat (24 / 5))
    refine ⟨ptApart_symm hap_cy, hap_cx, hap_ac, hap_cx,
      c', x, a, x, ?_, bet_self_right c x, bet_self_right c a, bet_self_right c x,
      ?_, segCong_refl c x, ?_⟩
    · refine cr_bet_of_lerp (t := crOfRat (5 / 11)) (crGe_ofRat_nonneg (by norm_num))
        (by
          have h : crEquiv (crSub crOne (crOfRat (5 / 11))) (crOfRat (6 / 11)) :=
            CRPoly.crEquiv_of_evalRat_eq (.sub (.const 1) (.const (5 / 11))) (.const (6 / 11))
              Fin.elim0 fun _ ↦ by simp; norm_num
          exact (crGe_sub_iff _ _).2 (h.symm.crGe_left (crGe_ofRat_nonneg (by norm_num))))
        ⟨CRPoly.crEquiv_of_evalRat_eq (.const (15 / 11))
            (.add (.mul (.sub (.const 1) (.const (5 / 11))) (.const 3))
                  (.mul (.const (5 / 11)) (.const (-3 / 5)))) Fin.elim0
            fun _ ↦ by simp; norm_num,
         CRPoly.crEquiv_of_evalRat_eq (.const (24 / 11))
            (.add (.mul (.sub (.const 1) (.const (5 / 11))) (.const 0))
                  (.mul (.const (5 / 11)) (.const (24 / 5)))) Fin.elim0
            fun _ ↦ by simp⟩
    · rw [cr_segCong_iff]
      exact (crDistSq_rat_eq 3 0 (-3 / 5) (24 / 5) 6 (by norm_num) (by norm_num)).trans
        (crDistSq_rat_eq 3 0 (-3) 0 6 (by norm_num) (by norm_num)).symm
    · rw [cr_segCong_iff]
      exact (crDistSq_rat_eq (-3 / 5) (24 / 5) (-15 / 11) (24 / 11) (30 / 11)
        (by norm_num) (by norm_num)).trans
        (crDistSq_rat_eq (-3) 0 (-15 / 11) (24 / 11) (30 / 11) (by norm_num) (by norm_num)).symm
  have hab_cb : segCong a b c b := by
    rw [cr_segCong_iff]
    exact (crDistSq_rat_eq (-3) 0 0 4 5 (by norm_num) (by norm_num)).trans
      (crDistSq_rat_eq 3 0 0 4 5 (by norm_num) (by norm_num)).symm
  exact ⟨a, b, c, x, y, hnc, ⟨hbet_axb, hap_ax, hap_xb⟩, ⟨hbet_cyb, hap_cy, hap_yb⟩,
    hay_cx, hbisA, hbisC, hab_cb⟩

/-- Nontriviality witness on `ConstructiveReal × ConstructiveReal`: the conclusion `segCong a b c b`
of `steiner_lehmus` holds on congruent non-degenerate points and fails on non-congruent points
`(0, 0), (1, 0), (3, 0)`. -/
theorem cr_steiner_lehmus_conclusion_nontrivial :
    (∃ a b c : ConstructiveReal × ConstructiveReal, ptSegApart a b c ∧ segCong a b c b) ∧
      (∃ a b c : ConstructiveReal × ConstructiveReal, ¬segCong a b c b) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, c, _, _, hnc, _, _, _, _, _, hcong⟩ := cr_steiner_lehmus_witness
    exact ⟨a, b, c, hnc, hcong⟩
  · refine ⟨(crOfRat 0, crOfRat 0), (crOfRat 1, crOfRat 0), (crOfRat 3, crOfRat 0), ?_⟩
    rw [cr_segCong_iff_sq]
    intro h
    have h1 : crEquiv (crDistSq (crOfRat 0, crOfRat 0) (crOfRat 1, crOfRat 0)) (crOfRat 1) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.sub (.const 0) (.const 1)) (.sub (.const 0) (.const 1)))
              (.mul (.sub (.const 0) (.const 0)) (.sub (.const 0) (.const 0))))
        (.const 1) Fin.elim0 fun _ ↦ by simp
    have h4 : crEquiv (crDistSq (crOfRat 3, crOfRat 0) (crOfRat 1, crOfRat 0)) (crOfRat 4) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.add (.mul (.sub (.const 3) (.const 1)) (.sub (.const 3) (.const 1)))
              (.mul (.sub (.const 0) (.const 0)) (.sub (.const 0) (.const 0))))
        (.const 4) Fin.elim0 fun _ ↦ by simp; norm_num
    have hgt : crGt (crOfRat 4) (crOfRat 1) :=
      crGt_of_approx_sep (by norm_num : (0 : ℚ) < 3) (N := 0) fun _ _ ↦ by
        simp [crApprox_crOfRat]; norm_num
    have hgt' := h4.symm.crGt_left (h1.symm.crGt_right hgt)
    exact h.2 hgt'

end Papers.arxiv_2112_11182

end
