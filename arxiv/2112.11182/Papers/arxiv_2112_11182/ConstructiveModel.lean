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

public import Papers.arxiv_2112_11182.ConstructiveRealAlgebra
public import Papers.arxiv_2112_11182.SteinerLehmus

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructive Soundness Model on `ConstructiveReal × ConstructiveReal`

This module formalizes the constructive Euclidean plane model on
`ConstructiveReal × ConstructiveReal` (`main.tex`, Section 6, `def:consR`), defining `crDist`,
`crDet`, `constructiveRealGeoSpace`, and proving all 18 axioms `U1`–`U13` and `C1`–`C5` of
`ConstructiveEuclideanPlane` constructively directly on `ConstructiveReal` without bouncing through
Mathlib's classical real numbers `ℝ`, `Real.sqrt`, or `euclideanPlaneModel`.
-/

public section

namespace Papers.arxiv_2112_11182

/-! ### Constructive Distance, Orientation Determinant, and Geometric Space -/

/-- Squared constructive Euclidean distance between two constructive real plane points. -/
@[expose] def crDistSq (a b : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  crAdd (crSq (crSub a.1 b.1)) (crSq (crSub a.2 b.2))

/-- Constructive real Euclidean distance between two constructive real plane points. -/
@[expose] def crDist (a b : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  crSqrt (crDistSq a b)

/-- Constructive real `3 × 3` orientation determinant of three constructive real plane points
(`main.tex:620-626`). -/
@[expose] def crDet (a b c : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  crSub (crMul (crSub b.1 a.1) (crSub c.2 a.2)) (crMul (crSub b.2 a.2) (crSub c.1 a.1))

/-- Constructive geometric space on `ConstructiveReal × ConstructiveReal` using Bickford's
`crGt` (`def:consR`) and determinant orientation (`main.tex:620-626`). -/
@[expose, instance_reducible]
def constructiveRealGeoSpace :
    ConstructiveGeoSpace (ConstructiveReal × ConstructiveReal) where
  segGtSet := {p | crGt (crDist p.1 p.2.1) (crDist p.2.2.1 p.2.2.2)}
  leftSet := {p | crGt (crDet p.1 p.2.1 p.2.2) crZero}

/-! ### Basic Metric, Equivalence, and Determinant Lemmas -/

theorem crDistSq_nonneg (a b : ConstructiveReal × ConstructiveReal) :
    crGe (crDistSq a b) crZero :=
  (crAdd_zero crZero).crGe_right
    (crGe_add_ge (crGe_sq_nonneg (crSub a.1 b.1)) (crGe_sq_nonneg (crSub a.2 b.2)))

theorem crDist_nonneg (a b : ConstructiveReal × ConstructiveReal) :
    crGe (crDist a b) crZero :=
  crSqrt_nonneg (crDistSq a b)

theorem crDist_sq (a b : ConstructiveReal × ConstructiveReal) :
    crEquiv (crSq (crDist a b)) (crDistSq a b) :=
  crSqrt_sq (crDistSq_nonneg a b)

theorem crDistSq_symm (a b : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDistSq a b) (crDistSq b a) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
          (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
    (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 2) (.var 0)))
          (.mul (.sub (.var 3) (.var 1)) (.sub (.var 3) (.var 1))))
    ![a.1, a.2, b.1, b.2]
    fun v ↦ by simp; ring

theorem crDist_symm (a b : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDist a b) (crDist b a) :=
  (crDistSq_symm a b).crSqrt

theorem crDistSq_self (a : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDistSq a a) crZero :=
  (CRPoly.crEquiv_of_evalRat_eq
    (.add (.mul (.sub (.var 0) (.var 0)) (.sub (.var 0) (.var 0)))
          (.mul (.sub (.var 1) (.var 1)) (.sub (.var 1) (.var 1))))
    (.const 0) ![a.1, a.2] fun v ↦ by simp).trans
    crZero_equiv_ofRat.symm

theorem crDist_self (a : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDist a a) crZero :=
  (crSq_cong_iff (crDist_nonneg a a) (crGe_refl crZero)).2
    ((crDist_sq a a).trans ((crDistSq_self a).trans (crMul_zero crZero).symm))

theorem cr_ptApart_iff (a b : ConstructiveReal × ConstructiveReal) :
    @ptApart _ constructiveRealGeoSpace a b ↔ crGt (crDist a b) crZero := by
  change crGt (crDist a b) (crDist a a) ↔ crGt (crDist a b) crZero
  exact ⟨fun h ↦ (crDist_self a).crGt_right h, fun h ↦ (crDist_self a).symm.crGt_right h⟩

theorem cr_ptApart_iff_sq (a b : ConstructiveReal × ConstructiveReal) :
    @ptApart _ constructiveRealGeoSpace a b ↔ crGt (crDistSq a b) crZero :=
  (cr_ptApart_iff a b).trans (crSqrt_gt_zero_iff (crDistSq_nonneg a b))

theorem cr_segGe_iff (a b c d : ConstructiveReal × ConstructiveReal) :
    @segGe _ constructiveRealGeoSpace a b c d ↔ crGe (crDist a b) (crDist c d) :=
  Iff.rfl

theorem cr_segGe_iff_sq (a b c d : ConstructiveReal × ConstructiveReal) :
    @segGe _ constructiveRealGeoSpace a b c d ↔ crGe (crDistSq a b) (crDistSq c d) :=
  crSqrt_ge_iff (crDistSq_nonneg a b) (crDistSq_nonneg c d)

theorem cr_segCong_iff (a b c d : ConstructiveReal × ConstructiveReal) :
    @segCong _ constructiveRealGeoSpace a b c d ↔ crEquiv (crDist a b) (crDist c d) := by
  change ¬(crGt (crDist a b) (crDist c d) ∨ crGt (crDist c d) (crDist a b)) ↔
    ¬crGt (crDist a b) (crDist c d) ∧ ¬crGt (crDist c d) (crDist a b)
  exact not_or

theorem cr_segCong_iff_sq (a b c d : ConstructiveReal × ConstructiveReal) :
    @segCong _ constructiveRealGeoSpace a b c d ↔ crEquiv (crDistSq a b) (crDistSq c d) :=
  (cr_segCong_iff a b c d).trans
    ⟨fun h ↦ (crDist_sq a b).symm.trans
      (((crSq_cong_iff (crDist_nonneg a b) (crDist_nonneg c d)).1 h).trans (crDist_sq c d)),
     fun h ↦ h.crSqrt⟩

theorem crDet_swap₂₃ (a b c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDet a c b) (crNeg (crDet a b c)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.sub (.mul (.sub (.var 4) (.var 0)) (.sub (.var 3) (.var 1)))
          (.mul (.sub (.var 5) (.var 1)) (.sub (.var 2) (.var 0))))
    (.neg (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
                (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))))
    ![a.1, a.2, b.1, b.2, c.1, c.2]
    fun v ↦ by simp; ring

theorem crDet_cycle (a b c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDet b c a) (crDet a b c) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.sub (.mul (.sub (.var 4) (.var 2)) (.sub (.var 1) (.var 3)))
          (.mul (.sub (.var 5) (.var 3)) (.sub (.var 0) (.var 2))))
    (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
          (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0))))
    ![a.1, a.2, b.1, b.2, c.1, c.2]
    fun v ↦ by simp; ring

theorem cr_ptSegApart_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @ptSegApart _ constructiveRealGeoSpace a b c ↔
      crGt (crDet a b c) crZero ∨ crGt (crNeg (crDet a b c)) crZero := by
  change crGt (crDet a b c) crZero ∨ crGt (crDet a c b) crZero ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ((crDet_swap₂₃ a b c).crGt_left h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ((crDet_swap₂₃ a b c).symm.crGt_left h)

theorem cr_col_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @col _ constructiveRealGeoSpace a b c ↔ crEquiv (crDet a b c) crZero := by
  change ¬@ptSegApart _ constructiveRealGeoSpace a b c ↔ crEquiv (crDet a b c) crZero
  rw [cr_ptSegApart_iff]
  have hz : crEquiv crZero (crNeg crZero) :=
    (crZero_equiv_ofRat.trans
      (CRPoly.crEquiv_of_evalRat_eq (.const 0) (.neg (.const 0)) Fin.elim0
        fun _ ↦ by simp)).trans crZero_equiv_ofRat.symm.crNeg
  have hneg : crGt (crNeg (crDet a b c)) crZero ↔ crGt crZero (crDet a b c) := by
    constructor
    · intro h
      exact (crGt_neg_iff _ _).1 (hz.crGt_right h)
    · intro h
      exact hz.symm.crGt_right ((crGt_neg_iff _ _).2 h)
  rw [hneg]
  constructor
  · intro h
    exact ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h1 h
    · exact h2 h

/-! ### Coordinate Equivalence, Cauchy–Schwarz, and Triangle Inequality -/

/-- Coordinatewise equivalence of points in `ConstructiveReal × ConstructiveReal`. -/
@[expose] def crPtEq (p q : ConstructiveReal × ConstructiveReal) : Prop :=
  crEquiv p.1 q.1 ∧ crEquiv p.2 q.2

theorem crPtEq_symm {p q : ConstructiveReal × ConstructiveReal} (h : crPtEq p q) :
    crPtEq q p :=
  ⟨crEquiv_symm h.1, crEquiv_symm h.2⟩

theorem crPtEq.crDistSq_left {p q r : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDistSq p r) (crDistSq q r) :=
  ((h.1.crSub (crEquiv_refl r.1)).crSq).crAdd ((h.2.crSub (crEquiv_refl r.2)).crSq)

theorem crPtEq.crDistSq_right {p q r : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDistSq r p) (crDistSq r q) :=
  (((crEquiv_refl r.1).crSub h.1).crSq).crAdd (((crEquiv_refl r.2).crSub h.2).crSq)

theorem crPtEq.crDist_left {p q r : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDist p r) (crDist q r) :=
  h.crDistSq_left.crSqrt

theorem crPtEq.crDist_right {p q r : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDist r p) (crDist r q) :=
  h.crDistSq_right.crSqrt

theorem crPtEq.crDet₁ {p q b c : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDet p b c) (crDet q b c) :=
  (((crEquiv_refl b.1).crSub h.1).crMul ((crEquiv_refl c.2).crSub h.2)).crSub
    (((crEquiv_refl b.2).crSub h.2).crMul ((crEquiv_refl c.1).crSub h.1))

theorem crPtEq.crDet₂ {a p q c : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDet a p c) (crDet a q c) :=
  ((h.1.crSub (crEquiv_refl a.1)).crMul (crEquiv_refl _)).crSub
    ((h.2.crSub (crEquiv_refl a.2)).crMul (crEquiv_refl _))

theorem crPtEq.crDet₃ {a b p q : ConstructiveReal × ConstructiveReal}
    (h : crPtEq p q) : crEquiv (crDet a b p) (crDet a b q) :=
  ((crEquiv_refl _).crMul (h.2.crSub (crEquiv_refl a.2))).crSub
    ((crEquiv_refl _).crMul (h.1.crSub (crEquiv_refl a.1)))

theorem crEquiv_zero_of_sq_add_sq_zero {x y : ConstructiveReal}
    (h : crEquiv (crAdd (crSq x) (crSq y)) crZero) : crEquiv x crZero ∧ crEquiv y crZero := by
  have hx0 : crEquiv (crSq x) crZero := by
    refine ⟨fun hgt ↦ h.1 ?_, crGe_sq_nonneg x⟩
    exact (crAdd_zero crZero).crGt_right (crGt_add_nonneg hgt (crGe_sq_nonneg y))
  have hy0 : crEquiv (crSq y) crZero := by
    refine ⟨fun hgt ↦ h.1 ?_, crGe_sq_nonneg y⟩
    exact (crZero_add crZero).crGt_right
      ((crAdd_comm (crSq y) (crSq x)).crGt_left (crGt_add_nonneg hgt (crGe_sq_nonneg x)))
  have hax : crEquiv (crAbs x) crZero :=
    (crSq_cong_iff (crAbs_nonneg x) (crGe_refl crZero)).2
      ((crAbs_sq x).trans (hx0.trans (crMul_zero crZero).symm))
  have hay : crEquiv (crAbs y) crZero :=
    (crSq_cong_iff (crAbs_nonneg y) (crGe_refl crZero)).2
      ((crAbs_sq y).trans (hy0.trans (crMul_zero crZero).symm))
  have hx : crEquiv x crZero := by
    refine ⟨fun hp ↦ hax.1 ((crAbs_gt_zero_iff x).2 (Or.inl hp)), fun hn ↦ hax.1 ?_⟩
    have hz : crEquiv (crNeg (crOfRat 0)) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq (.neg (.const 0)) (.const 0) Fin.elim0
        fun _ ↦ by simp).trans crZero_equiv_ofRat.symm
    have h1 := crZero_equiv_ofRat.crNeg.trans hz
    exact (crAbs_gt_zero_iff x).2 (Or.inr (h1.crGt_right ((crGt_neg_iff _ _).2 hn)))
  have hy : crEquiv y crZero := by
    refine ⟨fun hp ↦ hay.1 ((crAbs_gt_zero_iff y).2 (Or.inl hp)), fun hn ↦ hay.1 ?_⟩
    have hz : crEquiv (crNeg (crOfRat 0)) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq (.neg (.const 0)) (.const 0) Fin.elim0
        fun _ ↦ by simp).trans crZero_equiv_ofRat.symm
    have h1 := crZero_equiv_ofRat.crNeg.trans hz
    exact (crAbs_gt_zero_iff y).2 (Or.inr (h1.crGt_right ((crGt_neg_iff _ _).2 hn)))
  exact ⟨hx, hy⟩

theorem crPtEq_of_crDistSq_zero {a b : ConstructiveReal × ConstructiveReal}
    (h : crEquiv (crDistSq a b) crZero) : crPtEq a b := by
  obtain ⟨h1, h2⟩ := crEquiv_zero_of_sq_add_sq_zero h
  exact ⟨crEquiv_of_crSub_zero h1, crEquiv_of_crSub_zero h2⟩

/-- Constructive 2D Euclidean inner product `u₁ v₁ + u₂ v₂`. -/
@[expose] def crDot (u v : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  crAdd (crMul u.1 v.1) (crMul u.2 v.2)

/-- Coordinatewise vector difference `a - b` in `ConstructiveReal × ConstructiveReal`. -/
@[expose] def crVecSub (a b : ConstructiveReal × ConstructiveReal) :
    ConstructiveReal × ConstructiveReal :=
  (crSub a.1 b.1, crSub a.2 b.2)

theorem crDet_sq_add_dot_sq (a b c : ConstructiveReal × ConstructiveReal) :
    crEquiv
      (crAdd (crSq (crDet a b c)) (crSq (crDot (crVecSub b a) (crVecSub c b))))
      (crMul (crDistSq a b) (crDistSq b c)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add
      (.mul
        (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0))))
        (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))))
      (.mul
        (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 4) (.var 2)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 5) (.var 3))))
        (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 4) (.var 2)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 5) (.var 3))))))
    (.mul
      (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
            (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
      (.add (.mul (.sub (.var 2) (.var 4)) (.sub (.var 2) (.var 4)))
            (.mul (.sub (.var 3) (.var 5)) (.sub (.var 3) (.var 5)))))
    ![a.1, a.2, b.1, b.2, c.1, c.2]
    fun v ↦ by simp; ring

theorem crDistSq_triangle_identity (a b c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDistSq a c)
      (crAdd (crAdd (crDistSq a b) (crDistSq b c))
        (crMul (crOfRat 2) (crDot (crVecSub b a) (crVecSub c b)))) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add (.mul (.sub (.var 0) (.var 4)) (.sub (.var 0) (.var 4)))
          (.mul (.sub (.var 1) (.var 5)) (.sub (.var 1) (.var 5))))
    (.add
      (.add
        (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
              (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
        (.add (.mul (.sub (.var 2) (.var 4)) (.sub (.var 2) (.var 4)))
              (.mul (.sub (.var 3) (.var 5)) (.sub (.var 3) (.var 5)))))
      (.mul (.const 2)
        (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 4) (.var 2)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 5) (.var 3))))))
    ![a.1, a.2, b.1, b.2, c.1, c.2]
    fun v ↦ by simp; ring

theorem crDist_triangle (a b c : ConstructiveReal × ConstructiveReal) :
    crGe (crAdd (crDist a b) (crDist b c)) (crDist a c) := by
  have hsum_nn : crGe (crAdd (crDist a b) (crDist b c)) crZero :=
    (crAdd_zero crZero).crGe_right (crGe_add_ge (crDist_nonneg a b) (crDist_nonneg b c))
  rw [crSq_ge_iff hsum_nn (crDist_nonneg a c)]
  set dot := crDot (crVecSub b a) (crVecSub c b)
  have hcs_sq : crGe (crSq (crMul (crDist a b) (crDist b c))) (crSq dot) := by
    have hmul_sq : crEquiv (crSq (crMul (crDist a b) (crDist b c)))
        (crMul (crSq (crDist a b)) (crSq (crDist b c))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        ![crDist a b, crDist b c] fun v ↦ by simp; ring
    have hprod : crEquiv (crMul (crSq (crDist a b)) (crSq (crDist b c)))
        (crMul (crDistSq a b) (crDistSq b c)) :=
      (crDist_sq a b).crMul (crDist_sq b c)
    have hge : crGe (crAdd (crSq (crDet a b c)) (crSq dot)) (crSq dot) :=
      (crZero_add (crSq dot)).crGe_right
        (crGe_add_right (crGe_sq_nonneg (crDet a b c)) (crSq dot))
    exact (hmul_sq.trans (hprod.trans (crDet_sq_add_dot_sq a b c).symm)).symm.crGe_left hge
  have hcs_abs : crGe (crMul (crDist a b) (crDist b c)) (crAbs dot) := by
    rw [crSq_ge_iff (crGe_mul_nonneg (crDist_nonneg a b) (crDist_nonneg b c)) (crAbs_nonneg dot)]
    exact (crAbs_sq dot).symm.crGe_right hcs_sq
  have hcs : crGe (crMul (crDist a b) (crDist b c)) dot :=
    crGe_trans hcs_abs (crAbs_ge_self dot)
  have hsq_sum : crEquiv (crSq (crAdd (crDist a b) (crDist b c)))
      (crAdd (crAdd (crSq (crDist a b)) (crSq (crDist b c)))
        (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c)))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.mul (.const 2) (.mul (.var 0) (.var 1))))
      ![crDist a b, crDist b c] fun v ↦ by simp; ring
  have hsq_dist_sum : crEquiv
      (crAdd (crAdd (crSq (crDist a b)) (crSq (crDist b c)))
        (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c))))
      (crAdd (crAdd (crDistSq a b) (crDistSq b c))
        (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c)))) :=
    (((crDist_sq a b).crAdd (crDist_sq b c)).crAdd (crEquiv_refl _))
  have hmul2 : crGe (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c)))
      (crMul (crOfRat 2) dot) := by
    have hsub_nn : crGe (crSub (crMul (crDist a b) (crDist b c)) dot) crZero :=
      (crGe_sub_iff _ _).1 hcs
    have h2 : crGe (crOfRat 2) crZero := crGe_ofRat_nonneg (by norm_num)
    have hprod_nn := crGe_mul_nonneg h2 hsub_nn
    have hid : crEquiv (crMul (crOfRat 2) (crSub (crMul (crDist a b) (crDist b c)) dot))
        (crSub (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c))) (crMul (crOfRat 2) dot)) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.const 2) (.sub (.var 0) (.var 1)))
        (.sub (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1)))
        ![crMul (crDist a b) (crDist b c), dot] fun v ↦ by simp; ring
    exact (crGe_sub_iff _ _).2 (hid.crGe_left hprod_nn)
  have hge_rhs : crGe
      (crAdd (crAdd (crDistSq a b) (crDistSq b c))
        (crMul (crOfRat 2) (crMul (crDist a b) (crDist b c))))
      (crAdd (crAdd (crDistSq a b) (crDistSq b c)) (crMul (crOfRat 2) dot)) :=
    crGe_add_left _ hmul2
  exact (hsq_sum.trans hsq_dist_sum).symm.crGe_left
    ((crDist_sq a c).symm.crGe_right
      ((crDistSq_triangle_identity a b c).symm.crGe_right hge_rhs))

/-! ### Affine Linear Interpolation and Betweenness Characterization -/

/-- Affine linear interpolation `(1 - t) a + t c` on `ConstructiveReal × ConstructiveReal`. -/
@[expose] def crLerp (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) : ConstructiveReal × ConstructiveReal :=
  (crAdd (crMul (crSub crOne t) a.1) (crMul t c.1),
   crAdd (crMul (crSub crOne t) a.2) (crMul t c.2))

theorem crDet_lerp_middle (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDet a (crLerp t a c) c) crZero :=
  (CRPoly.crEquiv_of_evalRat_eq
    (.sub
      (.mul
        (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 3)))
              (.var 1))
        (.sub (.var 4) (.var 2)))
      (.mul
        (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 4)))
              (.var 2))
        (.sub (.var 3) (.var 1))))
    (.const 0) ![t, a.1, a.2, c.1, c.2] fun v ↦ by simp; ring).trans
    crZero_equiv_ofRat.symm

theorem crDistSq_lerp_left (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDistSq a (crLerp t a c)) (crMul (crSq t) (crDistSq a c)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add
      (.mul
        (.sub (.var 1)
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 3))))
        (.sub (.var 1)
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 3)))))
      (.mul
        (.sub (.var 2)
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 4))))
        (.sub (.var 2)
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 4))))))
    (.mul (.mul (.var 0) (.var 0))
      (.add (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3)))
            (.mul (.sub (.var 2) (.var 4)) (.sub (.var 2) (.var 4)))))
    ![t, a.1, a.2, c.1, c.2] fun v ↦ by simp; ring

theorem crDistSq_lerp_right (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDistSq (crLerp t a c) c) (crMul (crSq (crSub crOne t)) (crDistSq a c)) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.add
      (.mul
        (.sub
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 3)))
          (.var 3))
        (.sub
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 1)) (.mul (.var 0) (.var 3)))
          (.var 3)))
      (.mul
        (.sub
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 4)))
          (.var 4))
        (.sub
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 4)))
          (.var 4))))
    (.mul (.mul (.sub (.const 1) (.var 0)) (.sub (.const 1) (.var 0)))
      (.add (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3)))
            (.mul (.sub (.var 2) (.var 4)) (.sub (.var 2) (.var 4)))))
    ![t, a.1, a.2, c.1, c.2] fun v ↦ by simp; ring

theorem crDist_lerp_left (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDist a (crLerp t a c)) (crMul (crAbs t) (crDist a c)) := by
  refine (crSq_cong_iff (crDist_nonneg _ _)
    (crGe_mul_nonneg (crAbs_nonneg t) (crDist_nonneg a c))).2 ?_
  have h1 := crDist_sq a (crLerp t a c)
  have h2 := crDistSq_lerp_left t a c
  have h3 : crEquiv (crMul (crSq t) (crDistSq a c))
      (crMul (crSq (crAbs t)) (crSq (crDist a c))) :=
    (crAbs_sq t).symm.crMul (crDist_sq a c).symm
  have h4 : crEquiv (crMul (crSq (crAbs t)) (crSq (crDist a c)))
      (crSq (crMul (crAbs t) (crDist a c))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      ![crAbs t, crDist a c] fun v ↦ by simp; ring
  exact h1.trans (h2.trans (h3.trans h4))

theorem crDist_lerp_right (t : ConstructiveReal)
    (a c : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDist (crLerp t a c) c) (crMul (crAbs (crSub crOne t)) (crDist a c)) := by
  refine (crSq_cong_iff (crDist_nonneg _ _)
    (crGe_mul_nonneg (crAbs_nonneg _) (crDist_nonneg a c))).2 ?_
  have h1 := crDist_sq (crLerp t a c) c
  have h2 := crDistSq_lerp_right t a c
  have h3 : crEquiv (crMul (crSq (crSub crOne t)) (crDistSq a c))
      (crMul (crSq (crAbs (crSub crOne t))) (crSq (crDist a c))) :=
    (crAbs_sq (crSub crOne t)).symm.crMul (crDist_sq a c).symm
  have h4 : crEquiv (crMul (crSq (crAbs (crSub crOne t))) (crSq (crDist a c)))
      (crSq (crMul (crAbs (crSub crOne t)) (crDist a c))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      ![crAbs (crSub crOne t), crDist a c] fun v ↦ by simp; ring
  exact h1.trans (h2.trans (h3.trans h4))

theorem crPt_eq_lerp_of_col {a b c : ConstructiveReal × ConstructiveReal}
    (hcol : crEquiv (crDet a b c) crZero) {N : ℕ} (hN : (crDistSq a c).seq N > 4) :
    let t := crDivAt (crDot (crVecSub b a) (crVecSub c a)) (crDistSq a c) N hN
    crPtEq b (crLerp t a c) := by
  intro t
  set L2 := crDistSq a c
  set num := crDot (crVecSub b a) (crVecSub c a)
  have hL2_pos : crGt L2 crZero := ⟨N, by simpa [crZero_seq] using hN⟩
  have hL2_t : crEquiv (crMul L2 t) num := by
    have h1 : crEquiv (crMul L2 (crMul num (crInvAt L2 N hN)))
        (crMul num (crMul L2 (crInvAt L2 N hN))) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.var 1) (.mul (.var 0) (.var 2)))
        ![L2, num, crInvAt L2 N hN] fun v ↦ by simp; ring
    exact h1.trans (((crEquiv_refl num).crMul (crMul_invAt hN)).trans (crMul_one num))
  have hid0 : crEquiv
      (crMul L2 (crSub b.1 (crAdd (crMul (crSub crOne t) a.1) (crMul t c.1))))
      (crSub (crMul L2 (crSub b.1 a.1)) (crMul (crMul L2 t) (crSub c.1 a.1))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.var 0)
        (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 5)) (.var 2)) (.mul (.var 5) (.var 3)))))
      (.sub (.mul (.var 0) (.sub (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 5))
        (.sub (.var 3) (.var 2))))
      ![L2, b.1, a.1, c.1, b.2, t] fun v ↦ by simp; ring
  have hid0' : crEquiv
      (crSub (crMul L2 (crSub b.1 a.1)) (crMul num (crSub c.1 a.1)))
      (crMul (crSub c.2 a.2) (crDet a b c)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.sub
        (.mul (.add (.mul (.sub (.var 0) (.var 4)) (.sub (.var 0) (.var 4)))
                    (.mul (.sub (.var 1) (.var 5)) (.sub (.var 1) (.var 5))))
              (.sub (.var 2) (.var 0)))
        (.mul (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 4) (.var 0)))
                    (.mul (.sub (.var 3) (.var 1)) (.sub (.var 5) (.var 1))))
              (.sub (.var 4) (.var 0))))
      (.mul (.sub (.var 5) (.var 1))
        (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))))
      ![a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring
  have hmul0 : crEquiv
      (crMul L2 (crSub b.1 (crAdd (crMul (crSub crOne t) a.1) (crMul t c.1)))) crZero :=
    hid0.trans (((crEquiv_refl _).crSub (hL2_t.crMul (crEquiv_refl _))).trans
      (hid0'.trans (((crEquiv_refl _).crMul hcol).trans (crMul_zero _))))
  have hid1 : crEquiv
      (crMul L2 (crSub b.2 (crAdd (crMul (crSub crOne t) a.2) (crMul t c.2))))
      (crSub (crMul L2 (crSub b.2 a.2)) (crMul (crMul L2 t) (crSub c.2 a.2))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.var 0)
        (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 5)) (.var 2)) (.mul (.var 5) (.var 3)))))
      (.sub (.mul (.var 0) (.sub (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 5))
        (.sub (.var 3) (.var 2))))
      ![L2, b.2, a.2, c.2, b.1, t] fun v ↦ by simp; ring
  have hid1' : crEquiv
      (crSub (crMul L2 (crSub b.2 a.2)) (crMul num (crSub c.2 a.2)))
      (crMul (crSub a.1 c.1) (crDet a b c)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.sub
        (.mul (.add (.mul (.sub (.var 0) (.var 4)) (.sub (.var 0) (.var 4)))
                    (.mul (.sub (.var 1) (.var 5)) (.sub (.var 1) (.var 5))))
              (.sub (.var 3) (.var 1)))
        (.mul (.add (.mul (.sub (.var 2) (.var 0)) (.sub (.var 4) (.var 0)))
                    (.mul (.sub (.var 3) (.var 1)) (.sub (.var 5) (.var 1))))
              (.sub (.var 5) (.var 1))))
      (.mul (.sub (.var 0) (.var 4))
        (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))))
      ![a.1, a.2, b.1, b.2, c.1, c.2] fun v ↦ by simp; ring
  have hmul1 : crEquiv
      (crMul L2 (crSub b.2 (crAdd (crMul (crSub crOne t) a.2) (crMul t c.2)))) crZero :=
    hid1.trans (((crEquiv_refl _).crSub (hL2_t.crMul (crEquiv_refl _))).trans
      (hid1'.trans (((crEquiv_refl _).crMul hcol).trans (crMul_zero _))))
  exact ⟨crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hL2_pos hmul0),
    crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hL2_pos hmul1)⟩

theorem crNeg_zero_equiv : crEquiv (crNeg crZero) crZero :=
  (crZero_equiv_ofRat.crNeg.trans (CRPoly.crEquiv_of_evalRat_eq (.neg (.const 0)) (.const 0)
    Fin.elim0 fun _ ↦ by simp)).trans crZero_equiv_ofRat.symm

theorem crAbs_eq_self {x : ConstructiveReal} (hx : crGe x crZero) :
    crEquiv (crAbs x) x := by
  refine ⟨?_, crAbs_ge_self x⟩
  refine crGe_of_approx_le fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (crGe_iff_approx_le x crZero).1 hx (ε / 2) (div_pos hε (by norm_num))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [crApprox_crAbs]
  have hk_lb : -(ε / 2) ≤ crApprox x k := by
    have h := hN k hk
    rw [crApprox_crZero, zero_sub] at h
    exact neg_le.1 h
  if hx0 : 0 ≤ crApprox x k then
    rw [abs_of_nonneg hx0, sub_self]
    exact hε.le
  else
    have hx_neg : crApprox x k < 0 := lt_of_not_ge hx0
    rw [abs_of_neg hx_neg]
    have h1 : -crApprox x k - crApprox x k = 2 * -crApprox x k := by ring
    rw [h1]
    have h2 : -crApprox x k ≤ ε / 2 := neg_le.2 hk_lb
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℚ) ≤ 2)
    have hR : 2 * (ε / 2) = ε := by ring
    exact h3.trans_eq hR

theorem crAbs_eq_neg {x : ConstructiveReal} (hx : crGe crZero x) :
    crEquiv (crAbs x) (crNeg x) := by
  have hneg_nn : crGe (crNeg x) crZero :=
    crNeg_zero_equiv.crGe_right ((crGe_neg_iff x crZero).2 hx)
  have habs : crEquiv (crAbs (crNeg x)) (crAbs x) := by
    refine crEquiv_of_approx_close fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩
    rw [crApprox_crAbs, crApprox_crAbs, crApprox_crNeg, abs_neg, sub_self, abs_zero]
    exact hε.le
  exact habs.symm.trans (crAbs_eq_self hneg_nn)

theorem cr_bet_lerp_bounds {a b c : ConstructiveReal × ConstructiveReal}
    {t : ConstructiveReal} (hb : crPtEq b (crLerp t a c))
    (ha : crGe (crDist a c) (crDist a b)) (hc : crGe (crDist a c) (crDist b c))
    (hac : crGt (crDist a c) crZero) : crGe t crZero ∧ crGe crOne t := by
  have hd1 : crEquiv (crDist a b) (crMul (crAbs t) (crDist a c)) :=
    (hb.crDist_right).trans (crDist_lerp_left t a c)
  have hd2 : crEquiv (crDist b c) (crMul (crAbs (crSub crOne t)) (crDist a c)) :=
    (hb.crDist_left).trans (crDist_lerp_right t a c)
  have h1 : crGe (crMul (crDist a c) crOne) (crMul (crDist a c) (crAbs t)) :=
    (crMul_one (crDist a c)).symm.crGe_left
      ((crMul_comm (crAbs t) (crDist a c)).crGe_right (hd1.crGe_right ha))
  have h_abs_t : crGe crOne (crAbs t) := crGe_mul_cancel_left hac h1
  have h2 : crGe (crMul (crDist a c) crOne) (crMul (crDist a c) (crAbs (crSub crOne t))) :=
    (crMul_one (crDist a c)).symm.crGe_left
      ((crMul_comm (crAbs (crSub crOne t)) (crDist a c)).crGe_right (hd2.crGe_right hc))
  have h_abs_1mt : crGe crOne (crAbs (crSub crOne t)) := crGe_mul_cancel_left hac h2
  have ht0 : crGe t crZero := by
    intro hneg
    have hneg_pos : crGt (crNeg t) crZero :=
      crNeg_zero_equiv.crGt_right ((crGt_neg_iff t crZero).2 hneg)
    have h1mt : crGt (crSub crOne t) crOne :=
      (crAdd_zero crOne).crGt_right (crGt_add_left crOne hneg_pos)
    have hgt : crGt (crAbs (crSub crOne t)) crOne :=
      crGt_of_crGe_crGt (crAbs_ge_self (crSub crOne t)) h1mt
    exact h_abs_1mt hgt
  have ht1 : crGe crOne t := by
    intro hgt
    have habs : crGt (crAbs t) crOne := crGt_of_crGe_crGt (crAbs_ge_self t) hgt
    exact h_abs_t habs
  exact ⟨ht0, ht1⟩

theorem cr_bet_of_lerp {a b c : ConstructiveReal × ConstructiveReal}
    {t : ConstructiveReal} (ht0 : crGe t crZero) (ht1 : crGe crOne t)
    (hb : crPtEq b (crLerp t a c)) : @bet _ constructiveRealGeoSpace a b c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cr_col_iff]
    exact (hb.crDet₂).trans (crDet_lerp_middle t a c)
  · have hd1 : crEquiv (crDist a b) (crMul t (crDist a c)) :=
      (hb.crDist_right).trans ((crDist_lerp_left t a c).trans
        ((crAbs_eq_self ht0).crMul (crEquiv_refl _)))
    have hle : crGe (crMul crOne (crDist a c)) (crMul t (crDist a c)) :=
      (crMul_comm (crDist a c) crOne).crGe_left ((crMul_comm (crDist a c) t).crGe_right
        (crGe_mul_of_nonneg_left (crDist_nonneg a c) ht1))
    exact (crOne_mul (crDist a c)).crGe_left (hd1.symm.crGe_right hle)
  · have h1mt_nn : crGe (crSub crOne t) crZero := (crGe_sub_iff crOne t).1 ht1
    have h1mt_le : crGe crOne (crSub crOne t) := by
      have hid : crEquiv (crSub crOne (crSub crOne t)) t :=
        CRPoly.crEquiv_of_evalRat_eq (.sub (.const 1) (.sub (.const 1) (.var 0))) (.var 0)
          ![t] fun v ↦ by simp
      exact (crGe_sub_iff crOne (crSub crOne t)).2 (hid.symm.crGe_left ht0)
    have hd2 : crEquiv (crDist b c) (crMul (crSub crOne t) (crDist a c)) :=
      (hb.crDist_left).trans ((crDist_lerp_right t a c).trans
        ((crAbs_eq_self h1mt_nn).crMul (crEquiv_refl _)))
    have hle : crGe (crMul crOne (crDist a c)) (crMul (crSub crOne t) (crDist a c)) :=
      (crMul_comm (crDist a c) crOne).crGe_left
        ((crMul_comm (crDist a c) (crSub crOne t)).crGe_right
          (crGe_mul_of_nonneg_left (crDist_nonneg a c) h1mt_le))
    exact (crOne_mul (crDist a c)).crGe_left (hd2.symm.crGe_right hle)

theorem cr_bet_iff_lerp_exists {a b c : ConstructiveReal × ConstructiveReal}
    (hac : crGt (crDist a c) crZero) :
    @bet _ constructiveRealGeoSpace a b c ↔
      ∃ t : ConstructiveReal, crGe t crZero ∧ crGe crOne t ∧ crPtEq b (crLerp t a c) := by
  constructor
  · rintro ⟨hcol, ha, hc⟩
    have hsq_pos : crGt (crDistSq a c) crZero :=
      (crSqrt_gt_zero_iff (crDistSq_nonneg a c)).1 hac
    obtain ⟨N, hN⟩ := hsq_pos
    have hN' : (crDistSq a c).seq N > 4 := by simpa [crZero_seq] using hN
    let t := crDivAt (crDot (crVecSub b a) (crVecSub c a)) (crDistSq a c) N hN'
    have hcol' : crEquiv (crDet a b c) crZero := (cr_col_iff a b c).1 hcol
    have hb : crPtEq b (crLerp t a c) := crPt_eq_lerp_of_col hcol' hN'
    obtain ⟨ht0, ht1⟩ := cr_bet_lerp_bounds hb ha hc hac
    exact ⟨t, ht0, ht1, hb⟩
  · rintro ⟨t, ht0, ht1, hb⟩
    exact cr_bet_of_lerp ht0 ht1 hb

theorem crDet_lerp_first (t : ConstructiveReal)
    (x y a b : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDet (crLerp t x y) a b)
      (crAdd (crMul (crSub crOne t) (crDet x a b)) (crMul t (crDet y a b))) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.sub
      (.mul (.sub (.var 5) (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                 (.mul (.var 0) (.var 3))))
            (.sub (.var 8) (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                 (.mul (.var 0) (.var 4)))))
      (.mul (.sub (.var 6) (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                 (.mul (.var 0) (.var 4))))
            (.sub (.var 7) (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                 (.mul (.var 0) (.var 3))))))
    (.add
      (.mul (.sub (.const 1) (.var 0))
        (.sub (.mul (.sub (.var 5) (.var 1)) (.sub (.var 8) (.var 2)))
              (.mul (.sub (.var 6) (.var 2)) (.sub (.var 7) (.var 1)))))
      (.mul (.var 0)
        (.sub (.mul (.sub (.var 5) (.var 3)) (.sub (.var 8) (.var 4)))
              (.mul (.sub (.var 6) (.var 4)) (.sub (.var 7) (.var 3))))))
    ![t, x.1, x.2, y.1, y.2, a.1, a.2, b.1, b.2] fun v ↦ by simp; ring

theorem crDet_lerp_third (t : ConstructiveReal)
    (a b u v : ConstructiveReal × ConstructiveReal) :
    crEquiv (crDet a b (crLerp t u v))
      (crAdd (crMul (crSub crOne t) (crDet a b u)) (crMul t (crDet a b v))) :=
  CRPoly.crEquiv_of_evalRat_eq
    (.sub
      (.mul (.sub (.var 3) (.var 1))
            (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 6)) (.mul (.var 0) (.var 8)))
                  (.var 2)))
      (.mul (.sub (.var 4) (.var 2))
            (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 5)) (.mul (.var 0) (.var 7)))
                  (.var 1))))
    (.add
      (.mul (.sub (.const 1) (.var 0))
        (.sub (.mul (.sub (.var 3) (.var 1)) (.sub (.var 6) (.var 2)))
              (.mul (.sub (.var 4) (.var 2)) (.sub (.var 5) (.var 1)))))
      (.mul (.var 0)
        (.sub (.mul (.sub (.var 3) (.var 1)) (.sub (.var 8) (.var 2)))
              (.mul (.sub (.var 4) (.var 2)) (.sub (.var 7) (.var 1))))))
    ![t, a.1, a.2, b.1, b.2, u.1, u.2, v.1, v.2] fun v ↦ by simp; ring

theorem crAbs_crDet_sub_le (z x a b : ConstructiveReal × ConstructiveReal) :
    crGe (crMul (crDist z x) (crDist a b)) (crAbs (crSub (crDet z a b) (crDet x a b))) := by
  have hrhs_nn : crGe (crMul (crDist z x) (crDist a b)) crZero :=
    crGe_mul_nonneg (crDist_nonneg z x) (crDist_nonneg a b)
  rw [crSq_ge_iff hrhs_nn (crAbs_nonneg _)]
  have hid : crEquiv
      (crAdd (crSq (crSub (crDet z a b) (crDet x a b)))
        (crSq (crDot (crVecSub z x) (crVecSub a b))))
      (crMul (crDistSq z x) (crDistSq a b)) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.add
        (.mul
          (.sub
            (.sub (.mul (.sub (.var 4) (.var 0)) (.sub (.var 7) (.var 1)))
                  (.mul (.sub (.var 5) (.var 1)) (.sub (.var 6) (.var 0))))
            (.sub (.mul (.sub (.var 4) (.var 2)) (.sub (.var 7) (.var 3)))
                  (.mul (.sub (.var 5) (.var 3)) (.sub (.var 6) (.var 2)))))
          (.sub
            (.sub (.mul (.sub (.var 4) (.var 0)) (.sub (.var 7) (.var 1)))
                  (.mul (.sub (.var 5) (.var 1)) (.sub (.var 6) (.var 0))))
            (.sub (.mul (.sub (.var 4) (.var 2)) (.sub (.var 7) (.var 3)))
                  (.mul (.sub (.var 5) (.var 3)) (.sub (.var 6) (.var 2))))))
        (.mul
          (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 4) (.var 6)))
                (.mul (.sub (.var 1) (.var 3)) (.sub (.var 5) (.var 7))))
          (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 4) (.var 6)))
                (.mul (.sub (.var 1) (.var 3)) (.sub (.var 5) (.var 7))))))
      (.mul
        (.add (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2)))
              (.mul (.sub (.var 1) (.var 3)) (.sub (.var 1) (.var 3))))
        (.add (.mul (.sub (.var 4) (.var 6)) (.sub (.var 4) (.var 6)))
              (.mul (.sub (.var 5) (.var 7)) (.sub (.var 5) (.var 7)))))
      ![z.1, z.2, x.1, x.2, a.1, a.2, b.1, b.2] fun v ↦ by simp; ring
  have hge : crGe
      (crAdd (crSq (crSub (crDet z a b) (crDet x a b)))
        (crSq (crDot (crVecSub z x) (crVecSub a b))))
      (crSq (crSub (crDet z a b) (crDet x a b))) :=
    (crAdd_zero _).crGe_right (crGe_add_left _ (crGe_sq_nonneg _))
  have hsq_mul : crEquiv (crSq (crMul (crDist z x) (crDist a b)))
      (crMul (crDistSq z x) (crDistSq a b)) :=
    (CRPoly.crEquiv_of_evalRat_eq
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      ![crDist z x, crDist a b] fun v ↦ by simp; ring).trans
      ((crDist_sq z x).crMul (crDist_sq a b))
  exact (hsq_mul.trans hid.symm).symm.crGe_left ((crAbs_sq _).symm.crGe_right hge)

/-! ### Constructive Axiom Proofs U1–U13 and C1–C5 -/

theorem cr_axU1 (a b c : ConstructiveReal × ConstructiveReal) :
    @segGe _ constructiveRealGeoSpace b c a a :=
  (crDist_self a).symm.crGe_right (crDist_nonneg b c)

theorem cr_axU2 (a b c d : ConstructiveReal × ConstructiveReal)
    (h : @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace a b c d) :
    @segGe _ constructiveRealGeoSpace a b c d :=
  crGe_of_crGt h

theorem cr_axU3 (a b c : ConstructiveReal × ConstructiveReal)
    (h : @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace b a a c) :
    @ptApart _ constructiveRealGeoSpace b c := by
  rw [cr_ptApart_iff]
  have htri : crGe (crAdd (crDist b c) (crDist a c)) (crDist b a) :=
    ((crEquiv_refl (crDist b c)).crAdd (crDist_symm c a)).crGe_left (crDist_triangle b c a)
  have hgt : crGt (crAdd (crDist b c) (crDist a c)) (crDist a c) :=
    crGt_of_crGe_crGt htri h
  exact (crGt_add_iff_right (crDist a c)).1 ((crZero_add (crDist a c)).symm.crGt_right hgt)

theorem cr_axU6 (a b c : ConstructiveReal × ConstructiveReal)
    (hbet : @bet _ constructiveRealGeoSpace a b c)
    (hbc : @ptApart _ constructiveRealGeoSpace b c) :
    @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace a c a b := by
  obtain ⟨hcol, ha_ge, hc_ge⟩ := hbet
  have hcol' : crEquiv (crDet a b c) crZero := (cr_col_iff a b c).1 hcol
  have hV_pos : crGt (crDist b c) crZero := (cr_ptApart_iff b c).1 hbc
  have hD2_pos : crGt (crDistSq b c) crZero := (cr_ptApart_iff_sq b c).1 hbc
  set U := crDist a b
  set V := crDist b c
  set W := crDist a c
  set D2 := crDistSq b c
  set dot := crDot (crVecSub b a) (crVecSub c b)
  set dot2 := crMul (crOfRat 2) dot
  have hhalf_neg : crGt crZero (crMul (crOfRat (-1 / 2)) D2) := by
    have hp : crGt (crMul (crOfRat (1 / 2)) D2) crZero :=
      crGt_mul_pos (crGt_ofRat_pos (by norm_num)) hD2_pos
    have hid : crEquiv (crNeg (crMul (crOfRat (-1 / 2)) D2)) (crMul (crOfRat (1 / 2)) D2) :=
      CRPoly.crEquiv_of_evalRat_eq
        (.neg (.mul (.const (-1 / 2)) (.var 0))) (.mul (.const (1 / 2)) (.var 0))
        ![D2] fun v ↦ by simp; ring
    exact (crGt_neg_iff _ _).1 (crNeg_zero_equiv.symm.crGt_right (hid.symm.crGt_left hp))
  rcases crGt_cotrans hhalf_neg dot2 with hneg | hpos
  · have hdet0 : crEquiv (crSq (crDet a b c)) crZero :=
      (hcol'.crSq).trans (crMul_zero crZero)
    have hdot_sq : crEquiv (crSq dot) (crMul (crDistSq a b) (crDistSq b c)) := by
      have h1 := crDet_sq_add_dot_sq a b c
      have h2 := (hdet0.crAdd (crEquiv_refl (crSq dot))).symm.trans h1
      exact (crZero_add (crSq dot)).symm.trans h2
    have hUV_sq : crEquiv (crSq (crMul U V)) (crMul (crDistSq a b) (crDistSq b c)) :=
      (CRPoly.crEquiv_of_evalRat_eq
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        ![U, V] fun v ↦ by simp; ring).trans
        ((crDist_sq a b).crMul (crDist_sq b c))
    have habs_dot : crEquiv (crAbs dot) (crMul U V) :=
      (crSq_cong_iff (crAbs_nonneg dot)
        (crGe_mul_nonneg (crDist_nonneg a b) (crDist_nonneg b c))).2
        ((crAbs_sq dot).trans (hdot_sq.trans hUV_sq.symm))
    have hdot_neg : crGt crZero dot := by
      have h2_pos : crGt (crOfRat 2) crZero := crGt_ofRat_pos (by norm_num)
      have hmul : crGt (crMul (crOfRat 2) crZero) (crMul (crOfRat 2) dot) :=
        (crMul_zero (crOfRat 2)).symm.crGt_left hneg
      exact crGt_mul_cancel_left h2_pos hmul
    have hdot_eq : crEquiv dot (crNeg (crMul U V)) := by
      have h1 := (crAbs_eq_neg (crGe_of_crGt hdot_neg)).symm.trans habs_dot
      exact (crNeg_neg dot).symm.trans (h1.crNeg)
    have hUV_pos : crGt (crMul U V) crZero := by
      have h1 : crEquiv (crNeg dot) (crMul U V) :=
        (hdot_eq.crNeg).trans (crNeg_neg (crMul U V))
      exact h1.crGt_left (crNeg_zero_equiv.crGt_right ((crGt_neg_iff dot crZero).2 hdot_neg))
    have hU_pos : crGt U crZero :=
      (crGt_of_mul_gt_zero (crDist_nonneg a b) (crDist_nonneg b c) hUV_pos).1
    have hW2_eq :
        crEquiv (crSq W)
          (crAdd (crSub (crSq U) (crMul (crOfRat 2) (crMul U V))) (crSq V)) := by
      have h1 := (crDist_sq a c).trans (crDistSq_triangle_identity a b c)
      have h2 : crEquiv (crAdd (crAdd (crDistSq a b) (crDistSq b c)) (crMul (crOfRat 2) dot))
          (crAdd (crAdd (crSq U) (crSq V)) (crMul (crOfRat 2) (crNeg (crMul U V)))) :=
        ((crDist_sq a b).symm.crAdd (crDist_sq b c).symm).crAdd ((crEquiv_refl _).crMul hdot_eq)
      have h3 : crEquiv (crAdd (crAdd (crSq U) (crSq V)) (crMul (crOfRat 2) (crNeg (crMul U V))))
          (crAdd (crSub (crSq U) (crMul (crOfRat 2) (crMul U V))) (crSq V)) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                (.mul (.const 2) (.neg (.mul (.var 0) (.var 1)))))
          (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                (.mul (.var 1) (.var 1)))
          ![U, V] fun v ↦ by simp; ring
      exact h1.trans (h2.trans h3)
    have hW2_ge_U2 : crGe (crSq W) (crSq U) :=
      (crSq_ge_iff (crDist_nonneg a c) (crDist_nonneg a b)).1 ha_ge
    have hW2_ge_V2 : crGe (crSq W) (crSq V) :=
      (crSq_ge_iff (crDist_nonneg a c) (crDist_nonneg b c)).1 hc_ge
    have hV_ge_2U : crGe V (crMul (crOfRat 2) U) := by
      have hid : crEquiv
          (crSub (crAdd (crSub (crSq U) (crMul (crOfRat 2) (crMul U V))) (crSq V)) (crSq U))
          (crMul V (crSub V (crMul (crOfRat 2) U))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                      (.mul (.var 1) (.var 1)))
                (.mul (.var 0) (.var 0)))
          (.mul (.var 1) (.sub (.var 1) (.mul (.const 2) (.var 0))))
          ![U, V] fun v ↦ by simp; ring
      have hsub_nn : crGe (crMul V (crSub V (crMul (crOfRat 2) U))) crZero :=
        hid.crGe_left ((crGe_sub_iff _ _).1 (hW2_eq.crGe_left hW2_ge_U2))
      exact (crGe_sub_iff _ _).2 (crGe_mul_cancel_left hV_pos
        ((crMul_zero V).symm.crGe_right hsub_nn))
    have hU_ge_2V : crGe U (crMul (crOfRat 2) V) := by
      have hid : crEquiv
          (crSub (crAdd (crSub (crSq U) (crMul (crOfRat 2) (crMul U V))) (crSq V)) (crSq V))
          (crMul U (crSub U (crMul (crOfRat 2) V))) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.sub (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                      (.mul (.var 1) (.var 1)))
                (.mul (.var 1) (.var 1)))
          (.mul (.var 0) (.sub (.var 0) (.mul (.const 2) (.var 1))))
          ![U, V] fun v ↦ by simp; ring
      have hsub_nn : crGe (crMul U (crSub U (crMul (crOfRat 2) V))) crZero :=
        hid.crGe_left ((crGe_sub_iff _ _).1 (hW2_eq.crGe_left hW2_ge_V2))
      exact (crGe_sub_iff _ _).2 (crGe_mul_cancel_left hU_pos
        ((crMul_zero U).symm.crGe_right hsub_nn))
    have hbad_ge : crGe crZero (crAdd U V) := by
      have hsum := crGe_add_ge hV_ge_2U hU_ge_2V
      have hneg : crGe (crNeg (crAdd U V)) crZero :=
        ((CRPoly.crEquiv_of_evalRat_eq
          (.sub (.add (.var 1) (.var 0))
                (.add (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 1))))
          (.neg (.add (.var 0) (.var 1)))
          ![U, V] fun v ↦ by simp; ring).crGe_left
            ((crGe_sub_iff _ _).1 hsum))
      exact (crGe_neg_iff (crAdd U V) crZero).1 (crNeg_zero_equiv.symm.crGe_right hneg)
    have hsum_pos : crGt (crAdd U V) crZero :=
      (crZero_add crZero).crGt_right (crGt_add_nonneg hU_pos (crGe_of_crGt hV_pos))
    exact False.elim (hbad_ge hsum_pos)
  · change crGt (crSqrt (crDistSq a c)) (crSqrt (crDistSq a b))
    rw [crSqrt_gt_iff (crDistSq_nonneg a c) (crDistSq_nonneg a b)]
    have hsum_pos : crGt (crAdd D2 dot2) crZero := by
      have hsub1 : crGt (crSub dot2 (crMul (crOfRat (-1 / 2)) D2)) crZero :=
        (crGt_sub_iff _ _).1 hpos
      have hhalf_pos : crGt (crMul (crOfRat (1 / 2)) D2) crZero :=
        crGt_mul_pos (crGt_ofRat_pos (by norm_num)) hD2_pos
      have hsum_eq : crEquiv (crAdd (crSub dot2 (crMul (crOfRat (-1 / 2)) D2))
          (crMul (crOfRat (1 / 2)) D2)) (crAdd D2 dot2) :=
        CRPoly.crEquiv_of_evalRat_eq
          (.add (.sub (.var 0) (.mul (.const (-1 / 2)) (.var 1)))
                (.mul (.const (1 / 2)) (.var 1)))
          (.add (.var 1) (.var 0))
          ![dot2, D2] fun v ↦ by simp; ring
      exact hsum_eq.crGt_left ((crZero_add crZero).crGt_right
        (crGt_add_nonneg hsub1 (crGe_of_crGt hhalf_pos)))
    have hgt : crGt (crAdd (crDistSq a b) (crAdd D2 dot2)) (crDistSq a b) :=
      (crAdd_zero _).crGt_right (crGt_add_left (crDistSq a b) hsum_pos)
    have hassoc : crEquiv (crAdd (crDistSq a b) (crAdd D2 dot2))
        (crAdd (crAdd (crDistSq a b) D2) dot2) :=
      crAdd_assoc (crDistSq a b) D2 dot2 |>.symm
    exact (crDistSq_triangle_identity a b c).symm.crGt_left (hassoc.crGt_left hgt)

theorem cr_axU8 (a b c : ConstructiveReal × ConstructiveReal)
    (h : @ConstructiveGeoSpace.left _ constructiveRealGeoSpace a b c) :
    @ptApart _ constructiveRealGeoSpace b c := by
  rw [cr_ptApart_iff_sq]
  change crGt (crDet a b c) crZero at h
  have hdet_sq : crGt (crSq (crDet b c a)) crZero := by
    have hpos : crGt (crDet b c a) crZero := (crDet_cycle a b c).symm.crGt_left h
    exact crGt_mul_pos hpos hpos
  have hid := crDet_sq_add_dot_sq b c a
  have hle : crGe (crAdd (crSq (crDet b c a)) (crSq (crDot (crVecSub c b) (crVecSub a c))))
      (crSq (crDet b c a)) :=
    (crAdd_zero _).crGe_right (crGe_add_left _ (crGe_sq_nonneg _))
  have hprod : crGt (crMul (crDistSq b c) (crDistSq c a)) crZero :=
    hid.crGt_left (crGt_of_crGe_crGt hle hdet_sq)
  exact (crGt_of_mul_gt_zero (crDistSq_nonneg b c) (crDistSq_nonneg c a) hprod).1

theorem crLerp_reparam_coord (t s r u a d c b : ConstructiveReal)
    (hur : crEquiv (crMul u r) t) (hb : crEquiv b (crAdd (crMul (crSub crOne t) a) (crMul t d)))
    (hc : crEquiv c (crAdd (crMul (crSub crOne s) (crAdd (crMul (crSub crOne t) a) (crMul t d)))
      (crMul s d)))
    (hu_def : crEquiv u (crSub (crAdd t s) (crMul s t)))
    (hu_pos : crGt u crZero) :
    crEquiv b (crAdd (crMul (crSub crOne r) a) (crMul r c)) := by
  have hid : crEquiv
      (crMul u (crSub b (crAdd (crMul (crSub crOne r) a) (crMul r c))))
      (crSub (crMul u b) (crAdd (crMul (crSub u (crMul u r)) a) (crMul (crMul u r) c))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.var 0) (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 2)) (.var 3))
        (.mul (.var 2) (.var 4)))))
      (.sub (.mul (.var 0) (.var 1)) (.add (.mul (.sub (.var 0) (.mul (.var 0) (.var 2)))
        (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 4))))
      ![u, b, r, a, c] fun v ↦ by simp; ring
  have hrep : crEquiv
      (crSub (crMul u b) (crAdd (crMul (crSub u (crMul u r)) a) (crMul (crMul u r) c)))
      (crSub
        (crMul (crSub (crAdd t s) (crMul s t))
          (crAdd (crMul (crSub crOne t) a) (crMul t d)))
        (crAdd
          (crMul (crSub (crSub (crAdd t s) (crMul s t)) t) a)
          (crMul t (crAdd (crMul (crSub crOne s) (crAdd (crMul (crSub crOne t) a) (crMul t d)))
            (crMul s d))))) :=
    (hu_def.crMul hb).crSub
      (((hu_def.crSub hur).crMul (crEquiv_refl a)).crAdd (hur.crMul hc))
  have hzero : crEquiv
      (crSub
        (crMul (crSub (crAdd t s) (crMul s t))
          (crAdd (crMul (crSub crOne t) a) (crMul t d)))
        (crAdd
          (crMul (crSub (crSub (crAdd t s) (crMul s t)) t) a)
          (crMul t (crAdd (crMul (crSub crOne s) (crAdd (crMul (crSub crOne t) a) (crMul t d)))
            (crMul s d)))))
      crZero :=
    (CRPoly.crEquiv_of_evalRat_eq
      (.sub
        (.mul (.sub (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
          (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 3))))
        (.add
          (.mul (.sub (.sub (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 0))
            (.var 2))
          (.mul (.var 0) (.add (.mul (.sub (.const 1) (.var 1))
            (.add (.mul (.sub (.const 1) (.var 0)) (.var 2)) (.mul (.var 0) (.var 3))))
            (.mul (.var 1) (.var 3))))))
      (.const 0) ![t, s, a, d] fun v ↦ by simp; ring).trans
      crZero_equiv_ofRat.symm
  exact crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hu_pos (hid.trans (hrep.trans hzero)))

theorem crPtEq_of_crDist_zero {a b : ConstructiveReal × ConstructiveReal}
    (h : crGe crZero (crDist a b)) : crPtEq a b := by
  have hd0 : crEquiv (crDist a b) crZero := ⟨h, crDist_nonneg a b⟩
  have hsq0 : crEquiv (crDistSq a b) crZero :=
    (crDist_sq a b).symm.trans ((hd0.crSq).trans (crMul_zero crZero))
  exact crPtEq_of_crDistSq_zero hsq0

theorem cr_bet_of_ptEq_left {a b c : ConstructiveReal × ConstructiveReal}
    (h : crPtEq b a) : @bet _ constructiveRealGeoSpace a b c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cr_col_iff]
    have h0 : crEquiv (crDet a a c) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq
        (.sub (.mul (.sub (.var 0) (.var 0)) (.sub (.var 3) (.var 1)))
              (.mul (.sub (.var 1) (.var 1)) (.sub (.var 2) (.var 0))))
        (.const 0) ![a.1, a.2, c.1, c.2] fun v ↦ by simp).trans
        crZero_equiv_ofRat.symm
    exact (h.crDet₂).trans h0
  · exact ((h.crDist_right).trans (crDist_self a)).symm.crGe_right (crDist_nonneg a c)
  · exact (h.crDist_left).symm.crGe_right (crGe_refl (crDist a c))

theorem cr_bet_of_ptEq_right {a b c : ConstructiveReal × ConstructiveReal}
    (h : crPtEq b c) : @bet _ constructiveRealGeoSpace a b c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cr_col_iff]
    have h0 : crEquiv (crDet a c c) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq
        (.sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 3) (.var 1)))
              (.mul (.sub (.var 3) (.var 1)) (.sub (.var 2) (.var 0))))
        (.const 0) ![a.1, a.2, c.1, c.2] fun v ↦ by simp; ring).trans
        crZero_equiv_ofRat.symm
    exact (h.crDet₂).trans h0
  · exact (h.crDist_right).symm.crGe_right (crGe_refl (crDist a c))
  · exact ((h.crDist_left).trans (crDist_self c)).symm.crGe_right (crDist_nonneg a c)

theorem cr_axU9 (a b c d : ConstructiveReal × ConstructiveReal)
    (habd : @bet _ constructiveRealGeoSpace a b d)
    (hbcd : @bet _ constructiveRealGeoSpace b c d) :
    @bet _ constructiveRealGeoSpace a b c := by
  refine (@bet_stable _ constructiveRealGeoSpace a b c).by_cases (crGt (crDist a d) crZero) ?_ ?_
  · intro had
    obtain ⟨t, ht0, ht1, hb_eq⟩ := (cr_bet_iff_lerp_exists had).1 habd
    refine (@bet_stable _ constructiveRealGeoSpace a b c).by_cases
      (crGt (crDist b d) crZero) ?_ ?_
    · intro hbd
      obtain ⟨s, hs0, hs1, hc_eq⟩ := (cr_bet_iff_lerp_exists hbd).1 hbcd
      let u := crSub (crAdd t s) (crMul s t)
      have hu_ge_t : crGe u t := by
        have hid : crEquiv (crSub u t) (crMul s (crSub crOne t)) :=
          CRPoly.crEquiv_of_evalRat_eq
            (.sub (.sub (.add (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) (.var 0))
            (.mul (.var 1) (.sub (.const 1) (.var 0)))
            ![t, s] fun v ↦ by simp; ring
        exact (crGe_sub_iff u t).2 (hid.symm.crGe_left
          (crGe_mul_nonneg hs0 ((crGe_sub_iff crOne t).1 ht1)))
      refine (@bet_stable _ constructiveRealGeoSpace a b c).by_cases (crGt u crZero) ?_ ?_
      · intro hu_pos
        have ⟨N, hN⟩ := hu_pos
        have hN' : u.seq N > 4 := by simpa [crZero_seq] using hN
        let r := crDivAt t u N hN'
        have hr0 : crGe r crZero := crGe_mul_nonneg ht0 (crGe_of_crGt (crInvAt_pos hN'))
        have hur : crEquiv (crMul u r) t := by
          have h1 : crEquiv (crMul u (crMul t (crInvAt u N hN')))
              (crMul t (crMul u (crInvAt u N hN'))) :=
            CRPoly.crEquiv_of_evalRat_eq
              (.mul (.var 0) (.mul (.var 1) (.var 2)))
              (.mul (.var 1) (.mul (.var 0) (.var 2)))
              ![u, t, crInvAt u N hN'] fun v ↦ by simp; ring
          exact h1.trans (((crEquiv_refl t).crMul (crMul_invAt hN')).trans (crMul_one t))
        have hr1 : crGe crOne r := by
          have hmul : crGe (crMul u crOne) (crMul u r) :=
            (crMul_one u).symm.crGe_left (hur.symm.crGe_right hu_ge_t)
          exact crGe_mul_cancel_left hu_pos hmul
        have hc_eq' : crPtEq c (crLerp s (crLerp t a d) d) :=
          ⟨hc_eq.1.trans (((crEquiv_refl _).crMul hb_eq.1).crAdd (crEquiv_refl _)),
           hc_eq.2.trans (((crEquiv_refl _).crMul hb_eq.2).crAdd (crEquiv_refl _))⟩
        have hlerp_bd : crPtEq b (crLerp r a c) :=
          ⟨crLerp_reparam_coord t s r u a.1 d.1 c.1 b.1 hur hb_eq.1 hc_eq'.1
            (crEquiv_refl u) hu_pos,
           crLerp_reparam_coord t s r u a.2 d.2 c.2 b.2 hur hb_eq.2 hc_eq'.2
            (crEquiv_refl u) hu_pos⟩
        exact cr_bet_of_lerp hr0 hr1 hlerp_bd
      · intro hu0
        have hu_zero : crEquiv u crZero := ⟨hu0, crGe_trans hu_ge_t ht0⟩
        have ht_zero : crEquiv t crZero :=
          ⟨fun ht_pos ↦ hu_zero.1 (crGt_of_crGe_crGt hu_ge_t ht_pos), ht0⟩
        have hd_ab0 : crGe crZero (crDist a b) := by
          have hd1 : crEquiv (crDist a b) (crMul t (crDist a d)) :=
            (hb_eq.crDist_right).trans ((crDist_lerp_left t a d).trans
              ((crAbs_eq_self ht0).crMul (crEquiv_refl _)))
          have hmul0 : crEquiv (crMul t (crDist a d)) crZero :=
            (ht_zero.crMul (crEquiv_refl _)).trans (crZero_mul _)
          exact (hd1.trans hmul0).symm.crGe_right (crGe_refl crZero)
        exact cr_bet_of_ptEq_left (crPtEq_symm (crPtEq_of_crDist_zero hd_ab0))
    · intro hbd
      have hbc0 : crGe crZero (crDist b c) := crGe_trans hbd hbcd.2.1
      exact cr_bet_of_ptEq_right (crPtEq_of_crDist_zero hbc0)
  · intro had
    have hab0 : crGe crZero (crDist a b) := crGe_trans had habd.2.1
    exact cr_bet_of_ptEq_left (crPtEq_symm (crPtEq_of_crDist_zero hab0))

theorem cr_stewart_sq {a b c d : ConstructiveReal × ConstructiveReal}
    {t : ConstructiveReal} (hb : crPtEq b (crLerp t a c)) :
    crEquiv (crMul (crSq t) (crDistSq c d))
      (crAdd (crSub (crMul t (crDistSq b d)) (crMul (crMul t (crSub crOne t)) (crDistSq a d)))
             (crMul (crSub crOne t) (crDistSq a b))) := by
  have hid : crEquiv (crMul (crSq t) (crDistSq c d))
      (crAdd
        (crSub (crMul t (crDistSq (crLerp t a c) d))
               (crMul (crMul t (crSub crOne t)) (crDistSq a d)))
        (crMul (crSub crOne t) (crDistSq a (crLerp t a c)))) :=
    CRPoly.crEquiv_of_evalRat_eq
      (.mul (.mul (.var 0) (.var 0))
        (.add (.mul (.sub (.var 3) (.var 5)) (.sub (.var 3) (.var 5)))
              (.mul (.sub (.var 4) (.var 6)) (.sub (.var 4) (.var 6)))))
      (.add
        (.sub
          (.mul (.var 0)
            (.add
              (.mul (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                (.mul (.var 0) (.var 3))) (.var 5))
                    (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                (.mul (.var 0) (.var 3))) (.var 5)))
              (.mul (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                (.mul (.var 0) (.var 4))) (.var 6))
                    (.sub (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                (.mul (.var 0) (.var 4))) (.var 6)))))
          (.mul (.mul (.var 0) (.sub (.const 1) (.var 0)))
            (.add (.mul (.sub (.var 1) (.var 5)) (.sub (.var 1) (.var 5)))
                  (.mul (.sub (.var 2) (.var 6)) (.sub (.var 2) (.var 6))))))
        (.mul (.sub (.const 1) (.var 0))
          (.add
            (.mul (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                       (.mul (.var 0) (.var 3))))
                  (.sub (.var 1) (.add (.mul (.sub (.const 1) (.var 0)) (.var 1))
                                       (.mul (.var 0) (.var 3)))))
            (.mul (.sub (.var 2) (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                       (.mul (.var 0) (.var 4))))
                  (.sub (.var 2) (.add (.mul (.sub (.const 1) (.var 0)) (.var 2))
                                       (.mul (.var 0) (.var 4))))))))
      ![t, a.1, a.2, c.1, c.2, d.1, d.2] fun v ↦ by simp; ring
  have hrep : crEquiv
      (crAdd
        (crSub (crMul t (crDistSq (crLerp t a c) d))
               (crMul (crMul t (crSub crOne t)) (crDistSq a d)))
        (crMul (crSub crOne t) (crDistSq a (crLerp t a c))))
      (crAdd (crSub (crMul t (crDistSq b d)) (crMul (crMul t (crSub crOne t)) (crDistSq a d)))
             (crMul (crSub crOne t) (crDistSq a b))) :=
    (((crEquiv_refl t).crMul hb.crDistSq_left.symm).crSub (crEquiv_refl _)).crAdd
      ((crEquiv_refl _).crMul hb.crDistSq_right.symm)
  exact hid.trans hrep

theorem cr_axU10 (a b c d w x y z : ConstructiveReal × ConstructiveReal)
    (hab : @ptApart _ constructiveRealGeoSpace a b)
    (h1 : @bet _ constructiveRealGeoSpace a b c)
    (h2 : @bet _ constructiveRealGeoSpace w x y)
    (h_ab : @segCong _ constructiveRealGeoSpace a b w x)
    (h_bc : @segCong _ constructiveRealGeoSpace b c x y)
    (h_ad : @segCong _ constructiveRealGeoSpace a d w z)
    (h_bd : @segCong _ constructiveRealGeoSpace b d x z) :
    @segCong _ constructiveRealGeoSpace c d y z := by
  rw [cr_ptApart_iff] at hab
  have h_ab' : crEquiv (crDist a b) (crDist w x) := (cr_segCong_iff a b w x).1 h_ab
  have h_bc' : crEquiv (crDist b c) (crDist x y) := (cr_segCong_iff b c x y).1 h_bc
  have h_ab2 : crEquiv (crDistSq a b) (crDistSq w x) := (cr_segCong_iff_sq a b w x).1 h_ab
  have h_ad2 : crEquiv (crDistSq a d) (crDistSq w z) := (cr_segCong_iff_sq a d w z).1 h_ad
  have h_bd2 : crEquiv (crDistSq b d) (crDistSq x z) := (cr_segCong_iff_sq b d x z).1 h_bd
  have hac : crGt (crDist a c) crZero := crGt_of_crGe_crGt h1.2.1 hab
  have hwx : crGt (crDist w x) crZero := h_ab'.crGt_left hab
  have hwy : crGt (crDist w y) crZero := crGt_of_crGe_crGt h2.2.1 hwx
  obtain ⟨t, ht0, ht1, hb_eq⟩ := (cr_bet_iff_lerp_exists hac).1 h1
  obtain ⟨s, hs0, hs1, hx_eq⟩ := (cr_bet_iff_lerp_exists hwy).1 h2
  have hd_ab : crEquiv (crDist a b) (crMul t (crDist a c)) :=
    (hb_eq.crDist_right).trans ((crDist_lerp_left t a c).trans
      ((crAbs_eq_self ht0).crMul (crEquiv_refl _)))
  have hd_bc : crEquiv (crDist b c) (crMul (crSub crOne t) (crDist a c)) :=
    (hb_eq.crDist_left).trans ((crDist_lerp_right t a c).trans
      ((crAbs_eq_self ((crGe_sub_iff crOne t).1 ht1)).crMul (crEquiv_refl _)))
  have hd_wx : crEquiv (crDist w x) (crMul s (crDist w y)) :=
    (hx_eq.crDist_right).trans ((crDist_lerp_left s w y).trans
      ((crAbs_eq_self hs0).crMul (crEquiv_refl _)))
  have hd_xy : crEquiv (crDist x y) (crMul (crSub crOne s) (crDist w y)) :=
    (hx_eq.crDist_left).trans ((crDist_lerp_right s w y).trans
      ((crAbs_eq_self ((crGe_sub_iff crOne s).1 hs1)).crMul (crEquiv_refl _)))
  have hsum_ac : crEquiv (crAdd (crDist a b) (crDist b c)) (crDist a c) :=
    (hd_ab.crAdd hd_bc).trans (CRPoly.crEquiv_of_evalRat_eq
      (.add (.mul (.var 0) (.var 1)) (.mul (.sub (.const 1) (.var 0)) (.var 1))) (.var 1)
      ![t, crDist a c] fun v ↦ by simp; ring)
  have hsum_wy : crEquiv (crAdd (crDist w x) (crDist x y)) (crDist w y) :=
    (hd_wx.crAdd hd_xy).trans (CRPoly.crEquiv_of_evalRat_eq
      (.add (.mul (.var 0) (.var 1)) (.mul (.sub (.const 1) (.var 0)) (.var 1))) (.var 1)
      ![s, crDist w y] fun v ↦ by simp; ring)
  have hac_wy : crEquiv (crDist a c) (crDist w y) :=
    hsum_ac.symm.trans ((h_ab'.crAdd h_bc').trans hsum_wy)
  have hts : crEquiv t s := by
    have hmul : crEquiv (crMul (crDist a c) t) (crMul (crDist a c) s) :=
      (crMul_comm (crDist a c) t).trans (hd_ab.symm.trans (h_ab'.trans
        (hd_wx.trans (((crEquiv_refl s).crMul hac_wy.symm).trans (crMul_comm s (crDist a c))))))
    have hsub0 : crEquiv (crMul (crDist a c) (crSub t s)) crZero :=
      (CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.sub (.var 1) (.var 2)))
        (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) ![crDist a c, t, s]
        fun v ↦ by simp; ring).trans ((hmul.crSub (crEquiv_refl _)).trans
          (crSub_self _))
    exact crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero hac hsub0)
  have ht_pos : crGt t crZero :=
    (crGt_of_mul_gt_zero ht0 (crDist_nonneg a c) (hd_ab.crGt_left hab)).1
  have hst_cd := cr_stewart_sq hb_eq (d := d)
  have hst_yz := cr_stewart_sq hx_eq (d := z)
  have hst_rhs : crEquiv
      (crAdd (crSub (crMul t (crDistSq b d)) (crMul (crMul t (crSub crOne t)) (crDistSq a d)))
             (crMul (crSub crOne t) (crDistSq a b)))
      (crAdd (crSub (crMul s (crDistSq x z)) (crMul (crMul s (crSub crOne s)) (crDistSq w z)))
             (crMul (crSub crOne s) (crDistSq w x))) :=
    (((hts.crMul h_bd2).crSub ((hts.crMul ((crEquiv_refl crOne).crSub hts)).crMul h_ad2)).crAdd
      (((crEquiv_refl crOne).crSub hts).crMul h_ab2))
  have hsq_eq : crEquiv (crMul (crSq t) (crDistSq c d)) (crMul (crSq t) (crDistSq y z)) :=
    hst_cd.trans (hst_rhs.trans ((hst_yz.symm).trans (hts.symm.crSq.crMul (crEquiv_refl _))))
  have hsub0 : crEquiv (crMul (crSq t) (crSub (crDistSq c d) (crDistSq y z))) crZero :=
    (CRPoly.crEquiv_of_evalRat_eq (.mul (.var 0) (.sub (.var 1) (.var 2)))
      (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      ![crSq t, crDistSq c d, crDistSq y z] fun v ↦ by simp; ring).trans
      ((hsq_eq.crSub (crEquiv_refl _)).trans (crSub_self _))
  have hcd_yz : crEquiv (crDistSq c d) (crDistSq y z) :=
    crEquiv_of_crSub_zero (crEquiv_zero_of_mul_eq_zero (crGt_mul_pos ht_pos ht_pos) hsub0)
  exact (cr_segCong_iff_sq c d y z).2 hcd_yz


end Papers.arxiv_2112_11182

end
