module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Allamigeon, Ricardo D. Katz,
   Pierre-Yves Strub, "Formalizing the Face Lattice of Polyhedra", arXiv:2104.15021,
   https://arxiv.org/abs/2104.15021, DOI: https://doi.org/10.46298/lmcs-18(2:10)2022. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_15021.Defs
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Linear Programming Duality, Farkas Lemma, and Complementary Slackness on Polyhedra

This module lifts the affine Farkas lemma, LP strong duality, complementary slackness, and
bounded-below primal attainment from `PaperLib.Optimization` to free-variable `HPoly` and
`Polyhedron` representations over any linearly ordered field `R`, corresponding to the duality
primitives of Section 1.2 of Allamigeon, Katz, and Strub (`arXiv:2104.15021`, `journalR.tex`
lines 181–182, 237–242), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.IsBoundedPoly.bddBelow_dotProduct`: boundedness below of linear
  functionals on bounded polyhedra
- `Papers.arxiv_2104_15021.hpoly_farkas_affine`: inhomogeneous Farkas lemma for `HPoly`
- `Papers.arxiv_2104_15021.hpoly_weak_duality`,
  `Papers.arxiv_2104_15021.hpoly_strong_duality_of_optimal`,
  `Papers.arxiv_2104_15021.hpoly_strong_duality_of_feasible`: weak and strong LP duality for
  `HPoly` from primal optimality or joint primal/dual feasibility
- `Papers.arxiv_2104_15021.hpoly_isOptimal_iff_complementary_slackness`: complementary slackness
  characterization of LP optimality on `HPoly`
- `Papers.arxiv_2104_15021.hpoly_exists_optimal_of_bddBelow`,
  `polyhedron_exists_optimal_of_bddBelow`, `polyhedron_exists_optimal_of_isBounded`: primal
  attainment over any linearly ordered field `R`
- `Papers.arxiv_2104_15021.polyOfBase_farkas_affine`, `polyOfBase_strong_duality_of_optimal`,
  `polyOfBase_isOptimal_iff_complementary_slackness`: Farkas, strong duality, and complementary
  slackness specialized directly to finite inequality bases `polyOfBase base`
- `Papers.arxiv_2104_15021.exists_hpoly_strong_duality_witness_fin2`: non-degenerate 2D strong
  duality and complementary slackness witness over `ℝ`

## Source correspondence

- `journalR.tex` lines 181–182, 237–242 (Section 1.2: Farkas lemma, strong duality, complementary
  slackness)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

section LPDuality

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Any linear functional `x ↦ c ⬝ᵥ x` is bounded below on a bounded polyhedron `P`. -/
theorem IsBoundedPoly.bddBelow_dotProduct {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (c : Fin n → R) : BddBelow ((c ⬝ᵥ ·) '' (P : Set (Fin n → R))) := by
  obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hP
  refine ⟨-(∑ i : Fin n, |c i| * max M 0), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsum : -(c ⬝ᵥ x) ≤ ∑ i : Fin n, |c i| * max M 0 := by
    calc
      -(c ⬝ᵥ x) = ∑ i : Fin n, -(c i * x i) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin n, |c i * x i| :=
        Finset.sum_le_sum fun i _ ↦ neg_le_abs (c i * x i)
      _ = ∑ i : Fin n, |c i| * |x i| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul (c i) (x i)
      _ ≤ ∑ i : Fin n, |c i| * max M 0 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hM x hx i).trans (le_max_left M 0)) (abs_nonneg (c i))
  linarith

/-- **Affine Farkas lemma** for `HPoly` (`A *ᵥ x ≥ b`): if `P.toSet` is nonempty, an affine lower
bound `δ ≤ c ⬝ᵥ x` holds for all `x ∈ P.toSet` if and only if there exists `y ≥ 0` such that
`P.Aᵀ *ᵥ y = c` and `δ ≤ P.b ⬝ᵥ y`. -/
theorem hpoly_farkas_affine {P : HPoly R n} (hne : P.toSet.Nonempty) (c : Fin n → R) (δ : R) :
    (∀ x ∈ P.toSet, δ ≤ c ⬝ᵥ x) ↔
      ∃ y : Fin P.m → R, 0 ≤ y ∧ P.Aᵀ *ᵥ y = c ∧ δ ≤ P.b ⬝ᵥ y := by
  have hne' : ∃ x : Fin n → R, (-P.A) *ᵥ x ≤ -P.b := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, fun i ↦ ?_⟩
    simp only [neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
    exact HPoly.mem_toSet_iff.mp hx₀ i
  have hf := Matrix.farkas_affine (A := -P.A) (b := -P.b) hne' (-c) (-δ)
  have hlhs :
      (∀ x ∈ P.toSet, δ ≤ c ⬝ᵥ x) ↔ ∀ x : Fin n → R, (-P.A) *ᵥ x ≤ -P.b → (-c) ⬝ᵥ x ≤ -δ := by
    refine forall_congr' fun x ↦ ?_
    have hmem : x ∈ P.toSet ↔ (-P.A) *ᵥ x ≤ -P.b := by
      rw [HPoly.mem_toSet_iff]
      refine forall_congr' fun i ↦ ?_
      simp [neg_mulVec]
    rw [hmem, neg_dotProduct, neg_le_neg_iff]
  rw [hlhs, hf]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [transpose_neg, neg_mulVec, neg_inj, dotProduct_neg, neg_le_neg_iff, dotProduct_comm y P.b]

private def splitFreeMatrix {K : Type*} [Ring K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin n ⊕ Fin n) K :=
  Matrix.of fun i k ↦ match k with | .inl j => A i j | .inr j => -A i j

private def splitFreeCost {K : Type*} [Neg K] {n : ℕ} (c : Fin n → K) : Fin n ⊕ Fin n → K :=
  Sum.elim c (-c)

private lemma splitFreeMatrix_mulVec {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (z : Fin n ⊕ Fin n → K) :
    splitFreeMatrix A *ᵥ z = A *ᵥ (fun j ↦ z (.inl j) - z (.inr j)) := by
  ext i
  simp only [splitFreeMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma splitFreeCost_dotProduct {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (z : Fin n ⊕ Fin n → K) :
    splitFreeCost c ⬝ᵥ z = c ⬝ᵥ (fun j ↦ z (.inl j) - z (.inr j)) := by
  simp only [splitFreeCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private def liftFreeVec {K : Type*} [Ring K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) : Fin n ⊕ Fin n → K :=
  Sum.elim (fun j ↦ max (x j) 0) (fun j ↦ max (-x j) 0)

private lemma liftFreeVec_nonneg {K : Type*} [Ring K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) (k : Fin n ⊕ Fin n) :
    0 ≤ liftFreeVec x k := by
  cases k <;> simp [liftFreeVec]

private lemma liftFreeVec_sub {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (x : Fin n → K) (j : Fin n) :
    liftFreeVec x (.inl j) - liftFreeVec x (.inr j) = x j := by
  simp only [liftFreeVec, Sum.elim_inl, Sum.elim_inr]
  rcases le_total 0 (x j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- **LP Strong Duality & Complementary Slackness** on `HPoly`: if `x* ∈ P.toSet` minimizes
`c ⬝ᵥ ·` over `P.toSet`, there exists a nonnegative dual multiplier `y : Fin P.m → R` with
`P.Aᵀ *ᵥ y = c`, `P.b ⬝ᵥ y = c ⬝ᵥ x*`, and complementary slackness
`∀ i, y i * ((P.A *ᵥ x*) i - P.b i) = 0`. -/
theorem hpoly_strong_duality_of_optimal {P : HPoly R n} {c xStar : Fin n → R}
    (hxStar : xStar ∈ P.toSet) (hopt : ∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) :
    ∃ y : Fin P.m → R, 0 ≤ y ∧ P.Aᵀ *ᵥ y = c ∧ P.b ⬝ᵥ y = c ⬝ᵥ xStar ∧
      ∀ i : Fin P.m, y i * ((P.A *ᵥ xStar) i - P.b i) = 0 := by
  obtain ⟨y, hy, hAy, hle⟩ := (hpoly_farkas_affine ⟨xStar, hxStar⟩ c (c ⬝ᵥ xStar)).mp hopt
  have hxStar' := HPoly.mem_toSet_iff.mp hxStar
  have hge : P.b ⬝ᵥ y ≤ c ⬝ᵥ xStar := by
    have h1 : P.b ⬝ᵥ y ≤ (P.A *ᵥ xStar) ⬝ᵥ y :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hxStar' i) (hy i)
    have h2 : (P.A *ᵥ xStar) ⬝ᵥ y = c ⬝ᵥ xStar := by
      rw [dotProduct_comm (P.A *ᵥ xStar) y, dotProduct_mulVec, ← mulVec_transpose, hAy]
    exact h1.trans_eq h2
  have hEq : P.b ⬝ᵥ y = c ⬝ᵥ xStar := le_antisymm hge hle
  refine ⟨y, hy, hAy, hEq, fun i ↦ ?_⟩
  have hsum : ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k) = 0 := by
    have h2 : ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k) = c ⬝ᵥ xStar - P.b ⬝ᵥ y := by
      have hswap : y ⬝ᵥ (P.A *ᵥ xStar) = c ⬝ᵥ xStar := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hAy]
      calc
        ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k)
            = y ⬝ᵥ (P.A *ᵥ xStar) - P.b ⬝ᵥ y := by
              simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm (P.b _)]
        _ = c ⬝ᵥ xStar - P.b ⬝ᵥ y := by rw [hswap]
    rw [h2, hEq, sub_self]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin P.m)),
      0 ≤ y k * ((P.A *ᵥ xStar) k - P.b k) := fun k _ ↦
    mul_nonneg (hy k) (sub_nonneg.mpr (hxStar' k))
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)

/-- **LP Primal Attainment** on `HPoly`: over any linearly ordered field `R`, if `P.toSet` is
nonempty and `c ⬝ᵥ ·` is bounded below on `P.toSet`, then `c ⬝ᵥ ·` attains its minimum on
`P.toSet`. -/
theorem hpoly_exists_optimal_of_bddBelow {P : HPoly R n} {c : Fin n → R}
    (hne : P.toSet.Nonempty) (hbdd : BddBelow ((c ⬝ᵥ ·) '' P.toSet)) :
    ∃ xStar ∈ P.toSet, ∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfeas : ∃ z, LinearProgramming.IsIneqPrimalFeasible
      (splitFreeMatrix P.A) P.b z := by
    refine ⟨liftFreeVec x₀, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · rw [splitFreeMatrix_mulVec]
      have hsub : (fun j ↦ liftFreeVec x₀ (.inl j) - liftFreeVec x₀ (.inr j)) = x₀ :=
        funext (liftFreeVec_sub x₀)
      rw [hsub]
      exact HPoly.mem_toSet_iff.mp hx₀ i
    · exact liftFreeVec_nonneg x₀
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : BddBelow ((splitFreeCost c ⬝ᵥ ·) ''
      {z | LinearProgramming.IsIneqPrimalFeasible (splitFreeMatrix P.A) P.b z}) := by
    refine ⟨δ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [splitFreeCost_dotProduct]
    apply hδ
    refine ⟨fun j ↦ z (.inl j) - z (.inr j), HPoly.mem_toSet_iff.mpr fun i ↦ ?_, rfl⟩
    have hi := (LinearProgramming.isIneqPrimalFeasible_iff.mp hz).1 i
    rwa [splitFreeMatrix_mulVec] at hi
  obtain ⟨zStar, _, hzStar, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd'
  obtain ⟨hzFeas, hzOpt⟩ := LinearProgramming.isIneqPrimalOptimal_iff.mp hzStar
  let xStar : Fin n → R := fun j ↦ zStar (.inl j) - zStar (.inr j)
  refine ⟨xStar, HPoly.mem_toSet_iff.mpr fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hi := (LinearProgramming.isIneqPrimalFeasible_iff.mp hzFeas).1 i
    rwa [splitFreeMatrix_mulVec] at hi
  · have hxFeas : LinearProgramming.IsIneqPrimalFeasible
        (splitFreeMatrix P.A) P.b (liftFreeVec x) := by
      refine LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, liftFreeVec_nonneg x⟩
      rw [splitFreeMatrix_mulVec,
        show (fun j ↦ liftFreeVec x (.inl j) - liftFreeVec x (.inr j)) = x
          from funext (liftFreeVec_sub x)]
      exact HPoly.mem_toSet_iff.mp hx i
    have hle := hzOpt (liftFreeVec x) hxFeas
    rw [splitFreeCost_dotProduct, splitFreeCost_dotProduct,
      show (fun j ↦ liftFreeVec x (.inl j) - liftFreeVec x (.inr j)) = x
        from funext (liftFreeVec_sub x)] at hle
    exact hle

/-- Over any linearly ordered field `R`, a linear functional bounded below on a nonempty
`Polyhedron R n` attains its minimum on `P`. -/
theorem polyhedron_exists_optimal_of_bddBelow {P : Polyhedron R n} {c : Fin n → R}
    (hne : (P : Set (Fin n → R)).Nonempty)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' (P : Set (Fin n → R)))) :
    ∃ xStar ∈ P, ∀ x ∈ P, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := by
  obtain ⟨H, hH⟩ := P.exists_hpoly
  rw [← hH] at hne hbdd
  obtain ⟨xStar, hxStar, hopt⟩ := hpoly_exists_optimal_of_bddBelow hne hbdd
  rw [hH] at hxStar
  exact ⟨xStar, hxStar, fun x hx ↦ hopt x (by rwa [hH])⟩

/-- Every linear functional attains its minimum on a nonempty bounded polyhedron. -/
theorem polyhedron_exists_optimal_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (hne : (P : Set (Fin n → R)).Nonempty) (c : Fin n → R) :
    ∃ xStar ∈ P, ∀ x ∈ P, c ⬝ᵥ xStar ≤ c ⬝ᵥ x :=
  polyhedron_exists_optimal_of_bddBelow hne (hP.bddBelow_dotProduct c)

/-- **LP Strong Duality & Complementary Slackness** on `polyOfBase base`: if `x* ∈ polyOfBase base`
minimizes `c ⬝ᵥ ·` over `polyOfBase base`, there exist nonnegative weights `w : LRel R n → R`
supported on `base` such that `∑ e ∈ base, w e • e.1 = c`, `∑ e ∈ base, w e * e.2 = c ⬝ᵥ x*`, and
`∀ e ∈ base, w e * (e.1 ⬝ᵥ x* - e.2) = 0`. -/
theorem polyOfBase_strong_duality_of_optimal {base : Finset (LRel R n)} {c xStar : Fin n → R}
    (hxStar : xStar ∈ polyOfBase base) (hopt : ∀ x ∈ polyOfBase base, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) :
    ∃ w : LRel R n → R, (∀ e ∈ base, 0 ≤ w e) ∧
      ∑ e ∈ base, w e • e.1 = c ∧
      ∑ e ∈ base, w e * e.2 = c ⬝ᵥ xStar ∧
      ∀ e ∈ base, w e * (e.1 ⬝ᵥ xStar - e.2) = 0 := by
  classical
  let eqv : Fin base.card ≃ {e // e ∈ base} := base.equivFin.symm
  let H : HPoly R n := ⟨base.card, Matrix.of fun i j ↦ (eqv i).1.1 j, fun i ↦ (eqv i).1.2⟩
  have hH : H.toSet = (polyOfBase base : Set (Fin n → R)) := by
    ext x
    rw [HPoly.mem_toSet_iff, SetLike.mem_coe, mem_polyOfBase_iff]
    refine ⟨fun hx e he ↦ ?_, fun hx i ↦ ?_⟩
    · simpa [H, Matrix.mulVec, dotProduct, eqv] using hx (eqv.symm ⟨e, he⟩)
    · simpa [H, Matrix.mulVec, dotProduct] using hx (eqv i).1 (eqv i).2
  have hxStarH : xStar ∈ H.toSet := by rwa [hH]
  have hoptH : ∀ x ∈ H.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x := fun x hx ↦
    hopt x (by rwa [← SetLike.mem_coe, ← hH])
  obtain ⟨y, hy, hAy, hby, hcs⟩ := hpoly_strong_duality_of_optimal hxStarH hoptH
  let w : LRel R n → R := fun e ↦ if he : e ∈ base then y (eqv.symm ⟨e, he⟩) else 0
  have hsum_eq : ∀ f : LRel R n → R,
      ∑ e ∈ base, w e * f e = ∑ i : Fin base.card, y i * f (eqv i).1 := by
    intro f
    rw [← Finset.sum_attach]
    refine Fintype.sum_equiv eqv.symm _ _ fun ⟨e, he⟩ ↦ ?_
    simp [w, he]
  refine ⟨w, fun e he ↦ by simp only [w, he, ↓reduceDIte]; exact hy _, ?_, ?_, fun e he ↦ ?_⟩
  · ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsum_eq (fun e ↦ e.1 j)]
    have hj := congrFun hAy j
    simpa [H, Matrix.mulVec, dotProduct, mul_comm] using hj
  · rw [hsum_eq Prod.snd]
    simpa [H, dotProduct, mul_comm] using hby
  · simp only [w, he, ↓reduceDIte]
    simpa [H, Matrix.mulVec, dotProduct] using hcs (eqv.symm ⟨e, he⟩)

/-- **Affine Farkas lemma** on `polyOfBase base`: if `polyOfBase base` is nonempty, an affine lower
bound `δ ≤ c ⬝ᵥ x` holds for all `x ∈ polyOfBase base` if and only if there exist nonnegative
weights `w : LRel R n → R` supported on `base` such that `∑ e ∈ base, w e • e.1 = c` and
`δ ≤ ∑ e ∈ base, w e * e.2`. -/
theorem polyOfBase_farkas_affine {base : Finset (LRel R n)}
    (hne : (polyOfBase base : Set (Fin n → R)).Nonempty) (c : Fin n → R) (δ : R) :
    (∀ x ∈ polyOfBase base, δ ≤ c ⬝ᵥ x) ↔
      ∃ w : LRel R n → R, (∀ e ∈ base, 0 ≤ w e) ∧
        ∑ e ∈ base, w e • e.1 = c ∧ δ ≤ ∑ e ∈ base, w e * e.2 := by
  classical
  let eqv : Fin base.card ≃ {e // e ∈ base} := base.equivFin.symm
  let H : HPoly R n := ⟨base.card, Matrix.of fun i j ↦ (eqv i).1.1 j, fun i ↦ (eqv i).1.2⟩
  have hH : H.toSet = (polyOfBase base : Set (Fin n → R)) := by
    ext x
    rw [HPoly.mem_toSet_iff, SetLike.mem_coe, mem_polyOfBase_iff]
    refine ⟨fun hx e he ↦ ?_, fun hx i ↦ ?_⟩
    · simpa [H, Matrix.mulVec, dotProduct, eqv] using hx (eqv.symm ⟨e, he⟩)
    · simpa [H, Matrix.mulVec, dotProduct] using hx (eqv i).1 (eqv i).2
  have hneH : H.toSet.Nonempty := by rwa [hH]
  have hf := hpoly_farkas_affine hneH c δ
  have hlhs : (∀ x ∈ polyOfBase base, δ ≤ c ⬝ᵥ x) ↔ ∀ x ∈ H.toSet, δ ≤ c ⬝ᵥ x := by
    refine forall_congr' fun x ↦ ?_
    rw [hH, SetLike.mem_coe]
  rw [hlhs, hf]
  constructor
  · rintro ⟨y, hy, hAy, hby⟩
    let w : LRel R n → R := fun e ↦ if he : e ∈ base then y (eqv.symm ⟨e, he⟩) else 0
    have hsum_eq : ∀ f : LRel R n → R,
        ∑ e ∈ base, w e * f e = ∑ i : Fin base.card, y i * f (eqv i).1 := by
      intro f
      rw [← Finset.sum_attach]
      refine Fintype.sum_equiv eqv.symm _ _ fun ⟨e, he⟩ ↦ ?_
      simp [w, he]
    refine ⟨w, fun e he ↦ by simp only [w, he, ↓reduceDIte]; exact hy _, ?_, ?_⟩
    · ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsum_eq (fun e ↦ e.1 j)]
      have hj := congrFun hAy j
      simpa [H, Matrix.mulVec, dotProduct, mul_comm] using hj
    · rw [hsum_eq Prod.snd]
      simpa [H, dotProduct, mul_comm] using hby
  · rintro ⟨w, hw, hwc, hwb⟩
    let y : Fin base.card → R := fun i ↦ w (eqv i).1
    have hsum_eq : ∀ f : LRel R n → R,
        ∑ i : Fin base.card, y i * f (eqv i).1 = ∑ e ∈ base, w e * f e := by
      intro f
      rw [← base.sum_attach]
      refine Fintype.sum_equiv eqv _ _ fun i ↦ ?_
      simp [y]
    refine ⟨y, fun i ↦ hw (eqv i).1 (eqv i).2, ?_, ?_⟩
    · ext j
      have hj := congrFun hwc j
      rw [Finset.sum_apply] at hj
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hj' : ((H.Aᵀ *ᵥ y) j) = ∑ i : Fin base.card, y i * (eqv i).1.1 j := by
        simp [H, Matrix.mulVec, dotProduct, mul_comm]
      rw [hj', hsum_eq (fun e ↦ e.1 j), hj]
    · have hb' : H.b ⬝ᵥ y = ∑ i : Fin base.card, y i * (eqv i).1.2 := by
        simp [H, dotProduct, mul_comm]
      rw [hb', hsum_eq Prod.snd]
      exact hwb

/-- **Weak LP Duality** on `HPoly`: for any primal feasible `x ∈ P.toSet` and dual feasible
`y ≥ 0` with `P.Aᵀ *ᵥ y = c`, we have `P.b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem hpoly_weak_duality {P : HPoly R n} {c x : Fin n → R} {y : Fin P.m → R}
    (hx : x ∈ P.toSet) (hy : 0 ≤ y) (hAy : P.Aᵀ *ᵥ y = c) :
    P.b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  have hx' := HPoly.mem_toSet_iff.mp hx
  have h1 : P.b ⬝ᵥ y ≤ (P.A *ᵥ x) ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx' i) (hy i)
  have h2 : (P.A *ᵥ x) ⬝ᵥ y = c ⬝ᵥ x := by
    rw [dotProduct_comm (P.A *ᵥ x) y, dotProduct_mulVec, ← mulVec_transpose, hAy]
  exact h1.trans_eq h2

/-- **Complementary Slackness Characterization of Optimality** on `HPoly`: for `x* ∈ P.toSet`,
`x*` minimizes `c ⬝ᵥ ·` over `P.toSet` if and only if there exists `y ≥ 0` with `P.Aᵀ *ᵥ y = c`
and `y i * ((P.A *ᵥ x*) i - P.b i) = 0` for all `i`. -/
theorem hpoly_isOptimal_iff_complementary_slackness {P : HPoly R n} {c xStar : Fin n → R}
    (hxStar : xStar ∈ P.toSet) :
    (∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) ↔
      ∃ y : Fin P.m → R, 0 ≤ y ∧ P.Aᵀ *ᵥ y = c ∧
        ∀ i : Fin P.m, y i * ((P.A *ᵥ xStar) i - P.b i) = 0 := by
  refine ⟨fun hopt ↦ ?_, fun ⟨y, hy, hAy, hcs⟩ x hx ↦ ?_⟩
  · obtain ⟨y, hy, hAy, _, hcs⟩ := hpoly_strong_duality_of_optimal hxStar hopt
    exact ⟨y, hy, hAy, hcs⟩
  · have hsum : ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcs k
    have hgap : ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k) = c ⬝ᵥ xStar - P.b ⬝ᵥ y := by
      have hswap : y ⬝ᵥ (P.A *ᵥ xStar) = c ⬝ᵥ xStar := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hAy]
      calc
        ∑ k : Fin P.m, y k * ((P.A *ᵥ xStar) k - P.b k)
            = y ⬝ᵥ (P.A *ᵥ xStar) - P.b ⬝ᵥ y := by
              simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm (P.b _)]
        _ = c ⬝ᵥ xStar - P.b ⬝ᵥ y := by rw [hswap]
    have hEq : c ⬝ᵥ xStar = P.b ⬝ᵥ y := sub_eq_zero.mp (hgap.symm.trans hsum)
    rw [hEq]
    exact hpoly_weak_duality hx hy hAy

/-- **Strong LP Duality from Primal and Dual Feasibility** on `HPoly`: over any linearly ordered
field `R`, if `P.toSet` is nonempty and the dual `{y ≥ 0 | P.Aᵀ *ᵥ y = c}` is nonempty, then
both primal and dual attain optimality with zero duality gap `P.b ⬝ᵥ y* = c ⬝ᵥ x*`. -/
theorem hpoly_strong_duality_of_feasible {P : HPoly R n} {c : Fin n → R}
    (hP : P.toSet.Nonempty) (hD : ∃ y : Fin P.m → R, 0 ≤ y ∧ P.Aᵀ *ᵥ y = c) :
    ∃ (xStar : Fin n → R) (yStar : Fin P.m → R),
      xStar ∈ P.toSet ∧ (∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) ∧
      0 ≤ yStar ∧ P.Aᵀ *ᵥ yStar = c ∧
      (∀ y : Fin P.m → R, 0 ≤ y → P.Aᵀ *ᵥ y = c → P.b ⬝ᵥ y ≤ P.b ⬝ᵥ yStar) ∧
      P.b ⬝ᵥ yStar = c ⬝ᵥ xStar := by
  obtain ⟨y₀, hy₀, hAy₀⟩ := hD
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' P.toSet) := by
    refine ⟨P.b ⬝ᵥ y₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hpoly_weak_duality hx hy₀ hAy₀
  obtain ⟨xStar, hxStar, hopt⟩ := hpoly_exists_optimal_of_bddBelow hP hbdd
  obtain ⟨yStar, hyStar, hAyStar, hEq, _⟩ := hpoly_strong_duality_of_optimal hxStar hopt
  refine ⟨xStar, yStar, hxStar, hopt, hyStar, hAyStar, fun y hy hAy ↦ ?_, hEq⟩
  rw [hEq]
  exact hpoly_weak_duality hxStar hy hAy

/-- **Complementary Slackness Characterization of Optimality** on `polyOfBase base`: for
`x* ∈ polyOfBase base`, `x*` minimizes `c ⬝ᵥ ·` over `polyOfBase base` if and only if there exist
nonnegative weights `w : LRel R n → R` on `base` with `∑ e ∈ base, w e • e.1 = c` and
`w e * (e.1 ⬝ᵥ x* - e.2) = 0` for all `e ∈ base`. -/
theorem polyOfBase_isOptimal_iff_complementary_slackness {base : Finset (LRel R n)}
    {c xStar : Fin n → R} (hxStar : xStar ∈ polyOfBase base) :
    (∀ x ∈ polyOfBase base, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) ↔
      ∃ w : LRel R n → R, (∀ e ∈ base, 0 ≤ w e) ∧
        ∑ e ∈ base, w e • e.1 = c ∧
        ∀ e ∈ base, w e * (e.1 ⬝ᵥ xStar - e.2) = 0 := by
  refine ⟨fun hopt ↦ ?_, fun ⟨w, hw, hwc, hcs⟩ x hx ↦ ?_⟩
  · obtain ⟨w, hw, hwc, _, hcs⟩ := polyOfBase_strong_duality_of_optimal hxStar hopt
    exact ⟨w, hw, hwc, hcs⟩
  · have hdot : ∀ z : Fin n → R, c ⬝ᵥ z = ∑ e ∈ base, w e * (e.1 ⬝ᵥ z) := by
      intro z
      rw [← hwc]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hcs_eq : ∀ e ∈ base, w e * (e.1 ⬝ᵥ xStar) = w e * e.2 := fun e he ↦
      sub_eq_zero.mp ((mul_sub (w e) (e.1 ⬝ᵥ xStar) e.2).symm.trans (hcs e he))
    have hEq : c ⬝ᵥ xStar = ∑ e ∈ base, w e * e.2 := by
      rw [hdot xStar]
      exact Finset.sum_congr rfl hcs_eq
    rw [hEq, hdot x]
    have hx' := mem_polyOfBase_iff.mp hx
    exact Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hx' e he) (hw e he)

/-- Non-degenerate 2D strong duality and complementary slackness witness on `HPoly ℝ 2`. -/
theorem exists_hpoly_strong_duality_witness_fin2 :
    ∃ (P : HPoly ℝ 2) (c xStar : Fin 2 → ℝ) (yStar : Fin P.m → ℝ),
      xStar ∈ P.toSet ∧ (∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x) ∧
      0 ≤ yStar ∧ P.Aᵀ *ᵥ yStar = c ∧
      (∀ y : Fin P.m → ℝ, 0 ≤ y → P.Aᵀ *ᵥ y = c → P.b ⬝ᵥ y ≤ P.b ⬝ᵥ yStar) ∧
      P.b ⬝ᵥ yStar = c ⬝ᵥ xStar ∧
      ∀ i : Fin P.m, yStar i * ((P.A *ᵥ xStar) i - P.b i) = 0 := by
  let P : HPoly ℝ 2 := ⟨2, (1 : Matrix (Fin 2) (Fin 2) ℝ), ![1, 2]⟩
  let c : Fin 2 → ℝ := ![3, 4]
  let xStar : Fin 2 → ℝ := ![1, 2]
  let yStar : Fin P.m → ℝ := ![3, 4]
  have hxStar : xStar ∈ P.toSet := by
    rw [HPoly.mem_toSet_iff]
    intro i
    simp only [P, xStar, Matrix.one_mulVec, le_refl]
  have hyStar : 0 ≤ yStar :=
    Fin.forall_fin_two.mpr
      ⟨by simp only [yStar, Pi.zero_apply, Matrix.cons_val_zero]; norm_num,
       by simp only [yStar, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩
  have hAyStar : P.Aᵀ *ᵥ yStar = c := by
    simp only [P, yStar, c, Matrix.transpose_one, Matrix.one_mulVec]
  have hcs : ∀ i : Fin P.m, yStar i * ((P.A *ᵥ xStar) i - P.b i) = 0 := by
    intro i
    simp only [P, xStar, Matrix.one_mulVec, sub_self, mul_zero]
  have hopt : ∀ x ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ x :=
    (hpoly_isOptimal_iff_complementary_slackness hxStar).mpr ⟨yStar, hyStar, hAyStar, hcs⟩
  have hEq : P.b ⬝ᵥ yStar = c ⬝ᵥ xStar := by
    simp only [P, c, xStar, yStar, Matrix.cons_dotProduct, Matrix.head_cons,
      Matrix.tail_cons, Matrix.dotProduct_of_isEmpty]
    norm_num
  refine ⟨P, c, xStar, yStar, hxStar, hopt, hyStar, hAyStar, fun y hy hAy ↦ ?_, hEq, hcs⟩
  rw [hEq]
  exact hpoly_weak_duality hxStar hy hAy

end LPDuality

end Papers.arxiv_2104_15021
