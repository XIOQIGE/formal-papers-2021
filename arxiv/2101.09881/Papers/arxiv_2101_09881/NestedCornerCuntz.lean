module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881,
   https://arxiv.org/abs/2101.09881. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.ATACornerPermanence
public import Papers.arxiv_2101_09881.CutDownApprox

/-!
# Projection Subequivalence and Two-Stage Nested-Corner Cuntz Comparison

Reusable projection decomposition lemmas in stably finite $C^*$-algebras and the two-stage nested
hereditary corner Cuntz comparison engine shared by Cases II, III.I, III.II, and III.III of
Theorems 3.1 and 3.2 of `arXiv:2101.09881v1`, formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».isStablyFinite_of_injective_nonUnitalStarAlgHom`: inheritance of
  stable finiteness along any injective non-unital $*$-algebra homomorphism between unital
  $C^*$-algebras.
- `Papers.«arxiv-2101.09881».eq_zero_of_succ_nsmul_ofLevelOne_proj_le`: stable finiteness
  cancellation $(l + 1)\langle p \rangle \le l \langle p \rangle \implies p = 0$ for projections.
- `Papers.«arxiv-2101.09881».exists_proj_orthog_add_eq_of_ofLevelOne_le`,
  `Papers.«arxiv-2101.09881».exists_pos_orthog_add_le_of_ofLevelOne_le_sum`:
  orthogonal projection complements and positive subequivalence complements.
- `Papers.«arxiv-2101.09881».exists_nested_corner_cutDown_bound`: two-stage
  $\mathrm{ATA}\mathcal{P}$ nested-corner Cuntz comparison pullback across
  $E = \gamma_n(1) A \gamma_n(1)$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 3, Theorem 3.1 (`\label{thm:3.1}`, lines 188--591) and Theorem 3.2 (`\label{thm:3.2}`,
  lines 594--1115): projection complement and two-stage corner comparison arguments.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

/-! ### Part 1: Projection Subequivalence and Stable Finiteness Helpers -/

section ProjectionSubequivHelpers

/-- Stable finiteness is inherited by any unital $C^*$-algebra $D$ admitting an injective
non-unital $*$-algebra homomorphism $\iota : D \to_{\star} B$ into a stably finite unital
$C^*$-algebra $B$. -/
theorem isStablyFinite_of_injective_nonUnitalStarAlgHom
    {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (hB_sf : StarProjection.IsStablyFinite B) (ι : D →⋆ₙₐ[ℂ] B) (hι : Function.Injective ι) :
    StarProjection.IsStablyFinite D := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨.one _, fun q _ _ _ ↦ Subsingleton.elim q 1⟩
  · have hM_pf := (hB_sf m).2
    let eB := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := B)
    let ιM : CStarMatrix (Fin m) (Fin m) D →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) B :=
      CStarMatrix.mapₙₐ ι
    have hιM_inj : Function.Injective ιM := fun M₁ M₂ h ↦ CStarMatrix.ext fun i j ↦ hι <| by
      simpa [ιM] using congrArg (fun N : CStarMatrix (Fin m) (Fin m) B ↦ N i j) h
    refine ⟨.one _, fun q hq _ ⟨v, hv1, hvq⟩ ↦ ?_⟩
    let eD := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := D)
    let vM : CStarMatrix (Fin m) (Fin m) D := eD v
    let qM : CStarMatrix (Fin m) (Fin m) D := eD q
    have hvM1 : star vM * vM = 1 := by
      dsimp only [vM]; rw [← map_star eD, ← map_mul eD, hv1, map_one]
    have hvMq : vM * star vM = qM := by
      dsimp only [vM, qM]; rw [← map_star eD, ← map_mul eD, hvq]
    let p₀ : CStarMatrix (Fin m) (Fin m) B := ιM 1
    let v' : CStarMatrix (Fin m) (Fin m) B := ιM vM
    let q' : CStarMatrix (Fin m) (Fin m) B := ιM qM
    have hp₀ : IsStarProjection p₀ := (IsStarProjection.one _).map ιM
    have hv'1 : star v' * v' = p₀ := by
      dsimp only [p₀, v']; rw [← map_star ιM, ← map_mul ιM, hvM1]
    have hv'q : v' * star v' = q' := by
      dsimp only [q', v']; rw [← map_star ιM, ← map_mul ιM, hvMq]
    have hp₀v' : p₀ * v' = v' := by
      dsimp only [p₀, v']; rw [← map_mul ιM, one_mul]
    have hv'p₀ : v' * p₀ = v' := by
      dsimp only [p₀, v']; rw [← map_mul ιM, mul_one]
    have h1mp₀_v' : (1 - p₀) * v' = 0 := by rw [sub_mul, one_mul, hp₀v', sub_self]
    have hv'_1mp₀ : v' * (1 - p₀) = 0 := by rw [mul_sub, mul_one, hv'p₀, sub_self]
    have h1mp₀_sv' : (1 - p₀) * star v' = 0 := by
      simpa only [star_sub, star_one, star_zero, hp₀.isSelfAdjoint.star_eq, star_mul, star_star]
        using congrArg star hv'_1mp₀
    have hsv'_1mp₀ : star v' * (1 - p₀) = 0 := by
      simpa only [star_sub, star_one, star_zero, hp₀.isSelfAdjoint.star_eq, star_mul, star_star]
        using congrArg star h1mp₀_v'
    let u : CStarMatrix (Fin m) (Fin m) B := v' + (1 - p₀)
    have hu1 : star u * u = 1 := by
      dsimp only [u]
      rw [star_add, add_mul, mul_add, mul_add, star_sub, star_one, hp₀.isSelfAdjoint.star_eq,
        hv'1, hsv'_1mp₀, h1mp₀_v', hp₀.one_sub.isIdempotentElem.eq, add_zero, zero_add,
        add_sub_cancel]
    have hu_star : u * star u = q' + (1 - p₀) := by
      dsimp only [u]
      rw [star_add, add_mul, mul_add, mul_add, star_sub, star_one, hp₀.isSelfAdjoint.star_eq,
        hv'q, hv'_1mp₀, h1mp₀_sv', hp₀.one_sub.isIdempotentElem.eq, add_zero, zero_add]
    have hu1_mat : star (eB.symm u) * (eB.symm u) = 1 := by
      rw [← map_star eB.symm, ← map_mul eB.symm, hu1, map_one]
    have he_mat : IsStarProjection (eB.symm u * star (eB.symm u)) := ⟨by
      change (eB.symm u * star (eB.symm u)) * (eB.symm u * star (eB.symm u)) =
        eB.symm u * star (eB.symm u)
      calc (eB.symm u * star (eB.symm u)) * (eB.symm u * star (eB.symm u))
          = eB.symm u * (star (eB.symm u) * eB.symm u) * star (eB.symm u) := by noncomm_ring
        _ = eB.symm u * star (eB.symm u) := by rw [hu1_mat, mul_one],
      IsSelfAdjoint.mul_star_self _⟩
    have hu_star_mat : (eB.symm u) * star (eB.symm u) = 1 :=
      hM_pf (eB.symm u * star (eB.symm u)) he_mat
        (StarProjection.projLe_one_right _) ⟨eB.symm u, hu1_mat, rfl⟩
    have hu_star_one : u * star u = 1 :=
      eB.symm.injective (hu_star_mat.trans (map_one eB.symm).symm)
    have hq'_eq : q' = p₀ := by
      have hsum : q' + (1 - p₀) = p₀ + (1 - p₀) := by
        rw [← hu_star, hu_star_one, add_sub_cancel]
      exact add_right_cancel hsum
    exact eD.injective (hιM_inj hq'_eq)

private lemma isStarProjection_ofMatrix_diagonal
    {A : Type*} [NonUnitalCStarAlgebra A] {m : ℕ} {f : Fin m → A}
    (hf : ∀ i, IsStarProjection (f i)) :
    IsStarProjection (CStarMatrix.ofMatrix (Matrix.diagonal f)) :=
  ⟨by
    ext i j; simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [(hf i).isIdempotentElem.eq]
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by by_cases hkj : k = j <;> simp [hij, hkj],
   by
    ext i j; simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [(hf i).isSelfAdjoint.star_eq]
    · simp [hij, Ne.symm hij]⟩

/-- In a stably finite unital $C^*$-algebra $A$, a projection $p$ satisfying
$(l + 1)\langle p \rangle \le l \langle p \rangle$ must vanish. -/
theorem eq_zero_of_succ_nsmul_ofLevelOne_proj_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA_sf : StarProjection.IsStablyFinite A) {p : A} (hp : IsStarProjection p) (l : ℕ)
    (hle : (l + 1) • CuntzSemigroup.ofLevelOne p hp.nonneg ≤
      l • CuntzSemigroup.ofLevelOne p hp.nonneg) :
    p = 0 := by
  let m : ℕ := l + 1
  let P_big : CStarMatrix (Fin m) (Fin m) A :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin m ↦ p)
  let P_small : CStarMatrix (Fin m) (Fin m) A :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun j : Fin m ↦ if j.val < l then p else 0)
  have hP_big : IsStarProjection P_big := isStarProjection_ofMatrix_diagonal fun _ ↦ hp
  have hP_small : IsStarProjection P_small := isStarProjection_ofMatrix_diagonal fun j ↦ by
    split_ifs
    · exact hp
    · exact .zero A
  have hbig_small : P_big * P_small = P_small := by
    ext i j; simp only [P_big, P_small, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      by_cases hil : i.val < l <;> simp [hil, hp.isIdempotentElem.eq]
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : k = j <;> simp [hij, hkj]
  have hle_mat : CStarAlgebra.CuntzSubequiv P_big P_small := by
    rw [← CuntzSemigroup.ofMatrixPos_le_ofMatrixPos_iff hP_big.nonneg hP_small.nonneg,
      ← CuntzSemigroup.sum_ofLevelOne (fun _ : Fin m ↦ p) (fun _ ↦ hp.nonneg),
      ← CuntzSemigroup.sum_ofLevelOne (fun j : Fin m ↦ if j.val < l then p else 0)
        (fun j ↦ by
          split_ifs
          · exact hp.nonneg
          · exact le_rfl)]
    have hlhs : (∑ _ : Fin m, CuntzSemigroup.ofLevelOne p hp.nonneg) =
        (l + 1) • CuntzSemigroup.ofLevelOne p hp.nonneg := by
      simp [m, Finset.sum_const, Finset.card_univ]
    have hrhs : (∑ j : Fin m, CuntzSemigroup.ofLevelOne (if j.val < l then p else 0)
        (by
          split_ifs
          · exact hp.nonneg
          · exact le_rfl)) =
        l • CuntzSemigroup.ofLevelOne p hp.nonneg := by
      have hsplit : (∑ j : Fin m, CuntzSemigroup.ofLevelOne (if j.val < l then p else 0)
          (by
            split_ifs
            · exact hp.nonneg
            · exact le_rfl)) =
          ∑ j : Fin m, if j.val < l then CuntzSemigroup.ofLevelOne p hp.nonneg else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp
      rw [hsplit, ← Finset.sum_filter, Finset.sum_const]
      have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val < l).card = l := by
        have h1 : (Finset.univ.filter fun j : Fin m ↦ j.val < l) =
            (Finset.range l).attach.map ⟨fun x ↦ ⟨x.1, Nat.lt_succ_of_lt
              (Finset.mem_range.mp x.2)⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach]
          exact ⟨fun h ↦ ⟨⟨j.1, Finset.mem_range.mpr h⟩, rfl⟩,
            fun ⟨x, hx⟩ ↦ by rw [← hx]; exact Finset.mem_range.mp x.2⟩
        rw [h1, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hcard]
    rw [hlhs, hrhs]; exact hle
  obtain ⟨R, hR, hR_le_small, v, hvv1, hvvr⟩ :=
    (CStarAlgebra.cuntzSubequiv_iff_murrayVonNeumannSubequiv hP_big hP_small).mp hle_mat
  have hRs_small : P_small * R = R :=
    (StarProjection.projLe_iff_mul_eq_right hR hP_small).mp hR_le_small
  have hRs : P_big * R = R := by
    calc P_big * R = P_big * (P_small * R) := by rw [hRs_small]
      _ = (P_big * P_small) * R := by noncomm_ring
      _ = R := by rw [hbig_small, hRs_small]
  have hRs_right : R * P_big = R := by
    simpa only [star_mul, hP_big.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
      using congrArg star hRs
  let eB := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := A)
  let Q : Matrix (Fin m) (Fin m) A := 1 - eB.symm P_big + eB.symm R
  have hPb_e : IsStarProjection (eB.symm P_big) := hP_big.map eB.symm.toNonUnitalStarAlgHom
  have hR_e : IsStarProjection (eB.symm R) := hR.map eB.symm.toNonUnitalStarAlgHom
  have hPbR : eB.symm P_big * eB.symm R = eB.symm R := by rw [← map_mul, hRs]
  have hRPb : eB.symm R * eB.symm P_big = eB.symm R := by rw [← map_mul, hRs_right]
  have h1mPb_R : (1 - eB.symm P_big) * eB.symm R = 0 := by
    rw [sub_mul, one_mul, hPbR, sub_self]
  have hR_1mPb : eB.symm R * (1 - eB.symm P_big) = 0 := by
    rw [mul_sub, mul_one, hRPb, sub_self]
  have hQ : IsStarProjection Q := ⟨by
    change ((1 - eB.symm P_big) + eB.symm R) * ((1 - eB.symm P_big) + eB.symm R) =
      (1 - eB.symm P_big) + eB.symm R
    calc ((1 - eB.symm P_big) + eB.symm R) * ((1 - eB.symm P_big) + eB.symm R)
        = (1 - eB.symm P_big) * (1 - eB.symm P_big) +
            (1 - eB.symm P_big) * eB.symm R +
            eB.symm R * (1 - eB.symm P_big) + eB.symm R * eB.symm R := by noncomm_ring
      _ = (1 - eB.symm P_big) + eB.symm R := by
          rw [hPb_e.one_sub.isIdempotentElem.eq, h1mPb_R, hR_1mPb, hR_e.isIdempotentElem.eq]
          abel
    , (hPb_e.one_sub.isSelfAdjoint).add hR_e.isSelfAdjoint⟩
  let v₀ : Matrix (Fin m) (Fin m) A := eB.symm R * eB.symm v * eB.symm P_big
  have hv₀_l : (1 - eB.symm P_big) * v₀ = 0 := by
    dsimp [v₀]
    calc (1 - eB.symm P_big) * (eB.symm R * eB.symm v * eB.symm P_big)
        = ((1 - eB.symm P_big) * eB.symm R) * eB.symm v * eB.symm P_big := by noncomm_ring
      _ = 0 := by rw [h1mPb_R, zero_mul, zero_mul]
  have hv₀_r : v₀ * (1 - eB.symm P_big) = 0 := by
    dsimp [v₀]
    calc (eB.symm R * eB.symm v * eB.symm P_big) * (1 - eB.symm P_big)
        = eB.symm R * eB.symm v * (eB.symm P_big * (1 - eB.symm P_big)) := by noncomm_ring
      _ = 0 := by rw [mul_sub, mul_one, hPb_e.isIdempotentElem.eq, sub_self, mul_zero]
  have hvv1' : star (eB.symm v) * eB.symm v = eB.symm P_big := by
    rw [← map_star, ← map_mul, hvv1]
  have hvvr' : eB.symm v * star (eB.symm v) = eB.symm R := by
    rw [← map_star, ← map_mul, hvvr]
  have hv₀_star : v₀ * star v₀ = eB.symm R := by
    have hs : star v₀ = eB.symm P_big * star (eB.symm v) * eB.symm R := by
      dsimp [v₀]; simp only [star_mul, hPb_e.isSelfAdjoint.star_eq, hR_e.isSelfAdjoint.star_eq]
      noncomm_ring
    rw [hs]; dsimp [v₀]
    calc eB.symm R * eB.symm v * eB.symm P_big *
            (eB.symm P_big * star (eB.symm v) * eB.symm R)
        = eB.symm R * eB.symm v * (eB.symm P_big * eB.symm P_big) *
            star (eB.symm v) * eB.symm R := by noncomm_ring
      _ = eB.symm R * (eB.symm v * star (eB.symm v)) *
            (eB.symm v * star (eB.symm v)) * eB.symm R := by
          rw [hPb_e.isIdempotentElem.eq, ← hvv1']; noncomm_ring
      _ = eB.symm R := by
          rw [hvvr', hR_e.isIdempotentElem.eq, hR_e.isIdempotentElem.eq, hR_e.isIdempotentElem.eq]
  have hstar_v₀ : star v₀ * v₀ = eB.symm P_big := by
    have hs : star v₀ = eB.symm P_big * star (eB.symm v) * eB.symm R := by
      dsimp [v₀]; simp only [star_mul, hPb_e.isSelfAdjoint.star_eq, hR_e.isSelfAdjoint.star_eq]
      noncomm_ring
    rw [hs]; dsimp [v₀]
    calc eB.symm P_big * star (eB.symm v) * eB.symm R *
            (eB.symm R * eB.symm v * eB.symm P_big)
        = eB.symm P_big * star (eB.symm v) * (eB.symm R * eB.symm R) *
            eB.symm v * eB.symm P_big := by noncomm_ring
      _ = eB.symm P_big * (star (eB.symm v) * eB.symm v) *
            (star (eB.symm v) * eB.symm v) * eB.symm P_big := by
          rw [hR_e.isIdempotentElem.eq, ← hvvr']; noncomm_ring
      _ = eB.symm P_big := by
          rw [hvv1', hPb_e.isIdempotentElem.eq, hPb_e.isIdempotentElem.eq,
            hPb_e.isIdempotentElem.eq]
  have h1mPb_star : (1 - eB.symm P_big) * star v₀ = 0 := by
    simpa only [star_mul, hPb_e.one_sub.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hv₀_r
  have hstar_1mPb : star v₀ * (1 - eB.symm P_big) = 0 := by
    simpa only [star_sub, star_one, hPb_e.isSelfAdjoint.star_eq, star_mul, star_zero]
      using congrArg star hv₀_l
  let w : Matrix (Fin m) (Fin m) A := (1 - eB.symm P_big) + v₀
  have hw_mvn : StarProjection.MurrayVonNeumannEquiv (1 : Matrix (Fin m) (Fin m) A) Q := by
    refine ⟨w, ?_, ?_⟩
    · dsimp [w]
      rw [star_add, hPb_e.one_sub.isSelfAdjoint.star_eq, mul_add, add_mul, add_mul,
        hPb_e.one_sub.isIdempotentElem.eq, hstar_1mPb, hv₀_l, hstar_v₀,
        add_zero, zero_add, sub_add_cancel]
    · dsimp [w, Q]
      rw [star_add, hPb_e.one_sub.isSelfAdjoint.star_eq, mul_add, add_mul, add_mul,
        hPb_e.one_sub.isIdempotentElem.eq, hv₀_r, h1mPb_star, hv₀_star,
        add_zero, zero_add]
  have hQ_eq1 : Q = 1 :=
    (StarProjection.isFiniteProjection_iff.mp
      (StarProjection.isProjectionFinite_iff.mp (hA_sf m))).2 Q hQ
      ((StarProjection.projLe_iff_mul_eq_right hQ (.one _)).mpr (one_mul Q)) hw_mvn
  have hR_eq_big : R = P_big := eB.symm.injective <| by
    have hsub : eB.symm R - eB.symm P_big = 0 := by
      have : Q - 1 = eB.symm R - eB.symm P_big := by dsimp [Q]; abel
      rw [← this, hQ_eq1, sub_self]
    exact sub_eq_zero.mp hsub
  have hsmall_eq_big : P_small = P_big := by
    have hR_small_r : R * P_small = R := by
      simpa only [star_mul, hP_small.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
        using congrArg star hRs_small
    calc P_small = P_big * P_small := hbig_small.symm
      _ = R * P_small := by rw [hR_eq_big]
      _ = R := hR_small_r
      _ = P_big := hR_eq_big
  let last : Fin m := ⟨l, Nat.lt_succ_self l⟩
  have hentry := congrArg (fun M : CStarMatrix (Fin m) (Fin m) A ↦ M last last) hsmall_eq_big
  simpa [P_small, P_big, last] using hentry.symm

/-- If $p, q \in A$ are $*$-projections with $\langle p \rangle \le \langle q \rangle$, there
exists a $*$-projection $s \in A$ with $\langle p \rangle + \langle s \rangle = \langle q \rangle$
(and $s \ne 0$ whenever $\langle q \rangle \ne \langle p \rangle$). -/
theorem exists_proj_orthog_add_eq_of_ofLevelOne_le
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hle : CuntzSemigroup.ofLevelOne p hp.nonneg ≤ CuntzSemigroup.ofLevelOne q hq.nonneg) :
    ∃ (s : A) (hs : IsStarProjection s),
      CuntzSemigroup.ofLevelOne p hp.nonneg + CuntzSemigroup.ofLevelOne s hs.nonneg =
        CuntzSemigroup.ofLevelOne q hq.nonneg ∧
      (CuntzSemigroup.ofLevelOne q hq.nonneg ≠ CuntzSemigroup.ofLevelOne p hp.nonneg → s ≠ 0) := by
  rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff hp.nonneg hq.nonneg,
    CStarAlgebra.cuntzSubequiv_iff_murrayVonNeumannSubequiv hp hq] at hle
  obtain ⟨r, hr, hrq, v, hvv1, hvvr⟩ := hle
  have hqr : q * r = r := (StarProjection.projLe_iff_mul_eq_right hr hq).mp hrq
  have hrq' : r * q = r := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq]
      using congrArg star hqr
  let s : A := q - r
  have hs : IsStarProjection s := ⟨by
    change (q - r) * (q - r) = q - r
    calc (q - r) * (q - r) = q * q - q * r - r * q + r * r := by noncomm_ring
      _ = q - r := by rw [hq.isIdempotentElem.eq, hr.isIdempotentElem.eq, hqr, hrq']; abel
    , hq.isSelfAdjoint.sub hr.isSelfAdjoint⟩
  have hrs0 : r * s = 0 := by
    change r * (q - r) = 0; rw [mul_sub, hrq', hr.isIdempotentElem.eq, sub_self]
  have hp_eq_r : CuntzSemigroup.ofLevelOne p hp.nonneg = CuntzSemigroup.ofLevelOne r hr.nonneg := by
    apply le_antisymm
    · rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff hp.nonneg hr.nonneg]
      have h1 : star v * r * v = p := by
        rw [← hvvr, ← hvv1]
        calc star v * (v * star v) * v = (star v * v) * (star v * v) := by noncomm_ring
          _ = star v * v := by rw [hvv1, hp.isIdempotentElem.eq]
      exact h1 ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul r v
    · rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff hr.nonneg hp.nonneg]
      have h2 : star (star v) * p * star v = r := by
        rw [star_star, ← hvv1, ← hvvr]
        calc v * (star v * v) * star v = (v * star v) * (v * star v) := by noncomm_ring
          _ = v * star v := by rw [hvvr, hr.isIdempotentElem.eq]
      exact h2 ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul p (star v)
  have hsum : CuntzSemigroup.ofLevelOne p hp.nonneg + CuntzSemigroup.ofLevelOne s hs.nonneg =
      CuntzSemigroup.ofLevelOne q hq.nonneg := by
    have hadd := CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero hr.nonneg hs.nonneg hrs0
    have hrs_eq : (⟨r + s, add_nonneg hr.nonneg hs.nonneg⟩ : {x : A // 0 ≤ x}) = ⟨q, hq.nonneg⟩ :=
      Subtype.ext (add_sub_cancel r q)
    rw [hp_eq_r, ← hadd]
    exact congrArg (fun z : {x : A // 0 ≤ x} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hrs_eq
  refine ⟨s, hs, hsum, fun hne hs0 ↦ hne ?_⟩
  have h0 : CuntzSemigroup.ofLevelOne s hs.nonneg = 0 := by
    have hs_eq : (⟨s, hs.nonneg⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ := Subtype.ext hs0
    exact (congrArg (fun z : {x : A // 0 ≤ x} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hs_eq).trans
      CuntzSemigroup.ofLevelOne_zero
  rw [h0, add_zero] at hsum; exact hsum.symm

private lemma single_mul_cstarMatrix_mul_single_diag
    {A : Type*} [CStarAlgebra A]
    {m : ℕ} (r i j s : Fin m) (M : CStarMatrix (Fin m) (Fin m) A) :
    (CStarMatrix.ofMatrix (Matrix.single r i (1 : A)) : CStarMatrix (Fin m) (Fin m) A) * M *
      CStarMatrix.ofMatrix (Matrix.single j s (1 : A)) =
      CStarMatrix.ofMatrix (Matrix.single r s (M i j)) := by
  ext p q
  have hL (k : Fin m) :
      ((CStarMatrix.ofMatrix (Matrix.single r i (1 : A)) : CStarMatrix (Fin m) (Fin m) A) * M)
        p k = if r = p then M i k else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
    by_cases hrp : r = p <;> simp [hrp]
  rw [CStarMatrix.mul_apply]; simp_rw [hL]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  by_cases hrp : r = p <;> by_cases hsq : s = q <;> simp [hrp, hsq]

private lemma singleDiagHom_eq_ofMatrix
    {A : Type*} [NonUnitalCStarAlgebra A] {m : ℕ} (j : Fin m) (a : A) :
    singleDiagHom j a = CStarMatrix.ofMatrix (Matrix.single j j a) := by
  ext r s; simp

private lemma exists_pos_entry_of_proj_le_proj_matrix
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (hm : 1 ≤ m)
    {P_mat Q_mat : CStarMatrix (Fin m) (Fin m) A}
    (hP_mat : IsStarProjection P_mat) (hQ_mat : IsStarProjection Q_mat)
    (hle' : CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg ≤
      CuntzSemigroup.ofLevelOne Q_mat hQ_mat.nonneg)
    (hne' : CuntzSemigroup.ofLevelOne Q_mat hQ_mat.nonneg ≠
      CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg) :
    ∃ (s₀ : A) (hs₀ : 0 ≤ s₀), s₀ ≠ 0 ∧
      CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg +
        CuntzSemigroup.ofLevelOne (singleDiagHom ⟨0, hm⟩ s₀)
          (map_nonneg (singleDiagHom ⟨0, hm⟩) hs₀) ≤
      CuntzSemigroup.ofLevelOne Q_mat hQ_mat.nonneg := by
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨S, hS, hsumS, hS_ne⟩ := exists_proj_orthog_add_eq_of_ofLevelOne_le hP_mat hQ_mat hle'
  have hS0 : S ≠ 0 := hS_ne hne'
  have hex_entry : ∃ i₁ j₁ : Fin m, S i₁ j₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hS0 (CStarMatrix.ext hall)
  obtain ⟨i₁, j₁, hij0⟩ := hex_entry
  let s₀ : A := S i₁ i₁
  have hS_mul_star : S * star S = S := by
    rw [hS.isSelfAdjoint.star_eq, hS.isIdempotentElem.eq]
  have hs₀_eq : s₀ = ∑ j : Fin m, S i₁ j * star (S i₁ j) := by
    have h1 := congrArg (fun M : CStarMatrix (Fin m) (Fin m) A ↦ M i₁ i₁) hS_mul_star
    simpa [s₀, CStarMatrix.mul_apply, CStarMatrix.star_apply] using h1.symm
  have hs₀ : 0 ≤ s₀ := by
    rw [hs₀_eq]; refine Finset.sum_nonneg fun j _ ↦ ?_
    simpa only [star_star] using star_mul_self_nonneg (star (S i₁ j))
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hij0 <| norm_eq_zero.mp <| by
    have hterm_le : S i₁ j₁ * star (S i₁ j₁) ≤ s₀ := by
      rw [hs₀_eq]
      exact Finset.single_le_sum (fun j _ ↦ by
        simpa only [star_star] using star_mul_self_nonneg (star (S i₁ j))) (Finset.mem_univ j₁)
    have hterm0 : S i₁ j₁ * star (S i₁ j₁) = 0 :=
      le_antisymm (hterm_le.trans (h0 ▸ le_rfl))
        (by simpa only [star_star] using star_mul_self_nonneg (star (S i₁ j₁)))
    have hn := CStarRing.norm_self_mul_star (x := S i₁ j₁)
    rw [hterm0, norm_zero] at hn
    nlinarith [norm_nonneg (S i₁ j₁)]
  have hs₀_le_S : CuntzSemigroup.ofLevelOne (singleDiagHom i₀ s₀)
      (map_nonneg (singleDiagHom i₀) hs₀) ≤ CuntzSemigroup.ofLevelOne S hS.nonneg := by
    rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
    let E₁ : CStarMatrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix (Matrix.single i₁ i₀ 1)
    have hstarE₁ : star E₁ = CStarMatrix.ofMatrix (Matrix.single i₀ i₁ (1 : A)) := by
      ext r s
      simp only [E₁, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
      by_cases hi₁s : i₁ = s <;> by_cases hi₀r : i₀ = r <;> simp_all
    have heq : singleDiagHom i₀ s₀ = star E₁ * S * E₁ := by
      rw [singleDiagHom_eq_ofMatrix, hstarE₁]
      exact (single_mul_cstarMatrix_mul_single_diag i₀ i₁ i₁ i₀ S).symm
    exact heq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul S E₁
  refine ⟨s₀, hs₀, hs₀_ne, ?_⟩
  exact (add_le_add_right hs₀_le_S _).trans_eq hsumS

private lemma cuntzSemigroup_map_singleDiagHom_zero_le_iff
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (hm : 1 ≤ m) {x y : CuntzSemigroup A} :
    CuntzSemigroup.map (singleDiagHom ⟨0, hm⟩) x ≤
      CuntzSemigroup.map (singleDiagHom ⟨0, hm⟩) y ↔ x ≤ y := by
  simp only [← cuntzSemigroupMatrixOrderIso_symm_apply hm, OrderIsoClass.map_le_map_iff]

private lemma ofLevelOne_diagonal_proj_eq_map_sum
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (i₀ : Fin m) {q : Fin m → A} (hq : ∀ i, IsStarProjection (q i))
    (hQ_mat : IsStarProjection (CStarMatrix.ofMatrix (Matrix.diagonal q))) :
    CuntzSemigroup.ofLevelOne (CStarMatrix.ofMatrix (Matrix.diagonal q)) hQ_mat.nonneg =
      CuntzSemigroup.map (singleDiagHom i₀)
        (∑ i : Fin m, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg) := by
  classical
  let Q_mat : CStarMatrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix (Matrix.diagonal q)
  rw [map_sum]
  have hdiag_sum : Q_mat = ∑ i : Fin m, singleDiagHom i (q i) := by
    ext r s
    simp only [Q_mat, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, CStarMatrix.sum_apply,
      singleDiagHom_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ by simp [hir]) (by simp)]
    by_cases hrs : r = s <;> simp [hrs]
  have horth {i j : Fin m} (hij : i ≠ j) :
      singleDiagHom i (q i) * singleDiagHom j (q j) = 0 := by
    ext r s
    simp only [CStarMatrix.mul_apply, singleDiagHom_apply, Matrix.single_apply,
      CStarMatrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hij.symm]
    · simp [hik]
  have hfin_sum : ∀ s : Finset (Fin m),
      CuntzSemigroup.ofLevelOne (∑ i ∈ s, singleDiagHom i (q i))
        (Finset.sum_nonneg fun i _ ↦ map_nonneg (singleDiagHom i) (hq i).nonneg) =
      ∑ i ∈ s, CuntzSemigroup.ofLevelOne (singleDiagHom i (q i))
        (map_nonneg (singleDiagHom i) (hq i).nonneg) := fun s ↦
    Finset.induction_on s (by simp) fun i s his ih ↦ by
      have hmul0 : singleDiagHom i (q i) * ∑ j ∈ s, singleDiagHom j (q j) = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj ↦ horth (fun h ↦ his (h ▸ hj))
      have hadd := CuntzSemigroup.ofLevelOne_add_eq_of_mul_eq_zero
        (map_nonneg (singleDiagHom i) (hq i).nonneg)
        (Finset.sum_nonneg fun j _ ↦ map_nonneg (singleDiagHom j) (hq j).nonneg) hmul0
      have hsub : (⟨∑ j ∈ insert i s, singleDiagHom j (q j),
          Finset.sum_nonneg fun j _ ↦ map_nonneg (singleDiagHom j) (hq j).nonneg⟩ :
          {M : CStarMatrix (Fin m) (Fin m) A // 0 ≤ M}) =
          ⟨singleDiagHom i (q i) + ∑ j ∈ s, singleDiagHom j (q j),
            add_nonneg (map_nonneg (singleDiagHom i) (hq i).nonneg)
              (Finset.sum_nonneg fun j _ ↦ map_nonneg (singleDiagHom j) (hq j).nonneg)⟩ :=
        Subtype.ext (Finset.sum_insert his)
      rw [(congrArg (fun z : {M : CStarMatrix (Fin m) (Fin m) A // 0 ≤ M} ↦
          CuntzSemigroup.ofLevelOne z.1 z.2) hsub).trans hadd,
        Finset.sum_insert his, ih]
  have hQ_sub : (⟨Q_mat, hQ_mat.nonneg⟩ : {M : CStarMatrix (Fin m) (Fin m) A // 0 ≤ M}) =
      ⟨∑ i : Fin m, singleDiagHom i (q i),
        Finset.sum_nonneg fun i _ ↦ map_nonneg (singleDiagHom i) (hq i).nonneg⟩ :=
    Subtype.ext hdiag_sum
  have h1 := (congrArg (fun z : {M : CStarMatrix (Fin m) (Fin m) A // 0 ≤ M} ↦
    CuntzSemigroup.ofLevelOne z.1 z.2) hQ_sub).trans (hfin_sum Finset.univ)
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [CuntzSemigroup.map_ofLevelOne, CuntzSemigroup.ofLevelOne_eq_ofLevelOne_iff]
  let U : CStarMatrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix (Matrix.single i i₀ 1)
  have hUstar : star U = CStarMatrix.ofMatrix (Matrix.single i₀ i (1 : A)) := by
    ext r s
    simp only [U, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
    by_cases hi₀r : i₀ = r <;> by_cases his : i = s
    · subst hi₀r; subst his; simp
    · subst hi₀r; simp [his]
    · subst his; simp [hi₀r]
    · simp [hi₀r, his]
  refine ⟨?_, ?_⟩
  · have heq : singleDiagHom i (q i) = U * singleDiagHom i₀ (q i) * star U := by
      have h1' : singleDiagHom i₀ (q i) i₀ i₀ = q i := by simp
      calc singleDiagHom i (q i)
          = CStarMatrix.ofMatrix (Matrix.single i i (singleDiagHom i₀ (q i) i₀ i₀)) := by
            rw [h1', singleDiagHom_eq_ofMatrix]
        _ = U * singleDiagHom i₀ (q i) * star U := by
            rw [hUstar]
            exact (single_mul_cstarMatrix_mul_single_diag i i₀ i₀ i (singleDiagHom i₀ (q i))).symm
    have hst : U * singleDiagHom i₀ (q i) * star U =
        star (star U) * singleDiagHom i₀ (q i) * star U := by rw [star_star]
    rw [heq, hst]; exact CStarAlgebra.cuntzSubequiv_star_mul_mul _ _
  · have heq : singleDiagHom i₀ (q i) = star U * singleDiagHom i (q i) * U := by
      have h1' : singleDiagHom i (q i) i i = q i := by simp
      calc singleDiagHom i₀ (q i)
          = CStarMatrix.ofMatrix (Matrix.single i₀ i₀ (singleDiagHom i (q i) i i)) := by
            rw [h1', singleDiagHom_eq_ofMatrix]
        _ = star U * singleDiagHom i (q i) * U := by
            rw [hUstar]
            exact (single_mul_cstarMatrix_mul_single_diag i₀ i i i₀ (singleDiagHom i (q i))).symm
    rw [heq]; exact CStarAlgebra.cuntzSubequiv_star_mul_mul _ _

/-- Matrix-sum version of `exists_proj_orthog_add_eq_of_ofLevelOne_le`: if
$\langle p \rangle \le \sum_{i < m} \langle q_i \rangle$ for $*$-projections $p, q_i \in A$ with
strict inequality $\sum_{i < m} \langle q_i \rangle \ne \langle p \rangle$ ($m \ge 1$), there
exists a nonzero positive element $s_0 \in A_+$ with
$\langle p \rangle + \langle s_0 \rangle \le \sum_{i < m} \langle q_i \rangle$. -/
theorem exists_pos_orthog_add_le_of_ofLevelOne_le_sum
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m : ℕ} (hm : 1 ≤ m) {p : A} (hp : IsStarProjection p)
    {q : Fin m → A} (hq : ∀ i, IsStarProjection (q i))
    (hle : CuntzSemigroup.ofLevelOne p hp.nonneg ≤
      ∑ i : Fin m, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg)
    (hne : (∑ i : Fin m, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg) ≠
      CuntzSemigroup.ofLevelOne p hp.nonneg) :
    ∃ (s₀ : A) (hs₀ : 0 ≤ s₀), s₀ ≠ 0 ∧
      CuntzSemigroup.ofLevelOne p hp.nonneg + CuntzSemigroup.ofLevelOne s₀ hs₀ ≤
        ∑ i : Fin m, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg := by
  let i₀ : Fin m := ⟨0, hm⟩
  let P_mat : CStarMatrix (Fin m) (Fin m) A := singleDiagHom i₀ p
  let Q_mat : CStarMatrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix (Matrix.diagonal q)
  have hP_mat : IsStarProjection P_mat := hp.map (singleDiagHom i₀)
  have hQ_mat : IsStarProjection Q_mat := isStarProjection_ofMatrix_diagonal hq
  have hQ_eq_sum := ofLevelOne_diagonal_proj_eq_map_sum i₀ hq hQ_mat
  have hP_eq : CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg =
      CuntzSemigroup.map (singleDiagHom i₀) (CuntzSemigroup.ofLevelOne p hp.nonneg) :=
    (CuntzSemigroup.map_ofLevelOne (singleDiagHom i₀) p hp.nonneg).symm
  have hle' : CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg ≤
      CuntzSemigroup.ofLevelOne Q_mat hQ_mat.nonneg := by
    rw [hP_eq, hQ_eq_sum]; exact (cuntzSemigroup_map_singleDiagHom_zero_le_iff hm).mpr hle
  have hne' : CuntzSemigroup.ofLevelOne Q_mat hQ_mat.nonneg ≠
      CuntzSemigroup.ofLevelOne P_mat hP_mat.nonneg := fun hPQ ↦ hne <| by
    have hQP : ∑ i : Fin m, CuntzSemigroup.ofLevelOne (q i) (hq i).nonneg ≤
        CuntzSemigroup.ofLevelOne p hp.nonneg := by
      rw [← cuntzSemigroup_map_singleDiagHom_zero_le_iff hm, ← hQ_eq_sum, ← hP_eq]; exact hPQ.le
    exact le_antisymm hQP hle
  obtain ⟨s₀, hs₀, hs₀_ne, hs₀_le⟩ :=
    exists_pos_entry_of_proj_le_proj_matrix hm hP_mat hQ_mat hle' hne'
  refine ⟨s₀, hs₀, hs₀_ne, (cuntzSemigroup_map_singleDiagHom_zero_le_iff hm).mp ?_⟩
  rw [map_add, ← hP_eq, CuntzSemigroup.map_ofLevelOne, ← hQ_eq_sum]
  exact hs₀_le

end ProjectionSubequivHelpers

/-! ### Part 2: Approximate Embedding Pushforward and Nested-Corner Cuntz Engine -/

section NestedCornerEngine

private lemma ofLevelOne_cutDown_mono {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₂ a)
        (CStarAlgebra.cutDown_nonneg ε₂ a) ≤
      CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown ε₁ a)
        (CStarAlgebra.cutDown_nonneg ε₁ a) := by
  rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff]
  have hcut : CStarAlgebra.cutDown ε₂ a =
      CStarAlgebra.cutDown (ε₂ - ε₁) (CStarAlgebra.cutDown ε₁ a) := by
    rw [CStarAlgebra.cutDown_cutDown a hε₁ (sub_nonneg.mpr hε)]; congr 1; ring
  rw [hcut]
  exact CStarAlgebra.cuntzSubequiv_cutDown (CStarAlgebra.cutDown_nonneg ε₁ a) (sub_nonneg.mpr hε)

/-- Pushes a rectangular diagonal Cuntz compression
$\|W \mathrm{diag}(v) W^* - \mathrm{diag}(u)\| < \theta$ through an $F$-$\eta$
approximate embedding $\alpha : A \to_{\mathrm{CP}} B$ when all entries of $W$, $v$, $W v$, and
$W^*$ lie in $F$, $\|v_j\| \le 1$, and $2 r^2 s (\|W\| + 1)^2 \eta \le \theta$. -/
theorem norm_map_cstarMatrix_diag_compression_lt
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {r s : ℕ} (W : CStarMatrix (Fin r) (Fin s) A) (u : Fin r → A) (v : Fin s → A)
    (hv1 : ∀ j, ‖v j‖ ≤ 1)
    {F : Finset A} (hWF : ∀ i j, W i j ∈ F) (hvF : ∀ j, v j ∈ F)
    (hWvF : ∀ i j, W i j * v j ∈ F) (hWstarF : ∀ i j, star (W i j) ∈ F)
    {θ η : ℝ} (hη : 0 < η)
    (hη_small : 2 * (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) ^ 2 * η ≤ θ)
    (α : A →CP B) (hαc : IsContractiveCP α) (hαemb : IsApproxEmbedding α F η)
    (hW : ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal u)‖ < θ) :
    ‖(W.map α) * CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ α (v j)) *
        (W.map α).conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ α (u i))‖ < 2 * θ := by
  let αW : CStarMatrix (Fin r) (Fin s) B := W.map α
  let D_A : CStarMatrix (Fin r) (Fin r) A :=
    W * CStarMatrix.ofMatrix (Matrix.diagonal v) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal u)
  let αD_A : CStarMatrix (Fin r) (Fin r) B := D_A.map α
  let E : CStarMatrix (Fin r) (Fin r) B :=
    αW * CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ α (v j)) * αW.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ α (u i)) - αD_A
  have hαD_norm : ‖αD_A‖ < θ :=
    (isContractiveCP_cstarMatrixCP r hαc D_A).trans_lt hW
  have hW_bd (p : Fin r) (q : Fin s) : ‖W p q‖ ≤ ‖W‖ + 1 :=
    CStarMatrix.norm_entry_le_norm.trans (by linarith)
  have hE_entry (i i' : Fin r) : ‖E i i'‖ ≤ 2 * (s : ℝ) * (‖W‖ + 1) ^ 2 * η := by
    have hE_eq : E i i' = ∑ j : Fin s,
        (α (W i j) * α (v j) * star (α (W i' j)) - α ((W i j * v j) * star (W i' j))) := by
      have hαD_entry : αD_A i i' =
          (∑ j : Fin s, α ((W i j * v j) * star (W i' j))) -
            (if i = i' then α (u i) else 0) := by
        simp only [αD_A, D_A, CStarMatrix.map_apply, CStarMatrix.sub_apply,
          CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
          Matrix.diagonal_apply, map_sub, map_sum, apply_ite α, map_zero]
        refine congrArg (· - if i = i' then α (u i) else 0) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp [mul_assoc]
      simp only [E, αW, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
        CStarMatrix.conjTranspose_apply, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply,
        Matrix.diagonal_apply]
      rw [hαD_entry, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    rw [hE_eq]
    have hterm (j : Fin s) :
        ‖α (W i j) * α (v j) * star (α (W i' j)) - α ((W i j * v j) * star (W i' j))‖ ≤
          2 * (‖W‖ + 1) ^ 2 * η := by
      have h1 : ‖α (W i j * v j) - α (W i j) * α (v j)‖ ≤ η :=
        (hαemb.1 (W i j) (hWF i j) (v j) (hvF j)).le
      have h2 : ‖α ((W i j * v j) * star (W i' j)) -
          α (W i j * v j) * α (star (W i' j))‖ ≤ η :=
        (hαemb.1 (W i j * v j) (hWvF i j) (star (W i' j)) (hWstarF i' j)).le
      have hstar_eq : α (star (W i' j)) = star (α (W i' j)) := map_star_cp α (W i' j)
      have hsplit : α (W i j) * α (v j) * star (α (W i' j)) -
          α ((W i j * v j) * star (W i' j)) =
          (α (W i j) * α (v j) - α (W i j * v j)) * star (α (W i' j)) -
          (α ((W i j * v j) * star (W i' j)) - α (W i j * v j) * α (star (W i' j))) := by
        rw [hstar_eq]; noncomm_ring
      rw [hsplit]
      have hstar_bd : ‖star (α (W i' j))‖ ≤ ‖W‖ + 1 := by
        rw [norm_star]; exact (hαc _).trans (hW_bd i' j)
      have hWv_bd : ‖α (W i j * v j)‖ ≤ ‖W‖ + 1 :=
        (hαc _).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (hv1 j)).trans (hW_bd i j)))
      have hW_ge1 : 1 ≤ ‖W‖ + 1 := by linarith [norm_nonneg W]
      calc _ ≤ ‖α (W i j) * α (v j) - α (W i j * v j)‖ * ‖star (α (W i' j))‖ +
              ‖α ((W i j * v j) * star (W i' j)) - α (W i j * v j) * α (star (W i' j))‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ η * (‖W‖ + 1) + η := by
            rw [norm_sub_rev (α (W i j) * α (v j))]
            gcongr
        _ ≤ η * (‖W‖ + 1) ^ 2 + η * (‖W‖ + 1) ^ 2 := by
            have h1' : ‖W‖ + 1 ≤ (‖W‖ + 1) ^ 2 := by nlinarith
            have h2' : η ≤ η * (‖W‖ + 1) ^ 2 := by
              simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hW_ge1) hη.le
            gcongr
        _ = 2 * (‖W‖ + 1) ^ 2 * η := by ring
    calc ‖∑ j : Fin s, _‖ ≤ ∑ j : Fin s, _ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin s, (2 * (‖W‖ + 1) ^ 2 * η) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (s : ℝ) * (‖W‖ + 1) ^ 2 * η := by simp [Finset.sum_const]; ring
  have hE_norm : ‖E‖ ≤ θ := by
    calc ‖E‖ ≤ ∑ i : Fin r, ∑ i' : Fin r, ‖E i i'‖ := norm_cstarMatrix_rect_le_sum_entry E
      _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, (2 * (s : ℝ) * (‖W‖ + 1) ^ 2 * η) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hE_entry i i'
      _ = 2 * (r : ℝ) ^ 2 * (s : ℝ) * (‖W‖ + 1) ^ 2 * η := by
          simp [Finset.sum_const]; ring
      _ ≤ θ := hη_small
  have hsplit_all : αW * CStarMatrix.ofMatrix (Matrix.diagonal fun j ↦ α (v j)) * αW.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ α (u i)) = E + αD_A := by
    dsimp [E]; abel
  rw [hsplit_all]
  calc ‖E + αD_A‖ ≤ ‖E‖ + ‖αD_A‖ := norm_add_le _ _
    _ < θ + θ := add_lt_add_of_le_of_lt hE_norm hαD_norm
    _ = 2 * θ := by ring

private lemma norm_corner_diag_compression_lt
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {k l : ℕ} (hk : 1 ≤ k)
    {a b : A} (hb1 : ‖b‖ ≤ 1)
    (W : CStarMatrix (Fin k) (Fin k) A)
    {δ₀ η : ℝ} (hη : 0 < η)
    (hη_W : 8 * (k : ℝ) ^ 3 * (‖W‖ + 1) ^ 2 * η ≤ δ₀)
    (hW : ‖W * CStarMatrix.ofMatrix (Matrix.diagonal fun j : Fin k ↦
        if j.val < l then b else 0) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)‖ < δ₀)
    (α : A →CP B) (β_map : B →CP A) (γ_map : A →CP A)
    (hαc : IsContractiveCP α) (hβc : IsContractiveCP β_map) (hγc : IsContractiveCP γ_map)
    (he_proj : IsStarProjection (γ_map 1))
    (hunit : β_map 1 + γ_map 1 = 1)
    (horth : ∀ (x : A) (y : B), γ_map x * β_map y = 0 ∧ β_map y * γ_map x = 0)
    (happrox_a : ‖a - γ_map a - β_map (α a)‖ < η)
    (happrox_b : ‖b - γ_map b - β_map (α b)‖ < η)
    (happrox_W : ∀ p q, ‖W p q - γ_map (W p q) - β_map (α (W p q))‖ < η)
    (happrox_Wstar : ∀ p q,
      ‖star (W p q) - γ_map (star (W p q)) - β_map (α (star (W p q)))‖ < η)
    (hmem_E : ∀ x : A, γ_map x ∈ he_proj.corner) :
    let a_E : he_proj.corner := ⟨γ_map a, hmem_E a⟩
    let b_E : he_proj.corner := ⟨γ_map b, hmem_E b⟩
    let W_E : CStarMatrix (Fin k) (Fin k) he_proj.corner :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ⟨γ_map (W p q), hmem_E (W p q)⟩)
    let v_E : Fin k → he_proj.corner := fun j ↦ if j.val < l then b_E else 0
    ‖W_E * CStarMatrix.ofMatrix (Matrix.diagonal v_E) * W_E.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a_E)‖ < 2 * δ₀ := by
  classical
  dsimp only
  let e : A := γ_map 1
  let E := he_proj.corner
  let ι : E →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype E
  have hγ_left (x : A) : e * γ_map x = γ_map x := by
    have h1 : γ_map x = (β_map 1 + γ_map 1) * γ_map x := by rw [hunit, one_mul]
    rw [add_mul, (horth x 1).2, zero_add] at h1
    exact h1.symm
  have hγ_right (x : A) : γ_map x * e = γ_map x := by
    have h1 : γ_map x = γ_map x * (β_map 1 + γ_map 1) := by rw [hunit, mul_one]
    rw [mul_add, (horth x 1).1, zero_add] at h1
    exact h1.symm
  have hclose_E {x : A} (hax : ‖x - γ_map x - β_map (α x)‖ < η) :
      ‖e * x * e - γ_map x‖ < η := by
    have hγx_in : e * γ_map x * e = γ_map x := by rw [hγ_left, hγ_right]
    have heq : e * x * e - γ_map x = e * (x - γ_map x - β_map (α x)) * e := by
      calc e * x * e - γ_map x = e * x * e - e * γ_map x * e - e * β_map (α x) * e := by
            rw [hγx_in, (horth 1 (α x)).1, zero_mul, sub_zero]
        _ = e * (x - γ_map x - β_map (α x)) * e := by noncomm_ring
    rw [heq]
    calc ‖e * (x - γ_map x - β_map (α x)) * e‖
        ≤ ‖e‖ * ‖x - γ_map x - β_map (α x)‖ * ‖e‖ := norm_mul₃_le
      _ ≤ 1 * ‖x - γ_map x - β_map (α x)‖ * 1 := by
          gcongr
          · exact he_proj.norm_le
          · exact he_proj.norm_le
      _ < η := by linarith
  have hmap_apply (M : CStarMatrix (Fin k) (Fin k) E) (p q : Fin k) :
      (CStarMatrix.mapₙₐ (n := Fin k) ι M) p q = (M p q : A) := rfl
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ι) := fun M₁ M₂ h ↦
    CStarMatrix.ext fun p q ↦
      Subtype.ext (congrArg (fun N : CStarMatrix (Fin k) (Fin k) A ↦ N p q) h)
  have hiso (M : CStarMatrix (Fin k) (Fin k) E) :
      ‖CStarMatrix.mapₙₐ (n := Fin k) ι M‖ = ‖M‖ :=
    NonUnitalStarAlgHom.norm_map _ hinj M
  let diagE : CStarMatrix (Fin k) (Fin k) A :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ e)
  have hdiagE_norm : ‖diagE‖ ≤ 1 := by
    have hdiagE_proj : IsStarProjection diagE := ⟨by
      ext p q; dsimp only [diagE]
      simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; rw [Finset.sum_eq_single p (fun s _ hs ↦ by simp [hs]) (by simp)]
        simp only [↓reduceIte]; exact he_proj.isIdempotentElem.eq
      · simp only [hpq, ↓reduceIte]
        exact Finset.sum_eq_zero fun s _ ↦ by by_cases hsq : s = q <;> simp [hpq, hsq]
      , by
      ext p q; dsimp only [diagE]
      simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte]; exact he_proj.isSelfAdjoint.star_eq
      · simp [hpq, Ne.symm hpq]⟩
    exact hdiagE_proj.norm_le
  let a_E : E := ⟨γ_map a, hmem_E a⟩
  let b_E : E := ⟨γ_map b, hmem_E b⟩
  let W_E : CStarMatrix (Fin k) (Fin k) E :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ⟨γ_map (W p q), hmem_E (W p q)⟩)
  let v_E : Fin k → E := fun j ↦ if j.val < l then b_E else 0
  let LHS_E := W_E * CStarMatrix.ofMatrix (Matrix.diagonal v_E) * W_E.conjTranspose -
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a_E)
  let v_A (j : Fin k) : A := if j.val < l then b else 0
  let Base : CStarMatrix (Fin k) (Fin k) A :=
    diagE * (W * CStarMatrix.ofMatrix (Matrix.diagonal v_A) * W.conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)) * diagE
  have hBase_lt : ‖Base‖ < δ₀ := by
    calc ‖Base‖ ≤ ‖diagE‖ * ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v_A) *
          W.conjTranspose - CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)‖ *
          ‖diagE‖ := norm_mul₃_le
      _ ≤ 1 * ‖W * CStarMatrix.ofMatrix (Matrix.diagonal v_A) *
          W.conjTranspose - CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)‖ * 1 := by
          gcongr
      _ < δ₀ := by simpa [v_A] using hW
  let Diff : CStarMatrix (Fin k) (Fin k) A := CStarMatrix.mapₙₐ (n := Fin k) ι LHS_E - Base
  have hDiff_entry (p q : Fin k) : ‖Diff p q‖ ≤ 8 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η := by
    have hW_bd (r' c' : Fin k) : ‖W r' c'‖ ≤ ‖W‖ + 1 :=
      CStarMatrix.norm_entry_le_norm.trans (by linarith)
    have hDiff_eq : Diff p q =
        (∑ j : Fin k, (γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j)) -
          e * W p j * v_A j * star (W q j) * e)) -
        (if p = q then (γ_map a - e * a * e) else 0) := by
      have h1 : (CStarMatrix.mapₙₐ (n := Fin k) ι LHS_E) p q =
          (∑ j : Fin k, γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j))) -
          (if p = q then γ_map a else 0) := by
        rw [hmap_apply]; dsimp only [LHS_E, W_E, a_E]
        simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
          CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.diagonal_apply]
        have hcoe_sub (x y : E) : ((x - y : E) : A) = (x : A) - (y : A) := rfl
        have hcoe_sum (f : Fin k → E) : ((∑ j : Fin k, f j : E) : A) = ∑ j : Fin k, (f j : A) := by
          have h : ∀ s : Finset (Fin k), ((∑ j ∈ s, f j : E) : A) = ∑ j ∈ s, (f j : A) := fun s ↦
            Finset.induction_on s rfl fun x s hx ih ↦ by
              rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
          exact h Finset.univ
        have hcoe_mul (x y : E) : ((x * y : E) : A) = (x : A) * (y : A) := rfl
        have hcoe_star (x : E) : ((star x : E) : A) = star (x : A) := rfl
        rw [hcoe_sub, hcoe_sum]
        have hite : ((if p = q then (⟨γ_map a, hmem_E a⟩ : E) else 0 : E) : A) =
            if p = q then γ_map a else 0 := by split_ifs <;> rfl
        rw [hite]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoe_mul, hcoe_sum, Finset.sum_eq_single j (fun s _ hs ↦ by
          rw [hcoe_mul]
          have h0 : ((if s = j then v_E s else 0 : E) : A) = 0 := by simp [hs]
          rw [h0, mul_zero]) (by simp)]
        have hself : ((if j = j then v_E j else 0 : E) : A) = γ_map (v_A j) := by
          simp only [↓reduceIte]; dsimp [v_E, v_A, b_E]; split_ifs <;> simp
        rw [hcoe_mul, hself, hcoe_star]
        change γ_map (W p j) * γ_map (v_A j) * star (γ_map (W q j)) = _
        rw [← map_star γ_map]
      have h2 : Base p q =
          (∑ j : Fin k, e * W p j * v_A j * star (W q j) * e) -
          (if p = q then e * a * e else 0) := by
        dsimp only [Base, diagE]
        simp only [CStarMatrix.mul_apply, CStarMatrix.sub_apply,
          CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single q (fun s _ hs ↦ by simp [hs]) (by simp)]
        rw [Finset.sum_eq_single p (fun s _ hs ↦ by simp [hs.symm]) (by simp)]
        simp only [↓reduceIte, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
          apply_ite (fun z ↦ e * z * e), mul_zero, zero_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun s _ hs ↦ by simp [hs]) (by simp)]
        simp only [↓reduceIte]
        noncomm_ring
      have hdiff_sub : Diff p q = (CStarMatrix.mapₙₐ (n := Fin k) ι LHS_E) p q - Base p q := rfl
      rw [hdiff_sub, h1, h2]
      calc ((∑ j : Fin k, γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j))) -
            if p = q then γ_map a else 0) -
          ((∑ j : Fin k, e * W p j * v_A j * star (W q j) * e) -
            if p = q then e * a * e else 0)
          = ((∑ j : Fin k, γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j))) -
             (∑ j : Fin k, e * W p j * v_A j * star (W q j) * e)) -
            ((if p = q then γ_map a else 0) - (if p = q then e * a * e else 0)) := by abel
        _ = (∑ j : Fin k, (γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j)) -
              e * W p j * v_A j * star (W q j) * e)) -
            (if p = q then γ_map a - e * a * e else 0) := by
          rw [← Finset.sum_sub_distrib]; congr 1; split_ifs <;> simp
    rw [hDiff_eq]
    have hterm_bd (j : Fin k) :
        ‖γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j)) -
          e * W p j * v_A j * star (W q j) * e‖ ≤ 7 * (‖W‖ + 1) ^ 2 * η := by
      let x₁ := W p j; let g₁ := γ_map x₁; let b₁ := β_map (α x₁); let r₁ := x₁ - g₁ - b₁
      let x₂ := v_A j; let g₂ := γ_map x₂; let b₂ := β_map (α x₂); let r₂ := x₂ - g₂ - b₂
      let x₃ := star (W q j); let g₃ := γ_map x₃; let b₃ := β_map (α x₃); let r₃ := x₃ - g₃ - b₃
      have hr₁_lt : ‖r₁‖ < η := happrox_W p j
      have hr₂_lt : ‖r₂‖ < η := by
        dsimp [r₂, g₂, b₂, x₂, v_A]; split_ifs
        · exact happrox_b
        · simp [hη]
      have hr₃_lt : ‖r₃‖ < η := happrox_Wstar q j
      have hx₁_bd : ‖x₁‖ ≤ ‖W‖ + 1 := hW_bd p j
      have hx₂_bd : ‖x₂‖ ≤ 1 := by
        dsimp [x₂, v_A]; split_ifs
        · exact hb1
        · simp
      have hx₃_bd : ‖x₃‖ ≤ ‖W‖ + 1 := by
        dsimp [x₃]; rw [norm_star]; exact hW_bd q j
      have hgb₁_bd : ‖g₁ + b₁‖ ≤ 2 * (‖W‖ + 1) := by
        have hg1 : ‖g₁‖ ≤ ‖W‖ + 1 := (hγc x₁).trans hx₁_bd
        have hb1' : ‖b₁‖ ≤ ‖W‖ + 1 := (hβc (α x₁)).trans ((hαc x₁).trans hx₁_bd)
        linarith [norm_add_le g₁ b₁]
      have hgb₂_bd : ‖g₂ + b₂‖ ≤ 2 := by
        have hg2 : ‖g₂‖ ≤ 1 := (hγc x₂).trans hx₂_bd
        have hb2' : ‖b₂‖ ≤ 1 := (hβc (α x₂)).trans ((hαc x₂).trans hx₂_bd)
        linarith [norm_add_le g₂ b₂]
      have horth_prod : e * ((g₁ + b₁) * (g₂ + b₂) * (g₃ + b₃)) * e = g₁ * g₂ * g₃ := by
        have h12 : (g₁ + b₁) * (g₂ + b₂) = g₁ * g₂ + b₁ * b₂ := by
          calc (g₁ + b₁) * (g₂ + b₂)
              = g₁ * g₂ + g₁ * b₂ + b₁ * g₂ + b₁ * b₂ := by noncomm_ring
            _ = g₁ * g₂ + b₁ * b₂ := by
                rw [(horth x₁ (α x₂)).1, (horth x₂ (α x₁)).2]; abel
        have h123 : (g₁ + b₁) * (g₂ + b₂) * (g₃ + b₃) = g₁ * g₂ * g₃ + b₁ * b₂ * b₃ := by
          rw [h12]
          calc (g₁ * g₂ + b₁ * b₂) * (g₃ + b₃)
              = g₁ * (g₂ * b₃) + b₁ * (b₂ * g₃) + g₁ * g₂ * g₃ + b₁ * b₂ * b₃ := by
                noncomm_ring
            _ = g₁ * g₂ * g₃ + b₁ * b₂ * b₃ := by
                rw [(horth x₂ (α x₃)).1, (horth x₃ (α x₂)).2]; noncomm_ring
        rw [h123, mul_add, add_mul, ← mul_assoc e (g₁ * g₂) g₃, ← mul_assoc e g₁ g₂,
          hγ_left x₁, mul_assoc (g₁ * g₂) g₃ e, hγ_right x₃,
          ← mul_assoc e (b₁ * b₂) b₃, ← mul_assoc e b₁ b₂,
          (horth 1 (α x₁)).1, zero_mul, zero_mul, zero_mul, add_zero]
      have hrem_expand :
          e * x₁ * x₂ * x₃ * e - g₁ * g₂ * g₃ =
            e * (r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃) * e := by
        have hpoly : x₁ * x₂ * x₃ = (g₁ + b₁) * (g₂ + b₂) * (g₃ + b₃) +
            (r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃) := by
          dsimp [r₁, r₂, r₃]; noncomm_ring
        calc e * x₁ * x₂ * x₃ * e - g₁ * g₂ * g₃
            = e * (x₁ * x₂ * x₃) * e - g₁ * g₂ * g₃ := by noncomm_ring
          _ = e * ((g₁ + b₁) * (g₂ + b₂) * (g₃ + b₃) +
                (r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃)) * e -
              g₁ * g₂ * g₃ := by rw [hpoly]
          _ = e * (r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃) * e := by
              rw [mul_add, add_mul, horth_prod, add_sub_cancel_left]
      have hv1 : 1 ≤ ‖W‖ + 1 := by linarith [norm_nonneg W]
      have ht1 : ‖r₁ * x₂ * x₃‖ ≤ (‖W‖ + 1) ^ 2 * η :=
        calc ‖r₁ * x₂ * x₃‖ ≤ ‖r₁‖ * ‖x₂‖ * ‖x₃‖ := norm_mul₃_le
          _ ≤ η * 1 * (‖W‖ + 1) := by gcongr
          _ = 1 * (‖W‖ + 1) * η := by ring
          _ ≤ (‖W‖ + 1) * (‖W‖ + 1) * η := by gcongr
          _ = (‖W‖ + 1) ^ 2 * η := by ring
      have ht2 : ‖(g₁ + b₁) * r₂ * x₃‖ ≤ 2 * (‖W‖ + 1) ^ 2 * η :=
        calc ‖(g₁ + b₁) * r₂ * x₃‖ ≤ ‖g₁ + b₁‖ * ‖r₂‖ * ‖x₃‖ := norm_mul₃_le
          _ ≤ (2 * (‖W‖ + 1)) * η * (‖W‖ + 1) := by gcongr
          _ = 2 * (‖W‖ + 1) ^ 2 * η := by ring
      have ht3 : ‖(g₁ + b₁) * (g₂ + b₂) * r₃‖ ≤ 4 * (‖W‖ + 1) ^ 2 * η :=
        calc ‖(g₁ + b₁) * (g₂ + b₂) * r₃‖ ≤ ‖g₁ + b₁‖ * ‖g₂ + b₂‖ * ‖r₃‖ := norm_mul₃_le
          _ ≤ (2 * (‖W‖ + 1)) * 2 * η := by gcongr
          _ = 4 * (‖W‖ + 1) * 1 * η := by ring
          _ ≤ 4 * (‖W‖ + 1) * (‖W‖ + 1) * η := by gcongr
          _ = 4 * (‖W‖ + 1) ^ 2 * η := by ring
      rw [norm_sub_rev]
      change ‖e * x₁ * x₂ * x₃ * e - g₁ * g₂ * g₃‖ ≤ 7 * (‖W‖ + 1) ^ 2 * η
      rw [hrem_expand]
      calc ‖e * (r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃) * e‖
          ≤ ‖e‖ * ‖r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃‖ *
              ‖e‖ := norm_mul₃_le
        _ ≤ 1 * ‖r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃‖ * 1 := by
            gcongr
            · exact he_proj.norm_le
            · exact he_proj.norm_le
        _ = ‖r₁ * x₂ * x₃ + (g₁ + b₁) * r₂ * x₃ + (g₁ + b₁) * (g₂ + b₂) * r₃‖ := by ring
        _ ≤ ‖r₁ * x₂ * x₃‖ + ‖(g₁ + b₁) * r₂ * x₃‖ +
              ‖(g₁ + b₁) * (g₂ + b₂) * r₃‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖W‖ + 1) ^ 2 * η + 2 * (‖W‖ + 1) ^ 2 * η + 4 * (‖W‖ + 1) ^ 2 * η := by
            gcongr
        _ = 7 * (‖W‖ + 1) ^ 2 * η := by ring
    have ha_diff : ‖if p = q then (γ_map a - e * a * e) else 0‖ ≤ η := by
      split_ifs
      · rw [norm_sub_rev]; exact (hclose_E happrox_a).le
      · simp [hη.le]
    have hsum_bd : ‖∑ j : Fin k, (γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j)) -
        e * W p j * v_A j * star (W q j) * e)‖ ≤ 7 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η := by
      calc _ ≤ ∑ j : Fin k, ‖γ_map (W p j) * γ_map (v_A j) * γ_map (star (W q j)) -
              e * W p j * v_A j * star (W q j) * e‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin k, 7 * (‖W‖ + 1) ^ 2 * η :=
            Finset.sum_le_sum fun j _ ↦ hterm_bd j
        _ = 7 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η := by simp [Finset.sum_const]; ring
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hW1 : (1 : ℝ) ≤ (‖W‖ + 1) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg W])
    have hkW : (1 : ℝ) ≤ (k : ℝ) * (‖W‖ + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hk1 hW1
    have heta_le : η ≤ (k : ℝ) * (‖W‖ + 1) ^ 2 * η := by
      simpa using mul_le_mul_of_nonneg_right hkW hη.le
    calc _ ≤ ‖∑ j : Fin k, _‖ + ‖if p = q then (γ_map a - e * a * e) else 0‖ := norm_sub_le _ _
      _ ≤ 7 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η + η := add_le_add hsum_bd ha_diff
      _ ≤ 7 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η + (k : ℝ) * (‖W‖ + 1) ^ 2 * η :=
          add_le_add le_rfl heta_le
      _ = 8 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η := by ring
  have hDiff_norm : ‖Diff‖ ≤ δ₀ := by
    calc ‖Diff‖ ≤ ∑ p : Fin k, ∑ q : Fin k, ‖Diff p q‖ := norm_cstarMatrix_rect_le_sum_entry Diff
      _ ≤ ∑ _ : Fin k, ∑ _ : Fin k, (8 * (k : ℝ) * (‖W‖ + 1) ^ 2 * η) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hDiff_entry p q
      _ = 8 * (k : ℝ) ^ 3 * (‖W‖ + 1) ^ 2 * η := by simp [Finset.sum_const]; ring
      _ ≤ δ₀ := hη_W
  have hsplit : CStarMatrix.mapₙₐ (n := Fin k) ι LHS_E = Diff + Base := by
    dsimp [Diff]; abel
  rw [← hiso, hsplit]
  calc ‖Diff + Base‖ ≤ ‖Diff‖ + ‖Base‖ := norm_add_le _ _
    _ < δ₀ + δ₀ := add_lt_add_of_le_of_lt hDiff_norm hBase_lt
    _ = 2 * δ₀ := by ring

/-- Unified two-stage nested-corner Cuntz comparison pullback across $E = \gamma(1) A \gamma(1)$
for Cases II, III.I, III.II, and III.III of Theorems 3.1 and 3.2. -/
theorem exists_nested_corner_cutDown_bound
    {P' : CStarProperty.{u}}
    (hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D)
    {r k l : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hP'_comp : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P' B →
      ∀ (x : CuntzSemigroup B) (y : Fin r → CuntzSemigroup B),
        (∀ i, k • x ≤ l • y i) → x ≤ ∑ i, y i)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P' A)
    {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1)
    {b : Fin r → A} (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ‖b i‖ ≤ 1)
    (V : Fin r → CStarMatrix (Fin k) (Fin k) A)
    {δ₀ η τ : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) (hτ : 0 < τ)
    (hη_V : ∀ i, 8 * (k : ℝ) ^ 3 * (‖V i‖ + 1) ^ 2 * η ≤ δ₀)
    (hτ_V : ∀ i, 5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * τ ≤ 8 * δ₀)
    (hV : ∀ i, ‖V i * CStarMatrix.ofMatrix (Matrix.diagonal fun j : Fin k ↦
        if j.val < l then b i else 0) * (V i).conjTranspose -
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a)‖ < δ₀)
    {B : Type u} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (α : A →CP B) (β_map : B →CP A) (γ_map : A →CP A)
    (hαc : IsContractiveCP α) (hβc : IsContractiveCP β_map) (hγc : IsContractiveCP γ_map)
    (he_proj : IsStarProjection (γ_map 1))
    (hunit : β_map 1 + γ_map 1 = 1)
    (horth : ∀ (x : A) (y : B), γ_map x * β_map y = 0 ∧ β_map y * γ_map x = 0)
    (happrox_a : ‖a - γ_map a - β_map (α a)‖ < η)
    (happrox_b : ∀ i, ‖b i - γ_map (b i) - β_map (α (b i))‖ < η)
    (happrox_V : ∀ i p q, ‖V i p q - γ_map (V i p q) - β_map (α (V i p q))‖ < η)
    (happrox_Vstar : ∀ i p q,
      ‖star (V i p q) - γ_map (star (V i p q)) - β_map (α (star (V i p q)))‖ < η)
    (target_d : CuntzSemigroup A)
    (hd_target : γ_map 1 ≠ 0 → ∃ (d_E : he_proj.corner) (hd_E : 0 ≤ d_E), d_E ≠ 0 ∧
      CuntzSemigroup.ofLevelOne (d_E : A) (Subtype.coe_le_coe.mpr hd_E) ≤ target_d) :
    CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ_map a))
        (CStarAlgebra.cutDown_nonneg (24 * δ₀) (γ_map a)) ≤
      target_d + ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (γ_map (b i)))
        (CStarAlgebra.cutDown_nonneg τ (γ_map (b i))) := by
  classical
  by_cases he0 : γ_map 1 = 0
  · have ha_le1 : a ≤ (1 : A) := by
      have h1 := ha.isSelfAdjoint.le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one] at h1
      exact h1.trans (smul_le_of_le_one_left zero_le_one ha1)
    have hγa0 : γ_map a = 0 :=
      le_antisymm ((OrderHomClass.mono γ_map ha_le1).trans (he0 ▸ le_rfl)) (map_nonneg γ_map ha)
    have hcut0 : CStarAlgebra.cutDown (24 * δ₀) (γ_map a) = 0 := by
      rw [hγa0, CStarAlgebra.cutDown_eq_zero_iff le_rfl (by positivity)]
      simp [hδ₀.le]
    have hof0 : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) (γ_map a))
        (CStarAlgebra.cutDown_nonneg (24 * δ₀) (γ_map a)) = 0 := by
      have hs_eq : (⟨CStarAlgebra.cutDown (24 * δ₀) (γ_map a),
          CStarAlgebra.cutDown_nonneg (24 * δ₀) (γ_map a)⟩ : {x : A // 0 ≤ x}) =
          ⟨0, le_rfl⟩ := Subtype.ext hcut0
      exact (congrArg (fun z : {x : A // 0 ≤ x} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hs_eq).trans
        CuntzSemigroup.ofLevelOne_zero
    rw [hof0]
    exact CuntzSemigroup.zero_le _
  · let e : A := γ_map 1
    let E := he_proj.corner
    let ι : E →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype E
    have hγ_left (x : A) : e * γ_map x = γ_map x := by
      have h1 : γ_map x = (β_map 1 + γ_map 1) * γ_map x := by rw [hunit, one_mul]
      rw [add_mul, (horth x 1).2, zero_add] at h1
      exact h1.symm
    have hγ_right (x : A) : γ_map x * e = γ_map x := by
      have h1 : γ_map x = γ_map x * (β_map 1 + γ_map 1) := by rw [hunit, mul_one]
      rw [mul_add, (horth x 1).1, zero_add] at h1
      exact h1.symm
    have hmem_E (x : A) : γ_map x ∈ E :=
      he_proj.mem_corner_iff.mpr (by rw [hγ_left, hγ_right])
    let a_E : E := ⟨γ_map a, hmem_E a⟩
    let b_E (i : Fin r) : E := ⟨γ_map (b i), hmem_E (b i)⟩
    have ha_E_nn : 0 ≤ a_E := Subtype.coe_le_coe.mp (map_nonneg γ_map ha)
    have hb_E_nn (i : Fin r) : 0 ≤ b_E i := Subtype.coe_le_coe.mp (map_nonneg γ_map (hb i))
    have hb_E1 (i : Fin r) : ‖b_E i‖ ≤ 1 := (hγc (b i)).trans (hb1 i)
    let V_E (i : Fin r) : CStarMatrix (Fin k) (Fin k) E :=
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ ⟨γ_map (V i p q), hmem_E (V i p q)⟩)
    have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ι) := fun M₁ M₂ h ↦
      CStarMatrix.ext fun p q ↦
        Subtype.ext (congrArg (fun N : CStarMatrix (Fin k) (Fin k) A ↦ N p q) h)
    have hiso (M : CStarMatrix (Fin k) (Fin k) E) :
        ‖CStarMatrix.mapₙₐ (n := Fin k) ι M‖ = ‖M‖ :=
      NonUnitalStarAlgHom.norm_map _ hinj M
    have hV_E_norm (i : Fin r) : ‖V_E i‖ ≤ ‖V i‖ := by
      have hmap_eq : CStarMatrix.mapₙₐ (n := Fin k) ι (V_E i) = (V i).map γ_map := by
        ext p q; rfl
      rw [← hiso, hmap_eq]
      exact hγc.norm_map_cstarMatrix_le k (V i)
    let v_E (i : Fin r) (j : Fin k) : E := if j.val < l then b_E i else 0
    have hv_E_nn (i : Fin r) (j : Fin k) : 0 ≤ v_E i j := by
      dsimp [v_E]; split_ifs
      · exact hb_E_nn i
      · exact le_rfl
    have hv_E1 (i : Fin r) (j : Fin k) : ‖v_E i j‖ ≤ 1 := by
      dsimp [v_E]; split_ifs
      · exact hb_E1 i
      · simp
    have hV_E_comp (i : Fin r) :
        ‖V_E i * CStarMatrix.ofMatrix (Matrix.diagonal (v_E i)) * (V_E i).conjTranspose -
          CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a_E)‖ < 2 * δ₀ :=
      norm_corner_diag_compression_lt hk (hb1 i) (V i) hη (hη_V i) (hV i) α β_map γ_map
        hαc hβc hγc he_proj hunit horth happrox_a (happrox_b i) (happrox_V i) (happrox_Vstar i)
        hmem_E
    obtain ⟨d_E, hd_E0, hd_E_ne, hd_E_le⟩ := hd_target he0
    have hE_ata : InATAClass P' E := hA.corner hP'_her he_proj he0
    let M_V : ℝ := Finset.univ.fold max 1 fun i : Fin r ↦ ‖V i‖
    have hMV1 : 1 ≤ M_V := by
      have : ∀ s : Finset (Fin r), 1 ≤ s.fold max 1 fun i ↦ ‖V i‖ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert _ _ h ih => rw [Finset.fold_insert h]; exact le_max_of_le_right ih
      exact this Finset.univ
    have hMV_mem (i : Fin r) : ‖V i‖ ≤ M_V := by
      have : ∀ s : Finset (Fin r), ∀ i ∈ s, ‖V i‖ ≤ s.fold max 1 fun i ↦ ‖V i‖ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
        | insert a s h ih =>
          intro x hx; rw [Finset.fold_insert h]
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih x hxs)
      exact this Finset.univ i (Finset.mem_univ i)
    let η' : ℝ := min (min δ₀ (τ / 2)) (δ₀ / ((k : ℝ) ^ 3 * (M_V + 1) ^ 2))
    have hη'_pos : 0 < η' := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    have hη'_le_δ₀ : η' ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hη'_le_τ : η' ≤ τ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη'_V (i : Fin r) : 2 * (k : ℝ) ^ 3 * (‖V_E i‖ + 1) ^ 2 * η' ≤ 2 * δ₀ := by
      have h1 : ‖V_E i‖ + 1 ≤ M_V + 1 := add_le_add ((hV_E_norm i).trans (hMV_mem i)) le_rfl
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc 2 * (k : ℝ) ^ 3 * (‖V_E i‖ + 1) ^ 2 * η'
          ≤ 2 * (k : ℝ) ^ 3 * (M_V + 1) ^ 2 * (δ₀ / ((k : ℝ) ^ 3 * (M_V + 1) ^ 2)) := by
            have h2 : η' ≤ δ₀ / ((k : ℝ) ^ 3 * (M_V + 1) ^ 2) := min_le_right _ _
            gcongr
        _ = 2 * δ₀ := by field_simp
    obtain ⟨F_E, ha_F_E, hb_F_E, hv_F_E, hV_F_E, hVs_F_E, hVv_F_E⟩ :
        ∃ F_E : Finset E, a_E ∈ F_E ∧ (∀ i, b_E i ∈ F_E) ∧ (∀ i j, v_E i j ∈ F_E) ∧
          (∀ i p q, V_E i p q ∈ F_E) ∧ (∀ i p q, star (V_E i p q) ∈ F_E) ∧
          (∀ i p j, V_E i p j * v_E i j ∈ F_E) := by
      refine ⟨insert a_E ((Finset.univ.image b_E) ∪
        (((Finset.univ : Finset (Fin r × Fin k)).image fun p ↦ v_E p.1 p.2) ∪
        (((Finset.univ : Finset (Fin r × Fin k × Fin k)).image fun p ↦ V_E p.1 p.2.1 p.2.2) ∪
        (((Finset.univ : Finset (Fin r × Fin k × Fin k)).image fun p ↦ star (V_E p.1 p.2.1 p.2.2)) ∪
        ((Finset.univ : Finset (Fin r × Fin k × Fin k)).image fun p ↦
          V_E p.1 p.2.1 p.2.2 * v_E p.1 p.2.2))))),
        Finset.mem_insert_self _ _, fun i ↦ ?_, fun i j ↦ ?_, fun i p q ↦ ?_,
        fun i p q ↦ ?_, fun i p j ↦ ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, p, q))))))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (i, p, q)))))))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (i, p, j)))))))
    obtain ⟨D, iCS, iPO, iSOR, hPD, α', β', γ', hβ'c, hγ'c, horth', ⟨hα'1, _⟩, hrem', hα'emb,
      ⟨hβ'mul, _⟩, hcuntz'⟩ := hE_ata.2 η' hη'_pos F_E d_E hd_E0 hd_E_ne
    let _ : CStarAlgebra D := iCS; let _ : PartialOrder D := iPO; let _ : StarOrderedRing D := iSOR
    have hα'c : IsContractiveCP α' := isContractiveCP_of_map_one hα'1
    have hD_comp : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (12 * δ₀) (α' a_E))
        (CStarAlgebra.cutDown_nonneg (12 * δ₀) (α' a_E)) ≤
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))
          (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' (b_E i))) := by
      refine hP'_comp D hPD _ _ fun i ↦ ?_
      have hα'V := norm_map_cstarMatrix_diag_compression_lt (V_E i) (fun _ ↦ a_E) (v_E i)
        (hv_E1 i) (hV_F_E i) (hv_F_E i) (hVv_F_E i) (hVs_F_E i)
        hη'_pos (by convert hη'_V i using 2; ring) α' hα'c hα'emb (hV_E_comp i)
      have hV_map_norm : ‖(V_E i).map α'‖ ≤ ‖V i‖ :=
        (hα'c.norm_map_cstarMatrix_le k (V_E i)).trans (hV_E_norm i)
      have hθ_bd : ((k : ℝ) * (k : ℝ) * ‖(V_E i).map α'‖) ^ 2 * (k : ℝ) * (5 * τ / 2) ≤
          2 * (2 * δ₀) := by
        have h1 : (k : ℝ) * (k : ℝ) * ‖(V_E i).map α'‖ ≤ (k : ℝ) ^ 2 * ‖V i‖ := by
          have hk2 : (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 := by ring
          rw [hk2]; gcongr
        have h2 : ((k : ℝ) * (k : ℝ) * ‖(V_E i).map α'‖) ^ 2 ≤ ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        calc ((k : ℝ) * (k : ℝ) * ‖(V_E i).map α'‖) ^ 2 * (k : ℝ) * (5 * τ / 2)
            ≤ ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * (5 * τ / 2) := by gcongr
          _ = (5 * ((k : ℝ) ^ 2 * ‖V i‖) ^ 2 * (k : ℝ) * τ) / 2 := by ring
          _ ≤ (8 * δ₀) / 2 := by linarith [hτ_V i]
          _ = 2 * (2 * δ₀) := by ring
      have hpush := sum_ofLevelOne_cutDown_map_le_sum_cutDown_of_diag_compression (idCP D)
        (fun x ↦ le_rfl) ((V_E i).map α') (fun _ ↦ map_nonneg α' ha_E_nn)
        (fun j ↦ map_nonneg α' (hv_E_nn i j)) (by positivity : 0 < 2 * (2 * δ₀))
        (by positivity : 0 ≤ 5 * τ / 2) hα'V
        (fun _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (by rw [mul_zero]; positivity :
          (k : ℝ) ^ 2 * (k : ℝ) * (‖(V_E i).map α'‖ + 1) * (0 : ℝ) ≤ 2 * (2 * δ₀))
        hθ_bd
      have hlhs_eq : (∑ _ : Fin k, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown (3 * (2 * (2 * δ₀))) (idCP D (α' a_E)))
          (CStarAlgebra.cutDown_nonneg (3 * (2 * (2 * δ₀))) (idCP D (α' a_E)))) =
          k • CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (12 * δ₀) (α' a_E))
            (CStarAlgebra.cutDown_nonneg (12 * δ₀) (α' a_E)) := by
        have h12 : 3 * (2 * (2 * δ₀)) = 12 * δ₀ := by ring
        simp [h12, Finset.sum_const, Finset.card_univ]
      have hrhs_le : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown (5 * τ / 2) (idCP D (α' (v_E i j))))
          (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (idCP D (α' (v_E i j))))) ≤
          l • CuntzSemigroup.ofLevelOne
            (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))
            (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' (b_E i))) := by
        have hcut_zero : CStarAlgebra.cutDown (5 * τ / 2) (0 : D) = 0 :=
          (CStarAlgebra.cutDown_eq_zero_iff (a := (0 : D)) (ε := 5 * τ / 2)
            le_rfl (by positivity)).mpr (by rw [norm_zero]; positivity)
        have hof_zero : CuntzSemigroup.ofLevelOne
            (CStarAlgebra.cutDown (5 * τ / 2) (0 : D))
            (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (0 : D)) = 0 := by
          have hs : (⟨CStarAlgebra.cutDown (5 * τ / 2) (0 : D),
              CStarAlgebra.cutDown_nonneg (5 * τ / 2) (0 : D)⟩ : {x : D // 0 ≤ x}) =
              ⟨0, le_rfl⟩ := Subtype.ext hcut_zero
          exact (congrArg (fun z : {x : D // 0 ≤ x} ↦ CuntzSemigroup.ofLevelOne z.1 z.2) hs).trans
            CuntzSemigroup.ofLevelOne_zero
        have hsplit : (∑ j : Fin k, CuntzSemigroup.ofLevelOne
            (CStarAlgebra.cutDown (5 * τ / 2) (idCP D (α' (v_E i j))))
            (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (idCP D (α' (v_E i j))))) =
            ∑ j : Fin k, if j.val < l then
              CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))
                (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' (b_E i))) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp [v_E]; split_ifs
            · rfl
            · change CuntzSemigroup.ofLevelOne
                (CStarAlgebra.cutDown (5 * τ / 2) (α' 0))
                (CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' 0)) = 0
              have hz : (⟨CStarAlgebra.cutDown (5 * τ / 2) (α' 0),
                  CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' 0)⟩ : {x : D // 0 ≤ x}) =
                  ⟨CStarAlgebra.cutDown (5 * τ / 2) (0 : D),
                    CStarAlgebra.cutDown_nonneg (5 * τ / 2) (0 : D)⟩ :=
                Subtype.ext (by simp)
              exact (congrArg (fun z : {x : D // 0 ≤ x} ↦ CuntzSemigroup.ofLevelOne z.1 z.2)
                hz).trans hof_zero
        rw [hsplit, ← Finset.sum_filter, Finset.sum_const]
        have hcard : (Finset.univ.filter fun j : Fin k ↦ j.val < l).card ≤ l := by
          calc (Finset.univ.filter fun j : Fin k ↦ j.val < l).card
              ≤ (Finset.image Fin.val (Finset.univ.filter fun j : Fin k ↦ j.val < l)).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).ge
            _ ≤ (Finset.range l).card := Finset.card_le_card fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            _ = l := Finset.card_range l
        exact nsmul_le_nsmul_left (CuntzSemigroup.zero_le _) hcard
      rw [← hlhs_eq]; exact hpush.trans hrhs_le
    obtain ⟨W', hW'⟩ := exists_cstarMatrix_compression_of_sum_ofLevelOne_le
      (fun _ : Fin 1 ↦ CStarAlgebra.cutDown_nonneg (12 * δ₀) (α' a_E))
      (fun i : Fin r ↦ CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' (b_E i)))
      (by simpa [Finset.sum_const] using hD_comp) hδ₀
    let τ' : ℝ := min (τ / 4) (δ₀ / (((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) + 1))
    have hτ'_pos : 0 < τ' := by positivity
    have hτ'_small : ((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) * τ' ≤ δ₀ := by
      have h1 : τ' ≤ δ₀ / (((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) + 1) := min_le_right _ _
      have hden : 0 < ((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) + 1 := by positivity
      calc ((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) * τ'
          ≤ (((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) + 1) *
              (δ₀ / (((1 : ℝ) * (r : ℝ) * ‖W'‖) ^ 2 * (r : ℝ) + 1)) := by
            gcongr; linarith
        _ = δ₀ := by field_simp
    have hev_pull := eventually_sum_ofLevelOne_cutDown_map_le_sum_cutDown β' hβ'c hβ'mul W'
      (fun _ : Fin 1 ↦ CStarAlgebra.cutDown_nonneg (12 * δ₀) (α' a_E))
      (fun i : Fin r ↦ CStarAlgebra.cutDown_nonneg (5 * τ / 2) (α' (b_E i)))
      hδ₀ hτ'_pos.le hW' (by simpa using hτ'_small)
    have hev_comm_a := eventually_cutDown_map_sub_lt β' hβ'c hβ'mul
      (map_nonneg α' ha_E_nn) (by positivity : 0 ≤ 12 * δ₀) hδ₀
    have hev_comm_b : ∀ᶠ m in atTop, ∀ i : Fin r,
        ‖β' m (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i))) -
          CStarAlgebra.cutDown (5 * τ / 2) (β' m (α' (b_E i)))‖ < τ' :=
      Filter.eventually_all.mpr fun i ↦ eventually_cutDown_map_sub_lt β' hβ'c hβ'mul
        (map_nonneg α' (hb_E_nn i)) (by positivity : 0 ≤ 5 * τ / 2) hτ'_pos
    obtain ⟨m, ⟨hm_pull, hm_comm_a⟩, hm_comm_b⟩ :=
      ((hev_pull.and hev_comm_a).and hev_comm_b).exists
    have hβ'_cut_a :
        CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (16 * δ₀) (β' m (α' a_E)))
          (CStarAlgebra.cutDown_nonneg (16 * δ₀) (β' m (α' a_E))) ≤
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne
          (CStarAlgebra.cutDown τ' (β' m (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))))
          (CStarAlgebra.cutDown_nonneg τ' _) := by
      have h1 : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (16 * δ₀) (β' m (α' a_E)))
          (CStarAlgebra.cutDown_nonneg (16 * δ₀) (β' m (α' a_E))) ≤
          CuntzSemigroup.ofLevelOne
            (CStarAlgebra.cutDown (3 * δ₀) (β' m (CStarAlgebra.cutDown (12 * δ₀) (α' a_E))))
            (CStarAlgebra.cutDown_nonneg (3 * δ₀) _) := by
        rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff
          (CStarAlgebra.cutDown_nonneg _ _) (CStarAlgebra.cutDown_nonneg _ _)]
        have hcut_eq : CStarAlgebra.cutDown (16 * δ₀) (β' m (α' a_E)) =
            CStarAlgebra.cutDown (4 * δ₀) (CStarAlgebra.cutDown (12 * δ₀) (β' m (α' a_E))) := by
          rw [CStarAlgebra.cutDown_cutDown _ (by positivity) (by positivity)]
          congr 1; ring
        have hnorm_bd :
            ‖CStarAlgebra.cutDown (12 * δ₀) (β' m (α' a_E)) -
              CStarAlgebra.cutDown (3 * δ₀) (β' m (CStarAlgebra.cutDown (12 * δ₀) (α' a_E)))‖ ≤
            4 * δ₀ := by
          let x₁ := CStarAlgebra.cutDown (12 * δ₀) (β' m (α' a_E))
          let x₂ := β' m (CStarAlgebra.cutDown (12 * δ₀) (α' a_E))
          let x₃ := CStarAlgebra.cutDown (3 * δ₀) x₂
          have htri : ‖x₁ - x₃‖ ≤ ‖x₁ - x₂‖ + ‖x₂ - x₃‖ := by
            rw [show x₁ - x₃ = (x₁ - x₂) + (x₂ - x₃) by abel]; exact norm_add_le _ _
          have h12 : ‖x₁ - x₂‖ ≤ δ₀ := by rw [norm_sub_rev]; exact hm_comm_a.le
          have h23 : ‖x₂ - x₃‖ ≤ 3 * δ₀ := by
            rw [norm_sub_rev]
            exact CStarAlgebra.norm_cutDown_sub_self_le
              (map_nonneg (β' m) (CStarAlgebra.cutDown_nonneg _ _)) (by positivity)
          linarith
        rw [hcut_eq]
        exact cuntzSubequiv_cutDown_of_norm_sub_le
          (CStarAlgebra.cutDown_nonneg (12 * δ₀) (β' m (α' a_E)))
          (CStarAlgebra.cutDown_nonneg (3 * δ₀) (β' m (CStarAlgebra.cutDown (12 * δ₀) (α' a_E))))
          (by positivity : 0 ≤ 4 * δ₀) hnorm_bd
      exact h1.trans (by simpa [Finset.sum_const] using hm_pull)
    have ha_E_ineq :
        CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) a_E)
          (CStarAlgebra.cutDown_nonneg (24 * δ₀) a_E) ≤
        CuntzSemigroup.ofLevelOne (γ' m 1) (map_nonneg (γ' m) zero_le_one) +
        ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (b_E i))
          (CStarAlgebra.cutDown_nonneg τ (b_E i)) := by
      have ha_split :
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (24 * δ₀) a_E)
            (CStarAlgebra.cutDown_nonneg (24 * δ₀) a_E) ≤
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (6 * δ₀) (γ' m a_E))
            (CStarAlgebra.cutDown_nonneg (6 * δ₀) (γ' m a_E)) +
          CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (16 * δ₀) (β' m (α' a_E)))
            (CStarAlgebra.cutDown_nonneg (16 * δ₀) (β' m (α' a_E))) := by
        have hrem_a_bd : ‖a_E - (γ' m a_E + β' m (α' a_E))‖ ≤ δ₀ := by
          rw [← sub_sub]
          exact (hrem' a_E ha_F_E m).le.trans hη'_le_δ₀
        have h1 := CuntzSemigroup.ofLevelOne_cutDown_le_add_of_norm_sub_le
          ha_E_nn (map_nonneg (γ' m) ha_E_nn) (map_nonneg (β' m) (map_nonneg α' ha_E_nn))
          hδ₀.le (by positivity : 0 ≤ 6 * δ₀) (by positivity : 0 ≤ 16 * δ₀)
          hrem_a_bd
        exact (ofLevelOne_cutDown_mono (by positivity)
          (show δ₀ + 6 * δ₀ + 16 * δ₀ ≤ 24 * δ₀ by linarith)).trans h1
      have hγa_le1 : CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown (6 * δ₀) (γ' m a_E))
          (CStarAlgebra.cutDown_nonneg (6 * δ₀) (γ' m a_E)) ≤
          CuntzSemigroup.ofLevelOne (γ' m 1) (map_nonneg (γ' m) zero_le_one) := by
        rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff (CStarAlgebra.cutDown_nonneg _ _)
          (map_nonneg (γ' m) zero_le_one)]
        refine (CStarAlgebra.cuntzSubequiv_cutDown
          (map_nonneg (γ' m) ha_E_nn) (by positivity)).trans ?_
        have ha_le1 : a ≤ (1 : A) := by
          have h1 := ha.isSelfAdjoint.le_algebraMap_norm_self
          rw [Algebra.algebraMap_eq_smul_one] at h1
          exact h1.trans (smul_le_of_le_one_left zero_le_one ha1)
        have ha_E_le1 : a_E ≤ (1 : E) :=
          Subtype.coe_le_coe.mp (OrderHomClass.mono γ_map ha_le1)
        exact CStarAlgebra.CuntzSubequiv.of_le (map_nonneg (γ' m) ha_E_nn)
          (OrderHomClass.mono (γ' m) ha_E_le1)
      have hb_sum_le :
          (∑ i : Fin r, CuntzSemigroup.ofLevelOne
            (CStarAlgebra.cutDown τ' (β' m (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))))
            (CStarAlgebra.cutDown_nonneg τ' _)) ≤
          ∑ i : Fin r, CuntzSemigroup.ofLevelOne (CStarAlgebra.cutDown τ (b_E i))
            (CStarAlgebra.cutDown_nonneg τ (b_E i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff
          (CStarAlgebra.cutDown_nonneg _ _) (CStarAlgebra.cutDown_nonneg _ _)]
        have hcomm_sub :
            CStarAlgebra.CuntzSubequiv
              (CStarAlgebra.cutDown τ' (β' m (CStarAlgebra.cutDown (5 * τ / 2) (α' (b_E i)))))
              (CStarAlgebra.cutDown (5 * τ / 2) (β' m (α' (b_E i)))) :=
          cuntzSubequiv_cutDown_of_norm_sub_le
            (map_nonneg (β' m) (CStarAlgebra.cutDown_nonneg _ _))
            (CStarAlgebra.cutDown_nonneg _ _) hτ'_pos.le (hm_comm_b i).le
        have horth_bi : γ' m (b_E i) * β' m (α' (b_E i)) = 0 :=
          (horth' m (b_E i) (α' (b_E i))).1
        have hcut_add :
            CStarAlgebra.cutDown (5 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i))) =
              CStarAlgebra.cutDown (5 * τ / 2) (γ' m (b_E i)) +
                CStarAlgebra.cutDown (5 * τ / 2) (β' m (α' (b_E i))) := by
          rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
          exact CStarAlgebra.cfcₙ_add_of_mul_eq_zero
            (map_nonneg (γ' m) (hb_E_nn i)).isSelfAdjoint
            (map_nonneg (β' m) (map_nonneg α' (hb_E_nn i))).isSelfAdjoint
            horth_bi (CStarAlgebra.continuous_cutFun (5 * τ / 2))
            (CStarAlgebra.cutFun_zero_of_nonneg (by positivity))
        have hle_sum :
            CStarAlgebra.cutDown (5 * τ / 2) (β' m (α' (b_E i))) ≤
              CStarAlgebra.cutDown (5 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i))) := by
          rw [hcut_add]; exact le_add_of_nonneg_left (CStarAlgebra.cutDown_nonneg _ _)
        have hrem_b_bd :
            ‖(γ' m (b_E i) + β' m (α' (b_E i))) - CStarAlgebra.cutDown τ (b_E i)‖ ≤
              3 * τ / 2 := by
          have htri :
              ‖(γ' m (b_E i) + β' m (α' (b_E i))) - CStarAlgebra.cutDown τ (b_E i)‖ ≤
                ‖(γ' m (b_E i) + β' m (α' (b_E i))) - b_E i‖ +
                  ‖b_E i - CStarAlgebra.cutDown τ (b_E i)‖ := by
            rw [show (γ' m (b_E i) + β' m (α' (b_E i))) - CStarAlgebra.cutDown τ (b_E i) =
              ((γ' m (b_E i) + β' m (α' (b_E i))) - b_E i) +
                (b_E i - CStarAlgebra.cutDown τ (b_E i)) by abel]
            exact norm_add_le _ _
          have h1 : ‖(γ' m (b_E i) + β' m (α' (b_E i))) - b_E i‖ ≤ τ / 2 := by
            rw [norm_sub_rev, ← sub_sub]
            exact (hrem' (b_E i) (hb_F_E i) m).le.trans hη'_le_τ
          have h2 : ‖b_E i - CStarAlgebra.cutDown τ (b_E i)‖ ≤ τ := by
            rw [norm_sub_rev]
            exact CStarAlgebra.norm_cutDown_sub_self_le (hb_E_nn i) hτ.le
          linarith
        have hsub_bi :
            CStarAlgebra.CuntzSubequiv
              (CStarAlgebra.cutDown (5 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i))))
              (CStarAlgebra.cutDown τ (b_E i)) := by
          have hcut_eq :
              CStarAlgebra.cutDown (5 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i))) =
              CStarAlgebra.cutDown τ
                (CStarAlgebra.cutDown (3 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i)))) := by
            rw [CStarAlgebra.cutDown_cutDown _ (by positivity) hτ.le]; congr 1; ring
          rw [hcut_eq]
          exact (CStarAlgebra.cuntzSubequiv_cutDown
            (CStarAlgebra.cutDown_nonneg (3 * τ / 2) (γ' m (b_E i) + β' m (α' (b_E i))))
            hτ.le).trans (cuntzSubequiv_cutDown_of_norm_sub_le
              (add_nonneg (map_nonneg (γ' m) (hb_E_nn i))
                (map_nonneg (β' m) (map_nonneg α' (hb_E_nn i))))
              (CStarAlgebra.cutDown_nonneg τ (b_E i))
              (by positivity : 0 ≤ 3 * τ / 2) hrem_b_bd)
        exact hcomm_sub.trans
          ((CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg _ _) hle_sum).trans
            hsub_bi)
      exact ha_split.trans (add_le_add hγa_le1 (hβ'_cut_a.trans hb_sum_le))
    have hmap_A := (OrderHomClass.mono (CuntzSemigroup.map ι)) ha_E_ineq
    simp only [map_add, map_sum, CuntzSemigroup.map_ofLevelOne,
      map_cutDown_of_nonneg ι ha_E_nn (by positivity : 0 ≤ 24 * δ₀),
      map_cutDown_of_nonneg ι (hb_E_nn _) hτ.le] at hmap_A
    have hd'_le : CuntzSemigroup.ofLevelOne (ι (γ' m 1))
        (map_nonneg ι (map_nonneg (γ' m) zero_le_one)) ≤ target_d := by
      have h1 : CuntzSemigroup.ofLevelOne (ι (γ' m 1))
          (map_nonneg ι (map_nonneg (γ' m) zero_le_one)) ≤
          CuntzSemigroup.ofLevelOne (d_E : A) (Subtype.coe_le_coe.mpr hd_E0) := by
        rw [CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff _ (Subtype.coe_le_coe.mpr hd_E0)]
        exact (hcuntz' m).map ι
      exact h1.trans hd_E_le
    refine hmap_A.trans (add_le_add hd'_le le_rfl)

end NestedCornerEngine

end Papers.arxiv_2101_09881
