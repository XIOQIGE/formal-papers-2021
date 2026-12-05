module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ConeMinimization
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Rational Cone Minimization on Integral Lattices

This module formalizes under standard Lean axioms Corollary 2.3 from Section 2.2 of Chi-yu
Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Mathematical overview

Given an integral lattice $i : M \to_+ V$ inside a finite-dimensional real inner product space $V$
such that the inner product takes integer values on $M$, a rational polyhedral cone
$\sigma \subseteq V$, and a linear functional $f \in V^\vee$ taking integer values on $M$ and some
negative value on $\sigma$, the unit-sphere minimizer $s \in S \cap \sigma$ generates a rational
ray $\mathbb{R}_{>0} \cdot s$ containing a unique indivisible lattice element $m \in M$.

## Main declarations

- `Papers.«arxiv-2102.02686».IsIndivisible`: indivisibility of an element in an additive group.
- `Papers.«arxiv-2102.02686».isIndivisible_iff_isPrimitive`: equivalence with `TauCeti.IsPrimitive`
  over a free $\mathbb{Z}$-module.
- `Papers.«arxiv-2102.02686».IsRationalPolyhedralCone`: rational polyhedral cones cut out by
  finitely many integral characters.
- `Papers.«arxiv-2102.02686».unique_cone_min_rational`: existence and uniqueness of the
  indivisible lattice generator on the minimizing ray.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 2.2, Corollary 2.3 (`\label{unique_cone_min_rational}`): `IsIndivisible`,
  `IsRationalPolyhedralCone`, `unique_cone_min_rational`.

## Formalization notes

None.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2102_02686

section Indivisible

/-- A nonzero element $m$ of an additive group $M$ is indivisible if $m = n \cdot m'$
($n \in \mathbb{N}$, $m' \in M$) implies $n = 1$. -/
def IsIndivisible {M : Type*} [AddCommGroup M] (m : M) : Prop :=
  m ≠ 0 ∧ ∀ (n : ℕ) (m' : M), m = n • m' → n = 1

/-- Definitional unfolding of `IsIndivisible`. -/
theorem isIndivisible_def {M : Type*} [AddCommGroup M] (m : M) :
    IsIndivisible m = (m ≠ 0 ∧ ∀ (n : ℕ) (m' : M), m = n • m' → n = 1) :=
  rfl

/-- Since $0 = 2 \cdot 0$ violates the natural-multiplier condition, `IsIndivisible m` is
equivalent to the bare condition $\forall n\,m',\; m = n \cdot m' \to n = 1$. -/
@[simp, grind =]
theorem isIndivisible_iff_forall_nsmul {M : Type*} [AddCommGroup M] {m : M} :
    IsIndivisible m ↔ ∀ (n : ℕ) (m' : M), m = n • m' → n = 1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have h2 : 2 = 1 := h 2 0 (by simp)
  omega

/-- Over a free integer module, `IsIndivisible` coincides with `TauCeti.IsPrimitive`. -/
theorem isIndivisible_iff_isPrimitive {M : Type*} [AddCommGroup M] [Module.Free ℤ M] {m : M} :
    IsIndivisible m ↔ TauCeti.IsPrimitive m := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ⟨hm.ne_zero, fun n m' h ↦ hm.eq_one_of_eq_nsmul h⟩⟩
  obtain ⟨d, w, hd, hw, hmw⟩ := TauCeti.exists_eq_zsmul_isPrimitive hm.1
  lift d to ℕ using hd.le
  rw [natCast_zsmul] at hmw
  have hd1 : d = 1 := hm.2 d w hmw
  subst hd1
  rw [one_nsmul] at hmw
  subst hmw
  exact hw

end Indivisible

section RationalConeMin

section RationalConeDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A pointed cone $\sigma \subseteq V$ is a rational polyhedral cone with respect to an integral
lattice $i : M \to_+ V$ if it is cut out by finitely many integral characters. -/
def IsRationalPolyhedralCone {M : Type*} [AddCommGroup M] {i : M →+ V}
    (hM : TauCeti.Toric.IsIntegralLattice i) (σ : PointedCone ℝ V) : Prop :=
  ∃ S : Finset (M →+ ℤ), (σ : Set V) = {v : V | ∀ φ ∈ S, 0 ≤ hM.realCharacter φ v}

/-- Definitional unfolding of `IsRationalPolyhedralCone`. -/
theorem isRationalPolyhedralCone_def {M : Type*} [AddCommGroup M] {i : M →+ V}
    (hM : TauCeti.Toric.IsIntegralLattice i) (σ : PointedCone ℝ V) :
    IsRationalPolyhedralCone hM σ =
      ∃ S : Finset (M →+ ℤ), (σ : Set V) = {v : V | ∀ φ ∈ S, 0 ≤ hM.realCharacter φ v} :=
  rfl

/-- Equivalent formulation of `IsRationalPolyhedralCone` via finitely many linear functionals
taking integer values on the lattice $M$. -/
theorem isRationalPolyhedralCone_iff_exists_finset_dual {M : Type*} [AddCommGroup M] {i : M →+ V}
    (hM : TauCeti.Toric.IsIntegralLattice i) {σ : PointedCone ℝ V} :
    IsRationalPolyhedralCone hM σ ↔
      ∃ T : Finset (Module.Dual ℝ V),
        (∀ g ∈ T, ∀ m : M, ∃ k : ℤ, g (i m) = k) ∧
        (σ : Set V) = ⋂ g ∈ T, closedHalfSpace g := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.image hM.realCharacter, ?_, ?_⟩
    · intro g hg m
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨φ m, hM.realCharacter_apply φ m⟩
    · ext v
      rw [hS]
      simp
  · rintro ⟨T, hT_int, hT_eq⟩
    have hex : ∀ g : T, ∃ φ : M →+ ℤ, hM.realCharacter φ = g.1 := fun g ↦
      hM.exists_realCharacter_eq_iff.mpr (hT_int g.1 g.2)
    choose φ hφ using hex
    refine ⟨Finset.univ.image φ, ?_⟩
    ext v
    rw [hT_eq]
    simp only [mem_iInter, mem_closedHalfSpace_iff, mem_ofPred_eq, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index]
    refine ⟨fun hv ψ g hg_eq ↦ ?_, fun hv g hg ↦ ?_⟩
    · subst hg_eq
      rw [hφ g]
      exact hv g.1 g.2
    · simpa [hφ ⟨g, hg⟩] using hv (φ ⟨g, hg⟩) ⟨g, hg⟩ rfl

end RationalConeDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every rational polyhedral cone is finitely generated. -/
theorem IsRationalPolyhedralCone.fg {M : Type*} [AddCommGroup M] {i : M →+ V}
    {hM : TauCeti.Toric.IsIntegralLattice i} {σ : PointedCone ℝ V}
    (hσ : IsRationalPolyhedralCone hM σ) : σ.FG := by
  obtain ⟨T, -, hT⟩ := (isRationalPolyhedralCone_iff_exists_finset_dual hM).mp hσ
  exact exists_finset_closedHalfSpace_iff_fg.mp ⟨T, hT⟩

private lemma linearIndependent_real_of_rat {n : Type*} :
    ∀ (k : ℕ) (v : Fin k → n → ℚ),
      LinearIndependent ℚ v → LinearIndependent ℝ (fun j i ↦ (v j i : ℝ))
  | 0, _, _ => linearIndependent_empty_type
  | k + 1, v, hv => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv0 : v 0 ≠ 0 := hv.ne_zero 0
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v 0 i₀ ≠ 0 := Function.ne_iff.mp hv0
    let w : Fin k → n → ℚ := fun j ↦ v j.succ - (v j.succ i₀ / v 0 i₀) • v 0
    have hw_li : LinearIndependent ℚ w := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let b : Fin (k + 1) → ℚ :=
        Fin.cons (-∑ j : Fin k, a j * (v j.succ i₀ / v 0 i₀)) a
      have hb : ∑ j : Fin (k + 1), b j • v j = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [b, Fin.cons_zero, Fin.cons_succ]
        have hsum : ∑ j : Fin k, a j • v j.succ -
            (∑ j : Fin k, a j * (v j.succ i₀ / v 0 i₀)) • v 0 = ∑ j : Fin k, a j • w j := by
          simp only [w, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
        rw [neg_smul, ← sub_eq_neg_add, hsum, ha]
      have hb0 := (Fintype.linearIndependent_iff.mp hv) b hb
      intro j
      simpa [b] using hb0 j.succ
    have hc_i0 := congrFun hc i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ] at hc_i0
    have hi₀_real : (v 0 i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi₀
    have hc0 : c 0 = -∑ j : Fin k, c j.succ * ((v j.succ i₀ / v 0 i₀ : ℚ) : ℝ) := by
      have hdiv : c 0 * (v 0 i₀ : ℝ) = -∑ j : Fin k, c j.succ * (v j.succ i₀ : ℝ) := by
        linarith
      calc
        c 0 = (-∑ j : Fin k, c j.succ * (v j.succ i₀ : ℝ)) / (v 0 i₀ : ℝ) :=
          (eq_div_iff hi₀_real).mpr hdiv
        _ = -∑ j : Fin k, c j.succ * ((v j.succ i₀ / v 0 i₀ : ℚ) : ℝ) := by
          rw [neg_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring
    have hcw : ∑ j : Fin k, c j.succ • (fun i ↦ (w j i : ℝ)) = 0 := by
      ext i
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_succ] at hci ⊢
      rw [hc0, neg_mul, Finset.sum_mul] at hci
      have hrew : ∑ j : Fin k, c j.succ * (w j i : ℝ) =
          (∑ j : Fin k, c j.succ * (v j.succ i : ℝ)) -
            ∑ j : Fin k, c j.succ * ((v j.succ i₀ / v 0 i₀ : ℚ) : ℝ) * (v 0 i : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sub, Rat.cast_mul]
        ring
      rw [hrew]
      linarith
    have hc_succ : ∀ j : Fin k, c j.succ = 0 :=
      (Fintype.linearIndependent_iff.mp (linearIndependent_real_of_rat k w hw_li)) (Fin.tail c) hcw
    intro j
    refine Fin.cases ?_ hc_succ j
    simp [hc0, hc_succ]

private lemma finrank_ker_map_rat_real {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℚ) :
    Module.finrank ℝ (LinearMap.ker (A.map (algebraMap ℚ ℝ)).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker A.mulVecLin) := by
  classical
  let AR := A.map (algebraMap ℚ ℝ)
  have hrank_Q : A.rank + Module.finrank ℚ (LinearMap.ker A.mulVecLin) = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  have hrank_R : AR.rank + Module.finrank ℝ (LinearMap.ker AR.mulVecLin) = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  suffices hrank_eq : AR.rank = A.rank by
    dsimp [AR] at hrank_R hrank_eq
    omega
  let rQ : ℕ := A.rank
  have hle_R : AR.rank ≤ rQ := by
    have hcols_Q : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) = rQ := by
      simpa [rQ] using A.rank_eq_finrank_span_cols.symm
    obtain ⟨s, -, hs_span, hs_li⟩ :=
      exists_linearIndependent ℚ (Set.range A.col : Set (m → ℚ))
    have hs_fin : s.Finite := hs_li.setFinite
    have hs_card : s.ncard = rQ := by
      let _ : Fintype s := hs_fin.fintype
      have hsp := congrArg (fun M : Submodule ℚ (m → ℚ) ↦ Module.finrank ℚ M) hs_span
      rw [← Subtype.range_coe (s := s), finrank_span_eq_card hs_li] at hsp
      rw [Set.ncard_eq_toFinset_card' s, Set.toFinset_card]
      exact hsp.trans hcols_Q
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcols_R : Submodule.span ℝ (Set.range AR.col) ≤
        Submodule.span ℝ ((fun v : m → ℚ ↦ (fun i ↦ (v i : ℝ))) '' s) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hj : A.col j ∈ Submodule.span ℚ s := hs_span.symm ▸ Submodule.subset_span ⟨j, rfl⟩
      have hmem : ∀ x ∈ Submodule.span ℚ s,
          (fun i ↦ (x i : ℝ)) ∈
            Submodule.span ℝ ((fun v : m → ℚ ↦ (fun i ↦ (v i : ℝ))) '' s) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          exact Submodule.subset_span ⟨y, hy, rfl⟩
        | zero =>
          rw [show (fun i ↦ ((0 : m → ℚ) i : ℝ)) = 0 by ext i; simp]
          exact Submodule.zero_mem _
        | add x y _ _ ihx ihy =>
          rw [show (fun i ↦ ((x + y) i : ℝ)) = (fun i ↦ (x i : ℝ)) + (fun i ↦ (y i : ℝ))
            by ext i; simp]
          exact Submodule.add_mem _ ihx ihy
        | smul a x _ ihx =>
          rw [show (fun i ↦ ((a • x) i : ℝ)) = (a : ℝ) • (fun i ↦ (x i : ℝ)) by ext i; simp]
          exact Submodule.smul_mem _ _ ihx
      exact hmem (A.col j) hj
    refine (Submodule.finrank_mono hcols_R).trans ?_
    have hcard_le : ((fun v : m → ℚ ↦ (fun i ↦ (v i : ℝ))) '' s).ncard ≤ rQ := by
      calc
        ((fun v : m → ℚ ↦ (fun i ↦ (v i : ℝ))) '' s).ncard ≤ s.ncard := Set.ncard_image_le hs_fin
        _ = rQ := hs_card
    exact (finrank_span_le_ncard _ (hs_fin.image _)).trans hcard_le
  have hle_Q : rQ ≤ AR.rank := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
      exists_linearIndependent ℚ (Set.range A.col : Set (m → ℚ))
    have hs_fin : s.Finite := hs_li.setFinite
    let _ : Fintype s := hs_fin.fintype
    have hcols_Q : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) = rQ := by
      simpa [rQ] using A.rank_eq_finrank_span_cols.symm
    have hsp := congrArg (fun M : Submodule ℚ (m → ℚ) ↦ Module.finrank ℚ M) hs_span
    rw [← Subtype.range_coe (s := s), finrank_span_eq_card hs_li] at hsp
    have hs_card : Fintype.card s = rQ := hsp.trans hcols_Q
    let e : Fin rQ ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
    have he_li_Q : LinearIndependent ℚ (fun j : Fin rQ ↦ (e j).1) :=
      hs_li.comp e e.injective
    have he_li_R : LinearIndependent ℝ (fun j : Fin rQ ↦ (fun i ↦ ((e j).1 i : ℝ))) :=
      linearIndependent_real_of_rat rQ (fun j ↦ (e j).1) he_li_Q
    have he_range : Set.range (fun j : Fin rQ ↦ (fun i ↦ ((e j).1 i : ℝ))) ⊆
        Set.range AR.col := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨colj, hcolj⟩ := hs_sub (e j).2
      refine ⟨colj, ?_⟩
      ext i
      have hi := congrFun hcolj i
      simp only [AR, Matrix.col_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
        Rat.smul_one_eq_cast, ← hi]
    rw [Matrix.rank_eq_finrank_span_cols]
    have hle_span : Submodule.span ℝ (Set.range (fun j : Fin rQ ↦ (fun i ↦ ((e j).1 i : ℝ)))) ≤
        Submodule.span ℝ (Set.range AR.col) :=
      Submodule.span_le.mpr (he_range.trans Submodule.subset_span)
    have hcard_fin : Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun j : Fin rQ ↦ (fun i ↦ ((e j).1 i : ℝ))))) = rQ := by
      rw [finrank_span_eq_card he_li_R, Fintype.card_fin]
    exact hcard_fin ▸ Submodule.finrank_mono hle_span
  exact le_antisymm hle_R hle_Q

private lemma span_sublattice_eq_iInf_ker {M : Type*} [AddCommGroup M] {i : M →+ V}
    (hM : TauCeti.Toric.IsIntegralLattice i) (T : Finset (M →+ ℤ)) :
    let W : Submodule ℝ V := ⨅ φ ∈ T, LinearMap.ker (hM.realCharacter φ)
    ∃ (k : ℕ) (b : Fin k → M),
      LinearIndependent ℝ (fun j ↦ i (b j)) ∧
      Submodule.span ℝ (Set.range (fun j ↦ i (b j))) = W := by
  classical
  intro W
  have := hM.free
  have := hM.finite
  let bM : Module.Basis (Fin (Module.finrank ℤ M)) ℤ M := Module.finBasis ℤ M
  let L : M →ₗ[ℤ] (T → ℤ) :=
    { toFun m φ := φ.1 m
      map_add' m₁ m₂ := by ext φ; simp
      map_smul' a m := by ext φ; simp }
  let K : Submodule ℤ M := LinearMap.ker L
  obtain ⟨k, ⟨bK⟩⟩ := Submodule.nonempty_basis_of_pid bM K
  let b : Fin k → M := fun j ↦ (bK j : M)
  have hb_ker : ∀ j, ∀ φ ∈ T, φ (b j) = 0 := fun j φ hφ ↦ by
    have hm : L (bK j : M) = 0 := (bK j).2
    exact congrFun hm ⟨φ, hφ⟩
  have hb_liZ : LinearIndependent ℤ b := bK.linearIndependent.map' K.subtype K.ker_subtype
  have hb_liR : LinearIndependent ℝ (fun j ↦ i (b j)) :=
    (TauCeti.Toric.linearIndependent_comp_iff_of_liftBaseChange_injective
      hM.isBaseChange.liftBaseChange_injective).mpr hb_liZ
  have hle : Submodule.span ℝ (Set.range (fun j ↦ i (b j))) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simp only [W, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, hM.realCharacter_apply]
    intro φ hφ
    rw [hb_ker j φ hφ, Int.cast_zero]
  let A : Matrix T (Fin (Module.finrank ℤ M)) ℚ := fun φ r ↦ (φ.1 (bM r) : ℚ)
  have hker_Q_le : Module.finrank ℚ (LinearMap.ker A.mulVecLin) ≤ k := by
    let q := Module.finrank ℚ (LinearMap.ker A.mulVecLin)
    obtain ⟨v, hv_li⟩ := exists_linearIndependent_of_le_finrank (R := ℚ)
      (M := LinearMap.ker A.mulVecLin) (le_refl q)
    have hclear : ∀ j : Fin q, ∃ (D : ℕ) (m : K), 0 < D ∧
        (fun r ↦ (bM.repr (m : M) r : ℚ)) = (D : ℚ) • ((v j : _) : Fin _ → ℚ) := by
      intro j
      let c := (v j).1
      let D : ℕ := ∏ r, (c r).den
      have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (c r).den_pos
      let coords : Fin (Module.finrank ℤ M) → ℤ := fun r ↦
        (c r).num * ∏ r' ∈ Finset.univ.erase r, ((c r').den : ℤ)
      have hcoords : ∀ r, (coords r : ℚ) = (D : ℚ) * c r := fun r ↦ by
        have hden : ((c r).den : ℚ) ≠ 0 := by exact_mod_cast (c r).den_ne_zero
        have hD_split : (D : ℚ) =
            ((c r).den : ℚ) * ∏ r' ∈ Finset.univ.erase r, ((c r').den : ℚ) := by
          dsimp [D]
          rw [← Finset.mul_prod_erase Finset.univ (fun r' ↦ ((c r').den : ℕ)) (Finset.mem_univ r)]
          push_cast
          rfl
        have hnum_eq : ((c r).num : ℚ) = c r * ((c r).den : ℚ) := by
          have hq : c r = ((c r).num : ℚ) / ((c r).den : ℚ) := (Rat.num_div_den (c r)).symm
          exact ((eq_div_iff hden).mp hq).symm
        calc
          (coords r : ℚ) = ((c r).num : ℚ) * ∏ r' ∈ Finset.univ.erase r, ((c r').den : ℚ) := by
            dsimp [coords]; push_cast; rfl
          _ = (c r * ((c r).den : ℚ)) * ∏ r' ∈ Finset.univ.erase r, ((c r').den : ℚ) := by
            rw [hnum_eq]
          _ = (D : ℚ) * c r := by rw [hD_split]; ring
      let m : M := ∑ r, coords r • bM r
      have hm_repr : ∀ r, bM.repr m r = coords r := fun r ↦ by
        simp [m, Module.Basis.repr_self, Finsupp.single_apply]
      have hmK : m ∈ K := by
        rw [LinearMap.mem_ker]
        ext φ
        have hAc : A.mulVec c = 0 := (v j).2
        have hAcφ : ∑ r, A φ r * c r = 0 := congrFun hAc φ
        have hL_eval : L m φ = ∑ r, coords r * φ.1 (bM r) := by
          simp [L, m]
        have hLm : (L m φ : ℚ) = 0 := by
          rw [hL_eval]
          push_cast
          calc
            ∑ r, (coords r : ℚ) * (φ.1 (bM r) : ℚ) =
                ∑ r, (D : ℚ) * c r * (φ.1 (bM r) : ℚ) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hcoords r]
            _ = (D : ℚ) * ∑ r, A φ r * c r := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp [A]; ring
            _ = 0 := by rw [hAcφ, mul_zero]
        exact_mod_cast hLm
      refine ⟨D, ⟨m, hmK⟩, hD_pos, funext fun r ↦ ?_⟩
      rw [hm_repr r, hcoords r]
      rfl
    choose D m hD_pos hm_eq using hclear
    have hm_li : LinearIndependent ℤ m := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have ha_coord : ∀ r, ∑ j', (a j' : ℚ) * (D j' : ℚ) * (v j').1 r = 0 := by
        intro r
        have har := congrArg (fun x : K ↦ (bM.coord r (x : M) : ℚ)) ha
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, smul_eq_mul,
          ZeroMemClass.coe_zero, map_zero, Int.cast_sum, Int.cast_mul, Int.cast_zero] at har
        calc
          ∑ j', (a j' : ℚ) * (D j' : ℚ) * (v j').1 r =
              ∑ j', (a j' : ℚ) * (bM.repr (m j' : M) r : ℚ) := by
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            have h1 := congrFun (hm_eq j') r
            simp only [Pi.smul_apply, smul_eq_mul] at h1
            rw [h1]
            ring
          _ = 0 := by simpa [Module.Basis.coord_apply] using har
      have ha_comb : ∑ j', ((a j' : ℚ) * (D j' : ℚ)) • v j' = 0 := by
        apply Subtype.ext
        ext r
        simpa [Finset.sum_apply, mul_assoc] using ha_coord r
      have haD0 := (Fintype.linearIndependent_iff.mp hv_li) (fun j' ↦ (a j' : ℚ) * (D j' : ℚ))
        ha_comb j
      have hDj : (D j : ℚ) ≠ 0 := by exact_mod_cast (hD_pos j).ne'
      have ha0 : (a j : ℚ) = 0 := (mul_eq_zero.mp haD0).resolve_right hDj
      exact_mod_cast ha0
    have hm_card := hm_li.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_eq_card_basis bK, Fintype.card_fin] at hm_card
    exact hm_card
  let bMR := hM.isBaseChange.basis bM
  let AR : Matrix T (Fin (Module.finrank ℤ M)) ℝ := A.map (algebraMap ℚ ℝ)
  have hker_W_eq : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.ker AR.mulVecLin) := by
    have hmap : ∀ w : V, w ∈ W ↔ bMR.equivFun w ∈ LinearMap.ker AR.mulVecLin := fun w ↦ by
      simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hw_sum : w = ∑ r, bMR.equivFun w r • bMR r := (bMR.sum_equivFun w).symm
      have hdot : ∀ φ : T, hM.realCharacter φ.1 w = AR.mulVec (bMR.equivFun w) φ := fun φ ↦ by
        conv_lhs => rw [hw_sum, map_sum]
        simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hbMR : bMR r = i (bM r) := by simpa using hM.isBaseChange.basis_apply bM r
        rw [hbMR, hM.realCharacter_apply]
        have h_entry : AR φ r = ((φ.1 (bM r) : ℤ) : ℝ) := by
          rw [show AR = A.map (algebraMap ℚ ℝ) from rfl, Matrix.map_apply]
          simp [A]
        rw [h_entry, mul_comm]
      constructor
      · intro hw
        ext φ
        rw [← hdot φ, hw φ.1 φ.2, Pi.zero_apply]
      · intro hw φ hφ
        have := congrFun hw ⟨φ, hφ⟩
        simpa [hdot ⟨φ, hφ⟩] using this
    let eW : W ≃ₗ[ℝ] LinearMap.ker AR.mulVecLin :=
      { toFun w := ⟨bMR.equivFun w.1, (hmap w.1).mp w.2⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp
        invFun c := ⟨bMR.equivFun.symm c.1, (hmap _).mpr (by
          rw [bMR.equivFun.apply_symm_apply]; exact c.2)⟩
        left_inv w := Subtype.ext (bMR.equivFun.left_inv w.1)
        right_inv c := Subtype.ext (bMR.equivFun.right_inv c.1) }
    exact eW.finrank_eq
  have hfin_W : Module.finrank ℝ W ≤ k := by
    rw [hker_W_eq, finrank_ker_map_rat_real]
    exact hker_Q_le
  refine ⟨k, b, hb_liR, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  rw [finrank_span_eq_card hb_liR, Fintype.card_fin]
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hb_liR, Fintype.card_fin] at h1
  exact le_antisymm h1 hfin_W

private lemma rat_orthProj_mem_of_rational {M : Type*} [AddCommGroup M] {i : M →+ V}
    (h_inner : ∀ m₁ m₂ : M, ∃ k : ℤ, ⟪i m₁, i m₂⟫ = k)
    {f : Module.Dual ℝ V} (hf_int : ∀ m : M, ∃ k : ℤ, f (i m) = k)
    {k : ℕ} (b : Fin k → M) (hb_li : LinearIndependent ℝ (fun j ↦ i (b j))) :
    ∃ (c : ℕ) (m : M), 0 < c ∧
      (c : ℝ) • (-orthProj (Submodule.span ℝ (Set.range (fun j ↦ i (b j)))) (rieszDual f)) =
        i m := by
  classical
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range (fun j ↦ i (b j)))
  let p : V := -orthProj W (rieszDual f)
  have hp_mem : p ∈ W := W.neg_mem (orthProj_mem W _)
  let bw : Module.Basis (Fin k) ℝ W := Module.Basis.span hb_li
  have hbw_apply : ∀ j : Fin k, (bw j : V) = i (b j) := fun j ↦
    Module.Basis.coe_span_apply (v := fun j ↦ i (b j)) hb_li j
  have hinner_eq : ∀ j : Fin k, ⟪p, i (b j)⟫ = -f (i (b j)) := fun j ↦ by
    have hib : i (b j) ∈ W := Submodule.subset_span ⟨j, rfl⟩
    have hsub := inner_sub_orthProj_eq_zero W (rieszDual f) hib
    rw [inner_sub_left, inner_rieszDual_left] at hsub
    simp only [p, inner_neg_left]
    linarith
  have hgram_Q : ∃ G : Matrix (Fin k) (Fin k) ℚ,
      ∀ j₁ j₂ : Fin k, (G j₁ j₂ : ℝ) = ⟪i (b j₁), i (b j₂)⟫ := by
    have hex : ∀ j₁ j₂ : Fin k, ∃ z : ℤ, ⟪i (b j₁), i (b j₂)⟫ = z := fun j₁ j₂ ↦
      h_inner (b j₁) (b j₂)
    choose z hz using hex
    exact ⟨fun j₁ j₂ ↦ (z j₁ j₂ : ℚ), fun j₁ j₂ ↦ by simp [hz j₁ j₂]⟩
  obtain ⟨G, hG⟩ := hgram_Q
  let GR : Matrix (Fin k) (Fin k) ℝ := fun j₁ j₂ ↦ (G j₁ j₂ : ℝ)
  have hG_det : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let v : V := ∑ j, (c j : ℝ) • i (b j)
    have hv0 : ⟪v, v⟫ = 0 := by
      have hmul_R : ∀ j₁, ∑ j₂, GR j₁ j₂ * (c j₂ : ℝ) = 0 := fun j₁ ↦ by
        have hq := congrFun hc_mul j₁
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hq
        have : (∑ j₂, G j₁ j₂ * c j₂ : ℚ) = 0 := hq
        have hr : ((∑ j₂, G j₁ j₂ * c j₂ : ℚ) : ℝ) = 0 := by simp [this]
        push_cast at hr
        simpa [GR, hG] using hr
      calc
        ⟪v, v⟫ = ∑ j₁, (c j₁ : ℝ) * ∑ j₂, GR j₁ j₂ * (c j₂ : ℝ) := by
          simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, GR, hG, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [real_inner_comm (i (b j₂)) (i (b j₁))]
          ring
        _ = 0 := by simp [hmul_R]
    have hv_zero : v = 0 := inner_self_eq_zero.mp hv0
    have hc_real0 : ∀ j, (c j : ℝ) = 0 :=
      (Fintype.linearIndependent_iff.mp hb_li) (fun j ↦ (c j : ℝ)) hv_zero
    exact hc0 (funext fun j ↦ by exact_mod_cast hc_real0 j)
  have hrhs_Q : ∃ rhs : Fin k → ℚ, ∀ j : Fin k, (rhs j : ℝ) = -f (i (b j)) := by
    have hex : ∀ j : Fin k, ∃ z : ℤ, f (i (b j)) = z := fun j ↦ hf_int (b j)
    choose z hz using hex
    exact ⟨fun j ↦ -(z j : ℚ), fun j ↦ by simp [hz j]⟩
  obtain ⟨rhs, hrhs⟩ := hrhs_Q
  let α : Fin k → ℚ := G⁻¹.mulVec rhs
  let p_coords : Fin k → ℝ := fun j ↦ bw.repr ⟨p, hp_mem⟩ j
  have hp_sum : p = ∑ j, p_coords j • i (b j) := by
    have := congrArg Subtype.val (bw.sum_repr ⟨p, hp_mem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbw_apply] at this
    exact this.symm
  have hp_coords_eq : ∀ j, p_coords j = (α j : ℝ) := by
    have hmul_eq : GR.mulVec p_coords = GR.mulVec (fun j ↦ (α j : ℝ)) := by
      ext j₁
      have hL : GR.mulVec p_coords j₁ = ⟪i (b j₁), p⟫ := by
        calc
          GR.mulVec p_coords j₁ = ∑ j₂, p_coords j₂ * ⟪i (b j₁), i (b j₂)⟫ := by
            simp only [Matrix.mulVec, dotProduct, GR, hG]
            refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
          _ = ⟪i (b j₁), ∑ j₂, p_coords j₂ • i (b j₂)⟫ := by
            simp [inner_sum, inner_smul_right]
          _ = ⟪i (b j₁), p⟫ := by rw [← hp_sum]
      have hR : GR.mulVec (fun j ↦ (α j : ℝ)) j₁ = (rhs j₁ : ℝ) := by
        have hq : G.mulVec α j₁ = rhs j₁ := by
          dsimp [α]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mulVec]
        have hr : (G.mulVec α j₁ : ℝ) = (rhs j₁ : ℝ) := by rw [hq]
        simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] at hr
        simpa [Matrix.mulVec, dotProduct, GR, hG] using hr
      rw [hL, real_inner_comm, hinner_eq j₁, hR, hrhs j₁]
    have hGR_det : IsUnit GR.det := by
      have hGR_eq : GR = G.map (algebraMap ℚ ℝ) := rfl
      have hdet_eq : GR.det = ((G.det : ℚ) : ℝ) := by
        rw [hGR_eq]
        simpa using ((algebraMap ℚ ℝ).map_det G).symm
      rw [hdet_eq, isUnit_iff_ne_zero]
      exact Rat.cast_ne_zero.mpr (isUnit_iff_ne_zero.mp hG_det)
    have hinv := congrArg (Matrix.mulVec GR⁻¹) hmul_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGR_det, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGR_det, Matrix.one_mulVec] at hinv
    exact fun j ↦ congrFun hinv j
  let D : ℕ := ∏ j, (α j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (α j).den_pos
  let coords : Fin k → ℤ := fun j ↦
    (α j).num * ∏ j' ∈ Finset.univ.erase j, ((α j').den : ℤ)
  have hcoords : ∀ j, (coords j : ℝ) = (D : ℝ) * (α j : ℝ) := fun j ↦ by
    have hden : ((α j).den : ℚ) ≠ 0 := by exact_mod_cast (α j).den_ne_zero
    have hD_split : (D : ℚ) =
        ((α j).den : ℚ) * ∏ j' ∈ Finset.univ.erase j, ((α j').den : ℚ) := by
      dsimp [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ ((α j').den : ℕ)) (Finset.mem_univ j)]
      push_cast
      rfl
    have hnum_eq : ((α j).num : ℚ) = α j * ((α j).den : ℚ) := by
      have hrat : α j = ((α j).num : ℚ) / ((α j).den : ℚ) := (Rat.num_div_den (α j)).symm
      exact ((eq_div_iff hden).mp hrat).symm
    have hq : (coords j : ℚ) = (D : ℚ) * α j := by
      calc
        (coords j : ℚ) = ((α j).num : ℚ) * ∏ j' ∈ Finset.univ.erase j, ((α j').den : ℚ) := by
          dsimp [coords]; push_cast; rfl
        _ = (α j * ((α j).den : ℚ)) * ∏ j' ∈ Finset.univ.erase j, ((α j').den : ℚ) := by
          rw [hnum_eq]
        _ = (D : ℚ) * α j := by rw [hD_split]; ring
    exact_mod_cast hq
  refine ⟨D, ∑ j, coords j • b j, hD_pos, ?_⟩
  rw [map_sum]
  simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, hcoords]
  conv_lhs =>
    rw [show -(orthProj (Submodule.span ℝ (Set.range (fun j ↦ i (b j)))) (rieszDual f)) = p
      from rfl, hp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hp_coords_eq j, smul_smul]

/-- Rational cone minimization: under integral-lattice rationality of the cone $\sigma$, the inner
product $(-,-)$, and the functional $f$, the ray $\mathbb{R}_{>0} \cdot s$ through the unit-sphere
minimizer contains a unique nonzero indivisible lattice point in $M$. -/
theorem unique_cone_min_rational {M : Type*} [AddCommGroup M] {i : M →+ V}
    (hM : TauCeti.Toric.IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRationalPolyhedralCone hM σ)
    (h_inner : ∀ m₁ m₂ : M, ∃ k : ℤ, ⟪i m₁, i m₂⟫ = k)
    {f : Module.Dual ℝ V} (hf_int : ∀ m : M, ∃ k : ℤ, f (i m) = k)
    (hf : ∃ v ∈ σ, f v < 0) {s : V}
    (hs_mem : s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V))
    (hs_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s) :
    ∃! m : M, IsIndivisible m ∧ ∃ r : ℝ, 0 < r ∧ i m = r • s := by
  classical
  have := hM.free
  have hσ_fg : σ.FG := hσ.fg
  obtain ⟨F, ⟨hF, hsF⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior hσ_fg hs_mem.2
  obtain ⟨hp_ne, hs_eq⟩ := (unique_cone_min hσ_fg hf).2 hs_mem hs_min hF hsF
  obtain ⟨S, hS⟩ := hσ
  let SF : Finset (M →+ ℤ) := S.filter fun φ ↦ ∀ v ∈ F, hM.realCharacter φ v = 0
  have hspan_F : Submodule.span ℝ (F : Set V) = ⨅ φ ∈ SF, LinearMap.ker (hM.realCharacter φ) := by
    have hle : Submodule.span ℝ (F : Set V) ≤ ⨅ φ ∈ SF, LinearMap.ker (hM.realCharacter φ) := by
      refine Submodule.span_le.mpr ?_
      intro v hv
      simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, SF, Finset.mem_filter]
      intro φ hφ
      exact hφ.2 v hv
    refine le_antisymm hle fun v hv ↦ ?_
    have hpos_s : ∀ φ ∈ S, φ ∉ SF → 0 < hM.realCharacter φ s := by
      intro φ hφS hφSF
      have hnn : ∀ u ∈ F, 0 ≤ hM.realCharacter φ u := fun u hu ↦ by
        have huσ : u ∈ σ := hF.le hu
        rw [← SetLike.mem_coe, hS] at huσ
        exact huσ φ hφS
      have hne_zero : ∃ u ∈ F, hM.realCharacter φ u ≠ 0 := by
        by_contra hzero
        push Not at hzero
        exact hφSF (Finset.mem_filter.mpr ⟨hφS, hzero⟩)
      obtain ⟨u, huF, hu0⟩ := hne_zero
      refine lt_of_le_of_ne (hnn s (intrinsicInterior_subset hsF)) fun hs0 ↦ hu0 ?_
      exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := (hM.realCharacter φ).toAffineMap) hnn hsF hs0.symm huF
    let Srem : Finset (M →+ ℤ) := S.filter fun φ ↦ φ ∉ SF
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧
        ∀ φ ∈ Srem, ε * |hM.realCharacter φ v| ≤ hM.realCharacter φ s := by
      by_cases hrem : Srem.Nonempty
      · let Mval : ℝ := Srem.sup' hrem (fun φ ↦ |hM.realCharacter φ v|) + 1
        have hM_pos : 0 < Mval := by
          have : 0 ≤ Srem.sup' hrem (fun φ ↦ |hM.realCharacter φ v|) := by
            obtain ⟨φ₀, hφ₀⟩ := hrem
            exact (abs_nonneg _).trans (Finset.le_sup' (fun φ ↦ |hM.realCharacter φ v|) hφ₀)
          linarith
        let m_s : ℝ := Srem.inf' hrem (fun φ ↦ hM.realCharacter φ s)
        have hm_pos : 0 < m_s := by
          rw [Finset.lt_inf'_iff]
          intro φ hφ
          have hφ' := Finset.mem_filter.mp hφ
          exact hpos_s φ hφ'.1 hφ'.2
        refine ⟨m_s / Mval, div_pos hm_pos hM_pos, fun φ hφ ↦ ?_⟩
        have hle_M : |hM.realCharacter φ v| ≤ Mval := by
          have h1 : |hM.realCharacter φ v| ≤ Srem.sup' hrem (fun φ ↦ |hM.realCharacter φ v|) :=
            Finset.le_sup' (fun φ ↦ |hM.realCharacter φ v|) hφ
          linarith
        have hle_m : m_s ≤ hM.realCharacter φ s :=
          Finset.inf'_le (fun φ ↦ hM.realCharacter φ s) hφ
        calc
          (m_s / Mval) * |hM.realCharacter φ v| ≤ (m_s / Mval) * Mval :=
            mul_le_mul_of_nonneg_left hle_M (div_pos hm_pos hM_pos).le
          _ = m_s := div_mul_cancel₀ m_s hM_pos.ne'
          _ ≤ hM.realCharacter φ s := hle_m
      · refine ⟨1, zero_lt_one, fun φ hφ ↦ absurd ⟨φ, hφ⟩ hrem⟩
    obtain ⟨ε, hε_pos, hε⟩ := hex_eps
    have hplus_σ : s + ε • v ∈ σ := by
      rw [← SetLike.mem_coe, hS]
      intro φ hφS
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hφSF : φ ∈ SF
      · have hv0 : hM.realCharacter φ v = 0 := by
          have hv_mem := (Submodule.mem_iInf _).mp hv φ
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv_mem hφSF)
        have hs0 : hM.realCharacter φ s = 0 := (Finset.mem_filter.mp hφSF).2 s
          (intrinsicInterior_subset hsF)
        simp [hv0, hs0]
      · have hφ_rem : φ ∈ Srem := Finset.mem_filter.mpr ⟨hφS, hφSF⟩
        have hbound := hε φ hφ_rem
        have h1 : -(ε * |hM.realCharacter φ v|) ≤ ε * hM.realCharacter φ v := by
          nlinarith [neg_abs_le (hM.realCharacter φ v)]
        linarith
    have hminus_σ : s - ε • v ∈ σ := by
      rw [← SetLike.mem_coe, hS]
      intro φ hφS
      rw [map_sub, map_smul, smul_eq_mul]
      by_cases hφSF : φ ∈ SF
      · have hv0 : hM.realCharacter φ v = 0 := by
          have hv_mem := (Submodule.mem_iInf _).mp hv φ
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv_mem hφSF)
        have hs0 : hM.realCharacter φ s = 0 := (Finset.mem_filter.mp hφSF).2 s
          (intrinsicInterior_subset hsF)
        simp [hv0, hs0]
      · have hφ_rem : φ ∈ Srem := Finset.mem_filter.mpr ⟨hφS, hφSF⟩
        have hbound := hε φ hφ_rem
        have h1 : ε * hM.realCharacter φ v ≤ ε * |hM.realCharacter φ v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        linarith
    have hsum_F : (s + ε • v) + (s - ε • v) ∈ F := by
      have h2s : (s + ε • v) + (s - ε • v) = (2 : ℝ) • s := by
        rw [two_smul]; abel
      rw [h2s]
      exact F.smul_mem (by norm_num) (intrinsicInterior_subset hsF)
    have hplus_F : s + ε • v ∈ F := hF.mem_of_add_mem_left hplus_σ hminus_σ hsum_F
    have hminus_F : s - ε • v ∈ F := hF.mem_of_add_mem_right hplus_σ hminus_σ hsum_F
    have hv_eq : v = (2 * ε)⁻¹ • ((s + ε • v) - (s - ε • v)) := by
      have : (s + ε • v) - (s - ε • v) = (2 * ε) • v := by
        rw [two_mul, add_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hplus_F)
      (Submodule.subset_span hminus_F))
  obtain ⟨k, b, hb_li, hW_eq⟩ := span_sublattice_eq_iInf_ker hM SF
  rw [← hspan_F] at hW_eq
  rw [← hW_eq] at hp_ne hs_eq
  obtain ⟨c, m₀, hc_pos, hm₀⟩ := rat_orthProj_mem_of_rational h_inner hf_int b hb_li
  have hm₀_ne : m₀ ≠ 0 := by
    intro hm0
    have h0 : (c : ℝ) • (-orthProj (Submodule.span ℝ (Set.range (fun j ↦ i (b j))))
        (rieszDual f)) = 0 := by rw [hm₀, hm0, map_zero]
    have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have := (smul_eq_zero.mp h0).resolve_left hc0
    exact hp_ne (neg_eq_zero.mp this)
  obtain ⟨d, m, hd_pos, hm_prim, hm₀_eq⟩ := TauCeti.exists_eq_zsmul_isPrimitive hm₀_ne
  have hm_indiv : IsIndivisible m := isIndivisible_iff_isPrimitive.mpr hm_prim
  let pnorm : ℝ := ‖orthProj (Submodule.span ℝ (Set.range (fun j ↦ i (b j)))) (rieszDual f)‖
  have hpnorm_pos : 0 < pnorm := norm_pos_iff.mpr hp_ne
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hc_real : (0 : ℝ) < c := by exact_mod_cast hc_pos
  have hm_ray : i m = ((c / d) * pnorm) • s := by
    have hm₀_smul : (d : ℝ) • i m = i m₀ := by
      rw [hm₀_eq, map_zsmul, Int.cast_smul_eq_zsmul ℝ]
    have h1 : (d : ℝ) • i m = (c : ℝ) • (pnorm • s) := by
      rw [hm₀_smul, ← hm₀]
      congr 1
      rw [hs_eq, smul_neg, smul_smul, mul_inv_cancel₀ hpnorm_pos.ne', one_smul]
    rw [smul_smul] at h1
    calc
      i m = (d : ℝ)⁻¹ • ((d : ℝ) • i m) := by rw [smul_smul, inv_mul_cancel₀ hd_real.ne', one_smul]
      _ = (d : ℝ)⁻¹ • (((c : ℝ) * pnorm) • s) := by rw [h1]
      _ = ((c / d) * pnorm) • s := by rw [smul_smul]; ring_nf
  refine ⟨m, ⟨hm_indiv, (c / d) * pnorm, by positivity, hm_ray⟩, ?_⟩
  rintro m' ⟨hm'_indiv, r', hr'_pos, hm'⟩
  have hrel : i m' = (r' / ((c / d) * pnorm)) • i m := by
    rw [hm_ray, hm', smul_smul]
    congr 1
    field_simp [hpnorm_pos.ne', hc_real.ne', hd_real.ne']
  let q : ℝ := r' / ((c / d) * pnorm)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hnot_li : ¬LinearIndependent ℤ ![m', m] := by
    intro hli
    have hli_R := (TauCeti.Toric.linearIndependent_comp_iff_of_liftBaseChange_injective
      hM.isBaseChange.liftBaseChange_injective).mpr hli
    have hcomb := (Fintype.linearIndependent_iff.mp hli_R) ![1, -q] (by
      simp [Fin.sum_univ_two, hrel, neg_smul, q])
    have h1 : (1 : ℝ) = 0 := by simpa using hcomb 0
    norm_num at h1
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨coeff, hcomb0, j0, hj0⟩ := hnot_li
  have hcoeff01 : coeff 0 • m' + coeff 1 • m = 0 := by
    simpa [Fin.sum_univ_two] using hcomb0
  have hreal_rel : ((coeff 0 : ℝ) * q + (coeff 1 : ℝ)) • i m = 0 := by
    have hmap := congrArg i hcoeff01
    rw [map_add, map_zsmul, map_zsmul, map_zero, hrel] at hmap
    dsimp [q]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at hmap
    rw [← add_smul] at hmap
    exact hmap
  have him_ne : i m ≠ 0 := by simpa using hM.injective.ne hm_indiv.1
  have hscalar0 : (coeff 0 : ℝ) * q + (coeff 1 : ℝ) = 0 :=
    (smul_eq_zero.mp hreal_rel).resolve_right him_ne
  have hc0_ne : coeff 0 ≠ 0 := by
    intro hc0
    have hc1 : coeff 1 = 0 := by
      have : (coeff 1 : ℝ) = 0 := by simpa [hc0] using hscalar0
      exact_mod_cast this
    fin_cases j0 <;> contradiction
  have hc1_ne : coeff 1 ≠ 0 := by
    intro hc1
    have hc0 : coeff 0 = 0 := by
      have : (coeff 0 : ℝ) * q = 0 := by simpa [hc1] using hscalar0
      exact_mod_cast (mul_eq_zero.mp this).resolve_right hq_pos.ne'
    exact hc0_ne hc0
  have hneg_prod : (coeff 0 : ℝ) * (coeff 1 : ℝ) < 0 := by
    have : (coeff 1 : ℝ) = -(coeff 0 : ℝ) * q := by linarith
    rw [this]
    have hsq : 0 < (coeff 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc0_ne)
    nlinarith
  let a : ℕ := (coeff 0).natAbs
  let bnat : ℕ := (coeff 1).natAbs
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hc0_ne
  have hb_pos : 0 < bnat := Int.natAbs_pos.mpr hc1_ne
  have hnat_eq : a • m' = bnat • m := by
    rcases lt_or_gt_of_ne hc0_ne with hc0_neg | hc0_pos
    · have hc1_pos : 0 < coeff 1 := by
        by_contra hc1_le
        have : 0 ≤ (coeff 0 : ℝ) * (coeff 1 : ℝ) :=
          mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast hc0_neg.le)
            (by exact_mod_cast not_lt.mp hc1_le)
        linarith
      have ha_eq : (a : ℤ) = -coeff 0 := Int.ofNat_natAbs_of_nonpos hc0_neg.le
      have hb_eq : (bnat : ℤ) = coeff 1 := Int.natAbs_of_nonneg hc1_pos.le
      rw [← natCast_zsmul, ← natCast_zsmul, ha_eq, hb_eq, neg_zsmul]
      exact (eq_neg_of_add_eq_zero_right hcoeff01).symm
    · have hc1_neg : coeff 1 < 0 := by
        by_contra hc1_ge
        have : 0 ≤ (coeff 0 : ℝ) * (coeff 1 : ℝ) :=
          mul_nonneg (by exact_mod_cast hc0_pos.le) (by exact_mod_cast not_lt.mp hc1_ge)
        linarith
      have ha_eq : (a : ℤ) = coeff 0 := Int.natAbs_of_nonneg hc0_pos.le
      have hb_eq : (bnat : ℤ) = -coeff 1 := Int.ofNat_natAbs_of_nonpos hc1_neg.le
      rw [← natCast_zsmul, ← natCast_zsmul, ha_eq, hb_eq, neg_zsmul]
      exact eq_neg_of_add_eq_zero_left hcoeff01
  let g : ℕ := Nat.gcd a bnat
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left bnat ha_pos
  let a₁ : ℕ := a / g
  let b₁ : ℕ := bnat / g
  have hcop : Nat.Coprime a₁ b₁ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hred_eq : a₁ • m' = b₁ • m := by
    have hmul : g • (a₁ • m') = g • (b₁ • m) := by
      rw [← mul_nsmul', ← mul_nsmul', Nat.mul_div_cancel' (Nat.gcd_dvd_left a bnat),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a bnat), hnat_eq]
    have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hz : (g : ℤ) • (a₁ • m' - b₁ • m) = 0 := by
      rw [smul_sub, natCast_zsmul, natCast_zsmul, hmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hg_ne)
  have hbez : (1 : ℤ) = (a₁ : ℤ) * Nat.gcdA a₁ b₁ + (b₁ : ℤ) * Nat.gcdB a₁ b₁ := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a₁ b₁
  have hb₁_eq : b₁ = 1 := by
    refine hm'_indiv.2 b₁ (Nat.gcdA a₁ b₁ • m + Nat.gcdB a₁ b₁ • m') ?_
    rw [← natCast_zsmul, smul_add, smul_smul, smul_smul]
    have h1 : ((b₁ : ℤ) * Nat.gcdA a₁ b₁) • m + ((b₁ : ℤ) * Nat.gcdB a₁ b₁) • m' =
        (Nat.gcdA a₁ b₁ * (b₁ : ℤ)) • m + ((b₁ : ℤ) * Nat.gcdB a₁ b₁) • m' := by
      rw [mul_comm (b₁ : ℤ) (Nat.gcdA a₁ b₁)]
    have h2 : (Nat.gcdA a₁ b₁ * (b₁ : ℤ)) • m = (Nat.gcdA a₁ b₁ * (a₁ : ℤ)) • m' := by
      rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ← hred_eq]
    rw [h1, h2, ← add_smul, mul_comm (Nat.gcdA a₁ b₁) (a₁ : ℤ), ← hbez, one_zsmul]
  have ha₁_eq : a₁ = 1 := by
    refine hm_indiv.2 a₁ (Nat.gcdA a₁ b₁ • m + Nat.gcdB a₁ b₁ • m') ?_
    rw [← natCast_zsmul, smul_add, smul_smul, smul_smul]
    have h1 : ((a₁ : ℤ) * Nat.gcdA a₁ b₁) • m + ((a₁ : ℤ) * Nat.gcdB a₁ b₁) • m' =
        ((a₁ : ℤ) * Nat.gcdA a₁ b₁) • m + (Nat.gcdB a₁ b₁ * (a₁ : ℤ)) • m' := by
      rw [mul_comm (a₁ : ℤ) (Nat.gcdB a₁ b₁)]
    have h2 : (Nat.gcdB a₁ b₁ * (a₁ : ℤ)) • m' = (Nat.gcdB a₁ b₁ * (b₁ : ℤ)) • m := by
      rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hred_eq]
    rw [h1, h2, ← add_smul, mul_comm (Nat.gcdB a₁ b₁) (b₁ : ℤ), ← hbez, one_zsmul]
  simpa [a₁, b₁, ha₁_eq, hb₁_eq] using hred_eq

end RationalConeMin

end Papers.arxiv_2102_02686
