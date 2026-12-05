module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs
public import TauCeti.Topology.PL.Map

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Piecewise Linearity of the Value Function and Dual-Update Cut Reuse

Formalization of Lemma 3.1 (piecewise linearity of the second-stage value function `valueFun`) and
the dual-update cut-reuse validity bound (Section 5.1.2) from Kaizhao Sun, Mou Sun, and Wotao Yin,
"Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs"
(`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **Piecewise linearity of the value function**:
  `TwoBlockMILP.isPiecewiseAffineOn_valueFun`, `TwoBlockMILP.isPLOn_valueFun`,
  `TwoBlockMILP.isPiecewiseAffineOn_penaltyValueFun`, `TwoBlockMILP.isPLOn_penaltyValueFun`.
- **Dual-update cut-reuse bounds**:
  `TwoBlockMILP.valueFun_le_of_dual_update_of_bound`, `TwoBlockMILP.valueFun_le_of_dual_update`,
  `TwoBlockMILP.valueFun_cut_reuse_le_of_bound`, `TwoBlockMILP.valueFun_cut_reuse_le`.

## Source correspondence

- `S3_ALM.tex`: `\label{lemma: value function}` (`TwoBlockMILP.isPiecewiseAffineOn_valueFun`,
  `TwoBlockMILP.isPLOn_valueFun`, `TwoBlockMILP.isPiecewiseAffineOn_penaltyValueFun`,
  `TwoBlockMILP.isPLOn_penaltyValueFun`).
- `S5_Experiments.tex`: `\label{eq: newcut}` (`TwoBlockMILP.valueFun_le_of_dual_update_of_bound`,
  `TwoBlockMILP.valueFun_le_of_dual_update`, `TwoBlockMILP.valueFun_cut_reuse_le_of_bound`,
  `TwoBlockMILP.valueFun_cut_reuse_le`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_11980

open Optimization TauCeti
open scoped Matrix

/-! ### 1. General LP Basis, Dual-Face, and Polyhedral Cell Helpers -/

section LPBasisPolyhedra

private noncomputable def mkContAff {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    (Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  ℓ.toContinuousLinearMap.toContinuousAffineMap + ContinuousAffineMap.const ℝ (Fin d → ℝ) c

private lemma mkContAff_apply {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (z : Fin d → ℝ) :
    mkContAff ℓ c z = ℓ z + c := rfl

private lemma isConvexPolyhedron_iInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) : IsConvexPolyhedron (⋂ i, C i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsConvexPolyhedron (⋂ i ∈ s, C i) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using isConvexPolyhedron_univ
    | @insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hC a).inter ih
  simpa using hfin Finset.univ

private noncomputable def subColMatrix {R J : Type*} (M : Matrix R J ℝ) (S : Finset J) :
    Matrix R S ℝ :=
  Matrix.of fun r j ↦ M r j.1

private def dualFace {R J : Type*} [Fintype R] (M : Matrix R J ℝ) (c : J → ℝ)
    (S : Finset J) : Set (R → ℝ) :=
  {y | LinearProgramming.IsDualFeasible M c y ∧ ∀ j ∈ S, (Mᵀ *ᵥ y) j = c j}

private lemma ker_subColMatrix_eq_bot {R J : Type*}
    {M : Matrix R J ℝ} {S : Finset J}
    (hli : LinearIndependent ℝ (fun j : S ↦ fun r : R ↦ M r j.1)) :
    LinearMap.ker (subColMatrix M S).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hsum : ∑ j : S, v j • (fun r : R ↦ M r j.1) = 0 := by
    ext r
    have hr := congrFun hv r
    simpa [subColMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hr
  exact funext (Fintype.linearIndependent_iff.mp hli v hsum)

private lemma subColMatrix_mulVecLin_eq_mulVec {R J : Type*} [Fintype J]
    (M : Matrix R J ℝ) (S : Finset J) (u : J → ℝ) (hsupp : ∀ j, j ∉ S → u j = 0) :
    (subColMatrix M S).mulVecLin (fun j : S ↦ u j.1) = M *ᵥ u := by
  classical
  ext r
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S), M r j * u j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hsupp j (Finset.mem_filter.mp hj).2, mul_zero]
  have hfilter : Finset.univ.filter (· ∈ S) = S := by ext j; simp
  rw [hzero, add_zero, hfilter, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_coe_sort S]
  rfl

private lemma exists_minimal_support_primalOptimal_dualFace {R J : Type*} [Fintype R] [Fintype J]
    {M : Matrix R J ℝ} {b : R → ℝ} {c : J → ℝ}
    (hfeas : ∃ u, LinearProgramming.IsPrimalFeasible M b u)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsPrimalFeasible M b u})) :
    ∃ (u : J → ℝ) (y : R → ℝ) (S : Finset J),
      LinearProgramming.IsPrimalOptimal M b c u ∧
      (∀ j, u j ≠ 0 ↔ j ∈ S) ∧
      LinearIndependent ℝ (fun j : S ↦ fun r : R ↦ M r j.1) ∧
      y ∈ dualFace M c S := by
  classical
  obtain ⟨u₀, y, hu₀, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  have hex : ∃ k : ℕ, ∃ u : J → ℝ, LinearProgramming.IsPrimalOptimal M b c u ∧
      (Finset.univ.filter fun j ↦ u j ≠ 0).card = k := ⟨_, u₀, hu₀, rfl⟩
  let kMin := Nat.find hex
  obtain ⟨u, hu, hcard⟩ := Nat.find_spec hex
  let S : Finset J := Finset.univ.filter fun j ↦ u j ≠ 0
  have hmin : ∀ u' : J → ℝ, LinearProgramming.IsPrimalOptimal M b c u' →
      S.card ≤ (Finset.univ.filter fun j ↦ u' j ≠ 0).card := fun u' hu' ↦
    hcard ▸ Nat.find_min' hex ⟨u', hu', rfl⟩
  have hcEq : c ⬝ᵥ u = b ⬝ᵥ y :=
    (le_antisymm (hu.le_dotProduct hu₀.isPrimalFeasible)
      (hu₀.le_dotProduct hu.isPrimalFeasible)).trans hEq
  have hcs := (LinearProgramming.complementary_slackness_iff
    hu.isPrimalFeasible hy.isDualFeasible).mp hcEq
  have hyFace : y ∈ dualFace M c S := by
    refine ⟨hy.isDualFeasible, fun j hj ↦ ?_⟩
    have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
    have h0 := hcs j
    rw [mul_eq_zero] at h0
    rcases h0 with hslack | hu0
    · rw [LinearProgramming.dualSlack_apply, sub_eq_zero] at hslack
      exact hslack.symm
    · exact False.elim (hne hu0)
  have hli : LinearIndependent ℝ (fun j : S ↦ fun r : R ↦ M r j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnz
    push Not at hnz
    obtain ⟨j₀, hj₀⟩ := hnz
    let sgn : ℝ := if g j₀ < 0 then 1 else -1
    let v : J → ℝ := fun j ↦ if h : j ∈ S then sgn * g ⟨j, h⟩ else 0
    have hvs : ∀ j, j ∉ S → v j = 0 :=
      fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hj h)
    have hvj₀ : v j₀.1 < 0 := by
      have h0 : v j₀.1 = sgn * g j₀ := by simp [v, j₀.2]
      rw [h0]
      dsimp only [sgn]
      split_ifs with hlt
      · simpa using hlt
      · have hpos : 0 < g j₀ := lt_of_le_of_ne (not_lt.mp hlt) hj₀.symm
        linarith
    have hMv : M *ᵥ v = 0 := by
      ext r
      have hgr : (∑ j : S, g j * M r j.1) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg r
      rw [← subColMatrix_mulVecLin_eq_mulVec M S v hvs, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      have heq : (∑ j : S, subColMatrix M S r j * v j.1) = sgn * ∑ j : S, g j * M r j.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvj : v j.1 = sgn * g j := by simp [v, j.2]
        rw [hvj]
        simp [subColMatrix]
        ring
      rw [heq, hgr, mul_zero]
      rfl
    have hcv : c ⬝ᵥ v = 0 := by
      have h1 : c ⬝ᵥ v = (Mᵀ *ᵥ y) ⬝ᵥ v := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ S
        · rw [hyFace.2 j hj]
        · rw [hvs j hj, mul_zero, mul_zero]
      rw [h1, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hMv, dotProduct_zero]
    let T : Finset J := S.filter fun j ↦ v j < 0
    have hT : T.Nonempty := ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, hvj₀⟩⟩
    let t : ℝ := T.inf' hT (fun j ↦ u j / (-v j))
    obtain ⟨j₁, hj₁, ht_eq⟩ := Finset.exists_mem_eq_inf' hT (fun j ↦ u j / (-v j))
    have ht_pos : 0 < t := by
      dsimp only [t]
      rw [ht_eq]
      have hj₁S : j₁ ∈ S := (Finset.mem_filter.mp hj₁).1
      have hj₁v : v j₁ < 0 := (Finset.mem_filter.mp hj₁).2
      have hu_pos : 0 < u j₁ :=
        lt_of_le_of_ne (hu.isPrimalFeasible.nonneg j₁) (Finset.mem_filter.mp hj₁S).2.symm
      exact div_pos hu_pos (neg_pos.mpr hj₁v)
    let u' : J → ℝ := u + t • v
    have hu'feas : LinearProgramming.IsPrimalFeasible M b u' := by
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMv, smul_zero, add_zero,
          hu.isPrimalFeasible.mulVec_eq]
      · by_cases hj : j ∈ S
        · by_cases hvj : v j < 0
          · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hvj⟩
            have hle : t ≤ u j / (-v j) := Finset.inf'_le (fun k ↦ u k / (-v k)) hjT
            have hmul : t * (-v j) ≤ u j := (le_div_iff₀ (neg_pos.mpr hvj)).mp hle
            change 0 ≤ u j + t * v j
            linarith
          · have hvnn : 0 ≤ v j := not_lt.mp hvj
            change 0 ≤ u j + t * v j
            exact add_nonneg (hu.isPrimalFeasible.nonneg j) (mul_nonneg ht_pos.le hvnn)
        · have huj : u j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          change 0 ≤ u j + t * v j
          rw [huj, hvs j hj, mul_zero, add_zero]
    have hu'opt : LinearProgramming.IsPrimalOptimal M b c u' := by
      refine ⟨hu'feas, fun x hx ↦ ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcv, mul_zero, add_zero]
      exact hu.le_dotProduct hx
    have hsub : (Finset.univ.filter fun j ↦ u' j ≠ 0) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₁, (Finset.mem_filter.mp hj₁).1, fun hm ↦ ?_⟩
        have hne : u' j₁ ≠ 0 := (Finset.mem_filter.mp hm).2
        have hvj₁ : v j₁ < 0 := (Finset.mem_filter.mp hj₁).2
        have h0 : u' j₁ = 0 := by
          change u j₁ + t * v j₁ = 0
          dsimp only [t]
          rw [ht_eq]
          field_simp [hvj₁.ne]
          ring
        exact hne h0
      · intro j hj
        by_contra hjS
        have huj : u j = 0 := by
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hne : u' j ≠ 0 := (Finset.mem_filter.mp hj).2
        have h0 : u' j = 0 := by
          change u j + t * v j = 0
          rw [huj, hvs j hjS, mul_zero, add_zero]
        exact hne h0
    exact (Finset.card_lt_card hsub).not_ge (hmin u' hu'opt)
  exact ⟨u, y, S, hu, fun j ↦ by simp [S], hli, hyFace⟩

private lemma isPrimalOptimal_of_leftInverse_mem_cell {R J : Type*} [Fintype R] [Fintype J]
    {M : Matrix R J ℝ} {b : R → ℝ} {c : J → ℝ} {S : Finset J}
    {L : (R → ℝ) →ₗ[ℝ] (S → ℝ)} (hL : L ∘ₗ (subColMatrix M S).mulVecLin = LinearMap.id)
    {y : R → ℝ} (hy : y ∈ dualFace M c S)
    (hRange : b ∈ LinearMap.range (subColMatrix M S).mulVecLin)
    (hNonneg : ∀ j : S, 0 ≤ L b j) :
    ∃ u : J → ℝ, LinearProgramming.IsPrimalOptimal M b c u ∧ c ⬝ᵥ u = b ⬝ᵥ y := by
  classical
  obtain ⟨v, hv⟩ := hRange
  have hLv : L b = v := by
    rw [← hv]
    exact LinearMap.congr_fun hL v
  let u : J → ℝ := fun j ↦ if h : j ∈ S then L b ⟨j, h⟩ else 0
  have hsupp : ∀ j, j ∉ S → u j = 0 :=
    fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hj h)
  have huSub : (fun j : S ↦ u j.1) = L b := funext fun j ↦ by simp [u, j.2]
  have huFeas : LinearProgramming.IsPrimalFeasible M b u := by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [← subColMatrix_mulVecLin_eq_mulVec M S u hsupp, huSub, hLv, hv]
    · by_cases hj : j ∈ S
      · simpa [u, hj] using hNonneg ⟨j, hj⟩
      · simp [u, hj]
  have hcs : ∀ j : J, LinearProgramming.dualSlack M c y j * u j = 0 := fun j ↦ by
    by_cases hj : j ∈ S
    · rw [LinearProgramming.dualSlack_apply, hy.2 j hj, sub_self, zero_mul]
    · simp [u, hj]
  exact ⟨u, LinearProgramming.isPrimalOptimal_of_complementary_slackness huFeas hy.1 hcs,
    (LinearProgramming.complementary_slackness_iff huFeas hy.1).mpr hcs⟩

private lemma isConvexPolyhedron_affine_preimage_cell {R J : Type*} [Finite R]
    {d : ℕ} {M : Matrix R J ℝ} {S : Finset J}
    (L : (R → ℝ) →ₗ[ℝ] (S → ℝ)) (b₀ : R → ℝ) (bLin : (Fin d → ℝ) →ₗ[ℝ] (R → ℝ)) :
    IsConvexPolyhedron {z : Fin d → ℝ |
      b₀ + bLin z ∈ LinearMap.range (subColMatrix M S).mulVecLin ∧
        ∀ j : S, 0 ≤ L (b₀ + bLin z) j} := by
  let _ := Fintype.ofFinite R
  let W : Submodule ℝ (R → ℝ) := LinearMap.range (subColMatrix M S).mulVecLin
  let bQ := Module.finBasis ℝ ((R → ℝ) ⧸ W)
  let qAffPos : Fin (Module.finrank ℝ ((R → ℝ) ⧸ W)) → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
    mkContAff (((bQ.coord i).comp W.mkQ).comp bLin) (bQ.coord i (W.mkQ b₀))
  let lAff : S → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun j ↦
    -(mkContAff (((LinearMap.proj j).comp L).comp bLin) (L b₀ j))
  let g : Fin (Module.finrank ℝ ((R → ℝ) ⧸ W)) ⊕
      Fin (Module.finrank ℝ ((R → ℝ) ⧸ W)) ⊕ S → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim qAffPos (Sum.elim (fun i ↦ -qAffPos i) lAff)
  have hset : {z : Fin d → ℝ | b₀ + bLin z ∈ W ∧ ∀ j : S, 0 ≤ L (b₀ + bLin z) j} =
      {z : Fin d → ℝ | ∀ a, g a z ≤ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, g, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    have hW : b₀ + bLin z ∈ W ↔ ∀ i, qAffPos i z ≤ 0 ∧ (-qAffPos i) z ≤ 0 := by
      have hcoord : ∀ i, qAffPos i z = bQ.coord i (W.mkQ (b₀ + bLin z)) := fun i ↦ by
        simp only [qAffPos, mkContAff_apply, LinearMap.comp_apply, map_add]
        ring
      have hmk : b₀ + bLin z ∈ W ↔ W.mkQ (b₀ + bLin z) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).symm
      rw [hmk]
      constructor
      · intro hmk0 i
        simp only [ContinuousAffineMap.neg_apply, hcoord i, hmk0, map_zero, neg_zero, le_refl,
          and_self]
      · intro hle
        refine bQ.ext_elem fun i ↦ ?_
        have hi := le_antisymm (hle i).1 (neg_nonpos.mp (hle i).2)
        rw [hcoord i, Module.Basis.coord_apply] at hi
        rw [hi, map_zero]
        rfl
    have hL : (∀ j : S, 0 ≤ L (b₀ + bLin z) j) ↔ ∀ j : S, lAff j z ≤ 0 := by
      refine forall_congr' fun j ↦ ?_
      have hj : lAff j z = -(L (b₀ + bLin z) j) := by
        simp only [lAff, ContinuousAffineMap.neg_apply, mkContAff_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, map_add, Pi.add_apply]
        ring
      rw [hj, neg_nonpos]
    rw [hW, hL, forall_and, and_assoc]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall g

end LPBasisPolyhedra

/-! ### 2. Slice Decomposition and LP Reformulation for `TwoBlockMILP` -/

section SliceLP

private def finSplitEquiv (N N₁ : ℕ) :
    Fin N ≃ {j : Fin N // j.val < N₁} ⊕ {j : Fin N // N₁ ≤ j.val} where
  toFun j := if h : j.val < N₁ then .inl ⟨j, h⟩ else .inr ⟨j, Nat.le_of_not_lt h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv j := by by_cases h : j.val < N₁ <;> simp [h]
  right_inv s := by
    rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [hj]
    · simp [Nat.not_lt_of_ge hj]

private def splitVec {N : ℕ} (N₁ : ℕ) (u : {j : Fin N // j.val < N₁} → ℝ)
    (w : {j : Fin N // N₁ ≤ j.val} → ℤ) : Fin N → ℝ :=
  fun j ↦ if hj : j.val < N₁ then u ⟨j, hj⟩ else (w ⟨j, Nat.le_of_not_lt hj⟩ : ℝ)

private def splitCont {N : ℕ} (N₁ : ℕ) (u : {j : Fin N // j.val < N₁} → ℝ) : Fin N → ℝ :=
  fun j ↦ if hj : j.val < N₁ then u ⟨j, hj⟩ else 0

private def splitInt {N : ℕ} (N₁ : ℕ) (w : {j : Fin N // N₁ ≤ j.val} → ℤ) : Fin N → ℝ :=
  fun j ↦ if hj : N₁ ≤ j.val then (w ⟨j, hj⟩ : ℝ) else 0

private lemma splitVec_eq_add {N N₁ : ℕ} (u : {j : Fin N // j.val < N₁} → ℝ)
    (w : {j : Fin N // N₁ ≤ j.val} → ℤ) :
    splitVec N₁ u w = splitCont N₁ u + splitInt N₁ w := by
  ext j
  by_cases hj : j.val < N₁
  · simp [splitVec, splitCont, splitInt, hj, Nat.not_le_of_lt hj]
  · simp [splitVec, splitCont, splitInt, hj, Nat.le_of_not_lt hj]

private lemma splitVec_eq_self {N N₁ : ℕ} {x : Fin N → ℝ} {w : {j : Fin N // N₁ ≤ j.val} → ℤ}
    (hw : ∀ j : {j : Fin N // N₁ ≤ j.val}, x j.1 = (w j : ℝ)) :
    splitVec N₁ (fun j ↦ x j.1) w = x := by
  ext j
  by_cases hj : j.val < N₁
  · simp [splitVec, hj]
  · simp [splitVec, hj, hw ⟨j, Nat.le_of_not_lt hj⟩]

private lemma dotProduct_splitCont {N N₁ : ℕ} (c : Fin N → ℝ)
    (u : {j : Fin N // j.val < N₁} → ℝ) :
    c ⬝ᵥ splitCont N₁ u = ∑ j : {j : Fin N // j.val < N₁}, c j.1 * u j := by
  rw [dotProduct, ← Equiv.sum_comp (finSplitEquiv N N₁).symm, Fintype.sum_sum_type]
  have h1 : ∑ j : {j : Fin N // j.val < N₁},
      c ((finSplitEquiv N N₁).symm (.inl j)) *
        splitCont N₁ u ((finSplitEquiv N N₁).symm (.inl j)) =
      ∑ j : {j : Fin N // j.val < N₁}, c j.1 * u j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [finSplitEquiv, splitCont, j.2]
  have h2 : ∑ j : {j : Fin N // N₁ ≤ j.val},
      c ((finSplitEquiv N N₁).symm (.inr j)) *
        splitCont N₁ u ((finSplitEquiv N N₁).symm (.inr j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [finSplitEquiv, splitCont, Nat.not_lt_of_ge j.2]
  rw [h1, h2, add_zero]

private lemma mulVec_splitCont {K N N₁ : ℕ} (M : Matrix (Fin K) (Fin N) ℝ)
    (u : {j : Fin N // j.val < N₁} → ℝ) (i : Fin K) :
    (M *ᵥ splitCont N₁ u) i = ∑ j : {j : Fin N // j.val < N₁}, M i j.1 * u j :=
  dotProduct_splitCont (M i) u

private lemma splitVec_mem_milConstraintSet {K N N₁ : ℕ} (E : Matrix (Fin K) (Fin N) ℚ)
    (f : Fin K → ℚ) {u : {j : Fin N // j.val < N₁} → ℝ} {w : {j : Fin N // N₁ ≤ j.val} → ℤ}
    (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (hEq : E.map (Rat.cast : ℚ → ℝ) *ᵥ splitVec N₁ u w = fun i ↦ (f i : ℝ)) :
    splitVec N₁ u w ∈ milConstraintSet E f (trailingCoords N N₁) := by
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, hEq⟩
  · by_cases hlt : j.val < N₁
    · simpa [splitVec, hlt] using hu ⟨j, hlt⟩
    · have h0 : (0 : ℝ) ≤ ((w ⟨j, Nat.le_of_not_lt hlt⟩ : ℤ) : ℝ) := by
        exact_mod_cast hw ⟨j, Nat.le_of_not_lt hlt⟩
      simpa [splitVec, hlt] using h0
  · rw [mem_trailingCoords_iff] at hj
    exact ⟨w ⟨j, hj⟩, by simp [splitVec, Nat.not_lt_of_ge hj]⟩

private lemma exists_finset_intSlice_bound {K N N₁ : ℕ} {S : Set (Fin N → ℝ)}
    (hSc : IsCompact S) {E : Matrix (Fin K) (Fin N) ℚ} {f : Fin K → ℚ}
    (hS : S = milConstraintSet E f (trailingCoords N N₁)) :
    ∃ W : Finset ({j : Fin N // N₁ ≤ j.val} → ℤ),
      ∀ x ∈ S, ∃ w ∈ W, ∀ j : {j : Fin N // N₁ ≤ j.val}, x j.1 = (w j : ℝ) := by
  classical
  obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall (0 : Fin N → ℝ)
  let B : ℤ := (Nat.ceil R : ℤ)
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc 0 B, fun x hx ↦ ?_⟩
  have hx_mem := hS ▸ hx
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff] at hx_mem
  have hex : ∀ j : {j : Fin N // N₁ ≤ j.val}, ∃ z : ℤ, (z : ℝ) = x j.1 :=
    fun j ↦ hx_mem.2.1 j.1 j.2
  choose w hw using hex
  refine ⟨w, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, fun j ↦ (hw j).symm⟩
  · have h0 : (0 : ℝ) ≤ (w j : ℝ) := hw j ▸ hx_mem.1 j.1
    exact_mod_cast h0
  · have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcoord : x j.1 ≤ R :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm x j.1).trans hnorm)
    have hceil : R ≤ (B : ℝ) := by simpa [B] using Nat.le_ceil R
    exact Int.cast_le.mp ((hw j).symm ▸ hcoord.trans hceil)

private noncomputable def valueLPMatrix {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (n₁ : ℕ) :
    Matrix (Fin kX ⊕ Fin m) ({j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl j => (E i j.1 : ℝ)
    | .inl _, .inr _ => 0
    | .inr i, .inl j => P.aReal i j.1
    | .inr i, .inr (.inl i') => if i = i' then -1 else 0
    | .inr i, .inr (.inr i') => if i = i' then 1 else 0

private noncomputable def valueLPRhs₀ {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ) (n₁ : ℕ)
    (w : {j : Fin n // n₁ ≤ j.val} → ℤ) : Fin kX ⊕ Fin m → ℝ
  | .inl i => (f i : ℝ) - (E.map (Rat.cast : ℚ → ℝ) *ᵥ splitInt n₁ w) i
  | .inr i => -(P.aReal *ᵥ splitInt n₁ w) i

private noncomputable def valueLPRhsLin {m n d kX : ℕ} (P : TwoBlockMILP m n d) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin kX ⊕ Fin m → ℝ) where
  toFun z := Sum.elim 0 fun i ↦ -(P.bReal *ᵥ z) i
  map_add' z₁ z₂ := by
    ext r
    rcases r with i | i <;> simp [Matrix.mulVec_add, add_comm]
  map_smul' a z := by
    ext r
    rcases r with i | i <;> simp [Matrix.mulVec_smul]

private noncomputable def valueLPRhs {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ) (n₁ : ℕ)
    (w : {j : Fin n // n₁ ≤ j.val} → ℤ) (z : Fin d → ℝ) : Fin kX ⊕ Fin m → ℝ :=
  valueLPRhs₀ P E f n₁ w + valueLPRhsLin P z

private noncomputable def valueLPCost {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ : ℕ)
    (lam : Fin m → ℝ) (rho : ℝ) : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ :=
  Sum.elim (fun j ↦ (P.cReal + P.aRealᵀ *ᵥ lam) j.1) (fun _ ↦ rho)

private noncomputable def valueLPConst {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ : ℕ)
    (lam : Fin m → ℝ) (w : {j : Fin n // n₁ ≤ j.val} → ℤ) : ℝ :=
  (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ splitInt n₁ w

private noncomputable def sliceObj {m n d : ℕ} (P : TwoBlockMILP m n d) (z : Fin d → ℝ)
    (lam : Fin m → ℝ) (rho : ℝ) (x : Fin n → ℝ) : ℝ :=
  (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x + rho * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ z)

private def sliceX {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ : ℕ)
    (w : {j : Fin n // n₁ ≤ j.val} → ℤ) : Set (Fin n → ℝ) :=
  P.X ∩ {x | ∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (w j : ℝ)}

private noncomputable def sliceVal {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ : ℕ)
    (lam : Fin m → ℝ) (rho : ℝ) (w : {j : Fin n // n₁ ≤ j.val} → ℤ) (z : Fin d → ℝ) : ℝ :=
  sInf (sliceObj P z lam rho '' sliceX P n₁ w)

private lemma continuous_mulVec_local {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous fun x : n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const : Continuous fun _ : n → ℝ ↦ A i j).mul (continuous_apply j)

private lemma continuous_dotProduct_const_local {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous fun x : n → ℝ ↦ c ⬝ᵥ x :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)

private lemma continuous_sliceObj {m n d : ℕ} (P : TwoBlockMILP m n d) (z : Fin d → ℝ)
    (lam : Fin m → ℝ) (rho : ℝ) : Continuous (sliceObj P z lam rho) :=
  (continuous_dotProduct_const_local _).add (continuous_const.mul
    (continuous_l1Norm.comp ((continuous_mulVec_local P.aReal).add continuous_const)))

private lemma isCompact_sliceX {m n d : ℕ} (P : TwoBlockMILP m n d) (hXc : IsCompact P.X)
    (n₁ : ℕ) (w : {j : Fin n // n₁ ≤ j.val} → ℤ) : IsCompact (sliceX P n₁ w) := by
  refine hXc.inter_right ?_
  rw [show {x : Fin n → ℝ | ∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (w j : ℝ)} =
      ⋂ j : {j : Fin n // n₁ ≤ j.val}, {x : Fin n → ℝ | x j.1 = (w j : ℝ)} from
    Set.ext fun _ ↦ by simp]
  exact isClosed_iInter fun j ↦ isClosed_eq (continuous_apply j.1) continuous_const

private lemma valueLPMatrix_mulVec_sub_rhs {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ) (n₁ : ℕ)
    (w : {j : Fin n // n₁ ≤ j.val} → ℤ) (z : Fin d → ℝ)
    (u : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ) :
    let x := splitVec n₁ (fun j ↦ u (.inl j)) w
    (∀ i, (valueLPMatrix P E n₁ *ᵥ u - valueLPRhs P E f n₁ w z) (.inl i) =
      (E.map (Rat.cast : ℚ → ℝ) *ᵥ x) i - (f i : ℝ)) ∧
    (∀ i, (valueLPMatrix P E n₁ *ᵥ u - valueLPRhs P E f n₁ w z) (.inr i) =
      (P.aReal *ᵥ x + P.bReal *ᵥ z) i - (u (.inr (.inl i)) - u (.inr (.inr i)))) := by
  intro x
  have hx : x = splitCont n₁ (fun j ↦ u (.inl j)) + splitInt n₁ w := splitVec_eq_add _ _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hE : (valueLPMatrix P E n₁ *ᵥ u) (.inl i) =
        (E.map (Rat.cast : ℚ → ℝ) *ᵥ splitCont n₁ (fun j ↦ u (.inl j))) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        mulVec_splitCont (E.map (Rat.cast : ℚ → ℝ))]
      simp [valueLPMatrix]
    simp only [Pi.sub_apply, hE, valueLPRhs, valueLPRhs₀, valueLPRhsLin, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply, add_zero, hx,
      Matrix.mulVec_add]
    ring
  · have hA : (valueLPMatrix P E n₁ *ᵥ u) (.inr i) =
        (P.aReal *ᵥ splitCont n₁ (fun j ↦ u (.inl j))) i -
          u (.inr (.inl i)) + u (.inr (.inr i)) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
        mulVec_splitCont P.aReal]
      simp [valueLPMatrix, Finset.sum_ite_eq, sub_eq_add_neg, add_assoc]
    simp only [Pi.sub_apply, hA, valueLPRhs, valueLPRhs₀, valueLPRhsLin, Pi.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, hx, Matrix.mulVec_add]
    ring

private lemma valueLPCost_dotProduct_add {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ : ℕ)
    (lam : Fin m → ℝ) (rho : ℝ) (w : {j : Fin n // n₁ ≤ j.val} → ℤ)
    (u : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ) :
    valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w =
      (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ splitVec n₁ (fun j ↦ u (.inl j)) w +
        rho * ∑ i : Fin m, (u (.inr (.inl i)) + u (.inr (.inr i))) := by
  have hdot : valueLPCost P n₁ lam rho ⬝ᵥ u =
      (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ splitCont n₁ (fun j ↦ u (.inl j)) +
        rho * ∑ i : Fin m, (u (.inr (.inl i)) + u (.inr (.inr i))) := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, dotProduct_splitCont,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    simp [valueLPCost, mul_add]
  rw [hdot, valueLPConst, splitVec_eq_add, dotProduct_add]
  ring

private lemma valueLP_feasible_of_mem_sliceX {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    {n₁ : ℕ} {E : Matrix (Fin kX) (Fin n) ℚ} {f : Fin kX → ℚ}
    (hPX : P.X = milConstraintSet E f (trailingCoords n n₁))
    {w : {j : Fin n // n₁ ≤ j.val} → ℤ} {x : Fin n → ℝ} (hx : x ∈ sliceX P n₁ w)
    (lam : Fin m → ℝ) (rho : ℝ) (z : Fin d → ℝ) :
    ∃ u, LinearProgramming.IsPrimalFeasible (valueLPMatrix P E n₁) (valueLPRhs P E f n₁ w z) u ∧
      valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w = sliceObj P z lam rho x := by
  have hxMem := hPX ▸ hx.1
  rw [mem_milConstraintSet_iff] at hxMem
  let r := P.aReal *ᵥ x + P.bReal *ᵥ z
  let u : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ :=
    Sum.elim (fun j ↦ x j.1) (Sum.elim (fun i ↦ max (r i) 0) (fun i ↦ max (-r i) 0))
  have hxEq : splitVec n₁ (fun j ↦ u (.inl j)) w = x := splitVec_eq_self hx.2
  have hmaxSub : ∀ i, max (r i) 0 - max (-r i) 0 = r i := fun i ↦ by
    rcases le_total (r i) 0 with hi | hi <;> simp [hi]
  have hmaxAdd : ∀ i, max (r i) 0 + max (-r i) 0 = |r i| := fun i ↦ by
    rcases le_total (r i) 0 with hi | hi <;> simp [hi, abs_of_nonpos, abs_of_nonneg]
  obtain ⟨h1, h2⟩ := valueLPMatrix_mulVec_sub_rhs P E f n₁ w z u
  refine ⟨u, ⟨sub_eq_zero.mp (funext fun row ↦ ?_), ?_⟩, ?_⟩
  · rcases row with i | i
    · rw [h1 i, hxEq, congrFun hxMem.2.2 i, sub_self]; rfl
    · rw [h2 i, hxEq]
      change r i - (u (.inr (.inl i)) - u (.inr (.inr i))) = 0
      simp [u, hmaxSub i]
  · rintro (j | (i | i))
    · exact hxMem.1 j.1
    · exact le_max_right _ _
    · exact le_max_right _ _
  · rw [valueLPCost_dotProduct_add, hxEq, sliceObj, l1Norm_def]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ hmaxAdd i

private lemma sliceObj_le_of_valueLP_feasible {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    {n₁ : ℕ} {E : Matrix (Fin kX) (Fin n) ℚ} {f : Fin kX → ℚ}
    (hPX : P.X = milConstraintSet E f (trailingCoords n n₁))
    {w : {j : Fin n // n₁ ≤ j.val} → ℤ} (hw : ∀ j, 0 ≤ w j)
    (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) (z : Fin d → ℝ)
    {u : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ}
    (hu : LinearProgramming.IsPrimalFeasible (valueLPMatrix P E n₁) (valueLPRhs P E f n₁ w z) u) :
    let x := splitVec n₁ (fun j ↦ u (.inl j)) w
    x ∈ sliceX P n₁ w ∧
      sliceObj P z lam rho x ≤ valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w := by
  intro x
  obtain ⟨h1, h2⟩ := valueLPMatrix_mulVec_sub_rhs P E f n₁ w z u
  have hE : E.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun i ↦ (f i : ℝ) := funext fun i ↦ by
    have hi := h1 i
    rw [Pi.sub_apply, congrFun hu.mulVec_eq (.inl i), sub_self] at hi
    exact eq_of_sub_eq_zero hi.symm
  have hxMil : x ∈ milConstraintSet E f (trailingCoords n n₁) :=
    splitVec_mem_milConstraintSet E f (fun j ↦ hu.nonneg (.inl j)) hw hE
  have hxW : ∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (w j : ℝ) := fun j ↦ by
    simp [x, splitVec, Nat.not_lt_of_ge j.2]
  refine ⟨⟨hPX ▸ hxMil, hxW⟩, ?_⟩
  rw [valueLPCost_dotProduct_add, sliceObj, l1Norm_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hrho) _
  have hi := h2 i
  rw [Pi.sub_apply, congrFun hu.mulVec_eq (.inr i), sub_self] at hi
  have hres : (P.aReal *ᵥ x + P.bReal *ᵥ z) i = u (.inr (.inl i)) - u (.inr (.inr i)) :=
    eq_of_sub_eq_zero hi.symm
  rw [hres]
  calc |u (.inr (.inl i)) - u (.inr (.inr i))|
      ≤ |u (.inr (.inl i))| + |u (.inr (.inr i))| := abs_sub _ _
    _ = u (.inr (.inl i)) + u (.inr (.inr i)) := by
        rw [abs_of_nonneg (hu.nonneg (.inr (.inl i))), abs_of_nonneg (hu.nonneg (.inr (.inr i)))]

private lemma sliceVal_eq_LP_of_isPrimalOptimal {m n d kX : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) {n₁ : ℕ} {E : Matrix (Fin kX) (Fin n) ℚ} {f : Fin kX → ℚ}
    (hPX : P.X = milConstraintSet E f (trailingCoords n n₁))
    {w : {j : Fin n // n₁ ≤ j.val} → ℤ} (hw : ∀ j, 0 ≤ w j)
    (hSne : (sliceX P n₁ w).Nonempty) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho)
    (z : Fin d → ℝ) {u : {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m → ℝ}
    (hu : LinearProgramming.IsPrimalOptimal (valueLPMatrix P E n₁) (valueLPRhs P E f n₁ w z)
      (valueLPCost P n₁ lam rho) u) :
    sliceVal P n₁ lam rho w z = valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w := by
  have hcp := isCompact_sliceX P hXc n₁ w
  obtain ⟨xMin, hxMin, hmin, _⟩ :=
    hcp.exists_sInf_image_eq_and_le hSne (continuous_sliceObj P z lam rho).continuousOn
  change sliceVal P n₁ lam rho w z = sliceObj P z lam rho xMin at hmin
  obtain ⟨uMin, huMinFeas, huMinEq⟩ :=
    valueLP_feasible_of_mem_sliceX P hPX hxMin lam rho z
  have hle₁ : valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w ≤
      sliceVal P n₁ lam rho w z := by
    have hopt := hu.le_dotProduct huMinFeas
    linarith [hmin, huMinEq]
  obtain ⟨hxMem, hObjLe⟩ :=
    sliceObj_le_of_valueLP_feasible P hPX hw lam hrho z hu.isPrimalFeasible
  have hle₂ : sliceVal P n₁ lam rho w z ≤
      valueLPCost P n₁ lam rho ⬝ᵥ u + valueLPConst P n₁ lam w :=
    (csInf_le (hcp.bddBelow_image (continuous_sliceObj P z lam rho).continuousOn)
      ⟨_, hxMem, rfl⟩).trans hObjLe
  exact le_antisymm hle₂ hle₁

end SliceLP

/-! ### 3. Piecewise Linearity of `valueFun` and `penaltyValueFun` -/

namespace TwoBlockMILP

private lemma valueFun_eq_const_of_rho_zero {m n d : ℕ} (P : TwoBlockMILP m n d)
    (lam : Fin m → ℝ) (z : Fin d → ℝ) :
    P.valueFun z lam 0 = P.valueFun 0 lam 0 := by
  simp [valueFun_def]

/-- Under `P.IsAssumption21`, for every `lam : Fin m → ℝ` and `rho ≥ 0`, the second-stage value
function `z ↦ P.valueFun z lam rho` is piecewise affine on `Set.univ`. -/
theorem isPiecewiseAffineOn_valueFun {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    IsPiecewiseAffineOn (fun z ↦ P.valueFun z lam rho) Set.univ := by
  classical
  rcases hrho.eq_or_lt with rfl | hrhoPos
  · refine (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ (Fin d → ℝ) (P.valueFun 0 lam 0)) Set.univ).congr
      fun z _ ↦ ?_
    exact P.valueFun_eq_const_of_rho_zero lam z
  obtain ⟨n₁, kX, E, f, _, hPX⟩ := isMILRepresentable_iff.mp hA.mil_X
  obtain ⟨W, hW⟩ := exists_finset_intSlice_bound hA.compact_X hPX
  let Wne := W.filter fun w ↦ (sliceX P n₁ w).Nonempty
  have hWne : Wne.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := P.nonempty_X hA
    obtain ⟨w₀, hw₀, hxw₀⟩ := hW x₀ hx₀
    exact ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, ⟨x₀, hx₀, hxw₀⟩⟩⟩
  have hwNonneg : ∀ w ∈ Wne, ∀ j : {j : Fin n // n₁ ≤ j.val}, 0 ≤ w j := by
    intro w hw j
    obtain ⟨x₀, hx₀, hxw₀⟩ := (Finset.mem_filter.mp hw).2
    have hxMil := hPX ▸ hx₀
    rw [mem_milConstraintSet_iff] at hxMil
    have h0 : (0 : ℝ) ≤ (w j : ℝ) := hxw₀ j ▸ hxMil.1 j.1
    exact_mod_cast h0
  have hValEq : ∀ z : Fin d → ℝ,
      P.valueFun z lam rho = Wne.inf' hWne (fun w ↦ sliceVal P n₁ lam rho w z) := by
    intro z
    refine le_antisymm (Finset.le_inf' hWne _ fun w hw ↦ ?_) ?_
    · obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hw).2
      have hsub : sliceX P n₁ w ⊆ P.X := fun _ hx ↦ hx.1
      have hneImg : (sliceObj P z lam rho '' sliceX P n₁ w).Nonempty := ⟨_, ⟨x₀, hx₀, rfl⟩⟩
      have hbddX : BddBelow (sliceObj P z lam rho '' P.X) :=
        hA.compact_X.bddBelow_image (continuous_sliceObj P z lam rho).continuousOn
      exact csInf_le_csInf hbddX hneImg (Set.image_mono hsub)
    · obtain ⟨xMin, hxMin, hmin⟩ := P.valueFun_attained (P.nonempty_X hA) hA.compact_X z lam rho
      obtain ⟨w, hw, hxw⟩ := hW xMin hxMin
      have hwMem : w ∈ Wne := Finset.mem_filter.mpr ⟨hw, ⟨xMin, hxMin, hxw⟩⟩
      have hcp := isCompact_sliceX P hA.compact_X n₁ w
      have hle : sliceVal P n₁ lam rho w z ≤ sliceObj P z lam rho xMin :=
        csInf_le (hcp.bddBelow_image (continuous_sliceObj P z lam rho).continuousOn)
          ⟨xMin, ⟨hxMin, hxw⟩, rfl⟩
      exact (Finset.inf'_le (fun w' ↦ sliceVal P n₁ lam rho w' z) hwMem).trans (hle.trans_eq hmin)
  let M := valueLPMatrix P E n₁
  let cLP := valueLPCost P n₁ lam rho
  let J := {j : Fin n // j.val < n₁} ⊕ Fin m ⊕ Fin m
  let R := Fin kX ⊕ Fin m
  let SType := {S : Finset J //
    LinearIndependent ℝ (fun j : S ↦ fun r : R ↦ M r j.1) ∧ (dualFace M cLP S).Nonempty}
  let WType := {w : {j : Fin n // n₁ ≤ j.val} → ℤ // w ∈ Wne}
  have hS_leftInv : ∀ S : SType,
      ∃ L : (R → ℝ) →ₗ[ℝ] (S.1 → ℝ), L ∘ₗ (subColMatrix M S.1).mulVecLin = LinearMap.id :=
    fun S ↦ LinearMap.exists_leftInverse_of_injective _ (ker_subColMatrix_eq_bot S.2.1)
  choose L_S hL_S using hS_leftInv
  choose y_S hy_S using fun S : SType ↦ S.2.2
  let cell : WType → SType → Set (Fin d → ℝ) := fun w S ↦
    {z | valueLPRhs₀ P E f n₁ w.1 + valueLPRhsLin P z ∈
        LinearMap.range (subColMatrix M S.1).mulVecLin ∧
      ∀ j : S.1, 0 ≤ L_S S (valueLPRhs₀ P E f n₁ w.1 + valueLPRhsLin P z) j}
  let affPiece : WType → SType → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun w S ↦
    mkContAff
      { toFun := fun z ↦ y_S S ⬝ᵥ valueLPRhsLin P z
        map_add' := fun z₁ z₂ ↦ by rw [map_add, dotProduct_add]
        map_smul' := fun a z ↦ by simp [dotProduct_smul] }
      (y_S S ⬝ᵥ valueLPRhs₀ P E f n₁ w.1 + valueLPConst P n₁ lam w.1)
  have hAffEval : ∀ w : WType, ∀ S : SType, ∀ z : Fin d → ℝ,
      affPiece w S z = valueLPRhs P E f n₁ w.1 z ⬝ᵥ y_S S + valueLPConst P n₁ lam w.1 := by
    intro w S z
    simp only [affPiece, mkContAff_apply, LinearMap.coe_mk, AddHom.coe_mk, valueLPRhs,
      add_dotProduct, dotProduct_comm (valueLPRhs₀ P E f n₁ w.1) (y_S S),
      dotProduct_comm (valueLPRhsLin P z) (y_S S)]
    ring
  have hCellPoly : ∀ w : WType, ∀ S : SType, IsConvexPolyhedron (cell w S) := fun w S ↦
    isConvexPolyhedron_affine_preimage_cell (L_S S) (valueLPRhs₀ P E f n₁ w.1) (valueLPRhsLin P)
  have hSliceEq : ∀ w : WType, ∀ S : SType, ∀ z ∈ cell w S,
      sliceVal P n₁ lam rho w.1 z = affPiece w S z := by
    intro w S z hz
    have hSne : (sliceX P n₁ w.1).Nonempty := (Finset.mem_filter.mp w.2).2
    obtain ⟨u, huOpt, huVal⟩ :=
      isPrimalOptimal_of_leftInverse_mem_cell (hL_S S) (hy_S S) hz.1 hz.2
    rw [sliceVal_eq_LP_of_isPrimalOptimal P hA.compact_X hPX (hwNonneg w.1 w.2) hSne lam
      hrhoPos.le z huOpt, huVal, hAffEval]
    rfl
  have hCellCover : ∀ w : WType, ∀ z : Fin d → ℝ, ∃ S : SType, z ∈ cell w S := by
    intro w z
    have hSne : (sliceX P n₁ w.1).Nonempty := (Finset.mem_filter.mp w.2).2
    obtain ⟨x₀, hx₀⟩ := hSne
    obtain ⟨u₀, hu₀, _⟩ := valueLP_feasible_of_mem_sliceX P hPX hx₀ lam rho z
    have hbdd : BddBelow ((cLP ⬝ᵥ ·) ''
        {u | LinearProgramming.IsPrimalFeasible M (valueLPRhs P E f n₁ w.1 z) u}) := by
      refine ⟨sliceVal P n₁ lam rho w.1 z - valueLPConst P n₁ lam w.1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨hxMem, hle⟩ :=
        sliceObj_le_of_valueLP_feasible P hPX (hwNonneg w.1 w.2) lam hrhoPos.le z hu
      have hcp := isCompact_sliceX P hA.compact_X n₁ w.1
      have hsInf : sliceVal P n₁ lam rho w.1 z ≤ sliceObj P z lam rho _ :=
        csInf_le (hcp.bddBelow_image (continuous_sliceObj P z lam rho).continuousOn)
          ⟨_, hxMem, rfl⟩
      linarith
    obtain ⟨u, y, S, huOpt, huSupp, hli, hyFace⟩ :=
      exists_minimal_support_primalOptimal_dualFace ⟨u₀, hu₀⟩ hbdd
    let S' : SType := ⟨S, hli, ⟨y, hyFace⟩⟩
    have hM : (subColMatrix M S).mulVecLin (fun k : S ↦ u k.1) =
        valueLPRhs₀ P E f n₁ w.1 + valueLPRhsLin P z :=
      (subColMatrix_mulVecLin_eq_mulVec M S u fun j hj ↦ not_not.mp fun hne ↦
        hj ((huSupp j).mp hne)).trans huOpt.isPrimalFeasible.mulVec_eq
    refine ⟨S', ⟨fun k ↦ u k.1, hM⟩, fun j ↦ ?_⟩
    have hLv : L_S S' (valueLPRhs₀ P E f n₁ w.1 + valueLPRhsLin P z) = fun k : S ↦ u k.1 := by
      rw [← hM]
      exact LinearMap.congr_fun (hL_S S') (fun k : S ↦ u k.1)
    change 0 ≤ L_S S' (valueLPRhs₀ P E f n₁ w.1 + valueLPRhsLin P z) j
    rw [hLv]
    exact huOpt.isPrimalFeasible.nonneg j.1
  let ι := (WType → SType) × WType
  let C : ι → Set (Fin d → ℝ) := fun p ↦
    (⋂ w : WType, cell w (p.1 w)) ∩
      {z | ∀ w : WType, affPiece p.2 (p.1 p.2) z ≤ affPiece w (p.1 w) z}
  let A : ι → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) := fun p ↦ affPiece p.2 (p.1 p.2)
  refine isPiecewiseAffineOn_of_finite (C := C) (A := A) (fun p ↦ ?_) (fun z _ ↦ ?_)
    (fun p z ⟨_, hz⟩ ↦ ?_)
  · refine (isConvexPolyhedron_iInter fun w ↦ hCellPoly w (p.1 w)).inter ?_
    have hset : {z : Fin d → ℝ | ∀ w : WType, affPiece p.2 (p.1 p.2) z ≤ affPiece w (p.1 w) z} =
        {z : Fin d → ℝ | ∀ w : WType, (affPiece p.2 (p.1 p.2) - affPiece w (p.1 w)) z ≤ 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, ContinuousAffineMap.sub_apply, sub_nonpos]
    rw [hset]
    exact isConvexPolyhedron_setOf_forall _
  · choose σ hσ using fun w : WType ↦ hCellCover w z
    have hWType : Nonempty WType := ⟨⟨hWne.choose, hWne.choose_spec⟩⟩
    obtain ⟨w₀, _, hw₀⟩ :=
      Finset.univ.exists_min_image (fun w : WType ↦ affPiece w (σ w) z) Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨(σ, w₀), Set.mem_iInter.mpr hσ, fun w ↦ hw₀ w (Finset.mem_univ w)⟩
  · rw [hValEq z]
    refine le_antisymm ?_ (Finset.le_inf' hWne _ fun w hw ↦ ?_)
    · exact (Finset.inf'_le (fun w' ↦ sliceVal P n₁ lam rho w' z) p.2.2).trans_eq
        (hSliceEq p.2 (p.1 p.2) z (Set.mem_iInter.mp hz.1 p.2))
    · let w' : WType := ⟨w, hw⟩
      exact (hz.2 w').trans_eq (hSliceEq w' (p.1 w') z (Set.mem_iInter.mp hz.1 w')).symm

/-- Under `P.IsAssumption21`, for every `lam : Fin m → ℝ` and `rho ≥ 0`, the second-stage value
function `z ↦ P.valueFun z lam rho` is piecewise linear on `Set.univ`. -/
theorem isPLOn_valueFun {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    IsPLOn (fun z ↦ P.valueFun z lam rho) Set.univ :=
  (P.isPiecewiseAffineOn_valueFun hA lam hrho).isPLOn

/-- Under `P.IsAssumption21`, for every `rho ≥ 0`, the penalty value function
`P.penaltyValueFun rho` is piecewise affine on `Set.univ`. -/
theorem isPiecewiseAffineOn_penaltyValueFun {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {rho : ℝ} (hrho : 0 ≤ rho) :
    IsPiecewiseAffineOn (P.penaltyValueFun rho) Set.univ :=
  (P.isPiecewiseAffineOn_valueFun hA 0 hrho).congr fun z _ ↦ P.penaltyValueFun_apply rho z

/-- Under `P.IsAssumption21`, for every `rho ≥ 0`, the penalty value function
`P.penaltyValueFun rho` is piecewise linear on `Set.univ`. -/
theorem isPLOn_penaltyValueFun {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    IsPLOn (P.penaltyValueFun rho) Set.univ :=
  (P.isPiecewiseAffineOn_penaltyValueFun hA hrho).isPLOn

/-! ### 4. Dual-Update Cut-Reuse Validity -/

private lemma continuous_l1Norm_aReal_mulVec {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun x : Fin n → ℝ ↦ l1Norm (P.aReal *ᵥ x) :=
  continuous_l1Norm.comp (continuous_mulVec_local P.aReal)

/-- Dual-update shift lower bound on `P.valueFun` using any uniform upper bound `B_A` on
`l1Norm (P.aReal *ᵥ x)` over `P.X`. -/
theorem valueFun_le_of_dual_update_of_bound {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (lam lamPlus : Fin m → ℝ)
    {rho rhoPlus B_A : ℝ} (hle : rho ≤ rhoPlus)
    (hBA : ∀ x ∈ P.X, l1Norm (P.aReal *ᵥ x) ≤ B_A) (zBar : Fin d → ℝ) :
    P.valueFun zBar lam rho - ‖lamPlus - lam‖ * B_A ≤ P.valueFun zBar lamPlus rhoPlus := by
  obtain ⟨x, hx, hat⟩ := P.valueFun_attained hX hXc zBar lamPlus rhoPlus
  have hleMem := P.valueFun_le_of_mem hXc hx zBar lam rho
  have hrhoTerm : (rho - rhoPlus) * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ zBar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (l1Norm_nonneg _)
  have hlamTerm : (P.aRealᵀ *ᵥ (lam - lamPlus)) ⬝ᵥ x ≤ ‖lamPlus - lam‖ * B_A := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    calc (lam - lamPlus) ⬝ᵥ (P.aReal *ᵥ x)
        ≤ |(lam - lamPlus) ⬝ᵥ (P.aReal *ᵥ x)| := le_abs_self _
      _ ≤ ‖lam - lamPlus‖ * l1Norm (P.aReal *ᵥ x) := abs_dotProduct_le_norm_mul_l1Norm _ _
      _ = ‖lamPlus - lam‖ * l1Norm (P.aReal *ᵥ x) := by rw [norm_sub_rev]
      _ ≤ ‖lamPlus - lam‖ * B_A := mul_le_mul_of_nonneg_left (hBA x hx) (norm_nonneg _)
  have hdiff : P.valueFun zBar lam rho - P.valueFun zBar lamPlus rhoPlus ≤
      (P.aRealᵀ *ᵥ (lam - lamPlus)) ⬝ᵥ x +
        (rho - rhoPlus) * l1Norm (P.aReal *ᵥ x + P.bReal *ᵥ zBar) := by
    have hlin : (P.cReal + P.aRealᵀ *ᵥ lam) ⬝ᵥ x - (P.cReal + P.aRealᵀ *ᵥ lamPlus) ⬝ᵥ x =
        (P.aRealᵀ *ᵥ (lam - lamPlus)) ⬝ᵥ x := by
      rw [← sub_dotProduct, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    linarith
  linarith

/-- Dual-update shift lower bound on `P.valueFun` in terms of `sSup {‖A x‖₁ | x ∈ X}`. -/
theorem valueFun_le_of_dual_update {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (lam lamPlus : Fin m → ℝ)
    {rho rhoPlus : ℝ} (hle : rho ≤ rhoPlus) (zBar : Fin d → ℝ) :
    P.valueFun zBar lam rho - ‖lamPlus - lam‖ * sSup ((fun x ↦ l1Norm (P.aReal *ᵥ x)) '' P.X) ≤
      P.valueFun zBar lamPlus rhoPlus := by
  have hBdd : BddAbove ((fun x ↦ l1Norm (P.aReal *ᵥ x)) '' P.X) :=
    (hXc.image P.continuous_l1Norm_aReal_mulVec).bddAbove
  exact P.valueFun_le_of_dual_update_of_bound hX hXc lam lamPlus hle
    (fun x hx ↦ le_csSup hBdd ⟨x, hx, rfl⟩) zBar

/-- Cut-reuse validity bound under dual updates (`(lam, rho)` updated to `(lamPlus, rhoPlus)` with
`rho ≤ rhoPlus` and `0 ≤ rhoPlus`) for any uniform bound `B_A` on `l1Norm (P.aReal *ᵥ x)` over
`P.X`. -/
theorem valueFun_cut_reuse_le_of_bound {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (lam lamPlus : Fin m → ℝ)
    {rho rhoPlus B_A : ℝ} (hle : rho ≤ rhoPlus) (hrhoPlus : 0 ≤ rhoPlus)
    (hBA : ∀ x ∈ P.X, l1Norm (P.aReal *ᵥ x) ≤ B_A) (zBar z : Fin d → ℝ) :
    P.valueFun zBar lam rho - ‖lamPlus - lam‖ * B_A -
        rhoPlus * matrixL1OpNorm P.bReal * l1Norm (z - zBar) ≤
      P.valueFun z lamPlus rhoPlus := by
  have h1 := P.valueFun_le_of_dual_update_of_bound hX hXc lam lamPlus hle hBA zBar
  have h2 := (abs_sub_le_iff.mp (P.valueFun_lipschitz hX hXc z zBar lamPlus hrhoPlus)).2
  linarith

/-- Cut-reuse validity bound under dual updates (`(lam, rho)` updated to `(lamPlus, rhoPlus)` with
`rho ≤ rhoPlus` and `0 ≤ rhoPlus`) using `sSup ((fun x ↦ l1Norm (P.aReal *ᵥ x)) '' P.X)`. -/
theorem valueFun_cut_reuse_le {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hX : P.X.Nonempty) (hXc : IsCompact P.X) (lam lamPlus : Fin m → ℝ)
    {rho rhoPlus : ℝ} (hle : rho ≤ rhoPlus) (hrhoPlus : 0 ≤ rhoPlus) (zBar z : Fin d → ℝ) :
    P.valueFun zBar lam rho - ‖lamPlus - lam‖ * sSup ((fun x ↦ l1Norm (P.aReal *ᵥ x)) '' P.X) -
        rhoPlus * matrixL1OpNorm P.bReal * l1Norm (z - zBar) ≤
      P.valueFun z lamPlus rhoPlus := by
  have hBdd : BddAbove ((fun x ↦ l1Norm (P.aReal *ᵥ x)) '' P.X) :=
    (hXc.image P.continuous_l1Norm_aReal_mulVec).bddAbove
  exact P.valueFun_cut_reuse_le_of_bound hX hXc lam lamPlus hle hrhoPlus
    (fun x hx ↦ le_csSup hBdd ⟨x, hx, rfl⟩) zBar z

end TwoBlockMILP

end Papers.arxiv_2102_11980
