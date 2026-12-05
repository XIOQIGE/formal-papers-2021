module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2111_02471.StageCollapse

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Flow-Up Basis Construction and Direct-Sum Decomposition of Spline Modules

Formalizes rank-`1` generation of the complete collapse stage kernels, preimage minimal flow-up
bases, the direct-sum decomposition `S_G ≃ₗ[ℤ] ⨁ k, K_k`, and the star-LCM formula for minimal
leading terms (Section 4 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on
Arbitrary Graphs*, `arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.span_collapseStageGen_eq_top`,
  `Papers.arxiv_2111_02471.collapseStageKerBasis`,
  `Papers.arxiv_2111_02471.collapseStageKer_nonempty_basis`,
  `Papers.arxiv_2111_02471.collapseStageKer_free_and_finrank`: rank-`1` freeness and canonical
  basis generation of `collapseStageKer`.
* `Papers.arxiv_2111_02471.collapseStageGen_isMinimalFlowUp`,
  `Papers.arxiv_2111_02471.exists_completeCollapse_preimages`,
  `Papers.arxiv_2111_02471.completeCollapse_preimage_flowUpBasis`,
  `Papers.arxiv_2111_02471.completeCollapse_directSum_equiv`,
  `Papers.arxiv_2111_02471.leadingTerm_eq_stLcm_of_isMinimalFlowUp`: preimage minimal flow-up
  bases, direct-sum decomposition `S_G ≃ₗ[ℤ] ⨁ k, K_k`, and star-LCM formula for minimal
  leading terms.

## Source correspondence

Anchored strictly to `journal.tex` (Section 4, lines 531–555):

* Theorem `\label{thm:completecollapse}` (lines 531–553): `completeCollapse_directSum_equiv`,
  `collapseStageKer_free_and_finrank`, `collapseStageKer_nonempty_basis`,
  `span_collapseStageGen_eq_top`, `exists_completeCollapse_preimages`,
  `completeCollapse_preimage_flowUpBasis`, `leadingTerm_eq_stLcm_of_isMinimalFlowUp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2 DirectSum
open Graph

section BasisConstruction

variable {α β : Type*}

/-- `collapseStageGen G A v k` spans the entire `k`-th stage kernel
`collapseStageKer G A v k`. -/
theorem span_collapseStageGen_eq_top (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    Submodule.span ℤ {collapseStageGen G A v k} = (⊤ : Submodule ℤ (collapseStageKer G A v k)) := by
  rw [Submodule.eq_top_iff']
  intro g
  have hS : (collapseStageGraph G A v k).Simple := collapseStageGraph_simple G A v k
  have hL : (collapseStageGraph G A v k).Loopless := hS.toLoopless
  have hE : Finite E(collapseStageGraph G A v k) := collapseStageGraph_finite_edgeSet G A v k
  let xk : V(collapseStageGraph G A v k) :=
    ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩
  have hker_ne : ∀ x : V(collapseStageGraph G A v k), x.1 ≠ (v k).1 → g.1.1 x = 0 :=
    fun _ hx ↦ eq_zero_of_mem_collapseStageKer_ne G A v k g.2 hx
  have hinc_dvd : ∀ e, (collapseStageGraph G A v k).Inc e (v k).1 →
      collapseStageWeight G A v k e ∣ (g.1.1 xk).natAbs := by
    intro e he
    obtain ⟨y, hy⟩ := he
    have hy_ne : y ≠ (v k).1 := hy.ne.symm
    have hmod := g.1.2 hy
    rw [hker_ne ⟨y, hy.right_mem⟩ hy_ne] at hmod
    exact Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp hmod)
  have hlcm_dvd : stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 ∣
      (g.1.1 xk).natAbs :=
    (stLcm_dvd_iff (collapseStageWeight G A v k)).mpr hinc_dvd
  obtain ⟨c, hc⟩ := Int.natCast_dvd.mpr hlcm_dvd
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  ext x
  by_cases hx : x.1 = (v k).1
  · have hx_eq : x = xk := Subtype.ext hx
    rw [hx_eq]
    change c * (collapseStageGen G A v k).1.1 xk = g.1.1 xk
    rw [collapseStageGen_apply_self G A v k, mul_comm, ← hc]
  · change c * (collapseStageGen G A v k).1.1 x = g.1.1 x
    rw [collapseStageGen_apply_ne G A v k hx, mul_zero, hker_ne x hx]

/-- Under positive edge weights, the canonical `1`-element `ℤ`-module basis of
`collapseStageKer G A v k` formed by `collapseStageGen G A v k`. -/
noncomputable def collapseStageKerBasis (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A)
    {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    Module.Basis (Fin 1) ℤ (collapseStageKer G A v k) :=
  Module.Basis.mk (v := fun _ ↦ collapseStageGen G A v k)
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have h0 := congrArg (fun g : collapseStageKer G A v k ↦
        g.1.1 ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩) hc
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, SetLike.val_smul,
        Submodule.coe_zero, Pi.zero_apply, Pi.smul_apply, Int.zsmul_eq_mul,
        collapseStageGen_apply_self] at h0
      have hpos : 0 < stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 :=
        stLcm_pos (collapseStage_isPosWeight G hA v k) (v k).1
      have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right (by omega)
      rwa [Fin.eq_zero i])
    (by
      have hrange : Set.range (fun _ : Fin 1 ↦ collapseStageGen G A v k) =
          {collapseStageGen G A v k} := by
        ext x
        simp
      rw [hrange, span_collapseStageGen_eq_top G A v k])

/-- Under positive edge weights, `collapseStageKer G A v k` has a `1`-element `ℤ`-basis. -/
theorem collapseStageKer_nonempty_basis (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A)
    {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    Nonempty (Module.Basis (Fin 1) ℤ (collapseStageKer G A v k)) :=
  ⟨collapseStageKerBasis G hA v k⟩

/-- Under positive edge weights, `collapseStageKer G A v k` is a free `ℤ`-module of rank `1`. -/
theorem collapseStageKer_free_and_finrank (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A)
    {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    Module.Free ℤ (collapseStageKer G A v k) ∧
      Module.finrank ℤ (collapseStageKer G A v k) = 1 := by
  let b := collapseStageKerBasis G hA v k
  exact ⟨Module.Free.of_basis b, by simpa using Module.finrank_eq_card_basis b⟩

/-- Under positive edge weights, `(collapseStageGen G A v k).1` is minimal in the `k`-th flow-up
class of `collapseStageGraph G A v k` relative to `prefixOrdering G A v _`. -/
theorem collapseStageGen_isMinimalFlowUp (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A)
    {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    IsMinimalFlowUp (collapseStageGraph G A v k) (collapseStageWeight G A v k)
      (prefixOrdering G A v (Nat.succ_le_of_lt k.isLt))
      ⟨k.1, Nat.lt_succ_self k.1⟩ (collapseStageGen G A v k).1 := by
  let hr : k.1 + 1 ≤ n := Nat.succ_le_of_lt k.isLt
  let k' : Fin (k.1 + 1) := ⟨k.1, Nat.lt_succ_self k.1⟩
  let v' : Fin (k.1 + 1) ≃ V(collapseStageGraph G A v k) := prefixOrdering G A v hr
  change IsMinimalFlowUp (collapseStageGraph G A v k) (collapseStageWeight G A v k) v' k'
    (collapseStageGen G A v k).1
  have hpos_nat : 0 < stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 :=
    stLcm_pos (collapseStage_isPosWeight G hA v k) (v k).1
  have hlead_eq : leadingTerm v' k' (collapseStageGen G A v k).1 =
      (stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 : ℤ) := by
    rw [leadingTerm_apply]
    have hv' : v' k' =
        ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩ :=
      Subtype.ext (prefixOrdering_apply_val G A v hr k')
    rw [hv', collapseStageGen_apply_self G A v k]
  have hpos : 0 < leadingTerm v' k' (collapseStageGen G A v k).1 := by
    rw [hlead_eq]
    exact Int.natCast_pos.mpr hpos_nat
  have hmem : (collapseStageGen G A v k).1 ∈
      flowUpClass (collapseStageGraph G A v k) (collapseStageWeight G A v k) v' (k' : ℕ) := by
    rw [mem_flowUpClass_lt_iff k'.isLt]
    refine ⟨fun j hj ↦ ?_, by simpa [leadingTerm_apply] using hpos.ne'⟩
    have hj_n : (j : ℕ) < k.1 := hj
    have hmem_ker := (mem_collapseStageKer_iff G A v k (collapseStageGen G A v k).1).mp
      (collapseStageGen G A v k).2 ⟨j.1, lt_trans hj_n k.isLt⟩ hj_n
    have hj_eq : v' j = ⟨(v ⟨j.1, lt_trans hj_n k.isLt⟩).1,
        (mem_vertexSet_collapseStageGraph_iff G A v k _).mpr hj_n.le⟩ :=
      Subtype.ext (prefixOrdering_apply_val G A v hr j)
    rwa [hj_eq]
  rw [isMinimalFlowUp_iff]
  refine ⟨hmem, hpos, fun F hF ↦ ?_⟩
  rw [mem_flowUpClass_lt_iff k'.isLt] at hF
  have hF_ker : F ∈ collapseStageKer G A v k := by
    rw [mem_collapseStageKer_iff]
    intro j hj
    have hj_eq : ⟨(v j).1, (mem_vertexSet_collapseStageGraph_iff G A v k j).mpr hj.le⟩ =
        v' ⟨j.1, Nat.lt_succ_of_lt hj⟩ :=
      Subtype.ext (prefixOrdering_apply_val G A v hr ⟨j.1, Nat.lt_succ_of_lt hj⟩).symm
    rw [hj_eq]
    exact hF.1 ⟨j.1, Nat.lt_succ_of_lt hj⟩ hj
  have hF_span : (⟨F, hF_ker⟩ : collapseStageKer G A v k) ∈
      Submodule.span ℤ {collapseStageGen G A v k} := by
    rw [span_collapseStageGen_eq_top G A v k]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hF_span
  have hF_eq : F = c • (collapseStageGen G A v k).1 := by
    have := congrArg Subtype.val hc
    simpa using this.symm
  have hlead_F : leadingTerm v' k' F = c * leadingTerm v' k' (collapseStageGen G A v k).1 := by
    rw [hF_eq, leadingTerm_smul]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at hlead_F
    exact hF.2 (by simpa [leadingTerm_apply] using hlead_F)
  have hc_abs : 1 ≤ |c| := Int.one_le_abs hc_ne
  calc
    leadingTerm v' k' (collapseStageGen G A v k).1
      = 1 * leadingTerm v' k' (collapseStageGen G A v k).1 := (one_mul _).symm
    _ ≤ |c| * leadingTerm v' k' (collapseStageGen G A v k).1 :=
      Int.mul_le_mul_of_nonneg_right hc_abs hpos.le
    _ = |c| * |leadingTerm v' k' (collapseStageGen G A v k).1| := by rw [abs_of_pos hpos]
    _ = |c * leadingTerm v' k' (collapseStageGen G A v k).1| := by
      simp only [Int.abs_eq_natAbs, Int.natAbs_mul, Nat.cast_mul]
    _ = |leadingTerm v' k' F| := by rw [hlead_F]

/-- Every simple finite-vertex graph admits a preimage family `M : Fin n → splineSubmodule G A`
lifting the stage generators `collapseStageGen G A v k` along `collapseVertexListRestrict`. -/
theorem exists_completeCollapse_preimages (G : Graph α β) [G.Simple] (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) :
    ∃ M : Fin n → splineSubmodule G A,
      ∀ k : Fin n,
        @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v (k.1 + 1)) (M k) = (collapseStageGen G A v k).1 := by
  have hsurj : ∀ k : Fin n, ∃ m : splineSubmodule G A,
      @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v (k.1 + 1)) m = (collapseStageGen G A v k).1 := fun k ↦
    @collapseVertexListRestrict_surjective_of_simple _ _ G _ (Finite.of_equiv _ v) A
      (reverseTailVertexList v (k.1 + 1)) (collapseStageGen G A v k).1
  choose M hM using hsurj
  exact ⟨M, hM⟩

/-- Any family `M : Fin n → splineSubmodule G A` lifting the canonical stage generators
`collapseStageGen G A v k` consists of minimal elements in the respective flow-up classes and
therefore yields a `ℤ`-module basis for `splineSubmodule G A`. -/
theorem completeCollapse_preimage_flowUpBasis (G : Graph α β) [G.Simple] {A : β → ℕ}
    (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G)) (M : Fin n → splineSubmodule G A)
    (hM : ∀ k : Fin n,
      @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v (k.1 + 1)) (M k) = (collapseStageGen G A v k).1) :
    (∀ k : Fin n, IsMinimalFlowUp G A v k (M k)) ∧
      ∃ b : Module.Basis (Fin n) ℤ (splineSubmodule G A), ∀ k : Fin n, b k = M k := by
  have hmin : ∀ k : Fin n, IsMinimalFlowUp G A v k (M k) := by
    intro k
    have hr : k.1 + 1 ≤ n := Nat.succ_le_of_lt k.isLt
    let k' : Fin (k.1 + 1) := ⟨k.1, Nat.lt_succ_self k.1⟩
    have hgen_min := collapseStageGen_isMinimalFlowUp G hA v k
    have hMk_mem : M k ∈ flowUpClass G A v (k' : ℕ) := by
      refine (mem_flowUpClass_collapseVertexListRestrict_iff G A v hr k'.isLt (M k)).mp ?_
      rw [hM k]
      exact hgen_min.1
    have hMk_min' :
      IsMinimalFlowUp (collapseStageGraph G A v k) (collapseStageWeight G A v k)
        (prefixOrdering G A v hr) k'
        (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
          (reverseTailVertexList v (k.1 + 1)) (M k)) := by
      rw [hM k]
      exact hgen_min
    have hres := (isMinimalFlowUp_collapseVertexListRestrict_iff G A v hr k' hMk_mem).mpr hMk_min'
    simpa [Fin.castLE] using hres
  exact ⟨hmin, flowUpBasisOfMinimal G A v M hmin, flowUpBasisOfMinimal_apply G A v M hmin⟩

/-- Every minimal element `B` in the `k`-th flow-up class of `(G, A)` has leading term `1` when
`k.1 = 0`, and the stage star-LCM `stLcm (collapseStageGraph G A v k)
(collapseStageWeight G A v k) (v k).1` otherwise (in fact at all `k`, as this star-LCM equals `1`
for `k.1 = 0`). -/
theorem leadingTerm_eq_stLcm_of_isMinimalFlowUp (G : Graph α β) [G.Simple] {A : β → ℕ}
    (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G)) {k : Fin n}
    {B : splineSubmodule G A} (hB : IsMinimalFlowUp G A v k B) :
    leadingTerm v k B =
      if k.1 = 0 then 1
      else (stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 : ℤ) := by
  obtain ⟨M, hM⟩ := exists_completeCollapse_preimages G A v
  obtain ⟨hM_min, -⟩ := completeCollapse_preimage_flowUpBasis G hA v M hM
  have heq := hB.leadingTerm_eq (hM_min k)
  have hr : k.1 + 1 ≤ n := Nat.succ_le_of_lt k.isLt
  let k' : Fin (k.1 + 1) := ⟨k.1, Nat.lt_succ_self k.1⟩
  let v' : Fin (k.1 + 1) ≃ V(collapseStageGraph G A v k) := prefixOrdering G A v hr
  have hcast : Fin.castLE hr k' = k := Fin.ext rfl
  have hMk_lead : leadingTerm v k (M k) =
      (stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 : ℤ) := by
    have hlt_eq : leadingTerm v k (M k) = leadingTerm v (Fin.castLE hr k') (M k) := by
      rw [hcast]
    rw [hlt_eq, ← leadingTerm_collapseVertexListRestrict G A v hr k' (M k), hM k]
    change leadingTerm v' k' (collapseStageGen G A v k).1 = _
    rw [leadingTerm_apply]
    have hv' : v' k' =
        ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩ :=
      Subtype.ext (prefixOrdering_apply_val G A v hr k')
    rw [hv', collapseStageGen_apply_self G A v k]
  rw [heq, hMk_lead]
  split_ifs with hk0
  · rw [collapseStageGraph_zero_stLcm_eq_one G A v hk0]
    rfl
  · rfl

private noncomputable def piSnocEquiv {R : Type*} [Semiring R] {r : ℕ}
    (M : Fin (r + 1) → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (((k : Fin r) → M k.castSucc) × M (Fin.last r)) ≃ₗ[R] ((k : Fin (r + 1)) → M k) where
  toFun p k := Fin.lastCases p.2 p.1 k
  invFun f := (fun k ↦ f k.castSucc, f (Fin.last r))
  left_inv p := Prod.ext (funext Fin.lastCases_castSucc) Fin.lastCases_last
  right_inv f := funext fun k ↦ Fin.lastCases Fin.lastCases_last Fin.lastCases_castSucc k
  map_add' p q := funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k
  map_smul' c p := funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k

private theorem completeCollapse_pi_equiv_aux (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) :
    ∀ (r : ℕ) (hr : r ≤ n),
      Nonempty (splineSubmodule (collapseVertexList G A (reverseTailVertexList v r)).1
          (collapseVertexList G A (reverseTailVertexList v r)).2 ≃ₗ[ℤ]
        ∀ k : Fin r, collapseStageKer G A v (Fin.castLE hr k)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hV0 : IsEmpty V((collapseVertexList G A (reverseTailVertexList v 0)).1) := by
      refine ⟨fun x ↦ ?_⟩
      have hx_mem : x.1 ∈ V(G) \ {z | z ∈ reverseTailVertexList v 0} := by
        rw [← vertexSet_collapseVertexList G A (reverseTailVertexList v 0)]
        exact x.2
      have hx_not := hx_mem.2
      simp only [Set.mem_ofPred_eq, mem_reverseTailVertexList_iff, not_exists] at hx_not
      exact hx_not hx_mem.1 (Nat.zero_le _)
    have : Subsingleton
        (splineSubmodule (collapseVertexList G A (reverseTailVertexList v 0)).1
          (collapseVertexList G A (reverseTailVertexList v 0)).2) :=
      ⟨fun a b ↦ Subtype.ext (funext fun x ↦ IsEmpty.elim hV0 x)⟩
    refine ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
    }⟩
  | succ r ih =>
    intro hr1
    have hr : r ≤ n := Nat.le_of_succ_le hr1
    obtain ⟨e_ih⟩ := ih hr
    let k₀ : Fin n := ⟨r, hr1⟩
    let p_r := collapseVertexList G A (reverseTailVertexList v r)
    let G_succ := collapseStageGraph G A v k₀
    let A_succ := collapseStageWeight G A v k₀
    have hrev : reverseTailVertexList v r = reverseTailVertexList v (k₀.1 + 1) ++ [(v k₀).1] :=
      reverseTailVertexList_eq_append_singleton v hr1
    have hstep : p_r = collapseStep (G_succ, A_succ) (v k₀).1 := by
      change collapseVertexList G A (reverseTailVertexList v r) = _
      rw [hrev, collapseVertexList_append_singleton G A (reverseTailVertexList v (k₀.1 + 1))
        (v k₀).1]
      rfl
    have hG_eq : collapseVertex G_succ (v k₀).1 = p_r.1 := by rw [hstep, collapseStep_def]
    have hA_eq : ∀ e ∈ E(collapseVertex G_succ (v k₀).1),
        collapseVertexWeight G_succ A_succ (v k₀).1 e = p_r.2 e := fun e _ ↦ by
      rw [hstep, collapseStep_def]
    let e_congr : splineSubmodule (collapseVertex G_succ (v k₀).1)
        (collapseVertexWeight G_succ A_succ (v k₀).1) ≃ₗ[ℤ] splineSubmodule p_r.1 p_r.2 :=
      splineSubmoduleCongr hG_eq hA_eq
    have hS_succ : G_succ.Simple := collapseStageGraph_simple G A v k₀
    have hV_succ : Finite V(G_succ) := collapseStageGraph_finite_vertexSet G A v k₀
    let ψ : splineSubmodule G_succ A_succ →ₗ[ℤ] splineSubmodule p_r.1 p_r.2 :=
      e_congr.toLinearMap.comp
        (@collapseVertexRestrict _ _ G_succ hS_succ hV_succ A_succ (v k₀).1)
    have hψ_surj : Function.Surjective ψ :=
      e_congr.surjective.comp
        (@collapseVertexRestrict_surjective _ _ G_succ hS_succ hV_succ A_succ (v k₀).1)
    have hV_r : Finite V(p_r.1) := Finite.of_equiv _ (prefixOrdering G A v hr)
    obtain ⟨e_split⟩ := nonempty_equiv_prod_ker_of_surjective ψ hψ_surj
    have hker_eq : collapseStageKer G A v k₀ = LinearMap.ker ψ := by
      rw [collapseStageKer_eq_ker_collapseVertexRestrict G A v k₀]
      ext x
      dsimp only [ψ, G_succ, A_succ]
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.map_eq_zero_iff]
    let e_ker : LinearMap.ker ψ ≃ₗ[ℤ] collapseStageKer G A v k₀ :=
      LinearEquiv.ofEq _ _ hker_eq.symm
    let e_cast_ih :
        ((k : Fin r) → collapseStageKer G A v (Fin.castLE hr k)) ≃ₗ[ℤ]
          ((k : Fin r) → collapseStageKer G A v (Fin.castLE hr1 k.castSucc)) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e_prod :
        (splineSubmodule p_r.1 p_r.2 × LinearMap.ker ψ) ≃ₗ[ℤ]
          (((k : Fin r) → collapseStageKer G A v (Fin.castLE hr1 k.castSucc)) ×
            collapseStageKer G A v (Fin.castLE hr1 (Fin.last r))) :=
      LinearEquiv.prodCongr (e_ih.trans e_cast_ih) e_ker
    let e_snoc := piSnocEquiv (R := ℤ)
      fun k : Fin (r + 1) ↦ collapseStageKer G A v (Fin.castLE hr1 k)
    exact ⟨e_split.trans (e_prod.trans e_snoc)⟩

/-- Complete collapse direct-sum decomposition: for any finite simple graph `G` with vertex ordering
`v : Fin n ≃ V(G)`, `splineSubmodule G A` is linearly equivalent over `ℤ` to the direct sum of
the stage kernels `collapseStageKer G A v k`. -/
theorem completeCollapse_directSum_equiv (G : Graph α β) [G.Simple] (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) :
    Nonempty (splineSubmodule G A ≃ₗ[ℤ] ⨁ k : Fin n, collapseStageKer G A v k) := by
  have hV : Finite V(G) := Finite.of_equiv _ v
  have hE : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  obtain ⟨e_pi⟩ := completeCollapse_pi_equiv_aux G A v n le_rfl
  have hG_eq : collapseMultiEdges G =
      (collapseVertexList G A (reverseTailVertexList v n)).1 := by
    rw [reverseTailVertexList_eq_nil_of_le v le_rfl, collapseVertexList_nil]
  have hA_eq : ∀ e ∈ E(collapseMultiEdges G),
      collapseMultiEdgesWeight G A e =
        (collapseVertexList G A (reverseTailVertexList v n)).2 e := by
    intro e _
    rw [reverseTailVertexList_eq_nil_of_le v le_rfl, collapseVertexList_nil]
  let e_cm : splineSubmodule G A ≃ₗ[ℤ]
      splineSubmodule (collapseVertexList G A (reverseTailVertexList v n)).1
        (collapseVertexList G A (reverseTailVertexList v n)).2 :=
    (collapseMultiEdgesEquiv G A).trans (splineSubmoduleCongr hG_eq hA_eq)
  let e_cast :
      (∀ k : Fin n, collapseStageKer G A v (Fin.castLE le_rfl k)) ≃ₗ[ℤ]
        ∀ k : Fin n, collapseStageKer G A v k :=
    LinearEquiv.piCongrLeft ℤ (fun k : Fin n ↦ collapseStageKer G A v k)
      (Equiv.refl (Fin n))
  let e_ds := (DirectSum.linearEquivFunOnFintype ℤ (Fin n)
    fun k : Fin n ↦ collapseStageKer G A v k).symm
  exact ⟨e_cm.trans (e_pi.trans (e_cast.trans e_ds))⟩

end BasisConstruction

end Papers.arxiv_2111_02471

end
