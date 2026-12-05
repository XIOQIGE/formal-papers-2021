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

public import Papers.arxiv_2111_02471.BasisConstruction
public import Papers.arxiv_2111_02471.PathInvariance

/-!
# Leading Terms of Flow-Up Basis Elements via Path GCD–LCMs

Formalizes the `Module.Basis`-level flow-up splitting corollary, the path-based formula for the
leading terms of a flow-up class basis, and the reduction to paths stopping at the first
zero-labeled vertex (Sections 4 and 5 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer
Splines on Arbitrary Graphs*, `arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.flowUpBasis_of_split_bases`: `Module.Basis`-level splitting theorem
  gluing preimages of a flow-up class basis on the collapsed prefix graph with a flow-up class
  basis of the restriction kernel.
* `Papers.arxiv_2111_02471.collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths`: expresses the stage
  star-LCM at `(v k).1` in `collapseStageGraph G A v k` as the LCM of
  `lcmGcdPaths G A (v k).1 (v j).1` over `j < k`.
* `Papers.arxiv_2111_02471.leadingTerm_eq_lcm_lcmGcdPaths`,
  `Papers.arxiv_2111_02471.leadingTerm_eq_lcm_lcmGcdPaths_of_isMinimalFlowUp`,
  `Papers.arxiv_2111_02471.leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis`,
  `Papers.arxiv_2111_02471.abs_leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis`: leading terms of
  minimal flow-up elements and flow-up class bases expressed via `lcmGcdPaths`.
* `Papers.arxiv_2111_02471.IsFirstZeroPath`, `Papers.arxiv_2111_02471.isFirstZeroPath_def`,
  `Papers.arxiv_2111_02471.isFirstZeroPath_iff`,
  `Papers.arxiv_2111_02471.exists_isFirstZeroPath_prefix`,
  `Papers.arxiv_2111_02471.lcmGcdFirstZeroPaths`,
  `Papers.arxiv_2111_02471.lcmGcdFirstZeroPaths_dvd_iff`,
  `Papers.arxiv_2111_02471.lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths`,
  `Papers.arxiv_2111_02471.leadingTerm_eq_lcmGcdFirstZeroPaths`: restriction to paths whose
  interior vertices have index strictly above `k` (stopping at the first vertex of index `< k`).

## Source correspondence

Anchored strictly to the compiled text of `journal.tex`:

* Section 4 (`\label{theorem:phitheorem}`, item 4, line 505): `flowUpBasis_of_split_bases`.
* Section 5 (`\label{theo:LCM of GCD}`, lines 718–726):
  `collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths`, `leadingTerm_eq_lcm_lcmGcdPaths`,
  `leadingTerm_eq_lcm_lcmGcdPaths_of_isMinimalFlowUp`,
  `leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis`,
  `abs_leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis`.
* Section 5 (paths to the first zero, line 728): `IsFirstZeroPath`, `lcmGcdFirstZeroPaths`,
  `lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths`, `leadingTerm_eq_lcmGcdFirstZeroPaths`.

## Formalization Notes

* Section 5 (proof of `\label{theo:LCM of GCD}`, `journal.tex`,
  line 724, `arXiv:2111.02471`): the proof claims that in the stage graph `G_i`, the single edge
  `e_j` of weight `c_j` is the only path from `v_i` to `v_j`, and deduces
  `c_j = [\mathcal{P}_{ij}]`. That intermediate step fails in general (see the counterexample in
  `Papers.arxiv_2111_02471.LeadingTermExamples`); `collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths`
  proves the theorem directly via first-edge divisibility `walkWeightGcd A_k p ∣ A_k e ∣ stLcm`.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section SplitBases

variable {α β : Type*}

private lemma ker_triangular_zero_lt (G : Graph α β) (A : β → ℕ) {n r : ℕ}
    (v : Fin n ≃ V(G)) (L : List α)
    (b_ker : Module.Basis (Fin (n - r)) ℤ
      (LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A L)))
    (hb_ker : ∀ j : Fin (n - r),
      (b_ker j).1 ∈ flowUpClass G A v (r + j.1) ∧
        0 < leadingTerm v ⟨r + j.1, by have := j.isLt; omega⟩ (b_ker j).1)
    {c : Fin (n - r) → ℤ} {k : Fin (n - r)}
    (hsum : ∀ m : Fin (n - r), m.1 < k.1 →
      (∑ t : Fin (n - r), c t • (b_ker t).1).1 (v ⟨r + m.1, by have := m.isLt; omega⟩) = 0) :
    ∀ m : Fin (n - r), m.1 < k.1 → c m = 0 := by
  intro m hm
  induction hm_val : (m : ℕ) using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    subst d
    have hsum_m := hsum m hm
    have hbm_lt : r + m.1 < n := by have := m.isLt; omega
    have hbm_ne : (b_ker m).1.1 (v ⟨r + m.1, hbm_lt⟩) ≠ 0 := by
      have hpos := (hb_ker m).2
      rw [leadingTerm_apply] at hpos
      exact hpos.ne'
    have hsum_eval :
        (∑ t : Fin (n - r), c t • (b_ker t).1).1 (v ⟨r + m.1, hbm_lt⟩) =
          c m * (b_ker m).1.1 (v ⟨r + m.1, hbm_lt⟩) := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, Int.zsmul_eq_mul]
      refine Finset.sum_eq_single m (fun t _ htm ↦ ?_)
        (fun hm_not ↦ absurd (Finset.mem_univ m) hm_not)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htm) with hlt | hgt
      · have hct : c t = 0 := ih t.1 hlt t (hlt.trans hm) rfl
        simp [hct]
      · have hbt_lt : r + t.1 < n := by have := t.isLt; omega
        have hbt0 : (b_ker t).1.1 (v ⟨r + m.1, hbm_lt⟩) = 0 :=
          ((mem_flowUpClass_lt_iff hbt_lt).mp (hb_ker t).1).1 ⟨r + m.1, hbm_lt⟩
            (by dsimp only; omega)
        simp [hbt0]
    rw [hsum_eval] at hsum_m
    exact (mul_eq_zero.mp hsum_m).resolve_right hbm_ne

private theorem isMinimalFlowUp_of_kerBasis (G : Graph α β) (A : β → ℕ) {n r : ℕ}
    (v : Fin n ≃ V(G)) (L : List α) (hL : ∀ x : V(G), x.1 ∈ L ↔ r ≤ (v.symm x : ℕ))
    (b_ker : Module.Basis (Fin (n - r)) ℤ
      (LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A L)))
    (hb_ker : ∀ j : Fin (n - r),
      (b_ker j).1 ∈ flowUpClass G A v (r + j.1) ∧
        0 < leadingTerm v ⟨r + j.1, by have := j.isLt; omega⟩ (b_ker j).1) :
    ∀ j : Fin (n - r),
      IsMinimalFlowUp G A v ⟨r + j.1, by have := j.isLt; omega⟩ (b_ker j).1 := by
  intro j
  have hj_lt : r + j.1 < n := by have := j.isLt; omega
  let idx : Fin n := ⟨r + j.1, hj_lt⟩
  have hbm_mem : (b_ker j).1 ∈ flowUpClass G A v idx.1 := (hb_ker j).1
  refine ⟨hbm_mem, (hb_ker j).2, fun F hF ↦ ?_⟩
  have hF_mem_ker : F ∈ LinearMap.ker
      (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A L) := by
    have hker_set := ker_collapseVertexListRestrict_eq_flowUp G A v r L hL
    have hF_in_union : F ∈ (⋃ i ∈ Set.Ico r n, flowUpClass G A v i) ∪ flowUpClass G A v n := by
      left
      refine Set.mem_iUnion₂.mpr ⟨idx.1, ⟨Nat.le_add_right r j.1, hj_lt⟩, hF⟩
    rw [← hker_set] at hF_in_union
    exact hF_in_union
  let F_ker : LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A L) :=
    ⟨F, hF_mem_ker⟩
  have hrepr : ∑ m : Fin (n - r), b_ker.repr F_ker m • b_ker m = F_ker := b_ker.sum_repr F_ker
  have hrepr_val : (∑ m : Fin (n - r), b_ker.repr F_ker m • (b_ker m).1) = F := by
    have h1 := congrArg Subtype.val hrepr
    simpa only [F_ker, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h1
  have hF_lt := (mem_flowUpClass_lt_iff hj_lt).mp hF
  have hsum_zero : ∀ m : Fin (n - r), m.1 < j.1 →
      (∑ t : Fin (n - r), b_ker.repr F_ker t • (b_ker t).1).1
        (v ⟨r + m.1, by have := m.isLt; omega⟩) = 0 := by
    intro m hm
    rw [hrepr_val]
    exact hF_lt.1 ⟨r + m.1, by have := m.isLt; omega⟩ (by dsimp only [idx]; omega)
  have hzero := ker_triangular_zero_lt G A v L b_ker hb_ker hsum_zero
  have hlead : leadingTerm v idx F = b_ker.repr F_ker j * leadingTerm v idx (b_ker j).1 := by
    change F.1 (v idx) = b_ker.repr F_ker j * (b_ker j).1.1 (v idx)
    nth_rw 1 [← hrepr_val]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, Int.zsmul_eq_mul]
    refine Finset.sum_eq_single j (fun m _ hmj ↦ ?_)
      (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmj) with hlt | hgt
    · simp [hzero m hlt]
    · have hm_lt : r + m.1 < n := by have := m.isLt; omega
      have hbm0 : (b_ker m).1.1 (v idx) = 0 :=
        ((mem_flowUpClass_lt_iff hm_lt).mp (hb_ker m).1).1 idx (by dsimp only [idx]; omega)
      simp [hbm0]
  have hc_ne : b_ker.repr F_ker j ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at hlead
    exact hF_lt.2 hlead
  have hc_abs : 1 ≤ |b_ker.repr F_ker j| := Int.one_le_abs hc_ne
  have hpos : 0 < leadingTerm v idx (b_ker j).1 := (hb_ker j).2
  have hmul : |b_ker.repr F_ker j * leadingTerm v idx (b_ker j).1| =
      |b_ker.repr F_ker j| * |leadingTerm v idx (b_ker j).1| := by
    simp only [Int.abs_eq_natAbs, Int.natAbs_mul, Nat.cast_mul]
  calc
    leadingTerm v idx (b_ker j).1
      = 1 * leadingTerm v idx (b_ker j).1 := (one_mul _).symm
    _ ≤ |b_ker.repr F_ker j| * leadingTerm v idx (b_ker j).1 :=
      Int.mul_le_mul_of_nonneg_right hc_abs hpos.le
    _ = |b_ker.repr F_ker j| * |leadingTerm v idx (b_ker j).1| := by rw [abs_of_pos hpos]
    _ = |b_ker.repr F_ker j * leadingTerm v idx (b_ker j).1| := hmul.symm
    _ = |leadingTerm v idx F| := by rw [hlead]

/-- Splitting theorem in terms of `Module.Basis` objects: given a flow-up class basis `b'` on the
collapsed prefix graph and a flow-up class basis `b_ker` on the restriction kernel, choosing any
preimages `B_pre` of `b'` together with `b_ker` yields a minimal flow-up class basis of
`splineSubmodule G A`. -/
theorem flowUpBasis_of_split_bases (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    {r : ℕ} (hr : r ≤ n)
    (b' : Module.Basis (Fin r) ℤ
      (splineSubmodule (collapseVertexList G A (reverseTailVertexList v r)).1
        (collapseVertexList G A (reverseTailVertexList v r)).2))
    (hb' : ∀ i : Fin r,
      b' i ∈ flowUpClass (collapseVertexList G A (reverseTailVertexList v r)).1
          (collapseVertexList G A (reverseTailVertexList v r)).2
          (prefixOrdering G A v hr) i ∧
        0 < leadingTerm (prefixOrdering G A v hr) i (b' i))
    (B_pre : Fin r → splineSubmodule G A)
    (hpre : ∀ i : Fin r,
      @collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r) (B_pre i) = b' i)
    (b_ker : Module.Basis (Fin (n - r)) ℤ
      (LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A
        (reverseTailVertexList v r))))
    (hb_ker : ∀ j : Fin (n - r),
      (b_ker j).1 ∈ flowUpClass G A v (r + j.1) ∧
        0 < leadingTerm v ⟨r + j.1, by have := j.isLt; omega⟩ (b_ker j).1) :
    let B := splitFlowUpFamily hr B_pre fun j ↦ (b_ker j).1
    (∀ i : Fin n, IsMinimalFlowUp G A v i (B i)) ∧
      ∃ b : Module.Basis (Fin n) ℤ (splineSubmodule G A), ∀ i : Fin n, b i = B i := by
  have hB' := isMinimalFlowUp_of_flowUpBasis
    (collapseVertexList G A (reverseTailVertexList v r)).1
    (collapseVertexList G A (reverseTailVertexList v r)).2 (prefixOrdering G A v hr) b' hb'
  have hker := isMinimalFlowUp_of_kerBasis G A v (reverseTailVertexList v r)
    (fun x ↦ val_mem_reverseTailVertexList_iff v r x) b_ker hb_ker
  exact flowUpBasis_of_split G A v hr b' hB' B_pre hpre (fun j ↦ b_ker j) hker

end SplitBases

section LeadingTermPathFormula

variable {α β : Type*}

private theorem walkWeightGcd_dvd_stLcm_of_ne {G : Graph α β} [Finite E(G)] (A : β → ℕ)
    {x y : α} (hne : x ≠ y) (p : G.Walk x y) :
    walkWeightGcd A p ∣ stLcm G A x := by
  cases p with
  | nil => exact absurd rfl hne
  | cons e h q =>
    rw [walkWeightGcd_cons]
    exact (Nat.gcd_dvd_left _ _).trans (dvd_stLcm_of_inc A h.inc_left)

/-- At stage `k` of the complete collapse sequence along `v : Fin n ≃ V(G)`, the star-LCM of
incident edge weights at `(v k).1` equals the LCM of `lcmGcdPaths G A (v k).1 (v j).1` over all
preceding indices `j < k`. -/
theorem collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths (G : Graph α β) [G.Simple]
    (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 := by
  let G_k := collapseStageGraph G A v k
  let A_k := collapseStageWeight G A v k
  let S_k : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1
  have hV : Finite V(G) := Finite.of_equiv _ v
  have hSk : G_k.Simple := collapseStageGraph_simple G A v k
  have hVk : Finite V(G_k) := collapseStageGraph_finite_vertexSet G A v k
  have hEk : Finite E(G_k) := collapseStageGraph_finite_edgeSet G A v k
  have hstage : stLcm G_k A_k (v k).1 = S_k.lcm fun j ↦ lcmGcdPaths G_k A_k (v k).1 (v j).1 := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [stLcm_dvd_iff A_k]
      intro e he
      obtain ⟨y, hy⟩ := he
      have hy_mem : y ∈ V(G) \ {z | z ∈ reverseTailVertexList v (k.1 + 1)} := by
        rw [← vertexSet_collapseStageGraph G A v k]
        exact hy.right_mem
      have hy_not := hy_mem.2
      simp only [Set.mem_ofPred_eq, mem_reverseTailVertexList_iff, not_exists, not_le] at hy_not
      let j : Fin n := v.symm ⟨y, hy_mem.1⟩
      have hj_lt_succ : (j : ℕ) < k.1 + 1 := hy_not hy_mem.1
      have hne_vk : (v k).1 ≠ y := hy.ne
      have hj_ne_k : j ≠ k := fun hEq ↦ hne_vk <| by
        have hval := congrArg (fun idx ↦ (v idx).1) hEq
        simpa [j] using hval.symm
      have hj_lt : (j : ℕ) < k.1 := by
        have hval_ne : (j : ℕ) ≠ k.1 := fun hEq ↦ hj_ne_k (Fin.ext hEq)
        omega
      have hj_mem : j ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩
      have hy_eq : (v j).1 = y := by simp [j]
      have hy' : G_k.IsLink e (v k).1 (v j).1 := hy_eq.symm ▸ hy
      have hpath : hy'.toWalk.IsPath := hy'.isPath_toWalk_iff.mpr (hy_eq.symm ▸ hne_vk)
      have hdvd := walkWeightGcd_dvd_lcmGcdPaths_of_isPath A_k hpath
      rw [walkWeightGcd_toWalk A_k hy'] at hdvd
      exact hdvd.trans (Finset.dvd_lcm hj_mem)
    · rw [Finset.lcm_dvd_iff]
      intro j hj
      have hj_lt : (j : ℕ) < k.1 := (Finset.mem_filter.mp hj).2
      rw [lcmGcdPaths_dvd_iff]
      intro p _
      have hne_kj : (v k).1 ≠ (v j).1 := fun hEq ↦ by
        have hj_eq : k = j := v.injective (Subtype.ext hEq)
        have hval : k.1 = (j : ℕ) := congrArg Fin.val hj_eq
        omega
      exact walkWeightGcd_dvd_stLcm_of_ne A_k hne_kj p
  have hcongr :
      (S_k.lcm fun j ↦ lcmGcdPaths G_k A_k (v k).1 (v j).1) =
        S_k.lcm fun j ↦ lcmGcdPaths G A (v k).1 (v j).1 := by
    refine Finset.lcm_congr rfl fun j hj ↦ ?_
    have hj_lt : (j : ℕ) < k.1 := (Finset.mem_filter.mp hj).2
    have hvk_not : (v k).1 ∉ reverseTailVertexList v (k.1 + 1) := by
      rw [val_mem_reverseTailVertexList_iff, Equiv.symm_apply_apply]
      omega
    have hvj_not : (v j).1 ∉ reverseTailVertexList v (k.1 + 1) := by
      rw [val_mem_reverseTailVertexList_iff, Equiv.symm_apply_apply]
      omega
    exact lcmGcdPaths_collapseVertexList G A (reverseTailVertexList v (k.1 + 1)) hvk_not hvj_not
  exact hstage.trans hcongr

/-- **Leading term formula via path GCD–LCMs (uniform form).** For any minimal flow-up element `B`
in the `k`-th flow-up class of a positively weighted finite simple graph `(G, A)`, its leading term
equals the LCM of `lcmGcdPaths G A (v k).1 (v j).1` over all `j < k` (which equals `1` when
`k = 0`). -/
theorem leadingTerm_eq_lcm_lcmGcdPaths (G : Graph α β) [G.Simple] {A : β → ℕ}
    (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G)) {k : Fin n}
    {B : splineSubmodule G A} (hB : IsMinimalFlowUp G A v k B) :
    leadingTerm v k B =
      (((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 : ℕ) : ℤ) := by
  have hst := leadingTerm_eq_stLcm_of_isMinimalFlowUp G hA v hB
  rw [← collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths G A v k]
  rw [hst]
  split_ifs with hk0
  · rw [collapseStageGraph_zero_stLcm_eq_one G A v hk0]
    rfl
  · rfl

/-- **Leading term formula via path GCD–LCMs (minimal flow-up form).** For any minimal flow-up
element `B` in the `k`-th flow-up class of `(G, A)`, `leadingTerm v k B` is `1` when `k = 0` and
the LCM of `lcmGcdPaths G A (v k).1 (v j).1` over `j < k` when `k > 0`. -/
theorem leadingTerm_eq_lcm_lcmGcdPaths_of_isMinimalFlowUp (G : Graph α β) [G.Simple]
    {A : β → ℕ} (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G)) {k : Fin n}
    {B : splineSubmodule G A} (hB : IsMinimalFlowUp G A v k B) :
    leadingTerm v k B =
      if k.1 = 0 then 1
      else (((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 : ℕ) : ℤ) := by
  rw [leadingTerm_eq_lcm_lcmGcdPaths G hA v hB]
  split_ifs with hk0
  · have hempty : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1) = ∅ := by
      ext j
      simp [hk0]
    rw [hempty, Finset.lcm_empty, Nat.cast_one]
  · rfl

/-- **Leading term formula for a flow-up class basis.** If
`b : Module.Basis (Fin n) ℤ (splineSubmodule G A)` has `b k ∈ flowUpClass G A v k` and
`0 < leadingTerm v k (b k)` for every `k`, then `leadingTerm v k (b k)` equals `1` for `k = 0` and
the LCM of `lcmGcdPaths G A (v k).1 (v j).1` over `j < k` for `k > 0`. -/
theorem leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis (G : Graph α β) [G.Simple]
    {A : β → ℕ} (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G))
    (b : Module.Basis (Fin n) ℤ (splineSubmodule G A))
    (hb : ∀ k : Fin n, b k ∈ flowUpClass G A v k ∧ 0 < leadingTerm v k (b k))
    (k : Fin n) :
    leadingTerm v k (b k) =
      if k.1 = 0 then 1
      else (((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 : ℕ) : ℤ) :=
  leadingTerm_eq_lcm_lcmGcdPaths_of_isMinimalFlowUp G hA v
    (isMinimalFlowUp_of_flowUpBasis G A v b hb k)

/-- **Leading term magnitude formula for any flow-up class basis (without sign normalization).**
For any `ℤ`-module basis `b` of `splineSubmodule G A` with `b k ∈ flowUpClass G A v k`, the
absolute value `|leadingTerm v k (b k)|` equals `1` for `k = 0` and the LCM of
`lcmGcdPaths G A (v k).1 (v j).1` over `j < k` for `k > 0`. -/
theorem abs_leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis (G : Graph α β) [G.Simple]
    {A : β → ℕ} (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G))
    (b : Module.Basis (Fin n) ℤ (splineSubmodule G A))
    (hb : ∀ k : Fin n, b k ∈ flowUpClass G A v k)
    (k : Fin n) :
    |leadingTerm v k (b k)| =
      if k.1 = 0 then 1
      else (((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 : ℕ) : ℤ) := by
  let u : Fin n → ℤˣ := fun i ↦ if 0 < leadingTerm v i (b i) then 1 else -1
  let bFun : Fin n → splineSubmodule G A := fun i ↦ u i • b i
  have hli : LinearIndependent ℤ bFun := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc' : (∑ m : Fin n, (c m * (u m : ℤ)) • b m) = 0 := by
      simpa [bFun, Units.smul_def, mul_smul] using hc
    have hci : c i * (u i : ℤ) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hc' i
    exact (mul_eq_zero.mp hci).resolve_right (Units.ne_zero _)
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range bFun) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : b i = ((u i)⁻¹ : ℤˣ) • bFun i := by simp [bFun]
    rw [hmem, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let bPos : Module.Basis (Fin n) ℤ (splineSubmodule G A) := Module.Basis.mk hli hsp
  have hbPos : ∀ i : Fin n, bPos i ∈ flowUpClass G A v i ∧ 0 < leadingTerm v i (bPos i) := by
    intro i
    have hbi := (mem_flowUpClass_lt_iff i.isLt).mp (hb i)
    have hbu_eq : bPos i = u i • b i := Module.Basis.mk_apply hli hsp i
    have hlead : leadingTerm v i (bPos i) = (u i : ℤ) * leadingTerm v i (b i) := by
      rw [hbu_eq, Units.smul_def, leadingTerm_smul]
    have hmem : bPos i ∈ flowUpClass G A v (i : ℕ) := by
      rw [mem_flowUpClass_lt_iff i.isLt]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hbu_eq, Units.smul_def]
        simp [hbi.1 j hj]
      · rw [← leadingTerm_apply v i (bPos i), hlead]
        exact mul_ne_zero (Units.ne_zero _) hbi.2
    have hpos : 0 < leadingTerm v i (bPos i) := by
      rw [hlead]
      dsimp only [u]
      split_ifs with hlt
      · simpa using hlt
      · have hne : leadingTerm v i (b i) ≠ 0 := hbi.2
        have hval : (b i).1 (v i) < 0 := by
          change leadingTerm v i (b i) < 0
          exact lt_of_le_of_ne (not_lt.mp hlt) hne
        simp [hval]
    exact ⟨hmem, hpos⟩
  have hformula := leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis G hA v bPos hbPos k
  have hlead_k : leadingTerm v k (bPos k) = |leadingTerm v k (b k)| := by
    have hbu_eq : bPos k = u k • b k := Module.Basis.mk_apply hli hsp k
    rw [hbu_eq, Units.smul_def, leadingTerm_smul]
    dsimp only [u]
    split_ifs with hlt
    · simp only [Units.val_one, one_mul]
      exact (abs_of_pos hlt).symm
    · have hne : leadingTerm v k (b k) ≠ 0 := ((mem_flowUpClass_lt_iff k.isLt).mp (hb k)).2
      have hneg : leadingTerm v k (b k) < 0 := lt_of_le_of_ne (not_lt.mp hlt) hne
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
      exact (abs_of_neg hneg).symm
  rwa [← hlead_k]

end LeadingTermPathFormula

section FirstZeroPaths

variable {α β : Type*}

/-- Predicate stating that `p` is a simple path from `(v k).1` to a preceding vertex `(v j).1`
(`j < k`) whose interior vertices all have index strictly above `k` (equivalently, `p` stops at
the first vertex of index `< k`). -/
@[expose]
def IsFirstZeroPath {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (k j : Fin n)
    (p : G.Walk (v k).1 (v j).1) : Prop :=
  (j : ℕ) < k.1 ∧ p.IsPath ∧
    ∀ x ∈ p.support, x ≠ (v k).1 → x ≠ (v j).1 → ∃ m : Fin n, k.1 < (m : ℕ) ∧ (v m).1 = x

/-- Definitional expansion of `IsFirstZeroPath`. -/
theorem isFirstZeroPath_def {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (k j : Fin n)
    (p : G.Walk (v k).1 (v j).1) :
    IsFirstZeroPath v k j p =
      ((j : ℕ) < k.1 ∧ p.IsPath ∧
        ∀ x ∈ p.support, x ≠ (v k).1 → x ≠ (v j).1 →
          ∃ m : Fin n, k.1 < (m : ℕ) ∧ (v m).1 = x) :=
  rfl

@[simp, grind =]
theorem isFirstZeroPath_iff {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G)) (k j : Fin n)
    (p : G.Walk (v k).1 (v j).1) :
    IsFirstZeroPath v k j p ↔
      (j : ℕ) < k.1 ∧ p.IsPath ∧
        ∀ x ∈ p.support, x ≠ (v k).1 → x ≠ (v j).1 →
          ∃ m : Fin n, k.1 < (m : ℕ) ∧ (v m).1 = x :=
  Iff.rfl

private theorem firstZeroPath_prefix_aux {G : Graph α β} {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    ∀ {w u : α} (p : G.Walk w u) {j : Fin n}, u = (v j).1 →
      p.IsPath → (j : ℕ) < k.1 →
      ((v k).1 = w ∨ (v k).1 ∉ p.support) →
      (∃ m : Fin n, k.1 ≤ (m : ℕ) ∧ (v m).1 = w) →
      ∃ (j₀ : Fin n) (q : G.Walk w (v j₀).1),
        (j₀ : ℕ) < k.1 ∧ q.IsPath ∧ q.edges ⊆ p.edges ∧ q.support ⊆ p.support ∧
          ∀ x ∈ q.support, x ≠ w → x ≠ (v j₀).1 → ∃ m : Fin n, k.1 < (m : ℕ) ∧ (v m).1 = x
  | w, _, .nil, j, hu, _, hj, _, ⟨m, hm, hmw⟩ => by
    exfalso
    have heq : v m = v j := Subtype.ext (hmw.trans hu)
    have hmj : m = j := v.injective heq
    subst hmj
    omega
  | w, _, .cons (y := z) e h r, j, hu, hp, hj, hvk, ⟨m, hm, hmw⟩ => by
    have hp_cons := (Walk.isPath_cons e h r).mp hp
    have hz_mem : z ∈ V(G) := h.right_mem
    let m_z : Fin n := v.symm ⟨z, hz_mem⟩
    have hm_z_eq : (v m_z).1 = z := by simp [m_z]
    have hvk_not_r : (v k).1 ∉ r.support := by
      rcases hvk with hvk_eq | hvk_not
      · exact hvk_eq ▸ hp_cons.2
      · intro hr_mem
        apply hvk_not
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem w hr_mem
    have hne_wz : w ≠ z := fun hEq ↦ hp_cons.2 (hEq ▸ r.start_mem_support)
    by_cases hz_lt : (m_z : ℕ) < k.1
    · have h' : G.IsLink e w (v m_z).1 := by rwa [hm_z_eq]
      refine ⟨m_z, h'.toWalk, hz_lt, ?_, ?_, ?_, ?_⟩
      · exact (IsLink.isPath_toWalk_iff _).mpr (hm_z_eq ▸ hne_wz)
      · intro e' he'
        rw [IsLink.edges_toWalk, List.mem_singleton] at he'
        subst he'
        rw [Walk.edges_cons]
        exact List.mem_cons_self
      · intro x hx
        rw [IsLink.support_toWalk] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [Walk.support_cons]
        rcases hx with rfl | hx_eq
        · exact List.mem_cons_self
        · rw [hx_eq, hm_z_eq]
          exact List.mem_cons_of_mem w r.start_mem_support
      · intro x hx hx_ne hx_end
        rw [IsLink.support_toWalk] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx_eq
        · exact absurd rfl hx_ne
        · exact absurd hx_eq hx_end
    · have hm_z_ge : k.1 ≤ (m_z : ℕ) := Nat.le_of_not_lt hz_lt
      have hm_z_ne_k : m_z ≠ k := fun hEq ↦ hvk_not_r <| by
        have : z = (v k).1 := hm_z_eq.symm.trans (congrArg (fun idx ↦ (v idx).1) hEq)
        rw [← this]
        exact r.start_mem_support
      have hm_z_gt : k.1 < (m_z : ℕ) := by
        have : (m_z : ℕ) ≠ k.1 := fun hEq ↦ hm_z_ne_k (Fin.ext hEq)
        omega
      obtain ⟨j₀, q, hj₀, hq_path, hq_edges, hq_sup, hq_int⟩ :=
        firstZeroPath_prefix_aux v k r hu hp_cons.1 hj (Or.inr hvk_not_r) ⟨m_z, hm_z_ge, hm_z_eq⟩
      have hw_not_q : w ∉ q.support := fun hwq ↦ hp_cons.2 (hq_sup hwq)
      refine ⟨j₀, .cons e h q, hj₀, (Walk.isPath_cons e h q).mpr ⟨hq_path, hw_not_q⟩, ?_, ?_, ?_⟩
      · intro e' he'
        rw [Walk.edges_cons] at he' ⊢
        rcases List.mem_cons.mp he' with rfl | heq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hq_edges heq)
      · intro x hx
        rw [Walk.support_cons] at hx ⊢
        rcases List.mem_cons.mp hx with rfl | hxq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem w (hq_sup hxq)
      · intro x hx hx_ne hx_end
        rw [Walk.support_cons] at hx
        rcases List.mem_cons.mp hx with rfl | hxq
        · exact absurd rfl hx_ne
        · by_cases hxz : x = z
          · exact ⟨m_z, hm_z_gt, hm_z_eq.trans hxz.symm⟩
          · exact hq_int x hxq hxz hx_end

/-- Every simple path from `(v k).1` to `(v j).1` (`j < k`) contains a prefix satisfying
`IsFirstZeroPath` whose `walkWeightGcd` is divisible by `walkWeightGcd A p`. -/
theorem exists_isFirstZeroPath_prefix {G : Graph α β} (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    {k j : Fin n} (hj : (j : ℕ) < k.1) {p : G.Walk (v k).1 (v j).1} (hp : p.IsPath) :
    ∃ (j₀ : Fin n) (q : G.Walk (v k).1 (v j₀).1),
      IsFirstZeroPath v k j₀ q ∧ walkWeightGcd A p ∣ walkWeightGcd A q := by
  obtain ⟨j₀, q, hj₀, hq_path, hq_edges, _, hq_int⟩ :=
    firstZeroPath_prefix_aux v k p rfl hp hj (Or.inl rfl) ⟨k, le_rfl, rfl⟩
  exact ⟨j₀, q, ⟨hj₀, hq_path, hq_int⟩,
    walkWeightGcd_dvd_walkWeightGcd_of_edges_subset A hq_edges⟩

private theorem finite_isFirstZeroPath {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {n : ℕ} (v : Fin n ≃ V(G)) (k j : Fin n) :
    Set.Finite {p : G.Walk (v k).1 (v j).1 | IsFirstZeroPath v k j p} :=
  (finite_isPath G (v k).1 (v j).1).subset fun _ hp ↦ hp.2.1

/-- The least common multiple of `walkWeightGcd A p` over all first-zero simple paths starting at
`(v k).1` and stopping at the first vertex of index `< k`. -/
noncomputable def lcmGcdFirstZeroPaths (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
    (finite_isFirstZeroPath v k j).toFinset.lcm fun p ↦ walkWeightGcd A p

/-- Divisibility characterization of `lcmGcdFirstZeroPaths`. -/
theorem lcmGcdFirstZeroPaths_dvd_iff (G : Graph α β) [Finite V(G)] [Finite E(G)] (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) {m : ℕ} :
    lcmGcdFirstZeroPaths G A v k ∣ m ↔
      ∀ (j : Fin n) (p : G.Walk (v k).1 (v j).1),
        IsFirstZeroPath v k j p → walkWeightGcd A p ∣ m := by
  rw [lcmGcdFirstZeroPaths]
  simp only [Finset.lcm_dvd_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun H j p hp ↦ H j hp.1 p hp, fun H j _ p hp ↦ H j p hp⟩

/-- The LCM over all first-zero paths from `(v k).1` equals the LCM over all simple paths from
`(v k).1` to vertices `(v j).1` with `j < k`. -/
theorem lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    lcmGcdFirstZeroPaths G A v k =
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k.1).lcm fun j ↦
        lcmGcdPaths G A (v k).1 (v j).1 := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdFirstZeroPaths_dvd_iff G A v k]
    intro j p hp
    exact (walkWeightGcd_dvd_lcmGcdPaths_of_isPath A hp.2.1).trans
      (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp.1⟩))
  · rw [Finset.lcm_dvd_iff]
    intro j hj
    have hj_lt : (j : ℕ) < k.1 := (Finset.mem_filter.mp hj).2
    rw [lcmGcdPaths_dvd_iff]
    intro p hp
    obtain ⟨j₀, q, hq_fz, hdvd⟩ := exists_isFirstZeroPath_prefix A v hj_lt hp
    exact hdvd.trans ((lcmGcdFirstZeroPaths_dvd_iff G A v k).mp dvd_rfl j₀ q hq_fz)

/-- Leading term formula in terms of first-zero paths (`lcmGcdFirstZeroPaths`). -/
theorem leadingTerm_eq_lcmGcdFirstZeroPaths (G : Graph α β) [G.Simple] {A : β → ℕ}
    (hA : IsPosWeight G A) {n : ℕ} (v : Fin n ≃ V(G)) {k : Fin n}
    {B : splineSubmodule G A} (hB : IsMinimalFlowUp G A v k B) :
    leadingTerm v k B =
      (@lcmGcdFirstZeroPaths _ _ G (Finite.of_equiv _ v)
        (let _ := Finite.of_equiv _ v; finite_edgeSet_of_simple_of_finite G) A _ v k : ℤ) := by
  have hV : Finite V(G) := Finite.of_equiv _ v
  have hE : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  rw [leadingTerm_eq_lcm_lcmGcdPaths G hA v hB,
    ← @lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths _ _ G hV hE A _ v k]

end FirstZeroPaths

end Papers.arxiv_2111_02471

end
