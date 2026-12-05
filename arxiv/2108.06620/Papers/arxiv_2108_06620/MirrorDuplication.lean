module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.ReflectionSymmetry

/-!
# Section 4: Mirror Duplication and Figure 10 (Desargues Configurations)

This module formalizes the mirror-duplication mechanism and Figure 10 (``) from
Section 4 (``, lines 1870--1955) of Schulze, Millar, Mazurek, and Baker
(`arXiv:2108.06620v1`):

* **General mirror-duplication theorem** (line 1870): for any finite $\mathcal{C}_s$-symmetric
  planar bar-joint framework $(G, p)$, reflecting a state of self-stress $\omega$ via
  `edgePermRep hG csMirror` preserves self-stress (`isSelfStress_edgePermRep_csMirror`). If
  $\omega$ is supported on one side of the mirror (more sharply, $\omega(e) \neq 0$ while
  $\omega(\sigma \cdot e) = 0$ for some bar $e$), then $\omega + P_E(\sigma)\omega$ and
  $\omega - P_E(\sigma)\omega$ give nonzero fully-symmetric ($A'$) and anti-symmetric ($A''$)
  self-stresses, forcing $s \ge 2$ (`mirrorDuplicate_selfStress`). When $k = 0$ and
  $e_\sigma = 1$, the symmetry-extended Maxwell rule detects zero multiplicities while both
  $A'$ and $A''$ carry self-stresses and mechanisms
  (`mirrorDuplicate_undetected_of_k_zero_eSigma_one`).
* **Desargues parallel-prism pure condition** (caption of Figure 10, line 1951): whenever the three
  connecting bars of a 6-vertex, 9-bar triangular prism (`triangularPrismGraph`) are parallel, the
  prism admits a nonzero state of self-stress
  (`triangularPrism_exists_nonzero_selfStress_of_parallel`).
* **Certified planar frameworks for Figure 10(a) and Figure 10(b)** (``):
  10-vertex, 17-bar $\mathcal{C}_s$-symmetric frameworks with $k = 0$ and $e_\sigma = 1$.
  Figure 10(a) is proved isostatic (`fig10a_isIsostatic`, $s = m = 0$), while Figure 10(b) carries
  an explicit exact rational left-prism self-stress (`fig10bLeftStress`) whose mirror duplication
  yields exact dimensions $s = m = 2$ with one $A'$ and one $A''$ self-stress and mechanism
  (`fig10b_stress_and_mechanism`, `fig10b_exact_dims`), undetected by the symmetry-extended Maxwell
  count.

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Section 4 (lines 1870--1955):
  - Mirror duplication of a one-sided self-stress (line 1870):
    `isSelfStress_edgePermRep_csMirror`, `mirrorDuplicate_selfStress`,
    `mirrorDuplicate_undetected_of_k_zero_eSigma_one`.
  - Desargues pure condition for the triangular prism (caption, line 1951):
    `cross2`, `triangularPrismGraph`, `triangularPrism_exists_nonzero_selfStress_of_parallel`.
  - Figure 10(a) and Figure 10(b) (``, lines 1872--1952):
    `fig10Graph`, `fig10MulAction`, `fig10aConfig`, `fig10bConfig`, `fig10_counts`,
    `fig10a_isIsostatic`, `fig10bLeftStress`, `fig10b_stress_and_mechanism`, `fig10b_exact_dims`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### General mirror-duplication theorem (Section 4, line 1870) -/

section MirrorDuplication

variable {V : Type*} [Fintype V] [MulAction (DihedralGroup 1) V] {G : SimpleGraph V}

private theorem one_le_finrank_of_mem_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (W : Submodule ℝ M) {x : M} (hx : x ∈ W) (hne : x ≠ 0) :
    1 ≤ Module.finrank ℝ W :=
  Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr
    (nontrivial_iff.mpr ⟨⟨x, hx⟩, 0, fun h ↦ hne (congr_arg Subtype.val h)⟩))

private theorem selfStressDim_eq_csCharAp_add_csCharApp
    (hG : IsGraphSymmetry (DihedralGroup 1) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 1) p) :
    selfStressDim G p =
      Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) +
      Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) := by
  have hsum := isCompleteCharSystem_cs.sum_finrank_isotypicSubmodule_eq
    (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp)
  rw [Fin.sum_univ_two] at hsum
  change Module.finrank ℝ
      (isotypicSubmodule (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp)
        1 csCharAp) +
    Module.finrank ℝ
      (isotypicSubmodule (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp)
        1 csCharApp) =
    Module.finrank ℝ (selfStressSubmodule G p) at hsum
  rw [finrank_isotypicSubmodule_selfStressRep_eq hG (isOrthogonalRepresentation_dihedralPlaneRep 1)
      hp isIdempotentElem_charProjector_csCharAp,
    finrank_isotypicSubmodule_selfStressRep_eq hG (isOrthogonalRepresentation_dihedralPlaneRep 1)
      hp isIdempotentElem_charProjector_csCharApp] at hsum
  rw [selfStressDim_def, ← hsum]

/-- Reflecting any state of self-stress of a $\mathcal{C}_s$-symmetric planar framework via
`edgePermRep hG csMirror` yields another state of self-stress. -/
theorem isSelfStress_edgePermRep_csMirror (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    {ω : G.edgeSet → ℝ} (hω : IsSelfStress G p ω) :
    IsSelfStress G p (edgePermRep hG csMirror ω) :=
  mem_selfStressSubmodule_iff.mp
    (le_comap_selfStressSubmodule_edgePermRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp
      csMirror (mem_selfStressSubmodule_iff.mpr hω))

/-- **Mirror duplication of a one-sided self-stress** (Section 4, line 1870): if a
$\mathcal{C}_s$-symmetric framework carries a self-stress $\omega$ with $\omega(e) \neq 0$ and
$\omega(\sigma \cdot e) = 0$ on some bar $e$, then $\omega + P_E(\sigma)\omega$ and
$\omega - P_E(\sigma)\omega$ are nonzero fully-symmetric ($A'$) and anti-symmetric ($A''$)
self-stresses, giving at least one self-stress in each symmetry block and $s \ge 2$. -/
theorem mirrorDuplicate_selfStress (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    {ω : G.edgeSet → ℝ} (hω : IsSelfStress G p ω)
    (hside : ∃ e : G.edgeSet, ω e ≠ 0 ∧ ω (smulEdge hG csMirror e) = 0) :
    (ω + edgePermRep hG csMirror ω ∈
        selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp ∧
      ω + edgePermRep hG csMirror ω ≠ 0) ∧
    (ω - edgePermRep hG csMirror ω ∈
        selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp ∧
      ω - edgePermRep hG csMirror ω ≠ 0) ∧
    1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
    1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) ∧
    2 ≤ selfStressDim G p := by
  classical
  obtain ⟨e, he_ne, he_zero⟩ := hside
  have hω_mem : ω ∈ selfStressSubmodule G p := mem_selfStressSubmodule_iff.mpr hω
  have hω'_mem : edgePermRep hG csMirror ω ∈ selfStressSubmodule G p :=
    mem_selfStressSubmodule_iff.mpr (isSelfStress_edgePermRep_csMirror hG hp hω)
  have hAp_mem : ω + edgePermRep hG csMirror ω ∈
      selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp := by
    refine ⟨add_mem hω_mem hω'_mem, (mem_isotypicSubmodule_csCharAp_iff hG _).mpr fun e' ↦ ?_⟩
    simp only [Pi.add_apply, edgePermRep_apply, csMirror_inv, ← smulEdge_mul, csMirror_mul_self,
      smulEdge_one]
    ring
  have hApp_mem : ω - edgePermRep hG csMirror ω ∈
      selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp := by
    refine ⟨sub_mem hω_mem hω'_mem, (mem_isotypicSubmodule_csCharApp_iff hG _).mpr fun e' ↦ ?_⟩
    simp only [Pi.sub_apply, edgePermRep_apply, csMirror_inv, ← smulEdge_mul, csMirror_mul_self,
      smulEdge_one]
    ring
  have hAp_ne : ω + edgePermRep hG csMirror ω ≠ 0 := by
    intro h0
    have := congr_fun h0 e
    simp only [Pi.add_apply, Pi.zero_apply, edgePermRep_apply, csMirror_inv, he_zero,
      add_zero] at this
    exact he_ne this
  have hApp_ne : ω - edgePermRep hG csMirror ω ≠ 0 := by
    intro h0
    have := congr_fun h0 e
    simp only [Pi.sub_apply, Pi.zero_apply, edgePermRep_apply, csMirror_inv, he_zero,
      sub_zero] at this
    exact he_ne this
  have h1 : 1 ≤ Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) :=
    one_le_finrank_of_mem_ne_zero _ hAp_mem hAp_ne
  have h2 : 1 ≤ Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) :=
    one_le_finrank_of_mem_ne_zero _ hApp_mem hApp_ne
  have hsum := selfStressDim_eq_csCharAp_add_csCharApp hG hp
  exact ⟨⟨hAp_mem, hAp_ne⟩, ⟨hApp_mem, hApp_ne⟩, h1, h2, by omega⟩

/-- **Undetected mirror-duplicated stresses and mechanisms when $k = 0$ and $e_\sigma = 1$**
(Section 4, line 1870): under $k = 0$ and $e_\sigma = 1$, the symmetry-extended Maxwell rule
returns zero multiplicities in both $A'$ and $A''$, while mirror duplication of any one-sided
self-stress produces at least one $A'$ and one $A''$ self-stress, at least one $A'$ and one $A''$
mechanism, $s \ge 2$, $m \ge 2$, and non-isostaticity. -/
theorem mirrorDuplicate_undetected_of_k_zero_eSigma_one (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G = 0)
    (he : fixedEdgeCount hG csMirror = 1) {ω : G.edgeSet → ℝ} (hω : IsSelfStress G p ω)
    (hside : ∃ e : G.edgeSet, ω e ≠ 0 ∧ ω (smulEdge hG csMirror e) = 0) :
    charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
        csCharAp = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
        csCharApp = 0 ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) ∧
      2 ≤ selfStressDim G p ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharApp) ∧
      2 ≤ mechanismDim G p ∧
      ¬ IsIsostatic G p := by
  have hobs := cs_obs_three_eq_one hG hp hspan hk he
  obtain ⟨_, _, hsAp, hsApp, hs2⟩ := mirrorDuplicate_selfStress hG hp hω hside
  have hdiffAp := cs_finrank_sub_csCharAp_int hG hp hspan
  have hdiffApp := cs_finrank_sub_csCharApp_int hG hp hspan
  have hmax := maxwell_rule G hspan
  rw [hk, he] at hdiffAp hdiffApp
  rw [hk] at hmax
  refine ⟨hobs.1, hobs.2, hsAp, hsApp, hs2, by omega, by omega, by omega, fun hiso ↦ ?_⟩
  rw [isIsostatic_iff] at hiso
  omega

end MirrorDuplication

/-! ### General Desargues parallel-prism pure-condition theorem (Figure 10 caption) -/

section TriangularPrismPureCondition

/-- Signed 2D determinant (cross product) $u_x v_y - u_y v_x$ on `Plane`. -/
noncomputable def cross2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

theorem cross2_def : cross2 = fun u v ↦ u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
theorem cross2_apply (u v : Plane) : cross2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

private def adjOfEdgeList {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  edges.any fun e ↦ (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

private theorem adjOfEdgeList_symm {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    adjOfEdgeList edges i j = adjOfEdgeList edges j i := by
  simp only [adjOfEdgeList]; congr 1; ext e; exact Bool.or_comm _ _

private theorem adjOfEdgeList_diag {n : ℕ} {edges : List (Fin n × Fin n)}
    (hord : edges.all (fun e ↦ decide (e.1 < e.2)) = true) (i : Fin n) :
    adjOfEdgeList edges i i = false := by
  rw [Bool.eq_false_iff]; intro h
  simp only [adjOfEdgeList, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [List.all_eq_true, decide_eq_true_eq] at hord
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact (hord e he).ne (h1.trans h2.symm)

private noncomputable def symWeight {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) :
    G.edgeSet → ℝ :=
  fun e ↦ Sym2.lift ⟨fun i j ↦ if i < j then w i j else w j i, fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp
    · simp [h, not_lt.mpr h.le]⟩ e.1

private theorem symWeight_mk {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → ℝ}
    {i j : Fin n} (hij : i < j) (hmem : s(i, j) ∈ G.edgeSet) :
    symWeight G w ⟨s(i, j), hmem⟩ = w i j := by
  change (if i < j then w i j else w j i) = _; simp [hij]

private def triangularPrismEdges : List (Fin 6 × Fin 6) :=
  [(0, 1), (2, 3), (4, 5), (0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)]

/-- The 6-vertex, 9-bar triangular prism graph with triangles `{0, 2, 4}` and `{1, 3, 5}` joined
by the three connecting bars `(0, 1)`, `(2, 3)`, and `(4, 5)`. -/
def triangularPrismGraph : SimpleGraph (Fin 6) :=
  graphOfBoolAdj (adjOfEdgeList triangularPrismEdges) (adjOfEdgeList_symm triangularPrismEdges)
    (adjOfEdgeList_diag (by decide))

private theorem triangularPrismGraph_adj (i j : Fin 6) :
    triangularPrismGraph.Adj i j ↔ adjOfEdgeList triangularPrismEdges i j = true :=
  graphOfBoolAdj_adj (adjOfEdgeList triangularPrismEdges)
    (adjOfEdgeList_symm triangularPrismEdges) (adjOfEdgeList_diag (by decide)) i j

private instance : DecidableRel triangularPrismGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (triangularPrismGraph_adj i j)

private theorem mem_triangularPrism {i j : Fin 6}
    (h : adjOfEdgeList triangularPrismEdges i j = true) :
    s(i, j) ∈ triangularPrismGraph.edgeSet :=
  (triangularPrismGraph_adj i j).mpr h

private theorem symWeight_apply {n : ℕ} {G : SimpleGraph (Fin n)} (w : Fin n → Fin n → ℝ)
    (u₁ u₂ : Fin n) (h : s(u₁, u₂) ∈ G.edgeSet) :
    symWeight G w ⟨s(u₁, u₂), h⟩ = if u₁ < u₂ then w u₁ u₂ else w u₂ u₁ :=
  rfl

private theorem adjOfEdgeList_prism_iff (i j : Fin 6) :
    adjOfEdgeList triangularPrismEdges i j = true ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨
      (i = 1 ∧ (j = 0 ∨ j = 3 ∨ j = 5)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
      (i = 3 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨
      (i = 4 ∧ (j = 0 ∨ j = 2 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sum_fin6 (f : Fin 6 → Plane) :
    (∑ j : Fin 6, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.isValue, Fin.reduceSucc, add_zero, add_assoc]

private theorem plane_eq_zero_of_cross2_dot {v w : Plane} (hv : v ≠ 0)
    (hc : cross2 v w = 0) (hd : v 0 * w 0 + v 1 * w 1 = 0) : w = 0 := by
  have hvn : (v 0) ^ 2 + (v 1) ^ 2 ≠ 0 := by
    intro h0
    have h0' : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (by
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> assumption)
  simp only [cross2_apply] at hc
  ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
  · have hmul : ((v 0) ^ 2 + (v 1) ^ 2) * w 0 = 0 := by
      calc _ = v 0 * (v 0 * w 0 + v 1 * w 1) - v 1 * (v 0 * w 1 - v 1 * w 0) := by ring
        _ = 0 := by rw [hd, hc]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hvn
  · have hmul : ((v 0) ^ 2 + (v 1) ^ 2) * w 1 = 0 := by
      calc _ = v 1 * (v 0 * w 0 + v 1 * w 1) + v 0 * (v 0 * w 1 - v 1 * w 0) := by ring
        _ = 0 := by rw [hd, hc]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hvn

private theorem exists_nonzero_selfStress_of_eq_endpoints {V : Type*} [Fintype V]
    {G : SimpleGraph V} (p : V → Plane) {i j : V} (hij : G.Adj i j) (heq : p i = p j) :
    ∃ ω : G.edgeSet → ℝ, ω ≠ 0 ∧ IsSelfStress G p ω := by
  classical
  let e₀ : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr hij⟩
  refine ⟨fun e ↦ if e = e₀ then 1 else 0, fun h0 ↦ ?_, ?_⟩
  · have := congr_fun h0 e₀; simp at this
  · rw [isSelfStress_iff]; intro u
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceDIte, Subtype.ext_iff, e₀]
      by_cases hs : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [heq]
      · simp [hs]
    · simp [huv]

private theorem exists_nonzero_selfStress_triangle {V : Type*} [Fintype V]
    {G : SimpleGraph V} (p : V → Plane) {i j k : V} (hij : G.Adj i j) (hik : G.Adj i k)
    (hjk : G.Adj j k) (hcol : cross2 (p j - p i) (p k - p i) = 0) :
    ∃ ω : G.edgeSet → ℝ, ω ≠ 0 ∧ IsSelfStress G p ω := by
  classical
  by_cases hpij : p i = p j
  · exact exists_nonzero_selfStress_of_eq_endpoints p hij hpij
  have ht : ∃ t : ℝ, p k - p i = t • (p j - p i) := by
    simp only [cross2_apply, PiLp.sub_apply] at hcol
    by_cases h0 : (p j - p i) 0 = 0
    · have h0' : (p j).ofLp 0 - (p i).ofLp 0 = 0 := h0
      have h1 : (p j - p i) 1 ≠ 0 := fun h1 ↦ hpij (by
        ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm)
      have h1' : (p j).ofLp 1 - (p i).ofLp 1 ≠ 0 := h1
      rw [h0', zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcol
      have hki0 : (p k).ofLp 0 - (p i).ofLp 0 = 0 := hcol.resolve_left h1'
      refine ⟨(p k - p i) 1 / (p j - p i) 1, ?_⟩
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
      · simp [h0', hki0]
      · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1]
    · refine ⟨(p k - p i) 0 / (p j - p i) 0, ?_⟩
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
      · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0 ⊢
        field_simp [h0]; linarith
  obtain ⟨t, ht⟩ := ht
  let e1 : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr hij⟩
  let e2 : G.edgeSet := ⟨s(i, k), G.mem_edgeSet.mpr hik⟩
  let e3 : G.edgeSet := ⟨s(j, k), G.mem_edgeSet.mpr hjk⟩
  have h12 : e1 ≠ e2 := fun h ↦ by
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val h) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hjk.ne rfl
    · exact hij.ne rfl
  have h13 : e1 ≠ e3 := fun h ↦ by
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val h) with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · exact hij.ne rfl
    · exact hik.ne rfl
  have h23 : e2 ≠ e3 := fun h ↦ by
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val h) with ⟨h', _⟩ | ⟨_, h'⟩
    · exact hij.ne h'
    · exact hjk.ne h'.symm
  have hs12 : s(i, j) ≠ s(i, k) := fun h ↦ h12 (Subtype.ext h)
  have hs13 : s(i, j) ≠ s(j, k) := fun h ↦ h13 (Subtype.ext h)
  have hs23 : s(i, k) ≠ s(j, k) := fun h ↦ h23 (Subtype.ext h)
  let ω : G.edgeSet → ℝ := fun e ↦
    if e = e1 then t * (t - 1) else if e = e2 then 1 - t else if e = e3 then t else 0
  have hne : ω ≠ 0 := by
    intro h0
    have h2 := congr_fun h0 e2; have h3 := congr_fun h0 e3
    simp only [ω, h12.symm, h13.symm, h23.symm, ↓reduceIte, Pi.zero_apply] at h2 h3
    linarith
  refine ⟨ω, hne, ?_⟩
  have hpk : p k = p i + t • (p j - p i) := eq_add_of_sub_eq' ht
  have heval : ∀ u v : V,
      (if h : G.Adj u v then ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0) • (p u - p v) =
        (if u = i ∧ v = j then (t * (t - 1)) • (p i - p j) else 0) +
        (if u = j ∧ v = i then (t * (t - 1)) • (p j - p i) else 0) +
        (if u = i ∧ v = k then (1 - t) • (p i - p k) else 0) +
        (if u = k ∧ v = i then (1 - t) • (p k - p i) else 0) +
        (if u = j ∧ v = k then t • (p j - p k) else 0) +
        (if u = k ∧ v = j then t • (p k - p j) else 0) := by
    intro u v
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceDIte, ω, Subtype.ext_iff, e1, e2, e3]
      have hne_ij := hij.ne; have hne_ik := hik.ne; have hne_jk := hjk.ne
      by_cases h1 : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [hne_ij, hne_ij.symm, hne_ik, hne_jk]
      · by_cases h2 : s(u, v) = s(i, k)
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hs12.symm, hne_ij, hne_ik, hne_ik.symm, hne_jk.symm]
        · by_cases h3 : s(u, v) = s(j, k)
          · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [hs13.symm, hs23.symm, hne_ij.symm, hne_ik.symm, hne_jk, hne_jk.symm]
          · have n1 : ¬(u = i ∧ v = j) := fun ⟨hu, hv⟩ ↦ h1 (by rw [hu, hv])
            have n2 : ¬(u = j ∧ v = i) := fun ⟨hu, hv⟩ ↦ h1 (by rw [hu, hv, Sym2.eq_swap])
            have n3 : ¬(u = i ∧ v = k) := fun ⟨hu, hv⟩ ↦ h2 (by rw [hu, hv])
            have n4 : ¬(u = k ∧ v = i) := fun ⟨hu, hv⟩ ↦ h2 (by rw [hu, hv, Sym2.eq_swap])
            have n5 : ¬(u = j ∧ v = k) := fun ⟨hu, hv⟩ ↦ h3 (by rw [hu, hv])
            have n6 : ¬(u = k ∧ v = j) := fun ⟨hu, hv⟩ ↦ h3 (by rw [hu, hv, Sym2.eq_swap])
            simp [h1, h2, h3, n1, n2, n3, n4, n5, n6]
    · have n1 : ¬(u = i ∧ v = j) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hij)
      have n2 : ¬(u = j ∧ v = i) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hij.symm)
      have n3 : ¬(u = i ∧ v = k) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hik)
      have n4 : ¬(u = k ∧ v = i) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hik.symm)
      have n5 : ¬(u = j ∧ v = k) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hjk)
      have n6 : ¬(u = k ∧ v = j) := fun ⟨hu, hv⟩ ↦ huv (hu ▸ hv ▸ hjk.symm)
      simp [huv, n1, n2, n3, n4, n5, n6]
  rw [isSelfStress_iff]; intro u
  simp_rw [heval u, Finset.sum_add_distrib]
  have hsum_pair : ∀ (a b : V) (w : Plane),
      (∑ v : V, if u = a ∧ v = b then w else 0) = if u = a then w else 0 := fun a b w ↦ by
    by_cases hua : u = a
    · subst hua; simp
    · simp [hua]
  simp_rw [hsum_pair]
  have hne_ij := hij.ne; have hne_ik := hik.ne; have hne_jk := hjk.ne
  by_cases hui : u = i
  · subst hui; simp only [↓reduceIte, hne_ij, hne_ik, add_zero]
    ext c; simp [hpk]; ring
  · by_cases huj : u = j
    · subst huj; simp only [↓reduceIte, hne_ij.symm, hne_jk, add_zero, zero_add]
      ext c; simp [hpk]; ring
    · by_cases huk : u = k
      · subst huk; simp only [↓reduceIte, hne_ik.symm, hne_jk.symm, add_zero, zero_add]
        ext c; simp [hpk]; ring
      · simp [hui, huj, huk]

/-- **Desargues parallel-prism pure condition** (Figure 10 caption, line 1951): if the three
connecting bars `(0, 1)`, `(2, 3)`, and `(4, 5)` of the triangular prism `triangularPrismGraph`
are mutually parallel, then the framework admits a nonzero state of self-stress. -/
theorem triangularPrism_exists_nonzero_selfStress_of_parallel (p : Fin 6 → Plane)
    (h1 : cross2 (p 0 - p 1) (p 2 - p 3) = 0) (h2 : cross2 (p 0 - p 1) (p 4 - p 5) = 0) :
    ∃ ω : triangularPrismGraph.edgeSet → ℝ, ω ≠ 0 ∧ IsSelfStress triangularPrismGraph p ω := by
  by_cases hp01 : p 0 = p 1
  · exact exists_nonzero_selfStress_of_eq_endpoints p (mem_triangularPrism (by decide)) hp01
  by_cases hp23 : p 2 = p 3
  · exact exists_nonzero_selfStress_of_eq_endpoints p (mem_triangularPrism (by decide)) hp23
  by_cases hp45 : p 4 = p 5
  · exact exists_nonzero_selfStress_of_eq_endpoints p (mem_triangularPrism (by decide)) hp45
  let v : Plane := p 0 - p 1
  have hv : v ≠ 0 := sub_ne_zero.mpr hp01
  have hvn_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    by_contra hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (by
      ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;> assumption)
  let x : Fin 6 → ℝ := fun i ↦ cross2 v (p i)
  let y : Fin 6 → ℝ := fun i ↦ v 0 * p i 0 + v 1 * p i 1
  have hx01 : x 1 = x 0 := by
    have : x 0 - x 1 = cross2 v (p 0 - p 1) := by simp [x, cross2]; ring
    have hv0 : cross2 v (p 0 - p 1) = 0 := by simp [v, cross2]; ring
    linarith
  have hx23 : x 3 = x 2 := by
    have : x 2 - x 3 = cross2 v (p 2 - p 3) := by simp [x, cross2]; ring
    linarith
  have hx45 : x 5 = x 4 := by
    have : x 4 - x 5 = cross2 v (p 4 - p 5) := by simp [x, cross2]; ring
    linarith
  have hdot_ne : ∀ {i j : Fin 6}, p i ≠ p j → cross2 v (p i - p j) = 0 → y i - y j ≠ 0 := by
    intro i j hij hcr hdy
    have hsq_pos : 0 < (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := by
      by_contra hle
      have h0 : p i 0 - p j 0 = 0 := by
        nlinarith [sq_nonneg (p i 0 - p j 0), sq_nonneg (p i 1 - p j 1)]
      have h1' : p i 1 - p j 1 = 0 := by
        nlinarith [sq_nonneg (p i 0 - p j 0), sq_nonneg (p i 1 - p j 1)]
      exact hij (by
        ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1')
    have hlag : ((v 0) ^ 2 + (v 1) ^ 2) * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) =
        (y i - y j) ^ 2 + (cross2 v (p i - p j)) ^ 2 := by
      simp only [y, cross2_apply, PiLp.sub_apply]; ring
    rw [hdy, hcr] at hlag
    nlinarith [mul_pos hvn_pos hsq_pos]
  have hy01 : y 0 - y 1 ≠ 0 := hdot_ne hp01 (by simp [v, cross2]; ring)
  have hy23 : y 2 - y 3 ≠ 0 := hdot_ne hp23 h1
  have hy45 : y 4 - y 5 ≠ 0 := hdot_ne hp45 h2
  set a := x 0; set b := x 2; set c := x 4
  set Δtop := a * (y 4 - y 2) + b * (y 0 - y 4) + c * (y 2 - y 0)
  set Δbot := a * (y 5 - y 3) + b * (y 1 - y 5) + c * (y 3 - y 1)
  by_cases htop : Δtop = 0
  · refine exists_nonzero_selfStress_triangle p (i := 0) (j := 2) (k := 4)
      (mem_triangularPrism (by decide)) (mem_triangularPrism (by decide))
      (mem_triangularPrism (by decide)) ?_
    have hrel : ((v 0) ^ 2 + (v 1) ^ 2) * cross2 (p 2 - p 0) (p 4 - p 0) = Δtop := by
      simp only [Δtop, a, b, c, x, y, cross2_apply, PiLp.sub_apply]; ring
    rw [htop] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hvn_pos.ne'
  by_cases hbot : Δbot = 0
  · refine exists_nonzero_selfStress_triangle p (i := 1) (j := 3) (k := 5)
      (mem_triangularPrism (by decide)) (mem_triangularPrism (by decide))
      (mem_triangularPrism (by decide)) ?_
    have hrel : ((v 0) ^ 2 + (v 1) ^ 2) * cross2 (p 3 - p 1) (p 5 - p 1) = Δbot := by
      have hx1' : a = x 1 := hx01.symm; have hx3' : b = x 3 := hx23.symm
      have hx5' : c = x 5 := hx45.symm
      simp only [Δbot, hx1', hx3', hx5', x, y, cross2_apply, PiLp.sub_apply]; ring
    rw [hbot] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hvn_pos.ne'
  let w : Fin 6 → Fin 6 → ℝ := fun i j ↦
    if i = 0 ∧ j = 1 then -Δbot * Δtop * (b - c) / (y 0 - y 1)
    else if i = 2 ∧ j = 3 then Δbot * Δtop * (a - c) / (y 2 - y 3)
    else if i = 4 ∧ j = 5 then -Δbot * Δtop * (a - b) / (y 4 - y 5)
    else if i = 0 ∧ j = 2 then Δbot * (a - c) * (b - c)
    else if i = 0 ∧ j = 4 then -Δbot * (a - b) * (b - c)
    else if i = 2 ∧ j = 4 then Δbot * (a - b) * (a - c)
    else if i = 1 ∧ j = 3 then -Δtop * (a - c) * (b - c)
    else if i = 1 ∧ j = 5 then Δtop * (a - b) * (b - c)
    else if i = 3 ∧ j = 5 then -Δtop * (a - b) * (a - c)
    else 0
  let ω := symWeight triangularPrismGraph w
  have hne : ω ≠ 0 := by
    intro h0
    have h02 : w 0 2 = 0 := by
      have := congr_fun h0 ⟨s(0, 2), mem_triangularPrism (by decide)⟩
      dsimp only [ω] at this
      rwa [symWeight_mk (i := 0) (j := 2) (by decide) (mem_triangularPrism (by decide)),
        Pi.zero_apply] at this
    have h04 : w 0 4 = 0 := by
      have := congr_fun h0 ⟨s(0, 4), mem_triangularPrism (by decide)⟩
      dsimp only [ω] at this
      rwa [symWeight_mk (i := 0) (j := 4) (by decide) (mem_triangularPrism (by decide)),
        Pi.zero_apply] at this
    have h24 : w 2 4 = 0 := by
      have := congr_fun h0 ⟨s(2, 4), mem_triangularPrism (by decide)⟩
      dsimp only [ω] at this
      rwa [symWeight_mk (i := 2) (j := 4) (by decide) (mem_triangularPrism (by decide)),
        Pi.zero_apply] at this
    simp only [w, Fin.reduceEq, and_false, false_and, ↓reduceIte, and_self] at h02 h04 h24
    have hab : a = b := by
      by_contra hne_ab
      by_cases hbc : b = c
      · have hac : a ≠ c := hbc ▸ hne_ab
        exact mul_ne_zero (mul_ne_zero hbot (sub_ne_zero.mpr hne_ab)) (sub_ne_zero.mpr hac) h24
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hbot (sub_ne_zero.mpr hne_ab))
          (sub_ne_zero.mpr hbc)) (by linarith)
    have hbc : b = c := by
      by_contra hne_bc
      have hac : a ≠ c := hab.symm ▸ hne_bc
      exact mul_ne_zero (mul_ne_zero hbot (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hne_bc) h02
    apply htop; simp only [Δtop, hab, hbc]; ring
  refine ⟨ω, hne, ?_⟩
  have hcheck : ∀ (u : Fin 6) (s : Plane),
      (cross2 v s = 0 ∧ v 0 * s 0 + v 1 * s 1 = 0) → s = 0 :=
    fun _ _ h ↦ plane_eq_zero_of_cross2_dot hv h.1 h.2
  have hadj_ite : ∀ u₁ u₂ : Fin 6,
      (if h : triangularPrismGraph.Adj u₁ u₂ then
        ω ⟨s(u₁, u₂), triangularPrismGraph.mem_edgeSet.mpr h⟩ else 0) =
      if h : adjOfEdgeList triangularPrismEdges u₁ u₂ = true then
        ω ⟨s(u₁, u₂), mem_triangularPrism h⟩ else 0 := by
    intro u₁ u₂
    by_cases h : adjOfEdgeList triangularPrismEdges u₁ u₂ = true
    · have h' : triangularPrismGraph.Adj u₁ u₂ := (triangularPrismGraph_adj u₁ u₂).mpr h
      simp [h, h']
    · have h' : ¬ triangularPrismGraph.Adj u₁ u₂ :=
        fun ha ↦ h ((triangularPrismGraph_adj u₁ u₂).mp ha)
      simp [h, h']
  rw [isSelfStress_iff]; intro i
  refine hcheck i _ ?_
  rcases (by clear * -; decide +revert :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [sum_fin6];
     simp only [hadj_ite, adjOfEdgeList_prism_iff, Fin.reduceEq, or_self, or_false, false_or,
       and_self, and_false, false_and, ↓reduceDIte, zero_smul, add_zero, zero_add];
     dsimp only [ω];
     simp only [symWeight_apply, Fin.reduceLT, ↓reduceIte, w, Fin.reduceEq, and_false, false_and,
       and_self];
     constructor
     · have hcx : ∀ (r₁ r₂ r₃ : ℝ) (i₀ j₁ j₂ j₃ : Fin 6),
           cross2 v (r₁ • (p i₀ - p j₁) + r₂ • (p i₀ - p j₂) + r₃ • (p i₀ - p j₃)) =
             r₁ * (x i₀ - x j₁) + r₂ * (x i₀ - x j₂) + r₃ * (x i₀ - x j₃) := fun _ _ _ _ _ _ _ ↦ by
         simp only [cross2_apply, x, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
           smul_eq_mul]; ring
       rw [hcx]; simp only [hx01, hx23, hx45, a, b, c]; ring
     · have hdy : ∀ (r₁ r₂ r₃ : ℝ) (i₀ j₁ j₂ j₃ : Fin 6),
           v 0 * (r₁ • (p i₀ - p j₁) + r₂ • (p i₀ - p j₂) + r₃ • (p i₀ - p j₃)) 0 +
           v 1 * (r₁ • (p i₀ - p j₁) + r₂ • (p i₀ - p j₂) + r₃ • (p i₀ - p j₃)) 1 =
             r₁ * (y i₀ - y j₁) + r₂ * (y i₀ - y j₂) + r₃ * (y i₀ - y j₃) := fun _ _ _ _ _ _ _ ↦ by
         simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
       rw [hdy]; simp only [Δtop, Δbot]; field_simp [hy01, hy23, hy45]; ring)

end TriangularPrismPureCondition

/-! ### Concrete certified frameworks: Figure 10(a) and Figure 10(b) (``) -/

section Figure10

private def fig10Edges : List (Fin 10 × Fin 10) :=
  [(0, 1),
   (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5),
   (0, 7), (0, 9), (1, 6), (1, 8), (6, 7), (6, 8), (7, 9), (8, 9)]

private def fig10Swap : Fin 10 → Fin 10 := ![0, 1, 6, 7, 8, 9, 2, 3, 4, 5]

private def fig10aInt : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (0, 30), (-8, 23), (-13, 7), (-18, 25), (-18, 2),
    (8, 23), (13, 7), (18, 25), (18, 2)]

private def fig10bInt : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (0, 30), (-10, 23), (-10, 7), (-18, 25), (-18, 2),
    (10, 23), (10, 7), (18, 25), (18, 2)]

private def fig10Adj (i j : Fin 10) : Bool :=
  adjOfEdgeList fig10Edges i j

private theorem fig10Adj_symm (i j : Fin 10) : fig10Adj i j = fig10Adj j i :=
  adjOfEdgeList_symm fig10Edges i j

private theorem fig10Adj_diag (i : Fin 10) : fig10Adj i i = false :=
  adjOfEdgeList_diag (by decide) i

/-- Underlying 10-vertex, 17-bar graph of Figure 10 (``, lines 1889--1906). -/
def fig10Graph : SimpleGraph (Fin 10) :=
  graphOfBoolAdj fig10Adj fig10Adj_symm fig10Adj_diag

private theorem fig10Graph_adj (i j : Fin 10) :
    fig10Graph.Adj i j ↔ fig10Adj i j = true :=
  graphOfBoolAdj_adj fig10Adj fig10Adj_symm fig10Adj_diag i j

private instance : DecidableRel fig10Graph.Adj :=
  fun i j ↦ decidable_of_iff' _ (fig10Graph_adj i j)

private theorem mem_fig10 {i j : Fin 10} (h : fig10Adj i j = true) :
    s(i, j) ∈ fig10Graph.edgeSet :=
  (fig10Graph_adj i j).mpr h

private theorem adjOfEdgeList_fig10_iff (i j : Fin 10) :
    fig10Adj i j = true ↔
      (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9)) ∨
      (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨
      (i = 3 ∧ (j = 0 ∨ j = 2 ∨ j = 5)) ∨
      (i = 4 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
      (i = 6 ∧ (j = 1 ∨ j = 7 ∨ j = 8)) ∨
      (i = 7 ∧ (j = 0 ∨ j = 6 ∨ j = 9)) ∨
      (i = 8 ∧ (j = 1 ∨ j = 6 ∨ j = 9)) ∨
      (i = 9 ∧ (j = 0 ∨ j = 7 ∨ j = 8)) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sum_fin10 (f : Fin 10 → ℝ) :
    (∑ j : Fin 10, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.isValue, Fin.reduceSucc, add_zero, add_assoc]

/-- $\mathcal{C}_s$ reflection action on the 10 vertices of Figure 10. -/
@[instance_reducible]
def fig10MulAction : MulAction (DihedralGroup 1) (Fin 10) where
  smul g i := match g with | .r _ => i | .sr _ => fig10Swap i
  one_smul _ := rfl
  mul_smul g₁ g₂ i := by
    cases g₁ <;> cases g₂
    · rfl
    · rfl
    · rfl
    · exact (by revert i; decide : ∀ x : Fin 10, x = fig10Swap (fig10Swap x)) i

/-- Rational joint coordinates of Figure 10(a) (``, lines 1877--1887). -/
def fig10aCoords : Fin 10 → ℚ × ℚ := fun i ↦ scaledRat 10 (fig10aInt i)

/-- Planar joint configuration of Figure 10(a). -/
noncomputable def fig10aConfig : Fin 10 → Plane := fun i ↦ ratPoint (fig10aCoords i)

/-- Rational joint coordinates of Figure 10(b) (``, lines 1915--1925). -/
def fig10bCoords : Fin 10 → ℚ × ℚ := fun i ↦ scaledRat 10 (fig10bInt i)

/-- Planar joint configuration of Figure 10(b). -/
noncomputable def fig10bConfig : Fin 10 → Plane := fun i ↦ ratPoint (fig10bCoords i)

section Fig10Proofs

attribute [local instance] fig10MulAction

private theorem fig10_csMirror_smul (i : Fin 10) : csMirror • i = fig10Swap i := by
  rw [csMirror_def]; rfl

private def crossZ10 (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def dotZ10 (a b c d : ℤ × ℤ) : ℤ :=
  (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)

private def sepZ10 (a b c d : ℤ × ℤ) : Bool :=
  let s1 := crossZ10 a b c
  let s2 := crossZ10 a b d
  decide ((0 ≤ s1 ∧ 0 ≤ s2 ∧ (0 < s1 ∨ 0 < s2)) ∨
    (s1 ≤ 0 ∧ s2 ≤ 0 ∧ (s1 < 0 ∨ s2 < 0)))

private def disjSegZ10 (a b c d : ℤ × ℤ) : Bool :=
  sepZ10 a b c d || sepZ10 c d a b || decide (crossZ10 a b c = 0 ∧ crossZ10 a b d = 0 ∧
    ((dotZ10 c a b a ≤ 0 ∧ dotZ10 d a b a ≤ 0) ∨
     (0 ≤ dotZ10 c b b a ∧ 0 ≤ dotZ10 d b b a)))

private def checkPlanar10 (z : Fin 10 → ℤ × ℤ) : Bool :=
  ((List.finRange 10).all fun i ↦
    (List.finRange 10).all fun j ↦ (i == j) || decide (z i ≠ z j)) &&
  decide (crossZ10 (z 0) (z 1) (z 2) ≠ 0) &&
  (fig10Edges.all fun e ↦ (List.finRange 10).all fun k ↦
    decide (crossZ10 (z e.1) (z e.2) (z k) ≠ 0 ∨
      0 ≤ dotZ10 (z k) (z e.1) (z k) (z e.2))) &&
  (fig10Edges.all fun e₁ ↦ fig10Edges.all fun e₂ ↦
    (e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1) ||
      disjSegZ10 (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2))

private noncomputable def intPoint10 (a : ℤ × ℤ) : Plane := ratPoint (a.1, a.2)

private theorem mem_openSeg_intPoint10 {a b : ℤ × ℤ} {x : Plane}
    (hx : x ∈ openSegment ℝ (intPoint10 a) (intPoint10 b)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x 0 = (1 - t) * a.1 + t * b.1 ∧ x 1 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨t, ht0, ht1, by simp [intPoint10, AffineMap.lineMap_apply_module],
    by simp [intPoint10, AffineMap.lineMap_apply_module]⟩

private theorem sq_sum_pos_of_neZ10 {a b : ℤ × ℤ} (hab : a ≠ b) :
    0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
  by_contra hle
  have h1 : (b.1 : ℝ) - a.1 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  have h2 : (b.2 : ℝ) - a.2 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  exact hab (Prod.ext (Int.cast_injective (sub_eq_zero.mp h1)).symm
    (Int.cast_injective (sub_eq_zero.mp h2)).symm)

private theorem not_sepZ10_of_inter {a b c d : ℤ × ℤ} {x : Plane}
    (hab : x ∈ openSegment ℝ (intPoint10 a) (intPoint10 b))
    (hcd : x ∈ openSegment ℝ (intPoint10 c) (intPoint10 d)) : sepZ10 a b c d = false := by
  by_contra htr
  have hs := Bool.eq_true_of_not_eq_false htr
  obtain ⟨t, _, _, htx0, htx1⟩ := mem_openSeg_intPoint10 hab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_intPoint10 hcd
  have hzero : (1 - s) * (crossZ10 a b c : ℝ) + s * (crossZ10 a b d : ℝ) = 0 := by
    calc (1 - s) * (crossZ10 a b c : ℝ) + s * (crossZ10 a b d : ℝ)
      _ = ((b.1 : ℝ) - a.1) * (x 1 - a.2) - ((b.2 : ℝ) - a.2) * (x 0 - a.1) := by
          simp only [crossZ10, Int.cast_sub, Int.cast_mul]; rw [hsx0, hsx1]; ring
      _ = 0 := by rw [htx0, htx1]; ring
  simp only [sepZ10, decide_eq_true_eq] at hs
  rcases hs with ⟨h1, h2, hp | hp⟩ | ⟨h1, h2, hn | hn⟩
  · nlinarith [show (0 : ℝ) ≤ crossZ10 a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ10 a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ10 a b c by exact_mod_cast hp]
  · nlinarith [show (0 : ℝ) ≤ crossZ10 a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ10 a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ10 a b d by exact_mod_cast hp]
  · nlinarith [show (crossZ10 a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ10 a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ10 a b c : ℝ) < 0 by exact_mod_cast hn]
  · nlinarith [show (crossZ10 a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ10 a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ10 a b d : ℝ) < 0 by exact_mod_cast hn]

private theorem isPlanar_fig10 (z : Fin 10 → ℤ × ℤ) (hchk : checkPlanar10 z = true) :
    IsPlanarFramework fig10Graph (fun i ↦ ratPoint (scaledRat 10 (z i))) := by
  simp only [checkPlanar10, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hinj_raw, hcross⟩, hvtx⟩, hedge⟩
  have hdR : (10 : ℝ) ≠ 0 := by norm_num
  set p : Fin 10 → Plane := fun i ↦ ratPoint (scaledRat 10 (z i))
  set p₀ : Fin 10 → Plane := fun i ↦ intPoint10 (z i)
  have hp_smul : ∀ i : Fin 10, p i = (10 : ℝ)⁻¹ • p₀ i := fun i ↦ by
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, p₀, intPoint10, scaledRat_fst, scaledRat_snd, div_eq_inv_mul]
  have hinjZ : ∀ i j : Fin 10, i ≠ j → z i ≠ z j := fun i j hne ↦
    (hinj_raw i (List.mem_finRange i) j (List.mem_finRange j)).resolve_left hne
  have hinj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have h0 : p₀ i = p₀ j := smul_right_injective Plane (inv_ne_zero hdR)
      (show (10 : ℝ)⁻¹ • p₀ i = (10 : ℝ)⁻¹ • p₀ j by rw [← hp_smul, ← hp_smul, hij])
    have hq := ratPoint_injective h0
    exact hinjZ i j hne (Prod.ext (Int.cast_injective (congr_arg Prod.fst hq))
      (Int.cast_injective (congr_arg Prod.snd hq)))
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]; intro w _
    set D : ℝ := (crossZ10 (z 0) (z 1) (z 2) : ℝ)
    have hdet : D ≠ 0 := Int.cast_ne_zero.mpr hcross
    let w' : Plane := (10 : ℝ) • w
    set α : ℝ := ((w' 0 - (z 0).1) * ((z 2).2 - (z 0).2) -
      (w' 1 - (z 0).2) * ((z 2).1 - (z 0).1)) / D
    set β : ℝ := (((z 1).1 - (z 0).1) * (w' 1 - (z 0).2) -
      ((z 1).2 - (z 0).2) * (w' 0 - (z 0).1)) / D
    let idx : Fin 3 → Fin 10 := ![0, 1, 2]
    let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
    have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p 0)]
      ext c
      simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change ((1 - α - β) * (p 0 c - p 0 c) + α * (p 1 c - p 0 c) +
        β * (p 2 c - p 0 c)) + p 0 c = w c
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
        (simp only [p, ratPoint_apply_zero, ratPoint_apply_one, scaledRat_fst, scaledRat_snd,
          Rat.cast_div, Rat.cast_intCast, α, β, w', PiLp.smul_apply, smul_eq_mul];
         field_simp [hdet, hdR]; simp only [D, crossZ10, Int.cast_sub, Int.cast_mul]; ring)
    exact hw_eq ▸ affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
      (affineCombination_mem_affineSpan hw_sum (p ∘ idx))
  have hmem_seg : ∀ {i j : Fin 10} {x : Plane},
      x ∈ openSegment ℝ (p i) (p j) → (10 : ℝ) • x ∈ openSegment ℝ (p₀ i) (p₀ j) := by
    intro i j x hx; rw [hp_smul i, hp_smul j] at hx
    simp only [openSegment_eq_image_lineMap, Set.mem_image, AffineMap.lineMap_apply_module] at hx ⊢
    obtain ⟨t, ht, htx⟩ := hx; refine ⟨t, ht, ?_⟩
    rw [← htx, smul_add, smul_comm (10 : ℝ) (1 - t), smul_comm (10 : ℝ) t,
      smul_inv_smul₀ hdR, smul_inv_smul₀ hdR]
  have edge_mem : ∀ {u v : Fin 10}, fig10Graph.Adj u v →
      ∃ e ∈ fig10Edges, e.1 ≠ e.2 ∧ (s(u, v) : Sym2 (Fin 10)) = s(e.1, e.2) ∧
        openSegment ℝ (p₀ u) (p₀ v) = openSegment ℝ (p₀ e.1) (p₀ e.2) := by
    intro u v huv
    have hadj : adjOfEdgeList fig10Edges u v = true := (fig10Graph_adj u v).mp huv
    simp only [adjOfEdgeList, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hadj
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
    · exact ⟨e, he, huv.ne, rfl, rfl⟩
    · exact ⟨e, he, huv.ne.symm, Sym2.eq_swap, openSegment_symm ℝ _ _⟩
  rw [isPlanarFramework_iff]; refine ⟨hinj, hspan, isNonCrossingBars_iff.mpr ⟨?_, ?_⟩⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne_sym
    obtain ⟨e₁, he₁, hne₁, hs₁, hseg₁⟩ := edge_mem h₁
    obtain ⟨e₂, he₂, _, hs₂, hseg₂⟩ := edge_mem h₂
    have hdisjZ : disjSegZ10 (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2) = true := by
      have hd_edge := hedge e₁ he₁ e₂ he₂
      have hn1 : ¬ (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) := fun ⟨h1, h2⟩ ↦
        hne_sym (hs₁.trans ((by rw [h1, h2] : (s(e₁.1, e₁.2) : Sym2 (Fin 10)) =
          s(e₂.1, e₂.2)).trans hs₂.symm))
      have hn2 : ¬ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1) := fun ⟨h1, h2⟩ ↦
        hne_sym (hs₁.trans ((by rw [h1, h2]; exact Sym2.eq_swap :
          (s(e₁.1, e₁.2) : Sym2 (Fin 10)) = s(e₂.1, e₂.2)).trans hs₂.symm))
      exact hd_edge.resolve_left (by tauto)
    rw [Set.disjoint_left]; intro y hy1 hy2
    have hx1 : (10 : ℝ) • y ∈ openSegment ℝ (p₀ e₁.1) (p₀ e₁.2) := hseg₁ ▸ hmem_seg hy1
    have hx2 : (10 : ℝ) • y ∈ openSegment ℝ (p₀ e₂.1) (p₀ e₂.2) := hseg₂ ▸ hmem_seg hy2
    set x := (10 : ℝ) • y
    have hf1 := not_sepZ10_of_inter hx1 hx2; have hf2 := not_sepZ10_of_inter hx2 hx1
    simp only [disjSegZ10, hf1, hf2, Bool.false_or, decide_eq_true_eq] at hdisjZ
    obtain ⟨t, ht0, _, htx0, htx1⟩ := mem_openSeg_intPoint10 hx1
    obtain ⟨s, _, _, hsx0, hsx1⟩ := mem_openSeg_intPoint10 hx2
    have hsq := sq_sum_pos_of_neZ10 (hinjZ e₁.1 e₁.2 hne₁)
    rcases hdisjZ.2.2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
    · have hpos : (1 - s) * (dotZ10 (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ10 (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) =
          t * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.1).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.1).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ10, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      nlinarith [mul_pos ht0 hsq,
        show (dotZ10 (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hc,
        show (dotZ10 (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hd']
    · have hneg : (1 - s) * (dotZ10 (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ10 (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) =
          -(1 - t) * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.2).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.2).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ10, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      have h1t : 0 < 1 - t := by linarith
      nlinarith [mul_pos h1t hsq,
        show (0 : ℝ) ≤ dotZ10 (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hc,
        show (0 : ℝ) ≤ dotZ10 (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hd']
  · intro u v k huv hmem
    obtain ⟨e, he, hne_e, _, hseg⟩ := edge_mem huv
    have hmem₀ : p₀ k ∈ openSegment ℝ (p₀ e.1) (p₀ e.2) := by
      have := hseg ▸ hmem_seg hmem
      rwa [hp_smul k, smul_inv_smul₀ hdR] at this
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSeg_intPoint10 hmem₀
    simp only [p₀, intPoint10, ratPoint_apply_zero, ratPoint_apply_one,
      Rat.cast_intCast] at hx0 hx1
    have hcr0 : crossZ10 (z e.1) (z e.2) (z k) = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by
      simp only [crossZ10, Int.cast_sub, Int.cast_mul]; rw [hx0, hx1]; ring)
    have hdot_neg : ((dotZ10 (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) < 0 := by
      have heq : ((dotZ10 (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) =
          -t * (1 - t) * (((z e.2).1 - (z e.1).1) ^ 2 + ((z e.2).2 - (z e.1).2) ^ 2) := by
        simp only [dotZ10, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hx0, hx1]; ring
      rw [heq]; have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      nlinarith [mul_pos ht_pos (sq_sum_pos_of_neZ10 (hinjZ e.1 e.2 hne_e))]
    rcases hvtx e he k (List.mem_finRange k) with hne0 | hge0
    · exact hne0 hcr0
    · exact not_lt_of_ge (by exact_mod_cast hge0) hdot_neg

private theorem fig10_isEquivariant_of_swap (z : Fin 10 → ℤ × ℤ)
    (hz : ∀ i : Fin 10, z (fig10Swap i) = (-(z i).1, (z i).2)) :
    IsEquivariantConfig (dihedralPlaneRep 1) (fun i ↦ ratPoint (scaledRat 10 (z i))) := by
  rw [isEquivariantConfig_iff]; intro g i
  have h0 : dihedralAngle 1 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  cases g with
  | r k => rw [Subsingleton.elim k 0, dihedralPlaneRep_r, h0, rotPlane_zero]; rfl
  | sr k =>
    rw [Subsingleton.elim k 0, dihedralPlaneRep_sr, h0]
    change ratPoint (scaledRat 10 (z (fig10Swap i))) =
      reflPlane 0 (ratPoint (scaledRat 10 (z i)))
    rw [hz i]; ext c
    rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [scaledRat_fst, scaledRat_snd, neg_div]

/-- Figure 10(a) is a valid non-crossing planar framework. -/
theorem fig10a_isPlanarFramework : IsPlanarFramework fig10Graph fig10aConfig :=
  isPlanar_fig10 fig10aInt (by decide)

/-- Figure 10(b) is a valid non-crossing planar framework. -/
theorem fig10b_isPlanarFramework : IsPlanarFramework fig10Graph fig10bConfig :=
  isPlanar_fig10 fig10bInt (by decide)

/-- `fig10Graph` has $\mathcal{C}_s$ reflection graph symmetry. -/
theorem fig10_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig10Graph := by
  rw [isGraphSymmetry_iff]; intro g u v huv
  cases g with
  | r _ => exact huv
  | sr _ =>
    rw [fig10Graph_adj] at huv ⊢
    have hcheck : ∀ a b : Fin 10, fig10Adj a b = true →
        fig10Adj (fig10Swap a) (fig10Swap b) = true := by decide
    exact hcheck u v huv

/-- Figure 10(a) is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig10a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig10aConfig :=
  fig10_isEquivariant_of_swap fig10aInt (by decide)

/-- Figure 10(b) is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig10b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig10bConfig :=
  fig10_isEquivariant_of_swap fig10bInt (by decide)

private def fig10UpperEdges : Finset (Fin 10 × Fin 10) :=
  Finset.univ.filter fun p ↦ decide (p.1 < p.2) && fig10Adj p.1 p.2

private def fig10UpperToEdge (p : fig10UpperEdges) : fig10Graph.edgeSet :=
  ⟨s(p.1.1, p.1.2), by
    have hp := (Finset.mem_filter.mp p.2).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact mem_fig10 hp.2⟩

private theorem bijective_fig10UpperToEdge : Function.Bijective fig10UpperToEdge := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (lt_asymm h1.1 h2.1)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : fig10Adj u v = true := (fig10Graph_adj u v).mp (fig10Graph.mem_edgeSet.mp he)
      have hne : u ≠ v := (fig10Graph.mem_edgeSet.mp he).ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt, hadj]⟩⟩, rfl⟩
      · exact ⟨⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [hgt, fig10Adj_symm v u, hadj]⟩⟩,
          Subtype.ext Sym2.eq_swap⟩

/-- Combinatorial counts for Figure 10: $e = 17$, $k = 0$, and $e_\sigma = 1$. -/
theorem fig10_counts :
    Nat.card fig10Graph.edgeSet = 17 ∧
      freedomNumber fig10Graph = 0 ∧
      fixedEdgeCount fig10_isGraphSymmetry csMirror = 1 := by
  let _ : Fintype fig10Graph.edgeSet := Fintype.ofFinite fig10Graph.edgeSet
  let _ : DecidableEq fig10Graph.edgeSet := Classical.decEq fig10Graph.edgeSet
  have hcard_upper : fig10UpperEdges.card = 17 := by decide
  have hcard : Nat.card fig10Graph.edgeSet = 17 := by
    rw [Nat.card_congr (Equiv.ofBijective _ bijective_fig10UpperToEdge).symm,
      Nat.card_eq_fintype_card, Fintype.card_coe, hcard_upper]
  have hk : freedomNumber fig10Graph = 0 := by
    rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  have hfix : fixedEdgeCount fig10_isGraphSymmetry csMirror = 1 := by
    rw [fixedEdgeCount_eq_card_filter]
    have hbij : (Finset.univ.filter fun e : fig10Graph.edgeSet ↦
        smulEdge fig10_isGraphSymmetry csMirror e = e).card =
        (fig10UpperEdges.filter fun p ↦
          (decide (fig10Swap p.1 = p.1) && decide (fig10Swap p.2 = p.2)) ||
          (decide (fig10Swap p.1 = p.2) && decide (fig10Swap p.2 = p.1))).card := by
      rw [eq_comm]
      refine Finset.card_bij (fun p hp ↦ fig10UpperToEdge ⟨p, (Finset.mem_filter.mp hp).1⟩)
        (fun p hp ↦ ?_) (fun _ _ _ _ heq ↦ congr_arg Subtype.val (bijective_fig10UpperToEdge.1 heq))
        (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases p with ⟨i, j⟩
        change smulEdge fig10_isGraphSymmetry csMirror ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩
        rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff]
        simpa [fig10_csMirror_smul, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hp.2
      · obtain ⟨⟨⟨i, j⟩, hp_mem⟩, rfl⟩ := bijective_fig10UpperToEdge.2 e
        refine ⟨(i, j), Finset.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
        have hfix_e := (Finset.mem_filter.mp he).2
        change smulEdge fig10_isGraphSymmetry csMirror ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩ at hfix_e
        rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff] at hfix_e
        simpa [fig10_csMirror_smul, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] using hfix_e
    rw [hbij]
    decide
  exact ⟨hcard, hk, hfix⟩

private theorem plane_sum_apply {α : Type*} (s : Finset α) (f : α → Plane) (c : Fin 2) :
    (∑ j ∈ s, f j) c = ∑ j ∈ s, f j c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem fig10_isSelfStress_iff (z : Fin 10 → ℤ × ℤ) (ω : fig10Graph.edgeSet → ℝ) :
    IsSelfStress fig10Graph (fun i ↦ ratPoint (scaledRat 10 (z i))) ω ↔
      ∀ (i : Fin 10) (c : Fin 2), ∑ j : Fin 10,
        (if h : fig10Adj i j = true then
          if _ : i ≤ j then
            ω ⟨s(i, j), mem_fig10 h⟩
          else
            ω ⟨s(j, i), mem_fig10 (fig10Adj_symm i j ▸ h)⟩
        else 0) * (if c = 0 then ((z i).1 - (z j).1 : ℝ) else ((z i).2 - (z j).2 : ℝ)) = 0 := by
  have hdR : (10 : ℝ) ≠ 0 := by norm_num
  have hsc : ∀ i c, (10 : ℝ) * (∑ j : Fin 10,
      (if h : fig10Graph.Adj i j then ω ⟨s(i, j), fig10Graph.mem_edgeSet.mpr h⟩ else 0) •
        (ratPoint (scaledRat 10 (z i)) - ratPoint (scaledRat 10 (z j)))) c =
      ∑ j : Fin 10, (if h : fig10Adj i j = true then
          if _ : i ≤ j then
            ω ⟨s(i, j), mem_fig10 h⟩
          else
            ω ⟨s(j, i), mem_fig10 (fig10Adj_symm i j ▸ h)⟩
        else 0) * (if c = 0 then ((z i).1 - (z j).1 : ℝ) else ((z i).2 - (z j).2 : ℝ)) := by
    intro i c; rw [plane_sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : fig10Graph.Adj i j ↔ fig10Adj i j = true := fig10Graph_adj i j
    by_cases h2 : fig10Adj i j = true
    · have h1 := hiff.mpr h2
      by_cases hij : i ≤ j
      · have hω : ω ⟨s(i, j), fig10Graph.mem_edgeSet.mpr h1⟩ = ω ⟨s(i, j), mem_fig10 h2⟩ := rfl
        simp only [h1, h2, hij, ↓reduceDIte, hω]
        rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
          (simp [scaledRat_fst, scaledRat_snd]; field_simp [hdR])
      · have hω : ω ⟨s(i, j), fig10Graph.mem_edgeSet.mpr h1⟩ =
            ω ⟨s(j, i), mem_fig10 (fig10Adj_symm i j ▸ h2)⟩ :=
          congr_arg ω (Subtype.ext (Sym2.eq_swap : (s(i, j) : Sym2 (Fin 10)) = s(j, i)))
        simp only [h1, h2, hij, ↓reduceDIte, hω]
        rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
          (simp [scaledRat_fst, scaledRat_snd]; field_simp [hdR])
    · have h1 : ¬fig10Graph.Adj i j := fun ha ↦ h2 (hiff.mp ha)
      simp [h1, h2]
  rw [isSelfStress_iff]; refine ⟨fun hω i c ↦ ?_, fun hsum i ↦ ?_⟩
  · rw [← hsc]
    simpa only [PiLp.zero_apply, mul_zero] using congr_arg (fun x : Plane ↦ (10 : ℝ) * x c) (hω i)
  · ext c; exact (mul_eq_zero.mp ((hsc i c).trans (hsum i c))).resolve_left hdR

private theorem fig10_edge_eq_zero_of_forall {ω : fig10Graph.edgeSet → ℝ}
    (hmem : ∀ p (hp : p ∈ fig10Edges), ω ⟨s(p.1, p.2), mem_fig10
      (by simp only [fig10Adj, adjOfEdgeList, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            beq_iff_eq]; exact ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)⟩ = 0) : ω = 0 := by
  ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hadj : adjOfEdgeList fig10Edges u v = true :=
      (fig10Graph_adj u v).mp (fig10Graph.mem_edgeSet.mp he)
    simp only [adjOfEdgeList, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hadj
    rcases hadj with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hmem p hp
    · exact (congr_arg ω (Subtype.ext Sym2.eq_swap)).trans (hmem p hp)

private theorem fig10a_selfStress_eq_zero {ω : fig10Graph.edgeSet → ℝ}
    (hω : IsSelfStress fig10Graph fig10aConfig ω) : ω = 0 := by
  have hsum := (fig10_isSelfStress_iff fig10aInt ω).mp hω
  have h0y := hsum 0 1
  have h2x := hsum 2 0; have h2y := hsum 2 1
  have h3x := hsum 3 0; have h3y := hsum 3 1
  have h4x := hsum 4 0; have h4y := hsum 4 1
  have h5x := hsum 5 0; have h5y := hsum 5 1
  have h6x := hsum 6 0; have h6y := hsum 6 1
  have h7x := hsum 7 0; have h7y := hsum 7 1
  have h8x := hsum 8 0; have h8y := hsum 8 1
  have h9x := hsum 9 0; have h9y := hsum 9 1
  simp only [sum_fin10, adjOfEdgeList_fig10_iff, Fin.reduceEq, Fin.reduceLE, or_self, or_false,
    false_or, and_self, and_false, false_and, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero,
    zero_add, fig10aInt] at h0y h2x h2y h3x h3y h4x h4y h5x h5y h6x h6y h7x h7y h8x h8y h9x h9y
  norm_num at h0y h2x h2y h3x h3y h4x h4y h5x h5y h6x h6y h7x h7y h8x h8y h9x h9y
  refine fig10_edge_eq_zero_of_forall fun p hp ↦ ?_
  simp only [fig10Edges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> linarith

/-- **Figure 10(a) (``) is isostatic** ($s = 0$ and $m = 0$). -/
theorem fig10a_isIsostatic : IsIsostatic fig10Graph fig10aConfig := by
  have hs0 : selfStressDim fig10Graph fig10aConfig = 0 := by
    rw [selfStressDim_def, finrank_zero_iff_forall_zero]
    exact fun ⟨ω, hω⟩ ↦ Subtype.ext (fig10a_selfStress_eq_zero (mem_selfStressSubmodule_iff.mp hω))
  have hm := maxwell_rule fig10Graph fig10a_isPlanarFramework.affineSpan_eq_top
  rw [fig10_counts.2.1, hs0] at hm
  rw [isIsostatic_iff]; exact ⟨by omega, hs0⟩

private noncomputable def fig10bLeftWeight : Fin 10 → Fin 10 → ℝ := fun i j ↦
  if i = 0 ∧ j = 1 then -(4028 : ℝ) / 15
  else if i = 0 ∧ j = 3 then 1368
  else if i = 0 ∧ j = 5 then -760
  else if i = 1 ∧ j = 2 then 1908
  else if i = 1 ∧ j = 4 then -1060
  else if i = 2 ∧ j = 3 then (9063 : ℝ) / 8
  else if i = 2 ∧ j = 4 then 2385
  else if i = 3 ∧ j = 5 then 1710
  else if i = 4 ∧ j = 5 then -(10070 : ℝ) / 23
  else 0

/-- Exact rational self-stress supported on the left Desargues triangular prism `{0, 1, 2, 3, 4, 5}`
of Figure 10(b), vanishing identically on all eight right-hand bars. -/
noncomputable def fig10bLeftStress : fig10Graph.edgeSet → ℝ :=
  symWeight fig10Graph fig10bLeftWeight

private theorem fig10bLeftStress_eq (u₁ u₂ : Fin 10) (h : s(u₁, u₂) ∈ fig10Graph.edgeSet) :
    fig10bLeftStress ⟨s(u₁, u₂), h⟩ =
      if u₁ < u₂ then fig10bLeftWeight u₁ u₂ else fig10bLeftWeight u₂ u₁ :=
  rfl

/-- `fig10bLeftStress` is a state of self-stress of Figure 10(b). -/
theorem fig10bLeftStress_isSelfStress :
    IsSelfStress fig10Graph fig10bConfig fig10bLeftStress := by
  change IsSelfStress fig10Graph (fun i ↦ ratPoint (scaledRat 10 (fig10bInt i))) fig10bLeftStress
  rw [fig10_isSelfStress_iff]
  intro i c
  fin_cases i <;> fin_cases c <;>
    (simp only [sum_fin10, adjOfEdgeList_fig10_iff, Fin.reduceEq, or_self, or_false, false_or,
      and_false, false_and, ↓reduceIte, fig10bInt, fig10bLeftStress_eq, fig10bLeftWeight];
     norm_num)

/-- **Figure 10(b) (``, lines 1870--1952)**: although $k = 0$ and $e_\sigma = 1$
give zero symmetry-detected multiplicities in both $A'$ and $A''$, mirror duplication of the
left-prism Desargues self-stress produces both an $A'$ and an $A''$ self-stress, both an $A'$ and
an $A''$ mechanism, $s \ge 2$, $m \ge 2$, and non-isostaticity. -/
theorem fig10b_stress_and_mechanism :
    charCoeff (fun g ↦
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig).character g -
        (selfStressRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig).character g) csCharAp = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig).character g -
        (selfStressRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig).character g) csCharApp = 0 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig10Graph fig10bConfig ⊓
        isotypicSubmodule (edgePermRep fig10_isGraphSymmetry) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig10Graph fig10bConfig ⊓
        isotypicSubmodule (edgePermRep fig10_isGraphSymmetry) 1 csCharApp) ∧
      2 ≤ selfStressDim fig10Graph fig10bConfig ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig) 1 csCharApp) ∧
      2 ≤ mechanismDim fig10Graph fig10bConfig ∧
      ¬ IsIsostatic fig10Graph fig10bConfig := by
  refine mirrorDuplicate_undetected_of_k_zero_eSigma_one fig10_isGraphSymmetry
    fig10b_isEquivariantConfig fig10b_isPlanarFramework.affineSpan_eq_top
    fig10_counts.2.1 fig10_counts.2.2 fig10bLeftStress_isSelfStress ?_
  refine ⟨⟨s(2, 4), mem_fig10 (by decide)⟩, ?_, ?_⟩
  · rw [fig10bLeftStress, symWeight_mk (i := 2) (j := 4) (by decide) (mem_fig10 (by decide))]
    simp only [fig10bLeftWeight, Fin.reduceEq, and_false, false_and, ↓reduceIte, and_self]
    norm_num
  · have hsmul : smulEdge fig10_isGraphSymmetry csMirror ⟨s(2, 4), mem_fig10 (by decide)⟩ =
        ⟨s(6, 8), mem_fig10 (by decide)⟩ := by
      ext; simp [smulEdge_mk, fig10_csMirror_smul]; rfl
    rw [hsmul, fig10bLeftStress, symWeight_mk (i := 6) (j := 8) (by decide) (mem_fig10 (by decide))]
    simp only [fig10bLeftWeight, Fin.reduceEq, and_false, ↓reduceIte]

private theorem fig10b_selfStress_eq_zero_of_two_zero {ω : fig10Graph.edgeSet → ℝ}
    (hω : IsSelfStress fig10Graph fig10bConfig ω)
    (h24 : ω ⟨s(2, 4), mem_fig10 (by decide)⟩ = 0)
    (h68 : ω ⟨s(6, 8), mem_fig10 (by decide)⟩ = 0) : ω = 0 := by
  have hsum := (fig10_isSelfStress_iff fig10bInt ω).mp hω
  have h0y := hsum 0 1
  have h2x := hsum 2 0; have h2y := hsum 2 1
  have h3x := hsum 3 0; have h3y := hsum 3 1
  have h4x := hsum 4 0; have h4y := hsum 4 1
  have h5x := hsum 5 0; have h5y := hsum 5 1
  have h6x := hsum 6 0; have h6y := hsum 6 1
  have h7x := hsum 7 0; have h7y := hsum 7 1
  have h8x := hsum 8 0; have h8y := hsum 8 1
  have h9x := hsum 9 0; have h9y := hsum 9 1
  simp only [sum_fin10, adjOfEdgeList_fig10_iff, Fin.reduceEq, Fin.reduceLE, or_self, or_false,
    false_or, and_self, and_false, false_and, ↓reduceDIte, ↓reduceIte, zero_mul, add_zero,
    zero_add, fig10bInt] at h0y h2x h2y h3x h3y h4x h4y h5x h5y h6x h6y h7x h7y h8x h8y h9x h9y
  norm_num at h0y h2x h2y h3x h3y h4x h4y h5x h5y h6x h6y h7x h7y h8x h8y h9x h9y
  refine fig10_edge_eq_zero_of_forall fun p hp ↦ ?_
  simp only [fig10Edges, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> linarith

/-- **Exact dimensions for Figure 10(b) (``)**: $s = 2$ and $m = 2$, splitting
exactly as one $A'$ and one $A''$ self-stress and one $A'$ and one $A''$ mechanism. -/
theorem fig10b_exact_dims :
    selfStressDim fig10Graph fig10bConfig = 2 ∧
      mechanismDim fig10Graph fig10bConfig = 2 ∧
      Module.finrank ℝ ↥(selfStressSubmodule fig10Graph fig10bConfig ⊓
        isotypicSubmodule (edgePermRep fig10_isGraphSymmetry) 1 csCharAp) = 1 ∧
      Module.finrank ℝ ↥(selfStressSubmodule fig10Graph fig10bConfig ⊓
        isotypicSubmodule (edgePermRep fig10_isGraphSymmetry) 1 csCharApp) = 1 ∧
      Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig) 1 csCharAp) = 1 ∧
      Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig10_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig10b_isEquivariantConfig) 1 csCharApp) = 1 := by
  let φ : selfStressSubmodule fig10Graph fig10bConfig →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun ω ↦ ![ω.1 ⟨s(2, 4), mem_fig10 (by decide)⟩,
          ω.1 ⟨s(6, 8), mem_fig10 (by decide)⟩]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ω, hω⟩ h0
    apply Subtype.ext
    exact fig10b_selfStress_eq_zero_of_two_zero (mem_selfStressSubmodule_iff.mp hω)
      (congr_fun h0 0) (congr_fun h0 1)
  have hs_le : selfStressDim fig10Graph fig10bConfig ≤ 2 := by
    rw [selfStressDim_def]
    calc Module.finrank ℝ (selfStressSubmodule fig10Graph fig10bConfig)
        ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = 2 := by simp
  have hmain := fig10b_stress_and_mechanism
  have hsum := selfStressDim_eq_csCharAp_add_csCharApp fig10_isGraphSymmetry
    fig10b_isEquivariantConfig
  have hmax := maxwell_rule fig10Graph fig10b_isPlanarFramework.affineSpan_eq_top
  have hdiffAp := cs_finrank_sub_csCharAp_int fig10_isGraphSymmetry fig10b_isEquivariantConfig
    fig10b_isPlanarFramework.affineSpan_eq_top
  have hdiffApp := cs_finrank_sub_csCharApp_int fig10_isGraphSymmetry fig10b_isEquivariantConfig
    fig10b_isPlanarFramework.affineSpan_eq_top
  rw [fig10_counts.2.1, fig10_counts.2.2] at hdiffAp hdiffApp
  rw [fig10_counts.2.1] at hmax
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Fig10Proofs

end Figure10

end Papers.arxiv_2108_06620
