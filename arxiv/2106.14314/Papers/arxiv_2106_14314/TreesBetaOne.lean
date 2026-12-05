module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.TreesBetaOneEqs
import Papers.arxiv_2106_14314.Paths

/-!
# Dynamic Programming Algorithm for $\beta_1$ on Trees and Re-Rooted Correctness

This module formalizes the dynamic programming evaluation, re-rooted Algorithm 1, correctness
theorem, and fixed-root counterexamples from Section 5.2 of Richard C. Tillquist, Rafael M.
Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs*
(`arXiv:2106.14314v1`):

1. **Dynamic programming evaluator**: `Papers.arxiv_2106_14314.evalDP` computes the tuple
   `(dpR, dpR', dpR'', dpR''')` bottom-up from the leaf base cases and Eqs. (2)–(15), proved equal
   to the specification values in `Papers.arxiv_2106_14314.evalDP_eq`.
2. **Re-rooted Algorithm 1 (``)**:
   `Papers.arxiv_2106_14314.treeBetaOneAlgorithm` evaluates `min (dpR v₀ v₀) (⨅ v, ∑ u ∈ C_v(v),
   dpR''' v u)` over all re-rootings `v : V`, and
   `Papers.arxiv_2106_14314.treeBetaOneAlgorithm_eq_truncatedMetricDim` proves that it equals
   $\beta_1(T)$ for every finite tree $T$ with $|V| \ge 2$.
3. **Section 5.2 errata witnesses**: `Papers.arxiv_2106_14314.fixedRootAlgorithm` keeps a fixed
   root `root : V` (as written in Algorithm 1 before re-rooting);
   `Papers.arxiv_2106_14314.fixedRootAlgorithm_counterexample_path3` shows it outputs `0 < 1 =
   \beta_1(P_3)` on $P_3$ at leaf $v = 2$, and
   `Papers.arxiv_2106_14314.fixedRootAlgorithm_nonleaf_counterexample_path7` shows that even on a
   non-leaf $v = 3$ of $P_7$ rooted at $2$, the fixed-root sum equals $2 < 3 = \beta_1(P_7)$.
   `Papers.arxiv_2106_14314.dpR_eq_misprint_counterexample` witnesses on `misprintTree` (`Fin 7`)
   that the verbatim Eqs. (5)/(14) `C(u) \ {x}` misprint evaluates to at most `3 < 4 = R''' = R`.

## Main declarations

* `Papers.arxiv_2106_14314.evalDP`, `Papers.arxiv_2106_14314.evalDP_eq`.
* `Papers.arxiv_2106_14314.treeBetaOneAlgorithm`,
  `Papers.arxiv_2106_14314.treeBetaOneAlgorithm_eq_dpR_iInf`,
  `Papers.arxiv_2106_14314.treeBetaOneAlgorithm_eq_neighborFinset`,
  `Papers.arxiv_2106_14314.treeBetaOneAlgorithm_eq_truncatedMetricDim`.
* `Papers.arxiv_2106_14314.fixedRootAlgorithm`,
  `Papers.arxiv_2106_14314.fixedRootAlgorithm_eq_dpR_iInf`,
  `Papers.arxiv_2106_14314.fixedRootAlgorithm_counterexample_path3`,
  `Papers.arxiv_2106_14314.fixedRootAlgorithm_nonleaf_counterexample_path7`,
  `Papers.arxiv_2106_14314.misprintTree`,
  `Papers.arxiv_2106_14314.isTree_misprintTree`,
  `Papers.arxiv_2106_14314.dpR_eq_misprint_counterexample`.

## Source correspondence & errata

* `arxiv.tex` (`arXiv:2106.14314v1`), Section 5.2, Algorithm 1
  (``).
* Line 555 of `arxiv.tex` evaluates `∑_{u ∈ C(v)} R'''(u)` using children `C(v)` relative to a
  fixed initial root rather than re-rooting at `v`; both `P_3` (leaf `v = 2`) and `P_7` (non-leaf
  `v = 3`, root `2`) give strict underestimates (`0 < 1` and `2 < 3`). Re-rooting at each `v`
  (`C_v(v) = N(v)`) restores exactness (`treeBetaOneAlgorithm_eq_truncatedMetricDim`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Bottom-Up DP Evaluator -/

section EvalDP

private noncomputable def evalDPStep {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] (hT : T.IsTree) (root : V)
    (rec : V → ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞) (v : V) : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞ :=
  let C := hT.childrenFinset root
  if C v = ∅ then (1, 1, 0, ⊤)
  else
    let rIn := 1 + ⨅ u ∈ C v, ((rec u).2.2.1 + ∑ w ∈ (C v).erase u, (rec w).2.1)
    let r'' := min rIn (∑ u ∈ C v, (rec u).1)
    let r' := min rIn (⨅ u ∈ C v,
      (1 + (⨅ w ∈ C u, ((rec w).2.2.1 + ∑ x ∈ (C u).erase w, (rec x).2.1)) +
        ∑ w ∈ (C v).erase u, (rec w).1))
    let r''' := min
      (⨅ u ∈ C v, (1 + (∑ w ∈ C u, (rec w).2.1) + ∑ w ∈ (C v).erase u, (rec w).1))
      (⨅ u ∈ C v, ⨅ w ∈ (C v).erase u,
        (2 + (⨅ x ∈ C u, ((rec x).2.2.1 + ∑ y ∈ (C u).erase x, (rec y).2.1)) +
          (⨅ x ∈ C w, ((rec x).2.2.1 + ∑ y ∈ (C w).erase x, (rec y).2.1)) +
          ∑ x ∈ ((C v).erase u).erase w, (rec x).1))
    (min rIn r''', r', r'', r''')

private noncomputable def evalDPFuel {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] (hT : T.IsTree) (root : V) : ℕ → V → ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞
  | 0, _ => (1, 1, 0, ⊤)
  | n + 1, v => evalDPStep hT root (evalDPFuel hT root n) v

private lemma evalDPFuel_eq {V : Type*} [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    [DecidableEq V] (hT : T.IsTree) (root : V) (m : ℕ) :
    ∀ v : V, Fintype.card V - T.vertexLength root v ≤ m →
      evalDPFuel hT root m v =
        (dpR T hT root v, dpR' T hT root v, dpR'' T hT root v, dpR''' T hT root v) := by
  induction m with
  | zero =>
    intro v hv
    have hanc : T.vertexLength root v + 1 ≤ Fintype.card V := by
      rw [← hT.card_ancestorFinset root v]; exact Finset.card_le_univ _
    omega
  | succ m ih =>
    intro v hv
    rw [evalDPFuel, evalDPStep]
    by_cases hC : hT.childrenFinset root v = ∅
    · simp only [hC, ↓reduceIte, dpR_leaf hC, dpR'_leaf hC, dpR''_leaf hC, dpR'''_leaf hC]
    · have hCne : (hT.childrenFinset root v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hC
      have hsub_dp : ∀ u ∈ hT.childrenFinset root v,
          evalDPFuel hT root m u =
            (dpR T hT root u, dpR' T hT root u, dpR'' T hT root u, dpR''' T hT root u) := by
        intro u hu
        have hanc : T.vertexLength root u + 1 ≤ Fintype.card V := by
          rw [← hT.card_ancestorFinset root u]; exact Finset.card_le_univ _
        have hlen := (hT.mem_childrenFinset_iff.mp hu).vertexLength_eq
        exact ih u (by omega)
      have hsub_gc : ∀ u ∈ hT.childrenFinset root v, ∀ w ∈ hT.childrenFinset root u,
          evalDPFuel hT root m w =
            (dpR T hT root w, dpR' T hT root w, dpR'' T hT root w, dpR''' T hT root w) := by
        intro u hu w hw
        have hanc : T.vertexLength root w + 1 ≤ Fintype.card V := by
          rw [← hT.card_ancestorFinset root w]; exact Finset.card_le_univ _
        have hlen1 := (hT.mem_childrenFinset_iff.mp hu).vertexLength_eq
        have hlen2 := (hT.mem_childrenFinset_iff.mp hw).vertexLength_eq
        exact ih w (by omega)
      have h_er_u : ∀ u ∈ hT.childrenFinset root v,
          (evalDPFuel hT root m u).2.2.1 +
              ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).2.1 =
            dpR'' T hT root u +
              ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w := by
        intro u hu
        rw [hsub_dp u hu]
        congr 1
        exact Finset.sum_congr rfl fun w hw ↦ by
          rw [hsub_dp w (Finset.mem_of_mem_erase hw)]
      have hrIn : 1 + ⨅ u ∈ hT.childrenFinset root v,
            ((evalDPFuel hT root m u).2.2.1 +
              ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).2.1) =
          1 + ⨅ u ∈ hT.childrenFinset root v,
            (dpR'' T hT root u +
              ∑ w ∈ (hT.childrenFinset root v).erase u, dpR' T hT root w) := by
        congr 1; exact iInf_congr fun u ↦ iInf_congr fun hu ↦ h_er_u u hu
      have h_gc_in : ∀ u ∈ hT.childrenFinset root v,
          (⨅ w ∈ hT.childrenFinset root u,
              ((evalDPFuel hT root m w).2.2.1 +
                ∑ x ∈ (hT.childrenFinset root u).erase w, (evalDPFuel hT root m x).2.1)) =
            ⨅ w ∈ hT.childrenFinset root u,
              (dpR'' T hT root w +
                ∑ x ∈ (hT.childrenFinset root u).erase w, dpR' T hT root x) := by
        intro u hu
        refine iInf_congr fun w ↦ iInf_congr fun hw ↦ ?_
        rw [hsub_gc u hu w hw]
        congr 1
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [hsub_gc u hu x (Finset.mem_of_mem_erase hx)]
      have hr'''_eq : min
          (⨅ u ∈ hT.childrenFinset root v,
            (1 + (∑ w ∈ hT.childrenFinset root u, (evalDPFuel hT root m w).2.1) +
              ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).1))
          (⨅ u ∈ hT.childrenFinset root v, ⨅ w ∈ (hT.childrenFinset root v).erase u,
            (2 + (⨅ x ∈ hT.childrenFinset root u,
                ((evalDPFuel hT root m x).2.2.1 +
                  ∑ y ∈ (hT.childrenFinset root u).erase x, (evalDPFuel hT root m y).2.1)) +
              (⨅ x ∈ hT.childrenFinset root w,
                ((evalDPFuel hT root m x).2.2.1 +
                  ∑ y ∈ (hT.childrenFinset root w).erase x, (evalDPFuel hT root m y).2.1)) +
              ∑ x ∈ ((hT.childrenFinset root v).erase u).erase w,
                (evalDPFuel hT root m x).1)) =
          dpR''' T hT root v := by
        rw [dpR'''_eq root v]
        congr 1
        · refine iInf_congr fun u ↦ iInf_congr fun hu ↦ ?_
          have h1 : ∑ w ∈ hT.childrenFinset root u, (evalDPFuel hT root m w).2.1 =
              ∑ w ∈ hT.childrenFinset root u, dpR' T hT root w :=
            Finset.sum_congr rfl fun w hw ↦ by rw [hsub_gc u hu w hw]
          have h2 : ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).1 =
              ∑ w ∈ (hT.childrenFinset root v).erase u, dpR T hT root w :=
            Finset.sum_congr rfl fun w hw ↦ by rw [hsub_dp w (Finset.mem_of_mem_erase hw)]
          rw [h1, h2]
        · refine iInf_congr fun u ↦ iInf_congr fun hu ↦
            iInf_congr fun w ↦ iInf_congr fun hw ↦ ?_
          have hwu := Finset.mem_of_mem_erase hw
          rw [h_gc_in u hu, h_gc_in w hwu]
          congr 1
          exact Finset.sum_congr rfl fun x hx ↦ by
            rw [hsub_dp x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))]
      have hr''_eq : min (1 + ⨅ u ∈ hT.childrenFinset root v,
              ((evalDPFuel hT root m u).2.2.1 +
                ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).2.1))
            (∑ u ∈ hT.childrenFinset root v, (evalDPFuel hT root m u).1) =
          dpR'' T hT root v := by
        rw [dpR''_eq hCne, hrIn]
        congr 1
        exact Finset.sum_congr rfl fun u hu ↦ by rw [hsub_dp u hu]
      have hr'_eq : min (1 + ⨅ u ∈ hT.childrenFinset root v,
              ((evalDPFuel hT root m u).2.2.1 +
                ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).2.1))
            (⨅ u ∈ hT.childrenFinset root v,
              (1 + (⨅ w ∈ hT.childrenFinset root u,
                  ((evalDPFuel hT root m w).2.2.1 +
                    ∑ x ∈ (hT.childrenFinset root u).erase w, (evalDPFuel hT root m x).2.1)) +
                ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).1)) =
          dpR' T hT root v := by
        rw [dpR'_eq hCne, hrIn]
        congr 1
        refine iInf_congr fun u ↦ iInf_congr fun hu ↦ ?_
        rw [h_gc_in u hu]
        congr 1
        exact Finset.sum_congr rfl fun w hw ↦ by rw [hsub_dp w (Finset.mem_of_mem_erase hw)]
      have hr_eq : min (1 + ⨅ u ∈ hT.childrenFinset root v,
              ((evalDPFuel hT root m u).2.2.1 +
                ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).2.1))
            (min (⨅ u ∈ hT.childrenFinset root v,
                (1 + (∑ w ∈ hT.childrenFinset root u, (evalDPFuel hT root m w).2.1) +
                  ∑ w ∈ (hT.childrenFinset root v).erase u, (evalDPFuel hT root m w).1))
              (⨅ u ∈ hT.childrenFinset root v, ⨅ w ∈ (hT.childrenFinset root v).erase u,
                (2 + (⨅ x ∈ hT.childrenFinset root u,
                    ((evalDPFuel hT root m x).2.2.1 +
                      ∑ y ∈ (hT.childrenFinset root u).erase x, (evalDPFuel hT root m y).2.1)) +
                  (⨅ x ∈ hT.childrenFinset root w,
                    ((evalDPFuel hT root m x).2.2.1 +
                      ∑ y ∈ (hT.childrenFinset root w).erase x, (evalDPFuel hT root m y).2.1)) +
                  ∑ x ∈ ((hT.childrenFinset root v).erase u).erase w,
                    (evalDPFuel hT root m x).1))) =
          dpR T hT root v := by
        rw [dpR_eq hCne, hrIn, hr'''_eq]
      simp only [hC, ↓reduceIte]
      exact Prod.ext hr_eq (Prod.ext hr'_eq (Prod.ext hr''_eq hr'''_eq))

/-- Dynamic programming evaluator computing `(dpR, dpR', dpR'', dpR''')` at vertex `v` of a finite
tree `(T, root)` via bounded-depth recurrence evaluation. -/
noncomputable def evalDP {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (root v : V) : ℕ∞ × ℕ∞ × ℕ∞ × ℕ∞ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : T.LocallyFinite := fun w ↦ Fintype.ofFinite (T.neighborSet w)
  exact evalDPFuel hT root (Fintype.card V - T.vertexLength root v) v

/-- `evalDP` agrees with the exact DP specification tuple `(dpR, dpR', dpR'', dpR''')` at every
vertex `v`. -/
theorem evalDP_eq {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (root v : V) :
    evalDP T hT root v =
      (dpR T hT root v, dpR' T hT root v, dpR'' T hT root v, dpR''' T hT root v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : T.LocallyFinite := fun w ↦ Fintype.ofFinite (T.neighborSet w)
  exact evalDPFuel_eq hT root _ v le_rfl

end EvalDP

/-! ### Re-Rooted Algorithm 1 and Correctness for $\beta_1(T)$ -/

section TreeAlgorithm

/-- Re-rooted Algorithm 1 (``): returns the minimum of `dpR` over the whole
tree and `∑_{u ∈ C_v(v)} dpR'''_v(u)` over all re-rootings `v : V`. -/
noncomputable def treeBetaOneAlgorithm {V : Type*} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) : ℕ∞ := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Fintype.ofFinite (T.neighborSet v)
  let v₀ : V := hT.connected.nonempty.some
  exact min (evalDP T hT v₀ v₀).1
    (⨅ v : V, ∑ u ∈ hT.childrenFinset v v, (evalDP T hT v u).2.2.2)

/-- Specification form of `treeBetaOneAlgorithm` in terms of `dpR` and `dpR'''`. -/
theorem treeBetaOneAlgorithm_eq_dpR_iInf {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] (v₀ : V) :
    treeBetaOneAlgorithm T hT =
      min (dpR T hT v₀ v₀) (⨅ v : V, ∑ u ∈ hT.childrenFinset v v, dpR''' T hT v u) := by
  classical
  unfold treeBetaOneAlgorithm
  simp only [evalDP_eq]
  rw [dpR_root_eq T hT hT.connected.nonempty.some v₀]
  congr 1

/-- Equivalent neighbor-finset form of `treeBetaOneAlgorithm`: at root `v`, the children of `v`
are precisely `T.neighborFinset v`. -/
theorem treeBetaOneAlgorithm_eq_neighborFinset {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] (v₀ : V) :
    treeBetaOneAlgorithm T hT =
      min (dpR T hT v₀ v₀) (⨅ v : V, ∑ u ∈ T.neighborFinset v, dpR''' T hT v u) := by
  rw [treeBetaOneAlgorithm_eq_dpR_iInf hT v₀]
  congr 1
  refine iInf_congr fun v ↦ ?_
  rw [childrenFinset_self_eq_neighborFinset hT v]

private lemma dpR'''_sector_le_of_unique_undominated {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {R : Finset V} (hres : IsTruncatedResolving T 1 (R : Set V)) {v u : V}
    (hnon : ∀ r ∈ R, ¬ truncatedEDist T 1 v r ≤ 1) (hu : hT.IsChild v v u) :
    dpR''' T hT v u ≤ ((sectorFilter hT v R u).card : ℕ∞) := by
  rw [isTruncatedResolving_def] at hres
  have hvR : v ∉ R := fun h ↦ hnon v h (by simp)
  have huR : u ∉ R := fun h ↦
    hnon u h ((truncatedEDist_one_le_one_iff T v u).mpr (Or.inr hu.adj))
  refine dpR'''_le_of_isLocatingDominatingOn ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, mem_sectorFilter_iff] at hr
    exact ⟨hr.2, fun hru ↦ huR (hru ▸ hr.1)⟩
  · rw [isLocatingDominatingOn_def]
    refine ⟨fun x hx ↦ ?_, fun x y hx hy heq ↦ ?_⟩
    · have hxv : x ≠ v := fun h ↦ hT.notMem_sector_of_isChild hu (h ▸ hx)
      have hxdom : ∃ r ∈ R, truncatedEDist T 1 x r ≤ 1 := by
        by_contra hxbad; push Not at hxbad
        exact hxv (hres.2 fun r hr ↦
          ((truncatedEDist_one_eq_two_iff T x r).mpr
            (by have h := not_le.mpr (hxbad r hr); rw [truncatedEDist_one_le_one_iff] at h
                push Not at h; exact h)).trans
          ((truncatedEDist_one_eq_two_iff T v r).mpr
            (by have h := hnon r hr; rw [truncatedEDist_one_le_one_iff] at h
                push Not at h; exact h)).symm)
      obtain ⟨r, hr, hle⟩ := hxdom
      have hr_sec : r ∈ hT.sector v u := by
        rcases (truncatedEDist_one_le_one_iff T x r).mp hle with rfl | hadj
        · exact hx
        · by_cases hxu : x = u
          · subst hxu
            rcases adj_eq_or_isChild_of_isChild hT hu hadj with rfl | hchild
            · exact absurd hr hvR
            · exact hchild.isAncestor
          · exact adj_mem_sector_of_mem_sector_ne hT hx hxu hadj
      exact ⟨r, Finset.mem_coe.mpr ((mem_sectorFilter_iff hT).mpr ⟨hr, hr_sec⟩), hle⟩
    · refine hres.2 fun r hr ↦ ?_
      by_cases hr_sec : r ∈ hT.sector v u
      · exact heq r (Finset.mem_coe.mpr ((mem_sectorFilter_iff hT).mpr ⟨hr, hr_sec⟩))
      · have hrv : r ≠ v := fun h ↦ hvR (h ▸ hr)
        obtain ⟨u', ⟨hu', hru'⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
          (u := v) (v := r)).mp ⟨hT.sector_root v ▸ Set.mem_univ r, hrv⟩
        have hne : u ≠ u' := fun h ↦ hr_sec (h ▸ hru')
        have hxr_ne : x ≠ r := fun h ↦
          Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hu hu' hne) hx (h ▸ hru')
        have hyr_ne : y ≠ r := fun h ↦
          Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hu hu' hne) hy (h ▸ hru')
        have h2x : truncatedEDist T 1 x r = 2 := (truncatedEDist_one_eq_two_iff T x r).mpr
          ⟨hxr_ne, not_adj_of_isChild_ne hT hu hu' hne hx hru'⟩
        have h2y : truncatedEDist T 1 y r = 2 := (truncatedEDist_one_eq_two_iff T y r).mpr
          ⟨hyr_ne, not_adj_of_isChild_ne hT hu hu' hne hy hru'⟩
        exact h2x.trans h2y.symm

private lemma truncatedMetricDim_le_sum_dpR''' {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] (hcard : 2 ≤ Fintype.card V) (v : V) :
    (truncatedMetricDim T 1 : ℕ∞) ≤ ∑ u ∈ hT.childrenFinset v v, dpR''' T hT v u := by
  classical
  by_cases htop : ∑ u ∈ hT.childrenFinset v v, dpR''' T hT v u = ⊤
  · rw [htop]; exact le_top
  · have hlt : ∀ u ∈ hT.childrenFinset v v, dpR''' T hT v u < ⊤ := fun u hu ↦ by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      apply htop
      rw [← Finset.add_sum_erase _ _ hu, hge, top_add]
    choose R hRsub hRdom hRcard using
      fun u (hu : u ∈ hT.childrenFinset v v) ↦ exists_finset_card_eq_dpR''' (hlt u hu)
    let f (u : V) : Finset V := if hu : u ∈ hT.childrenFinset v v then R u hu else ∅
    have hf_eq : ∀ u (hu : u ∈ hT.childrenFinset v v), f u = R u hu := fun u hu ↦ by
      dsimp only [f]; split_ifs; rfl
    let S := (hT.childrenFinset v v).biUnion f
    have hS_card : (S.card : ℕ∞) ≤ ∑ u ∈ hT.childrenFinset v v, dpR''' T hT v u := by
      refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
      push_cast
      exact Finset.sum_le_sum fun u hu ↦ by rw [hf_eq u hu, hRcard u hu]
    have hCne : (hT.childrenFinset v v).Nonempty := by
      have hne_exists : ∃ w : V, w ≠ v := by
        by_contra hnone; push Not at hnone
        have : Subsingleton V := ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr this
        omega
      obtain ⟨w, hne⟩ := hne_exists
      obtain ⟨u, ⟨hu, -⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
        (u := v) (v := w)).mp ⟨hT.sector_root v ▸ Set.mem_univ w, hne⟩
      exact ⟨u, hT.mem_childrenFinset_iff.mpr hu⟩
    have hv_undom : ∀ r ∈ S, truncatedEDist T 1 v r = 2 := by
      intro r hr
      rw [Finset.mem_biUnion] at hr; obtain ⟨u, huC, hru⟩ := hr
      rw [hf_eq u huC] at hru
      have hu := hT.mem_childrenFinset_iff.mp huC
      have hr_sub := hRsub u huC hru
      have hrv : r ≠ v := fun h ↦ hT.notMem_sector_of_isChild hu (h ▸ hr_sub.1)
      have hnadj : ¬ T.Adj v r := fun hadj ↦ by
        have hvr : hT.IsChild v v r :=
          (adj_mem_sector_iff_isChild hT v v r).mp ⟨hT.sector_root v ▸ Set.mem_univ r, hadj⟩
        have := hvr.vertexLength_eq; have := hu.vertexLength_eq
        have := hT.vertexLength_lt_of_isAncestor_ne hr_sub.1 (Ne.symm hr_sub.2)
        omega
      exact (truncatedEDist_one_eq_two_iff T v r).mpr ⟨hrv.symm, hnadj⟩
    have hS_res : IsTruncatedResolving T 1 (S : Set V) := by
      rw [isTruncatedResolving_def]
      have hmem_S : ∀ {u} (hu : u ∈ hT.childrenFinset v v) {r}, r ∈ R u hu → r ∈ S :=
        fun {u} hu {r} hr ↦ Finset.mem_biUnion.mpr ⟨u, hu, by rw [hf_eq u hu]; exact hr⟩
      refine ⟨?_, fun x y heq ↦ ?_⟩
      · obtain ⟨u₀, hu₀⟩ := hCne
        obtain ⟨r, hr, -⟩ :=
          ((isLocatingDominatingOn_def _ _ _).mp (hRdom u₀ hu₀)).1 u₀ (hT.self_mem_sector v u₀)
        exact ⟨r, Finset.mem_coe.mpr (hmem_S hu₀ hr)⟩
      · have hdom_sec : ∀ u ∈ hT.childrenFinset v v, ∀ z ∈ hT.sector v u,
            ∃ r ∈ S, truncatedEDist T 1 z r ≤ 1 := by
          intro u hu z hz
          obtain ⟨r, hr, hle⟩ := ((isLocatingDominatingOn_def _ _ _).mp (hRdom u hu)).1 z hz
          exact ⟨r, hmem_S hu hr, hle⟩
        by_cases hxv : x = v
        · subst x
          by_contra hyv
          obtain ⟨uy, ⟨huy, hy_sec⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
            (u := v) (v := y)).mp ⟨hT.sector_root v ▸ Set.mem_univ y, Ne.symm hyv⟩
          obtain ⟨r, hrS, hle⟩ := hdom_sec uy (hT.mem_childrenFinset_iff.mpr huy) y hy_sec
          have h2 := heq r (Finset.mem_coe.mpr hrS)
          rw [hv_undom r hrS] at h2
          exact absurd hle (by rw [← h2]; decide)
        · by_cases hyv : y = v
          · subst y
            obtain ⟨ux, ⟨hux, hx_sec⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
              (u := v) (v := x)).mp ⟨hT.sector_root v ▸ Set.mem_univ x, hxv⟩
            obtain ⟨r, hrS, hle⟩ := hdom_sec ux (hT.mem_childrenFinset_iff.mpr hux) x hx_sec
            have h2 := heq r (Finset.mem_coe.mpr hrS)
            rw [hv_undom r hrS] at h2
            exact absurd hle (by rw [h2]; decide)
          · obtain ⟨ux, ⟨hux, hx_sec⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
              (u := v) (v := x)).mp ⟨hT.sector_root v ▸ Set.mem_univ x, hxv⟩
            obtain ⟨uy, ⟨huy, hy_sec⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := v)
              (u := v) (v := y)).mp ⟨hT.sector_root v ▸ Set.mem_univ y, hyv⟩
            by_cases huxy : ux = uy
            · subst huxy
              have huxC := hT.mem_childrenFinset_iff.mpr hux
              exact ((isLocatingDominatingOn_def _ _ _).mp (hRdom ux huxC)).2 hx_sec hy_sec
                fun r hr ↦ heq r (Finset.mem_coe.mpr (hmem_S huxC hr))
            · have huxC := hT.mem_childrenFinset_iff.mpr hux
              obtain ⟨r, hr, hle⟩ :=
                ((isLocatingDominatingOn_def _ _ _).mp (hRdom ux huxC)).1 x hx_sec
              have hr_sec : r ∈ hT.sector v ux := (hRsub ux huxC hr).1
              have hyr_ne : y ≠ r := fun h ↦ Set.disjoint_left.mp
                (hT.disjoint_sector_of_isChild_ne huy hux (Ne.symm huxy)) hy_sec (h ▸ hr_sec)
              have h2y : truncatedEDist T 1 y r = 2 := (truncatedEDist_one_eq_two_iff T y r).mpr
                ⟨hyr_ne, not_adj_of_isChild_ne hT huy hux (Ne.symm huxy) hy_sec hr_sec⟩
              have h2x := (heq r (Finset.mem_coe.mpr (hmem_S huxC hr))).trans h2y
              exact absurd hle (by rw [h2x]; decide)
    exact (Nat.cast_le.mpr (truncatedMetricDim_le_of_isTruncatedResolving hS_res)).trans hS_card

/-- **Main Correctness Theorem (``)**: for every finite tree `T` with
`|V| ≥ 2`, `treeBetaOneAlgorithm T hT = (truncatedMetricDim T 1 : ℕ∞)`. -/
theorem treeBetaOneAlgorithm_eq_truncatedMetricDim {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    treeBetaOneAlgorithm T hT = (truncatedMetricDim T 1 : ℕ∞) := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Fintype.ofFinite (T.neighborSet v)
  have : Nonempty V := hT.connected.nonempty
  let v₀ : V := Classical.arbitrary V
  rw [treeBetaOneAlgorithm_eq_dpR_iInf hT v₀]
  apply le_antisymm
  · obtain ⟨R, hRcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim T 1
    rw [← hRcard]
    by_cases hdom : ∀ w : V, ∃ r ∈ R, truncatedEDist T 1 w r ≤ 1
    · refine min_le_of_left_le (dpR_le_of_isLocatingDominatingOn (by rw [hT.sector_root]; simp) ?_)
      rw [hT.sector_root, ← isLocatingDominating_iff_on_univ, isLocatingDominating_def]
      exact ⟨hR, hdom⟩
    · push Not at hdom; obtain ⟨v, hv⟩ := hdom
      have hvR : v ∉ R := fun h ↦ absurd (hv v h) (by simp)
      refine min_le_of_right_le (le_trans (iInf_le _ v) ?_)
      have hpart := congrArg (Nat.cast (R := ℕ∞))
        (card_sector_partition_of_notMem hT (by rw [hT.sector_root]; exact Set.subset_univ _) hvR)
      push_cast at hpart; rw [hpart]
      exact Finset.sum_le_sum fun u hu ↦
        dpR'''_sector_le_of_unique_undominated hT hR
          (fun r hr hle ↦ absurd (hv r hr) (not_lt.mpr hle)) (hT.mem_childrenFinset_iff.mp hu)
  · refine le_min ?_ (le_iInf fun v ↦ truncatedMetricDim_le_sum_dpR''' hT hcard v)
    obtain ⟨R, _, hRdom, hRcard⟩ :=
      exists_finset_card_eq_dpR (dpR_lt_top (T := T) (hT := hT) v₀ v₀)
    rw [hT.sector_root, ← isLocatingDominating_iff_on_univ] at hRdom
    exact hRcard ▸ Nat.cast_le.mpr
      (truncatedMetricDim_le_of_isTruncatedResolving hRdom.isTruncatedResolving)

end TreeAlgorithm

/-! ### Fixed-Root Counterexamples (Section 5.2 Errata) -/

section FixedRootErrata

/-- Fixed-root version of Algorithm 1 using `C(v)` relative to a fixed root `root : V` instead
of re-rooting at `v`. -/
noncomputable def fixedRootAlgorithm {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (root : V) : ℕ∞ := by
  classical
  let _ : T.LocallyFinite := fun v ↦ Fintype.ofFinite (T.neighborSet v)
  exact min (evalDP T hT root root).1
    (⨅ v : V, ∑ u ∈ hT.childrenFinset root v, (evalDP T hT root u).2.2.2)

/-- Specification form of `fixedRootAlgorithm` in terms of `dpR` and `dpR'''`. -/
theorem fixedRootAlgorithm_eq_dpR_iInf {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) [T.LocallyFinite] (root : V) :
    fixedRootAlgorithm T hT root =
      min (dpR T hT root root) (⨅ v : V, ∑ u ∈ hT.childrenFinset root v, dpR''' T hT root u) := by
  classical
  unfold fixedRootAlgorithm
  simp only [evalDP_eq]
  congr 1

/-- Leaf counterexample on $P_3$: rooting at `0`, the leaf `v = 2` has `C(2) = ∅`, so
`fixedRootAlgorithm (pathGraph 3) _ 0 = 0 < 1 = (truncatedMetricDim (pathGraph 3) 1 : ℕ∞)`. -/
theorem fixedRootAlgorithm_counterexample_path3 :
    fixedRootAlgorithm (pathGraph 3) (isTree_pathGraph_add_one 2) 0 = 0 ∧
      (truncatedMetricDim (pathGraph 3) 1 : ℕ∞) = 1 ∧
      fixedRootAlgorithm (pathGraph 3) (isTree_pathGraph_add_one 2) 0 <
        (truncatedMetricDim (pathGraph 3) 1 : ℕ∞) := by
  classical
  let hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  let _ : (pathGraph 3).LocallyFinite := fun v ↦ Fintype.ofFinite _
  have halg : fixedRootAlgorithm (pathGraph 3) hT 0 = 0 := by
    rw [fixedRootAlgorithm_eq_dpR_iInf hT 0]
    have hleaf2 : hT.childrenFinset 0 (2 : Fin 3) = ∅ := by
      ext u; simp only [hT.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
      intro hu
      have hlen := hu.vertexLength_eq
      have h02 : (pathGraph 3).vertexLength 0 (2 : Fin 3) = 2 := by
        rw [vertexLength_def, dist_pathGraph]; decide
      have h0u : (pathGraph 3).vertexLength 0 u ≤ 2 := by
        rw [vertexLength_def, dist_pathGraph]; omega
      omega
    refine le_antisymm (le_trans (min_le_right _ _) (le_trans (iInf_le _ (2 : Fin 3)) ?_)) bot_le
    rw [hleaf2, Finset.sum_empty]
  have hdim : (truncatedMetricDim (pathGraph 3) 1 : ℕ∞) = 1 := by
    rw [truncatedMetricDim_pathGraph (by decide) (by decide), pathTruncatedMetricDimFormula_def]
    decide
  exact ⟨halg, hdim, by rw [halg, hdim]; decide⟩

/-- Non-leaf counterexample on $P_7$: rooting at internal vertex `2`, at internal non-leaf
`v = 3` (`hT.childrenFinset 2 3 = {4}`), the fixed-root sum equals `2 < 3 = \beta_1(P_7)`. -/
theorem fixedRootAlgorithm_nonleaf_counterexample_path7 :
    let hT : (pathGraph 7).IsTree := isTree_pathGraph_add_one 6
    (hT.childrenFinset 2 3).Nonempty ∧
      ∑ u ∈ hT.childrenFinset 2 3, dpR''' (pathGraph 7) hT 2 u = 2 ∧
      (truncatedMetricDim (pathGraph 7) 1 : ℕ∞) = 3 ∧
      ∑ u ∈ hT.childrenFinset 2 3, dpR''' (pathGraph 7) hT 2 u <
        (truncatedMetricDim (pathGraph 7) 1 : ℕ∞) := by
  classical
  let hT : (pathGraph 7).IsTree := isTree_pathGraph_add_one 6
  have hC3 : hT.childrenFinset 2 3 = {4} := by
    ext u
    simp only [hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq, pathGraph_adj,
      dist_pathGraph, Finset.mem_singleton]
    omega
  have hsec4 : hT.sector 2 (4 : Fin 7) = {(4 : Fin 7), 5, 6} := by
    ext x
    simp only [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_pathGraph,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hdp4 : dpR''' (pathGraph 7) hT 2 4 = 2 := by
    apply le_antisymm
    · let R : Finset (Fin 7) := {5, 6}
      refine (dpR'''_le_of_isLocatingDominatingOn (R := R) ?_ ?_).trans_eq
        (show (R.card : ℕ∞) = 2 by decide)
      · rw [hsec4]; intro r hr; simp only [R, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> simp
      · rw [hsec4, isLocatingDominatingOn_def]
        refine ⟨fun x hx ↦ ?_, fun x y hx hy heq ↦ ?_⟩
        · rcases hx with rfl | rfl | rfl
          · exact ⟨5, by simp [R], (truncatedEDist_one_le_one_iff _ _ _).mpr
              (Or.inr (by simp [pathGraph_adj]))⟩
          · exact ⟨5, by simp [R], by simp⟩
          · exact ⟨6, by simp [R], by simp⟩
        · by_cases hx5 : x = 5
          · have h0 := heq 5 (by simp [R])
            rw [hx5, truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at h0
            exact hx5.trans h0.symm
          · by_cases hx6 : x = 6
            · have h0 := heq 6 (by simp [R])
              rw [hx6, truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at h0
              exact hx6.trans h0.symm
            · have hx4 : x = 4 := by rcases hx with rfl | rfl | rfl <;> first | rfl | contradiction
              have hy5 : y ≠ 5 := fun h ↦ by
                have h0 := heq 5 (by simp [R])
                rw [h, truncatedEDist_self, truncatedEDist_eq_zero_iff] at h0
                exact hx5 h0
              have hy6 : y ≠ 6 := fun h ↦ by
                have h0 := heq 6 (by simp [R])
                rw [h, truncatedEDist_self, truncatedEDist_eq_zero_iff] at h0
                exact hx6 h0
              have hy4 : y = 4 := by rcases hy with rfl | rfl | rfl <;> first | rfl | contradiction
              exact hx4.trans hy4.symm
    · rw [dpR'''_def]; refine le_sInf ?_; rintro d ⟨R, hsub, hdom, rfl⟩
      rw [hsec4] at hsub hdom
      have h5 : (5 : Fin 7) ∈ R := by
        obtain ⟨r, hr, hle⟩ := ((isLocatingDominatingOn_def _ _ _).mp hdom).1 4 (by simp)
        have hr_mem : r = 5 ∨ r = 6 := by
          have := hsub hr
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
          rcases this.1 with rfl | rfl | rfl <;>
            first | exact absurd rfl this.2 | exact Or.inl rfl | exact Or.inr rfl
        rcases hr_mem with rfl | rfl
        · exact hr
        · rw [truncatedEDist_one_le_one_iff, pathGraph_adj] at hle; omega
      have h6 : (6 : Fin 7) ∈ R := by
        by_contra h6n
        have heq : ∀ r ∈ (R : Set (Fin 7)),
            truncatedEDist (pathGraph 7) 1 4 r = truncatedEDist (pathGraph 7) 1 6 r := by
          intro r hr
          have hr5 : r = 5 := by
            have := hsub hr
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
            rcases this.1 with rfl | rfl | rfl
            · exact absurd rfl this.2
            · rfl
            · exact absurd hr h6n
          subst hr5
          have h45 : truncatedEDist (pathGraph 7) 1 4 5 = 1 :=
            (truncatedEDist_one_eq_one_iff _ _ _).mpr (by simp [pathGraph_adj])
          have h65 : truncatedEDist (pathGraph 7) 1 6 5 = 1 :=
            (truncatedEDist_one_eq_one_iff _ _ _).mpr (by simp [pathGraph_adj])
          exact h45.trans h65.symm
        have := ((isLocatingDominatingOn_def _ _ _).mp hdom).2 (by simp) (by simp) heq
        contradiction
      have hsub56 : ({5, 6} : Finset (Fin 7)) ⊆ R :=
        Finset.insert_subset_iff.mpr ⟨h5, Finset.singleton_subset_iff.mpr h6⟩
      have h2 : 2 ≤ R.card :=
        (by decide : ({5, 6} : Finset (Fin 7)).card = 2) ▸ Finset.card_le_card hsub56
      exact Nat.cast_le.mpr h2
  have hsum : ∑ u ∈ hT.childrenFinset 2 3, dpR''' (pathGraph 7) hT 2 u = 2 := by
    rw [hC3, Finset.sum_singleton, hdp4]
  have hdim : (truncatedMetricDim (pathGraph 7) 1 : ℕ∞) = 3 := by
    rw [truncatedMetricDim_pathGraph (by decide) (by decide), pathTruncatedMetricDimFormula_def]
    decide
  exact ⟨by rw [hC3]; exact Finset.singleton_nonempty _, hsum, hdim, by rw [hsum, hdim]; decide⟩

end FixedRootErrata

section MisprintEqsErrata

private def misprintParent : Fin 7 → Option (Fin 7)
  | 0 => none
  | 1 => some 0
  | 2 => some 0
  | 3 => some 1
  | _ => some 2

private def misprintDepth : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 2

private lemma misprintDepth_parent {v p : Fin 7} (hp : misprintParent v = some p) :
    misprintDepth p + 1 = misprintDepth v := by
  fin_cases v <;> cases hp <;> rfl

/-- 7-vertex tree rooted at `0` with children `{1, 2}`, where `1` has leaf `3` and `2` has
three leaves `{4, 5, 6}`, used to witness the `C(u) \ {x}` misprint in Eqs. (5) and (14). -/
def misprintTree : SimpleGraph (Fin 7) where
  Adj u v := misprintParent u = some v ∨ misprintParent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> have := misprintDepth_parent h <;> omega⟩

private lemma misprintTree_adj_iff (u v : Fin 7) :
    misprintTree.Adj u v ↔ misprintParent u = some v ∨ misprintParent v = some u := Iff.rfl

/-- `misprintTree` is a tree. -/
theorem isTree_misprintTree : misprintTree.IsTree := by
  have hreach : ∀ v : Fin 7, misprintTree.Reachable v 0 := fun v ↦ by
    fin_cases v
    · exact Reachable.refl _
    · exact Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))
    · exact Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))
    · exact (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))).trans
        (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl)))
    · exact (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))).trans
        (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl)))
    · exact (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))).trans
        (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl)))
    · exact (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl))).trans
        (Adj.reachable ((misprintTree_adj_iff _ _).mpr (Or.inl rfl)))
  have hconn : misprintTree.Connected := ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  have hacyc : misprintTree.IsAcyclic := by
    intro v c hc
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset misprintDepth
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hpar_of_adj : ∀ u ∈ c.support, misprintTree.Adj w u → misprintParent w = some u := by
      intro u hu hadj
      rcases (misprintTree_adj_iff w u).mp hadj with h | h
      · exact h
      · have hd := misprintDepth_parent h; have hle := hw_max u (List.mem_toFinset.mpr hu); omega
    have hsnd := hpar_of_adj c'.snd ((c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1))
      (c'.adj_snd hc'.not_nil)
    have hpen := hpar_of_adj c'.penultimate
      ((c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support (c'.length - 1)))
      (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (Option.some.inj (hsnd.symm.trans hpen))
  exact ⟨hconn, hacyc⟩

private lemma misprintTree_dist_zero (v : Fin 7) : misprintTree.dist 0 v = misprintDepth v := by
  have hle : misprintTree.dist 0 v ≤ misprintDepth v := by
    fin_cases v
    · simp [misprintDepth]
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 1).mpr (Or.inr rfl)) .nil)
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 2).mpr (Or.inr rfl)) .nil)
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 1).mpr (Or.inr rfl))
        (Walk.cons ((misprintTree_adj_iff 1 3).mpr (Or.inr rfl)) .nil))
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 2).mpr (Or.inr rfl))
        (Walk.cons ((misprintTree_adj_iff 2 4).mpr (Or.inr rfl)) .nil))
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 2).mpr (Or.inr rfl))
        (Walk.cons ((misprintTree_adj_iff 2 5).mpr (Or.inr rfl)) .nil))
    · exact dist_le (Walk.cons ((misprintTree_adj_iff 0 2).mpr (Or.inr rfl))
        (Walk.cons ((misprintTree_adj_iff 2 6).mpr (Or.inr rfl)) .nil))
  have hge : misprintDepth v ≤ misprintTree.dist 0 v := by
    have hge2 : ∀ x : Fin 7, ¬ misprintTree.Adj 0 x → x ≠ 0 → 2 ≤ misprintTree.dist 0 x := by
      intro x hnadj hne
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : misprintTree.dist 0 x ≤ 1) with
        h0 | h1
      · exact hne (isTree_misprintTree.connected.dist_eq_zero_iff.mp h0).symm
      · exact hnadj (dist_eq_one_iff_adj.mp h1)
    fin_cases v
    · exact Nat.zero_le _
    · exact isTree_misprintTree.connected.pos_dist_of_ne (by decide)
    · exact isTree_misprintTree.connected.pos_dist_of_ne (by decide)
    · exact hge2 3 (by rw [misprintTree_adj_iff]; decide) (by decide)
    · exact hge2 4 (by rw [misprintTree_adj_iff]; decide) (by decide)
    · exact hge2 5 (by rw [misprintTree_adj_iff]; decide) (by decide)
    · exact hge2 6 (by rw [misprintTree_adj_iff]; decide) (by decide)
  exact le_antisymm hle hge

private lemma mem_childrenFinset_misprintTree (inst : misprintTree.LocallyFinite) (u v : Fin 7) :
    u ∈ isTree_misprintTree.childrenFinset 0 v ↔ misprintParent u = some v := by
  let _ := inst
  rw [isTree_misprintTree.mem_childrenFinset_iff,
    isTree_misprintTree.isChild_iff_adj_and_dist_eq, misprintTree_dist_zero u,
    misprintTree_dist_zero v, misprintTree_adj_iff]
  fin_cases u <;> fin_cases v <;> decide

private lemma biInf_empty {α : Type*} (f : α → ℕ∞) :
    (⨅ x ∈ (∅ : Finset α), f x) = ⊤ := by simp

private lemma biInf_singleton {α : Type*} (a : α) (f : α → ℕ∞) :
    (⨅ x ∈ ({a} : Finset α), f x) = f a := by simp

private lemma biInf_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ∞) :
    (⨅ x ∈ insert a s, f x) = min (f a) (⨅ x ∈ s, f x) := by
  simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]

/-- **Errata witness for Section 5.2 Eqs. (4)–(5) and (13)–(14)**: on `misprintTree` (`Fin 7`)
rooted at `0`, the verbatim Eq. (5) / Eq. (14) expression with `C(u) \ {x}` instead of `C(w) \ {x}`
and unguarded `u, w ∈ C(v)` evaluates to at most `3`, strictly below the true DP values
`dpR''' misprintTree _ 0 0 = 4` and `dpR misprintTree _ 0 0 = 4`. -/
theorem dpR_eq_misprint_counterexample :
    let hT := isTree_misprintTree
    let _ : misprintTree.LocallyFinite := fun v ↦ Fintype.ofFinite (misprintTree.neighborSet v)
    let C := hT.childrenFinset 0
    let branchMisprint :=
      ⨅ u ∈ C 0, ⨅ w ∈ C 0,
        (2 + (⨅ x ∈ C u,
            (dpR'' misprintTree hT 0 x + ∑ y ∈ (C u).erase x, dpR' misprintTree hT 0 y)) +
          (⨅ x ∈ C w,
            (dpR'' misprintTree hT 0 x + ∑ y ∈ (C u).erase x, dpR' misprintTree hT 0 y)) +
          ∑ x ∈ ((C 0).erase u).erase w, dpR misprintTree hT 0 x)
    branchMisprint ≤ 3 ∧
      dpR''' misprintTree hT 0 0 = 4 ∧
      dpR misprintTree hT 0 0 = 4 ∧
      branchMisprint < dpR''' misprintTree hT 0 0 ∧
      branchMisprint < dpR misprintTree hT 0 0 := by
  let hT := isTree_misprintTree
  let instLF : misprintTree.LocallyFinite := fun v ↦ Fintype.ofFinite (misprintTree.neighborSet v)
  let _ : misprintTree.LocallyFinite := instLF
  have hC0 : hT.childrenFinset 0 0 = {1, 2} := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases u <;> decide
  have hC1 : hT.childrenFinset 0 1 = {3} := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.mem_singleton]
    fin_cases u <;> decide
  have hC2 : hT.childrenFinset 0 2 = {4, 5, 6} := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases u <;> decide
  have hC3 : hT.childrenFinset 0 3 = ∅ := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.notMem_empty]
    fin_cases u <;> decide
  have hC4 : hT.childrenFinset 0 4 = ∅ := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.notMem_empty]
    fin_cases u <;> decide
  have hC5 : hT.childrenFinset 0 5 = ∅ := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.notMem_empty]
    fin_cases u <;> decide
  have hC6 : hT.childrenFinset 0 6 = ∅ := by
    ext u; simp only [mem_childrenFinset_misprintTree instLF, Finset.notMem_empty]
    fin_cases u <;> decide
  have hL3 : dpR misprintTree hT 0 3 = 1 ∧ dpR' misprintTree hT 0 3 = 1 ∧
      dpR'' misprintTree hT 0 3 = 0 := ⟨dpR_leaf hC3, dpR'_leaf hC3, dpR''_leaf hC3⟩
  have hL4 : dpR misprintTree hT 0 4 = 1 ∧ dpR' misprintTree hT 0 4 = 1 ∧
      dpR'' misprintTree hT 0 4 = 0 := ⟨dpR_leaf hC4, dpR'_leaf hC4, dpR''_leaf hC4⟩
  have hL5 : dpR misprintTree hT 0 5 = 1 ∧ dpR' misprintTree hT 0 5 = 1 ∧
      dpR'' misprintTree hT 0 5 = 0 := ⟨dpR_leaf hC5, dpR'_leaf hC5, dpR''_leaf hC5⟩
  have hL6 : dpR misprintTree hT 0 6 = 1 ∧ dpR' misprintTree hT 0 6 = 1 ∧
      dpR'' misprintTree hT 0 6 = 0 := ⟨dpR_leaf hC6, dpR'_leaf hC6, dpR''_leaf hC6⟩
  have h1ne : (hT.childrenFinset 0 1).Nonempty := by rw [hC1]; exact Finset.singleton_nonempty _
  have h2ne : (hT.childrenFinset 0 2).Nonempty := by rw [hC2]; exact ⟨4, by decide⟩
  have h0ne : (hT.childrenFinset 0 0).Nonempty := by rw [hC0]; exact ⟨1, by decide⟩
  have hV1 : dpR misprintTree hT 0 1 = 1 ∧ dpR' misprintTree hT 0 1 = 1 ∧
      dpR'' misprintTree hT 0 1 = 1 := by
    have hIn : dpRIn misprintTree hT 0 1 = 1 := by
      rw [dpRIn_eq h1ne, hC1, biInf_singleton, Finset.erase_singleton, Finset.sum_empty, add_zero,
        hL3.2.2, add_zero]
    have hR''1 : dpR'' misprintTree hT 0 1 = 1 := by
      rw [dpR''_eq h1ne, ← dpRIn_eq h1ne, hIn, hC1, Finset.sum_singleton, hL3.1, min_self]
    have hR'1 : dpR' misprintTree hT 0 1 = 1 := by
      rw [dpR'_eq h1ne, ← dpRIn_eq h1ne, hIn, hC1, biInf_singleton, hC3, biInf_empty, add_top,
        top_add, min_top_right]
    have hR'''1 : dpR''' misprintTree hT 0 1 = 1 := by
      rw [dpR'''_eq, hC1, biInf_singleton, hC3, Finset.sum_empty, add_zero, Finset.erase_singleton,
        Finset.sum_empty, add_zero, biInf_singleton, Finset.erase_singleton, biInf_empty,
        min_top_right]
    exact ⟨by rw [dpR_eq h1ne, ← dpRIn_eq h1ne, hIn, hR'''1, min_self], hR'1, hR''1⟩
  have hV2 : dpR misprintTree hT 0 2 = 3 ∧ dpR' misprintTree hT 0 2 = 3 ∧
      dpR'' misprintTree hT 0 2 = 3 := by
    have hIn : dpRIn misprintTree hT 0 2 = 3 := by
      rw [dpRIn_eq h2ne, hC2, biInf_insert, biInf_insert, biInf_singleton,
        show ({4, 5, 6} : Finset (Fin 7)).erase 4 = {5, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 5 = {4, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 6 = {4, 5} by decide,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hL4.2.2, hL5.2.2, hL6.2.2, hL4.2.1, hL5.2.1, hL6.2.1]
      rfl
    have hR''2 : dpR'' misprintTree hT 0 2 = 3 := by
      rw [dpR''_eq h2ne, ← dpRIn_eq h2ne, hIn, hC2, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hL4.1, hL5.1, hL6.1]
      rfl
    have hR'2 : dpR' misprintTree hT 0 2 = 3 := by
      rw [dpR'_eq h2ne, ← dpRIn_eq h2ne, hIn, hC2, biInf_insert, biInf_insert, biInf_singleton,
        hC4, hC5, hC6, biInf_empty]
      simp only [add_top, top_add, min_self, min_top_right]
    have hR'''2 : dpR''' misprintTree hT 0 2 = 3 := by
      rw [dpR'''_eq, hC2, biInf_insert, biInf_insert, biInf_singleton, hC4, hC5, hC6,
        Finset.sum_empty, add_zero,
        show ({4, 5, 6} : Finset (Fin 7)).erase 4 = {5, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 5 = {4, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 6 = {4, 5} by decide,
        Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        hL4.1, hL5.1, hL6.1]
      rw [biInf_insert, biInf_insert, biInf_singleton,
        show ({4, 5, 6} : Finset (Fin 7)).erase 4 = {5, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 5 = {4, 6} by decide,
        show ({4, 5, 6} : Finset (Fin 7)).erase 6 = {4, 5} by decide,
        biInf_insert, biInf_singleton, biInf_insert, biInf_singleton, biInf_insert, biInf_singleton,
        hC4, hC5, hC6, biInf_empty]
      simp only [add_top, top_add, min_self, min_top_right]
      rfl
    exact ⟨by rw [dpR_eq h2ne, ← dpRIn_eq h2ne, hIn, hR'''2, min_self], hR'2, hR''2⟩
  have h1inner : (⨅ x ∈ hT.childrenFinset 0 1, dpR'' misprintTree hT 0 x +
      ∑ y ∈ (hT.childrenFinset 0 1).erase x, dpR' misprintTree hT 0 y) = 0 := by
    rw [hC1, biInf_singleton, Finset.erase_singleton, Finset.sum_empty, add_zero, hL3.2.2]
  have h2inner : (⨅ x ∈ hT.childrenFinset 0 2, dpR'' misprintTree hT 0 x +
      ∑ y ∈ (hT.childrenFinset 0 2).erase x, dpR' misprintTree hT 0 y) = 2 := by
    rw [hC2, biInf_insert, biInf_insert, biInf_singleton,
      show ({4, 5, 6} : Finset (Fin 7)).erase 4 = {5, 6} by decide,
      show ({4, 5, 6} : Finset (Fin 7)).erase 5 = {4, 6} by decide,
      show ({4, 5, 6} : Finset (Fin 7)).erase 6 = {4, 5} by decide,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      hL4.2.2, hL5.2.2, hL6.2.2, hL4.2.1, hL5.2.1, hL6.2.1]
    rfl
  have hdpR'''0 : dpR''' misprintTree hT 0 0 = 4 := by
    rw [dpR'''_eq, hC0, biInf_insert, biInf_singleton, biInf_insert, biInf_singleton,
      show ({1, 2} : Finset (Fin 7)).erase 1 = {2} by decide,
      show ({1, 2} : Finset (Fin 7)).erase 2 = {1} by decide,
      biInf_singleton, biInf_singleton, Finset.erase_singleton, Finset.sum_empty, add_zero,
      Finset.sum_singleton, Finset.sum_singleton, hV1.1, hV2.1, h1inner, h2inner, hC1, hC2,
      Finset.sum_singleton, hL3.2.1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hL4.2.1, hL5.2.1, hL6.2.1]
    rfl
  have hdpR0 : dpR misprintTree hT 0 0 = 4 := by
    rw [dpR_eq h0ne, ← dpRIn_eq h0ne, dpRIn_eq h0ne, hdpR'''0, hC0, biInf_insert, biInf_singleton,
      show ({1, 2} : Finset (Fin 7)).erase 1 = {2} by decide,
      show ({1, 2} : Finset (Fin 7)).erase 2 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton, hV1.2.2, hV2.2.1, hV2.2.2, hV1.2.1]
    rfl
  have hmis_le : (⨅ u ∈ hT.childrenFinset 0 0, ⨅ w ∈ hT.childrenFinset 0 0,
      (2 + (⨅ x ∈ hT.childrenFinset 0 u, (dpR'' misprintTree hT 0 x +
          ∑ y ∈ (hT.childrenFinset 0 u).erase x, dpR' misprintTree hT 0 y)) +
        (⨅ x ∈ hT.childrenFinset 0 w, (dpR'' misprintTree hT 0 x +
          ∑ y ∈ (hT.childrenFinset 0 u).erase x, dpR' misprintTree hT 0 y)) +
        ∑ x ∈ ((hT.childrenFinset 0 0).erase u).erase w, dpR misprintTree hT 0 x)) ≤ 3 := by
    refine le_trans (iInf₂_le (1 : Fin 7) (by rw [hC0]; decide))
      (le_trans (iInf₂_le (2 : Fin 7) (by rw [hC0]; decide)) ?_)
    have h12_em : ((hT.childrenFinset 0 0).erase 1).erase 2 = ∅ := by rw [hC0]; decide
    have h4_mem : (4 : Fin 7) ∈ hT.childrenFinset 0 2 := by rw [hC2]; decide
    rw [h12_em, Finset.sum_empty, add_zero, h1inner]
    refine le_trans (add_le_add (le_refl _) (iInf₂_le (4 : Fin 7) h4_mem)) ?_
    rw [hL4.2.2, zero_add, show (hT.childrenFinset 0 1).erase 4 = {3} by rw [hC1]; decide,
      Finset.sum_singleton, hL3.2.1]
    decide
  exact ⟨hmis_le, hdpR'''0, hdpR0, lt_of_le_of_lt hmis_le (by rw [hdpR'''0]; decide),
    lt_of_le_of_lt hmis_le (by rw [hdpR0]; decide)⟩

end MisprintEqsErrata

end Papers.arxiv_2106_14314
