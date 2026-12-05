module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica K. Thompson, Ojas Parekh, Kunal
   Marwaha, "An explicit vector algorithm for high-girth MaxCut", arXiv:2108.12477,
   https://arxiv.org/abs/2108.12477, DOI: https://doi.org/10.1137/1.9781611977066.17. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12477.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Girth Regular Graph Geometry and Explicit Vector Inner Products

Combinatorial distance-sphere and edge-branch counting for finite `d`-regular graphs of girth at
least `2k`, together with exact norm and edge inner product identities for the distance-dependent
explicit vector assignments of Sections 1.1, 2, and 3 of `arXiv:2108.12477`.

## Main definitions

* `Papers.arxiv_2108_12477.edistSphere`: the distance-`ℓ` sphere `{x ∈ V | G.edist u x = ℓ}`.
* `Papers.arxiv_2108_12477.edgeBranch`: the edge-oriented distance shell
  `{x ∈ V | G.edist u x = ℓ ∧ G.edist v x = ℓ + 1}`.

## Main results

* `Papers.arxiv_2108_12477.card_edistSphere`: in a finite `d`-regular graph with
  `(2 * k : ℕ∞) ≤ G.egirth`, every sphere of radius `ℓ < k` has size `1` (`ℓ = 0`) or
  `d * (d - 1) ^ (ℓ - 1)` (`1 ≤ ℓ < k`).
* `Papers.arxiv_2108_12477.card_edgeBranch`: for any edge `G.Adj u v` and `ℓ + 1 < k`, the
  edge branch `edgeBranch G u v ℓ` has exact cardinality `(d - 1) ^ ℓ`.
* `Papers.arxiv_2108_12477.norm_sq_explicitVec`, `inner_explicitVec_of_adj`: exact norm-squared
  and edge inner product formulas (`main.tex`, lines 304–305).
* `Papers.arxiv_2108_12477.norm_explicitVecFromBeta`, `inner_explicitVecFromBeta_of_adj`: unit
  norm and quadratic form `βᵀ A_k β` after rescaling (`main.tex`, lines 309–323).
* `Papers.arxiv_2108_12477.graphExpectedCut_carlsonVec`: Section 1.1 motivating example of
  Carlson et al. (2020) (`main.tex`, lines 266–280).
* `Papers.arxiv_2108_12477.inner_explicitVec_eq_sum_spheres`: Section 3 linear-factor-of-i.i.d.
  Gaussian wave decomposition (`main.tex`, line 386).
-/

public section

open Real SimpleGraph
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_12477

/-! ### Path uniqueness and distance spheres under girth bounds -/

section HighGirthCombinatorics

variable {V : Type*} {G : SimpleGraph V}

/-- Unique path within girth radius: if two paths `p, q : G.Walk u v` satisfy
`p.length + q.length < G.egirth`, then `p = q`. -/
private lemma eq_of_isPath_of_length_add_lt_egirth {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : (p.length + q.length : ℕ∞) < G.egirth) :
    p = q := by
  by_contra hne
  obtain ⟨w, -, -, c, hc, hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hle : G.egirth ≤ (p.length + q.length : ℕ∞) := by
    calc G.egirth ≤ (c.length : ℕ∞) := hc.egirth_le_length
      _ ≤ ((p.length + q.length : ℕ) : ℕ∞) := Nat.cast_le.mpr hcl
      _ = (p.length : ℕ∞) + q.length := Nat.cast_add _ _
  exact not_lt_of_ge hle hlen

/-- Every simple path `p : G.Walk u v` with `2 * p.length < G.egirth` realizes `G.edist u v`. -/
private lemma edist_eq_length_of_isPath_of_two_mul_lt_egirth {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : (2 * p.length : ℕ∞) < G.egirth) :
    G.edist u v = p.length := by
  refine le_antisymm p.edist_le ?_
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  have hq_le : q.length ≤ p.length := hq_dist ▸ G.dist_le p
  have hsum : (p.length + q.length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    exact_mod_cast (by omega : p.length + q.length ≤ 2 * p.length)
  have hpq : p = q := eq_of_isPath_of_length_add_lt_egirth hp hq hsum
  rw [hpq, hq_dist, p.reachable.coe_dist_eq_edist]

private lemma penultimate_mem_support {u v : V} (p : G.Walk u v) : p.penultimate ∈ p.support := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    cases q with
    | nil => simp
    | cons _ _ =>
      rw [Walk.penultimate_cons_of_not_nil _ _ Walk.not_nil_cons]
      exact List.mem_cons_of_mem _ ih

private lemma penultimate_append_of_not_nil {u w v : V} (q : G.Walk u w) {r : G.Walk w v}
    (hr : ¬ r.Nil) : (q.append r).penultimate = r.penultimate := by
  induction q with
  | nil => rfl
  | cons _ q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with
      | nil => exact hr hnil
      | cons _ _ => exact Walk.not_nil_cons hnil
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]

private lemma isPath_concat_of_ne_penultimate {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate)
    (hlen : (2 * p.length + 1 : ℕ∞) < G.egirth) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_not_nil : ¬ r.Nil := fun hnil ↦ by
    cases hnil
    exact hadj.ne rfl
  have he_not_mem : s(v, w) ∉ r.edges := fun he ↦ by
    have hpen : w = r.penultimate := hr.eq_penultimate_of_mem_edges he
    have hp_pen : p.penultimate = r.penultimate := by
      rw [hp_eq, penultimate_append_of_not_nil q hr_not_nil]
    exact hw (hpen.trans hp_pen.symm)
  have hc : (Walk.cons hadj r).IsCycle :=
    (Walk.cons_isCycle_iff r hadj).mpr ⟨hr, he_not_mem⟩
  have hrl : r.length ≤ p.length := by
    have := congrArg Walk.length hp_eq
    rw [Walk.length_append] at this
    omega
  have hcl : ((Walk.cons hadj r).length : ℕ∞) < G.egirth := by
    refine lt_of_le_of_lt ?_ hlen
    rw [Walk.length_cons]
    exact_mod_cast (by omega : r.length + 1 ≤ 2 * p.length + 1)
  exact not_le_of_gt hcl hc.egirth_le_length

/-- No vertex can sit at equal distance `r` from both endpoints of an edge when
`2 * r + 1 < G.egirth`. -/
theorem edist_ne_of_adj_of_lt_egirth {u v x : V} (hadj : G.Adj u v) {r : ℕ}
    (hu : G.edist u x = r) (hv : G.edist v x = r)
    (hg : (2 * r + 1 : ℕ∞) < G.egirth) : False := by
  have hru : G.Reachable u x := edist_ne_top_iff_reachable.mp (by rw [hu]; simp)
  have hrv : G.Reachable v x := edist_ne_top_iff_reachable.mp (by rw [hv]; simp)
  obtain ⟨p, hp, hpl⟩ := hru.exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := hrv.exists_path_of_dist
  have hpr : p.length = r := hpl.trans (Nat.cast_injective (hru.coe_dist_eq_edist.trans hu))
  have hqr : q.length = r := hql.trans (Nat.cast_injective (hrv.coe_dist_eq_edist.trans hv))
  have hv_not_mem : v ∉ p.support := fun hmem ↦ by
    obtain ⟨p₁, p₂, -, -, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
    have hp₁_pos : 0 < p₁.length := by
      cases p₁ with
      | nil => exact absurd rfl hadj.ne
      | cons _ _ => simp
    have hlen : p.length = p₁.length + p₂.length := by rw [hp_eq, Walk.length_append]
    have hp₂_lt : (p₂.length : ℕ∞) < (r : ℕ∞) := by exact_mod_cast (by omega : p₂.length < r)
    have hle : G.edist v x ≤ p₂.length := p₂.edist_le
    rw [hv] at hle
    exact not_lt_of_ge hle hp₂_lt
  have hp_ext : (Walk.cons hadj.symm p).IsPath := hp.cons hv_not_mem
  have hsum : ((Walk.cons hadj.symm p).length + q.length : ℕ∞) < G.egirth := by
    rw [Walk.length_cons, hpr, hqr]
    exact_mod_cast (by simpa [two_mul, add_assoc, add_comm, add_left_comm] using hg)
  have heq : Walk.cons hadj.symm p = q := eq_of_isPath_of_length_add_lt_egirth hp_ext hq hsum
  have hlen_eq := congrArg Walk.length heq
  rw [Walk.length_cons, hpr, hqr] at hlen_eq
  omega

/-- The distance-`ℓ` sphere `{x ∈ V | G.edist u x = ℓ}` around a vertex `u`. -/
noncomputable def edistSphere (G : SimpleGraph V) [Fintype V] (u : V) (ℓ : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun x ↦ G.edist u x = ℓ

/-- The edge-oriented distance shell `{x ∈ V | G.edist u x = ℓ ∧ G.edist v x = ℓ + 1}`. -/
noncomputable def edgeBranch (G : SimpleGraph V) [Fintype V] (u v : V) (ℓ : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun x ↦ G.edist u x = ℓ ∧ G.edist v x = (ℓ + 1 : ℕ)

section FiniteSpheres

variable [Fintype V]

/-- Membership characterization for `edistSphere`. -/
theorem mem_edistSphere {u x : V} {ℓ : ℕ} :
    x ∈ edistSphere G u ℓ ↔ G.edist u x = ℓ := by
  classical simp [edistSphere]

/-- Spheres of distinct radii around the same vertex are disjoint. -/
theorem disjoint_edistSphere (u : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (edistSphere G u i) (edistSphere G u j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  rw [mem_edistSphere] at hi hj
  exact hij (Nat.cast_injective (hi.symm.trans hj))

/-- The radius-`0` sphere around `u` is the singleton `{u}`. -/
theorem edistSphere_zero (u : V) : edistSphere G u 0 = {u} := by
  ext x
  simp only [mem_edistSphere, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

/-- The radius-`0` sphere has cardinality `1`. -/
theorem card_edistSphere_zero (u : V) : (edistSphere G u 0).card = 1 := by
  rw [edistSphere_zero, Finset.card_singleton]

/-- The radius-`1` sphere around `u` is `G.neighborFinset u`. -/
theorem edistSphere_one [DecidableRel G.Adj] (u : V) :
    edistSphere G u 1 = G.neighborFinset u := by
  ext x
  simp [mem_edistSphere, mem_neighborFinset]

/-- The radius-`1` sphere has cardinality `G.degree u`. -/
theorem card_edistSphere_one [DecidableRel G.Adj] (u : V) :
    (edistSphere G u 1).card = G.degree u := by
  rw [edistSphere_one, card_neighborFinset_eq_degree]

/-- Exact one-step expansion of distance spheres in a finite `d`-regular graph within the girth
radius: for `1 ≤ ℓ` and `ℓ + 1 < k` with `(2 * k : ℕ∞) ≤ G.egirth`,
`#(edistSphere G u (ℓ + 1)) = (d - 1) * #(edistSphere G u ℓ)`. -/
private lemma card_edistSphere_succ [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * k : ℕ∞) ≤ G.egirth) (u : V) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ + 1 < k) :
    (edistSphere G u (ℓ + 1)).card = (d - 1) * (edistSphere G u ℓ).card := by
  classical
  have hex : ∀ v ∈ edistSphere G u ℓ,
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ := fun v hv ↦ by
    have hed : G.edist u v = ℓ := mem_edistSphere.mp hv
    have hr : G.Reachable u v := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    obtain ⟨p, hp, hpl⟩ := hr.exists_path_of_dist
    have hdist : G.dist u v = ℓ := Nat.cast_injective (hr.coe_dist_eq_edist.trans hed)
    exact ⟨p, hp, hpl.trans hdist⟩
  let fwd : V → Finset V := fun v ↦
    if hv : v ∈ edistSphere G u ℓ then
      (G.neighborFinset v).erase (Classical.choose (hex v hv)).penultimate
    else ∅
  have hlt_2ℓ_1 : (2 * ℓ + 1 : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * ℓ + 1 < 2 * k)) hg
  have hlt_2ℓ_2 : (2 * (ℓ + 1) : ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (ℓ + 1) < 2 * k)) hg
  have hfwd_eq : (edistSphere G u ℓ).biUnion fwd = edistSphere G u (ℓ + 1) := by
    apply Finset.Subset.antisymm
    · intro w hw
      obtain ⟨v, hv, hwf⟩ := Finset.mem_biUnion.mp hw
      simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hwf
      set p := Classical.choose (hex v hv)
      obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex v hv)
      have hpl' : p.length = ℓ := hpl
      have hlen1 : (2 * p.length + 1 : ℕ∞) < G.egirth := by
        rw [hpl']; exact hlt_2ℓ_1
      have hp_cat : (p.concat hwf.2).IsPath :=
        isPath_concat_of_ne_penultimate hp hwf.2 hwf.1 hlen1
      have hlen2 : (2 * (p.concat hwf.2).length : ℕ∞) < G.egirth := by
        rw [Walk.length_concat, hpl']; exact hlt_2ℓ_2
      have hed := edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_cat hlen2
      rw [Walk.length_concat, hpl'] at hed
      exact mem_edistSphere.mpr (by exact_mod_cast hed)
    · intro w hw
      have hed : G.edist u w = (ℓ + 1 : ℕ) := mem_edistSphere.mp hw
      have hr : G.Reachable u w := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
      obtain ⟨q, hq, hql⟩ := hr.exists_path_of_dist
      have hql' : q.length = ℓ + 1 :=
        hql.trans (Nat.cast_injective (hr.coe_dist_eq_edist.trans hed))
      have hqr_path : q.reverse.IsPath := hq.reverse
      have hqr_len : q.reverse.length = ℓ + 1 := by rw [Walk.length_reverse, hql']
      cases hrev : q.reverse with
      | nil =>
        rw [hrev, Walk.length_nil] at hqr_len
        omega
      | cons hadj r =>
        rename_i v
        rw [hrev] at hqr_path hqr_len
        have hr_path : r.IsPath := hqr_path.of_cons
        have hw_not_r : w ∉ r.support := (Walk.cons_isPath_iff hadj r).mp hqr_path |>.2
        have hrl : r.length = ℓ := by rw [Walk.length_cons] at hqr_len; omega
        have hq'_path : r.reverse.IsPath := hr_path.reverse
        have hq'_len : r.reverse.length = ℓ := by rw [Walk.length_reverse, hrl]
        have hv_edist : G.edist u v = ℓ := by
          have hlt2ℓ : (2 * r.reverse.length : ℕ∞) < G.egirth := by
            rw [hq'_len]
            exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * ℓ < 2 * k)) hg
          simpa [hq'_len] using edist_eq_length_of_isPath_of_two_mul_lt_egirth hq'_path hlt2ℓ
        have hv : v ∈ edistSphere G u ℓ := mem_edistSphere.mpr hv_edist
        refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
        simp only [fwd, hv, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset]
        refine ⟨?_, hadj.symm⟩
        set p := Classical.choose (hex v hv)
        obtain ⟨hp, hpl⟩ := Classical.choose_spec (hex v hv)
        have hpl' : p.length = ℓ := hpl
        have hsum : (p.length + r.reverse.length : ℕ∞) < G.egirth := by
          rw [hpl', hq'_len]
          exact lt_of_lt_of_le (by exact_mod_cast (by omega : ℓ + ℓ < 2 * k)) hg
        have hp_eq : p = r.reverse := eq_of_isPath_of_length_add_lt_egirth hp hq'_path hsum
        intro hw_eq
        have hpen_mem : p.penultimate ∈ r.support := by
          rw [hp_eq]
          have hm : r.reverse.penultimate ∈ r.reverse.support := penultimate_mem_support r.reverse
          rwa [Walk.support_reverse, List.mem_reverse] at hm
        exact hw_not_r (hw_eq ▸ hpen_mem)
  have hdisj : (edistSphere G u ℓ : Set V).PairwiseDisjoint fwd := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [fwd, hv₁, hv₂, ↓reduceDIte, Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    set p₁ := Classical.choose (hex v₁ hv₁)
    obtain ⟨hp₁, hpl₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    have hpl₁' : p₁.length = ℓ := hpl₁
    set p₂ := Classical.choose (hex v₂ hv₂)
    obtain ⟨hp₂, hpl₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    have hpl₂' : p₂.length = ℓ := hpl₂
    have hlen1 : (2 * p₁.length + 1 : ℕ∞) < G.egirth := by rw [hpl₁']; exact hlt_2ℓ_1
    have hlen2 : (2 * p₂.length + 1 : ℕ∞) < G.egirth := by rw [hpl₂']; exact hlt_2ℓ_1
    have hc₁ : (p₁.concat hw₁.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₁ hw₁.2 hw₁.1 hlen1
    have hc₂ : (p₂.concat hw₂.2).IsPath :=
      isPath_concat_of_ne_penultimate hp₂ hw₂.2 hw₂.1 hlen2
    have hsum : ((p₁.concat hw₁.2).length + (p₂.concat hw₂.2).length : ℕ∞) < G.egirth := by
      rw [Walk.length_concat, Walk.length_concat, hpl₁', hpl₂']
      exact lt_of_lt_of_le (by exact_mod_cast (by omega : (ℓ + 1) + (ℓ + 1) < 2 * k)) hg
    have heq := eq_of_isPath_of_length_add_lt_egirth hc₁ hc₂ hsum
    have hpen := congrArg Walk.penultimate heq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hne hpen
  have hcard_fwd : ∀ v ∈ edistSphere G u ℓ, (fwd v).card = d - 1 := fun v hv ↦ by
    simp only [fwd, hv, ↓reduceDIte]
    set p := Classical.choose (hex v hv)
    obtain ⟨_, hpl⟩ := Classical.choose_spec (hex v hv)
    have hpl' : p.length = ℓ := hpl
    have hne0 : ¬ p.Nil := fun hn ↦ by
      have hz := Walk.Nil.length_eq_zero hn
      omega
    have hadj_pen : G.Adj p.penultimate v := p.adj_penultimate hne0
    have hmem_pen : p.penultimate ∈ G.neighborFinset v :=
      (mem_neighborFinset G v p.penultimate).mpr hadj_pen.symm
    rw [Finset.card_erase_of_mem hmem_pen, card_neighborFinset_eq_degree, hreg v]
  rw [← hfwd_eq, Finset.card_biUnion hdisj]
  calc
    ∑ v ∈ edistSphere G u ℓ, (fwd v).card
      = ∑ _v ∈ edistSphere G u ℓ, (d - 1) := Finset.sum_congr rfl hcard_fwd
    _ = (d - 1) * (edistSphere G u ℓ).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact sphere cardinality in a finite `d`-regular graph of girth at least `2k`:
for every `u : V` and `ℓ < k`,
`#(edistSphere G u ℓ) = if ℓ = 0 then 1 else d * (d - 1) ^ (ℓ - 1)`. -/
theorem card_edistSphere [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * k : ℕ∞) ≤ G.egirth) (u : V) {ℓ : ℕ} (hℓ : ℓ < k) :
    (edistSphere G u ℓ).card = if ℓ = 0 then 1 else d * (d - 1) ^ (ℓ - 1) := by
  induction ℓ with
  | zero =>
    simp [card_edistSphere_zero]
  | succ m ih =>
    cases m with
    | zero =>
      simp [card_edistSphere_one, hreg u]
    | succ r =>
      have hstep := card_edistSphere_succ hreg hg u (ℓ := r + 1) (by omega) hℓ
      have hprev := ih (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hprev ⊢
      rw [hstep, hprev, pow_succ']
      ring

/-- Membership characterization for `edgeBranch`. -/
theorem mem_edgeBranch {u v x : V} {ℓ : ℕ} :
    x ∈ edgeBranch G u v ℓ ↔ G.edist u x = ℓ ∧ G.edist v x = (ℓ + 1 : ℕ) := by
  classical simp [edgeBranch]

/-- Exact edge-branch cardinality in a finite `d`-regular graph of girth at least `2k`:
for every edge `G.Adj u v` and `ℓ + 1 < k`, `#(edgeBranch G u v ℓ) = (d - 1) ^ ℓ`. -/
theorem card_edgeBranch [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * k : ℕ∞) ≤ G.egirth) {ℓ : ℕ} (hℓ : ℓ + 1 < k) :
    ∀ {u v : V}, G.Adj u v → (edgeBranch G u v ℓ).card = (d - 1) ^ ℓ := by
  classical
  induction ℓ with
  | zero =>
    intro u v hadj
    have heq : edgeBranch G u v 0 = {u} := by
      ext x
      simp only [mem_edgeBranch, Nat.cast_zero, zero_add, Nat.cast_one, edist_eq_zero_iff,
        Finset.mem_singleton]
      refine ⟨fun h ↦ h.1.symm, fun hx ↦ ⟨hx.symm, ?_⟩⟩
      subst hx
      exact edist_eq_one_iff_adj.mpr hadj.symm
    rw [heq, Finset.card_singleton, pow_zero]
  | succ m ih =>
    intro u v hadj
    have hdeg_pos : 1 ≤ d := by
      rw [← hreg u, ← card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
    have hdisj : Disjoint (edgeBranch G u v (m + 1)) (edgeBranch G v u m) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [mem_edgeBranch] at h1 h2
      have hEq : ((m + 2 : ℕ) : ℕ∞) = (m : ℕ∞) := h1.2.symm.trans h2.1
      have := Nat.cast_injective hEq
      omega
    have hunion : edistSphere G u (m + 1) = edgeBranch G u v (m + 1) ∪ edgeBranch G v u m := by
      ext x
      simp only [mem_edistSphere, Finset.mem_union, mem_edgeBranch]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.2)⟩
      have hvu : G.edist v u = 1 := edist_eq_one_iff_adj.mpr hadj.symm
      have huv : G.edist u v = 1 := edist_eq_one_iff_adj.mpr hadj
      have hle_hi : G.edist v x ≤ ((m + 2 : ℕ) : ℕ∞) := by
        calc G.edist v x ≤ G.edist v u + G.edist u x := G.edist_triangle
          _ = 1 + ((m + 1 : ℕ) : ℕ∞) := by rw [hvu, hx]
          _ = ((m + 2 : ℕ) : ℕ∞) := by norm_cast; omega
      have hne_top : G.edist v x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle_hi
      obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v x = s :=
        ⟨(G.edist v x).toNat, (ENat.natCast_toNat hne_top).symm⟩
      have hs_le : s ≤ m + 2 := by
        rw [hs] at hle_hi
        exact_mod_cast hle_hi
      have hle_lo : ((m + 1 : ℕ) : ℕ∞) ≤ ((1 + s : ℕ) : ℕ∞) := by
        calc ((m + 1 : ℕ) : ℕ∞) = G.edist u x := hx.symm
          _ ≤ G.edist u v + G.edist v x := G.edist_triangle
          _ = 1 + (s : ℕ∞) := by rw [huv, hs]
          _ = ((1 + s : ℕ) : ℕ∞) := by norm_cast
      have hs_ge : m ≤ s := by
        have : m + 1 ≤ 1 + s := by exact_mod_cast hle_lo
        omega
      have hs_ne : s ≠ m + 1 := fun hEq ↦ by
        have hg_lt : (2 * (m + 1) + 1 : ℕ∞) < G.egirth :=
          lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (m + 1) + 1 < 2 * k)) hg
        exact edist_ne_of_adj_of_lt_egirth hadj hx (hEq ▸ hs) hg_lt
      by_cases hsm : s = m
      · exact Or.inr ⟨hsm ▸ hs, hx⟩
      · have hs2 : s = m + 2 := by omega
        exact Or.inl ⟨hx, hs2 ▸ hs⟩
    have hcard_union :
        (edistSphere G u (m + 1)).card =
          (edgeBranch G u v (m + 1)).card + (edgeBranch G v u m).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hsphere := card_edistSphere hreg hg u (ℓ := m + 1) (by omega)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hsphere
    have hprev := ih (by omega) hadj.symm
    have hdecomp : d * (d - 1) ^ m = (d - 1) ^ (m + 1) + (d - 1) ^ m := by
      rw [pow_succ', ← add_one_mul, Nat.sub_add_cancel hdeg_pos]
    omega

end FiniteSpheres

end HighGirthCombinatorics

/-! ### Norm and edge inner product formulas for `explicitVec` -/

section ExplicitVectorIdentities

variable {V : Type*} {G : SimpleGraph V}

private lemma cast_regular_sphere_size (d : ℕ) (ℓ : ℕ) :
    ((d * (d - 1) ^ (ℓ - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ - 1) := by
  cases d with
  | zero => simp
  | succ m =>
    push_cast
    ring

private lemma explicitVec_apply_of_top (G : SimpleGraph V) (k : ℕ) (α : Fin k → ℝ)
    {i j : V} (h : G.edist i j = ⊤) : explicitVec G k α i j = 0 := by
  rw [explicitVec_apply, h]
  rfl

private lemma explicitVec_apply_of_coe (G : SimpleGraph V) (k : ℕ) (α : Fin k → ℝ)
    {i j : V} {r : ℕ} (h : G.edist i j = r) :
    explicitVec G k α i j = if hr : r < k then α ⟨r, hr⟩ else 0 := by
  rw [explicitVec_apply, h]

variable [Fintype V]

/-- Exact norm-squared formula for `explicitVec` (`main.tex`, line 305):
`‖v_i‖² = α_0² + ∑_{ℓ=1}^{k-1} d (d - 1)^{ℓ-1} α_ℓ²`. -/
theorem norm_sq_explicitVec [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * k : ℕ∞) ≤ G.egirth) (α : Fin k → ℝ) (i : V) :
    ‖explicitVec G k α i‖ ^ 2 =
      ∑ ℓ : Fin k,
        (if ℓ.1 = 0 then (1 : ℝ) else (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) * (α ℓ) ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : V, ‖explicitVec G k α i j‖ ^ 2 =
      ∑ ℓ : Fin k, if j ∈ edistSphere G i ℓ.1 then (α ℓ) ^ 2 else 0 := fun j ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    cases hed : G.edist i j with
    | top =>
      rw [explicitVec_apply_of_top G k α hed, zero_pow (by norm_num : 2 ≠ 0)]
      symm
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hnot : j ∉ edistSphere G i ℓ.1 := by simp [mem_edistSphere, hed]
      simp [hnot]
    | coe r =>
      rw [explicitVec_apply_of_coe G k α hed]
      by_cases hr : r < k
      · simp only [hr, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp [mem_edistSphere, hed]
        · intro ℓ _ hne
          have hnot : j ∉ edistSphere G i ℓ.1 := fun hmem ↦ by
            rw [mem_edistSphere, hed] at hmem
            exact hne (Fin.ext (Nat.cast_injective hmem.symm))
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · simp only [hr, ↓reduceDIte, zero_pow (by norm_num : 2 ≠ 0)]
        symm
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hnot : j ∉ edistSphere G i ℓ.1 := fun hmem ↦ by
          rw [mem_edistSphere, hed] at hmem
          have hEq : r = ℓ.1 := Nat.cast_injective hmem
          exact hr (hEq ▸ ℓ.2)
        simp [hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    card_edistSphere hreg hg i ℓ.2]
  split_ifs with h0
  · simp
  · rw [cast_regular_sphere_size]

/-- Exact inner product of `explicitVec` along any edge `G.Adj i j` (`main.tex`, line 304):
`⟪v_i, v_j⟫ = ∑_{ℓ=0}^{k-2} 2 (d - 1)^ℓ α_ℓ α_{ℓ+1}`. -/
theorem inner_explicitVec_of_adj [DecidableRel G.Adj] {d k : ℕ} (hreg : G.IsRegularOfDegree d)
    (hg : (2 * k : ℕ∞) ≤ G.egirth) (α : Fin k → ℝ) {i j : V} (hadj : G.Adj i j) :
    ⟪explicitVec G k α i, explicitVec G k α j⟫ =
      ∑ ℓ : Fin (k - 1),
        2 * ((d : ℝ) - 1) ^ ℓ.1 * α ⟨ℓ.1, by omega⟩ * α ⟨ℓ.1 + 1, by omega⟩ := by
  classical
  have hdeg_pos : 1 ≤ d := by
    rw [← hreg i, ← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨j, (mem_neighborFinset G i j).mpr hadj⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  have hterm : ∀ x : V,
      explicitVec G k α j x * explicitVec G k α i x =
        ∑ ℓ : Fin (k - 1),
          ((if x ∈ edgeBranch G i j ℓ.1 then
              α ⟨ℓ.1, by omega⟩ * α ⟨ℓ.1 + 1, by omega⟩ else 0) +
           (if x ∈ edgeBranch G j i ℓ.1 then
              α ⟨ℓ.1, by omega⟩ * α ⟨ℓ.1 + 1, by omega⟩ else 0)) := by
    intro x
    cases hi : G.edist i x with
    | top =>
      rw [explicitVec_apply_of_top G k α hi, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have h1 : x ∉ edgeBranch G i j ℓ.1 := by simp [mem_edgeBranch, hi]
      have h2 : x ∉ edgeBranch G j i ℓ.1 := fun hm ↦ by
        have hEq : (⊤ : ℕ∞) = ((ℓ.1 + 1 : ℕ) : ℕ∞) := hi.symm.trans (mem_edgeBranch.mp hm).2
        exact ENat.top_ne_natCast _ hEq
      simp [h1, h2]
    | coe r =>
      cases hj : G.edist j x with
      | top =>
        rw [explicitVec_apply_of_top G k α hj, zero_mul]
        symm
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have h1 : x ∉ edgeBranch G i j ℓ.1 := fun hm ↦ by
          have hEq : (⊤ : ℕ∞) = ((ℓ.1 + 1 : ℕ) : ℕ∞) := hj.symm.trans (mem_edgeBranch.mp hm).2
          exact ENat.top_ne_natCast _ hEq
        have h2 : x ∉ edgeBranch G j i ℓ.1 := by simp [mem_edgeBranch, hj]
        simp [h1, h2]
      | coe s =>
        rw [explicitVec_apply_of_coe G k α hi, explicitVec_apply_of_coe G k α hj]
        by_cases hr : r < k
        · by_cases hs : s < k
          · simp only [hr, hs, ↓reduceDIte]
            have hji : G.edist j i = 1 := edist_eq_one_iff_adj.mpr hadj.symm
            have hij : G.edist i j = 1 := edist_eq_one_iff_adj.mpr hadj
            have hs_le : s ≤ r + 1 := by
              have htri : G.edist j x ≤ G.edist j i + G.edist i x := G.edist_triangle
              rw [hji, hi, hj] at htri
              have : s ≤ 1 + r := by exact_mod_cast htri
              omega
            have hr_le : r ≤ s + 1 := by
              have htri : G.edist i x ≤ G.edist i j + G.edist j x := G.edist_triangle
              rw [hij, hi, hj] at htri
              have : r ≤ 1 + s := by exact_mod_cast htri
              omega
            have hrs_ne : r ≠ s := fun hEq ↦ by
              have hg_lt : (2 * r + 1 : ℕ∞) < G.egirth :=
                lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * r + 1 < 2 * k)) hg
              exact edist_ne_of_adj_of_lt_egirth hadj hi (hEq ▸ hj) hg_lt
            by_cases hsr : s = r + 1
            · have hr_lt : r < k - 1 := by omega
              symm
              rw [Finset.sum_eq_single ⟨r, hr_lt⟩]
              · have h1 : x ∈ edgeBranch G i j r := mem_edgeBranch.mpr ⟨hi, by rw [hj, hsr]⟩
                have h2 : x ∉ edgeBranch G j i r := fun hm ↦ by
                  have := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hj)
                  omega
                simp only [h1, ↓reduceIte, h2, add_zero]
                have hfin : (⟨r + 1, by omega⟩ : Fin k) = ⟨s, hs⟩ := Fin.ext hsr.symm
                rw [hfin, mul_comm]
              · intro ℓ _ hne
                have h1 : x ∉ edgeBranch G i j ℓ.1 := fun hm ↦ by
                  have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hi)
                  exact hne (Fin.ext hEq)
                have h2 : x ∉ edgeBranch G j i ℓ.1 := fun hm ↦ by
                  have hEq1 := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hj)
                  have hEq2 := Nat.cast_injective ((mem_edgeBranch.mp hm).2.symm.trans hi)
                  omega
                simp [h1, h2]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · have hrs : r = s + 1 := by omega
              have hs_lt : s < k - 1 := by omega
              symm
              rw [Finset.sum_eq_single ⟨s, hs_lt⟩]
              · have h1 : x ∉ edgeBranch G i j s := fun hm ↦ by
                  have := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hi)
                  omega
                have h2 : x ∈ edgeBranch G j i s := mem_edgeBranch.mpr ⟨hj, by rw [hi, hrs]⟩
                simp only [h1, ↓reduceIte, h2, zero_add]
                have hfin : (⟨s + 1, by omega⟩ : Fin k) = ⟨r, hr⟩ := Fin.ext hrs.symm
                rw [hfin]
              · intro ℓ _ hne
                have h1 : x ∉ edgeBranch G i j ℓ.1 := fun hm ↦ by
                  have hEq1 := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hi)
                  have hEq2 := Nat.cast_injective ((mem_edgeBranch.mp hm).2.symm.trans hj)
                  omega
                have h2 : x ∉ edgeBranch G j i ℓ.1 := fun hm ↦ by
                  have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hj)
                  exact hne (Fin.ext hEq)
                simp [h1, h2]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · simp only [hr, hs, ↓reduceDIte, zero_mul]
            symm
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            have h1 : x ∉ edgeBranch G i j ℓ.1 := fun hm ↦ by
              have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).2.symm.trans hj)
              omega
            have h2 : x ∉ edgeBranch G j i ℓ.1 := fun hm ↦ by
              have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hj)
              omega
            simp [h1, h2]
        · simp only [hr, ↓reduceDIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          have h1 : x ∉ edgeBranch G i j ℓ.1 := fun hm ↦ by
            have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).1.symm.trans hi)
            omega
          have h2 : x ∉ edgeBranch G j i ℓ.1 := fun hm ↦ by
            have hEq := Nat.cast_injective ((mem_edgeBranch.mp hm).2.symm.trans hi)
            omega
          simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_edgeBranch hreg hg (ℓ := ℓ.1) (by omega) hadj,
    card_edgeBranch hreg hg (ℓ := ℓ.1) (by omega) hadj.symm]
  have hcast : (((d - 1) ^ ℓ.1 : ℕ) : ℝ) = ((d : ℝ) - 1) ^ ℓ.1 := by
    rw [Nat.cast_pow, Nat.cast_sub hdeg_pos, Nat.cast_one]
  rw [hcast]
  ring

/-- Quadratic form expansion of `matrixA d k` (`main.tex`, line 309):
`βᵀ A_k β = ∑_{ℓ=0}^{k-2} (if ℓ = 0 then 2 a else 2 b) β_ℓ β_{ℓ+1}`. -/
theorem dotProduct_matrixA_mulVec (d k : ℕ) (β : Fin k → ℝ) :
    dotProduct β (matrixA d k *ᵥ β) =
      ∑ ℓ : Fin (k - 1),
        (if ℓ.1 = 0 then 2 * paramA d else 2 * paramB d) *
          β ⟨ℓ.1, by omega⟩ * β ⟨ℓ.1 + 1, by omega⟩ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsplit : ∀ i : Fin k,
      ∑ j : Fin k, β i * (matrixA d k i j * β j) =
        (if hi : i.1 + 1 < k then
          (if i.1 = 0 then paramA d else paramB d) * β i * β ⟨i.1 + 1, hi⟩ else 0) +
        (if hi : 0 < i.1 then
          (if i.1 = 1 then paramA d else paramB d) * β i * β ⟨i.1 - 1, by omega⟩ else 0) := by
    intro i
    have hterm : ∀ j : Fin k,
        β i * (matrixA d k i j * β j) =
          (if i.1 + 1 = j.1 then
            (if i.1 = 0 then paramA d else paramB d) * β i * β j else 0) +
          (if j.1 + 1 = i.1 then
            (if i.1 = 1 then paramA d else paramB d) * β i * β j else 0) := fun j ↦ by
      rw [matrixA_apply]
      split_ifs <;> first | omega | ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hi : i.1 + 1 < k
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp
        · intro j _ hne
          have hne_val : i.1 + 1 ≠ j.1 := fun hEq ↦ hne (Fin.ext hEq.symm)
          simp [hne_val]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne_val : i.1 + 1 ≠ j.1 := by omega
        simp [hne_val]
    · by_cases hi : 0 < i.1
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hi]
        · intro j _ hne
          have hne_val : j.1 + 1 ≠ i.1 := fun hEq ↦ hne (Fin.ext (by dsimp; omega))
          simp [hne_val]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne_val : j.1 + 1 ≠ i.1 := by omega
        simp [hne_val]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  cases k with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_zero, zero_add,
      Fin.val_castSucc, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hlt : ℓ.1 + 1 < m + 1 := Nat.succ_lt_succ ℓ.2
    simp only [hlt, ↓reduceDIte]
    have h1 : (ℓ.1 + 1 = 1) ↔ (ℓ.1 = 0) := by omega
    simp only [h1]
    have hc1 : (⟨ℓ.1, by omega⟩ : Fin (m + 1)) = ℓ.castSucc := Fin.ext rfl
    have hc2 : (⟨ℓ.1 + 1, hlt⟩ : Fin (m + 1)) = ℓ.succ := Fin.ext rfl
    rw [hc1, hc2]
    split_ifs <;> ring

/-- Norm-squared preservation under the `betaToAlpha` rescaling (`main.tex`, lines 305–315):
for `2 ≤ d` and any `β : EuclideanSpace ℝ (Fin k)`, `‖explicitVecFromBeta G d k β i‖² = ‖β‖²`. -/
theorem norm_sq_explicitVecFromBeta [DecidableRel G.Adj] {d k : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth)
    (β : EuclideanSpace ℝ (Fin k)) (i : V) :
    ‖explicitVecFromBeta G d k β i‖ ^ 2 = ‖β‖ ^ 2 := by
  rw [explicitVecFromBeta_eq, norm_sq_explicitVec hreg hg, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [betaToAlpha_apply, Real.norm_eq_abs, sq_abs]
  split_ifs with h0
  · ring
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) := by positivity
    have hpow_ne : ((d : ℝ) - 1) ^ (ℓ.1 - 1) ≠ 0 := by positivity
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp [hd0.ne', hpow_ne]

/-- Unit-vector feasibility of `explicitVecFromBeta`: if `‖β‖ = 1` and `2 ≤ d`, then every vertex
receives a unit vector in `EuclideanSpace ℝ V`. -/
theorem norm_explicitVecFromBeta [DecidableRel G.Adj] {d k : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth)
    {β : EuclideanSpace ℝ (Fin k)} (hβ : ‖β‖ = 1) (i : V) :
    ‖explicitVecFromBeta G d k β i‖ = 1 := by
  have hsq : ‖explicitVecFromBeta G d k β i‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_explicitVecFromBeta hd hreg hg β i, hβ]
  nlinarith [norm_nonneg (explicitVecFromBeta G d k β i)]

/-- Edge inner product identity for `explicitVecFromBeta` (`main.tex`, lines 309–323):
for `2 ≤ d` and any edge `G.Adj i j`, `⟪v_i, v_j⟫ = βᵀ A_k β`. -/
theorem inner_explicitVecFromBeta_of_adj [DecidableRel G.Adj] {d k : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth)
    (β : Fin k → ℝ) {i j : V} (hadj : G.Adj i j) :
    ⟪explicitVecFromBeta G d k β i, explicitVecFromBeta G d k β j⟫ =
      dotProduct β (matrixA d k *ᵥ β) := by
  rw [explicitVecFromBeta_eq, explicitVecFromBeta_eq, inner_explicitVec_of_adj hreg hg _ hadj,
    dotProduct_matrixA_mulVec]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [betaToAlpha_apply, betaToAlpha_apply]
  dsimp only
  by_cases h0 : ℓ.1 = 0
  · simp only [h0, ↓reduceIte, zero_add, one_ne_zero, pow_zero, mul_one, Nat.sub_self]
    rw [paramA_eq]
    ring
  · have hsucc_ne : ℓ.1 + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [h0, hsucc_ne, ↓reduceIte, Nat.add_sub_cancel]
    rw [paramB_eq]
    have hpow_pos1 : 0 < (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) := by positivity
    have hpow_pos2 : 0 < (d : ℝ) * ((d : ℝ) - 1) ^ ℓ.1 := by positivity
    have hpow_eq : ((d : ℝ) - 1) ^ ℓ.1 = ((d : ℝ) - 1) ^ (ℓ.1 - 1) * ((d : ℝ) - 1) := by
      cases hℓ : ℓ.1 with
      | zero => exact absurd hℓ h0
      | succ r => simp [pow_succ]
    have hmul_sqrt :
        √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) * √((d : ℝ) * ((d : ℝ) - 1) ^ ℓ.1) =
          (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) * √((d : ℝ) - 1) := by
      rw [← Real.sqrt_mul hpow_pos1.le, hpow_eq]
      have hrearr :
          (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) *
            ((d : ℝ) * (((d : ℝ) - 1) ^ (ℓ.1 - 1) * ((d : ℝ) - 1))) =
          ((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) ^ 2 * ((d : ℝ) - 1) := by ring
      rw [hrearr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpow_pos1.le]
    have hsd1 : √((d : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hd1
    have hcoeff :
        2 * ((d : ℝ) - 1) ^ ℓ.1 /
          (√((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) * √((d : ℝ) * ((d : ℝ) - 1) ^ ℓ.1)) =
        2 * (√((d : ℝ) - 1) / (d : ℝ)) := by
      rw [hmul_sqrt, hpow_eq]
      have hsq : √((d : ℝ) - 1) * √((d : ℝ) - 1) = (d : ℝ) - 1 := Real.mul_self_sqrt hd1.le
      have hne_p : ((d : ℝ) - 1) ^ (ℓ.1 - 1) ≠ 0 := by positivity
      field_simp [hd0.ne', hne_p, hsd1]
      linarith [hsq]
    calc
      2 * ((d : ℝ) - 1) ^ ℓ.1 *
          (β ⟨ℓ.1, by omega⟩ / √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1))) *
          (β ⟨ℓ.1 + 1, by omega⟩ / √((d : ℝ) * ((d : ℝ) - 1) ^ ℓ.1))
        = (2 * ((d : ℝ) - 1) ^ ℓ.1 /
            (√((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) * √((d : ℝ) * ((d : ℝ) - 1) ^ ℓ.1))) *
            β ⟨ℓ.1, by omega⟩ * β ⟨ℓ.1 + 1, by omega⟩ := by ring
      _ = 2 * (√((d : ℝ) - 1) / (d : ℝ)) * β ⟨ℓ.1, by omega⟩ * β ⟨ℓ.1 + 1, by omega⟩ := by
          rw [hcoeff]

/-! ### Section 1.1: Motivating triangle-free example (Carlson et al., 2020) -/

/-- Every vector in the triangle-free construction of Carlson et al. (2020) (`main.tex`,
lines 268–275) is a unit vector on any finite `d`-regular graph with `1 ≤ d`. -/
theorem norm_carlsonVec [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (i : V) :
    ‖carlsonVec G d i‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsq : ‖carlsonVec G d i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : V, ‖carlsonVec G d i j‖ ^ 2 =
        (if i = j then (1 : ℝ) / 2 else 0) +
        (if j ∈ G.neighborFinset i then (1 : ℝ) / (2 * (d : ℝ)) else 0) := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs, carlsonVec_apply]
      by_cases hij : i = j
      · subst hij
        have hnot : i ∉ G.neighborFinset i := by simp [mem_neighborFinset]
        simp only [↓reduceIte, hnot, add_zero, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · by_cases hadj : G.Adj i j
        · have hmem : j ∈ G.neighborFinset i := (mem_neighborFinset G i j).mpr hadj
          simp only [hij, ↓reduceIte, hadj, hmem, zero_add, div_pow, neg_sq, one_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
        · have hnot : j ∉ G.neighborFinset i := by simp [mem_neighborFinset, hadj]
          simp [hij, hadj, hnot]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hreg i]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hd_pos.ne']
    ring
  nlinarith [norm_nonneg (carlsonVec G d i)]

/-- On a triangle-free (`4 ≤ G.egirth`) graph, the Carlson et al. vectors satisfy
`⟪v_i, v_j⟫ = -1 / √d` on every edge `G.Adj i j` (`main.tex`, lines 276–280). -/
theorem inner_carlsonVec_of_adj [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (hg : (4 : ℕ∞) ≤ G.egirth) {i j : V} (hadj : G.Adj i j) :
    ⟪carlsonVec G d i, carlsonVec G d j⟫ = -1 / √(d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  have hterm : ∀ x : V,
      carlsonVec G d j x * carlsonVec G d i x =
        (if x = i then (1 / √2) * (-1 / √(2 * (d : ℝ))) else 0) +
        (if x = j then (-1 / √(2 * (d : ℝ))) * (1 / √2) else 0) := fun x ↦ by
    rw [carlsonVec_apply, carlsonVec_apply]
    by_cases hxi : x = i
    · subst hxi
      have hxj : x ≠ j := hadj.ne
      have hji : j ≠ x := hadj.ne.symm
      simp only [hji, hxj, ↓reduceIte, hadj.symm, add_zero]
      ring
    · by_cases hxj : x = j
      · subst hxj
        have hij : i ≠ x := hadj.ne
        simp only [hij, hxi, ↓reduceIte, hadj, zero_add]
        ring
      · have hix : i ≠ x := Ne.symm hxi
        have hjx : j ≠ x := Ne.symm hxj
        simp only [hxi, hxj, hix, hjx, ↓reduceIte, add_zero]
        by_cases h1 : G.Adj i x
        · have h2 : ¬ G.Adj j x := fun h2 ↦ by
            have hu : G.edist i x = 1 := edist_eq_one_iff_adj.mpr h1
            have hv : G.edist j x = 1 := edist_eq_one_iff_adj.mpr h2
            have hg_lt : (2 * 1 + 1 : ℕ∞) < G.egirth :=
              lt_of_lt_of_le (by norm_num) hg
            exact edist_ne_of_adj_of_lt_egirth hadj hu hv hg_lt
          simp [h1, h2]
        · simp [h1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hsd : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  have hs2_ne : √(2 : ℝ) ≠ 0 := by positivity
  field_simp [hsd, hs2_ne]
  nlinarith [hs2]

/-- Expected Goemans–Williamson cut size `(m / π) arccos(-1 / √d)` for the motivating triangle-free
vector assignment (`main.tex`, line 279). -/
theorem graphExpectedCut_carlsonVec [DecidableRel G.Adj] [DecidableEq V] [Fintype G.edgeSet]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (hg : (4 : ℕ∞) ≤ G.egirth) :
    graphExpectedCut G (carlsonVec G d) =
      (G.edgeFinset.card : ℝ) / π * arccos (-1 / √(d : ℝ)) :=
  graphExpectedCut_eq_of_const_inner G (norm_carlsonVec hd hreg)
    (fun _ _ hadj ↦ inner_carlsonVec_of_adj hd hg hadj)

/-! ### Section 3: Linear factor of i.i.d. / Gaussian wave decomposition -/

/-- For any Gaussian (or arbitrary) vector `z : EuclideanSpace ℝ V`, the inner product
`⟪explicitVec G k α i, z⟫` decomposes as the radial sum over distance spheres of radius `< k`
(`main.tex`, line 386): `x_i = ∑_{ℓ=0}^{k-1} ∑_{j : d(i, j) = ℓ} α_ℓ z_j`. -/
theorem inner_explicitVec_eq_sum_spheres (G : SimpleGraph V) (k : ℕ) (α : Fin k → ℝ)
    (z : EuclideanSpace ℝ V) (i : V) :
    ⟪explicitVec G k α i, z⟫ =
      ∑ ℓ : Fin k, ∑ j ∈ edistSphere G i ℓ.1, α ℓ * z j := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  have hterm : ∀ j : V,
      z j * explicitVec G k α i j =
        ∑ ℓ : Fin k, if j ∈ edistSphere G i ℓ.1 then α ℓ * z j else 0 := fun j ↦ by
    cases hed : G.edist i j with
    | top =>
      rw [explicitVec_apply_of_top G k α hed, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      have hnot : j ∉ edistSphere G i ℓ.1 := by simp [mem_edistSphere, hed]
      simp [hnot]
    | coe r =>
      rw [explicitVec_apply_of_coe G k α hed]
      by_cases hr : r < k
      · simp only [hr, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp [mem_edistSphere, hed, mul_comm]
        · intro ℓ _ hne
          have hnot : j ∉ edistSphere G i ℓ.1 := fun hm ↦ by
            rw [mem_edistSphere, hed] at hm
            exact hne (Fin.ext (Nat.cast_injective hm.symm))
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hr, ↓reduceDIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hnot : j ∉ edistSphere G i ℓ.1 := fun hm ↦ by
          rw [mem_edistSphere, hed] at hm
          exact hr ((Nat.cast_injective hm) ▸ ℓ.2)
        simp [hnot]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end ExplicitVectorIdentities

end Papers.arxiv_2108_12477
