module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.Probability

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of `Greedy_d` on Vertex-Subsampled Graphs (`lem:main_expec`, `lem:main_highp`)

Formalization of Section 4.1 (`lem:main_expec` and `lem:main_highp`, main.tex:448–484 &
Appendix A) of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms for
Maximum Bipartite Matching* (`arXiv:2107.07841`).

## Main definitions

- `greedySemiTrace`: ordered sequence of edges selected by `Greedy_d`.

## Main results

- `expected_greedySemiMatching_ge`: **Lemma (`lem:main_expec`, main.tex:448–477)**:
  `𝔼_{A'}[|Greedy_d(π_H)|] ≥ (d / (d + p)) * p * μ(G)`, proved via the paper's damage game,
  prefix downward closure under independent Bernoulli(`p`) sampling, and Wald's inequality
  (`walds_inequality_pmf`).
- `greedySemiMatching_self_bounding`: exact `(1, 0)`-self-bounding property of
  `mask ↦ |Greedy_d(π_{G[A'(mask) ∪ B]})|` via a 3-state degree-profile invariant.
- `greedySemiMatching_high_prob_scale`: **Lemma (`lem:main_highp`, main.tex:481–484)** with
  explicit scale `M ≥ μ(G)` and explicit deviation `6 * √(d * M * ln M)` holding with
  probability at least `1 - M^(-18)` (and hence `1 - 2 * μ(G)^(-18)`).
- `greedySemiMatching_high_prob`: direct statement of Lemma `lem:main_highp` for `M = μ(G)`.
-/

public section

namespace Papers.arxiv_2107_07841

open Cslib.Probability.PMF

/-! ### 1. Selection Trace of `Greedy_d` and Prefix Downward Closure -/

section Trace

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Ordered list of edges selected by `Greedy_d` starting from partial semi-matching `S`
along stream `l`. -/
@[expose]
def greedySemiTrace (d : ℕ) : Finset (A × B) → List (A × B) → List (A × B)
  | _, [] => []
  | S, e :: rest =>
    if BipartiteGraph.degA S e.1 = 0 ∧ BipartiteGraph.degB S e.2 < d then
      e :: greedySemiTrace d (insert e S) rest
    else
      greedySemiTrace d S rest

private theorem greedySemiTrace_spec (d : ℕ) (S : Finset (A × B)) (l : List (A × B)) :
    (greedySemiTrace d S l).Nodup ∧
    Disjoint (greedySemiTrace d S l).toFinset S ∧
    (greedySemiTrace d S l).toFinset ∪ S = l.foldl (greedySemiStep d) S := by
  induction l generalizing S with
  | nil =>
    simp [greedySemiTrace]
  | cons e rest ih =>
    simp only [greedySemiTrace, List.foldl_cons, greedySemiStep_eq_ite]
    split_ifs with h
    · have heNotS : e ∉ S := fun heS => by
        have hpos : 0 < BipartiteGraph.degA S e.1 :=
          BipartiteGraph.degA_pos_iff.mpr (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, heS⟩)
        omega
      obtain ⟨hnodup, hdisj, hunion⟩ := ih (insert e S)
      have heNotRest : e ∉ greedySemiTrace d (insert e S) rest := fun hmem =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hmem) (Finset.mem_insert_self e S)
      refine ⟨List.nodup_cons.mpr ⟨heNotRest, hnodup⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, Finset.disjoint_insert_left]
        exact ⟨heNotS, hdisj.mono_right (Finset.subset_insert e S)⟩
      · rw [List.toFinset_cons, ← hunion]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
    · exact ih S

/-- The edge set of `greedySemiTrace d ∅ π` equals `greedySemiMatching d π`. -/
theorem greedySemiTrace_toFinset (d : ℕ) (π : List (A × B)) :
    (greedySemiTrace d ∅ π).toFinset = greedySemiMatching d π := by
  have h := (greedySemiTrace_spec d ∅ π).2.2
  simpa [greedySemiMatching_eq_foldl] using h

/-- `greedySemiTrace d ∅ π` has no duplicates. -/
theorem greedySemiTrace_nodup (d : ℕ) (π : List (A × B)) :
    (greedySemiTrace d ∅ π).Nodup :=
  (greedySemiTrace_spec d ∅ π).1

/-- The length of `greedySemiTrace d ∅ π` equals `(greedySemiMatching d π).card`. -/
theorem greedySemiTrace_length (d : ℕ) (π : List (A × B)) :
    (greedySemiTrace d ∅ π).length = (greedySemiMatching d π).card := by
  rw [← greedySemiTrace_toFinset, List.toFinset_card_of_nodup (greedySemiTrace_nodup d π)]

private theorem greedySemiTrace_step_inv (d : ℕ) (S : Finset (A × B)) (l : List (A × B)) :
    ∀ k (hk : k < (greedySemiTrace d S l).length),
      let e := (greedySemiTrace d S l)[k]
      let Sk := S ∪ ((greedySemiTrace d S l).take k).toFinset
      e ∉ Sk ∧ BipartiteGraph.degA Sk e.1 = 0 ∧ BipartiteGraph.degB Sk e.2 < d := by
  induction l generalizing S with
  | nil =>
    intro k hk; simp [greedySemiTrace] at hk
  | cons x rest ih =>
    intro k hk
    simp only [greedySemiTrace] at hk ⊢
    split_ifs with h
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil, Finset.union_empty]
        have hxNotS : x ∉ S := fun hxS => by
          have hpos : 0 < BipartiteGraph.degA S x.1 :=
            BipartiteGraph.degA_pos_iff.mpr (BipartiteGraph.mem_leftVerts_iff.mpr ⟨x.2, hxS⟩)
          omega
        exact ⟨hxNotS, h.1, h.2⟩
      | succ k' =>
        have hk' : k' < (greedySemiTrace d (insert x S) rest).length :=
          Nat.lt_of_succ_lt_succ (by simpa [h] using hk)
        have hstep := ih (insert x S) k' hk'
        have hSkEq : S ∪ (x :: (greedySemiTrace d (insert x S) rest).take k').toFinset =
            insert x S ∪ ((greedySemiTrace d (insert x S) rest).take k').toFinset := by
          ext y
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        simpa only [List.getElem_cons_succ, List.take_succ_cons, hSkEq] using hstep
    · exact ih S k (by simpa [h] using hk)

private theorem greedySemiTrace_prefix_downward [Fintype A] [Fintype B] (d : ℕ) (a' : A)
    (mask : A → Bool) (l : List (A × B)) (S : Finset (A × B)) (xs : List (A × B))
    (hS : a' ∉ BipartiteGraph.leftVerts S)
    (hxs : a' ∉ BipartiteGraph.leftVerts xs.toFinset)
    (hpre : xs <+: greedySemiTrace d S
      (substream l (filterByMask Finset.univ mask) Finset.univ)) :
    xs <+: greedySemiTrace d S
      (substream l (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ) := by
  induction l generalizing S xs with
  | nil =>
    simpa [substream_nil, greedySemiTrace] using hpre
  | cons e rest ih =>
    cases xs with
    | nil => exact List.nil_prefix
    | cons x xs' =>
      by_cases hea' : e.1 = a'
      · have hsubR : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ =
            substream rest
              (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ := by
          simp [substream_cons, hea']
        rw [hsubR]
        by_cases hmL : mask e.1 = true
        · have hsubL : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
              e :: substream rest (filterByMask Finset.univ mask) Finset.univ := by
            simp [substream_cons, hmL]
          rw [hsubL, greedySemiTrace] at hpre
          split_ifs at hpre with hacc
          · exfalso
            have hxEq : x = e := by
              rcases hpre with ⟨t, ht⟩
              exact (List.cons.inj ht).1
            apply hxs
            rw [← hea', ← hxEq]
            exact BipartiteGraph.mem_leftVerts_iff.mpr
              ⟨x.2, List.mem_toFinset.mpr List.mem_cons_self⟩
          · exact ih S (x :: xs') hS hxs hpre
        · have hsubL : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
              substream rest (filterByMask Finset.univ mask) Finset.univ := by
            simp [substream_cons, hmL]
          rw [hsubL] at hpre
          exact ih S (x :: xs') hS hxs hpre
      · by_cases hmL : mask e.1 = true
        · have hsubL : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
              e :: substream rest (filterByMask Finset.univ mask) Finset.univ := by
            simp [substream_cons, hmL]
          have hsubR : substream (e :: rest)
              (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ =
              e :: substream rest
                (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ := by
            simp [substream_cons, Function.update_of_ne hea', hmL]
          rw [hsubL, greedySemiTrace] at hpre
          rw [hsubR, greedySemiTrace]
          split_ifs at hpre ⊢ with hacc
          · rcases hpre with ⟨t, ht⟩
            have hxEq : x = e := (List.cons.inj ht).1
            have hpre' : xs' <+: greedySemiTrace d (insert e S)
                (substream rest (filterByMask Finset.univ mask) Finset.univ) :=
              ⟨t, (List.cons.inj ht).2⟩
            have hS' : a' ∉ BipartiteGraph.leftVerts (insert e S) := by
              intro hmem
              obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp hmem
              rcases Finset.mem_insert.mp hb with hEq | hIn
              · exact hea' (congrArg Prod.fst hEq).symm
              · exact hS (BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, hIn⟩)
            have hxs' : a' ∉ BipartiteGraph.leftVerts xs'.toFinset := fun hmem => by
              obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp hmem
              exact hxs (BipartiteGraph.mem_leftVerts_iff.mpr
                ⟨b, List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hb))⟩)
            rw [hxEq]
            exact List.cons_prefix_cons.mpr ⟨rfl, ih (insert e S) xs' hS' hxs' hpre'⟩
          · exact ih S (x :: xs') hS hxs hpre
        · have hsubL : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
              substream rest (filterByMask Finset.univ mask) Finset.univ := by
            simp [substream_cons, hmL]
          have hsubR : substream (e :: rest)
              (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ =
              substream rest
                (filterByMask Finset.univ (Function.update mask a' false)) Finset.univ := by
            simp [substream_cons, Function.update_of_ne hea', hmL]
          rw [hsubL] at hpre
          rw [hsubR]
          exact ih S (x :: xs') hS hxs hpre

/-- Downward closure in a single coordinate under independent Bernoulli(`p`) sampling implies
`Pr[E ∧ mask a' = true] ≤ p * Pr[E]`. -/
private theorem downward_closed_coord_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a' : ι) (E : (ι → Bool) → Prop)
    [DecidablePred E]
    (hdown : ∀ mask : ι → Bool, E mask → E (Function.update mask a' false)) :
    (∑ mask : ι → Bool, if E mask ∧ mask a' = true then
        (subsamplePMF ι p hp0 hp1 mask).toReal else 0) ≤
      p * ∑ mask : ι → Bool, if E mask then (subsamplePMF ι p hp0 hp1 mask).toReal else 0 := by
  let P := subsamplePMF ι p hp0 hp1
  let Et := Finset.univ.filter fun mask : ι → Bool => E mask ∧ mask a' = true
  let Ef := Finset.univ.filter fun mask : ι → Bool => E mask ∧ mask a' = false
  have hsumE : (∑ mask : ι → Bool, if E mask then (P mask).toReal else 0) =
      (∑ mask ∈ Et, (P mask).toReal) + ∑ mask ∈ Ef, (P mask).toReal := by
    rw [← Finset.sum_filter]
    have hdisj : Disjoint Et Ef := by
      rw [Finset.disjoint_left]
      intro mask h1 h2
      have ht := (Finset.mem_filter.mp h1).2.2
      have hf := (Finset.mem_filter.mp h2).2.2
      rw [ht] at hf; cases hf
    have hunion : Et ∪ Ef = Finset.univ.filter E := by
      ext mask
      simp only [Et, Ef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases mask a' <;> simp
    rw [← hunion, Finset.sum_union hdisj]
  have hsumEt : (∑ mask : ι → Bool, if E mask ∧ mask a' = true then (P mask).toReal else 0) =
      ∑ mask ∈ Et, (P mask).toReal := by
    rw [← Finset.sum_filter]
  rw [hsumEt, hsumE]
  have hratio : ∀ mask ∈ Et,
      (1 - p) * (P mask).toReal = p * (P (Function.update mask a' false)).toReal := by
    intro mask hmask
    have ht : mask a' = true := (Finset.mem_filter.mp hmask).2.2
    have h1 : (P mask).toReal =
        p * ∏ j ∈ Finset.univ.erase a', (bernoulliPMF p hp0 hp1 (mask j)).toReal := by
      simp only [P, subsamplePMF_eq_pi, pi_apply, ENNReal.toReal_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a'), ht,
        bernoulliPMF_apply_true_toReal]
    have h2 : (P (Function.update mask a' false)).toReal =
        (1 - p) * ∏ j ∈ Finset.univ.erase a', (bernoulliPMF p hp0 hp1 (mask j)).toReal := by
      simp only [P, subsamplePMF_eq_pi, pi_apply, ENNReal.toReal_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a'), Function.update_self,
        bernoulliPMF_apply_false_toReal]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h2]
    ring
  have hinj : Set.InjOn (fun mask : ι → Bool => Function.update mask a' false) Et := by
    intro m₁ h₁ m₂ h₂ hEq
    ext j
    by_cases hj : j = a'
    · subst hj
      rw [(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2]
    · have := congrFun hEq j
      simpa [Function.update_of_ne hj] using this
  have himg_sub : Et.image (fun mask => Function.update mask a' false) ⊆ Ef := by
    intro m' hm'
    rcases Finset.mem_image.mp hm' with ⟨mask, hmask, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hdown mask (Finset.mem_filter.mp hmask).2.1, Function.update_self _ _ _⟩
  have hineq : (1 - p) * ∑ mask ∈ Et, (P mask).toReal ≤ p * ∑ mask ∈ Ef, (P mask).toReal := by
    calc (1 - p) * ∑ mask ∈ Et, (P mask).toReal
        = ∑ mask ∈ Et, (1 - p) * (P mask).toReal := Finset.mul_sum _ _ _
      _ = ∑ mask ∈ Et, p * (P (Function.update mask a' false)).toReal :=
          Finset.sum_congr rfl hratio
      _ = p * ∑ mask ∈ Et, (P (Function.update mask a' false)).toReal := (Finset.mul_sum _ _ _).symm
      _ = p * ∑ m' ∈ Et.image (fun mask => Function.update mask a' false), (P m').toReal := by
          rw [Finset.sum_image hinj]
      _ ≤ p * ∑ m' ∈ Ef, (P m').toReal :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => ENNReal.toReal_nonneg) hp0
  linarith

end Trace

/-! ### 2. Lemma `lem:main_expec`: Expected Size of `Greedy_d(π_H)` -/

section MainExpectation

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem subsamplePMF_marginal_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ι) :
    (∑ mask : ι → Bool, if mask a = true then (subsamplePMF ι p hp0 hp1 mask).toReal else 0) =
      p := by
  let P := subsamplePMF ι p hp0 hp1
  have hsplit : ∀ mask : ι → Bool, (P mask).toReal =
      (bernoulliPMF p hp0 hp1 (mask a)).toReal *
        ∏ j ∈ Finset.univ.erase a, (bernoulliPMF p hp0 hp1 (mask j)).toReal := by
    intro mask
    simp only [P, subsamplePMF_eq_pi, pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hsum1 : (∑ mask : ι → Bool, (P mask).toReal) = 1 := by
    have h := (subsamplePMF ι p hp0 hp1).tsum_coe
    rw [tsum_fintype] at h
    have hfin : ∀ mask ∈ (Finset.univ : Finset (ι → Bool)), P mask ≠ ⊤ :=
      fun mask _ => PMF.apply_ne_top _ _
    have hto := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at hto
  let e : (ι → Bool) ≃ Bool × ({j : ι // j ≠ a} → Bool) :=
    { toFun := fun mask => (mask a, fun j => mask j.1)
      invFun := fun q j => if h : j = a then q.1 else q.2 ⟨j, h⟩
      left_inv := fun mask => by ext j; by_cases h : j = a <;> simp [h]
      right_inv := fun ⟨b, rest⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have hprod_rest : ∀ b rest,
      (P (e.symm (b, rest))).toReal =
        (bernoulliPMF p hp0 hp1 b).toReal *
          ∏ j : {j : ι // j ≠ a}, (bernoulliPMF p hp0 hp1 (rest j)).toReal := by
    intro b rest
    rw [hsplit]
    have h1 : e.symm (b, rest) a = b := by simp [e]
    rw [h1]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase a) (p := fun j => j ≠ a) (fun j => by simp)]
    refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => ?_
    simp [e, hj]
  have hsum_rest : (∑ rest : {j : ι // j ≠ a} → Bool,
      ∏ j : {j : ι // j ≠ a}, (bernoulliPMF p hp0 hp1 (rest j)).toReal) = 1 := by
    have h := hsum1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type] at h
    simp_rw [hprod_rest, ← Finset.mul_sum, ← Finset.sum_mul] at h
    have hber : (∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal) = 1 := by
      rw [Fintype.sum_bool, bernoulliPMF_apply_true_toReal, bernoulliPMF_apply_false_toReal]
      ring
    rwa [hber, one_mul] at h
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ b : Bool, (∑ rest : {j : ι // j ≠ a} → Bool,
      if e.symm (b, rest) a = true then (P (e.symm (b, rest))).toReal else 0) =
      if b = true then p else 0 := by
    intro b
    have hba : ∀ rest, e.symm (b, rest) a = b := fun _ => by simp [e]
    simp_rw [hba]
    by_cases hb : b = true
    · subst hb
      simp only [↓reduceIte, hprod_rest, bernoulliPMF_apply_true_toReal, ← Finset.mul_sum,
        hsum_rest, mul_one]
    · simp [hb]
  dsimp only [P] at hterm ⊢
  simp_rw [hterm, Fintype.sum_bool]
  simp

/-- **Lemma (`lem:main_expec`, main.tex:448–477)**: For any finite bipartite graph `G = (A, B, E)`,
edge stream `π` of `G`, `p ∈ (0, 1]`, and `d ≥ 1`, under independent Bernoulli(`p`) vertex
subsampling `A' ⊆ A` with `H = G[A' ∪ B]`,
`𝔼_{A'}[|Greedy_d(π_H)|] ≥ (d / (d + p)) * p * μ(G)`. -/
theorem expected_greedySemiMatching_ge (G : BipartiteGraph A B) (π : List (A × B))
    (hπ : IsEdgeStream G π) {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) ≤
      ∑ mask : A → Bool,
        (subsamplePMF A p hp0.le hp1 mask).toReal *
          ((greedySemiMatching d
            (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ) := by
  classical
  let P := subsamplePMF A p hp0.le hp1
  obtain ⟨Mstar, hMstar, hMstar_card⟩ := G.exists_maximum_matching
  have hMstar' := BipartiteGraph.isMatching_iff.mp hMstar
  have hd_pos : (0 : ℝ) < d := by positivity
  let trace : (A → Bool) → List (A × B) := fun mask =>
    greedySemiTrace d ∅ (substream π (filterByMask Finset.univ mask) Finset.univ)
  let Sk : (A → Bool) → ℕ → Finset (A × B) := fun mask k => ((trace mask).take k).toFinset
  let MstarH : (A → Bool) → Finset (A × B) := fun mask =>
    Mstar.filter fun e => mask e.1 = true
  let dmg : (A → Bool) → ℕ → A × B → ℝ := fun mask k e =>
    if e.1 ∈ BipartiteGraph.leftVerts (Sk mask k) then 1
    else (BipartiteGraph.degB (Sk mask k) e.2 : ℝ) / (d : ℝ)
  let Y : ℕ → (A → Bool) → ℝ := fun k mask =>
    ∑ e ∈ MstarH mask, (dmg mask (k + 1) e - dmg mask k e)
  -- Step 1: Total damage over all selected edges equals |MstarH mask|
  have htotal_dmg : ∀ mask : A → Bool,
      (∑ k ∈ Finset.range (trace mask).length, Y k mask) = ((MstarH mask).card : ℝ) := by
    intro mask
    dsimp only [Y]
    rw [Finset.sum_comm]
    have htele : ∀ e ∈ MstarH mask,
        (∑ k ∈ Finset.range (trace mask).length, (dmg mask (k + 1) e - dmg mask k e)) = 1 := by
      intro e he
      rw [Finset.sum_range_sub (fun k => dmg mask k e) (trace mask).length]
      have h0 : dmg mask 0 e = 0 := by
        simp [dmg, Sk, BipartiteGraph.degB_empty]
      have hend : dmg mask (trace mask).length e = 1 := by
        have hS_eq : Sk mask (trace mask).length =
            greedySemiMatching d (substream π (filterByMask Finset.univ mask) Finset.univ) := by
          simp only [Sk, List.take_length, trace, greedySemiTrace_toFinset]
        have heM := (Finset.mem_filter.mp he).1
        have heMask := (Finset.mem_filter.mp he).2
        have heSub : e ∈ substream π (filterByMask Finset.univ mask) Finset.univ := by
          rw [mem_substream_iff]
          exact ⟨(isEdgeStream_iff.mp hπ).2 e |>.mpr (hMstar'.1 heM),
            by simp [heMask], Finset.mem_univ _⟩
        have hmax := greedySemiMatching_maximal (G := G) (d := d)
          (fun x hx => (isEdgeStream_iff.mp hπ).2 x |>.mp (mem_substream_iff.mp hx).1) e heSub
        dsimp only [dmg]
        rw [hS_eq]
        rcases hmax with hA1 | hBd
        · have hin : e.1 ∈ BipartiteGraph.leftVerts
              (greedySemiMatching d (substream π (filterByMask Finset.univ mask) Finset.univ)) :=
            BipartiteGraph.degA_pos_iff.mp (by omega)
          simp [hin]
        · by_cases hin : e.1 ∈ BipartiteGraph.leftVerts
              (greedySemiMatching d (substream π (filterByMask Finset.univ mask) Finset.univ))
          · simp [hin]
          · simp [hin, hBd, div_self hd_pos.ne']
      rw [h0, hend, sub_zero]
    rw [Finset.sum_congr rfl htele]
    simp
  -- Step 2: Pointwise upper bound on Y k mask in terms of the unique Rule-1 vertex of (xs, b)
  let rule1Edge : List (A × B) → B → Option (A × B) := fun xs b =>
    (Mstar.filter fun e => e.2 = b ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset).toList.head?
  have hY_le : ∀ (mask : A → Bool) (k : ℕ) (hk : k < (trace mask).length),
      let xs := (trace mask).take (k + 1)
      let ek := (trace mask)[k]
      Y k mask ≤ 1 + match rule1Edge xs ek.2 with
        | none => 0
        | some e' => if mask e'.1 = true then 1 / (d : ℝ) else 0 := by
    intro mask k hk
    dsimp only
    set ek := (trace mask)[k]
    set xs := (trace mask).take (k + 1)
    have hstep := greedySemiTrace_step_inv d ∅
      (substream π (filterByMask Finset.univ mask) Finset.univ) k hk
    simp only [Finset.empty_union] at hstep
    have hSk1_eq : Sk mask (k + 1) = insert ek (Sk mask k) := by
      ext x
      simp only [Sk, List.take_succ_eq_append_getElem hk, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      tauto
    have hterm_eq : ∀ e ∈ MstarH mask,
        dmg mask (k + 1) e - dmg mask k e ≤
          (if e.1 = ek.1 then (1 : ℝ) else 0) +
          (if e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset then
            1 / (d : ℝ) else 0) := by
      intro e he
      have hxs_eq : xs.toFinset = Sk mask (k + 1) := rfl
      have hdegB_upd : BipartiteGraph.degB (Sk mask (k + 1)) e.2 =
          BipartiteGraph.degB (Sk mask k) e.2 + if ek.2 = e.2 then 1 else 0 := by
        rw [hSk1_eq, BipartiteGraph.degB_insert hstep.1]
      have hleft_upd : e.1 ∈ BipartiteGraph.leftVerts (Sk mask (k + 1)) ↔
          e.1 = ek.1 ∨ e.1 ∈ BipartiteGraph.leftVerts (Sk mask k) := by
        rw [hSk1_eq, BipartiteGraph.leftVerts_insert, Finset.mem_insert]
      dsimp only [dmg]
      by_cases hIn0 : e.1 ∈ BipartiteGraph.leftVerts (Sk mask k)
      · have hIn1 : e.1 ∈ BipartiteGraph.leftVerts (Sk mask (k + 1)) := hleft_upd.mpr (Or.inr hIn0)
        simp only [hIn0, hIn1, ↓reduceIte, sub_self]
        positivity
      · by_cases hEa : e.1 = ek.1
        · have hIn1 : e.1 ∈ BipartiteGraph.leftVerts (Sk mask (k + 1)) := hleft_upd.mpr (Or.inl hEa)
          simp only [hIn0, hIn1, ↓reduceIte]
          rw [hEa]
          simp only [↓reduceIte]
          have hnn1 : 0 ≤ (BipartiteGraph.degB (Sk mask k) e.2 : ℝ) / (d : ℝ) := by positivity
          have hnn2 : (0 : ℝ) ≤ if e.2 = ek.2 ∧ ek.1 ∉ BipartiteGraph.leftVerts xs.toFinset then
              1 / (d : ℝ) else 0 := by split_ifs <;> positivity
          linarith
        · have hIn1 : e.1 ∉ BipartiteGraph.leftVerts (Sk mask (k + 1)) := by
            rw [hleft_upd]; push Not; exact ⟨hEa, hIn0⟩
          simp only [hxs_eq, hIn0, hIn1, hEa, ↓reduceIte, zero_add, not_false_eq_true, and_true]
          by_cases hEb : e.2 = ek.2
          · rw [hdegB_upd]
            simp only [hEb, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_div]
            linarith
          · rw [hdegB_upd]
            have hEb' : ek.2 ≠ e.2 := Ne.symm hEb
            simp [hEb, hEb']
    have hsum1 : (∑ e ∈ MstarH mask, if e.1 = ek.1 then (1 : ℝ) else 0) ≤ 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard1 : ((MstarH mask).filter fun e => e.1 = ek.1).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ h₁ e₂ h₂
        exact hMstar'.2.1 e₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          e₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      exact_mod_cast hcard1
    have hsum2 : (∑ e ∈ MstarH mask,
          if e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset then
            1 / (d : ℝ) else 0) ≤
        match rule1Edge xs ek.2 with
        | none => 0
        | some e' => if mask e'.1 = true then 1 / (d : ℝ) else 0 := by
      let S2 := Mstar.filter fun e => e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset
      have hS2_sub : S2.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ h₁ e₂ h₂
        exact hMstar'.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1
          ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm)
      rw [← Finset.sum_filter]
      cases hhead : S2.toList with
      | nil =>
        have hS2_empty : S2 = ∅ := by
          ext e; simp [← Finset.mem_toList, hhead]
        have hfilt_empty : (MstarH mask).filter
            (fun e => e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset) = ∅ := by
          ext e
          simp only [MstarH, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1a, _⟩, h2a, h2b⟩
          have : e ∈ S2 := Finset.mem_filter.mpr ⟨h1a, h2a, h2b⟩
          rw [hS2_empty] at this
          exact Finset.notMem_empty e this
        rw [hfilt_empty, Finset.sum_empty]
        simp only [rule1Edge, S2, hhead, List.head?_nil, le_refl]
      | cons e' rest =>
        have he'S2 : e' ∈ S2 := Finset.mem_toList.mp (by rw [hhead]; exact List.mem_cons_self)
        have hS2_eq : S2 = {e'} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => Finset.card_le_one.mp hS2_sub x hx e' he'S2, fun h => h ▸ he'S2⟩
        simp only [rule1Edge, S2, hhead, List.head?_cons]
        have hfilt_sub : (MstarH mask).filter
            (fun e => e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset) ⊆
            if mask e'.1 = true then {e'} else ∅ := by
          intro x hx
          simp only [MstarH, Finset.mem_filter] at hx
          have hxS2 : x ∈ S2 := Finset.mem_filter.mpr ⟨hx.1.1, hx.2⟩
          rw [hS2_eq, Finset.mem_singleton] at hxS2
          subst hxS2
          simp [hx.1.2]
        by_cases hm : mask e'.1 = true
        · simp only [hm, ↓reduceIte] at hfilt_sub ⊢
          calc (∑ _e ∈ (MstarH mask).filter
                (fun e => e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset), 1 / (d : ℝ))
              ≤ ∑ _e ∈ ({e'} : Finset (A × B)), 1 / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ => by positivity
            _ = 1 / (d : ℝ) := by simp
        · simp only [hm] at hfilt_sub ⊢
          rw [Finset.subset_empty.mp hfilt_sub]
          simp
    calc Y k mask
        ≤ ∑ e ∈ MstarH mask,
            ((if e.1 = ek.1 then (1 : ℝ) else 0) +
             (if e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset then
               1 / (d : ℝ) else 0)) :=
          Finset.sum_le_sum hterm_eq
      _ = (∑ e ∈ MstarH mask, if e.1 = ek.1 then (1 : ℝ) else 0) +
            ∑ e ∈ MstarH mask,
              if e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset then 1 / (d : ℝ) else 0 :=
          Finset.sum_add_distrib
      _ ≤ 1 + match rule1Edge xs ek.2 with
            | none => 0
            | some e' => if mask e'.1 = true then 1 / (d : ℝ) else 0 := add_le_add hsum1 hsum2
  -- Step 3: Expected step damage conditioned on k < (trace mask).length is ≤ 1 + p / d
  have hwald_step : ∀ k < G.edges.card,
      (∑ mask : A → Bool, if k < (trace mask).length then (P mask).toReal * Y k mask else 0) ≤
        (1 + p / (d : ℝ)) *
          ∑ mask : A → Bool, if k < (trace mask).length then (P mask).toReal else 0 := by
    intro k _
    let activeMasks : Finset (A → Bool) := Finset.univ.filter fun mask => k < (trace mask).length
    let prefOf : (A → Bool) → List (A × B) := fun mask => (trace mask).take (k + 1)
    let allPrefs : Finset (List (A × B)) := activeMasks.image prefOf
    have hL_part : (∑ mask : A → Bool,
          if k < (trace mask).length then (P mask).toReal * Y k mask else 0) =
        ∑ xs ∈ allPrefs, ∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
          (P mask).toReal * Y k mask := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_fiberwise_of_maps_to (fun mask hmask => Finset.mem_image_of_mem _ hmask)
        (fun mask => (P mask).toReal * Y k mask)).symm
    have hR_part : (∑ mask : A → Bool,
          if k < (trace mask).length then (P mask).toReal else 0) =
        ∑ xs ∈ allPrefs, ∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs), (P mask).toReal := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_fiberwise_of_maps_to (fun mask hmask => Finset.mem_image_of_mem _ hmask)
        (fun mask => (P mask).toReal)).symm
    rw [hL_part, hR_part, Finset.mul_sum]
    refine Finset.sum_le_sum fun xs hxs => ?_
    rcases Finset.mem_image.mp hxs with ⟨mask₀, hmask₀, rfl⟩
    have hk₀ : k < (trace mask₀).length := (Finset.mem_filter.mp hmask₀).2
    set xs := prefOf mask₀
    have hxs_len : xs.length = k + 1 := by
      simp [xs, prefOf, Nat.min_eq_left (Nat.succ_le_of_lt hk₀)]
    let ek : A × B := xs[k]'(by omega)
    have hfiber_iff : ∀ mask : A → Bool,
        mask ∈ activeMasks.filter (fun m => prefOf m = xs) ↔ xs <+: trace mask := by
      intro mask
      simp only [activeMasks, prefOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩
        rw [← hEq]
        exact List.take_prefix (k + 1) (trace mask)
      · rintro ⟨t, ht⟩
        have hlen : k + 1 ≤ (trace mask).length := by
          rw [← ht, List.length_append, hxs_len]; omega
        refine ⟨by omega, ?_⟩
        rw [← ht, List.take_left' hxs_len]
    have hfiber_ek : ∀ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
        ∀ (hk : k < (trace mask).length), (trace mask)[k] = ek := by
      intro mask hmask hk
      have hEq : (trace mask).take (k + 1) = xs := (Finset.mem_filter.mp hmask).2
      have h1 : ((trace mask).take (k + 1))[k]'(by
          rw [List.length_take]; omega) = (trace mask)[k] :=
        List.getElem_take
      rw [← h1]
      simp only [ek, hEq]
    have hfiber_sum : (∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
          (P mask).toReal * Y k mask) ≤
        (∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs), (P mask).toReal) +
        (match rule1Edge xs ek.2 with
          | none => 0
          | some e' => (1 / (d : ℝ)) *
              ∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
                if mask e'.1 = true then (P mask).toReal else 0) := by
      have hpt : ∀ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
          (P mask).toReal * Y k mask ≤ (P mask).toReal +
            (P mask).toReal * match rule1Edge xs ek.2 with
              | none => 0
              | some e' => if mask e'.1 = true then 1 / (d : ℝ) else 0 := by
        intro mask hmask
        have hk : k < (trace mask).length := (Finset.mem_filter.mp (Finset.mem_filter.mp hmask).1).2
        have hEq : (trace mask).take (k + 1) = xs := (Finset.mem_filter.mp hmask).2
        have hekEq : (trace mask)[k] = ek := hfiber_ek mask hmask hk
        have hle := hY_le mask k hk
        dsimp only at hle
        rw [hEq, hekEq] at hle
        have hmul := mul_le_mul_of_nonneg_left hle
          (ENNReal.toReal_nonneg : 0 ≤ (P mask).toReal)
        linarith
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      cases hrule : rule1Edge xs ek.2 with
      | none => simp
      | some e' =>
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun mask _ => ?_
        split_ifs <;> linarith
    refine hfiber_sum.trans ?_
    cases hrule : rule1Edge xs ek.2 with
    | none =>
      dsimp only
      have hnn : 0 ≤ (p / (d : ℝ)) *
          ∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs), (P mask).toReal :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      linarith
    | some e' =>
      dsimp only
      have he'Mem : e' ∈ Mstar.filter
          (fun e => e.2 = ek.2 ∧ e.1 ∉ BipartiteGraph.leftVerts xs.toFinset) := by
        dsimp only [rule1Edge] at hrule
        exact Finset.mem_toList.mp (List.mem_of_head? hrule)
      have he'NotIn : e'.1 ∉ BipartiteGraph.leftVerts xs.toFinset :=
        (Finset.mem_filter.mp he'Mem).2.2
      have hdown : ∀ mask : A → Bool, xs <+: trace mask →
          xs <+: trace (Function.update mask e'.1 false) := fun mask hpre =>
        greedySemiTrace_prefix_downward d e'.1 mask π ∅ xs
          (by simp [BipartiteGraph.leftVerts_empty]) he'NotIn hpre
      have hprob := downward_closed_coord_prob_le hp0.le hp1 e'.1 (fun mask => xs <+: trace mask)
        hdown
      have hL_eq : (∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs),
            if mask e'.1 = true then (P mask).toReal else 0) =
          ∑ mask : A → Bool,
            if xs <+: trace mask ∧ mask e'.1 = true then (P mask).toReal else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext mask
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfiber_iff]
      have hR_eq : (∑ mask ∈ activeMasks.filter (fun m => prefOf m = xs), (P mask).toReal) =
          ∑ mask : A → Bool, if xs <+: trace mask then (P mask).toReal else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext mask
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfiber_iff]
      rw [hL_eq, hR_eq]
      have hmul := mul_le_mul_of_nonneg_left hprob (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
      linarith [show (1 / (d : ℝ)) * (p * ∑ mask : A → Bool,
        if xs <+: trace mask then (P mask).toReal else 0) =
        (p / (d : ℝ)) * ∑ mask : A → Bool,
          if xs <+: trace mask then (P mask).toReal else 0 by ring]
  -- Step 4: Apply Wald's inequality (`walds_inequality_pmf`)
  have hlen_le : ∀ mask : A → Bool, (trace mask).length ≤ G.edges.card := by
    intro mask
    rw [greedySemiTrace_length]
    have hsub := greedySemiMatching_subset_toFinset d
      (substream π (filterByMask Finset.univ mask) Finset.univ)
    refine (Finset.card_le_card hsub).trans (Finset.card_le_card fun e he => ?_)
    exact (isEdgeStream_iff.mp hπ).2 e |>.mp (mem_substream_iff.mp (List.mem_toFinset.mp he)).1
  have hwald := walds_inequality_pmf P Y (fun mask => (trace mask).length) hlen_le hwald_step
  -- Step 5: Evaluate LHS = p * μ(G) and conclude
  have hLHS : (∑ mask : A → Bool, (P mask).toReal *
        ∑ k ∈ Finset.range (trace mask).length, Y k mask) = p * (G.matchingNumber : ℝ) := by
    simp_rw [htotal_dmg]
    have hcard_sum : ∀ mask : A → Bool,
        ((MstarH mask).card : ℝ) = ∑ e ∈ Mstar, if mask e.1 = true then (1 : ℝ) else 0 := by
      intro mask
      simp [MstarH, Finset.sum_boole]
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hedge : ∀ e ∈ Mstar,
        (∑ mask : A → Bool, (P mask).toReal * if mask e.1 = true then (1 : ℝ) else 0) = p := by
      intro e _
      have h1 : (∑ mask : A → Bool, (P mask).toReal * if mask e.1 = true then (1 : ℝ) else 0) =
          ∑ mask : A → Bool, if mask e.1 = true then (P mask).toReal else 0 := by
        refine Finset.sum_congr rfl fun mask _ => by split_ifs <;> ring
      rw [h1]
      exact subsamplePMF_marginal_true hp0.le hp1 e.1
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul, hMstar_card, mul_comm]
  have hRHS : (∑ mask : A → Bool, (P mask).toReal * ((trace mask).length : ℝ)) =
      ∑ mask : A → Bool, (P mask).toReal *
        ((greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ) := by
    refine Finset.sum_congr rfl fun mask _ => by rw [greedySemiTrace_length]
  rw [hLHS, hRHS] at hwald
  have hdp_pos : 0 < (d : ℝ) + p := by linarith
  have hcoeff : 1 + p / (d : ℝ) = ((d : ℝ) + p) / (d : ℝ) := by
    field_simp [hd_pos.ne']
  rw [hcoeff] at hwald
  have hmul :=
    mul_le_mul_of_nonneg_left hwald (show (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + p) by positivity)
  have hcancel : (d : ℝ) / ((d : ℝ) + p) * (((d : ℝ) + p) / (d : ℝ)) = 1 := by
    field_simp [hd_pos.ne', hdp_pos.ne']
  calc ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ)
      = ((d : ℝ) / ((d : ℝ) + p)) * (p * (G.matchingNumber : ℝ)) := by ring
    _ ≤ ((d : ℝ) / ((d : ℝ) + p)) * (((d : ℝ) + p) / (d : ℝ) *
          ∑ mask : A → Bool, (P mask).toReal *
            ((greedySemiMatching d
              (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)) := hmul
    _ = ∑ mask : A → Bool, (P mask).toReal *
          ((greedySemiMatching d
            (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ) := by
        rw [← mul_assoc, hcancel, one_mul]

end MainExpectation

/-! ### 3. Self-Bounding Property and Lemma `lem:main_highp` -/

section HighProbability

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- 3-state degree-profile invariant tracking the difference between `Greedy_d` run without
vertex `a₀` (`S₁`) and with vertex `a₀` (`S₂`). -/
private def SemiDiffInv (a₀ : A) (S₁ S₂ : Finset (A × B)) : Prop :=
  (BipartiteGraph.degA S₁ a₀ = 0 ∧
    (∀ a, BipartiteGraph.degA S₁ a ≤ 1) ∧ (∀ a, BipartiteGraph.degA S₂ a ≤ 1)) ∧
  ((BipartiteGraph.degA S₂ a₀ = 0 ∧ S₂.card = S₁.card ∧
      (∀ a, a ≠ a₀ → BipartiteGraph.degA S₂ a = BipartiteGraph.degA S₁ a) ∧
      (∀ b, BipartiteGraph.degB S₂ b = BipartiteGraph.degB S₁ b)) ∨
   (∃ bstar : B, BipartiteGraph.degA S₂ a₀ = 1 ∧ S₂.card = S₁.card + 1 ∧
      (∀ a, a ≠ a₀ → BipartiteGraph.degA S₂ a = BipartiteGraph.degA S₁ a) ∧
      BipartiteGraph.degB S₂ bstar = BipartiteGraph.degB S₁ bstar + 1 ∧
      (∀ b, b ≠ bstar → BipartiteGraph.degB S₂ b = BipartiteGraph.degB S₁ b)) ∨
   (∃ astar : A, astar ≠ a₀ ∧ BipartiteGraph.degA S₂ a₀ = 1 ∧ S₂.card = S₁.card ∧
      BipartiteGraph.degA S₁ astar = 1 ∧ BipartiteGraph.degA S₂ astar = 0 ∧
      (∀ a, a ≠ a₀ → a ≠ astar → BipartiteGraph.degA S₂ a = BipartiteGraph.degA S₁ a) ∧
      (∀ b, BipartiteGraph.degB S₂ b = BipartiteGraph.degB S₁ b)))

omit [Fintype A] [Fintype B] [DecidableEq B] in
private theorem degA_zero_notMem {S : Finset (A × B)} {e : A × B}
    (h : BipartiteGraph.degA S e.1 = 0) : e ∉ S := fun he => by
  have hpos := BipartiteGraph.degA_pos_iff.mpr (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, he⟩)
  omega

private theorem semiDiffInv_step (d : ℕ) (a₀ : A) (mask : A → Bool)
    (l : List (A × B)) (S₁ S₂ : Finset (A × B))
    (hinv : SemiDiffInv a₀ S₁ S₂)
    (hd₁ : ∀ b, BipartiteGraph.degB S₁ b ≤ d) (hd₂ : ∀ b, BipartiteGraph.degB S₂ b ≤ d) :
    SemiDiffInv a₀
      ((substream l (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ).foldl
        (greedySemiStep d) S₁)
      ((substream l (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ).foldl
        (greedySemiStep d) S₂) := by
  induction l generalizing S₁ S₂ with
  | nil => simpa [substream_nil] using hinv
  | cons e rest ih =>
    by_cases hea0 : e.1 = a₀
    · have hsub1 : substream (e :: rest)
          (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
          substream rest
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
        simp [substream_cons, hea0]
      have hsub2 : substream (e :: rest)
          (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ =
          e :: substream rest
            (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ := by
        simp [substream_cons, hea0]
      rw [hsub1, hsub2, List.foldl_cons]
      apply ih S₁ (greedySemiStep d S₂ e) _ hd₁
      · rw [greedySemiStep_eq_ite]
        split_ifs with hacc
        · intro b
          rw [BipartiteGraph.degB_insert (degA_zero_notMem hacc.1)]
          split_ifs with hb
          · subst hb; omega
          · simpa using hd₂ b
        · exact hd₂
      · rcases hinv with ⟨⟨h1a0, h1le, h2le⟩, hst | hst | hst⟩
        · rcases hst with ⟨h2a0, hcard, hdegA, hdegB⟩
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · have heNot2 : e ∉ S₂ := degA_zero_notMem hacc.1
            refine ⟨⟨h1a0, h1le, fun a => ?_⟩, Or.inr (Or.inl ⟨e.2, ?_, ?_, ?_, ?_, ?_⟩)⟩
            · rw [BipartiteGraph.degA_insert heNot2]; split_ifs with ha
              · subst ha; omega
              · simpa using h2le a
            · rw [BipartiteGraph.degA_insert heNot2]; simp only [hea0, ↓reduceIte, h2a0]
            · rw [Finset.card_insert_of_notMem heNot2, hcard]
            · intro a ha
              rw [BipartiteGraph.degA_insert heNot2]
              have hne : e.1 ≠ a := by rw [hea0]; exact Ne.symm ha
              simp only [hne, ↓reduceIte, add_zero]
              exact hdegA a ha
            · rw [BipartiteGraph.degB_insert heNot2]; simp only [↓reduceIte, hdegB e.2]
            · intro b hb
              rw [BipartiteGraph.degB_insert heNot2]
              simp only [Ne.symm hb, ↓reduceIte, add_zero]
              exact hdegB b
          · exact ⟨⟨h1a0, h1le, h2le⟩, Or.inl ⟨h2a0, hcard, hdegA, hdegB⟩⟩
        · rcases hst with ⟨bstar, h2a0, hcard, hdegA, hdegBs, hdegBo⟩
          have hrej : greedySemiStep d S₂ e = S₂ :=
            greedySemiStep_of_reject fun h => by rw [hea0, h2a0] at h; omega
          rw [hrej]
          exact ⟨⟨h1a0, h1le, h2le⟩, Or.inr (Or.inl ⟨bstar, h2a0, hcard, hdegA, hdegBs, hdegBo⟩)⟩
        · rcases hst with ⟨astar, hne, h2a0, hcard, h1as, h2as, hdegAo, hdegB⟩
          have hrej : greedySemiStep d S₂ e = S₂ :=
            greedySemiStep_of_reject fun h => by rw [hea0, h2a0] at h; omega
          rw [hrej]
          exact ⟨⟨h1a0, h1le, h2le⟩,
            Or.inr (Or.inr ⟨astar, hne, h2a0, hcard, h1as, h2as, hdegAo, hdegB⟩)⟩
    · by_cases hm : mask e.1 = true
      · have hsub1 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
            e :: substream rest
              (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        have hsub2 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ =
            e :: substream rest
              (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        rw [hsub1, hsub2, List.foldl_cons, List.foldl_cons]
        have hstepB : ∀ (S : Finset (A × B)), (∀ b, BipartiteGraph.degB S b ≤ d) →
            ∀ b, BipartiteGraph.degB (greedySemiStep d S e) b ≤ d := fun S hSd b => by
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · rw [BipartiteGraph.degB_insert (degA_zero_notMem hacc.1)]
            split_ifs with hb
            · subst hb; omega
            · simpa using hSd b
          · exact hSd b
        apply ih (greedySemiStep d S₁ e) (greedySemiStep d S₂ e) _ (hstepB S₁ hd₁) (hstepB S₂ hd₂)
        have hstepA : ∀ (S : Finset (A × B)), (∀ a, BipartiteGraph.degA S a ≤ 1) →
            ∀ a, BipartiteGraph.degA (greedySemiStep d S e) a ≤ 1 := fun S hSa a => by
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · rw [BipartiteGraph.degA_insert (degA_zero_notMem hacc.1)]
            split_ifs with ha
            · subst ha; omega
            · simpa using hSa a
          · exact hSa a
        have hkeepA0 : ∀ (S : Finset (A × B)),
            BipartiteGraph.degA (greedySemiStep d S e) a₀ = BipartiteGraph.degA S a₀ := fun S => by
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · rw [BipartiteGraph.degA_insert (degA_zero_notMem hacc.1)]
            simp only [hea0, ↓reduceIte, add_zero]
          · rfl
        rcases hinv with ⟨⟨h1a0, h1le, h2le⟩, hst | hst | hst⟩
        · rcases hst with ⟨h2a0, hcard, hdegA, hdegB⟩
          refine ⟨⟨by rw [hkeepA0, h1a0], hstepA S₁ h1le, hstepA S₂ h2le⟩, Or.inl ?_⟩
          have heqA := hdegA e.1 hea0
          have heqB := hdegB e.2
          rw [greedySemiStep_eq_ite, greedySemiStep_eq_ite]
          rw [heqA, heqB]
          split_ifs with hacc
          · have hne1 : e ∉ S₁ := degA_zero_notMem hacc.1
            have hne2 : e ∉ S₂ := degA_zero_notMem (by omega)
            refine ⟨by rw [BipartiteGraph.degA_insert hne2]; simp only [hea0, ↓reduceIte,
                add_zero, h2a0],
              by rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, hcard],
              fun a ha => by
                rw [BipartiteGraph.degA_insert hne1, BipartiteGraph.degA_insert hne2, hdegA a ha],
              fun b => by
                rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2, hdegB b]⟩
          · exact ⟨h2a0, hcard, hdegA, hdegB⟩
        · rcases hst with ⟨bstar, h2a0, hcard, hdegA, hdegBs, hdegBo⟩
          refine ⟨⟨by rw [hkeepA0, h1a0], hstepA S₁ h1le, hstepA S₂ h2le⟩, ?_⟩
          have heqA := hdegA e.1 hea0
          by_cases hbe : e.2 = bstar
          · subst hbe
            by_cases ha0 : BipartiteGraph.degA S₁ e.1 = 0
            · by_cases hlt2 : BipartiteGraph.degB S₂ e.2 < d
              · have hlt1 : BipartiteGraph.degB S₁ e.2 < d := by omega
                have hne1 : e ∉ S₁ := degA_zero_notMem ha0
                have hne2 : e ∉ S₂ := degA_zero_notMem (by omega)
                have hacc1 : greedySemiStep d S₁ e = insert e S₁ :=
                  greedySemiStep_of_accept ha0 hlt1
                have hacc2 : greedySemiStep d S₂ e = insert e S₂ :=
                  greedySemiStep_of_accept (by omega) hlt2
                rw [hacc1, hacc2]
                refine Or.inr (Or.inl ⟨e.2,
                  by rw [BipartiteGraph.degA_insert hne2]; simp only [hea0, ↓reduceIte,
                    add_zero, h2a0],
                  by rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
                    hcard],
                  fun a ha => by
                    rw [BipartiteGraph.degA_insert hne1, BipartiteGraph.degA_insert hne2,
                      hdegA a ha],
                  by rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2]
                     simp only [↓reduceIte, hdegBs],
                  fun b hb => by
                    rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2,
                      hdegBo b hb]⟩)
              · -- degB S₂ e.2 = d, so degB S₁ e.2 = d - 1 < d: Side 1 accepts, Side 2 rejects!
                have hdeg2d : BipartiteGraph.degB S₂ e.2 = d := le_antisymm (hd₂ e.2) (by omega)
                have hlt1 : BipartiteGraph.degB S₁ e.2 < d := by omega
                have hne1 : e ∉ S₁ := degA_zero_notMem ha0
                have hacc1 : greedySemiStep d S₁ e = insert e S₁ :=
                  greedySemiStep_of_accept ha0 hlt1
                have hrej2 : greedySemiStep d S₂ e = S₂ :=
                  greedySemiStep_of_reject fun h => hlt2 h.2
                rw [hacc1, hrej2]
                refine Or.inr (Or.inr ⟨e.1, hea0, h2a0,
                  by rw [Finset.card_insert_of_notMem hne1, hcard],
                  by rw [BipartiteGraph.degA_insert hne1]; simp only [↓reduceIte, ha0],
                  by omega,
                  fun a ha hae => by
                    rw [BipartiteGraph.degA_insert hne1]
                    simp only [Ne.symm hae, ↓reduceIte, add_zero]
                    exact hdegA a ha,
                  fun b => ?_⟩)
                by_cases hb : b = e.2
                · subst hb
                  rw [BipartiteGraph.degB_insert hne1]; simp only [↓reduceIte, hdegBs]
                · rw [BipartiteGraph.degB_insert hne1]
                  simp only [Ne.symm hb, ↓reduceIte, add_zero]
                  exact hdegBo b hb
            · have hrej1 : greedySemiStep d S₁ e = S₁ :=
                greedySemiStep_of_reject fun h => ha0 h.1
              have hrej2 : greedySemiStep d S₂ e = S₂ :=
                greedySemiStep_of_reject fun h => ha0 (by omega)
              rw [hrej1, hrej2]
              exact Or.inr (Or.inl ⟨e.2, h2a0, hcard, hdegA, hdegBs, hdegBo⟩)
          · have heqB := hdegBo e.2 hbe
            rw [greedySemiStep_eq_ite, greedySemiStep_eq_ite]
            rw [heqA, heqB]
            split_ifs with hacc
            · have hne1 : e ∉ S₁ := degA_zero_notMem hacc.1
              have hne2 : e ∉ S₂ := degA_zero_notMem (by omega)
              refine Or.inr (Or.inl ⟨bstar,
                by rw [BipartiteGraph.degA_insert hne2]; simp only [hea0, ↓reduceIte,
                  add_zero, h2a0],
                by rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, hcard],
                fun a ha => by
                  rw [BipartiteGraph.degA_insert hne1, BipartiteGraph.degA_insert hne2, hdegA a ha],
                by rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2]
                   simp only [hbe, ↓reduceIte, add_zero, hdegBs],
                fun b hb => by
                  rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2,
                    hdegBo b hb]⟩)
            · exact Or.inr (Or.inl ⟨bstar, h2a0, hcard, hdegA, hdegBs, hdegBo⟩)
        · rcases hst with ⟨astar, hne, h2a0, hcard, h1as, h2as, hdegAo, hdegB⟩
          refine ⟨⟨by rw [hkeepA0, h1a0], hstepA S₁ h1le, hstepA S₂ h2le⟩, ?_⟩
          by_cases hae : e.1 = astar
          · subst hae
            have hrej1 : greedySemiStep d S₁ e = S₁ :=
              greedySemiStep_of_reject fun h => by omega
            rw [hrej1]
            by_cases hlt2 : BipartiteGraph.degB S₂ e.2 < d
            · have hne2 : e ∉ S₂ := degA_zero_notMem h2as
              have hacc2 : greedySemiStep d S₂ e = insert e S₂ :=
                greedySemiStep_of_accept h2as hlt2
              rw [hacc2]
              refine Or.inr (Or.inl ⟨e.2,
                by rw [BipartiteGraph.degA_insert hne2]; simp only [hea0, ↓reduceIte,
                  add_zero, h2a0],
                by rw [Finset.card_insert_of_notMem hne2, hcard],
                fun a ha => ?_,
                by rw [BipartiteGraph.degB_insert hne2]; simp only [↓reduceIte, hdegB e.2],
                fun b hb => by
                  rw [BipartiteGraph.degB_insert hne2]
                  simp only [Ne.symm hb, ↓reduceIte, add_zero, hdegB b]⟩)
              by_cases hae' : a = e.1
              · subst hae'
                rw [BipartiteGraph.degA_insert hne2]; simp only [↓reduceIte, h2as, h1as]
              · rw [BipartiteGraph.degA_insert hne2]
                simp only [Ne.symm hae', ↓reduceIte, add_zero]
                exact hdegAo a ha hae'
            · have hrej2 : greedySemiStep d S₂ e = S₂ :=
                greedySemiStep_of_reject fun h => hlt2 h.2
              rw [hrej2]
              exact Or.inr (Or.inr ⟨e.1, hne, h2a0, hcard, h1as, h2as, hdegAo, hdegB⟩)
          · have heqA := hdegAo e.1 hea0 hae
            have heqB := hdegB e.2
            rw [greedySemiStep_eq_ite, greedySemiStep_eq_ite]
            rw [heqA, heqB]
            split_ifs with hacc
            · have hne1 : e ∉ S₁ := degA_zero_notMem hacc.1
              have hne2 : e ∉ S₂ := degA_zero_notMem (by omega)
              refine Or.inr (Or.inr ⟨astar, hne,
                by rw [BipartiteGraph.degA_insert hne2]; simp only [hea0, ↓reduceIte,
                  add_zero, h2a0],
                by rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, hcard],
                by rw [BipartiteGraph.degA_insert hne1]; simp only [hae, ↓reduceIte,
                  add_zero, h1as],
                by rw [BipartiteGraph.degA_insert hne2]; simp only [hae, ↓reduceIte,
                  add_zero, h2as],
                fun a ha ha' => by
                  rw [BipartiteGraph.degA_insert hne1, BipartiteGraph.degA_insert hne2,
                    hdegAo a ha ha'],
                fun b => by
                  rw [BipartiteGraph.degB_insert hne1, BipartiteGraph.degB_insert hne2, hdegB b]⟩)
            · exact Or.inr (Or.inr ⟨astar, hne, h2a0, hcard, h1as, h2as, hdegAo, hdegB⟩)
      · have hsub1 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
            substream rest
              (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        have hsub2 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ =
            substream rest
              (filterByMask Finset.univ (Function.update mask a₀ true)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        rw [hsub1, hsub2]
        exact ih S₁ S₂ hinv hd₁ hd₂

private theorem foldl_greedySemiStep_eq_of_not_leftVert (d : ℕ) (a₀ : A) (mask : A → Bool)
    (l : List (A × B)) (S : Finset (A × B))
    (hnot : a₀ ∉ BipartiteGraph.leftVerts
      ((substream l (filterByMask Finset.univ mask) Finset.univ).foldl (greedySemiStep d) S)) :
    (substream l (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ).foldl
        (greedySemiStep d) S =
      (substream l (filterByMask Finset.univ mask) Finset.univ).foldl (greedySemiStep d) S := by
  induction l generalizing S with
  | nil => simp [substream_nil]
  | cons e rest ih =>
    by_cases hea0 : e.1 = a₀
    · have hsub0 : substream (e :: rest)
          (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
          substream rest
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
        simp [substream_cons, hea0]
      rw [hsub0]
      by_cases hm : mask e.1 = true
      · have hsub1 : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
            e :: substream rest (filterByMask Finset.univ mask) Finset.univ := by
          simp [substream_cons, hm]
        rw [hsub1, List.foldl_cons] at hnot ⊢
        have hrej : greedySemiStep d S e = S := by
          rw [greedySemiStep_eq_ite]
          split_ifs with hacc
          · exfalso
            have haccEq : greedySemiStep d S e = insert e S :=
              greedySemiStep_of_accept hacc.1 hacc.2
            rw [haccEq] at hnot
            have hsub := foldl_greedySemiStep_subset d
              (substream rest (filterByMask Finset.univ mask) Finset.univ) (insert e S)
            have heIn : e ∈ (substream rest (filterByMask Finset.univ mask) Finset.univ).foldl
                (greedySemiStep d) (insert e S) := hsub (Finset.mem_insert_self e S)
            exact hnot (BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.2, hea0 ▸ heIn⟩)
          · rfl
        rw [hrej] at hnot ⊢
        exact ih S hnot
      · have hsub1 : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
            substream rest (filterByMask Finset.univ mask) Finset.univ := by
          simp [substream_cons, hm]
        rw [hsub1] at hnot ⊢
        exact ih S hnot
    · by_cases hm : mask e.1 = true
      · have hsub0 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
            e :: substream rest
              (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        have hsub1 : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
            e :: substream rest (filterByMask Finset.univ mask) Finset.univ := by
          simp [substream_cons, hm]
        rw [hsub1, List.foldl_cons] at hnot ⊢
        rw [hsub0, List.foldl_cons]
        exact ih (greedySemiStep d S e) hnot
      · have hsub0 : substream (e :: rest)
            (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ =
            substream rest
              (filterByMask Finset.univ (Function.update mask a₀ false)) Finset.univ := by
          simp [substream_cons, Function.update_of_ne hea0, hm]
        have hsub1 : substream (e :: rest) (filterByMask Finset.univ mask) Finset.univ =
            substream rest (filterByMask Finset.univ mask) Finset.univ := by
          simp [substream_cons, hm]
        rw [hsub1] at hnot ⊢
        rw [hsub0]
        exact ih S hnot

/-- The semi-matching size `mask ↦ |Greedy_d(π_{G[A'(mask) ∪ B]})|` is `(1, 0)`-self-bounding:
dropping any single left vertex decreases the cardinality by `0` or `1`, and the sum of
single-vertex drops over all `a ∈ A` is at most the cardinality itself. -/
theorem greedySemiMatching_self_bounding (G : BipartiteGraph A B) (π : List (A × B))
    (hπ : IsEdgeStream G π) (d : ℕ) :
    let f : (A → Bool) → ℝ := fun mask =>
      ((greedySemiMatching d
        (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)
    (∀ mask a, 0 ≤ f mask - f (Function.update mask a false)) ∧
    (∀ mask a, f mask - f (Function.update mask a false) ≤ 1) ∧
    (∀ mask, ∑ a : A, (f mask - f (Function.update mask a false)) ≤ f mask) := by
  intro f
  have hdiff : ∀ mask a,
      (greedySemiMatching d
        (substream π (filterByMask Finset.univ (Function.update mask a false)) Finset.univ)).card ≤
      (greedySemiMatching d
        (substream π (filterByMask Finset.univ mask) Finset.univ)).card ∧
      (greedySemiMatching d
        (substream π (filterByMask Finset.univ mask) Finset.univ)).card ≤
      (greedySemiMatching d
        (substream π (filterByMask Finset.univ (Function.update mask a false)) Finset.univ)).card +
        1 := by
    intro mask a
    cases hm : mask a with
    | false =>
      have heq : Function.update mask a false = mask := by
        ext x; by_cases hx : x = a <;> simp [Function.update, hx, hm]
      rw [heq]; omega
    | true =>
      have heq : Function.update mask a true = mask := by
        ext x; by_cases hx : x = a <;> simp [Function.update, hx, hm]
      have hinit : SemiDiffInv a (∅ : Finset (A × B)) ∅ :=
        ⟨⟨BipartiteGraph.degA_empty a, fun x => by simp [BipartiteGraph.degA_empty],
          fun x => by simp [BipartiteGraph.degA_empty]⟩,
         Or.inl ⟨BipartiteGraph.degA_empty a, rfl, fun _ _ => rfl, fun _ => rfl⟩⟩
      have hinv := semiDiffInv_step d a mask π ∅ ∅ hinit
        (fun x => by simp [BipartiteGraph.degB_empty])
        (fun x => by simp [BipartiteGraph.degB_empty])
      rw [heq] at hinv
      rcases hinv.2 with ⟨_, hcard, _, _⟩ | ⟨_, _, hcard, _, _, _⟩ |
        ⟨_, _, _, hcard, _, _, _, _⟩ <;>
        · change _ ≤ _ ∧ _ ≤ _
          rw [greedySemiMatching_eq_foldl, greedySemiMatching_eq_foldl]
          omega
  refine ⟨fun mask a => ?_, fun mask a => ?_, fun mask => ?_⟩
  · have h := (hdiff mask a).1
    have hR : f (Function.update mask a false) ≤ f mask := by dsimp only [f]; exact_mod_cast h
    linarith
  · have h := (hdiff mask a).2
    have hR : f mask ≤ f (Function.update mask a false) + 1 := by dsimp only [f]; exact_mod_cast h
    linarith
  · set S := greedySemiMatching d (substream π (filterByMask Finset.univ mask) Finset.univ)
    have hzero : ∀ a : A, a ∉ BipartiteGraph.leftVerts S →
        f mask - f (Function.update mask a false) = 0 := by
      intro a ha
      have heq := foldl_greedySemiStep_eq_of_not_leftVert d a mask π ∅ ha
      dsimp only [f]
      rw [greedySemiMatching_eq_foldl, greedySemiMatching_eq_foldl, heq, sub_self]
    have hcard_left : (BipartiteGraph.leftVerts S).card = S.card := by
      have hsemi := BipartiteGraph.isSemiMatching_iff.mp
        (isSemiMatching_greedySemiMatching (G := G) d
          (π := substream π (filterByMask Finset.univ mask) Finset.univ)
          (fun e he => (isEdgeStream_iff.mp hπ).2 e |>.mp (mem_substream_iff.mp he).1))
      have hsum := BipartiteGraph.sum_degA_leftVerts S
      have hdeg1 : ∀ a ∈ BipartiteGraph.leftVerts S, BipartiteGraph.degA S a = 1 := by
        intro a ha
        have hpos := BipartiteGraph.degA_pos_iff.mpr ha
        have hle : BipartiteGraph.degA S a ≤ 1 := hsemi.2.1 a
        omega
      rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
      exact hsum
    calc ∑ a : A, (f mask - f (Function.update mask a false))
        = ∑ a ∈ BipartiteGraph.leftVerts S, (f mask - f (Function.update mask a false)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hzero a ha
      _ ≤ ∑ _a ∈ BipartiteGraph.leftVerts S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h := (hdiff mask a).2
          have hR : f mask ≤ f (Function.update mask a false) + 1 := by
            dsimp only [f]; exact_mod_cast h
          linarith
      _ = ((BipartiteGraph.leftVerts S).card : ℝ) := by simp
      _ = f mask := by simp only [f, S, hcard_left]

/-- **Lemma (`lem:main_highp`, main.tex:481–484) — general scale form**: For any scale
`M ≥ G.matchingNumber` with `M ≥ 2`, the failure probability that `|Greedy_d(π_H)|` drops
strictly below `(d / (d + p)) * p * μ(G) - 6 * √(d * M * ln M)` is at most `M ^ (-18)`. -/
theorem greedySemiMatching_high_prob_scale (G : BipartiteGraph A B) (π : List (A × B))
    (hπ : IsEdgeStream G π) {d M : ℕ} (hd : 1 ≤ d) (hM2 : 2 ≤ M) (hGM : G.matchingNumber ≤ M)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((subsamplePMF A p hp0.le hp1).toOuterMeasure
      {mask | ((greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ) <
        ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) -
          6 * Real.sqrt ((d : ℝ) * (M : ℝ) * Real.log (M : ℝ))}).toReal ≤
      ((M : ℝ) ^ (18 : ℕ))⁻¹ := by
  classical
  let q : A → PMF Bool := fun _ => bernoulliPMF p hp0.le hp1
  let P : PMF (A → Bool) := Cslib.Probability.PMF.pi q
  let f : (A → Bool) → ℝ := fun mask =>
    ((greedySemiMatching d
      (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)
  set μf := pmfExpect P f
  set t := 6 * Real.sqrt ((d : ℝ) * (M : ℝ) * Real.log (M : ℝ))
  have hM_gt1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  have ht_nonneg : 0 ≤ t := by positivity
  have hExpec : ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) ≤ μf :=
    expected_greedySemiMatching_ge G π hπ hd hp0 hp1
  have hExpec_le : μf ≤ (d : ℝ) * (M : ℝ) := by
    have hpt : ∀ mask : A → Bool, f mask ≤ (d : ℝ) * (M : ℝ) := fun mask => by
      have hsemi := isSemiMatching_greedySemiMatching (G := G) d
        (π := substream π (filterByMask Finset.univ mask) Finset.univ)
        (fun e he => (isEdgeStream_iff.mp hπ).2 e |>.mp (mem_substream_iff.mp he).1)
      have hle : (greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card ≤ d * M :=
        (hsemi.card_le_mul_matchingNumber hd).trans (Nat.mul_le_mul_left d hGM)
      dsimp only [f]
      exact_mod_cast hle
    have hsum1 : (∑ mask : A → Bool, (P mask).toReal) = 1 := by
      have h := P.tsum_coe
      rw [tsum_fintype] at h
      have hto := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hto
    calc μf ≤ ∑ mask : A → Bool, (P mask).toReal * ((d : ℝ) * (M : ℝ)) :=
          Finset.sum_le_sum fun mask _ =>
            mul_le_mul_of_nonneg_left (hpt mask) ENNReal.toReal_nonneg
      _ = (∑ mask : A → Bool, (P mask).toReal) * ((d : ℝ) * (M : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (d : ℝ) * (M : ℝ) := by rw [hsum1, one_mul]
  have hmono : (P.toOuterMeasure {mask | f mask <
        ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) - t}).toReal ≤
      (P.toOuterMeasure {mask | f mask ≤ μf - t}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (PMF.toOuterMeasure_mono P fun mask hmask => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hmask ⊢
    linarith [hmask.1]
  refine hmono.trans ?_
  by_cases hμpos : 0 < μf
  · obtain ⟨h0, h1, hself⟩ := greedySemiMatching_self_bounding G π hπ d
    have htail := selfBounding_lower_tail q f h0 h1 hself ht_nonneg hμpos
    refine htail.trans ?_
    have ht_sq : t ^ 2 = 36 * ((d : ℝ) * (M : ℝ) * Real.log (M : ℝ)) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hexp_le : -t ^ 2 / (2 * μf) ≤ -(18 * Real.log (M : ℝ)) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), ht_sq]
      nlinarith
    calc Real.exp (-t ^ 2 / (2 * μf))
        ≤ Real.exp (-(18 * Real.log (M : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = ((M : ℝ) ^ (18 : ℕ))⁻¹ := by
          rw [Real.exp_neg, show (18 : ℝ) * Real.log (M : ℝ) = ((18 : ℕ) : ℝ) * Real.log (M : ℝ)
            by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  · have hμ0 : μf = 0 := le_antisymm (not_lt.mp hμpos)
      (Finset.sum_nonneg fun mask _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    have ht_pos : 0 < t := by positivity
    have hempty : {mask : A → Bool | f mask ≤ μf - t} = ∅ := by
      ext mask
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hμ0, zero_sub]
      have hnn : 0 ≤ f mask := Nat.cast_nonneg _
      linarith
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- **Lemma (`lem:main_highp`, main.tex:481–484)**: For any finite bipartite graph `G = (A, B, E)`
with `μ(G) ≥ 1`, edge stream `π`, `p ∈ (0, 1]`, and `d ≥ 1`, under independent Bernoulli(`p`)
subsampling `A' ⊆ A` (`H = G[A' ∪ B]`),
`|Greedy_d(π_H)| ≥ (d / (d + p)) * p * μ(G) - 6 * √(d * μ(G) * ln μ(G))`
holds with probability at least `1 - 2 * μ(G) ^ (-18)`. -/
theorem greedySemiMatching_high_prob (G : BipartiteGraph A B) (π : List (A × B))
    (hπ : IsEdgeStream G π) {d : ℕ} (hd : 1 ≤ d) (hmu : 1 ≤ G.matchingNumber)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - 2 * ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ ≤
      ((subsamplePMF A p hp0.le hp1).toOuterMeasure
        {mask | ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) -
            6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤
          ((greedySemiMatching d
            (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)}).toReal := by
  let P := subsamplePMF A p hp0.le hp1
  by_cases hmu2 : 2 ≤ G.matchingNumber
  · have hfail := greedySemiMatching_high_prob_scale G π hπ hd hmu2 le_rfl hp0 hp1
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P
      {mask | ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) -
          6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
            Real.log (G.matchingNumber : ℝ)) ≤
        ((greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)}
    have hset : {mask | ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) -
          6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
            Real.log (G.matchingNumber : ℝ)) ≤
        ((greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ)}ᶜ =
        {mask | ((greedySemiMatching d
          (substream π (filterByMask Finset.univ mask) Finset.univ)).card : ℝ) <
        ((d : ℝ) / ((d : ℝ) + p)) * p * (G.matchingNumber : ℝ) -
          6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
            Real.log (G.matchingNumber : ℝ))} := by
      ext mask; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hset] at hcompl
    have hinv_nn : (0 : ℝ) ≤ ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ := by positivity
    linarith
  · have hmu1 : G.matchingNumber = 1 := by omega
    rw [hmu1]
    norm_num
    exact le_trans (by norm_num) ENNReal.toReal_nonneg

end HighProbability

end Papers.arxiv_2107_07841
