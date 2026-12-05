module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Istances and Br\o ndsted's
   variational principle", arXiv:2104.08176, https://arxiv.org/abs/2104.08176. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_08176.Defs

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Maximal-Chain Minimal Elements and Brøndsted Variational Principles

Formalization of Lemma 4 and Theorems 5, 6, and 7 of Pasicki (`arXiv:2104.08176`), establishing
existence and uniqueness of smallest elements in maximal chains for `istanceRel q ψ` and the
generalized Brøndsted variational principles on uniform spaces.

## Main declarations

- `Papers.arxiv_2104_08176.exists_isSmallestIn_of_isMaxChain`,
  `Papers.arxiv_2104_08176.existsUnique_isSmallestIn_of_isMaxChain`: existence and uniqueness of
  the smallest element of a nonempty maximal chain in a complete Hausdorff uniform space (Lemma 4).
- `Papers.arxiv_2104_08176.variational_principle_minSet`: basic variational principle on
  maximal chains avoiding `minSet ψ` (Theorem 5).
- `Papers.arxiv_2104_08176.brondsted_variational_principle`,
  `Papers.arxiv_2104_08176.brondsted_variational_principle_of_exists_pred`,
  `Papers.arxiv_2104_08176.brondsted_variational_principle_of_self_rel`,
  `Papers.arxiv_2104_08176.brondsted_variational_principle_ii_le_zero_iff`: generalized
  Brøndsted variational principle on uniform spaces, in its unconditional `≤ q x₀ x₀` form, its
  sharp `≤ 0` form when `x₀` has a predecessor in `X` (`∃ y : X, istanceRel q ψ y x₀`, which holds
  in particular when `istanceRel q ψ x₀ x₀`, i.e., `q x₀ x₀ = 0`), and the equivalence
  characterizing the `≤ 0` bound (Theorem 6).
- `Papers.arxiv_2104_08176.brondsted_variational_principle_entourage`: entourage-neighborhood
  formulation of Brøndsted's variational principle (Theorem 7).

## Source correspondence

- `main.tex` (`arXiv:2104.08176`):
  - ``: `exists_isSmallestIn_of_isMaxChain`, `existsUnique_isSmallestIn_of_isMaxChain`
  - ``: `variational_principle_minSet`
  - ``: `brondsted_variational_principle`,
    `brondsted_variational_principle_of_exists_pred`,
    `brondsted_variational_principle_of_self_rel`,
    `brondsted_variational_principle_ii_le_zero_iff`
  - ``: `brondsted_variational_principle_entourage`

## Formalization Notes

- In Theorem 6(ii) (``, `arXiv:2104.08176`, p. 4), the compiled statement claims
  `ψ(x) + q(x, x₀) - ψ(x₀) = inf {ψ(z) + q(z, x₀) - ψ(x₀) : z ∈ A} ≤ 0` without assuming that
  `x₀` has a predecessor in `X` (`∃ y : X, istanceRel q ψ y x₀`). When `x₀` has no predecessor in
  `X`, `x = x₀` is the smallest element of `A` and `q(x₀, x₀) > 0`, so the expression equals
  `q(x₀, x₀) > 0`. Here `brondsted_variational_principle` proves the unconditional bound
  `≤ q x₀ x₀`, `brondsted_variational_principle_of_exists_pred` and
  `brondsted_variational_principle_ii_le_zero_iff` establish that `∃ y : X, istanceRel q ψ y x₀`
  is the sharp necessary and sufficient condition for `≤ 0`, and
  `brondsted_variational_principle_of_self_rel` records the special case `istanceRel q ψ x₀ x₀`
  (`q x₀ x₀ = 0`).
-/

public section

namespace Papers.arxiv_2104_08176

open Filter Set Topology
open scoped Uniformity

/-! ### Minimal Elements of Maximal Chains (Lemma 4) -/

section MaximalChainMinimal

private lemma isClosed_istanceRel_left {X : Type*} [TopologicalSpace X]
    {q : X → X → ℝ} (hq_lsc : ∀ x : X, LowerSemicontinuous (fun z : X ↦ q z x))
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (y : X) :
    IsClosed {z : X | istanceRel q ψ z y} := by
  have h_lsc : LowerSemicontinuous (fun z : X ↦ ψ z + q z y - ψ y) := by
    simpa only [sub_eq_add_neg] using
      (hψ_lsc.add (hq_lsc y)).add continuous_const.lowerSemicontinuous
  have hclosed : IsClosed {z : X | ψ z + q z y - ψ y ≤ 0} := h_lsc.isClosed_preimage 0
  simpa only [istanceRel_iff] using hclosed

private lemma exists_forall_istanceRel_of_no_min {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    {S A : Set X} (hS : IsComplete S) (hAS : A ⊆ S)
    (hA_chain : IsChain (istanceRel q ψ) A) (hA_ne : A.Nonempty)
    (hno : ¬ ∃ x : X, IsSmallestIn (istanceRel q ψ) A x) :
    ∃ x ∈ S, ∀ y ∈ A, istanceRel q ψ x y := by
  classical
  let downSet : X → Set X := fun y ↦ {z ∈ A | istanceRel q ψ z y}
  have hdown_ne : ∀ y ∈ A, (downSet y).Nonempty := by
    intro y hy
    have hnot : ¬ IsSmallestIn (istanceRel q ψ) A y := fun h ↦ hno ⟨y, h⟩
    rw [isSmallestIn_iff] at hnot
    push Not at hnot
    obtain ⟨z, hzA, hzy, hnot_rel⟩ := hnot hy
    exact ⟨z, hzA, (hA_chain hy hzA hzy.symm).resolve_left hnot_rel⟩
  let _ : Nonempty A := hA_ne.to_subtype
  let F : Filter X := ⨅ y : A, 𝓟 (downSet y.1)
  have hdir : Directed (· ≥ ·) (fun y : A ↦ 𝓟 (downSet y.1)) := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    rcases eq_or_ne y₁ y₂ with rfl | hne
    · exact ⟨⟨y₁, hy₁⟩, le_rfl, le_rfl⟩
    · rcases hA_chain hy₁ hy₂ hne with h12 | h21
      · refine ⟨⟨y₁, hy₁⟩, le_rfl, principal_mono.mpr fun z hz ↦ ?_⟩
        exact ⟨hz.1, istanceRel.trans hq.triangle hz.2 h12⟩
      · refine ⟨⟨y₂, hy₂⟩, principal_mono.mpr fun z hz ↦ ?_, le_rfl⟩
        exact ⟨hz.1, istanceRel.trans hq.triangle hz.2 h21⟩
  have hF_ne : F.NeBot := by
    refine iInf_neBot_of_directed' hdir (fun ⟨y, hy⟩ ↦ ?_)
    exact principal_neBot_iff.mpr (hdown_ne y hy)
  have hF_cauchy : Cauchy F := by
    rw [cauchy_iff]
    refine ⟨hF_ne, fun U hU ↦ ?_⟩
    obtain ⟨(V : SetRel X X), hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
    by_cases hex : ∃ y ∈ A, downSet y ⊆ {z : X | (y, z) ∈ V}
    · obtain ⟨y, hyA, hyV⟩ := hex
      have hmem : downSet y ∈ F := mem_iInf_of_mem ⟨y, hyA⟩ (mem_principal_self _)
      refine ⟨downSet y, hmem, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_⟩
      exact hVU ⟨y, SetRel.symm V (hyV ha), hyV hb⟩
    · push Not at hex
      have hstep : ∀ y ∈ A, ∃ z ∈ downSet y, (y, z) ∉ V := fun y hy ↦ by
        obtain ⟨z, hz_down, hzV⟩ := not_subset.mp (hex y hy)
        exact ⟨z, hz_down, hzV⟩
      choose next hnext_down hnext_V using hstep
      let x : ℕ → {y : X // y ∈ A} :=
        Nat.rec ⟨hA_ne.some, hA_ne.some_mem⟩
          (fun _ cur ↦ ⟨next cur.1 cur.2, (hnext_down cur.1 cur.2).1⟩)
      have hx_succ : ∀ n : ℕ, istanceRel q ψ (x (n + 1)).1 (x n).1 :=
        fun n ↦ (hnext_down (x n).1 (x n).2).2
      have hx_rel : ∀ m n : ℕ, m < n → istanceRel q ψ (x n).1 (x m).1 := by
        intro m n hmn
        induction hmn with
        | refl => exact hx_succ m
        | step _ ih => exact istanceRel.trans hq.triangle (hx_succ _) ih
      have hψ_anti : Antitone (fun n : ℕ ↦ ψ (x n).1) := by
        intro m n hmn
        rcases eq_or_lt_of_le hmn with rfl | hlt
        · exact le_rfl
        · have hrel := hx_rel m n hlt
          rw [istanceRel_iff] at hrel
          linarith [hq.nonneg (x n).1 (x m).1]
      have hψ_bdd_seq : BddBelow (Set.range (fun n : ℕ ↦ ψ (x n).1)) :=
        hψ_bdd.mono (Set.range_comp_subset_range (fun n : ℕ ↦ (x n).1) ψ)
      have hψ_cauchy : CauchySeq (fun n : ℕ ↦ ψ (x n).1) :=
        (tendsto_atTop_ciInf hψ_anti hψ_bdd_seq).cauchySeq
      have hq_cauchy : IsQCauchySeq q (fun n : ℕ ↦ (x n).1) := by
        rw [isQCauchySeq_iff]
        intro ε hε
        obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.mp hψ_cauchy ε hε
        refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
        have hrel := hx_rel m n hmn
        rw [istanceRel_iff] at hrel
        have hdist : |ψ (x n).1 - ψ (x m).1| < ε :=
          Real.dist_eq (ψ (x n).1) (ψ (x m).1) ▸ hn₀ n (by omega) m (by omega)
        have hle : ψ (x m).1 - ψ (x n).1 ≤ |ψ (x n).1 - ψ (x m).1| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      have hu_cauchy : CauchySeq (fun n : ℕ ↦ (x n).1) := hq.cauchySeq hq_cauchy
      obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu_cauchy V hV
      exact False.elim (hnext_V (x N).1 (x N).2 (hN N (by omega) (N + 1) (by omega)))
  have hF_le_S : F ≤ 𝓟 S := by
    refine le_trans (iInf_le _ ⟨hA_ne.some, hA_ne.some_mem⟩) ?_
    exact principal_mono.mpr fun z hz ↦ hAS hz.1
  obtain ⟨x, hxS, hx_nhds⟩ := hS F hF_cauchy hF_le_S
  refine ⟨x, hxS, fun y hyA ↦ ?_⟩
  have hcl : x ∈ closure (downSet y) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    have hmem : W ∩ downSet y ∈ F :=
      inter_mem (hx_nhds hW) (mem_iInf_of_mem ⟨y, hyA⟩ (mem_principal_self _))
    exact hF_ne.nonempty_of_mem hmem
  have hclosed := isClosed_istanceRel_left hq.lowerSemicontinuous hψ_lsc y
  exact hclosed.closure_subset_iff.mpr (fun (z : X) (hz : z ∈ downSet y) ↦ hz.2) hcl

private lemma exists_isSmallestIn_of_isMaxChain_aux {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    {A : Set X} (hA_ne : A.Nonempty) (hA_max : IsMaxChain (istanceRel q ψ) A) :
    ∃ x : X, IsSmallestIn (istanceRel q ψ) A x := by
  classical
  by_contra hno
  by_cases hatt : ∃ v ∈ A, ∀ z ∈ A, ψ v ≤ ψ z
  · obtain ⟨v, hvA, hv_min⟩ := hatt
    let A' : Set X := {z ∈ A | istanceRel q ψ z v}
    have hA'S : A' ⊆ sublevelSet ψ (ψ v) := by
      intro z hz
      rw [mem_sublevelSet_iff]
      have hrel := hz.2
      rw [istanceRel_iff] at hrel
      linarith [hq.nonneg z v]
    have hA'_ne : A'.Nonempty := by
      have hnot : ¬ IsSmallestIn (istanceRel q ψ) A v := fun h ↦ hno ⟨v, h⟩
      rw [isSmallestIn_iff] at hnot
      push Not at hnot
      obtain ⟨y₀, hy₀A, hy₀v, hnot_rel⟩ := hnot hvA
      exact ⟨y₀, hy₀A, (hA_max.isChain hvA hy₀A hy₀v.symm).resolve_left hnot_rel⟩
    have hA'_chain : IsChain (istanceRel q ψ) A' := hA_max.isChain.mono fun _ h ↦ h.1
    have hA'_no : ¬ ∃ x : X, IsSmallestIn (istanceRel q ψ) A' x := by
      rintro ⟨x, hx⟩
      refine hno ⟨x, (isSmallestIn_iff _ _ _).mpr ⟨hx.mem.1, fun y hyA hyx ↦ ?_⟩⟩
      by_cases hyA' : y ∈ A'
      · exact hx.rel hyA' hyx
      · by_cases hyv : y = v
        · exact hyv ▸ hx.mem.2
        · have hnot_yv : ¬ istanceRel q ψ y v := fun h ↦ hyA' ⟨hyA, h⟩
          have hvy : istanceRel q ψ v y :=
            (hA_max.isChain hyA hvA hyv).resolve_left hnot_yv
          exact istanceRel.trans hq.triangle hx.mem.2 hvy
    obtain ⟨x, -, hx_all'⟩ := exists_forall_istanceRel_of_no_min hq hψ_lsc hψ_bdd
      (hψ_comp (ψ v)) hA'S hA'_chain hA'_ne hA'_no
    obtain ⟨y₀, hy₀A'⟩ := hA'_ne
    have hxv : istanceRel q ψ x v :=
      istanceRel.trans hq.triangle (hx_all' y₀ hy₀A') hy₀A'.2
    have hx_all : ∀ y ∈ A, istanceRel q ψ x y := by
      intro y hyA
      by_cases hyA' : y ∈ A'
      · exact hx_all' y hyA'
      · by_cases hyv : y = v
        · exact hyv ▸ hxv
        · have hvy : istanceRel q ψ v y :=
            (hA_max.isChain hyA hvA hyv).resolve_left (fun h ↦ hyA' ⟨hyA, h⟩)
          exact istanceRel.trans hq.triangle hxv hvy
    have hxA : x ∈ A := by
      by_contra hx_not
      have hchain_ins : IsChain (istanceRel q ψ) (insert x A) :=
        hA_max.isChain.insert fun b hb _ ↦ Or.inl (hx_all b hb)
      have heq := hA_max.2 hchain_ins (subset_insert x A)
      exact hx_not (heq ▸ mem_insert x A)
    exact hno ⟨x, (isSmallestIn_iff _ _ _).mpr ⟨hxA, fun y hyA _ ↦ hx_all y hyA⟩⟩
  · push Not at hatt
    let α : ℝ := sInf (ψ '' A)
    have hA_img_ne : (ψ '' A).Nonempty := hA_ne.image ψ
    have hA_img_bdd : BddBelow (ψ '' A) := hψ_bdd.mono (Set.image_subset_range ψ A)
    have hlt_α : ∀ z ∈ A, α < ψ z := by
      intro z hzA
      have hle : α ≤ ψ z := csInf_le hA_img_bdd (mem_image_of_mem ψ hzA)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      obtain ⟨w, hwA, hwlt⟩ := hatt z hzA
      have hle_w : α ≤ ψ w := csInf_le hA_img_bdd (mem_image_of_mem ψ hwA)
      linarith
    have hnext : ∀ z ∈ A, ∀ n : ℕ,
        ∃ w ∈ A, ψ w < min (ψ z) (α + 1 / ((n : ℝ) + 1)) := by
      intro z hzA n
      have hlt_min : α < min (ψ z) (α + 1 / ((n : ℝ) + 1)) :=
        lt_min (hlt_α z hzA) (lt_add_of_pos_right α (by positivity))
      obtain ⟨_, ⟨w, hwA, rfl⟩, hwlt⟩ := exists_lt_of_csInf_lt hA_img_ne hlt_min
      exact ⟨w, hwA, hwlt⟩
    choose next hnext_mem hnext_lt using hnext
    let x : ℕ → {z : X // z ∈ A} :=
      Nat.rec ⟨hA_ne.some, hA_ne.some_mem⟩
        (fun n cur ↦ ⟨next cur.1 cur.2 n, hnext_mem cur.1 cur.2 n⟩)
    have hx_lt_succ : ∀ n : ℕ, ψ (x (n + 1)).1 < ψ (x n).1 :=
      fun n ↦ (hnext_lt (x n).1 (x n).2 n).trans_le (min_le_left _ _)
    have hx_lt_inv : ∀ n : ℕ, ψ (x (n + 1)).1 < α + 1 / ((n : ℝ) + 1) :=
      fun n ↦ (hnext_lt (x n).1 (x n).2 n).trans_le (min_le_right _ _)
    have hx_strict : StrictMono (fun n : ℕ ↦ -ψ (x n).1) :=
      strictMono_nat_of_lt_succ fun n ↦ neg_lt_neg (hx_lt_succ n)
    have hx_rel : ∀ m n : ℕ, m < n → istanceRel q ψ (x n).1 (x m).1 := by
      intro m n hmn
      have hψ_lt : ψ (x n).1 < ψ (x m).1 := neg_lt_neg_iff.mp (hx_strict hmn)
      have hne : (x n).1 ≠ (x m).1 := fun h ↦ by rw [h] at hψ_lt; exact lt_irrefl _ hψ_lt
      refine (hA_max.isChain (x m).2 (x n).2 hne.symm).resolve_left fun h ↦ ?_
      rw [istanceRel_iff] at h
      linarith [hq.nonneg (x m).1 (x n).1]
    have hψ_anti : Antitone (fun n : ℕ ↦ ψ (x n).1) :=
      fun m n hmn ↦ neg_le_neg_iff.mp (hx_strict.monotone hmn)
    have hψ_bdd_seq : BddBelow (Set.range (fun n : ℕ ↦ ψ (x n).1)) :=
      hψ_bdd.mono (Set.range_comp_subset_range (fun n : ℕ ↦ (x n).1) ψ)
    have hψ_lim_inf : Tendsto (fun n : ℕ ↦ ψ (x n).1) atTop (𝓝 (⨅ n, ψ (x n).1)) :=
      tendsto_atTop_ciInf hψ_anti hψ_bdd_seq
    have hψ_cauchy : CauchySeq (fun n : ℕ ↦ ψ (x n).1) := hψ_lim_inf.cauchySeq
    have hq_cauchy : IsQCauchySeq q (fun n : ℕ ↦ (x n).1) := by
      rw [isQCauchySeq_iff]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.mp hψ_cauchy ε hε
      refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
      have hrel := hx_rel m n hmn
      rw [istanceRel_iff] at hrel
      have hdist : |ψ (x n).1 - ψ (x m).1| < ε :=
        Real.dist_eq (ψ (x n).1) (ψ (x m).1) ▸ hn₀ n (by omega) m (by omega)
      have hle : ψ (x m).1 - ψ (x n).1 ≤ |ψ (x n).1 - ψ (x m).1| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    have hu_cauchy : CauchySeq (fun n : ℕ ↦ (x n).1) := hq.cauchySeq hq_cauchy
    have hu_sub : ∀ n : ℕ, (x n).1 ∈ sublevelSet ψ (ψ (x 0).1) := by
      intro n
      rw [mem_sublevelSet_iff]
      exact hψ_anti (Nat.zero_le n)
    obtain ⟨v, -, hv_lim⟩ :=
      cauchySeq_tendsto_of_isComplete (hψ_comp (ψ (x 0).1)) hu_sub hu_cauchy
    have hv_xm : ∀ m : ℕ, istanceRel q ψ v (x m).1 := by
      intro m
      have hclosed := isClosed_istanceRel_left hq.lowerSemicontinuous hψ_lsc (x m).1
      refine hclosed.mem_of_tendsto hv_lim (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
      exact hx_rel m n (by omega)
    have hinf_eq : (⨅ n, ψ (x n).1) = α := by
      refine le_antisymm ?_ (le_ciInf fun n ↦ csInf_le hA_img_bdd (mem_image_of_mem ψ (x n).2))
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 : (⨅ k, ψ (x k).1) ≤ ψ (x (n + 1)).1 := ciInf_le hψ_bdd_seq (n + 1)
      have h2 := hx_lt_inv n
      linarith
    have hψ_lim_α : Tendsto (fun n : ℕ ↦ ψ (x n).1) atTop (𝓝 α) := hinf_eq ▸ hψ_lim_inf
    have hv_all : ∀ y ∈ A, istanceRel q ψ v y := by
      intro y hyA
      obtain ⟨m, hm⟩ := (hψ_lim_α.eventually (gt_mem_nhds (hlt_α y hyA))).exists
      have hne : (x m).1 ≠ y := fun h ↦ by rw [h] at hm; exact lt_irrefl _ hm
      have hmy : istanceRel q ψ (x m).1 y := by
        refine (hA_max.isChain hyA (x m).2 hne.symm).resolve_left fun h ↦ ?_
        rw [istanceRel_iff] at h
        linarith [hq.nonneg y (x m).1]
      exact istanceRel.trans hq.triangle (hv_xm m) hmy
    have hvA : v ∈ A := by
      by_contra hv_not
      have hchain_ins : IsChain (istanceRel q ψ) (insert v A) :=
        hA_max.isChain.insert fun b hb _ ↦ Or.inl (hv_all b hb)
      have heq := hA_max.2 hchain_ins (subset_insert v A)
      exact hv_not (heq ▸ mem_insert v A)
    exact hno ⟨v, (isSmallestIn_iff _ _ _).mpr ⟨hvA, fun y hyA _ ↦ hv_all y hyA⟩⟩

/-- On a complete uniform space `X`, any nonempty maximal chain `C` for `istanceRel q ψ`
(where `q` is a `𝓤`-istance and `ψ` is lower semicontinuous and bounded below) has a smallest
element. -/
theorem exists_isSmallestIn_of_isMaxChain {X : Type*} [UniformSpace X] [CompleteSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    {C : Set X} (hC_ne : C.Nonempty) (hC_max : IsMaxChain (istanceRel q ψ) C) :
    ∃ x : X, IsSmallestIn (istanceRel q ψ) C x :=
  exists_isSmallestIn_of_isMaxChain_aux hq hψ_lsc hψ_bdd
    (fun α ↦ (sublevelSet_def ψ α).symm ▸ (hψ_lsc.isClosed_preimage α).isComplete) hC_ne hC_max

/-- On a complete Hausdorff uniform space `X`, any nonempty maximal chain `C` for
`istanceRel q ψ` (where `q` is a `𝓤`-istance and `ψ` is lower semicontinuous and bounded below)
has a unique smallest element. -/
theorem existsUnique_isSmallestIn_of_isMaxChain {X : Type*} [UniformSpace X] [T2Space X]
    [CompleteSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    {C : Set X} (hC_ne : C.Nonempty) (hC_max : IsMaxChain (istanceRel q ψ) C) :
    ∃! x : X, IsSmallestIn (istanceRel q ψ) C x := by
  obtain ⟨x, hx⟩ := exists_isSmallestIn_of_isMaxChain hq hψ_lsc hψ_bdd hC_ne hC_max
  exact ⟨x, hx, fun y hy ↦ IsSmallestIn.unique_of_sep hq (Or.inr ‹T2Space X›) hx hy⟩

end MaximalChainMinimal

/-! ### Generalized Brøndsted Variational Principles (Theorems 5, 6, and 7) -/

section VariationalPrinciples

private lemma smallest_chain_properties {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} {A : Set X} (hA_max : IsMaxChain (istanceRel q ψ) A)
    {x₀ x : X} (hx₀ : x₀ ∈ A) (hx : IsSmallestIn (istanceRel q ψ) A x) :
    ψ x = sInf (ψ '' A) ∧
    (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
      ψ x + q x x₀ - ψ x₀ ≤ q x₀ x₀) ∧
    (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) ∧
    (istanceRel q ψ x x → q x x = 0) := by
  have hA_ne : A.Nonempty := ⟨x₀, hx₀⟩
  have hψ_A_le : ∀ z ∈ A, ψ x ≤ ψ z := by
    intro z hzA
    rcases eq_or_ne z x with rfl | hzx
    · exact le_rfl
    · have hrel := hx.rel hzA hzx
      rw [istanceRel_iff] at hrel
      linarith [hq.nonneg x z]
  have hψ_inf : ψ x = sInf (ψ '' A) := by
    refine le_antisymm (le_csInf (hA_ne.image ψ) ?_) ?_
    · rintro _ ⟨z, hzA, rfl⟩
      exact hψ_A_le z hzA
    · exact csInf_le ⟨ψ x, fun _ ⟨z, hzA, hz⟩ ↦ hz ▸ hψ_A_le z hzA⟩ (mem_image_of_mem ψ hx.mem)
  let g : X → ℝ := fun z ↦ ψ z + q z x₀ - ψ x₀
  have hg_le : ∀ z ∈ A, g x ≤ g z := by
    intro z hzA
    rcases eq_or_ne z x with rfl | hzx
    · exact le_rfl
    · have hrel := hx.rel hzA hzx
      rw [istanceRel_iff] at hrel
      dsimp only [g]
      linarith [hq.triangle x₀ z x]
  have hg_inf : g x = sInf (g '' A) := by
    refine le_antisymm (le_csInf (hA_ne.image g) ?_) ?_
    · rintro _ ⟨z, hzA, rfl⟩
      exact hg_le z hzA
    · exact csInf_le ⟨g x, fun _ ⟨z, hzA, hz⟩ ↦ hz ▸ hg_le z hzA⟩ (mem_image_of_mem g hx.mem)
  have hg_self : g x ≤ q x₀ x₀ := by
    have hle := hg_le x₀ hx₀
    dsimp only [g] at hle
    linarith
  have hstrict : ∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x := by
    intro y hyx
    by_contra hle
    push Not at hle
    have hyx_rel : istanceRel q ψ y x := (istanceRel_iff q ψ y x).mpr hle
    by_cases hyA : y ∈ A
    · exact hyx (istanceRel.eq_of_antisymm hq hq_sep hyx_rel (hx.rel hyA hyx))
    · have hchain_ins : IsChain (istanceRel q ψ) (insert y A) := by
        refine hA_max.isChain.insert fun b hb hby ↦ Or.inl ?_
        rcases eq_or_ne b x with rfl | hbx
        · exact hyx_rel
        · exact istanceRel.trans hq.triangle hyx_rel (hx.rel hb hbx)
      have heq := hA_max.2 hchain_ins (subset_insert y A)
      exact hyA (heq ▸ mem_insert y A)
  have hdiag : istanceRel q ψ x x → q x x = 0 := by
    intro hxx
    rw [istanceRel_iff] at hxx
    exact le_antisymm (by linarith) (hq.nonneg x x)
  exact ⟨hψ_inf, ⟨hg_inf, hg_self⟩, hstrict, hdiag⟩

/-- Basic variational principle on maximal chains avoiding the global minimum set `minSet ψ`
(Theorem 5 of `arXiv:2104.08176`). -/
theorem variational_principle_minSet {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    (h_step : ∀ x : X, x ∉ minSet ψ → ∃ y : X, y ≠ x ∧ istanceRel q ψ y x)
    {x₀ : X} (hx₀ : x₀ ∉ minSet ψ) :
    (∃ A : Set X, x₀ ∈ A ∧ IsMaxChain (istanceRel q ψ) A) ∧
    ∀ A : Set X, x₀ ∈ A → IsMaxChain (istanceRel q ψ) A →
      ∃ x : X, IsSmallestIn (istanceRel q ψ) A x ∧
        (∀ x' : X, IsSmallestIn (istanceRel q ψ) A x' → x' = x) ∧
        ψ x = sInf (Set.range ψ) ∧
        (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
          ψ x + q x x₀ - ψ x₀ ≤ 0) ∧
        (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) := by
  refine ⟨exists_isMaxChain_mem (istanceRel q ψ) x₀, fun A hx₀A hA_max ↦ ?_⟩
  obtain ⟨x, hx⟩ :=
    exists_isSmallestIn_of_isMaxChain_aux hq hψ_lsc hψ_bdd hψ_comp ⟨x₀, hx₀A⟩ hA_max
  obtain ⟨-, ⟨hg_inf, -⟩, hstrict, -⟩ :=
    smallest_chain_properties hq hq_sep hA_max hx₀A hx
  have hx_min : x ∈ minSet ψ := by
    by_contra hx_not
    obtain ⟨y, hyx, hyx_rel⟩ := h_step x hx_not
    rw [istanceRel_iff] at hyx_rel
    linarith [hstrict y hyx]
  have hx_ne : x₀ ≠ x := fun h ↦ hx₀ (h ▸ hx_min)
  have hxx₀ : ψ x + q x x₀ - ψ x₀ ≤ 0 := (istanceRel_iff q ψ x x₀).mp (hx.rel hx₀A hx_ne)
  exact ⟨x, hx, fun x' hx' ↦ IsSmallestIn.unique_of_sep hq hq_sep hx hx',
    (mem_minSet_iff ψ x).mp hx_min, ⟨hg_inf, hxx₀⟩, hstrict⟩

/-- Generalized Brøndsted variational principle on uniform spaces (Theorem 6 of
`arXiv:2104.08176`), stated unconditionally with the sharp bound
`ψ x + q x x₀ - ψ x₀ ≤ q x₀ x₀` in part (ii). -/
theorem brondsted_variational_principle {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    {A : Set X} {x₀ : X} (hx₀A : x₀ ∈ A) (hA_max : IsMaxChain (istanceRel q ψ) A) :
    ∃ x : X, IsSmallestIn (istanceRel q ψ) A x ∧
      (∀ x' : X, IsSmallestIn (istanceRel q ψ) A x' → x' = x) ∧
      ψ x = sInf (ψ '' A) ∧
      (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
        ψ x + q x x₀ - ψ x₀ ≤ q x₀ x₀) ∧
      (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) ∧
      (istanceRel q ψ x x → q x x = 0) := by
  obtain ⟨x, hx⟩ :=
    exists_isSmallestIn_of_isMaxChain_aux hq hψ_lsc hψ_bdd hψ_comp ⟨x₀, hx₀A⟩ hA_max
  exact ⟨x, hx, fun x' hx' ↦ IsSmallestIn.unique_of_sep hq hq_sep hx hx',
    smallest_chain_properties hq hq_sep hA_max hx₀A hx⟩

/-- Generalized Brøndsted variational principle with the sharp `≤ 0` upper bound: when `x₀` has a
predecessor `y : X` satisfying `istanceRel q ψ y x₀`, the smallest element `x` of `A` satisfies
`ψ x + q x x₀ - ψ x₀ ≤ 0`. -/
theorem brondsted_variational_principle_of_exists_pred {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    {A : Set X} {x₀ : X} (hx₀A : x₀ ∈ A) (hA_max : IsMaxChain (istanceRel q ψ) A)
    (hx₀_pred : ∃ y : X, istanceRel q ψ y x₀) :
    ∃ x : X, IsSmallestIn (istanceRel q ψ) A x ∧
      (∀ x' : X, IsSmallestIn (istanceRel q ψ) A x' → x' = x) ∧
      ψ x = sInf (ψ '' A) ∧
      (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
        ψ x + q x x₀ - ψ x₀ ≤ 0) ∧
      (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) ∧
      (istanceRel q ψ x x → q x x = 0) := by
  obtain ⟨x, hx, huniq, hψ_inf, ⟨hg_inf, _⟩, hstrict, hdiag⟩ :=
    brondsted_variational_principle hq hq_sep hψ_lsc hψ_bdd hψ_comp hx₀A hA_max
  have hxx₀ : ψ x + q x x₀ - ψ x₀ ≤ 0 := by
    rcases eq_or_ne x₀ x with rfl | hne
    · obtain ⟨y, hyx₀⟩ := hx₀_pred
      rcases eq_or_ne y x₀ with rfl | hyne
      · exact (istanceRel_iff q ψ y y).mp hyx₀
      · exfalso
        have hlt := hstrict y hyne
        rw [istanceRel_iff] at hyx₀
        linarith
    · exact (istanceRel_iff q ψ x x₀).mp (hx.rel hx₀A hne)
  exact ⟨x, hx, huniq, hψ_inf, ⟨hg_inf, hxx₀⟩, hstrict, hdiag⟩

/-- Repaired form of Theorem 6(ii) of `arXiv:2104.08176`: when `istanceRel q ψ x₀ x₀` holds
(equivalently `q x₀ x₀ = 0`), the infimum in part (ii) satisfies `≤ 0`. -/
theorem brondsted_variational_principle_of_self_rel {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    {A : Set X} {x₀ : X} (hx₀A : x₀ ∈ A) (hA_max : IsMaxChain (istanceRel q ψ) A)
    (hx₀_rel : istanceRel q ψ x₀ x₀) :
    ∃ x : X, IsSmallestIn (istanceRel q ψ) A x ∧
      (∀ x' : X, IsSmallestIn (istanceRel q ψ) A x' → x' = x) ∧
      ψ x = sInf (ψ '' A) ∧
      (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
        ψ x + q x x₀ - ψ x₀ ≤ 0) ∧
      (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) ∧
      (istanceRel q ψ x x → q x x = 0) :=
  brondsted_variational_principle_of_exists_pred hq hq_sep hψ_lsc hψ_bdd hψ_comp
    hx₀A hA_max ⟨x₀, hx₀_rel⟩

/-- Sharp characterization of the `≤ 0` upper bound in the generalized Brøndsted variational
principle: for the smallest element `x` of `A`, `ψ x + q x x₀ - ψ x₀ ≤ 0` holds if and only if
`x₀` admits a predecessor in `X` for `istanceRel q ψ`. -/
theorem brondsted_variational_principle_ii_le_zero_iff {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    {A : Set X} {x₀ : X} (hx₀A : x₀ ∈ A) (hA_max : IsMaxChain (istanceRel q ψ) A)
    {x : X} (hx : IsSmallestIn (istanceRel q ψ) A x) :
    ψ x + q x x₀ - ψ x₀ ≤ 0 ↔ ∃ y : X, istanceRel q ψ y x₀ := by
  constructor
  · intro hle
    exact ⟨x, (istanceRel_iff q ψ x x₀).mpr hle⟩
  · intro hx₀_pred
    obtain ⟨x', -, huniq, -, ⟨-, hle⟩, -, -⟩ :=
      brondsted_variational_principle_of_exists_pred hq hq_sep hψ_lsc hψ_bdd hψ_comp
        hx₀A hA_max hx₀_pred
    rwa [huniq x hx]

/-- Entourage-neighborhood formulation of Brøndsted's variational principle (Theorem 7 of
`arXiv:2104.08176`). -/
theorem brondsted_variational_principle_entourage {X : Type*} [UniformSpace X]
    {q : X → X → ℝ}
    (hq_nonneg : ∀ x y : X, 0 ≤ q x y)
    (hq_tri : ∀ x y z : X, q z x ≤ q z y + q y x)
    (hq_eq : ∀ x y : X, q x y = 0 → x = y)
    (hq_unif : ∀ U ∈ 𝓤 X, ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, q x y < δ → (x, y) ∈ U)
    (hq_lsc : ∀ x : X, LowerSemicontinuous (fun z : X ↦ q z x))
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    (x₀ : X) :
    ∃ x : X, ψ x + q x x₀ - ψ x₀ ≤ q x₀ x₀ ∧
      ∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x := by
  have hq : IsIstance q := by
    refine (isIstance_iff q).mpr ⟨hq_nonneg, hq_tri, hq_lsc, fun u hu ↦ ?_⟩
    rw [cauchySeq_iff]
    intro U hU
    obtain ⟨(V : SetRel X X), hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
    obtain ⟨δ, hδ, hqV⟩ := hq_unif V hV
    obtain ⟨n₀, hn₀⟩ := (isQCauchySeq_iff q u).mp hu δ hδ
    refine ⟨n₀ + 1, fun m hm n hn ↦ ?_⟩
    have hV_mn : (u m, u n) ∈ V := by
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact SetRel.symm V (hqV (u n) (u m) (hn₀ m n (by omega) hlt))
      · exact refl_mem_uniformity hV
      · exact hqV (u m) (u n) (hn₀ n m (by omega) hgt)
    exact hVU ⟨u m, refl_mem_uniformity hV, hV_mn⟩
  obtain ⟨A, hx₀A, hA_max⟩ := exists_isMaxChain_mem (istanceRel q ψ) x₀
  obtain ⟨x, -, -, -, ⟨-, hle⟩, hstrict, -⟩ :=
    brondsted_variational_principle hq (Or.inl hq_eq) hψ_lsc hψ_bdd hψ_comp hx₀A hA_max
  exact ⟨x, hle, hstrict⟩

end VariationalPrinciples

end Papers.arxiv_2104_08176
