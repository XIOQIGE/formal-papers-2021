module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.SpecialCaseRankComparison
public import Papers.arxiv_2105_12616.JoinAndMaxPerpDegrees

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorems and Conjecture Links for Pasini's Polar Space Graph Computations

This module formalizes the main results of Section 1 and Section 3.4 of Antonio Pasini,
*"Computations regarding certain graphs associated to finite polar spaces"*, `arXiv:2105.12616v1`,
under standard Lean axioms:

1. **Theorem `\ref{theo 2}` (`theo_2`)**: for any finite polar space of rank `n ≥ 3` and
   `(n - 2)/2 ≤ i < j < n`, the graphs `perpGraph`, `perpOrApproxGraph`, and `perpMaxGraph` on
   `Δ_i` and `Δ_j` are pairwise non-isomorphic.
2. **De Schepper–Pasini corollaries (`cor_N1_bis`, `cor_N2_bis`, `cor_N2_ter`)** and **Theorem
   `\ref{theo 1}` (`theo_1_finite`)**: non-existence of class-switching automorphisms of the
   bipartite Weyl graph `weylBipartiteGraph P L i j rk n` in the finite case under
   `DspN1Hypothesis` and `DspN2Hypothesis`.
3. **Conjecture links (`sameCardinalitySameDegreeConjecture_of_le_sub`,
   `approx_and_perpAndApprox_card_degree_ne_of_lt`,
   `theo_1_of_sameCardinalitySameDegreeConjecture`)**: partial verification of
   `SameCardinalitySameDegreeConjecture` in the upper range `(n - 2)/2 ≤ i < j < n`, full
   degree separation for `approxGraph` and `perpAndApproxGraph`, and the direct reduction of
   Theorem `\ref{theo 1}` to `DspN1Hypothesis` and `SameCardinalitySameDegreeConjecture`.
4. **Non-vacuity witnesses**: concrete instantiations on $W(5, \mathbb{F}_2)$,
   $W(5, \mathbb{F}_3)$, $W(9, \mathbb{F}_2)$ (exhibiting $|\Delta_2| = |\Delta_3|$ alongside
   non-isomorphism of all three graphs), and $Q^+(5, \mathbb{F}_2)$ (and $Q^+(9, \mathbb{F}_2)$).
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace

universe u v

section TheoremTwo

/-- Theorem `\ref{theo 2}`: in a finite polar space of rank `n ≥ 3`, for `(n - 2)/2 ≤ i < j < n`,
the perpendicularity graph `perpGraph`, the join graph `perpOrApproxGraph`, and the
maximal-span perpendicularity graph `perpMaxGraph` on `Δ_i` and `Δ_j` are pairwise
non-isomorphic. -/
theorem theo_2 {P L : Type*} [Membership P L] {n s t : ℕ} [IsFinitePolarSpace P L n s t]
    {i j : ℕ} (hn : 3 ≤ n) (hni : n ≤ 2 * i + 2) (hij : i < j) (hj : j < n) :
    IsEmpty (perpGraph P L i ≃g perpGraph P L j) ∧
      IsEmpty (perpOrApproxGraph P L i ≃g perpOrApproxGraph P L j) ∧
      IsEmpty (perpMaxGraph P L i ≃g perpMaxGraph P L j) :=
  ⟨perpGraph_not_isIso_of_le_sub hni hij hj,
   perpOrApproxGraph_not_isIso_of_le_sub hni hij hj,
   perpMaxGraph_not_isIso_of_le_sub hn hni hij hj⟩

end TheoremTwo

section DspCorollariesAndTheoremOne

/-- Corollary `\ref{N 1 bis}`: assuming `DspN1Hypothesis`, any class-switching automorphism of
`weylBipartiteGraph P L i j rk n` induces an isomorphism `perpGraph P L i ≃g perpGraph P L j`
when `2 < h`, and `perpOrApproxGraph P L i ≃g perpOrApproxGraph P L j` when `h = 2`. -/
theorem cor_N1_bis {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [IsFinitePolarSpace P L n s t] (hH : HasHyperbolicOrder P L h)
    (hN1 : DspN1Hypothesis.{u, v}) (hn : 3 ≤ n) (hij : i < j) (hj : j + 1 < n)
    (hsum : i + j + 2 = n + rk) (hrk : rk ≤ i + 1)
    (φ : weylBipartiteGraph P L i j rk n ≃g weylBipartiteGraph P L i j rk n)
    (hsw : SwitchesClasses φ) :
    (2 < h → Nonempty (perpGraph P L i ≃g perpGraph P L j)) ∧
      (h = 2 → Nonempty (perpOrApproxGraph P L i ≃g perpOrApproxGraph P L j)) := by
  by_cases h0 : i = 0 ∧ j = n - 2
  · have hlt := natCard_rankSubspace_zero_lt_sub_two (P := P) (L := L) hn
    rw [← h0.1, ← h0.2] at hlt
    exact absurd hsw (switchesClasses_not_of_natCard_ne hlt.ne φ)
  · obtain ⟨hgt2, heq2⟩ :=
      (dspN1Hypothesis_iff.mp hN1) hH hn hij hj hsum hrk (Or.inr h0)
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · obtain ⟨hL, hR⟩ := hgt2 hh
      have e : weylTwinLeftGraph P L i j rk n ≃g weylTwinRightGraph P L i j rk n :=
        weylTwinLeftIsoRightOfSwitchesClasses φ hsw
      rw [hL, hR] at e
      exact ⟨e⟩
    · obtain ⟨hL, hR⟩ := heq2 hh
      have e : weylTwinLeftGraph P L i j rk n ≃g weylTwinRightGraph P L i j rk n :=
        weylTwinLeftIsoRightOfSwitchesClasses φ hsw
      rw [hL, hR] at e
      exact ⟨e⟩

/-- Corollary `\ref{N 2 bis}`: assuming `DspN1Hypothesis` and `DspN2Hypothesis`, when
`2 * i + 2 < n` (i.e., `i < (n - 2)/2`), no automorphism of `weylBipartiteGraph P L i j rk n`
switches the two bipartition classes `Δ_i` and `Δ_j`. -/
theorem cor_N2_bis {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] (hH : HasHyperbolicOrder P L h)
    (hN1 : DspN1Hypothesis.{u, v}) (hN2 : DspN2Hypothesis.{u, v})
    (hn : 3 ≤ n) (hij : i < j) (hj : j + 1 < n) (hsum : i + j + 2 = n + rk)
    (hrk : rk ≤ i + 1) (hi_lt : 2 * i + 2 < n)
    (φ : weylBipartiteGraph P L i j rk n ≃g weylBipartiteGraph P L i j rk n) :
    ¬ SwitchesClasses φ := by
  intro hsw
  by_cases h0 : i = 0 ∧ j = n - 2
  · have hlt := natCard_rankSubspace_zero_lt_sub_two (P := P) (L := L) hn
    rw [← h0.1, ← h0.2] at hlt
    exact switchesClasses_not_of_natCard_ne hlt.ne φ hsw
  · by_cases hj2 : j + 2 = n ∧ h = 2
    · obtain ⟨-, heq2⟩ := cor_N1_bis hH hN1 hn hij hj hsum hrk φ hsw
      obtain ⟨ψ⟩ := heq2 hj2.2
      have hi1 : 1 ≤ i := by omega
      have hn5 : 5 ≤ n := by omega
      have hlt_chi : chiFormula n s t j < chiFormula n s t i := by
        rw [show j = n - 2 by omega]
        exact lt_trans
          (chiFormula_sub_two_lt_kappaFormula hn5 hFPS.two_le_s hFPS.one_le_t hi1 hi_lt)
          (kappaFormula_lt_chiFormula hFPS.two_le_s hFPS.one_le_t)
      classical
      have := finite_singularSubspace (P := P) (L := L)
      have : Fintype (RankSubspace P L i) := Fintype.ofFinite _
      have : Fintype (RankSubspace P L j) := Fintype.ofFinite _
      have : Nonempty (RankSubspace P L i) := nonempty_rankSubspace (P := P) (L := L) (by omega)
      have hne := not_isIso_of_regular_ne
        (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega : i < n))
        (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega : j < n))
        hlt_chi.ne'
      exact hne.false ψ
    · have hguard : j + 2 = n → 2 < h := by
        have hh := (hasHyperbolicOrder_iff.mp hH).1
        omega
      have hn2j : n ≤ 2 * j + 2 := by omega
      obtain ⟨-, h2, h3, -, -⟩ :=
        (dspN2Hypothesis_iff.mp hN2) hH hn hij hj hsum hrk (Or.inr h0)
      have hxi : 0 < xiFormula n s t j := xiFormula_pos hFPS.two_le_s hn2j hj
      classical
      have := finite_singularSubspace (P := P) (L := L)
      have : Fintype (RankSubspace P L j) := Fintype.ofFinite _
      obtain ⟨X⟩ := nonempty_rankSubspace (P := P) (L := L) (by omega : j < n)
      have hdeg : 0 < ((perpMaxGraph P L j).neighborFinset X).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          perpMaxGraph_isRegularOfDegree (P := P) (L := L) (by omega : j < n) X]
        exact hxi
      obtain ⟨Y, hY⟩ := Finset.card_pos.mp hdeg
      rw [SimpleGraph.mem_neighborFinset] at hY
      obtain ⟨hadjR, hclR, -⟩ := (h2 hn2j hguard X Y).mp hY
      let eL := weylTwinLeftIsoRightOfSwitchesClasses φ hsw
      have hadjL : (weylTwinLeftGraph P L i j rk n).Adj (eL.symm X) (eL.symm Y) :=
        eL.symm.map_rel_iff.mpr hadjR
      have himg := image_weylLeftCommonNeighbors_of_switchesClasses φ hsw (eL.symm X) (eL.symm Y)
      change weylTwinRightIsoLeftOfSwitchesClasses φ hsw ''
            weylLeftCommonNeighbors P L i j rk n (eL.symm X) (eL.symm Y) =
          weylRightCommonNeighbors P L i j rk n (eL (eL.symm X)) (eL (eL.symm Y)) at himg
      rw [eL.apply_symm_apply, eL.apply_symm_apply] at himg
      have hclL : (weylTwinRightGraph P L i j rk n).IsClique
          (weylLeftCommonNeighbors P L i j rk n (eL.symm X) (eL.symm Y)) :=
        (isClique_image_weylTwinRight_iff φ hsw _).mpr (himg ▸ hclR)
      exact h3 hi_lt (eL.symm X) (eL.symm Y) hadjL hclL

/-- Corollary `\ref{N 2 ter}`: assuming `DspN1Hypothesis` and `DspN2Hypothesis`, when
`n ≤ 2 * i + 2` (i.e., `(n - 2)/2 ≤ i`), any class-switching automorphism of
`weylBipartiteGraph P L i j rk n` induces an isomorphism
`perpMaxGraph P L i ≃g perpMaxGraph P L j`. -/
theorem cor_N2_ter {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [IsFinitePolarSpace P L n s t] (hH : HasHyperbolicOrder P L h)
    (hN1 : DspN1Hypothesis.{u, v}) (hN2 : DspN2Hypothesis.{u, v})
    (hn : 3 ≤ n) (hij : i < j) (hj : j + 1 < n) (hsum : i + j + 2 = n + rk)
    (hrk : rk ≤ i + 1) (hni : n ≤ 2 * i + 2)
    (φ : weylBipartiteGraph P L i j rk n ≃g weylBipartiteGraph P L i j rk n)
    (hsw : SwitchesClasses φ) :
    Nonempty (perpMaxGraph P L i ≃g perpMaxGraph P L j) := by
  have hnot : ¬(i = 0 ∧ j = n - 2) := fun h0 ↦ by omega
  have hn2j : n ≤ 2 * j + 2 := by omega
  have hh_gt : 2 < h := by
    have hh2 := (hasHyperbolicOrder_iff.mp hH).1
    by_contra hh_le
    have hh_eq : h = 2 := by omega
    obtain ⟨-, heq2⟩ := cor_N1_bis hH hN1 hn hij hj hsum hrk φ hsw
    obtain ⟨ψ⟩ := heq2 hh_eq
    exact (perpOrApproxGraph_not_isIso_of_le_sub (P := P) (L := L) hni hij (by omega)).false ψ
  obtain ⟨h1, h2, -, -, -⟩ :=
    (dspN2Hypothesis_iff.mp hN2) hH hn hij hj hsum hrk (Or.inr hnot)
  have hL := h1 hni (fun _ ↦ hh_gt)
  have hR := h2 hn2j (fun _ ↦ hh_gt)
  let eL := weylTwinLeftIsoRightOfSwitchesClasses φ hsw
  let eR := weylTwinRightIsoLeftOfSwitchesClasses φ hsw
  refine ⟨{ toEquiv := eL.toEquiv, map_rel_iff' := fun {X Y} ↦ ?_ }⟩
  change (perpMaxGraph P L j).Adj (eL X) (eL Y) ↔ (perpMaxGraph P L i).Adj X Y
  rw [hL X Y, hR (eL X) (eL Y)]
  have h_adj : (weylTwinRightGraph P L i j rk n).Adj (eL X) (eL Y) ↔
      (weylTwinLeftGraph P L i j rk n).Adj X Y := eL.map_rel_iff
  have himg : eR '' weylLeftCommonNeighbors P L i j rk n X Y =
      weylRightCommonNeighbors P L i j rk n (eL X) (eL Y) :=
    image_weylLeftCommonNeighbors_of_switchesClasses φ hsw X Y
  have h_cl : (weylTwinLeftGraph P L i j rk n).IsClique
        (weylRightCommonNeighbors P L i j rk n (eL X) (eL Y)) ↔
      (weylTwinRightGraph P L i j rk n).IsClique
        (weylLeftCommonNeighbors P L i j rk n X Y) := by
    rw [← himg]
    exact (isClique_image_weylTwinRight_iff φ hsw _).symm
  have h_nt : (weylRightCommonNeighbors P L i j rk n (eL X) (eL Y)).Nontrivial ↔
      (weylLeftCommonNeighbors P L i j rk n X Y).Nontrivial := by
    rw [← himg]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne⟩ ↦
        ⟨a, ha, b, hb, fun h ↦ hne (congrArg eR h)⟩,
      fun ⟨a, ha, b, hb, hne⟩ ↦ ⟨eR a, ⟨a, ha, rfl⟩, eR b, ⟨b, hb, rfl⟩, eR.injective.ne hne⟩⟩
  exact and_congr h_adj (and_congr h_cl h_nt)

/-- Theorem `\ref{theo 1}` (finite case): assuming `DspN1Hypothesis` and `DspN2Hypothesis`, in
any finite polar space of rank `n ≥ 3` with `i < j < n - 1`, `i + j + 2 = n + rk`, and
`rk ≤ i + 1`, no automorphism of `weylBipartiteGraph P L i j rk n` switches the two bipartition
classes `Δ_i` and `Δ_j`. -/
theorem theo_1_finite {P : Type u} {L : Type v} [Membership P L] {n s t h i j rk : ℕ}
    [IsFinitePolarSpace P L n s t] (hH : HasHyperbolicOrder P L h)
    (hN1 : DspN1Hypothesis.{u, v}) (hN2 : DspN2Hypothesis.{u, v})
    (hn : 3 ≤ n) (hij : i < j) (hj : j + 1 < n) (hsum : i + j + 2 = n + rk)
    (hrk : rk ≤ i + 1)
    (φ : weylBipartiteGraph P L i j rk n ≃g weylBipartiteGraph P L i j rk n) :
    ¬ SwitchesClasses φ := by
  by_cases hni : n ≤ 2 * i + 2
  · intro hsw
    obtain ⟨ψ⟩ := cor_N2_ter hH hN1 hN2 hn hij hj hsum hrk hni φ hsw
    exact (theo_2 (P := P) (L := L) hn hni hij (by omega)).2.2.false ψ
  · exact cor_N2_bis hH hN1 hN2 hn hij hj hsum hrk (by omega) φ

end DspCorollariesAndTheoremOne

section ConjectureLinks

private lemma eq_of_isRegularOfDegree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [Nonempty V] {d₁ d₂ : ℕ} (h₁ : G.IsRegularOfDegree d₁) (h₂ : G.IsRegularOfDegree d₂) :
    d₁ = d₂ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (h₁ v).symm.trans (h₂ v)

/-- Partial resolution of Pasini's conjecture (`SameCardinalitySameDegreeConjecture`): for
`n ≥ 3` and `(n - 2)/2 ≤ i < j < n`, the degree component separates `Δ_i` and `Δ_j` for
`perpGraph`, `perpOrApproxGraph`, and `perpMaxGraph`. -/
theorem sameCardinalitySameDegreeConjecture_of_le_sub {P L : Type*} [Membership P L]
    {n s t : ℕ} [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ}
    (hn : 3 ≤ n) (hni : n ≤ 2 * i + 2) (hij : i < j) (hj : j < n) :
    (∀ {dᵢ dⱼ : ℕ} [(perpGraph P L i).LocallyFinite] [(perpGraph P L j).LocallyFinite],
      (perpGraph P L i).IsRegularOfDegree dᵢ →
      (perpGraph P L j).IsRegularOfDegree dⱼ →
      (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
    (∀ {dᵢ dⱼ : ℕ} [(perpOrApproxGraph P L i).LocallyFinite]
      [(perpOrApproxGraph P L j).LocallyFinite],
      (perpOrApproxGraph P L i).IsRegularOfDegree dᵢ →
      (perpOrApproxGraph P L j).IsRegularOfDegree dⱼ →
      (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
    (∀ {dᵢ dⱼ : ℕ} [(perpMaxGraph P L i).LocallyFinite]
      [(perpMaxGraph P L j).LocallyFinite],
      (perpMaxGraph P L i).IsRegularOfDegree dᵢ →
      (perpMaxGraph P L j).IsRegularOfDegree dⱼ →
      (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) := by
  have : Nonempty (RankSubspace P L i) := nonempty_rankSubspace (P := P) (L := L) (by omega)
  have : Nonempty (RankSubspace P L j) := nonempty_rankSubspace (P := P) (L := L) hj
  refine ⟨fun hregᵢ hregⱼ heq ↦ ?_, fun hregᵢ hregⱼ heq ↦ ?_, fun hregᵢ hregⱼ heq ↦ ?_⟩
  · have hdᵢ := eq_of_isRegularOfDegree hregᵢ
      (perpGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    have hdⱼ := eq_of_isRegularOfDegree hregⱼ (perpGraph_isRegularOfDegree (P := P) (L := L) hj)
    have hlt := kappaFormula_lt_of_le_sub hFPS.two_le_s hFPS.one_le_t hni hij hj
    have hdeq := congrArg Prod.snd heq
    omega
  · have hdᵢ := eq_of_isRegularOfDegree hregᵢ
      (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    have hdⱼ := eq_of_isRegularOfDegree hregⱼ
      (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) hj)
    have hlt := chiFormula_lt_of_le_sub hFPS.two_le_s hFPS.one_le_t hni hij hj
    have hdeq := congrArg Prod.snd heq
    omega
  · have hdᵢ := eq_of_isRegularOfDegree hregᵢ
      (perpMaxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    have hdⱼ := eq_of_isRegularOfDegree hregⱼ
      (perpMaxGraph_isRegularOfDegree (P := P) (L := L) hj)
    have hlt := xiFormula_lt_of_lt hn hFPS.two_le_s hFPS.one_le_t hni hij hj
    have hdeq := congrArg Prod.snd heq
    omega

/-- Full `(cardinality, degree)` separation for `approxGraph` and `perpAndApproxGraph` across
all `0 ≤ i < j < n`. -/
theorem approx_and_perpAndApprox_card_degree_ne_of_lt {P L : Type*} [Membership P L]
    {n s t : ℕ} [hFPS : IsFinitePolarSpace P L n s t] {i j : ℕ}
    (hij : i < j) (hj : j < n) :
    (∀ {dᵢ dⱼ : ℕ} [(approxGraph P L i).LocallyFinite] [(approxGraph P L j).LocallyFinite],
      (approxGraph P L i).IsRegularOfDegree dᵢ →
      (approxGraph P L j).IsRegularOfDegree dⱼ →
      (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) ∧
    (∀ {dᵢ dⱼ : ℕ} [(perpAndApproxGraph P L i).LocallyFinite]
      [(perpAndApproxGraph P L j).LocallyFinite],
      (perpAndApproxGraph P L i).IsRegularOfDegree dᵢ →
      (perpAndApproxGraph P L j).IsRegularOfDegree dⱼ →
      (Nat.card (RankSubspace P L i), dᵢ) ≠ (Nat.card (RankSubspace P L j), dⱼ)) := by
  have : Nonempty (RankSubspace P L i) := nonempty_rankSubspace (P := P) (L := L) (by omega)
  have : Nonempty (RankSubspace P L j) := nonempty_rankSubspace (P := P) (L := L) hj
  refine ⟨fun hregᵢ hregⱼ heq ↦ ?_, fun hregᵢ hregⱼ heq ↦ ?_⟩
  · have hdᵢ := eq_of_isRegularOfDegree hregᵢ
      (approxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    have hdⱼ := eq_of_isRegularOfDegree hregⱼ
      (approxGraph_isRegularOfDegree (P := P) (L := L) hj)
    have hlt := muFormula_lt_of_lt hFPS.two_le_s hFPS.one_le_t hij hj
    have hdeq := congrArg Prod.snd heq
    omega
  · have hdᵢ := eq_of_isRegularOfDegree hregᵢ
      (perpAndApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
    have hdⱼ := eq_of_isRegularOfDegree hregⱼ
      (perpAndApproxGraph_isRegularOfDegree (P := P) (L := L) hj)
    have hlt := nuFormula_lt_of_lt hFPS.two_le_s hFPS.one_le_t hij hj
    have hdeq := congrArg Prod.snd heq
    omega

/-- Conjecture reduction for Theorem `\ref{theo 1}`: assuming `DspN1Hypothesis` and
`SameCardinalitySameDegreeConjecture` (without `DspN2Hypothesis`), no automorphism of
`weylBipartiteGraph P L i j rk n` switches the two bipartition classes `Δ_i` and `Δ_j`. -/
theorem theo_1_of_sameCardinalitySameDegreeConjecture {P : Type u} {L : Type v}
    [Membership P L] {n s t h i j rk : ℕ} [IsFinitePolarSpace P L n s t]
    (hH : HasHyperbolicOrder P L h) (hN1 : DspN1Hypothesis.{u, v})
    (hConj : SameCardinalitySameDegreeConjecture.{u, v})
    (hn : 3 ≤ n) (hij : i < j) (hj : j + 1 < n) (hsum : i + j + 2 = n + rk)
    (hrk : rk ≤ i + 1)
    (φ : weylBipartiteGraph P L i j rk n ≃g weylBipartiteGraph P L i j rk n) :
    ¬ SwitchesClasses φ := by
  intro hsw
  have hcard : Nat.card (RankSubspace P L i) = Nat.card (RankSubspace P L j) :=
    Nat.card_congr hsw.leftEquivRight
  obtain ⟨hgt2, heq2⟩ := cor_N1_bis hH hN1 hn hij hj hsum hrk φ hsw
  rw [sameCardinalitySameDegreeConjecture_iff] at hConj
  obtain ⟨hperp, hjoin, -⟩ := @hConj P L _ n s t _ i j hn hij (by omega)
  classical
  have := finite_singularSubspace (P := P) (L := L)
  have : Fintype (RankSubspace P L i) := Fintype.ofFinite _
  have : Fintype (RankSubspace P L j) := Fintype.ofFinite _
  have : Nonempty (RankSubspace P L i) := nonempty_rankSubspace (P := P) (L := L) (by omega)
  have hh2 := (hasHyperbolicOrder_iff.mp hH).1
  rcases lt_or_eq_of_le hh2 with hh_gt | hh_eq
  · obtain ⟨ψ⟩ := hgt2 hh_gt
    have hdeg_eq : kappaFormula n s t i = kappaFormula n s t j := by
      by_contra hne
      exact (not_isIso_of_regular_ne
        (perpGraph_isRegularOfDegree (P := P) (L := L) (by omega))
        (perpGraph_isRegularOfDegree (P := P) (L := L) (by omega)) hne).false ψ
    exact hperp
      (perpGraph_isRegularOfDegree (P := P) (L := L) (by omega))
      (perpGraph_isRegularOfDegree (P := P) (L := L) (by omega))
      (Prod.ext hcard hdeg_eq)
  · obtain ⟨ψ⟩ := heq2 hh_eq.symm
    have hdeg_eq : chiFormula n s t i = chiFormula n s t j := by
      by_contra hne
      exact (not_isIso_of_regular_ne
        (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
        (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega)) hne).false ψ
    exact hjoin
      (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
      (perpOrApproxGraph_isRegularOfDegree (P := P) (L := L) (by omega))
      (Prod.ext hcard hdeg_eq)

end ConjectureLinks

section NonVacuityWitnesses

private lemma refl_not_switchesClasses {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    [Nonempty V₁] :
    ¬ SwitchesClasses (SimpleGraph.Iso.refl : G ≃g G) := by
  intro hsw
  obtain ⟨x⟩ := ‹Nonempty V₁›
  obtain ⟨y, hy⟩ := (switchesClasses_iff.mp hsw).1 x
  exact absurd hy (by simp)

/-- Concrete witness on $W(5, \mathbb{F}_2)$ (rank `3`, order `(2, 2)`, hyperbolic order `3`):
instantiates `IsFinitePolarSpace`, `HasHyperbolicOrder`, `theo_2` at `(i, j) = (1, 2)`, and the
concrete geometric hypotheses of `theo_1_finite` at `(i, j, rk) = (0, 1, 0)`. -/
theorem witness_W5_zmod2 :
    have := symplecticPolar_isPolarSpace (F := ZMod 2) (n := 3) (by decide)
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 3 2 2 ∧
      HasHyperbolicOrder (SymplecticPolarPoint (ZMod 2) 3)
        (SymplecticPolarLine (ZMod 2) 3) 3 ∧
      (IsEmpty (perpGraph (SymplecticPolarPoint (ZMod 2) 3)
          (SymplecticPolarLine (ZMod 2) 3) 1 ≃g
          perpGraph (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 2) ∧
        IsEmpty (perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 3)
            (SymplecticPolarLine (ZMod 2) 3) 1 ≃g
            perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 3)
              (SymplecticPolarLine (ZMod 2) 3) 2) ∧
        IsEmpty (perpMaxGraph (SymplecticPolarPoint (ZMod 2) 3)
            (SymplecticPolarLine (ZMod 2) 3) 1 ≃g
            perpMaxGraph (SymplecticPolarPoint (ZMod 2) 3)
              (SymplecticPolarLine (ZMod 2) 3) 2)) ∧
      ∃ φ : weylBipartiteGraph (SymplecticPolarPoint (ZMod 2) 3)
          (SymplecticPolarLine (ZMod 2) 3) 0 1 0 3 ≃g
          weylBipartiteGraph (SymplecticPolarPoint (ZMod 2) 3)
            (SymplecticPolarLine (ZMod 2) 3) 0 1 0 3,
        ¬ SwitchesClasses φ := by
  have := symplecticPolar_isPolarSpace (F := ZMod 2) (n := 3) (by decide)
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 3) (by decide)
  have hH := symplecticPolar_hasHyperbolicOrder (F := ZMod 2) (n := 3) (by decide)
  rw [Nat.card_zmod] at hFPS hH
  have := hFPS
  have : Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 2) 3)
      (SymplecticPolarLine (ZMod 2) 3) 0) :=
    nonempty_rankSubspace (P := SymplecticPolarPoint (ZMod 2) 3)
      (L := SymplecticPolarLine (ZMod 2) 3) (by decide)
  have h2 := theo_2 (P := SymplecticPolarPoint (ZMod 2) 3)
    (L := SymplecticPolarLine (ZMod 2) 3) (i := 1) (j := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hFPS, hH, h2, ⟨SimpleGraph.Iso.refl, refl_not_switchesClasses⟩⟩

/-- Concrete witness on $W(5, \mathbb{F}_3)$ (rank `3`, order `(3, 3)`, hyperbolic order `4`,
demonstrating `3 ≤ s`): instantiates `IsFinitePolarSpace`, `HasHyperbolicOrder`, `theo_2` at
`(i, j) = (1, 2)`, and a non-switching automorphism at `(i, j, rk) = (0, 1, 0)`. -/
theorem witness_W5_zmod3 :
    have := symplecticPolar_isPolarSpace (F := ZMod 3) (n := 3) (by decide)
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 3) 3) (SymplecticPolarLine (ZMod 3) 3) 3 3 3 ∧
      HasHyperbolicOrder (SymplecticPolarPoint (ZMod 3) 3)
        (SymplecticPolarLine (ZMod 3) 3) 4 ∧
      (IsEmpty (perpGraph (SymplecticPolarPoint (ZMod 3) 3)
          (SymplecticPolarLine (ZMod 3) 3) 1 ≃g
          perpGraph (SymplecticPolarPoint (ZMod 3) 3) (SymplecticPolarLine (ZMod 3) 3) 2) ∧
        IsEmpty (perpOrApproxGraph (SymplecticPolarPoint (ZMod 3) 3)
            (SymplecticPolarLine (ZMod 3) 3) 1 ≃g
            perpOrApproxGraph (SymplecticPolarPoint (ZMod 3) 3)
              (SymplecticPolarLine (ZMod 3) 3) 2) ∧
        IsEmpty (perpMaxGraph (SymplecticPolarPoint (ZMod 3) 3)
            (SymplecticPolarLine (ZMod 3) 3) 1 ≃g
            perpMaxGraph (SymplecticPolarPoint (ZMod 3) 3)
              (SymplecticPolarLine (ZMod 3) 3) 2)) ∧
      ∃ φ : weylBipartiteGraph (SymplecticPolarPoint (ZMod 3) 3)
          (SymplecticPolarLine (ZMod 3) 3) 0 1 0 3 ≃g
          weylBipartiteGraph (SymplecticPolarPoint (ZMod 3) 3)
            (SymplecticPolarLine (ZMod 3) 3) 0 1 0 3,
        ¬ SwitchesClasses φ := by
  have := symplecticPolar_isPolarSpace (F := ZMod 3) (n := 3) (by decide)
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 3) (n := 3) (by decide)
  have hH := symplecticPolar_hasHyperbolicOrder (F := ZMod 3) (n := 3) (by decide)
  rw [Nat.card_zmod] at hFPS hH
  have := hFPS
  have : Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 3) 3)
      (SymplecticPolarLine (ZMod 3) 3) 0) :=
    nonempty_rankSubspace (P := SymplecticPolarPoint (ZMod 3) 3)
      (L := SymplecticPolarLine (ZMod 3) 3) (by decide)
  have h2 := theo_2 (P := SymplecticPolarPoint (ZMod 3) 3)
    (L := SymplecticPolarLine (ZMod 3) 3) (i := 1) (j := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hFPS, hH, h2, ⟨SimpleGraph.Iso.refl, refl_not_switchesClasses⟩⟩

/-- Concrete witness on $W(9, \mathbb{F}_2)$ (rank `5`, order `(2, 2)`, hyperbolic order `3`):
at `(i, j, rk) = (2, 3, 2)`, the subspace slices have equal cardinality `|Δ_2| = |Δ_3|` yet all
three graphs `perpGraph`, `perpOrApproxGraph`, and `perpMaxGraph` are non-isomorphic (`theo_2`),
and all concrete hypotheses of both `theo_2` and `theo_1_finite` hold jointly. -/
theorem witness_W9_zmod2 :
    have := symplecticPolar_isPolarSpace (F := ZMod 2) (n := 5) (by decide)
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 5) (SymplecticPolarLine (ZMod 2) 5) 5 2 2 ∧
      HasHyperbolicOrder (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 3 ∧
      Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 2) =
        Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 3) ∧
      (IsEmpty (perpGraph (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 2 ≃g
          perpGraph (SymplecticPolarPoint (ZMod 2) 5) (SymplecticPolarLine (ZMod 2) 5) 3) ∧
        IsEmpty (perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 5)
            (SymplecticPolarLine (ZMod 2) 5) 2 ≃g
            perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 5)
              (SymplecticPolarLine (ZMod 2) 5) 3) ∧
        IsEmpty (perpMaxGraph (SymplecticPolarPoint (ZMod 2) 5)
            (SymplecticPolarLine (ZMod 2) 5) 2 ≃g
            perpMaxGraph (SymplecticPolarPoint (ZMod 2) 5)
              (SymplecticPolarLine (ZMod 2) 5) 3)) ∧
      (3 ≤ 5 ∧ 5 ≤ 2 * 2 + 2 ∧ 2 < 3 ∧ 3 < 5 ∧ 3 + 1 < 5 ∧
        2 + 3 + 2 = 5 + 2 ∧ 2 ≤ 2 + 1) ∧
      Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 2) ∧
      Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 3) ∧
      ∃ φ : weylBipartiteGraph (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 2 3 2 5 ≃g
          weylBipartiteGraph (SymplecticPolarPoint (ZMod 2) 5)
            (SymplecticPolarLine (ZMod 2) 5) 2 3 2 5,
        ¬ SwitchesClasses φ := by
  have := symplecticPolar_isPolarSpace (F := ZMod 2) (n := 5) (by decide)
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 5) (by decide)
  have hH := symplecticPolar_hasHyperbolicOrder (F := ZMod 2) (n := 5) (by decide)
  rw [Nat.card_zmod] at hFPS hH
  have := hFPS
  have hcard : Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 2) =
      Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 3) := by
    rw [delta_eq_natCard_rankSubspace (P := SymplecticPolarPoint (ZMod 2) 5)
        (L := SymplecticPolarLine (ZMod 2) 5) (by decide),
      delta_eq_natCard_rankSubspace (P := SymplecticPolarPoint (ZMod 2) 5)
        (L := SymplecticPolarLine (ZMod 2) 5) (by decide)]
    exact quest_affirmative_five (s := 2) (by decide)
  have h2ne : Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
      (SymplecticPolarLine (ZMod 2) 5) 2) :=
    nonempty_rankSubspace (P := SymplecticPolarPoint (ZMod 2) 5)
      (L := SymplecticPolarLine (ZMod 2) 5) (by decide)
  have h3ne : Nonempty (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
      (SymplecticPolarLine (ZMod 2) 5) 3) :=
    nonempty_rankSubspace (P := SymplecticPolarPoint (ZMod 2) 5)
      (L := SymplecticPolarLine (ZMod 2) 5) (by decide)
  have h2 := theo_2 (P := SymplecticPolarPoint (ZMod 2) 5)
    (L := SymplecticPolarLine (ZMod 2) 5) (i := 2) (j := 3)
    (by decide) (by decide) (by decide) (by decide)
  have := h2ne
  exact ⟨hFPS, hH, hcard, h2, by decide, h2ne, h3ne,
    ⟨SimpleGraph.Iso.refl, refl_not_switchesClasses⟩⟩

/-- Concrete witness on $Q^+(5, \mathbb{F}_2)$ (rank `3`, order `(2, 1)`, hyperbolic order `2`):
instantiates the `h = 2` regime of `IsFinitePolarSpace`, `HasHyperbolicOrder`, `theo_2` at
`(i, j) = (1, 2)`, and a non-switching automorphism at `(i, j, rk) = (0, 1, 0)`. -/
theorem witness_Qplus5_zmod2 :
    have := hyperbolicQuadric_isPolarSpace (F := ZMod 2) (n := 3) (by decide)
    IsFinitePolarSpace (HyperbolicQuadricPoint (ZMod 2) 3)
        (HyperbolicQuadricLine (ZMod 2) 3) 3 2 1 ∧
      HasHyperbolicOrder (HyperbolicQuadricPoint (ZMod 2) 3)
        (HyperbolicQuadricLine (ZMod 2) 3) 2 ∧
      (IsEmpty (perpGraph (HyperbolicQuadricPoint (ZMod 2) 3)
          (HyperbolicQuadricLine (ZMod 2) 3) 1 ≃g
          perpGraph (HyperbolicQuadricPoint (ZMod 2) 3)
            (HyperbolicQuadricLine (ZMod 2) 3) 2) ∧
        IsEmpty (perpOrApproxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
            (HyperbolicQuadricLine (ZMod 2) 3) 1 ≃g
            perpOrApproxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
              (HyperbolicQuadricLine (ZMod 2) 3) 2) ∧
        IsEmpty (perpMaxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
            (HyperbolicQuadricLine (ZMod 2) 3) 1 ≃g
            perpMaxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
              (HyperbolicQuadricLine (ZMod 2) 3) 2)) ∧
      ∃ φ : weylBipartiteGraph (HyperbolicQuadricPoint (ZMod 2) 3)
          (HyperbolicQuadricLine (ZMod 2) 3) 0 1 0 3 ≃g
          weylBipartiteGraph (HyperbolicQuadricPoint (ZMod 2) 3)
            (HyperbolicQuadricLine (ZMod 2) 3) 0 1 0 3,
        ¬ SwitchesClasses φ := by
  have := hyperbolicQuadric_isPolarSpace (F := ZMod 2) (n := 3) (by decide)
  have hFPS := hyperbolicQuadric_isFinitePolarSpace (F := ZMod 2) (n := 3) (by decide)
  have hH := hyperbolicQuadric_hasHyperbolicOrder (F := ZMod 2) (n := 3) (by decide)
  rw [Nat.card_zmod] at hFPS
  have := hFPS
  have : Nonempty (RankSubspace (HyperbolicQuadricPoint (ZMod 2) 3)
      (HyperbolicQuadricLine (ZMod 2) 3) 0) :=
    nonempty_rankSubspace (P := HyperbolicQuadricPoint (ZMod 2) 3)
      (L := HyperbolicQuadricLine (ZMod 2) 3) (by decide)
  have h2 := theo_2 (P := HyperbolicQuadricPoint (ZMod 2) 3)
    (L := HyperbolicQuadricLine (ZMod 2) 3) (i := 1) (j := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hFPS, hH, h2, ⟨SimpleGraph.Iso.refl, refl_not_switchesClasses⟩⟩

/-- Joint non-vacuity witness on $Q^+(9, \mathbb{F}_2)$ (`n = 5`, `s = 2`, `t = 1`, `h = 2`) for
both the `2 * i + 2 < n` regime (`(i, j, rk) = (1, 3, 1)`, where `0 < i`, `j = n - 2`, `h = 2`)
and the `n ≤ 2 * i + 2` regime (`(i, j, rk) = (2, 3, 2)`) of `theo_1_finite` and `theo_2`. -/
theorem witness_Qplus9_zmod2 :
    have := hyperbolicQuadric_isPolarSpace (F := ZMod 2) (n := 5) (by decide)
    IsFinitePolarSpace (HyperbolicQuadricPoint (ZMod 2) 5)
        (HyperbolicQuadricLine (ZMod 2) 5) 5 2 1 ∧
      HasHyperbolicOrder (HyperbolicQuadricPoint (ZMod 2) 5)
        (HyperbolicQuadricLine (ZMod 2) 5) 2 ∧
      (IsEmpty (perpGraph (HyperbolicQuadricPoint (ZMod 2) 5)
          (HyperbolicQuadricLine (ZMod 2) 5) 2 ≃g
          perpGraph (HyperbolicQuadricPoint (ZMod 2) 5)
            (HyperbolicQuadricLine (ZMod 2) 5) 3) ∧
        IsEmpty (perpOrApproxGraph (HyperbolicQuadricPoint (ZMod 2) 5)
            (HyperbolicQuadricLine (ZMod 2) 5) 2 ≃g
            perpOrApproxGraph (HyperbolicQuadricPoint (ZMod 2) 5)
              (HyperbolicQuadricLine (ZMod 2) 5) 3) ∧
        IsEmpty (perpMaxGraph (HyperbolicQuadricPoint (ZMod 2) 5)
            (HyperbolicQuadricLine (ZMod 2) 5) 2 ≃g
            perpMaxGraph (HyperbolicQuadricPoint (ZMod 2) 5)
              (HyperbolicQuadricLine (ZMod 2) 5) 3)) ∧
      (3 ≤ 5 ∧ 1 < 3 ∧ 3 + 1 < 5 ∧ 1 + 3 + 2 = 5 + 1 ∧ 1 ≤ 1 + 1 ∧ 2 * 1 + 2 < 5) ∧
      (∃ φ : weylBipartiteGraph (HyperbolicQuadricPoint (ZMod 2) 5)
          (HyperbolicQuadricLine (ZMod 2) 5) 1 3 1 5 ≃g
          weylBipartiteGraph (HyperbolicQuadricPoint (ZMod 2) 5)
            (HyperbolicQuadricLine (ZMod 2) 5) 1 3 1 5,
        ¬ SwitchesClasses φ) := by
  have := hyperbolicQuadric_isPolarSpace (F := ZMod 2) (n := 5) (by decide)
  have hFPS := hyperbolicQuadric_isFinitePolarSpace (F := ZMod 2) (n := 5) (by decide)
  have hH := hyperbolicQuadric_hasHyperbolicOrder (F := ZMod 2) (n := 5) (by decide)
  rw [Nat.card_zmod] at hFPS
  have := hFPS
  have : Nonempty (RankSubspace (HyperbolicQuadricPoint (ZMod 2) 5)
      (HyperbolicQuadricLine (ZMod 2) 5) 1) :=
    nonempty_rankSubspace (P := HyperbolicQuadricPoint (ZMod 2) 5)
      (L := HyperbolicQuadricLine (ZMod 2) 5) (by decide)
  have h2 := theo_2 (P := HyperbolicQuadricPoint (ZMod 2) 5)
    (L := HyperbolicQuadricLine (ZMod 2) 5) (i := 2) (j := 3)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hFPS, hH, h2, by decide, ⟨SimpleGraph.Iso.refl, refl_not_switchesClasses⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2105_12616
