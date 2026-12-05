module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2111_05748.Structure

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Domination Numbers of Subgroup Sum Graphs and Their Complements (Section 7)

This module formalizes Section 7 of Cameron, Prathap, and Tamizh Chelvam, computing the
domination numbers $\gamma(\Gamma^+_{G,H})$, $\gamma(\Gamma_{G,H})$,
$\gamma(\overline{\Gamma}^+_{G,H})$, and $\gamma(\overline{\Gamma}_{G,H})$ for finite abelian
groups $G$ and subgroups $H \le G$.

All results are proved under standard Lean axioms.

## Main declarations

* Component domination numbers: `dominationNumber_top_fin`,
  `dominationNumber_completeBipartiteGraph_fin_one`,
  `dominationNumber_completeBipartiteGraph_fin_of_two_le`,
  `dominationNumber_completeBipartiteGraph_fin`, `dominationNumber_crownGraph`,
  `dominationNumber_cocktailPartyGraph`, `dominationNumber_type3ComponentGraph`.
* Domination numbers of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$:
  `dominationNumber_extendedSubgroupSumGraph`, `dominationNumber_extendedSubgroupSumGraph_bot`,
  `dominationNumber_extendedSubgroupSumGraph_eq`, `dominationNumber_subgroupSumGraph_eq_sum`,
  `dominationNumber_subgroupSumGraph`.
* Complement domination numbers: `dominationNumber_compl_of_exists_isolated`,
  `dominationNumber_compl_of_not_connected`, `dominationNumber_compl_extendedSubgroupSumGraph`,
  `dominationNumber_compl_extendedSubgroupSumGraph_bot`,
  `dominationNumber_compl_subgroupSumGraph_of_two_lt`,
  `dominationNumber_compl_subgroupSumGraph_eq_ite`,
  `dominationNumber_compl_subgroupSumGraph_eq_two_iff`.
* Boundary and errata witnesses: `dominationNumber_extendedSubgroupSumGraph_zmod3_bot`,
  `dominationNumber_compl_subgroupSumGraph_zmod4`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 7 (lines 335–341):
* Component domination numbers (lines 336–337): `dominationNumber_top_fin`,
  `dominationNumber_completeBipartiteGraph_fin`, `dominationNumber_crownGraph`,
  `dominationNumber_cocktailPartyGraph`, `dominationNumber_type3ComponentGraph`.
* $\gamma(\Gamma^+_{G,H}) = |G / H|$ (for $H \ne \{0\}$) and $\gamma(\Gamma_{G,H}) = m_1 + 2m_2 +
  m_3 = |G / H| + m_2$: `dominationNumber_extendedSubgroupSumGraph`,
  `dominationNumber_subgroupSumGraph_eq_sum`, `dominationNumber_subgroupSumGraph`.
* Complement domination lemma and applications (lines 339–340):
  `dominationNumber_compl_of_not_connected`, `dominationNumber_compl_extendedSubgroupSumGraph`,
  `dominationNumber_compl_subgroupSumGraph_of_two_lt`,
  `dominationNumber_compl_subgroupSumGraph_eq_ite`.

## Formalization Notes

* Section 7 (lines 339–340): Under the standing assumption $1 < |H| < |G|$ (line 79), the paper
  asserts $\gamma(\overline{\Gamma}_{G,H}) = 2$. However, when $|H| = 2$ and $m_2 > 0$, every
  Type 2 coset decomposes into two isolated vertices in $\Gamma_{G,H}$ (`cocktailPartyGraph 1`),
  so $\overline{\Gamma}_{G,H}$ has a universal vertex and $\gamma(\overline{\Gamma}_{G,H}) = 1$.
  Witnessed on $G = \mathbb{Z}/4\mathbb{Z}$, $H = \langle 2 \rangle$ ($|H| = 2 < |G| = 4$) by
  `dominationNumber_compl_subgroupSumGraph_zmod4`, and sharply characterized by
  `dominationNumber_compl_subgroupSumGraph_eq_two_iff`.
* Note also that for $H = \{0\}$ (excluded by line 79), $\Gamma^+_{G,\{0\}}$ has
  $K_{1,1} = K_2$ components and $\gamma(\Gamma^+_{G,\{0\}}) = (|G| + s(G)) / 2$ rather than
  $|G|$ (`dominationNumber_extendedSubgroupSumGraph_bot`,
  `dominationNumber_extendedSubgroupSumGraph_zmod3_bot`), while $0$ is isolated so
  $\gamma(\overline{\Gamma}^+_{G,\{0\}}) = 1$
  (`dominationNumber_compl_extendedSubgroupSumGraph_bot`).
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Component domination numbers -/

section Components

/-- The complete graph $K_k$ ($1 \le k$) has domination number `1`. -/
theorem dominationNumber_top_fin {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).dominationNumber = 1 := by
  let v₀ : Fin k := ⟨0, hk⟩
  have : Nonempty (Fin k) := ⟨v₀⟩
  refine le_antisymm ?_ (⊤ : SimpleGraph (Fin k)).one_le_dominationNumber_of_nonempty
  refine (⊤ : SimpleGraph (Fin k)).dominationNumber_le_of_isDominatingSet (S := {v₀}) ?_
  intro u hu
  exact ⟨v₀, Finset.mem_singleton_self v₀, by simpa using hu⟩

/-- The complete bipartite graph $K_{1,1} \cong K_2$ has domination number `1`. -/
theorem dominationNumber_completeBipartiteGraph_fin_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).dominationNumber = 1 := by
  refine le_antisymm ?_
    (completeBipartiteGraph (Fin 1) (Fin 1)).one_le_dominationNumber_of_nonempty
  refine (completeBipartiteGraph (Fin 1) (Fin 1)).dominationNumber_le_of_isDominatingSet
      (S := {.inl 0}) ?_
  rintro (i | j) hu
  · exact absurd (by fin_cases i; simp) hu
  · exact ⟨.inl 0, Finset.mem_singleton_self _, by simp⟩

/-- For $2 \le k$, the complete bipartite graph $K_{k,k}$ has domination number `2`. -/
theorem dominationNumber_completeBipartiteGraph_fin_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).dominationNumber = 2 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hS : (completeBipartiteGraph (Fin k) (Fin k)).IsDominatingSet
      (({.inl i₀, .inr i₀} : Finset (Fin k ⊕ Fin k)) : Set (Fin k ⊕ Fin k)) := by
    rintro (i | j) _
    · exact ⟨.inr i₀, by simp, by simp⟩
    · exact ⟨.inl i₀, by simp, by simp⟩
  have hle : (completeBipartiteGraph (Fin k) (Fin k)).dominationNumber ≤ 2 :=
    ((completeBipartiteGraph (Fin k) (Fin k)).dominationNumber_le_of_isDominatingSet hS).trans
      Finset.card_le_two
  refine le_antisymm hle ?_
  obtain ⟨S, hdom, hcard⟩ :=
    (completeBipartiteGraph (Fin k) (Fin k)).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  by_contra! hlt
  have hne : S ≠ ∅ := by
    intro h0
    have hmem := hdom (.inl i₀) (by simp [h0])
    simp [h0] at hmem
  have h1 : S.card = 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
  rcases v with i | i
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i :=
      if h : i = i₀ then ⟨i₁, fun heq ↦ hi_ne (heq.trans h).symm⟩
      else ⟨i₀, fun heq ↦ h heq.symm⟩
    obtain ⟨w, hw, hadj⟩ := hdom (.inl j) (by simpa using hj)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp at hadj
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i :=
      if h : i = i₀ then ⟨i₁, fun heq ↦ hi_ne (heq.trans h).symm⟩
      else ⟨i₀, fun heq ↦ h heq.symm⟩
    obtain ⟨w, hw, hadj⟩ := hdom (.inr j) (by simpa using hj)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp at hadj

/-- For $1 \le k$, $K_{k,k}$ has domination number `1` if $k = 1$, and `2` if $2 \le k$. -/
theorem dominationNumber_completeBipartiteGraph_fin {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).dominationNumber = if k = 1 then 1 else 2 := by
  split_ifs with h1
  · subst h1
    exact dominationNumber_completeBipartiteGraph_fin_one
  · exact dominationNumber_completeBipartiteGraph_fin_of_two_le (by omega)

/-- For $1 \le k$, the crown graph `crownGraph k` ($K_{k,k}$ minus a perfect matching) has
domination number `2`. -/
theorem dominationNumber_crownGraph {k : ℕ} (hk : 1 ≤ k) :
    (crownGraph k).dominationNumber = 2 := by
  let i₀ : Fin k := ⟨0, hk⟩
  let S : Finset (Fin 2 × Fin k) := {(0, i₀), (1, i₀)}
  have hS : (crownGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)) := by
    rintro ⟨b, j⟩ hu
    fin_cases b
    · have hj : j ≠ i₀ := fun h ↦ hu (by simp [S, h])
      exact ⟨(1, i₀), by simp [S], (crownGraph_adj).mpr ⟨by simp, hj⟩⟩
    · have hj : j ≠ i₀ := fun h ↦ hu (by simp [S, h])
      exact ⟨(0, i₀), by simp [S], (crownGraph_adj).mpr ⟨by simp, hj⟩⟩
  have hle : (crownGraph k).dominationNumber ≤ 2 :=
    ((crownGraph k).dominationNumber_le_of_isDominatingSet hS).trans Finset.card_le_two
  refine le_antisymm hle ?_
  obtain ⟨T, hdom, hcard⟩ := (crownGraph k).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  by_contra! hlt
  have hne : T ≠ ∅ := by
    intro h0
    obtain ⟨w, hw, _⟩ := hdom (0, i₀) (by simp [h0])
    simp [h0] at hw
  have h1 : T.card = 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  obtain ⟨⟨b, i⟩, rfl⟩ := Finset.card_eq_one.mp h1
  let b' : Fin 2 := if b = 0 then 1 else 0
  have hb' : b' ≠ b := by fin_cases b <;> decide
  obtain ⟨w, hw, hadj⟩ := hdom (b', i) (by simp [Prod.ext_iff, hb'])
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
  subst hw
  exact ((crownGraph_adj).mp hadj).2 rfl

/-- For $1 \le d$, `cocktailPartyGraph d` ($K_{2d}$ minus a perfect matching) has domination number
`2`. -/
theorem dominationNumber_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    (cocktailPartyGraph d).dominationNumber = 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Finset (Fin d × Bool) := {(i₀, false), (i₀, true)}
  have hS : (cocktailPartyGraph d).IsDominatingSet (S : Set (Fin d × Bool)) := by
    rintro ⟨i, b⟩ hu
    have hi : i ≠ i₀ := by
      intro rfl
      cases b <;> simp [S] at hu
    exact ⟨(i₀, false), by simp [S], cocktailPartyGraph_adj.mpr hi⟩
  have hle : (cocktailPartyGraph d).dominationNumber ≤ 2 :=
    ((cocktailPartyGraph d).dominationNumber_le_of_isDominatingSet hS).trans Finset.card_le_two
  refine le_antisymm hle ?_
  obtain ⟨T, hdom, hcard⟩ := (cocktailPartyGraph d).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  by_contra! hlt
  have hne : T ≠ ∅ := by
    intro h0
    obtain ⟨w, hw, _⟩ := hdom (i₀, false) (by simp [h0])
    simp [h0] at hw
  have h1 : T.card = 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  obtain ⟨⟨i, b⟩, rfl⟩ := Finset.card_eq_one.mp h1
  obtain ⟨w, hw, hadj⟩ := hdom (i, !b) (by simp [Prod.ext_iff])
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
  subst hw
  exact cocktailPartyGraph_adj.mp hadj rfl

/-- For $1 \le s$, `type3ComponentGraph k s` ($K_k$ minus a partial matching leaving $s$ universal
vertices) has domination number `1`. -/
theorem dominationNumber_type3ComponentGraph (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (type3ComponentGraph k s).dominationNumber = 1 := by
  let v₀ : (Fin ((k - s) / 2) × Bool) ⊕ Fin s := .inr ⟨0, hs⟩
  have : Nonempty ((Fin ((k - s) / 2) × Bool) ⊕ Fin s) := ⟨v₀⟩
  refine le_antisymm ?_ (type3ComponentGraph k s).one_le_dominationNumber_of_nonempty
  refine (type3ComponentGraph k s).dominationNumber_le_of_isDominatingSet (S := {v₀}) ?_
  rintro (p | j) hu
  · exact ⟨v₀, Finset.mem_singleton_self v₀, type3ComponentGraph_adj_inl_inr k s p _⟩
  · have hj : j ≠ ⟨0, hs⟩ := fun h ↦ hu (by simp [v₀, h])
    exact ⟨v₀, Finset.mem_singleton_self v₀,
      (type3ComponentGraph_adj_inr k s j ⟨0, hs⟩).mpr hj⟩

end Components

/-! ### 2. Domination numbers of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$ -/

private lemma two_le_card_of_ne_bot' {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} (hH : H ≠ ⊥) : 2 ≤ Nat.card H := by
  have hpos : 1 ≤ Nat.card H := Nat.card_pos
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦ hH (AddSubgroup.card_eq_one.mp h1)
  omega

section SubgroupSumDomination

variable {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G)

/-- Domination number of $\Gamma^+_{G,H}$ when $H \ne \{0\}$: $\gamma(\Gamma^+_{G,H}) = |G / H|$. -/
theorem dominationNumber_extendedSubgroupSumGraph (hH : H ≠ ⊥) :
    (extendedSubgroupSumGraph G H).dominationNumber = Nat.card (G ⧸ H) := by
  classical
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot' hH
  have hk1 : 1 ≤ Nat.card H := by omega
  rw [← (extendedSubgroupSumGraphFinIso H).dominationNumber_eq, dominationNumber_sum,
    dominationNumber_sigmaGraph, dominationNumber_sigmaGraph, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, dominationNumber_completeBipartiteGraph_fin_of_two_le hk2,
    dominationNumber_top_fin hk1, mul_one]
  obtain ⟨d, hd⟩ := two_dvd_type1CosetCount H
  have h123 := type1_add_type2_add_type3 H
  have h23 := type2_add_type3_eq_twoTorsionCard H
  omega

/-- Domination number of $\Gamma^+_{G,\{0\}}$: $\gamma(\Gamma^+_{G,\{0\}}) = (|G| + s(G)) / 2$. -/
theorem dominationNumber_extendedSubgroupSumGraph_bot :
    (extendedSubgroupSumGraph G ⊥).dominationNumber = (Nat.card G + twoTorsionCard G) / 2 := by
  classical
  have hbot : Nat.card (⊥ : AddSubgroup G) = 1 := AddSubgroup.card_bot
  rw [← (extendedSubgroupSumGraphFinIso (⊥ : AddSubgroup G)).dominationNumber_eq,
    dominationNumber_sum, dominationNumber_sigmaGraph, dominationNumber_sigmaGraph,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, hbot,
    dominationNumber_completeBipartiteGraph_fin_one, dominationNumber_top_fin le_rfl,
    mul_one, mul_one]
  have hqG : Nat.card (G ⧸ (⊥ : AddSubgroup G)) = Nat.card G := by
    have hmul := card_subgroup_mul_card_quotient (⊥ : AddSubgroup G)
    rwa [hbot, one_mul] at hmul
  have hsG : twoTorsionCard (G ⧸ (⊥ : AddSubgroup G)) = twoTorsionCard G :=
    twoTorsionCard_congr (QuotientAddGroup.quotientBot (G := G))
  obtain ⟨d, hd⟩ := two_dvd_type1CosetCount (⊥ : AddSubgroup G)
  have h123 := type1_add_type2_add_type3 (⊥ : AddSubgroup G)
  have h23 := type2_add_type3_eq_twoTorsionCard (⊥ : AddSubgroup G)
  omega

/-- Unified formula for $\gamma(\Gamma^+_{G,H})$ across all subgroups $H \le G$. -/
theorem dominationNumber_extendedSubgroupSumGraph_eq :
    (extendedSubgroupSumGraph G H).dominationNumber =
      if Nat.card H = 1 then (Nat.card G + twoTorsionCard G) / 2 else Nat.card (G ⧸ H) := by
  split_ifs with h1
  · rw [AddSubgroup.card_eq_one.mp h1]
    exact dominationNumber_extendedSubgroupSumGraph_bot
  · exact dominationNumber_extendedSubgroupSumGraph H fun h ↦ h1 (h ▸ AddSubgroup.card_bot)

/-- Section 7: $\gamma(\Gamma_{G,H}) = m_1 + 2m_2 + m_3$ for every finite abelian group $G$ and
subgroup $H \le G$. -/
theorem dominationNumber_subgroupSumGraph_eq_sum :
    (subgroupSumGraph G H).dominationNumber =
      type1CosetCount H + 2 * type2CosetCount H + type3CosetCount H := by
  classical
  have hk1 : 1 ≤ Nat.card H := Nat.card_pos
  have hs1 : 1 ≤ twoTorsionCard H := one_le_twoTorsionCard
  rw [← (subgroupSumGraphFinIso H).dominationNumber_eq, dominationNumber_sum,
    dominationNumber_sum, dominationNumber_sigmaGraph, dominationNumber_sigmaGraph,
    dominationNumber_sigmaGraph, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul, dominationNumber_crownGraph hk1,
    dominationNumber_type3ComponentGraph _ hs1, mul_one]
  obtain ⟨d, hd⟩ := two_dvd_type1CosetCount H
  have hm1 : type1CosetCount H / 2 * 2 = type1CosetCount H := by omega
  rw [hm1]
  rcases Nat.eq_zero_or_pos (type2CosetCount H) with hm2 | hm2
  · simp [hm2]
  · have h2k : 2 ∣ Nat.card H := two_dvd_card_of_pos_type2CosetCount H hm2
    have hdk : 1 ≤ Nat.card H / 2 := by
      obtain ⟨t, ht⟩ := h2k
      omega
    rw [dominationNumber_cocktailPartyGraph hdk]
    ring

/-- Section 7: $\gamma(\Gamma_{G,H}) = |G / H| + m_2$ for every finite abelian group $G$ and
subgroup $H \le G$. -/
theorem dominationNumber_subgroupSumGraph :
    (subgroupSumGraph G H).dominationNumber = Nat.card (G ⧸ H) + type2CosetCount H := by
  rw [dominationNumber_subgroupSumGraph_eq_sum H, ← type1_add_type2_add_type3 H]
  omega

end SubgroupSumDomination

/-! ### 3. Domination numbers of $\overline{\Gamma}^+_{G,H}$ and $\overline{\Gamma}_{G,H}$ -/

section ComplementDomination

/-- If a finite graph $\Gamma$ has an isolated vertex, then $\gamma(\overline{\Gamma}) = 1$. -/
theorem dominationNumber_compl_of_exists_isolated {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hiso : ∃ v : V, ∀ w : V, ¬ Γ.Adj v w) : Γᶜ.dominationNumber = 1 := by
  obtain ⟨v, hv⟩ := hiso
  have : Nonempty V := ⟨v⟩
  refine le_antisymm ?_ Γᶜ.one_le_dominationNumber_of_nonempty
  refine Γᶜ.dominationNumber_le_of_isDominatingSet (S := {v}) ?_
  intro u hu
  have huv : u ≠ v := by simpa using hu
  exact ⟨v, Finset.mem_singleton_self v, ⟨huv, fun hadj ↦ hv u hadj.symm⟩⟩

/-- Section 7 lemma: The complement of a finite disconnected graph $\Gamma$ with no isolated
vertices has domination number `2`. -/
theorem dominationNumber_compl_of_not_connected {V : Type*} [Fintype V] [Nonempty V]
    (Γ : SimpleGraph V) (hconn : ¬ Γ.Connected) (hno_iso : ∀ v : V, ∃ w : V, Γ.Adj v w) :
    Γᶜ.dominationNumber = 2 := by
  classical
  have hnp : ¬ Γ.Preconnected := fun hp ↦ hconn ⟨hp⟩
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨u, v, huv⟩ := hnp
  have hS : Γᶜ.IsDominatingSet (({u, v} : Finset V) : Set V) := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    by_cases hxu : Γ.Adj x u
    · have hxv : ¬ Γ.Adj x v := fun h ↦ huv (hxu.reachable.symm.trans h.reachable)
      exact ⟨v, by simp, ⟨hx.2, hxv⟩⟩
    · exact ⟨u, by simp, ⟨hx.1, hxu⟩⟩
  have hle : Γᶜ.dominationNumber ≤ 2 :=
    (Γᶜ.dominationNumber_le_of_isDominatingSet hS).trans Finset.card_le_two
  refine le_antisymm hle ?_
  obtain ⟨S, hdom, hcard⟩ := Γᶜ.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  by_contra! hlt
  have hne : S ≠ ∅ := by
    intro h0
    obtain ⟨w, hw, _⟩ := hdom u (by simp [h0])
    simp [h0] at hw
  have h1 : S.card = 1 := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
  obtain ⟨y, hadj⟩ := hno_iso x
  obtain ⟨w, hw, hadj'⟩ := hdom y (by simpa using hadj.ne.symm)
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
  subst hw
  exact hadj'.2 hadj.symm

section SubgroupSumComplementHelpers

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

omit [Finite G] in
private lemma exists_ne_zero_of_ne_bot {H : AddSubgroup G} (hH : H ≠ ⊥) :
    ∃ h ∈ H, h ≠ 0 := by
  rw [ne_eq, AddSubgroup.eq_bot_iff_forall] at hH
  push Not at hH
  exact hH

private lemma not_connected_extendedSubgroupSumGraph (hH : H ≠ ⊤) :
    ¬ (extendedSubgroupSumGraph G H).Connected := by
  intro hconn
  have hsub : Subsingleton (extendedSubgroupSumGraph G H).ConnectedComponent :=
    ⟨ConnectedComponent.ind₂ fun u v ↦ ConnectedComponent.sound (hconn u v)⟩
  have hcard : Nat.card (extendedSubgroupSumGraph G H).ConnectedComponent = 1 := Nat.card_unique
  rw [natCard_connectedComponent_extendedSubgroupSumGraph H] at hcard
  have hle : twoTorsionCard (G ⧸ H) ≤ Nat.card (G ⧸ H) :=
    Nat.le_of_dvd Nat.card_pos twoTorsionCard_dvd_card
  have hge : 1 ≤ twoTorsionCard (G ⧸ H) := one_le_twoTorsionCard
  obtain ⟨k, hk⟩ := two_dvd_card_quotient_add_twoTorsionCard H
  have hq : Nat.card (G ⧸ H) = 1 := by omega
  have hmul := card_subgroup_mul_card_quotient H
  rw [hq, mul_one] at hmul
  exact hH (AddSubgroup.eq_top_of_card_eq H hmul)

private lemma not_connected_subgroupSumGraph (hH : H ≠ ⊤) :
    ¬ (subgroupSumGraph G H).Connected := by
  intro hconn
  refine not_connected_extendedSubgroupSumGraph H hH ⟨fun u v ↦ ?_⟩
  exact (hconn u v).mono (subgroupSumGraph_le_extendedSubgroupSumGraph G H)

private lemma exists_adj_subgroupSumGraph_of_two_lt_card {H : AddSubgroup G}
    (hH : 2 < Nat.card H) (x : G) :
    ∃ y : G, (subgroupSumGraph G H).Adj x y := by
  classical
  have : Fintype H := Fintype.ofFinite H
  let bad : Finset H := if h2 : x + x ∈ H then {0, ⟨x + x, h2⟩} else {0}
  have hbad : bad.card ≤ 2 := by dsimp [bad]; split_ifs <;> simp [Finset.card_le_two]
  have hlt : bad.card < (Finset.univ : Finset H).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨h, -, hnbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hh0 : (h : G) ≠ 0 := fun h0 ↦ by
    apply hnbad
    have heq : h = 0 := Subtype.ext h0
    subst heq; dsimp [bad]; split_ifs <;> simp
  have hh2 : (h : G) ≠ x + x := fun h2 ↦ hnbad <| by
    have hxmem : x + x ∈ H := h2 ▸ h.2
    simp only [bad, hxmem, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Subtype.ext h2)
  have hsum : x + (h.1 - x) = h.1 := by abel
  refine ⟨h.1 - x, subgroupSumGraph_adj.mpr ⟨fun hxy ↦ hh2 (add_eq_of_eq_sub hxy).symm, ?_, ?_⟩⟩
  · rw [hsum]; exact h.2
  · rw [hsum]; exact hh0

private lemma exists_unique_nonzero_of_card_eq_two {H : AddSubgroup G} (hk : Nat.card H = 2) :
    ∃ h₀ ∈ H, h₀ ≠ 0 ∧ (∀ h ∈ H, h = 0 ∨ h = h₀) ∧ h₀ + h₀ = 0 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hbot : H ≠ ⊥ := fun h ↦ by rw [h, AddSubgroup.card_bot] at hk; omega
  obtain ⟨h₀, hh₀, hh₀_ne⟩ := exists_ne_zero_of_ne_bot hbot
  let S : Finset H := {0, ⟨h₀, hh₀⟩}
  have hS : S.card = 2 := Finset.card_pair (by intro h; exact hh₀_ne (congrArg Subtype.val h).symm)
  have huniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (by rw [← Nat.card_eq_fintype_card, hk, hS])
  have hall : ∀ h ∈ H, h = 0 ∨ h = h₀ := fun h hh ↦ by
    have hm : (⟨h, hh⟩ : H) ∈ S := huniv ▸ Finset.mem_univ _
    simpa [S, Subtype.ext_iff] using hm
  have hadd : h₀ + h₀ = 0 := by
    rcases hall (h₀ + h₀) (H.add_mem hh₀ hh₀) with h0 | h0
    · exact h0
    · exact absurd (add_right_cancel (b := h₀) (by simpa using h0 : h₀ + h₀ = 0 + h₀)) hh₀_ne
  exact ⟨h₀, hh₀, hh₀_ne, hall, hadd⟩

private lemma exists_isolated_subgroupSumGraph_of_card_eq_two {H : AddSubgroup G}
    (hk : Nat.card H = 2) (hm2 : 0 < type2CosetCount H) :
    ∃ x : G, ∀ y : G, ¬ (subgroupSumGraph G H).Adj x y := by
  obtain ⟨h₀, _, hh₀_ne, hall, _⟩ := exists_unique_nonzero_of_card_eq_two hk
  rw [type2CosetCount_def] at hm2
  obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.mp hm2).1
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q
  have hx2H : x + x ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, hx, ← two_zsmul]
    exact ((isType2Coset_def H q).mp hq).1
  have hx20 : x + x ≠ 0 := by
    intro h0
    exact ((isType2Coset_iff H).mp hq).2 x hx (by rwa [two_zsmul])
  have hxh₀ : x + x = h₀ := (hall (x + x) hx2H).resolve_left hx20
  refine ⟨x, fun y hadj ↦ ?_⟩
  rw [subgroupSumGraph_adj] at hadj
  have hxy : x + y = h₀ := (hall (x + y) hadj.2.1).resolve_left hadj.2.2
  exact hadj.1 (add_left_cancel (hxh₀.trans hxy.symm))

private lemma exists_adj_subgroupSumGraph_of_card_eq_two {H : AddSubgroup G}
    (hk : Nat.card H = 2) (hm2 : type2CosetCount H = 0) (x : G) :
    ∃ y : G, (subgroupSumGraph G H).Adj x y := by
  obtain ⟨h₀, hh₀, hh₀_ne, hall, hadd⟩ := exists_unique_nonzero_of_card_eq_two hk
  have hne : x + x ≠ h₀ := by
    intro hxh₀
    have hx2H : x + x ∈ H := hxh₀ ▸ hh₀
    have hq2 : (2 : ℤ) • (x : G ⧸ H) = 0 := by
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, two_zsmul]
      exact hx2H
    have hn2 : ¬ IsType2Coset H (x : G ⧸ H) := by
      intro h2
      have hpos : 0 < type2CosetCount H := by
        rw [type2CosetCount_def]
        have : Nonempty {q : G ⧸ H // IsType2Coset H q} := ⟨⟨(x : G ⧸ H), h2⟩⟩
        exact Nat.card_pos
      omega
    have h3 : IsType3Coset H (x : G ⧸ H) :=
      ((isType1_or_isType2_or_isType3 H (x : G ⧸ H)).resolve_left
        (fun h1 ↦ (isType1Coset_def H _).mp h1 hq2)).resolve_left hn2
    obtain ⟨z, hzx, hz2⟩ := (isType3Coset_iff H).mp h3
    have hzadd : z + z = 0 := by rwa [two_zsmul] at hz2
    have hmem : x - z ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hzx, sub_self]
    rcases hall (x - z) hmem with hxz | hxz
    · have r1 : x = z := sub_eq_zero.mp hxz
      rw [r1, hzadd] at hxh₀
      exact hh₀_ne hxh₀.symm
    · have r1 : x = z + h₀ := eq_add_of_sub_eq' hxz
      have hsum : x + x = (z + z) + (h₀ + h₀) := by rw [r1]; abel
      rw [hzadd, hadd, add_zero] at hsum
      exact hh₀_ne (hxh₀.symm.trans hsum)
  refine ⟨h₀ - x, subgroupSumGraph_adj.mpr ⟨?_, ?_, ?_⟩⟩
  · intro hxy
    exact hne (eq_sub_iff_add_eq.mp hxy)
  · simpa [add_sub_cancel] using hh₀
  · simpa [add_sub_cancel] using hh₀_ne

end SubgroupSumComplementHelpers

section SubgroupSumComplementDomination

variable {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G)

/-- Section 7: Provided $H \ne \{0\}$ and $H \ne G$, $\gamma(\overline{\Gamma}^+_{G,H}) = 2$. -/
theorem dominationNumber_compl_extendedSubgroupSumGraph (hHbot : H ≠ ⊥) (hHtop : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.dominationNumber = 2 := by
  refine dominationNumber_compl_of_not_connected _ (not_connected_extendedSubgroupSumGraph H hHtop)
    fun x ↦ ?_
  by_cases hx2 : (2 : ℤ) • x = 0
  · obtain ⟨h, hh, hh0⟩ := exists_ne_zero_of_ne_bot hHbot
    refine ⟨h - x, extendedSubgroupSumGraph_adj.mpr ⟨?_, ?_⟩⟩
    · intro hxy
      apply hh0
      have heq : x + x = h := eq_sub_iff_add_eq.mp hxy
      rwa [two_zsmul, heq] at hx2
    · simpa [add_sub_cancel] using hh
  · refine ⟨-x, extendedSubgroupSumGraph_adj.mpr ⟨?_, ?_⟩⟩
    · intro hxy
      apply hx2
      rw [two_zsmul]
      exact neg_eq_iff_add_eq_zero.mp hxy.symm
    · simp

/-- Boundary case $H = \{0\}$: $0$ is isolated in $\Gamma^+_{G,\{0\}}$, so
$\gamma(\overline{\Gamma}^+_{G,\{0\}}) = 1$. -/
theorem dominationNumber_compl_extendedSubgroupSumGraph_bot :
    (extendedSubgroupSumGraph G ⊥)ᶜ.dominationNumber = 1 := by
  refine dominationNumber_compl_of_exists_isolated _ ⟨0, fun y hadj ↦ ?_⟩
  rw [extendedSubgroupSumGraph_bot_adj] at hadj
  exact hadj.2 (smul_zero _)

/-- Section 7 (repaired): Provided $2 < |H|$ and $H \ne G$,
$\gamma(\overline{\Gamma}_{G,H}) = 2$. -/
theorem dominationNumber_compl_subgroupSumGraph_of_two_lt (hk : 2 < Nat.card H) (hHtop : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.dominationNumber = 2 :=
  dominationNumber_compl_of_not_connected _ (not_connected_subgroupSumGraph H hHtop)
    (exists_adj_subgroupSumGraph_of_two_lt_card hk)

/-- Section 7 (sharp repair): Provided $H \ne \{0\}$ and $H \ne G$,
$\gamma(\overline{\Gamma}_{G,H}) = 1$ if $|H| = 2$ and $m_2 > 0$, and $2$ otherwise. -/
theorem dominationNumber_compl_subgroupSumGraph_eq_ite (hHbot : H ≠ ⊥) (hHtop : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.dominationNumber =
      if Nat.card H = 2 ∧ 0 < type2CosetCount H then 1 else 2 := by
  have hk2 : 2 ≤ Nat.card H := two_le_card_of_ne_bot' hHbot
  split_ifs with hbad
  · exact dominationNumber_compl_of_exists_isolated _
      (exists_isolated_subgroupSumGraph_of_card_eq_two hbad.1 hbad.2)
  · refine dominationNumber_compl_of_not_connected _ (not_connected_subgroupSumGraph H hHtop) ?_
    rcases eq_or_lt_of_le hk2 with h2 | hlt
    · have hm2 : type2CosetCount H = 0 := by
        by_contra hne
        exact hbad ⟨h2.symm, Nat.pos_of_ne_zero hne⟩
      exact exists_adj_subgroupSumGraph_of_card_eq_two h2.symm hm2
    · exact exists_adj_subgroupSumGraph_of_two_lt_card hlt

/-- Section 7 (characterization): Provided $H \ne \{0\}$ and $H \ne G$,
$\gamma(\overline{\Gamma}_{G,H}) = 2$ iff $\neg (|H| = 2 \land m_2 > 0)$. -/
theorem dominationNumber_compl_subgroupSumGraph_eq_two_iff (hHbot : H ≠ ⊥) (hHtop : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.dominationNumber = 2 ↔
      ¬ (Nat.card H = 2 ∧ 0 < type2CosetCount H) := by
  rw [dominationNumber_compl_subgroupSumGraph_eq_ite H hHbot hHtop]
  split_ifs with h <;> simp [h]

end SubgroupSumComplementDomination

end ComplementDomination

/-! ### 4. Concrete boundary and errata witnesses -/

section Witnesses

/-- Boundary witness ($H = \{0\}$): For $G = \mathbb{Z}/3\mathbb{Z}$ and $H = \{0\}$,
$\gamma(\Gamma^+_{G,H}) = 2 \ne 3 = |G / H|$. -/
theorem dominationNumber_extendedSubgroupSumGraph_zmod3_bot :
    (extendedSubgroupSumGraph (ZMod 3) ⊥).dominationNumber = 2 ∧
      Nat.card (ZMod 3 ⧸ (⊥ : AddSubgroup (ZMod 3))) = 3 := by
  have hq : Nat.card (ZMod 3 ⧸ (⊥ : AddSubgroup (ZMod 3))) = 3 := by
    have hmul := card_subgroup_mul_card_quotient (⊥ : AddSubgroup (ZMod 3))
    rw [AddSubgroup.card_bot, one_mul] at hmul
    simpa using hmul
  have hs : twoTorsionCard (ZMod 3) = 1 := by
    rw [twoTorsionCard_def]
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, ⟨0⟩⟩
    have hx' : (2 : ℤ) • x = 0 := mem_twoTorsionSubgroup_iff.mp hx
    have hy' : (2 : ℤ) • y = 0 := mem_twoTorsionSubgroup_iff.mp hy
    have hdec : ∀ a b : ZMod 3, (2 : ℤ) • a = 0 → (2 : ℤ) • b = 0 → a = b := by decide
    exact Subtype.ext (hdec x y hx' hy')
  refine ⟨?_, hq⟩
  rw [dominationNumber_extendedSubgroupSumGraph_bot, hs]
  simp

private lemma zsmul_two_zmod4 (k : ℤ) :
    k • (2 : ZMod 4) = 0 ∨ k • (2 : ZMod 4) = 2 := by
  have h2 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
  have hdiv : (k / 2) * 2 + k % 2 = k := by omega
  have hk' : k • (2 : ZMod 4) = (k % 2) • (2 : ZMod 4) := by
    conv_lhs => rw [← hdiv, add_zsmul, mul_zsmul, h2, smul_zero, zero_add]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [hk', h]

/-- Counterexample to Section 7's complement claim under $1 < |H| < |G|$: for
$G = \mathbb{Z}/4\mathbb{Z}$ and $H = \langle 2 \rangle$, $1 < |H| = 2 < |G| = 4$, yet
$H + 1 = \{1, 3\}$ is a Type 2 coset giving isolated vertices in $\Gamma_{G,H}$, so
$\gamma(\overline{\Gamma}_{G,H}) = 1 \ne 2$. -/
theorem dominationNumber_compl_subgroupSumGraph_zmod4 :
    let H : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples (2 : ZMod 4)
    1 < Nat.card H ∧ Nat.card H < Nat.card (ZMod 4) ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (subgroupSumGraph (ZMod 4) H)ᶜ.dominationNumber = 1 := by
  intro H
  have hH_card : Nat.card H = 2 := by
    have heq : H ≃ Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x = 2)
        invFun := fun
          | false => ⟨0, H.zero_mem⟩
          | true => ⟨2, AddSubgroup.mem_zmultiples (2 : ZMod 4)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
          have hmem : x = 0 ∨ x = 2 := hk ▸ zsmul_two_zmod4 k
          rcases hmem with rfl | rfl <;> rfl
        right_inv := by rintro (_ | _) <;> rfl }
    rw [Nat.card_congr heq]; simp
  have hG : Nat.card (ZMod 4) = 4 := by simp
  have hbot : H ≠ ⊥ := fun h ↦ by rw [h, AddSubgroup.card_bot] at hH_card; omega
  have htop : H ≠ ⊤ := fun h ↦ by
    have hcard : Nat.card H = Nat.card (ZMod 4) := by rw [h, AddSubgroup.card_top]
    omega
  have h1 : ∀ y : ZMod 4, ¬ (subgroupSumGraph (ZMod 4) H).Adj 1 y := by
    intro y hadj
    rw [subgroupSumGraph_adj] at hadj
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hadj.2.1
    rcases hk ▸ zsmul_two_zmod4 k with h0 | h2
    · exact hadj.2.2 h0
    · have hdec : ∀ a : ZMod 4, 1 + a = 2 → a = 1 := by decide
      exact hadj.1 (hdec y h2).symm
  exact ⟨by omega, by omega, hbot, htop,
    dominationNumber_compl_of_exists_isolated _ ⟨1, h1⟩⟩

end Witnesses

end Papers.arxiv_2111_05748
