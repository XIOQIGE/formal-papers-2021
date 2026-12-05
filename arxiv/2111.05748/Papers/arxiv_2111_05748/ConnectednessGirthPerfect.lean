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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2111_05748.Structure

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import PaperLib.Order.UpperLower.Dilworth
import Mathlib.Data.ZMod.Basic

/-!
# Connectedness, Diameter, Girth, and Perfectness of Subgroup Sum Graphs (Section 4)

This module formalizes Section 4 of Cameron, Prathap, and Tamizh Chelvam, covering connectedness of
$\Gamma^+_{G,H}$ and $\Gamma_{G,H}$ (Proposition 4.1), connectedness, diameter, radius, and
self-centredness of their complements (Corollary 4.2), exact girths of $\Gamma^+_{G,H}$ and
$\Gamma_{G,H}$ (Corollary 4.3), and Berge perfection of $\Gamma^+_{G,H}$, $\Gamma_{G,H}$, their
complements, $\Gamma_{cpg}(G)$, and $\overline{\Gamma}_{sq}(G)$ (Corollaries 4.4–4.6) under
standard Lean axioms via cograph perfection and Dilworth's theorem.

All results are proved under standard Lean axioms.

## Main declarations

* Connectedness (Proposition 4.1): `extendedSubgroupSumGraph_connected_iff`,
  `subgroupSumGraph_connected_iff`, `tfae_connected_subgroupSumGraph`.
* Complement metric properties (Corollary 4.2): `connected_compl_extendedSubgroupSumGraph`,
  `connected_compl_subgroupSumGraph`, `ediam_compl_extendedSubgroupSumGraph_le`,
  `ediam_compl_subgroupSumGraph_le`, `ediam_compl_subgroupSumGraph_eq_one_iff`,
  `ediam_compl_subgroupSumGraph_eq_two_iff`, `ediam_compl_extendedSubgroupSumGraph_eq_one_iff`,
  `ediam_compl_extendedSubgroupSumGraph_eq_two_iff`,
  `radius_compl_extendedSubgroupSumGraph_eq_ediam`, `radius_compl_subgroupSumGraph_eq_ediam`,
  `center_compl_extendedSubgroupSumGraph`, `center_compl_subgroupSumGraph`,
  `ediam_compl_extendedSubgroupSumGraph_zmod2_prod_bot`,
  `radius_compl_extendedSubgroupSumGraph_zmod4_bot`.
* Girth (Corollary 4.3): `egirth_extendedSubgroupSumGraph_of_two_lt`,
  `egirth_extendedSubgroupSumGraph_of_card_eq_two`, `isAcyclic_extendedSubgroupSumGraph_iff`,
  `egirth_subgroupSumGraph_of_three_lt`, `egirth_subgroupSumGraph_of_card_eq_three`,
  `isAcyclic_subgroupSumGraph_iff`, `egirth_subgroupSumGraph_zmod3_prod_zmod2`.
* Perfectness (Corollaries 4.4–4.6): `isCograph_extendedSubgroupSumGraph`,
  `isPerfect_extendedSubgroupSumGraph`, `isPerfect_compl_extendedSubgroupSumGraph`,
  `isPerfect_subgroupSumGraph`, `isPerfect_compl_subgroupSumGraph`, `isPerfect_cubicPowerGraph`,
  `isPerfect_compl_squareGraph`, and chromatic/clique-cover equalities for Section 5.1.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 4 (lines 128–210):
* Proposition 4.1: `extendedSubgroupSumGraph_connected_iff`,
  `subgroupSumGraph_connected_iff`, `tfae_connected_subgroupSumGraph`.
* Corollary 4.2 (lines 151–162): `connected_compl_extendedSubgroupSumGraph`,
  `connected_compl_subgroupSumGraph`, `ediam_compl_subgroupSumGraph_eq_two_iff`,
  `ediam_compl_extendedSubgroupSumGraph_eq_two_iff`,
  `radius_compl_extendedSubgroupSumGraph_eq_ediam`, `radius_compl_subgroupSumGraph_eq_ediam`,
  `center_compl_extendedSubgroupSumGraph`, `center_compl_subgroupSumGraph`.
* Corollary 4.3 (lines 164–183): `egirth_extendedSubgroupSumGraph_of_two_lt`,
  `egirth_extendedSubgroupSumGraph_of_card_eq_two`, `isAcyclic_extendedSubgroupSumGraph_iff`,
  `egirth_subgroupSumGraph_of_three_lt`, `egirth_subgroupSumGraph_of_card_eq_three`,
  `isAcyclic_subgroupSumGraph_iff`.
* Corollary 4.4: `isPerfect_extendedSubgroupSumGraph`,
  `isPerfect_compl_extendedSubgroupSumGraph`, `isPerfect_subgroupSumGraph`,
  `isPerfect_compl_subgroupSumGraph`.
* Corollary 4.5: `isPerfect_cubicPowerGraph`.
* Corollary 4.6: `isPerfect_compl_squareGraph`.

## Formalization Notes

* Corollary 4.2: $\overline{\Gamma}^+_{G,\{0\}}$ also has diameter `1` (is complete) when $G$ is
  an elementary abelian $2$-group (`AddCommGroup.nsmulSubgroup G 2 = ⊥`), witnessed by
  `ediam_compl_extendedSubgroupSumGraph_zmod2_prod_bot` on $(\mathbb{Z}/2\mathbb{Z})^2$ ($|G|=4$).
  In addition, eccentricity $1$ can occur when $|H|=1$, witnessed by
  `radius_compl_extendedSubgroupSumGraph_zmod4_bot` on $\mathbb{Z}/4\mathbb{Z}$.
* Corollary 4.3(b): When $|H| = 3$ and $G / H$ is an elementary abelian $2$-group
  (`AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥`), $\Gamma_{G,H}$ has no Type 1 cosets and is a
  disjoint union of paths $P_3$ (acyclic, girth $\infty$), witnessed by
  `egirth_subgroupSumGraph_zmod3_prod_zmod2` on $\mathbb{Z}/3\mathbb{Z} \times$
  $\mathbb{Z}/2\mathbb{Z}$ with $|H| = 3$ and $|G| = 6$. The $|H| = 1$ case is also acyclic
  ($\Gamma_{G,\{0\}} = \bot$).
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Proposition 4.1: Connectedness of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$ -/

section Connectedness

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

/-- **Proposition 4.1 (a $\leftrightarrow$ c)**: For every finite abelian group $G$ and subgroup
$H \le G$ (generalizing the paper's $|G| > 2$ hypothesis), $\Gamma^+_{G,H}$ is connected iff
$H = G$. -/
theorem extendedSubgroupSumGraph_connected_iff :
    (extendedSubgroupSumGraph G H).Connected ↔ H = ⊤ := by
  constructor
  · intro hconn
    have hsub : Subsingleton (extendedSubgroupSumGraph G H).ConnectedComponent :=
      ⟨ConnectedComponent.ind₂ fun u v ↦ ConnectedComponent.sound (hconn u v)⟩
    have hcard : Nat.card (extendedSubgroupSumGraph G H).ConnectedComponent = 1 :=
      Nat.card_unique
    rw [natCard_connectedComponent_extendedSubgroupSumGraph H] at hcard
    have hle : twoTorsionCard (G ⧸ H) ≤ Nat.card (G ⧸ H) :=
      Nat.le_of_dvd Nat.card_pos twoTorsionCard_dvd_card
    have hge : 1 ≤ twoTorsionCard (G ⧸ H) := one_le_twoTorsionCard
    obtain ⟨k, hk⟩ := two_dvd_card_quotient_add_twoTorsionCard H
    have hq : Nat.card (G ⧸ H) = 1 := by omega
    have hmul := card_subgroup_mul_card_quotient H
    rw [hq, mul_one] at hmul
    exact AddSubgroup.eq_top_of_card_eq H hmul
  · rintro rfl
    rw [extendedSubgroupSumGraph_top]
    exact connected_top

/-- **Proposition 4.1 (b $\leftrightarrow$ c)**: For every finite abelian group $G$ and subgroup
$H \le G$ (generalizing $|G| > 2$), $\Gamma_{G,H}$ is connected iff $H = G$. -/
theorem subgroupSumGraph_connected_iff :
    (subgroupSumGraph G H).Connected ↔ H = ⊤ := by
  constructor
  · intro hconn
    refine (extendedSubgroupSumGraph_connected_iff H).mp ⟨fun u v ↦ ?_⟩
    exact (hconn u v).mono (subgroupSumGraph_le_extendedSubgroupSumGraph G H)
  · rintro rfl
    have h0 : ∀ x : G, (subgroupSumGraph G ⊤).Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact Adj.reachable ((subgroupSumGraph_top_adj G).mpr ⟨Ne.symm hx, by simpa using hx⟩)
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- **Proposition 4.1**: For any finite abelian group $G$ and subgroup
$H \le G$ (generalizing $|G| > 2$), $\Gamma^+_{G,H}$ is connected, $\Gamma_{G,H}$ is connected,
and $H = G$ are equivalent. -/
theorem tfae_connected_subgroupSumGraph :
    List.TFAE [(extendedSubgroupSumGraph G H).Connected,
      (subgroupSumGraph G H).Connected, H = ⊤] := by
  tfae_have 1 ↔ 3 := extendedSubgroupSumGraph_connected_iff H
  tfae_have 2 ↔ 3 := subgroupSumGraph_connected_iff H
  tfae_finish

end Connectedness

/-! ### 2. Corollary 4.2: Connectedness, diameter, radius, and center of complements -/

section ComplementMetric

private lemma ediam_compl_le_two_of_not_connected {V : Type*} [Nonempty V] {Γ : SimpleGraph V}
    (hnc : ¬ Γ.Connected) : Γᶜ.ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : Γ.Adj u v
  · have hnp : ¬ Γ.Preconnected := fun hp ↦ hnc ⟨hp⟩
    simp only [Preconnected, not_forall] at hnp
    obtain ⟨a, b, hab⟩ := hnp
    have hw : ∃ w : V, ¬ Γ.Reachable u w := by
      by_contra! h
      exact hab ((h a).symm.trans (h b))
    obtain ⟨w, huw⟩ := hw
    have hvw : ¬ Γ.Reachable v w := fun h ↦ huw (hadj.reachable.trans h)
    have hcu : Γᶜ.Adj u w :=
      ⟨fun h ↦ huw (by subst h; exact Reachable.refl _), fun h ↦ huw h.reachable⟩
    have hcw : Γᶜ.Adj w v :=
      ⟨fun h ↦ hvw (by subst h; exact Reachable.refl _), fun h ↦ hvw h.symm.reachable⟩
    simpa using (Walk.cons hcu (Walk.cons hcw Walk.nil)).edist_le
  · have hc : Γᶜ.Adj u v := ⟨huv, hadj⟩
    exact (edist_eq_one_iff_adj.mpr hc).le.trans (by norm_num)

private lemma two_le_edist_compl_of_adj {V : Type*} {Γ : SimpleGraph V} {x y : V}
    (h : Γ.Adj x y) : 2 ≤ Γᶜ.edist x y := by
  have hpos : 0 < Γᶜ.edist x y := edist_pos_of_ne h.ne
  have hne1 : Γᶜ.edist x y ≠ 1 := by simp [h]
  have h1 : 1 < Γᶜ.edist x y := lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) hne1.symm
  simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h1

private lemma nontrivial_of_ne_top {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hH : H ≠ ⊤) : Nontrivial G := by
  refine not_subsingleton_iff_nontrivial.mp fun _ ↦ hH ?_
  exact (AddSubgroup.eq_top_iff' H).mpr fun x ↦ Subsingleton.elim x 0 ▸ H.zero_mem

private lemma exists_ne_zero_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hH : H ≠ ⊥) : ∃ h ∈ H, h ≠ 0 := by
  rw [ne_eq, AddSubgroup.eq_bot_iff_forall] at hH
  push Not at hH
  exact hH

private lemma diam_eq_iff_ediam_eq {V : Type*} {Γ : SimpleGraph V} (hle : Γ.ediam ≤ 2) (n : ℕ) :
    Γ.diam = n ↔ Γ.ediam = n := by
  have hne : Γ.ediam ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hle
  rw [diam]
  constructor
  · intro h; rw [← h, ENat.natCast_toNat hne]
  · intro h; rw [h]; simp

private lemma exists_adj_subgroupSumGraph_of_two_lt_card {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} (hH : 2 < Nat.card H) (x : G) :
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

section ComplementNoFinite

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}_{G,H}$ has extended diameter $1$ iff
$H = \{0\}$. -/
theorem ediam_compl_subgroupSumGraph_eq_one_iff (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.ediam = 1 ↔ H = ⊥ := by
  have : Nontrivial G := nontrivial_of_ne_top hH
  constructor
  · intro hed
    by_contra hne
    obtain ⟨h, hh, hh0⟩ := exists_ne_zero_of_ne_bot hne
    have hadj : (subgroupSumGraph G H).Adj 0 h :=
      subgroupSumGraph_adj.mpr ⟨hh0.symm, by simpa using hh, by simpa using hh0⟩
    have h2 : (2 : ℕ∞) ≤ 1 := hed ▸ (two_le_edist_compl_of_adj hadj).trans edist_le_ediam
    exact absurd h2 (by decide)
  · rintro rfl
    rw [subgroupSumGraph_bot, compl_bot, ediam_top]

/-- **Corollary 4.2** (sharp $\overline{\Gamma}^+_{G,H}$ diameter): When $H \ne G$,
$\overline{\Gamma}^+_{G,H}$ has extended diameter $1$ iff $H = \{0\}$ and $2G = \{0\}$. -/
theorem ediam_compl_extendedSubgroupSumGraph_eq_one_iff (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.ediam = 1 ↔
      H = ⊥ ∧ AddCommGroup.nsmulSubgroup G 2 = ⊥ := by
  have : Nontrivial G := nontrivial_of_ne_top hH
  constructor
  · intro hed
    rw [ediam_eq_one] at hed
    have hbotG : extendedSubgroupSumGraph G H = ⊥ := by
      have := congrArg compl hed; simpa using this
    have hbot : H = ⊥ := by
      by_contra hne
      obtain ⟨h, hh, hh0⟩ := exists_ne_zero_of_ne_bot hne
      have hadj : (extendedSubgroupSumGraph G H).Adj 0 h :=
        extendedSubgroupSumGraph_adj.mpr ⟨hh0.symm, by simpa using hh⟩
      rw [hbotG] at hadj; exact hadj
    refine ⟨hbot, (nsmulSubgroup_eq_bot_iff G).mpr fun x ↦ ?_⟩
    by_contra h2
    have hx2 : (2 : ℤ) • x ≠ 0 := by rwa [two_zsmul, ← two_nsmul]
    have hadj : (extendedSubgroupSumGraph G H).Adj x (-x) := by
      rw [hbot]; exact (extendedSubgroupSumGraph_bot_adj G).mpr ⟨rfl, hx2⟩
    rw [hbotG] at hadj; exact hadj
  · rintro ⟨rfl, h2⟩
    rw [nsmulSubgroup_eq_bot_iff] at h2
    have hbot : extendedSubgroupSumGraph G ⊥ = ⊥ := by
      ext x y
      simp only [extendedSubgroupSumGraph_bot_adj, bot_adj, iff_false, not_and]
      intro _
      rw [two_zsmul, ← two_nsmul]
      exact not_not.mpr (h2 x)
    rw [hbot, compl_bot, ediam_top]

end ComplementNoFinite

section ComplementTheorems

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}^+_{G,H}$ has extended diameter at most
$2$. -/
theorem ediam_compl_extendedSubgroupSumGraph_le (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.ediam ≤ 2 :=
  ediam_compl_le_two_of_not_connected ((extendedSubgroupSumGraph_connected_iff H).not.mpr hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}_{G,H}$ has extended diameter at most
$2$. -/
theorem ediam_compl_subgroupSumGraph_le (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.ediam ≤ 2 :=
  ediam_compl_le_two_of_not_connected ((subgroupSumGraph_connected_iff H).not.mpr hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}^+_{G,H}$ is connected. -/
theorem connected_compl_extendedSubgroupSumGraph (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.Connected :=
  connected_of_ediam_ne_top <|
    ne_top_of_le_ne_top (by norm_num) (ediam_compl_extendedSubgroupSumGraph_le H hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}_{G,H}$ is connected. -/
theorem connected_compl_subgroupSumGraph (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.Connected :=
  connected_of_ediam_ne_top <|
    ne_top_of_le_ne_top (by norm_num) (ediam_compl_subgroupSumGraph_le H hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}^+_{G,H}$ has diameter at most $2$. -/
theorem diam_compl_extendedSubgroupSumGraph_le (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (ediam_compl_extendedSubgroupSumGraph_le H hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}_{G,H}$ has diameter at most $2$. -/
theorem diam_compl_subgroupSumGraph_le (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (ediam_compl_subgroupSumGraph_le H hH)

/-- **Corollary 4.2**: When $H \ne G$, $\overline{\Gamma}_{G,H}$ has extended diameter $2$ iff
$H \ne \{0\}$. -/
theorem ediam_compl_subgroupSumGraph_eq_two_iff (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.ediam = 2 ↔ H ≠ ⊥ := by
  constructor
  · intro hed hbot
    rw [(ediam_compl_subgroupSumGraph_eq_one_iff H hH).mpr hbot] at hed
    exact absurd hed (by decide)
  · intro hne
    refine le_antisymm (ediam_compl_subgroupSumGraph_le H hH) ?_
    obtain ⟨h, hh, hh0⟩ := exists_ne_zero_of_ne_bot hne
    have hadj : (subgroupSumGraph G H).Adj 0 h :=
      subgroupSumGraph_adj.mpr ⟨hh0.symm, by simpa using hh, by simpa using hh0⟩
    exact (two_le_edist_compl_of_adj hadj).trans edist_le_ediam

/-- **Corollary 4.2**: When $H \ne G$, $\mathrm{diam}(\overline{\Gamma}_{G,H}) = 1$ iff
$H = \{0\}$. -/
theorem diam_compl_subgroupSumGraph_eq_one_iff (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.diam = 1 ↔ H = ⊥ :=
  (diam_eq_iff_ediam_eq (ediam_compl_subgroupSumGraph_le H hH) 1).trans
    (ediam_compl_subgroupSumGraph_eq_one_iff H hH)

/-- **Corollary 4.2**: When $H \ne G$, $\mathrm{diam}(\overline{\Gamma}_{G,H}) = 2$ iff
$H \ne \{0\}$. -/
theorem diam_compl_subgroupSumGraph_eq_two_iff (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.diam = 2 ↔ H ≠ ⊥ :=
  (diam_eq_iff_ediam_eq (ediam_compl_subgroupSumGraph_le H hH) 2).trans
    (ediam_compl_subgroupSumGraph_eq_two_iff H hH)

/-- **Corollary 4.2** (sharp $\overline{\Gamma}^+_{G,H}$ diameter): When $H \ne G$,
$\overline{\Gamma}^+_{G,H}$ has extended diameter $2$ iff $H \ne \{0\}$ or $2G \ne \{0\}$. -/
theorem ediam_compl_extendedSubgroupSumGraph_eq_two_iff (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.ediam = 2 ↔
      H ≠ ⊥ ∨ AddCommGroup.nsmulSubgroup G 2 ≠ ⊥ := by
  constructor
  · intro hed
    by_contra! h
    rw [(ediam_compl_extendedSubgroupSumGraph_eq_one_iff H hH).mpr h] at hed
    exact absurd hed (by decide)
  · intro hne
    refine le_antisymm (ediam_compl_extendedSubgroupSumGraph_le H hH) ?_
    have hex : ∃ u v : G, (extendedSubgroupSumGraph G H).Adj u v := by
      by_cases hbot : H = ⊥
      · have h2ne : AddCommGroup.nsmulSubgroup G 2 ≠ ⊥ :=
          hne.elim (fun h ↦ absurd hbot h) id
        rw [ne_eq, nsmulSubgroup_eq_bot_iff] at h2ne
        push Not at h2ne
        obtain ⟨x, hx⟩ := h2ne
        have hx2 : (2 : ℤ) • x ≠ 0 := by rwa [two_zsmul, ← two_nsmul]
        exact ⟨x, -x, hbot ▸ (extendedSubgroupSumGraph_bot_adj G).mpr ⟨rfl, hx2⟩⟩
      · obtain ⟨h, hh, hh0⟩ := exists_ne_zero_of_ne_bot hbot
        exact ⟨0, h, extendedSubgroupSumGraph_adj.mpr ⟨hh0.symm, by simpa using hh⟩⟩
    obtain ⟨u, v, hadj⟩ := hex
    exact (two_le_edist_compl_of_adj hadj).trans edist_le_ediam

/-- **Corollary 4.2** ($\overline{\Gamma}^+_{G,H}$ `ℕ`-diameter $1$ characterization). -/
theorem diam_compl_extendedSubgroupSumGraph_eq_one_iff (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.diam = 1 ↔
      H = ⊥ ∧ AddCommGroup.nsmulSubgroup G 2 = ⊥ :=
  (diam_eq_iff_ediam_eq (ediam_compl_extendedSubgroupSumGraph_le H hH) 1).trans
    (ediam_compl_extendedSubgroupSumGraph_eq_one_iff H hH)

/-- **Corollary 4.2** ($\overline{\Gamma}^+_{G,H}$ `ℕ`-diameter $2$ characterization). -/
theorem diam_compl_extendedSubgroupSumGraph_eq_two_iff (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.diam = 2 ↔
      H ≠ ⊥ ∨ AddCommGroup.nsmulSubgroup G 2 ≠ ⊥ :=
  (diam_eq_iff_ediam_eq (ediam_compl_extendedSubgroupSumGraph_le H hH) 2).trans
    (ediam_compl_extendedSubgroupSumGraph_eq_two_iff H hH)

/-- **Corollary 4.2** (self-centredness of $\overline{\Gamma}_{G,H}$): When $|H| > 2$ and
$H \ne G$, $\overline{\Gamma}_{G,H}$ has radius equal to diameter ($2$). -/
theorem radius_compl_subgroupSumGraph_eq_ediam (hk : 2 < Nat.card H) (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.radius = (subgroupSumGraph G H)ᶜ.ediam ∧
      (subgroupSumGraph G H)ᶜ.ediam = 2 := by
  have hne_bot : H ≠ ⊥ := fun h ↦ by rw [h, AddSubgroup.card_bot] at hk; omega
  have hdiam : (subgroupSumGraph G H)ᶜ.ediam = 2 :=
    (ediam_compl_subgroupSumGraph_eq_two_iff H hH).mpr hne_bot
  have hecc : ∀ x : G, (subgroupSumGraph G H)ᶜ.eccent x = 2 := fun x ↦ by
    obtain ⟨y, hadj⟩ := exists_adj_subgroupSumGraph_of_two_lt_card hk x
    exact le_antisymm (hdiam ▸ eccent_le_ediam)
      ((two_le_edist_compl_of_adj hadj).trans edist_le_eccent)
  exact ⟨(radius_eq_ediam_iff).mpr ⟨2, hecc⟩, hdiam⟩

/-- **Corollary 4.2** (self-centredness of $\overline{\Gamma}^+_{G,H}$): When $|H| > 2$ and
$H \ne G$, $\overline{\Gamma}^+_{G,H}$ has radius equal to diameter ($2$). -/
theorem radius_compl_extendedSubgroupSumGraph_eq_ediam (hk : 2 < Nat.card H) (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.radius = (extendedSubgroupSumGraph G H)ᶜ.ediam ∧
      (extendedSubgroupSumGraph G H)ᶜ.ediam = 2 := by
  have hne_bot : H ≠ ⊥ := fun h ↦ by rw [h, AddSubgroup.card_bot] at hk; omega
  have hdiam : (extendedSubgroupSumGraph G H)ᶜ.ediam = 2 :=
    (ediam_compl_extendedSubgroupSumGraph_eq_two_iff H hH).mpr (Or.inl hne_bot)
  have hecc : ∀ x : G, (extendedSubgroupSumGraph G H)ᶜ.eccent x = 2 := fun x ↦ by
    obtain ⟨y, hadj⟩ := exists_adj_subgroupSumGraph_of_two_lt_card hk x
    exact le_antisymm (hdiam ▸ eccent_le_ediam)
      ((two_le_edist_compl_of_adj (subgroupSumGraph_le_extendedSubgroupSumGraph G H hadj)).trans
        edist_le_eccent)
  exact ⟨(radius_eq_ediam_iff).mpr ⟨2, hecc⟩, hdiam⟩

/-- **Corollary 4.2**: When $|H| > 2$ and $H \ne G$, $\overline{\Gamma}_{G,H}$ is self-centred
(`center = Set.univ`). -/
theorem center_compl_subgroupSumGraph (hk : 2 < Nat.card H) (hH : H ≠ ⊤) :
    (subgroupSumGraph G H)ᶜ.center = Set.univ :=
  center_eq_univ_iff_radius_eq_ediam.mpr (radius_compl_subgroupSumGraph_eq_ediam H hk hH).1

/-- **Corollary 4.2**: When $|H| > 2$ and $H \ne G$, $\overline{\Gamma}^+_{G,H}$ is self-centred
(`center = Set.univ`). -/
theorem center_compl_extendedSubgroupSumGraph (hk : 2 < Nat.card H) (hH : H ≠ ⊤) :
    (extendedSubgroupSumGraph G H)ᶜ.center = Set.univ :=
  center_eq_univ_iff_radius_eq_ediam.mpr
    (radius_compl_extendedSubgroupSumGraph_eq_ediam H hk hH).1

end ComplementTheorems

/-- Counterexample to Corollary 4.2's unguarded equality claim: for $G = C_2 \times C_2$
($|G| = 4 > 2$) and $H = \{0\} \ne G$, $\overline{\Gamma}^+_{G,\{0\}}$ is complete and has
diameter $1$ rather than $2$. -/
theorem ediam_compl_extendedSubgroupSumGraph_zmod2_prod_bot :
    2 < Nat.card (ZMod 2 × ZMod 2) ∧
      (⊥ : AddSubgroup (ZMod 2 × ZMod 2)) ≠ ⊤ ∧
      (extendedSubgroupSumGraph (ZMod 2 × ZMod 2) ⊥)ᶜ.ediam = 1 ∧
      (extendedSubgroupSumGraph (ZMod 2 × ZMod 2) ⊥)ᶜ.diam = 1 := by
  have hcard : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
  have hne : (⊥ : AddSubgroup (ZMod 2 × ZMod 2)) ≠ ⊤ := fun h ↦ by
    have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ (⊥ : AddSubgroup (ZMod 2 × ZMod 2)) := h ▸ trivial
    simp at hmem
  have h2 : AddCommGroup.nsmulSubgroup (ZMod 2 × ZMod 2) 2 = ⊥ := by
    rw [nsmulSubgroup_eq_bot_iff]; decide
  refine ⟨by omega, hne,
    (ediam_compl_extendedSubgroupSumGraph_eq_one_iff ⊥ hne).mpr ⟨rfl, h2⟩,
    (diam_compl_extendedSubgroupSumGraph_eq_one_iff ⊥ hne).mpr ⟨rfl, h2⟩⟩

/-- Witness to the proof remark in Corollary 4.2: eccentricity $1$ (and hence non-self-centredness)
can also occur when $|H| = 1$, e.g. for $G = \mathbb{Z}/4\mathbb{Z}$ and $H = \{0\}$, where
$\overline{\Gamma}^+_{G,\{0\}}$ has radius $1$ and diameter $2$. -/
theorem radius_compl_extendedSubgroupSumGraph_zmod4_bot :
    2 < Nat.card (ZMod 4) ∧
      (⊥ : AddSubgroup (ZMod 4)) ≠ ⊤ ∧
      (extendedSubgroupSumGraph (ZMod 4) ⊥)ᶜ.radius = 1 ∧
      (extendedSubgroupSumGraph (ZMod 4) ⊥)ᶜ.ediam = 2 := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hcard : Nat.card (ZMod 4) = 4 := by simp
  have hne : (⊥ : AddSubgroup (ZMod 4)) ≠ ⊤ := fun h ↦ by
    have hmem : (1 : ZMod 4) ∈ (⊥ : AddSubgroup (ZMod 4)) := h ▸ trivial
    simp at hmem
  have h2ne : AddCommGroup.nsmulSubgroup (ZMod 4) 2 ≠ ⊥ := by
    rw [ne_eq, nsmulSubgroup_eq_bot_iff]; push Not; exact ⟨1, by decide⟩
  have hdiam : (extendedSubgroupSumGraph (ZMod 4) ⊥)ᶜ.ediam = 2 :=
    (ediam_compl_extendedSubgroupSumGraph_eq_two_iff ⊥ hne).mpr (Or.inr h2ne)
  have hecc0 : (extendedSubgroupSumGraph (ZMod 4) ⊥)ᶜ.eccent 0 = 1 := by
    rw [eccent_eq_one_iff]
    intro y hy
    refine ⟨hy, fun hadj ↦ ?_⟩
    rw [extendedSubgroupSumGraph_bot_adj] at hadj
    exact hadj.2 (by decide)
  have hrad : (extendedSubgroupSumGraph (ZMod 4) ⊥)ᶜ.radius = 1 :=
    le_antisymm (hecc0 ▸ radius_le_eccent)
      (Order.one_le_iff_ne_zero.mpr radius_ne_zero_of_nontrivial)
  exact ⟨by omega, hne, hrad, hdiam⟩

end ComplementMetric

/-! ### 3. Corollary 4.3: Girth of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$ -/

section Girth

private def sigmaGraphFiberEmb {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (i : ι) : F i ↪g sigmaGraph F where
  toFun w := ⟨i, w⟩
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := sigmaGraph_adj_mk_mk F _ _

private lemma sigmaGraph_walk_fst_eq {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) {x y : Σ i, W i} (p : (sigmaGraph F).Walk x y) :
    ∀ z ∈ p.support, z.1 = x.1 := by
  induction p with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact congrArg Sigma.fst hz
  | @cons u v _ huv q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact (ih z hz).trans huv.1.symm

private lemma exists_isCycle_fiber_of_sigmaGraph {ι : Type*} {W : ι → Type*}
    {F : ∀ i, SimpleGraph (W i)} {a : Σ i, W i} {c : (sigmaGraph F).Walk a a}
    (hc : c.IsCycle) :
    ∃ (b : W a.1) (w : (F a.1).Walk b b), w.IsCycle ∧ w.length = c.length := by
  let e := sigmaGraphFiberEmb F a.1
  let S : Set (Σ i, W i) := Set.range e
  have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    have hfst : z.1 = a.1 := sigmaGraph_walk_fst_eq F c z hz
    rcases z with ⟨j, w⟩
    dsimp at hfst; subst hfst; exact ⟨w, rfl⟩
  let cS := c.induce S hsub
  have hcS : cS.IsCycle :=
    Walk.IsCycle.of_map (f := (Embedding.induce S).toHom) (by rwa [c.map_induce hsub])
  let iso := e.isoInduceRange.symm
  refine ⟨_, cS.map iso.toHom, hcS.map iso.injective, ?_⟩
  exact (Walk.length_map _ _).trans
    ((Walk.length_map _ _).symm.trans (congrArg Walk.length (c.map_induce hsub)))

private lemma le_egirth_sigmaGraph {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) {n : ℕ∞} :
    n ≤ (sigmaGraph F).egirth ↔ ∀ i, n ≤ (F i).egirth := by
  constructor
  · intro h i
    exact h.trans (IsContained.egirth_le ⟨(sigmaGraphFiberEmb F i).toCopy⟩)
  · intro h
    rw [le_egirth]
    intro a c hc
    obtain ⟨_, w, hw, hlen⟩ := exists_isCycle_fiber_of_sigmaGraph hc
    exact (h a.1).trans (hlen ▸ hw.egirth_le_length)

private def sumSigmaFamily.{u, v} {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ b : Bool, SimpleGraph (cond b (ULift.{v, u} V) (ULift.{u, v} W))
  | true => G.comap ULift.down
  | false => H.comap ULift.down

private def uliftGraphIso.{u, v} {V : Type u} (G : SimpleGraph V) :
    G.comap (ULift.down : ULift.{v, u} V → V) ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private def sumIsoSigmaGraph.{u, v} {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊕g H ≃g sigmaGraph (sumSigmaFamily.{u, v} G H) where
  toFun
    | .inl v => ⟨true, ⟨v⟩⟩
    | .inr w => ⟨false, ⟨w⟩⟩
  invFun
    | ⟨true, v⟩ => .inl v.down
    | ⟨false, w⟩ => .inr w.down
  left_inv
    | .inl _ | .inr _ => rfl
  right_inv
    | ⟨true, _⟩ | ⟨false, _⟩ => rfl
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact sigmaGraph_adj_mk_mk (sumSigmaFamily.{u, v} G H) (i := true) ⟨u⟩ ⟨v⟩
    · exact iff_of_false (sigmaGraph_adj_of_fst_ne _ (fun h ↦ Bool.noConfusion h)) (by simp)
    · exact iff_of_false (sigmaGraph_adj_of_fst_ne _ (fun h ↦ Bool.noConfusion h)) (by simp)
    · exact sigmaGraph_adj_mk_mk (sumSigmaFamily.{u, v} G H) (i := false) ⟨u⟩ ⟨v⟩

private lemma egirth_sum.{u, v} {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).egirth = min G.egirth H.egirth := by
  rw [(sumIsoSigmaGraph.{u, v} G H).egirth_eq]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← (uliftGraphIso.{u, v} G).egirth_eq]
    exact IsContained.egirth_le ⟨(sigmaGraphFiberEmb (sumSigmaFamily.{u, v} G H) true).toCopy⟩
  · rw [← (uliftGraphIso.{v, u} H).egirth_eq]
    exact IsContained.egirth_le ⟨(sigmaGraphFiberEmb (sumSigmaFamily.{u, v} G H) false).toCopy⟩
  · rw [le_egirth_sigmaGraph]
    rintro (_ | _)
    · dsimp only [sumSigmaFamily]; rw [(uliftGraphIso.{v, u} H).egirth_eq]; exact min_le_right _ _
    · dsimp only [sumSigmaFamily]; rw [(uliftGraphIso.{u, v} G).egirth_eq]; exact min_le_left _ _

private lemma egirth_sigmaGraph_const {W : Type*} (n : ℕ) (K : SimpleGraph W) :
    (sigmaGraph fun _ : Fin n ↦ K).egirth = if n = 0 then ⊤ else K.egirth := by
  split_ifs with hn
  · subst hn
    exact IsAcyclic.egirth_eq_top fun a _ _ ↦ Fin.elim0 a.1
  · refine le_antisymm ?_ ?_
    · exact IsContained.egirth_le
        ⟨(sigmaGraphFiberEmb (fun _ : Fin n ↦ K) ⟨0, Nat.pos_of_ne_zero hn⟩).toCopy⟩
    · rw [le_egirth_sigmaGraph]
      intro _; exact le_rfl

private lemma egirth_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).egirth = 4 := by
  refine le_antisymm ?_ ?_
  · let w : (completeBipartiteGraph (Fin 2) (Fin 2)).Walk (.inl 0) (.inl 0) :=
      .cons (v := .inr 0) (by simp) <| .cons (v := .inl 1) (by simp) <|
        .cons (v := .inr 1) (by simp) <| .cons (v := .inl 0) (by simp) .nil
    have hw : w.IsCycle :=
      { edges_nodup := by decide
        ne_nil := by simp [w]
        support_nodup := by decide }
    simpa [w] using hw.egirth_le_length
  · rw [le_egirth]
    intro a c hc
    have hnot_odd : ¬ Odd c.length := fun hodd ↦
      (isBipartite_iff_not_exists_odd_isCycle.mp
        (IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2))) ⟨a, c, hc, hodd⟩
    have heven : Even c.length := Nat.not_odd_iff_even.mp hnot_odd
    have h3 : 3 ≤ c.length := hc.three_le_length
    obtain ⟨k, hk⟩ := heven
    have h4 : 4 ≤ c.length := by omega
    exact Nat.cast_le.mpr h4

private lemma type1CosetCount_div_two_eq_zero_iff {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) :
    type1CosetCount H / 2 = 0 ↔ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥ := by
  obtain ⟨d, hd⟩ := two_dvd_type1CosetCount H
  have hdiv : type1CosetCount H / 2 = 0 ↔ type1CosetCount H = 0 := by omega
  rw [hdiv, type1CosetCount_def, Nat.card_eq_zero]
  constructor
  · rintro (he | hinf)
    · rw [nsmulSubgroup_eq_bot_iff]
      intro q
      by_contra hne
      have h1 : IsType1Coset H q := by
        rw [isType1Coset_def, two_zsmul]; simpa [two_nsmul] using hne
      exact he.false ⟨q, h1⟩
    · exact absurd (inferInstance : Finite {q : G ⧸ H // IsType1Coset H q}) hinf.not_finite
  · intro hbot
    rw [nsmulSubgroup_eq_bot_iff] at hbot
    refine Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    rw [isType1Coset_def, two_zsmul] at hq
    exact hq (by simpa [two_nsmul] using hbot q)

private lemma egirth_three_of_type3ComponentGraph {k s : ℕ} (hk : 3 < k)
    (hs1 : 1 ≤ s) (hdvd : 2 ∣ k - s) :
    (type3ComponentGraph k s).egirth = 3 := by
  refine le_antisymm ?_ three_le_egirth
  have htri : ∃ u v w : (Fin ((k - s) / 2) × Bool) ⊕ Fin s,
      (type3ComponentGraph k s).Adj u v ∧
      (type3ComponentGraph k s).Adj v w ∧
      (type3ComponentGraph k s).Adj w u := by
    by_cases hs3 : 3 ≤ s
    · exact ⟨.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, .inr ⟨2, by omega⟩, by simp [Fin.ext_iff]⟩
    · by_cases hs2 : s = 2
      · have hd : 1 ≤ (k - s) / 2 := by omega
        exact ⟨.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, .inl (⟨0, hd⟩, false),
          by simp [Fin.ext_iff]⟩
      · obtain ⟨q, hq⟩ := hdvd
        have hd : 2 ≤ (k - s) / 2 := by omega
        exact ⟨.inr ⟨0, by omega⟩, .inl (⟨0, by omega⟩, false),
          .inl (⟨1, by omega⟩, false), by simp [Fin.ext_iff]⟩
  obtain ⟨u, v, w, huv, hvw, hwu⟩ := htri
  let c : (type3ComponentGraph k s).Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hc : c.IsCycle := by
    have hne_uv : u ≠ v := huv.ne
    have hne_vw : v ≠ w := hvw.ne
    have hne_wu : w ≠ u := hwu.ne
    refine { edges_nodup := ?_, ne_nil := by simp [c], support_nodup := ?_ } <;>
      simp [c, hne_uv, hne_vw, hne_wu, hne_uv.symm, hne_wu.symm]
  simpa [c] using hc.egirth_le_length

private lemma isAcyclic_type3ComponentGraph_three_one :
    (type3ComponentGraph 3 1).IsAcyclic := by
  have : Subsingleton (Fin ((3 - 1) / 2)) := Fin.subsingleton_iff_le_one.mpr (by decide)
  have hbip : (type3ComponentGraph 3 1).IsBipartite := by
    refine ⟨Coloring.mk (fun | .inl _ => (0 : Fin 2) | .inr _ => 1) ?_⟩
    rintro (u | u) (v | v) hadj
    · rw [type3ComponentGraph_adj_inl] at hadj
      exact absurd (Subsingleton.elim u.1 v.1) hadj
    · simp
    · simp
    · rw [type3ComponentGraph_adj_inr] at hadj
      exact absurd (Subsingleton.elim u v) hadj
  intro a c hc
  have hnot_odd : ¬ Odd c.length := fun hodd ↦
    (isBipartite_iff_not_exists_odd_isCycle.mp hbip) ⟨a, c, hc, hodd⟩
  have hle : c.length ≤ 3 := by
    have hcard := hc.support_nodup.length_le_card
    have hsup : c.support.tail.length = c.length := by simp
    have htot : Fintype.card ((Fin ((3 - 1) / 2) × Bool) ⊕ Fin 1) = 3 := by decide
    omega
  have h3 : 3 ≤ c.length := hc.three_le_length
  have heq : c.length = 3 := by omega
  rw [heq] at hnot_odd
  exact hnot_odd (by decide)

private lemma egirth_crownGraph_three : (crownGraph 3).egirth = 6 := by
  refine le_antisymm ?_ ?_
  · let w : (crownGraph 3).Walk (0, 0) (0, 0) :=
      .cons (v := (1, 1)) (by decide) <| .cons (v := (0, 2)) (by decide) <|
        .cons (v := (1, 0)) (by decide) <| .cons (v := (0, 1)) (by decide) <|
          .cons (v := (1, 2)) (by decide) <| .cons (v := (0, 0)) (by decide) .nil
    have hw : w.IsCycle :=
      { edges_nodup := by decide
        ne_nil := by simp [w]
        support_nodup := by decide }
    simpa [w] using hw.egirth_le_length
  · rw [le_egirth]
    intro a c hc
    have hbip : (crownGraph 3).IsBipartite := ⟨Coloring.mk Prod.fst fun h ↦ h.1⟩
    have hnot_odd : ¬ Odd c.length := fun hodd ↦
      (isBipartite_iff_not_exists_odd_isCycle.mp hbip) ⟨a, c, hc, hodd⟩
    have heven : Even c.length := Nat.not_odd_iff_even.mp hnot_odd
    have h3 : 3 ≤ c.length := hc.three_le_length
    by_contra! hlt
    have hlt' : c.length < 6 := Nat.cast_lt.mp hlt
    obtain ⟨k, hk⟩ := heven
    have hlen4 : c.length = 4 := by omega
    let x0 := c.getVert 0; let x1 := c.getVert 1; let x2 := c.getVert 2; let x3 := c.getVert 3
    have h01 : (crownGraph 3).Adj x0 x1 := c.adj_getVert_succ (by omega)
    have h12 : (crownGraph 3).Adj x1 x2 := c.adj_getVert_succ (by omega)
    have h23 : (crownGraph 3).Adj x2 x3 := c.adj_getVert_succ (by omega)
    have h30 : (crownGraph 3).Adj x3 x0 := by
      have h4 : c.getVert 4 = x0 := by simpa [x0, hlen4] using c.getVert_length
      simpa [x3, h4] using c.adj_getVert_succ (i := 3) (by omega)
    have hne02 : x0 ≠ x2 := fun h ↦ by
      have := hc.getVert_injOn' (by simp [hlen4]) (by simp [hlen4]) h; omega
    have hne13 : x1 ≠ x3 := fun h ↦ by
      have := hc.getVert_injOn' (by simp [hlen4]) (by simp [hlen4]) h; omega
    rw [crownGraph_adj] at h01 h12 h23 h30
    have h02_fst : x0.1 = x2.1 := Fin.ext <| by
      have := Fin.val_ne_iff.mpr h01.1; have := Fin.val_ne_iff.mpr h12.1
      have := x0.1.isLt; have := x1.1.isLt; have := x2.1.isLt; omega
    have h13_fst : x1.1 = x3.1 := Fin.ext <| by
      have := Fin.val_ne_iff.mpr h12.1; have := Fin.val_ne_iff.mpr h23.1
      have := x1.1.isLt; have := x2.1.isLt; have := x3.1.isLt; omega
    have h02_snd : x0.2 ≠ x2.2 := fun h ↦ hne02 (Prod.ext h02_fst h)
    have h13_snd : x1.2 ≠ x3.2 := fun h ↦ hne13 (Prod.ext h13_fst h)
    have ha01 := Fin.val_ne_iff.mpr h01.2; have ha12 := Fin.val_ne_iff.mpr h12.2
    have ha23 := Fin.val_ne_iff.mpr h23.2; have ha30 := Fin.val_ne_iff.mpr h30.2
    have ha02 := Fin.val_ne_iff.mpr h02_snd; have ha13 := Fin.val_ne_iff.mpr h13_snd
    have := x0.2.isLt; have := x1.2.isLt; have := x2.2.isLt; have := x3.2.isLt
    omega

private lemma isAcyclic_crownGraph_of_le_two {k : ℕ} (hk : k ≤ 2) :
    (crownGraph k).IsAcyclic := by
  by_cases hk1 : k ≤ 1
  · rw [(crownGraph_eq_bot_iff k).mpr hk1]; exact isAcyclic_bot
  · obtain rfl : k = 2 := by omega
    intro a c hc
    have hsnd : (crownGraph 2).Adj a c.snd := c.adj_snd hc.not_nil
    have hpen : (crownGraph 2).Adj a c.penultimate := (c.adj_penultimate hc.not_nil).symm
    rw [crownGraph_adj] at hsnd hpen
    have h1 : c.snd.1 = c.penultimate.1 := Fin.ext <| by
      have := Fin.val_ne_iff.mpr hsnd.1; have := Fin.val_ne_iff.mpr hpen.1
      have := a.1.isLt; have := c.snd.1.isLt; have := c.penultimate.1.isLt; omega
    have h2 : c.snd.2 = c.penultimate.2 := Fin.ext <| by
      have := Fin.val_ne_iff.mpr hsnd.2; have := Fin.val_ne_iff.mpr hpen.2
      have := a.2.isLt; have := c.snd.2.isLt; have := c.penultimate.2.isLt; omega
    exact hc.snd_ne_penultimate (Prod.ext h1 h2)

section GirthTheorems

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

private lemma trichotomy_extendedSubgroupSumGraph :
    (2 < Nat.card H ∧ (extendedSubgroupSumGraph G H).egirth = 3) ∨
      ((Nat.card H = 2 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) ∧
        (extendedSubgroupSumGraph G H).egirth = 4) ∨
      ((Nat.card H = 1 ∨ (Nat.card H = 2 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥)) ∧
        (extendedSubgroupSumGraph G H).egirth = ⊤) := by
  have hiso := (extendedSubgroupSumGraphFinIso H).egirth_eq.symm
  rw [egirth_sum, egirth_sigmaGraph_const, egirth_sigmaGraph_const] at hiso
  have hs : twoTorsionCard (G ⧸ H) ≠ 0 := Nat.ne_of_gt (one_le_twoTorsionCard (G := G ⧸ H))
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)] at hiso
  have hk_pos : 1 ≤ Nat.card H := Nat.card_pos
  by_cases hk2 : 2 < Nat.card H
  · refine Or.inl ⟨hk2, ?_⟩
    rw [hiso, egirth_top (by
      rw [ENat.card_eq_coe_natCard, Nat.card_fin]; exact Nat.cast_le.mpr hk2)]
    exact min_eq_right (by split_ifs <;> [exact le_top; exact three_le_egirth])
  · have hle2 : Nat.card H ≤ 2 := by omega
    have htop : (⊤ : SimpleGraph (Fin (Nat.card H))).egirth = ⊤ :=
      (IsAcyclic.of_card_le_two (by
        rw [ENat.card_eq_coe_natCard, Nat.card_fin]; exact Nat.cast_le.mpr hle2)).egirth_eq_top
    rw [htop, min_top_right] at hiso
    by_cases hk_eq : Nat.card H = 2
    · by_cases h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥
      · refine Or.inr (Or.inl ⟨⟨hk_eq, h2⟩, ?_⟩)
        have hm1 : type1CosetCount H / 2 ≠ 0 := (type1CosetCount_div_two_eq_zero_iff H).not.mpr h2
        rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), hk_eq,
          egirth_completeBipartiteGraph_fin_two] at hiso
      · refine Or.inr (Or.inr ⟨Or.inr ⟨hk_eq, not_not.mp h2⟩, ?_⟩)
        have hm1 : type1CosetCount H / 2 = 0 :=
          (type1CosetCount_div_two_eq_zero_iff H).mpr (not_not.mp h2)
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)] at hiso
    · have hk1 : Nat.card H = 1 := by omega
      refine Or.inr (Or.inr ⟨Or.inl hk1, ?_⟩)
      rw [hiso]
      split_ifs
      · rfl
      · refine (IsAcyclic.of_card_le_two ?_).egirth_eq_top
        rw [ENat.card_eq_coe_natCard, Nat.card_sum, Nat.card_fin, hk1]; norm_num

private lemma trichotomy_subgroupSumGraph :
    (3 < Nat.card H ∧ (subgroupSumGraph G H).egirth = 3) ∨
      ((Nat.card H = 3 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) ∧
        (subgroupSumGraph G H).egirth = 6) ∨
      ((Nat.card H ≤ 2 ∨ (Nat.card H = 3 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥)) ∧
        (subgroupSumGraph G H).egirth = ⊤) := by
  have hiso := (subgroupSumGraphFinIso H).egirth_eq.symm
  have hm3 : type3CosetCount H ≠ 0 := Nat.ne_of_gt (one_le_type3CosetCount H)
  rw [egirth_sum, egirth_sum, egirth_sigmaGraph_const, egirth_sigmaGraph_const,
    egirth_sigmaGraph_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)] at hiso
  have hk_pos : 1 ≤ Nat.card H := Nat.card_pos
  by_cases hk3 : 3 < Nat.card H
  · refine Or.inl ⟨hk3, ?_⟩
    have ht3 : (type3ComponentGraph (Nat.card H) (twoTorsionCard H)).egirth = 3 :=
      egirth_three_of_type3ComponentGraph hk3 (one_le_twoTorsionCard (G := H))
        (two_dvd_card_sub_twoTorsionCard H)
    rw [ht3] at hiso
    refine hiso.trans (min_eq_right (le_min ?_ ?_))
    · split_ifs <;> [exact le_top; exact three_le_egirth]
    · split_ifs <;> [exact le_top; exact three_le_egirth]
  · by_cases hk_eq : Nat.card H = 3
    · have hs_eq : twoTorsionCard H = 1 := by
        have hd := twoTorsionCard_dvd_card (G := H)
        rw [twoTorsionCard_eq_pow_pRank] at hd ⊢
        rw [hk_eq] at hd
        have hr0 : AddCommGroup.pRank H 2 = 0 := by
          by_contra hr
          exact absurd (dvd_trans (dvd_pow_self 2 hr) hd) (by norm_num)
        simp [hr0]
      have hm2 : type2CosetCount H = 0 := by
        by_contra hne
        have h2 := two_dvd_card_of_pos_type2CosetCount H (Nat.pos_of_ne_zero hne)
        omega
      have ht3 : (type3ComponentGraph (Nat.card H) (twoTorsionCard H)).egirth = ⊤ := by
        rw [hk_eq, hs_eq]
        exact isAcyclic_type3ComponentGraph_three_one.egirth_eq_top
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h), ht3, min_top_right, min_top_right] at hiso
      by_cases h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥
      · refine Or.inr (Or.inl ⟨⟨hk_eq, h2⟩, ?_⟩)
        have hm1 : type1CosetCount H / 2 ≠ 0 := (type1CosetCount_div_two_eq_zero_iff H).not.mpr h2
        rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), hk_eq, egirth_crownGraph_three] at hiso
      · refine Or.inr (Or.inr ⟨Or.inr ⟨hk_eq, not_not.mp h2⟩, ?_⟩)
        have hm1 : type1CosetCount H / 2 = 0 :=
          (type1CosetCount_div_two_eq_zero_iff H).mpr (not_not.mp h2)
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)] at hiso
    · have hk2 : Nat.card H ≤ 2 := by omega
      refine Or.inr (Or.inr ⟨Or.inl hk2, ?_⟩)
      have hc1 : (if type1CosetCount H / 2 = 0 then ⊤
          else (crownGraph (Nat.card H)).egirth) = ⊤ := by
        split_ifs
        · rfl
        · exact (isAcyclic_crownGraph_of_le_two hk2).egirth_eq_top
      have hc2 : (if type2CosetCount H = 0 then ⊤
          else (cocktailPartyGraph (Nat.card H / 2)).egirth) = ⊤ := by
        split_ifs
        · rfl
        · have hbot : cocktailPartyGraph (Nat.card H / 2) = ⊥ := by
            ext u v
            rw [cocktailPartyGraph_adj, bot_adj, iff_false, not_not]
            have : Subsingleton (Fin (Nat.card H / 2)) := Fin.subsingleton_iff_le_one.mpr (by omega)
            exact Subsingleton.elim u.1 v.1
          rw [hbot, egirth_bot]
      have ht3 : (type3ComponentGraph (Nat.card H) (twoTorsionCard H)).egirth = ⊤ := by
        have hs1 := one_le_twoTorsionCard (G := H)
        have hsle := twoTorsionCard_le_card H
        obtain ⟨q, hq⟩ := two_dvd_card_sub_twoTorsionCard H
        have hd0 : (Nat.card H - twoTorsionCard H) / 2 = 0 := by omega
        refine (IsAcyclic.of_card_le_two ?_).egirth_eq_top
        rw [ENat.card_eq_coe_natCard, Nat.card_sum, Nat.card_prod,
          Nat.card_fin, Nat.card_fin, hd0]
        exact Nat.cast_le.mpr (by simp; omega)
      rwa [hc1, hc2, ht3, min_top_right, min_top_right] at hiso

/-- **Corollary 4.3 (a)**: If $|H| > 2$, then $\mathrm{egirth}(\Gamma^+_{G,H}) = 3$. -/
theorem egirth_extendedSubgroupSumGraph_of_two_lt (hk : 2 < Nat.card H) :
    (extendedSubgroupSumGraph G H).egirth = 3 := by
  rcases trichotomy_extendedSubgroupSumGraph H with ⟨_, h⟩ | ⟨⟨_, _⟩, _⟩ | ⟨h0, _⟩
  · exact h
  · omega
  · rcases h0 with h1 | ⟨h2, _⟩ <;> omega

/-- **Corollary 4.3 (a)**: If $|H| = 2$ and $G / H$ is not an elementary abelian $2$-group
($2(G / H) \ne \{0\}$), then $\mathrm{egirth}(\Gamma^+_{G,H}) = 4$. -/
theorem egirth_extendedSubgroupSumGraph_of_card_eq_two (hk : Nat.card H = 2)
    (h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) :
    (extendedSubgroupSumGraph G H).egirth = 4 := by
  rcases trichotomy_extendedSubgroupSumGraph H with ⟨_, _⟩ | ⟨_, h⟩ | ⟨h0, _⟩
  · omega
  · exact h
  · rcases h0 with h1 | ⟨_, h2'⟩
    · omega
    · exact absurd h2' h2

/-- **Corollary 4.3 (a)** (acyclicity characterization for $\Gamma^+_{G,H}$). -/
theorem isAcyclic_extendedSubgroupSumGraph_iff :
    (extendedSubgroupSumGraph G H).IsAcyclic ↔
      Nat.card H = 1 ∨ (Nat.card H = 2 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) := by
  rw [← egirth_eq_top]
  rcases trichotomy_extendedSubgroupSumGraph H with ⟨h1, hg⟩ | ⟨⟨h1, h2⟩, hg⟩ | ⟨h0, hg⟩
  · constructor
    · intro htop; rw [hg] at htop; exact absurd htop (by decide)
    · rintro (h | ⟨h, _⟩) <;> omega
  · constructor
    · intro htop; rw [hg] at htop; exact absurd htop (by decide)
    · rintro (h | ⟨_, h2'⟩)
      · omega
      · exact absurd h2' h2
  · exact ⟨fun _ ↦ h0, fun _ ↦ hg⟩

/-- **Corollary 4.3 (a)**: $\mathrm{egirth}(\Gamma^+_{G,H}) = \top$ characterization. -/
theorem egirth_extendedSubgroupSumGraph_eq_top_iff :
    (extendedSubgroupSumGraph G H).egirth = ⊤ ↔
      Nat.card H = 1 ∨ (Nat.card H = 2 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) :=
  egirth_eq_top.trans (isAcyclic_extendedSubgroupSumGraph_iff H)

/-- **Corollary 4.3 (a)**: $\mathrm{girth}(\Gamma^+_{G,H}) = 3$ when $|H| > 2$. -/
theorem girth_extendedSubgroupSumGraph_of_two_lt (hk : 2 < Nat.card H) :
    (extendedSubgroupSumGraph G H).girth = 3 := by
  rw [girth, egirth_extendedSubgroupSumGraph_of_two_lt H hk]; rfl

/-- **Corollary 4.3 (a)**: $\mathrm{girth}(\Gamma^+_{G,H}) = 4$ when $|H| = 2$ and
$2(G / H) \ne \{0\}$. -/
theorem girth_extendedSubgroupSumGraph_of_card_eq_two (hk : Nat.card H = 2)
    (h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) :
    (extendedSubgroupSumGraph G H).girth = 4 := by
  rw [girth, egirth_extendedSubgroupSumGraph_of_card_eq_two H hk h2]; rfl

/-- **Corollary 4.3 (a)**: $\mathrm{girth}(\Gamma^+_{G,H}) = 0$ characterization. -/
theorem girth_extendedSubgroupSumGraph_eq_zero_iff :
    (extendedSubgroupSumGraph G H).girth = 0 ↔
      Nat.card H = 1 ∨ (Nat.card H = 2 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) :=
  girth_eq_zero.trans (isAcyclic_extendedSubgroupSumGraph_iff H)

/-- **Corollary 4.3 (b)**: If $|H| > 3$, then $\mathrm{egirth}(\Gamma_{G,H}) = 3$. -/
theorem egirth_subgroupSumGraph_of_three_lt (hk : 3 < Nat.card H) :
    (subgroupSumGraph G H).egirth = 3 := by
  rcases trichotomy_subgroupSumGraph H with ⟨_, h⟩ | ⟨⟨_, _⟩, _⟩ | ⟨h0, _⟩
  · exact h
  · omega
  · rcases h0 with h2 | ⟨h3, _⟩ <;> omega

/-- **Corollary 4.3 (b)** (repaired): If $|H| = 3$ and $G / H$ is not an elementary abelian
$2$-group ($2(G / H) \ne \{0\}$), then $\mathrm{egirth}(\Gamma_{G,H}) = 6$. -/
theorem egirth_subgroupSumGraph_of_card_eq_three (hk : Nat.card H = 3)
    (h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) :
    (subgroupSumGraph G H).egirth = 6 := by
  rcases trichotomy_subgroupSumGraph H with ⟨_, _⟩ | ⟨_, h⟩ | ⟨h0, _⟩
  · omega
  · exact h
  · rcases h0 with h1 | ⟨_, h2'⟩
    · omega
    · exact absurd h2' h2

/-- **Corollary 4.3 (b)** (sharp acyclicity characterization for $\Gamma_{G,H}$). -/
theorem isAcyclic_subgroupSumGraph_iff :
    (subgroupSumGraph G H).IsAcyclic ↔
      Nat.card H ≤ 2 ∨ (Nat.card H = 3 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) := by
  rw [← egirth_eq_top]
  rcases trichotomy_subgroupSumGraph H with ⟨h1, hg⟩ | ⟨⟨h1, h2⟩, hg⟩ | ⟨h0, hg⟩
  · constructor
    · intro htop; rw [hg] at htop; exact absurd htop (by decide)
    · rintro (h | ⟨h, _⟩) <;> omega
  · constructor
    · intro htop; rw [hg] at htop; exact absurd htop (by decide)
    · rintro (h | ⟨_, h2'⟩)
      · omega
      · exact absurd h2' h2
  · exact ⟨fun _ ↦ h0, fun _ ↦ hg⟩

/-- **Corollary 4.3 (b)**: $\mathrm{egirth}(\Gamma_{G,H}) = \top$ characterization. -/
theorem egirth_subgroupSumGraph_eq_top_iff :
    (subgroupSumGraph G H).egirth = ⊤ ↔
      Nat.card H ≤ 2 ∨ (Nat.card H = 3 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) :=
  egirth_eq_top.trans (isAcyclic_subgroupSumGraph_iff H)

/-- **Corollary 4.3 (b)**: $\mathrm{girth}(\Gamma_{G,H}) = 3$ when $|H| > 3$. -/
theorem girth_subgroupSumGraph_of_three_lt (hk : 3 < Nat.card H) :
    (subgroupSumGraph G H).girth = 3 := by
  rw [girth, egirth_subgroupSumGraph_of_three_lt H hk]; rfl

/-- **Corollary 4.3 (b)** (repaired): $\mathrm{girth}(\Gamma_{G,H}) = 6$ when $|H| = 3$ and
$2(G / H) \ne \{0\}$. -/
theorem girth_subgroupSumGraph_of_card_eq_three (hk : Nat.card H = 3)
    (h2 : AddCommGroup.nsmulSubgroup (G ⧸ H) 2 ≠ ⊥) :
    (subgroupSumGraph G H).girth = 6 := by
  rw [girth, egirth_subgroupSumGraph_of_card_eq_three H hk h2]; rfl

/-- **Corollary 4.3 (b)**: $\mathrm{girth}(\Gamma_{G,H}) = 0$ characterization. -/
theorem girth_subgroupSumGraph_eq_zero_iff :
    (subgroupSumGraph G H).girth = 0 ↔
      Nat.card H ≤ 2 ∨ (Nat.card H = 3 ∧ AddCommGroup.nsmulSubgroup (G ⧸ H) 2 = ⊥) :=
  girth_eq_zero.trans (isAcyclic_subgroupSumGraph_iff H)

end GirthTheorems

/-- Counterexample to Corollary 4.3(b): for $G = \mathbb{Z}/3\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ ($|G| = 6$) and $H = \ker(\mathrm{snd}) \cong \mathbb{Z}/3\mathbb{Z}$
($1 < |H| = 3 < |G|$), $G / H \cong \mathbb{Z}/2\mathbb{Z}$ is an elementary abelian $2$-group,
so $\Gamma_{G,H}$ is acyclic (two disjoint $P_3$ components) with girth $\infty$ (`egirth = ⊤`,
`girth = 0`) rather than $6$. -/
theorem egirth_subgroupSumGraph_zmod3_prod_zmod2 :
    let H : AddSubgroup (ZMod 3 × ZMod 2) := (AddMonoidHom.snd (ZMod 3) (ZMod 2)).ker
    1 < Nat.card H ∧ Nat.card H < Nat.card (ZMod 3 × ZMod 2) ∧ Nat.card H = 3 ∧
      (subgroupSumGraph (ZMod 3 × ZMod 2) H).IsAcyclic ∧
      (subgroupSumGraph (ZMod 3 × ZMod 2) H).egirth = ⊤ ∧
      (subgroupSumGraph (ZMod 3 × ZMod 2) H).girth = 0 := by
  intro H
  have h2q : AddCommGroup.nsmulSubgroup ((ZMod 3 × ZMod 2) ⧸ H) 2 = ⊥ := by
    rw [nsmulSubgroup_eq_bot_iff]
    intro q
    obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change (2 • (a, b)).2 = 0
    simp only [two_nsmul]
    fin_cases b <;> rfl
  have hG : Nat.card (ZMod 3 × ZMod 2) = 6 := by simp
  have hH_card : Nat.card H = 3 := by
    have heq : H ≃ ZMod 3 :=
      { toFun := fun ⟨⟨a, _⟩, _⟩ ↦ a
        invFun := fun a ↦ ⟨(a, 0), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by have hb : b = 0 := hab; subst hb; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq]; simp
  have hacyc : (subgroupSumGraph (ZMod 3 × ZMod 2) H).IsAcyclic :=
    (isAcyclic_subgroupSumGraph_iff H).mpr (Or.inr ⟨hH_card, h2q⟩)
  exact ⟨by omega, by omega, hH_card, hacyc, hacyc.egirth_eq_top, hacyc.girth_eq_zero⟩

end Girth

/-! ### 4. Corollaries 4.4–4.6: Perfectness via cographs and Dilworth's theorem -/

section Perfectness

private lemma isCograph_sigmaGraph {ι : Type*} {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, (F i).IsCograph) : (sigmaGraph F).IsCograph := by
  refine ⟨fun e ↦ ?_⟩
  let i : ι := (e 0).1
  let S : Set (Σ k, W k) := Set.range (sigmaGraphFiberEmb F i)
  have hsub : ∀ k : Fin 4, e k ∈ S := fun k ↦ by
    obtain ⟨p⟩ := preconnected_pathGraph 4 0 k
    have hfst : (e k).1 = i :=
      sigmaGraph_walk_fst_eq F (p.map e.toHom) (e k) (Walk.end_mem_support _)
    rcases hk : e k with ⟨j, w⟩
    dsimp [i] at hfst
    rw [hk] at hfst
    subst hfst
    exact ⟨w, rfl⟩
  let e' : pathGraph 4 ↪g (sigmaGraph F).induce S :=
    { toFun := fun k ↦ ⟨e k, hsub k⟩
      inj' := fun _ _ h ↦ e.injective (congrArg Subtype.val h)
      map_rel_iff' := e.map_rel_iff' }
  exact (hF i).false ((sigmaGraphFiberEmb F i).isoInduceRange.symm.toEmbedding.comp e')

private lemma isCograph_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsCograph := by
  have heq : completeBipartiteGraph V W = (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) := by
    ext (u | u) (v | v) <;> simp
  rw [heq]
  exact isCograph_bot.join isCograph_bot

private lemma isCograph_cocktailPartyGraph (d : ℕ) : (cocktailPartyGraph d).IsCograph := by
  rw [← isCograph_compl]
  let iso : sigmaGraph (fun _ : Fin d ↦ (⊤ : SimpleGraph Bool)) ≃g (cocktailPartyGraph d)ᶜ :=
    { toFun := fun ⟨i, b⟩ ↦ (i, b)
      invFun := fun (i, b) ↦ ⟨i, b⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun (_, _) ↦ rfl
      map_rel_iff' := by
        rintro ⟨i, b₁⟩ ⟨j, b₂⟩
        rw [compl_adj, cocktailPartyGraph_adj]
        change (i, b₁) ≠ (j, b₂) ∧ ¬ i ≠ j ↔
          (sigmaGraph (fun _ : Fin d ↦ (⊤ : SimpleGraph Bool))).Adj ⟨i, b₁⟩ ⟨j, b₂⟩
        by_cases hij : i = j
        · subst hij; simp [sigmaGraph_adj_mk_mk, Prod.ext_iff]
        · have hne : (⟨i, b₁⟩ : Σ _ : Fin d, Bool).1 ≠ (⟨j, b₂⟩ : Σ _ : Fin d, Bool).1 := hij
          simp [hij, sigmaGraph_adj_of_fst_ne _ hne] }
  exact (iso.isCograph_iff).mp (isCograph_sigmaGraph fun _ ↦ isCograph_top)

private lemma isCograph_type3ComponentGraph (k s : ℕ) :
    (type3ComponentGraph k s).IsCograph := by
  have heq : type3ComponentGraph k s =
      (cocktailPartyGraph ((k - s) / 2)).join (⊤ : SimpleGraph (Fin s)) := by
    ext (u | u) (v | v) <;> simp [type3ComponentGraph_def]
  rw [heq]
  exact (isCograph_cocktailPartyGraph _).join isCograph_top

private lemma chromaticNumber_eq_cliqueNum_of_induce_univ {V : Type*} (G : SimpleGraph V)
    (h : (G.induce Set.univ).chromaticNumber = (G.induce Set.univ).cliqueNum) :
    G.chromaticNumber = G.cliqueNum := by
  let iso : G.induce Set.univ ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [← chromaticNumber_congr iso, ← cliqueNum_congr iso, h]

private abbrev SigmaInduceIndex {ι : Type*} {W : ι → Type*} (S : Set (Σ i, W i)) : Type _ :=
  {i : ι // ∃ w : W i, ⟨i, w⟩ ∈ S}

private lemma sigmaFiberInjOn {ι : Type*} {W : ι → Type*} (i : ι) (S : Set (Σ k, W k)) :
    Set.InjOn (Sigma.mk i : W i → Σ k, W k) (Sigma.mk i ⁻¹' S) :=
  fun _ _ _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2

private lemma finite_sigmaInduceIndex {ι : Type*} {W : ι → Type*} {S : Set (Σ i, W i)}
    (hS : S.Finite) : Finite (SigmaInduceIndex S) := by
  classical
  have : Finite S := hS.to_subtype
  refine Finite.of_injective (fun i : SigmaInduceIndex S ↦ (⟨⟨i.1, i.2.choose⟩, i.2.choose_spec⟩ :
    S)) fun i j hij ↦ Subtype.ext (congrArg (fun p : S ↦ p.1.1) hij)

private lemma finite_sigmaInduceFiber {ι : Type*} {W : ι → Type*} {S : Set (Σ i, W i)}
    (hS : S.Finite) (i : SigmaInduceIndex S) : Finite {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S} :=
  (hS.preimage (sigmaFiberInjOn i.1 S)).to_subtype

private noncomputable def sigmaGraphInduceIso {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (sigmaGraph F).induce S ≃g
      sigmaGraph (fun i : SigmaInduceIndex S ↦ (F i.1).induce {w | ⟨i.1, w⟩ ∈ S}) where
  toFun x := ⟨⟨x.1.1, x.1.2, x.2⟩, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, v⟩, hv⟩
    by_cases hij : i = j
    · subst hij
      exact (sigmaGraph_adj_mk_mk
        (fun k : SigmaInduceIndex S ↦ (F k.1).induce {w | ⟨k.1, w⟩ ∈ S})
        (i := ⟨i, u, hu⟩) ⟨u, hu⟩ ⟨v, hv⟩).trans (sigmaGraph_adj_mk_mk F u v).symm
    · refine iff_of_false (sigmaGraph_adj_of_fst_ne _ (fun h ↦ hij (congrArg Subtype.val h))) ?_
      rw [induce_adj]
      exact sigmaGraph_adj_of_fst_ne F (x := ⟨i, u⟩) (y := ⟨j, v⟩) hij

private def complInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Gᶜ.induce S ≃g (G.induce S)ᶜ where
  toEquiv := Equiv.refl S
  map_rel_iff' := by intro ⟨u, _⟩ ⟨v, _⟩; simp

private lemma isPerfect_sigmaGraph {ι : Type*} {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, (F i).IsPerfect) : (sigmaGraph F).IsPerfect := by
  classical
  rw [isPerfect_iff]
  intro S hS
  have : Finite (SigmaInduceIndex S) := finite_sigmaInduceIndex hS
  let _ : Fintype (SigmaInduceIndex S) := Fintype.ofFinite _
  let H : ∀ i : SigmaInduceIndex S, SimpleGraph {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S} :=
    fun i ↦ (F i.1).induce {w | ⟨i.1, w⟩ ∈ S}
  have hfinS : ∀ i : SigmaInduceIndex S, Finite {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S} :=
    finite_sigmaInduceFiber hS
  have : Finite (Σ i : SigmaInduceIndex S, {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S}) :=
    inferInstance
  let iso := sigmaGraphInduceIso F S
  rw [chromaticNumber_congr iso, cliqueNum_congr iso]
  by_cases hι₀ : IsEmpty (SigmaInduceIndex S)
  · have : IsEmpty (Σ i : SigmaInduceIndex S, {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S}) :=
      ⟨fun x ↦ hι₀.false x.1⟩
    rw [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_of_isEmpty, Nat.cast_zero]
  · have : Nonempty (SigmaInduceIndex S) := not_isEmpty_iff.mp hι₀
    have hperf : ∀ i : SigmaInduceIndex S, (H i).chromaticNumber = (H i).cliqueNum := fun i ↦
      hF i.1 (hS.preimage (sigmaFiberInjOn i.1 S))
    let fM : SigmaInduceIndex S → ℕ := fun i ↦ (H i).cliqueNum
    let M : ℕ := Finset.univ.sup fM
    have hc : ∀ i : SigmaInduceIndex S, ∃ c : (H i).Coloring (Fin M), True := fun i ↦ by
      have hle : (H i).chromaticNumber ≤ M :=
        (hperf i).symm ▸ Nat.cast_le.mpr (Finset.le_sup (f := fM) (Finset.mem_univ i))
      exact ⟨(chromaticNumber_le_iff_colorable.mp hle).some, trivial⟩
    choose col _ using hc
    have hcol : (sigmaGraph H).Colorable M := by
      refine ⟨Coloring.mk (fun ⟨i, w⟩ ↦ col i w) ?_⟩
      rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hij, hadj⟩
      dsimp at hij hadj; subst hij
      exact (col i).valid hadj
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fM
    have hMeq : M = (H i₀).cliqueNum := hi₀
    have hle_cli : M ≤ (sigmaGraph H).cliqueNum := by
      rw [hMeq]
      obtain ⟨s, hs⟩ := (H i₀).exists_isNClique_cliqueNum
      let emb := sigmaGraphFiberEmb H i₀
      have hs' : (sigmaGraph H).IsClique ((s.map emb.toEmbedding : Finset _) : Set _) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact emb.map_adj_iff.mpr (hs.isClique ha hb (emb.injective.ne_iff.mp hne))
      simpa [hs.card_eq] using hs'.card_le_cliqueNum
    exact le_antisymm (hcol.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cli))
      cliqueNum_le_chromaticNumber

private lemma isPerfect_compl_sigmaGraph {ι : Type*} {W : ι → Type*} {F : ∀ i, SimpleGraph (W i)}
    (hF : ∀ i, (F i)ᶜ.IsPerfect) : (sigmaGraph F)ᶜ.IsPerfect := by
  classical
  rw [isPerfect_iff]
  intro S hS
  have : Finite (SigmaInduceIndex S) := finite_sigmaInduceIndex hS
  let _ : Fintype (SigmaInduceIndex S) := Fintype.ofFinite _
  let H : ∀ i : SigmaInduceIndex S, SimpleGraph {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S} :=
    fun i ↦ (F i.1).induce {w | ⟨i.1, w⟩ ∈ S}
  have hfinS : ∀ i : SigmaInduceIndex S, Finite {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S} :=
    finite_sigmaInduceFiber hS
  have : Finite (Σ i : SigmaInduceIndex S, {w : W i.1 // (⟨i.1, w⟩ : Σ k, W k) ∈ S}) :=
    inferInstance
  let iso := (complInduceIso (sigmaGraph F) S).trans (Iso.compl (sigmaGraphInduceIso F S))
  rw [chromaticNumber_congr iso, cliqueNum_congr iso]
  have hperf : ∀ i : SigmaInduceIndex S, (H i)ᶜ.chromaticNumber = (H i)ᶜ.cliqueNum := fun i ↦ by
    rw [← chromaticNumber_congr (complInduceIso (F i.1) _),
      ← cliqueNum_congr (complInduceIso (F i.1) _)]
    exact hF i.1 (hS.preimage (sigmaFiberInjOn i.1 S))
  let c : SigmaInduceIndex S → ℕ := fun i ↦ (H i)ᶜ.cliqueNum
  let M : ℕ := ∑ i : SigmaInduceIndex S, c i
  let eqv : (Σ i : SigmaInduceIndex S, Fin (c i)) ≃ Fin M :=
    Fintype.equivFinOfCardEq (by simp [M])
  have hc : ∀ i : SigmaInduceIndex S, ∃ col : (H i)ᶜ.Coloring (Fin (c i)), True := fun i ↦
    ⟨(chromaticNumber_le_iff_colorable.mp (hperf i).le).some, trivial⟩
  choose col _ using hc
  have hcol : (sigmaGraph H)ᶜ.Colorable M := by
    refine ⟨Coloring.mk (fun ⟨i, w⟩ ↦ eqv ⟨i, col i w⟩) ?_⟩
    rintro ⟨i, u⟩ ⟨j, v⟩ hadj heq
    have heq' := eqv.injective heq
    by_cases hij : i = j
    · subst hij
      rw [compl_adj, sigmaGraph_adj_mk_mk] at hadj
      exact (col i).valid ⟨fun h ↦ hadj.1 (by subst h; rfl), hadj.2⟩
        (eq_of_heq (Sigma.ext_iff.mp heq').2)
    · exact hij (congrArg Sigma.fst heq')
  have hle_cli : M ≤ (sigmaGraph H)ᶜ.cliqueNum := by
    choose s hs using fun i : SigmaInduceIndex S ↦ (H i)ᶜ.exists_isNClique_cliqueNum
    have hbig : (sigmaGraph H)ᶜ.IsClique ((Finset.univ.sigma s : Finset _) : Set _) := by
      rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hne
      rw [Finset.mem_coe, Finset.mem_sigma] at hu hv
      refine ⟨hne, ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [sigmaGraph_adj_mk_mk]
        exact ((hs i).isClique hu.2 hv.2 (fun h ↦ hne (by subst h; rfl))).2
      · exact sigmaGraph_adj_of_fst_ne H hij
    have hcard : (Finset.univ.sigma s).card = M := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ (hs i).card_eq
    simpa [hcard] using hbig.card_le_cliqueNum
  exact le_antisymm (hcol.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cli))
    cliqueNum_le_chromaticNumber

private lemma isPerfect_sum.{u, v} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsPerfect) (hH : H.IsPerfect) : (G ⊕g H).IsPerfect :=
  ((sumIsoSigmaGraph.{u, v} G H).isPerfect_iff).mpr (isPerfect_sigmaGraph fun
    | true => ((uliftGraphIso.{u, v} G).isPerfect_iff).mpr hG
    | false => ((uliftGraphIso.{v, u} H).isPerfect_iff).mpr hH)

private lemma isPerfect_compl_sum.{u, v} {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : Gᶜ.IsPerfect) (hH : Hᶜ.IsPerfect) : (G ⊕g H)ᶜ.IsPerfect :=
  ((Iso.compl (sumIsoSigmaGraph.{u, v} G H)).isPerfect_iff).mpr (isPerfect_compl_sigmaGraph fun
    | true => ((Iso.compl (uliftGraphIso.{u, v} G)).isPerfect_iff).mpr hG
    | false => ((Iso.compl (uliftGraphIso.{v, u} H)).isPerfect_iff).mpr hH)

private def comparabilityGraph (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x < y ∨ y < x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (lt_irrefl x) (lt_irrefl x)⟩

private lemma isPerfect_comparabilityGraph (P : Type*) [PartialOrder P] :
    (comparabilityGraph P).IsPerfect := by
  classical
  rw [isPerfect_iff]
  intro S hS
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  let iso : (comparabilityGraph P).induce S ≃g comparabilityGraph S :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  rw [chromaticNumber_congr iso, cliqueNum_congr iso]
  let d : ℕ := Order.posetDepth S
  have hcol : (comparabilityGraph S).Colorable d := by
    refine ⟨Coloring.mk (fun x ↦ ⟨Order.posetPointDepth x - 1, by
      have h1 := Order.posetPointDepth_le_posetDepth x
      have h2 := Order.one_le_posetPointDepth x; omega⟩) ?_⟩
    intro x y hadj heq
    have hfin : Order.posetPointDepth x - 1 = Order.posetPointDepth y - 1 := Fin.ext_iff.mp heq
    have h1 := Order.one_le_posetPointDepth x
    have h2 := Order.one_le_posetPointDepth y
    rcases hadj with hlt | hlt
    · have := Order.posetPointDepth_strict_anti hlt; omega
    · have := Order.posetPointDepth_strict_anti hlt; omega
  have hle_cli : d ≤ (comparabilityGraph S).cliqueNum := by
    obtain ⟨_, f, hf⟩ :=
      Nat.sSup_mem (Order.posetDepth_set_nonempty S) (Order.posetDepth_set_bddAbove S)
    have hs : (comparabilityGraph S).IsClique ((Finset.univ.image f : Finset S) : Set S) := by
      rw [Finset.coe_image]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg f h)) with hij | hij
      · exact Or.inl (hf hij)
      · exact Or.inr (hf hij)
    have hcard : (Finset.univ.image f).card = d := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin,
        ← Order.posetDepth_def]
    simpa [hcard] using hs.card_le_cliqueNum
  exact le_antisymm (hcol.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cli))
    cliqueNum_le_chromaticNumber

private lemma isPerfect_compl_comparabilityGraph (P : Type*) [PartialOrder P] :
    (comparabilityGraph P)ᶜ.IsPerfect := by
  classical
  rw [isPerfect_iff]
  intro S hS
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  let iso : (comparabilityGraph P)ᶜ.induce S ≃g (comparabilityGraph S)ᶜ :=
    (complInduceIso (comparabilityGraph P) S).trans
      (Iso.compl { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl })
  rw [chromaticNumber_congr iso, cliqueNum_congr iso]
  let w : ℕ := Order.antichainWidth S
  obtain ⟨𝒞, h𝒞_card, h𝒞_part⟩ := Order.exists_chain_partition_card_eq_antichainWidth S
  let eqv : {C : Finset S // C ∈ 𝒞} ≃ Fin w :=
    Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using h𝒞_card)
  have hcol : (comparabilityGraph S)ᶜ.Colorable w := by
    let pick : S → {C : Finset S // C ∈ 𝒞} := fun x ↦
      ⟨(h𝒞_part.2.2 x).choose, (h𝒞_part.2.2 x).choose_spec.1⟩
    refine ⟨Coloring.mk (fun x ↦ eqv (pick x)) ?_⟩
    intro x y hadj heq
    have hc_eq : pick x = pick y := eqv.injective heq
    have hch : IsChain (· ≤ ·) ((pick x).1 : Set S) := (h𝒞_part.1 (pick x).1 (pick x).2).2
    have hxC : x ∈ (pick x).1 := (h𝒞_part.2.2 x).choose_spec.2
    have hyC : y ∈ (pick x).1 := hc_eq ▸ (h𝒞_part.2.2 y).choose_spec.2
    rw [compl_adj] at hadj
    rcases hch (Finset.mem_coe.mpr hxC) (Finset.mem_coe.mpr hyC) hadj.1 with hxy | hyx
    · exact hadj.2 (Or.inl (lt_of_le_of_ne hxy hadj.1))
    · exact hadj.2 (Or.inr (lt_of_le_of_ne hyx hadj.1.symm))
  have hle_cli : w ≤ (comparabilityGraph S)ᶜ.cliqueNum := by
    obtain ⟨A, hA, hA_card⟩ := Order.exists_isAntichain_card_eq_antichainWidth S
    have hcli : (comparabilityGraph S)ᶜ.IsClique (A : Set S) := by
      intro x hx y hy hne
      refine ⟨hne, ?_⟩
      rintro (hlt | hlt)
      · exact hA (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hne hlt.le
      · exact hA (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hx) hne.symm hlt.le
    have hle := hcli.card_le_cliqueNum
    rwa [hA_card] at hle
  exact le_antisymm (hcol.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cli))
    cliqueNum_le_chromaticNumber

private structure CrownPoset (k : ℕ) where
  val : Fin 2 × Fin k
  deriving DecidableEq

private instance instPartialOrderCrownPoset (k : ℕ) : PartialOrder (CrownPoset k) where
  le u v := u = v ∨ (u.val.1 = 0 ∧ v.val.1 = 1 ∧ u.val.2 ≠ v.val.2)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ huv hvw := by
    rcases huv with rfl | ⟨hu, hv1, _⟩
    · exact hvw
    · rcases hvw with rfl | ⟨hv0, _, _⟩
      · exact Or.inr ⟨hu, hv1, ‹_›⟩
      · exact absurd (congrArg Fin.val (hv1.symm.trans hv0)) (by norm_num)
  le_antisymm _ _ huv hvu := by
    rcases huv with rfl | ⟨hu, hv1, _⟩
    · rfl
    · rcases hvu with rfl | ⟨hv0, _, _⟩
      · rfl
      · exact absurd (congrArg Fin.val (hv1.symm.trans hv0)) (by norm_num)

private def crownGraphIsoComparability (k : ℕ) :
    crownGraph k ≃g comparabilityGraph (CrownPoset k) where
  toFun p := ⟨p⟩
  invFun p := p.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change (comparabilityGraph (CrownPoset k)).Adj ⟨u⟩ ⟨v⟩ ↔ (crownGraph k).Adj u v
    rw [crownGraph_adj]
    have hne01 : (0 : Fin 2) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
      rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    simp only [comparabilityGraph, lt_iff_le_and_ne]
    constructor
    · rintro (⟨h | ⟨h0, h1, h2⟩, hne⟩ | ⟨h | ⟨h0, h1, h2⟩, hne⟩)
      · exact absurd h hne
      · exact ⟨h0.symm ▸ h1.symm ▸ hne01, h2⟩
      · exact absurd h hne
      · exact ⟨h1.symm ▸ h0.symm ▸ hne01.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      rcases hfin2 u.1 with hu | hu <;> rcases hfin2 v.1 with hv | hv
      · exact absurd (hu.trans hv.symm) h1
      · exact Or.inl ⟨Or.inr ⟨hu, hv, h2⟩,
          fun h ↦ h1 (congrArg (fun p : CrownPoset k ↦ p.val.1) h)⟩
      · exact Or.inr ⟨Or.inr ⟨hv, hu, h2.symm⟩,
          fun h ↦ h1 (congrArg (fun p : CrownPoset k ↦ p.val.1) h.symm)⟩
      · exact absurd (hu.trans hv.symm) h1

private lemma isPerfect_crownGraph (k : ℕ) : (crownGraph k).IsPerfect :=
  ((crownGraphIsoComparability k).isPerfect_iff).mpr (isPerfect_comparabilityGraph (CrownPoset k))

private lemma isPerfect_compl_crownGraph (k : ℕ) : (crownGraph k)ᶜ.IsPerfect :=
  ((Iso.compl (crownGraphIsoComparability k)).isPerfect_iff).mpr
    (isPerfect_compl_comparabilityGraph (CrownPoset k))

section PerfectnessTheorems

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

/-- The extended subgroup sum graph $\Gamma^+_{G,H}$ is a cograph ($P_4$-free). -/
theorem isCograph_extendedSubgroupSumGraph : (extendedSubgroupSumGraph G H).IsCograph := by
  refine ((extendedSubgroupSumGraphFinIso H).isCograph_iff).mp ?_
  exact (isCograph_sigmaGraph fun _ ↦ isCograph_completeBipartiteGraph _ _).sum
    (isCograph_sigmaGraph fun _ ↦ isCograph_top)

/-- **Corollary 4.4** (`\label{c:perfect}`, extended graph): The extended subgroup sum graph
$\Gamma^+_{G,H}$ is perfect. -/
theorem isPerfect_extendedSubgroupSumGraph : (extendedSubgroupSumGraph G H).IsPerfect :=
  (isCograph_extendedSubgroupSumGraph H).isPerfect

/-- **Corollary 4.4** (complement of extended graph): The complement $\overline{\Gamma}^+_{G,H}$
is perfect. -/
theorem isPerfect_compl_extendedSubgroupSumGraph :
    (extendedSubgroupSumGraph G H)ᶜ.IsPerfect :=
  (isCograph_extendedSubgroupSumGraph H).compl.isPerfect

/-- **Corollary 4.4** (`\label{c:perfect}`, subgroup sum graph): The subgroup sum graph
$\Gamma_{G,H}$ is perfect. -/
theorem isPerfect_subgroupSumGraph : (subgroupSumGraph G H).IsPerfect := by
  refine ((subgroupSumGraphFinIso H).isPerfect_iff).mp ?_
  refine isPerfect_sum (isPerfect_sum ?_ ?_) ?_
  · exact isPerfect_sigmaGraph fun _ ↦ isPerfect_crownGraph (Nat.card H)
  · exact isPerfect_sigmaGraph fun _ ↦ (isCograph_cocktailPartyGraph _).isPerfect
  · exact isPerfect_sigmaGraph fun _ ↦ (isCograph_type3ComponentGraph _ _).isPerfect

/-- **Corollary 4.4** (complement of subgroup sum graph): The complement $\overline{\Gamma}_{G,H}$
is perfect. -/
theorem isPerfect_compl_subgroupSumGraph : (subgroupSumGraph G H)ᶜ.IsPerfect := by
  refine ((Iso.compl (subgroupSumGraphFinIso H)).isPerfect_iff).mp ?_
  refine isPerfect_compl_sum (isPerfect_compl_sum ?_ ?_) ?_
  · exact isPerfect_compl_sigmaGraph fun _ ↦ isPerfect_compl_crownGraph (Nat.card H)
  · exact isPerfect_compl_sigmaGraph fun _ ↦ (isCograph_cocktailPartyGraph _).compl.isPerfect
  · exact isPerfect_compl_sigmaGraph fun _ ↦ (isCograph_type3ComponentGraph _ _).compl.isPerfect

variable (G) in
/-- **Corollary 4.5**: For every finite abelian group $G$, the cubic
power graph $\Gamma_{cpg}(G)$ is perfect. -/
theorem isPerfect_cubicPowerGraph : (cubicPowerGraph G).IsPerfect := by
  rw [cubicPowerGraph_def, generalizedSumGraph_def]
  exact isPerfect_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 3)

variable (G) in
/-- **Corollary 4.6**: For every finite abelian group $G$, the
complement $\overline{\Gamma}_{sq}(G)$ of the square graph is perfect. -/
theorem isPerfect_compl_squareGraph : (squareGraph G)ᶜ.IsPerfect := by
  rw [squareGraph_def, generalizedSumGraph_def]
  exact isPerfect_compl_subgroupSumGraph (AddCommGroup.nsmulSubgroup G 2)

/-- Chromatic number equals clique number for $\Gamma^+_{G,H}$. -/
theorem chromaticNumber_extendedSubgroupSumGraph_eq_cliqueNum :
    (extendedSubgroupSumGraph G H).chromaticNumber =
      (extendedSubgroupSumGraph G H).cliqueNum :=
  chromaticNumber_eq_cliqueNum_of_induce_univ _
    ((isPerfect_extendedSubgroupSumGraph H) (Set.toFinite Set.univ))

/-- Clique cover number ($\chi(\overline{\Gamma}^+_{G,H})$) equals independence number for
$\Gamma^+_{G,H}$. -/
theorem chromaticNumber_compl_extendedSubgroupSumGraph_eq_indepNum :
    (extendedSubgroupSumGraph G H)ᶜ.chromaticNumber =
      (extendedSubgroupSumGraph G H).indepNum := by
  rw [← cliqueNum_compl]
  exact chromaticNumber_eq_cliqueNum_of_induce_univ _
    ((isPerfect_compl_extendedSubgroupSumGraph H) (Set.toFinite Set.univ))

/-- Chromatic number equals clique number for $\Gamma_{G,H}$. -/
theorem chromaticNumber_subgroupSumGraph_eq_cliqueNum :
    (subgroupSumGraph G H).chromaticNumber = (subgroupSumGraph G H).cliqueNum :=
  chromaticNumber_eq_cliqueNum_of_induce_univ _
    ((isPerfect_subgroupSumGraph H) (Set.toFinite Set.univ))

/-- Clique cover number ($\chi(\overline{\Gamma}_{G,H})$) equals independence number for
$\Gamma_{G,H}$. -/
theorem chromaticNumber_compl_subgroupSumGraph_eq_indepNum :
    (subgroupSumGraph G H)ᶜ.chromaticNumber = (subgroupSumGraph G H).indepNum := by
  rw [← cliqueNum_compl]
  exact chromaticNumber_eq_cliqueNum_of_induce_univ _
    ((isPerfect_compl_subgroupSumGraph H) (Set.toFinite Set.univ))

end PerfectnessTheorems

end Perfectness

end Papers.arxiv_2111_05748
