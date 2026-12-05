module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11720.Defs

import Mathlib.Tactic.Linarith

/-!
# Near Independent Dominating Sets and the Domination Ratio Bound

Formalizes the near-independent-domination machinery and the reduction of the ratio bound
$i(G) / \gamma(G) \le 5/4$ to the vertex-count inequality $14 i(G) \le 5 |V(G)|$ from
Section 3 of Cho, Choi, Kwon, and Park (`arXiv:2112.11720`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_11720.two_mul_indepDominationNumber_le_of_isNearIndepDominatingSet`:
  for a near independent dominating set $X$ of a cubic graph $G$,
  $2 i(G) \le 2 |X| + n_1(G[X])$.
- `Papers.arxiv_2112_11720.indepDominationNumber_le_add_half_countDegree_one`:
  rational form $i(G) \le |X| + \frac{1}{2} n_1(G[X])$.
- `Papers.arxiv_2112_11720.exists_min_domSet_isNearIndepDominatingSet`:
  every cubic graph admits a minimum dominating set that is near independent.
- `Papers.arxiv_2112_11720.card_le_four_mul_add_three_mul_of_isNearIndepDominatingSet`:
  for a near independent dominating set $D$ of a cubic graph $G$,
  $|V(G)| \le 4 n_0(G[D]) + 3 n_1(G[D])$.
- `Papers.arxiv_2112_11720.four_mul_indepDominationNumber_le_five_mul_dominationNumber_of_bound`:
  if $G$ is cubic and $14 i(G) \le 5 |V(G)|$, then $4 i(G) \le 5 \gamma(G)$.
- `Papers.arxiv_2112_11720.indepDominationNumber_div_dominationNumber_le_of_bound`:
  rational ratio bound $i(G) / \gamma(G) \le 5/4$ for nonempty cubic graphs satisfying
  $14 i(G) \le 5 |V(G)|$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 3, lines 720–762: Lemma 3.1, existence of a
  near independent minimum dominating set, vertex-count bound $|V(G)| \le 4 m_0 + 3 m_1$, and
  the reduction of Theorem 1.8 to $i(G) \le \frac{5}{14} |V(G)|$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

section NearIndepDomination

variable {V : Type*}

/-! ### 1. Private Helpers for Induced Degrees and Maximal Independent Subsets -/

/-- The degree of a vertex `v ∈ X` in `G[X]` equals `|(G.neighborFinset v) ∩ X|`. -/
private lemma induce_degree_eq_card_neighborFinset_inter [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (X : Finset V)
    [(G.induce (X : Set V)).LocallyFinite] {v : V} (hv : v ∈ X) :
    (G.induce (X : Set V)).degree ⟨v, hv⟩ = (G.neighborFinset v ∩ X).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · rw [mem_neighborFinset] at hu
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u.1).mpr hu, u.2⟩
  · intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hadj, huX⟩
    exact ⟨⟨u, huX⟩, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G v u).mp hadj), rfl⟩

/-- Every finite vertex subset `E` contains a maximal independent subset of `G` (every vertex of
`E \ I` is adjacent to some vertex of `I`). -/
private lemma exists_maximal_indep_subset (G : SimpleGraph V) (E : Finset V) :
    ∃ I : Finset V, I ⊆ E ∧ G.IsIndepSet (I : Set V) ∧
      ∀ w ∈ E, w ∉ I → ∃ y ∈ I, G.Adj w y := by
  classical
  let S : Finset (Finset V) := E.powerset.filter fun A ↦ G.IsIndepSet (A : Set V)
  have hS : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset E), ?_⟩⟩
    simp
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  rcases Finset.mem_filter.mp hIS with ⟨hIE, hIindep⟩
  refine ⟨I, Finset.mem_powerset.mp hIE, hIindep, fun w hwE hwI ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hsub : insert w I ⊆ E := Finset.insert_subset hwE (Finset.mem_powerset.mp hIE)
  have hindep : G.IsIndepSet ((insert w I : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | haI <;> rcases hb with rfl | hbI
    · exact hab rfl
    · exact hno b hbI hadj
    · exact hno a haI hadj.symm
    · exact hIindep haI hbI hab hadj
  have hmem : insert w I ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hindep⟩
  have hle := hmax (insert w I) hmem
  rw [Finset.card_insert_of_notMem hwI] at hle
  omega

/-- Auxiliary induction step for the near independent domination bound in a cubic graph. -/
private lemma two_mul_indepDominationNumber_le_aux
    (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj] (hcubic : IsCubic G) :
    ∀ n : ℕ, ∀ X : Finset V,
      (G.induce (X : Set V)).countDegree 1 = n →
      IsNearIndepDominatingSet G (X : Set V) →
      2 * G.indepDominationNumber ≤ 2 * X.card + n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn hX
    have hXdom : G.IsDominatingSet (X : Set V) :=
      (isNearIndepDominatingSet_def G (X : Set V)).mp hX |>.1
    have hXdeg : ∀ x : ↑(X : Set V), (G.induce (X : Set V)).degree x ≤ 1 :=
      (isNearIndepDominatingSet_def G (X : Set V)).mp hX |>.2
    by_cases hn0 : n = 0
    · subst hn0
      have hindep : G.IsIndepSet (X : Set V) := by
        intro a ha b hb _ hadj
        have hpos : 0 < (G.induce (X : Set V)).degree ⟨a, ha⟩ := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨(⟨b, hb⟩ : ↑(X : Set V)), (mem_neighborFinset _ _ _).mpr hadj⟩
        have hle := hXdeg ⟨a, ha⟩
        have hdeg1 : (G.induce (X : Set V)).degree ⟨a, ha⟩ = 1 := by omega
        have hmem : (⟨a, ha⟩ : ↑(X : Set V)) ∈ (G.induce (X : Set V)).degreeEqFinset 1 :=
          (mem_degreeEqFinset (G.induce (X : Set V)) 1 ⟨a, ha⟩).mpr hdeg1
        have hcard : 0 < (G.induce (X : Set V)).countDegree 1 := by
          rw [countDegree_def]
          exact Finset.card_pos.mpr ⟨⟨a, ha⟩, hmem⟩
        omega
      have hids : G.IsIndepDominatingSet (X : Set V) :=
        (G.isIndepDominatingSet_iff (X : Set V)).mpr ⟨hindep, hXdom⟩
      have hle := G.indepDominationNumber_le_of_isIndepDominatingSet hids
      omega
    · have hpos : 0 < ((G.induce (X : Set V)).degreeEqFinset 1).card := by
        rw [← countDegree_def, hn]
        omega
      obtain ⟨⟨v, hv⟩, hvmem⟩ := Finset.card_pos.mp hpos
      have hvdeg : (G.induce (X : Set V)).degree ⟨v, hv⟩ = 1 :=
        (mem_degreeEqFinset (G.induce (X : Set V)) 1 ⟨v, hv⟩).mp hvmem
      have hvnb : 0 < ((G.induce (X : Set V)).neighborFinset ⟨v, hv⟩).card := by
        rw [card_neighborFinset_eq_degree, hvdeg]
        omega
      obtain ⟨⟨u, hu⟩, humem⟩ := Finset.card_pos.mp hvnb
      have hvu : G.Adj v u :=
        (mem_neighborFinset (G.induce (X : Set V)) ⟨v, hv⟩ ⟨u, hu⟩).mp humem
      have huv_ne : u ≠ v := hvu.ne.symm
      have hudeg : (G.induce (X : Set V)).degree ⟨u, hu⟩ = 1 := by
        have hupos : 0 < (G.induce (X : Set V)).degree ⟨u, hu⟩ := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr
            ⟨(⟨v, hv⟩ : ↑(X : Set V)), (mem_neighborFinset _ _ _).mpr hvu.symm⟩
        have hule := hXdeg ⟨u, hu⟩
        omega
      have hu_uniq : ∀ w ∈ X, G.Adj u w → w = v := by
        intro w hw huw
        have hnb1 : ((G.induce (X : Set V)).neighborFinset ⟨u, hu⟩).card = 1 := by
          rw [card_neighborFinset_eq_degree, hudeg]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hnb1
        have hvx : (⟨v, hv⟩ : ↑(X : Set V)) = x := by
          have : (⟨v, hv⟩ : ↑(X : Set V)) ∈ (G.induce (X : Set V)).neighborFinset ⟨u, hu⟩ :=
            (mem_neighborFinset _ _ _).mpr hvu.symm
          rw [hx, Finset.mem_singleton] at this
          exact this
        have hwx : (⟨w, hw⟩ : ↑(X : Set V)) = x := by
          have : (⟨w, hw⟩ : ↑(X : Set V)) ∈ (G.induce (X : Set V)).neighborFinset ⟨u, hu⟩ :=
            (mem_neighborFinset _ _ _).mpr huw
          rw [hx, Finset.mem_singleton] at this
          exact this
        exact congrArg Subtype.val (hwx.trans hvx.symm)
      let E : Finset V :=
        (G.neighborFinset v).filter fun w ↦ w ∈ G.externalPrivateNeighborSet v (X : Set V)
      have mem_E : ∀ w, w ∈ E ↔ w ∈ G.externalPrivateNeighborSet v (X : Set V) := by
        intro w
        simp only [E, Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
        exact fun hw ↦ G.externalPrivateNeighborSet_subset_neighborSet v (X : Set V) hw
      have hEsub : E ⊆ (G.neighborFinset v).erase u := by
        intro w hw
        have hwepn := (G.mem_externalPrivateNeighborSet_iff v (X : Set V) w).mp ((mem_E w).mp hw)
        refine Finset.mem_erase.mpr ⟨fun hwu ↦ hwepn.1 (hwu ▸ hu), ?_⟩
        exact (mem_neighborFinset G v w).mpr hwepn.2.2.1.symm
      have hEcard : E.card ≤ 2 := by
        have hle := Finset.card_le_card hEsub
        have huN : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
        rw [Finset.card_erase_of_mem huN, card_neighborFinset_eq_degree,
          hcubic.isRegularOfDegree.degree_eq v] at hle
        exact hle
      obtain ⟨I, hIE, hIindep, hImax⟩ := exists_maximal_indep_subset G E
      have hIcard : I.card ≤ 2 := (Finset.card_le_card hIE).trans hEcard
      have hI_notMem_X : ∀ y ∈ I, y ∉ X := fun y hy ↦
        ((G.mem_externalPrivateNeighborSet_iff v (X : Set V) y).mp ((mem_E y).mp (hIE hy))).1
      have hI_no_other_X : ∀ y ∈ I, ∀ z ∈ X, G.Adj y z → z = v := fun y hy z hz hyz ↦
        ((G.mem_externalPrivateNeighborSet_iff v (X : Set V) y).mp
          ((mem_E y).mp (hIE hy))).2.2.2 z hz hyz
      let X' : Finset V := X.erase v ∪ I
      have hdisj : Disjoint (X.erase v) I := by
        rw [Finset.disjoint_left]
        intro y hyX hyI
        exact hI_notMem_X y hyI (Finset.mem_of_mem_erase hyX)
      have hX'card : X'.card ≤ X.card + 1 := by
        have hvpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨v, hv⟩
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv]
        omega
      have hX'dom : G.IsDominatingSet (X' : Set V) := by
        rw [G.isDominatingSet_iff]
        intro w hwX'
        rw [Finset.mem_coe, Finset.mem_union, Finset.mem_erase] at hwX'
        push Not at hwX'
        by_cases hwv : w = v
        · refine ⟨u, ?_, hwv ▸ hvu⟩
          rw [Finset.mem_coe, Finset.mem_union]
          exact Or.inl (Finset.mem_erase.mpr ⟨huv_ne, hu⟩)
        · have hwX : w ∉ X := hwX'.1 hwv
          have hwI : w ∉ I := hwX'.2
          by_cases hwE : w ∈ E
          · obtain ⟨y, hyI, hwy⟩ := hImax w hwE hwI
            exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right _ hyI), hwy⟩
          · obtain ⟨z, hzX, hwz⟩ := (G.isDominatingSet_iff (X : Set V)).mp hXdom w hwX
            have hex : ∃ z' ∈ X, G.Adj w z' ∧ z' ≠ v := by
              by_contra hall
              push Not at hall
              have hmemE : w ∈ E := by
                rw [mem_E, G.mem_externalPrivateNeighborSet_iff]
                refine ⟨hwX, hv, ?_, fun z' hz' hwz' ↦ hall z' hz' hwz'⟩
                have hzv : z = v := hall z hzX hwz
                exact hzv ▸ hwz
              exact hwE hmemE
            obtain ⟨z', hz'X, hwz', hz'v⟩ := hex
            refine ⟨z', ?_, hwz'⟩
            rw [Finset.mem_coe, Finset.mem_union]
            exact Or.inl (Finset.mem_erase.mpr ⟨hz'v, hz'X⟩)
      have hI_deg_zero : ∀ y (hy : y ∈ I),
          (G.induce (X' : Set V)).degree ⟨y, Finset.mem_union_right _ hy⟩ = 0 := by
        intro y hy
        rw [induce_degree_eq_card_neighborFinset_inter, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hyz, hzX'⟩
        have hadj : G.Adj y z := (mem_neighborFinset G y z).mp hyz
        rcases Finset.mem_union.mp hzX' with hzXv | hzI
        · rcases Finset.mem_erase.mp hzXv with ⟨hzv, hzX⟩
          exact hzv (hI_no_other_X y hy z hzX hadj)
        · exact hIindep hy hzI hadj.ne hadj
      have hXv_deg_le : ∀ w (hw : w ∈ X.erase v),
          (G.induce (X' : Set V)).degree ⟨w, Finset.mem_union_left _ hw⟩ ≤
            (G.induce (X : Set V)).degree ⟨w, Finset.mem_of_mem_erase hw⟩ := by
        intro w hw
        rw [induce_degree_eq_card_neighborFinset_inter, induce_degree_eq_card_neighborFinset_inter]
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_inter.mp hz with ⟨hwz, hzX'⟩
        have hadj : G.Adj w z := (mem_neighborFinset G w z).mp hwz
        refine Finset.mem_inter.mpr ⟨hwz, ?_⟩
        rcases Finset.mem_union.mp hzX' with hzXv | hzI
        · exact Finset.mem_of_mem_erase hzXv
        · rcases Finset.mem_erase.mp hw with ⟨hwv, hwX⟩
          exact absurd (hI_no_other_X z hzI w hwX hadj.symm) hwv
      have hu_deg_zero :
          (G.induce (X' : Set V)).degree
            ⟨u, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv_ne, hu⟩)⟩ = 0 := by
        rw [induce_degree_eq_card_neighborFinset_inter, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨huz, hzX'⟩
        have hadj : G.Adj u z := (mem_neighborFinset G u z).mp huz
        rcases Finset.mem_union.mp hzX' with hzXv | hzI
        · rcases Finset.mem_erase.mp hzXv with ⟨hzv, hzX⟩
          exact hzv (hu_uniq z hzX hadj)
        · exact huv_ne (hI_no_other_X z hzI u hu hadj.symm)
      have hX'near : IsNearIndepDominatingSet G (X' : Set V) := by
        refine (isNearIndepDominatingSet_def G (X' : Set V)).mpr ⟨hX'dom, fun ⟨w, hw⟩ ↦ ?_⟩
        rcases Finset.mem_union.mp hw with hwXv | hwI
        · exact (hXv_deg_le w hwXv).trans (hXdeg ⟨w, Finset.mem_of_mem_erase hwXv⟩)
        · rw [hI_deg_zero w hwI]
          exact Nat.zero_le 1
      have hdeg1_le : (G.induce (X' : Set V)).countDegree 1 + 2 ≤ n := by
        let T : Finset ↑(X : Set V) :=
          (((G.induce (X : Set V)).degreeEqFinset 1).erase ⟨v, hv⟩).erase ⟨u, hu⟩
        have hvT : (⟨v, hv⟩ : ↑(X : Set V)) ∈ (G.induce (X : Set V)).degreeEqFinset 1 :=
          (mem_degreeEqFinset (G.induce (X : Set V)) 1 ⟨v, hv⟩).mpr hvdeg
        have huT : (⟨u, hu⟩ : ↑(X : Set V)) ∈
            ((G.induce (X : Set V)).degreeEqFinset 1).erase ⟨v, hv⟩ :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ huv_ne (congrArg Subtype.val h),
              (mem_degreeEqFinset (G.induce (X : Set V)) 1 ⟨u, hu⟩).mpr hudeg⟩
        have hTcard : T.card + 2 = n := by
          have h1 : (((G.induce (X : Set V)).degreeEqFinset 1).erase ⟨v, hv⟩).card + 1 =
              ((G.induce (X : Set V)).degreeEqFinset 1).card :=
            Finset.card_erase_add_one hvT
          have h2 : T.card + 1 =
              (((G.induce (X : Set V)).degreeEqFinset 1).erase ⟨v, hv⟩).card :=
            Finset.card_erase_add_one huT
          rw [← countDegree_def, hn] at h1
          omega
        have hcard_le : ((G.induce (X' : Set V)).degreeEqFinset 1).card ≤ T.card := by
          have hsubX : ∀ x : ↑(X' : Set V),
              x ∈ (G.induce (X' : Set V)).degreeEqFinset 1 → x.1 ∈ X := by
            intro ⟨w, hw⟩ hmem
            have hwdeg : (G.induce (X' : Set V)).degree ⟨w, hw⟩ = 1 :=
              (mem_degreeEqFinset (G.induce (X' : Set V)) 1 ⟨w, hw⟩).mp hmem
            rcases Finset.mem_union.mp hw with hwXv | hwI
            · exact Finset.mem_of_mem_erase hwXv
            · rw [hI_deg_zero w hwI] at hwdeg
              omega
          refine Finset.card_le_card_of_injOn
            (fun x ↦ if hx : x.1 ∈ X then (⟨x.1, hx⟩ : ↑(X : Set V)) else ⟨v, hv⟩) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe] at hx ⊢
            have hxX : x.1 ∈ X := hsubX x hx
            simp only [hxX, ↓reduceDIte]
            have hxdeg' : (G.induce (X' : Set V)).degree x = 1 :=
              (mem_degreeEqFinset (G.induce (X' : Set V)) 1 x).mp hx
            have hxXv : x.1 ∈ X.erase v := by
              rcases Finset.mem_union.mp x.2 with h | hI
              · exact h
              · exfalso
                have h0 : (G.induce (X' : Set V)).degree x = 0 := hI_deg_zero x.1 hI
                omega
            have hxv : x.1 ≠ v := (Finset.mem_erase.mp hxXv).1
            have hxu : x.1 ≠ u := by
              intro hEq
              have hxEq : x =
                  ⟨u, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv_ne, hu⟩)⟩ :=
                Subtype.ext hEq
              rw [hxEq, hu_deg_zero] at hxdeg'
              omega
            have hxdeg : (G.induce (X : Set V)).degree ⟨x.1, hxX⟩ = 1 := by
              have hle1 : (G.induce (X' : Set V)).degree x ≤
                  (G.induce (X : Set V)).degree ⟨x.1, hxX⟩ := hXv_deg_le x.1 hxXv
              have hle2 := hXdeg ⟨x.1, hxX⟩
              omega
            refine Finset.mem_erase.mpr ⟨fun h ↦ hxu (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h ↦ hxv (congrArg Subtype.val h),
                (mem_degreeEqFinset (G.induce (X : Set V)) 1 ⟨x.1, hxX⟩).mpr hxdeg⟩⟩
          · intro x hx y hy hxy
            rw [Finset.mem_coe] at hx hy
            have hxX : x.1 ∈ X := hsubX x hx
            have hyX : y.1 ∈ X := hsubX y hy
            simp only [hxX, hyX, ↓reduceDIte] at hxy
            exact Subtype.ext (Subtype.mk.inj hxy)
        rw [countDegree_def]
        omega
      have hih := ih ((G.induce (X' : Set V)).countDegree 1) (by omega) X' rfl hX'near
      omega

/-! ### 2. Lemma on Near Independent Dominating Sets of Cubic Graphs -/

/-- For a near independent dominating set `X` of a cubic graph `G`,
$2 i(G) \le 2 |X| + n_1(G[X])$. -/
theorem two_mul_indepDominationNumber_le_of_isNearIndepDominatingSet
    (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) (X : Finset V) [(G.induce (X : Set V)).LocallyFinite]
    (hX : IsNearIndepDominatingSet G (X : Set V)) :
    2 * G.indepDominationNumber ≤ 2 * X.card + (G.induce (X : Set V)).countDegree 1 := by
  classical
  refine two_mul_indepDominationNumber_le_aux G hcubic
    ((G.induce (X : Set V)).countDegree 1) X rfl ?_
  convert hX

/-- Rational form of the near independent domination bound: for a near independent dominating
set `X` of a cubic graph `G`, $i(G) \le |X| + \frac{1}{2} n_1(G[X])$. -/
theorem indepDominationNumber_le_add_half_countDegree_one
    (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) (X : Finset V) [(G.induce (X : Set V)).LocallyFinite]
    (hX : IsNearIndepDominatingSet G (X : Set V)) :
    (G.indepDominationNumber : ℚ) ≤
      (X.card : ℚ) + ((G.induce (X : Set V)).countDegree 1 : ℚ) / 2 := by
  have h : (2 : ℚ) * G.indepDominationNumber ≤
      2 * X.card + (G.induce (X : Set V)).countDegree 1 := by
    exact_mod_cast two_mul_indepDominationNumber_le_of_isNearIndepDominatingSet G hcubic X hX
  linarith

/-! ### 3. Minimum Dominating Set with Minimum Induced Edges -/

/-- Every cubic graph admits a minimum dominating set that is a near independent dominating
set (obtained by choosing a minimum dominating set minimizing the number of induced edges). -/
theorem exists_min_domSet_isNearIndepDominatingSet [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (hcubic : IsCubic G) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
      ∀ [(G.induce (D : Set V)).LocallyFinite], IsNearIndepDominatingSet G (D : Set V) := by
  classical
  let S : Finset (Finset V) := G.dominatingSetsOfCard G.dominationNumber
  have hS : S.Nonempty := by
    obtain ⟨D₀, hD₀dom, hD₀card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    exact ⟨D₀, (G.mem_dominatingSetsOfCard G.dominationNumber D₀).mpr ⟨hD₀dom, hD₀card⟩⟩
  let degSum : Finset V → ℕ := fun A ↦ ∑ x ∈ A, (G.neighborFinset x ∩ A).card
  obtain ⟨D, hDS, hDmin⟩ := Finset.exists_min_image S degSum hS
  rcases (G.mem_dominatingSetsOfCard G.dominationNumber D).mp hDS with ⟨hDdom, hDcard⟩
  refine ⟨D, hDdom, hDcard, (isNearIndepDominatingSet_def G (D : Set V)).mpr ⟨hDdom, ?_⟩⟩
  intro ⟨v, hv⟩
  by_contra hgt
  push Not at hgt
  have hvdeg : 2 ≤ (G.neighborFinset v ∩ D).card := by
    rw [← induce_degree_eq_card_neighborFinset_inter G D hv]
    omega
  let E : Finset V := G.externalPrivateNeighborFinset v D
  have hEsub : E ⊆ G.neighborFinset v \ D := by
    intro w hw
    have hwepn := (G.mem_externalPrivateNeighborSet_iff v (D : Set V) w).mp
      ((G.mem_externalPrivateNeighborFinset v D w).mp hw)
    exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G v w).mpr hwepn.2.2.1.symm, hwepn.1⟩
  have hEcard : E.card ≤ 1 := by
    have hsplit : (G.neighborFinset v \ D).card + (G.neighborFinset v ∩ D).card =
        (G.neighborFinset v).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset v) D
    rw [card_neighborFinset_eq_degree, hcubic.isRegularOfDegree.degree_eq v] at hsplit
    have hle := Finset.card_le_card hEsub
    omega
  have hEne : E.Nonempty := by
    by_contra hEemp
    rw [Finset.not_nonempty_iff_eq_empty] at hEemp
    have hdom' : G.IsDominatingSet ((D.erase v : Finset V) : Set V) := by
      rw [G.isDominatingSet_iff]
      intro w hw
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      push Not at hw
      by_cases hwv : w = v
      · have hpos : 0 < (G.neighborFinset v ∩ D).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_inter.mp hx with ⟨hvx, hxD⟩
        have hadj : G.Adj v x := (mem_neighborFinset G v x).mp hvx
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hadj.ne.symm, hxD⟩), hwv ▸ hadj⟩
      · have hwD : w ∉ D := fun h ↦ hw hwv h
        obtain ⟨z, hzD, hwz⟩ := (G.isDominatingSet_iff (D : Set V)).mp hDdom w hwD
        have hex : ∃ z' ∈ D, G.Adj w z' ∧ z' ≠ v := by
          by_contra hall
          push Not at hall
          have hmemE : w ∈ E := by
            rw [G.mem_externalPrivateNeighborFinset, G.mem_externalPrivateNeighborSet_iff]
            refine ⟨hwD, hv, ?_, fun z' hz' hwz' ↦ hall z' hz' hwz'⟩
            exact (hall z hzD hwz) ▸ hwz
          rw [hEemp] at hmemE
          exact Finset.notMem_empty w hmemE
        obtain ⟨z', hz'D, hwz', hz'v⟩ := hex
        exact ⟨z', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz'v, hz'D⟩), hwz'⟩
    have hle := G.dominationNumber_le_of_isDominatingSet hdom'
    have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv, hDcard] at hle
    omega
  have hE1 : E.card = 1 := by
    have := Finset.card_pos.mpr hEne
    omega
  obtain ⟨u, hEu⟩ := Finset.card_eq_one.mp hE1
  have huE : u ∈ E := hEu ▸ Finset.mem_singleton_self u
  have huepn := (G.mem_externalPrivateNeighborSet_iff v (D : Set V) u).mp
    ((G.mem_externalPrivateNeighborFinset v D u).mp huE)
  let D' : Finset V := insert u (D.erase v)
  have hu_notMem : u ∉ D.erase v := fun h ↦ huepn.1 (Finset.mem_of_mem_erase h)
  have hD'card : D'.card = G.dominationNumber := by
    have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_insert_of_notMem hu_notMem, Finset.card_erase_of_mem hv, hDcard]
    omega
  have hD'dom : G.IsDominatingSet (D' : Set V) := by
    rw [G.isDominatingSet_iff]
    intro w hwD'
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hwD'
    push Not at hwD'
    by_cases hwv : w = v
    · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hwv ▸ huepn.2.2.1.symm⟩
    · have hwD : w ∉ D := hwD'.2 hwv
      have hwE : w ∉ E := by
        rw [hEu, Finset.mem_singleton]
        exact hwD'.1
      obtain ⟨z, hzD, hwz⟩ := (G.isDominatingSet_iff (D : Set V)).mp hDdom w hwD
      have hex : ∃ z' ∈ D, G.Adj w z' ∧ z' ≠ v := by
        by_contra hall
        push Not at hall
        have hmemE : w ∈ E := by
          rw [G.mem_externalPrivateNeighborFinset, G.mem_externalPrivateNeighborSet_iff]
          refine ⟨hwD, hv, ?_, fun z' hz' hwz' ↦ hall z' hz' hwz'⟩
          exact (hall z hzD hwz) ▸ hwz
        exact hwE hmemE
      obtain ⟨z', hz'D, hwz', hz'v⟩ := hex
      exact ⟨z', Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz'v, hz'D⟩)),
        hwz'⟩
  have hD'S : D' ∈ S := (G.mem_dominatingSetsOfCard G.dominationNumber D').mpr ⟨hD'dom, hD'card⟩
  have hle_sum : degSum D ≤ degSum D' := hDmin D' hD'S
  have hu_zero : (G.neighborFinset u ∩ D').card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨huz, hzD'⟩
    have hadj : G.Adj u z := (mem_neighborFinset G u z).mp huz
    rcases Finset.mem_insert.mp hzD' with rfl | hzDv
    · exact hadj.ne rfl
    · rcases Finset.mem_erase.mp hzDv with ⟨hzv, hzD⟩
      exact hzv (huepn.2.2.2 z hzD hadj)
  have hsub_deg :
      ∀ x ∈ D.erase v, (G.neighborFinset x ∩ D').card ≤ (G.neighborFinset x ∩ D).card := by
    intro x hx
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_inter.mp hz with ⟨hxz, hzD'⟩
    have hadj : G.Adj x z := (mem_neighborFinset G x z).mp hxz
    refine Finset.mem_inter.mpr ⟨hxz, ?_⟩
    rcases Finset.mem_insert.mp hzD' with rfl | hzDv
    · rcases Finset.mem_erase.mp hx with ⟨hxv, hxD⟩
      exact absurd (huepn.2.2.2 x hxD hadj.symm) hxv
    · exact Finset.mem_of_mem_erase hzDv
  have hD'sum : degSum D' ≤ ∑ x ∈ D.erase v, (G.neighborFinset x ∩ D).card := by
    change ∑ x ∈ insert u (D.erase v), (G.neighborFinset x ∩ D').card ≤ _
    rw [Finset.sum_insert hu_notMem, hu_zero, zero_add]
    exact Finset.sum_le_sum hsub_deg
  have hDsum : degSum D = (G.neighborFinset v ∩ D).card +
      ∑ x ∈ D.erase v, (G.neighborFinset x ∩ D).card :=
    (Finset.add_sum_erase D (fun x ↦ (G.neighborFinset x ∩ D).card) hv).symm
  omega

/-! ### 4. Vertex-Count Bound and Reduction to the Ratio Bound -/

/-- For a near independent dominating set `D` of a cubic graph `G`,
$|V(G)| \le 4 n_0(G[D]) + 3 n_1(G[D])$. -/
theorem card_le_four_mul_add_three_mul_of_isNearIndepDominatingSet
    [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) (D : Finset V) [(G.induce (D : Set V)).LocallyFinite]
    (hD : IsNearIndepDominatingSet G (D : Set V)) :
    Fintype.card V ≤
      4 * (G.induce (D : Set V)).countDegree 0 + 3 * (G.induce (D : Set V)).countDegree 1 := by
  classical
  have hDdom : G.IsDominatingSet (D : Set V) :=
    (isNearIndepDominatingSet_def G (D : Set V)).mp hD |>.1
  have hDdeg : ∀ v : ↑(D : Set V), (G.induce (D : Set V)).degree v ≤ 1 :=
    (isNearIndepDominatingSet_def G (D : Set V)).mp hD |>.2
  have hcover : (Finset.univ : Finset V) ⊆ D.biUnion fun v ↦ insert v (G.neighborFinset v \ D) := by
    intro w _
    rw [Finset.mem_biUnion]
    by_cases hwD : w ∈ D
    · exact ⟨w, hwD, Finset.mem_insert_self w _⟩
    · obtain ⟨v, hvD, hwv⟩ := (G.isDominatingSet_iff (D : Set V)).mp hDdom w hwD
      refine ⟨v, hvD, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨?_, hwD⟩)⟩
      exact (mem_neighborFinset G v w).mpr hwv.symm
  have hcard1 : Fintype.card V ≤ ∑ v ∈ D, (insert v (G.neighborFinset v \ D)).card := by
    calc Fintype.card V
        = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (D.biUnion fun v ↦ insert v (G.neighborFinset v \ D)).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ D, (insert v (G.neighborFinset v \ D)).card := Finset.card_biUnion_le
  have hterm : ∀ v (hv : v ∈ D),
      (insert v (G.neighborFinset v \ D)).card = 4 - (G.induce (D : Set V)).degree ⟨v, hv⟩ := by
    intro v hv
    have hvnot : v ∉ G.neighborFinset v \ D := fun h ↦
      ((mem_neighborFinset G v v).mp (Finset.mem_sdiff.mp h).1).ne rfl
    rw [Finset.card_insert_of_notMem hvnot, induce_degree_eq_card_neighborFinset_inter G D hv]
    have hsplit : (G.neighborFinset v \ D).card + (G.neighborFinset v ∩ D).card =
        (G.neighborFinset v).card :=
      Finset.card_sdiff_add_card_inter (G.neighborFinset v) D
    rw [card_neighborFinset_eq_degree, hcubic.isRegularOfDegree.degree_eq v] at hsplit
    omega
  have hsum_eq : ∑ v ∈ D, (insert v (G.neighborFinset v \ D)).card =
      ∑ v : ↑(D : Set V), (4 - (G.induce (D : Set V)).degree v) := by
    refine Finset.sum_bij (fun v hv ↦ (⟨v, hv⟩ : ↑(D : Set V)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, hv, rfl⟩)
      (fun v hv ↦ hterm v hv)
  have hpart : (Finset.univ : Finset ↑(D : Set V)) =
      (G.induce (D : Set V)).degreeEqFinset 0 ∪ (G.induce (D : Set V)).degreeEqFinset 1 := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, mem_degreeEqFinset, true_iff]
    have := hDdeg v
    omega
  have hdisj : Disjoint ((G.induce (D : Set V)).degreeEqFinset 0)
      ((G.induce (D : Set V)).degreeEqFinset 1) := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    rw [mem_degreeEqFinset] at h0 h1
    omega
  have hsum_split : ∑ v : ↑(D : Set V), (4 - (G.induce (D : Set V)).degree v) =
      4 * (G.induce (D : Set V)).countDegree 0 + 3 * (G.induce (D : Set V)).countDegree 1 := by
    rw [hpart, Finset.sum_union hdisj]
    have h0 : ∑ v ∈ (G.induce (D : Set V)).degreeEqFinset 0,
        (4 - (G.induce (D : Set V)).degree v) =
        4 * (G.induce (D : Set V)).countDegree 0 := by
      have hc : ∑ v ∈ (G.induce (D : Set V)).degreeEqFinset 0,
          (4 - (G.induce (D : Set V)).degree v) =
          ∑ _v ∈ (G.induce (D : Set V)).degreeEqFinset 0, 4 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(mem_degreeEqFinset _ 0 v).mp hv]
      rw [hc, Finset.sum_const, countDegree_def, smul_eq_mul, mul_comm]
    have h1 : ∑ v ∈ (G.induce (D : Set V)).degreeEqFinset 1,
        (4 - (G.induce (D : Set V)).degree v) =
        3 * (G.induce (D : Set V)).countDegree 1 := by
      have hc : ∑ v ∈ (G.induce (D : Set V)).degreeEqFinset 1,
          (4 - (G.induce (D : Set V)).degree v) =
          ∑ _v ∈ (G.induce (D : Set V)).degreeEqFinset 1, 3 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(mem_degreeEqFinset _ 1 v).mp hv]
      rw [hc, Finset.sum_const, countDegree_def, smul_eq_mul, mul_comm]
    rw [h0, h1]
  omega

/-- Reduction of the independent-domination-to-domination ratio bound: if a cubic graph `G`
satisfies $14 i(G) \le 5 |V(G)|$, then $4 i(G) \le 5 \gamma(G)$. -/
theorem four_mul_indepDominationNumber_le_five_mul_dominationNumber_of_bound
    [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) (hbound : 14 * G.indepDominationNumber ≤ 5 * Fintype.card V) :
    4 * G.indepDominationNumber ≤ 5 * G.dominationNumber := by
  classical
  obtain ⟨D, _, hDcard, hDnear⟩ := exists_min_domSet_isNearIndepDominatingSet G hcubic
  have hDdeg : ∀ v : ↑(D : Set V), (G.induce (D : Set V)).degree v ≤ 1 :=
    (isNearIndepDominatingSet_def G (D : Set V)).mp hDnear |>.2
  have hsum : (G.induce (D : Set V)).countDegree 0 + (G.induce (D : Set V)).countDegree 1 =
      G.dominationNumber := by
    have hs := (G.induce (D : Set V)).sum_countDegree_eq_card hDdeg
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
    have hcardD : Fintype.card ↑(D : Set V) = D.card := by convert Fintype.card_coe D
    omega
  have hnear := two_mul_indepDominationNumber_le_of_isNearIndepDominatingSet G hcubic D hDnear
  have hcard := card_le_four_mul_add_three_mul_of_isNearIndepDominatingSet G hcubic D hDnear
  by_cases hcmp : (G.induce (D : Set V)).countDegree 1 ≤ (G.induce (D : Set V)).countDegree 0
  · omega
  · omega

/-- Rational form of the ratio bound reduction: for any nonempty cubic graph `G` satisfying
$14 i(G) \le 5 |V(G)|$, one has $i(G) / \gamma(G) \le 5 / 4$. -/
theorem indepDominationNumber_div_dominationNumber_le_of_bound
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite]
    (hcubic : IsCubic G) (hbound : 14 * G.indepDominationNumber ≤ 5 * Fintype.card V) :
    (G.indepDominationNumber : ℚ) / (G.dominationNumber : ℚ) ≤ 5 / 4 := by
  have hpos : (0 : ℚ) < G.dominationNumber := by
    exact_mod_cast (show 0 < G.dominationNumber by
      have := G.one_le_dominationNumber_of_nonempty
      omega)
  have h4 : (4 : ℚ) * G.indepDominationNumber ≤ 5 * G.dominationNumber := by
    exact_mod_cast four_mul_indepDominationNumber_le_five_mul_dominationNumber_of_bound
      G hcubic hbound
  rw [div_le_iff₀ hpos]
  linarith

end NearIndepDomination

end Papers.arxiv_2112_11720
