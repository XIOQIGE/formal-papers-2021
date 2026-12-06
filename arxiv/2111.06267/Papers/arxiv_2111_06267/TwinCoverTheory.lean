module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.NeighborhoodDiversityTheory

/-!
# Section 3 (Theory): Twin-Cover Clique Lemmas, Counterexamples, and Repaired ILP

This module formalizes the graph-theoretic core of Section 3 (`main.tex:542–660`) of Gaikwad &
Maity, *The Harmless Set Problem*:

* Structure of maximal cliques `C` outside a twin cover `X`: vertices in `C` are true twins, have
  identical neighborhood in `X`, and experience uniform external `S_X`-degree `|N_{S_X}(C)|`.
* **Lemma 5** (`hslemma5`, `main.tex:591–593`) and **Lemma 6** (`hslemma6`, `main.tex:606–608`).
* Compiling counterexamples documenting three omissions in Section 3 of the paper:
  1. `hslemma6_literal_counterexample`: the literal backward direction of Lemma 6 fails unless
     minimum-threshold vertices of `C` are chosen preferentially.
  2. `tc_ilp_missing_cap_counterexample`: equation `(646)` omits the upper cap `|C|` on each
     clique's contribution.
  3. `tc_ilp_missing_intraX_counterexample`: equation `(647)` omits intra-`X` neighbors
     `|N_X(u) ∩ S_X|`.
* Repaired ILP equivalence (`tc_ilp_characterization`) for a fixed twin cover `X` and `S_X ⊆ X`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

/-! ### Outside cliques and uniform `S_X`-neighborhoods -/

section OutsideCliques

/-- A finite nonempty subset `C ⊆ V \ X` is an *outside clique component* of `G` with respect to
`X` if `C` induces a clique and is closed under adjacency inside `V \ X`. -/
structure IsOutsideClique {V : Type*} (G : SimpleGraph V) (X C : Finset V) : Prop where
  nonempty : C.Nonempty
  notMem_X : ∀ u ∈ C, u ∉ X
  clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v
  closed : ∀ u ∈ C, ∀ v, v ∉ X → G.Adj u v → v ∈ C

/-- Any adjacent pair outside a twin cover `X` are twins (`AreTwins`) in `G`. -/
theorem areTwins_of_outside_adj {V : Type*} {G : SimpleGraph V} {X : Set V}
    (htc : IsTwinCover G X) {u v : V} (hu : u ∉ X) (hv : v ∉ X) (hadj : G.Adj u v) :
    G.AreTwins u v := by
  rcases htc hadj with h | h | htw
  · exact absurd h hu
  · exact absurd h hv
  · exact htw

/-- Vertices in an outside clique component have identical neighbors inside `X`. -/
theorem outsideClique_adj_X_iff {V : Type*} {G : SimpleGraph V} {X : Finset V}
    (htc : IsTwinCover G (X : Set V)) {C : Finset V} (hC : IsOutsideClique G X C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) {w : V} (hw : w ∈ X) :
    G.Adj u w ↔ G.Adj v w := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hadj : G.Adj u v := hC.clique u hu v hv huv
    have htw := areTwins_of_outside_adj htc (hC.notMem_X u hu) (hC.notMem_X v hv) hadj
    have hwu : w ≠ u := fun h => hC.notMem_X u hu (h ▸ hw)
    have hwv : w ≠ v := fun h => hC.notMem_X v hv (h ▸ hw)
    exact htw.adj_iff hwu hwv

/-- Exact degree formula for any `u ∈ C` in an outside clique component `C` relative to `X`:
`degIn G S u = (S ∩ C).card - [u ∈ S] + |N_G(r) ∩ (S ∩ X)|` for any fixed `r ∈ C`. -/
theorem degIn_outsideClique_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X C S : Finset V}
    (htc : IsTwinCover G (X : Set V)) (hC : IsOutsideClique G X C)
    {r u : V} (hr : r ∈ C) (hu : u ∈ C) :
    degIn G S u =
      (S ∩ C).card - (if u ∈ S then 1 else 0) +
        ((S ∩ X).filter fun w => G.Adj r w).card := by
  classical
  rw [degIn_eq_card_filter]
  have hpart :
      S.filter (fun w => G.Adj u w) =
        ((S ∩ C).erase u) ∪ ((S ∩ X).filter fun w => G.Adj r w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨hwS, hadj⟩
      by_cases hwX : w ∈ X
      · exact Or.inr ⟨⟨hwS, hwX⟩, (outsideClique_adj_X_iff htc hC hu hr hwX).mp hadj⟩
      · exact Or.inl ⟨hadj.ne.symm, hwS, hC.closed u hu w hwX hadj⟩
    · rintro (⟨hne, hwS, hwC⟩ | ⟨⟨hwS, hwX⟩, hadj⟩)
      · exact ⟨hwS, hC.clique u hu w hwC hne.symm⟩
      · exact ⟨hwS, (outsideClique_adj_X_iff htc hC hu hr hwX).mpr hadj⟩
  have hdisj : Disjoint ((S ∩ C).erase u) ((S ∩ X).filter fun w => G.Adj r w) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwC : w ∈ C := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw1)).2
    have hwX : w ∈ X := (Finset.mem_inter.mp (Finset.mem_filter.mp hw2).1).2
    exact hC.notMem_X w hwC hwX
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases huS : u ∈ S
  · have huSC : u ∈ S ∩ C := Finset.mem_inter.mpr ⟨huS, hu⟩
    simp only [huS, ↓reduceIte]
    exact Finset.card_erase_of_mem huSC
  · have huSC : u ∉ S ∩ C := fun h => huS (Finset.mem_inter.mp h).1
    simp only [huS, ↓reduceIte, Nat.sub_zero]
    rw [Finset.erase_eq_of_notMem huSC]

end OutsideCliques

/-! ### Lemmas 5 and 6 and capacity formula (Section 3, `main.tex:584–622`) -/

section CliqueLemmas

/-- Exact maximum number of vertices a harmless set `S` with fixed `S ∩ X` (giving external
neighbor count `nsx = |N_{S_X}(C)|`) can select from an outside clique `C` of size `size`,
minimum threshold `thr`, and minimum-threshold multiplicity `alpha`.
Corresponds to Lemmas 5 & 6 (`main.tex:591–608`) together with the clique size cap `|C|`. -/
@[expose] def tcCliqueCap (thr alpha nsx size : ℕ) : ℕ :=
  min size (if thr < alpha + nsx then thr - nsx - 1 else thr - nsx)

/-- Equation lemma for `tcCliqueCap`. -/
theorem tcCliqueCap_def (thr alpha nsx size : ℕ) :
    tcCliqueCap thr alpha nsx size =
      min size (if thr < alpha + nsx then thr - nsx - 1 else thr - nsx) := rfl

/-- **Lemma 5** (`hslemma5`, `main.tex:591–593`): If `C ∈ 𝒞_>` (i.e., `thr < alpha + nsx`), then
every vertex `u ∈ C` has fewer than `t u` neighbors in `S` if and only if
`|S ∩ C| ≤ thr - nsx - 1` (and `nsx + 1 ≤ thr`). -/
theorem hslemma5 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X C S : Finset V} (htc : IsTwinCover G (X : Set V)) (hC : IsOutsideClique G X C)
    (t : V → ℕ) {r : V} (hr : r ∈ C)
    (hgt : classThreshold t C hC.nonempty <
      classMinCount t C hC.nonempty + ((S ∩ X).filter fun w => G.Adj r w).card) :
    (∀ u ∈ C, degIn G S u < t u) ↔
      ((S ∩ X).filter fun w => G.Adj r w).card + 1 ≤ classThreshold t C hC.nonempty ∧
      (S ∩ C).card ≤
        classThreshold t C hC.nonempty - ((S ∩ X).filter fun w => G.Adj r w).card - 1 := by
  set thr := classThreshold t C hC.nonempty
  set alpha := classMinCount t C hC.nonempty
  set nsx := ((S ∩ X).filter fun w => G.Adj r w).card
  constructor
  · intro hsat
    have hnsx_lt : nsx + 1 ≤ thr := by
      obtain ⟨u₀, hu₀C, htu₀⟩ := exists_mem_classThreshold t C hC.nonempty
      have hdeg := degIn_outsideClique_eq (S := S) htc hC hr hu₀C
      have hlt := hsat u₀ hu₀C
      rw [htu₀, hdeg] at hlt
      omega
    refine ⟨hnsx_lt, ?_⟩
    by_contra hbig
    have hge : thr - nsx ≤ (S ∩ C).card := by omega
    by_cases heq : (S ∩ C).card = thr - nsx
    · have hex : ∃ u₀ ∈ C, u₀ ∉ S ∧ t u₀ = thr := by
        by_contra hnone
        push Not at hnone
        have hsub : C.filter (fun v => t v = thr) ⊆ S ∩ C := by
          intro v hv
          obtain ⟨hvC, htv⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_inter.mpr ⟨by_contra fun hvS => hnone v hvC hvS htv, hvC⟩
        have hle := Finset.card_le_card hsub
        change alpha ≤ (S ∩ C).card at hle
        omega
      obtain ⟨u₀, hu₀C, hu₀S, htu₀⟩ := hex
      have hdeg := degIn_outsideClique_eq (S := S) htc hC hr hu₀C
      simp only [hu₀S, ↓reduceIte, Nat.sub_zero] at hdeg
      have hlt := hsat u₀ hu₀C
      rw [htu₀, hdeg] at hlt
      omega
    · obtain ⟨u₀, hu₀C, htu₀⟩ := exists_mem_classThreshold t C hC.nonempty
      have hdeg := degIn_outsideClique_eq (S := S) htc hC hr hu₀C
      have hlt := hsat u₀ hu₀C
      rw [htu₀, hdeg] at hlt
      by_cases hu₀S : u₀ ∈ S
      · simp only [hu₀S, ↓reduceIte] at hlt; omega
      · simp only [hu₀S, ↓reduceIte, Nat.sub_zero] at hlt; omega
  · rintro ⟨hnsx_lt, hcap⟩ u huC
    have hdeg := degIn_outsideClique_eq (S := S) htc hC hr huC
    have hle_deg : degIn G S u ≤ (S ∩ C).card + nsx := by
      rw [hdeg]; split_ifs <;> omega
    have hthr_le : thr ≤ t u := classThreshold_le t C hC.nonempty huC
    omega

/-- Literal counterexample to the backward direction of **Lemma 6** (`hslemma6`,
`main.tex:606–608`): take `K_3` on `Fin 3`, twin cover `X = ∅`, thresholds `t = ![2, 2, 3]`,
and `S = {0, 2}`. Then `C = {0, 1, 2}` lies in `𝒞_≤` (`alpha = 2 ≤ t(C) - 0 = 2`) and
`|S ∩ C| = 2 ≤ t(C) - 0`, yet vertex `1 ∉ S` has `t(1) = 2` and `degIn K_3 S 1 = 2`,
violating the threshold condition. -/
theorem hslemma6_literal_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let t : Fin 3 → ℕ := ![2, 2, 3]
    let S : Finset (Fin 3) := {0, 2}
    let C : Finset (Fin 3) := Finset.univ
    IsOutsideClique G ∅ C ∧
    classMinCount t C ⟨0, Finset.mem_univ _⟩ ≤ classThreshold t C ⟨0, Finset.mem_univ _⟩ ∧
    (S ∩ C).card ≤ classThreshold t C ⟨0, Finset.mem_univ _⟩ ∧
    ¬ (degIn G S 1 < t 1) := by
  refine ⟨⟨⟨0, Finset.mem_univ _⟩, fun _ _ => by simp, fun u _ v _ huv => huv,
    fun _ _ v _ _ => Finset.mem_univ v⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [degIn_eq_card_filter]; decide

/-- **Repaired Lemma 6** (`hslemma6`, `main.tex:606–608`): If `C ∈ 𝒞_≤` (i.e.
`alpha + nsx ≤ thr`), then `∀ u ∈ C, degIn G S u < t u` holds forward whenever
`|S ∩ C| ≤ thr - nsx`, and backward provided that whenever `|S ∩ C| = thr - nsx` all
minimum-threshold vertices of `C` belong to `S`. -/
theorem hslemma6 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X C S : Finset V} (htc : IsTwinCover G (X : Set V)) (hC : IsOutsideClique G X C)
    (t : V → ℕ) {r : V} (hr : r ∈ C)
    (hle : classMinCount t C hC.nonempty + ((S ∩ X).filter fun w => G.Adj r w).card ≤
      classThreshold t C hC.nonempty) :
    (∀ u ∈ C, degIn G S u < t u) ↔
      (S ∩ C).card ≤ classThreshold t C hC.nonempty - ((S ∩ X).filter fun w => G.Adj r w).card ∧
      ((S ∩ C).card = classThreshold t C hC.nonempty - ((S ∩ X).filter fun w => G.Adj r w).card →
        ∀ u ∈ C, t u = classThreshold t C hC.nonempty → u ∈ S) := by
  set thr := classThreshold t C hC.nonempty
  set nsx := ((S ∩ X).filter fun w => G.Adj r w).card
  constructor
  · intro hsat
    have hcard_le : (S ∩ C).card ≤ thr - nsx := by
      obtain ⟨u₀, hu₀C, htu₀⟩ := exists_mem_classThreshold t C hC.nonempty
      have hdeg := degIn_outsideClique_eq (S := S) htc hC hr hu₀C
      have hlt := hsat u₀ hu₀C
      rw [htu₀, hdeg] at hlt
      by_cases hu₀S : u₀ ∈ S
      · simp only [hu₀S, ↓reduceIte] at hlt; omega
      · simp only [hu₀S, ↓reduceIte, Nat.sub_zero] at hlt; omega
    refine ⟨hcard_le, ?_⟩
    intro heq u huC htu
    by_contra huS
    have hdeg := degIn_outsideClique_eq (S := S) htc hC hr huC
    simp only [huS, ↓reduceIte, Nat.sub_zero] at hdeg
    have hlt := hsat u huC
    have halpha : 1 ≤ classMinCount t C hC.nonempty := one_le_classMinCount t C hC.nonempty
    rw [htu, hdeg] at hlt
    omega
  · rintro ⟨hcard_le, hmin⟩ u huC
    have hdeg := degIn_outsideClique_eq (S := S) htc hC hr huC
    have hthr_le : thr ≤ t u := classThreshold_le t C hC.nonempty huC
    have halpha : 1 ≤ classMinCount t C hC.nonempty := one_le_classMinCount t C hC.nonempty
    by_cases hstrict : (S ∩ C).card < thr - nsx
    · have hle_deg : degIn G S u ≤ (S ∩ C).card + nsx := by
        rw [hdeg]; split_ifs <;> omega
      omega
    · have heq : (S ∩ C).card = thr - nsx := by omega
      by_cases htu : t u = thr
      · have huS := hmin heq u huC htu
        simp only [huS, ↓reduceIte] at hdeg
        omega
      · have hle_deg : degIn G S u ≤ (S ∩ C).card + nsx := by
          rw [hdeg]; split_ifs <;> omega
        omega

/-- Unified forward necessity for any outside clique `C`: if every vertex of `C` satisfies its
threshold under `S`, then `nsx + 1 ≤ thr` and `|S ∩ C| ≤ tcCliqueCap thr alpha nsx C.card`. -/
theorem outsideClique_cap_of_harmless {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {X C S : Finset V} (htc : IsTwinCover G (X : Set V)) (hC : IsOutsideClique G X C)
    (t : V → ℕ) {r : V} (hr : r ∈ C)
    (hsat : ∀ u ∈ C, degIn G S u < t u) :
    ((S ∩ X).filter fun w => G.Adj r w).card + 1 ≤ classThreshold t C hC.nonempty ∧
    (S ∩ C).card ≤ tcCliqueCap (classThreshold t C hC.nonempty) (classMinCount t C hC.nonempty)
      ((S ∩ X).filter fun w => G.Adj r w).card C.card := by
  have hle_C : (S ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  by_cases hgt : classThreshold t C hC.nonempty <
      classMinCount t C hC.nonempty + ((S ∩ X).filter fun w => G.Adj r w).card
  · obtain ⟨hnsx, hcap⟩ := (hslemma5 htc hC t hr hgt).mp hsat
    refine ⟨hnsx, ?_⟩
    simp only [tcCliqueCap, hgt, ↓reduceIte]
    exact le_min hle_C hcap
  · have hle : classMinCount t C hC.nonempty + ((S ∩ X).filter fun w => G.Adj r w).card ≤
        classThreshold t C hC.nonempty := by omega
    obtain ⟨hcap, _⟩ := (hslemma6 htc hC t hr hle).mp hsat
    have halpha : 1 ≤ classMinCount t C hC.nonempty := one_le_classMinCount t C hC.nonempty
    refine ⟨by omega, ?_⟩
    simp only [tcCliqueCap, hgt, ↓reduceIte]
    exact le_min hle_C hcap

/-- Existence of a greedy subset `SC ⊆ C` of cardinality `k ≤ tcCliqueCap` satisfying all vertex
thresholds of an outside clique `C`, assuming `nsx + 1 ≤ thr`. -/
theorem outsideClique_exists_greedy_subset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {X C S_X : Finset V} (hC : IsOutsideClique G X C)
    (t : V → ℕ) {r : V}
    (hnsx : ((S_X.filter fun w => G.Adj r w).card) + 1 ≤ classThreshold t C hC.nonempty)
    {k : ℕ}
    (hk : k ≤ tcCliqueCap (classThreshold t C hC.nonempty) (classMinCount t C hC.nonempty)
      ((S_X.filter fun w => G.Adj r w).card) C.card) :
    ∃ SC ⊆ C, SC.card = k ∧
      ∀ u ∈ C, (SC.card - (if u ∈ SC then 1 else 0) +
        (S_X.filter fun w => G.Adj r w).card) < t u := by
  classical
  set thr := classThreshold t C hC.nonempty
  set alpha := classMinCount t C hC.nonempty
  set nsx := (S_X.filter fun w => G.Adj r w).card
  let M : Finset V := C.filter fun v => t v = thr
  have hMC : M ⊆ C := Finset.filter_subset _ _
  have hMcard : M.card = alpha := rfl
  by_cases hgt : thr < alpha + nsx
  · simp only [tcCliqueCap, hgt, ↓reduceIte] at hk
    have hk_le_C : k ≤ C.card := hk.trans (min_le_left _ _)
    have hk_le_cap : k ≤ thr - nsx - 1 := hk.trans (min_le_right _ _)
    obtain ⟨SC, hSCC, hSCcard⟩ := Finset.exists_subset_card_eq hk_le_C
    refine ⟨SC, hSCC, hSCcard, fun u huC => ?_⟩
    have htu : thr ≤ t u := classThreshold_le t C hC.nonempty huC
    omega
  · simp only [tcCliqueCap, hgt, ↓reduceIte] at hk
    have hk_le_C : k ≤ C.card := hk.trans (min_le_left _ _)
    have hk_le_cap : k ≤ thr - nsx := hk.trans (min_le_right _ _)
    by_cases hle_k : alpha ≤ k
    · have hk_rem : k - alpha ≤ (C \ M).card := by
        rw [Finset.card_sdiff_of_subset hMC, hMcard]; omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hk_rem
      have hdisj : Disjoint M R :=
        Finset.disjoint_sdiff.mono_right hRsub
      refine ⟨M ∪ R, Finset.union_subset hMC (hRsub.trans Finset.sdiff_subset), ?_,
        fun u huC => ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hMcard, hRcard]; omega
      · have hlen : (M ∪ R).card = k := by
          rw [Finset.card_union_of_disjoint hdisj, hMcard, hRcard]; omega
        rw [hlen]
        have htu : thr ≤ t u := classThreshold_le t C hC.nonempty huC
        by_cases htu_eq : t u = thr
        · have huM : u ∈ M := Finset.mem_filter.mpr ⟨huC, htu_eq⟩
          have huMR : u ∈ M ∪ R := Finset.mem_union_left R huM
          simp only [huMR, ↓reduceIte]
          omega
        · have halpha_pos : 1 ≤ alpha := one_le_classMinCount t C hC.nonempty
          split_ifs <;> omega
    · obtain ⟨SC, hSCC, hSCcard⟩ := Finset.exists_subset_card_eq hk_le_C
      refine ⟨SC, hSCC, hSCcard, fun u huC => ?_⟩
      have htu : thr ≤ t u := classThreshold_le t C hC.nonempty huC
      omega

end CliqueLemmas

/-! ### Counterexamples for omitted terms in Section 3's ILP (`main.tex:642–650`) -/

section ILPCounterexamples

/-- Counterexample showing equation `(646)` of Section 3 (`main.tex:646`) requires the clique-size
upper bound `|C|`: take `K_3` on `Fin 3`, twin cover `X = {0, 1}`, single outside clique
`C = {2}`, thresholds `t = ![3, 3, 2]`, and fixed `S_X = ∅`. Because `C ∈ 𝒞_≤` with `t(C) = 2`
and `|N_{S_X}(C)| = 0`, the literal un-capped ILP `(646)–(647)` allows `x_0 = 2 ≤ t(C)` with
`2 < t(0) = t(1) = 3`, whereas `|C| = 1` prevents any harmless set `S` with `S ∩ X = ∅` from
having cardinality `2`. -/
theorem tc_ilp_missing_cap_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let X : Finset (Fin 3) := {0, 1}
    let C : Finset (Fin 3) := {2}
    let t : Fin 3 → ℕ := ![3, 3, 2]
    IsTwinCover G (X : Set (Fin 3)) ∧
    IsOutsideClique G X C ∧
    (2 : ℕ) ≤ classThreshold t C ⟨2, Finset.mem_singleton_self 2⟩ ∧
    2 < t 0 ∧ 2 < t 1 ∧
    ¬ ∃ S : Finset (Fin 3), S ∩ X = ∅ ∧ IsHarmlessSet G t S ∧ 2 ≤ S.card := by
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · refine ⟨⟨2, Finset.mem_singleton_self 2⟩, fun u hu => by
      simp only [Finset.mem_singleton] at hu; subst hu; decide,
      fun u hu v hv huv => by
        simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv,
      fun u hu v hvX _ => by
        fin_cases v <;> simp_all⟩
  · rintro ⟨S, hSX, _, hcard⟩
    have hsub : S ⊆ ({2} : Finset (Fin 3)) := by
      intro v hv
      fin_cases v
      · exfalso
        have : (0 : Fin 3) ∈ S ∩ ({0, 1} : Finset (Fin 3)) :=
          Finset.mem_inter.mpr ⟨hv, by decide⟩
        rw [hSX] at this; exact Finset.notMem_empty _ this
      · exfalso
        have : (1 : Fin 3) ∈ S ∩ ({0, 1} : Finset (Fin 3)) :=
          Finset.mem_inter.mpr ⟨hv, by decide⟩
        rw [hSX] at this; exact Finset.notMem_empty _ this
      · exact Finset.mem_singleton_self 2
    have := Finset.card_le_card hsub
    simp at this
    omega

/-- Counterexample showing equation `(647)` of Section 3 (`main.tex:647`) requires subtracting
intra-`X` neighbors `|N_X(u) ∩ S_X|`: take the 4-cycle `0-1-3-2-0` on `Fin 4`, twin cover
`X = {0, 1, 3}`, single outside clique `C = {2}`, thresholds `t ≡ 2`, and `S_X = {1}`. Setting
`x_0 = 1` satisfies `x_0 ≤ |C| = 1` and the literal constraint `x_0 = 1 < 2 = t(0), t(3)`, yet
`S = {1, 2}` has `degIn G S 0 = |{1, 2}| = 2 ≮ 2 = t(0)` so no harmless set `S` with
`S ∩ X = {1}` has size `2`. -/
theorem tc_ilp_missing_intraX_counterexample :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun u v =>
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
    let X : Finset (Fin 4) := {0, 1, 3}
    let C : Finset (Fin 4) := {2}
    let S_X : Finset (Fin 4) := {1}
    let t : Fin 4 → ℕ := fun _ => 2
    IsTwinCover G (X : Set (Fin 4)) ∧
    IsOutsideClique G X C ∧
    1 < t 0 ∧ 1 < t 3 ∧
    ¬ ∃ S : Finset (Fin 4), S ∩ X = S_X ∧ IsHarmlessSet G t S ∧ 2 ≤ S.card := by
  refine ⟨?_, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.fromRel]
  · refine ⟨⟨2, Finset.mem_singleton_self 2⟩, fun u hu => by
      simp only [Finset.mem_singleton] at hu; subst hu; decide,
      fun u hu v hv huv => by
        simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv,
      fun u hu v hvX _ => by
        fin_cases v <;> simp_all⟩
  · rintro ⟨S, hSX, hS, hcard⟩
    have h1S : (1 : Fin 4) ∈ S := by
      have : (1 : Fin 4) ∈ S ∩ ({0, 1, 3} : Finset (Fin 4)) := by rw [hSX]; decide
      exact (Finset.mem_inter.mp this).1
    have h0S : (0 : Fin 4) ∉ S := fun h => by
      have : (0 : Fin 4) ∈ S ∩ ({0, 1, 3} : Finset (Fin 4)) := Finset.mem_inter.mpr ⟨h, by decide⟩
      rw [hSX] at this; exact absurd this (by decide)
    have h3S : (3 : Fin 4) ∉ S := fun h => by
      have : (3 : Fin 4) ∈ S ∩ ({0, 1, 3} : Finset (Fin 4)) := Finset.mem_inter.mpr ⟨h, by decide⟩
      rw [hSX] at this; exact absurd this (by decide)
    have h2S : (2 : Fin 4) ∈ S := by
      by_contra h2
      have hsub : S ⊆ ({1} : Finset (Fin 4)) := by
        intro v hv
        fin_cases v <;> simp_all
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hlt := hS 0
    rw [degIn_eq_card_filter] at hlt
    have hsub : ({1, 2} : Finset (Fin 4)) ⊆ S.filter (fun w =>
        (SimpleGraph.fromRel fun u v : Fin 4 =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)).Adj 0 w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1S, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h2S, by decide⟩
    have h2le : 2 ≤ (S.filter (fun w =>
        (SimpleGraph.fromRel fun u v : Fin 4 =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
            (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)).Adj 0 w)).card := by
      calc (2 : ℕ) = ({1, 2} : Finset (Fin 4)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
    have hlt' : (S.filter (fun w =>
        (SimpleGraph.fromRel fun u v : Fin 4 =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
            (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0)).Adj 0 w)).card < 2 :=
      hlt
    omega

end ILPCounterexamples

/-! ### Repaired Twin-Cover ILP Characterization (Section 3) -/

section TCILPCharacterization

/-- Water-filling lemma: any `x ≤ ∑ q ∈ s, cap q` can be split as `x = ∑ q ∈ s, y q` with
`y q ≤ cap q` for every `q ∈ s`. -/
theorem exists_split_le_sum {ι : Type*} (s : Finset ι) (cap : ι → ℕ)
    {x : ℕ} (hx : x ≤ ∑ q ∈ s, cap q) :
    ∃ y : ι → ℕ, (∀ q ∈ s, y q ≤ cap q) ∧ ∑ q ∈ s, y q = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty, Nat.le_zero] at hx
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [hx]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    let ya := min x (cap a)
    have hrem : x - ya ≤ ∑ q ∈ s, cap q := by omega
    obtain ⟨y', hy'_le, hy'_sum⟩ := ih hrem
    refine ⟨fun q => if q = a then ya else y' q, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · simp [ya]
      · have hne : q ≠ a := fun h => ha (h ▸ hqs)
        simp only [hne, ↓reduceIte]
        exact hy'_le q hqs
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hcongr : ∑ q ∈ s, (if q = a then ya else y' q) = ∑ q ∈ s, y' q :=
        Finset.sum_congr rfl fun q hq => by
          have hne : q ≠ a := fun h => ha (h ▸ hq)
          simp [hne]
      rw [hcongr, hy'_sum]
      omega

/-- Structured finite twin-cover decomposition of `G`: a twin cover `X`, a partition of `V \ X`
into `m` outside clique components `clique q` (with canonical representatives `cliqueRep q`),
and a partition of those cliques into `t` twin classes (`classOf : Fin m → Fin t`) according to
their common neighborhood in `X` (`classRep : Fin t → Fin m`). -/
structure FinTwinCoverDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m t : ℕ) where
  /-- The twin cover subset of vertices. -/
  X : Finset V
  isTwinCover : IsTwinCover G (X : Set V)
  /-- Outside clique components indexed by `Fin m`. -/
  clique : Fin m → Finset V
  /-- Canonical representative of each outside clique. -/
  cliqueRep : Fin m → V
  cliqueRep_mem : ∀ q, cliqueRep q ∈ clique q
  isOutsideClique : ∀ q, IsOutsideClique G X (clique q)
  pairwiseDisjoint : Pairwise fun q₁ q₂ => Disjoint (clique q₁) (clique q₂)
  cover_outside : ∀ v, v ∉ X → ∃ q, v ∈ clique q
  /-- Twin-class index assigned to each outside clique. -/
  classOf : Fin m → Fin t
  /-- Canonical clique representative for each twin class. -/
  classRep : Fin t → Fin m
  classOf_classRep : ∀ j, classOf (classRep j) = j
  same_X_nb : ∀ q w, w ∈ X → (G.Adj (cliqueRep q) w ↔ G.Adj (cliqueRep (classRep (classOf q))) w)

/-- **Repaired Section 3 ILP Characterization**: For a fixed twin cover `X` (with decomposition `D`)
and fixed intersection `S_X ⊆ X`, there exists a harmless set `S` with `S ∩ X = S_X` and
`|S| ≥ target` if and only if:
1. every clique `q` satisfies `|N_{S_X}(clique q)| + 1 ≤ t(clique q)`, and
2. there exists an integer vector `x : Fin t → ℕ` such that:
   - `x j ≤ ∑_{q : classOf q = j} tcCliqueCap (t(clique q)) (α(clique q)) |N_{S_X}(j)| |clique q|`
     for every twin class `j : Fin t`,
   - `|N_X(w) ∩ S_X| + ∑_{j : rep j ~ w} x j < t w` for every `w ∈ X`, and
   - `target ≤ S_X.card + ∑ j, x j`. -/
theorem tc_ilp_characterization {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m t : ℕ}
    (D : FinTwinCoverDecomp G m t) (thrFn : V → ℕ)
    {S_X : Finset V} (hSX : S_X ⊆ D.X) (target : ℕ) :
    (∃ S : Finset V, S ∩ D.X = S_X ∧ IsHarmlessSet G thrFn S ∧ target ≤ S.card) ↔
      (∀ q : Fin m,
        (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card + 1 ≤
          classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty) ∧
      ∃ x : Fin t → ℕ,
        (∀ j : Fin t,
          x j ≤ ∑ q ∈ Finset.univ.filter (fun q => D.classOf q = j),
            tcCliqueCap
              (classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty)
              (classMinCount thrFn (D.clique q) (D.isOutsideClique q).nonempty)
              (S_X.filter fun w => G.Adj (D.cliqueRep (D.classRep j)) w).card
              (D.clique q).card) ∧
        (∀ w ∈ D.X,
          (S_X.filter fun u => G.Adj w u).card +
            ∑ j ∈ Finset.univ.filter (fun j => G.Adj (D.cliqueRep (D.classRep j)) w), x j <
              thrFn w) ∧
        target ≤ S_X.card + ∑ j : Fin t, x j := by
  classical
  have hnsx_eq : ∀ q : Fin m,
      (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card =
      (S_X.filter fun w => G.Adj (D.cliqueRep (D.classRep (D.classOf q))) w).card := fun q => by
    congr 1
    ext w
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hw
    exact D.same_X_nb q w (hSX hw)
  constructor
  · rintro ⟨S, hSX_eq, hharmless, hcard⟩
    have hclq_cap : ∀ q : Fin m,
        (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card + 1 ≤
          classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty ∧
        (S ∩ D.clique q).card ≤ tcCliqueCap
          (classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty)
          (classMinCount thrFn (D.clique q) (D.isOutsideClique q).nonempty)
          (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card (D.clique q).card := fun q => by
      have := outsideClique_cap_of_harmless D.isTwinCover (D.isOutsideClique q) thrFn
        (D.cliqueRep_mem q) (fun u _ => hharmless u)
      simpa [hSX_eq] using this
    let x : Fin t → ℕ := fun j =>
      ∑ q ∈ Finset.univ.filter (fun q => D.classOf q = j), (S ∩ D.clique q).card
    refine ⟨fun q => (hclq_cap q).1, x, ?_, ?_, ?_⟩
    · intro j
      refine Finset.sum_le_sum fun q hq => ?_
      have hqj : D.classOf q = j := (Finset.mem_filter.mp hq).2
      have h := (hclq_cap q).2
      rwa [hnsx_eq q, hqj] at h
    · intro w hwX
      have hdeg := hharmless w
      rw [degIn_eq_card_filter] at hdeg
      have hpart :
          S.filter (fun u => G.Adj w u) =
            (S_X.filter fun u => G.Adj w u) ∪
            (Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) w).biUnion
              (fun q => S ∩ D.clique q) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_inter]
        constructor
        · rintro ⟨huS, hadj⟩
          by_cases huX : u ∈ D.X
          · exact Or.inl ⟨by rw [← hSX_eq]; exact Finset.mem_inter.mpr ⟨huS, huX⟩, hadj⟩
          · obtain ⟨q, huq⟩ := D.cover_outside u huX
            refine Or.inr ⟨q, ?_, huS, huq⟩
            exact (outsideClique_adj_X_iff D.isTwinCover (D.isOutsideClique q)
              (D.cliqueRep_mem q) huq hwX).mpr hadj.symm
        · rintro (⟨huSX, hadj⟩ | ⟨q, hqadj, huS, huq⟩)
          · rw [← hSX_eq] at huSX
            exact ⟨(Finset.mem_inter.mp huSX).1, hadj⟩
          · exact ⟨huS, ((outsideClique_adj_X_iff D.isTwinCover (D.isOutsideClique q)
              (D.cliqueRep_mem q) huq hwX).mp hqadj).symm⟩
      have hdisj_union : Disjoint (S_X.filter fun u => G.Adj w u)
          ((Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) w).biUnion
            (fun q => S ∩ D.clique q)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huX : u ∈ D.X := hSX (Finset.mem_filter.mp hu1).1
        obtain ⟨q, _, huq⟩ := Finset.mem_biUnion.mp hu2
        exact (D.isOutsideClique q).notMem_X u (Finset.mem_inter.mp huq).2 huX
      have hpair : Set.PairwiseDisjoint
          (↑(Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) w) : Set (Fin m))
          (fun q => S ∩ D.clique q) := fun q₁ _ q₂ _ hne =>
        (D.pairwiseDisjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard_eq :
          (S.filter fun u => G.Adj w u).card =
            (S_X.filter fun u => G.Adj w u).card +
            ∑ j ∈ Finset.univ.filter (fun j => G.Adj (D.cliqueRep (D.classRep j)) w), x j := by
        rw [hpart, Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hpair]
        congr 1
        dsimp only [x]
        have hbi_eq :
            Finset.univ.filter (fun q : Fin m => G.Adj (D.cliqueRep q) w) =
            (Finset.univ.filter (fun j : Fin t => G.Adj (D.cliqueRep (D.classRep j)) w)).biUnion
              (fun j => Finset.univ.filter (fun q => D.classOf q = j)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hq; exact ⟨D.classOf q, (D.same_X_nb q w hwX).mp hq, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact (D.same_X_nb q w hwX).mpr hj
        rw [hbi_eq, Finset.sum_biUnion]
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
      have hdeg' : (S.filter fun u => G.Adj w u).card < thrFn w := by
        simpa only [Finset.filter_eq'] using hdeg
      omega
    · have hS_eq : S = S_X ∪ Finset.univ.biUnion (fun q : Fin m => S ∩ D.clique q) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_inter]
        constructor
        · intro huS
          by_cases huX : u ∈ D.X
          · exact Or.inl (by rw [← hSX_eq]; exact Finset.mem_inter.mpr ⟨huS, huX⟩)
          · obtain ⟨q, huq⟩ := D.cover_outside u huX
            exact Or.inr ⟨q, huS, huq⟩
        · rintro (huSX | ⟨q, huS, _⟩)
          · rw [← hSX_eq] at huSX; exact (Finset.mem_inter.mp huSX).1
          · exact huS
      have hdisj_S : Disjoint S_X (Finset.univ.biUnion (fun q : Fin m => S ∩ D.clique q)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨q, _, huq⟩ := Finset.mem_biUnion.mp hu2
        exact (D.isOutsideClique q).notMem_X u (Finset.mem_inter.mp huq).2 (hSX hu1)
      have hpair_S : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
          (fun q => S ∩ D.clique q) := fun q₁ _ q₂ _ hne =>
        (D.pairwiseDisjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hS_card : S.card = S_X.card + ∑ j : Fin t, x j := by
        rw [hS_eq, Finset.card_union_of_disjoint hdisj_S, Finset.card_biUnion hpair_S]
        congr 1
        dsimp only [x]
        exact (Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) D.classOf
          (fun q => (S ∩ D.clique q).card)).symm
      omega
  · rintro ⟨hnsx_all, x, hx_cap, hx_X, hx_target⟩
    have hsplit : ∀ j : Fin t, ∃ y : Fin m → ℕ,
        (∀ q ∈ Finset.univ.filter (fun q => D.classOf q = j),
          y q ≤ tcCliqueCap
            (classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty)
            (classMinCount thrFn (D.clique q) (D.isOutsideClique q).nonempty)
            (S_X.filter fun w => G.Adj (D.cliqueRep (D.classRep j)) w).card
            (D.clique q).card) ∧
        ∑ q ∈ Finset.univ.filter (fun q => D.classOf q = j), y q = x j :=
      fun j => exists_split_le_sum _ _ (hx_cap j)
    choose y hy_le hy_sum using hsplit
    let yq : Fin m → ℕ := fun q => y (D.classOf q) q
    have hyq_cap : ∀ q : Fin m,
        yq q ≤ tcCliqueCap
          (classThreshold thrFn (D.clique q) (D.isOutsideClique q).nonempty)
          (classMinCount thrFn (D.clique q) (D.isOutsideClique q).nonempty)
          (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card (D.clique q).card := fun q => by
      rw [hnsx_eq q]
      exact hy_le (D.classOf q) q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩)
    have hSC_exists : ∀ q : Fin m, ∃ SC ⊆ D.clique q, SC.card = yq q ∧
        ∀ u ∈ D.clique q,
          (SC.card - (if u ∈ SC then 1 else 0) +
            (S_X.filter fun w => G.Adj (D.cliqueRep q) w).card) < thrFn u := fun q =>
      outsideClique_exists_greedy_subset (D.isOutsideClique q) thrFn (hnsx_all q) (hyq_cap q)
    choose SC hSC_sub hSC_card hSC_sat using hSC_exists
    let S : Finset V := S_X ∪ Finset.univ.biUnion SC
    have hSC_disj : Pairwise fun q₁ q₂ => Disjoint (SC q₁) (SC q₂) := fun q₁ q₂ hne =>
      (D.pairwiseDisjoint hne).mono (hSC_sub q₁) (hSC_sub q₂)
    have hSX_disj : Disjoint S_X (Finset.univ.biUnion SC) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨q, _, huq⟩ := Finset.mem_biUnion.mp hu2
      exact (D.isOutsideClique q).notMem_X u (hSC_sub q huq) (hSX hu1)
    have hS_inter_X : S ∩ D.X = S_X := by
      ext u
      simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨huSX | ⟨q, huq⟩, huX⟩
        · exact huSX
        · exact absurd huX ((D.isOutsideClique q).notMem_X u (hSC_sub q huq))
      · intro huSX
        exact ⟨Or.inl huSX, hSX huSX⟩
    have hS_inter_clq : ∀ q : Fin m, S ∩ D.clique q = SC q := fun q => by
      ext u
      simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨huSX | ⟨q', huq'⟩, huq⟩
        · exact absurd (hSX huSX) ((D.isOutsideClique q).notMem_X u huq)
        · by_cases hqq : q' = q
          · rwa [← hqq]
          · exact absurd huq (Finset.disjoint_left.mp (D.pairwiseDisjoint hqq) (hSC_sub q' huq'))
      · intro huSC
        exact ⟨Or.inr ⟨q, huSC⟩, hSC_sub q huSC⟩
    refine ⟨S, hS_inter_X, ?_, ?_⟩
    · intro u
      by_cases huX : u ∈ D.X
      · rw [degIn_eq_card_filter]
        have hpart :
            S.filter (fun w => G.Adj u w) =
              (S_X.filter fun w => G.Adj u w) ∪
              (Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) u).biUnion SC := by
          ext w
          simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hwSX | ⟨q, hwq⟩, hadj⟩
            · exact Or.inl ⟨hwSX, hadj⟩
            · refine Or.inr ⟨q, ?_, hwq⟩
              exact (outsideClique_adj_X_iff D.isTwinCover (D.isOutsideClique q)
                (D.cliqueRep_mem q) (hSC_sub q hwq) huX).mpr hadj.symm
          · rintro (⟨hwSX, hadj⟩ | ⟨q, hqadj, hwq⟩)
            · exact ⟨Or.inl hwSX, hadj⟩
            · exact ⟨Or.inr ⟨q, hwq⟩, ((outsideClique_adj_X_iff D.isTwinCover
                (D.isOutsideClique q) (D.cliqueRep_mem q) (hSC_sub q hwq) huX).mp hqadj).symm⟩
        have hdisj_u : Disjoint (S_X.filter fun w => G.Adj u w)
            ((Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) u).biUnion SC) :=
          hSX_disj.mono (Finset.filter_subset _ _) (Finset.biUnion_subset_biUnion_of_subset_left _
            (Finset.subset_univ _))
        have hpair_u : Set.PairwiseDisjoint
            (↑(Finset.univ.filter fun q : Fin m => G.Adj (D.cliqueRep q) u) : Set (Fin m)) SC :=
          fun q₁ _ q₂ _ hne => hSC_disj hne
        rw [hpart, Finset.card_union_of_disjoint hdisj_u, Finset.card_biUnion hpair_u]
        have hsum_eq :
            ∑ q ∈ Finset.univ.filter (fun q : Fin m => G.Adj (D.cliqueRep q) u), (SC q).card =
            ∑ j ∈ Finset.univ.filter (fun j : Fin t => G.Adj (D.cliqueRep (D.classRep j)) u),
              x j := by
          have h1 : ∀ q, (SC q).card = yq q := hSC_card
          simp_rw [h1]
          have h2 : ∑ j ∈ Finset.univ.filter
                (fun j : Fin t => G.Adj (D.cliqueRep (D.classRep j)) u), x j =
              ∑ j ∈ Finset.univ.filter
                (fun j : Fin t => G.Adj (D.cliqueRep (D.classRep j)) u),
                ∑ q ∈ Finset.univ.filter (fun q => D.classOf q = j), yq q := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hy_sum j]
            exact Finset.sum_congr rfl fun q hq => by
              simp only [yq, (Finset.mem_filter.mp hq).2]
          have hbi_eq :
              Finset.univ.filter (fun q : Fin m => G.Adj (D.cliqueRep q) u) =
              (Finset.univ.filter (fun j : Fin t => G.Adj (D.cliqueRep (D.classRep j)) u)).biUnion
                (fun j => Finset.univ.filter (fun q => D.classOf q = j)) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hq; exact ⟨D.classOf q, (D.same_X_nb q u huX).mp hq, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact (D.same_X_nb q u huX).mpr hj
          rw [h2, hbi_eq, Finset.sum_biUnion]
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
        rw [hsum_eq]
        exact hx_X u huX
      · obtain ⟨q, huq⟩ := D.cover_outside u huX
        have hdeg := degIn_outsideClique_eq (S := S) D.isTwinCover (D.isOutsideClique q)
          (D.cliqueRep_mem q) huq
        rw [hS_inter_X, hS_inter_clq q] at hdeg
        have hu_iff : u ∈ S ↔ u ∈ SC q := by
          rw [← hS_inter_clq q, Finset.mem_inter]
          exact ⟨fun h => ⟨h, huq⟩, fun h => h.1⟩
        rw [hdeg]
        simpa only [hu_iff] using hSC_sat q u huq
    · have hpair_all : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) SC :=
        fun q₁ _ q₂ _ hne => hSC_disj hne
      have hS_card : S.card = S_X.card + ∑ j : Fin t, x j := by
        rw [Finset.card_union_of_disjoint hSX_disj, Finset.card_biUnion hpair_all]
        congr 1
        simp_rw [hSC_card]
        have h2 : ∑ j : Fin t, x j =
            ∑ j : Fin t, ∑ q ∈ Finset.univ.filter (fun q => D.classOf q = j), yq q := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hy_sum j]
          exact Finset.sum_congr rfl fun q hq => by
            simp only [yq, (Finset.mem_filter.mp hq).2]
        rw [h2]
        exact (Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) D.classOf yq).symm
      omega

end TCILPCharacterization

end Papers.arxiv_2111_06267
