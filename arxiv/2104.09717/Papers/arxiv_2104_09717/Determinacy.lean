module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karoliina Lehtinen, Paweł Parys, Sven
   Schewe, Dominik Wojtczak, "A Recursive Approach to Solving Parity Games in Quasipolynomial
   Time", arXiv:2104.09717, https://arxiv.org/abs/2104.09717, DOI:
   https://doi.org/10.46298/lmcs-18(1:8)2022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09717.Attractor

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Parity Games: Positional Determinacy and Priority Compression

Unconditional proof under standard Lean axioms of positional determinacy of finite parity games
(`main.tex:156, 178`) via McNaughton–Zielonka induction, together with priority compression
(`main.tex:614-615`) reducing the maximal priority of an `n`-vertex game to at most `n + 1`
without changing winning regions.

## Main results

* `Papers.arxiv_2104_09717.ParityGame.determinacy`: every vertex of a valid subgame belongs
  to either Even's or Odd's winning region (`main.tex:156`).
* `Papers.arxiv_2104_09717.ParityGame.isDominion_winningRegion`: each winning region is a
  dominion (`main.tex:178`).
* `Papers.arxiv_2104_09717.ParityGame.eq_winningRegion_of_dominion_bounds`: characterizing
  winning regions via dominion containment and disjointness (`main.tex:292, 492`).
* `Papers.arxiv_2104_09717.ParityGame.compressPriorities`,
  `compressPriorities_priority_le`, `compressPriorities_winningRegion_eq`: parity-preserving
  priority compression (`main.tex:614-615`).
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section Determinacy

variable {V : Type*} (game : ParityGame V)

/-- A play `ρ` in `G` agrees with a positional strategy `f : V → V` for player `p`. -/
private def AgreesWithPos (p : Player) (G : Finset V) (f : V → V) (ρ : ℕ → V) : Prop :=
  game.IsPlay G ρ ∧ ∀ i, game.owner (ρ i) = p → ρ (i + 1) = f (ρ i)

/-- A positional dominion `D` of player `p` in `G`: `D` is `p`-closed in `G` and `p` has a single
positional strategy `f : V → V` keeping all plays inside `D` and winning for `p`. -/
private def IsPosDominion (p : Player) (G D : Finset V) : Prop :=
  D ⊆ G ∧ ∃ f : V → V,
    (∀ v ∈ D, game.owner v = p → f v ∈ D ∧ game.graph.Adj v (f v)) ∧
    (∀ v ∈ D, game.owner v = p.opponent → ∀ w ∈ G, game.graph.Adj v w → w ∈ D) ∧
    (∀ ρ, game.AgreesWithPos p G f ρ → ρ 0 ∈ D → game.PlayWinsFor p ρ)

private theorem isPosDominion_empty (p : Player) (G : Finset V) :
    game.IsPosDominion p G ∅ :=
  ⟨Finset.empty_subset G, id, fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ h ↦ (Finset.notMem_empty _ h).elim⟩

private theorem posDominion_stays {p : Player} {G D : Finset V} {f : V → V}
    (hf : ∀ v ∈ D, game.owner v = p → f v ∈ D ∧ game.graph.Adj v (f v))
    (hopp : ∀ v ∈ D, game.owner v = p.opponent → ∀ w ∈ G, game.graph.Adj v w → w ∈ D)
    {ρ : ℕ → V} (hρ : game.AgreesWithPos p G f ρ) (h0 : ρ 0 ∈ D) :
    ∀ i, ρ i ∈ D := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    rcases Player.eq_or_eq_opponent p (game.owner (ρ i)) with ho | ho
    · rw [hρ.2 i ho]
      exact (hf (ρ i) ih ho).1
    · exact hopp (ρ i) ih ho (ρ (i + 1)) (hρ.1.mem (i + 1)) (hρ.1.adj i)

private theorem isPosDominion_to_isDominion {p : Player} {G D : Finset V}
    (hG : game.IsSubgame G) (hD : game.IsPosDominion p G D) :
    game.IsDominion p G D := by
  classical
  obtain ⟨hDG, f, hf, hopp, hwin⟩ := hD
  refine ⟨hDG, fun v hvD ↦ ?_⟩
  let σ : List V → V := fun hist ↦
    if hne : hist = [] then v
    else if hmem : hist.getLast hne ∈ D then f (hist.getLast hne)
    else if hmemG : hist.getLast hne ∈ G then (hG.exists_succ hmemG).choose else v
  have hσ : game.IsStrategy p G v σ := by
    rw [game.isStrategy_iff]
    intro hist hpath ho
    simp only [σ, hpath.ne_nil, dite_false]
    split_ifs with hmem hmemG
    · obtain ⟨hm, ha⟩ := hf _ hmem ho
      exact ⟨hDG hm, ha⟩
    · exact (hG.exists_succ hmemG).choose_spec
    · exact (hmemG (hpath.mem _ (List.getLast_mem hpath.ne_nil))).elim
  have hstay : ∀ ρ, game.AgreesWithPlay p G v σ ρ →
      (∀ i, ρ i ∈ D) ∧ game.AgreesWithPos p G f ρ := by
    intro ρ hρ
    have hDall : ∀ i, ρ i ∈ D := by
      intro i
      induction i with
      | zero => exact hρ.start.symm ▸ hvD
      | succ i ih =>
        rcases Player.eq_or_eq_opponent p (game.owner (ρ i)) with ho | ho
        · have hstep := hρ.step i ho
          simp only [σ, playPrefix_ne_nil, dite_false, playPrefix_getLast, ih, dite_true] at hstep
          rw [hstep]
          exact (hf (ρ i) ih ho).1
        · exact hopp (ρ i) ih ho (ρ (i + 1)) (hρ.isPlay.mem (i + 1)) (hρ.isPlay.adj i)
    refine ⟨hDall, ⟨hρ.isPlay, fun i ho ↦ ?_⟩⟩
    have hstep := hρ.step i ho
    simp only [σ, playPrefix_ne_nil, dite_false, playPrefix_getLast, hDall i, dite_true] at hstep
    exact hstep
  exact ⟨σ, ⟨hσ, fun ρ hρ ↦ hwin ρ (hstay ρ hρ).2 (hρ.start.symm ▸ hvD)⟩,
    fun ρ hρ ↦ (hstay ρ hρ).1⟩

private theorem isPosDominion_attractor [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G U : Finset V}
    (hG : game.IsSubgame G) (hU : game.IsPosDominion p G U) :
    game.IsPosDominion p G (game.attractor p U G) := by
  classical
  obtain ⟨hUG, fU, hfU, hoppU, hwinU⟩ := hU
  set B := game.attractor p U G
  let f : V → V := fun v ↦ if v ∈ U then fU v else game.attrPosStrategy p U G hG v
  refine ⟨game.attractor_subset p U G, f, ?_, ?_, ?_⟩
  · intro v hvB ho
    by_cases hvU : v ∈ U
    · simp only [f, hvU, ite_true]
      obtain ⟨hm, ha⟩ := hfU v hvU ho
      exact ⟨game.subset_attractor hUG hm, ha⟩
    · simp only [f, hvU, ite_false]
      have hspec := game.attrPosStrategy_spec (p := p) (S := U) hG
        (game.attractor_subset p U G hvB)
      have hrank := game.attrPosStrategy_step_rank hG hvB hvU hspec.1 hspec.2 (fun _ ↦ rfl)
      exact ⟨hrank.1, hspec.2⟩
  · intro v hvB ho w hwG hadj
    by_cases hvU : v ∈ U
    · exact game.subset_attractor hUG (hoppU v hvU ho w hwG hadj)
    · exact (game.attrPosStrategy_step_rank hG hvB hvU hwG hadj
        (fun h ↦ (Player.opponent_ne p (ho.symm.trans h)).elim)).1
  · intro ρ hρ h0
    have hagree_attr : ∀ i, ρ i ∈ B → ρ i ∉ U →
        game.owner (ρ i) = p → ρ (i + 1) = game.attrPosStrategy p U G hG (ρ i) := by
      intro i _ hnotU ho
      have h := hρ.2 i ho
      simpa [f, hnotU] using h
    obtain ⟨j, _, hjU, _⟩ := game.attrPosStrategy_reaches hG hρ.1 hagree_attr h0
    have hshift : game.AgreesWithPos p G fU (fun k ↦ ρ (k + j)) := by
      have hstayU : ∀ k, ρ (k + j) ∈ U := by
        intro k
        induction k with
        | zero => simpa using hjU
        | succ k ih =>
          have h1 : k + 1 + j = k + j + 1 := by omega
          rw [h1]
          rcases Player.eq_or_eq_opponent p (game.owner (ρ (k + j))) with ho | ho
          · have h := hρ.2 (k + j) ho
            simp only [f, ih, ite_true] at h
            rw [h]
            exact (hfU _ ih ho).1
          · exact hoppU _ ih ho _ (hρ.1.mem _) (hρ.1.adj _)
      refine ⟨⟨fun k ↦ hρ.1.mem (k + j), fun k ↦ ?_⟩, fun k ho ↦ ?_⟩
      · have h1 : k + 1 + j = k + j + 1 := by omega
        rw [h1]; exact hρ.1.adj (k + j)
      · dsimp only at ho ⊢
        have h1 : k + 1 + j = k + j + 1 := by omega
        rw [h1]
        have h := hρ.2 (k + j) ho
        simpa [f, hstayU k] using h
    exact (game.playWinsFor_shift p ρ j).mp (hwinU _ hshift (by simpa using hjU))

/-- McNaughton–Zielonka positional determinacy induction on `(d, |G|)`. -/
private theorem positional_determinacy_aux [DecidableEq V] :
    ∀ d : ℕ, ∀ n : ℕ, ∀ G : Finset V, G.card ≤ n → game.IsSubgame G →
      (∀ v ∈ G, game.priority v ≤ d) →
      ∃ We Wo, We ∪ Wo = G ∧ game.IsPosDominion .even G We ∧ game.IsPosDominion .odd G Wo := by
  intro d
  induction d with
  | zero =>
    intro n G _ _ hd
    have hG0 := game.eq_empty_of_priority_le_zero hd
    subst hG0
    exact ⟨∅, ∅, by simp, game.isPosDominion_empty .even ∅, game.isPosDominion_empty .odd ∅⟩
  | succ d ih_d =>
    intro n
    induction n with
    | zero =>
      intro G hcard _ _
      have hG0 : G = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hG0
      exact ⟨∅, ∅, by simp, game.isPosDominion_empty .even ∅, game.isPosDominion_empty .odd ∅⟩
    | succ n ih_n =>
      intro G hcard hG hd
      suffices hsym : ∀ p : Player, p.hasParity (d + 1) →
          ∃ Wp Wo, Wp ∪ Wo = G ∧ game.IsPosDominion p G Wp ∧
            game.IsPosDominion p.opponent G Wo by
        by_cases he : Even (d + 1)
        · exact hsym .even he
        · obtain ⟨Wo, We, hunion, hWo, hWe⟩ := hsym .odd (Nat.not_even_iff_odd.mp he)
          exact ⟨We, Wo, by rw [Finset.union_comm]; exact hunion, hWe, hWo⟩
      intro p hp_par
      classical
      set Nd := G.filter (fun v ↦ game.priority v = d + 1)
      set A := game.attractor p Nd G
      set H := G \ A
      have hH_closed : game.IsClosed p.opponent G H := game.isClosed_sdiff_attractor p Nd G
      have hH_sub : game.IsSubgame H := hH_closed.isSubgame hG
      have hH_prio : ∀ v ∈ H, game.priority v ≤ d := by
        intro v hvH
        have hvG : v ∈ G := (Finset.mem_sdiff.mp hvH).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hvH).2
        have hle := hd v hvG
        have hne : game.priority v ≠ d + 1 := by
          intro heq
          exact hvA (game.subset_attractor (Finset.filter_subset _ G)
            (Finset.mem_filter.mpr ⟨hvG, heq⟩))
        omega
      obtain ⟨Ue, Uo, hU_union, hUe, hUo⟩ := ih_d H.card H le_rfl hH_sub hH_prio
      have hsplit : ∃ Up Uopp, Up ∪ Uopp = H ∧ game.IsPosDominion p H Up ∧
          game.IsPosDominion p.opponent H Uopp := by
        cases p with
        | even => exact ⟨Ue, Uo, hU_union, hUe, hUo⟩
        | odd => exact ⟨Uo, Ue, by rw [Finset.union_comm]; exact hU_union, hUo, hUe⟩
      obtain ⟨Up, Uopp, hU_eq, hUp, hUopp⟩ := hsplit
      by_cases hUopp_empty : Uopp = ∅
      · have hUp_eq : Up = H := by simpa [hUopp_empty] using hU_eq
        subst hUp_eq
        obtain ⟨_, fH, hfH, _, hwinH⟩ := hUp
        let f : V → V := fun v ↦
          if v ∈ H then fH v
          else if v ∈ Nd then
            if hvG : v ∈ G then (hG.exists_succ hvG).choose else v
          else game.attrPosStrategy p Nd G hG v
        refine ⟨G, ∅, by simp, ⟨Finset.Subset.rfl, f, ?_, ?_, ?_⟩,
          game.isPosDominion_empty p.opponent G⟩
        · intro v hvG ho
          dsimp only [f]
          by_cases hvH : v ∈ H
          · simp only [hvH, ite_true]
            obtain ⟨hm, ha⟩ := hfH v hvH ho
            exact ⟨Finset.sdiff_subset hm, ha⟩
          · simp only [hvH, ite_false]
            by_cases hvNd : v ∈ Nd
            · simp only [hvNd, ite_true, hvG, dite_true]
              exact (hG.exists_succ hvG).choose_spec
            · simp only [hvNd, ite_false]
              exact game.attrPosStrategy_spec hG hvG
        · intro _ _ _ _ hwG _
          exact hwG
        · intro ρ hρ _
          by_cases hinf : ∀ N, ∃ i ≥ N, ρ i ∈ Nd
          · rw [game.playWinsFor_iff]
            refine ⟨d + 1, game.mem_infOftenPriorities_iff.mpr (fun N ↦ ?_), fun k' hk' ↦ ?_,
              hp_par⟩
            · obtain ⟨i, hi, hiNd⟩ := hinf N
              exact ⟨i, hi, (Finset.mem_filter.mp hiNd).2⟩
            · obtain ⟨i, _, hi⟩ := game.mem_infOftenPriorities_iff.mp hk' 0
              exact hi ▸ hd (ρ i) (hρ.1.mem i)
          · push Not at hinf
            obtain ⟨N, hN⟩ := hinf
            have hnotA : ∀ i ≥ N, ρ i ∉ A := by
              intro i hi hiA
              have hagree_attr : ∀ k, ρ k ∈ A → ρ k ∉ Nd →
                  game.owner (ρ k) = p → ρ (k + 1) = game.attrPosStrategy p Nd G hG (ρ k) := by
                intro k hkA hkNd ho
                have hkH : ρ k ∉ H := fun h ↦ (Finset.mem_sdiff.mp h).2 hkA
                have h := hρ.2 k ho
                simpa [f, hkH, hkNd] using h
              obtain ⟨j, hj, hjNd, _⟩ := game.attrPosStrategy_reaches hG hρ.1 hagree_attr hiA
              exact hN j (by omega) hjNd
            have hinH : ∀ k, ρ (k + N) ∈ H := fun k ↦
              Finset.mem_sdiff.mpr ⟨hρ.1.mem (k + N), hnotA (k + N) (by omega)⟩
            have hshift : game.AgreesWithPos p H fH (fun k ↦ ρ (k + N)) := by
              refine ⟨⟨hinH, fun k ↦ ?_⟩, fun k ho ↦ ?_⟩
              · have h1 : k + 1 + N = k + N + 1 := by omega
                rw [h1]; exact hρ.1.adj (k + N)
              · dsimp only at ho ⊢
                have h1 : k + 1 + N = k + N + 1 := by omega
                rw [h1]
                have h := hρ.2 (k + N) ho
                simpa [f, hinH k] using h
            exact (game.playWinsFor_shift p ρ N).mp (hwinH _ hshift (hinH 0))
      · have hUopp_ne : Uopp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUopp_empty
        obtain ⟨hUoppH, fU, hfU, hoppU, hwinU⟩ := hUopp
        obtain ⟨hHG, _, hoppH_in_G⟩ := game.isClosed_iff.mp hH_closed
        have hUopp_G : game.IsPosDominion p.opponent G Uopp := by
          refine ⟨hUoppH.trans hHG, fU, hfU, fun v hvU ho w hwG hadj ↦ ?_, fun ρ hρ h0 ↦ ?_⟩
          · exact hoppU v hvU ho w (hoppH_in_G v (hUoppH hvU) ho w hwG hadj) hadj
          · have hstayU : ∀ i, ρ i ∈ Uopp :=
              game.posDominion_stays hfU (fun v hvU ho w hwG hadj ↦
                hoppU v hvU ho w (hoppH_in_G v (hUoppH hvU) ho w hwG hadj) hadj) hρ h0
            exact hwinU ρ ⟨⟨fun i ↦ hUoppH (hstayU i), hρ.1.adj⟩, hρ.2⟩ h0
        set B := game.attractor p.opponent Uopp G
        have hB_dom : game.IsPosDominion p.opponent G B := game.isPosDominion_attractor hG hUopp_G
        have hB_ne : B.Nonempty := hUopp_ne.mono (game.subset_attractor hUopp_G.1)
        set G' := G \ B
        have hG'_closed : game.IsClosed p G G' := by
          simpa [Player.opponent_opponent] using game.isClosed_sdiff_attractor p.opponent Uopp G
        have hG'_sub : game.IsSubgame G' := hG'_closed.isSubgame hG
        have hG'_card : G'.card ≤ n := by
          have hsub : B ⊆ G := game.attractor_subset p.opponent Uopp G
          have hpos : 0 < B.card := Finset.card_pos.mpr hB_ne
          have hsum : G'.card + B.card = G.card := Finset.card_sdiff_add_card_eq_card hsub
          omega
        obtain ⟨Ve, Vo, hV_union, hVe, hVo⟩ := ih_n G' hG'_card hG'_sub
          (fun v hv ↦ hd v (Finset.sdiff_subset hv))
        have hV_split : ∃ Vp Vopp, Vp ∪ Vopp = G' ∧ game.IsPosDominion p G' Vp ∧
            game.IsPosDominion p.opponent G' Vopp := by
          cases p with
          | even => exact ⟨Ve, Vo, hV_union, hVe, hVo⟩
          | odd => exact ⟨Vo, Ve, by rw [Finset.union_comm]; exact hV_union, hVo, hVe⟩
        obtain ⟨Vp, Vopp, hV_eq, hVp, hVopp⟩ := hV_split
        obtain ⟨hVpG', fVp, hfVp, hoppVp, hwinVp⟩ := hVp
        obtain ⟨hG'G, _, hoppG'⟩ := game.isClosed_iff.mp hG'_closed
        have hVp_G : game.IsPosDominion p G Vp := by
          refine ⟨hVpG'.trans hG'G, fVp, hfVp, fun v hvV ho w hwG hadj ↦ ?_, fun ρ hρ h0 ↦ ?_⟩
          · exact hoppVp v hvV ho w (hoppG' v (hVpG' hvV) ho w hwG hadj) hadj
          · have hstayV : ∀ i, ρ i ∈ Vp :=
              game.posDominion_stays hfVp (fun v hvV ho w hwG hadj ↦
                hoppVp v hvV ho w (hoppG' v (hVpG' hvV) ho w hwG hadj) hadj) hρ h0
            exact hwinVp ρ ⟨⟨fun i ↦ hVpG' (hstayV i), hρ.1.adj⟩, hρ.2⟩ h0
        obtain ⟨hBG, fB, hfB, hoppB, hwinB⟩ := hB_dom
        obtain ⟨hVoppG', fVo, hfVo, hoppVo, hwinVo⟩ := hVopp
        let fComb : V → V := fun v ↦ if v ∈ B then fB v else fVo v
        have hComb : game.IsPosDominion p.opponent G (Vopp ∪ B) := by
          refine ⟨Finset.union_subset (hVoppG'.trans hG'G) hBG, fComb, ?_, ?_, ?_⟩
          · intro v hv ho
            by_cases hvB : v ∈ B
            · simp only [fComb, hvB, ite_true]
              obtain ⟨hm, ha⟩ := hfB v hvB ho
              exact ⟨Finset.mem_union_right Vopp hm, ha⟩
            · have hvVo : v ∈ Vopp := (Finset.mem_union.mp hv).resolve_right hvB
              simp only [fComb, hvB, ite_false]
              obtain ⟨hm, ha⟩ := hfVo v hvVo ho
              exact ⟨Finset.mem_union_left B hm, ha⟩
          · intro v hv ho w hwG hadj
            by_cases hvB : v ∈ B
            · exact Finset.mem_union_right Vopp (hoppB v hvB ho w hwG hadj)
            · have hvVo : v ∈ Vopp := (Finset.mem_union.mp hv).resolve_right hvB
              by_cases hwB : w ∈ B
              · exact Finset.mem_union_right Vopp hwB
              · exact Finset.mem_union_left B
                  (hoppVo v hvVo ho w (Finset.mem_sdiff.mpr ⟨hwG, hwB⟩) hadj)
          · intro ρ hρ h0
            by_cases hhit : ∃ i, ρ i ∈ B
            · obtain ⟨j, hjB⟩ := hhit
              have hstayB : ∀ k, ρ (k + j) ∈ B := by
                intro k
                induction k with
                | zero => simpa using hjB
                | succ k ih =>
                  have h1 : k + 1 + j = k + j + 1 := by omega
                  rw [h1]
                  rcases Player.eq_or_eq_opponent p.opponent (game.owner (ρ (k + j))) with ho | ho
                  · have h := hρ.2 (k + j) ho
                    simp only [fComb, ih, ite_true] at h
                    rw [h]
                    exact (hfB _ ih ho).1
                  · exact hoppB _ ih ho _ (hρ.1.mem _) (hρ.1.adj _)
              have hshift : game.AgreesWithPos p.opponent G fB (fun k ↦ ρ (k + j)) := by
                refine ⟨⟨fun k ↦ hρ.1.mem (k + j), fun k ↦ ?_⟩, fun k ho ↦ ?_⟩
                · have h1 : k + 1 + j = k + j + 1 := by omega
                  rw [h1]; exact hρ.1.adj (k + j)
                · dsimp only at ho ⊢
                  have h1 : k + 1 + j = k + j + 1 := by omega
                  rw [h1]
                  have h := hρ.2 (k + j) ho
                  simpa [fComb, hstayB k] using h
              exact (game.playWinsFor_shift p.opponent ρ j).mp (hwinB _ hshift (by simpa using hjB))
            · push Not at hhit
              have h0Vo : ρ 0 ∈ Vopp := (Finset.mem_union.mp h0).resolve_right (hhit 0)
              have hρVo : game.AgreesWithPos p.opponent G' fVo ρ := by
                refine ⟨⟨fun i ↦ Finset.mem_sdiff.mpr ⟨hρ.1.mem i, hhit i⟩, hρ.1.adj⟩,
                  fun i ho ↦ ?_⟩
                have h := hρ.2 i ho
                simpa [fComb, hhit i] using h
              exact hwinVo ρ hρVo h0Vo
        refine ⟨Vp, Vopp ∪ B, ?_, hVp_G, hComb⟩
        rw [← Finset.union_assoc, hV_eq, Finset.sdiff_union_of_subset hBG]

/-- Determinacy of finite parity games (`main.tex:156`): in every valid subgame `G`, every vertex
belongs to the winning region of either Even or Odd. -/
theorem determinacy [DecidableEq V] {G : Finset V} (hG : game.IsSubgame G) :
    game.winningRegion .even G ∪ game.winningRegion .odd G = G := by
  classical
  let d : ℕ := if hne : G.Nonempty then (G.image game.priority).max' (hne.image _) else 0
  have hd : ∀ v ∈ G, game.priority v ≤ d := by
    intro v hvG
    have hne : G.Nonempty := ⟨v, hvG⟩
    simp only [d, hne, dite_true]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem game.priority hvG)
  obtain ⟨We, Wo, hunion, hWe, hWo⟩ := game.positional_determinacy_aux d G.card G le_rfl hG hd
  have hWe_dom := game.isPosDominion_to_isDominion hG hWe
  have hWo_dom := game.isPosDominion_to_isDominion hG hWo
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (game.winningRegion_subset .even G)
      (game.winningRegion_subset .odd G)
  · have hWe_sub : We ⊆ game.winningRegion .even G := by
      intro v hv
      obtain ⟨σ, hwin, _⟩ := hWe_dom.exists_strategy v hv
      exact (game.mem_winningRegion_iff .even G v).mpr ⟨hWe_dom.subset hv, σ, hwin⟩
    have hWo_sub : Wo ⊆ game.winningRegion .odd G := by
      intro v hv
      obtain ⟨σ, hwin, _⟩ := hWo_dom.exists_strategy v hv
      exact (game.mem_winningRegion_iff .odd G v).mpr ⟨hWo_dom.subset hv, σ, hwin⟩
    calc
      G = We ∪ Wo := hunion.symm
      _ ⊆ game.winningRegion .even G ∪ game.winningRegion .odd G :=
        Finset.union_subset_union hWe_sub hWo_sub

/-- Observation (`main.tex:178`): the winning region of player `p` in a valid subgame `G` is a
dominion of `p` in `G`. -/
theorem isDominion_winningRegion {p : Player} {G : Finset V} (hG : game.IsSubgame G) :
    game.IsDominion p G (game.winningRegion p G) := by
  classical
  let d : ℕ := if hne : G.Nonempty then (G.image game.priority).max' (hne.image _) else 0
  have hd : ∀ v ∈ G, game.priority v ≤ d := by
    intro v hvG
    have hne : G.Nonempty := ⟨v, hvG⟩
    simp only [d, hne, dite_true]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem game.priority hvG)
  obtain ⟨We, Wo, hunion, hWe, hWo⟩ := game.positional_determinacy_aux d G.card G le_rfl hG hd
  have hWe_dom := game.isPosDominion_to_isDominion hG hWe
  have hWo_dom := game.isPosDominion_to_isDominion hG hWo
  have hWe_sub : We ⊆ game.winningRegion .even G := by
    intro v hv
    obtain ⟨σ, hwin, _⟩ := hWe_dom.exists_strategy v hv
    exact (game.mem_winningRegion_iff .even G v).mpr ⟨hWe_dom.subset hv, σ, hwin⟩
  have hWo_sub : Wo ⊆ game.winningRegion .odd G := by
    intro v hv
    obtain ⟨σ, hwin, _⟩ := hWo_dom.exists_strategy v hv
    exact (game.mem_winningRegion_iff .odd G v).mpr ⟨hWo_dom.subset hv, σ, hwin⟩
  have hdisj := game.disjoint_winningRegion .even G
  have hWe_eq : We = game.winningRegion .even G := by
    apply Finset.Subset.antisymm hWe_sub
    intro v hv
    have hvG := game.winningRegion_subset .even G hv
    rw [← hunion, Finset.mem_union] at hvG
    rcases hvG with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdisj hv (hWo_sub h)).elim
  have hWo_eq : Wo = game.winningRegion .odd G := by
    apply Finset.Subset.antisymm hWo_sub
    intro v hv
    have hvG := game.winningRegion_subset .odd G hv
    rw [← hunion, Finset.mem_union] at hvG
    rcases hvG with h | h
    · exact (Finset.disjoint_left.mp hdisj (hWe_sub h) hv).elim
    · exact h
  cases p with
  | even => rwa [← hWe_eq]
  | odd => rwa [← hWo_eq]

/-- If `W ⊆ G` contains every `p`-dominion in `G` and is disjoint from every `p̄`-dominion in `G`,
then `W` is the winning region of `p` in `G` and `G \ W` is the winning region of `p̄` in `G`
(`main.tex:292, 492`). -/
theorem eq_winningRegion_of_dominion_bounds [DecidableEq V] {p : Player} {G W : Finset V}
    (hG : game.IsSubgame G) (hWG : W ⊆ G)
    (hcont : ∀ D, game.IsDominion p G D → D ⊆ W)
    (hdisj : ∀ D, game.IsDominion p.opponent G D → Disjoint D W) :
    W = game.winningRegion p G ∧ G \ W = game.winningRegion p.opponent G := by
  have hWp_sub : game.winningRegion p G ⊆ W :=
    hcont (game.winningRegion p G) (game.isDominion_winningRegion hG)
  have hWopp_disj : Disjoint (game.winningRegion p.opponent G) W :=
    hdisj (game.winningRegion p.opponent G) (game.isDominion_winningRegion hG)
  have hdet : game.winningRegion p G ∪ game.winningRegion p.opponent G = G := by
    cases p with
    | even => exact game.determinacy hG
    | odd => rw [Finset.union_comm]; exact game.determinacy hG
  have hW_eq : W = game.winningRegion p G := by
    apply Finset.Subset.antisymm _ hWp_sub
    intro v hvW
    have hvG : v ∈ G := hWG hvW
    rw [← hdet, Finset.mem_union] at hvG
    rcases hvG with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hWopp_disj h hvW).elim
  refine ⟨hW_eq, ?_⟩
  rw [hW_eq]
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨hvG, hvNot⟩ := Finset.mem_sdiff.mp hv
    rw [← hdet, Finset.mem_union] at hvG
    exact hvG.resolve_left hvNot
  · intro v hv
    exact Finset.mem_sdiff.mpr ⟨game.winningRegion_subset p.opponent G hv,
      Finset.disjoint_right.mp (game.disjoint_winningRegion p G) hv⟩

end Determinacy

/-! ### Priority Compression (`main.tex:614-615`) -/

section PriorityCompression

variable {V : Type*} [Fintype V] (game : ParityGame V)

/-- Order- and parity-preserving rank map compressing all vertex priorities into
`{1, …, 2 * |V|}` (`main.tex:614-615`): maps priority `k` to
`2 * |{q ∈ image π | q < k}| + (if Even k then 2 else 1)`. -/
def compressedPriority (v : V) : ℕ :=
  let distinctPrios := Finset.univ.image game.priority
  let rank := (distinctPrios.filter (fun q ↦ q < game.priority v)).card
  2 * rank + if Even (game.priority v) then 2 else 1

/-- Priority-compressed version of `game` with identical graph and vertex ownership and priorities
bounded by `2 * Fintype.card V` (`main.tex:614-615`). -/
def compressPriorities : ParityGame V where
  graph := game.graph
  owner := game.owner
  priority := game.compressedPriority
  loopless := game.loopless
  total := game.total
  priority_pos v := by
    dsimp only [compressedPriority]
    split_ifs <;> omega

/-- Priority compression leaves the underlying directed graph unchanged. -/
theorem compressPriorities_graph : game.compressPriorities.graph = game.graph := by
  rfl

/-- Adjacency decidability for `compressPriorities` (identical to `game.graph.Adj`). -/
instance instDecidableRelCompressPriorities [DecidableRel game.graph.Adj] :
    DecidableRel game.compressPriorities.graph.Adj :=
  fun u v ↦ decidable_of_iff (game.graph.Adj u v) (by rw [game.compressPriorities_graph])

/-- Priority compression preserves the edge count identically. -/
theorem compressPriorities_edgeCount [DecidableRel game.graph.Adj] :
    game.compressPriorities.edgeCount = game.edgeCount := by
  rw [game.compressPriorities.edgeCount_eq_sum, game.edgeCount_eq_sum]
  congr 1

/-- `compressedPriority` preserves priority parity for both players. -/
theorem compressedPriority_hasParity_iff (p : Player) (v : V) :
    p.hasParity (game.compressedPriority v) ↔ p.hasParity (game.priority v) := by
  unfold compressedPriority
  cases p with
  | even =>
    split_ifs with he
    · simp only [Player.hasParity_even, he, iff_true]
      exact ⟨(Finset.filter (fun q ↦ q < game.priority v)
        (Finset.univ.image game.priority)).card + 1, by omega⟩
    · simp only [Player.hasParity_even, he, iff_false]
      rintro ⟨m, hm⟩
      omega
  | odd =>
    split_ifs with he
    · simp only [Player.hasParity_odd]
      have hno : ¬ Odd (game.priority v) := fun ho ↦ Nat.not_even_iff_odd.mpr ho he
      simp only [hno, iff_false]
      rintro ⟨m, hm⟩
      omega
    · simp only [Player.hasParity_odd, Nat.not_even_iff_odd.mp he, iff_true]
      exact ⟨(Finset.filter (fun q ↦ q < game.priority v)
        (Finset.univ.image game.priority)).card, by omega⟩

/-- `compressedPriority` is strictly order-preserving on priorities. -/
theorem compressedPriority_lt_iff (u v : V) :
    game.compressedPriority u < game.compressedPriority v ↔ game.priority u < game.priority v := by
  set S := Finset.univ.image game.priority
  set ru := (S.filter (fun q ↦ q < game.priority u)).card
  set rv := (S.filter (fun q ↦ q < game.priority v)).card
  have hlt_imp : ∀ a b : V, game.priority a < game.priority b →
      (S.filter (fun q ↦ q < game.priority a)).card <
        (S.filter (fun q ↦ q < game.priority b)).card := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨hqS, hqa⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqS, lt_trans hqa hab⟩
    · have hmem : game.priority a ∈ S.filter (fun q ↦ q < game.priority b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), hab⟩
      rw [← heq] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have : game.compressedPriority u = game.compressedPriority v := by
        simp [compressedPriority, heq]
      omega
    · have hrv_lt : rv < ru := hlt_imp v u hgt
      dsimp only [compressedPriority] at hlt
      change 2 * ru + (if Even (game.priority u) then 2 else 1) <
        2 * rv + (if Even (game.priority v) then 2 else 1) at hlt
      split_ifs at hlt <;> omega
  · intro hlt
    have hru_lt : ru < rv := hlt_imp u v hlt
    change 2 * ru + (if Even (game.priority u) then 2 else 1) <
      2 * rv + (if Even (game.priority v) then 2 else 1)
    split_ifs <;> omega

/-- Every priority in `game.compressPriorities` is at most `2 * Fintype.card V`. -/
theorem compressPriorities_priority_le (v : V) :
    game.compressPriorities.priority v ≤ 2 * Fintype.card V := by
  change game.compressedPriority v ≤ 2 * Fintype.card V
  set S := Finset.univ.image game.priority
  have hmem : game.priority v ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hssub : S.filter (fun q ↦ q < game.priority v) ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
    rw [← heq] at hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hcard_lt : (S.filter (fun q ↦ q < game.priority v)).card < S.card :=
    Finset.card_lt_card hssub
  have hS_le : S.card ≤ Fintype.card V :=
    (Finset.card_image_le).trans (by simp)
  change 2 * (S.filter (fun q ↦ q < game.priority v)).card +
    (if Even (game.priority v) then 2 else 1) ≤ 2 * Fintype.card V
  split_ifs <;> omega

/-- Priority compression preserves the winning condition on every infinite play. -/
theorem compressPriorities_playWinsFor_iff {ρ : ℕ → V} (p : Player) :
    game.compressPriorities.PlayWinsFor p ρ ↔ game.PlayWinsFor p ρ := by
  have hinf_iff : ∀ v : V,
      game.compressPriorities.priority v ∈ game.compressPriorities.infOftenPriorities ρ ↔
      game.priority v ∈ game.infOftenPriorities ρ := by
    intro v
    rw [game.compressPriorities.mem_infOftenPriorities_iff, game.mem_infOftenPriorities_iff]
    constructor
    · intro h N
      obtain ⟨i, hi, heq⟩ := h N
      change game.compressedPriority (ρ i) = game.compressedPriority v at heq
      refine ⟨i, hi, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ (heq ▸ (game.compressedPriority_lt_iff (ρ i) v).mpr hlt)
      · exact lt_irrefl _ (heq ▸ (game.compressedPriority_lt_iff v (ρ i)).mpr hgt)
    · intro h N
      obtain ⟨i, hi, heq⟩ := h N
      refine ⟨i, hi, ?_⟩
      change game.compressedPriority (ρ i) = game.compressedPriority v
      simp [compressedPriority, heq]
  constructor
  · intro h
    obtain ⟨k, hk, hmax, hpar⟩ := game.compressPriorities.playWinsFor_iff.mp h
    obtain ⟨i₀, _, hi₀⟩ := game.compressPriorities.mem_infOftenPriorities_iff.mp hk 0
    rw [game.playWinsFor_iff]
    refine ⟨game.priority (ρ i₀), (hinf_iff (ρ i₀)).mp (hi₀.symm ▸ hk), fun k' hk' ↦ ?_, ?_⟩
    · obtain ⟨j, _, hj⟩ := game.mem_infOftenPriorities_iff.mp hk' 0
      have hjc : game.compressPriorities.priority (ρ j) ∈
          game.compressPriorities.infOftenPriorities ρ := (hinf_iff (ρ j)).mpr (hj.symm ▸ hk')
      have hle := hmax _ hjc
      rw [← hi₀] at hle
      by_contra hgt
      push Not at hgt
      rw [← hj] at hgt
      exact not_lt_of_ge hle ((game.compressedPriority_lt_iff (ρ i₀) (ρ j)).mpr hgt)
    · rw [← hi₀] at hpar
      exact (game.compressedPriority_hasParity_iff p (ρ i₀)).mp hpar
  · intro h
    obtain ⟨k, hk, hmax, hpar⟩ := game.playWinsFor_iff.mp h
    obtain ⟨i₀, _, hi₀⟩ := game.mem_infOftenPriorities_iff.mp hk 0
    rw [game.compressPriorities.playWinsFor_iff]
    refine ⟨game.compressPriorities.priority (ρ i₀), (hinf_iff (ρ i₀)).mpr (hi₀.symm ▸ hk),
      fun k' hk' ↦ ?_, ?_⟩
    · obtain ⟨j, _, hj⟩ := game.compressPriorities.mem_infOftenPriorities_iff.mp hk' 0
      have hjc : game.priority (ρ j) ∈ game.infOftenPriorities ρ :=
        (hinf_iff (ρ j)).mp (hj.symm ▸ hk')
      have hle := hmax _ hjc
      rw [← hi₀] at hle
      by_contra hgt
      push Not at hgt
      rw [← hj] at hgt
      exact not_lt_of_ge hle ((game.compressedPriority_lt_iff (ρ i₀) (ρ j)).mp hgt)
    · rw [← hi₀] at hpar
      exact (game.compressedPriority_hasParity_iff p (ρ i₀)).mpr hpar

private theorem compressPriorities_isStrategy_iff {p : Player} {G : Finset V} {v : V}
    {σ : List V → V} :
    game.compressPriorities.IsStrategy p G v σ ↔ game.IsStrategy p G v σ := by
  rw [game.compressPriorities.isStrategy_iff, game.isStrategy_iff]
  constructor
  · intro h hist hpath ho
    exact h hist ⟨hpath.ne_nil, hpath.head_eq, hpath.mem, hpath.isChain⟩ ho
  · intro h hist hpath ho
    exact h hist ⟨hpath.ne_nil, hpath.head_eq, hpath.mem, hpath.isChain⟩ ho

private theorem compressPriorities_agreesWithPlay_iff {p : Player} {G : Finset V} {v : V}
    {σ : List V → V} {ρ : ℕ → V} :
    game.compressPriorities.AgreesWithPlay p G v σ ρ ↔ game.AgreesWithPlay p G v σ ρ :=
  ⟨fun h ↦ ⟨⟨h.isPlay.mem, h.isPlay.adj⟩, h.start, h.step⟩,
   fun h ↦ ⟨⟨h.isPlay.mem, h.isPlay.adj⟩, h.start, h.step⟩⟩

/-- Priority compression preserves winning regions identically (`main.tex:614-615`). -/
theorem compressPriorities_winningRegion_eq (p : Player) (G : Finset V) :
    game.compressPriorities.winningRegion p G = game.winningRegion p G := by
  ext v
  rw [game.compressPriorities.mem_winningRegion_iff, game.mem_winningRegion_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨σ, hwin⟩
    refine ⟨σ, ⟨game.compressPriorities_isStrategy_iff.mp hwin.isStrategy, fun ρ hρ ↦ ?_⟩⟩
    exact (game.compressPriorities_playWinsFor_iff p).mp
      (hwin.wins ρ (game.compressPriorities_agreesWithPlay_iff.mpr hρ))
  · rintro ⟨σ, hwin⟩
    refine ⟨σ, ⟨game.compressPriorities_isStrategy_iff.mpr hwin.isStrategy, fun ρ hρ ↦ ?_⟩⟩
    exact (game.compressPriorities_playWinsFor_iff p).mpr
      (hwin.wins ρ (game.compressPriorities_agreesWithPlay_iff.mp hρ))

end PriorityCompression

end ParityGame

end Papers.arxiv_2104_09717
