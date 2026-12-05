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

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Parity Games: Dominions and Lemmas 1–3

Formalization of the dominion properties and Lemmas 1–3 (`main.tex:178-224`) of
Lehtinen, Parys, Schewe, and Wojtczak (`arXiv:2104.09717`).

## Main results

* `Papers.arxiv_2104_09717.ParityGame.IsDominion.isClosed`, `IsDominion.isSubgame`,
  `IsDominion.card_ne_one`, `isDominion_union`, `isDominion_biUnion`,
  `isDominion_attractor`, `isDominion_union_of_sdiff`.
* `Papers.arxiv_2104_09717.ParityGame.disjoint_attractor_of_isDominion` and
  `isDominion_sdiff_attractor` — **Lemma 1** (`lem:att`, `main.tex:182-185`).
* `Papers.arxiv_2104_09717.ParityGame.isDominion_inter_of_isClosed` — **Lemma 2**
  (`lem:domstrat`, `main.tex:195-198`).
* `Papers.arxiv_2104_09717.ParityGame.exists_subdominion_avoiding_priority` — **Lemma 3**
  (`lem:no-h`, `main.tex:206-209`).
-/

public section

namespace Papers.arxiv_2104_09717

namespace ParityGame

section GeneralDominions

variable {V : Type*} (game : ParityGame V)

/-- Every dominion of `p` in `G` is `p`-closed in `G` (`main.tex:178`). -/
theorem IsDominion.isClosed {game : ParityGame V} [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G D : Finset V} (hG : game.IsSubgame G) (hD : game.IsDominion p G D) :
    game.IsClosed p G D := by
  rw [game.isClosed_iff]
  refine ⟨hD.subset, ?_, ?_⟩
  · intro v hvD ho
    obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v hvD
    have hpath : game.IsFinitePath G v [v] :=
      ⟨by simp, rfl, fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hD.subset hvD,
        List.isChain_singleton v⟩
    obtain ⟨ρ, hρ, _⟩ :=
      game.extend_path_to_play hG hwin.isStrategy hpath (fun i hi _ ↦ by simp at hi)
    have hρ0 : ρ 0 = v := hρ.start
    refine ⟨ρ 1, hstay ρ hρ 1, ?_⟩
    simpa [hρ0] using hρ.isPlay.adj 0
  · intro v hvD ho w hwG hadj
    obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v hvD
    have hpath : game.IsFinitePath G v [v, w] := by
      refine ⟨by simp, rfl, ?_, by simp [hadj]⟩
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hD.subset hvD
      · exact hwG
    have hagree : ∀ i, (hi : i + 1 < ([v, w] : List V).length) →
        game.owner ([v, w] : List V)[i] = p →
        ([v, w] : List V)[i + 1] = σ (([v, w] : List V).take (i + 1)) := by
      intro i hi hoi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero] at hoi
      exact (Player.opponent_ne p (ho.symm.trans hoi)).elim
    obtain ⟨ρ, hρ, hpre⟩ := game.extend_path_to_play hG hwin.isStrategy hpath hagree
    have hρ1 : ρ 1 = w := by
      have h1 := congrArg (fun l ↦ l[1]?) hpre
      simpa [playPrefix_getElem?_eq_some (show (1 : ℕ) ≤ 1 by omega)] using h1
    rw [← hρ1]
    exact hstay ρ hρ 1

/-- Every dominion in a valid subgame induces a valid subgame. -/
theorem IsDominion.isSubgame {game : ParityGame V}
    {p : Player} {G D : Finset V} (hG : game.IsSubgame G) (hD : game.IsDominion p G D) :
    game.IsSubgame D := by
  classical
  exact (hD.isClosed hG).isSubgame hG

/-- No dominion can have cardinality `1` (`main.tex:317, 517`). -/
theorem IsDominion.card_ne_one {game : ParityGame V}
    {p : Player} {G D : Finset V} (hG : game.IsSubgame G) (hD : game.IsDominion p G D) :
    D.card ≠ 1 :=
  game.card_ne_one_of_isSubgame (hD.isSubgame hG)

/-- Every dominion `D` in `G` is also a dominion in any subgame `X` with `D ⊆ X ⊆ G`. -/
theorem IsDominion.of_subgame {game : ParityGame V}
    {p : Player} {G X D : Finset V} (hG : game.IsSubgame G) (hX : game.IsSubgame X)
    (hDX : D ⊆ X) (hXG : X ⊆ G) (hD : game.IsDominion p G D) :
    game.IsDominion p X D := by
  refine ⟨hDX, fun v hvD ↦ ?_⟩
  obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v hvD
  have hstepX : ∀ hist, game.AgreesWithPath p G v σ hist →
      (∀ u ∈ hist, u ∈ X) → (hne : hist ≠ []) → game.owner (hist.getLast hne) = p →
      σ hist ∈ X := by
    intro hist hagree _ _ ho
    obtain ⟨ρ', hρ', j, rfl⟩ := game.agreesWithPath_iff_exists.mp hagree
    have hlast : (playPrefix ρ' j).getLast (playPrefix_ne_nil ρ' j) = ρ' j :=
      playPrefix_getLast ρ' j
    rw [hlast] at ho
    have heq := hρ'.step j ho
    rw [← heq]
    exact hDX (hstay ρ' hρ' (j + 1))
  refine ⟨game.restrictStrategy X hX v σ,
    ⟨game.restrictStrategy_isStrategy hX v σ, fun ρ hρ ↦ ?_⟩, fun ρ hρ i ↦ ?_⟩
  · exact hwin.wins ρ
      (game.agreesWithPlay_of_restrictStrategy hG hX hXG hwin.isStrategy hstepX hρ)
  · exact hstay ρ
      (game.agreesWithPlay_of_restrictStrategy hG hX hXG hwin.isStrategy hstepX hρ) i

/-- Every dominion `D` in `G` is also a dominion in the subgame induced by `D` (`main.tex:351`). -/
theorem IsDominion.isDominion_self {game : ParityGame V}
    {p : Player} {G D : Finset V} (hG : game.IsSubgame G) (hD : game.IsDominion p G D) :
    game.IsDominion p D D :=
  hD.of_subgame hG (hD.isSubgame hG) Finset.Subset.rfl hD.subset

/-- If `D` is `p`-closed in `G`, then every `p`-dominion in `D` is a `p`-dominion in `G`
(`main.tex:344, 356`). -/
theorem IsDominion.of_isClosed_subgame {game : ParityGame V} [DecidableEq V]
    [DecidableRel game.graph.Adj]
    {p : Player} {G D E : Finset V} (hG : game.IsSubgame G) (hD : game.IsClosed p G D)
    (hE : game.IsDominion p D E) :
    game.IsDominion p G E := by
  classical
  obtain ⟨hDG, _, hoppD⟩ := game.isClosed_iff.mp hD
  refine ⟨hE.subset.trans hDG, fun v hvE ↦ ?_⟩
  obtain ⟨σ, hwin, hstay⟩ := hE.exists_strategy v hvE
  let σ' : List V → V := fun hist ↦
    if h : hist ≠ [] then
      if ∀ u ∈ hist, u ∈ D then σ hist
      else if hmem : hist.getLast h ∈ G then (hG.exists_succ hmem).choose else v
    else v
  have hσ' : game.IsStrategy p G v σ' := by
    rw [game.isStrategy_iff]
    intro hist hpath ho
    dsimp only [σ']
    rw [dite_eq_left_of_eq_true (eq_true hpath.ne_nil)]
    split_ifs with hall hmem
    · have hpathD : game.IsFinitePath D v hist :=
        ⟨hpath.ne_nil, hpath.head_eq, hall, hpath.isChain⟩
      obtain ⟨hm, ha⟩ := hwin.isStrategy.step hpathD ho
      exact ⟨hDG hm, ha⟩
    · exact (hG.exists_succ hmem).choose_spec
    · exact (hmem (hpath.mem _ (List.getLast_mem hpath.ne_nil))).elim
  have hstayD : ∀ ρ, game.AgreesWithPlay p G v σ' ρ → game.AgreesWithPlay p D v σ ρ := by
    intro ρ hρ
    have hall : ∀ n, (∀ k ≤ n, ρ k ∈ D) ∧
        ∀ k < n, game.owner (ρ k) = p → ρ (k + 1) = σ (playPrefix ρ k) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ by omega⟩
        have : k = 0 := by omega
        subst this
        exact hρ.start.symm ▸ hE.subset hvE
      | succ n ih =>
        have hprefD : ∀ u ∈ playPrefix ρ n, u ∈ D := by
          intro u hu
          obtain ⟨j, hj, rfl⟩ := mem_playPrefix_iff.mp hu
          exact ih.1 j hj
        have hstep_eq : game.owner (ρ n) = p → ρ (n + 1) = σ (playPrefix ρ n) := by
          intro ho
          have h := hρ.step n ho
          dsimp only [σ'] at h
          rw [dite_eq_left_of_eq_true (eq_true (playPrefix_ne_nil ρ n)),
            ite_eq_left_iff.mpr (fun hn ↦ (hn hprefD).elim)] at h
          exact h
        have hnextD : ρ (n + 1) ∈ D := by
          rcases Player.eq_or_eq_opponent p (game.owner (ρ n)) with ho | ho
          · rw [hstep_eq ho]
            have hpathD : game.IsFinitePath D v (playPrefix ρ n) :=
              ⟨playPrefix_ne_nil ρ n, hρ.start ▸ playPrefix_head? ρ n, hprefD,
                (game.isFinitePath_playPrefix hρ.isPlay n).isChain⟩
            exact (hwin.isStrategy.step hpathD (by simpa using ho)).1
          · exact hoppD (ρ n) (ih.1 n le_rfl) ho (ρ (n + 1)) (hρ.isPlay.mem (n + 1))
              (hρ.isPlay.adj n)
        refine ⟨fun k hk ↦ ?_, fun k hk ho ↦ ?_⟩
        · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · exact hnextD
          · exact ih.1 k (by omega)
        · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
          · exact hstep_eq ho
          · exact ih.2 k hlt ho
    exact ⟨⟨fun i ↦ (hall i).1 i le_rfl, hρ.isPlay.adj⟩, hρ.start,
      fun i ho ↦ (hall (i + 1)).2 i (Nat.lt_succ_self i) ho⟩
  refine ⟨σ', ⟨hσ', fun ρ hρ ↦ hwin.wins ρ (hstayD ρ hρ)⟩,
    fun ρ hρ i ↦ hstay ρ (hstayD ρ hρ) i⟩

/-- The union of two dominions of player `p` in `G` is a dominion of `p` in `G` (`main.tex:656`). -/
theorem isDominion_union [DecidableEq V] {p : Player} {G D₁ D₂ : Finset V}
    (h₁ : game.IsDominion p G D₁) (h₂ : game.IsDominion p G D₂) :
    game.IsDominion p G (D₁ ∪ D₂) := by
  refine ⟨Finset.union_subset h₁.subset h₂.subset, fun v hv ↦ ?_⟩
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · obtain ⟨σ, hwin, hstay⟩ := h₁.exists_strategy v hv₁
    exact ⟨σ, hwin, fun ρ hρ i ↦ Finset.mem_union_left D₂ (hstay ρ hρ i)⟩
  · obtain ⟨σ, hwin, hstay⟩ := h₂.exists_strategy v hv₂
    exact ⟨σ, hwin, fun ρ hρ i ↦ Finset.mem_union_right D₁ (hstay ρ hρ i)⟩

/-- Any finite union of dominions of player `p` in `G` is a dominion of `p` in `G`
(`main.tex:340`). -/
theorem isDominion_biUnion [DecidableEq V] {ι : Type*} {p : Player} {G : Finset V} (s : Finset ι)
    (f : ι → Finset V) (hf : ∀ i ∈ s, game.IsDominion p G (f i)) :
    game.IsDominion p G (s.biUnion f) := by
  refine ⟨Finset.biUnion_subset.mpr fun i hi ↦ (hf i hi).subset, fun v hv ↦ ?_⟩
  obtain ⟨i, hi, hvf⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨σ, hwin, hstay⟩ := (hf i hi).exists_strategy v hvf
  exact ⟨σ, hwin, fun ρ hρ k ↦ Finset.mem_biUnion.mpr ⟨i, hi, hstay ρ hρ k⟩⟩

private def firstHitIdx [DecidableEq V] (A : Finset V) (hist : List V) : Option ℕ :=
  hist.findIdx? (fun u ↦ decide (u ∈ A))

private theorem firstHitIdx_eq_some_iff [DecidableEq V] {A : Finset V} {hist : List V} {t : ℕ} :
    firstHitIdx A hist = some t ↔
      ∃ ht : t < hist.length, hist[t] ∈ A ∧ ∀ j < t, (hj : j < hist.length) → hist[j] ∉ A := by
  unfold firstHitIdx
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨ht, hmem, hmin⟩
    exact ⟨ht, of_decide_eq_true hmem, fun j hj _ hmj ↦ hmin j hj (decide_eq_true hmj)⟩
  · rintro ⟨ht, hmem, hmin⟩
    exact ⟨ht, decide_eq_true hmem, fun j hj hmj ↦ hmin j hj (by omega) (of_decide_eq_true hmj)⟩

private theorem firstHitIdx_eq_none_iff [DecidableEq V] {A : Finset V} {hist : List V} :
    firstHitIdx A hist = none ↔ ∀ u ∈ hist, u ∉ A := by
  unfold firstHitIdx
  rw [List.findIdx?_eq_none_iff]
  simp

/-- The `p`-attractor of a `p`-dominion `S` in `G` is a `p`-dominion in `G`
(`main.tex:355, 658`). -/
theorem isDominion_attractor [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G S : Finset V}
    (hG : game.IsSubgame G) (hS : game.IsDominion p G S) :
    game.IsDominion p G (game.attractor p S G) := by
  classical
  set A := game.attractor p S G
  have hstrat := hS.exists_strategy
  refine ⟨game.attractor_subset p S G, fun v hvA ↦ ?_⟩
  let stratS : V → List V → V := fun u hist ↦
    if hu : u ∈ S then (hstrat u hu).choose hist
    else game.attrPosStrategy p S G hG (hist.getLastD v)
  let σ : List V → V := fun hist ↦
    match firstHitIdx S hist with
    | some t =>
      if ht : t < hist.length then stratS (hist[t]) (hist.drop t)
      else game.attrPosStrategy p S G hG (hist.getLastD v)
    | none => game.attrPosStrategy p S G hG (hist.getLastD v)
  have hσ : game.IsStrategy p G v σ := by
    rw [game.isStrategy_iff]
    intro hist hpath ho
    dsimp only [σ]
    cases hfind : firstHitIdx S hist with
    | none =>
      rw [getLastD_eq_getLast hpath.ne_nil v]
      exact game.attrPosStrategy_spec hG (hpath.mem _ (List.getLast_mem hpath.ne_nil))
    | some t =>
      obtain ⟨ht, huS, _⟩ := firstHitIdx_eq_some_iff.mp hfind
      simp only [ht, dite_true, stratS, huS]
      have hdrop_ne : hist.drop t ≠ [] := by simp; omega
      have hdrop_path : game.IsFinitePath G (hist[t]) (hist.drop t) :=
        ⟨hdrop_ne, by simp [List.head?_drop, ht],
          fun x hx ↦ hpath.mem x (List.mem_of_mem_drop hx), hpath.isChain.drop t⟩
      have hdrop_last : (hist.drop t).getLast hdrop_ne = hist.getLast hpath.ne_nil := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.length_drop, List.getElem_drop]
        congr 1; omega
      have hstep := (hstrat (hist[t]) huS).choose_spec.1.isStrategy.step hdrop_path
        (hdrop_last.symm ▸ ho)
      simpa [hdrop_last] using hstep
  have hplay : ∀ ρ, game.AgreesWithPlay p G v σ ρ →
      game.PlayWinsFor p ρ ∧ ∀ i, ρ i ∈ A := by
    intro ρ hρ
    have hreach : ∃ i, ρ i ∈ S := by
      by_contra hno
      push Not at hno
      have hagree : ∀ i, ρ i ∈ A → ρ i ∉ S →
          game.owner (ρ i) = p → ρ (i + 1) = game.attrPosStrategy p S G hG (ρ i) := by
        intro i _ _ ho
        have hnone : firstHitIdx S (playPrefix ρ i) = none := by
          rw [firstHitIdx_eq_none_iff]
          intro u hu
          obtain ⟨j, _, rfl⟩ := mem_playPrefix_iff.mp hu
          exact hno j
        have hstep := hρ.step i ho
        dsimp only [σ] at hstep
        rw [hnone, getLastD_eq_getLast (playPrefix_ne_nil ρ i), playPrefix_getLast] at hstep
        exact hstep
      obtain ⟨j, _, hjS, _⟩ :=
        game.attrPosStrategy_reaches hG hρ.isPlay hagree (hρ.start.symm ▸ hvA)
      exact hno j hjS
    let t := Nat.find hreach
    have htS : ρ t ∈ S := Nat.find_spec hreach
    have htmin : ∀ j < t, ρ j ∉ S := fun j hj ↦ Nat.find_min hreach hj
    have hpre_stay : ∀ j ≤ t, ρ j ∈ A := by
      intro j hj
      induction j with
      | zero => exact hρ.start.symm ▸ hvA
      | succ j ih =>
        have hjA := ih (by omega)
        have hjS := htmin j (by omega)
        have hstep : game.owner (ρ j) = p →
            ρ (j + 1) = game.attrPosStrategy p S G hG (ρ j) := by
          intro ho
          have hnone : firstHitIdx S (playPrefix ρ j) = none := by
            rw [firstHitIdx_eq_none_iff]
            intro u hu
            obtain ⟨r, hr, rfl⟩ := mem_playPrefix_iff.mp hu
            exact htmin r (by omega)
          have h := hρ.step j ho
          dsimp only [σ] at h
          rw [hnone, getLastD_eq_getLast (playPrefix_ne_nil ρ j), playPrefix_getLast] at h
          exact h
        exact (game.attrPosStrategy_step_rank hG hjA hjS (hρ.isPlay.mem (j + 1))
          (hρ.isPlay.adj j) hstep).1
    have hshift : game.AgreesWithPlay p G (ρ t) (hstrat (ρ t) htS).choose
        (fun k ↦ ρ (k + t)) := by
      refine ⟨⟨fun k ↦ hρ.isPlay.mem (k + t), fun k ↦ ?_⟩, by simp, fun k ho ↦ ?_⟩
      · have h1 : k + 1 + t = k + t + 1 := by omega
        rw [h1]; exact hρ.isPlay.adj (k + t)
      · have h1 : k + 1 + t = k + t + 1 := by omega
        rw [h1]
        have hfind : firstHitIdx S (playPrefix ρ (k + t)) = some t := by
          rw [firstHitIdx_eq_some_iff]
          refine ⟨by simp; omega, ?_, fun j hj _ ↦ ?_⟩
          · simp only [playPrefix_getElem]; exact htS
          · simp only [playPrefix_getElem]; exact htmin j hj
        have h := hρ.step (k + t) ho
        dsimp only [σ] at h
        rw [hfind] at h
        dsimp only at h
        have hlt : t < (playPrefix ρ (k + t)).length := by simp; omega
        have helem : (playPrefix ρ (k + t))[t]'hlt = ρ t := playPrefix_getElem ρ (k + t) t hlt
        rw [dite_eq_left_of_eq_true (eq_true hlt), helem, playPrefix_drop] at h
        dsimp only [stratS] at h
        rwa [dite_eq_left_of_eq_true (eq_true htS)] at h
    have hwin_shift := (hstrat (ρ t) htS).choose_spec.1.wins _ hshift
    have hstay_shift := (hstrat (ρ t) htS).choose_spec.2 _ hshift
    refine ⟨(game.playWinsFor_shift p ρ t).mp hwin_shift, fun i ↦ ?_⟩
    by_cases hi : i ≤ t
    · exact hpre_stay i hi
    · have hi' : i - t + t = i := by omega
      rw [← hi']
      exact game.subset_attractor hS.subset (hstay_shift (i - t))
  exact ⟨σ, ⟨hσ, fun ρ hρ ↦ (hplay ρ hρ).1⟩, fun ρ hρ ↦ (hplay ρ hρ).2⟩

/-- Strategy-switching combinator: if `A` is a `p`-dominion in `G` and `C` is a `p`-dominion in
the remaining subgame `G \ A`, then `C ∪ A` is a `p`-dominion in `G` (`main.tex:354, 662`). -/
theorem isDominion_union_of_sdiff [DecidableEq V] {p : Player} {G A C : Finset V}
    (hGA : game.IsSubgame (G \ A))
    (hA : game.IsDominion p G A) (hC : game.IsDominion p (G \ A) C) :
    game.IsDominion p G (C ∪ A) := by
  classical
  have hCG : C ⊆ G := hC.subset.trans Finset.sdiff_subset
  refine ⟨Finset.union_subset hCG hA.subset, fun v hv ↦ ?_⟩
  by_cases hvA : v ∈ A
  · obtain ⟨σ, hwin, hstay⟩ := hA.exists_strategy v hvA
    exact ⟨σ, hwin, fun ρ hρ i ↦ Finset.mem_union_right C (hstay ρ hρ i)⟩
  · have hvC : v ∈ C := (Finset.mem_union.mp hv).resolve_right hvA
    obtain ⟨σC, hwinC, hstayC⟩ := hC.exists_strategy v hvC
    have hA_strat := hA.exists_strategy
    let stratA : V → List V → V := fun u hist ↦
      if hu : u ∈ A then (hA_strat u hu).choose hist else v
    let σ : List V → V := fun hist ↦
      match firstHitIdx A hist with
      | some t => if ht : t < hist.length then stratA (hist[t]) (hist.drop t) else v
      | none => σC hist
    have hσ : game.IsStrategy p G v σ := by
      rw [game.isStrategy_iff]
      intro hist hpath ho
      dsimp only [σ]
      cases hfind : firstHitIdx A hist with
      | none =>
        have hnoA := firstHitIdx_eq_none_iff.mp hfind
        have hpathGA : game.IsFinitePath (G \ A) v hist :=
          ⟨hpath.ne_nil, hpath.head_eq,
            fun u hu ↦ Finset.mem_sdiff.mpr ⟨hpath.mem u hu, hnoA u hu⟩, hpath.isChain⟩
        obtain ⟨hm, ha⟩ := hwinC.isStrategy.step hpathGA ho
        exact ⟨Finset.sdiff_subset hm, ha⟩
      | some t =>
        obtain ⟨ht, huA, _⟩ := firstHitIdx_eq_some_iff.mp hfind
        simp only [ht, dite_true, stratA, huA]
        have hdrop_ne : hist.drop t ≠ [] := by simp; omega
        have hdrop_path : game.IsFinitePath G (hist[t]) (hist.drop t) :=
          ⟨hdrop_ne, by simp [List.head?_drop, ht],
            fun x hx ↦ hpath.mem x (List.mem_of_mem_drop hx), hpath.isChain.drop t⟩
        have hdrop_last : (hist.drop t).getLast hdrop_ne = hist.getLast hpath.ne_nil := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [List.length_drop, List.getElem_drop]
          congr 1; omega
        have hstep := (hA_strat (hist[t]) huA).choose_spec.1.isStrategy.step hdrop_path
          (hdrop_last.symm ▸ ho)
        simpa [hdrop_last] using hstep
    have hplay : ∀ ρ, game.AgreesWithPlay p G v σ ρ →
        game.PlayWinsFor p ρ ∧ ∀ i, ρ i ∈ C ∪ A := by
      intro ρ hρ
      by_cases hhit : ∃ i, ρ i ∈ A
      · let t := Nat.find hhit
        have htA : ρ t ∈ A := Nat.find_spec hhit
        have htmin : ∀ j < t, ρ j ∉ A := fun j hj ↦ Nat.find_min hhit hj
        have hshift : game.AgreesWithPlay p G (ρ t) (hA_strat (ρ t) htA).choose
            (fun k ↦ ρ (k + t)) := by
          refine ⟨⟨fun k ↦ hρ.isPlay.mem (k + t), fun k ↦ ?_⟩, by simp, fun k ho ↦ ?_⟩
          · have h1 : k + 1 + t = k + t + 1 := by omega
            rw [h1]; exact hρ.isPlay.adj (k + t)
          · have h1 : k + 1 + t = k + t + 1 := by omega
            rw [h1]
            have hfind : firstHitIdx A (playPrefix ρ (k + t)) = some t := by
              rw [firstHitIdx_eq_some_iff]
              refine ⟨by simp; omega, ?_, fun j hj _ ↦ ?_⟩
              · simp only [playPrefix_getElem]; exact htA
              · simp only [playPrefix_getElem]; exact htmin j hj
            have h := hρ.step (k + t) ho
            dsimp only [σ] at h
            rw [hfind] at h
            dsimp only at h
            have hlt : t < (playPrefix ρ (k + t)).length := by simp; omega
            have helem : (playPrefix ρ (k + t))[t]'hlt = ρ t := playPrefix_getElem ρ (k + t) t hlt
            rw [dite_eq_left_of_eq_true (eq_true hlt), helem, playPrefix_drop] at h
            dsimp only [stratA] at h
            rwa [dite_eq_left_of_eq_true (eq_true htA)] at h
        have hwin_shift := (hA_strat (ρ t) htA).choose_spec.1.wins _ hshift
        have hstay_shift := (hA_strat (ρ t) htA).choose_spec.2 _ hshift
        refine ⟨(game.playWinsFor_shift p ρ t).mp hwin_shift, fun i ↦ ?_⟩
        by_cases hi : i < t
        · have hpathGA : game.IsFinitePath (G \ A) v (playPrefix ρ i) := by
            refine ⟨playPrefix_ne_nil ρ i, hρ.start ▸ playPrefix_head? ρ i, ?_,
              (game.isFinitePath_playPrefix hρ.isPlay i).isChain⟩
            intro u hu
            obtain ⟨j, hj, rfl⟩ := mem_playPrefix_iff.mp hu
            exact Finset.mem_sdiff.mpr ⟨hρ.isPlay.mem j, htmin j (by omega)⟩
          have hagreeC : ∀ k, (hk : k + 1 < (playPrefix ρ i).length) →
              game.owner (playPrefix ρ i)[k] = p →
              (playPrefix ρ i)[k + 1] = σC ((playPrefix ρ i).take (k + 1)) := by
            intro k hk hok
            simp only [playPrefix_length] at hk
            rw [playPrefix_take (by omega : k ≤ i)]
            simp only [playPrefix_getElem] at hok ⊢
            have hnone : firstHitIdx A (playPrefix ρ k) = none := by
              rw [firstHitIdx_eq_none_iff]
              intro u hu
              obtain ⟨r, hr, rfl⟩ := mem_playPrefix_iff.mp hu
              exact htmin r (by omega)
            have hstep := hρ.step k hok
            dsimp only [σ] at hstep
            rwa [hnone] at hstep
          obtain ⟨ρ', hρ', hpre⟩ := game.extend_path_to_play hGA hwinC.isStrategy hpathGA hagreeC
          have hi_eq : ρ' i = ρ i := by
            have hlen : (playPrefix ρ i).length - 1 = i := by simp
            rw [hlen] at hpre
            have h1 := congrArg (fun l ↦ l.getLast?) hpre
            rw [List.getLast?_eq_some_getLast (playPrefix_ne_nil ρ' i),
              List.getLast?_eq_some_getLast (playPrefix_ne_nil ρ i),
              playPrefix_getLast, playPrefix_getLast] at h1
            exact Option.some.inj h1
          rw [← hi_eq]
          exact Finset.mem_union_left A (hstayC ρ' hρ' i)
        · have hi' : i - t + t = i := by omega
          rw [← hi']
          exact Finset.mem_union_right C (hstay_shift (i - t))
      · push Not at hhit
        have hρC : game.AgreesWithPlay p (G \ A) v σC ρ := by
          refine ⟨⟨fun i ↦ Finset.mem_sdiff.mpr ⟨hρ.isPlay.mem i, hhit i⟩, hρ.isPlay.adj⟩,
            hρ.start, fun i ho ↦ ?_⟩
          have hnone : firstHitIdx A (playPrefix ρ i) = none := by
            rw [firstHitIdx_eq_none_iff]
            intro u hu
            obtain ⟨j, _, rfl⟩ := mem_playPrefix_iff.mp hu
            exact hhit j
          have h := hρ.step i ho
          dsimp only [σ] at h
          rwa [hnone] at h
        exact ⟨hwinC.wins ρ hρC, fun i ↦ Finset.mem_union_left A (hstayC ρ hρC i)⟩
    exact ⟨σ, ⟨hσ, fun ρ hρ ↦ (hplay ρ hρ).1⟩, fun ρ hρ ↦ (hplay ρ hρ).2⟩

/-- Lemma 1 (`lem:att`, disjointness part, `main.tex:182-193`): if `D` is a `p`-dominion in `G`
disjoint from `X ⊆ G`, then `D` is disjoint from `Attr_{p̄}(X, G)`. -/
theorem disjoint_attractor_of_isDominion [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G D X : Finset V}
    (hG : game.IsSubgame G) (hD : game.IsDominion p G D) (hXG : X ⊆ G) (hdisj : Disjoint D X) :
    Disjoint D (game.attractor p.opponent X G) := by
  rw [Finset.disjoint_left]
  intro v hvD hvA
  obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v hvD
  obtain ⟨hvG, τ, hτ, hreach⟩ := (game.mem_attractor_iff_exists_strategy hG hXG).mp hvA
  obtain ⟨ρ, hρσ, hρτ⟩ := game.exists_joint_play hvG hwin.isStrategy hτ
  obtain ⟨i, hiX⟩ := hreach ρ hρτ
  have hiD : ρ i ∈ D := hstay ρ hρσ i
  exact Finset.disjoint_left.mp hdisj hiD hiX

/-- Lemma 1 (`lem:att`, `main.tex:182-185`): if `D` is a dominion of player `p` in subgame `G`
and `X ⊆ G` is disjoint from `D`, then `D` is also a dominion of `p` in
`G \ Attr_{p̄}(X, G)`. -/
theorem isDominion_sdiff_attractor [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G D X : Finset V}
    (hG : game.IsSubgame G) (hD : game.IsDominion p G D) (hXG : X ⊆ G) (hdisj : Disjoint D X) :
    game.IsDominion p (G \ game.attractor p.opponent X G) D := by
  have hdisjA := game.disjoint_attractor_of_isDominion hG hD hXG hdisj
  have hDsub : D ⊆ G \ game.attractor p.opponent X G := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hD.subset hv, Finset.disjoint_left.mp hdisjA hv⟩
  exact hD.of_subgame hG (game.isSubgame_sdiff_attractor hG) hDsub Finset.sdiff_subset

/-- Lemma 2 (`lem:domstrat`, `main.tex:195-198`): if `D` is a dominion of player `p` in subgame `G`
and `X ⊆ G` is `p̄`-closed in `G`, then `D ∩ X` is a dominion of `p` in `X`. -/
theorem isDominion_inter_of_isClosed [DecidableEq V] [DecidableRel game.graph.Adj]
    {p : Player} {G D X : Finset V}
    (hG : game.IsSubgame G) (hD : game.IsDominion p G D) (hX : game.IsClosed p.opponent G X) :
    game.IsDominion p X (D ∩ X) := by
  have hXsub : game.IsSubgame X := hX.isSubgame hG
  obtain ⟨hXG, _, hoppX⟩ := game.isClosed_iff.mp hX
  refine ⟨Finset.inter_subset_right, fun v hv ↦ ?_⟩
  have hvD : v ∈ D := (Finset.mem_inter.mp hv).1
  obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v hvD
  have hstepX : ∀ hist, game.AgreesWithPath p G v σ hist →
      (∀ u ∈ hist, u ∈ X) → (hne : hist ≠ []) → game.owner (hist.getLast hne) = p →
      σ hist ∈ X := by
    intro hist hagree hmemX _ ho
    obtain ⟨ρ', hρ', j, rfl⟩ := game.agreesWithPath_iff_exists.mp hagree
    have hpathG := hρ'.start ▸ game.isFinitePath_playPrefix hρ'.isPlay j
    have hlast_eq : (playPrefix ρ' j).getLast (playPrefix_ne_nil ρ' j) = ρ' j :=
      playPrefix_getLast ρ' j
    have hlastX : ρ' j ∈ X := hmemX (ρ' j) (by rw [← hlast_eq]; exact List.getLast_mem _)
    have hstep := hwin.isStrategy.step hpathG ho
    exact hoppX (ρ' j) hlastX (by rw [Player.opponent_opponent]; exact hlast_eq ▸ ho)
      (σ (playPrefix ρ' j)) hstep.1 (hlast_eq ▸ hstep.2)
  refine ⟨game.restrictStrategy X hXsub v σ,
    ⟨game.restrictStrategy_isStrategy hXsub v σ, fun ρ hρ ↦ ?_⟩, fun ρ hρ i ↦ ?_⟩
  · exact hwin.wins ρ
      (game.agreesWithPlay_of_restrictStrategy hG hXsub hXG hwin.isStrategy hstepX hρ)
  · have hρG := game.agreesWithPlay_of_restrictStrategy hG hXsub hXG hwin.isStrategy hstepX hρ
    exact Finset.mem_inter.mpr ⟨hstay ρ hρG i, hρ.isPlay.mem i⟩

/-- Lemma 3 (`lem:no-h`, `main.tex:206-209`): if all priorities in a non-empty dominion `D` of
player `p` are at most `d'`, and `d'` is not of `p`'s parity, then `D` contains a non-empty
sub-dominion `C` without vertices of priority `d'`. -/
theorem exists_subdominion_avoiding_priority {p : Player} {G D : Finset V} {d' : ℕ}
    (hG : game.IsSubgame G) (hD : game.IsDominion p G D) (hne : D.Nonempty)
    (hmax : ∀ v ∈ D, game.priority v ≤ d') (hpar : ¬ p.hasParity d') :
    ∃ C, C ⊆ D ∧ C.Nonempty ∧ game.IsDominion p G C ∧ ∀ v ∈ C, game.priority v ≠ d' := by
  classical
  obtain ⟨v₀, hv₀D⟩ := hne
  obtain ⟨σ, hwin, hstay⟩ := hD.exists_strategy v₀ hv₀D
  let goodPath (hist : List V) : Prop :=
    game.AgreesWithPath p G v₀ σ hist ∧
    ∀ ext : List V, game.AgreesWithPath p G v₀ σ (hist ++ ext) →
      ∀ hne' : hist ++ ext ≠ [], game.priority ((hist ++ ext).getLast hne') ≠ d'
  let C : Finset V := D.filter (fun v ↦ ∃ hist, goodPath hist ∧ hist.getLast? = some v)
  have hCD : C ⊆ D := Finset.filter_subset _ D
  have hno_d' : ∀ v ∈ C, game.priority v ≠ d' := by
    intro v hvC
    obtain ⟨_, hist, ⟨hagree, hnoext⟩, hlast⟩ := Finset.mem_filter.mp hvC
    have hne_hist : hist ≠ [] := by intro h; simp [h] at hlast
    have hlast_eq : hist.getLast hne_hist = v := by
      rw [List.getLast?_eq_some_getLast hne_hist] at hlast
      exact Option.some.inj hlast
    have h0 := hnoext [] (by simpa using hagree) (by simpa using hne_hist)
    simpa [hlast_eq] using h0
  have hC_ne : C.Nonempty := by
    by_contra hC_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
    have hex_ext : ∀ hist, game.AgreesWithPath p G v₀ σ hist →
        ∃ ext : List V, game.AgreesWithPath p G v₀ σ (hist ++ ext) ∧
          ∃ hne' : hist ++ ext ≠ [], game.priority ((hist ++ ext).getLast hne') = d' := by
      intro hist hagree
      by_contra hnone
      push Not at hnone
      obtain ⟨ρ, hρ, j, rfl⟩ := game.agreesWithPath_iff_exists.mp hagree
      have hgood : goodPath (playPrefix ρ j) :=
        ⟨game.agreesWithPath_iff_exists.mpr ⟨ρ, hρ, j, rfl⟩,
          fun ext hext hne' ↦ hnone ext hext hne'⟩
      have hmemC : ρ j ∈ C := by
        rw [Finset.mem_filter]
        refine ⟨hstay ρ hρ j, playPrefix ρ j, hgood, ?_⟩
        rw [List.getLast?_eq_some_getLast (playPrefix_ne_nil ρ j), playPrefix_getLast]
      rw [hC_empty] at hmemC
      exact Finset.notMem_empty _ hmemC
    have hex_step : ∀ hist, game.AgreesWithPath p G v₀ σ hist →
        ∃ w, game.AgreesWithPath p G v₀ σ (hist ++ [w]) := by
      intro hist hagree
      obtain ⟨ρ, hρ, j, rfl⟩ := game.agreesWithPath_iff_exists.mp hagree
      exact ⟨ρ (j + 1), game.agreesWithPath_iff_exists.mpr ⟨ρ, hρ, j + 1, playPrefix_succ ρ j⟩⟩
    let initPath : {h : List V // game.AgreesWithPath p G v₀ σ h} :=
      ⟨[v₀], by
        rw [game.agreesWithPath_iff hG hwin.isStrategy]
        exact ⟨⟨by simp, rfl,
          fun u hu ↦ by simp only [List.mem_singleton] at hu; exact hu ▸ hD.subset hv₀D,
          List.isChain_singleton v₀⟩, fun i hi _ ↦ by simp at hi⟩⟩
    let stepPath (x : {h : List V // game.AgreesWithPath p G v₀ σ h}) :
        {h : List V // game.AgreesWithPath p G v₀ σ h} :=
      let q := x.1 ++ (hex_ext x.1 x.2).choose
      let hq : game.AgreesWithPath p G v₀ σ q := (hex_ext x.1 x.2).choose_spec.1
      ⟨q ++ [(hex_step q hq).choose], (hex_step q hq).choose_spec⟩
    let chain : ℕ → {h : List V // game.AgreesWithPath p G v₀ σ h} :=
      Nat.rec initPath (fun _ acc ↦ stepPath acc)
    have hchain_succ : ∀ k, chain (k + 1) = stepPath (chain k) := fun _ ↦ rfl
    have hlen_grow : ∀ k, (chain k).1.length + 1 ≤ (chain (k + 1)).1.length := by
      intro k
      rw [hchain_succ]
      simp only [stepPath, List.length_append, List.length_singleton]
      omega
    have hlen_ge : ∀ k, k + 1 ≤ (chain k).1.length := by
      intro k
      induction k with
      | zero => simp [chain, initPath]
      | succ k ih => have := hlen_grow k; omega
    have hprefix : ∀ k, (chain k).1 <+: (chain (k + 1)).1 := by
      intro k
      rw [hchain_succ]
      simp only [stepPath, List.append_assoc]
      exact List.prefix_append _ _
    have hprefix_le : ∀ {j k}, j ≤ k → (chain j).1 <+: (chain k).1 := by
      intro j k hjk
      induction k with
      | zero =>
        have : j = 0 := by omega
        subst this
        exact List.prefix_rfl
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · exact List.prefix_rfl
        · exact (ih (by omega)).trans (hprefix k)
    let ρ : ℕ → V := fun i ↦ (chain i).1[i]'(by have := hlen_ge i; omega)
    have hget_eq : ∀ {i k}, i ≤ k → (hi : i < (chain k).1.length) →
        (chain k).1[i]'hi = ρ i := by
      intro i k hik hi
      obtain ⟨t, ht⟩ := hprefix_le hik
      have hi' : i < (chain i).1.length := by have := hlen_ge i; omega
      have h1 : (chain k).1[i]'hi = ((chain i).1 ++ t)[i]'(by rw [ht]; exact hi) := by
        congr 1; exact ht.symm
      rw [h1, List.getElem_append_left hi']
    have hpref_eq : ∀ i, playPrefix ρ i = (chain i).1.take (i + 1) := by
      intro i
      apply List.ext_getElem
      · simp only [playPrefix_length, List.length_take]
        have := hlen_ge i; omega
      · intro j hj₁ _
        simp only [playPrefix_getElem, List.getElem_take]
        simp only [playPrefix_length] at hj₁
        exact (hget_eq (by omega) (by have := hlen_ge i; omega)).symm
    have hρ_agree : game.AgreesWithPlay p G v₀ σ ρ := by
      refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_, fun i ho ↦ ?_⟩
      · have hpath := ((game.agreesWithPath_iff hG hwin.isStrategy).mp (chain i).2).1
        exact hpath.mem _ (List.getElem_mem _)
      · have hpath := ((game.agreesWithPath_iff hG hwin.isStrategy).mp (chain (i + 1)).2).1
        have hlt : i + 1 < (chain (i + 1)).1.length := by have := hlen_ge (i + 1); omega
        have hch := List.isChain_iff_getElem.mp hpath.isChain i hlt
        have h1 : (chain (i + 1)).1[i]'(by omega) = ρ i :=
          hget_eq (i := i) (k := i + 1) (by omega) (by omega)
        have h2 : (chain (i + 1)).1[i + 1]'hlt = ρ (i + 1) := hget_eq le_rfl hlt
        rwa [h1, h2] at hch
      · rfl
      · have hspec := ((game.agreesWithPath_iff hG hwin.isStrategy).mp (chain (i + 1)).2).2
        have hlt : i + 1 < (chain (i + 1)).1.length := by have := hlen_ge (i + 1); omega
        have h1 : (chain (i + 1)).1[i]'(by omega) = ρ i :=
          hget_eq (i := i) (k := i + 1) (by omega) (by omega)
        have h2 : (chain (i + 1)).1[i + 1]'hlt = ρ (i + 1) := hget_eq le_rfl hlt
        have ho' : game.owner ((chain (i + 1)).1[i]'(by omega)) = p := h1.symm ▸ ho
        have heq := hspec i hlt ho'
        rw [h2] at heq
        have htake_eq : (chain (i + 1)).1.take (i + 1) = playPrefix ρ i := by
          rw [hpref_eq i]
          obtain ⟨t, ht⟩ := hprefix i
          rw [← ht, List.take_append_of_le_length (by have := hlen_ge i; omega)]
        rwa [htake_eq] at heq
    have hd'_inf : d' ∈ game.infOftenPriorities ρ := by
      rw [game.mem_infOftenPriorities_iff]
      intro N
      set q := (chain N).1 ++ (hex_ext (chain N).1 (chain N).2).choose
      obtain ⟨_, hqne, hqlast⟩ := (hex_ext (chain N).1 (chain N).2).choose_spec
      set idx := q.length - 1
      have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hqne
      have hidx_ge : N ≤ idx := by
        have hN := hlen_ge N
        have hqlen : (chain N).1.length ≤ q.length := by simp [q]
        omega
      have hidx_lt_succ : idx < (chain (N + 1)).1.length := by
        have hlen_succ : (chain (N + 1)).1.length = q.length + 1 := by
          rw [hchain_succ]
          simp only [stepPath, q, List.length_append, List.length_singleton]
        omega
      have hchain_idx : (chain (N + 1)).1[idx]'hidx_lt_succ = q.getLast hqne := by
        have hsucc_val : (chain (N + 1)).1 = q ++ [(hex_step q
            (hex_ext (chain N).1 (chain N).2).choose_spec.1).choose] := rfl
        have hlt_q : idx < q.length := by omega
        have h1 : (chain (N + 1)).1[idx]'hidx_lt_succ =
            (q ++ [(hex_step q (hex_ext (chain N).1 (chain N).2).choose_spec.1).choose])[idx]'(by
              rw [← hsucc_val]; exact hidx_lt_succ) := by
          congr 1
        rw [h1, List.getElem_append_left hlt_q, List.getLast_eq_getElem]
      have hρ_idx : ρ idx = q.getLast hqne := by
        have h1 := hget_eq (i := idx) (k := max idx (N + 1)) (le_max_left _ _)
          (by have := hlen_ge (max idx (N + 1)); omega)
        have h2 : (chain (max idx (N + 1))).1[idx]'(by
            have := hlen_ge (max idx (N + 1)); omega) = (chain (N + 1)).1[idx]'hidx_lt_succ := by
          obtain ⟨t, ht⟩ := hprefix_le (le_max_right idx (N + 1))
          have hsub : (chain (max idx (N + 1))).1[idx]'(by
              have := hlen_ge (max idx (N + 1)); omega) =
              ((chain (N + 1)).1 ++ t)[idx]'(by
                rw [ht]; have := hlen_ge (max idx (N + 1)); omega) := by
            congr 1; exact ht.symm
          rw [hsub, List.getElem_append_left hidx_lt_succ]
        rw [← h1, h2, hchain_idx]
      exact ⟨idx, hidx_ge, hρ_idx.symm ▸ hqlast⟩
    obtain ⟨k, hk, hmaxk, hpark⟩ := game.playWinsFor_iff.mp (hwin.wins ρ hρ_agree)
    have hk_le : k ≤ d' := by
      obtain ⟨i, _, hi⟩ := game.mem_infOftenPriorities_iff.mp hk 0
      rw [← hi]
      exact hmax (ρ i) (hstay ρ hρ_agree i)
    have hd'_le : d' ≤ k := hmaxk d' hd'_inf
    have hkd : k = d' := le_antisymm hk_le hd'_le
    exact hpar (hkd ▸ hpark)
  refine ⟨C, hCD, hC_ne, ⟨hCD.trans hD.subset, fun v hvC ↦ ?_⟩, hno_d'⟩
  have hex_good : ∃ hist, goodPath hist ∧ hist.getLast? = some v := (Finset.mem_filter.mp hvC).2
  let hist_v := hex_good.choose
  have hgood_v : goodPath hist_v := hex_good.choose_spec.1
  have hlast_v : hist_v.getLast? = some v := hex_good.choose_spec.2
  have hne_v : hist_v ≠ [] := by intro h; simp [h] at hlast_v
  have hlast_eq : hist_v.getLast hne_v = v := by
    rw [List.getLast?_eq_some_getLast hne_v] at hlast_v
    exact Option.some.inj hlast_v
  have hdrop_append : ∀ hist : List V, hist ≠ [] → hist.head? = some v →
      hist_v.dropLast ++ hist = hist_v ++ hist.tail := by
    intro hist hne hhead
    cases hist with
    | nil => exact (hne rfl).elim
    | cons a l =>
      have ha : a = v := by simpa using hhead
      rw [ha]
      simp only [List.tail_cons]
      have hsplit : hist_v.dropLast ++ [v] = hist_v := by
        rw [← hlast_eq]
        exact List.dropLast_append_getLast hne_v
      calc
        hist_v.dropLast ++ v :: l = (hist_v.dropLast ++ [v]) ++ l := by
          rw [List.append_assoc, List.singleton_append]
        _ = hist_v ++ l := by rw [hsplit]
  let σ_v : List V → V := fun hist ↦ σ (hist_v.dropLast ++ hist)
  have hpath_v : game.IsFinitePath G v₀ hist_v :=
    ((game.agreesWithPath_iff hG hwin.isStrategy).mp hgood_v.1).1
  have hconcat_path : ∀ hist, game.IsFinitePath G v hist →
      game.IsFinitePath G v₀ (hist_v.dropLast ++ hist) := by
    intro hist hpath
    rw [hdrop_append hist hpath.ne_nil hpath.head_eq]
    cases hist with
    | nil => exact (hpath.ne_nil rfl).elim
    | cons a l =>
      have ha : a = v := by simpa using hpath.head_eq
      rw [ha] at hpath
      simp only [List.tail_cons]
      refine ⟨by simp [hne_v], ?_, ?_, ?_⟩
      · cases hv_cases : hist_v with
        | nil => exact (hne_v hv_cases).elim
        | cons x xs => simpa [hv_cases] using hpath_v.head_eq
      · intro u hu
        rw [List.mem_append] at hu
        rcases hu with hu | hu
        · exact hpath_v.mem u hu
        · exact hpath.mem u (List.mem_cons_of_mem v hu)
      · rw [List.isChain_append]
        refine ⟨hpath_v.isChain, ?_, ?_⟩
        · cases l with
          | nil => exact List.isChain_nil
          | cons b bs => exact (List.isChain_cons.mp hpath.isChain).2
        · intro x hx y hy
          rw [List.getLast?_eq_some_getLast hne_v] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          subst hx
          rw [hlast_eq]
          cases l with
          | nil => simp at hy
          | cons b bs =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact (List.isChain_cons_cons.mp hpath.isChain).1
  have hσ_v : game.IsStrategy p G v σ_v := by
    rw [game.isStrategy_iff]
    intro hist hpath ho
    have hcat := hconcat_path hist hpath
    have hlast_cat : (hist_v.dropLast ++ hist).getLast hcat.ne_nil = hist.getLast hpath.ne_nil :=
      List.getLast_append_of_ne_nil _ hpath.ne_nil
    have hstep := hwin.isStrategy.step hcat (hlast_cat.symm ▸ ho)
    simpa [σ_v, hlast_cat] using hstep
  have hprepend : ∀ ρ, game.AgreesWithPlay p G v σ_v ρ →
      ∃ ρ', game.AgreesWithPlay p G v₀ σ ρ' ∧
        (∀ i, ρ' (i + hist_v.dropLast.length) = ρ i) ∧
        (∀ i, playPrefix ρ' (i + hist_v.dropLast.length) =
          hist_v.dropLast ++ playPrefix ρ i) := by
    intro ρ hρ
    set m := hist_v.dropLast.length
    have hm_len : hist_v.length = m + 1 := by
      have := List.length_pos_of_ne_nil hne_v
      simp only [m, List.length_dropLast]
      omega
    have hhead0 : hist_v[0]'(by omega) = v₀ := by
      have hh := hpath_v.head_eq
      rw [List.head?_eq_getElem?] at hh
      simp only [show 0 < hist_v.length by omega, getElem?_pos, Option.some.injEq] at hh
      exact hh
    have hlast_at_m : hist_v[m]'(by omega) = v := by
      trans hist_v.getLast hne_v
      · rw [List.getLast_eq_getElem]; congr 1; omega
      · exact hlast_eq
    let ρ' : ℕ → V := fun k ↦
      if hk : k < m then hist_v[k]'(by omega) else ρ (k - m)
    have hρ'_shift : ∀ i, ρ' (i + m) = ρ i := by
      intro i
      simp only [ρ', show ¬ i + m < m by omega, dite_false, Nat.add_sub_cancel]
    have hρ'_pref : ∀ i, playPrefix ρ' (i + m) = hist_v.dropLast ++ playPrefix ρ i := by
      intro i
      apply List.ext_getElem
      · simp only [playPrefix_length, List.length_append, m]; omega
      · intro k hk₁ _
        simp only [playPrefix_getElem, List.getElem_append]
        by_cases hk : k < hist_v.dropLast.length
        · rw [dite_eq_left_of_eq_true (eq_true hk)]
          have hkm : k < m := hk
          simp only [ρ', hkm, dite_true, List.getElem_dropLast]
        · rw [dite_eq_right_of_eq_false (eq_false hk)]
          have hkm : ¬ k < m := hk
          simp only [ρ', hkm, dite_false]
          rfl
    have hρ'_pref_lt : ∀ k < m, playPrefix ρ' k = hist_v.take (k + 1) := by
      intro k hk
      apply List.ext_getElem
      · simp only [playPrefix_length, List.length_take]; omega
      · intro r hr₁ _
        simp only [playPrefix_length] at hr₁
        simp only [playPrefix_getElem, List.getElem_take, ρ', show r < m by omega, dite_true]
    have hagree_v := ((game.agreesWithPath_iff hG hwin.isStrategy).mp hgood_v.1).2
    have hρ'_agree : game.AgreesWithPlay p G v₀ σ ρ' := by
      refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_, fun k ho ↦ ?_⟩
      · by_cases hk : k < m
        · simp only [ρ', hk, dite_true]
          exact hpath_v.mem _ (List.getElem_mem _)
        · simp only [ρ', hk, dite_false]
          exact hρ.isPlay.mem (k - m)
      · by_cases hk : k + 1 < m
        · simp only [ρ', show k < m by omega, hk, dite_true]
          exact List.isChain_iff_getElem.mp hpath_v.isChain k (by omega)
        · by_cases hk' : k < m
          · have hkm : k + 1 = m := by omega
            have h1 : ρ' k = hist_v[k]'(by omega) := by simp only [ρ', hk', dite_true]
            have h2 : ρ' (k + 1) = v := by
              dsimp only [ρ']
              rw [dite_eq_right_of_eq_false (eq_false hk), hkm, Nat.sub_self, hρ.start]
            rw [h1, h2]
            have hch := List.isChain_iff_getElem.mp hpath_v.isChain k (by omega)
            have hidx : hist_v[k + 1]'(by omega) = hist_v[m]'(by omega) := by
              congr 1
            rw [hidx, hlast_at_m] at hch
            exact hch
          · simp only [ρ', hk', hk, dite_false]
            have hsub : k + 1 - m = (k - m) + 1 := by omega
            rw [hsub]
            exact hρ.isPlay.adj (k - m)
      · by_cases hm0 : 0 < m
        · simp only [ρ', hm0, dite_true]
          exact hhead0
        · have hm0' : m = 0 := by omega
          have h1 : ρ' 0 = v := by
            dsimp only [ρ']
            rw [dite_eq_right_of_eq_false (eq_false hm0), hm0', Nat.sub_zero, hρ.start]
          have h0m : hist_v[0]'(by omega) = hist_v[m]'(by omega) := by
            congr 1; exact hm0'.symm
          rw [h1, ← hlast_at_m, ← h0m, hhead0]
      · by_cases hk : k < m
        · rw [hρ'_pref_lt k hk]
          have hok : game.owner (hist_v[k]'(by omega)) = p := by simpa [ρ', hk] using ho
          have hstep := hagree_v k (by omega) hok
          by_cases hk1 : k + 1 < m
          · simpa [ρ', hk1] using hstep
          · have hkm : k + 1 = m := by omega
            have h2 : ρ' (k + 1) = v := by
              dsimp only [ρ']
              rw [dite_eq_right_of_eq_false (eq_false hk1), hkm, Nat.sub_self, hρ.start]
            have hidx : hist_v[k + 1]'(by omega) = hist_v[m]'(by omega) := by
              congr 1
            rw [h2, ← hlast_at_m, ← hidx]
            exact hstep
        · have hkm : k = (k - m) + m := by omega
          have hkm1 : k + 1 = (k - m + 1) + m := by omega
          rw [hkm] at ho
          rw [hρ'_shift] at ho
          rw [hkm, hρ'_pref (k - m)]
          have hgoal : ρ' (k + 1) = ρ (k - m + 1) := by rw [hkm1, hρ'_shift]
          have hbase : ρ' ((k - m) + m + 1) = ρ (k - m + 1) := by
            rw [← hkm, hgoal]
          rw [hbase]
          exact hρ.step (k - m) ho
    exact ⟨ρ', hρ'_agree, hρ'_shift, hρ'_pref⟩
  refine ⟨σ_v, ⟨hσ_v, fun ρ hρ ↦ ?_⟩, fun ρ hρ i ↦ ?_⟩
  · obtain ⟨ρ', hρ', hshift, _⟩ := hprepend ρ hρ
    have hwin' := hwin.wins ρ' hρ'
    have hfun : (fun k ↦ ρ' (k + hist_v.dropLast.length)) = ρ := funext hshift
    rw [← hfun, game.playWinsFor_shift]
    exact hwin'
  · obtain ⟨ρ', hρ', hshift, hpref⟩ := hprepend ρ hρ
    rw [Finset.mem_filter]
    refine ⟨(hshift i) ▸ hstay ρ' hρ' (i + hist_v.dropLast.length),
      playPrefix ρ' (i + hist_v.dropLast.length),
      ⟨game.agreesWithPath_iff_exists.mpr ⟨ρ', hρ', _, rfl⟩, ?_⟩, ?_⟩
    · intro ext hext hne'
      have heq_list : playPrefix ρ' (i + hist_v.dropLast.length) ++ ext =
          hist_v ++ ((playPrefix ρ i).tail ++ ext) := by
        rw [hpref i, hdrop_append (playPrefix ρ i) (playPrefix_ne_nil ρ i)
          (hρ.start ▸ playPrefix_head? ρ i), List.append_assoc]
      have hlast_eq' : (playPrefix ρ' (i + hist_v.dropLast.length) ++ ext).getLast hne' =
          (hist_v ++ ((playPrefix ρ i).tail ++ ext)).getLast (heq_list ▸ hne') := by
        congr 1
      rw [hlast_eq']
      exact hgood_v.2 _ (heq_list ▸ hext) (heq_list ▸ hne')
    · rw [List.getLast?_eq_some_getLast (playPrefix_ne_nil ρ' _), playPrefix_getLast, hshift i]

end GeneralDominions

end ParityGame

end Papers.arxiv_2104_09717
