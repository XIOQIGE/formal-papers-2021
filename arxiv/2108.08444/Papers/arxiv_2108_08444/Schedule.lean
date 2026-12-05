module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.SchedulePhase2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Sections 3–4: Complete `TTP(2)` Schedule Assembly and Feasibility for `n = 4m + 2` (`m ≥ 4`)

This module combines Phase 1 (`SchedulePhase1.lean`) and Phase 2 (`SchedulePhase2.lean`) into
Imahori's full `2 * (4m + 2 - 1)`-slot schedule `imahoriSchedule m hm r` (`main.tex:237-549`),
proves double round-robin coverage, no-three-consecutive home/away games across the Phase 1 /
Phase 2 boundary, and no-repeater feasibility, and provides an explicit `n = 4` witness
`ttp2Schedule_four_witness`.

## Main definitions

* `Papers.arxiv_2108_08444.fullGame`: combined Phase 1 + Phase 2 game assignment.
* `Papers.arxiv_2108_08444.imahoriSchedule`: verified `TTP2Schedule (4 * m + 2)` for every
  `m ≥ 4` and initial cyclic shift `r : Fin (2 * m - 3)`.
* `Papers.arxiv_2108_08444.ttp2Schedule_four_witness`: concrete feasible `TTP2Schedule 4`.

## Main results

* `Papers.arxiv_2108_08444.imahoriSchedule_phase1`,
  `Papers.arxiv_2108_08444.imahoriSchedule_phase2`: explicit slot equations for cost analysis
  in `Analysis.lean`.
-/

public section

namespace Papers.arxiv_2108_08444

/-- Full `2 * (4 * m + 2 - 1) = 4 * (2 * m - 3) + 14` slot game assignment. -/
def fullGame (m : ℕ) (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) (slot : Fin (2 * (4 * m + 2 - 1))) : Fin (4 * m + 2) × Bool :=
  if hs : slot.val < 4 * (2 * m - 3) then
    phase1Game m hm r ⟨slot.val / 4, by omega⟩ ⟨slot.val % 4, Nat.mod_lt _ (by omega)⟩ i
  else
    phase2Game m hm ⟨slot.val - 4 * (2 * m - 3), by omega⟩ i


/-! ### Pigeonhole lemma for `double_round_robin` -/

private theorem drr_of_surjective {n : ℕ}
    (opp : Fin n → Fin (2 * (n - 1)) → Fin n)
    (isHome : Fin n → Fin (2 * (n - 1)) → Bool)
    (hnoself : ∀ i r, opp i r ≠ i)
    (hsurj : ∀ i j : Fin n, i ≠ j → ∀ b : Bool, ∃ r, opp i r = j ∧ isHome i r = b) :
    ∀ i j : Fin n, i ≠ j →
      (∃! r, opp i r = j ∧ isHome i r = true) ∧
      (∃! r, opp i r = j ∧ isHome i r = false) := by
  intro i
  let φ : Fin (2 * (n - 1)) → { x : Fin n // x ≠ i } × Bool :=
    fun r => (⟨opp i r, hnoself i r⟩, isHome i r)
  have hcard : Fintype.card (Fin (2 * (n - 1))) = Fintype.card ({ x : Fin n // x ≠ i } × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    have hsub : Fintype.card { x : Fin n // x ≠ i } = n - 1 := by
      have h1 := Fintype.card_subtype_compl (fun x : Fin n => x = i)
      simp only [Fintype.card_fin, Fintype.card_unique] at h1
      exact h1
    rw [hsub]
    omega
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨j, hj⟩, b⟩
    obtain ⟨r, hr1, hr2⟩ := hsurj i j hj.symm b
    exact ⟨r, Prod.ext (Subtype.ext hr1) hr2⟩
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard⟩
  intro j hij
  constructor
  · obtain ⟨r, hr1, hr2⟩ := hsurj i j hij true
    refine ⟨r, ⟨hr1, hr2⟩, fun r' hr' => hφ_bij.1 ?_⟩
    exact Prod.ext (Subtype.ext (hr'.1.trans hr1.symm)) (hr'.2.trans hr2.symm)
  · obtain ⟨r, hr1, hr2⟩ := hsurj i j hij false
    refine ⟨r, ⟨hr1, hr2⟩, fun r' hr' => hφ_bij.1 ?_⟩
    exact Prod.ext (Subtype.ext (hr'.1.trans hr1.symm)) (hr'.2.trans hr2.symm)

/-! ### Double round-robin coverage (surjectivity) -/

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private theorem fullGame_surjective {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (i j : Fin (4 * m + 2)) (hij : i ≠ j) (h : Bool) :
    ∃ slot : Fin (2 * (4 * m + 2 - 1)),
      (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
  let B := 2 * m - 3
  have hB : 5 ≤ B := by omega
  have hBodd : B % 2 = 1 := by omega
  -- Helper to lift a Phase 1 match into `fullGame`
  have liftP1 : ∀ (b : Fin (2 * m - 3)) (s : Fin 4),
      (phase1Game m hm r b s i).1 = j → (phase1Game m hm r b s i).2 = h →
      ∃ slot : Fin (2 * (4 * m + 2 - 1)),
        (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
    intro b s h1 h2
    refine ⟨⟨4 * b.val + s.val, by omega⟩, ?_, ?_⟩
    · unfold fullGame
      have hlt : 4 * b.val + s.val < 4 * (2 * m - 3) := by omega
      have hdiv : (⟨(4 * b.val + s.val) / 4, by omega⟩ : Fin (2 * m - 3)) = b :=
        Fin.ext (by dsimp; omega)
      have hmod : (⟨(4 * b.val + s.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s :=
        Fin.ext (by dsimp; omega)
      simp only [hlt, ↓reduceDIte, hdiv, hmod, h1]
    · unfold fullGame
      have hlt : 4 * b.val + s.val < 4 * (2 * m - 3) := by omega
      have hdiv : (⟨(4 * b.val + s.val) / 4, by omega⟩ : Fin (2 * m - 3)) = b :=
        Fin.ext (by dsimp; omega)
      have hmod : (⟨(4 * b.val + s.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s :=
        Fin.ext (by dsimp; omega)
      simp only [hlt, ↓reduceDIte, hdiv, hmod, h2]
  -- Helper to lift a Phase 2 half-slot match (choosing mirror bit to hit `h`!) into `fullGame`
  have liftP2 : ∀ (s7 : Fin 7),
      (phase2Game m hm ⟨s7.val, by omega⟩ i).1 = j →
      ∃ slot : Fin (2 * (4 * m + 2 - 1)),
        (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
    intro s7 h1
    by_cases hmatch : (phase2Game m hm ⟨s7.val, by omega⟩ i).2 = h
    · refine ⟨⟨4 * B + s7.val, by omega⟩, ?_, ?_⟩
      · unfold fullGame
        have hge : ¬(4 * B + s7.val < 4 * (2 * m - 3)) := by omega
        have hsub : (⟨4 * B + s7.val - 4 * (2 * m - 3), by omega⟩ : Fin 14) = ⟨s7.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hge, ↓reduceDIte, hsub, h1]
      · unfold fullGame
        have hge : ¬(4 * B + s7.val < 4 * (2 * m - 3)) := by omega
        have hsub : (⟨4 * B + s7.val - 4 * (2 * m - 3), by omega⟩ : Fin 14) = ⟨s7.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hge, ↓reduceDIte, hsub, hmatch]
    · refine ⟨⟨4 * B + (7 + s7.val), by omega⟩, ?_, ?_⟩
      · unfold fullGame
        have hge : ¬(4 * B + (7 + s7.val) < 4 * (2 * m - 3)) := by omega
        have hsub : (⟨4 * B + (7 + s7.val) - 4 * (2 * m - 3), by omega⟩ : Fin 14) =
            ⟨7 + s7.val, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hge, ↓reduceDIte, hsub]
        rw [phase2Game_mirror_fst m hm s7 i, h1]
      · unfold fullGame
        have hge : ¬(4 * B + (7 + s7.val) < 4 * (2 * m - 3)) := by omega
        have hsub : (⟨4 * B + (7 + s7.val) - 4 * (2 * m - 3), by omega⟩ : Fin 14) =
            ⟨7 + s7.val, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hge, ↓reduceDIte, hsub]
        rw [phase2Game_mirror_snd m hm s7 i]
        cases hh : (phase2Game m hm ⟨s7.val, by omega⟩ i).2 <;> cases h
        · exact absurd hh hmatch
        · rfl
        · rfl
        · exact absurd hh hmatch
  -- Helper: solve `pairAt r b pos = p` for `b`!
  have exists_block : ∀ (p pos : Fin (2 * m - 3)), ∃ b : Fin (2 * m - 3), pairAt r b pos = p := by
    intro p pos
    refine ⟨⟨(p.val + 2 * B - pos.val - r.val) % B, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    simp only [pairAt_val]
    have hp := p.isLt; have hpos := pos.isLt; have hr := r.isLt
    rw [Nat.add_comm pos.val, Nat.add_assoc, Nat.mod_add_mod,
      show p.val + 2 * B - pos.val - r.val + (pos.val + r.val) = p.val + 2 * B by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  -- Helper: in a Phase 1 `edge1` or `edge2` arc, each of the 4 cross-games occurs with both H & A!
  have edge12_hit : ∀ (b : Fin (2 * m - 3)) (t1 t2 t3 t4 : Fin (4 * m + 2)) (role : Fin 4)
      (isE2 : Bool),
      (∀ s, phase1Game m hm r b s i =
        if isE2 then edge2Game t1 t2 t3 t4 role s else edge1Game t1 t2 t3 t4 role s) →
      ((role.val < 2 ∧ (j = t3 ∨ j = t4)) ∨ (2 ≤ role.val ∧ (j = t1 ∨ j = t2))) →
      ∃ slot : Fin (2 * (4 * m + 2 - 1)),
        (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
    intro b t1 t2 t3 t4 role isE2 hfn hcase
    have hex : ∃ s : Fin 4,
        (if isE2 then edge2Game t1 t2 t3 t4 role s else edge1Game t1 t2 t3 t4 role s) = (j, h) := by
      rcases hcase with ⟨hr, rfl | rfl⟩ | ⟨hr, rfl | rfl⟩
      all_goals
        rcases fin4_cases role with rfl | rfl | rfl | rfl <;>
          try (exfalso; revert hr; decide)
        all_goals
          cases isE2 <;> cases h
          · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
          · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
          · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
          · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    obtain ⟨s, hs⟩ := hex
    exact liftP1 b s (by rw [hfn s, hs]) (by rw [hfn s, hs])
  -- Helper: in a Phase 1 `edge3` or `edge4` arc, check all played pairs!
  have edge34_hit : ∀ (b : Fin (2 * m - 3)) (t1 t2 t3 t4 x y : Fin (4 * m + 2)) (role : Fin 6)
      (isE4 : Bool),
      (∀ s, phase1Game m hm r b s i =
        if isE4 then edge4Game t1 t2 t3 t4 x y role s else edge3Game t1 t2 t3 t4 x y role s) →
      ((role = 0 ∧ (j = x ∨ j = t3)) ∨ (role = 1 ∧ (j = t4 ∨ j = x)) ∨
       (role = 2 ∧ (j = y ∨ j = t1)) ∨ (role = 3 ∧ (j = t2 ∨ j = y)) ∨
       (role = 4 ∧ (j = t1 ∨ j = t2)) ∨ (role = 5 ∧ (j = t3 ∨ j = t4))) →
      ∃ slot : Fin (2 * (4 * m + 2 - 1)),
        (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
    intro b t1 t2 t3 t4 x y role isE4 hfn hcase
    have hex : ∃ s : Fin 4,
        (if isE4 then edge4Game t1 t2 t3 t4 x y role s else edge3Game t1 t2 t3 t4 x y role s) =
          (j, h) := by
      rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      all_goals
        cases isE4 <;> cases h
        · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
        · first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    obtain ⟨s, hs⟩ := hex
    exact liftP1 b s (by rw [hfn s, hs]) (by rw [hfn s, hs])
  -- Split `i` and `j` into (Black vs Gray) × (Black vs Gray)!
  by_cases hi : i.val < 4 * m - 6 <;> by_cases hj : j.val < 4 * m - 6
  · -- Case 1: Both `i` and `j` are in `T₁` (black teams)!
    obtain ⟨p, hp_def⟩ : ∃ p : Fin (2 * m - 3), p = ⟨i.val / 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨ci, hci_def⟩ : ∃ ci : Bool, ci = decide (i.val % 2 = 1) := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q : Fin (2 * m - 3), q = ⟨j.val / 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨cj, hcj_def⟩ : ∃ cj : Bool, cj = decide (j.val % 2 = 1) := ⟨_, rfl⟩
    have hi_eq : i = blackTeam m p ci := by
      apply Fin.ext; simp only [blackTeam_val, hp_def, hci_def]
      by_cases hm1 : i.val % 2 = 1 <;> simp [hm1] <;> omega
    have hj_eq : j = blackTeam m q cj := by
      apply Fin.ext; simp only [blackTeam_val, hq_def, hcj_def]
      by_cases hm1 : j.val % 2 = 1 <;> simp [hm1] <;> omega
    -- Compute cyclic difference `δ = (q - p) mod B`
    let δ := (q.val + B - p.val) % B
    have hδ_lt : δ < B := Nat.mod_lt _ (by omega)
    have hq_from_p : ∀ d : ℕ, (q.val + B - p.val) % B = d % B →
        q = ⟨(p.val + d) % B, Nat.mod_lt _ (by omega)⟩ := by
      intro d hd
      apply Fin.ext; dsimp
      have hp := p.isLt; have hq := q.isLt
      have h1 : (p.val + (q.val + B - p.val) % B) % B = (p.val + d % B) % B := by rw [hd]
      rw [Nat.add_mod_mod, Nat.add_mod_mod,
        show p.val + (q.val + B - p.val) = q.val + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hq] at h1
      exact h1
    -- Helper: Phase 2 for `T₁` hit via `phase2T1Half`
    have hitP2T1 : ∀ s7 : Fin 7,
        (phase2T1Half m hm s7 p ci).1 = q → (phase2T1Half m hm s7 p ci).2.1 = cj →
        ∃ slot : Fin (2 * (4 * m + 2 - 1)),
          (fullGame m hm r i slot).1 = j ∧ (fullGame m hm r i slot).2 = h := by
      intro s7 hq' hcj'
      refine liftP2 s7 ?_
      rw [hi_eq, phase2Game_black]
      have h7 : (⟨s7.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = s7 :=
        Fin.ext (Nat.mod_eq_of_lt s7.isLt)
      dsimp only
      rw [h7, hq', hcj', ← hj_eq]
    by_cases hδ0 : δ = 0
    · -- Same pair `p = q`, opposite parity `ci ≠ cj`! Covered in Phase 2 (slot 0, 1, or 2)!
      have hpq : p = q := by
        have hq' := hq_from_p 0 (by simpa [δ] using hδ0)
        exact (Fin.ext (by dsimp; exact (Nat.mod_eq_of_lt p.isLt).symm) :
          p = ⟨(p.val + 0) % B, Nat.mod_lt _ (by omega)⟩).trans hq'.symm
      have hci_ne : ci ≠ cj := fun hcc => hij (by rw [hi_eq, hj_eq, hpq, hcc])
      have hcj_eq : cj = !ci := by cases ci <;> cases cj <;> first | rfl | exact absurd rfl hci_ne
      obtain ⟨s7, hs1, hs2⟩ := phase2T1Half_exists_same_pair hm p ci
      exact hitP2T1 s7 (hs1.trans hpq) (hs2.trans hcj_eq.symm)
    · by_cases hδ1 : δ = 1
      · -- `q = (p + 1) mod B`: Phase 2 (prism cycle if `ci = cj`, else `F_{+1}` / `F_{-1}`)
        have hq1 : q = ⟨(p.val + 1) % B, Nat.mod_lt _ (by omega)⟩ :=
          hq_from_p 1 (by rw [Nat.mod_eq_of_lt (show 1 < B by omega)]; exact hδ1)
        by_cases hcc : ci = cj
        · obtain ⟨s7, hs1, hs2⟩ := phase2T1Half_exists_next_same hm p ci
          exact hitP2T1 s7 (hs1.trans hq1.symm) (hs2.trans hcc)
        · cases ci
          · have hcj1 : cj = true := by cases cj <;> first | rfl | exact absurd rfl hcc
            exact hitP2T1 3 (hq1.symm) (by rw [hcj1]; rfl)
          · have hcj0 : cj = false := by cases cj <;> first | rfl | exact absurd rfl hcc
            exact hitP2T1 4 (hq1.symm) (by rw [hcj0]; rfl)
      · by_cases hδm1 : δ = B - 1
        · -- `q = (p + B - 1) mod B`: Phase 2 (prism cycle if `ci = cj`, else `F_{-1}` / `F_{+1}`)
          have hqm1 : q = ⟨(p.val + B - 1) % B, Nat.mod_lt _ (by omega)⟩ := by
            have h1 := hq_from_p (B - 1)
              (by rw [Nat.mod_eq_of_lt (show B - 1 < B by omega)]; exact hδm1)
            exact h1.trans (Fin.ext (by dsimp; congr 1; omega))
          by_cases hcc : ci = cj
          · obtain ⟨s7, hs1, hs2⟩ := phase2T1Half_exists_prev_same hm p ci
            exact hitP2T1 s7 (hs1.trans hqm1.symm) (hs2.trans hcc)
          · cases ci
            · have hcj1 : cj = true := by cases cj <;> first | rfl | exact absurd rfl hcc
              exact hitP2T1 4 (hqm1.symm) (by rw [hcj1]; rfl)
            · have hcj0 : cj = false := by cases cj <;> first | rfl | exact absurd rfl hcc
              exact hitP2T1 3 (hqm1.symm) (by rw [hcj0]; rfl)
        · by_cases hδ2 : δ = 2
          · -- `q = (p + 2) mod B`:
            -- If `ci ≠ cj`: Phase 2 (`F_{+2}` or `F_{-2}`!).
            -- If `ci = cj`: Phase 1 leftmost vertical arc (`pos B - 1` vs `pos 1`)!
            have hq2 : q = ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ :=
              hq_from_p 2 (by rw [Nat.mod_eq_of_lt (show 2 < B by omega)]; exact hδ2)
            by_cases hcc : ci = cj
            · obtain ⟨b, hb⟩ := exists_block p ⟨2 * m - 4, by omega⟩
              have hq_pos1 : pairAt r b ⟨1, by omega⟩ = q := by
                refine (Fin.ext ?_ : pairAt r b ⟨1, by omega⟩ =
                  ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩).trans hq2.symm
                have hbv : p.val = (2 * m - 4 + b.val + r.val) % B := by
                  rw [← congrArg Fin.val hb, pairAt_val]
                simp only [pairAt_val]
                rw [hbv, Nat.mod_add_mod, show 2 * m - 4 + b.val + r.val + 2 =
                    (1 + b.val + r.val) + B by omega, Nat.add_mod_right]
              refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
                (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
                (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
                (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
                (grayTeam m 6) (grayTeam m 7) (if ci then 3 else 2) (decide (b.val = 2 * m - 4))
                (fun s => by
                  rw [congrArg (phase1Game m hm r b s)
                    (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
                    phase1Game_black_posLast]
                  by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
              have hj_pos1 : j = blackTeam m (pairAt r b ⟨1, by omega⟩) ci :=
                hj_eq.trans (congrArg₂ (blackTeam m) hq_pos1.symm hcc.symm)
              cases ci
              · right; right; left; exact ⟨rfl, Or.inr hj_pos1⟩
              · right; right; right; left; exact ⟨rfl, Or.inl hj_pos1⟩
            · cases ci
              · have hcj1 : cj = true := by cases cj <;> first | rfl | exact absurd rfl hcc
                exact hitP2T1 5 (hq2.symm) (by rw [hcj1]; rfl)
              · have hcj0 : cj = false := by cases cj <;> first | rfl | exact absurd rfl hcc
                exact hitP2T1 6 (hq2.symm) (by rw [hcj0]; rfl)
          · by_cases hδm2 : δ = B - 2
            · -- `q = (p + B - 2) mod B`:
              -- If `ci ≠ cj`: Phase 2 (`F_{-2}` or `F_{+2}`!).
              -- If `ci = cj`: Phase 1 leftmost vertical arc (`pos 1` vs `pos B - 1`)!
              have hqm2 : q = ⟨(p.val + B - 2) % B, Nat.mod_lt _ (by omega)⟩ := by
                have h1 := hq_from_p (B - 2)
                  (by rw [Nat.mod_eq_of_lt (show B - 2 < B by omega)]; exact hδm2)
                exact h1.trans (Fin.ext (by dsimp; congr 1; omega))
              by_cases hcc : ci = cj
              · obtain ⟨b, hb⟩ := exists_block p ⟨1, by omega⟩
                have hq_posL : pairAt r b ⟨2 * m - 4, by omega⟩ = q := by
                  refine (Fin.ext ?_ : pairAt r b ⟨2 * m - 4, by omega⟩ =
                    ⟨(p.val + B - 2) % B, Nat.mod_lt _ (by omega)⟩).trans hqm2.symm
                  have hbv : p.val = (1 + b.val + r.val) % B := by
                    rw [← congrArg Fin.val hb, pairAt_val]
                  simp only [pairAt_val]
                  have hsub : (1 + b.val + r.val) % B + B - 2 =
                      (1 + b.val + r.val) % B + (B - 2) := by omega
                  rw [hbv, hsub, Nat.mod_add_mod, show 1 + b.val + r.val + (B - 2) =
                      2 * m - 4 + b.val + r.val by omega]
                refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
                  (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
                  (grayTeam m 6) (grayTeam m 7) (if ci then 1 else 0) (decide (b.val = 2 * m - 4))
                  (fun s => by
                    rw [congrArg (phase1Game m hm r b s)
                      (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
                      phase1Game_black_pos1]
                    by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
                have hj_posL : j = blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) ci :=
                  hj_eq.trans (congrArg₂ (blackTeam m) hq_posL.symm hcc.symm)
                cases ci
                · left; exact ⟨rfl, Or.inr hj_posL⟩
                · right; left; exact ⟨rfl, Or.inl hj_posL⟩
              · cases ci
                · have hcj1 : cj = true := by cases cj <;> first | rfl | exact absurd rfl hcc
                  exact hitP2T1 6 (hqm2.symm) (by rw [hcj1]; rfl)
                · have hcj0 : cj = false := by cases cj <;> first | rfl | exact absurd rfl hcc
                  exact hitP2T1 5 (hqm2.symm) (by rw [hcj0]; rfl)
            · -- `3 ≤ δ ≤ B - 3`: covered in Phase 1 vertical arc `(k, B - k)` (`2 ≤ k ≤ m - 3`)!
              -- Since `B = 2m - 3` is odd, either `δ` is odd (`B - δ = 2k`, so `p` at top `k`,
              -- `q` at bottom `B - k` since `(B - k) - k = B - 2k = δ`!) or `δ` is even
              -- (`δ = 2k`, so `p` at bottom `B - k`, `q` at top `k` since `k - (B - k) ≡ 2k = δ`!).
              by_cases hodd : δ % 2 = 1
              · let k := (B - δ) / 2
                have hk1 : 2 ≤ k := by omega
                have hk2 : k ≤ m - 3 := by omega
                have h2k : 2 * k = B - δ := by omega
                obtain ⟨b, hb⟩ := exists_block p ⟨k, by omega⟩
                have hq_bot : pairAt r b ⟨2 * m - 3 - k, by omega⟩ = q := by
                  have hqd := hq_from_p δ (by rw [Nat.mod_eq_of_lt hδ_lt])
                  refine (Fin.ext ?_ : pairAt r b ⟨2 * m - 3 - k, by omega⟩ =
                    ⟨(p.val + δ) % B, Nat.mod_lt _ (by omega)⟩).trans hqd.symm
                  have hbv : p.val = (k + b.val + r.val) % B := by
                    rw [← congrArg Fin.val hb, pairAt_val]
                  simp only [pairAt_val]
                  rw [hbv, Nat.mod_add_mod, show k + b.val + r.val + δ =
                      2 * m - 3 - k + b.val + r.val by omega]
                refine edge12_hit b (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
                  (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true)
                  (if ci then 1 else 0) (decide (b.val = 2 * m - 4))
                  (fun s => by
                    rw [congrArg (phase1Game m hm r b s)
                      (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
                      phase1Game_black_top hm r b s k hk1 hk2 ci]
                    by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
                left; refine ⟨by cases ci <;> simp, ?_⟩
                have hj_bot : j = blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) cj :=
                  hj_eq.trans (congrArg (fun x => blackTeam m x cj) hq_bot.symm)
                cases cj
                · exact Or.inl hj_bot
                · exact Or.inr hj_bot
              · let k := δ / 2
                have hk1 : 2 ≤ k := by omega
                have hk2 : k ≤ m - 3 := by omega
                have h2k : 2 * k = δ := by omega
                obtain ⟨b, hb⟩ := exists_block p ⟨2 * m - 3 - k, by omega⟩
                have hq_top : pairAt r b ⟨k, by omega⟩ = q := by
                  have hqd := hq_from_p δ (by rw [Nat.mod_eq_of_lt hδ_lt])
                  refine (Fin.ext ?_ : pairAt r b ⟨k, by omega⟩ =
                    ⟨(p.val + δ) % B, Nat.mod_lt _ (by omega)⟩).trans hqd.symm
                  have hbv : p.val = (2 * m - 3 - k + b.val + r.val) % B := by
                    rw [← congrArg Fin.val hb, pairAt_val]
                  simp only [pairAt_val]
                  rw [hbv, Nat.mod_add_mod, show 2 * m - 3 - k + b.val + r.val + δ =
                      (k + b.val + r.val) + B by omega, Nat.add_mod_right]
                refine edge12_hit b (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
                  (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
                  (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true)
                  (if ci then 3 else 2) (decide (b.val = 2 * m - 4))
                  (fun s => by
                    rw [congrArg (phase1Game m hm r b s)
                      (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
                      phase1Game_black_bot hm r b s k hk1 hk2 ci]
                    by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
                right; refine ⟨by cases ci <;> simp, ?_⟩
                have hj_top : j = blackTeam m (pairAt r b ⟨k, by omega⟩) cj :=
                  hj_eq.trans (congrArg (fun x => blackTeam m x cj) hq_top.symm)
                cases cj
                · exact Or.inl hj_top
                · exact Or.inr hj_top
  · -- Case 2: `i ∈ T₁` (black), `j ∈ T₂` (gray): covered in Phase 1!
    obtain ⟨p, hp_def⟩ : ∃ p : Fin (2 * m - 3), p = ⟨i.val / 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨ci, hci_def⟩ : ∃ ci : Bool, ci = decide (i.val % 2 = 1) := ⟨_, rfl⟩
    obtain ⟨jg, hjg_def⟩ : ∃ jg : Fin 8, jg = ⟨j.val - (4 * m - 6), by omega⟩ := ⟨_, rfl⟩
    have hi_eq : i = blackTeam m p ci := by
      apply Fin.ext; simp only [blackTeam_val, hp_def, hci_def]
      by_cases hm1 : i.val % 2 = 1 <;> simp [hm1] <;> omega
    have hj_eq : j = grayTeam m jg := Fin.ext (by simp only [grayTeam_val hm, hjg_def]; omega)
    rcases fin8_cases jg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- j = gBR0
      obtain ⟨b, hb⟩ := exists_block p ⟨m - 1, by omega⟩
      refine edge12_hit b (grayTeam m 0) (grayTeam m 1)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true)
        (if ci then 3 else 2) (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_posBR]
          by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast])
        (Or.inr ⟨by cases ci <;> simp, Or.inl hj_eq⟩)
    · -- j = gBR1
      obtain ⟨b, hb⟩ := exists_block p ⟨m - 1, by omega⟩
      refine edge12_hit b (grayTeam m 0) (grayTeam m 1)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true)
        (if ci then 3 else 2) (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_posBR]
          by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast])
        (Or.inr ⟨by cases ci <;> simp, Or.inr hj_eq⟩)
    · -- j = gTR0
      obtain ⟨b, hb⟩ := exists_block p ⟨m - 2, by omega⟩
      refine edge12_hit b (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true)
        (if ci then 3 else 2) true
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_posTR]; rfl)
        (Or.inr ⟨by cases ci <;> simp, Or.inl hj_eq⟩)
    · -- j = gTR1
      obtain ⟨b, hb⟩ := exists_block p ⟨m - 2, by omega⟩
      refine edge12_hit b (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true)
        (if ci then 3 else 2) true
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_posTR]; rfl)
        (Or.inr ⟨by cases ci <;> simp, Or.inr hj_eq⟩)
    · -- j = gL0
      obtain ⟨b, hb⟩ := exists_block p ⟨0, by omega⟩
      refine edge12_hit b (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) (if ci then 1 else 0) true
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_pos0]; rfl)
        (Or.inl ⟨by cases ci <;> simp, Or.inl hj_eq⟩)
    · -- j = gL1
      obtain ⟨b, hb⟩ := exists_block p ⟨0, by omega⟩
      refine edge12_hit b (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) (if ci then 1 else 0) true
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_pos0]; rfl)
        (Or.inl ⟨by cases ci <;> simp, Or.inr hj_eq⟩)
    · -- j = gM0 (`x`): black pair `p` plays `x` when `p` is at `pos 1`!
      obtain ⟨b, hb⟩ := exists_block p ⟨1, by omega⟩
      refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
        (grayTeam m 6) (grayTeam m 7) (if ci then 1 else 0) (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_pos1]
          by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
      cases ci
      · left; exact ⟨rfl, Or.inl hj_eq⟩
      · right; left; exact ⟨rfl, Or.inr hj_eq⟩
    · -- j = gM1 (`y`): black pair `p` plays `y` when `p` is at `pos B - 1`!
      obtain ⟨b, hb⟩ := exists_block p ⟨2 * m - 4, by omega⟩
      refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
        (grayTeam m 6) (grayTeam m 7) (if ci then 3 else 2) (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s)
            (hi_eq.trans (congrArg (fun x => blackTeam m x ci) hb.symm)),
            phase1Game_black_posLast]
          by_cases hlast : b.val = 2 * m - 4 <;> cases ci <;> simp [hlast]) ?_
      cases ci
      · right; right; left; exact ⟨rfl, Or.inl hj_eq⟩
      · right; right; right; left; exact ⟨rfl, Or.inr hj_eq⟩
  · -- Case 3: `i ∈ T₂` (gray), `j ∈ T₁` (black): covered in Phase 1!
    obtain ⟨ig, hig_def⟩ : ∃ ig : Fin 8, ig = ⟨i.val - (4 * m - 6), by omega⟩ := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q : Fin (2 * m - 3), q = ⟨j.val / 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨cj, hcj_def⟩ : ∃ cj : Bool, cj = decide (j.val % 2 = 1) := ⟨_, rfl⟩
    have hi_eq : i = grayTeam m ig := Fin.ext (by simp only [grayTeam_val hm, hig_def]; omega)
    have hj_eq : j = blackTeam m q cj := by
      apply Fin.ext; simp only [blackTeam_val, hq_def, hcj_def]
      by_cases hm1 : j.val % 2 = 1 <;> simp [hm1] <;> omega
    rcases fin8_cases ig with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b, hb⟩ := exists_block q ⟨m - 1, by omega⟩
      refine edge12_hit b (grayTeam m 0) (grayTeam m 1)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true)
        0 (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray0 hm r b s]
          by_cases hlast : b.val = 2 * m - 4 <;> simp [hlast]) ?_
      left; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨m - 1, by omega⟩
      refine edge12_hit b (grayTeam m 0) (grayTeam m 1)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true)
        1 (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray1 hm r b s]
          by_cases hlast : b.val = 2 * m - 4 <;> simp [hlast]) ?_
      left; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨m - 2, by omega⟩
      refine edge12_hit b (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) 0 true
        (fun s => by rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray2 hm r b s]; rfl)
        ?_
      left; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨m - 2, by omega⟩
      refine edge12_hit b (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) 1 true
        (fun s => by rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray3 hm r b s]; rfl)
        ?_
      left; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨0, by omega⟩
      refine edge12_hit b (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) 2 true
        (fun s => by rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray4 hm r b s]; rfl)
        ?_
      right; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨0, by omega⟩
      refine edge12_hit b (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) 3 true
        (fun s => by rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray5 hm r b s]; rfl)
        ?_
      right; refine ⟨by simp, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨1, by omega⟩
      refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
        (grayTeam m 6) (grayTeam m 7) 4 (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray6 hm r b s]
          by_cases hlast : b.val = 2 * m - 4 <;> simp [hlast]) ?_
      right; right; right; right; left; refine ⟨rfl, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
    · obtain ⟨b, hb⟩ := exists_block q ⟨2 * m - 4, by omega⟩
      refine edge34_hit b (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
        (grayTeam m 6) (grayTeam m 7) 5 (decide (b.val = 2 * m - 4))
        (fun s => by
          rw [congrArg (phase1Game m hm r b s) hi_eq, phase1Game_gray7 hm r b s]
          by_cases hlast : b.val = 2 * m - 4 <;> simp [hlast]) ?_
      right; right; right; right; right; refine ⟨rfl, ?_⟩
      have hjb := hj_eq.trans (congrArg (fun x => blackTeam m x cj) hb.symm)
      cases cj <;> [exact Or.inl hjb; exact Or.inr hjb]
  · -- Case 4: Both `i` and `j` are in `T₂` (gray): covered in Phase 2 via `second2Table`!
    let ig : Fin 8 := ⟨i.val - (4 * m - 6), by omega⟩
    let jg : Fin 8 := ⟨j.val - (4 * m - 6), by omega⟩
    have hijg : ig ≠ jg := fun heq => hij (Fin.ext (by
      have := congrArg Fin.val heq; dsimp [ig, jg] at this; omega))
    obtain ⟨s7, hs7⟩ := second2_props.2.2.1 ig jg hijg
    refine liftP2 s7 ?_
    have hi_eq : i = grayTeam m ig := Fin.ext (by simp only [grayTeam_val hm, ig]; omega)
    have h7 : (⟨s7.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = s7 :=
      Fin.ext (Nat.mod_eq_of_lt s7.isLt)
    rw [hi_eq, phase2Game_gray]
    dsimp only
    rw [h7, hs7]
    exact Fin.ext (by simp only [grayTeam_val hm, jg]; omega)

/-! ### Combined no-three-consecutive and no-repeater proofs -/

private theorem fullGame_no_three_eq {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) (k : ℕ) (hk : k + 2 < 2 * (4 * m + 2 - 1)) :
    ¬((fullGame m hm r i ⟨k, by omega⟩).2 = (fullGame m hm r i ⟨k + 1, by omega⟩).2 ∧
      (fullGame m hm r i ⟨k + 1, by omega⟩).2 = (fullGame m hm r i ⟨k + 2, hk⟩).2) := by
  intro ⟨heq1, heq2⟩
  by_cases hlt2 : k + 2 < 4 * (2 * m - 3)
  · have hb : k / 4 < 2 * m - 3 := by omega
    by_cases hsame : (k + 2) / 4 = k / 4
    · have h0' : (fullGame m hm r i ⟨k, by omega⟩).2 =
          hap4Bool (phase1HAP m r ⟨k / 4, hb⟩ i) ⟨k % 4, by omega⟩ := by
        unfold fullGame
        simp only [show k < 4 * (2 * m - 3) by omega, ↓reduceDIte, phase1Game_snd_eq_hap]
      have h1' : (fullGame m hm r i ⟨k + 1, by omega⟩).2 =
          hap4Bool (phase1HAP m r ⟨k / 4, hb⟩ i) ⟨k % 4 + 1, by omega⟩ := by
        unfold fullGame
        have hd : (⟨(k + 1) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨k / 4, hb⟩ :=
          Fin.ext (by dsimp; omega)
        have hm' : (⟨(k + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨k % 4 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [show k + 1 < 4 * (2 * m - 3) by omega, ↓reduceDIte, hd, hm',
          phase1Game_snd_eq_hap]
      have h2' : (fullGame m hm r i ⟨k + 2, hk⟩).2 =
          hap4Bool (phase1HAP m r ⟨k / 4, hb⟩ i) ⟨k % 4 + 2, by omega⟩ := by
        unfold fullGame
        have hd : (⟨(k + 2) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨k / 4, hb⟩ := Fin.ext hsame
        have hm' : (⟨(k + 2) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨k % 4 + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hlt2, ↓reduceDIte, hd, hm', phase1Game_snd_eq_hap]
      rw [h0'] at heq1
      rw [h1'] at heq1 heq2
      rw [h2'] at heq2
      exact hap4_no_three_within (phase1HAP m r ⟨k / 4, hb⟩ i) ⟨k % 4, by omega⟩ ⟨heq1, heq2⟩
    · have hb1 : k / 4 + 1 < 2 * m - 3 := by omega
      have hcompat := phase1HAP_compat hm r (k / 4) hb1 i
      have hno3 := hap4_no_three_concat _ _ hcompat ⟨k % 4, by omega⟩
      apply hno3
      have hev : ∀ (d : ℕ) (hd : d < 3),
          (fullGame m hm r i ⟨k + d, by omega⟩).2 =
            if ht' : k % 4 + d < 4 then
              hap4Bool (phase1HAP m r ⟨k / 4, hb⟩ i) ⟨k % 4 + d, ht'⟩
            else
              hap4Bool (phase1HAP m r ⟨k / 4 + 1, hb1⟩ i) ⟨k % 4 + d - 4, by omega⟩ := by
        intro d hd
        unfold fullGame
        simp only [show k + d < 4 * (2 * m - 3) by omega, ↓reduceDIte, phase1Game_snd_eq_hap]
        split_ifs with ht'
        · have hdiv : (⟨(k + d) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨k / 4, hb⟩ :=
            Fin.ext (by dsimp; omega)
          have hmod : (⟨(k + d) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨k % 4 + d, ht'⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hdiv, hmod]
        · have hdiv : (⟨(k + d) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨k / 4 + 1, hb1⟩ :=
            Fin.ext (by dsimp; omega)
          have hmod : (⟨(k + d) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
              ⟨k % 4 + d - 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hdiv, hmod]
      have h0e := hev 0 (by omega)
      have h1e := hev 1 (by omega)
      have h2e := hev 2 (by omega)
      simp only [add_zero] at h0e
      exact ⟨by dsimp only; rw [← h0e, ← h1e]; exact heq1,
             by dsimp only; rw [← h1e, ← h2e]; exact heq2⟩
  · by_cases hge : 4 * (2 * m - 3) ≤ k
    · have hev : ∀ (d : ℕ) (hd : d < 3),
          (fullGame m hm r i ⟨k + d, by omega⟩).2 =
            (phase2Game m hm ⟨k - 4 * (2 * m - 3) + d, by omega⟩ i).2 := by
        intro d hd
        unfold fullGame
        have hnlt : ¬(k + d < 4 * (2 * m - 3)) := by omega
        have hsub : (⟨k + d - 4 * (2 * m - 3), by omega⟩ : Fin 14) =
            ⟨k - 4 * (2 * m - 3) + d, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hnlt, ↓reduceDIte, hsub]
      have h0e := hev 0 (by omega)
      simp only [add_zero] at h0e
      rw [h0e] at heq1
      rw [hev 1 (by omega)] at heq1 heq2
      rw [hev 2 (by omega)] at heq2
      exact phase2Game_no_three_eq hm i (k - 4 * (2 * m - 3)) (by omega) ⟨heq1, heq2⟩
    · have hcase : k = 4 * (2 * m - 3) - 2 ∨ k = 4 * (2 * m - 3) - 1 := by omega
      rcases hcase with rfl | rfl
      · have halt := phase1HAP_last_alternates hm r i
        apply halt
        have hs0 : (fullGame m hm r i ⟨4 * (2 * m - 3) - 2, by omega⟩).2 =
            (phase1Game m hm r ⟨2 * m - 4, by omega⟩ 2 i).2 := by
          unfold fullGame
          have hlt : 4 * (2 * m - 3) - 2 < 4 * (2 * m - 3) := by omega
          have hd : (⟨(4 * (2 * m - 3) - 2) / 4, by omega⟩ : Fin (2 * m - 3)) =
              ⟨2 * m - 4, by omega⟩ := Fin.ext (by dsimp; omega)
          have hm' : (⟨(4 * (2 * m - 3) - 2) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 2 :=
            Fin.ext (by dsimp; omega)
          simp only [hlt, ↓reduceDIte, hd, hm']
        have hs1 : (fullGame m hm r i ⟨4 * (2 * m - 3) - 2 + 1, by omega⟩).2 =
            (phase1Game m hm r ⟨2 * m - 4, by omega⟩ 3 i).2 := by
          unfold fullGame
          have hlt : 4 * (2 * m - 3) - 2 + 1 < 4 * (2 * m - 3) := by omega
          have hd : (⟨(4 * (2 * m - 3) - 2 + 1) / 4, by omega⟩ : Fin (2 * m - 3)) =
              ⟨2 * m - 4, by omega⟩ := Fin.ext (by dsimp; omega)
          have hm' : (⟨(4 * (2 * m - 3) - 2 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 :=
            Fin.ext (by dsimp; omega)
          simp only [hlt, ↓reduceDIte, hd, hm']
        rw [← hs0, ← hs1]; exact heq1
      · have hs1 : (fullGame m hm r i ⟨4 * (2 * m - 3) - 1 + 1, by omega⟩).2 =
            (phase2Game m hm 0 i).2 := by
          unfold fullGame
          have hge' : ¬(4 * (2 * m - 3) - 1 + 1 < 4 * (2 * m - 3)) := by omega
          have hsub : (⟨4 * (2 * m - 3) - 1 + 1 - 4 * (2 * m - 3), by omega⟩ : Fin 14) = 0 :=
            Fin.ext (by dsimp; omega)
          simp only [hge', ↓reduceDIte, hsub]
        have hs2 : (fullGame m hm r i ⟨4 * (2 * m - 3) - 1 + 2, hk⟩).2 =
            (phase2Game m hm 1 i).2 := by
          unfold fullGame
          have hge' : ¬(4 * (2 * m - 3) - 1 + 2 < 4 * (2 * m - 3)) := by omega
          have hsub : (⟨4 * (2 * m - 3) - 1 + 2 - 4 * (2 * m - 3), by omega⟩ : Fin 14) = 1 :=
            Fin.ext (by dsimp; omega)
          simp only [hge', ↓reduceDIte, hsub]
        rw [hs1, hs2] at heq2
        exact phase2Game_zero_one_snd_ne hm i heq2

private theorem phase1_last_ne_phase2_zero {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) :
    (phase1Game m hm r ⟨2 * m - 4, by omega⟩ 3 i).1 ≠ (phase2Game m hm 0 i).1 := by
  let B := 2 * m - 3
  let bL : Fin (2 * m - 3) := ⟨2 * m - 4, by omega⟩
  change (phase1Game m hm r bL 3 i).1 ≠ (phase2Game m hm 0 i).1
  rcases team_cases hm r bL i with ⟨pos, c, rfl⟩ | ⟨j, rfl⟩
  · have hp2 : (phase2Game m hm 0 (blackTeam m (pairAt r bL pos) c)).1 =
        blackTeam m (phase2T1Half m hm 0 (pairAt r bL pos) c).1
          (phase2T1Half m hm 0 (pairAt r bL pos) c).2.1 := by
      rw [phase2Game_black]
      rfl
    rw [hp2]
    have hp2_diff : ∀ q : Fin (2 * m - 3),
        ((phase2T1Half m hm 0 q c).1.val + B - q.val) % B ≤ 1 ∨
        ((phase2T1Half m hm 0 q c).1.val + B - q.val) % B = B - 1 :=
      fun q => phase2T1Half_zero_diff hm q c
    have hdiff_pairAt : ∀ (pos₁ pos₂ : Fin (2 * m - 3)),
        ((pairAt r bL pos₂).val + B - (pairAt r bL pos₁).val) % B =
          (pos₂.val + B - pos₁.val) % B := by
      intro pos₁ pos₂
      simp only [pairAt_val]
      have h1 := Nat.mod_lt (pos₁.val + bL.val + r.val) (by omega : 0 < B)
      have h2 := Nat.mod_lt (pos₂.val + bL.val + r.val) (by omega : 0 < B)
      have hsum : ((pos₂.val + bL.val + r.val) % B + B - (pos₁.val + bL.val + r.val) % B +
          (pos₁.val + bL.val + r.val) % B) % B = (pos₂.val + bL.val + r.val) % B := by
        rw [show (pos₂.val + bL.val + r.val) % B + B - (pos₁.val + bL.val + r.val) % B +
            (pos₁.val + bL.val + r.val) % B = (pos₂.val + bL.val + r.val) % B + B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hsum2 : ((pos₂.val + B - pos₁.val) % B + (pos₁.val + bL.val + r.val) % B) % B =
          (pos₂.val + bL.val + r.val) % B := by
        rw [Nat.mod_add_mod, Nat.add_mod_mod,
          show pos₂.val + B - pos₁.val + (pos₁.val + bL.val + r.val) =
              (pos₂.val + bL.val + r.val) + B by omega, Nat.add_mod_right]
      have heq_add := hsum.trans hsum2.symm
      set x := ((pos₂.val + bL.val + r.val) % B + B - (pos₁.val + bL.val + r.val) % B) % B
      set y := (pos₂.val + B - pos₁.val) % B
      set z := (pos₁.val + bL.val + r.val) % B
      have hx : x < B := Nat.mod_lt _ (by omega)
      have hy : y < B := Nat.mod_lt _ (by omega)
      have hxz : (x + z) % B = (y + z) % B := by
        dsimp only [x]; rw [Nat.mod_add_mod]; exact heq_add
      by_cases h1' : x + z < B <;> by_cases h2' : y + z < B
      · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hxz; omega
      · have hlt2 : y + z - B < B := by omega
        rw [Nat.mod_eq_of_lt h1', show y + z = (y + z - B) + B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt2] at hxz; omega
      · have hlt1 : x + z - B < B := by omega
        rw [show x + z = (x + z - B) + B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt h2'] at hxz; omega
      · have hlt1 : x + z - B < B := by omega
        have hlt2 : y + z - B < B := by omega
        rw [show x + z = (x + z - B) + B by omega, show y + z = (y + z - B) + B by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt2] at hxz; omega
    have hnot_close : ∀ (pos₂ : Fin (2 * m - 3)),
        2 ≤ (pos₂.val + B - pos.val) % B → (pos₂.val + B - pos.val) % B ≤ B - 2 →
        ∀ c₂ : Bool, blackTeam m (pairAt r bL pos₂) c₂ ≠
          blackTeam m (phase2T1Half m hm 0 (pairAt r bL pos) c).1
            (phase2T1Half m hm 0 (pairAt r bL pos) c).2.1 := by
      intro pos₂ hlo hhi c₂ heq
      have hpeq := (blackTeam_inj heq).1
      have hd := hp2_diff (pairAt r bL pos)
      rw [← hpeq, hdiff_pairAt pos pos₂] at hd
      omega
    by_cases h0 : pos.val = 0
    · have hpos : pos = ⟨0, by omega⟩ := Fin.ext h0
      rw [hpos, phase1Game_black_pos0]
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, edge2Game_slot3_fst] <;>
        exact (blackTeam_ne_grayTeam hm _ _ _).symm
    · by_cases h1 : pos.val = 1
      · have hpos : pos = ⟨1, by omega⟩ := Fin.ext h1
        rw [hpos] at hnot_close ⊢
        rw [phase1Game_black_pos1]
        simp only [bL, ↓reduceIte]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, edge4Game_slot3_fst]
          exact hnot_close ⟨2 * m - 4, by omega⟩
            (by dsimp [B]; rw [show 2 * m - 4 + (2 * m - 3) - 1 =
                  (2 * m - 5) + (2 * m - 3) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega)
            (by dsimp [B]; rw [show 2 * m - 4 + (2 * m - 3) - 1 =
                  (2 * m - 5) + (2 * m - 3) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega) false
        · simp only [↓reduceIte, edge4Game_slot3_fst]
          exact (blackTeam_ne_grayTeam hm _ _ _).symm
      · by_cases hL : pos.val = 2 * m - 4
        · have hpos : pos = ⟨2 * m - 4, by omega⟩ := Fin.ext hL
          rw [hpos] at hnot_close ⊢
          rw [phase1Game_black_posLast]
          simp only [bL, ↓reduceIte]
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte, edge4Game_slot3_fst]
            exact hnot_close ⟨1, by omega⟩
              (by dsimp [B]; rw [show 1 + (2 * m - 3) - (2 * m - 4) = 2 by omega,
                Nat.mod_eq_of_lt (by omega)])
              (by dsimp [B]; rw [show 1 + (2 * m - 3) - (2 * m - 4) = 2 by omega,
                Nat.mod_eq_of_lt (by omega)]; omega) false
          · simp only [↓reduceIte, edge4Game_slot3_fst]
            exact (blackTeam_ne_grayTeam hm _ _ _).symm
        · by_cases hTR : pos.val = m - 2
          · have hpos : pos = ⟨m - 2, by omega⟩ := Fin.ext hTR
            rw [hpos, phase1Game_black_posTR]
            cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, edge2Game_slot3_fst] <;>
              exact (blackTeam_ne_grayTeam hm _ _ _).symm
          · by_cases hBR : pos.val = m - 1
            · have hpos : pos = ⟨m - 1, by omega⟩ := Fin.ext hBR
              rw [hpos, phase1Game_black_posBR]
              simp only [bL, ↓reduceIte]
              cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, edge2Game_slot3_fst] <;>
                exact (blackTeam_ne_grayTeam hm _ _ _).symm
            · by_cases htop : pos.val ≤ m - 3
              · rw [show phase1Game m hm r bL 3 (blackTeam m (pairAt r bL pos) c) =
                    phase1Game m hm r bL 3
                      (blackTeam m (pairAt r bL ⟨pos.val, pos.isLt⟩) c) from rfl,
                  phase1Game_black_top hm r bL 3 pos.val (by omega) htop c]
                simp only [bL, ↓reduceIte]
                have hdval : (2 * m - 3 - pos.val + B - pos.val) % B = B - 2 * pos.val := by
                  dsimp [B]
                  rw [show 2 * m - 3 - pos.val + (2 * m - 3) - pos.val =
                      (2 * m - 3 - 2 * pos.val) + (2 * m - 3) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, edge2Game_slot3_fst]
                · exact hnot_close ⟨2 * m - 3 - pos.val, by omega⟩ (by rw [hdval]; omega)
                    (by rw [hdval]; omega) true
                · exact hnot_close ⟨2 * m - 3 - pos.val, by omega⟩ (by rw [hdval]; omega)
                    (by rw [hdval]; omega) false
              · let k := 2 * m - 3 - pos.val
                have hk1 : 2 ≤ k := by omega
                have hk2 : k ≤ m - 3 := by omega
                have hpos : pos = ⟨2 * m - 3 - k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                rw [hpos] at hnot_close ⊢
                rw [phase1Game_black_bot hm r bL 3 k hk1 hk2 c]
                simp only [bL, ↓reduceIte]
                have hdval : (k + B - (2 * m - 3 - k)) % B = 2 * k := by
                  dsimp [B]
                  rw [show k + (2 * m - 3) - (2 * m - 3 - k) = 2 * k by omega,
                    Nat.mod_eq_of_lt (by omega)]
                cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, edge2Game_slot3_fst]
                · exact hnot_close ⟨k, by omega⟩ (by rw [hdval]; omega) (by rw [hdval]; omega) true
                · exact hnot_close ⟨k, by omega⟩ (by rw [hdval]; omega) (by rw [hdval]; omega) false
  · -- Gray team `j`: in Phase 1 plays a black team, in Phase 2 plays a gray team!
    have hp2 : (phase2Game m hm 0 (grayTeam m j)).1 = grayTeam m (second2Table j 0).1 := by
      rw [phase2Game_gray]
      rfl
    rw [hp2]
    rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [phase1Game_gray0 hm r bL 3]
      simp only [bL, ↓reduceIte, edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray1 hm r bL 3]
      simp only [bL, ↓reduceIte, edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray2 hm r bL 3]
      simp only [edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray3 hm r bL 3]
      simp only [edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray4 hm r bL 3]
      simp only [edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray5 hm r bL 3]
      simp only [edge2Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray6 hm r bL 3]
      simp only [bL, ↓reduceIte, edge4Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _
    · rw [phase1Game_gray7 hm r bL 3]
      simp only [bL, ↓reduceIte, edge4Game_slot3_fst]
      exact blackTeam_ne_grayTeam hm _ _ _

/-- **Imahori's constructed `TTP(2)` schedule (`main.tex` Sections 3–4)**: for every `m ≥ 4`
(`n = 4m + 2 ≥ 18`, covering all `n ≥ 30`) and every initial cyclic shift `r : Fin (2 * m - 3)`,
`imahoriSchedule m hm r` is a fully verified feasible `TTP2Schedule (4 * m + 2)`. -/
def imahoriSchedule (m : ℕ) (hm : 4 ≤ m) (r : Fin (2 * m - 3)) : TTP2Schedule (4 * m + 2) where
  opp i slot := (fullGame m hm r i slot).1
  isHome i slot := (fullGame m hm r i slot).2
  no_self i slot := by
    unfold fullGame
    split_ifs with hs
    · exact (phase1_slot_props hm r ⟨slot.val / 4, by omega⟩ i).1 _
    · exact phase2Game_no_self hm _ i
  opp_symm i slot := by
    by_cases hs : slot.val < 4 * (2 * m - 3)
    · unfold fullGame; simp only [hs, ↓reduceDIte]
      exact ((phase1_slot_props hm r ⟨slot.val / 4, by omega⟩ i).2.1 _).1
    · unfold fullGame; simp only [hs, ↓reduceDIte]
      exact (phase2Game_symm hm _ i).1
  home_symm i slot := by
    by_cases hs : slot.val < 4 * (2 * m - 3)
    · unfold fullGame; simp only [hs, ↓reduceDIte]
      exact ((phase1_slot_props hm r ⟨slot.val / 4, by omega⟩ i).2.1 _).2
    · unfold fullGame; simp only [hs, ↓reduceDIte]
      exact (phase2Game_symm hm _ i).2
  double_round_robin := by
    refine drr_of_surjective (fun i s => (fullGame m hm r i s).1)
      (fun i s => (fullGame m hm r i s).2) ?_ (fun i j hij b => fullGame_surjective hm r i j hij b)
    intro i slot
    unfold fullGame
    split_ifs with hs
    · exact (phase1_slot_props hm r ⟨slot.val / 4, by omega⟩ i).1 _
    · exact phase2Game_no_self hm _ i
  no_three_away i t ht := fun ⟨h0, h1, h2⟩ =>
    fullGame_no_three_eq hm r i t ht ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  no_three_home i t ht := fun ⟨h0, h1, h2⟩ =>
    fullGame_no_three_eq hm r i t ht ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  no_repeater i t ht := by
    by_cases hlt1 : t + 1 < 4 * (2 * m - 3)
    · unfold fullGame
      simp only [show t < 4 * (2 * m - 3) by omega, hlt1, ↓reduceDIte]
      by_cases hsame : (t + 1) / 4 = t / 4
      · have hmod : (t + 1) % 4 = t % 4 + 1 := by omega
        have hlt3 : t % 4 + 1 < 4 := by omega
        have hdiv : (⟨(t + 1) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨t / 4, by omega⟩ :=
          Fin.ext hsame
        have hrem : (⟨(t + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨t % 4 + 1, hlt3⟩ :=
          Fin.ext hmod
        rw [hdiv, hrem]
        exact (phase1_slot_props hm r ⟨t / 4, by omega⟩ i).2.2 (t % 4) hlt3
      · have hmod3 : t % 4 = 3 := by omega
        have hmod0 : (t + 1) % 4 = 0 := by omega
        have hdiv1 : (t + 1) / 4 = t / 4 + 1 := by omega
        have hb1 : t / 4 + 1 < 2 * m - 3 := by omega
        have hr3 : (⟨t % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 := Fin.ext hmod3
        have hr0 : (⟨(t + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 0 := Fin.ext hmod0
        have hd1 : (⟨(t + 1) / 4, by omega⟩ : Fin (2 * m - 3)) = ⟨t / 4 + 1, hb1⟩ :=
          Fin.ext hdiv1
        rw [hr3, hr0, hd1]
        exact phase1_opp_ne_across_blocks hm r (t / 4) hb1 i
    · by_cases hge : 4 * (2 * m - 3) ≤ t
      · unfold fullGame
        simp only [show ¬(t < 4 * (2 * m - 3)) by omega, hlt1, ↓reduceDIte]
        set u := t - 4 * (2 * m - 3)
        have hu : u + 1 < 14 := by omega
        have hsub1 : (⟨t + 1 - 4 * (2 * m - 3), by omega⟩ : Fin 14) = ⟨u + 1, hu⟩ :=
          Fin.ext (by dsimp [u]; omega)
        rw [hsub1]
        exact phase2Game_no_repeater hm i u hu
      · -- Boundary slot `t = 4 * (2 * m - 3) - 1`, `t + 1 = 4 * (2 * m - 3)`!
        have ht_eq : t = 4 * (2 * m - 3) - 1 := by omega
        subst ht_eq
        unfold fullGame
        have hlt : 4 * (2 * m - 3) - 1 < 4 * (2 * m - 3) := by omega
        have hnlt : ¬(4 * (2 * m - 3) - 1 + 1 < 4 * (2 * m - 3)) := by omega
        have hd : (⟨(4 * (2 * m - 3) - 1) / 4, by omega⟩ : Fin (2 * m - 3)) =
            ⟨2 * m - 4, by omega⟩ := Fin.ext (by dsimp; omega)
        have hrem : (⟨(4 * (2 * m - 3) - 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = 3 :=
          Fin.ext (by dsimp; omega)
        have hsub0 : (⟨4 * (2 * m - 3) - 1 + 1 - 4 * (2 * m - 3), by omega⟩ : Fin 14) = 0 :=
          Fin.ext (by dsimp; omega)
        simp only [hlt, hnlt, ↓reduceDIte, hd, hrem, hsub0]
        exact phase1_last_ne_phase2_zero hm r i

/-! ### Clean public slot-access equations for `Analysis.lean` -/

/-- Phase 1 slot equation for `imahoriSchedule`. -/
theorem imahoriSchedule_phase1 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (i : Fin (4 * m + 2)) :
    ((imahoriSchedule m hm r).opp i ⟨4 * b.val + s.val, by omega⟩,
     (imahoriSchedule m hm r).isHome i ⟨4 * b.val + s.val, by omega⟩) =
      phase1Game m hm r b s i := by
  change fullGame m hm r i ⟨4 * b.val + s.val, by omega⟩ = phase1Game m hm r b s i
  unfold fullGame
  have hlt : 4 * b.val + s.val < 4 * (2 * m - 3) := by omega
  have hd : (⟨(4 * b.val + s.val) / 4, by omega⟩ : Fin (2 * m - 3)) = b :=
    Fin.ext (by dsimp; omega)
  have hrem : (⟨(4 * b.val + s.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s :=
    Fin.ext (by dsimp; omega)
  simp only [hlt, ↓reduceDIte, hd, hrem]

/-- Phase 2 slot equation for `imahoriSchedule`. -/
theorem imahoriSchedule_phase2 {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3)) (s : Fin 14)
    (i : Fin (4 * m + 2)) :
    ((imahoriSchedule m hm r).opp i ⟨4 * (2 * m - 3) + s.val, by omega⟩,
     (imahoriSchedule m hm r).isHome i ⟨4 * (2 * m - 3) + s.val, by omega⟩) =
      phase2Game m hm s i := by
  change fullGame m hm r i ⟨4 * (2 * m - 3) + s.val, by omega⟩ = phase2Game m hm s i
  unfold fullGame
  have hnlt : ¬(4 * (2 * m - 3) + s.val < 4 * (2 * m - 3)) := by omega
  have hsub : (⟨4 * (2 * m - 3) + s.val - 4 * (2 * m - 3), by omega⟩ : Fin 14) = s :=
    Fin.ext (by dsimp; omega)
  simp only [hnlt, ↓reduceDIte, hsub]

/-! ### Concrete `n = 4` feasibility witness (`main.tex:79, 670-672`) -/

private def fourTeamTable (i : Fin 4) (s : Fin 6) : Fin 4 × Bool :=
  match i, s with
  | 0, 0 => (1, true)  | 0, 1 => (2, false) | 0, 2 => (3, false)
  | 0, 3 => (2, true)  | 0, 4 => (3, true)  | 0, 5 => (1, false)
  | 1, 0 => (0, false) | 1, 1 => (3, false) | 1, 2 => (2, true)
  | 1, 3 => (3, true)  | 1, 4 => (2, false) | 1, 5 => (0, true)
  | 2, 0 => (3, true)  | 2, 1 => (0, true)  | 2, 2 => (1, false)
  | 2, 3 => (0, false) | 2, 4 => (1, true)  | 2, 5 => (3, false)
  | 3, 0 => (2, false) | 3, 1 => (1, true)  | 3, 2 => (0, true)
  | 3, 3 => (1, false) | 3, 4 => (0, false) | 3, 5 => (2, true)

private theorem fourTeam_no_three_away : ∀ (i : Fin 4) (rf : Fin 4),
    ¬((fourTeamTable i ⟨rf.val, by omega⟩).2 = false ∧
      (fourTeamTable i ⟨rf.val + 1, by omega⟩).2 = false ∧
      (fourTeamTable i ⟨rf.val + 2, by omega⟩).2 = false) := by decide

private theorem fourTeam_no_three_home : ∀ (i : Fin 4) (rf : Fin 4),
    ¬((fourTeamTable i ⟨rf.val, by omega⟩).2 = true ∧
      (fourTeamTable i ⟨rf.val + 1, by omega⟩).2 = true ∧
      (fourTeamTable i ⟨rf.val + 2, by omega⟩).2 = true) := by decide

private theorem fourTeam_no_repeater : ∀ (i : Fin 4) (rf : Fin 5),
    (fourTeamTable i ⟨rf.val, by omega⟩).1 ≠ (fourTeamTable i ⟨rf.val + 1, by omega⟩).1 := by
  decide

/-- Explicit feasible `TTP(2)` schedule on `n = 4` teams (`6` slots), witnessing non-vacuity of
`TTP2Schedule 4` and `exists_optimal_ttp2Schedule` at the minimum team count `n = 4`. -/
def ttp2Schedule_four_witness : TTP2Schedule 4 where
  opp i s := (fourTeamTable i s).1
  isHome i s := (fourTeamTable i s).2
  no_self := by decide
  opp_symm := by decide
  home_symm := by decide
  double_round_robin := drr_of_surjective (fun i s => (fourTeamTable i s).1)
    (fun i s => (fourTeamTable i s).2) (by decide) (by decide)
  no_three_away i r hr := fourTeam_no_three_away i ⟨r, by omega⟩
  no_three_home i r hr := fourTeam_no_three_home i ⟨r, by omega⟩
  no_repeater i r hr := fourTeam_no_repeater i ⟨r, by omega⟩

end Papers.arxiv_2108_08444
