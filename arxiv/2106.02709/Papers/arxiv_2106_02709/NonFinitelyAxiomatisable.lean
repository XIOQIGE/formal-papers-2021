module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.SnStructure
public import Papers.arxiv_2106_02709.GameFormulas
import Papers.arxiv_2106_02709.SnClusters
import Papers.arxiv_2106_02709.SnGameStrategy
import Mathlib.ModelTheory.Satisfiability

/-!
# Finite-Game Winning Strategy (Lemma 5) and Non-Finite Axiomatisability (Theorem 1)

Formalization of the remainder of Section 5 (`lem:ws` and the main Theorem, `main.tex:377-481`)
of Jaš Šemrl, *Domain Range Semigroups and Finite Representations* (`arXiv:2106.02709`).

## Main results

* `Papers.arxiv_2106_02709.sn_hasWinningStrategyFin`: Lemma 5 (`lem:ws`, `main.tex:377-471`) —
  for every `n : ℕ`, Eloise has a winning strategy in the `n`-round game `Γ_n(S_n)`.
* `Papers.arxiv_2106_02709.not_finitely_axiomatisable_nonempty`: Theorem (`main.tex:475-481`) —
  `R(D, R, *)` cannot be axiomatised by any finite first-order theory in `{D, R, *}` even over
  nonempty structures (in any universe `Type u`).
* `Papers.arxiv_2106_02709.not_finitely_axiomatisable`: unconditional corollary over all
  `drLang`-structures in `Type u`.
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder FirstOrder.Language

universe u

namespace ClusterState

/-! ### Initialisation States for Lemma 5 (`lem:ws`) -/

/-- Build a valid initial `ClusterState n` extending `netRef p q` (for DR elements `p`) or
`netNRef p q` (for non-DR elements `p`) with `abSlack n`, whenever `(p, q)` avoids the forbidden
orientations. -/
private theorem exists_init_clusterState {n : ℕ} (p q : Sn n) (hpq : p ≠ q)
    (hp0 : p ≠ .zero)
    (h_mcd : ∀ i, ¬ (p = .m i ∧ q = .cd i))
    (h_aacd : ∀ i, ¬ (p = .a i ∧ q = .acd i))
    (h_bcdb : ∀ i, ¬ (p = .b i ∧ q = .cdb i))
    (h_abab : ∀ i j, p = .ab i → q = .ab j → n + 1 ≤ cycDist i j) :
    ∃ (isRef : Bool) (C : ClusterState n),
      (if isRef then netRef p q else netNRef p q).Extends C.toNetwork ∧
      C.Valid ∧ C.abSlack n := by
  -- Helper for `netRef` extension on a state with `botX = botY = 0, botVal = q`.
  have hrefExt : ∀ (C : ClusterState n) (hsz : 1 ≤ C.size),
      C.botX = ⟨0, hsz⟩ → C.botY = ⟨0, hsz⟩ → C.botVal = q →
      p ∈ C.edgeTop ⟨0, hsz⟩ ⟨0, hsz⟩ → (netRef p q).Extends C.toNetwork := by
    intro C hsz hbx hby hbv hp
    rw [Network.extends_iff]
    refine ⟨hsz, fun x y ↦ ?_⟩
    have hx' : (⟨x.1, lt_of_lt_of_le x.2 hsz⟩ : Fin C.size) = ⟨0, hsz⟩ :=
      Fin.ext (Nat.lt_one_iff.mp x.2)
    have hy' : (⟨y.1, lt_of_lt_of_le y.2 hsz⟩ : Fin C.size) = ⟨0, hsz⟩ :=
      Fin.ext (Nat.lt_one_iff.mp y.2)
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [netRef_top, Set.mem_singleton_iff] at hs
      change s ∈ C.edgeTop ⟨x.1, lt_of_lt_of_le x.2 hsz⟩ ⟨y.1, lt_of_lt_of_le y.2 hsz⟩
      rw [hs, hx', hy']; exact hp
    · rw [netRef_bot, Set.mem_singleton_iff] at hs
      rw [hs, ← hbv]
      exact C.mem_toNetwork_bot_of_val
        (by rw [hbx]; exact Nat.lt_one_iff.mp x.2) (by rw [hby]; exact Nat.lt_one_iff.mp y.2)
  -- Helper for `netNRef` extension on a state with `botX = 0, botY = 1, botVal = q`.
  have hnrefExt : ∀ (C : ClusterState n) (hsz : 2 ≤ C.size),
      C.botX = ⟨0, by omega⟩ → C.botY = ⟨1, by omega⟩ → C.botVal = q →
      p ∈ C.edgeTop ⟨0, by omega⟩ ⟨1, by omega⟩ → (netNRef p q).Extends C.toNetwork := by
    intro C hsz hbx hby hbv hp
    rw [Network.extends_iff]
    refine ⟨hsz, fun x y ↦ ?_⟩
    have htop := netNRef_top p q x y
    have hbot := netNRef_bot p q x y
    by_cases h01 : x.1 = 0 ∧ y.1 = 1
    · have hx' : (⟨x.1, lt_of_lt_of_le x.2 hsz⟩ : Fin C.size) = ⟨0, by omega⟩ := Fin.ext h01.1
      have hy' : (⟨y.1, lt_of_lt_of_le y.2 hsz⟩ : Fin C.size) = ⟨1, by omega⟩ := Fin.ext h01.2
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rw [htop] at hs
        simp only [h01, and_self, ↓reduceIte, Set.mem_singleton_iff] at hs
        change s ∈ C.edgeTop ⟨x.1, lt_of_lt_of_le x.2 hsz⟩ ⟨y.1, lt_of_lt_of_le y.2 hsz⟩
        rw [hs, hx', hy']; exact hp
      · rw [hbot] at hs
        simp only [h01, and_self, ↓reduceIte, Set.mem_singleton_iff] at hs
        rw [hs, ← hbv]
        exact C.mem_toNetwork_bot_of_val
          (by rw [hbx]; exact h01.1) (by rw [hby]; exact h01.2)
    · rw [htop, hbot]
      simp [h01]
  -- Helper: if `edgeTop C.botX C.botY` avoids `q` and all `Sn.ab _`, then `abSlack n`.
  have hslackNoAB : ∀ (C : ClusterState n), C.botVal = q →
      q ∉ C.edgeTop C.botX C.botY → (∀ j, Sn.ab j ∉ C.edgeTop C.botX C.botY) →
      C.abSlack n := by
    intro C hbv hnq hnoab
    exact abSlack_of_not_mem_and_no_ab (hbv.symm ▸ hnq) hnoab
  cases p with
  | zero => exact (hp0 rfl).elim
  | domD =>
    let C : ClusterState n :=
      { size := 1, sort := fun _ ↦ .nodeD, nextCid := 0,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 0, botVal := q }
    refine ⟨true, C, hrefExt C le_rfl rfl rfl rfl (.inl ⟨rfl, rfl, rfl⟩),
      ⟨fun x _ _ h ↦ (by cases h), fun y _ _ _ h ↦ (by cases h), fun y _ _ h ↦ (by cases h),
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h),
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨_, _, heq⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> first | exact (hneq rfl).elim | try cases h
      exact hpq heq.symm
    · rcases h with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> first | exact (hneq rfl).elim | cases h
  | ranR =>
    let C : ClusterState n :=
      { size := 1, sort := fun _ ↦ .nodeR, nextCid := 0,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 0, botVal := q }
    refine ⟨true, C, hrefExt C le_rfl rfl rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩)),
      ⟨fun x _ _ h ↦ (by cases h), fun y _ _ _ h ↦ (by cases h), fun y _ _ h ↦ (by cases h),
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h),
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨_, h, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | try cases h
      exact hpq heq.symm
    · rcases h with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | cases h
  | m i =>
    let C : ClusterState n :=
      { size := 2, sort := fun x ↦ if x.1 = 0 then .nodeM i 0 else .nodeE i 0, nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 0, botVal := q }
    refine ⟨true, C, hrefExt C (show 1 ≤ 2 by omega) rfl rfl rfl
      (.inr (.inr (.inl ⟨rfl, i, 0, rfl, .inl rfl⟩))),
      ⟨fun x _ _ hx ↦ by
        simp only [C] at hx; split_ifs at hx; cases hx
        exact ⟨1, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 2 := y₁.2
        have hy2 : y₂.1 < 2 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by
        simp only [C] at hy; split_ifs at hy; cases hy
        exact ⟨0, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, j, _, hj, heq | heq⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | try cases h
      · cases hj; exact hpq heq.symm
      · cases hj; exact h_mcd i ⟨rfl, heq⟩
    · rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | cases h
  | eps i =>
    let C : ClusterState n :=
      { size := 2, sort := fun x ↦ if x.1 = 0 then .nodeE i 0 else .nodeM i 0, nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 0, botVal := q }
    refine ⟨true, C, hrefExt C (show 1 ≤ 2 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inl ⟨rfl, i, 0, rfl, rfl⟩))))),
      ⟨fun x _ _ hx ↦ by
        simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨0, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 2 := y₁.2
        have hy2 : y₂.1 < 2 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by
        simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨1, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, j, _, hj, heq⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨hneq, _⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> first | exact (hneq rfl).elim | cases h
  | cd i =>
    let C : ClusterState n :=
      { size := 3, sort := fun x ↦ if x.1 = 2 then .nodeE i 0 else .nodeM i 0, nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inl
        ⟨by intro h; have h01 : (0 : ℕ) = 1 := congrArg Fin.val h; omega,
         i, 0, rfl, rfl, rfl⟩)))),
      ⟨fun x _ _ hx ↦ by
        simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨2, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by
        simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨0, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, j, _, hj, _, heq⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, h⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> cases h
  | c i =>
    let C : ClusterState n :=
      { size := 2, sort := fun x ↦ if x.1 = 0 then .nodeM i 0 else .nodeE i 0, nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C le_rfl rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, 0, rfl, rfl, rfl⟩)))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨1, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 2 := y₁.2
        have hy2 : y₂.1 < 2 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨0, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨j, _, hj, _, heq⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> cases h
  | d i =>
    let C : ClusterState n :=
      { size := 2, sort := fun x ↦ if x.1 = 0 then .nodeE i 0 else .nodeM i 0, nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C le_rfl rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, 0, rfl, rfl, rfl⟩))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨0, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 2 := y₁.2
        have hy2 : y₂.1 < 2 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨1, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨j, _, hj, _, heq⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h
  | ac i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeD else if x.1 = 1 then .nodeE i 0 else .nodeM i 0,
        nextCid := 1,
        touchD := fun u j c ↦ u.1 = 0 ∧ j = i ∧ c = 0, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩)))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨1, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨2, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ ⟨_, _, hc⟩ ↦ hc ▸ Nat.zero_lt_one, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨j, _, _, hj, _, heq⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  | acd i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeD else if x.1 = 1 then .nodeM i 0 else .nodeE i 0,
        nextCid := 1,
        touchD := fun u j c ↦ u.1 = 0 ∧ j = i ∧ c = 0, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩))))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨2, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨1, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ ⟨_, _, hc⟩ ↦ hc ▸ Nat.zero_lt_one, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨j, _, _, hj, ⟨heq, _⟩ | ⟨_, h⟩⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  | a i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeD else if x.1 = 1 then .nodeM i 0 else .nodeE i 0,
        nextCid := 1,
        touchD := fun u j c ↦ u.1 = 0 ∧ j = i ∧ c = 0, touchR := fun _ _ _ ↦ False,
        edgeA := fun u x ↦ u.1 = 0 ∧ x.1 = 1, edgeB := fun _ _ ↦ False,
        edgeAB := fun _ _ _ ↦ False, botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩))))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨2, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨1, rfl⟩,
       fun u x _ _ _ hx ⟨hu0, _⟩ ↦ by
        simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨hu0, rfl, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ ⟨_, _, hc⟩ ↦ hc ▸ Nat.zero_lt_one, fun _ _ _ h ↦ h.elim⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨j, _, _, hj, ⟨heq, _⟩ | ⟨heq, _⟩⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> try cases h
      · cases hj; exact h_aacd i ⟨rfl, heq⟩
      · cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  | db i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeE i 0 else if x.1 = 1 then .nodeR else .nodeM i 0,
        nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun j c w ↦ j = i ∧ c = 0 ∧ w.1 = 1,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩)))))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨0, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨2, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ ⟨_, hc, _⟩ ↦ hc ▸ Nat.zero_lt_one⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨j, _, hj, _, _, heq⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h⟩ |
        ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h
  | cdb i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeM i 0 else if x.1 = 1 then .nodeR else .nodeE i 0,
        nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun j c w ↦ j = i ∧ c = 0 ∧ w.1 = 1,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False, edgeAB := fun _ _ _ ↦ False,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩))))))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨2, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨0, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ ⟨_, hc, _⟩ ↦ hc ▸ Nat.zero_lt_one⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨j, _, hj, _, ⟨heq, _⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩ <;> try cases h
      cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ <;> cases h
  | b i =>
    let C : ClusterState n :=
      { size := 3,
        sort := fun x ↦ if x.1 = 0 then .nodeM i 0 else if x.1 = 1 then .nodeR else .nodeE i 0,
        nextCid := 1,
        touchD := fun _ _ _ ↦ False, touchR := fun j c w ↦ j = i ∧ c = 0 ∧ w.1 = 1,
        edgeA := fun _ _ ↦ False, edgeB := fun x w ↦ x.1 = 0 ∧ w.1 = 1,
        edgeAB := fun _ _ _ ↦ False, botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C (show 2 ≤ 3 by omega) rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨i, 0, rfl, rfl, .inr ⟨rfl, rfl, rfl⟩⟩))))))))))),
      ⟨fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨2, rfl⟩,
       fun y₁ y₂ _ _ h1 h2 ↦ by
        simp only [C] at h1 h2; split_ifs at h1 h2; cases h1; cases h2
        have hy1 : y₁.1 < 3 := y₁.2
        have hy2 : y₂.1 < 3 := y₂.2
        exact Fin.ext (by omega),
       fun y _ _ hy ↦ by simp only [C] at hy; split_ifs at hy; cases hy; exact ⟨0, rfl⟩,
       fun _ _ _ _ _ _ h ↦ h.elim,
       fun x w _ _ hx _ ⟨_, hw1⟩ ↦ by
        simp only [C] at hx; split_ifs at hx; cases hx; exact ⟨rfl, rfl, hw1⟩,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun x _ _ hx ↦ by simp only [C] at hx; split_ifs at hx; cases hx; exact Nat.zero_lt_one,
       fun _ _ _ h ↦ h.elim, fun _ _ _ ⟨_, hc, _⟩ ↦ hc ▸ Nat.zero_lt_one⟩,
      hslackNoAB C rfl (fun h ↦ ?_) (fun j h ↦ ?_)⟩
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨j, _, hj, _, ⟨heq, _⟩ | ⟨heq, _⟩⟩ | ⟨h, _⟩ <;> try cases h
      · cases hj; exact h_bcdb i ⟨rfl, heq⟩
      · cases hj; exact hpq heq.symm
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ <;> cases h
  | ab i =>
    let C : ClusterState n :=
      { size := 2, sort := fun x ↦ if x.1 = 0 then .nodeD else .nodeR, nextCid := 0,
        touchD := fun _ _ _ ↦ False, touchR := fun _ _ _ ↦ False,
        edgeA := fun _ _ ↦ False, edgeB := fun _ _ ↦ False,
        edgeAB := fun u w k ↦ u.1 = 0 ∧ w.1 = 1 ∧ k = i,
        botX := 0, botY := 1, botVal := q }
    refine ⟨false, C, hnrefExt C le_rfl rfl rfl rfl
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨rfl, rfl, i, rfl, rfl, rfl, rfl⟩))))))))))),
      ⟨fun x _ _ hx ↦ (by simp only [C] at hx; split_ifs at hx),
       fun y₁ _ _ _ h1 _ ↦ (by simp only [C] at h1; split_ifs at h1),
       fun y _ _ hy ↦ (by simp only [C] at hy; split_ifs at hy),
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
       fun _ _ _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ _ _ h ↦ h.elim,
       fun x _ _ hx ↦ (by simp only [C] at hx; split_ifs at hx),
       fun x _ _ hx ↦ (by simp only [C] at hx; split_ifs at hx),
       fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim⟩,
      ?_⟩
    cases hq : q with
    | ab j =>
      refine abSlack_of_botVal_ab hq fun r hr ↦ ?_
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, k, heq, _, _, hk⟩ <;> try cases h
      cases heq; rw [hk]
      have hdist := h_abab i j rfl hq
      omega
    | _ =>
      refine abSlack_of_not_ab (fun j hj ↦ by change q = Sn.ab j at hj; rw [hq] at hj; cases hj)
        fun hmem ↦ ?_
      change q ∈ C.edgeTop C.botX C.botY at hmem
      rw [hq] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ |
        ⟨_, _, h, _⟩ | ⟨_, _, k, heq, _⟩ <;> try cases h
      cases heq

end ClusterState

/-! ### Lemma 5 (`lem:ws`, `main.tex:377-471`) -/

/-- Lemma 5 (`lem:ws`, `main.tex:377-471`): for every `n < ω`, Eloise has a winning strategy in
the `n`-round representation game `Γ_n(S_n)`. -/
theorem sn_hasWinningStrategyFin (n : ℕ) : HasWinningStrategyFin (Sn n) n := by
  rw [hasWinningStrategyFin_iff]
  intro a b hab
  -- Helper: finish from an orientation `(p, q) ∈ {(a, b), (b, a)}` avoiding forbidden pairs.
  have hFromAB :
      a ≠ .zero → (∀ i, ¬ (a = .m i ∧ b = .cd i)) →
      (∀ i, ¬ (a = .a i ∧ b = .acd i)) → (∀ i, ¬ (a = .b i ∧ b = .cdb i)) →
      (∀ i j, a = .ab i → b = .ab j → n + 1 ≤ cycDist i j) →
      ∃ (c : InitChoice) (N₀ : Network (Sn n)),
        (initNetwork a b c).Extends N₀ ∧ CanSurvive n N₀ := by
    intro h0 h1 h2 h3 h4
    obtain ⟨isRef, C, hExt, hV, hs⟩ :=
      ClusterState.exists_init_clusterState a b hab h0 h1 h2 h3 h4
    cases isRef with
    | true => exact ⟨.refAB, C.toNetwork, hExt, ClusterState.canSurvive_of_valid_abSlack n C hV hs⟩
    | false =>
      exact ⟨.nrefAB, C.toNetwork, hExt, ClusterState.canSurvive_of_valid_abSlack n C hV hs⟩
  have hFromBA :
      b ≠ .zero → (∀ i, ¬ (b = .m i ∧ a = .cd i)) →
      (∀ i, ¬ (b = .a i ∧ a = .acd i)) → (∀ i, ¬ (b = .b i ∧ a = .cdb i)) →
      (∀ i j, b = .ab i → a = .ab j → n + 1 ≤ cycDist i j) →
      ∃ (c : InitChoice) (N₀ : Network (Sn n)),
        (initNetwork a b c).Extends N₀ ∧ CanSurvive n N₀ := by
    intro h0 h1 h2 h3 h4
    obtain ⟨isRef, C, hExt, hV, hs⟩ :=
      ClusterState.exists_init_clusterState b a hab.symm h0 h1 h2 h3 h4
    cases isRef with
    | true => exact ⟨.refBA, C.toNetwork, hExt, ClusterState.canSurvive_of_valid_abSlack n C hV hs⟩
    | false =>
      exact ⟨.nrefBA, C.toNetwork, hExt, ClusterState.canSurvive_of_valid_abSlack n C hV hs⟩
  -- Orient `(a, b)` or `(b, a)` according to `main.tex:396, 470`.
  by_cases hab_pair : ∃ i j, a = .ab i ∧ b = .ab j
  · rcases hab_pair with ⟨i, j, rfl, rfl⟩
    have hij : i ≠ j := fun h ↦ hab (congrArg Sn.ab h)
    rcases cycDist_dichotomy i j hij with hle | hle
    · exact hFromAB (by simp) (by simp) (by simp) (by simp) (fun i' j' h1 h2 ↦ by
        cases h1; cases h2; exact hle)
    · exact hFromBA (by simp) (by simp) (by simp) (by simp) (fun i' j' h1 h2 ↦ by
        cases h1; cases h2; exact hle)
  · by_cases hforb : a = .zero ∨ (∃ i, a = .m i ∧ b = .cd i) ∨
        (∃ i, a = .a i ∧ b = .acd i) ∨ (∃ i, a = .b i ∧ b = .cdb i)
    · refine hFromBA ?_ ?_ ?_ ?_ ?_
      · rintro rfl; rcases hforb with rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact hab rfl
        · cases h
        · cases h
        · cases h
      · rintro i ⟨rfl, rfl⟩; rcases hforb with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      · rintro i ⟨rfl, rfl⟩; rcases hforb with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      · rintro i ⟨rfl, rfl⟩; rcases hforb with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      · intro i j hb ha; exact (hab_pair ⟨j, i, ha, hb⟩).elim
    · push Not at hforb
      rcases hforb with ⟨h0, h1, h2, h3⟩
      exact hFromAB h0 (fun i ⟨ha, hb⟩ ↦ h1 i ha hb) (fun i ⟨ha, hb⟩ ↦ h2 i ha hb)
        (fun i ⟨ha, hb⟩ ↦ h3 i ha hb) (fun i j ha hb ↦ (hab_pair ⟨i, j, ha, hb⟩).elim)

/-! ### Main Theorem (`main.tex:475-481`): Non-Finite Axiomatisability of `R(D, R, *)` -/

/-- Universe-lift `drLang`-structure on `ULift.{u} S`. -/
@[instance_reducible]
private def uliftDRStruct {S : Type*} [drLang.Structure S] : drLang.Structure (ULift.{u} S) :=
  drStructureOf (fun x ↦ ⟨drDom x.down⟩) (fun x ↦ ⟨drRan x.down⟩)
    (fun x y ↦ ⟨drComp x.down y.down⟩)

/-- Canonical `drLang`-isomorphism `ULift.{u} S ≃[drLang] S`. -/
private def uliftDREquiv (S : Type*) [drLang.Structure S] :
    @Language.Equiv drLang (ULift.{u} S) S uliftDRStruct _ :=
  let _ : drLang.Structure (ULift.{u} S) := uliftDRStruct
  { toEquiv := Equiv.ulift
    map_fun' := by
      intro n f v
      cases f with
      | dom =>
        change drDom (v 0).down =
          Language.Structure.funMap (L := drLang) DRFunc.dom (fun i ↦ (v i).down)
        rw [drDom_eq_funMap]
        congr 1; funext i; match i with | ⟨0, _⟩ => rfl
      | ran =>
        change drRan (v 0).down =
          Language.Structure.funMap (L := drLang) DRFunc.ran (fun i ↦ (v i).down)
        rw [drRan_eq_funMap]
        congr 1; funext i; match i with | ⟨0, _⟩ => rfl
      | comp =>
        change drComp (v 0).down (v 1).down =
          Language.Structure.funMap (L := drLang) DRFunc.comp (fun i ↦ (v i).down)
        rw [drComp_eq_funMap]
        congr 1
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
    map_rel' := fun r _ ↦ Empty.elim r }

/-- Theorem (`main.tex:475-481`): the representation class `R(D, R, *)` cannot be axiomatised by
any finite first-order theory in `{D, R, *}` (even restricted to nonempty structures in any
universe `Type u`). -/
theorem not_finitely_axiomatisable_nonempty :
    ¬ ∃ Ψ : drLang.Theory, Ψ.Finite ∧
      ∀ (S : Type u) [Nonempty S] [drLang.Structure S],
        DRRepresentable S ↔ S ⊨ Ψ := by
  classical
  rintro ⟨Ψ, hΨfin, hΨ⟩
  let LΨ : List drLang.Sentence := hΨfin.toFinset.toList
  let ψ : drLang.Sentence := LΨ.foldr (· ⊓ ·) ⊤
  have hψ_iff : ∀ (S : Type u) [drLang.Structure S], (S ⊨ ψ) ↔ (S ⊨ Ψ) := by
    intro S _
    simp only [Sentence.Realize, Formula.Realize, ψ, BoundedFormula.realize_foldr_inf,
      LΨ, Finset.mem_toList, Set.Finite.mem_toFinset]
    constructor
    · intro h
      exact ⟨fun φ hφ ↦ h φ hφ⟩
    · intro h φ hφ
      exact Theory.realize_sentence_of_mem Ψ hφ
  -- Consider `T = Σ ∪ {¬ψ}` in `drLang`.
  let T : drLang.Theory := sigmaTheory ∪ {ψ.not}
  have hfinSat : T.IsFinitelySatisfiable := by
    intro T₀ hT₀
    -- Collect maximum finite-game index `n ≥ 1` among all `σ_k ∈ T₀`.
    let idxOf : drLang.Sentence → ℕ := fun φ ↦
      if h : ∃ k : ℕ, φ = sigmaSentence k then Classical.choose h else 0
    let n : ℕ := max 1 (T₀.sup idxOf)
    have hn1 : 1 ≤ n := le_max_left _ _
    have hSn_mod : Sn n ⊨ (T₀ : drLang.Theory) := by
      refine ⟨fun φ hφ ↦ ?_⟩
      rcases hT₀ hφ with hSig | hNot
      · rcases hSig with ⟨k, rfl⟩
        have hex : ∃ k' : ℕ, sigmaSentence k = sigmaSentence k' := ⟨k, rfl⟩
        let k' : ℕ := Classical.choose hex
        have hk'_eq : sigmaSentence k = sigmaSentence k' := Classical.choose_spec hex
        have hk'_le : k' ≤ n := by
          have h1 : idxOf (sigmaSentence k) ≤ T₀.sup idxOf := Finset.le_sup (f := idxOf) hφ
          have h2 : idxOf (sigmaSentence k) = k' := by simp [idxOf, hex, k']
          omega
        rw [hk'_eq, sigmaSentence_realize_iff]
        have hwin := sn_hasWinningStrategyFin n
        rw [hasWinningStrategyFin_iff_conservative, hasWinningStrategyFinConservative_iff] at hwin ⊢
        intro a b hab
        obtain ⟨c, hc⟩ := hwin a b hab
        exact ⟨c, hc.mono hk'_le⟩
      · rw [Set.mem_singleton_iff] at hNot
        subst hNot
        -- Lift `Sn n` to `ULift.{u} (Sn n)` to apply `hΨ` and Lemma 4 (`sn_not_representable`).
        let _ : drLang.Structure (ULift.{u} (Sn n)) := uliftDRStruct
        have e := uliftDREquiv.{u} (Sn n)
        have hnotRep : ¬ DRRepresentable (ULift.{u} (Sn n)) := by
          intro hrep
          apply sn_not_representable hn1
          rw [representable_iff_models_sigmaTheory] at hrep ⊢
          refine ⟨fun θ hθ ↦ ?_⟩
          exact (StrongHomClass.realize_sentence e θ).mp
            (Theory.realize_sentence_of_mem sigmaTheory hθ)
        have : Nonempty (ULift.{u} (Sn n)) := ⟨⟨Sn.zero⟩⟩
        have hnotPsi : ¬ (ULift.{u} (Sn n) ⊨ Ψ) := fun h ↦ hnotRep ((hΨ _).mpr h)
        have hnotψ : ¬ (ULift.{u} (Sn n) ⊨ ψ) := fun h ↦ hnotPsi ((hψ_iff _).mp h)
        have hnotψ0 : ¬ (Sn n ⊨ ψ) := fun h ↦ hnotψ ((StrongHomClass.realize_sentence e ψ).mpr h)
        exact hnotψ0
    have : Nonempty (Sn n) := ⟨Sn.zero⟩
    exact Theory.Model.isSatisfiable (Sn n)
  -- By compactness, `T = Σ ∪ {¬ψ}` has a nonempty model `M : Type 0`.
  obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfinSat
  let _ : drLang.Structure (ULift.{u} M) := uliftDRStruct
  have e := uliftDREquiv.{u} M
  have hM_sig : ULift.{u} M ⊨ sigmaTheory :=
    ⟨fun φ hφ ↦ (StrongHomClass.realize_sentence e φ).mpr
      (Theory.realize_sentence_of_mem T (Set.mem_union_left _ hφ))⟩
  have hM_rep : DRRepresentable (ULift.{u} M) := representable_iff_models_sigmaTheory.mpr hM_sig
  have hM_Psi : ULift.{u} M ⊨ Ψ := (hΨ (ULift.{u} M)).mp hM_rep
  have hM_ψ : ULift.{u} M ⊨ ψ := (hψ_iff (ULift.{u} M)).mpr hM_Psi
  have hM_notψ : M ⊨ ψ.not := Theory.realize_sentence_of_mem T (Set.mem_union_right _ rfl)
  exact hM_notψ ((StrongHomClass.realize_sentence e ψ).mp hM_ψ)

/-- Theorem (`main.tex:475-481`): the representation class `R(D, R, *)` cannot be axiomatised by
any finite first-order theory in `{D, R, *}` (in any universe `Type u`). -/
theorem not_finitely_axiomatisable :
    ¬ ∃ Ψ : drLang.Theory, Ψ.Finite ∧
      ∀ (S : Type u) [drLang.Structure S], DRRepresentable S ↔ S ⊨ Ψ := by
  rintro ⟨Ψ, hfin, hΨ⟩
  exact not_finitely_axiomatisable_nonempty.{u} ⟨Ψ, hfin, fun S _ _ ↦ hΨ S⟩

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness: `Sn 0` is a 15-element representable `{D, R, *}`-structure satisfying
`DRRepresentable`, `HasWinningStrategyOmega`, and `S ⊨ sigmaTheory`. -/
example : ∃ (S : Type) (_ : drLang.Structure S),
    (∃ a b : S, a ≠ b) ∧ DRRepresentable S ∧ HasWinningStrategyOmega S ∧ S ⊨ sigmaTheory := by
  obtain ⟨X, ⟨θ⟩⟩ := drRepresentable_iff.mp sn_zero_representable
  refine ⟨Sn 0, inferInstance, ⟨Sn.domD, Sn.ranR, by intro h; cases h⟩, sn_zero_representable,
    θ.hasWinningStrategyOmega, representable_iff_models_sigmaTheory.mp sn_zero_representable⟩

/-- Non-degenerate witness: `Sn 1` is a 39-element non-representable `{D, R, *}`-structure for
which Eloise wins `Γ_1(Sn 1)` and `ab_0 ≼ ab_1` strictly refines distinct elements. -/
example : ∃ (S : Type) (_ : drLang.Structure S),
    ¬ DRRepresentable S ∧ HasWinningStrategyFin S 1 ∧
    ∃ a b : S, a ≠ b ∧ DemonicRefines a b ∧ DemonicRefines b a := by
  let i0 : Fin 3 := ⟨0, by omega⟩
  let i1 : Fin 3 := ⟨1, by omega⟩
  let i2 : Fin 3 := ⟨2, by omega⟩
  have h01 : nextIdx (n := 1) i0 = i1 := Fin.ext (by rw [nextIdx_val]; simp [i0, i1])
  have h12 : nextIdx (n := 1) i1 = i2 := Fin.ext (by rw [nextIdx_val]; simp [i1, i2])
  have h20 : nextIdx (n := 1) i2 = i0 := Fin.ext (by rw [nextIdx_val]; simp [i2, i0])
  refine ⟨Sn 1, inferInstance, sn_not_representable le_rfl, sn_hasWinningStrategyFin 1,
    Sn.ab i0, Sn.ab i1, ?_, h01 ▸ sn_ab_demonicRefines_next (n := 1) i0, ?_⟩
  · intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val (Sn.ab.inj h)
    omega
  · exact DemonicRefines.trans (h12 ▸ sn_ab_demonicRefines_next (n := 1) i1)
      (h20 ▸ sn_ab_demonicRefines_next (n := 1) i2)

end Papers.arxiv_2106_02709
