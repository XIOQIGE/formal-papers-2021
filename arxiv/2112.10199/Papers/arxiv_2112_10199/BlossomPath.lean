module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.BlossomForest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Paths, LCA Splitting, and Path Flipping for Edmonds' Weighted Blossom Algorithm

This module defines inductively structured alternating paths `AltPath` from exposed `.even` roots
down to `.even` blossoms, path extraction `extractAltPath`, depth-guided lowest-common-ancestor
splitting `lcaSplit` for blossom shrinking, and the unified path flipper `flipAltPath` used by
`ZeroExposed`, `AugmentFree`, and `Augment`.

## Main definitions

* `Papers.arxiv_2112_10199.AltPath`: alternating path from an exposed `.even` root to an `.even`
  blossom.
* `Papers.arxiv_2112_10199.extractAltPath`: extracts the `AltPath` ending at an `.even` root.
* `Papers.arxiv_2112_10199.ArmStep` / `ValidArm` / `lcaSplit`: LCA and disjoint descending arms
  of two same-tree alternating paths.
* `Papers.arxiv_2112_10199.flipAltPath`: flips matching and rotates blossoms along an `AltPath`.

## Main results

* `AltPath.disjoint_of_first_ne`: paths from distinct exposed roots are vertex-disjoint.
* `extractAltPath_spec`: every `.even` root admits a valid `AltPath`.
* `lcaSplit_spec`: correctness and disjointness of `lcaSplit`.
* `flipAltPath_spec`: `CoreValid` preservation and unique-unmatched-endpoint theorem.
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Alternating paths `AltPath` -/

/-- An even-length alternating path in the blossom forest from an exposed `.even` root down to
an `.even` blossom. -/
inductive AltPath (N : ℕ) where
  /-- Trivial path at an exposed `.even` root blossom `R`. -/
  | root (R : BlossomTree N) : AltPath N
  /-- Extend an alternating path by an `.odd` blossom `B_T` (connected to `prev.last` via tight
  unmatched edge `(w_T, w_S)`) and its matched `.even` child `B_E`. -/
  | step (prev : AltPath N) (B_T B_E : BlossomTree N) (w_T w_S : Fin N) : AltPath N

namespace AltPath

/-- The final `.even` blossom of an `AltPath`. -/
@[expose] def last {N : ℕ} : AltPath N → BlossomTree N
  | .root R => R
  | .step _ _ B_E _ _ => B_E

/-- The starting exposed `.even` root blossom of an `AltPath`. -/
@[expose] def first {N : ℕ} : AltPath N → BlossomTree N
  | .root R => R
  | .step prev _ _ _ _ => prev.first

/-- All top-level blossoms along the path, from `first` down to `last`. -/
@[expose] def blossoms {N : ℕ} : AltPath N → List (BlossomTree N)
  | .root R => [R]
  | .step prev B_T B_E _ _ => prev.blossoms ++ [B_T, B_E]

/-- Blossoms of a single-root alternating path. -/
@[simp] theorem blossoms_root {N : ℕ} (R : BlossomTree N) :
    (AltPath.root R).blossoms = [R] := rfl

/-- Blossoms of an extended alternating path. -/
@[simp] theorem blossoms_step {N : ℕ} (prev : AltPath N) (B_T B_E : BlossomTree N)
    (w_T w_S : Fin N) :
    (AltPath.step prev B_T B_E w_T w_S).blossoms = prev.blossoms ++ [B_T, B_E] := rfl

/-- Union of vertex sets of all blossoms along the path. -/
@[expose] def pathVerts {N : ℕ} : AltPath N → Finset (Fin N)
  | .root R => R.verts
  | .step prev B_T B_E _ _ => prev.pathVerts ∪ B_T.verts ∪ B_E.verts

/-- Number of `(B_T, B_E)` pairs along the path. -/
@[expose] def stepLen {N : ℕ} : AltPath N → ℕ
  | .root _ => 0
  | .step prev _ _ _ _ => prev.stepLen + 1

/-- Membership in `pathVerts` characterizes belonging to some blossom on the path. -/
theorem mem_pathVerts_iff {N : ℕ} (p : AltPath N) (u : Fin N) :
    u ∈ p.pathVerts ↔ ∃ X ∈ p.blossoms, u ∈ X.verts := by
  induction p with
  | root R => simp [pathVerts, blossoms]
  | step prev B_T B_E _ _ ih =>
    simp only [pathVerts, blossoms, Finset.mem_union, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, ih]
    constructor
    · rintro ((⟨X, hX, hu⟩ | huT) | huE)
      · exact ⟨X, Or.inl hX, hu⟩
      · exact ⟨B_T, Or.inr (Or.inl rfl), huT⟩
      · exact ⟨B_E, Or.inr (Or.inr rfl), huE⟩
    · rintro ⟨X, hX | rfl | rfl, hu⟩
      · exact Or.inl (Or.inl ⟨X, hX, hu⟩)
      · exact Or.inl (Or.inr hu)
      · exact Or.inr hu

/-- Validity of an `AltPath` inside a forest state `st`. -/
@[expose] def ValidPath {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) (st : BlossomState N) :
    AltPath N → Prop
  | .root R =>
    R ∈ st.roots ∧ st.lbl (R.base dflt) = .even ∧ st.mate (R.base dflt) = none ∧
    st.depth (R.base dflt) = 0
  | .step prev B_T B_E w_T w_S =>
    prev.ValidPath G dflt st ∧
    B_T ∈ st.roots ∧ B_E ∈ st.roots ∧
    st.lbl (B_T.base dflt) = .odd ∧ st.lbl (B_E.base dflt) = .even ∧
    st.depth (prev.last.base dflt) < st.depth (B_T.base dflt) ∧
    st.depth (B_T.base dflt) < st.depth (B_E.base dflt) ∧
    st.parentEdge (B_T.base dflt) = some (w_T, w_S) ∧
    w_T ∈ B_T.verts ∧ w_S ∈ prev.last.verts ∧
    G.w w_T w_S = edgeDual st.y (BlossomTree.forestOddDuals st.roots) w_T w_S ∧
    st.mate (B_E.base dflt) = some (B_T.base dflt)

/-- Every blossom on a valid path lies in `st.roots`. -/
theorem mem_roots_of_mem {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N} :
    ∀ {p : AltPath N}, p.ValidPath G dflt st → ∀ X ∈ p.blossoms, X ∈ st.roots
  | .root _, hp, _, hX => by simp only [blossoms, List.mem_singleton] at hX; subst hX; exact hp.1
  | .step prev B_T B_E _ _, hp, X, hX => by
    simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with hprev | rfl | rfl
    · exact mem_roots_of_mem hp.1 X hprev
    · exact hp.2.1
    · exact hp.2.2.1

/-- `p.last` is in `p.blossoms`, in `st.roots`, and labeled `.even`. -/
theorem last_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N} :
    ∀ {p : AltPath N}, p.ValidPath G dflt st →
      p.last ∈ p.blossoms ∧ p.last ∈ st.roots ∧ st.lbl (p.last.base dflt) = .even
  | .root _, hp => ⟨by simp [last, blossoms], hp.1, hp.2.1⟩
  | .step _ _ _ _ _, hp =>
    ⟨by simp [last, blossoms], hp.2.2.1, hp.2.2.2.2.1⟩

/-- `p.first` is in `p.blossoms`, in `st.roots`, exposed, `.even`, and at depth `0`. -/
theorem first_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N} :
    ∀ {p : AltPath N}, p.ValidPath G dflt st →
      p.first ∈ p.blossoms ∧ p.first ∈ st.roots ∧ st.lbl (p.first.base dflt) = .even ∧
      st.mate (p.first.base dflt) = none ∧ st.depth (p.first.base dflt) = 0
  | .root _, hp => ⟨by simp [first, blossoms], hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  | .step prev _ _ _ _, hp => by
    obtain ⟨hmem, hr, hl, hm, hd⟩ := first_spec hp.1
    exact ⟨by simp [first, blossoms, hmem], hr, hl, hm, hd⟩

/-- Every blossom on a valid path has depth at most `st.depth (p.last.base dflt)`. -/
theorem depth_le_last {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N} :
    ∀ {p : AltPath N}, p.ValidPath G dflt st →
      ∀ X ∈ p.blossoms, st.depth (X.base dflt) ≤ st.depth (p.last.base dflt)
  | .root _, _, X, hX => by simp only [blossoms, List.mem_singleton] at hX; subst hX; exact le_rfl
  | .step prev B_T B_E _ _, hp, X, hX => by
    simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with hprev | rfl | rfl
    · have h1 := depth_le_last hp.1 X hprev
      have h2 := hp.2.2.2.2.2.1
      have h3 := hp.2.2.2.2.2.2.1
      dsimp only [last]; omega
    · have h3 := hp.2.2.2.2.2.2.1; dsimp only [last]; omega
    · exact le_rfl

/-- Every `.odd` blossom on a valid path has its matched `.even` child also on the path. -/
theorem even_child_mem_of_odd_mem {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st) :
    ∀ {p : AltPath N}, p.ValidPath G dflt st →
      ∀ B_T ∈ p.blossoms, st.lbl (B_T.base dflt) = .odd →
        ∀ B_E ∈ st.roots, st.mate (B_E.base dflt) = some (B_T.base dflt) → B_E ∈ p.blossoms
  | .root R, hp, B_T, hBT, hodd, _, _, _ => by
    simp only [blossoms, List.mem_singleton] at hBT; subst hBT
    rw [hp.2.1] at hodd; cases hodd
  | .step prev B_T' B_E' _ _, hp, B_T, hBT, hodd, B_E, hBE, hmat => by
    simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hBT ⊢
    rcases hBT with hprev | rfl | rfl
    · exact Or.inl (even_child_mem_of_odd_mem hv hp.1 B_T hprev hodd B_E hBE hmat)
    · have h1 := (hv.core.matching _ _ hmat).2
      have h2 := (hv.core.matching _ _ hp.2.2.2.2.2.2.2.2.2.2.2).2
      rw [h1] at h2
      have hb : B_E.base dflt = B_E'.base dflt := Option.some.inj h2
      exact Or.inr (Or.inr (hv.core.eq_of_base_eq hBE hp.2.2.1 hb))
    · rw [hp.2.2.2.2.1] at hodd; cases hodd

/-- On a valid path, every blossom uniquely determines the path's root `p.first`. -/
theorem first_eq_of_mem {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) :
    ∀ (d : ℕ) {p₁ p₂ : AltPath N}, p₁.ValidPath G dflt st → p₂.ValidPath G dflt st →
      ∀ X, X ∈ p₁.blossoms → X ∈ p₂.blossoms → st.depth (X.base dflt) ≤ d →
        p₁.first = p₂.first := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p₁ p₂ hp₁ hp₂ X hX1 hX2 hdep
    have hstep_even : ∀ {p : AltPath N}, p.ValidPath G dflt st →
        ∀ Y ∈ p.blossoms, st.lbl (Y.base dflt) = .even →
          (Y = p.first ∧ st.mate (Y.base dflt) = none) ∨
          (∃ B_T B_S w_T w_S, B_T ∈ p.blossoms ∧ B_S ∈ p.blossoms ∧
            st.mate (Y.base dflt) = some (B_T.base dflt) ∧
            st.parentEdge (B_T.base dflt) = some (w_T, w_S) ∧
            w_S ∈ B_S.verts ∧ st.depth (B_S.base dflt) < st.depth (Y.base dflt)) := by
      intro p
      induction p with
      | root R =>
        intro hp Y hY _
        simp only [blossoms, List.mem_singleton] at hY; subst hY
        exact Or.inl ⟨rfl, hp.2.2.1⟩
      | step prev B_T B_E w_T w_S ihp =>
        intro hp Y hY hYev
        simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hY
        rcases hY with hprev | rfl | rfl
        · rcases ihp hp.1 Y hprev hYev with ⟨hYf, hm⟩ | ⟨bt, bs, wt, ws, hbt, hbs, hm, hpe, hws, hd⟩
          · exact Or.inl ⟨hYf, hm⟩
          · exact Or.inr ⟨bt, bs, wt, ws, by simp only [blossoms, List.mem_append, hbt, true_or],
              by simp only [blossoms, List.mem_append, hbs, true_or], hm, hpe, hws, hd⟩
        · rw [hp.2.2.2.1] at hYev; cases hYev
        · exact Or.inr ⟨B_T, prev.last, w_T, w_S, by simp [blossoms],
            by simp only [blossoms, List.mem_append, (last_spec hp.1).1, true_or],
            hp.2.2.2.2.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
            lt_trans hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1⟩
    cases hlbl : st.lbl (X.base dflt) with
    | free =>
      exfalso
      have hno_free : ∀ {p : AltPath N}, p.ValidPath G dflt st →
          ∀ Y ∈ p.blossoms, st.lbl (Y.base dflt) ≠ .free := by
        intro p
        induction p with
        | root R =>
          intro hp Y hY; simp only [blossoms, List.mem_singleton] at hY; subst hY
          rw [hp.2.1]; decide
        | step prev B_T B_E _ _ ihp =>
          intro hp Y hY
          simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with hprev | rfl | rfl
          · exact ihp hp.1 Y hprev
          · rw [hp.2.2.2.1]; decide
          · rw [hp.2.2.2.2.1]; decide
      exact hno_free hp₁ X hX1 hlbl
    | even =>
      rcases hstep_even hp₁ X hX1 hlbl with ⟨hXf1, hm1⟩ |
        ⟨bt1, bs1, wt1, ws1, _, hbs1, hm1, hpe1, hws1, hd1⟩
      · rcases hstep_even hp₂ X hX2 hlbl with ⟨hXf2, _⟩ | ⟨bt2, _, _, _, _, _, hm2, _, _, _⟩
        · exact hXf1.symm.trans hXf2
        · rw [hm1] at hm2; cases hm2
      · rcases hstep_even hp₂ X hX2 hlbl with ⟨_, hm2⟩ |
          ⟨bt2, bs2, wt2, ws2, _, hbs2, hm2, hpe2, hws2, _⟩
        · rw [hm2] at hm1; cases hm1
        · rw [hm1] at hm2
          have hbt_base : bt1.base dflt = bt2.base dflt := Option.some.inj hm2
          rw [← hbt_base, hpe1] at hpe2
          have hws_eq : ws1 = ws2 := congrArg Prod.snd (Option.some.inj hpe2)
          have hbs_eq : bs1 = bs2 := hv.core.eq_of_mem_verts
            (mem_roots_of_mem hp₁ bs1 hbs1) (mem_roots_of_mem hp₂ bs2 hbs2) hws1 (hws_eq ▸ hws2)
          subst hbs_eq
          exact ih (st.depth (bs1.base dflt)) (by omega) hp₁ hp₂ bs1 hbs1 hbs2 le_rfl
    | odd =>
      have hparent_of_odd : ∀ {p : AltPath N}, p.ValidPath G dflt st →
          ∀ Y ∈ p.blossoms, st.lbl (Y.base dflt) = .odd →
            ∃ B_S w_T w_S, B_S ∈ p.blossoms ∧
              st.parentEdge (Y.base dflt) = some (w_T, w_S) ∧
              w_S ∈ B_S.verts ∧ st.depth (B_S.base dflt) < st.depth (Y.base dflt) := by
        intro p
        induction p with
        | root R =>
          intro hp Y hY hodd
          simp only [blossoms, List.mem_singleton] at hY; subst hY
          rw [hp.2.1] at hodd; cases hodd
        | step prev B_T B_E w_T w_S ihp =>
          intro hp Y hY hodd
          simp only [blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with hprev | rfl | rfl
          · obtain ⟨bs, wt, ws, hbs, hpe, hws, hd⟩ := ihp hp.1 Y hprev hodd
            exact ⟨bs, wt, ws, by simp only [blossoms, List.mem_append, hbs, true_or], hpe, hws, hd⟩
          · exact ⟨prev.last, w_T, w_S,
              by simp only [blossoms, List.mem_append, (last_spec hp.1).1, true_or],
              hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.1⟩
          · rw [hp.2.2.2.2.1] at hodd; cases hodd
      obtain ⟨bs1, _, ws1, hbs1, hpe1, hws1, hd1⟩ := hparent_of_odd hp₁ X hX1 hlbl
      obtain ⟨bs2, _, ws2, hbs2, hpe2, hws2, _⟩ := hparent_of_odd hp₂ X hX2 hlbl
      rw [hpe1] at hpe2
      have hws_eq : ws1 = ws2 := congrArg Prod.snd (Option.some.inj hpe2)
      have hbs_eq : bs1 = bs2 := hv.core.eq_of_mem_verts
        (mem_roots_of_mem hp₁ bs1 hbs1) (mem_roots_of_mem hp₂ bs2 hbs2) hws1 (hws_eq ▸ hws2)
      subst hbs_eq
      exact ih (st.depth (bs1.base dflt)) (by omega) hp₁ hp₂ bs1 hbs1 hbs2 le_rfl

/-- Two valid alternating paths ending at different exposed roots are completely vertex-disjoint. -/
theorem disjoint_of_first_ne {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {p₁ p₂ : AltPath N}
    (hp₁ : p₁.ValidPath G dflt st) (hp₂ : p₂.ValidPath G dflt st)
    (hne : p₁.first ≠ p₂.first) :
    Disjoint p₁.pathVerts p₂.pathVerts := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨X1, hX1, huX1⟩ := (mem_pathVerts_iff p₁ u).mp hu1
  obtain ⟨X2, hX2, huX2⟩ := (mem_pathVerts_iff p₂ u).mp hu2
  have hEq := hv.core.eq_of_mem_verts (mem_roots_of_mem hp₁ X1 hX1)
    (mem_roots_of_mem hp₂ X2 hX2) huX1 huX2
  subst hEq
  exact hne (first_eq_of_mem hv (st.depth (X1.base dflt)) hp₁ hp₂ X1 hX1 hX2 le_rfl)

end AltPath

/-! ### Path extraction from any `.even` root -/

/-- Extract the alternating path from an exposed `.even` root down to `B` by recursion on
depth bound `d`. -/
@[expose] def extractAltPathAux {N : ℕ} (dflt : Fin N) (st : BlossomState N) :
    ℕ → BlossomTree N → AltPath N
  | 0, B => .root B
  | d + 1, B =>
    match st.mate (B.base dflt) with
    | none => .root B
    | some b_T =>
      let B_T := rootOf st.roots b_T
      match st.parentEdge (B_T.base dflt) with
      | none => .root B
      | some (w_T, w_S) =>
        let B_S := rootOf st.roots w_S
        .step (extractAltPathAux dflt st d B_S) B_T B w_T w_S

/-- Extract the alternating path from the exposed `.even` root of `B`'s tree down to `B`. -/
@[expose] def extractAltPath {N : ℕ} (dflt : Fin N) (st : BlossomState N) (B : BlossomTree N) :
    AltPath N :=
  extractAltPathAux dflt st (st.depth (B.base dflt)) B

/-- `extractAltPathAux` builds a valid `AltPath` ending at `B` whenever
`st.depth (B.base dflt) ≤ d`. -/
theorem extractAltPathAux_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) :
    ∀ (d : ℕ) (B : BlossomTree N),
      B ∈ st.roots → st.lbl (B.base dflt) = .even → st.depth (B.base dflt) ≤ d →
      (extractAltPathAux dflt st d B).ValidPath G dflt st ∧
      (extractAltPathAux dflt st d B).last = B := by
  intro d
  induction d with
  | zero =>
    intro B hB hev hdep
    unfold extractAltPathAux
    rcases hv.evenSpec B hB hev with ⟨hnone, hd0⟩ | ⟨B_T, _, _, _, hlt⟩
    · exact ⟨⟨hB, hev, hnone, hd0⟩, rfl⟩
    · omega
  | succ d ih =>
    intro B hB hev hdep
    unfold extractAltPathAux
    rcases hv.evenSpec B hB hev with ⟨hnone, hd0⟩ | ⟨B_T, hBT, hBT_odd, hmat, hlt1⟩
    · rw [hnone]; exact ⟨⟨hB, hev, hnone, hd0⟩, rfl⟩
    · rw [hmat]
      dsimp only
      have hrootT : rootOf st.roots (B_T.base dflt) = B_T :=
        hv.core.rootOf_eq hBT (BlossomTree.base_mem_verts (hv.core.rootsValid B_T hBT))
      rw [hrootT]
      obtain ⟨_, B_S, w_T, w_S, hBS, hBS_ev, hpe, hwT, hwS, htight, hlt2⟩ :=
        hv.oddSpec B_T hBT hBT_odd
      rw [hpe]
      dsimp only
      have hrootS : rootOf st.roots w_S = B_S := hv.core.rootOf_eq hBS hwS
      rw [hrootS]
      obtain ⟨hprev_val, hprev_last⟩ := ih B_S hBS hBS_ev (by omega)
      refine ⟨⟨hprev_val, hBT, hB, hBT_odd, hev, by rw [hprev_last]; exact hlt2, hlt1,
        hpe, hwT, by rw [hprev_last]; exact hwS, htight, hmat⟩, rfl⟩

/-- `extractAltPath` returns a valid `AltPath` ending at `B`. -/
theorem extractAltPath_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {B : BlossomTree N} (hB : B ∈ st.roots)
    (hev : st.lbl (B.base dflt) = .even) :
    (extractAltPath dflt st B).ValidPath G dflt st ∧
    (extractAltPath dflt st B).last = B :=
  extractAltPathAux_spec hv (st.depth (B.base dflt)) B hB hev le_rfl

/-! ### LCA splitting for same-tree alternating paths -/

/-- One arm step `(B_T, B_E, w_T, w_S)` walking down from an `.even` ancestor to a child `.even`
blossom via tight unmatched edge `(w_S, w_T)` and matched edge `(B_T.base, B_E.base)`. -/
abbrev ArmStep (N : ℕ) := BlossomTree N × BlossomTree N × Fin N × Fin N

/-- Blossoms appearing in an arm list. -/
@[expose] def armBlossoms {N : ℕ} : List (ArmStep N) → List (BlossomTree N)
  | [] => []
  | (B_T, B_E, _, _) :: rest => B_T :: B_E :: armBlossoms rest

/-- Blossoms of an empty arm. -/
@[simp] theorem armBlossoms_nil {N : ℕ} :
    armBlossoms ([] : List (ArmStep N)) = [] := rfl

/-- Blossoms of a non-empty arm. -/
@[simp] theorem armBlossoms_cons {N : ℕ} (B_T B_E : BlossomTree N) (w_T w_S : Fin N)
    (rest : List (ArmStep N)) :
    armBlossoms ((B_T, B_E, w_T, w_S) :: rest) = B_T :: B_E :: armBlossoms rest := rfl

/-- Structural validity of an arm starting at an `.even` blossom `start` and ending at `target`. -/
@[expose] def ValidArm {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) (st : BlossomState N) :
    BlossomTree N → List (ArmStep N) → BlossomTree N → Prop
  | start, [], target => start = target
  | start, (B_T, B_E, w_T, w_S) :: rest, target =>
    B_T ∈ st.roots ∧ B_E ∈ st.roots ∧
    st.lbl (B_T.base dflt) = .odd ∧ st.lbl (B_E.base dflt) = .even ∧
    st.depth (start.base dflt) < st.depth (B_T.base dflt) ∧
    st.depth (B_T.base dflt) < st.depth (B_E.base dflt) ∧
    w_T ∈ B_T.verts ∧ w_S ∈ start.verts ∧
    G.w w_T w_S = edgeDual st.y (BlossomTree.forestOddDuals st.roots) w_T w_S ∧
    st.mate (B_E.base dflt) = some (B_T.base dflt) ∧
    ValidArm G dflt st B_E rest target

/-- An empty arm is valid iff `start = target`. -/
@[simp] theorem validArm_nil_iff {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} {start target : BlossomTree N} :
    ValidArm G dflt st start [] target ↔ start = target := Iff.rfl

/-- Characterization of `ValidArm` on a non-empty arm. -/
theorem validArm_cons_iff {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    {start target B_T B_E : BlossomTree N} {w_T w_S : Fin N} {rest : List (ArmStep N)} :
    ValidArm G dflt st start ((B_T, B_E, w_T, w_S) :: rest) target ↔
      B_T ∈ st.roots ∧ B_E ∈ st.roots ∧
      st.lbl (B_T.base dflt) = .odd ∧ st.lbl (B_E.base dflt) = .even ∧
      st.depth (start.base dflt) < st.depth (B_T.base dflt) ∧
      st.depth (B_T.base dflt) < st.depth (B_E.base dflt) ∧
      w_T ∈ B_T.verts ∧ w_S ∈ start.verts ∧
      G.w w_T w_S = edgeDual st.y (BlossomTree.forestOddDuals st.roots) w_T w_S ∧
      st.mate (B_E.base dflt) = some (B_T.base dflt) ∧
      ValidArm G dflt st B_E rest target := Iff.rfl

/-- Depth-guided LCA splitter for two same-tree `AltPath`s, returning `(L, arm₁, arm₂)` where
`arm₁` descends from `L` to `p₁.last` and `arm₂` descends from `L` to `p₂.last`. -/
@[expose] def lcaSplitAux {N : ℕ} (dflt : Fin N) (st : BlossomState N) :
    AltPath N → AltPath N → List (ArmStep N) → List (ArmStep N) →
      BlossomTree N × List (ArmStep N) × List (ArmStep N)
  | p₁, p₂, arm₁, arm₂ =>
    if p₁.last.base dflt = p₂.last.base dflt then
      (p₁.last, arm₁, arm₂)
    else if st.depth (p₁.last.base dflt) > st.depth (p₂.last.base dflt) then
      match p₁ with
      | .root R => (R, arm₁, arm₂)
      | .step prev₁ B_T₁ B_E₁ w_T₁ w_S₁ =>
        lcaSplitAux dflt st prev₁ p₂ ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁) arm₂
    else if st.depth (p₂.last.base dflt) > st.depth (p₁.last.base dflt) then
      match p₂ with
      | .root R => (R, arm₁, arm₂)
      | .step prev₂ B_T₂ B_E₂ w_T₂ w_S₂ =>
        lcaSplitAux dflt st p₁ prev₂ arm₁ ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂)
    else
      match p₁, p₂ with
      | .step prev₁ B_T₁ B_E₁ w_T₁ w_S₁, .step prev₂ B_T₂ B_E₂ w_T₂ w_S₂ =>
        lcaSplitAux dflt st prev₁ prev₂
          ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁) ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂)
      | _, _ => (p₁.last, arm₁, arm₂)
termination_by p₁ p₂ _ _ => p₁.stepLen + p₂.stepLen
decreasing_by
  · simp [AltPath.stepLen]
  · simp [AltPath.stepLen]
  · simp [AltPath.stepLen]; omega

/-- Compute the LCA and disjoint descending arms of two same-tree alternating paths. -/
@[expose] def lcaSplit {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (p₁ p₂ : AltPath N) : BlossomTree N × List (ArmStep N) × List (ArmStep N) :=
  lcaSplitAux dflt st p₁ p₂ [] []

/-- Every blossom in a valid arm has depth strictly greater than the starting blossom. -/
theorem depth_gt_of_mem_armBlossoms {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} :
    ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
      ValidArm G dflt st start arm target →
      ∀ X ∈ armBlossoms arm, st.depth (start.base dflt) < st.depth (X.base dflt)
  | _, _, [], _, _, h => by cases h
  | start, target, (B_T, B_E, _, _) :: rest, harm, X, hX => by
    simp only [armBlossoms, List.mem_cons] at hX
    rcases hX with rfl | rfl | hr
    · exact harm.2.2.2.2.1
    · exact lt_trans harm.2.2.2.2.1 harm.2.2.2.2.2.1
    · exact lt_trans (lt_trans harm.2.2.2.2.1 harm.2.2.2.2.2.1)
        (depth_gt_of_mem_armBlossoms harm.2.2.2.2.2.2.2.2.2.2 X hr)

/-- Every blossom in a valid arm has distinct elements (`Nodup`) by strictly increasing depth. -/
theorem nodup_armBlossoms {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} :
    ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
      ValidArm G dflt st start arm target → (armBlossoms arm).Nodup
  | _, _, [], _ => List.nodup_nil
  | start, target, (B_T, B_E, _, _) :: rest, harm => by
    simp only [armBlossoms, List.nodup_cons, List.mem_cons, not_or]
    have hgt := depth_gt_of_mem_armBlossoms harm.2.2.2.2.2.2.2.2.2.2
    have h1 := harm.2.2.2.2.2.1
    refine ⟨⟨fun hEq => by subst hEq; omega, fun hmem => by have := hgt B_T hmem; omega⟩,
      fun hmem => by have := hgt B_E hmem; omega,
      nodup_armBlossoms harm.2.2.2.2.2.2.2.2.2.2⟩

/-- Every blossom in a valid arm lies in `st.roots`. -/
theorem mem_roots_of_mem_armBlossoms {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} :
    ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
      ValidArm G dflt st start arm target → ∀ X ∈ armBlossoms arm, X ∈ st.roots
  | _, _, [], _, _, h => by cases h
  | _, _, (B_T, B_E, _, _) :: rest, harm, X, hX => by
    simp only [armBlossoms, List.mem_cons] at hX
    rcases hX with rfl | rfl | hr
    · exact harm.1
    · exact harm.2.1
    · exact mem_roots_of_mem_armBlossoms harm.2.2.2.2.2.2.2.2.2.2 X hr

/-- Correctness of `lcaSplitAux` maintaining cross-disjointness invariants. -/
private theorem lcaSplitAux_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) :
    ∀ (k : ℕ) (p₁ p₂ : AltPath N) (arm₁ arm₂ : List (ArmStep N)) (t₁ t₂ : BlossomTree N),
      p₁.stepLen + p₂.stepLen ≤ k →
      p₁.ValidPath G dflt st → p₂.ValidPath G dflt st → p₁.first = p₂.first →
      ValidArm G dflt st p₁.last arm₁ t₁ → ValidArm G dflt st p₂.last arm₂ t₂ →
      (∀ X ∈ armBlossoms arm₁, X ∉ p₂.blossoms) →
      (∀ Y ∈ armBlossoms arm₂, Y ∉ p₁.blossoms) →
      (∀ X ∈ armBlossoms arm₁, X ∉ armBlossoms arm₂) →
      let (L, a₁, a₂) := lcaSplitAux dflt st p₁ p₂ arm₁ arm₂
      L ∈ st.roots ∧ st.lbl (L.base dflt) = .even ∧
      ValidArm G dflt st L a₁ t₁ ∧ ValidArm G dflt st L a₂ t₂ ∧
      (∀ X ∈ armBlossoms a₁, X ≠ L) ∧ (∀ Y ∈ armBlossoms a₂, Y ≠ L) ∧
      (∀ X ∈ armBlossoms a₁, X ∉ armBlossoms a₂) := by
  intro k
  induction k with
  | zero =>
    intro p₁ p₂ arm₁ arm₂ t₁ t₂ hlen hp₁ hp₂ hfirst ha₁ ha₂ h1p2 h2p1 h12
    cases p₁ with
    | step _ _ _ _ _ => simp [AltPath.stepLen] at hlen
    | root R₁ =>
      cases p₂ with
      | step _ _ _ _ _ => simp [AltPath.stepLen] at hlen
      | root R₂ =>
        have hReq : R₁ = R₂ := hfirst
        subst hReq
        unfold lcaSplitAux
        simp only [AltPath.last, ite_true]
        exact ⟨hp₁.1, hp₁.2.1, ha₁, ha₂,
          fun X hX hEq => by
            have := depth_gt_of_mem_armBlossoms ha₁ X hX
            dsimp only [AltPath.last] at this; subst hEq; omega,
          fun Y hY hEq => by
            have := depth_gt_of_mem_armBlossoms ha₂ Y hY
            dsimp only [AltPath.last] at this; subst hEq; omega,
          h12⟩
  | succ k ih =>
    intro p₁ p₂ arm₁ arm₂ t₁ t₂ hlen hp₁ hp₂ hfirst ha₁ ha₂ h1p2 h2p1 h12
    unfold lcaSplitAux
    by_cases hbase : p₁.last.base dflt = p₂.last.base dflt
    · rw [ite_eq_left hbase]
      have hlast_eq : p₁.last = p₂.last :=
        hv.core.eq_of_base_eq (AltPath.last_spec hp₁).2.1 (AltPath.last_spec hp₂).2.1 hbase
      exact ⟨(AltPath.last_spec hp₁).2.1, (AltPath.last_spec hp₁).2.2, ha₁,
        hlast_eq ▸ ha₂,
        fun X hX hEq => by have := depth_gt_of_mem_armBlossoms ha₁ X hX; subst hEq; omega,
        fun Y hY hEq => by
          have := depth_gt_of_mem_armBlossoms (hlast_eq ▸ ha₂) Y hY; subst hEq; omega,
        h12⟩
    · rw [ite_eq_right hbase]
      have hlast_ne : p₁.last ≠ p₂.last := fun h => hbase (by rw [h])
      by_cases hgt1 : st.depth (p₁.last.base dflt) > st.depth (p₂.last.base dflt)
      · rw [ite_eq_left hgt1]
        cases p₁ with
        | root R₁ =>
          have hd0 := hp₁.2.2.2
          dsimp only [AltPath.last] at hgt1; omega
        | step prev₁ B_T₁ B_E₁ w_T₁ w_S₁ =>
          dsimp only [AltPath.last] at hgt1 ha₁ ⊢
          have hE1_np2 : B_E₁ ∉ p₂.blossoms := fun hmem => by
            have h1 := AltPath.depth_le_last hp₂ B_E₁ hmem
            have h2 : st.depth (p₂.last.base dflt) < st.depth (B_E₁.base dflt) := hgt1
            omega
          have hT1_np2 : B_T₁ ∉ p₂.blossoms := fun hmem =>
            hE1_np2 (AltPath.even_child_mem_of_odd_mem hv hp₂ B_T₁ hmem hp₁.2.2.2.1
              B_E₁ hp₁.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2)
          have hE1_na2 : B_E₁ ∉ armBlossoms arm₂ := fun hmem =>
            h2p1 B_E₁ hmem (by simp [AltPath.blossoms])
          have hT1_na2 : B_T₁ ∉ armBlossoms arm₂ := fun hmem =>
            h2p1 B_T₁ hmem (by simp [AltPath.blossoms])
          have ha₁' : ValidArm G dflt st prev₁.last ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁) t₁ :=
            ⟨hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1, hp₁.2.2.2.2.1, hp₁.2.2.2.2.2.1,
              hp₁.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.2.1,
              hp₁.2.2.2.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.2.2.2, ha₁⟩
          exact ih prev₁ p₂ ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁) arm₂ t₁ t₂
            (by simp [AltPath.stepLen] at hlen ⊢; omega)
            hp₁.1 hp₂ hfirst ha₁' ha₂
            (fun X hX => by
              simp only [armBlossoms, List.mem_cons] at hX
              rcases hX with rfl | rfl | hr
              · exact hT1_np2
              · exact hE1_np2
              · exact h1p2 X hr)
            (fun Y hY hmem => h2p1 Y hY (by simp [AltPath.blossoms, hmem]))
            (fun X hX => by
              simp only [armBlossoms, List.mem_cons] at hX
              rcases hX with rfl | rfl | hr
              · exact hT1_na2
              · exact hE1_na2
              · exact h12 X hr)
      · rw [ite_eq_right hgt1]
        by_cases hgt2 : st.depth (p₂.last.base dflt) > st.depth (p₁.last.base dflt)
        · rw [ite_eq_left hgt2]
          cases p₂ with
          | root R₂ =>
            have hd0 := hp₂.2.2.2
            dsimp only [AltPath.last] at hgt2; omega
          | step prev₂ B_T₂ B_E₂ w_T₂ w_S₂ =>
            dsimp only [AltPath.last] at hgt2 ha₂ ⊢
            have hE2_np1 : B_E₂ ∉ p₁.blossoms := fun hmem => by
              have h1 := AltPath.depth_le_last hp₁ B_E₂ hmem
              have h2 : st.depth (p₁.last.base dflt) < st.depth (B_E₂.base dflt) := hgt2
              omega
            have hT2_np1 : B_T₂ ∉ p₁.blossoms := fun hmem =>
              hE2_np1 (AltPath.even_child_mem_of_odd_mem hv hp₁ B_T₂ hmem hp₂.2.2.2.1
                B_E₂ hp₂.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2)
            have hE2_na1 : B_E₂ ∉ armBlossoms arm₁ := fun hmem =>
              h1p2 B_E₂ hmem (by simp [AltPath.blossoms])
            have hT2_na1 : B_T₂ ∉ armBlossoms arm₁ := fun hmem =>
              h1p2 B_T₂ hmem (by simp [AltPath.blossoms])
            have ha₂' : ValidArm G dflt st prev₂.last ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂) t₂ :=
              ⟨hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.1, hp₂.2.2.2.2.1, hp₂.2.2.2.2.2.1,
                hp₂.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.2.1,
                hp₂.2.2.2.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.2.2.2, ha₂⟩
            exact ih p₁ prev₂ arm₁ ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂) t₁ t₂
              (by simp [AltPath.stepLen] at hlen ⊢; omega)
              hp₁ hp₂.1 hfirst ha₁ ha₂'
              (fun X hX hmem => h1p2 X hX (by simp [AltPath.blossoms, hmem]))
              (fun Y hY => by
                simp only [armBlossoms, List.mem_cons] at hY
                rcases hY with rfl | rfl | hr
                · exact hT2_np1
                · exact hE2_np1
                · exact h2p1 Y hr)
              (fun X hX hmem => by
                simp only [armBlossoms, List.mem_cons] at hmem
                rcases hmem with rfl | rfl | hr
                · exact hT2_na1 hX
                · exact hE2_na1 hX
                · exact h12 X hX hr)
        · rw [ite_eq_right hgt2]
          have hdep_eq : st.depth (p₁.last.base dflt) = st.depth (p₂.last.base dflt) := by omega
          cases p₁ with
          | root R₁ =>
            cases p₂ with
            | root R₂ => exact absurd hfirst hlast_ne
            | step prev₂ B_T₂ B_E₂ _ _ =>
              have h0 := hp₁.2.2.2
              have hpos := lt_trans hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.1
              dsimp only [AltPath.last] at hdep_eq; omega
          | step prev₁ B_T₁ B_E₁ w_T₁ w_S₁ =>
            cases p₂ with
            | root R₂ =>
              have h0 := hp₂.2.2.2
              have hpos := lt_trans hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.1
              dsimp only [AltPath.last] at hdep_eq; omega
            | step prev₂ B_T₂ B_E₂ w_T₂ w_S₂ =>
              dsimp only [AltPath.last] at hdep_eq hlast_ne ha₁ ha₂ ⊢
              have hT_ne : B_T₁ ≠ B_T₂ := fun hEq => by
                have h1 := (hv.core.matching _ _ hp₁.2.2.2.2.2.2.2.2.2.2.2).2
                have h2 := (hv.core.matching _ _ hp₂.2.2.2.2.2.2.2.2.2.2.2).2
                rw [hEq] at h1
                rw [h1] at h2
                exact hlast_ne (hv.core.eq_of_base_eq hp₁.2.2.1 hp₂.2.2.1 (Option.some.inj h2))
              have hE1_np2 : B_E₁ ∉ prev₂.blossoms := fun hmem => by
                have h1 := AltPath.depth_le_last hp₂.1 B_E₁ hmem
                have h2 := lt_trans hp₂.2.2.2.2.2.1 hp₂.2.2.2.2.2.2.1; omega
              have hT1_np2 : B_T₁ ∉ prev₂.blossoms := fun hmem =>
                hE1_np2 (AltPath.even_child_mem_of_odd_mem hv hp₂.1 B_T₁ hmem hp₁.2.2.2.1
                  B_E₁ hp₁.2.2.1 hp₁.2.2.2.2.2.2.2.2.2.2.2)
              have hE2_np1 : B_E₂ ∉ prev₁.blossoms := fun hmem => by
                have h1 := AltPath.depth_le_last hp₁.1 B_E₂ hmem
                have h2 := lt_trans hp₁.2.2.2.2.2.1 hp₁.2.2.2.2.2.2.1; omega
              have hT2_np1 : B_T₂ ∉ prev₁.blossoms := fun hmem =>
                hE2_np1 (AltPath.even_child_mem_of_odd_mem hv hp₁.1 B_T₂ hmem hp₂.2.2.2.1
                  B_E₂ hp₂.2.2.1 hp₂.2.2.2.2.2.2.2.2.2.2.2)
              have hT1_ne_E2 : B_T₁ ≠ B_E₂ := fun hEq => by
                have h1 := hp₁.2.2.2.1; rw [hEq, hp₂.2.2.2.2.1] at h1; cases h1
              have hE1_ne_T2 : B_E₁ ≠ B_T₂ := fun hEq => by
                have h1 := hp₁.2.2.2.2.1; rw [hEq, hp₂.2.2.2.1] at h1; cases h1
              have ha₁' : ValidArm G dflt st prev₁.last ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁) t₁ :=
                ⟨hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1, hp₁.2.2.2.2.1, hp₁.2.2.2.2.2.1,
                  hp₁.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.2.1,
                  hp₁.2.2.2.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.2.2.2, ha₁⟩
              have ha₂' : ValidArm G dflt st prev₂.last ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂) t₂ :=
                ⟨hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.1, hp₂.2.2.2.2.1, hp₂.2.2.2.2.2.1,
                  hp₂.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.2.1,
                  hp₂.2.2.2.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.2.2.2.2, ha₂⟩
              exact ih prev₁ prev₂ ((B_T₁, B_E₁, w_T₁, w_S₁) :: arm₁)
                ((B_T₂, B_E₂, w_T₂, w_S₂) :: arm₂) t₁ t₂
                (by simp [AltPath.stepLen] at hlen ⊢; omega)
                hp₁.1 hp₂.1 hfirst ha₁' ha₂'
                (fun X hX => by
                  simp only [armBlossoms, List.mem_cons] at hX
                  rcases hX with rfl | rfl | hr
                  · exact hT1_np2
                  · exact hE1_np2
                  · exact fun hm => h1p2 X hr (by simp [AltPath.blossoms, hm]))
                (fun Y hY => by
                  simp only [armBlossoms, List.mem_cons] at hY
                  rcases hY with rfl | rfl | hr
                  · exact hT2_np1
                  · exact hE2_np1
                  · exact fun hm => h2p1 Y hr (by simp [AltPath.blossoms, hm]))
                (fun X hX hmem => by
                  simp only [armBlossoms, List.mem_cons] at hX hmem
                  rcases hX with hX1 | hX1 | hr1 <;> rcases hmem with hX2 | hX2 | hr2
                  · exact hT_ne (hX1.symm.trans hX2)
                  · exact hT1_ne_E2 (hX1.symm.trans hX2)
                  · exact h2p1 B_T₁ (hX1 ▸ hr2) (by simp [AltPath.blossoms])
                  · exact hE1_ne_T2 (hX1.symm.trans hX2)
                  · exact hlast_ne (hX1.symm.trans hX2)
                  · exact h2p1 B_E₁ (hX1 ▸ hr2) (by simp [AltPath.blossoms])
                  · exact h1p2 B_T₂ (hX2 ▸ hr1) (by simp [AltPath.blossoms])
                  · exact h1p2 B_E₂ (hX2 ▸ hr1) (by simp [AltPath.blossoms])
                  · exact h12 X hr1 hr2)

/-- Full specification of `lcaSplit`: given two valid same-tree alternating paths ending at
distinct `.even` blossoms, `lcaSplit` returns their `.even` LCA `L` and two disjoint descending
arms `a₁, a₂` with at least one arm nonempty. -/
theorem lcaSplit_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {p₁ p₂ : AltPath N}
    (hp₁ : p₁.ValidPath G dflt st) (hp₂ : p₂.ValidPath G dflt st)
    (hfirst : p₁.first = p₂.first) (hne : p₁.last ≠ p₂.last) :
    let (L, a₁, a₂) := lcaSplit dflt st p₁ p₂
    L ∈ st.roots ∧ st.lbl (L.base dflt) = .even ∧
    ValidArm G dflt st L a₁ p₁.last ∧ ValidArm G dflt st L a₂ p₂.last ∧
    (∀ X ∈ armBlossoms a₁, X ≠ L) ∧ (∀ Y ∈ armBlossoms a₂, Y ≠ L) ∧
    (∀ X ∈ armBlossoms a₁, X ∉ armBlossoms a₂) ∧
    (a₁ ≠ [] ∨ a₂ ≠ []) := by
  have hspec := lcaSplitAux_spec hv (p₁.stepLen + p₂.stepLen) p₁ p₂ [] [] p₁.last p₂.last
    le_rfl hp₁ hp₂ hfirst rfl rfl (by simp [armBlossoms]) (by simp [armBlossoms])
    (by simp [armBlossoms])
  rcases hspec with ⟨hL, hLev, ha1, ha2, hne1, hne2, hdisj⟩
  refine ⟨hL, hLev, ha1, ha2, hne1, hne2, hdisj, ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  rw [h1] at ha1; rw [h2] at ha2
  exact hne (ha1.symm.trans ha2)

/-! ### Unified alternating-path flipper `flipAltPath` -/

/-- Flip the matching along an `AltPath` from its exposed root down to `p.last`, rotating each
blossom on the path so that target vertex `u ∈ p.last.verts` becomes the unique unmatched vertex
in `p.pathVerts`. -/
@[expose] def flipAltPath {N : ℕ} (dflt : Fin N) (N_ht : ℕ) :
    AltPath N → List (BlossomTree N) → (Fin N → Option (Fin N)) → Fin N →
      List (BlossomTree N) × (Fin N → Option (Fin N))
  | .root R, roots, mate, u =>
    let (R', mate') := BlossomTree.rotateAux dflt N_ht R mate u
    (replaceRoot dflt R R' roots, mate')
  | .step prev B_T B_E w_T w_S, roots, mate, u =>
    let (roots1, mate1) := flipAltPath dflt N_ht prev roots mate w_S
    let mate2 := unlinkPair mate1 (B_E.base dflt) (B_T.base dflt)
    let (B_T', mate3) := BlossomTree.rotateAux dflt N_ht B_T mate2 w_T
    let mate4 := linkPair mate3 w_T w_S
    let (B_E', mate5) := BlossomTree.rotateAux dflt N_ht B_E mate4 u
    (replaceRoot dflt B_E B_E' (replaceRoot dflt B_T B_T' roots1), mate5)

/-- Helper: `Matches` is preserved when only a tree's own unmatched base gains an external match. -/
theorem matches_of_link_base {N : ℕ} {dflt : Fin N} :
    ∀ {T : BlossomTree N} {mb ma : Fin N → Option (Fin N)},
      T.Valid → T.Matches mb dflt → IsMatching mb → mb (T.base dflt) = none →
      (∀ x ∈ T.verts, x ≠ T.base dflt → ma x = mb x) → T.Matches ma dflt := by
  intro T
  induction T using BlossomTree.ind with
  | hleaf _ => intro _ _ _ _ _ _ _; exact BlossomTree.matches_leaf _ _ _
  | hnode tcs tes tz tih =>
    intro mb ma htv htm hmb hfree hteq
    rw [BlossomTree.valid_node_iff] at htv
    rw [BlossomTree.matches_node_iff] at htm ⊢
    refine ⟨fun tc htc => ?_, fun i hi he hodd => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htc
      by_cases hj0 : j = 0
      · cases tcs with
        | nil => simp at hj
        | cons tc0 tre =>
          simp only [hj0, List.getElem_cons_zero] at htc ⊢
          exact tih tc0 List.mem_cons_self (htv.2.2.2.2.1 tc0 List.mem_cons_self)
            (htm.1 tc0 List.mem_cons_self) hmb hfree
            (fun x hx hne => hteq x ((BlossomTree.mem_verts_node_iff _ _ _ x).mpr
              ⟨tc0, List.mem_cons_self, hx⟩) hne)
      · refine BlossomTree.matches_congr (htv.2.2.2.2.1 _ htc) (fun x hx => ?_) (htm.1 _ htc)
        have hne : x ≠ (BlossomTree.node tcs tes tz).base dflt := by
          intro hEq
          cases tcs with
          | nil => simp at hj
          | cons tc0 tre =>
            rw [BlossomTree.base_node_cons] at hEq
            have h0 := hEq ▸ BlossomTree.base_mem_verts (htv.2.2.2.2.1 tc0 List.mem_cons_self)
            exact Finset.disjoint_left.mp (htv.2.2.2.2.2.1 0 j (by simp) hj (by omega)) h0 hx
        exact (hteq x ((BlossomTree.mem_verts_node_iff tcs tes tz x).mpr ⟨tcs[j]'hj, htc, hx⟩)
          hne).symm
    · obtain ⟨ha, hb, hme⟩ := htm.2 i hi he hodd
      refine ⟨ha, hb, ?_⟩
      have ha_in : (tes[i]'he).1 ∈ (BlossomTree.node tcs tes tz).verts :=
        (BlossomTree.mem_verts_node_iff tcs tes tz _).mpr
          ⟨tcs[i]'hi, List.getElem_mem _, (htv.2.2.2.2.2.2 i hi he).1⟩
      have hne : (tes[i]'he).1 ≠ (BlossomTree.node tcs tes tz).base dflt := fun hEq => by
        rw [hEq, hfree] at hme; cases hme
      rw [hteq _ ha_in hne]; exact hme

/-- Full specification of `flipAltPath`: given a valid `AltPath` in `st` and any `CoreValid`
snapshot `(roots, mate)` that still contains all blossoms of `p` unchanged with `mate` matching
`st.mate` on `p.pathVerts`, flipping along `p` to `u ∈ p.last.verts` preserves `CoreValid`,
leaves all blossoms and matchings outside `p.pathVerts` untouched, and makes `u` the unique
unmatched vertex in `p.pathVerts`. -/
theorem flipAltPath_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N} :
    ∀ (p : AltPath N) (roots : List (BlossomTree N)) (mate : Fin N → Option (Fin N)) (u : Fin N),
      p.ValidPath G dflt st →
      CoreValid G dflt mate st.y roots →
      (BlossomTree.forestOddDuals roots).Perm (BlossomTree.forestOddDuals st.roots) →
      (∀ X ∈ p.blossoms, X ∈ roots) →
      (∀ x ∈ p.pathVerts, mate x = st.mate x) →
      u ∈ p.last.verts →
      let (roots', mate') := flipAltPath dflt N p roots mate u
      CoreValid G dflt mate' st.y roots' ∧
      (BlossomTree.forestOddDuals roots').Perm (BlossomTree.forestOddDuals roots) ∧
      (∀ B ∈ roots, B ∉ p.blossoms → B ∈ roots') ∧
      (∀ x ∉ p.pathVerts, mate' x = mate x) ∧
      (∀ x ∈ p.pathVerts, mate' x = none ↔ x = u) ∧
      (∃ B_end ∈ roots', B_end.verts = p.last.verts ∧ B_end.base dflt = u) := by
  intro p
  induction p with
  | root R =>
    intro roots mate u hp hc hperm_st hsub hmate_eq hu
    unfold flipAltPath; dsimp only
    have hR_in : R ∈ roots := hsub R (by simp [AltPath.blossoms])
    have hR_ht : R.height ≤ N := le_of_lt (hc.height_lt_N hR_in)
    have hR_free : mate (R.base dflt) = none := by
      rw [hmate_eq _ (by
        rw [AltPath.mem_pathVerts_iff]
        exact ⟨R, by simp [AltPath.blossoms],
          BlossomTree.base_mem_verts (hc.rootsValid R hR_in)⟩)]
      exact hp.2.2.1
    set r := BlossomTree.rotateAux dflt N R mate u
    obtain ⟨hrv, hrb, _, hrd, hrval, hrmat, hrt, hrm, hru_free, hrout, hrtight⟩ :=
      BlossomTree.rotateAux_spec N R mate u hR_ht (hc.rootsValid R hR_in)
        (hc.rootsMatches R hR_in) (hc.rootsTight R hR_in) hc.matching hR_free hu
    have hother_mat : ∀ B ∈ roots, B ≠ R → B.Matches r.2 dflt := fun B hB hne =>
      BlossomTree.matches_congr (hc.rootsValid B hB) (fun x hx =>
        (hrout x (Finset.disjoint_right.mp (hc.disjoint_of_ne hR_in hB hne.symm) hx)).symm)
        (hc.rootsMatches B hB)
    have hmtight : ∀ a b, r.2 a = some b →
        G.w a b = edgeDual st.y (BlossomTree.forestOddDuals roots) a b := by
      intro a b hab
      rcases hrtight a b hab with hprev | ht
      · exact hc.matchedTight a b hprev
      · exact ht
    obtain ⟨hc', hperm'⟩ := coreValid_replaceRoot hc hR_in hrv hrd hrval hrmat hrt hrm
      hother_mat hmtight
    have huniq : ∀ B ∈ roots, B.base dflt = R.base dflt → B = R :=
      fun B hB hb => hc.eq_of_base_eq hB hR_in hb
    have hrep := replaceRoot_spec (newB := r.1) hR_in huniq hc.roots_nodup
    refine ⟨hc', hperm', fun B hB hnot => hrep.2.2.1 B hB (fun h => hnot (by
        simp [AltPath.blossoms, h])),
      fun x hx => hrout x (by simpa [AltPath.pathVerts] using hx),
      fun x hx => ?_, ⟨r.1, hrep.2.1, hrv, hrb⟩⟩
    constructor
    · intro hnone
      have hx' : x ∈ r.1.verts := hrv.symm ▸ (by simpa [AltPath.pathVerts] using hx)
      have := hc'.eq_base_of_mate_none hrep.2.1 hx' hnone
      rw [hrb] at this; exact this
    · rintro rfl; exact hru_free
  | step prev B_T B_E w_T w_S ih =>
    intro roots mate u hp hc hperm_st hsub hmate_eq hu
    unfold flipAltPath; dsimp only
    have hBT_in : B_T ∈ roots := hsub B_T (by simp [AltPath.blossoms])
    have hBE_in : B_E ∈ roots := hsub B_E (by simp [AltPath.blossoms])
    have hBT_nprev : B_T ∉ prev.blossoms := fun hmem => by
      have := AltPath.depth_le_last hp.1 B_T hmem; have := hp.2.2.2.2.2.1; omega
    have hBE_nprev : B_E ∉ prev.blossoms := fun hmem => by
      have := AltPath.depth_le_last hp.1 B_E hmem
      have := lt_trans hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1; omega
    have hBT_ne_BE : B_T ≠ B_E := fun hEq => by
      subst hEq; have := hp.2.2.2.2.2.2.1; omega
    have hdisj_T_prev : Disjoint B_T.verts prev.pathVerts := by
      rw [Finset.disjoint_left]
      intro x hxT hxp
      obtain ⟨X, hX, hxX⟩ := (AltPath.mem_pathVerts_iff prev x).mp hxp
      have hEq := hc.eq_of_mem_verts hBT_in (hsub X (by simp [AltPath.blossoms, hX])) hxT hxX
      exact hBT_nprev (hEq ▸ hX)
    have hdisj_E_prev : Disjoint B_E.verts prev.pathVerts := by
      rw [Finset.disjoint_left]
      intro x hxE hxp
      obtain ⟨X, hX, hxX⟩ := (AltPath.mem_pathVerts_iff prev x).mp hxp
      have hEq := hc.eq_of_mem_verts hBE_in (hsub X (by simp [AltPath.blossoms, hX])) hxE hxX
      exact hBE_nprev (hEq ▸ hX)
    have hdisj_TE : Disjoint B_T.verts B_E.verts := hc.disjoint_of_ne hBT_in hBE_in hBT_ne_BE
    -- Step 1: flip `prev` to `w_S`.
    set res1 := flipAltPath dflt N prev roots mate w_S
    obtain ⟨hc1, hperm1, hkeep1, hout1, huniq1, B_S', hBS'_in, hBS'_v, hBS'_b⟩ :=
      ih roots mate w_S hp.1 hc hperm_st
        (fun X hX => hsub X (by simp [AltPath.blossoms, hX]))
        (fun x hx => hmate_eq x (by simp [AltPath.pathVerts, hx]))
        hp.2.2.2.2.2.2.2.2.2.1
    have hBT_in1 : B_T ∈ res1.1 := hkeep1 B_T hBT_in hBT_nprev
    have hBE_in1 : B_E ∈ res1.1 := hkeep1 B_E hBE_in hBE_nprev
    have hBT_base_in : B_T.base dflt ∈ B_T.verts :=
      BlossomTree.base_mem_verts (hc1.rootsValid B_T hBT_in1)
    have hBE_base_in : B_E.base dflt ∈ B_E.verts :=
      BlossomTree.base_mem_verts (hc1.rootsValid B_E hBE_in1)
    have hm1_ET : res1.2 (B_E.base dflt) = some (B_T.base dflt) := by
      rw [hout1 _ (Finset.disjoint_left.mp hdisj_E_prev hBE_base_in),
        hmate_eq _ (by simp [AltPath.pathVerts, hBE_base_in])]
      exact hp.2.2.2.2.2.2.2.2.2.2.2
    -- Step 2: unlink `(B_E.base, B_T.base)`.
    set m2 := unlinkPair res1.2 (B_E.base dflt) (B_T.base dflt)
    have hm2 : IsMatching m2 := isMatching_unlinkPair hc1.matching hm1_ET
    have hm2_T_base : m2 (B_T.base dflt) = none := unlinkPair_right _ _ _
    have hm2_E_base : m2 (B_E.base dflt) = none := unlinkPair_left _ _ _
    have hm2_out_ET : ∀ x, x ≠ B_E.base dflt → x ≠ B_T.base dflt → m2 x = res1.2 x :=
      fun _ h1 h2 => unlinkPair_of_ne _ h1 h2
    have hmat_unlink : ∀ {B : BlossomTree N}, B ∈ res1.1 → B.Matches m2 dflt := by
      intro B hB
      have haux : ∀ {T : BlossomTree N}, T.Valid → T.Matches res1.2 dflt →
          (∀ x ∈ T.verts, x ≠ B_E.base dflt → x ≠ B_T.base dflt → m2 x = res1.2 x) →
          (∀ a b, res1.2 a = some b → a ∈ T.verts → b ∈ T.verts →
            a ≠ B_E.base dflt ∧ a ≠ B_T.base dflt) →
          T.Matches m2 dflt := by
        intro T
        induction T using BlossomTree.ind with
        | hleaf _ => intro _ _ _ _; exact BlossomTree.matches_leaf _ _ _
        | hnode tcs tes tz tih =>
          intro htv htm hteq hno
          rw [BlossomTree.valid_node_iff] at htv
          rw [BlossomTree.matches_node_iff] at htm ⊢
          refine ⟨fun tc htc => tih tc htc (htv.2.2.2.2.1 tc htc) (htm.1 tc htc)
            (fun x hx => hteq x ((BlossomTree.mem_verts_node_iff tcs tes tz x).mpr ⟨tc, htc, hx⟩))
            (fun a b hab ha hb => hno a b hab
              ((BlossomTree.mem_verts_node_iff tcs tes tz a).mpr ⟨tc, htc, ha⟩)
              ((BlossomTree.mem_verts_node_iff tcs tes tz b).mpr ⟨tc, htc, hb⟩)), ?_⟩
          intro i hi he hodd
          obtain ⟨ha, hb, hme⟩ := htm.2 i hi he hodd
          refine ⟨ha, hb, ?_⟩
          have ha_in : (tes[i]'he).1 ∈ (BlossomTree.node tcs tes tz).verts :=
            (BlossomTree.mem_verts_node_iff tcs tes tz _).mpr
              ⟨tcs[i]'hi, List.getElem_mem _, (htv.2.2.2.2.2.2 i hi he).1⟩
          have hb_in : (tes[i]'he).2 ∈ (BlossomTree.node tcs tes tz).verts :=
            (BlossomTree.mem_verts_node_iff tcs tes tz _).mpr
              ⟨tcs[(i + 1) % tcs.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _,
                (htv.2.2.2.2.2.2 i hi he).2⟩
          obtain ⟨h1, h2⟩ := hno _ _ hme ha_in hb_in
          rw [hteq _ ha_in h1 h2]; exact hme
      refine haux (hc1.rootsValid B hB) (hc1.rootsMatches B hB) (fun x _ => hm2_out_ET x)
        (fun a b hab ha hb => ⟨?_, ?_⟩)
      · rintro rfl
        rw [hm1_ET] at hab
        have hb_eq : b = B_T.base dflt := (Option.some.inj hab).symm
        have hEq1 := hc1.eq_of_mem_verts hB hBE_in1 ha hBE_base_in
        have hEq2 := hc1.eq_of_mem_verts hB hBT_in1 (hb_eq ▸ hb) hBT_base_in
        exact hBT_ne_BE (hEq2.symm.trans hEq1)
      · rintro rfl
        have hTE := (hc1.matching _ _ hm1_ET).2
        rw [hTE] at hab
        have hb_eq : b = B_E.base dflt := (Option.some.inj hab).symm
        have hEq1 := hc1.eq_of_mem_verts hB hBT_in1 ha hBT_base_in
        have hEq2 := hc1.eq_of_mem_verts hB hBE_in1 (hb_eq ▸ hb) hBE_base_in
        exact hBT_ne_BE (hEq1.symm.trans hEq2)
    -- Step 3: rotate `B_T` to `w_T` under `m2`.
    set rT := BlossomTree.rotateAux dflt N B_T m2 w_T
    obtain ⟨hTv, hTb, _, hTd, hTval, hTmat, hTt, hm3, hm3_wT, hm3_out, hm3_tight⟩ :=
      BlossomTree.rotateAux_spec N B_T m2 w_T (le_of_lt (hc1.height_lt_N hBT_in1))
        (hc1.rootsValid B_T hBT_in1) (hmat_unlink hBT_in1) (hc1.rootsTight B_T hBT_in1)
        hm2 hm2_T_base hp.2.2.2.2.2.2.2.2.1
    have hwS_in_prev : w_S ∈ prev.pathVerts :=
      (AltPath.mem_pathVerts_iff prev w_S).mpr
        ⟨prev.last, (AltPath.last_spec hp.1).1, hp.2.2.2.2.2.2.2.2.2.1⟩
    have hwS_not_T : w_S ∉ B_T.verts := Finset.disjoint_right.mp hdisj_T_prev hwS_in_prev
    have hwS_not_E : w_S ∉ B_E.verts := Finset.disjoint_right.mp hdisj_E_prev hwS_in_prev
    have hwT_ne_wS : w_T ≠ w_S := fun h => hwS_not_T (h ▸ hp.2.2.2.2.2.2.2.2.1)
    have hm3_wS : rT.2 w_S = none := by
      rw [hm3_out w_S hwS_not_T,
        hm2_out_ET w_S (fun h => hwS_not_E (h ▸ hBE_base_in))
          (fun h => hwS_not_T (h ▸ hBT_base_in))]
      exact (huniq1 w_S hwS_in_prev).mpr rfl
    -- Step 4: link `(w_T, w_S)`.
    set m4 := linkPair rT.2 w_T w_S
    have hm4 : IsMatching m4 := isMatching_linkPair hm3 hwT_ne_wS hm3_wT hm3_wS
    have hm4_out_T : ∀ x, x ∉ B_T.verts → x ≠ w_S → m4 x = m2 x := fun x hxT hneS => by
      have hneT : x ≠ w_T := fun h => hxT (h ▸ hp.2.2.2.2.2.2.2.2.1)
      dsimp only [m4]
      rw [linkPair_of_ne _ hneT hneS, hm3_out x hxT]
    have hm4_E_base : m4 (B_E.base dflt) = none := by
      rw [hm4_out_T _ (Finset.disjoint_right.mp hdisj_TE hBE_base_in)
        (fun h => hwS_not_E (h ▸ hBE_base_in))]
      exact hm2_E_base
    have hm4_mat_E : B_E.Matches m4 dflt :=
      BlossomTree.matches_congr (hc1.rootsValid B_E hBE_in1) (fun x hxE => by
        rw [hm4_out_T x (Finset.disjoint_right.mp hdisj_TE hxE) (fun h => hwS_not_E (h ▸ hxE))])
        (hmat_unlink hBE_in1)
    -- Step 5: rotate `B_E` to `u` under `m4`.
    set rE := BlossomTree.rotateAux dflt N B_E m4 u
    obtain ⟨hEv, hEb, _, hEd, hEval, hEmat, hEt, hm5, hm5_u, hm5_out, hm5_tight⟩ :=
      BlossomTree.rotateAux_spec N B_E m4 u (le_of_lt (hc1.height_lt_N hBE_in1))
        (hc1.rootsValid B_E hBE_in1) hm4_mat_E (hc1.rootsTight B_E hBE_in1) hm4 hm4_E_base hu
    have hT_mat5 : rT.1.Matches rE.2 dflt := by
      refine matches_of_link_base hTval hTmat hm3 (hTb.symm ▸ hm3_wT) fun x hx hne => ?_
      have hxT : x ∈ B_T.verts := hTv ▸ hx
      have hx_not_E : x ∉ B_E.verts := Finset.disjoint_left.mp hdisj_TE hxT
      have hne_wT : x ≠ w_T := hTb ▸ hne
      have hne_wS : x ≠ w_S := fun h => hwS_not_T (h ▸ hxT)
      rw [hm5_out x hx_not_E]
      exact linkPair_of_ne _ hne_wT hne_wS
    have hother_mat5 : ∀ B ∈ res1.1, B ≠ B_T → B ≠ B_E → B.Matches rE.2 dflt := by
      intro B hB hneT hneE
      have hdisB_T : Disjoint B.verts B_T.verts := hc1.disjoint_of_ne hB hBT_in1 hneT
      have hdisB_E : Disjoint B.verts B_E.verts := hc1.disjoint_of_ne hB hBE_in1 hneE
      by_cases hB_BS' : B = B_S'
      · rw [hB_BS'] at hB hdisB_T hdisB_E ⊢
        refine matches_of_link_base (hc1.rootsValid B_S' hB) (hmat_unlink hB) hm2 ?_
          fun x hx hne => ?_
        · rw [hBS'_b, hm2_out_ET w_S (fun h => hwS_not_E (h ▸ hBE_base_in))
            (fun h => hwS_not_T (h ▸ hBT_base_in))]
          exact (huniq1 w_S hwS_in_prev).mpr rfl
        · rw [hm5_out x (Finset.disjoint_left.mp hdisB_E hx),
            hm4_out_T x (Finset.disjoint_left.mp hdisB_T hx) (hBS'_b ▸ hne)]
      · refine BlossomTree.matches_congr (hc1.rootsValid B hB) (fun x hx => ?_) (hmat_unlink hB)
        have hne_wS : x ≠ w_S := fun hEq => by
          have hwS_in_BS' : w_S ∈ B_S'.verts := hBS'_v.symm ▸ hp.2.2.2.2.2.2.2.2.2.1
          exact hB_BS' (hc1.eq_of_mem_verts hB hBS'_in (hEq ▸ hx) hwS_in_BS')
        exact (hm5_out x (Finset.disjoint_left.mp hdisB_E hx)).trans
          (hm4_out_T x (Finset.disjoint_left.mp hdisB_T hx) hne_wS) |>.symm
    have hwT_wS_tight :
        G.w w_T w_S = edgeDual st.y (BlossomTree.forestOddDuals res1.1) w_T w_S := by
      rw [edgeDual_eq_of_perm (hperm1.trans hperm_st) w_T w_S]
      exact hp.2.2.2.2.2.2.2.2.2.2.1
    have hmtight5 : ∀ a b, rE.2 a = some b →
        G.w a b = edgeDual st.y (BlossomTree.forestOddDuals res1.1) a b := by
      intro a b hab
      rcases hm5_tight a b hab with hm4_ab | ht5
      · dsimp only [m4] at hm4_ab
        by_cases ha1 : a = w_T
        · subst ha1; rw [linkPair_left] at hm4_ab; cases hm4_ab; exact hwT_wS_tight
        · by_cases ha2 : a = w_S
          · subst ha2; rw [linkPair_right _ hwT_ne_wS] at hm4_ab; cases hm4_ab
            rw [G.w_symm, edgeDual_symm]; exact hwT_wS_tight
          · rw [linkPair_of_ne _ ha1 ha2] at hm4_ab
            rcases hm3_tight a b hm4_ab with hm2_ab | ht3
            · dsimp only [m2] at hm2_ab
              by_cases hu1 : a = B_E.base dflt
              · subst hu1; rw [unlinkPair_left] at hm2_ab; cases hm2_ab
              · by_cases hu2 : a = B_T.base dflt
                · subst hu2; rw [unlinkPair_right] at hm2_ab; cases hm2_ab
                · rw [unlinkPair_of_ne _ hu1 hu2] at hm2_ab; exact hc1.matchedTight a b hm2_ab
            · exact ht3
      · exact ht5
    have huniqT : ∀ B ∈ res1.1, B.base dflt = B_T.base dflt → B = B_T :=
      fun B hB hb => hc1.eq_of_base_eq hB hBT_in1 hb
    have hrepT := replaceRoot_spec (newB := rT.1) hBT_in1 huniqT hc1.roots_nodup
    set roots2 := replaceRoot dflt B_T rT.1 res1.1
    have hperm2 : (BlossomTree.forestOddDuals roots2).Perm
        (BlossomTree.forestOddDuals res1.1) := hrepT.2.2.2.2 hTd
    have hBE_in2 : B_E ∈ roots2 := hrepT.2.2.1 B_E hBE_in1 hBT_ne_BE.symm
    have hrT_ne_BE : rT.1 ≠ B_E := fun hEq => by
      have hv1 : rT.1.verts = B_T.verts := hTv
      rw [hEq] at hv1
      exact Finset.disjoint_left.mp hdisj_TE (hv1 ▸ hBE_base_in) hBE_base_in
    have hroots2_disj : ∀ (i j : ℕ) (hi : i < roots2.length) (hj : j < roots2.length),
        i ≠ j → Disjoint (roots2[i]'hi).verts (roots2[j]'hj).verts := by
      intro i j hi hj hne
      have hi' : i < res1.1.length := by rw [replaceRoot_length] at hi; exact hi
      have hj' : j < res1.1.length := by rw [replaceRoot_length] at hj; exact hj
      rw [hrepT.2.2.2.1 i hi', hrepT.2.2.2.1 j hj']
      have hvi : (if (res1.1[i]'hi').base dflt = B_T.base dflt then rT.1
          else res1.1[i]'hi').verts = (res1.1[i]'hi').verts := by
        split_ifs with h
        · rw [hTv, huniqT _ (List.getElem_mem hi') h]
        · rfl
      have hvj : (if (res1.1[j]'hj').base dflt = B_T.base dflt then rT.1
          else res1.1[j]'hj').verts = (res1.1[j]'hj').verts := by
        split_ifs with h
        · rw [hTv, huniqT _ (List.getElem_mem hj') h]
        · rfl
      rw [hvi, hvj]; exact hc1.rootsDisj i j hi' hj' hne
    have hroots2_val : ∀ B ∈ roots2, B.Valid := fun B hB => by
      rcases hrepT.1 B hB with rfl | ⟨hB1, _⟩
      · exact hTval
      · exact hc1.rootsValid B hB1
    have hroots2_nodup : roots2.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq; dsimp only at hEq; apply Fin.ext; by_contra hne
      have hb := BlossomTree.base_mem_verts (dflt := dflt) (hroots2_val _ (List.getElem_mem hi))
      exact Finset.disjoint_left.mp (hroots2_disj i j hi hj hne) hb (hEq ▸ hb)
    have huniqE : ∀ B ∈ roots2, B.base dflt = B_E.base dflt → B = B_E := by
      intro B hB hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
      obtain ⟨j, hj, hBE_j⟩ := List.getElem_of_mem hBE_in2
      by_contra hne
      have hij : i ≠ j := fun h => hne (by subst h; exact hBE_j)
      have hb_in := BlossomTree.base_mem_verts (dflt := dflt) (hroots2_val _ hB)
      exact Finset.disjoint_left.mp (hroots2_disj i j hi hj hij) hb_in
        (by rw [hBE_j, hb]; exact BlossomTree.base_mem_verts (hroots2_val B_E hBE_in2))
    have hrepE := replaceRoot_spec (newB := rE.1) hBE_in2 huniqE hroots2_nodup
    set roots3 := replaceRoot dflt B_E rE.1 roots2
    have hperm3 : (BlossomTree.forestOddDuals roots3).Perm
        (BlossomTree.forestOddDuals roots2) := hrepE.2.2.2.2 hEd
    have hperm31 : (BlossomTree.forestOddDuals roots3).Perm
        (BlossomTree.forestOddDuals res1.1) := hperm3.trans hperm2
    have hc3 : CoreValid G dflt rE.2 st.y roots3 :=
      { matching := hm5
        dualFeasible := isDualFeasible_of_perm hperm31.symm hc1.dualFeasible
        matchedTight := fun a b hab => by
          rw [edgeDual_eq_of_perm hperm31 a b]; exact hmtight5 a b hab
        rootsValid := fun B hB => by
          rcases hrepE.1 B hB with rfl | ⟨hB2, _⟩
          · exact hEval
          · exact hroots2_val B hB2
        rootsMatches := fun B hB => by
          rcases hrepE.1 B hB with rfl | ⟨hB2, hneE⟩
          · exact hEmat
          · rcases hrepT.1 B hB2 with rfl | ⟨hB1, hneT⟩
            · exact hT_mat5
            · exact hother_mat5 B hB1 hneT hneE
        rootsTight := fun B hB => by
          apply tight_of_perm hperm31.symm
          rcases hrepE.1 B hB with rfl | ⟨hB2, _⟩
          · exact hEt
          · rcases hrepT.1 B hB2 with rfl | ⟨hB1, _⟩
            · exact hTt
            · exact hc1.rootsTight B hB1
        rootsDisj := fun i j hi hj hne => by
          have hi' : i < roots2.length := by rw [replaceRoot_length] at hi; exact hi
          have hj' : j < roots2.length := by rw [replaceRoot_length] at hj; exact hj
          rw [hrepE.2.2.2.1 i hi', hrepE.2.2.2.1 j hj']
          have hvi : (if (roots2[i]'hi').base dflt = B_E.base dflt then rE.1
              else roots2[i]'hi').verts = (roots2[i]'hi').verts := by
            split_ifs with h
            · rw [hEv, huniqE _ (List.getElem_mem hi') h]
            · rfl
          have hvj : (if (roots2[j]'hj').base dflt = B_E.base dflt then rE.1
              else roots2[j]'hj').verts = (roots2[j]'hj').verts := by
            split_ifs with h
            · rw [hEv, huniqE _ (List.getElem_mem hj') h]
            · rfl
          rw [hvi, hvj]; exact hroots2_disj i j hi' hj' hne
        rootsCover := fun x => by
          obtain ⟨B, hB1, hxB⟩ := hc1.rootsCover x
          by_cases hBT' : B = B_T
          · subst hBT'
            exact ⟨rT.1, hrepE.2.2.1 rT.1 hrepT.2.1 hrT_ne_BE, hTv.symm ▸ hxB⟩
          · by_cases hBE' : B = B_E
            · subst hBE'
              exact ⟨rE.1, hrepE.2.1, hEv.symm ▸ hxB⟩
            · exact ⟨B, hrepE.2.2.1 B (hrepT.2.2.1 B hB1 hBT') hBE', hxB⟩ }
    refine ⟨hc3, hperm31.trans hperm1, ?_, ?_, ?_, ⟨rE.1, hrepE.2.1, hEv, hEb⟩⟩
    · intro B hB hnot
      simp only [AltPath.blossoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hnot
      exact hrepE.2.2.1 B (hrepT.2.2.1 B (hkeep1 B hB hnot.1) hnot.2.1) hnot.2.2
    · intro x hx
      simp only [AltPath.pathVerts, Finset.mem_union, not_or] at hx
      obtain ⟨⟨hx_prev, hx_T⟩, hx_E⟩ := hx
      have hne_wS : x ≠ w_S := fun h => hx_prev (h ▸ hwS_in_prev)
      have hne_Eb : x ≠ B_E.base dflt := fun h => hx_E (h ▸ hBE_base_in)
      have hne_Tb : x ≠ B_T.base dflt := fun h => hx_T (h ▸ hBT_base_in)
      rw [hm5_out x hx_E, hm4_out_T x hx_T hne_wS, hm2_out_ET x hne_Eb hne_Tb, hout1 x hx_prev]
    · intro x hx
      simp only [AltPath.pathVerts, Finset.mem_union] at hx
      constructor
      · intro hnone
        rcases hx with (hx_prev | hx_T) | hx_E
        · exfalso
          have hx_not_E : x ∉ B_E.verts := Finset.disjoint_right.mp hdisj_E_prev hx_prev
          have hx_not_T : x ∉ B_T.verts := Finset.disjoint_right.mp hdisj_T_prev hx_prev
          rw [hm5_out x hx_not_E] at hnone
          by_cases hxwS : x = w_S
          · subst hxwS
            dsimp only [m4] at hnone
            rw [linkPair_right _ hwT_ne_wS] at hnone
            cases hnone
          · rw [hm4_out_T x hx_not_T hxwS,
              hm2_out_ET x (fun h => hx_not_E (h ▸ hBE_base_in))
                (fun h => hx_not_T (h ▸ hBT_base_in))] at hnone
            exact hxwS ((huniq1 x hx_prev).mp hnone)
        · exfalso
          have hx_not_E : x ∉ B_E.verts := Finset.disjoint_left.mp hdisj_TE hx_T
          rw [hm5_out x hx_not_E] at hnone
          by_cases hxwT : x = w_T
          · subst hxwT; dsimp only [m4] at hnone; rw [linkPair_left] at hnone; cases hnone
          · have hxwS : x ≠ w_S := fun h => hwS_not_T (h ▸ hx_T)
            dsimp only [m4] at hnone
            rw [linkPair_of_ne _ hxwT hxwS] at hnone
            obtain ⟨v, _, hmv⟩ := BlossomTree.internal_matched_of_matches hm3 hTval hTmat x
              (hTv.symm ▸ hx_T) (hTb.symm ▸ hxwT)
            rw [hnone] at hmv; cases hmv
        · have hx' : x ∈ rE.1.verts := hEv.symm ▸ hx_E
          have := hc3.eq_base_of_mate_none hrepE.2.1 hx' hnone
          rw [hEb] at this; exact this
      · rintro rfl; exact hm5_u

end Papers.arxiv_2112_10199
