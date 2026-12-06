module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.Obstructions

import Papers.arxiv_2112_07524.Figure3
import Papers.arxiv_2112_07524.WeakTopMinorInvariants

/-!
# Section 3 Obstructions: Lemma 1 (Infinitude of `obs_3`)

This module formalizes Lemma 1 of Magne, Paul, Sharma, and Thilikos (`arXiv:2112.07524`, Section 3):
the doubled cycles `obs3Graph n hn` (`Z_n^3`, `n ≥ 2`) form an infinite pairwise
`≤_wtp`-incomparable (and hence pairwise non-isomorphic) family inside `obs_3`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 3. Lemma 1: Infinitude of `obs_3` (`Z_n^3`, `n ≥ 2`) -/

section Lemma1

/-- Edge endpoints of the doubled `n`-cycle `Z_n^3` (`n ≥ 2`): `2n` edges where edges `2k` and
`2k + 1` join vertex `k` to vertex `(k + 1) % n`. -/
@[expose] def obs3Ends (n : ℕ) (hn : 2 ≤ n) (e : Fin (2 * n)) : Sym2 (Fin n) :=
  s(⟨e.1 / 2, by have := e.isLt; omega⟩, ⟨(e.1 / 2 + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- The doubled `n`-cycle `Z_n^3` (`n ≥ 2`) from Lemma 1 of `arXiv:2112.07524` (`Z_2^3 = θ_4`). -/
@[expose] def obs3Graph (n : ℕ) (hn : 2 ≤ n) : FinMultigraph where
  n := n
  m := 2 * n
  graph := Multigraph.mk (obs3Ends n hn)
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e he
    change (obs3Ends n hn e).IsDiag at he
    rw [obs3Ends, Sym2.mk_isDiag_iff] at he
    have hv := congrArg Fin.val he; dsimp only at hv
    have hlt : e.1 / 2 < n := by have := e.isLt; omega
    by_cases hlast : e.1 / 2 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : e.1 / 2 + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega

/-- Every vertex of `Z_n^3` (`n ≥ 2`) has edge-degree `4`. -/
theorem edeg_obs3Graph (n : ℕ) (hn : 2 ≤ n) (v : Fin (obs3Graph n hn).n) :
    edeg (obs3Graph n hn).graph v = 4 := by
  classical
  let p := (v.1 + n - 1) % n
  have hp_lt : p < n := Nat.mod_lt _ (by omega)
  have hp_ne : p ≠ v.1 := by
    have hv : v.1 < n := v.isLt; dsimp only [p]
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : v.1 + n - 1 = n + (v.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hp_succ : (p + 1) % n = v.1 := by
    have hv : v.1 < n := v.isLt; dsimp only [p]
    by_cases hv0 : v.1 = 0
    · have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hv0, zero_add, hmod1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have hsub1 : v.1 + n - 1 = n + (v.1 - 1) := by omega
      have hmod1 : (n + (v.1 - 1)) % n = v.1 - 1 := by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub1, hmod1]
      have h2 : v.1 - 1 + 1 = v.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hv]
  let e1 : Fin (obs3Graph n hn).m := (⟨2 * v.1, by have : v.1 < n := v.isLt; omega⟩ : Fin (2 * n))
  let e2 : Fin (obs3Graph n hn).m :=
    (⟨2 * v.1 + 1, by have : v.1 < n := v.isLt; omega⟩ : Fin (2 * n))
  let e3 : Fin (obs3Graph n hn).m := (⟨2 * p, by omega⟩ : Fin (2 * n))
  let e4 : Fin (obs3Graph n hn).m := (⟨2 * p + 1, by omega⟩ : Fin (2 * n))
  have hset : {e : Fin (obs3Graph n hn).m | (obs3Graph n hn).graph.Inc e v} = {e1, e2, e3, e4} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.inc_iff]
    change (⟨v.1, v.isLt⟩ : Fin n) ∈ obs3Ends n hn (⟨e.1, e.isLt⟩ : Fin (2 * n)) ↔
      e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4
    dsimp only [obs3Ends]
    rw [Sym2.mem_iff]
    have he : e.1 < 2 * n := e.isLt; have hv : v.1 < n := v.isLt
    constructor
    · rintro (h | h)
      · have h1 := congrArg Fin.val h; dsimp only at h1
        by_cases hpar : e.1 % 2 = 0
        · exact Or.inl (Fin.ext (by dsimp only [e1]; omega))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp only [e2]; omega)))
      · have h1 := congrArg Fin.val h; dsimp only at h1
        have hq : e.1 / 2 = p := by
          dsimp only [p]
          by_cases hlast : e.1 / 2 + 1 < n
          · rw [Nat.mod_eq_of_lt hlast] at h1
            have : v.1 + n - 1 = n + (e.1 / 2) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have hlast' : e.1 / 2 + 1 = n := by omega
            rw [hlast', Nat.mod_self] at h1
            rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hpar : e.1 % 2 = 0
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp only [e3]; omega))))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only [e4]; omega))))
    · rintro (rfl | rfl | rfl | rfl)
      · left; exact Fin.ext (by dsimp only [e1]; omega)
      · left; exact Fin.ext (by dsimp only [e2]; omega)
      · right; exact Fin.ext (by
          dsimp only [e3]; rw [show 2 * p / 2 = p by omega]; exact hp_succ.symm)
      · right; exact Fin.ext (by
          dsimp only [e4]; rw [show (2 * p + 1) / 2 = p by omega]; exact hp_succ.symm)
  have h12 : e1 ≠ e2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e2] at hv; omega
  have h13 : e1 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e3] at hv; omega
  have h14 : e1 ≠ e4 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e1, e4] at hv; omega
  have h23 : e2 ≠ e3 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e2, e3] at hv; omega
  have h24 : e2 ≠ e4 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e2, e4] at hv; omega
  have h34 : e3 ≠ e4 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [e3, e4] at hv; omega
  rw [edeg_eq, hset]
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_pair h34]

/-- Every doubled cycle `Z_n^3` (`n ≥ 2`) has edge-treewidth `4`. -/
theorem etw_obs3Graph (n : ℕ) (hn : 2 ≤ n) : etw (obs3Graph n hn).graph = 4 := by
  classical
  let G := (obs3Graph n hn).graph
  apply le_antisymm
  · rw [etw_le_iff]
    let L : Fin n ≃ Fin (obs3Graph n hn).n := Equiv.refl (Fin n)
    refine hasEtwLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
    rw [deltaEC_eq]
    by_cases hi0 : i.1 = 0
    · have hS0 : layoutSuffix L i = Set.univ := by
        ext v; simp only [mem_layoutSuffix_iff, Set.mem_univ, iff_true]
        exact (Nat.le_of_eq hi0).trans (Nat.zero_le _)
      have hcut : edgeCut G (layoutComp G L i) = ∅ := by
        ext e; simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro a ha b hb hlink; apply hb
        have hab : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj
            ⟨a, (mem_layoutComp_iff.mp ha).1⟩ ⟨b, hS0.symm ▸ Set.mem_univ b⟩ :=
          (Multigraph.toSimpleGraph_adj _).mpr
            ((G.adj_iff).mpr ⟨(obs3Graph n hn).loopless.ne_of_isLink hlink, e, hlink.ends_eq⟩)
        exact mem_layoutComp_iff.mpr
          ⟨hS0.symm ▸ Set.mem_univ b, (mem_layoutComp_iff.mp ha).2.trans hab.reachable⟩
      rw [hcut, Set.ncard_empty]; omega
    · have hcomp_eq : layoutComp G L i = layoutSuffix L i := by
        have hstep : ∀ d (hd : i.1 + d < n),
            (G.toSimpleGraph.induce (layoutSuffix L i)).Reachable
              ⟨L i, self_mem_layoutSuffix L i⟩
              ⟨⟨i.1 + d, hd⟩, mem_layoutSuffix_iff.mpr (by change i.1 ≤ i.1 + d; omega)⟩ := by
          intro d
          induction d with
          | zero =>
            intro hd
            have hEq : (⟨⟨i.1 + 0, hd⟩, mem_layoutSuffix_iff.mpr (by change i.1 ≤ i.1 + 0; omega)⟩ :
                layoutSuffix L i) = ⟨L i, self_mem_layoutSuffix L i⟩ :=
              Subtype.ext (Fin.ext (by change i.1 + 0 = i.1; omega))
            rw [hEq]
          | succ m ihm =>
            intro hd
            have hadj : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj
                ⟨⟨i.1 + m, by change i.1 + m < n; omega⟩,
                  mem_layoutSuffix_iff.mpr (by change i.1 ≤ i.1 + m; omega)⟩
                ⟨⟨i.1 + (m + 1), hd⟩,
                  mem_layoutSuffix_iff.mpr (by change i.1 ≤ i.1 + (m + 1); omega)⟩ := by
              refine (Multigraph.toSimpleGraph_adj _).mpr
                ((G.adj_iff).mpr ⟨fun h ↦ by
                  have hv := congrArg Fin.val h; change i.1 + m = i.1 + (m + 1) at hv; omega,
                  (⟨2 * (i.1 + m), by omega⟩ : Fin (2 * n)), ?_⟩)
              change obs3Ends n hn ⟨2 * (i.1 + m), by omega⟩ =
                s((⟨i.1 + m, by omega⟩ : Fin n), ⟨i.1 + (m + 1), hd⟩)
              dsimp only [obs3Ends]
              refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
              dsimp only; rw [show 2 * (i.1 + m) / 2 = i.1 + m by omega,
                show i.1 + m + 1 = i.1 + (m + 1) by omega, Nat.mod_eq_of_lt hd]
            exact (ihm (by omega)).trans hadj.reachable
        ext v; refine ⟨fun h ↦ (mem_layoutComp_iff.mp h).1, fun hv ↦ ?_⟩
        have hle : i.1 ≤ v.1 := mem_layoutSuffix_iff.mp hv
        have hr := hstep (v.1 - i.1) (by have : v.1 < n := v.isLt; omega)
        have hEq : (⟨⟨i.1 + (v.1 - i.1), by have : v.1 < n := v.isLt; omega⟩,
            mem_layoutSuffix_iff.mpr (by change i.1 ≤ i.1 + (v.1 - i.1); omega)⟩ :
            layoutSuffix L i) = ⟨v, hv⟩ := Subtype.ext (Fin.ext (by dsimp only; omega))
        rw [hEq] at hr
        exact mem_layoutComp_iff.mpr ⟨hv, hr⟩
      rw [hcomp_eq]
      let s1 : Fin (obs3Graph n hn).m := (⟨2 * (i.1 - 1), by have := i.isLt; omega⟩ : Fin (2 * n))
      let s2 : Fin (obs3Graph n hn).m :=
        (⟨2 * (i.1 - 1) + 1, by have := i.isLt; omega⟩ : Fin (2 * n))
      let s3 : Fin (obs3Graph n hn).m := (⟨2 * (n - 1), by omega⟩ : Fin (2 * n))
      let s4 : Fin (obs3Graph n hn).m := (⟨2 * (n - 1) + 1, by omega⟩ : Fin (2 * n))
      let S : Set (Fin (obs3Graph n hn).m) := {s1, s2, s3, s4}
      have hsub : edgeCut G (layoutSuffix L i) ⊆ S := by
        intro e he
        rcases mem_edgeCut_iff.mp he with ⟨a, ha, b, hb, hlink⟩
        have ha' : i.1 ≤ a.1 := mem_layoutSuffix_iff.mp ha
        have hb' : ¬ i.1 ≤ b.1 := fun h ↦ hb (mem_layoutSuffix_iff.mpr h)
        have heLt : e.1 < 2 * n := e.isLt
        have hend : obs3Ends n hn ⟨e.1, heLt⟩ = s((⟨a.1, a.isLt⟩ : Fin n), ⟨b.1, b.isLt⟩) :=
          hlink.ends_eq
        dsimp only [obs3Ends] at hend
        rw [Sym2.eq_iff] at hend
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only at hv1 hv2
          have hlast : e.1 / 2 = n - 1 := by
            by_cases hlt : e.1 / 2 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
            · omega
          by_cases hpar : e.1 % 2 = 0
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp only [s3]; omega))))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only [s4]; omega))))
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only at hv1 hv2
          have hprev : e.1 / 2 = i.1 - 1 := by
            by_cases hlt : e.1 / 2 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
            · have : e.1 / 2 + 1 = n := by omega
              rw [this, Nat.mod_self] at hv2; omega
          by_cases hpar : e.1 % 2 = 0
          · exact Or.inl (Fin.ext (by dsimp only [s1]; omega))
          · exact Or.inr (Or.inl (Fin.ext (by dsimp only [s2]; omega)))
      calc (edgeCut G (layoutSuffix L i)).ncard
          ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 4 := by
            have h1 := Set.ncard_insert_le s1 ({s2, s3, s4} : Set (Fin (obs3Graph n hn).m))
            have h2 := Set.ncard_insert_le s2 ({s3, s4} : Set (Fin (obs3Graph n hn).m))
            have h3 := (Set.ncard_insert_le s3 ({s4} : Set (Fin (obs3Graph n hn).m))).trans
              (by rw [Set.ncard_singleton])
            change ({s1, s2, s3, s4} : Set (Fin (obs3Graph n hn).m)).ncard ≤ 4
            omega
  · have : Nonempty (Fin (obs3Graph n hn).n) := ⟨⟨0, by change 0 < n; omega⟩⟩
    exact min_edeg_le_etw (obs3Graph n hn).loopless fun v ↦ (edeg_obs3Graph n hn v).ge

/-- Deleting any single edge from `Z_n^3` (`n ≥ 2`) lowers its edge-treewidth to at most `3`. -/
theorem etw_deleteEdgeFin_obs3Graph_le_three (n : ℕ) (hn : 2 ≤ n) (e₀ : Fin (obs3Graph n hn).m) :
    etw (deleteEdgeFin (obs3Graph n hn) e₀).graph ≤ 3 := by
  classical
  let G' := deleteEdgeFin (obs3Graph n hn) e₀
  let orig : Fin G'.m → Fin (2 * n) := fun e ↦
    ⟨if e.1 < e₀.1 then e.1 else e.1 + 1, by
      have : e.1 < 2 * n - 1 := e.isLt; have : e₀.1 < 2 * n := e₀.isLt; split_ifs <;> omega⟩
  have horig_inj : Function.Injective orig := fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only [orig] at hv; split_ifs at hv <;> omega)
  have horig_ne : ∀ e, orig e ≠ e₀ := fun e h ↦ by
    have hv := congrArg Fin.val h; dsimp only [orig] at hv; split_ifs at hv <;> omega
  have horig_surj : ∀ e : Fin (2 * n), e ≠ e₀ → ∃ f : Fin G'.m, orig f = e := by
    intro e he
    have hev : e.1 ≠ e₀.1 := fun h ↦ he (Fin.ext h)
    have hlt := e.isLt; have he0lt : e₀.1 < 2 * n := e₀.isLt
    by_cases h : e.1 < e₀.1
    · exact ⟨(⟨e.1, by omega⟩ : Fin (2 * n - 1)), Fin.ext (by
        change (if e.1 < e₀.1 then e.1 else e.1 + 1) = e.1; simp only [h, ↓reduceIte])⟩
    · exact ⟨(⟨e.1 - 1, by omega⟩ : Fin (2 * n - 1)), Fin.ext (by
        change (if e.1 - 1 < e₀.1 then e.1 - 1 else e.1 - 1 + 1) = e.1
        have hnot : ¬ e.1 - 1 < e₀.1 := by omega
        simp only [hnot, ↓reduceIte]; omega)⟩
  let p₀ := e₀.1 / 2
  have hp0_lt : p₀ < n := by have : e₀.1 < 2 * n := e₀.isLt; omega
  let a := (p₀ + 1) % n
  have ha_lt : a < n := Nat.mod_lt _ (by omega)
  let rot : Fin n → Fin G'.n := fun t ↦ (⟨(a + t.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
  let invRot : Fin G'.n → Fin n := fun v ↦ ⟨(v.1 + n - a) % n, Nat.mod_lt _ (by omega)⟩
  let L : Fin n ≃ Fin G'.n := ⟨rot, invRot,
    fun t ↦ Fin.ext (by
      change ((a + t.1) % n + n - a) % n = t.1
      have ht := t.isLt
      by_cases h1 : a + t.1 < n
      · rw [Nat.mod_eq_of_lt h1]
        have : a + t.1 + n - a = n + t.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
      · have hsub1 : a + t.1 = n + (a + t.1 - n) := by omega
        have hmod1 : (n + (a + t.1 - n)) % n = a + t.1 - n := by
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub1, hmod1]
        have h2 : a + t.1 - n + n - a = t.1 := by omega
        rw [h2, Nat.mod_eq_of_lt ht]),
    fun v ↦ Fin.ext (by
      change (a + (v.1 + n - a) % n) % n = v.1
      have hv : v.1 < n := v.isLt
      by_cases h1 : a ≤ v.1
      · have hsub1 : v.1 + n - a = n + (v.1 - a) := by omega
        have hmod1 : (n + (v.1 - a)) % n = v.1 - a := by
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub1, hmod1]
        have h2 : a + (v.1 - a) = v.1 := by omega
        rw [h2, Nat.mod_eq_of_lt hv]
      · have hlt : v.1 + n - a < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : a + (v.1 + n - a) = n + v.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hv])⟩
  have hL_last : L ⟨n - 1, by omega⟩ = (⟨p₀, hp0_lt⟩ : Fin G'.n) := by
    apply Fin.ext; change (a + (n - 1)) % n = p₀
    dsimp only [a]
    by_cases hlast : p₀ + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      have : p₀ + 1 + (n - 1) = n + p₀ := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hp0_lt]
    · have hp : p₀ + 1 = n := by omega
      rw [hp, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  rw [etw_le_iff]
  refine hasEtwLe_iff.mpr ⟨n, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi0 : i.1 = 0
  · have hS0 : layoutSuffix L i = Set.univ := by
      ext v; simp only [mem_layoutSuffix_iff, Set.mem_univ, iff_true]
      exact (Nat.le_of_eq hi0).trans (Nat.zero_le _)
    have hcut : edgeCut G'.graph (layoutComp G'.graph L i) = ∅ := by
      ext e; simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu v hv hlink; apply hv
      have huv : (G'.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
          ⟨u, (mem_layoutComp_iff.mp hu).1⟩ ⟨v, hS0.symm ▸ Set.mem_univ v⟩ :=
        (Multigraph.toSimpleGraph_adj _).mpr
          ((G'.graph.adj_iff).mpr ⟨G'.loopless.ne_of_isLink hlink, e, hlink.ends_eq⟩)
      exact mem_layoutComp_iff.mpr
        ⟨hS0.symm ▸ Set.mem_univ v, (mem_layoutComp_iff.mp hu).2.trans huv.reachable⟩
    rw [hcut, Set.ncard_empty]; omega
  · -- For `i.1 > 0`, `layoutSuffix L i` is connected using edges `2 * (L k).1` (`i ≤ k < n - 1`).
    have hcomp_eq : layoutComp G'.graph L i = layoutSuffix L i := by
      have hstep : ∀ d (hd : i.1 + d < n),
          (G'.graph.toSimpleGraph.induce (layoutSuffix L i)).Reachable
            ⟨L i, self_mem_layoutSuffix L i⟩
            ⟨L ⟨i.1 + d, hd⟩, mem_layoutSuffix_iff.mpr (by
              rw [L.symm_apply_apply]; change i.1 ≤ i.1 + d; omega)⟩ := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hEq : (⟨L ⟨i.1 + 0, hd⟩, mem_layoutSuffix_iff.mpr (by
              rw [L.symm_apply_apply]; change i.1 ≤ i.1 + 0; omega)⟩ : layoutSuffix L i) =
              ⟨L i, self_mem_layoutSuffix L i⟩ :=
            Subtype.ext (congrArg L (Fin.ext (by dsimp only; omega)))
          rw [hEq]
        | succ m ihm =>
          intro hd
          let k : Fin n := ⟨i.1 + m, by omega⟩
          let k' : Fin n := ⟨i.1 + (m + 1), hd⟩
          have hk_ne_last : L k ≠ (⟨p₀, hp0_lt⟩ : Fin G'.n) := by
            rw [← hL_last]; intro h
            have := congrArg Fin.val (L.injective h); dsimp only [k] at this; omega
          let ek : Fin (2 * n) := ⟨2 * (L k).1, by have : (L k).1 < n := (L k).isLt; omega⟩
          have hek_ne : ek ≠ e₀ := by
            intro h; apply hk_ne_last; apply Fin.ext
            have hv := congrArg Fin.val h; dsimp only [ek] at hv; dsimp only [p₀]; omega
          obtain ⟨fk, hfk⟩ := horig_surj ek hek_ne
          have hadj : (G'.graph.toSimpleGraph.induce (layoutSuffix L i)).Adj
              ⟨L k, mem_layoutSuffix_iff.mpr (by
                rw [L.symm_apply_apply]; change i.1 ≤ i.1 + m; omega)⟩
              ⟨L k', mem_layoutSuffix_iff.mpr (by
                rw [L.symm_apply_apply]; change i.1 ≤ i.1 + (m + 1); omega)⟩ := by
            refine (Multigraph.toSimpleGraph_adj _).mpr
              ((G'.graph.adj_iff).mpr ⟨L.injective.ne (by
                intro h; have hv := congrArg Fin.val h; dsimp only [k, k'] at hv; omega), fk, ?_⟩)
            change obs3Ends n hn (orig fk) = s(L k, L k')
            rw [hfk]; dsimp only [obs3Ends, ek]
            refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
            change ((2 * (L k).1) / 2 + 1) % n = (a + (i.1 + (m + 1))) % n
            rw [show 2 * (L k).1 / 2 = (L k).1 by omega]
            change ((a + (i.1 + m)) % n + 1) % n = (a + (i.1 + (m + 1))) % n
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc]
          exact (ihm (by omega)).trans hadj.reachable
      ext v; refine ⟨fun h ↦ (mem_layoutComp_iff.mp h).1, fun hv ↦ ?_⟩
      have hle : i.1 ≤ (L.symm v).1 := mem_layoutSuffix_iff.mp hv
      have hr := hstep ((L.symm v).1 - i.1) (by have := (L.symm v).isLt; omega)
      have hEq : (⟨L ⟨i.1 + ((L.symm v).1 - i.1), by have := (L.symm v).isLt; omega⟩,
          mem_layoutSuffix_iff.mpr (by
            rw [L.symm_apply_apply]; change i.1 ≤ i.1 + ((L.symm v).1 - i.1); omega)⟩ :
          layoutSuffix L i) = ⟨v, hv⟩ := by
        apply Subtype.ext
        dsimp only
        rw [show (⟨i.1 + ((L.symm v).1 - i.1), by have := (L.symm v).isLt; omega⟩ : Fin n) =
            L.symm v from Fin.ext (by dsimp only; omega), L.apply_symm_apply]
      rw [hEq] at hr
      exact mem_layoutComp_iff.mpr ⟨hv, hr⟩
    rw [hcomp_eq]
    let e₀' : Fin (2 * n) := ⟨e₀.1, e₀.isLt⟩
    let q_prev : Fin n := L ⟨i.1 - 1, by have := i.isLt; omega⟩
    let s1 : Fin (2 * n) := ⟨2 * q_prev.1, by have := q_prev.isLt; omega⟩
    let s2 : Fin (2 * n) := ⟨2 * q_prev.1 + 1, by have := q_prev.isLt; omega⟩
    let s3 : Fin (2 * n) := ⟨2 * p₀, by omega⟩
    let s4 : Fin (2 * n) := ⟨2 * p₀ + 1, by omega⟩
    let S4 : Set (Fin (2 * n)) := {s1, s2, s3, s4}
    have he0_in : e₀' ∈ S4 := by
      simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hpar : e₀.1 % 2 = 0
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp only [e₀', s3, p₀]; omega))))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only [e₀', s4, p₀]; omega))))
    have hsub : orig '' edgeCut G'.graph (layoutSuffix L i) ⊆ S4 \ {e₀'} := by
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨?_, fun h ↦ horig_ne f (Fin.ext (congrArg Fin.val h))⟩
      rcases mem_edgeCut_iff.mp hf with ⟨u, hu, v, hv, hlink⟩
      have hu' : i.1 ≤ (L.symm u).1 := mem_layoutSuffix_iff.mp hu
      have hv' : ¬ i.1 ≤ (L.symm v).1 := fun h ↦ hv (mem_layoutSuffix_iff.mpr h)
      have hflt : (orig f).1 < 2 * n := (orig f).isLt
      let u' : Fin n := ⟨u.1, u.isLt⟩
      let v' : Fin n := ⟨v.1, v.isLt⟩
      have hend : obs3Ends n hn (orig f) = s(u', v') := hlink.ends_eq
      rw [obs3Ends, Sym2.eq_iff] at hend
      have hsucc_pos : ∀ (x : Fin n),
          (L.symm (⟨(x.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin G'.n)).1 =
            ((L.symm (⟨x.1, x.isLt⟩ : Fin G'.n)).1 + 1) % n := by
        intro x
        have hstepL : L ⟨((L.symm (⟨x.1, x.isLt⟩ : Fin G'.n)).1 + 1) % n,
              Nat.mod_lt _ (by omega)⟩ =
            (⟨(x.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin G'.n) := by
          apply Fin.ext
          change (a + ((L.symm (⟨x.1, x.isLt⟩ : Fin G'.n)).1 + 1) % n) % n = (x.1 + 1) % n
          rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
          have hLx : (a + (L.symm (⟨x.1, x.isLt⟩ : Fin G'.n)).1) % n = x.1 :=
            congrArg Fin.val (L.apply_symm_apply (⟨x.1, x.isLt⟩ : Fin G'.n))
          rw [hLx]
        have h := congrArg (fun z ↦ (L.symm z).1) hstepL
        rw [L.symm_apply_apply] at h
        exact h.symm
      simp only [S4, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos := hsucc_pos u'
        have h1v : (orig f).1 / 2 = u.1 := congrArg Fin.val h1
        have h2' : (⟨(u'.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin G'.n) = v := by
          apply Fin.ext; dsimp only [u']; rw [← congrArg Fin.val h2]; dsimp only; rw [h1v]
        rw [h2'] at hpos
        have huLt := (L.symm u).isLt
        have hlast : (L.symm u).1 = n - 1 := by
          by_cases hlt : (L.symm u).1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hpos; omega
          · omega
        have hu_p0 : u.1 = p₀ := by
          have h := congrArg Fin.val (hL_last.symm.trans (congrArg L (Fin.ext hlast.symm)))
          rw [L.apply_symm_apply] at h
          exact h.symm
        have hf_p0 : (orig f).1 / 2 = p₀ := h1v.trans hu_p0
        by_cases hpar : (orig f).1 % 2 = 0
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp only [s3]; omega))))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only [s4]; omega))))
      · have hpos := hsucc_pos v'
        have h1v : (orig f).1 / 2 = v.1 := congrArg Fin.val h1
        have h2' : (⟨(v'.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin G'.n) = u := by
          apply Fin.ext; dsimp only [v']; rw [← congrArg Fin.val h2]; dsimp only; rw [h1v]
        rw [h2'] at hpos
        have hvLt := (L.symm v).isLt
        have hprev : (L.symm v).1 = i.1 - 1 := by
          by_cases hlt : (L.symm v).1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hpos; omega
          · have : (L.symm v).1 + 1 = n := by omega
            rw [this, Nat.mod_self] at hpos; omega
        have hv_q : v.1 = q_prev.1 := by
          have hL_eq : L.symm v = ⟨i.1 - 1, by have := i.isLt; omega⟩ := Fin.ext hprev
          have h := congrArg Fin.val (congrArg L hL_eq)
          rw [L.apply_symm_apply] at h
          exact h
        have hf_q : (orig f).1 / 2 = q_prev.1 := h1v.trans hv_q
        by_cases hpar : (orig f).1 % 2 = 0
        · exact Or.inl (Fin.ext (by dsimp only [s1]; omega))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp only [s2]; omega)))
    have hS4_le : S4.ncard ≤ 4 := by
      have h1 := Set.ncard_insert_le s1 ({s2, s3, s4} : Set (Fin (2 * n)))
      have h2 := Set.ncard_insert_le s2 ({s3, s4} : Set (Fin (2 * n)))
      have h3 := (Set.ncard_insert_le s3 ({s4} : Set (Fin (2 * n)))).trans
        (by rw [Set.ncard_singleton])
      change ({s1, s2, s3, s4} : Set (Fin (2 * n))).ncard ≤ 4
      omega
    have hdiff := Set.ncard_sdiff_singleton_add_one he0_in (Set.toFinite _)
    rw [← Set.ncard_image_of_injective _ horig_inj]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by omega)

/-- Every doubled cycle `Z_n^3` (`n ≥ 2`) belongs to `obs_3`. -/
theorem etwObstruction_three_obs3Graph (n : ℕ) (hn : 2 ≤ n) :
    etwObstruction 3 (obs3Graph n hn) := by
  rw [etwObstruction_iff, isWeakTopMinorObstruction_iff]
  refine ⟨by change ¬ etw (obs3Graph n hn).graph ≤ 3; rw [etw_obs3Graph n hn]; omega,
    fun H hwtp hniso ↦ ?_⟩
  obtain ⟨e₀, hdel⟩ := weakTopMinor_proper_imp_deleteEdgeFin_of_no_deg22
    (fun v ↦ by rw [edeg_obs3Graph n hn v]; omega)
    (fun _ u _ _ ⟨_, heu, _, _⟩ ↦ by rw [edeg_obs3Graph n hn u] at heu; omega) hwtp hniso
  exact (etw_le_of_weakTopMinor hdel).trans (etw_deleteEdgeFin_obs3Graph_le_three n hn e₀)

/-- Every `WeakContractStep` produces a multigraph having at least one vertex of edge-degree `2`. -/
private lemma weakContractStep_exists_edeg_two {G M : FinMultigraph}
    (hstep : WeakContractStep G M) : ∃ v : Fin M.n, edeg M.graph v = 2 := by
  rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨iso⟩⟩
  have hdeg := (contractEdge_deg22_degrees hlink hvx hex hvy hey).1
  refine ⟨iso.vertexEquiv (Quotient.mk _ x), ?_⟩
  rw [iso_edeg_eq iso]; exact hdeg

/-- Any `WeakContractStar S H` into a multigraph `H` with no vertex of edge-degree `2` must be an
isomorphism (`0` contraction steps). -/
private lemma weakContractStar_iso_of_no_edeg_two {S H : FinMultigraph}
    (hno2 : ∀ v : Fin H.n, edeg H.graph v ≠ 2) (hstar : WeakContractStar S H) :
    Nonempty (Multigraph.Iso S.graph H.graph) := by
  induction hstar with
  | of_iso e => exact ⟨e⟩
  | @step A B C hstep hrest ih =>
    exfalso
    obtain ⟨iso⟩ := ih hno2
    obtain ⟨v, hv⟩ := weakContractStep_exists_edeg_two hstep
    have hv' : edeg C.graph (iso.vertexEquiv v) = 2 := by rw [iso_edeg_eq iso]; exact hv
    exact hno2 (iso.vertexEquiv v) hv'

/-- The doubled cycles `Z_n^3` (`n ≥ 2`) form a `≤_wtp`-antichain: `Z_n^3 ≰_wtp Z_m^3` whenever
`n ≠ m`. -/
theorem not_weakTopMinor_obs3Graph_of_ne {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hne : n ≠ m) :
    ¬ WeakTopMinor (obs3Graph n hn) (obs3Graph m hm) := by
  intro hwtp
  rcases weakTopMinor_iff.mp hwtp with ⟨S, hsub, hstar⟩
  obtain ⟨iso⟩ := weakContractStar_iso_of_no_edeg_two
    (fun v ↦ by rw [edeg_obs3Graph n hn v]; omega) hstar
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨ψ, hψv, hψe⟩
  -- Compose `iso.symm` with `ψ` to get an injective hom `φ : Z_n^3 ↪ Z_m^3`.
  let φ : Multigraph.Hom (obs3Graph n hn).graph (obs3Graph m hm).graph :=
    ⟨ψ.toVertex ∘ iso.symm.vertexEquiv, ψ.toEdge ∘ iso.symm.edgeEquiv, fun e ↦ by
      rw [Function.comp_apply, ψ.map_ends, iso.symm.map_ends, Sym2.map_map]⟩
  have hφv : Function.Injective φ.toVertex := hψv.comp iso.symm.vertexEquiv.injective
  have hφe : Function.Injective φ.toEdge := hψe.comp iso.symm.edgeEquiv.injective
  -- At every `v ∈ Set.range φ.toVertex`, all `4` incident edges in `Z_m^3` lie in `range φ.toEdge`.
  have hinc_closed : ∀ (u : Fin (obs3Graph n hn).n) (e : Fin (obs3Graph m hm).m),
      (obs3Graph m hm).graph.Inc e (φ.toVertex u) → e ∈ Set.range φ.toEdge := by
    intro u e he
    have hsub_inc : φ.toEdge '' {f : Fin (obs3Graph n hn).m | (obs3Graph n hn).graph.Inc f u} ⊆
        {f : Fin (obs3Graph m hm).m | (obs3Graph m hm).graph.Inc f (φ.toVertex u)} := by
      rintro _ ⟨f, hf, rfl⟩
      change (obs3Graph m hm).graph.Inc (φ.toEdge f) (φ.toVertex u)
      rw [Multigraph.inc_iff, φ.map_ends f]
      exact Sym2.mem_map.mpr ⟨u, ((obs3Graph n hn).graph.inc_iff).mp hf, rfl⟩
    have hcard_lhs :
        (φ.toEdge '' {f : Fin (obs3Graph n hn).m | (obs3Graph n hn).graph.Inc f u}).ncard = 4 := by
      rw [Set.ncard_image_of_injective _ hφe, ← edeg_eq, edeg_obs3Graph n hn u]
    have hcard_rhs :
        ({f : Fin (obs3Graph m hm).m | (obs3Graph m hm).graph.Inc f (φ.toVertex u)}).ncard = 4 := by
      rw [← edeg_eq, edeg_obs3Graph m hm (φ.toVertex u)]
    have heq := Set.eq_of_subset_of_ncard_le hsub_inc (by omega) (Set.toFinite _)
    have he' : e ∈ φ.toEdge '' {f : Fin (obs3Graph n hn).m | (obs3Graph n hn).graph.Inc f u} := by
      rw [heq]; exact he
    rcases he' with ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  -- Since `Z_m^3` is connected, `Set.range φ.toVertex = Set.univ`, forcing `n = m`!
  have hconn : (obs3Graph m hm).graph.toSimpleGraph.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨(⟨0, by change 0 < m; omega⟩ : Fin (obs3Graph m hm).n), fun v ↦ ?_⟩
    have hstep : ∀ k (hk : k < (obs3Graph m hm).n),
        (obs3Graph m hm).graph.toSimpleGraph.Reachable
          (⟨0, by change 0 < m; omega⟩ : Fin (obs3Graph m hm).n)
          (⟨k, hk⟩ : Fin (obs3Graph m hm).n) := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ d ih =>
        intro hd
        have hd' : d + 1 < m := hd
        have hadj : (obs3Graph m hm).graph.toSimpleGraph.Adj
            (⟨d, by change d < m; omega⟩ : Fin (obs3Graph m hm).n)
            (⟨d + 1, hd⟩ : Fin (obs3Graph m hm).n) := by
          rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff]
          refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
            (⟨2 * d, by change 2 * d < 2 * m; omega⟩ : Fin (obs3Graph m hm).m), ?_⟩
          change obs3Ends m hm ⟨2 * d, by omega⟩ = _
          dsimp only [obs3Ends]
          refine congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext (by dsimp only; omega)) (Fin.ext ?_)
          dsimp only; rw [show 2 * d / 2 = d by omega, Nat.mod_eq_of_lt hd']
        exact (ih (by change d < m; omega)).trans hadj.reachable
    exact hstep v.1 v.isLt
  have hsurj : Function.Surjective φ.toVertex := by
    intro w
    by_contra hwn
    obtain ⟨p⟩ := hconn (φ.toVertex (⟨0, by omega⟩ : Fin n)) w
    obtain ⟨a, ⟨u, hua⟩, b, hbn, _, hab⟩ :=
      walk_exists_exit_edge (A := Set.range φ.toVertex) p ⟨(⟨0, by omega⟩ : Fin n), rfl⟩ hwn
    rcases ((obs3Graph m hm).graph.adj_iff).mp ((Multigraph.toSimpleGraph_adj _).mp hab) with
      ⟨_, e, he⟩
    have hlink : (obs3Graph m hm).graph.IsLink e a b := ((obs3Graph m hm).graph.isLink_iff).mpr he
    have he_in : e ∈ Set.range φ.toEdge :=
      hinc_closed u e (hua ▸ ((obs3Graph m hm).graph.inc_iff).mpr hlink.left_mem)
    rcases he_in with ⟨f, rfl⟩
    have hb_mem : b ∈ Sym2.map φ.toVertex ((obs3Graph n hn).graph.ends f) := by
      rw [← φ.map_ends f]; exact hlink.right_mem
    rcases Sym2.mem_map.mp hb_mem with ⟨t, _, ht⟩
    exact hbn ⟨t, ht⟩
  have hcard := Fintype.card_of_bijective ⟨hφv, hsurj⟩
  simp only [Fintype.card_fin] at hcard
  exact hne hcard

/-- Distinct doubled cycles `Z_n^3` and `Z_m^3` (`n ≠ m`) are non-isomorphic. -/
theorem not_iso_obs3Graph_of_ne {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hne : n ≠ m) :
    ¬ Nonempty (Multigraph.Iso (obs3Graph n hn).graph (obs3Graph m hm).graph) :=
  fun ⟨iso⟩ ↦ not_weakTopMinor_obs3Graph_of_ne hn hm hne (WeakTopMinor.of_iso iso)

/-- **Lemma 1** (`arXiv:2112.07524`, Section 3):
The obstruction set `obs_3` is infinite — in fact, `obs3Graph (k + 2)` (`k : ℕ`) gives an infinite
pairwise `≤_wtp`-incomparable (and hence pairwise non-isomorphic) family inside `obs_3`. -/
theorem infinite_etwObstruction_three :
    ∃ f : ℕ → FinMultigraph,
      (∀ k, etwObstruction 3 (f k)) ∧
      (∀ i j, i ≠ j → ¬ WeakTopMinor (f i) (f j)) ∧
      (∀ i j, i ≠ j → ¬ Nonempty (Multigraph.Iso (f i).graph (f j).graph)) :=
  ⟨fun k ↦ obs3Graph (k + 2) (by omega),
   fun k ↦ etwObstruction_three_obs3Graph (k + 2) (by omega),
   fun _ _ hne ↦ not_weakTopMinor_obs3Graph_of_ne (by omega) (by omega) (by omega),
   fun _ _ hne ↦ not_iso_obs3Graph_of_ne (by omega) (by omega) (by omega)⟩

end Lemma1

end Papers.arxiv_2112_07524
