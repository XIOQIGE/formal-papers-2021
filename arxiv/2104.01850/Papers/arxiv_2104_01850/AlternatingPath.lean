module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.BackupDefs

/-!
# Alternating-Path Characterization of DFR Backup Positions

This module formalizes the alternating-path characterization of dilation-freeness-recovering (DFR)
backup positions (Theorem 1, ``) from Section IV
of Guo, Karaca, Azhdari, Kamgarpour, and Ferrari-Trecate (`arXiv:2104.01850`) under standard Lean
axioms.

## Main declarations

* `IsBackupAlternatingPath`, `isBackupAlternatingPath_def`: step-list encoding of an
  $M_0$-alternating path in $\mathcal{H}_b(S)$ from `rightState v_off` to `rightState v`.
* `theorem1_dfrBackup_iff_alternatingPath`: equivalence between `IsDFRBackup D S v_off v` and the
  existence of a right-covering matching `M₀` of `auxBipartiteGraph D S` (in cardinality form)
  together with an `M₀`-alternating path from `rightState v_off` to `rightState v`.
* `theorem1_dfrBackup_iff_alternatingPath_of_not_rightPerfect`: Theorem 1 restated verbatim in
  terms of `IsRightPerfectMatching`.

## Source correspondence

* `root.tex`, Section IV (``):
  * Theorem 1 (``, `root.tex` lines 425–435):
    `IsBackupAlternatingPath`, `theorem1_dfrBackup_iff_alternatingPath`, and
    `theorem1_dfrBackup_iff_alternatingPath_of_not_rightPerfect`.

## Formalization notes

None.
-/

public section

open Finset Function Relation SimpleGraph

namespace Papers.arxiv_2104_01850

/-! ### Theorem 1: Alternating-path characterization of DFR backups -/

section Theorem1
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An $M_0$-alternating path $p = (v'_{\mathrm{off}}, v_{p_1}, v'_{p_2}, \dots, v_{p_r}, v')$
in $\mathcal{H}_b(S)$ from `rightState v_off` to `rightState v`, encoded by the nonempty list
`steps = [(p₁, q₁), ..., (p_r, q_r)]` ($r \ge 1$) of intermediate left/right pairs with $q_0 =
v_{\mathrm{off}}$, $q_r = v$, pairwise distinct $p_i$ and pairwise distinct $q_i$, unmatched
edges $(v'_{q_{i-1}}, v_{p_i}) \in E(\mathcal{H}_b(S)) \setminus E(M_0)$, and matched edges
$(v_{p_i}, v'_{q_i}) \in E(M_0)$. -/
def IsBackupAlternatingPath (D : Digraph V) (S : Finset V)
    (M₀ : (auxBipartiteGraph D S).Subgraph) (v_off v : V) (steps : List (V × V)) : Prop :=
  ∃ hne : steps ≠ [],
    (steps.getLast hne).2 = v ∧
    (steps.map Prod.fst).Nodup ∧
    (v_off :: steps.map Prod.snd).Nodup ∧
    ∀ i : Fin steps.length,
      let q_prev := if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2
      (auxBipartiteGraph D S).Adj (rightState q_prev) (leftState (steps[i]).1) ∧
      ¬ M₀.Adj (rightState q_prev) (leftState (steps[i]).1) ∧
      M₀.Adj (leftState (steps[i]).1) (rightState (steps[i]).2)

omit [Fintype V] [DecidableEq V] in
/-- Definitional unfolding of `IsBackupAlternatingPath`. -/
lemma isBackupAlternatingPath_def (D : Digraph V) (S : Finset V)
    (M₀ : (auxBipartiteGraph D S).Subgraph) (v_off v : V) (steps : List (V × V)) :
    IsBackupAlternatingPath D S M₀ v_off v steps =
      (∃ hne : steps ≠ [],
        (steps.getLast hne).2 = v ∧
        (steps.map Prod.fst).Nodup ∧
        (v_off :: steps.map Prod.snd).Nodup ∧
        ∀ i : Fin steps.length,
          let q_prev := if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2
          (auxBipartiteGraph D S).Adj (rightState q_prev) (leftState (steps[i]).1) ∧
          ¬ M₀.Adj (rightState q_prev) (leftState (steps[i]).1) ∧
          M₀.Adj (leftState (steps[i]).1) (rightState (steps[i]).2)) := by
  unfold IsBackupAlternatingPath; rfl

omit [DecidableEq V] in
/-- Extract the right-partner map `f : V → V ⊕ V` from a right-covering matching `M` of
`auxBipartiteGraph D S`. -/
private theorem exists_rightPartner_of_perfectMatching {D : Digraph V} {S : Finset V}
    {M : (auxBipartiteGraph D S).Subgraph} (hM : M.IsMatching)
    (hcard : matchingEdgeCard D S M = Fintype.card V) :
    ∃ f : V → V ⊕ V, Injective f ∧
      ∀ u : V, M.Adj (.inl (f u)) (rightState u) := by
  classical
  let U : Finset V := Finset.univ.filter fun j : V ↦ rightState j ∈ M.verts
  have hex : ∀ j ∈ U, ∃ x : V ⊕ V, M.Adj (.inl x) (rightState j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨z, hz, -⟩ := hM hj.2
    rcases z with x | j'
    · exact ⟨x, hz.symm⟩
    · rw [← rightState_def] at hz
      exact (not_auxBipartiteGraph_adj_rightState D S j j' (M.adj_sub hz)).elim
  choose f₀ hf₀ using fun u : U ↦ hex u.1 u.2
  have hinj₀ : Injective f₀ := by
    intro u₁ u₂ hfeq
    have h1 := hf₀ u₁
    have h2 := hfeq ▸ hf₀ u₂
    exact Subtype.ext (rightState_injective (hM.eq_of_adj_left h1 h2))
  have hbij : Set.BijOn (fun u : U ↦ s((Sum.inl (f₀ u) : AuxVert V), rightState u.1))
      Set.univ M.edgeSet := by
    refine ⟨fun u _ ↦ M.mem_edgeSet.mpr (hf₀ u), fun u₁ _ u₂ _ h ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Sym2.eq_iff] at h
      rcases h with ⟨-, hr⟩ | ⟨h₁, -⟩
      · exact Subtype.ext (rightState_injective hr)
      · rw [rightState_def] at h₁
        cases h₁
    · induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet] at he
        have hadj := M.adj_sub he
        rcases x with a | j
        · rcases y with b | j'
          · exact (not_auxBipartiteGraph_adj_inl D S a b hadj).elim
          · rw [← rightState_def] at he ⊢
            have hj' : j' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.edge_vert he.symm⟩
            have huniq := Sum.inl.inj (hM.eq_of_adj_right he (hf₀ ⟨j', hj'⟩))
            subst huniq
            exact ⟨⟨j', hj'⟩, Set.mem_univ _, rfl⟩
        · rcases y with b | j'
          · rw [← rightState_def] at he ⊢
            have hj : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.edge_vert he⟩
            have huniq := Sum.inl.inj (hM.eq_of_adj_right he.symm (hf₀ ⟨j, hj⟩))
            subst huniq
            exact ⟨⟨j, hj⟩, Set.mem_univ _, Sym2.eq_swap⟩
          · rw [← rightState_def, ← rightState_def] at hadj
            exact (not_auxBipartiteGraph_adj_rightState D S j j' hadj).elim
  have hUcard : U.card = Fintype.card V := by
    rw [← hcard, matchingEdgeCard_def, ← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U hUcard
  refine ⟨fun u ↦ f₀ ⟨u, hUuniv ▸ Finset.mem_univ u⟩,
    fun u₁ u₂ h ↦ Subtype.mk.inj (hinj₀ h),
    fun u ↦ hf₀ ⟨u, hUuniv ▸ Finset.mem_univ u⟩⟩

omit [DecidableEq V] in
/-- Construct a right-covering matching of cardinality `Fintype.card V` in
`auxBipartiteGraph D S` from an injective right-partner map `f : V → V ⊕ V`. -/
private theorem exists_perfectMatching_of_rightPartner {D : Digraph V} {S : Finset V}
    (f : V → V ⊕ V) (hinj : Injective f)
    (hadj : ∀ u : V, (auxBipartiteGraph D S).Adj (.inl (f u)) (rightState u)) :
    ∃ M : (auxBipartiteGraph D S).Subgraph,
      M.IsMatching ∧ matchingEdgeCard D S M = Fintype.card V := by
  let M : (auxBipartiteGraph D S).Subgraph :=
    { verts := (Set.range fun u : V ↦ (Sum.inl (f u) : AuxVert V)) ∪
               (Set.range fun u : V ↦ rightState u)
      Adj := fun x y ↦
        (∃ u : V, x = .inl (f u) ∧ y = rightState u) ∨
        (∃ u : V, x = rightState u ∧ y = .inl (f u))
      adj_sub := by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact hadj u
        · exact (hadj u).symm
      edge_vert := by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact .inl ⟨u, rfl⟩
        · exact .inr ⟨u, rfl⟩
      symm := ⟨by
        rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
        · exact .inr ⟨u, rfl, rfl⟩
        · exact .inl ⟨u, rfl, rfl⟩⟩ }
  have hM : M.IsMatching := by
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · refine ⟨rightState u, Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, rfl⟩ | ⟨u', h2, _⟩)
      · rw [hinj (Sum.inl.inj h1)]
      · rw [rightState_def] at h2
        cases h2
    · refine ⟨.inl (f u), Or.inr ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, _⟩ | ⟨u', h2, rfl⟩)
      · dsimp only at h1
        rw [rightState_def] at h1
        cases h1
      · rw [rightState_injective h2]
  have hbij : Set.BijOn (fun u : V ↦ s((Sum.inl (f u) : AuxVert V), rightState u))
      Set.univ M.edgeSet := by
    refine ⟨fun u _ ↦ M.mem_edgeSet.mpr (Or.inl ⟨u, rfl, rfl⟩), fun u₁ _ u₂ _ h ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Sym2.eq_iff] at h
      rcases h with ⟨-, hr⟩ | ⟨h₁, -⟩
      · exact rightState_injective hr
      · rw [rightState_def] at h₁
        cases h₁
    · induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet] at he
        rcases he with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · exact ⟨u, Set.mem_univ u, rfl⟩
        · exact ⟨u, Set.mem_univ u, Sym2.eq_swap⟩
  refine ⟨M, hM, ?_⟩
  rw [matchingEdgeCard_def, ← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- When `(D, S \ {v_off})` is not dilation-free, any right-covering matching partner map `f₀` of
`auxBipartiteGraph D S` must match `rightState v_off` to `leftAct v_off`. -/
private theorem rightPartner_voff_eq_inr {D : Digraph V} {S : Finset V} {v_off : V}
    (hnot_df_erase : ¬ IsDilationFree D (S.erase v_off))
    {M₀ : (auxBipartiteGraph D S).Subgraph}
    {f₀ : V → V ⊕ V} (hf₀_inj : Injective f₀)
    (hf₀_adj : ∀ u : V, M₀.Adj (.inl (f₀ u)) (rightState u)) :
    f₀ v_off = .inr v_off := by
  by_contra hne_inr
  apply hnot_df_erase
  rw [isDilationFree_iff_maxMatchingCard_eq]
  have hadj_erase : ∀ u : V,
      (auxBipartiteGraph D (S.erase v_off)).Adj (.inl (f₀ u)) (rightState u) := by
    intro u
    have hadju := M₀.adj_sub (hf₀_adj u)
    rcases hfu : f₀ u with w | k
    · rw [hfu] at hadju
      rw [← leftState_def] at hadju ⊢
      exact (auxBipartiteGraph_adj_leftState_rightState D (S.erase v_off) w u).mpr
        ((auxBipartiteGraph_adj_leftState_rightState D S w u).mp hadju)
    · rw [hfu] at hadju
      rw [← leftAct_def] at hadju ⊢
      obtain ⟨hkS, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k u).mp hadju
      have hku : k ≠ v_off := fun heq ↦ hne_inr (heq ▸ hfu)
      exact (auxBipartiteGraph_adj_leftAct_rightState D (S.erase v_off) k k).mpr
        ⟨Finset.mem_erase.mpr ⟨hku, hkS⟩, rfl⟩
  obtain ⟨M₁, hM₁, hM₁card⟩ :=
    exists_perfectMatching_of_rightPartner f₀ hf₀_inj hadj_erase
  exact le_antisymm (maxMatchingCard_le_card D (S.erase v_off))
    (hM₁card ▸ le_maxMatchingCard hM₁)

/-- Inductive walk construction for Theorem 1 necessity: builds a vertex-disjoint alternating
sequence from `v_off` until reaching `v` (or exceeding `k` steps). -/
private lemma exists_backupWalk {D : Digraph V} {S : Finset V} {v_off v : V}
    (hlost : maxMatchingCard D (S.erase v_off) < Fintype.card V)
    (hne_v : v ≠ v_off)
    {M₀ : (auxBipartiteGraph D S).Subgraph}
    {f₀ : V → V ⊕ V} (hf₀_inj : Injective f₀)
    (hf₀_adj : ∀ u : V, M₀.Adj (.inl (f₀ u)) (rightState u))
    (hf₀_voff : f₀ v_off = .inr v_off)
    {M₂ : (auxBipartiteGraph D (insert v (S.erase v_off))).Subgraph} (hM₂ : M₂.IsMatching)
    {f₂ : V → V ⊕ V} (hf₂_inj : Injective f₂)
    (hf₂_adj : ∀ u : V, M₂.Adj (.inl (f₂ u)) (rightState u)) :
    ∀ k : ℕ,
      ∃ steps : List (V × V),
        (steps.map Prod.fst).Nodup ∧
        (v_off :: steps.map Prod.snd).Nodup ∧
        (∀ i : Fin steps.length,
          let q_prev := if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2
          f₂ q_prev = .inl (steps[i]).1 ∧ f₀ (steps[i]).2 = .inl (steps[i]).1) ∧
        ((∃ hne : steps ≠ [], (steps.getLast hne).2 = v) ∨ k ≤ steps.length) := by
  classical
  let S' := insert v (S.erase v_off)
  intro k
  induction k with
  | zero =>
    refine ⟨[], List.nodup_nil, List.nodup_singleton v_off, fun i ↦ i.elim0,
      Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨steps, hp_nodup, hq_nodup, hstep_rel, hdone⟩ := ih
    rcases hdone with hfound | hlen
    · exact ⟨steps, hp_nodup, hq_nodup, hstep_rel, Or.inl hfound⟩
    · let q_cur : V := if hne : steps ≠ [] then (steps.getLast hne).2 else v_off
      by_cases hq_eq_v : q_cur = v
      · by_cases hne : steps ≠ []
        · have hlast : (steps.getLast hne).2 = v := by simpa [q_cur, hne] using hq_eq_v
          exact ⟨steps, hp_nodup, hq_nodup, hstep_rel, Or.inl ⟨hne, hlast⟩⟩
        · push Not at hne
          have hv_eq : v_off = v := by simpa [q_cur, hne] using hq_eq_v
          exact (hne_v hv_eq.symm).elim
      · let pathSet : Finset V := (v_off :: steps.map Prod.snd).toFinset
        have hpath_step : ∀ x ∈ pathSet,
            x = q_cur ∨ ∃ i : Fin steps.length,
              f₂ x = .inl (steps[i]).1 ∧ f₀ (steps[i]).2 = .inl (steps[i]).1 ∧
              (steps[i]).2 ∈ pathSet := by
          intro x hx
          rw [List.mem_toFinset, List.mem_cons] at hx
          rcases hx with rfl | hx_snd
          · by_cases hne_st : steps = []
            · exact Or.inl (by simp [q_cur, hne_st])
            · have hpos : 0 < steps.length := List.length_pos_of_ne_nil hne_st
              obtain ⟨hf₂_0, hf₀_0⟩ := hstep_rel ⟨0, hpos⟩
              exact Or.inr ⟨⟨0, hpos⟩, hf₂_0, hf₀_0, List.mem_toFinset.mpr
                (List.mem_cons_of_mem _
                  (List.mem_map.mpr ⟨steps[0], List.getElem_mem hpos, rfl⟩))⟩
          · obtain ⟨⟨p, q⟩, hpq_mem, rfl⟩ := List.mem_map.mp hx_snd
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpq_mem
            have hq_idx : (steps[idx]).2 = q := congrArg Prod.snd hget
            by_cases hlast_idx : idx + 1 = steps.length
            · left
              have hne_st : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hgl : steps.getLast hne_st = steps[steps.length - 1] :=
                List.getLast_eq_getElem hne_st
              have hidx_eq : idx = steps.length - 1 := by omega
              simp [q_cur, hne_st, hgl, ← hidx_eq, hq_idx]
            · right
              have hidx1 : idx + 1 < steps.length := by omega
              obtain ⟨hf₂_i, hf₀_i⟩ := hstep_rel ⟨idx + 1, hidx1⟩
              dsimp only at hf₂_i
              have hprev : (if _h0 : idx + 1 = 0 then v_off else (steps[idx + 1 - 1]).2) = q := by
                simp [hq_idx]
              rw [hprev] at hf₂_i
              exact ⟨⟨idx + 1, hidx1⟩, hf₂_i, hf₀_i, List.mem_toFinset.mpr
                (List.mem_cons_of_mem _
                  (List.mem_map.mpr ⟨steps[idx + 1], List.getElem_mem hidx1, rfl⟩))⟩
        have hcontra_no_f₀ : (∀ u ∉ pathSet, f₀ u ≠ f₂ q_cur) → False := by
          intro hno_f₀
          let f_bad : V → V ⊕ V := fun u ↦ if u ∈ pathSet then f₂ u else f₀ u
          have hf_bad_inj : Injective f_bad := by
            intro u₁ u₂ heq
            dsimp only [f_bad] at heq
            have hcross : ∀ {x u : V}, x ∈ pathSet → u ∉ pathSet → f₂ x = f₀ u → False := by
              intro x u hx hu hxu
              rcases hpath_step x hx with rfl | ⟨i, hf₂_i, hf₀_i, hi_mem⟩
              · exact hno_f₀ u hu hxu.symm
              · rw [hf₂_i, ← hf₀_i] at hxu
                exact hu (hf₀_inj hxu.symm ▸ hi_mem)
            split_ifs at heq with hu₁ hu₂ hu₂
            · exact hf₂_inj heq
            · exact (hcross hu₁ hu₂ heq).elim
            · exact (hcross hu₂ hu₁ heq.symm).elim
            · exact hf₀_inj heq
          have hadj_bad : ∀ u : V,
              (auxBipartiteGraph D (S.erase v_off)).Adj (.inl (f_bad u)) (rightState u) := by
            intro u
            dsimp only [f_bad]
            split_ifs with hu
            · have hadj₂ := M₂.adj_sub (hf₂_adj u)
              rcases hfu : f₂ u with w | a
              · rw [hfu] at hadj₂
                rw [← leftState_def] at hadj₂ ⊢
                exact (auxBipartiteGraph_adj_leftState_rightState D (S.erase v_off) w u).mpr
                  ((auxBipartiteGraph_adj_leftState_rightState D S' w u).mp hadj₂)
              · rw [hfu] at hadj₂
                rw [← leftAct_def] at hadj₂ ⊢
                obtain ⟨haS', rfl⟩ :=
                  (auxBipartiteGraph_adj_leftAct_rightState D S' a u).mp hadj₂
                have hau : a ≠ v := by
                  rcases hpath_step a hu with rfl | ⟨i, hf₂_i, -⟩
                  · exact hq_eq_v
                  · rw [hf₂_i] at hfu; cases hfu
                exact (auxBipartiteGraph_adj_leftAct_rightState D (S.erase v_off) a a).mpr
                  ⟨(Finset.mem_insert.mp haS').resolve_left hau, rfl⟩
            · have hadj₀ := M₀.adj_sub (hf₀_adj u)
              rcases hfu : f₀ u with w | a
              · rw [hfu] at hadj₀
                rw [← leftState_def] at hadj₀ ⊢
                exact (auxBipartiteGraph_adj_leftState_rightState D (S.erase v_off) w u).mpr
                  ((auxBipartiteGraph_adj_leftState_rightState D S w u).mp hadj₀)
              · rw [hfu] at hadj₀
                rw [← leftAct_def] at hadj₀ ⊢
                obtain ⟨haS, rfl⟩ :=
                  (auxBipartiteGraph_adj_leftAct_rightState D S a u).mp hadj₀
                have ha_ne : a ≠ v_off := fun heq ↦
                  hu (List.mem_toFinset.mpr (heq ▸ List.mem_cons_self))
                exact (auxBipartiteGraph_adj_leftAct_rightState D (S.erase v_off) a a).mpr
                  ⟨Finset.mem_erase.mpr ⟨ha_ne, haS⟩, rfl⟩
          obtain ⟨M₁, hM₁, hM₁card⟩ :=
            exists_perfectMatching_of_rightPartner f_bad hf_bad_inj hadj_bad
          have hle := le_maxMatchingCard hM₁
          rw [hM₁card] at hle
          omega
        have hf₂_q : ∃ p_next : V, f₂ q_cur = .inl p_next := by
          rcases hq : f₂ q_cur with p_next | act_q
          · exact ⟨p_next, rfl⟩
          · exfalso
            have hadj₂ := M₂.adj_sub (hf₂_adj q_cur)
            rw [hq, ← leftAct_def] at hadj₂
            obtain ⟨_, rfl⟩ :=
              (auxBipartiteGraph_adj_leftAct_rightState D S' act_q q_cur).mp hadj₂
            refine hcontra_no_f₀ fun u hu hfu ↦ ?_
            rw [hq] at hfu
            have hadj₀ := M₀.adj_sub (hf₀_adj u)
            rw [hfu, ← leftAct_def] at hadj₀
            obtain ⟨-, rfl⟩ :=
              (auxBipartiteGraph_adj_leftAct_rightState D S q_cur u).mp hadj₀
            have hq_mem : q_cur ∈ pathSet := by
              dsimp only [pathSet, q_cur]
              rw [List.mem_toFinset]
              split_ifs with hne
              · exact List.mem_cons_of_mem _
                  (List.mem_map.mpr ⟨steps.getLast hne, List.getLast_mem hne, rfl⟩)
              · exact List.mem_cons_self
            exact hu hq_mem
        obtain ⟨p_next, hp_next⟩ := hf₂_q
        have hp_not_mem : p_next ∉ steps.map Prod.fst := by
          intro hmem
          obtain ⟨⟨p, q⟩, hpq_mem, hp_eq⟩ := List.mem_map.mp hmem
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpq_mem
          have hp_idx : (steps[idx]).1 = p := congrArg Prod.fst hget
          let q_prev := if _h0 : idx = 0 then v_off else (steps[idx - 1]).2
          have hf₂_prev : f₂ q_prev = .inl p := by
            rw [← hp_idx]
            exact (hstep_rel ⟨idx, hidx⟩).1
          have hq_eq : q_cur = q_prev := hf₂_inj (hp_next.trans (hp_eq ▸ hf₂_prev.symm))
          have hne_st : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hgl : steps.getLast hne_st = steps[steps.length - 1] :=
            List.getLast_eq_getElem hne_st
          have hqcur_def : q_cur = (steps[steps.length - 1]).2 := by simp [q_cur, hne_st, hgl]
          dsimp only [q_prev] at hq_eq
          split_ifs at hq_eq with h0
          · exact (List.nodup_cons.mp hq_nodup).1 (hq_eq ▸ hqcur_def ▸ List.mem_map.mpr
              ⟨steps[steps.length - 1],
                List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hne_st) Nat.one_pos), rfl⟩)
          · have hnodup_snd :=
              (List.nodup_iff_injective_getElem).mp (List.nodup_cons.mp hq_nodup).2
            have hidx1_lt : idx - 1 < (steps.map Prod.snd).length := by
              rw [List.length_map]; omega
            have hlast_lt : steps.length - 1 < (steps.map Prod.snd).length := by
              rw [List.length_map]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne_st) Nat.one_pos
            have heq_elem : (steps.map Prod.snd)[idx - 1] =
                (steps.map Prod.snd)[steps.length - 1] := by
              simp only [List.getElem_map]
              exact hq_eq.symm.trans hqcur_def
            have hfin_eq : (⟨idx - 1, hidx1_lt⟩ : Fin (steps.map Prod.snd).length) =
                ⟨steps.length - 1, hlast_lt⟩ := hnodup_snd heq_elem
            have := Fin.mk.inj hfin_eq
            omega
        have hex_q_next : ∃ q_next : V, f₀ q_next = .inl p_next := by
          by_contra hno_q
          push Not at hno_q
          exact hcontra_no_f₀ fun u _ hfu ↦ hno_q u (hfu.trans hp_next)
        obtain ⟨q_next, hq_next⟩ := hex_q_next
        have hq_next_not_mem : q_next ∉ v_off :: steps.map Prod.snd := by
          intro hmem
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem_snd
          · rw [hf₀_voff] at hq_next; cases hq_next
          · obtain ⟨⟨p, q⟩, hpq_mem, rfl⟩ := List.mem_map.mp hmem_snd
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpq_mem
            have hq_idx : (steps[idx]).2 = q := congrArg Prod.snd hget
            have hf₀_q : f₀ q = .inl (steps[idx]).1 := by
              rw [← hq_idx]; exact (hstep_rel ⟨idx, hidx⟩).2
            have hp_eq : p_next = (steps[idx]).1 := Sum.inl.inj (hq_next.symm.trans hf₀_q)
            exact hp_not_mem (hp_eq ▸ List.mem_map.mpr
              ⟨steps[idx], List.getElem_mem hidx, rfl⟩)
        let steps' := steps ++ [(p_next, q_next)]
        have hp_nodup' : (steps'.map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          exact ⟨hp_nodup, List.nodup_singleton p_next, fun x hx y hy hxy ↦
            hp_not_mem (by rw [List.mem_singleton] at hy; subst hy hxy; exact hx)⟩
        have hq_nodup' : (v_off :: steps'.map Prod.snd).Nodup := by
          rw [List.map_append, List.map_singleton, ← List.cons_append, List.nodup_append]
          exact ⟨hq_nodup, List.nodup_singleton q_next, fun x hx y hy hxy ↦
            hq_next_not_mem (by rw [List.mem_singleton] at hy; subst hy hxy; exact hx)⟩
        refine ⟨steps', hp_nodup', hq_nodup', ?_, Or.inr (by simp [steps']; omega)⟩
        intro i
        have hi_lt : i.1 < steps'.length := i.2
        simp only [steps', List.length_append, List.length_singleton] at hi_lt
        by_cases hilt : i.1 < steps.length
        · have hget_i : steps'[i.1] = steps[i.1] := List.getElem_append_left hilt
          have hprev_eq : (if _h0 : i.1 = 0 then v_off else (steps'[i.1 - 1]).2) =
              (if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2) := by
            split_ifs with h0
            · rfl
            · have hget_prev : steps'[i.1 - 1] = steps[i.1 - 1] :=
                List.getElem_append_left (by omega)
              simp [hget_prev]
          change f₂ (if _h0 : i.1 = 0 then v_off else (steps'[i.1 - 1]).2) = .inl (steps'[i.1]).1 ∧
            f₀ (steps'[i.1]).2 = .inl (steps'[i.1]).1
          rw [hprev_eq, hget_i]
          exact hstep_rel ⟨i.1, hilt⟩
        · have hieq : i.1 = steps.length := by omega
          have hget_i : steps'[i.1] = (p_next, q_next) := by simp [steps', hieq]
          have hprev_eq : (if _h0 : i.1 = 0 then v_off else (steps'[i.1 - 1]).2) = q_cur := by
            split_ifs with h0
            · have hnil : steps = [] := List.length_eq_zero_iff.mp (by omega)
              simp [q_cur, hnil]
            · have hne_st : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hget_prev : steps'[i.1 - 1] = steps[steps.length - 1] := by
                have hlt_p : steps.length - 1 < steps.length :=
                  Nat.sub_lt (List.length_pos_of_ne_nil hne_st) Nat.one_pos
                have h1 : steps'[steps.length - 1] = steps[steps.length - 1] :=
                  List.getElem_append_left hlt_p
                simpa [hieq] using h1
              have hgl : steps.getLast hne_st = steps[steps.length - 1] :=
                List.getLast_eq_getElem hne_st
              simp [q_cur, hne_st, hgl, hget_prev]
          change f₂ (if _h0 : i.1 = 0 then v_off else (steps'[i.1 - 1]).2) = .inl (steps'[i.1]).1 ∧
            f₀ (steps'[i.1]).2 = .inl (steps'[i.1]).1
          rw [hprev_eq, hget_i]
          exact ⟨hp_next, hq_next⟩

/-- Necessity direction of Theorem 1: if $v \neq v_{\mathrm{off}}$ is a DFR backup for
$v_{\mathrm{off}}$, then any right-covering matching $m_0$ in $\mathcal{H}_b(S)$ admits an
$m_0$-alternating path from $v'_{\mathrm{off}}$ to $v'$. -/
private theorem isDFRBackup_imp_alternatingPath {D : Digraph V} {K : ℕ} {S : Finset V}
    {v_off v : V}
    (hS : DilationFeasible D K S)
    (hlost : maxMatchingCard D (S.erase v_off) < Fintype.card V)
    (hne_v : v ≠ v_off) (hdfr : IsDFRBackup D S v_off v) :
    ∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
      M₀.IsMatching ∧ matchingEdgeCard D S M₀ = Fintype.card V ∧
      ∃ steps : List (V × V), IsBackupAlternatingPath D S M₀ v_off v steps := by
  classical
  have hS_df : IsDilationFree D S := (dilationFeasible_def D K S ▸ hS).2
  have hnot_df_erase : ¬ IsDilationFree D (S.erase v_off) := by
    rw [isDilationFree_iff_maxMatchingCard_eq]
    omega
  obtain ⟨M₀, hM₀, hM₀card⟩ := exists_maxMatching D S
  have hM₀_full : matchingEdgeCard D S M₀ = Fintype.card V :=
    hM₀card.trans ((isDilationFree_iff_maxMatchingCard_eq D S).mp hS_df)
  obtain ⟨f₀, hf₀_inj, hf₀_adj⟩ := exists_rightPartner_of_perfectMatching hM₀ hM₀_full
  have hf₀_voff : f₀ v_off = .inr v_off :=
    rightPartner_voff_eq_inr hnot_df_erase hf₀_inj hf₀_adj
  let S' := insert v (S.erase v_off)
  have hdf' : IsDilationFree D S' := (isDFRBackup_def D S v_off v ▸ hdfr)
  obtain ⟨M₂, hM₂, hM₂card⟩ := exists_maxMatching D S'
  have hM₂_full : matchingEdgeCard D S' M₂ = Fintype.card V :=
    hM₂card.trans ((isDilationFree_iff_maxMatchingCard_eq D S').mp hdf')
  obtain ⟨f₂, hf₂_inj, hf₂_adj⟩ := exists_rightPartner_of_perfectMatching hM₂ hM₂_full
  obtain ⟨steps, hp_nodup, hq_nodup, hstep_rel, hdone⟩ :=
    exists_backupWalk hlost hne_v hf₀_inj hf₀_adj hf₀_voff hM₂ hf₂_inj hf₂_adj
      (Fintype.card V + 1)
  have hfound : ∃ hne : steps ≠ [], (steps.getLast hne).2 = v := by
    rcases hdone with h | hlen
    · exact h
    · exfalso
      have hcard_le : (v_off :: steps.map Prod.snd).length ≤ Fintype.card V :=
        hq_nodup.length_le_card
      simp at hcard_le
      omega
  obtain ⟨hne, hlast⟩ := hfound
  refine ⟨M₀, hM₀, hM₀_full, steps, hne, hlast, hp_nodup, hq_nodup, fun i ↦ ?_⟩
  obtain ⟨hf₂_i, hf₀_i⟩ := hstep_rel i
  let q_prev := if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2
  have hadj_unmatched :
      (auxBipartiteGraph D S).Adj (rightState q_prev) (leftState (steps[i]).1) := by
    have hadj₂ := M₂.adj_sub (hf₂_adj q_prev)
    rw [hf₂_i, ← leftState_def] at hadj₂
    exact ((auxBipartiteGraph_adj_leftState_rightState D S (steps[i]).1 q_prev).mpr
      ((auxBipartiteGraph_adj_leftState_rightState D S' (steps[i]).1 q_prev).mp hadj₂)).symm
  have hadj_matched : M₀.Adj (leftState (steps[i]).1) (rightState (steps[i]).2) := by
    have h := hf₀_adj (steps[i]).2
    rwa [hf₀_i, ← leftState_def] at h
  have hnot_M₀ : ¬ M₀.Adj (rightState q_prev) (leftState (steps[i]).1) := by
    intro hadj_bad
    have hq_eq : rightState q_prev = rightState (steps[i]).2 :=
      hM₀.eq_of_adj_left hadj_bad.symm hadj_matched
    have hq_val : q_prev = (steps[i]).2 := rightState_injective hq_eq
    rw [List.nodup_iff_injective_getElem] at hq_nodup
    dsimp only [q_prev] at hq_val
    split_ifs at hq_val with h0
    · have hfin := hq_nodup (a₁ := ⟨0, Nat.zero_lt_succ _⟩) (a₂ := ⟨i.1 + 1, by simp⟩)
        (by simp [hq_val])
      exact absurd (Fin.mk.inj hfin) (by omega)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hfin := hq_nodup (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨i.1 + 1, by simp⟩)
        (by simp [hm]; simpa [hm] using hq_val)
      exact absurd (Fin.mk.inj hfin) (by omega)
  exact ⟨hadj_unmatched, hnot_M₀, hadj_matched⟩

/-- **Theorem 1 (``)**:
Let $S \in \mathcal{C}_K$, $v_{\mathrm{off}} \in S$, and suppose dilation-freeness is lost when
$v_{\mathrm{off}}$ goes offline ($\bar{m}(S \setminus \{v_{\mathrm{off}}\}) < |V|$). Then a node
$v \neq v_{\mathrm{off}}$ is a DFR backup for $v_{\mathrm{off}}$ if and only if there exist a
right-covering matching $m_0$ in $\mathcal{H}_b(S)$ and an $m_0$-alternating path from
$v'_{\mathrm{off}}$ to $v'$. -/
theorem theorem1_dfrBackup_iff_alternatingPath {D : Digraph V} {K : ℕ} {S : Finset V}
    {v_off v : V}
    (hS : DilationFeasible D K S) (_hv_off : v_off ∈ S)
    (hlost : maxMatchingCard D (S.erase v_off) < Fintype.card V)
    (hne_v : v ≠ v_off) :
    IsDFRBackup D S v_off v ↔
      ∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
        M₀.IsMatching ∧ matchingEdgeCard D S M₀ = Fintype.card V ∧
        ∃ steps : List (V × V), IsBackupAlternatingPath D S M₀ v_off v steps := by
  classical
  constructor
  · exact isDFRBackup_imp_alternatingPath hS hlost hne_v
  · -- Sufficiency: an alternating path from v'_off to v' yields a right-covering matching in
    -- H_b(S')
    rintro ⟨M₀, hM₀, hM₀_full, steps, hne, hlast, hp_nodup, hq_nodup, hpath⟩
    obtain ⟨f₀, hf₀_inj, hf₀_adj⟩ := exists_rightPartner_of_perfectMatching hM₀ hM₀_full
    have hf₀_step : ∀ i : Fin steps.length, f₀ (steps[i]).2 = .inl (steps[i]).1 := by
      intro i
      have h1 := hf₀_adj (steps[i]).2
      have h2 := (hpath i).2.2
      have heq := hM₀.eq_of_adj_right h1 h2
      rw [leftState_def] at heq
      exact Sum.inl.inj heq
    let qList : List V := v_off :: steps.map Prod.snd
    let f₂ : V → V ⊕ V := fun u ↦
      if u = v then .inr v
      else if hmem : u ∈ steps.map Prod.snd then
        let idx := (steps.map Prod.snd).idxOf u
        have hidx : idx < steps.length := by
          simpa [idx] using List.idxOf_lt_length_iff.mpr hmem
        if hidx1 : idx + 1 < steps.length then .inl (steps[idx + 1]).1 else f₀ u
      else if u = v_off then .inl (steps[0]'(List.length_pos_of_ne_nil hne)).1
      else f₀ u
    have hf₂_prev_step : ∀ i : Fin steps.length,
        f₂ (if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2) = .inl (steps[i]).1 := by
      intro i
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]
        have hnot_mem : v_off ∉ steps.map Prod.snd := (List.nodup_cons.mp hq_nodup).1
        have hnot_mem' : ¬ ∃ x, (x, v_off) ∈ steps := by simpa using hnot_mem
        have h0_lt : 0 < steps.length := List.length_pos_of_ne_nil hne
        have hi0 : i = ⟨0, h0_lt⟩ := Fin.ext h0
        subst hi0
        simp [f₂, Ne.symm hne_v, hnot_mem']
      · simp only [h0, ↓reduceDIte]
        have hmem : (steps[i.1 - 1]).2 ∈ steps.map Prod.snd :=
          List.mem_map.mpr ⟨steps[i.1 - 1], List.getElem_mem (by omega), rfl⟩
        have hmem' : ∃ x, (x, (steps[i.1 - 1]).2) ∈ steps := by simpa using hmem
        have hne_v_prev : (steps[i.1 - 1]).2 ≠ v := by
          intro hv
          have hgl : steps.getLast hne = steps[steps.length - 1] := List.getLast_eq_getElem hne
          have hv_eq : (steps[steps.length - 1]).2 = v := by simpa [hgl] using hlast
          have hnodup_snd := List.nodup_iff_injective_getElem.mp (List.nodup_cons.mp hq_nodup).2
          have hlast_lt : steps.length - 1 < (steps.map Prod.snd).length := by
            rw [List.length_map]; exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
          have hfin := hnodup_snd (a₁ := ⟨i.1 - 1, by simp; omega⟩) (a₂ :=
            ⟨steps.length - 1, hlast_lt⟩)
            (by simp [hv.trans hv_eq.symm])
          exact absurd (Fin.mk.inj hfin) (by omega)
        have hnodup_snd : (steps.map Prod.snd).Nodup := (List.nodup_cons.mp hq_nodup).2
        have hidx_eq : (steps.map Prod.snd).idxOf (steps[i.1 - 1]).2 = i.1 - 1 := by
          have h1_lt : i.1 - 1 < (steps.map Prod.snd).length := by
            rw [List.length_map]; omega
          have heq_g : (steps.map Prod.snd)[i.1 - 1] = (steps[i.1 - 1]).2 :=
            List.getElem_map (f := Prod.snd)
          rw [← heq_g, hnodup_snd.idxOf_getElem]
        have hi_eq : (steps.map Prod.snd).idxOf (steps[i.1 - 1]).2 + 1 = i.1 := by
          rw [hidx_eq]
          exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
        simp [f₂, hne_v_prev, hmem', hi_eq, i.2]
    have hf₂_cases : ∀ u : V,
        (u = v ∧ f₂ u = .inr v) ∨
        (∃ i : Fin steps.length,
          u = (if _h0 : i.1 = 0 then v_off else (steps[i.1 - 1]).2) ∧
          f₂ u = .inl (steps[i]).1) ∨
        (u ∉ qList ∧ f₂ u = f₀ u) := by
      intro u
      by_cases huv : u = v
      · left; exact ⟨huv, by simp [f₂, huv]⟩
      · by_cases hmem : u ∈ steps.map Prod.snd
        · right; left
          let idx := (steps.map Prod.snd).idxOf u
          have hidx : idx < steps.length := by
            simpa [idx] using List.idxOf_lt_length_iff.mpr hmem
          have hget_u : (steps[idx]).2 = u := by
            rw [← List.getElem_map (f := Prod.snd)]
            exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
          have hidx1 : idx + 1 < steps.length := by
            by_contra hge
            have hieq : idx = steps.length - 1 := by omega
            have hgl : steps.getLast hne = steps[steps.length - 1] := List.getLast_eq_getElem hne
            have hget_last : (steps[idx]).2 = (steps[steps.length - 1]).2 := by
              simp only [hieq]
            apply huv
            rw [← hget_u, hget_last, ← hgl, hlast]
          have hu_q : u = (if _h0 : idx + 1 = 0 then v_off else (steps[idx + 1 - 1]).2) := by
            simp [hget_u]
          exact ⟨⟨idx + 1, hidx1⟩, hu_q, hu_q ▸ hf₂_prev_step ⟨idx + 1, hidx1⟩⟩
        · by_cases huvoff : u = v_off
          · right; left
            have hu_q : u = (if _h0 : (0 : ℕ) = 0 then v_off else (steps[0 - 1]).2) := by
              simp [huvoff]
            exact ⟨⟨0, List.length_pos_of_ne_nil hne⟩, hu_q,
              hu_q ▸ hf₂_prev_step ⟨0, List.length_pos_of_ne_nil hne⟩⟩
          · right; right
            refine ⟨?_, ?_⟩
            · simp [qList, huvoff, hmem]
            · simp [f₂, huv, hmem, huvoff]
    have hf₂_inj : Injective f₂ := by
      have hv_in : v ∈ qList := by
        have hlast_lt : steps.length - 1 < steps.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
        have hgl : steps.getLast hne = steps[steps.length - 1]'hlast_lt :=
          List.getLast_eq_getElem hne
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨steps[steps.length - 1]'hlast_lt, List.getElem_mem hlast_lt,
            by simpa [hgl] using hlast⟩)
      intro u₁ u₂ heq
      rcases hf₂_cases u₁ with ⟨hu₁_v, h1⟩ | ⟨i₁, hu₁_q, h1⟩ | ⟨hnot₁, h1⟩ <;>
        rcases hf₂_cases u₂ with ⟨hu₂_v, h2⟩ | ⟨i₂, hu₂_q, h2⟩ | ⟨hnot₂, h2⟩
      · exact hu₁_v.trans hu₂_v.symm
      · rw [h1, h2] at heq; cases heq
      · rw [h1, h2] at heq
        have hadj₀ := M₀.adj_sub (hf₀_adj u₂)
        rw [← heq, ← leftAct_def] at hadj₀
        obtain ⟨-, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S v u₂).mp hadj₀
        exact (hnot₂ hv_in).elim
      · rw [h1, h2] at heq; cases heq
      · rw [h1, h2] at heq
        have hp_eq : (steps[i₁]).1 = (steps[i₂]).1 := Sum.inl.inj heq
        rw [List.nodup_iff_injective_getElem] at hp_nodup
        have hfin := hp_nodup (a₁ := ⟨i₁.1, by simp⟩) (a₂ := ⟨i₂.1, by simp⟩)
          (by simp only [List.getElem_map]; exact hp_eq)
        have hi_eq : i₁ = i₂ := Fin.ext (Fin.mk.inj hfin)
        rw [hu₁_q, hu₂_q, hi_eq]
      · rw [h1, h2] at heq
        exfalso
        have hu₂_eq : u₂ = (steps[i₁]).2 := hf₀_inj (heq.symm.trans (hf₀_step i₁).symm)
        apply hnot₂
        rw [hu₂_eq]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨steps[i₁], List.getElem_mem i₁.2, rfl⟩)
      · rw [h1, h2] at heq
        have hadj₀ := M₀.adj_sub (hf₀_adj u₁)
        rw [heq, ← leftAct_def] at hadj₀
        obtain ⟨-, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S v u₁).mp hadj₀
        exact (hnot₁ hv_in).elim
      · rw [h1, h2] at heq
        exfalso
        have hu₁_eq : u₁ = (steps[i₂]).2 := hf₀_inj (heq.trans (hf₀_step i₂).symm)
        apply hnot₁
        rw [hu₁_eq]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨steps[i₂], List.getElem_mem i₂.2, rfl⟩)
      · rw [h1, h2] at heq
        exact hf₀_inj heq
    let S' := insert v (S.erase v_off)
    have hadj₂ : ∀ u : V, (auxBipartiteGraph D S').Adj (.inl (f₂ u)) (rightState u) := by
      intro u
      rcases hf₂_cases u with ⟨hu_v, h1⟩ | ⟨i, hu_q, h1⟩ | ⟨hnot, h1⟩
      · rw [h1, hu_v, ← leftAct_def]
        exact (auxBipartiteGraph_adj_leftAct_rightState D S' v v).mpr
          ⟨Finset.mem_insert_self v _, rfl⟩
      · rw [h1, hu_q, ← leftState_def]
        have hadj_unm := (hpath i).1
        exact (auxBipartiteGraph_adj_leftState_rightState D S' (steps[i]).1 _).mpr
          ((auxBipartiteGraph_adj_leftState_rightState D S (steps[i]).1 _).mp hadj_unm.symm)
      · rw [h1]
        have hadj₀ := M₀.adj_sub (hf₀_adj u)
        rcases hfu : f₀ u with w | k
        · rw [hfu] at hadj₀
          rw [← leftState_def] at hadj₀ ⊢
          exact (auxBipartiteGraph_adj_leftState_rightState D S' w u).mpr
            ((auxBipartiteGraph_adj_leftState_rightState D S w u).mp hadj₀)
        · rw [hfu] at hadj₀
          rw [← leftAct_def] at hadj₀ ⊢
          obtain ⟨hkS, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k u).mp hadj₀
          have hk_ne : k ≠ v_off := fun heq ↦ hnot (heq ▸ List.mem_cons_self)
          exact (auxBipartiteGraph_adj_leftAct_rightState D S' k k).mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hk_ne, hkS⟩), rfl⟩
    rw [isDFRBackup_def, isDilationFree_iff_maxMatchingCard_eq]
    obtain ⟨M₂, hM₂, hM₂card⟩ := exists_perfectMatching_of_rightPartner f₂ hf₂_inj hadj₂
    exact le_antisymm (maxMatchingCard_le_card D S') (hM₂card ▸ le_maxMatchingCard hM₂)

/-- **Theorem 1 (``, right-perfect matching
form)**: let $S \in \mathcal{C}_K$, $v_{\mathrm{off}} \in S$, and suppose $\mathcal{H}_b(S
\setminus \{v_{\mathrm{off}}\})$ admits no right-perfect matching. Then a node
$v \neq v_{\mathrm{off}}$ is a DFR backup for $v_{\mathrm{off}}$ if and only if there exist a
right-perfect matching $M_0$ in $\mathcal{H}_b(S)$ and an $M_0$-alternating path from
$v'_{\mathrm{off}}$ to $v'$. -/
theorem theorem1_dfrBackup_iff_alternatingPath_of_not_rightPerfect
    {D : Digraph V} {K : ℕ} {S : Finset V} {v_off v : V}
    (hS : DilationFeasible D K S) (hv_off : v_off ∈ S)
    (hlost : ¬ ∃ M₁ : (auxBipartiteGraph D (S.erase v_off)).Subgraph,
      IsRightPerfectMatching D (S.erase v_off) M₁)
    (hne_v : v ≠ v_off) :
    IsDFRBackup D S v_off v ↔
      ∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
        IsRightPerfectMatching D S M₀ ∧
        ∃ steps : List (V × V), IsBackupAlternatingPath D S M₀ v_off v steps := by
  have hlost_card : maxMatchingCard D (S.erase v_off) < Fintype.card V := by
    have hle : maxMatchingCard D (S.erase v_off) ≤ Fintype.card V :=
      maxMatchingCard_le_card D (S.erase v_off)
    by_contra hge
    have heq : maxMatchingCard D (S.erase v_off) = Fintype.card V := by omega
    obtain ⟨M₁, hM₁, hM₁card⟩ := exists_maxMatching D (S.erase v_off)
    exact hlost ⟨M₁, isRightPerfectMatching_iff_card.mpr ⟨hM₁, hM₁card.trans heq⟩⟩
  refine (theorem1_dfrBackup_iff_alternatingPath hS hv_off hlost_card hne_v).trans ?_
  refine exists_congr fun M₀ ↦ ?_
  rw [isRightPerfectMatching_iff_card, and_assoc]

end Theorem1

end Papers.arxiv_2104_01850
