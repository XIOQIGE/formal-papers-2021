module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svenja Huntemann, Lexi A. Nash, "The
   Polynomial Profile of Distance Games on Paths and Cycles", arXiv:2111.09349,
   https://arxiv.org/abs/2111.09349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2111_09349.Defs

/-!
# Graph Distance Formulas and Coloring Decompositions

Exact extended-distance and distance formulas on path graphs, cycle graphs, and complete
bipartite graphs, adjacency characterizations of `Col`, `Snort`, `Cis`, `EnCis`, `EnSnort`, and
`Cis_2` colorings, and finite-indexing coloring weight decompositions for profile recurrences,
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_09349

/-! ### 1. General Adjacency Characterizations -/

section GeneralAdjacency

variable {V : Type*}

/-- Legal `Col` colorings forbid adjacent vertices from having the same player color. -/
theorem isLegalColoring_col_iff (B : SimpleGraph V) (f : V → Option Player) :
    IsLegalColoring colGame B f ↔
      ∀ u v : V, B.Adj u v → ∀ p q : Player, f u = some p → f v = some q → p ≠ q := by
  rw [isLegalColoring_iff]
  refine ⟨fun ⟨hL, hR, _⟩ u v hadj p q hu hv hpq ↦ ?_, fun h ↦ ⟨?_, ?_, by simp⟩⟩
  · subst hpq
    have hed := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    cases p
    · exact hL u v hadj.ne hu hv 1 (by simp) hed
    · exact hR u v hadj.ne hu hv 1 (by simp) hed
  · intro u v _ hu hv d hd hed
    rw [colGame_sameDist, Set.mem_singleton_iff] at hd; subst hd
    exact h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed))
      .left .left hu hv rfl
  · intro u v _ hu hv d hd hed
    rw [colGame_sameDist, Set.mem_singleton_iff] at hd; subst hd
    exact h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed))
      .right .right hu hv rfl

/-- Legal `Snort` colorings forbid adjacent vertices from having opposite player colors. -/
theorem isLegalColoring_snort_iff (B : SimpleGraph V) (f : V → Option Player) :
    IsLegalColoring snortGame B f ↔
      ∀ u v : V, B.Adj u v → ∀ p q : Player, f u = some p → f v = some q → p = q := by
  rw [isLegalColoring_iff]
  refine ⟨fun ⟨_, _, hO⟩ u v hadj p q hu hv ↦ ?_,
      fun h ↦ ⟨by simp, by simp, fun u v hu hv d hd hed ↦ ?_⟩⟩
  · cases p <;> cases q
    · rfl
    · exact absurd (SimpleGraph.edist_eq_one_iff_adj.mpr hadj) (hO u v hu hv 1 (by simp))
    · exact absurd (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm) (hO v u hv hu 1 (by simp))
    · rfl
  · rw [snortGame_oppDist, Set.mem_singleton_iff] at hd; subst hd
    exact absurd (h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed))
      .left .right hu hv) (by decide)

/-- Legal `Cis` colorings forbid adjacent vertices from both being occupied. -/
theorem isLegalColoring_cis_iff (B : SimpleGraph V) (f : V → Option Player) :
    IsLegalColoring cisGame B f ↔
      ∀ u v : V, B.Adj u v → f u = none ∨ f v = none := by
  rw [isLegalColoring_iff]
  refine ⟨fun ⟨hL, hR, hO⟩ u v hadj ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · have hed := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    cases hu : f u with
    | none => exact Or.inl rfl
    | some pu =>
      cases hv : f v with
      | none => exact Or.inr rfl
      | some pv =>
        cases pu <;> cases pv
        · exact absurd hed (hL u v hadj.ne hu hv 1 (by simp))
        · exact absurd hed (hO u v hu hv 1 (by simp))
        · exact absurd (SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm) (hO v u hv hu 1 (by simp))
        · exact absurd hed (hR u v hadj.ne hu hv 1 (by simp))
  · intro u v _ hu hv d hd hed
    rw [cisGame_sameDist, Set.mem_singleton_iff] at hd; subst hd
    rcases h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed)) with
      h1 | h2 <;> simp_all
  · intro u v _ hu hv d hd hed
    rw [cisGame_sameDist, Set.mem_singleton_iff] at hd; subst hd
    rcases h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed)) with
      h1 | h2 <;> simp_all
  · intro u v hu hv d hd hed
    rw [cisGame_oppDist, Set.mem_singleton_iff] at hd; subst hd
    rcases h u v (SimpleGraph.edist_eq_one_iff_adj.mp (show B.edist u v = 1 from hed)) with
      h1 | h2 <;> simp_all

end GeneralAdjacency

/-! ### 2. Path Graph Distances and Legality -/

section PathGraph

private lemma pathGraph_natAbs_le_walk_length {n : ℕ} {u v : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma pathGraph_exists_walk_of_add {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val →
      ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = d
  | 0, u, v, h => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj u u' := by
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_add d u' v (by simp [u']; omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

private lemma pathGraph_reachable (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).Reachable u v := by
  rcases le_total u.val v.val with h | h
  · obtain ⟨w, _⟩ := pathGraph_exists_walk_of_add (v.val - u.val) u v (by omega)
    exact ⟨w⟩
  · obtain ⟨w, _⟩ := pathGraph_exists_walk_of_add (u.val - v.val) v u (by omega)
    exact ⟨w.reverse⟩

/-- Exact extended distance on the path graph `P_n`. -/
theorem pathGraph_edist (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = (Int.natAbs ((u : ℤ) - (v : ℤ)) : ℕ∞) := by
  apply le_antisymm
  · rcases le_total u.val v.val with h | h
    · obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_add (v.val - u.val) u v (by omega)
      have hle := SimpleGraph.edist_le w
      rw [hw] at hle
      have heq : Int.natAbs ((u : ℤ) - (v : ℤ)) = v.val - u.val := by omega
      rwa [heq]
    · obtain ⟨w, hw⟩ := pathGraph_exists_walk_of_add (u.val - v.val) v u (by omega)
      have hle := SimpleGraph.edist_le w
      rw [hw, SimpleGraph.edist_comm] at hle
      have heq : Int.natAbs ((u : ℤ) - (v : ℤ)) = u.val - v.val := by omega
      rwa [heq]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (pathGraph_natAbs_le_walk_length w)

/-- Exact natural-number distance on the path graph `P_n`. -/
theorem pathGraph_dist (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  have hcoe : ((SimpleGraph.pathGraph n).dist u v : ℕ∞) =
      (Int.natAbs ((u : ℤ) - (v : ℤ)) : ℕ∞) := by
    rw [(pathGraph_reachable n u v).coe_dist_eq_edist, pathGraph_edist]
  exact Nat.cast_injective hcoe

/-- Legal `EnCis(k)` colorings on `P_n`: no two occupied vertices lie within distance `k`. -/
theorem isLegalColoring_enCis_path_iff (k n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring (enCisGame k) (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, i < j → (j : ℕ) - (i : ℕ) ≤ k → f i = none ∨ f j = none := by
  rw [isLegalColoring_iff_forall]
  refine ⟨fun h i j hij hle ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hne : i ≠ j := ne_of_lt hij
    have hstep := h i j hne
    have hmem : (j : ℕ) - (i : ℕ) ∈ Set.Icc 1 k := ⟨by omega, hle⟩
    have hed : (SimpleGraph.pathGraph n).edist i j = (((j : ℕ) - (i : ℕ) : ℕ) : ℕ∞) := by
      rw [pathGraph_edist]; congr 1; omega
    cases hi : f i with
    | none => exact Or.inl rfl
    | some pi =>
      cases hj : f j with
      | none => exact Or.inr rfl
      | some pj =>
        simp only [hi, hj, enCisGame_sameDist, enCisGame_oppDist] at hstep
        cases pi <;> cases pj <;> exact absurd hed (hstep _ hmem)
  · have hnone : ∀ d ∈ Set.Icc 1 k,
        (SimpleGraph.pathGraph n).edist u v = (d : ℕ∞) → f u = none ∨ f v = none := by
      intro d hd hed
      rw [pathGraph_edist, Nat.cast_inj] at hed
      have hd' : 1 ≤ d ∧ d ≤ k := Set.mem_Icc.mp hd
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have hlt' : (u : ℕ) < (v : ℕ) := Fin.lt_def.mp hlt
        exact h u v hlt (by omega)
      · have hlt' : (v : ℕ) < (u : ℕ) := Fin.lt_def.mp hlt
        exact (h v u hlt (by omega)).symm
    cases hu : f u with
    | none => simp
    | some pu =>
      cases hv : f v with
      | none => simp
      | some pv =>
        simp only [enCisGame_sameDist, enCisGame_oppDist]
        cases pu <;> cases pv <;>
          exact fun d hd hed ↦ by rcases hnone d hd hed with h1 | h2 <;> simp_all

/-- Legal `Cis` colorings on `P_n`: no two consecutive vertices are both occupied. -/
theorem isLegalColoring_cis_path_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring cisGame (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → f i = none ∨ f j = none := by
  rw [← enCisGame_one, isLegalColoring_enCis_path_iff]
  refine ⟨fun h i j hij ↦ h i j (Fin.lt_def.mpr (by omega)) (by omega), fun h i j hij hle ↦ ?_⟩
  exact h i j (by omega)

/-- Legal `EnSnort(k)` colorings on `P_n`: occupied vertices within distance `k` have the same
color. -/
theorem isLegalColoring_enSnort_path_iff (k n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring (enSnortGame k) (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, i < j → (j : ℕ) - (i : ℕ) ≤ k →
        ∀ p q : Player, f i = some p → f j = some q → p = q := by
  rw [isLegalColoring_iff]
  refine ⟨fun ⟨_, _, hO⟩ i j hij hle p q hi hj ↦ ?_,
      fun h ↦ ⟨by simp, by simp, fun u v hu hv d hd hed ↦ ?_⟩⟩
  · have hmem : (j : ℕ) - (i : ℕ) ∈ (enSnortGame k).oppDist := by
      rw [enSnortGame_oppDist]; exact ⟨by omega, hle⟩
    have hed : (SimpleGraph.pathGraph n).edist i j = (((j : ℕ) - (i : ℕ) : ℕ) : ℕ∞) := by
      rw [pathGraph_edist]; congr 1; omega
    cases p <;> cases q
    · rfl
    · exact absurd hed (hO i j hi hj _ hmem)
    · exact absurd (SimpleGraph.edist_comm.trans hed) (hO j i hj hi _ hmem)
    · rfl
  · rw [enSnortGame_oppDist, Set.mem_Icc] at hd
    rw [pathGraph_edist, Nat.cast_inj] at hed
    have huv : u ≠ v := fun heq ↦ by subst heq; simp [hu] at hv
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · have hlt' : (u : ℕ) < (v : ℕ) := Fin.lt_def.mp hlt
      exact absurd (h u v hlt (by omega) .left .right hu hv) (by decide)
    · have hlt' : (v : ℕ) < (u : ℕ) := Fin.lt_def.mp hlt
      exact absurd (h v u hlt (by omega) .right .left hv hu) (by decide)

/-- Legal `Cis_2` colorings on `P_n`: no two vertices at index difference `2` are both occupied. -/
theorem isLegalColoring_cis2_path_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring cis2Game (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, (i : ℕ) + 2 = (j : ℕ) → f i = none ∨ f j = none := by
  rw [isLegalColoring_iff_forall]
  refine ⟨fun h i j hij ↦ ?_, fun h u v huv ↦ ?_⟩
  · have hne : i ≠ j := fun heq ↦ by subst heq; omega
    have hstep := h i j hne
    have hed : (SimpleGraph.pathGraph n).edist i j = ((2 : ℕ) : ℕ∞) := by
      rw [pathGraph_edist]; congr 1; omega
    cases hi : f i with
    | none => exact Or.inl rfl
    | some pi =>
      cases hj : f j with
      | none => exact Or.inr rfl
      | some pj =>
        simp only [hi, hj, cis2Game_sameDist, cis2Game_oppDist, Set.mem_singleton_iff,
          forall_eq] at hstep
        cases pi <;> cases pj <;> exact absurd hed hstep
  · have hnone : (SimpleGraph.pathGraph n).edist u v = ((2 : ℕ) : ℕ∞) →
        f u = none ∨ f v = none := by
      intro hed
      rw [pathGraph_edist, Nat.cast_inj] at hed
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact h u v (by omega)
      · exact (h v u (by omega)).symm
    cases hu : f u with
    | none => simp
    | some pu =>
      cases hv : f v with
      | none => simp
      | some pv =>
        simp only [cis2Game_sameDist, cis2Game_oppDist, Set.mem_singleton_iff, forall_eq]
        cases pu <;> cases pv <;>
          exact fun hed ↦ by rcases hnone hed with h1 | h2 <;> simp_all

/-- Legal `Col` colorings on `P_n`: consecutive occupied vertices have distinct colors. -/
theorem isLegalColoring_col_path_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring colGame (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) →
        ∀ p q : Player, f i = some p → f j = some q → p ≠ q := by
  rw [isLegalColoring_col_iff]
  refine ⟨fun h i j hij p q hi hj ↦ h i j (SimpleGraph.pathGraph_adj.mpr (Or.inl hij)) p q hi hj,
    fun h u v hadj p q hu hv ↦ ?_⟩
  rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
  · exact h u v h1 p q hu hv
  · exact (h v u h2 q p hv hu).symm

/-- Legal `Snort` colorings on `P_n`: consecutive occupied vertices have the same color. -/
theorem isLegalColoring_snort_path_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring snortGame (SimpleGraph.pathGraph n) f ↔
      ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) →
        ∀ p q : Player, f i = some p → f j = some q → p = q := by
  rw [isLegalColoring_snort_iff]
  refine ⟨fun h i j hij p q hi hj ↦ h i j (SimpleGraph.pathGraph_adj.mpr (Or.inl hij)) p q hi hj,
    fun h u v hadj p q hu hv ↦ ?_⟩
  rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
  · exact h u v h1 p q hu hv
  · exact (h v u h2 q p hv hu).symm

end PathGraph

/-! ### 3. Cycle Graph Distances and Legality -/

section CycleGraph

private lemma cycleGraph_min_add_one_le {m : ℕ} (x : Fin (m + 2)) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 := by
  have hx : x.val < m + 2 := x.isLt
  have h1 : (1 : Fin (m + 2)).val = 1 := Fin.val_one' _
  have hadd : (x + 1).val = (x.val + 1) % (m + 2) := by rw [Fin.val_add, h1]
  have hneg : (-x).val = (m + 2 - x.val) % (m + 2) := Fin.val_neg' x
  have hneg1 : (-(x + 1)).val = (m + 2 - (x + 1).val) % (m + 2) := Fin.val_neg' (x + 1)
  rcases eq_or_ne x.val 0 with h0 | h0
  · rw [hadd, h0, Nat.mod_eq_of_lt (by omega)]; exact le_trans (min_le_left _ _) (by omega)
  · rcases eq_or_ne (x.val + 1) (m + 2) with htop | htop
    · rw [hadd, htop, Nat.mod_self]; exact le_trans (min_le_left _ _) (Nat.zero_le _)
    · have hadd' : (x + 1).val = x.val + 1 := hadd.trans (Nat.mod_eq_of_lt (by omega))
      have hneg' : (-x).val = m + 2 - x.val := hneg.trans (Nat.mod_eq_of_lt (by omega))
      rw [hadd'] at hneg1
      have hneg1' : (-(x + 1)).val = m + 2 - (x.val + 1) :=
        hneg1.trans (Nat.mod_eq_of_lt (by omega))
      omega

private lemma cycleGraph_min_le_walk_length {m : ℕ} {u v : Fin (m + 2)}
    (w : (SimpleGraph.cycleGraph (m + 2)).Walk u v) :
    min (u - v).val (v - u).val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [SimpleGraph.cycleGraph_adj] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    have hstep : min (a - c).val (c - a).val ≤ min (b - c).val (c - b).val + 1 := by
      rcases hadj with h1 | h2
      · have hac : a - c = (b - c) + 1 := by rw [← h1]; abel
        have hca : c - a = -((b - c) + 1) := by rw [← hac]; abel
        have hcb : c - b = -(b - c) := by abel
        rw [hac, hca, hcb]
        exact cycleGraph_min_add_one_le (b - c)
      · have hca : c - a = (c - b) + 1 := by rw [← h2]; abel
        have hac : a - c = -((c - b) + 1) := by rw [← hca]; abel
        have hbc : b - c = -(c - b) := by abel
        rw [hac, hca, hbc, min_comm, min_comm (-(c - b)).val]
        exact cycleGraph_min_add_one_le (c - b)
    omega

private lemma cycleGraph_edist_le_of_sub_val {m : ℕ} :
    ∀ (d : ℕ), d < m + 2 → ∀ (u v : Fin (m + 2)),
      (v - u).val = d → (SimpleGraph.cycleGraph (m + 2)).edist u v ≤ (d : ℕ∞)
  | 0, _, u, v, h => by
    have huv : u = v := (sub_eq_zero.mp (Fin.ext h)).symm
    subst huv; simp
  | d + 1, hd, u, v, h => by
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj u (u + 1) := by
      rw [SimpleGraph.cycleGraph_adj]; exact Or.inr (by abel)
    have hvu : v - u = ⟨d, by omega⟩ + 1 := Fin.ext (by
      have h1 : (1 : Fin (m + 2)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1]
      exact h.trans (Nat.mod_eq_of_lt hd).symm)
    have hsub : (v - (u + 1)).val = d := by
      have heq : v - (u + 1) = ⟨d, by omega⟩ := by
        rw [sub_add_eq_sub_sub, hvu, add_sub_cancel_right]
      exact congrArg Fin.val heq
    calc
      (SimpleGraph.cycleGraph (m + 2)).edist u v
          ≤ (SimpleGraph.cycleGraph (m + 2)).edist u (u + 1) +
              (SimpleGraph.cycleGraph (m + 2)).edist (u + 1) v := SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add
            (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
            (cycleGraph_edist_le_of_sub_val d (by omega) (u + 1) v hsub)
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Exact extended distance on the cycle graph `C_n` for `n ≥ 2`. -/
theorem cycleGraph_edist {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).edist u v = (min (u - v).val (v - u).val : ℕ∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply le_antisymm
  · exact le_min
      (SimpleGraph.edist_comm ▸ cycleGraph_edist_le_of_sub_val (u - v).val (u - v).isLt v u rfl)
      (cycleGraph_edist_le_of_sub_val (v - u).val (v - u).isLt u v rfl)
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (cycleGraph_min_le_walk_length w)

/-- Exact natural-number distance on the cycle graph `C_n` for `n ≥ 2`. -/
theorem cycleGraph_dist {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).dist u v = min (u - v).val (v - u).val := by
  have hr : (SimpleGraph.cycleGraph n).Reachable u v := SimpleGraph.preconnected_cycleGraph u v
  have hcoe : ((SimpleGraph.cycleGraph n).dist u v : ℕ∞) = (min (u - v).val (v - u).val : ℕ∞) := by
    rw [hr.coe_dist_eq_edist, cycleGraph_edist hn]
  exact Nat.cast_injective hcoe

/-- Legal `Cis` colorings on `C_n`: no two adjacent cycle vertices are both occupied. -/
theorem isLegalColoring_cis_cycle_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring cisGame (SimpleGraph.cycleGraph n) f ↔
      ∀ i j : Fin n, (SimpleGraph.cycleGraph n).Adj i j → f i = none ∨ f j = none :=
  isLegalColoring_cis_iff (SimpleGraph.cycleGraph n) f

/-- Legal `Col` colorings on `C_n`: adjacent occupied cycle vertices have distinct colors. -/
theorem isLegalColoring_col_cycle_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring colGame (SimpleGraph.cycleGraph n) f ↔
      ∀ i j : Fin n, (SimpleGraph.cycleGraph n).Adj i j →
        ∀ p q : Player, f i = some p → f j = some q → p ≠ q :=
  isLegalColoring_col_iff (SimpleGraph.cycleGraph n) f

/-- Legal `Snort` colorings on `C_n`: adjacent occupied cycle vertices have the same color. -/
theorem isLegalColoring_snort_cycle_iff (n : ℕ) (f : Fin n → Option Player) :
    IsLegalColoring snortGame (SimpleGraph.cycleGraph n) f ↔
      ∀ i j : Fin n, (SimpleGraph.cycleGraph n).Adj i j →
        ∀ p q : Player, f i = some p → f j = some q → p = q :=
  isLegalColoring_snort_iff (SimpleGraph.cycleGraph n) f

end CycleGraph

/-! ### 4. Complete Bipartite Graph Distances and Legality -/

section CompleteBipartite

/-- Distinct vertices in the left part of `completeBipartiteGraph V W` are at distance `2` when
the right part is nonempty. -/
theorem completeBipartiteGraph_edist_inl_inl {V W : Type*} [Nonempty W] {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) :
    (completeBipartiteGraph V W).edist (.inl v₁) (.inl v₂) = 2 := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨by simp [hne], by simp, ?_⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨.inr w, by simp [SimpleGraph.mem_commonNeighbors]⟩

/-- Distinct vertices in the right part of `completeBipartiteGraph V W` are at distance `2` when
the left part is nonempty. -/
theorem completeBipartiteGraph_edist_inr_inr {V W : Type*} [Nonempty V] {w₁ w₂ : W}
    (hne : w₁ ≠ w₂) :
    (completeBipartiteGraph V W).edist (.inr w₁) (.inr w₂) = 2 := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨by simp [hne], by simp, ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨.inl v, by simp [SimpleGraph.mem_commonNeighbors]⟩

/-- Legal `Col` colorings on `completeBipartiteGraph V W`. -/
theorem isLegalColoring_col_completeBipartite_iff (V W : Type*) (f : V ⊕ W → Option Player) :
    IsLegalColoring colGame (completeBipartiteGraph V W) f ↔
      ∀ (v : V) (w : W) (p q : Player), f (.inl v) = some p → f (.inr w) = some q → p ≠ q := by
  rw [isLegalColoring_col_iff]
  refine ⟨fun h v w p q hv hw ↦ h (.inl v) (.inr w) (by simp) p q hv hw,
    fun h x y hadj p q hx hy ↦ ?_⟩
  rcases x with v | w <;> rcases y with v' | w'
  · simp at hadj
  · exact h v w' p q hx hy
  · exact (h v' w q p hy hx).symm
  · simp at hadj

/-- Legal `Snort` colorings on `completeBipartiteGraph V W`. -/
theorem isLegalColoring_snort_completeBipartite_iff (V W : Type*) (f : V ⊕ W → Option Player) :
    IsLegalColoring snortGame (completeBipartiteGraph V W) f ↔
      ∀ (v : V) (w : W) (p q : Player), f (.inl v) = some p → f (.inr w) = some q → p = q := by
  rw [isLegalColoring_snort_iff]
  refine ⟨fun h v w p q hv hw ↦ h (.inl v) (.inr w) (by simp) p q hv hw,
    fun h x y hadj p q hx hy ↦ ?_⟩
  rcases x with v | w <;> rcases y with v' | w'
  · simp at hadj
  · exact h v w' p q hx hy
  · exact (h v' w q p hy hx).symm
  · simp at hadj

/-- Legal `Cis` colorings on `completeBipartiteGraph V W`. -/
theorem isLegalColoring_cis_completeBipartite_iff (V W : Type*) (f : V ⊕ W → Option Player) :
    IsLegalColoring cisGame (completeBipartiteGraph V W) f ↔
      ∀ (v : V) (w : W), f (.inl v) = none ∨ f (.inr w) = none := by
  rw [isLegalColoring_cis_iff]
  refine ⟨fun h v w ↦ h (.inl v) (.inr w) (by simp), fun h x y hadj ↦ ?_⟩
  rcases x with v | w <;> rcases y with v' | w'
  · simp at hadj
  · exact h v w'
  · exact (h v' w).symm
  · simp at hadj

end CompleteBipartite

/-! ### 5. Coloring Weights and `Fin` Decomposition Helpers -/

section ColoringDecomposition

/-- Single-vertex weight in the bivariate polynomial profile: `none ↦ 1`, `left ↦ x`,
`right ↦ y`. -/
noncomputable def colorWeight (o : Option Player) : MvPolynomial Player ℤ :=
  match o with
  | none => 1
  | some .left => varX
  | some .right => varY

theorem colorWeight_def :
    colorWeight = fun o ↦ match o with
      | none => (1 : MvPolynomial Player ℤ)
      | some .left => varX
      | some .right => varY := by rfl

@[simp] theorem colorWeight_none : colorWeight none = 1 := by rfl
@[simp] theorem colorWeight_left : colorWeight (some .left) = varX := by rfl
@[simp] theorem colorWeight_right : colorWeight (some .right) = varY := by rfl

/-- Monomial weight of a coloring `f : V → Option Player` in the bivariate polynomial profile. -/
noncomputable def coloringWeight {V : Type*} [Fintype V] (f : V → Option Player) :
    MvPolynomial Player ℤ :=
  ∏ v : V, colorWeight (f v)

theorem coloringWeight_def {V : Type*} [Fintype V] (f : V → Option Player) :
    coloringWeight f = ∏ v : V, colorWeight (f v) := by rfl

/-- Monomial weight of a coloring `f : V → Option Player` in the refined polynomial profile. -/
noncomputable def refinedColoringWeight {V : Type*} [Fintype V] (f : V → Option Player) :
    MvPolynomial (Option Player) ℤ :=
  ∏ v : V, MvPolynomial.X (f v)

theorem refinedColoringWeight_def {V : Type*} [Fintype V] (f : V → Option Player) :
    refinedColoringWeight f = ∏ v : V, MvPolynomial.X (f v) := by rfl

/-- `polynomialProfile` as a sum of `coloringWeight` over `legalColorings`. -/
theorem polynomialProfile_eq_sum_coloringWeight {V : Type*} [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    polynomialProfile G B = ∑ f ∈ legalColorings G B, coloringWeight f :=
  polynomialProfile_eq_sum_colorings G B

/-- `refinedProfile` as a sum of `refinedColoringWeight` over `legalColorings`. -/
theorem refinedProfile_eq_sum_refinedColoringWeight {V : Type*} [Fintype V]
    (G : DistanceGame) (B : SimpleGraph V) :
    refinedProfile G B = ∑ f ∈ legalColorings G B, refinedColoringWeight f :=
  refinedProfile_eq_sum_colorings G B

@[simp] theorem dropEmpty_coloringWeight {V : Type*} [Fintype V] (f : V → Option Player) :
    dropEmpty (refinedColoringWeight f) = coloringWeight f := by
  rw [refinedColoringWeight_def, coloringWeight_def, map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  cases f v with
  | none => simp
  | some p => cases p <;> simp [varX_def, varY_def]

@[simp] theorem coloringWeight_const_none {V : Type*} [Fintype V] :
    coloringWeight (fun _ : V ↦ none) = 1 := by
  simp [coloringWeight_def]

@[simp] theorem refinedColoringWeight_const_none {V : Type*} [Fintype V] :
    refinedColoringWeight (fun _ : V ↦ none) = varE ^ Fintype.card V := by
  simp [refinedColoringWeight_def, varE_def]

/-- `coloringWeight` factors under `Fin.cons`. -/
@[simp] theorem coloringWeight_cons {n : ℕ} (a : Option Player) (f : Fin n → Option Player) :
    coloringWeight (Fin.cons a f) = colorWeight a * coloringWeight f := by
  simp [coloringWeight_def, Fin.prod_univ_succ]

/-- `refinedColoringWeight` factors under `Fin.cons`. -/
@[simp] theorem refinedColoringWeight_cons {n : ℕ} (a : Option Player)
    (f : Fin n → Option Player) :
    refinedColoringWeight (Fin.cons a f) = MvPolynomial.X a * refinedColoringWeight f := by
  simp [refinedColoringWeight_def, Fin.prod_univ_succ]

/-- `coloringWeight` splits off vertex `0` on `Fin (n + 1)`. -/
theorem coloringWeight_fin_succ {n : ℕ} (f : Fin (n + 1) → Option Player) :
    coloringWeight f = colorWeight (f 0) * coloringWeight (fun i : Fin n ↦ f i.succ) := by
  simp [coloringWeight_def, Fin.prod_univ_succ]

/-- `refinedColoringWeight` splits off vertex `0` on `Fin (n + 1)`. -/
theorem refinedColoringWeight_fin_succ {n : ℕ} (f : Fin (n + 1) → Option Player) :
    refinedColoringWeight f =
      MvPolynomial.X (f 0) * refinedColoringWeight (fun i : Fin n ↦ f i.succ) := by
  simp [refinedColoringWeight_def, Fin.prod_univ_succ]

/-- `coloringWeight` factors under `Fin.snoc`. -/
@[simp] theorem coloringWeight_snoc {n : ℕ} (f : Fin n → Option Player) (a : Option Player) :
    coloringWeight (Fin.snoc f a) = coloringWeight f * colorWeight a := by
  simp [coloringWeight_def, Fin.prod_univ_castSucc]

/-- `refinedColoringWeight` factors under `Fin.snoc`. -/
@[simp] theorem refinedColoringWeight_snoc {n : ℕ} (f : Fin n → Option Player)
    (a : Option Player) :
    refinedColoringWeight (Fin.snoc f a) = refinedColoringWeight f * MvPolynomial.X a := by
  simp [refinedColoringWeight_def, Fin.prod_univ_castSucc]

/-- `coloringWeight` splits off the last vertex `Fin.last n` on `Fin (n + 1)`. -/
theorem coloringWeight_fin_castSucc {n : ℕ} (f : Fin (n + 1) → Option Player) :
    coloringWeight f =
      coloringWeight (fun i : Fin n ↦ f i.castSucc) * colorWeight (f (Fin.last n)) := by
  simp [coloringWeight_def, Fin.prod_univ_castSucc]

/-- `refinedColoringWeight` splits off the last vertex `Fin.last n` on `Fin (n + 1)`. -/
theorem refinedColoringWeight_fin_castSucc {n : ℕ} (f : Fin (n + 1) → Option Player) :
    refinedColoringWeight f =
      refinedColoringWeight (fun i : Fin n ↦ f i.castSucc) * MvPolynomial.X (f (Fin.last n)) := by
  simp [refinedColoringWeight_def, Fin.prod_univ_castSucc]

/-- `coloringWeight` factors under `Fin.append`. -/
@[simp] theorem coloringWeight_append {m n : ℕ} (f : Fin m → Option Player)
    (g : Fin n → Option Player) :
    coloringWeight (Fin.append f g) = coloringWeight f * coloringWeight g := by
  simp [coloringWeight_def, Fin.prod_univ_add]

/-- `refinedColoringWeight` factors under `Fin.append`. -/
@[simp] theorem refinedColoringWeight_append {m n : ℕ} (f : Fin m → Option Player)
    (g : Fin n → Option Player) :
    refinedColoringWeight (Fin.append f g) =
      refinedColoringWeight f * refinedColoringWeight g := by
  simp [refinedColoringWeight_def, Fin.prod_univ_add]

/-- `coloringWeight` splits a coloring on `Fin (m + n)` into prefix and suffix weights. -/
theorem coloringWeight_fin_add {m n : ℕ} (f : Fin (m + n) → Option Player) :
    coloringWeight f =
      coloringWeight (fun i : Fin m ↦ f (Fin.castAdd n i)) *
        coloringWeight (fun j : Fin n ↦ f (Fin.natAdd m j)) := by
  simp [coloringWeight_def, Fin.prod_univ_add]

/-- `refinedColoringWeight` splits a coloring on `Fin (m + n)` into prefix and suffix weights. -/
theorem refinedColoringWeight_fin_add {m n : ℕ} (f : Fin (m + n) → Option Player) :
    refinedColoringWeight f =
      refinedColoringWeight (fun i : Fin m ↦ f (Fin.castAdd n i)) *
        refinedColoringWeight (fun j : Fin n ↦ f (Fin.natAdd m j)) := by
  simp [refinedColoringWeight_def, Fin.prod_univ_add]

/-- Equivalence decomposing `Fin (n + 1) → Option Player` into head and tail via `Fin.cons`. -/
def finConsEquiv (n : ℕ) :
    Option Player × (Fin n → Option Player) ≃ (Fin (n + 1) → Option Player) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

@[simp] theorem finConsEquiv_apply (n : ℕ) (p : Option Player × (Fin n → Option Player)) :
    finConsEquiv n p = Fin.cons p.1 p.2 := by rfl

@[simp] theorem finConsEquiv_symm_apply (n : ℕ) (f : Fin (n + 1) → Option Player) :
    (finConsEquiv n).symm f = (f 0, fun i ↦ f i.succ) := by rfl

/-- Equivalence decomposing `Fin (n + 1) → Option Player` into prefix and last via `Fin.snoc`. -/
def finSnocEquiv (n : ℕ) :
    (Fin n → Option Player) × Option Player ≃ (Fin (n + 1) → Option Player) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last n))
  left_inv p := by ext <;> simp
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp

@[simp] theorem finSnocEquiv_apply (n : ℕ) (p : (Fin n → Option Player) × Option Player) :
    finSnocEquiv n p = Fin.snoc p.1 p.2 := by rfl

@[simp] theorem finSnocEquiv_symm_apply (n : ℕ) (f : Fin (n + 1) → Option Player) :
    (finSnocEquiv n).symm f = (fun i ↦ f i.castSucc, f (Fin.last n)) := by rfl

/-- Equivalence decomposing `Fin (m + n) → Option Player` into prefix and suffix via
`Fin.append`. -/
def finAppendEquiv (m n : ℕ) :
    (Fin m → Option Player) × (Fin n → Option Player) ≃ (Fin (m + n) → Option Player) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j))
  left_inv p := by
    ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv f := by
    funext k
    refine Fin.addCases ?_ ?_ k <;> simp [Fin.append_left, Fin.append_right]

@[simp] theorem finAppendEquiv_apply (m n : ℕ)
    (p : (Fin m → Option Player) × (Fin n → Option Player)) :
    finAppendEquiv m n p = Fin.append p.1 p.2 := by rfl

@[simp] theorem finAppendEquiv_symm_apply (m n : ℕ) (f : Fin (m + n) → Option Player) :
    (finAppendEquiv m n).symm f =
      (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j)) := by rfl

/-- Splitting a sum over a coloring finset by the color assigned to a vertex `v`. -/
theorem sum_colorings_split_vertex {V : Type*} {R : Type*} [AddCommMonoid R]
    (s : Finset (V → Option Player)) (v : V) (w : (V → Option Player) → R) :
    ∑ f ∈ s, w f =
      (∑ f ∈ s.filter (fun f ↦ f v = none), w f) +
        (∑ f ∈ s.filter (fun f ↦ f v = some .left), w f) +
        (∑ f ∈ s.filter (fun f ↦ f v = some .right), w f) := by
  rw [← Finset.sum_fiberwise s (fun f ↦ f v) w, Option.sum_player]

/-- Splitting the cardinality of a coloring finset by the color assigned to a vertex `v`. -/
theorem card_colorings_split_vertex {V : Type*} (s : Finset (V → Option Player)) (v : V) :
    s.card =
      (s.filter (fun f ↦ f v = none)).card +
        (s.filter (fun f ↦ f v = some .left)).card +
        (s.filter (fun f ↦ f v = some .right)).card := by
  simpa only [Finset.card_eq_sum_ones] using sum_colorings_split_vertex s v (fun _ ↦ (1 : ℕ))

private lemma sum_filter_of_equiv {α β γ R : Type*} [DecidableEq α] [AddCommMonoid R]
    (e : α × β ≃ γ) (s : Finset γ) (t : Finset β) (a : α) (w : γ → R)
    (hiff : ∀ g : β, e (a, g) ∈ s ↔ g ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ (e.symm f).1 = a), w f = ∑ g ∈ t, w (e (a, g)) := by
  refine Finset.sum_bij (fun f _ ↦ (e.symm f).2) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter] at hf
    have he : e (a, (e.symm f).2) = f := by rw [← hf.2, Prod.mk.eta, e.apply_symm_apply]
    exact (hiff _).mp (by rw [he]; exact hf.1)
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_filter] at hf₁ hf₂
    exact e.symm.injective (Prod.ext (hf₁.2.trans hf₂.2.symm) heq)
  · intro g hg
    exact ⟨e (a, g), Finset.mem_filter.mpr ⟨(hiff g).mpr hg, by simp⟩, by simp⟩
  · intro f hf
    simp only [Finset.mem_filter] at hf
    rw [← hf.2, Prod.mk.eta, e.apply_symm_apply]

/-- Sum over colorings on `Fin (n + 1)` with fixed first value `a`, pushed forward from `Fin n`
via `Fin.cons`. -/
theorem sum_filter_finCons {n : ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player) (w : (Fin (n + 1) → Option Player) → R)
    (hiff : ∀ f : Fin n → Option Player, Fin.cons a f ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f 0 = a), w f = ∑ g ∈ t, w (Fin.cons a g) :=
  sum_filter_of_equiv (finConsEquiv n) s t a w hiff

/-- Bivariate-weight specialization of `sum_filter_finCons`. -/
theorem sum_filter_finCons_coloringWeight {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.cons a f ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f 0 = a), coloringWeight f =
      colorWeight a * ∑ g ∈ t, coloringWeight g := by
  rw [sum_filter_finCons s t a coloringWeight hiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ coloringWeight_cons a g

/-- Refined-weight specialization of `sum_filter_finCons`. -/
theorem sum_filter_finCons_refinedColoringWeight {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.cons a f ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f 0 = a), refinedColoringWeight f =
      MvPolynomial.X a * ∑ g ∈ t, refinedColoringWeight g := by
  rw [sum_filter_finCons s t a refinedColoringWeight hiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ refinedColoringWeight_cons a g

/-- Cardinality specialization of `sum_filter_finCons`. -/
theorem card_filter_finCons {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.cons a f ∈ s ↔ f ∈ t) :
    (s.filter (fun f ↦ f 0 = a)).card = t.card := by
  simpa only [Finset.card_eq_sum_ones] using sum_filter_finCons s t a (fun _ ↦ (1 : ℕ)) hiff

/-- Sum over colorings on `Fin (n + 1)` with fixed last value `a`, pushed forward from `Fin n`
via `Fin.snoc`. -/
theorem sum_filter_finSnoc {n : ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player) (w : (Fin (n + 1) → Option Player) → R)
    (hiff : ∀ f : Fin n → Option Player, Fin.snoc f a ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f (Fin.last n) = a), w f = ∑ g ∈ t, w (Fin.snoc g a) :=
  sum_filter_of_equiv ((Equiv.prodComm _ _).trans (finSnocEquiv n)) s t a w hiff

/-- Bivariate-weight specialization of `sum_filter_finSnoc`. -/
theorem sum_filter_finSnoc_coloringWeight {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.snoc f a ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f (Fin.last n) = a), coloringWeight f =
      (∑ g ∈ t, coloringWeight g) * colorWeight a := by
  rw [sum_filter_finSnoc s t a coloringWeight hiff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ ↦ coloringWeight_snoc g a

/-- Refined-weight specialization of `sum_filter_finSnoc`. -/
theorem sum_filter_finSnoc_refinedColoringWeight {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.snoc f a ∈ s ↔ f ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ f (Fin.last n) = a), refinedColoringWeight f =
      (∑ g ∈ t, refinedColoringWeight g) * MvPolynomial.X a := by
  rw [sum_filter_finSnoc s t a refinedColoringWeight hiff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ ↦ refinedColoringWeight_snoc g a

/-- Cardinality specialization of `sum_filter_finSnoc`. -/
theorem card_filter_finSnoc {n : ℕ}
    (s : Finset (Fin (n + 1) → Option Player)) (t : Finset (Fin n → Option Player))
    (a : Option Player)
    (hiff : ∀ f : Fin n → Option Player, Fin.snoc f a ∈ s ↔ f ∈ t) :
    (s.filter (fun f ↦ f (Fin.last n) = a)).card = t.card := by
  simpa only [Finset.card_eq_sum_ones] using sum_filter_finSnoc s t a (fun _ ↦ (1 : ℕ)) hiff

/-- Sum over colorings on `Fin (m + n)` with fixed prefix `u : Fin m → Option Player`, pushed
forward from `Fin n` via `Fin.append`. -/
theorem sum_filter_finAppend_left {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset (Fin (m + n) → Option Player)) (t : Finset (Fin n → Option Player))
    (u : Fin m → Option Player) (w : (Fin (m + n) → Option Player) → R)
    (hiff : ∀ g : Fin n → Option Player, Fin.append u g ∈ s ↔ g ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ (fun i : Fin m ↦ f (Fin.castAdd n i)) = u), w f =
      ∑ g ∈ t, w (Fin.append u g) :=
  sum_filter_of_equiv (finAppendEquiv m n) s t u w hiff

/-- Bivariate-weight specialization of `sum_filter_finAppend_left`. -/
theorem sum_filter_finAppend_left_coloringWeight {m n : ℕ}
    (s : Finset (Fin (m + n) → Option Player)) (t : Finset (Fin n → Option Player))
    (u : Fin m → Option Player)
    (hiff : ∀ g : Fin n → Option Player, Fin.append u g ∈ s ↔ g ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ (fun i : Fin m ↦ f (Fin.castAdd n i)) = u), coloringWeight f =
      coloringWeight u * ∑ g ∈ t, coloringWeight g := by
  rw [sum_filter_finAppend_left s t u coloringWeight hiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ coloringWeight_append u g

/-- Refined-weight specialization of `sum_filter_finAppend_left`. -/
theorem sum_filter_finAppend_left_refinedColoringWeight {m n : ℕ}
    (s : Finset (Fin (m + n) → Option Player)) (t : Finset (Fin n → Option Player))
    (u : Fin m → Option Player)
    (hiff : ∀ g : Fin n → Option Player, Fin.append u g ∈ s ↔ g ∈ t) :
    ∑ f ∈ s.filter (fun f ↦ (fun i : Fin m ↦ f (Fin.castAdd n i)) = u),
        refinedColoringWeight f =
      refinedColoringWeight u * ∑ g ∈ t, refinedColoringWeight g := by
  rw [sum_filter_finAppend_left s t u refinedColoringWeight hiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ refinedColoringWeight_append u g

/-- Cardinality specialization of `sum_filter_finAppend_left`. -/
theorem card_filter_finAppend_left {m n : ℕ}
    (s : Finset (Fin (m + n) → Option Player)) (t : Finset (Fin n → Option Player))
    (u : Fin m → Option Player)
    (hiff : ∀ g : Fin n → Option Player, Fin.append u g ∈ s ↔ g ∈ t) :
    (s.filter (fun f ↦ (fun i : Fin m ↦ f (Fin.castAdd n i)) = u)).card = t.card := by
  simpa only [Finset.card_eq_sum_ones] using
    sum_filter_finAppend_left s t u (fun _ ↦ (1 : ℕ)) hiff

/-! ### 6. Base-Case Profiles on `Fin 0` and `Fin 1` -/

/-- Every coloring on `Fin 0` is legal for any distance game and graph. -/
@[simp] theorem isLegalColoring_fin_zero (G : DistanceGame) (B : SimpleGraph (Fin 0))
    (f : Fin 0 → Option Player) : IsLegalColoring G B f := by
  rw [isLegalColoring_iff]
  exact ⟨fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩

/-- Every coloring on `Fin 1` is legal for any distance game and graph. -/
@[simp] theorem isLegalColoring_fin_one (G : DistanceGame) (B : SimpleGraph (Fin 1))
    (f : Fin 1 → Option Player) : IsLegalColoring G B f := by
  rw [isLegalColoring_iff]
  refine ⟨fun u v huv ↦ absurd (Subsingleton.elim u v) huv,
    fun u v huv ↦ absurd (Subsingleton.elim u v) huv, fun u v hu hv ↦ ?_⟩
  rw [Subsingleton.elim u v] at hu
  simp [hu] at hv

private lemma legalColorings_fin_zero (G : DistanceGame) (B : SimpleGraph (Fin 0)) :
    legalColorings G B = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp

private lemma legalColorings_fin_one (G : DistanceGame) (B : SimpleGraph (Fin 1)) :
    legalColorings G B = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp

/-- On `Fin 0`, the bivariate polynomial profile is `1`. -/
@[simp] theorem polynomialProfile_fin_zero (G : DistanceGame) (B : SimpleGraph (Fin 0)) :
    polynomialProfile G B = 1 := by
  rw [polynomialProfile_eq_sum_coloringWeight, legalColorings_fin_zero,
    Finset.univ_unique, Finset.sum_singleton, coloringWeight_def, Fin.prod_univ_zero]

/-- On `Fin 0`, the refined polynomial profile is `1`. -/
@[simp] theorem refinedProfile_fin_zero (G : DistanceGame) (B : SimpleGraph (Fin 0)) :
    refinedProfile G B = 1 := by
  rw [refinedProfile_eq_sum_refinedColoringWeight, legalColorings_fin_zero,
    Finset.univ_unique, Finset.sum_singleton, refinedColoringWeight_def, Fin.prod_univ_zero]

/-- On `Fin 0`, the total number of legal positions is `1`. -/
@[simp] theorem totalPositions_fin_zero (G : DistanceGame) (B : SimpleGraph (Fin 0)) :
    totalPositions G B = 1 := by
  rw [totalPositions_eq_card_legalColorings, legalColorings_fin_zero,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

/-- On `Fin 1`, the bivariate polynomial profile is `1 + x + y`. -/
@[simp] theorem polynomialProfile_fin_one (G : DistanceGame) (B : SimpleGraph (Fin 1)) :
    polynomialProfile G B = 1 + varX + varY := by
  rw [polynomialProfile_eq_sum_coloringWeight, legalColorings_fin_one]
  have heq : (∑ f : Fin 1 → Option Player, coloringWeight f) =
      ∑ o : Option Player, colorWeight o :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Option Player)) _ _ fun f ↦ by
      simp [coloringWeight_def]
  rw [heq, Option.sum_player]
  simp

/-- On `Fin 1`, the refined polynomial profile is `e + x + y`. -/
@[simp] theorem refinedProfile_fin_one (G : DistanceGame) (B : SimpleGraph (Fin 1)) :
    refinedProfile G B = varE + rVarX + rVarY := by
  rw [refinedProfile_eq_sum_refinedColoringWeight, legalColorings_fin_one]
  have heq : (∑ f : Fin 1 → Option Player, refinedColoringWeight f) =
      ∑ o : Option Player, MvPolynomial.X o :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Option Player)) _ _ fun f ↦ by
      simp [refinedColoringWeight_def]
  rw [heq, Option.sum_player, ← varE_def, ← rVarX_def, ← rVarY_def]

/-- On `Fin 1`, the total number of legal positions is `3`. -/
@[simp] theorem totalPositions_fin_one (G : DistanceGame) (B : SimpleGraph (Fin 1)) :
    totalPositions G B = 3 := by
  rw [totalPositions_eq_card_legalColorings, legalColorings_fin_one,
    Finset.card_univ, Fintype.card_fun, Fintype.card_option, Player.fintype_card,
    Fintype.card_fin]
  decide

end ColoringDecomposition

end Papers.arxiv_2111_09349
