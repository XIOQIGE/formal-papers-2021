module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.Defs

/-!
# Series-Parallel Inductive Constructions (Theorem 4 Helper)

Proves `IsTwoTerminalSeriesParallel` and `IsSeriesParallel` for `completeTripartiteOneOne m`
(`K_{1,1,m}`), `spTriangleChainAux k r`, and `boundedBandwidthSPGraph n`.
-/

namespace Papers.arxiv_2108_07441

public section

private lemma isTwoTerminalSeriesParallel_fin2 :
    IsTwoTerminalSeriesParallel (SimpleGraph.completeGraph (Fin 2)) (0 : Fin 2) 1 :=
  IsTwoTerminalSeriesParallel.edge (by decide) (SimpleGraph.Iso.refl)

/-- Helper 3-vertex path graph `0 - 1 - 2` used as a degree-2 parallel link between `0` and `2`. -/
private def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ ↦ by rintro (h | h | h | h) <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> simp⟩

private lemma isTwoTerminalSeriesParallel_path3 :
    IsTwoTerminalSeriesParallel path3Graph 0 2 := by
  have hser := IsTwoTerminalSeriesParallel.series
    isTwoTerminalSeriesParallel_fin2 isTwoTerminalSeriesParallel_fin2 (by decide : (0 : Fin 2) ≠ 1)
  let f : Fin 2 ⊕ {w : Fin 2 // w ≠ 0} → Fin 3 := fun x ↦
    match x with
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inr _ => 2
  let g : Fin 3 → Fin 2 ⊕ {w : Fin 2 // w ≠ 0} := fun x ↦
    match x with
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr ⟨1, by decide⟩
  let e : (seriesCompose (SimpleGraph.completeGraph (Fin 2)) 1
      (SimpleGraph.completeGraph (Fin 2)) 0) ≃g path3Graph :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        rcases x with a | ⟨b, hb⟩
        · fin_cases a <;> rfl
        · fin_cases b
          · exact absurd rfl hb
          · rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with a | ⟨b, hb⟩ <;> rcases y with c | ⟨d, hd⟩
        · fin_cases a <;> fin_cases c <;>
            simp [f, path3Graph, seriesCompose_adj_inl_inl]
        · fin_cases a <;> fin_cases d <;>
            (try exact absurd rfl hd) <;>
            simp [f, path3Graph, seriesCompose_adj_inl_inr]
        · fin_cases b <;> fin_cases c <;>
            (try exact absurd rfl hb) <;>
            simp [f, path3Graph, seriesCompose_adj_inr_inl]
        · fin_cases b <;> fin_cases d <;>
            (try exact absurd rfl hb) <;> (try exact absurd rfl hd)
          simp [f, path3Graph] }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hser

/-- Helper: adding one parallel vertex `w` adjacent only to `s` and `t` preserves
`IsTwoTerminalSeriesParallel G s t`. -/
private lemma isTwoTerminalSeriesParallel_add_parallel_p3 {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} {s t : V} {s' t' : W}
    (hG : IsTwoTerminalSeriesParallel G s t)
    (ι : V ⊕ Unit ≃ W) (hs : ι (Sum.inl s) = s') (ht : ι (Sum.inl t) = t')
    (h_inl : ∀ u v : V, H.Adj (ι (Sum.inl u)) (ι (Sum.inl v)) ↔ G.Adj u v)
    (h_mix : ∀ u : V, H.Adj (ι (Sum.inl u)) (ι (Sum.inr ())) ↔ u = s ∨ u = t) :
    IsTwoTerminalSeriesParallel H s' t' := by
  have hpar := IsTwoTerminalSeriesParallel.parallel hG isTwoTerminalSeriesParallel_path3
  let φ : V ⊕ {w : Fin 3 // w ≠ 0 ∧ w ≠ 2} ≃ V ⊕ Unit :=
    { toFun := fun x ↦ match x with
        | Sum.inl v => Sum.inl v
        | Sum.inr _ => Sum.inr ()
      invFun := fun x ↦ match x with
        | Sum.inl v => Sum.inl v
        | Sum.inr () => Sum.inr ⟨1, by decide, by decide⟩
      left_inv := fun x ↦ by
        rcases x with v | ⟨w, hw0, hw2⟩
        · rfl
        · fin_cases w
          · exact absurd rfl hw0
          · rfl
          · exact absurd rfl hw2
      right_inv := fun x ↦ by rcases x with v | ⟨⟩ <;> rfl }
  let e : (parallelCompose G s t path3Graph 0 2) ≃g H :=
    { toEquiv := φ.trans ι
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | ⟨a, ha0, ha2⟩ <;> rcases y with v | ⟨b, hb0, hb2⟩
        · change H.Adj (ι (Sum.inl u)) (ι (Sum.inl v)) ↔ _
          rw [h_inl, parallelCompose_adj_inl_inl]
          have h02 : ¬ path3Graph.Adj 0 2 := by simp [path3Graph]
          simp only [h02, and_false, or_false]
          exact ⟨fun h ↦ ⟨h.ne, h⟩, fun ⟨_, h⟩ ↦ h⟩
        · change H.Adj (ι (Sum.inl u)) (ι (Sum.inr ())) ↔ _
          rw [h_mix, parallelCompose_adj_inl_inr]
          fin_cases b
          · exact absurd rfl hb0
          · simp [path3Graph]
          · exact absurd rfl hb2
        · change H.Adj (ι (Sum.inr ())) (ι (Sum.inl v)) ↔ _
          rw [H.adj_comm, h_mix, parallelCompose_adj_inr_inl]
          fin_cases a
          · exact absurd rfl ha0
          · simp [path3Graph]
          · exact absurd rfl ha2
        · change H.Adj (ι (Sum.inr ())) (ι (Sum.inr ())) ↔ _
          rw [parallelCompose_adj_inr_inr]
          fin_cases a <;> fin_cases b <;>
            (try exact absurd rfl ha0) <;> (try exact absurd rfl ha2) <;>
            (try exact absurd rfl hb0) <;> (try exact absurd rfl hb2)
          simp [path3Graph] }
  exact IsTwoTerminalSeriesParallel.iso e hs ht hpar

/-- `completeTripartiteOneOne m` (`K_{1,1,m}`) is two-terminal series-parallel with terminals
`0` and `1`. -/
theorem isTwoTerminalSeriesParallel_completeTripartiteOneOne (m : ℕ) :
    IsTwoTerminalSeriesParallel (completeTripartiteOneOne m) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  induction m with
  | zero =>
    let e : SimpleGraph.completeGraph (Fin 2) ≃g completeTripartiteOneOne 0 :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {u v} ↦ by
          rw [completeTripartiteOneOne_adj]
          fin_cases u <;> fin_cases v <;> simp }
    exact IsTwoTerminalSeriesParallel.iso e rfl rfl isTwoTerminalSeriesParallel_fin2
  | succ m ih =>
    let ι : Fin (m + 2) ⊕ Unit ≃ Fin (m + 3) :=
      { toFun := fun x ↦ match x with
          | Sum.inl u => ⟨u.val, by omega⟩
          | Sum.inr () => ⟨m + 2, by omega⟩
        invFun := fun y ↦ if h : y.val < m + 2 then Sum.inl ⟨y.val, h⟩ else Sum.inr ()
        left_inv := fun x ↦ by
          rcases x with u | ⟨⟩
          · simp [u.isLt]
          · simp
        right_inv := fun y ↦ by
          by_cases h : y.val < m + 2
          · simp [h]
          · simp only [h, ↓reduceDIte]; have := y.isLt; ext; dsimp; omega }
    refine isTwoTerminalSeriesParallel_add_parallel_p3 ih ι rfl rfl ?_ ?_
    · intro u v
      simp only [completeTripartiteOneOne_adj, ι, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff]
    · intro u
      simp only [completeTripartiteOneOne_adj, ι, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff]
      constructor
      · rintro ⟨_, h | h⟩ <;> omega
      · rintro (h | h) <;> refine ⟨by omega, Or.inl (by omega)⟩

/-- `K_{1,1,m}` is series-parallel for every `m`. -/
theorem isSeriesParallel_completeTripartiteOneOne (m : ℕ) :
    IsSeriesParallel (completeTripartiteOneOne m) :=
  isSeriesParallel_iff.mpr
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, isTwoTerminalSeriesParallel_completeTripartiteOneOne m⟩

/-- Auxiliary single-branch chain of `k` triangles on `Fin (2 * k + 1)` with terminals `0` and
`2 * k`: spine vertices `2*j`, peak vertices `2*j + 1`, and triangles `(2*j, 2*j + 1, 2*j + 2)`. -/
private def singleTriangleChain (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v :=
    let isTri (x y : ℕ) : Prop :=
      ∃ j : Fin k,
        (x = 2 * j.val ∧ y = 2 * j.val + 1) ∨
        (x = 2 * j.val + 1 ∧ y = 2 * j.val + 2) ∨
        (x = 2 * j.val ∧ y = 2 * j.val + 2)
    u ≠ v ∧ (isTri u.val v.val ∨ isTri v.val u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isTwoTerminalSeriesParallel_singleTriangleChain_one :
    IsTwoTerminalSeriesParallel (singleTriangleChain 1) ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  have h1 := isTwoTerminalSeriesParallel_completeTripartiteOneOne 1
  let e : completeTripartiteOneOne 1 ≃g singleTriangleChain 1 :=
    { toFun := fun x ↦ match x with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
      invFun := fun y ↦ match y with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨1, by omega⟩
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;>
          simp [singleTriangleChain, completeTripartiteOneOne_adj] }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl h1

private lemma isTwoTerminalSeriesParallel_singleTriangleChain :
    ∀ k : ℕ, 1 ≤ k →
      IsTwoTerminalSeriesParallel (singleTriangleChain k) ⟨0, by omega⟩ ⟨2 * k, by omega⟩ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact isTwoTerminalSeriesParallel_singleTriangleChain_one
    · have hA := ih (by omega)
      have hB := isTwoTerminalSeriesParallel_singleTriangleChain_one
      have hser := IsTwoTerminalSeriesParallel.series hA hB
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega :
          (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩)
      let f : Fin (2 * k + 1) ⊕ {w : Fin 3 // w ≠ ⟨0, by omega⟩} → Fin (2 * (k + 1) + 1) :=
        fun x ↦ match x with
        | Sum.inl u => ⟨u.val, by omega⟩
        | Sum.inr w => ⟨2 * k + w.1.val, by omega⟩
      let g : Fin (2 * (k + 1) + 1) → Fin (2 * k + 1) ⊕ {w : Fin 3 // w ≠ ⟨0, by omega⟩} :=
        fun y ↦ if h : y.val < 2 * k + 1 then Sum.inl ⟨y.val, h⟩
          else Sum.inr ⟨⟨y.val - 2 * k, by omega⟩, by
            intro heq; have h1 := congrArg Fin.val heq; dsimp at h1; omega⟩
      let e : (seriesCompose (singleTriangleChain k) ⟨2 * k, by omega⟩
          (singleTriangleChain 1) ⟨0, by omega⟩) ≃g singleTriangleChain (k + 1) :=
        { toFun := f
          invFun := g
          left_inv := fun x ↦ by
            rcases x with u | ⟨w, hw⟩
            · dsimp only [f, g]; simp only [u.isLt, ↓reduceDIte]
            · have hw_pos : 0 < w.val := Nat.pos_of_ne_zero (fun h0 ↦ hw (Fin.ext h0))
              have hnot : ¬ (2 * k + w.val < 2 * k + 1) := by omega
              dsimp only [f, g]; simp only [hnot, ↓reduceDIte]
              congr 1; apply Subtype.ext; ext; dsimp; omega
          right_inv := fun y ↦ by
            by_cases h : y.val < 2 * k + 1
            · dsimp only [f, g]; simp only [h, ↓reduceDIte]
            · dsimp only [f, g]; simp only [h, ↓reduceDIte]; have := y.isLt; ext; dsimp; omega
          map_rel_iff' := fun {x y} ↦ by
            rcases x with u | ⟨a, ha⟩ <;> rcases y with v | ⟨b, hb⟩
            · change (singleTriangleChain (k + 1)).Adj (f (Sum.inl u)) (f (Sum.inl v)) ↔ _
              simp only [f, seriesCompose_adj_inl_inl, singleTriangleChain, ne_eq, Fin.ext_iff]
              constructor
              · rintro ⟨hne, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hu := u.isLt; have hv := v.isLt
                  have hjlt : j.val < k := by
                    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                  exact ⟨hne, Or.inl ⟨⟨j.val, hjlt⟩, hj⟩⟩
                · have hu := u.isLt; have hv := v.isLt
                  have hjlt : j.val < k := by
                    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                  exact ⟨hne, Or.inr ⟨⟨j.val, hjlt⟩, hj⟩⟩
              · rintro ⟨hne, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · exact ⟨hne, Or.inl ⟨⟨j.val, by omega⟩, hj⟩⟩
                · exact ⟨hne, Or.inr ⟨⟨j.val, by omega⟩, hj⟩⟩
            · change (singleTriangleChain (k + 1)).Adj (f (Sum.inl u)) (f (Sum.inr ⟨b, hb⟩)) ↔ _
              have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 ↦ hb (Fin.ext h0))
              simp only [f, seriesCompose_adj_inl_inr, singleTriangleChain, ne_eq, Fin.ext_iff]
              constructor
              · rintro ⟨_, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hu := u.isLt; have hb3 := b.isLt
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · refine ⟨by omega, by omega, Or.inl ⟨⟨0, by omega⟩, ?_⟩⟩; dsimp; omega
                  · omega
                  · refine ⟨by omega, by omega, Or.inl ⟨⟨0, by omega⟩, ?_⟩⟩; dsimp; omega
                · have hu := u.isLt; have hb3 := b.isLt
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
              · rintro ⟨hu_eq, _, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hj0 : j.val = 0 := by omega
                  refine ⟨by omega, Or.inl ⟨⟨k, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega)
                · have hj0 : j.val = 0 := by omega
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            · change (singleTriangleChain (k + 1)).Adj (f (Sum.inr ⟨a, ha⟩)) (f (Sum.inl v)) ↔ _
              have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 ↦ ha (Fin.ext h0))
              simp only [f, seriesCompose_adj_inr_inl, singleTriangleChain, ne_eq, Fin.ext_iff]
              constructor
              · rintro ⟨_, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hv := v.isLt; have ha3 := a.isLt
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                · have hv := v.isLt; have ha3 := a.isLt
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · refine ⟨by omega, by omega, Or.inl ⟨⟨0, by omega⟩, ?_⟩⟩; dsimp; omega
                  · omega
                  · refine ⟨by omega, by omega, Or.inl ⟨⟨0, by omega⟩, ?_⟩⟩; dsimp; omega
              · rintro ⟨hv_eq, _, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hj0 : j.val = 0 := by omega
                  refine ⟨by omega, Or.inr ⟨⟨k, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega)
                · have hj0 : j.val = 0 := by omega
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            · change (singleTriangleChain (k + 1)).Adj
                (f (Sum.inr ⟨a, ha⟩)) (f (Sum.inr ⟨b, hb⟩)) ↔ _
              have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 ↦ ha (Fin.ext h0))
              have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 ↦ hb (Fin.ext h0))
              simp only [f, seriesCompose_adj_inr_inr, singleTriangleChain, ne_eq, Fin.ext_iff]
              constructor
              · rintro ⟨hne, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have ha3 := a.isLt; have hb3 := b.isLt
                  refine ⟨by omega, Or.inl ⟨⟨0, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega)
                · have ha3 := a.isLt; have hb3 := b.isLt
                  refine ⟨by omega, Or.inr ⟨⟨0, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega)
              · rintro ⟨hne, (⟨j, hj⟩ | ⟨j, hj⟩)⟩
                · have hj0 : j.val = 0 := by omega
                  refine ⟨by omega, Or.inl ⟨⟨k, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega)
                · have hj0 : j.val = 0 := by omega
                  refine ⟨by omega, Or.inr ⟨⟨k, by omega⟩, ?_⟩⟩
                  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp; omega) }
      exact IsTwoTerminalSeriesParallel.iso e rfl rfl hser

/-- Helper: adding edge `(s, t)` (in parallel with `K_2`) preserves `IsTwoTerminalSeriesParallel`.
-/
private lemma isTwoTerminalSeriesParallel_add_terminal_edge {V : Type}
    {G G' : SimpleGraph V} {s t : V} (hst : s ≠ t)
    (hG : IsTwoTerminalSeriesParallel G s t)
    (hG' : ∀ u v : V, G'.Adj u v ↔ G.Adj u v ∨ (u = s ∧ v = t) ∨ (u = t ∧ v = s)) :
    IsTwoTerminalSeriesParallel G' s t := by
  have hpar := IsTwoTerminalSeriesParallel.parallel hG isTwoTerminalSeriesParallel_fin2
  let e : (parallelCompose G s t (SimpleGraph.completeGraph (Fin 2)) 0 1) ≃g G' :=
    { toFun := fun x ↦ match x with
        | Sum.inl u => u
        | Sum.inr ⟨w, hw0, hw1⟩ =>
          False.elim (match w with | ⟨0, _⟩ => hw0 rfl | ⟨1, _⟩ => hw1 rfl)
      invFun := Sum.inl
      left_inv := fun x ↦ by
        rcases x with u | ⟨w, hw0, hw1⟩
        · rfl
        · fin_cases w <;> simp at hw0 hw1
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | ⟨w, hw0, hw1⟩
        · rcases y with v | ⟨w, hw0, hw1⟩
          · change G'.Adj u v ↔ _
            rw [hG', parallelCompose_adj_inl_inl]
            have h01 : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1 := by decide
            simp only [h01, and_true]
            constructor
            · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h.ne, Or.inl h⟩
              · exact ⟨by rw [h1, h2]; exact hst, Or.inr (Or.inl ⟨h1, h2⟩)⟩
              · exact ⟨by rw [h1, h2]; exact hst.symm, Or.inr (Or.inr ⟨h1, h2⟩)⟩
            · rintro ⟨_, h⟩; exact h
          · fin_cases w <;> simp at hw0 hw1
        · fin_cases w <;> simp at hw0 hw1 }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hpar

/-- Auxiliary graph between `a` (`0`) and `t` (`2*k`) with `k`-triangle chain, direct edge
`(0, 2*k)`, and `r` parallel padding vertices `2*k + 1 + m`. -/
private def chainWithEdgeAndPad (k r : ℕ) : SimpleGraph (Fin (2 * k + 1 + r)) where
  Adj u v :=
    let isBase (x y : ℕ) : Prop :=
      (x = 0 ∧ y = 2 * k) ∨
      (∃ j : Fin k,
        (x = 2 * j.val ∧ y = 2 * j.val + 1) ∨
        (x = 2 * j.val + 1 ∧ y = 2 * j.val + 2) ∨
        (x = 2 * j.val ∧ y = 2 * j.val + 2)) ∨
      (∃ m : Fin r,
        (x = 0 ∧ y = 2 * k + 1 + m.val) ∨ (x = 2 * k ∧ y = 2 * k + 1 + m.val))
    u ≠ v ∧ (isBase u.val v.val ∨ isBase v.val u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isTwoTerminalSeriesParallel_chainWithEdgeAndPad (k r : ℕ) (hk : 1 ≤ k) :
    IsTwoTerminalSeriesParallel (chainWithEdgeAndPad k r) ⟨0, by omega⟩ ⟨2 * k, by omega⟩ := by
  induction r with
  | zero =>
    have hbase := isTwoTerminalSeriesParallel_singleTriangleChain k hk
    have hne : (⟨0, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨2 * k, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
    refine isTwoTerminalSeriesParallel_add_terminal_edge hne hbase (fun u v ↦ ?_)
    simp only [chainWithEdgeAndPad, singleTriangleChain, Fin.ext_iff, ne_eq]
    constructor
    · rintro ⟨hne, (⟨h1, h2⟩ | ⟨j, hj⟩ | ⟨m, _⟩) | (⟨h1, h2⟩ | ⟨j, hj⟩ | ⟨m, _⟩)⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨hne, Or.inl ⟨j, hj⟩⟩
      · exact Fin.elim0 m
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inl ⟨hne, Or.inr ⟨j, hj⟩⟩
      · exact Fin.elim0 m
    · rintro (⟨hne, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact ⟨hne, Or.inl (Or.inr (Or.inl ⟨j, hj⟩))⟩
        · exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨j, hj⟩))⟩
      · exact ⟨by omega, Or.inl (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inl ⟨h2, h1⟩)⟩
  | succ r ih =>
    let ι : Fin (2 * k + 1 + r) ⊕ Unit ≃ Fin (2 * k + 1 + (r + 1)) :=
      { toFun := fun x ↦ match x with
          | Sum.inl u => ⟨u.val, by omega⟩
          | Sum.inr () => ⟨2 * k + 1 + r, by omega⟩
        invFun := fun y ↦ if h : y.val < 2 * k + 1 + r then Sum.inl ⟨y.val, h⟩ else Sum.inr ()
        left_inv := fun x ↦ by
          rcases x with u | ⟨⟩
          · simp [u.isLt]
          · simp
        right_inv := fun y ↦ by
          by_cases h : y.val < 2 * k + 1 + r
          · simp [h]
          · simp only [h, ↓reduceDIte]; have := y.isLt; ext; dsimp; omega }
    refine isTwoTerminalSeriesParallel_add_parallel_p3 ih ι rfl rfl ?_ ?_
    · intro u v
      simp only [chainWithEdgeAndPad, ι, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff]
      constructor
      · rintro ⟨hne, (h | h | ⟨m, hm⟩) | (h | h | ⟨m, hm⟩)⟩
        · exact ⟨hne, Or.inl (Or.inl h)⟩
        · exact ⟨hne, Or.inl (Or.inr (Or.inl h))⟩
        · have hmlt : m.val < r := by have hu := u.isLt; have hv := v.isLt; omega
          exact ⟨hne, Or.inl (Or.inr (Or.inr ⟨⟨m.val, hmlt⟩, hm⟩))⟩
        · exact ⟨hne, Or.inr (Or.inl h)⟩
        · exact ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
        · have hmlt : m.val < r := by have hu := u.isLt; have hv := v.isLt; omega
          exact ⟨hne, Or.inr (Or.inr (Or.inr ⟨⟨m.val, hmlt⟩, hm⟩))⟩
      · rintro ⟨hne, (h | h | ⟨m, hm⟩) | (h | h | ⟨m, hm⟩)⟩
        · exact ⟨hne, Or.inl (Or.inl h)⟩
        · exact ⟨hne, Or.inl (Or.inr (Or.inl h))⟩
        · exact ⟨hne, Or.inl (Or.inr (Or.inr ⟨⟨m.val, by omega⟩, hm⟩))⟩
        · exact ⟨hne, Or.inr (Or.inl h)⟩
        · exact ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨hne, Or.inr (Or.inr (Or.inr ⟨⟨m.val, by omega⟩, hm⟩))⟩
    · intro u
      simp only [chainWithEdgeAndPad, ι, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff]
      constructor
      · rintro ⟨_, (h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
        · omega
        · have hjlt := j.isLt; omega
        · omega
        · omega
        · have hjlt := j.isLt; omega
        · omega
      · rintro (h | h)
        · refine ⟨by omega, Or.inl (Or.inr (Or.inr ⟨⟨r, by omega⟩, Or.inl ⟨h, rfl⟩⟩))⟩
        · refine ⟨by omega, Or.inl (Or.inr (Or.inr ⟨⟨r, by omega⟩, Or.inr ⟨h, rfl⟩⟩))⟩

/-- Single branch of `spTriangleChainAux k r` between terminals `0` (`s`) and `2*k + 1` (`t`):
edge `0 - 1` (`s - a`), edge `1 - (2*k + 1)` (`a - t`), `k`-triangle chain between `1` and `2*k+1`,
plus `r` parallel degree-2 vertices `2*k + 2 + m` adjacent to `1` and `2*k + 1`. -/
private def oneBranchGraph (k r : ℕ) : SimpleGraph (Fin (2 * k + 2 + r)) where
  Adj u v :=
    let isBase (x y : ℕ) : Prop :=
      (x = 0 ∧ y = 1) ∨
      (x = 1 ∧ y = 2 * k + 1) ∨
      (∃ j : Fin k,
        (x = 1 + 2 * j.val ∧ y = 2 + 2 * j.val) ∨
        (x = 2 + 2 * j.val ∧ y = 3 + 2 * j.val) ∨
        (x = 1 + 2 * j.val ∧ y = 3 + 2 * j.val)) ∨
      (∃ m : Fin r,
        (x = 1 ∧ y = 2 * k + 2 + m.val) ∨ (x = 2 * k + 1 ∧ y = 2 * k + 2 + m.val))
    u ≠ v ∧ (isBase u.val v.val ∨ isBase v.val u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isTwoTerminalSeriesParallel_oneBranchGraph (k r : ℕ) (hk : 1 ≤ k) :
    IsTwoTerminalSeriesParallel (oneBranchGraph k r) ⟨0, by omega⟩ ⟨2 * k + 1, by omega⟩ := by
  have h1 := isTwoTerminalSeriesParallel_fin2
  have h2 := isTwoTerminalSeriesParallel_chainWithEdgeAndPad k r hk
  have hne : (⟨0, by omega⟩ : Fin (2 * k + 1 + r)) ≠ ⟨2 * k, by omega⟩ := by
    intro h; have h0 := congrArg Fin.val h; dsimp at h0; omega
  have hser := IsTwoTerminalSeriesParallel.series h1 h2 hne
  let f : Fin 2 ⊕ {w : Fin (2 * k + 1 + r) // w ≠ ⟨0, by omega⟩} → Fin (2 * k + 2 + r) :=
    fun x ↦ match x with
    | Sum.inl ⟨0, _⟩ => ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩ => ⟨1, by omega⟩
    | Sum.inr w => ⟨w.1.val + 1, by omega⟩
  let g : Fin (2 * k + 2 + r) → Fin 2 ⊕ {w : Fin (2 * k + 1 + r) // w ≠ ⟨0, by omega⟩} :=
    fun y ↦
      if h0 : y.val = 0 then Sum.inl 0
      else if h1 : y.val = 1 then Sum.inl 1
      else Sum.inr ⟨⟨y.val - 1, by omega⟩, by
        intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega⟩
  let e : (seriesCompose (SimpleGraph.completeGraph (Fin 2)) 1
      (chainWithEdgeAndPad k r) ⟨0, by omega⟩) ≃g oneBranchGraph k r :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        rcases x with u | ⟨w, hw⟩
        · fin_cases u <;> simp [f, g]
        · have hw0 : w.val ≠ 0 := fun h0 ↦ hw (Fin.ext h0)
          simp only [f, g, show w.val + 1 ≠ 0 by omega, show w.val + 1 ≠ 1 by omega, ↓reduceDIte]
          congr 1
      right_inv := fun y ↦ by
        by_cases h0 : y.val = 0
        · simp only [f, g, h0, ↓reduceDIte]; ext; exact h0.symm
        · by_cases h1 : y.val = 1
          · simp only [f, g, h1, ↓reduceDIte]; ext; exact h1.symm
          · simp only [f, g, h0, h1, ↓reduceDIte]; ext; dsimp; omega
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | ⟨a, ha⟩ <;> rcases y with v | ⟨b, hb⟩
        · change (oneBranchGraph k r).Adj (f (Sum.inl u)) (f (Sum.inl v)) ↔ _
          fin_cases u <;> fin_cases v <;>
            simp only [f, seriesCompose_adj_inl_inl, oneBranchGraph,
              SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, ne_eq, Fin.ext_iff]
          · simp
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by omega, Or.inl (Or.inl ⟨trivial, trivial⟩)⟩⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨by omega, Or.inr (Or.inl ⟨trivial, trivial⟩)⟩⟩
          · simp
        · change (oneBranchGraph k r).Adj (f (Sum.inl u)) (f (Sum.inr ⟨b, hb⟩)) ↔ _
          have hb0 : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
          fin_cases u
          · simp only [f, seriesCompose_adj_inl_inr, oneBranchGraph, chainWithEdgeAndPad,
              ne_eq, Fin.ext_iff]
            constructor
            · rintro ⟨_, (h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩ <;> omega
            · rintro ⟨h, _⟩; simp at h
          · simp only [f, seriesCompose_adj_inl_inr, oneBranchGraph, chainWithEdgeAndPad,
              ne_eq, Fin.ext_iff]
            constructor
            · rintro ⟨_, (h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
              · omega
              · exact ⟨rfl, by omega, Or.inl (Or.inl ⟨trivial, by omega⟩)⟩
              · exact ⟨rfl, by omega, Or.inl (Or.inr (Or.inl ⟨j, by omega⟩))⟩
              · rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨rfl, by omega, Or.inl (Or.inr (Or.inr ⟨m, Or.inl ⟨trivial, by omega⟩⟩))⟩
                · omega
              · omega
              · omega
              · omega
              · omega
            · rintro ⟨_, _, (h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
              · exact ⟨by omega, Or.inl (Or.inr (Or.inl ⟨trivial, by omega⟩))⟩
              · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨j, by omega⟩)))⟩
              · rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨by omega,
                    Or.inl (Or.inr (Or.inr (Or.inr ⟨m, Or.inl ⟨trivial, by omega⟩⟩)))⟩
                · omega
              · omega
              · omega
              · omega
        · change (oneBranchGraph k r).Adj (f (Sum.inr ⟨a, ha⟩)) (f (Sum.inl v)) ↔ _
          have ha0 : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
          fin_cases v
          · simp only [f, seriesCompose_adj_inr_inl, oneBranchGraph, chainWithEdgeAndPad,
              ne_eq, Fin.ext_iff]
            constructor
            · rintro ⟨_, (h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩ <;> omega
            · rintro ⟨h, _⟩; simp at h
          · simp only [f, seriesCompose_adj_inr_inl, oneBranchGraph, chainWithEdgeAndPad,
              ne_eq, Fin.ext_iff]
            constructor
            · rintro ⟨_, (h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact ⟨rfl, by omega, Or.inl (Or.inl ⟨trivial, by omega⟩)⟩
              · exact ⟨rfl, by omega, Or.inl (Or.inr (Or.inl ⟨j, by omega⟩))⟩
              · rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨rfl, by omega, Or.inl (Or.inr (Or.inr ⟨m, Or.inl ⟨trivial, by omega⟩⟩))⟩
                · omega
            · rintro ⟨_, _, (h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
              · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))⟩
              · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega⟩)))⟩
              · rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨by omega,
                    Or.inr (Or.inr (Or.inr (Or.inr ⟨m, Or.inl ⟨trivial, by omega⟩⟩)))⟩
                · omega
              · omega
              · omega
              · omega
        · change (oneBranchGraph k r).Adj (f (Sum.inr ⟨a, ha⟩)) (f (Sum.inr ⟨b, hb⟩)) ↔ _
          have ha0 : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
          have hb0 : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
          simp only [f, seriesCompose_adj_inr_inr, oneBranchGraph, chainWithEdgeAndPad,
            ne_eq, Fin.ext_iff]
          constructor
          · rintro ⟨hne, (h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
            · omega
            · omega
            · exact ⟨by omega, Or.inl (Or.inr (Or.inl ⟨j, by omega⟩))⟩
            · exact ⟨by omega, Or.inl (Or.inr (Or.inr ⟨m, by omega⟩))⟩
            · omega
            · omega
            · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨j, by omega⟩))⟩
            · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨m, by omega⟩))⟩
          · rintro ⟨hne, (h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | ⟨j, hj⟩ | ⟨m, hm⟩)⟩
            · omega
            · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨j, by omega⟩)))⟩
            · exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨m, by omega⟩)))⟩
            · omega
            · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega⟩)))⟩
            · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨m, by omega⟩)))⟩ }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hser

/-- Directed edge predicate for a single branch of `spTriangleChainAux k r` at offset `off`. -/
private def spBranchEdge (k off x y : ℕ) : Prop :=
  (x = 0 ∧ y = off) ∨ (x = 1 ∧ y = off) ∨
  ∃ j : Fin k,
    let uj := off + 2 * j.val
    let wj := off + 2 * j.val + 1
    let unext := if j.val + 1 < k then off + 2 * (j.val + 1) else 1
    (x = uj ∧ y = wj) ∨ (x = wj ∧ y = unext) ∨ (x = uj ∧ y = unext)

/-- Directed padding-vertex edge predicate in `spTriangleChainAux k r`. -/
private def spPadEdge (k r x y : ℕ) : Prop :=
  ∃ m : Fin r, (x = 2 ∧ y = 2 + 6 * k + m.val) ∨ (x = 1 ∧ y = 2 + 6 * k + m.val)

/-- Combined directed edge predicate for `spTriangleChainAux k r`. -/
private def spChainDirEdge (k r x y : ℕ) : Prop :=
  (x = 0 ∧ y = 1) ∨ spBranchEdge k 2 x y ∨ spBranchEdge k (2 + 2 * k) x y ∨
  spBranchEdge k (2 + 4 * k) x y ∨ spPadEdge k r x y

private lemma spTriangleChainAux_adj_nat {k r : ℕ} {u v : Fin (2 + 6 * k + r)} :
    (spTriangleChainAux k r).Adj u v ↔
      u ≠ v ∧ (spChainDirEdge k r u.val v.val ∨ spChainDirEdge k r v.val u.val) := by
  rw [spTriangleChainAux_adj]
  have hbr : ∀ x y : ℕ,
      (∃ b : Fin 3, spBranchEdge k (2 + 2 * k * b.val) x y) ↔
        spBranchEdge k 2 x y ∨ spBranchEdge k (2 + 2 * k) x y ∨
        spBranchEdge k (2 + 4 * k) x y := fun x y ↦ by
    constructor
    · rintro ⟨b, hb⟩
      fin_cases b
      · left; simpa using hb
      · right; left; simpa using hb
      · right; right
        dsimp only at hb
        rwa [show 2 + 2 * k * 2 = 2 + 4 * k by ring] at hb
    · rintro (h | h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
      · exact ⟨2, by
          change spBranchEdge k (2 + 2 * k * 2) x y
          rwa [show 2 + 2 * k * 2 = 2 + 4 * k by ring]⟩
  simp only [spChainDirEdge, spBranchEdge, spPadEdge] at hbr ⊢
  constructor
  · rintro ⟨hne, (h | h | h) | (h | h | h)⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · rcases (hbr u.val v.val).mp h with h1 | h2 | h3
      · exact ⟨hne, Or.inl (Or.inr (Or.inl h1))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inl h2)))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h3))))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · rcases (hbr v.val u.val).mp h with h1 | h2 | h3
      · exact ⟨hne, Or.inr (Or.inr (Or.inl h1))⟩
      · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩
      · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  · rintro ⟨hne, (h | h | h | h | h) | (h | h | h | h | h)⟩
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inl ((hbr u.val v.val).mpr (Or.inl h))))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inl ((hbr u.val v.val).mpr (Or.inr (Or.inl h)))))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inl ((hbr u.val v.val).mpr (Or.inr (Or.inr h)))))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inr h))⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl ((hbr v.val u.val).mpr (Or.inl h))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl ((hbr v.val u.val).mpr (Or.inr (Or.inl h)))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl ((hbr v.val u.val).mpr (Or.inr (Or.inr h)))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr h))⟩

private lemma spBranchEdge_bounds {k off x y : ℕ} (hk : 1 ≤ k) (h : spBranchEdge k off x y) :
    (x = 0 ∨ x = 1 ∨ (off ≤ x ∧ x < off + 2 * k)) ∧
    (y = 1 ∨ (off ≤ y ∧ y < off + 2 * k)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj⟩
  · exact ⟨Or.inl rfl, Or.inr ⟨le_rfl, by omega⟩⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr ⟨le_rfl, by omega⟩⟩
  · have := j.isLt; split_ifs at hj <;> omega

private lemma spPadEdge_bounds {k r x y : ℕ} (h : spPadEdge k r x y) :
    (x = 2 ∨ x = 1) ∧ 2 + 6 * k ≤ y ∧ y < 2 + 6 * k + r := by
  rcases h with ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨by omega, by omega, by omega⟩

/-- Coordinate map from `oneBranchGraph k 0` (`0..2k+1`) to `spTriangleChainAux` at offset `off`. -/
private def mapBr (k off a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = 2 * k + 1 then 1 else off + (a - 1)

private lemma spBranchEdge_to_oneBranch {k off : ℕ} (hk : 1 ≤ k) (hoff : 2 ≤ off)
    {a b : Fin (2 * k + 2 + 0)}
    (h : spBranchEdge k off (mapBr k off a.val) (mapBr k off b.val)) :
    (oneBranchGraph k 0).Adj a b := by
  have ha := a.isLt; have hb := b.isLt
  dsimp only [spBranchEdge, mapBr] at h
  dsimp only [oneBranchGraph]; simp only [ne_eq, Fin.ext_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj⟩
  · have ha0 : a.val = 0 := by split_ifs at h1 <;> omega
    have hb1 : b.val = 1 := by split_ifs at h2 <;> omega
    exact ⟨by omega, Or.inl (Or.inl ⟨ha0, hb1⟩)⟩
  · have ha1 : a.val = 2 * k + 1 := by split_ifs at h1 <;> omega
    have hb1 : b.val = 1 := by split_ifs at h2 <;> omega
    exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hb1, ha1⟩))⟩
  · have := j.isLt
    have hj' : (a.val = 1 + 2 * j.val ∧ b.val = 2 + 2 * j.val) ∨
        (a.val = 2 + 2 * j.val ∧ b.val = 3 + 2 * j.val) ∨
        (a.val = 1 + 2 * j.val ∧ b.val = 3 + 2 * j.val) := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;> omega
    exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨j, hj'⟩)))⟩

private lemma oneBranch_to_spBranchEdge {k off : ℕ} (hk : 1 ≤ k) (hoff : 2 ≤ off)
    {a b : Fin (2 * k + 2 + 0)} (h : (oneBranchGraph k 0).Adj a b) :
    spBranchEdge k off (mapBr k off a.val) (mapBr k off b.val) ∨
    spBranchEdge k off (mapBr k off b.val) (mapBr k off a.val) := by
  have hdir : ∀ x y : Fin (2 * k + 2 + 0),
      ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2 * k + 1) ∨
        (∃ j : Fin k,
          (x.val = 1 + 2 * j.val ∧ y.val = 2 + 2 * j.val) ∨
          (x.val = 2 + 2 * j.val ∧ y.val = 3 + 2 * j.val) ∨
          (x.val = 1 + 2 * j.val ∧ y.val = 3 + 2 * j.val)) ∨
        (∃ m : Fin 0, (x.val = 1 ∧ y.val = 2 * k + 2 + m.val) ∨
          (x.val = 2 * k + 1 ∧ y.val = 2 * k + 2 + m.val))) →
      spBranchEdge k off (mapBr k off x.val) (mapBr k off y.val) ∨
      spBranchEdge k off (mapBr k off y.val) (mapBr k off x.val) := by
    intro x y hx
    dsimp only [spBranchEdge, mapBr]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj⟩ | ⟨m, _⟩
    · left; left; split_ifs <;> omega
    · right; right; left; split_ifs <;> omega
    · left; right; right; refine ⟨j, ?_⟩
      have := j.isLt; split_ifs <;> omega
    · exact Fin.elim0 m
  rcases h with ⟨_, h1 | h2⟩
  · exact hdir a b h1
  · exact (hdir b a h2).symm

private lemma spBranchEdge_symm_iff_oneBranch {k off : ℕ} (hk : 1 ≤ k) (hoff : 2 ≤ off)
    (a b : Fin (2 * k + 2 + 0)) :
    (spBranchEdge k off (mapBr k off a.val) (mapBr k off b.val) ∨
      spBranchEdge k off (mapBr k off b.val) (mapBr k off a.val)) ↔
    (oneBranchGraph k 0).Adj a b :=
  ⟨fun h ↦ h.elim (spBranchEdge_to_oneBranch hk hoff)
      (fun h' ↦ (spBranchEdge_to_oneBranch hk hoff h').symm),
    oneBranch_to_spBranchEdge hk hoff⟩

/-- Coordinate map from `oneBranchGraph k r` to branch 0 of `spTriangleChainAux k r`. -/
private def mapBr0 (k a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = 2 * k + 1 then 1
  else if a ≤ 2 * k then 1 + a else 2 + 6 * k + (a - (2 * k + 2))

private lemma spBranch0_to_oneBranch {k r : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2 + r)}
    (h : spBranchEdge k 2 (mapBr0 k a.val) (mapBr0 k b.val) ∨
      spPadEdge k r (mapBr0 k a.val) (mapBr0 k b.val)) :
    (oneBranchGraph k r).Adj a b := by
  have ha := a.isLt; have hb := b.isLt
  dsimp only [spBranchEdge, spPadEdge, mapBr0] at h
  dsimp only [oneBranchGraph]; simp only [ne_eq, Fin.ext_iff]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj⟩) | ⟨m, hm⟩
  · have ha0 : a.val = 0 := by split_ifs at h1 <;> omega
    have hb1 : b.val = 1 := by split_ifs at h2 <;> omega
    exact ⟨by omega, Or.inl (Or.inl ⟨ha0, hb1⟩)⟩
  · have ha1 : a.val = 2 * k + 1 := by split_ifs at h1 <;> omega
    have hb1 : b.val = 1 := by split_ifs at h2 <;> omega
    exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hb1, ha1⟩))⟩
  · have := j.isLt
    have hj' : (a.val = 1 + 2 * j.val ∧ b.val = 2 + 2 * j.val) ∨
        (a.val = 2 + 2 * j.val ∧ b.val = 3 + 2 * j.val) ∨
        (a.val = 1 + 2 * j.val ∧ b.val = 3 + 2 * j.val) := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;> omega
    exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨j, hj'⟩)))⟩
  · have := m.isLt
    have hm' : (a.val = 1 ∧ b.val = 2 * k + 2 + m.val) ∨
        (a.val = 2 * k + 1 ∧ b.val = 2 * k + 2 + m.val) := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h1 h2 <;> omega
    exact ⟨by omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨m, hm'⟩)))⟩

private lemma oneBranch_to_spBranch0 {k r : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2 + r)}
    (h : (oneBranchGraph k r).Adj a b) :
    (spBranchEdge k 2 (mapBr0 k a.val) (mapBr0 k b.val) ∨
      spPadEdge k r (mapBr0 k a.val) (mapBr0 k b.val)) ∨
    (spBranchEdge k 2 (mapBr0 k b.val) (mapBr0 k a.val) ∨
      spPadEdge k r (mapBr0 k b.val) (mapBr0 k a.val)) := by
  have hdir : ∀ x y : Fin (2 * k + 2 + r),
      ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2 * k + 1) ∨
        (∃ j : Fin k,
          (x.val = 1 + 2 * j.val ∧ y.val = 2 + 2 * j.val) ∨
          (x.val = 2 + 2 * j.val ∧ y.val = 3 + 2 * j.val) ∨
          (x.val = 1 + 2 * j.val ∧ y.val = 3 + 2 * j.val)) ∨
        (∃ m : Fin r, (x.val = 1 ∧ y.val = 2 * k + 2 + m.val) ∨
          (x.val = 2 * k + 1 ∧ y.val = 2 * k + 2 + m.val))) →
      (spBranchEdge k 2 (mapBr0 k x.val) (mapBr0 k y.val) ∨
        spPadEdge k r (mapBr0 k x.val) (mapBr0 k y.val)) ∨
      (spBranchEdge k 2 (mapBr0 k y.val) (mapBr0 k x.val) ∨
        spPadEdge k r (mapBr0 k y.val) (mapBr0 k x.val)) := by
    intro x y hx
    dsimp only [spBranchEdge, spPadEdge, mapBr0]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj⟩ | ⟨m, hm⟩
    · left; left; left; split_ifs <;> omega
    · right; left; right; left; split_ifs <;> omega
    · left; left; right; right; refine ⟨j, ?_⟩
      have := j.isLt; split_ifs <;> omega
    · left; right; refine ⟨m, ?_⟩
      have := m.isLt; split_ifs <;> omega
  rcases h with ⟨_, h1 | h2⟩
  · exact hdir a b h1
  · exact (hdir b a h2).symm

private lemma spBranch0_symm_iff_oneBranch {k r : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 2 + r)) :
    ((spBranchEdge k 2 (mapBr0 k a.val) (mapBr0 k b.val) ∨
        spPadEdge k r (mapBr0 k a.val) (mapBr0 k b.val)) ∨
      (spBranchEdge k 2 (mapBr0 k b.val) (mapBr0 k a.val) ∨
        spPadEdge k r (mapBr0 k b.val) (mapBr0 k a.val))) ↔
    (oneBranchGraph k r).Adj a b :=
  ⟨fun h ↦ h.elim (spBranch0_to_oneBranch hk) (fun h' ↦ (spBranch0_to_oneBranch hk h').symm),
    oneBranch_to_spBranch0 hk⟩

private lemma oneBranch_no_terminal_edge (k r' : ℕ) (hk : 1 ≤ k) :
    ¬ (oneBranchGraph k r').Adj ⟨0, by omega⟩ ⟨2 * k + 1, by omega⟩ := by
  simp only [oneBranchGraph, ne_eq, Fin.ext_iff, not_and]
  intro _
  rintro ((h | h | ⟨j, hj⟩ | ⟨m, hm⟩) | (h | h | ⟨j, hj⟩ | ⟨m, hm⟩)) <;> omega

private lemma spChain_no_cross {k r : ℕ} (hk : 1 ≤ k) (x y : Fin (2 + 6 * k + r)) :
    ((2 ≤ x.val ∧ x.val < 2 + 2 * k ∨ 2 + 6 * k ≤ x.val) →
      (2 + 2 * k ≤ y.val ∧ y.val < 2 + 6 * k) → ¬ (spTriangleChainAux k r).Adj x y) ∧
    ((2 + 2 * k ≤ x.val ∧ x.val < 2 + 4 * k) →
      (2 + 4 * k ≤ y.val ∧ y.val < 2 + 6 * k) → ¬ (spTriangleChainAux k r).Adj x y) := by
  have h1 : ∀ a b : ℕ, (2 ≤ a ∧ a < 2 + 2 * k ∨ 2 + 6 * k ≤ a) →
      (2 + 2 * k ≤ b ∧ b < 2 + 6 * k) →
      ¬ spChainDirEdge k r a b ∧ ¬ spChainDirEdge k r b a := by
    intro a b ha hb
    constructor <;> (
      rintro (h | h | h | h | h)
      · omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spPadEdge_bounds h; omega)
  have h2 : ∀ a b : ℕ, (2 + 2 * k ≤ a ∧ a < 2 + 4 * k) →
      (2 + 4 * k ≤ b ∧ b < 2 + 6 * k) →
      ¬ spChainDirEdge k r a b ∧ ¬ spChainDirEdge k r b a := by
    intro a b ha hb
    constructor <;> (
      rintro (h | h | h | h | h)
      · omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spBranchEdge_bounds hk h; omega
      · have := spPadEdge_bounds h; omega)
  refine ⟨fun hx hy hadj ↦ ?_, fun hx hy hadj ↦ ?_⟩
  · rw [spTriangleChainAux_adj_nat] at hadj
    exact hadj.2.elim (h1 x.val y.val hx hy).1 (h1 x.val y.val hx hy).2
  · rw [spTriangleChainAux_adj_nat] at hadj
    exact hadj.2.elim (h2 x.val y.val hx hy).1 (h2 x.val y.val hx hy).2

private lemma spChain_adj_of_br0 {k r : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2 + r)}
    {x y : Fin (2 + 6 * k + r)}
    (hx : x.val = mapBr0 k a.val) (hy : y.val = mapBr0 k b.val)
    (hnot01 : ¬ (x.val < 2 ∧ y.val < 2)) :
    (spTriangleChainAux k r).Adj x y ↔ (oneBranchGraph k r).Adj a b := by
  have hrange : ∀ c : Fin (2 * k + 2 + r),
      mapBr0 k c.val < 2 ∨ (2 ≤ mapBr0 k c.val ∧ mapBr0 k c.val < 2 + 2 * k) ∨
      2 + 6 * k ≤ mapBr0 k c.val := fun c ↦ by
    dsimp only [mapBr0]; split_ifs <;> omega
  have hxa := hrange a; have hyb := hrange b
  rw [spTriangleChainAux_adj_nat, ← spBranch0_symm_iff_oneBranch hk a b, ← hx, ← hy]
  constructor
  · rintro ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩
    · omega
    · exact Or.inl (Or.inl h)
    · have := spBranchEdge_bounds hk h; omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inl (Or.inr h)
    · omega
    · exact Or.inr (Or.inl h)
    · have := spBranchEdge_bounds hk h; omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inr (Or.inr h)
  · intro h
    have hne : x ≠ y := by
      have hab := (spBranch0_symm_iff_oneBranch hk a b).mp (by rwa [← hx, ← hy])
      intro hxy; apply hab.ne
      have hv : mapBr0 k a.val = mapBr0 k b.val := by rw [← hx, ← hy, hxy]
      have ha := a.isLt; have hb := b.isLt
      dsimp only [mapBr0] at hv; split_ifs at hv <;> (ext; omega)
    rcases h with (h | h) | (h | h)
    · exact ⟨hne, Or.inl (Or.inr (Or.inl h))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

private lemma spChain_adj_of_br1 {k r : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2 + 0)}
    {x y : Fin (2 + 6 * k + r)}
    (hx : x.val = mapBr k (2 + 2 * k) a.val) (hy : y.val = mapBr k (2 + 2 * k) b.val)
    (hnot01 : ¬ (x.val < 2 ∧ y.val < 2)) :
    (spTriangleChainAux k r).Adj x y ↔ (oneBranchGraph k 0).Adj a b := by
  have hrange : ∀ c : Fin (2 * k + 2 + 0),
      mapBr k (2 + 2 * k) c.val < 2 ∨
      (2 + 2 * k ≤ mapBr k (2 + 2 * k) c.val ∧ mapBr k (2 + 2 * k) c.val < 2 + 4 * k) := fun c ↦ by
    have := c.isLt; dsimp only [mapBr]; split_ifs <;> omega
  have hxa := hrange a; have hyb := hrange b
  rw [spTriangleChainAux_adj_nat,
    ← spBranchEdge_symm_iff_oneBranch (off := 2 + 2 * k) hk (by omega) a b, ← hx, ← hy]
  constructor
  · rintro ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩
    · omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inl h
    · have := spBranchEdge_bounds hk h; omega
    · have := spPadEdge_bounds h; omega
    · omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inr h
    · have := spBranchEdge_bounds hk h; omega
    · have := spPadEdge_bounds h; omega
  · intro h
    have hne : x ≠ y := by
      have hab := (spBranchEdge_symm_iff_oneBranch (off := 2 + 2 * k) hk (by omega) a b).mp
        (by rwa [← hx, ← hy])
      intro hxy; apply hab.ne
      have hv : mapBr k (2 + 2 * k) a.val = mapBr k (2 + 2 * k) b.val := by rw [← hx, ← hy, hxy]
      have ha := a.isLt; have hb := b.isLt
      dsimp only [mapBr] at hv; split_ifs at hv <;> (ext; omega)
    rcases h with h | h
    · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩

private lemma spChain_adj_of_br2 {k r : ℕ} (hk : 1 ≤ k) {a b : Fin (2 * k + 2 + 0)}
    {x y : Fin (2 + 6 * k + r)}
    (hx : x.val = mapBr k (2 + 4 * k) a.val) (hy : y.val = mapBr k (2 + 4 * k) b.val)
    (hnot01 : ¬ (x.val < 2 ∧ y.val < 2)) :
    (spTriangleChainAux k r).Adj x y ↔ (oneBranchGraph k 0).Adj a b := by
  have hrange : ∀ c : Fin (2 * k + 2 + 0),
      mapBr k (2 + 4 * k) c.val < 2 ∨
      (2 + 4 * k ≤ mapBr k (2 + 4 * k) c.val ∧ mapBr k (2 + 4 * k) c.val < 2 + 6 * k) := fun c ↦ by
    have := c.isLt; dsimp only [mapBr]; split_ifs <;> omega
  have hxa := hrange a; have hyb := hrange b
  rw [spTriangleChainAux_adj_nat,
    ← spBranchEdge_symm_iff_oneBranch (off := 2 + 4 * k) hk (by omega) a b, ← hx, ← hy]
  constructor
  · rintro ⟨_, (h | h | h | h | h) | (h | h | h | h | h)⟩
    · omega
    · have := spBranchEdge_bounds hk h; omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inl h
    · have := spPadEdge_bounds h; omega
    · omega
    · have := spBranchEdge_bounds hk h; omega
    · have := spBranchEdge_bounds hk h; omega
    · exact Or.inr h
    · have := spPadEdge_bounds h; omega
  · intro h
    have hne : x ≠ y := by
      have hab := (spBranchEdge_symm_iff_oneBranch (off := 2 + 4 * k) hk (by omega) a b).mp
        (by rwa [← hx, ← hy])
      intro hxy; apply hab.ne
      have hv : mapBr k (2 + 4 * k) a.val = mapBr k (2 + 4 * k) b.val := by rw [← hx, ← hy, hxy]
      have ha := a.isLt; have hb := b.isLt
      dsimp only [mapBr] at hv; split_ifs at hv <;> (ext; omega)
    rcases h with h | h
    · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩

/-- `spTriangleChainAux k r` is two-terminal series-parallel for every `k ≥ 1`. -/
theorem isTwoTerminalSeriesParallel_spTriangleChainAux {k r : ℕ} (hk : 1 ≤ k) :
    IsTwoTerminalSeriesParallel (spTriangleChainAux k r) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let B0 := oneBranchGraph k r
  let B1 := oneBranchGraph k 0
  let s0 : Fin (2 * k + 2 + r) := ⟨0, by omega⟩
  let t0 : Fin (2 * k + 2 + r) := ⟨2 * k + 1, by omega⟩
  let s1 : Fin (2 * k + 2 + 0) := ⟨0, by omega⟩
  let t1 : Fin (2 * k + 2 + 0) := ⟨2 * k + 1, by omega⟩
  let P1 := parallelCompose (SimpleGraph.completeGraph (Fin 2)) 0 1 B0 s0 t0
  let P2 := parallelCompose P1 (Sum.inl 0) (Sum.inl 1) B1 s1 t1
  let P3 := parallelCompose P2 (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)) B1 s1 t1
  have hP3 : IsTwoTerminalSeriesParallel P3
      (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inl (Sum.inl 1))) :=
    IsTwoTerminalSeriesParallel.parallel
      (IsTwoTerminalSeriesParallel.parallel
        (IsTwoTerminalSeriesParallel.parallel isTwoTerminalSeriesParallel_fin2
          (isTwoTerminalSeriesParallel_oneBranchGraph k r hk))
        (isTwoTerminalSeriesParallel_oneBranchGraph k 0 hk))
      (isTwoTerminalSeriesParallel_oneBranchGraph k 0 hk)
  let T0 := {w : Fin (2 * k + 2 + r) // w ≠ s0 ∧ w ≠ t0}
  let T1 := {w : Fin (2 * k + 2 + 0) // w ≠ s1 ∧ w ≠ t1}
  have hT0_val : ∀ w : T0, (1 ≤ w.1.val ∧ w.1.val ≤ 2 * k) ∨
      (2 * k + 2 ≤ w.1.val ∧ w.1.val < 2 * k + 2 + r) := fun w ↦ by
    have h0 : w.1.val ≠ 0 := fun h ↦ w.2.1 (Fin.ext h)
    have ht : w.1.val ≠ 2 * k + 1 := fun h ↦ w.2.2 (Fin.ext h)
    have hlt := w.1.isLt; omega
  have hT1_val : ∀ w : T1, 1 ≤ w.1.val ∧ w.1.val ≤ 2 * k := fun w ↦ by
    have h0 : w.1.val ≠ 0 := fun h ↦ w.2.1 (Fin.ext h)
    have ht : w.1.val ≠ 2 * k + 1 := fun h ↦ w.2.2 (Fin.ext h)
    have hlt := w.1.isLt; omega
  let fwd0 : T0 → Fin (2 + 6 * k + r) := fun w ↦
    ⟨mapBr0 k w.1.val, by
      rcases hT0_val w with ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [mapBr0]; split_ifs <;> omega)⟩
  let fwd1 : T1 → Fin (2 + 6 * k + r) := fun w ↦
    ⟨mapBr k (2 + 2 * k) w.1.val, by have := hT1_val w; dsimp [mapBr]; split_ifs <;> omega⟩
  let fwd2 : T1 → Fin (2 + 6 * k + r) := fun w ↦
    ⟨mapBr k (2 + 4 * k) w.1.val, by have := hT1_val w; dsimp [mapBr]; split_ifs <;> omega⟩
  let fwd : (((Fin 2 ⊕ T0) ⊕ T1) ⊕ T1) → Fin (2 + 6 * k + r) := fun x ↦
    match x with
    | Sum.inl (Sum.inl (Sum.inl u)) => ⟨u.val, by omega⟩
    | Sum.inl (Sum.inl (Sum.inr w)) => fwd0 w
    | Sum.inl (Sum.inr w) => fwd1 w
    | Sum.inr w => fwd2 w
  let bwd : Fin (2 + 6 * k + r) → (((Fin 2 ⊕ T0) ⊕ T1) ⊕ T1) := fun y ↦
    if h2 : y.val < 2 then Sum.inl (Sum.inl (Sum.inl ⟨y.val, h2⟩))
    else if hbr0 : y.val < 2 + 2 * k then
      Sum.inl (Sum.inl (Sum.inr ⟨⟨y.val - 1, by omega⟩, by
        constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp [s0, t0] at hv; omega)⟩))
    else if hbr1 : y.val < 2 + 4 * k then
      Sum.inl (Sum.inr ⟨⟨y.val - (2 + 2 * k) + 1, by omega⟩, by
        constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp [s1, t1] at hv; omega)⟩)
    else if hbr2 : y.val < 2 + 6 * k then
      Sum.inr ⟨⟨y.val - (2 + 4 * k) + 1, by omega⟩, by
        constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp [s1, t1] at hv; omega)⟩
    else
      Sum.inl (Sum.inl (Sum.inr ⟨⟨y.val - (2 + 6 * k) + (2 * k + 2), by omega⟩, by
        constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp [s0, t0] at hv; omega)⟩))
  have hfwd0_val : ∀ w : T0,
      (2 ≤ (fwd0 w).val ∧ (fwd0 w).val < 2 + 2 * k) ∨
      (2 + 6 * k ≤ (fwd0 w).val ∧ (fwd0 w).val < 2 + 6 * k + r) := fun w ↦ by
    rcases hT0_val w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (dsimp only [fwd0, mapBr0]; split_ifs <;> omega)
  have hfwd1_val : ∀ w : T1, 2 + 2 * k ≤ (fwd1 w).val ∧ (fwd1 w).val < 2 + 4 * k := fun w ↦ by
    have := hT1_val w; dsimp only [fwd1, mapBr]; split_ifs <;> omega
  have hfwd2_val : ∀ w : T1, 2 + 4 * k ≤ (fwd2 w).val ∧ (fwd2 w).val < 2 + 6 * k := fun w ↦ by
    have := hT1_val w; dsimp only [fwd2, mapBr]; split_ifs <;> omega
  have hleft : ∀ x, bwd (fwd x) = x := by
    rintro (((u | w) | w) | w)
    · fin_cases u <;> simp [fwd, bwd]
    · rcases hT0_val w with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hval : (fwd0 w).val = 1 + w.1.val := by
          dsimp only [fwd0, mapBr0]; split_ifs <;> omega
        dsimp only [fwd, bwd]
        simp only [show ¬ ((fwd0 w).val < 2) by omega,
          show (fwd0 w).val < 2 + 2 * k by omega, ↓reduceDIte]
        congr 3; apply Subtype.ext; ext; dsimp; omega
      · have hval : (fwd0 w).val = 2 + 6 * k + (w.1.val - (2 * k + 2)) := by
          dsimp only [fwd0, mapBr0]; split_ifs <;> omega
        dsimp only [fwd, bwd]
        simp only [show ¬ ((fwd0 w).val < 2) by omega,
          show ¬ ((fwd0 w).val < 2 + 2 * k) by omega,
          show ¬ ((fwd0 w).val < 2 + 4 * k) by omega,
          show ¬ ((fwd0 w).val < 2 + 6 * k) by omega, ↓reduceDIte]
        congr 3; apply Subtype.ext; ext; dsimp; omega
    · have hw := hT1_val w
      have hval : (fwd1 w).val = 2 + 2 * k + (w.1.val - 1) := by
        dsimp only [fwd1, mapBr]; split_ifs <;> omega
      dsimp only [fwd, bwd]
      simp only [show ¬ ((fwd1 w).val < 2) by omega,
        show ¬ ((fwd1 w).val < 2 + 2 * k) by omega,
        show (fwd1 w).val < 2 + 4 * k by omega, ↓reduceDIte]
      congr 2; apply Subtype.ext; ext; dsimp; omega
    · have hw := hT1_val w
      have hval : (fwd2 w).val = 2 + 4 * k + (w.1.val - 1) := by
        dsimp only [fwd2, mapBr]; split_ifs <;> omega
      dsimp only [fwd, bwd]
      simp only [show ¬ ((fwd2 w).val < 2) by omega,
        show ¬ ((fwd2 w).val < 2 + 2 * k) by omega,
        show ¬ ((fwd2 w).val < 2 + 4 * k) by omega,
        show (fwd2 w).val < 2 + 6 * k by omega, ↓reduceDIte]
      congr 1; apply Subtype.ext; ext; dsimp; omega
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y; ext
    by_cases h2 : y.val < 2
    · simp only [bwd, h2, ↓reduceDIte, fwd]
    · by_cases hbr0 : y.val < 2 + 2 * k
      · simp only [bwd, h2, hbr0, ↓reduceDIte, fwd, fwd0, mapBr0]
        simp only [show y.val - 1 ≠ 0 by omega, show y.val - 1 ≠ 2 * k + 1 by omega,
          show y.val - 1 ≤ 2 * k by omega, ↓reduceIte]; omega
      · by_cases hbr1 : y.val < 2 + 4 * k
        · simp only [bwd, h2, hbr0, hbr1, ↓reduceDIte, fwd, fwd1, mapBr]
          simp only [show y.val - (2 + 2 * k) + 1 ≠ 0 by omega,
            show y.val - (2 + 2 * k) + 1 ≠ 2 * k + 1 by omega, ↓reduceIte]; omega
        · by_cases hbr2 : y.val < 2 + 6 * k
          · simp only [bwd, h2, hbr0, hbr1, hbr2, ↓reduceDIte, fwd, fwd2, mapBr]
            simp only [show y.val - (2 + 4 * k) + 1 ≠ 0 by omega,
              show y.val - (2 + 4 * k) + 1 ≠ 2 * k + 1 by omega, ↓reduceIte]; omega
          · have := y.isLt
            simp only [bwd, h2, hbr0, hbr1, hbr2, ↓reduceDIte, fwd, fwd0, mapBr0]
            simp only [show y.val - (2 + 6 * k) + (2 * k + 2) ≠ 0 by omega,
              show y.val - (2 + 6 * k) + (2 * k + 2) ≠ 2 * k + 1 by omega,
              show ¬ (y.val - (2 + 6 * k) + (2 * k + 2) ≤ 2 * k) by omega, ↓reduceIte]; omega
  have hB0_no : ¬ B0.Adj s0 t0 := oneBranch_no_terminal_edge k r hk
  have hB1_no : ¬ B1.Adj s1 t1 := oneBranch_no_terminal_edge k 0 hk
  have hterm0 : ∀ (u : Fin 2) (w : T0),
      (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd0 w) ↔
        (u = 0 ∧ B0.Adj s0 w.1) ∨ (u = 1 ∧ B0.Adj t0 w.1) := fun u w ↦ by
    have hfw := hfwd0_val w
    fin_cases u
    · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false]
      exact spChain_adj_of_br0 hk (a := s0) (b := w.1) rfl rfl (by dsimp; omega)
    · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or]
      exact spChain_adj_of_br0 hk (a := t0) (b := w.1)
        (by dsimp [t0, mapBr0]; split_ifs <;> omega) rfl (by dsimp; omega)
  have hterm1 : ∀ (u : Fin 2) (w : T1),
      (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd1 w) ↔
        (u = 0 ∧ B1.Adj s1 w.1) ∨ (u = 1 ∧ B1.Adj t1 w.1) := fun u w ↦ by
    have hfw := hfwd1_val w
    fin_cases u
    · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false]
      exact spChain_adj_of_br1 hk (a := s1) (b := w.1) rfl rfl (by dsimp; omega)
    · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or]
      exact spChain_adj_of_br1 hk (a := t1) (b := w.1)
        (by dsimp [t1, mapBr]; split_ifs <;> omega) rfl (by dsimp; omega)
  have hterm2 : ∀ (u : Fin 2) (w : T1),
      (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd2 w) ↔
        (u = 0 ∧ B1.Adj s1 w.1) ∨ (u = 1 ∧ B1.Adj t1 w.1) := fun u w ↦ by
    have hfw := hfwd2_val w
    fin_cases u
    · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false]
      exact spChain_adj_of_br2 hk (a := s1) (b := w.1) rfl rfl (by dsimp; omega)
    · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or]
      exact spChain_adj_of_br2 hk (a := t1) (b := w.1)
        (by dsimp [t1, mapBr]; split_ifs <;> omega) rfl (by dsimp; omega)
  let e : P3 ≃g spTriangleChainAux k r :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ((u | w) | w) | w <;> rcases y with ((v | z) | z) | z
        · change (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ _
          dsimp only [P3, P2, P1]
          simp only [parallelCompose_adj_inl_inl, hB1_no, hB0_no, and_false, or_false,
            SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
          fin_cases u <;> fin_cases v <;> simp [spTriangleChainAux_adj_nat, spChainDirEdge]
        · change (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd0 z) ↔ _
          dsimp only [P3, P2, P1]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inl_inr, hB1_no, and_false,
            or_false, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
          exact hterm0 u z
        · change (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd1 z) ↔ _
          dsimp only [P3, P2]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inl_inr, hB1_no, and_false,
            or_false, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
          exact hterm1 u z
        · change (spTriangleChainAux k r).Adj ⟨u.val, by omega⟩ (fwd2 z) ↔ _
          dsimp only [P3]
          simp only [parallelCompose_adj_inl_inr, Sum.inl.injEq]
          exact hterm2 u z
        · change (spTriangleChainAux k r).Adj (fwd0 w) ⟨v.val, by omega⟩ ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3, P2, P1]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inl, hB1_no, and_false,
            or_false, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
          exact hterm0 v w
        · change (spTriangleChainAux k r).Adj (fwd0 w) (fwd0 z) ↔ _
          dsimp only [P3, P2, P1]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inr, hB1_no, and_false,
            or_false, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
          have h1 := hfwd0_val w; have h2 := hfwd0_val z
          rw [spChain_adj_of_br0 hk (a := w.1) (b := z.1) rfl rfl (by omega)]
          exact ⟨fun h ↦ ⟨fun heq ↦ h.ne (congrArg Subtype.val heq),
            ⟨fun heq ↦ h.ne (congrArg Subtype.val heq), h⟩⟩, fun ⟨_, _, h⟩ ↦ h⟩
        · change (spTriangleChainAux k r).Adj (fwd0 w) (fwd1 z) ↔ _
          dsimp only [P3, P2]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inl_inr, hB1_no, and_false,
            reduceCtorEq, false_and, or_self, iff_false]
          have h1 := hfwd0_val w; have h2 := hfwd1_val z
          exact (spChain_no_cross hk (fwd0 w) (fwd1 z)).1 (by omega) (by omega)
        · change (spTriangleChainAux k r).Adj (fwd0 w) (fwd2 z) ↔ _
          dsimp only [P3]
          simp only [parallelCompose_adj_inl_inr, Sum.inl.injEq, reduceCtorEq, false_and, or_self,
            iff_false]
          have h1 := hfwd0_val w; have h2 := hfwd2_val z
          exact (spChain_no_cross hk (fwd0 w) (fwd2 z)).1 (by omega) (by omega)
        · change (spTriangleChainAux k r).Adj (fwd1 w) ⟨v.val, by omega⟩ ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3, P2]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inl, hB1_no, and_false,
            or_false, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and]
          exact hterm1 v w
        · change (spTriangleChainAux k r).Adj (fwd1 w) (fwd0 z) ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3, P2]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inl, hB1_no, and_false,
            reduceCtorEq, false_and, or_self, iff_false]
          have h1 := hfwd0_val z; have h2 := hfwd1_val w
          exact (spChain_no_cross hk (fwd0 z) (fwd1 w)).1 (by omega) (by omega)
        · change (spTriangleChainAux k r).Adj (fwd1 w) (fwd1 z) ↔ _
          dsimp only [P3, P2]
          simp only [parallelCompose_adj_inl_inl, parallelCompose_adj_inr_inr, hB1_no, and_false,
            or_false, ne_eq, Sum.inr.injEq]
          have h1 := hfwd1_val w; have h2 := hfwd1_val z
          rw [spChain_adj_of_br1 hk (a := w.1) (b := z.1) rfl rfl (by omega)]
          exact ⟨fun h ↦ ⟨fun heq ↦ h.ne (congrArg Subtype.val heq), h⟩, fun ⟨_, h⟩ ↦ h⟩
        · change (spTriangleChainAux k r).Adj (fwd1 w) (fwd2 z) ↔ _
          dsimp only [P3]
          simp only [parallelCompose_adj_inl_inr, reduceCtorEq, false_and, or_self, iff_false]
          exact (spChain_no_cross hk (fwd1 w) (fwd2 z)).2 (hfwd1_val w) (hfwd2_val z)
        · change (spTriangleChainAux k r).Adj (fwd2 w) ⟨v.val, by omega⟩ ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3]
          simp only [parallelCompose_adj_inr_inl, Sum.inl.injEq]
          exact hterm2 v w
        · change (spTriangleChainAux k r).Adj (fwd2 w) (fwd0 z) ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3]
          simp only [parallelCompose_adj_inr_inl, Sum.inl.injEq, reduceCtorEq, false_and, or_self,
            iff_false]
          have h1 := hfwd0_val z; have h2 := hfwd2_val w
          exact (spChain_no_cross hk (fwd0 z) (fwd2 w)).1 (by omega) (by omega)
        · change (spTriangleChainAux k r).Adj (fwd2 w) (fwd1 z) ↔ _
          rw [(spTriangleChainAux k r).adj_comm]
          dsimp only [P3]
          simp only [parallelCompose_adj_inr_inl, reduceCtorEq, false_and, or_self, iff_false]
          exact (spChain_no_cross hk (fwd1 z) (fwd2 w)).2 (hfwd1_val z) (hfwd2_val w)
        · change (spTriangleChainAux k r).Adj (fwd2 w) (fwd2 z) ↔ _
          dsimp only [P3]
          simp only [parallelCompose_adj_inr_inr]
          have h1 := hfwd2_val w; have h2 := hfwd2_val z
          exact spChain_adj_of_br2 hk (a := w.1) (b := z.1) rfl rfl (by omega) }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hP3

/-- `boundedBandwidthSPGraph n` is series-parallel for every `n ≥ 2`. -/
theorem isSeriesParallel_boundedBandwidthSPGraph {n : ℕ} (hn : 2 ≤ n) :
    IsSeriesParallel (boundedBandwidthSPGraph n) := by
  by_cases h8 : 8 ≤ n
  · rw [boundedBandwidthSPGraph_of_ge_eight h8]
    have hsp := isTwoTerminalSeriesParallel_spTriangleChainAux
      (k := (n - 2) / 6) (r := (n - 2) % 6) (by omega)
    let e : spTriangleChainAux ((n - 2) / 6) ((n - 2) % 6) ≃g
        (spTriangleChainAux ((n - 2) / 6) ((n - 2) % 6)).comap
          (finCongr (by omega : n = 2 + 6 * ((n - 2) / 6) + (n - 2) % 6)) :=
      { toEquiv := (finCongr (by omega)).symm
        map_rel_iff' := fun {_ _} ↦ by simp }
    exact isSeriesParallel_iff.mpr ⟨_, _, IsTwoTerminalSeriesParallel.iso e rfl rfl hsp⟩
  · rw [boundedBandwidthSPGraph_of_lt_eight hn (by omega)]
    have hsp := isTwoTerminalSeriesParallel_completeTripartiteOneOne (n - 2)
    let e : completeTripartiteOneOne (n - 2) ≃g
        (completeTripartiteOneOne (n - 2)).comap (finCongr (by omega : n = (n - 2) + 2)) :=
      { toEquiv := (finCongr (by omega)).symm
        map_rel_iff' := fun {_ _} ↦ by simp }
    exact isSeriesParallel_iff.mpr ⟨_, _, IsTwoTerminalSeriesParallel.iso e rfl rfl hsp⟩

end

end Papers.arxiv_2108_07441
