module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.MinLinEqDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Graph `\minLinEqQ` Correctness for `q ≥ 3` (`arXiv:2110.11851`, Theorem 5.2 Stage 1)

Proves `maxCutToMinLinEq_branch3_iff`: exact equivalence between `SimpleMaxCut` and the `q ≥ 3`
clique-plus-midpoint gadget produced by `maxCutToMinLinEq q`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity

section Branch3Correctness

private theorem pair_nat_inj {n a₁ b₁ a₂ b₂ : ℕ} (hb1 : b₁ < n) (hb2 : b₂ < n)
    (h : a₁ * n + b₁ = a₂ * n + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hn_pos : 0 < n := by omega
  have hq_eq : (a₁ * n + b₁) / n = (a₂ * n + b₂) / n := congrArg (· / n) h
  have hr_eq : (a₁ * n + b₁) % n = (a₂ * n + b₂) % n := congrArg (· % n) h
  rw [Nat.mul_comm a₁ n, Nat.mul_comm a₂ n, Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
    Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2, add_zero, add_zero] at hq_eq
  rw [Nat.mul_comm a₁ n, Nat.mul_comm a₂ n, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hr_eq
  exact ⟨hq_eq, hr_eq⟩

private theorem branch3_hw_lt {n : ℕ} (a b : Fin n) :
    let M := n * n + 2 * n + 2
    n + 2 * M + 2 * (a.val * n + b.val) + 1 < n + 2 * M + 2 * n * n := by
  intro M
  have h1 : a.val * n + b.val + 1 ≤ n * n := by
    have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_mul] at hmul
    omega
  have h2 : 2 * n * n = 2 * (n * n) := by ring
  omega

private theorem zmod_sub_skew {q : ℕ} {a b c : ZMod q} (h : a = b - (-c)) :
    b = a - c := by
  rw [sub_neg_eq_add] at h
  rw [h]
  ring

private theorem branch3_y_adj (G : Graph) (vs : List ℕ) (n M N q bound : ℕ)
    (u v : Fin N) (hlt : u.val < v.val) :
    (⟨N,
        (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
        (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
        bound⟩ : MinLinEqInstance).toGraph.Adj u v ↔
      linEq3Adj G vs n M u.val v.val = true := by
  let y : MinLinEqInstance :=
    ⟨N,
      (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
      (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
      bound⟩
  change y.toGraph.Adj u v ↔ linEq3Adj G vs n M u.val v.val = true
  rw [y.toGraph_adj, MinLinEqInstance.hasEdge_eq]
  have hne : (u.val != v.val) = true := bne_iff_ne.mpr (by omega)
  have hu_len : u.val < y.adjTable.length := by simp [y, u.isLt]
  have hv_len : v.val < y.adjTable.length := by simp [y, v.isLt]
  have h1 : (y.adjTable.getD u.val []).getD v.val false = linEq3Adj G vs n M u.val v.val := by
    rw [List.getD_eq_getElem _ _ hu_len]
    have hrow : y.adjTable[u.val] = (List.range N).map fun v => linEq3Adj G vs n M u.val v := by
      simp [y]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [v.isLt])]
    simp
  have h2 : (y.adjTable.getD v.val []).getD u.val false = false := by
    rw [List.getD_eq_getElem _ _ hv_len]
    have hrow : y.adjTable[v.val] = (List.range N).map fun w => linEq3Adj G vs n M v.val w := by
      simp [y]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [u.isLt])]
    simp only [List.getElem_map, List.getElem_range]
    rw [linEq3Adj_eq]
    simp only [show ¬ v.val < u.val by omega, decide_false, Bool.not_false, ↓reduceIte]
  rw [hne, h1, h2]
  simp

private theorem branch3_y_c (G : Graph) (vs : List ℕ) (n M N q bound : ℕ)
    (u v : Fin N) (hlt : u.val < v.val) :
    ((⟨N,
        (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
        (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
        bound⟩ : MinLinEqInstance).toLinearEq q).c u v =
      (linEq3C G vs n M q u.val v.val : ZMod q) := by
  let y : MinLinEqInstance :=
    ⟨N,
      (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
      (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
      bound⟩
  change (y.toLinearEq q).c u v = (linEq3C G vs n M q u.val v.val : ZMod q)
  have hne : u ≠ v := fun h => by subst h; omega
  rw [y.toLinearEq_c]
  simp only [hne, hlt, ↓reduceIte]
  have hu_len : u.val < y.cTable.length := by simp [y, u.isLt]
  rw [List.getD_eq_getElem _ _ hu_len]
  have hrow : y.cTable[u.val] = (List.range N).map fun v => linEq3C G vs n M q u.val v := by
    simp [y]
  rw [hrow, List.getD_eq_getElem _ _ (by simp [v.isLt])]
  simp

private abbrev branch3Instance (G : Graph) (q bound : ℕ) : MinLinEqInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let M := n * n + 2 * n + 2
  let N := n + 2 * M + 2 * n * n
  ⟨N,
    (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
    (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
    bound⟩

private theorem branch3_lower_bound {q bound : ℕ} (hq3 : 3 ≤ q) (G : Graph) :
    let n := G.distinctVertices.length
    let M := n * n + 2 * n + 2
    let N := n + 2 * M + 2 * n * n
    ∀ f : Fin N → ZMod q,
      (∀ z : Fin N, n ≤ z.val → z.val < n + M → f z = 0) →
      (∀ z : Fin N, n + M ≤ z.val → z.val < n + 2 * M → f z = 1) →
      (∀ u : Fin n, f ⟨u.val, by dsimp only [N]; omega⟩ = 0 ∨
        f ⟨u.val, by dsimp only [N]; omega⟩ = 1) →
      let T : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n => f ⟨u.val, by dsimp only [N]; omega⟩ = 1
      let cutT : ℕ := ((simpleMaxCutFinGraph G).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
      n * M + 2 * (simpleMaxCutFinGraph G).edgeFinset.card - cutT ≤
        ((branch3Instance G q bound).toLinearEq q).toUG.unsatCount f := by
  classical
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  intro n M N f hZ0 hZ1 hV T cutT
  let vs := G.distinctVertices
  let mG := (simpleMaxCutFinGraph G).edgeFinset.card
  let y : MinLinEqInstance := branch3Instance G q bound
  let Gfin := simpleMaxCutFinGraph G
  have hy_adj := branch3_y_adj G vs n M N q bound
  have hy_c := branch3_y_c G vs n M N q bound
  have hq_z1 : (1 : ZMod q) ≠ 0 := by
    intro h; have := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at this; omega
  have hq_z2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 2 < q)] at hv
    omega
  have hq_sub1 : (((q - 1 : ℕ) : ZMod q)) = (-1 : ZMod q) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
  let eVZ : Finset (Sym2 (Fin N)) := ((y.toLinearEq q).toUG.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u.val < n ∧ n ≤ v.val ∧ v.val < n + 2 * M) ∨
      (v.val < n ∧ n ≤ u.val ∧ u.val < n + 2 * M)),
      fun _ _ => by dsimp only; simp only [or_comm]⟩ e = true
  let eMid : Finset (Sym2 (Fin N)) := ((y.toLinearEq q).toUG.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u.val < n ∧ n + 2 * M ≤ v.val) ∨
      (v.val < n ∧ n + 2 * M ≤ u.val)),
      fun _ _ => by dsimp only; simp only [or_comm]⟩ e = true
  have hdisj_vm : Disjoint eVZ eMid := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [eVZ, eMid, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1 h2
      omega
  have hsub_vm : eVZ ∪ eMid ⊆ (y.toLinearEq q).toUG.unsatEdges f :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- `eVZ.card = n * M`.
  have heVZ_card : eVZ.card = n * M := by
    have hbij : eVZ.card = (Finset.univ : Finset (Fin n × Fin M)).card := by
      refine (Finset.card_bij
        (fun (p : Fin n × Fin M) _ =>
          let u : Fin N := ⟨p.1.val, by dsimp only [N]; omega⟩
          let z : Fin N :=
            if f u = 0 then ⟨n + M + p.2.val, by dsimp only [N]; omega⟩
            else ⟨n + p.2.val, by dsimp only [N]; omega⟩
          s(u, z)) ?_ ?_ ?_).symm
      · intro ⟨u, j⟩ _
        dsimp only
        change s(_, _) ∈ ((y.toLinearEq q).toUG.unsatEdges f).filter _
        rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        split_ifs with hfu
        · have hlt : u.val < n + M + j.val := by omega
          refine ⟨⟨(hy_adj ⟨u.val, _⟩ ⟨n + M + j.val, _⟩ hlt).mpr ?_, ?_⟩, ?_⟩
          · rw [linEq3Adj_eq]
            simp [hlt, u.isLt, show n ≤ n + M + j.val by omega,
              show n + M + j.val < n + 2 * M by omega]
          · rw [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
              hy_c ⟨u.val, _⟩ ⟨n + M + j.val, _⟩ hlt]
            have hc0 : linEq3C G vs n M q u.val (n + M + j.val) = 0 := by
              rw [linEq3C_eq]
              simp [hlt, show ¬ (n ≤ u.val) by omega, show ¬ (n + 2 * M ≤ n + M + j.val) by omega]
            rw [hc0, Nat.cast_zero, sub_zero,
              hZ1 ⟨n + M + j.val, _⟩ (by dsimp only; omega) (by dsimp only; omega), hfu]
            exact hq_z1
          · simp only [Sym2.lift_mk, decide_eq_true_eq]
            exact Or.inl ⟨u.isLt, by omega, by omega⟩
        · have hfu1 : f ⟨u.val, by dsimp only [N]; omega⟩ = 1 := (hV u).resolve_left hfu
          have hlt : u.val < n + j.val := by omega
          refine ⟨⟨(hy_adj ⟨u.val, _⟩ ⟨n + j.val, _⟩ hlt).mpr ?_, ?_⟩, ?_⟩
          · rw [linEq3Adj_eq]
            simp [hlt, u.isLt, show n ≤ n + j.val by omega, show n + j.val < n + 2 * M by omega]
          · rw [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
              hy_c ⟨u.val, _⟩ ⟨n + j.val, _⟩ hlt]
            have hc0 : linEq3C G vs n M q u.val (n + j.val) = 0 := by
              rw [linEq3C_eq]
              simp [hlt, show ¬ (n ≤ u.val) by omega, show ¬ (n + 2 * M ≤ n + j.val) by omega]
            rw [hc0, Nat.cast_zero, sub_zero,
              hZ0 ⟨n + j.val, _⟩ (by dsimp only; omega) (by dsimp only; omega), hfu1]
            exact hq_z1.symm
          · simp only [Sym2.lift_mk, decide_eq_true_eq]
            exact Or.inl ⟨u.isLt, by omega, by omega⟩
      · intro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ heq
        dsimp only at heq
        rw [Sym2.eq_iff] at heq
        have hu1 : u₁.val < n := u₁.isLt
        have hu2 : u₂.val < n := u₂.isLt
        have hj1 : j₁.val < M := j₁.isLt
        have hj2 : j₂.val < M := j₂.isLt
        split_ifs at heq with h1 h2 h2 <;>
          rcases heq with ⟨ha, hb⟩ | ⟨ha, _⟩ <;>
          (have hva := congrArg Fin.val ha; dsimp only at hva)
        · have hvb : n + M + j₁.val = n + M + j₂.val := congrArg Fin.val hb
          have hj_eq : j₁.val = j₂.val := by omega
          exact Prod.ext (Fin.ext hva) (Fin.ext hj_eq)
        · omega
        · have hvb : n + M + j₁.val = n + j₂.val := congrArg Fin.val hb; omega
        · omega
        · have hvb : n + j₁.val = n + M + j₂.val := congrArg Fin.val hb; omega
        · omega
        · have hvb : n + j₁.val = n + j₂.val := congrArg Fin.val hb
          have hj_eq : j₁.val = j₂.val := by omega
          exact Prod.ext (Fin.ext hva) (Fin.ext hj_eq)
        · omega
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          change s(a, b) ∈ ((y.toLinearEq q).toUG.unsatEdges f).filter _ at he
          rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply] at he
          simp only [Sym2.lift_mk, decide_eq_true_eq] at he
          have hstep : ∀ (u z : Fin N), u.val < n → n ≤ z.val → z.val < n + 2 * M →
              f z ≠ f u - (y.toLinearEq q).c u z →
              ∃ p : Fin n × Fin M,
                s((⟨p.1.val, by dsimp only [N]; omega⟩ : Fin N),
                  if f ⟨p.1.val, by dsimp only [N]; omega⟩ = 0
                  then ⟨n + M + p.2.val, by dsimp only [N]; omega⟩
                  else ⟨n + p.2.val, by dsimp only [N]; omega⟩) = s(u, z) := by
            intro u z hu hz1 hz2 hns
            have hlt : u.val < z.val := by omega
            rw [hy_c u z hlt] at hns
            have hc0 : linEq3C G vs n M q u.val z.val = 0 := by
              rw [linEq3C_eq]
              simp [hlt, show ¬ (n ≤ u.val) by omega, show ¬ (n + 2 * M ≤ z.val) by omega]
            rw [hc0, Nat.cast_zero, sub_zero] at hns
            let u' : Fin n := ⟨u.val, hu⟩
            rcases lt_or_ge z.val (n + M) with hz0 | hz1'
            · have hfz : f z = 0 := hZ0 z hz1 hz0
              have hfu_ne0 : f ⟨u'.val, by dsimp only [N]; omega⟩ ≠ 0 := by
                intro h0; exact hns (by rw [hfz]; exact h0.symm)
              refine ⟨(u', ⟨z.val - n, by omega⟩), ?_⟩
              simp only [hfu_ne0, ↓reduceIte]
              congr 1; exact Fin.ext (by dsimp only [u']; omega)
            · have hfz : f z = 1 := hZ1 z hz1' hz2
              have hfu0 : f ⟨u'.val, by dsimp only [N]; omega⟩ = 0 := by
                rcases hV u' with h0 | h1
                · exact h0
                · exact (hns (by rw [hfz]; exact h1.symm)).elim
              refine ⟨(u', ⟨z.val - (n + M), by omega⟩), ?_⟩
              simp only [hfu0, ↓reduceIte]
              congr 1; exact Fin.ext (by dsimp only [u']; omega)
          rcases he.2 with ⟨ha, hb1, hb2⟩ | ⟨hb, ha1, ha2⟩
          · obtain ⟨p, hp⟩ := hstep a b ha hb1 hb2 he.1.2
            exact ⟨p, Finset.mem_univ _, hp⟩
          · have hns' : f a ≠ f b - (y.toLinearEq q).c b a := by
              intro hsat; apply he.1.2
              rw [(y.toLinearEq q).c_skew a b] at hsat
              exact zmod_sub_skew hsat
            obtain ⟨p, hp⟩ := hstep b a hb ha1 ha2 hns'
            exact ⟨p, Finset.mem_univ _, hp.trans Sym2.eq_swap⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- `2 * mG - cutT ≤ eMid.card`.
  let edgePairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1.val < p.2.val ∧ Gfin.Adj p.1 p.2
  have hsum_cut : ∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) = 2 * mG - cutT :=
    (edgePairs_cut_sum Gfin T).2
  let perEdge : Fin n × Fin n → Finset (Sym2 (Fin N)) := fun p =>
    eMid.filter fun e =>
      Sym2.lift ⟨fun u v => decide (v.val = n + 2 * M + 2 * (p.1.val * n + p.2.val) ∨
        v.val = n + 2 * M + 2 * (p.1.val * n + p.2.val) + 1 ∨
        u.val = n + 2 * M + 2 * (p.1.val * n + p.2.val) ∨
        u.val = n + 2 * M + 2 * (p.1.val * n + p.2.val) + 1),
        fun _ _ => by dsimp only; simp only [decide_eq_decide]; tauto⟩ e = true
  have hper_disj : Set.PairwiseDisjoint (edgePairs : Set (Fin n × Fin n)) perEdge := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [perEdge, eMid, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1 h2
      have hstep : ∀ (w : ℕ),
          (w = n + 2 * M + 2 * (a₁.val * n + b₁.val) ∨
            w = n + 2 * M + 2 * (a₁.val * n + b₁.val) + 1) →
          (w = n + 2 * M + 2 * (a₂.val * n + b₂.val) ∨
            w = n + 2 * M + 2 * (a₂.val * n + b₂.val) + 1) → False := by
        intro w hw1 hw2
        have heq : a₁.val * n + b₁.val = a₂.val * n + b₂.val := by omega
        obtain ⟨ha, hb⟩ := pair_nat_inj b₁.isLt b₂.isLt heq
        exact hne (Prod.ext (Fin.ext ha) (Fin.ext hb))
      rcases h1.1.2 with ⟨_, _⟩ | ⟨_, _⟩
      · exact hstep v.val (by omega) (by omega)
      · exact hstep u.val (by omega) (by omega)
  have hper_lb : ∀ p ∈ edgePairs,
      (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) ≤ (perEdge p).card := by
    intro ⟨a, b⟩ hp
    simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hab, hadj⟩ := hp
    have hadjB : G.adjBool (vs.getD a.val 0) (vs.getD b.val 0) = true :=
      (simpleMaxCutFinGraph_adj G a b).mp hadj
    let ua : Fin N := ⟨a.val, by dsimp only [N]; omega⟩
    let ub : Fin N := ⟨b.val, by dsimp only [N]; omega⟩
    let wp : Fin N := ⟨n + 2 * M + 2 * (a.val * n + b.val),
      by have := branch3_hw_lt a b; dsimp only [N]; omega⟩
    let wm : Fin N := ⟨n + 2 * M + 2 * (a.val * n + b.val) + 1, branch3_hw_lt a b⟩
    have hpl_a : isMidPlusLeft G vs n M a.val wp.val = true :=
      (isMidPlusLeft_iff ..).mpr ⟨b, hab, hadjB, rfl⟩
    have hml_a : isMidMinusLeft G vs n M a.val wm.val = true :=
      (isMidMinusLeft_iff ..).mpr ⟨b, hab, hadjB, rfl⟩
    have hpr_b : isMidPlusRight G vs n M b.val wp.val = true :=
      (isMidPlusRight_iff ..).mpr ⟨a, hab, hadjB, rfl⟩
    have hmr_b : isMidMinusRight G vs n M b.val wm.val = true :=
      (isMidMinusRight_iff ..).mpr ⟨a, hab, hadjB, rfl⟩
    have hpr_a_false : isMidPlusRight G vs n M a.val wp.val = false := by
      cases h : isMidPlusRight G vs n M a.val wp.val
      · rfl
      · exfalso
        obtain ⟨a', ha', _, hEq⟩ := (isMidPlusRight_iff ..).mp h
        have : a'.val * n + a.val = a.val * n + b.val := by dsimp only [wp] at hEq; omega
        obtain ⟨h1, _⟩ := pair_nat_inj a.isLt b.isLt this; omega
    have hmr_a_false : isMidMinusRight G vs n M a.val wp.val = false := by
      cases h : isMidMinusRight G vs n M a.val wp.val
      · rfl
      · exfalso; obtain ⟨a', _, _, hEq⟩ := (isMidMinusRight_iff ..).mp h
        dsimp only [wp] at hEq; omega
    have hpr_am_false : isMidPlusRight G vs n M a.val wm.val = false := by
      cases h : isMidPlusRight G vs n M a.val wm.val
      · rfl
      · exfalso; obtain ⟨a', _, _, hEq⟩ := (isMidPlusRight_iff ..).mp h
        dsimp only [wm] at hEq; omega
    have hmr_am_false : isMidMinusRight G vs n M a.val wm.val = false := by
      cases h : isMidMinusRight G vs n M a.val wm.val
      · rfl
      · exfalso
        obtain ⟨a', ha', _, hEq⟩ := (isMidMinusRight_iff ..).mp h
        have : a'.val * n + a.val = a.val * n + b.val := by dsimp only [wm] at hEq; omega
        obtain ⟨h1, _⟩ := pair_nat_inj a.isLt b.isLt this; omega
    have hpr_bm_false : isMidPlusRight G vs n M b.val wm.val = false := by
      cases h : isMidPlusRight G vs n M b.val wm.val
      · rfl
      · exfalso; obtain ⟨a', _, _, hEq⟩ := (isMidPlusRight_iff ..).mp h
        dsimp only [wm] at hEq; omega
    have ha_wp_lt : ua.val < wp.val := by dsimp only [ua, wp]; omega
    have hb_wp_lt : ub.val < wp.val := by dsimp only [ub, wp]; omega
    have ha_wm_lt : ua.val < wm.val := by dsimp only [ua, wm]; omega
    have hb_wm_lt : ub.val < wm.val := by dsimp only [ub, wm]; omega
    have ha_wp_adj : y.toGraph.Adj ua wp := (hy_adj ua wp ha_wp_lt).mpr (by
      rw [linEq3Adj_eq]
      simp [ua, wp, ha_wp_lt, a.isLt, show ¬ (n ≤ a.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) by omega, hpl_a])
    have hb_wp_adj : y.toGraph.Adj ub wp := (hy_adj ub wp hb_wp_lt).mpr (by
      rw [linEq3Adj_eq]
      simp [ub, wp, hb_wp_lt, b.isLt, show ¬ (n ≤ b.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) by omega, hpr_b])
    have ha_wm_adj : y.toGraph.Adj ua wm := (hy_adj ua wm ha_wm_lt).mpr (by
      rw [linEq3Adj_eq]
      simp [ua, wm, ha_wm_lt, a.isLt, show ¬ (n ≤ a.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) + 1 by omega, hml_a])
    have hb_wm_adj : y.toGraph.Adj ub wm := (hy_adj ub wm hb_wm_lt).mpr (by
      rw [linEq3Adj_eq]
      simp [ub, wm, hb_wm_lt, b.isLt, show ¬ (n ≤ b.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) + 1 by omega, hmr_b])
    have ha_wp_c : (y.toLinearEq q).c ua wp = 0 := by
      rw [hy_c ua wp ha_wp_lt, linEq3C_eq]
      simp [ua, wp, ha_wp_lt, a.isLt, show ¬ (n ≤ a.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) by omega, hpr_a_false, hmr_a_false]
    have hb_wp_c : (y.toLinearEq q).c ub wp = -1 := by
      rw [hy_c ub wp hb_wp_lt, linEq3C_eq]
      simp [ub, wp, hb_wp_lt, b.isLt, show ¬ (n ≤ b.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) by omega, hpr_b, hq_sub1]
    have ha_wm_c : (y.toLinearEq q).c ua wm = 0 := by
      rw [hy_c ua wm ha_wm_lt, linEq3C_eq]
      simp [ua, wm, ha_wm_lt, a.isLt, show ¬ (n ≤ a.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) + 1 by omega,
        hpr_am_false, hmr_am_false]
    have hb_wm_c : (y.toLinearEq q).c ub wm = 1 := by
      rw [hy_c ub wm hb_wm_lt, linEq3C_eq]
      simp [ub, wm, hb_wm_lt, b.isLt, show ¬ (n ≤ b.val) by omega,
        show n + 2 * M ≤ n + 2 * M + 2 * (a.val * n + b.val) + 1 by omega, hpr_bm_false, hmr_b]
    have hmem_per : ∀ (u w : Fin N), u.val < n → (w = wp ∨ w = wm) →
        y.toGraph.Adj u w → f w ≠ f u - (y.toLinearEq q).c u w →
        s(u, w) ∈ perEdge (a, b) := by
      intro u w hu hw hadjw hns
      change s(u, w) ∈ eMid.filter _
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · change s(u, w) ∈ ((y.toLinearEq q).toUG.unsatEdges f).filter _
        rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
          LinearEqInstance.toUG_π_apply]
        refine ⟨⟨hadjw, hns⟩, ?_⟩
        simp only [Sym2.lift_mk, decide_eq_true_eq]
        rcases hw with rfl | rfl
        · exact Or.inl ⟨hu, by dsimp only [wp]; omega⟩
        · exact Or.inl ⟨hu, by dsimp only [wm]; omega⟩
      · simp only [Sym2.lift_mk, decide_eq_true_eq]
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    have hwp_exists : f ua ≠ f ub + 1 →
        ∃ e ∈ perEdge (a, b), e = s(ua, wp) ∨ e = s(ub, wp) := by
      intro hne
      by_cases h1 : f wp = f ua
      · refine ⟨s(ub, wp), hmem_per ub wp b.isLt (Or.inl rfl) hb_wp_adj ?_, Or.inr rfl⟩
        rw [hb_wp_c, h1, sub_neg_eq_add]; exact hne
      · refine ⟨s(ua, wp), hmem_per ua wp a.isLt (Or.inl rfl) ha_wp_adj ?_, Or.inl rfl⟩
        rw [ha_wp_c, sub_zero]; exact h1
    have hwm_exists : f ua ≠ f ub - 1 →
        ∃ e ∈ perEdge (a, b), e = s(ua, wm) ∨ e = s(ub, wm) := by
      intro hne
      by_cases h1 : f wm = f ua
      · refine ⟨s(ub, wm), hmem_per ub wm b.isLt (Or.inr rfl) hb_wm_adj ?_, Or.inr rfl⟩
        rw [hb_wm_c, h1]; exact hne
      · refine ⟨s(ua, wm), hmem_per ua wm a.isLt (Or.inr rfl) ha_wm_adj ?_, Or.inl rfl⟩
        rw [ha_wm_c, sub_zero]; exact h1
    have hwp_ne_wm : ∀ e₁ e₂ : Sym2 (Fin N),
        (e₁ = s(ua, wp) ∨ e₁ = s(ub, wp)) → (e₂ = s(ua, wm) ∨ e₂ = s(ub, wm)) → e₁ ≠ e₂ := by
      intro e₁ e₂ h1 h2 heq
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hb'⟩ | ⟨ha', _⟩ <;>
          (have := congrArg Fin.val (by assumption : _ = _); dsimp only [ua, ub, wp, wm] at this;
            omega))
    have haT : a ∈ T ↔ f ua = 1 := by simp [T, ua]
    have hbT : b ∈ T ↔ f ub = 1 := by simp [T, ub]
    have hVa : f ua = 0 ∨ f ua = 1 := hV a
    have hVb : f ub = 0 ∨ f ub = 1 := hV b
    rcases hVa with hfa | hfa <;> rcases hVb with hfb | hfb
    · have hneT : ¬ ((a ∈ T) ≠ (b ∈ T)) := by simp [haT, hbT, hfa, hfb]
      simp only [hneT, ↓reduceIte]
      obtain ⟨e₁, he1, hp1⟩ := hwp_exists (by rw [hfa, hfb, zero_add]; exact hq_z1.symm)
      obtain ⟨e₂, he2, hp2⟩ := hwm_exists (by
        rw [hfa, hfb, zero_sub]; exact fun h => hq_z1 (neg_eq_zero.mp h.symm))
      have hne12 := hwp_ne_wm e₁ e₂ hp1 hp2
      have hsub2 : ({e₁, e₂} : Finset (Sym2 (Fin N))) ⊆ perEdge (a, b) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      rw [← Finset.card_pair hne12]; exact Finset.card_le_card hsub2
    · have heT : (a ∈ T) ≠ (b ∈ T) := by simp [haT, hbT, hfa, hfb, hq_z1.symm]
      rw [ite_eq_left heT]
      obtain ⟨e₁, he1, _⟩ := hwp_exists (by
        rw [hfa, hfb]; exact fun h => hq_z2 (by simpa [one_add_one_eq_two] using h.symm))
      exact Finset.one_le_card.mpr ⟨e₁, he1⟩
    · have heT : (a ∈ T) ≠ (b ∈ T) := by simp [haT, hbT, hfa, hfb, hq_z1.symm]
      rw [ite_eq_left heT]
      obtain ⟨e₂, he2, _⟩ := hwm_exists (by
        rw [hfa, hfb, zero_sub]
        intro h
        have : (2 : ZMod q) = 0 := by
          have := congrArg (· + (1 : ZMod q)) h
          simpa [one_add_one_eq_two] using this
        exact hq_z2 this)
      exact Finset.one_le_card.mpr ⟨e₂, he2⟩
    · have hneT : ¬ ((a ∈ T) ≠ (b ∈ T)) := by simp [haT, hbT, hfa, hfb]
      simp only [hneT, ↓reduceIte]
      obtain ⟨e₁, he1, hp1⟩ := hwp_exists (by
        rw [hfa, hfb]
        intro h
        have := congrArg (· - (1 : ZMod q)) h
        exact hq_z1 (by simpa using this.symm))
      obtain ⟨e₂, he2, hp2⟩ := hwm_exists (by rw [hfa, hfb, sub_self]; exact hq_z1)
      have hne12 := hwp_ne_wm e₁ e₂ hp1 hp2
      have hsub2 : ({e₁, e₂} : Finset (Sym2 (Fin N))) ⊆ perEdge (a, b) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      rw [← Finset.card_pair hne12]; exact Finset.card_le_card hsub2
  have heMid_lb : 2 * mG - cutT ≤ eMid.card := by
    calc 2 * mG - cutT
        = ∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) := hsum_cut.symm
      _ ≤ ∑ p ∈ edgePairs, (perEdge p).card := Finset.sum_le_sum hper_lb
      _ = (edgePairs.biUnion perEdge).card := (Finset.card_biUnion hper_disj).symm
      _ ≤ eMid.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
          Finset.filter_subset _ _)
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  have hcalc : n * M + (2 * mG - cutT) ≤ ((y.toLinearEq q).toUG.unsatEdges f).card := by
    calc n * M + (2 * mG - cutT)
        ≤ eVZ.card + eMid.card := Nat.add_le_add heVZ_card.ge heMid_lb
      _ = (eVZ ∪ eMid).card := (Finset.card_union_of_disjoint hdisj_vm).symm
      _ ≤ ((y.toLinearEq q).toUG.unsatEdges f).card := Finset.card_le_card hsub_vm
  have hcut_le_mG : cutT ≤ mG := Finset.card_filter_le _ _
  change n * M + 2 * mG - cutT ≤ ((y.toLinearEq q).toUG.unsatEdges f).card
  omega

private theorem branch3_upper_bound {q bound : ℕ} (hq3 : 3 ≤ q) (G : Graph)
    (_hn2 : 2 ≤ G.distinctVertices.length) :
    let n := G.distinctVertices.length
    let M := n * n + 2 * n + 2
    let N := n + 2 * M + 2 * n * n
    ∀ T : Finset (Fin n),
      let cutT : ℕ := ((simpleMaxCutFinGraph G).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card
      ∃ f : Fin N → ZMod q,
        ((branch3Instance G q bound).toLinearEq q).toUG.unsatCount f ≤
          n * M + 2 * (simpleMaxCutFinGraph G).edgeFinset.card - cutT := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro n M N T cutT
  let vs := G.distinctVertices
  let mG := (simpleMaxCutFinGraph G).edgeFinset.card
  let y : MinLinEqInstance := branch3Instance G q bound
  let Gfin := simpleMaxCutFinGraph G
  have hy_adj := branch3_y_adj G vs n M N q bound
  have hy_c := branch3_y_c G vs n M N q bound
  have hq_sub1 : (((q - 1 : ℕ) : ZMod q)) = (-1 : ZMod q) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
  let f : Fin N → ZMod q := fun v =>
    if hv : v.val < n then
      if (⟨v.val, hv⟩ : Fin n) ∈ T then 1 else 0
    else if v.val < n + M then 0
    else if v.val < n + 2 * M then 1
    else
      let idx := (v.val - (n + 2 * M)) / 2
      let a := idx / n
      if ha : a < n then
        if (⟨a, ha⟩ : Fin n) ∈ T then 1 else 0
      else 0
  refine ⟨f, ?_⟩
  let eVZ : Finset (Sym2 (Fin N)) := ((y.toLinearEq q).toUG.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u.val < n ∧ n ≤ v.val ∧ v.val < n + 2 * M) ∨
      (v.val < n ∧ n ≤ u.val ∧ u.val < n + 2 * M)),
      fun _ _ => by dsimp only; simp only [or_comm]⟩ e = true
  let eMid : Finset (Sym2 (Fin N)) := ((y.toLinearEq q).toUG.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u.val < n ∧ n + 2 * M ≤ v.val) ∨
      (v.val < n ∧ n + 2 * M ≤ u.val)),
      fun _ _ => by dsimp only; simp only [or_comm]⟩ e = true
  have hsub_all : (y.toLinearEq q).toUG.unsatEdges f ⊆ eVZ ∪ eMid := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
        LinearEqInstance.toUG_π_apply] at he
      have hcheck : ∀ (a b : Fin N), a.val < b.val → y.toGraph.Adj a b →
          f b ≠ f a - (y.toLinearEq q).c a b →
          (a.val < n ∧ n ≤ b.val ∧ b.val < n + 2 * M) ∨ (a.val < n ∧ n + 2 * M ≤ b.val) := by
        intro a b hlt hadj hns
        have hadj' := (hy_adj a b hlt).mp hadj
        rw [linEq3Adj_eq] at hadj'
        simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hadj'
        by_cases h1 : a.val < n ∧ n ≤ b.val ∧ b.val < n + 2 * M
        · exact Or.inl h1
        · have h1b : (decide (a.val < n) && decide (n ≤ b.val) && decide (b.val < n + 2 * M)) =
              false := by simp; omega
          simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hadj'
          by_cases h2 : n ≤ a.val ∧ a.val < n + 2 * M ∧ n ≤ b.val ∧ b.val < n + 2 * M
          · exfalso; apply hns
            rw [hy_c a b hlt, linEq3C_eq]
            have hna : ¬ a.val < n := by omega
            have hnb : ¬ b.val < n := by omega
            rcases lt_or_ge a.val (n + M) with ha0 | ha1 <;>
              rcases lt_or_ge b.val (n + M) with hb0 | hb1
            · simp [f, hlt, hna, hnb, ha0, hb0, show ¬ (n + M ≤ b.val) by omega]
            · simp [f, hlt, hna, hnb, ha0, hb1, show ¬ (b.val < n + M) by omega, h2.1, h2.2.2.2,
                hq_sub1]
            · omega
            · simp [f, hlt, hna, hnb, show ¬ (a.val < n + M) by omega,
                show ¬ (b.val < n + M) by omega, h2.2.1, h2.2.2.2]
          · have h2b : (decide (n ≤ a.val) && decide (a.val < n + 2 * M) &&
                decide (n ≤ b.val) && decide (b.val < n + 2 * M)) = false := by
              simp; omega
            simp only [h2b, Bool.false_eq_true, ↓reduceIte] at hadj'
            by_cases h3 : a.val < n ∧ n + 2 * M ≤ b.val
            · exact Or.inr h3
            · have h3b : (decide (a.val < n) && decide (n + 2 * M ≤ b.val)) = false := by
                simp; omega
              simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hadj'
      have hne : u ≠ v := y.toGraph.ne_of_adj he.1
      have hmem_uns : s(u, v) ∈ (y.toLinearEq q).toUG.unsatEdges f :=
        (UniqueGamesInstance.mem_unsatEdges ..).mpr ⟨SimpleGraph.mem_edgeFinset.mpr he.1,
          by rw [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply]; exact he.2⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · rcases hcheck u v hlt he.1 he.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hmem_uns, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmem_uns, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inl h2⟩)
      · have hns' : f u ≠ f v - (y.toLinearEq q).c v u := by
          intro hsat; apply he.2
          rw [(y.toLinearEq q).c_skew u v] at hsat
          exact zmod_sub_skew hsat
        rcases hcheck v u hgt he.1.symm hns' with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hmem_uns, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmem_uns, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact Or.inr h2⟩)
  have heVZ_le : eVZ.card ≤ n * M := by
    have hsub : eVZ ⊆ (Finset.univ : Finset (Fin n × Fin M)).image (fun p =>
        let u : Fin N := ⟨p.1.val, by dsimp only [N]; omega⟩
        let z : Fin N := if p.1 ∈ T then ⟨n + p.2.val, by dsimp only [N]; omega⟩
          else ⟨n + M + p.2.val, by dsimp only [N]; omega⟩
        s(u, z)) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        change s(a, b) ∈ ((y.toLinearEq q).toUG.unsatEdges f).filter _ at he
        rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
          UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply] at he
        simp only [Sym2.lift_mk, decide_eq_true_eq] at he
        have hstep : ∀ (u z : Fin N), u.val < n → n ≤ z.val → z.val < n + 2 * M →
            f z ≠ f u - (y.toLinearEq q).c u z →
            ∃ p : Fin n × Fin M,
              s((⟨p.1.val, by dsimp only [N]; omega⟩ : Fin N),
                if p.1 ∈ T then ⟨n + p.2.val, by dsimp only [N]; omega⟩
                else ⟨n + M + p.2.val, by dsimp only [N]; omega⟩) = s(u, z) := by
          intro u z hu hz1 hz2 hns
          have hlt : u.val < z.val := by omega
          rw [hy_c u z hlt] at hns
          have hc0 : linEq3C G vs n M q u.val z.val = 0 := by
            rw [linEq3C_eq]
            simp [hlt, show ¬ (n ≤ u.val) by omega, show ¬ (n + 2 * M ≤ z.val) by omega]
          rw [hc0, Nat.cast_zero, sub_zero] at hns
          let u' : Fin n := ⟨u.val, hu⟩
          by_cases huT : u' ∈ T
          · have hfu : f u = 1 := by simp [f, hu, u', huT]
            rcases lt_or_ge z.val (n + M) with hz0 | hz1'
            · refine ⟨(u', ⟨z.val - n, by omega⟩), ?_⟩
              simp only [huT, ↓reduceIte]
              congr 1; exact Fin.ext (by dsimp only [u']; omega)
            · exfalso; apply hns
              have hfz : f z = 1 := by
                simp [f, show ¬ z.val < n by omega, show ¬ z.val < n + M by omega, hz2]
              rw [hfz, hfu]
          · have hfu : f u = 0 := by simp [f, hu, u', huT]
            rcases lt_or_ge z.val (n + M) with hz0 | hz1'
            · exfalso; apply hns
              have hfz : f z = 0 := by simp [f, show ¬ z.val < n by omega, hz0]
              rw [hfz, hfu]
            · refine ⟨(u', ⟨z.val - (n + M), by omega⟩), ?_⟩
              simp only [huT, ↓reduceIte]
              congr 1; exact Fin.ext (by dsimp only [u']; omega)
        rw [Finset.mem_image]
        rcases he.2 with ⟨ha, hb1, hb2⟩ | ⟨hb, ha1, ha2⟩
        · obtain ⟨p, hp⟩ := hstep a b ha hb1 hb2 he.1.2
          exact ⟨p, Finset.mem_univ _, hp⟩
        · have hns' : f a ≠ f b - (y.toLinearEq q).c b a := by
            intro hsat; apply he.1.2
            rw [(y.toLinearEq q).c_skew a b] at hsat
            exact zmod_sub_skew hsat
          obtain ⟨p, hp⟩ := hstep b a hb ha1 ha2 hns'
          exact ⟨p, Finset.mem_univ _, hp.trans Sym2.eq_swap⟩
    calc eVZ.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n × Fin M)).card := Finset.card_image_le
      _ = n * M := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let edgePairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1.val < p.2.val ∧ Gfin.Adj p.1 p.2
  let midCand : Fin n × Fin n → Finset (Sym2 (Fin N)) := fun p =>
    let ub : Fin N := ⟨p.2.val, by dsimp only [N]; omega⟩
    let wp : Fin N := ⟨n + 2 * M + 2 * (p.1.val * n + p.2.val),
      by have := branch3_hw_lt p.1 p.2; dsimp only [N]; omega⟩
    let wm : Fin N := ⟨n + 2 * M + 2 * (p.1.val * n + p.2.val) + 1, branch3_hw_lt p.1 p.2⟩
    if p.1 ∈ T ∧ p.2 ∉ T then {s(ub, wm)}
    else if p.1 ∉ T ∧ p.2 ∈ T then {s(ub, wp)}
    else {s(ub, wp), s(ub, wm)}
  have heMid_sub : eMid ⊆ edgePairs.biUnion midCand := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      change s(u, v) ∈ ((y.toLinearEq q).toUG.unsatEdges f).filter _ at he
      rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
        LinearEqInstance.toUG_π_apply] at he
      simp only [Sym2.lift_mk, decide_eq_true_eq] at he
      have hstep : ∀ (u w : Fin N), u.val < n → n + 2 * M ≤ w.val →
          y.toGraph.Adj u w → f w ≠ f u - (y.toLinearEq q).c u w →
          s(u, w) ∈ edgePairs.biUnion midCand := by
        intro u w hu hw hadjw hns
        have hlt : u.val < w.val := by omega
        have hadj' := (hy_adj u w hlt).mp hadjw
        rw [linEq3Adj_eq] at hadj'
        simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hu, hw, show ¬ (w.val < n + 2 * M) by omega, show ¬ (n ≤ u.val) by omega,
          Bool.and_false, Bool.false_and, Bool.and_true] at hadj'
        have hfw_eval : ∀ (a b : Fin n),
            (w.val = n + 2 * M + 2 * (a.val * n + b.val) ∨
              w.val = n + 2 * M + 2 * (a.val * n + b.val) + 1) →
            f w = if a ∈ T then 1 else 0 := by
          intro a b hw_eq
          have hidx : (w.val - (n + 2 * M)) / 2 = a.val * n + b.val := by omega
          have hdiv : (a.val * n + b.val) / n = a.val := by
            rw [Nat.mul_comm a.val n, Nat.mul_add_div (by omega : 0 < n),
              Nat.div_eq_of_lt b.isLt, add_zero]
          simp only [f, show ¬ w.val < n by omega, show ¬ w.val < n + M by omega,
            show ¬ w.val < n + 2 * M by omega, ↓reduceDIte, ↓reduceIte, hidx, hdiv, a.isLt]
        simp only [Bool.or_eq_true] at hadj'
        rcases hadj' with ((hpl | hml) | hpr) | hmr
        · exfalso; apply hns
          obtain ⟨b, hab, _, hweq⟩ := (isMidPlusLeft_iff ..).mp hpl
          let a' : Fin n := ⟨u.val, hu⟩
          have hpr_f : isMidPlusRight G vs n M u.val w.val = false := by
            cases h : isMidPlusRight G vs n M u.val w.val
            · rfl
            · exfalso; obtain ⟨a0, ha0, _, hEq⟩ := (isMidPlusRight_iff ..).mp h
              have : a0.val * n + u.val = a'.val * n + b.val := by dsimp only [a'] at *; omega
              obtain ⟨h1, _⟩ := pair_nat_inj hu b.isLt this; dsimp only [a'] at h1; omega
          have hmr_f : isMidMinusRight G vs n M u.val w.val = false := by
            cases h : isMidMinusRight G vs n M u.val w.val
            · rfl
            · exfalso; obtain ⟨a0, _, _, hEq⟩ := (isMidMinusRight_iff ..).mp h; omega
          rw [hy_c u w hlt, linEq3C_eq]
          simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hu, hw, show ¬ (n ≤ u.val) by omega, Bool.false_and, Bool.and_true, hpr_f, hmr_f,
            Nat.cast_zero, sub_zero]
          rw [hfw_eval a' b (Or.inl hweq)]
          simp [f, hu, a']
        · exfalso; apply hns
          obtain ⟨b, hab, _, hweq⟩ := (isMidMinusLeft_iff ..).mp hml
          let a' : Fin n := ⟨u.val, hu⟩
          have hpr_f : isMidPlusRight G vs n M u.val w.val = false := by
            cases h : isMidPlusRight G vs n M u.val w.val
            · rfl
            · exfalso; obtain ⟨a0, _, _, hEq⟩ := (isMidPlusRight_iff ..).mp h; omega
          have hmr_f : isMidMinusRight G vs n M u.val w.val = false := by
            cases h : isMidMinusRight G vs n M u.val w.val
            · rfl
            · exfalso; obtain ⟨a0, ha0, _, hEq⟩ := (isMidMinusRight_iff ..).mp h
              have : a0.val * n + u.val = a'.val * n + b.val := by dsimp only [a'] at *; omega
              obtain ⟨h1, _⟩ := pair_nat_inj hu b.isLt this; dsimp only [a'] at h1; omega
          rw [hy_c u w hlt, linEq3C_eq]
          simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hu, hw, show ¬ (n ≤ u.val) by omega, Bool.false_and, Bool.and_true, hpr_f, hmr_f,
            Nat.cast_zero, sub_zero]
          rw [hfw_eval a' b (Or.inr hweq)]
          simp [f, hu, a']
        · obtain ⟨a, hab, hadjB, hweq⟩ := (isMidPlusRight_iff ..).mp hpr
          let b' : Fin n := ⟨u.val, hu⟩
          have hadj_ab : Gfin.Adj a b' := (simpleMaxCutFinGraph_adj G a b').mpr hadjB
          rw [hy_c u w hlt, linEq3C_eq] at hns
          simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hu, hw, show ¬ (n ≤ u.val) by omega, Bool.false_and, Bool.and_true, hpr, hq_sub1] at hns
          rw [hfw_eval a b' (Or.inl hweq)] at hns
          have hfu : f u = if b' ∈ T then 1 else 0 := by simp [f, hu, b']
          rw [hfu, sub_neg_eq_add] at hns
          have hnot_10 : ¬ (a ∈ T ∧ b' ∉ T) := by
            rintro ⟨haT, hbT⟩; exact hns (by simp [haT, hbT])
          rw [Finset.mem_biUnion]
          refine ⟨(a, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hadj_ab⟩, ?_⟩
          dsimp only [midCand]
          have hw_eq : (⟨n + 2 * M + 2 * (a.val * n + b'.val),
              by have := branch3_hw_lt a b'; dsimp only [N]; omega⟩ : Fin N) = w :=
            Fin.ext hweq.symm
          have hu_eq : (⟨b'.val, by dsimp only [N]; omega⟩ : Fin N) = u := Fin.ext rfl
          rw [hw_eq, hu_eq]
          simp only [hnot_10, ↓reduceIte]
          split_ifs <;> simp
        · obtain ⟨a, hab, hadjB, hweq⟩ := (isMidMinusRight_iff ..).mp hmr
          let b' : Fin n := ⟨u.val, hu⟩
          have hadj_ab : Gfin.Adj a b' := (simpleMaxCutFinGraph_adj G a b').mpr hadjB
          have hpr_f : isMidPlusRight G vs n M u.val w.val = false := by
            cases h : isMidPlusRight G vs n M u.val w.val
            · rfl
            · exfalso; obtain ⟨a0, _, _, hEq⟩ := (isMidPlusRight_iff ..).mp h; omega
          rw [hy_c u w hlt, linEq3C_eq] at hns
          simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hu, hw, show ¬ (n ≤ u.val) by omega, Bool.false_and, Bool.and_true, hpr_f, hmr,
            Nat.cast_one] at hns
          rw [hfw_eval a b' (Or.inr hweq)] at hns
          have hfu : f u = if b' ∈ T then 1 else 0 := by simp [f, hu, b']
          rw [hfu] at hns
          have hnot_01 : ¬ (a ∉ T ∧ b' ∈ T) := by
            rintro ⟨haT, hbT⟩; exact hns (by simp [haT, hbT])
          rw [Finset.mem_biUnion]
          refine ⟨(a, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hadj_ab⟩, ?_⟩
          dsimp only [midCand]
          have hw_eq : (⟨n + 2 * M + 2 * (a.val * n + b'.val) + 1,
              branch3_hw_lt a b'⟩ : Fin N) = w :=
            Fin.ext hweq.symm
          have hu_eq : (⟨b'.val, by dsimp only [N]; omega⟩ : Fin N) = u := Fin.ext rfl
          rw [hw_eq, hu_eq]
          simp only [hnot_01, ↓reduceIte]
          split_ifs <;> simp
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hstep u v hu hv he.1.1 he.1.2
      · have hns' : f u ≠ f v - (y.toLinearEq q).c v u := by
          intro hsat; apply he.1.2
          rw [(y.toLinearEq q).c_skew u v] at hsat
          exact zmod_sub_skew hsat
        rw [Sym2.eq_swap]; exact hstep v u hv hu he.1.1.symm hns'
  have hcard_cand : ∀ p : Fin n × Fin n,
      (midCand p).card ≤ if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2 := by
    intro ⟨a, b⟩
    dsimp only [midCand]
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · simp only [ha, hb, not_true_eq_false, and_false, false_and, ↓reduceIte, ne_eq]
      exact Finset.card_le_two
    · simp [ha, hb]
    · simp [ha, hb]
    · simp only [ha, hb, not_false_eq_true, and_false, false_and, ↓reduceIte, ne_eq]
      exact Finset.card_le_two
  have hsum_cut : ∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) = 2 * mG - cutT :=
    (edgePairs_cut_sum Gfin T).2
  have heMid_le : eMid.card ≤ 2 * mG - cutT := by
    calc eMid.card ≤ (edgePairs.biUnion midCand).card := Finset.card_le_card heMid_sub
      _ ≤ ∑ p ∈ edgePairs, (midCand p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ edgePairs, (if (p.1 ∈ T) ≠ (p.2 ∈ T) then 1 else 2) :=
          Finset.sum_le_sum fun p _ => hcard_cand p
      _ = 2 * mG - cutT := hsum_cut
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  have hcut_le_mG : cutT ≤ mG := Finset.card_filter_le _ _
  calc ((y.toLinearEq q).toUG.unsatEdges f).card
      ≤ (eVZ ∪ eMid).card := Finset.card_le_card hsub_all
    _ ≤ eVZ.card + eMid.card := Finset.card_union_le _ _
    _ ≤ n * M + (2 * mG - cutT) := Nat.add_le_add heVZ_le heMid_le
    _ = n * M + 2 * mG - cutT := by omega

/-- Exact equivalence for the `q ≥ 3` branch of `maxCutToMinLinEq`. -/
theorem maxCutToMinLinEq_branch3_iff {q : ℕ} (hq3 : 3 ≤ q) (x : SimpleMaxCutInstance)
    (hn2 : 2 ≤ x.graph.distinctVertices.length) (_hK1 : 1 ≤ x.bound)
    (hKle : x.bound ≤ (simpleMaxCutFinGraph x.graph).edgeFinset.card) :
    let G := x.graph
    let vs := G.distinctVertices
    let n := vs.length
    let mG := (simpleMaxCutFinGraph G).edgeFinset.card
    let M := n * n + 2 * n + 2
    let N := n + 2 * M + 2 * n * n
    let y : MinLinEqInstance :=
      ⟨N,
        (List.range N).map fun u => (List.range N).map fun v => linEq3Adj G vs n M u v,
        (List.range N).map fun u => (List.range N).map fun v => linEq3C G vs n M q u v,
        n * M + 2 * mG - x.bound⟩
    (∃ T : Finset (Fin n),
      x.bound ≤ ((simpleMaxCutFinGraph G).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card) ↔
      y ∈ MinLinEq q := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro G vs n mG M N y
  let Gfin := simpleMaxCutFinGraph G
  have hy_adj := branch3_y_adj G vs n M N q (n * M + 2 * mG - x.bound)
  have hy_c := branch3_y_c G vs n M N q (n * M + 2 * mG - x.bound)
  have hq_sub1 : (((q - 1 : ℕ) : ZMod q)) = (-1 : ZMod q) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [mem_MinLinEq_iff]
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨f, hf⟩ := branch3_upper_bound (bound := n * M + 2 * mG - x.bound) hq3 G hn2 T
    have hopt_le := ((y.toLinearEq q).toUG.optVal_le f).trans hf
    dsimp only [y]
    exact hopt_le.trans (Nat.sub_le_sub_left hT _)
  · intro hopt
    obtain ⟨f, hf⟩ := (y.toLinearEq q).toUG.exists_optimal
    have hopt_ub : (y.toLinearEq q).toUG.unsatCount f ≤ n * M + 2 * mG := by
      obtain ⟨f0, hf0⟩ := branch3_upper_bound (bound := n * M + 2 * mG - x.bound) hq3 G hn2 ∅
      rw [hf]
      exact ((y.toLinearEq q).toUG.optVal_le f0).trans (hf0.trans (Nat.sub_le _ _))
    have h2mG_lt_M : 2 * mG < M := by
      have hm_le : mG ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
        Finset.card_le_card fun e he => by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with
          | _ a b => exact Gfin.ne_of_adj he
      have h2top := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin n)
      simp only [Fintype.card_fin] at h2top
      have hnn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      dsimp only [M]; omega
    -- Step 1: Shifted coloring on `Z_0 ∪ Z_1`.
    let zVert : Fin (2 * M) → Fin N := fun i => ⟨n + i.val, by dsimp only [N]; omega⟩
    let g : Fin (2 * M) → ZMod q := fun i => if i.val < M then f (zVert i) else f (zVert i) - 1
    have hZ_unsat_iff : ∀ a b : Fin (2 * M), a ≠ b →
        (s(zVert a, zVert b) ∈ (y.toLinearEq q).toUG.unsatEdges f ↔ g a ≠ g b) := by
      intro a b hab
      have hstep : ∀ x₁ x₂ : Fin (2 * M), x₁.val < x₂.val →
          (s(zVert x₁, zVert x₂) ∈ (y.toLinearEq q).toUG.unsatEdges f ↔ g x₁ ≠ g x₂) := by
        intro x₁ x₂ hlt
        have hltN : (zVert x₁).val < (zVert x₂).val := by dsimp only [zVert]; omega
        rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, hy_adj _ _ hltN, UniqueGamesInstance.satisfiesSym2_mk,
          LinearEqInstance.toUG_π_apply, hy_c _ _ hltN]
        have hadj : linEq3Adj G vs n M (zVert x₁).val (zVert x₂).val = true := by
          rw [linEq3Adj_eq]
          simp [zVert, hltN, show ¬ (n + x₁.val < n) by omega,
            show n ≤ n + x₁.val by omega, show n + x₁.val < n + 2 * M by omega,
            show n ≤ n + x₂.val by omega, show n + x₂.val < n + 2 * M by omega]
        simp only [hadj, true_and]
        refine not_congr ?_
        rw [linEq3C_eq]
        rcases lt_or_ge x₁.val M with h1 | h1 <;> rcases lt_or_ge x₂.val M with h2 | h2
        · simp only [g, zVert, h1, h2, hltN, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, show ¬ (n + M ≤ n + x₂.val) by omega, show ¬ (n + x₁.val < n) by omega,
            decide_false, Bool.and_false, Bool.false_and, Nat.cast_zero, sub_zero]
          exact eq_comm
        · simp only [zVert, hltN, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            show n ≤ n + x₁.val by omega, show n + x₁.val < n + M by omega,
            show n + M ≤ n + x₂.val by omega, show n + x₂.val < n + 2 * M by omega,
            Bool.and_self, hq_sub1, sub_neg_eq_add, g, h1, show ¬ x₂.val < M by omega]
          constructor <;> intro h
          · rw [h]; ring
          · rw [h]; ring
        · omega
        · simp only [g, zVert, show ¬ x₁.val < M by omega, show ¬ x₂.val < M by omega,
            show ¬ (n + x₁.val < n + M) by omega, show ¬ (n + x₁.val < n) by omega, hltN,
            decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_false, Bool.false_and, Nat.cast_zero, sub_zero]
          constructor <;> intro h
          · rw [h]
          · have := congrArg (· + (1 : ZMod q)) h
            simpa [sub_add_cancel] using this.symm
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
      · exact hstep a b hlt
      · rw [Sym2.eq_swap, ne_comm]; exact hstep b a hgt
    obtain ⟨cstar, _, hcstar⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
      (fun c => (Finset.univ.filter fun i : Fin (2 * M) => g i = c).card) Finset.univ_nonempty
    set m_max := (Finset.univ.filter fun i : Fin (2 * M) => g i = cstar).card
    have hm_max_le : m_max ≤ 2 * M := (Finset.card_filter_le _ _).trans (by simp)
    set d := 2 * M - m_max
    have hd_le_n : d ≤ n := by
      have hclq := clique_bichromatic_ge g m_max (fun c => hcstar c (Finset.mem_univ c))
      have hsub_clq : ((⊤ : SimpleGraph (Fin (2 * M))).edgeFinset.filter fun e =>
          Sym2.lift ⟨fun a b => decide (g a ≠ g b),
            fun a b => by dsimp only; exact decide_eq_decide.mpr ne_comm⟩ e = true).card ≤
          (y.toLinearEq q).toUG.unsatCount f := by
        rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
        have hmap : (((⊤ : SimpleGraph (Fin (2 * M))).edgeFinset.filter fun e =>
            Sym2.lift ⟨fun a b => decide (g a ≠ g b),
              fun a b => by dsimp only; exact decide_eq_decide.mpr ne_comm⟩ e = true).map
            ⟨Sym2.map zVert, Sym2.map.injective fun _ _ h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp only [zVert] at this; omega)⟩) ⊆
            (y.toLinearEq q).toUG.unsatEdges f := by
          intro e he
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at he
          obtain ⟨e0, he0, rfl⟩ := he
          induction e0 using Sym2.ind with
          | _ a b =>
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.top_adj] at he0
            simp only [Sym2.lift_mk, decide_eq_true_eq] at he0
            rw [Sym2.map_mk]
            exact (hZ_unsat_iff a b he0.1).mpr he0.2
        exact (Finset.card_map _).symm ▸ Finset.card_le_card hmap
      have hMd : M * d < (n + 1) * M := by
        have h1 : M * d ≤ n * M + 2 * mG := hclq.trans (hsub_clq.trans hopt_ub)
        have h2 : (n + 1) * M = n * M + M := by ring
        omega
      rw [mul_comm] at hMd
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hMd)
    let zEmb : Fin (2 * M) ↪ Fin N :=
      ⟨zVert, fun _ _ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp only [zVert] at this; omega)⟩
    have hd0 : d = 0 := by
      by_contra hdne
      have hex_i : ∃ i : Fin (2 * M), g i ≠ cstar := by
        by_contra hall; push Not at hall
        have : m_max = 2 * M := by
          dsimp only [m_max]; rw [Finset.filter_eq_self.mpr (fun i _ => hall i),
            Finset.card_univ, Fintype.card_fin]
        dsimp only [d] at hdne; omega
      obtain ⟨i₀, hi₀⟩ := hex_i
      let v₀ : Fin N := zVert i₀
      let cnew : ZMod q := if i₀.val < M then cstar else cstar + 1
      have hupd : (y.toLinearEq q).toUG.unsatCount (Function.update f v₀ cnew) +
          ((y.toGraph.neighborFinset v₀).filter fun w =>
            f w ≠ f v₀ - (y.toLinearEq q).c v₀ w).card =
          (y.toLinearEq q).toUG.unsatCount f +
          ((y.toGraph.neighborFinset v₀).filter fun w =>
            f w ≠ cnew - (y.toLinearEq q).c v₀ w).card := by
        convert unsatCount_update_eq (y.toLinearEq q) f v₀ cnew
      have hopt_le : (y.toLinearEq q).toUG.unsatCount f ≤
          (y.toLinearEq q).toUG.unsatCount (Function.update f v₀ cnew) :=
        hf ▸ (y.toLinearEq q).toUG.optVal_le _
      have hold_ge : m_max ≤
          ((y.toGraph.neighborFinset v₀).filter fun w =>
            f w ≠ f v₀ - (y.toLinearEq q).c v₀ w).card := by
        have hsub : ((Finset.univ.filter fun j : Fin (2 * M) => g j = cstar).map zEmb) ⊆
            (y.toGraph.neighborFinset v₀).filter fun w => f w ≠ f v₀ - (y.toLinearEq q).c v₀ w := by
          intro w hw
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨j, hj, rfl⟩ := hw
          change zVert j ∈ _
          have hne : i₀ ≠ j := fun h => hi₀ (h ▸ hj)
          have huns := (hZ_unsat_iff i₀ j hne).mpr (by rw [hj]; exact hi₀)
          rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, UniqueGamesInstance.satisfiesSym2_mk,
            LinearEqInstance.toUG_π_apply] at huns
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr huns.1, huns.2⟩
        calc m_max = ((Finset.univ.filter fun j : Fin (2 * M) => g j = cstar).map zEmb).card :=
              (Finset.card_map _).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hnew_le : ((y.toGraph.neighborFinset v₀).filter fun w =>
          f w ≠ cnew - (y.toLinearEq q).c v₀ w).card ≤ n + d := by
        let badV : Finset (Fin N) := Finset.univ.filter fun w => w.val < n
        let badZ : Finset (Fin N) :=
          (Finset.univ.filter fun j : Fin (2 * M) => g j ≠ cstar).map zEmb
        have hsub : ((y.toGraph.neighborFinset v₀).filter fun w =>
            f w ≠ cnew - (y.toLinearEq q).c v₀ w) ⊆ badV ∪ badZ := by
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
          by_cases hwV : w.val < n
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV⟩)
          · by_cases hwZ : w.val < n + 2 * M
            · let j : Fin (2 * M) := ⟨w.val - n, by omega⟩
              have hj_eq : zVert j = w := Fin.ext (by dsimp only [zVert, j]; omega)
              refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ?_⟩, hj_eq⟩)
              intro hjc
              apply hw.2
              have hne_vw : v₀ ≠ w := y.toGraph.ne_of_adj hw.1
              have hv0_val : v₀.val = n + i₀.val := rfl
              have hj_val : w.val = n + j.val := by dsimp only [j]; omega
              have hc_val : cnew - (y.toLinearEq q).c v₀ w =
                  if j.val < M then cstar else cstar + 1 := by
                rcases lt_or_gt_of_ne (fun h => hne_vw (Fin.ext h)) with hlt | hgt
                · rw [hy_c v₀ w hlt, linEq3C_eq]
                  rcases lt_or_ge i₀.val M with h1 | h1 <;> rcases lt_or_ge j.val M with h2 | h2
                  · simp [v₀, zVert, cnew, hlt, h1, h2, show ¬ (n + M ≤ w.val) by omega,
                      show ¬ (n + i₀.val < n) by omega]
                  · simp [v₀, zVert, cnew, hlt, h1, show ¬ j.val < M by omega,
                      show n ≤ n + i₀.val by omega, show n + i₀.val < n + M by omega,
                      show n + M ≤ w.val by omega, hwZ, hq_sub1]
                  · omega
                  · simp [v₀, zVert, cnew, hlt, show ¬ i₀.val < M by omega,
                      show ¬ j.val < M by omega, show ¬ (n + i₀.val < n + M) by omega,
                      show ¬ (n + i₀.val < n) by omega]
                · rw [(y.toLinearEq q).c_skew w v₀, hy_c w v₀ hgt, sub_neg_eq_add, linEq3C_eq]
                  rcases lt_or_ge i₀.val M with h1 | h1 <;> rcases lt_or_ge j.val M with h2 | h2
                  · simp [v₀, zVert, cnew, hgt, h1, h2, show ¬ (n + M ≤ n + i₀.val) by omega, hwV]
                  · omega
                  · simp [v₀, zVert, cnew, hgt, show ¬ i₀.val < M by omega, h2,
                      show n ≤ w.val by omega, show w.val < n + M by omega,
                      show n + M ≤ n + i₀.val by omega, show n + i₀.val < n + 2 * M by omega,
                      hq_sub1]
                  · simp [v₀, zVert, cnew, hgt, show ¬ i₀.val < M by omega,
                      show ¬ j.val < M by omega, show ¬ (w.val < n + M) by omega, hwV]
              rw [hc_val]
              dsimp only [g] at hjc
              rw [hj_eq] at hjc
              split_ifs at hjc ⊢
              · exact hjc
              · rw [← hjc]; ring
            · exfalso
              have hlt : v₀.val < w.val := by dsimp only [v₀, zVert]; omega
              have hadj' := (hy_adj v₀ w hlt).mp hw.1
              rw [linEq3Adj_eq] at hadj'
              simp [v₀, zVert, hlt, show ¬ (n + i₀.val < n) by omega, hwZ] at hadj'
        have hVcard : badV.card = n := by
          rw [← Fintype.card_fin n, ← Finset.card_univ]
          refine (Finset.card_bij
            (fun (u : Fin n) _ => (⟨u.val, by dsimp only [N]; omega⟩ : Fin N))
            ?_ ?_ ?_).symm
          · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩
          · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
          · intro w hw
            exact ⟨⟨w.val, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hZcard : badZ.card = d := by
          rw [Finset.card_map]
          have hcompl : (Finset.univ.filter fun j : Fin (2 * M) => g j ≠ cstar) =
              (Finset.univ.filter fun j : Fin (2 * M) => g j = cstar)ᶜ := by ext j; simp
          rw [hcompl, Finset.card_compl, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      have hbad : n + d < m_max := by dsimp only [M, d] at *; omega
      omega
    -- Step 2: Shift by `-cstar`.
    let f₁ : Fin N → ZMod q := fun v => f v - cstar
    have hf1_opt : (y.toLinearEq q).toUG.unsatCount f₁ = (y.toLinearEq q).toUG.optVal := by
      rw [unsatCount_shift, hf]
    have hg_all : ∀ i : Fin (2 * M), g i = cstar := by
      have hm_eq : m_max = 2 * M := by dsimp only [d] at hd0; omega
      have huniv : (Finset.univ.filter fun i : Fin (2 * M) => g i = cstar) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hm_eq)
      intro i
      have hi : i ∈ Finset.univ.filter (fun i : Fin (2 * M) => g i = cstar) := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hZ0 : ∀ z : Fin N, n ≤ z.val → z.val < n + M → f₁ z = 0 := by
      intro z hz1 hz2
      let i : Fin (2 * M) := ⟨z.val - n, by omega⟩
      have hi := hg_all i
      have hzv : zVert i = z := Fin.ext (by dsimp only [zVert, i]; omega)
      simp only [g, i, show z.val - n < M by omega, ↓reduceIte, hzv] at hi
      simp [f₁, hi]
    have hZ1 : ∀ z : Fin N, n + M ≤ z.val → z.val < n + 2 * M → f₁ z = 1 := by
      intro z hz1 hz2
      let i : Fin (2 * M) := ⟨z.val - n, by omega⟩
      have hi := hg_all i
      have hzv : zVert i = z := Fin.ext (by dsimp only [zVert, i]; omega)
      simp only [g, i, show ¬ (z.val - n < M) by omega, ↓reduceIte, hzv] at hi
      dsimp only [f₁]; rw [← hi]; ring
    -- Step 3: Every `u ∈ V` satisfies `f₁ u ∈ {0, 1}`.
    have hV : ∀ u : Fin n, f₁ ⟨u.val, by dsimp only [N]; omega⟩ = 0 ∨
        f₁ ⟨u.val, by dsimp only [N]; omega⟩ = 1 := by
      intro u
      by_contra h
      push Not at h
      let vu : Fin N := ⟨u.val, by dsimp only [N]; omega⟩
      have hupd : (y.toLinearEq q).toUG.unsatCount (Function.update f₁ vu 0) +
          ((y.toGraph.neighborFinset vu).filter fun w =>
            f₁ w ≠ f₁ vu - (y.toLinearEq q).c vu w).card =
          (y.toLinearEq q).toUG.unsatCount f₁ +
          ((y.toGraph.neighborFinset vu).filter fun w =>
            f₁ w ≠ 0 - (y.toLinearEq q).c vu w).card := by
        convert unsatCount_update_eq (y.toLinearEq q) f₁ vu 0
      have hopt_le : (y.toLinearEq q).toUG.unsatCount f₁ ≤
          (y.toLinearEq q).toUG.unsatCount (Function.update f₁ vu 0) :=
        hf1_opt ▸ (y.toLinearEq q).toUG.optVal_le _
      have hold_ge : 2 * M ≤
          ((y.toGraph.neighborFinset vu).filter fun w =>
            f₁ w ≠ f₁ vu - (y.toLinearEq q).c vu w).card := by
        have hsub : (Finset.univ.map zEmb) ⊆
            (y.toGraph.neighborFinset vu).filter fun w =>
              f₁ w ≠ f₁ vu - (y.toLinearEq q).c vu w := by
          intro w hw
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at hw
          obtain ⟨j, rfl⟩ := hw
          change zVert j ∈ _
          have hlt : vu.val < (zVert j).val := by dsimp only [vu, zVert]; omega
          have hadj : y.toGraph.Adj vu (zVert j) := (hy_adj vu (zVert j) hlt).mpr (by
            rw [linEq3Adj_eq]
            simp [vu, zVert, hlt, u.isLt, show n ≤ n + j.val by omega,
              show n + j.val < n + 2 * M by omega])
          have hc0 : (y.toLinearEq q).c vu (zVert j) = 0 := by
            rw [hy_c vu (zVert j) hlt, linEq3C_eq]
            simp [vu, zVert, hlt, show ¬ (n ≤ u.val) by omega,
              show ¬ (n + 2 * M ≤ n + j.val) by omega]
          refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj, ?_⟩
          rw [hc0, sub_zero]
          rcases lt_or_ge j.val M with hj0 | hj1
          · rw [hZ0 _ (by dsimp only [zVert]; omega) (by dsimp only [zVert]; omega)]
            exact h.1.symm
          · rw [hZ1 _ (by dsimp only [zVert]; omega) (by dsimp only [zVert]; omega)]
            exact h.2.symm
        calc 2 * M = (Finset.univ : Finset (Fin (2 * M))).card := by
              rw [Finset.card_univ, Fintype.card_fin]
          _ = (Finset.univ.map zEmb).card := (Finset.card_map _).symm
          _ ≤ _ := Finset.card_le_card hsub
      let z1Emb : Fin M ↪ Fin N :=
        ⟨fun j : Fin M => (⟨n + M + j.val, by dsimp only [N]; omega⟩ : Fin N),
          fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      let badZ1 : Finset (Fin N) := Finset.univ.map z1Emb
      let midA : Finset (Fin N) := (Finset.univ : Finset (Fin n × Bool)).image fun p =>
        ⟨n + 2 * M + 2 * (u.val * n + p.1.val) + (if p.2 then 1 else 0),
          by have := branch3_hw_lt u p.1; dsimp only [N]; split_ifs <;> omega⟩
      let midB : Finset (Fin N) := (Finset.univ : Finset (Fin n × Bool)).image fun p =>
        ⟨n + 2 * M + 2 * (p.1.val * n + u.val) + (if p.2 then 1 else 0),
          by have := branch3_hw_lt p.1 u; dsimp only [N]; split_ifs <;> omega⟩
      have hsub : ((y.toGraph.neighborFinset vu).filter fun w =>
          f₁ w ≠ 0 - (y.toLinearEq q).c vu w) ⊆ badZ1 ∪ (midA ∪ midB) := by
        intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        by_cases hwV : w.val < n
        · exfalso
          have hne : vu ≠ w := y.toGraph.ne_of_adj hw.1
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have h' := (hy_adj vu w hlt).mp hw.1
            rw [linEq3Adj_eq] at h'
            simp [vu, hlt, show ¬ (n ≤ w.val) by omega, show ¬ (n ≤ u.val) by omega,
              show ¬ (n + 2 * M ≤ w.val) by omega] at h'
          · have h' := (hy_adj w vu hgt).mp hw.1.symm
            rw [linEq3Adj_eq] at h'
            simp [vu, hgt, show ¬ (n ≤ u.val) by omega, show ¬ (n ≤ w.val) by omega,
              show ¬ (n + 2 * M ≤ u.val) by omega] at h'
        · by_cases hw0 : w.val < n + M
          · exfalso; apply hw.2
            have hlt : vu.val < w.val := by dsimp only [vu]; omega
            rw [hy_c vu w hlt, linEq3C_eq]
            simp [vu, hlt, show ¬ (n ≤ u.val) by omega, show ¬ (n + 2 * M ≤ w.val) by omega,
              hZ0 w (by omega) hw0]
          · by_cases hw1 : w.val < n + 2 * M
            · refine Finset.mem_union_left _ (Finset.mem_map.mpr
                ⟨⟨w.val - (n + M), by omega⟩, Finset.mem_univ _,
                  Fin.ext (by change n + M + (w.val - (n + M)) = w.val; omega)⟩)
            · refine Finset.mem_union_right _ ?_
              have hlt : vu.val < w.val := by dsimp only [vu]; omega
              have h' := (hy_adj vu w hlt).mp hw.1
              rw [linEq3Adj_eq] at h'
              simp only [vu, hlt, decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, u.isLt, hw1, show ¬ (n ≤ u.val) by omega,
                show n + 2 * M ≤ w.val by omega,
                Bool.and_false, Bool.false_and, Bool.and_true, Bool.or_eq_true] at h'
              rcases h' with ((hpl | hml) | hpr) | hmr
              · obtain ⟨b, _, _, hweq⟩ := (isMidPlusLeft_iff ..).mp hpl
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(b, false), Finset.mem_univ _, Fin.ext (by
                    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega)⟩)
              · obtain ⟨b, _, _, hweq⟩ := (isMidMinusLeft_iff ..).mp hml
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(b, true), Finset.mem_univ _, Fin.ext (by
                    simp only [↓reduceIte]; omega)⟩)
              · obtain ⟨a, _, _, hweq⟩ := (isMidPlusRight_iff ..).mp hpr
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(a, false), Finset.mem_univ _, Fin.ext (by
                    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega)⟩)
              · obtain ⟨a, _, _, hweq⟩ := (isMidMinusRight_iff ..).mp hmr
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(a, true), Finset.mem_univ _, Fin.ext (by
                    simp only [↓reduceIte]; omega)⟩)
      have hbadZ1 : badZ1.card = M := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hmidA : midA.card ≤ 2 * n :=
        Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
      have hmidB : midB.card ≤ 2 * n :=
        Finset.card_image_le.trans (by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
      have hle4 : ((y.toGraph.neighborFinset vu).filter fun w =>
          f₁ w ≠ 0 - (y.toLinearEq q).c vu w).card ≤ M + 4 * n :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add hbadZ1.le ((Finset.card_union_le _ _).trans (by omega))))
      have h4n_lt : 4 * n < M := by dsimp only [M]; nlinarith
      omega
    -- Step 4: Apply `branch3_lower_bound` to `f₁`!
    let T : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n => f₁ ⟨u.val, by dsimp only [N]; omega⟩ = 1
    refine ⟨T, ?_⟩
    set cutT : ℕ := (Gfin.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
        fun u v => by dsimp only; exact decide_eq_decide.mpr ne_comm⟩ e = true).card
    have hlb : n * M + 2 * mG - cutT ≤ (y.toLinearEq q).toUG.optVal := by
      have h := branch3_lower_bound (bound := n * M + 2 * mG - x.bound) hq3 G f₁ hZ0 hZ1 hV
      rw [hf1_opt] at h
      exact h
    have hcut_le_mG : cutT ≤ mG := Finset.card_filter_le _ _
    have hKle' : x.bound ≤ mG := hKle
    have hle_y : n * M + 2 * mG - cutT ≤ n * M + 2 * mG - x.bound := hlb.trans hopt
    change x.bound ≤ cutT
    omega

end Branch3Correctness

end Papers.arxiv_2110_11851
