module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import PaperLib.Combinatorics.Grid.AllOddCube
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.BlockAdditivity
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.MaxGenus

import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Background Results on Grid Graphs, Euler Girth Bounds, and Block Additivity

Formalizes Section 2 (`sec:BlockandGenus`, Lemma 1, Proposition 1, Corollary 1, and White's
Theorem 4) together with Theorem 2 (`thm:Blocks`, Battle--Harary--Kodama--Youngs block and
connected-component genus additivity) inside `namespace Papers.arxiv_2104_12270`.

## Main Declarations

- `Papers.arxiv_2104_12270.lemma_verticesforgrids`: vertex and edge counts of $G(\alpha)$.
- `Papers.arxiv_2104_12270.prop_Eulergirth`: girth-4 Euler genus lower bound on connected
  finite simple graphs via rotation-system face degrees.
- `Papers.arxiv_2104_12270.cor_Eulergirth`: specialization of `prop_Eulergirth` and
  quadrilateral-embedding rigidity to $k$-dimensional grid graphs ($k > 1$).
- `Papers.arxiv_2104_12270.thm_kdimgenus1`: White's Theorem 4 for grid graphs ($k \ge 3$) with
  at least three odd parameters.
- `Papers.arxiv_2104_12270.thm_Blocks_blocks`,
  `Papers.arxiv_2104_12270.thm_Blocks_components`, `Papers.arxiv_2104_12270.thm_Blocks`:
  block and connected-component genus additivity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section GridCountsAndEulerGirth

/-- Vertex and edge counts of a $k$-dimensional grid graph `Combinatorics.Grid.gridGraph α`
(Lemma 1 of the paper). -/
theorem lemma_verticesforgrids {k : ℕ} (α : Fin k → ℕ) :
    Fintype.card (∀ i : Fin k, Fin (α i + 1)) = (∏ i : Fin k, (α i + 1)) ∧
      ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) =
        (∏ i : Fin k, ((α i : ℚ) + 1)) * ∑ i : Fin k, (α i : ℚ) / (α i + 1) :=
  ⟨Combinatorics.Grid.card_gridGraph_vertex α,
    Combinatorics.Grid.card_edgeFinset_gridGraph_rat α⟩

private lemma eq_of_sameCycle_of_fix {α : Type*} (σ : Equiv.Perm α) {a b : α}
    (hfix : σ a = a) (hsc : σ.SameCycle a b) : b = a := by
  have hinv : σ⁻¹ a = a := by simpa using (congrArg (fun x ↦ σ⁻¹ x) hfix).symm
  obtain ⟨m, rfl⟩ := hsc
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
  | pred k ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma walk_mem_pair_of_adj_subset {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : ∀ w : V, G.Adj u w → w = v) (hv : ∀ w : V, G.Adj v w → w = u)
    {a b : V} (q : G.Walk a b) (ha : a = u ∨ a = v) : b = u ∨ b = v := by
  induction q with
  | nil => exact ha
  | @cons a c _ hac _ ih =>
    apply ih
    rcases ha with rfl | rfl
    · exact Or.inr (hu c hac)
    · exact Or.inl (hv c hac)

private lemma girth_le_three_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.girth ≤ 3 := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hac_ne : a ≠ c := hca.ne.symm
  let w₃ : G.Walk a a :=
    SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca .nil))
  have hcyc₃ : w₃.IsCycle :=
    { edges_nodup := by simp [w₃, hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm]
      ne_nil := by simp [w₃]
      support_nodup := by simp [w₃, hbc_ne, hab_ne.symm, hac_ne.symm] }
  exact hcyc₃.girth_le_length

private lemma four_le_rotationFaceDegree_of_connected_of_girth {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (h4V : 4 ≤ Fintype.card V) (hg : 4 ≤ G.girth) {ρ : Equiv.Perm G.Dart}
    (hρ : SimpleGraph.IsGraphRotation G ρ) (f : SimpleGraph.RotationFace G ρ) :
    4 ≤ SimpleGraph.rotationFaceDegree G ρ f := by
  obtain ⟨d, rfl⟩ := SimpleGraph.rotationFaceOf_surjective G ρ f
  let φ := SimpleGraph.rotationFacePerm G ρ
  have hpos := SimpleGraph.rotationFaceDegree_pos G ρ (SimpleGraph.rotationFaceOf G ρ d)
  by_contra! hlt
  have hper :
      Function.minimalPeriod φ d =
        SimpleGraph.rotationFaceDegree G ρ (SimpleGraph.rotationFaceOf G ρ d) :=
    (SimpleGraph.rotationFaceDegree_eq_minimalPeriod G ρ d).symm
  have hpow :
      φ^[SimpleGraph.rotationFaceDegree G ρ (SimpleGraph.rotationFaceOf G ρ d)] d = d :=
    hper ▸ Function.iterate_minimalPeriod
  interval_cases hdeg : SimpleGraph.rotationFaceDegree G ρ (SimpleGraph.rotationFaceOf G ρ d)
  · simp only [Function.iterate_one] at hpow
    have hfst := SimpleGraph.rotationFacePerm_fst hρ d
    rw [hpow] at hfst
    exact d.fst_ne_snd hfst
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hpow
    let d₁ := φ d
    have hd₁_fst : d₁.fst = d.snd := SimpleGraph.rotationFacePerm_fst hρ d
    have hinv1 : ρ⁻¹ d₁.symm = d := by
      simpa [d₁, φ, SimpleGraph.rotationFacePerm_apply] using hpow
    have hρd : ρ d = d₁.symm := by simpa using (congrArg ρ hinv1).symm
    have hd₁_snd : d₁.snd = d.fst := by
      rw [← SimpleGraph.Dart.fst_symm, ← hρd, hρ.fst_apply d]
    have hd₁_eq : d₁ = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hd₁_fst hd₁_snd)
    have hfix_d : ρ d = d := by rw [hρd, hd₁_eq, SimpleGraph.Dart.symm_symm]
    have hfix_ds : ρ d.symm = d.symm := by
      have h : ρ⁻¹ d.symm = d.symm := by
        simpa [φ, SimpleGraph.rotationFacePerm_apply, d₁] using hd₁_eq
      simpa using (congrArg ρ h).symm
    have hadj_fst : ∀ w : V, G.Adj d.fst w → w = d.snd := fun w hw ↦
      congrArg (fun x : G.Dart ↦ x.snd)
        (eq_of_sameCycle_of_fix ρ hfix_d ((hρ d ⟨(d.fst, w), hw⟩).mpr rfl))
    have hadj_snd : ∀ w : V, G.Adj d.snd w → w = d.fst := fun w hw ↦
      congrArg (fun x : G.Dart ↦ x.snd)
        (eq_of_sameCycle_of_fix ρ hfix_ds ((hρ d.symm ⟨(d.snd, w), hw⟩).mpr rfl))
    have hex : ∃ v : V, v ∉ ({d.fst, d.snd} : Finset V) := by
      by_contra hall
      push Not at hall
      have hle : Finset.univ.card ≤ ({d.fst, d.snd} : Finset V).card :=
        Finset.card_le_card fun x _ ↦ hall x
      rw [Finset.card_univ] at hle
      have hpair : ({d.fst, d.snd} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨v, hv⟩ := hex
    obtain ⟨p⟩ := hconn.preconnected d.fst v
    have hmem := walk_mem_pair_of_adj_subset hadj_fst hadj_snd p (Or.inl rfl)
    exact hv (by rcases hmem with h | h <;> simp [h])
  · obtain ⟨-, -, -, -, hadj1, hadj2, hadj3, -⟩ :=
      SimpleGraph.threeFace_spec hρ hdeg
    have hle₃ := girth_le_three_of_triangle hadj1 hadj2 hadj3
    omega

/-- Euler girth-4 lower bound on the orientable genus of a connected finite simple graph
(Proposition 1 of the paper). -/
theorem prop_Eulergirth {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hg : 4 ≤ G.girth) :
    1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 ≤ (G.graphGenus : ℚ) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hnot_acyc : ¬ G.IsAcyclic := SimpleGraph.girth_eq_zero.not.mp (by omega)
  obtain ⟨a, w, hcyc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot_acyc
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support, Nat.add_sub_cancel]
  have hleV : w.support.tail.length ≤ Fintype.card V := hcyc.support_nodup.length_le_card
  have h4V : 4 ≤ Fintype.card V := by omega
  have hd : Nonempty G.Dart := by
    cases w with
    | nil => exact False.elim (hcyc.ne_nil rfl)
    | @cons _ b _ hab _ => exact ⟨⟨(a, b), hab⟩⟩
  obtain ⟨ρ, hρ, hgen⟩ := SimpleGraph.exists_isGraphRotation_rotationGenus_eq_graphGenus G
  have heuler := SimpleGraph.euler_formula_of_isGraphRotation hconn hd hρ
  rw [hgen] at heuler
  have hsum := SimpleGraph.sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  have h4F : 4 * Fintype.card (SimpleGraph.RotationFace G ρ) ≤ 2 * G.edgeFinset.card := by
    have hle :
        ∑ _f : SimpleGraph.RotationFace G ρ, (4 : ℕ) ≤
          ∑ f : SimpleGraph.RotationFace G ρ, SimpleGraph.rotationFaceDegree G ρ f :=
      Finset.sum_le_sum fun f _ ↦
        four_le_rotationFaceDegree_of_connected_of_girth hconn h4V hg hρ f
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  have heulerQ :
      (Fintype.card V : ℚ) - G.edgeFinset.card +
          Fintype.card (SimpleGraph.RotationFace G ρ) =
        2 - 2 * (G.graphGenus : ℚ) := by
    exact_mod_cast heuler
  have h4FQ :
      4 * (Fintype.card (SimpleGraph.RotationFace G ρ) : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast h4F
  linarith

private lemma euler_girth_rhs_eq_grid_rhs {k : ℕ} (α : Fin k → ℕ) :
    1 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) / 2 =
      1 + (1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
        ((1 / 2 : ℚ) * (∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) := by
  have hcnt := lemma_verticesforgrids α
  have hV :
      (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) = ∏ i : Fin k, ((α i : ℚ) + 1) := by
    exact_mod_cast hcnt.1
  rw [hV, hcnt.2]
  ring

/-- Girth `4`, rational Euler lower bound, and quadrilateral-embedding rigidity for
$k$-dimensional grid graphs with `1 < k` (Corollary 1 of the paper). -/
theorem cor_Eulergirth {k : ℕ} (hk : 1 < k) (α : Fin k → ℕ) (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).girth = 4 ∧
      (1 + (1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
          ((1 / 2 : ℚ) * (∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) ≤
        ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ)) ∧
      (((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) =
          1 + (1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
            ((1 / 2 : ℚ) * (∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) ↔
        (Combinatorics.Grid.gridGraph α).AdmitsQuadrilateralEmbedding) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hgirth : (Combinatorics.Grid.gridGraph α).girth = 4 :=
    Combinatorics.Grid.girth_gridGraph α ⟨i₀, i₁, hne, hα.one_le i₀, hα.one_le i₁⟩
  have hbound :
      1 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
          (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) / 2 ≤
        ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) :=
    prop_Eulergirth (Combinatorics.Grid.gridGraph α)
      (Combinatorics.Grid.connected_gridGraph α) (by omega)
  have hiff :=
    SimpleGraph.graphGenus_eq_euler_girth_iff (Combinatorics.Grid.gridGraph α)
      (Combinatorics.Grid.connected_gridGraph α)
      (by omega : 4 ≤ (Combinatorics.Grid.gridGraph α).girth)
  rw [euler_girth_rhs_eq_grid_rhs α] at hbound hiff
  exact ⟨hgirth, hbound, hiff⟩

/-- White's Theorem 4 for $k$-dimensional grid graphs ($k \ge 3$) with positive parameters and
at least three odd parameters (Theorem 1 of the paper). -/
theorem thm_kdimgenus1 {k : ℕ} (hk : 3 ≤ k) (α : Fin k → ℕ) (hα : IsPositiveGridParam α)
    (hodd : ∃ i₀ i₁ i₂ : Fin k, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      α i₀ % 2 = 1 ∧ α i₁ % 2 = 1 ∧ α i₂ % 2 = 1) :
    (Combinatorics.Grid.gridGraph α).AdmitsQuadrilateralEmbedding ∧
      ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) =
        1 + (1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
          ((1 / 2 : ℚ) * (∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) := by
  have hadm : (Combinatorics.Grid.gridGraph α).AdmitsQuadrilateralEmbedding :=
    Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_of_three_odd α hk
      (fun i ↦ hα.one_le i) hodd
  exact ⟨hadm, ((cor_Eulergirth (by omega : 1 < k) α hα).2.2).mpr hadm⟩

end GridCountsAndEulerGirth

section BlockAndComponentAdditivity

private lemma walk_mem_clopen_subset {W : Type*} {H : SimpleGraph W} {U : Set W}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ H.Adj x y) {a b : W} (p : H.Walk a b) (ha : a ∈ U) :
    ∀ z ∈ p.support, z ∈ U := by
  induction p with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a c _ hac _ ih =>
    have hc : c ∈ U := by_contra fun hc' ↦ hno a ha c hc' hac
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzc
    · exact ha
    · exact ih hc z hzc

private lemma reachable_induce_of_clopen {W : Type*} {H : SimpleGraph W} {U : Set W}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ H.Adj x y) {a b : W} (ha : a ∈ U) (hab : H.Reachable a b) :
    ∃ hb : b ∈ U, (H.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨p⟩ := hab
  have hsupp : ∀ z ∈ p.support, z ∈ U := walk_mem_clopen_subset hno p ha
  exact ⟨hsupp b p.end_mem_support, ⟨p.induce U hsupp⟩⟩

private lemma mem_of_mem_map_induce {W : Type*} {H : SimpleGraph W} {U : Set W}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ H.Adj x y) (c₁ : (H.induce U).ConnectedComponent) {v : W}
    (hv : v ∈ c₁.map (SimpleGraph.Embedding.induce U).toHom) :
    ∃ hvU : v ∈ U, ⟨v, hvU⟩ ∈ c₁ := by
  obtain ⟨⟨x, hx⟩, hx_eq⟩ := c₁.exists_rep
  change (H.induce U).connectedComponentMk ⟨x, hx⟩ = c₁ at hx_eq
  have hmk : c₁.map (SimpleGraph.Embedding.induce U).toHom = H.connectedComponentMk x := by
    rw [← hx_eq, SimpleGraph.ConnectedComponent.map_mk]
    rfl
  have hreach : H.Reachable x v :=
    SimpleGraph.ConnectedComponent.exact (hv.trans hmk).symm
  obtain ⟨hvU, hr⟩ := reachable_induce_of_clopen hno hx hreach
  exact ⟨hvU, (SimpleGraph.ConnectedComponent.sound hr.symm).trans hx_eq⟩

private def componentInduceIso {W : Type*} {H : SimpleGraph W} {U : Set W}
    (hno : ∀ x ∈ U, ∀ y ∈ Uᶜ, ¬ H.Adj x y) (c₁ : (H.induce U).ConnectedComponent) :
    (c₁.map (SimpleGraph.Embedding.induce U).toHom).toSimpleGraph ≃g c₁.toSimpleGraph where
  toFun v :=
    ⟨⟨v.1, (mem_of_mem_map_induce hno c₁ v.2).1⟩, (mem_of_mem_map_induce hno c₁ v.2).2⟩
  invFun v :=
    ⟨v.1.1, by
      have hv : (H.induce U).connectedComponentMk v.1 = c₁ := v.2
      change H.connectedComponentMk v.1.1 = c₁.map (SimpleGraph.Embedding.induce U).toHom
      simpa [SimpleGraph.ConnectedComponent.map_mk] using
        congrArg (SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.induce U).toHom) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def componentEquivSum {W : Type*} {H : SimpleGraph W} {U₁ U₂ : Set W}
    (hcov : U₁ ∪ U₂ = Set.univ) (hdisj : Disjoint U₁ U₂)
    (hno : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬ H.Adj x y) :
    H.ConnectedComponent ≃
      (H.induce U₁).ConnectedComponent ⊕ (H.induce U₂).ConnectedComponent := by
  classical
  have hno₁ : ∀ x ∈ U₁, ∀ y ∈ U₁ᶜ, ¬ H.Adj x y := fun x hx y hy ↦
    hno x hx y ((hcov.symm ▸ Set.mem_univ y).resolve_left hy)
  have hno₂ : ∀ x ∈ U₂, ∀ y ∈ U₂ᶜ, ¬ H.Adj x y := fun x hx y hy hadj ↦
    hno y ((hcov.symm ▸ Set.mem_univ y).resolve_right hy) x hx hadj.symm
  refine
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun v ↦
          if hv : v ∈ U₁ then Sum.inl ((H.induce U₁).connectedComponentMk ⟨v, hv⟩)
          else Sum.inr ((H.induce U₂).connectedComponentMk
            ⟨v, (hcov.symm ▸ Set.mem_univ v).resolve_left hv⟩))
        (fun a b p _ ↦ by
          by_cases ha : a ∈ U₁
          · obtain ⟨hb, hr⟩ := reachable_induce_of_clopen hno₁ ha p.reachable
            simp only [ha, hb, ↓reduceDIte]
            exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound hr)
          · have ha₂ : a ∈ U₂ := (hcov.symm ▸ Set.mem_univ a).resolve_left ha
            obtain ⟨hb₂, hr⟩ := reachable_induce_of_clopen hno₂ ha₂ p.reachable
            have hb : b ∉ U₁ := Set.disjoint_right.mp hdisj hb₂
            simp only [ha, hb, ↓reduceDIte]
            exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound hr))
      invFun := Sum.elim
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.induce U₁).toHom)
        (SimpleGraph.ConnectedComponent.map (SimpleGraph.Embedding.induce U₂).toHom)
      left_inv := fun c ↦ c.ind fun v ↦ by
        by_cases hv : v ∈ U₁ <;> simp [hv]
      right_inv := by
        rintro (c₁ | c₂)
        · exact c₁.ind fun ⟨v, hv⟩ ↦ by simp [hv]
        · exact c₂.ind fun ⟨v, hv⟩ ↦ by simp [Set.disjoint_right.mp hdisj hv] }

/-- Block-sum decomposition of the orientable genus of any finite simple graph
(Theorem 2, first part). -/
theorem thm_Blocks_blocks {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype {B : Set V // G.IsBlock B}] :
    G.graphGenus = ∑ B : {B : Set V // G.IsBlock B}, (G.induce B.1).graphGenus :=
  SimpleGraph.graphGenus_eq_sum_blocks G

/-- Connected-component additivity for the orientable genus of any finite simple graph
(Theorem 2, second part). -/
theorem thm_Blocks_components.{u} {V : Type u} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.graphGenus = ∑ c : G.ConnectedComponent, c.toSimpleGraph.graphGenus := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W)
      [Fintype H.ConnectedComponent], Nat.card W = n →
      H.graphGenus = ∑ c : H.ConnectedComponent, c.toSimpleGraph.graphGenus from
    h (Nat.card V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn
    rcases isEmpty_or_nonempty W with hW | hW
    · have hempty : IsEmpty H.ConnectedComponent :=
        ⟨fun c ↦ let ⟨w, _⟩ := c.exists_rep; IsEmpty.false w⟩
      rw [SimpleGraph.graphGenus_eq_zero_of_isEmpty_dart ⟨fun d ↦ IsEmpty.false d.fst⟩,
        Fintype.sum_empty]
    · by_cases hconn : H.Connected
      · obtain ⟨w₀⟩ := hW
        let c₀ : H.ConnectedComponent := H.connectedComponentMk w₀
        let _ : Unique H.ConnectedComponent :=
          ⟨⟨c₀⟩, fun c ↦ c.ind fun v ↦
            SimpleGraph.ConnectedComponent.sound (hconn.preconnected v w₀)⟩
        rw [Fintype.sum_unique]
        let hiso : c₀.toSimpleGraph ≃g H :=
          { toFun := fun v ↦ v.1
            invFun := fun v ↦ ⟨v, SimpleGraph.ConnectedComponent.sound (hconn.preconnected v w₀)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact hiso.graphGenus_eq.symm
      · obtain ⟨U₁, U₂, hcov, hdisj, hno, hc₁, hc₂⟩ :=
          SimpleGraph.exists_disjoint_separation_of_not_preconnected
            (fun hpre ↦ hconn ⟨hpre⟩)
        have hiso : H ≃g (H.induce U₁) ⊕g (H.induce U₂) :=
          { toFun := fun x ↦ if hx : x ∈ U₁ then Sum.inl ⟨x, hx⟩
              else Sum.inr ⟨x, (hcov.symm ▸ Set.mem_univ x).resolve_left hx⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun x ↦ by by_cases hx : x ∈ U₁ <;> simp [hx]
            right_inv := by
              rintro (⟨x, hx⟩ | ⟨x, hx⟩)
              · simp [hx]
              · simp [Set.disjoint_right.mp hdisj hx]
            map_rel_iff' := fun {x y} ↦ by
              dsimp only [Equiv.coe_fn_mk]
              by_cases hx : x ∈ U₁ <;> by_cases hy : y ∈ U₁ <;> simp only [hx, hy, ↓reduceDIte]
              · exact SimpleGraph.sum_adj_inl
              · exact ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h), fun h ↦
                  False.elim (hno x hx y ((hcov.symm ▸ Set.mem_univ y).resolve_left hy) h)⟩
              · exact ⟨fun h ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm), fun h ↦
                  False.elim (hno y hy x ((hcov.symm ▸ Set.mem_univ x).resolve_left hx) h.symm)⟩
              · exact SimpleGraph.sum_adj_inr }
        let _ : Fintype (H.induce U₁).ConnectedComponent := Fintype.ofFinite _
        let _ : Fintype (H.induce U₂).ConnectedComponent := Fintype.ofFinite _
        have ih₁ := ih (Nat.card U₁) (hn ▸ hc₁) (H.induce U₁) rfl
        have ih₂ := ih (Nat.card U₂) (hn ▸ hc₂) (H.induce U₂) rfl
        have hsum_gen : H.graphGenus = (H.induce U₁).graphGenus + (H.induce U₂).graphGenus := by
          rw [hiso.graphGenus_eq, SimpleGraph.graphGenus_sum]
        have hno₁ : ∀ x ∈ U₁, ∀ y ∈ U₁ᶜ, ¬ H.Adj x y := fun x hx y hy ↦
          hno x hx y ((hcov.symm ▸ Set.mem_univ y).resolve_left hy)
        have hno₂ : ∀ x ∈ U₂, ∀ y ∈ U₂ᶜ, ¬ H.Adj x y := fun x hx y hy hadj ↦
          hno y ((hcov.symm ▸ Set.mem_univ y).resolve_right hy) x hx hadj.symm
        let eComp := componentEquivSum hcov hdisj hno
        have hsum_comp :
            (∑ c : H.ConnectedComponent, c.toSimpleGraph.graphGenus) =
              (∑ c₁ : (H.induce U₁).ConnectedComponent, c₁.toSimpleGraph.graphGenus) +
              (∑ c₂ : (H.induce U₂).ConnectedComponent, c₂.toSimpleGraph.graphGenus) := by
          rw [← Fintype.sum_equiv eComp.symm
            (Sum.elim
              (fun c₁ : (H.induce U₁).ConnectedComponent ↦ c₁.toSimpleGraph.graphGenus)
              (fun c₂ : (H.induce U₂).ConnectedComponent ↦ c₂.toSimpleGraph.graphGenus))
            (fun c : H.ConnectedComponent ↦ c.toSimpleGraph.graphGenus)
            (by
              rintro (c₁ | c₂)
              · exact (componentInduceIso hno₁ c₁).graphGenus_eq.symm
              · exact (componentInduceIso hno₂ c₂).graphGenus_eq.symm),
            Fintype.sum_sum_type]
          rfl
        omega

/-- Combined Battle--Harary--Kodama--Youngs block and connected-component genus decomposition
(Theorem 2 of the paper). -/
theorem thm_Blocks {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype {B : Set V // G.IsBlock B}] [Fintype G.ConnectedComponent] :
    (G.graphGenus = ∑ B : {B : Set V // G.IsBlock B}, (G.induce B.1).graphGenus) ∧
      (G.graphGenus = ∑ c : G.ConnectedComponent, c.toSimpleGraph.graphGenus) :=
  ⟨thm_Blocks_blocks G, thm_Blocks_components G⟩

end BlockAndComponentAdditivity

end Papers.arxiv_2104_12270
