module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2102_05019.ExpanderDepthLB
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Semantic Cutting Planes Depth Lower Bounds for Tseitin Formulas

This module formalizes the Tseitin application of Section 5.4 (`Applications.tex:1-14`) and
Theorem 4 (`depth-lb`, `intro.tex:198-201`) of `arXiv:2102.05019`:

## Main definitions

* `vertexBoundary`: external vertex neighborhood `Γ(W) = {u ∉ W | ∃ v ∈ W, G.Adj v u}` of a
  vertex subset `W` in a simple graph `G`.
* `IsSimpleVertexExpander`: `(r, γ)`-vertex expansion for a simple graph (`|Γ(W)| ≥ γ |W|` for
  all `|W| ≤ r`).
* `tseitinParitySystem`, `tseitinCNF`: Tseitin parity system and its CNF encoding on a finite
  simple graph `G` with vertex charge `ℓ : Fin n → Bool`.

## Main results

* `not_satisfiable_tseitinCNF_of_odd_charge`: every Tseitin formula on a finite simple graph with
  odd total charge is unsatisfiable.
* `isBoundaryExpander_tseitin_of_vertexExpander`: if `G` is an `(r, γ)`-vertex expander, then the
  constraint graph of `tseitinParitySystem G ℓ` is an `(r, γ)`-boundary expander
  (`Applications.tex:10-12`).
* `exists_simple_vertexExpander_four`: probabilistic existence of bounded-degree (`≤ 20`) simple
  graphs on `Fin n` (`n ≥ 50`) that are `(n / 50, 4)`-vertex expanders.
* `tseitin_scpDepth_lower_bound`: **Theorem 4 (`depth-lb`, `intro.tex:198-201`) and
  `cor:TseitinLowerBound` (`Applications.tex:3-5`)** — for every `n ≥ 50`, there exists a simple
  graph `G` on `n` vertices (max degree `≤ 20`) and a vertex charge `ℓ` such that `tseitinCNF G ℓ`
  is unsatisfiable and every Semantic Cutting Planes refutation requires depth at least `n / 200`.
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset Equiv
open scoped Nat

/-! ### Simple-Graph Vertex Expansion and Tseitin Formulas -/

/-- The external vertex neighborhood `Γ(W) = {u ∉ W | ∃ v ∈ W, G.Adj v u}` of `W` in `G`. -/
@[expose] def vertexBoundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (W : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u

/-- A simple graph `G` on `Fin n` is an `(r, γ)`-vertex expander (`Applications.tex:7-9`) if every
subset `W` of at most `r` vertices satisfies `|Γ(W)| ≥ γ |W|`. -/
@[expose] def IsSimpleVertexExpander {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (γ : ℝ) : Prop :=
  ∀ W : Finset (Fin n), W.card ≤ r → γ * (W.card : ℝ) ≤ ((vertexBoundary G W).card : ℝ)

/-- Canonical equivalence indexing the edges of a finite simple graph by
`Fin G.edgeFinset.card`. -/
@[expose] noncomputable def edgeIndexEquiv {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Fin G.edgeFinset.card ≃ G.edgeFinset :=
  G.edgeFinset.equivFin.symm

/-- The Tseitin system of `𝔽₂`-linear equations (`Applications.tex:4`) on a finite simple graph `G`
with vertex charge `ℓ : Fin n → Bool`: one equation per vertex `v : Fin n` stating that the parity
of the edges incident to `v` equals `ℓ v`. -/
@[expose] noncomputable def tseitinParitySystem {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ : Fin n → Bool) : ParitySystem (Fin G.edgeFinset.card) :=
  (List.finRange n).map fun v =>
    ⟨Finset.univ.filter fun e => v ∈ (edgeIndexEquiv G e).1, ℓ v⟩

/-- The CNF encoding `Tseitin(G, ℓ)` of `tseitinParitySystem G ℓ`. -/
@[expose] noncomputable def tseitinCNF {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ : Fin n → Bool) : CNF (Fin G.edgeFinset.card) :=
  paritySystemCNF (tseitinParitySystem G ℓ)

/-- Every Tseitin formula on a finite simple graph with odd total charge (`parityOn univ ℓ = true`)
is unsatisfiable. -/
theorem not_satisfiable_tseitinCNF_of_odd_charge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (ℓ : Fin n → Bool) (hodd : parityOn Finset.univ ℓ = true) :
    ¬ (tseitinCNF G ℓ).Satisfiable := by
  classical
  rintro ⟨σ, hσ⟩
  rw [tseitinCNF, eval_paritySystemCNF_eq_true_iff] at hσ
  have hholds : ∀ v : Fin n,
      parityOn (Finset.univ.filter fun e : Fin G.edgeFinset.card => v ∈ (edgeIndexEquiv G e).1) σ =
      ℓ v := by
    intro v
    have hmem :
        (⟨Finset.univ.filter fun e : Fin G.edgeFinset.card => v ∈ (edgeIndexEquiv G e).1, ℓ v⟩ :
          ParityEquation (Fin G.edgeFinset.card)) ∈ tseitinParitySystem G ℓ :=
      List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
    exact hσ _ hmem
  -- Double-count the pairs `(v, e)` with `v ∈ e` and `σ e = true`.
  have hdouble :
      ∑ v : Fin n,
        (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
          v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card =
      2 * (Finset.univ.filter fun e : Fin G.edgeFinset.card => σ e = true).card := by
    calc ∑ v : Fin n,
          (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
            v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card
        = ∑ v : Fin n, ∑ e : Fin G.edgeFinset.card,
            if v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ e : Fin G.edgeFinset.card, ∑ v : Fin n,
            if v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true then 1 else 0 := Finset.sum_comm
      _ = ∑ e : Fin G.edgeFinset.card, if σ e = true then 2 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hσe : σ e = true
          · simp only [hσe, and_true, ↓reduceIte]
            have hmemE : (edgeIndexEquiv G e).1 ∈ G.edgeSet :=
              G.mem_edgeFinset.1 (edgeIndexEquiv G e).2
            rw [← Finset.card_filter]
            generalize (edgeIndexEquiv G e).1 = z at hmemE ⊢
            induction z using Sym2.ind with
            | _ u w =>
              have huw : u ≠ w := G.ne_of_adj hmemE
              have hset : (Finset.univ.filter fun v : Fin n => v ∈ s(u, w)) = {u, w} := by
                ext v; simp [Sym2.mem_iff]
              rw [hset, Finset.card_pair huw]
          · simp [hσe]
      _ = 2 * (Finset.univ.filter fun e : Fin G.edgeFinset.card => σ e = true).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  -- Reduce the sum modulo 2 to get `∑ v, (if ℓ v then 1 else 0) ≡ 0 (mod 2)`.
  have hsum_mod :
      (∑ v : Fin n, (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
        v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card) % 2 =
      (Finset.univ.filter fun v : Fin n => ℓ v = true).card % 2 := by
    have hstep : ∀ s : Finset (Fin n),
        (∑ v ∈ s, (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
          v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card) % 2 =
        (∑ v ∈ s, if ℓ v = true then 1 else 0) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert v t hv ih =>
        rw [Finset.sum_insert hv, Finset.sum_insert hv, Nat.add_mod, ih]
        have hfv : (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
              v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card % 2 =
            (if ℓ v = true then 1 else 0) % 2 := by
          have hvpar := hholds v
          have hfilt : (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
                v ∈ (edgeIndexEquiv G e).1).filter (fun e => σ e = true) =
              Finset.univ.filter fun e : Fin G.edgeFinset.card =>
                v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true := by
            ext e; simp
          rw [parityOn, hfilt] at hvpar
          rcases Nat.mod_two_eq_zero_or_one
              (Finset.univ.filter fun e : Fin G.edgeFinset.card =>
                v ∈ (edgeIndexEquiv G e).1 ∧ σ e = true).card with h0 | h1
          · rw [h0] at hvpar ⊢
            have hℓ : ℓ v = false := by simpa using hvpar.symm
            simp [hℓ]
          · rw [h1] at hvpar ⊢
            have hℓ : ℓ v = true := by simpa using hvpar.symm
            simp [hℓ]
        rw [hfv, ← Nat.add_mod]
    rw [hstep Finset.univ, Finset.card_filter]
  rw [hdouble, Nat.mul_mod_right] at hsum_mod
  rw [parityOn] at hodd
  have h1 : (Finset.univ.filter fun v : Fin n => ℓ v = true).card % 2 = 1 :=
    of_decide_eq_true hodd
  omega

/-- **Vertex expansion implies Tseitin boundary expansion (`Applications.tex:10-12`)**: if `G` is
an `(r, γ)`-vertex expander, then `constraintGraph (tseitinParitySystem G ℓ)` is an
`(r, γ)`-boundary expander. -/
theorem isBoundaryExpander_tseitin_of_vertexExpander {n r : ℕ} {γ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : Fin n → Bool)
    (hG : IsSimpleVertexExpander G r γ) :
    IsBoundaryExpander (constraintGraph (tseitinParitySystem G ℓ)) r γ := by
  classical
  intro W hWle
  have hlen : (tseitinParitySystem G ℓ).length = n := by
    simp [tseitinParitySystem]
  let idxToV : Fin (tseitinParitySystem G ℓ).length → Fin n := fun i => ⟨i.val, by omega⟩
  have hidx_inj : Function.Injective idxToV := fun a b h =>
    Fin.ext (by simpa [idxToV] using congrArg Fin.val h)
  have hvars_eq : ∀ i : Fin (tseitinParitySystem G ℓ).length,
      (tseitinParitySystem G ℓ)[i].vars =
        Finset.univ.filter fun e : Fin G.edgeFinset.card => idxToV i ∈ (edgeIndexEquiv G e).1 := by
    intro i
    change ((tseitinParitySystem G ℓ)[i.val]'(i.isLt)).vars = _
    simp only [tseitinParitySystem, List.getElem_map, List.getElem_finRange, idxToV]
    rfl
  let W_v : Finset (Fin n) := W.image idxToV
  have hWv_card : W_v.card = W.card := Finset.card_image_of_injective W hidx_inj
  have hGbd := hG W_v (hWv_card.symm ▸ hWle)
  rw [hWv_card] at hGbd
  -- Map each `u ∈ vertexBoundary G W_v` injectively into `uniqueNeighbors ... W`.
  have hchoose : ∀ u : Fin n, u ∈ vertexBoundary G W_v →
      ∃ v ∈ W_v, G.Adj v u := fun u hu => (Finset.mem_filter.1 hu).2.2
  have hinj_bd : (vertexBoundary G W_v).card ≤
      (Bipartite.uniqueNeighbors (constraintGraph (tseitinParitySystem G ℓ)) W).card := by
    let g : {u : Fin n // u ∈ vertexBoundary G W_v} →
        {e : Fin G.edgeFinset.card //
          e ∈ Bipartite.uniqueNeighbors (constraintGraph (tseitinParitySystem G ℓ)) W} :=
      fun ⟨u, hu⟩ =>
        let v := (hchoose u hu).choose
        have hvW : v ∈ W_v := (hchoose u hu).choose_spec.1
        have hv_adj : G.Adj v u := (hchoose u hu).choose_spec.2
        let e := (edgeIndexEquiv G).symm ⟨s(v, u), G.mem_edgeFinset.2 hv_adj⟩
        ⟨e, by
          rw [Bipartite.mem_uniqueNeighbors]
          have hmem_e : (edgeIndexEquiv G e).1 = s(v, u) := by
            simp [e]
          have hu_notW : u ∉ W_v := (Finset.mem_filter.1 hu).2.1
          obtain ⟨i₀, hi₀W, hi₀eq⟩ := Finset.mem_image.1 hvW
          have hbb : W.bipartiteBelow (constraintGraph (tseitinParitySystem G ℓ)) e = {i₀} := by
            ext i
            simp only [Finset.mem_bipartiteBelow, Finset.mem_singleton, constraintGraph_iff,
              hvars_eq, Finset.mem_filter, Finset.mem_univ, true_and, hmem_e, Sym2.mem_iff]
            constructor
            · rintro ⟨hiW, hEq | hEq⟩
              · exact hidx_inj (hEq.trans hi₀eq.symm)
              · exact absurd (hEq ▸ Finset.mem_image_of_mem idxToV hiW) hu_notW
            · rintro rfl
              exact ⟨hi₀W, Or.inl hi₀eq⟩
          rw [hbb, Finset.card_singleton]⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
      have he_eq : (edgeIndexEquiv G (g ⟨u₁, hu₁⟩).1).1 =
          (edgeIndexEquiv G (g ⟨u₂, hu₂⟩).1).1 := by
        rw [congrArg Subtype.val hEq]
      simp only [g, Equiv.apply_symm_apply] at he_eq
      have hu₁_mem : u₁ ∈ s((hchoose u₂ hu₂).choose, u₂) := by
        rw [← he_eq]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 hu₁_mem with h1 | h2
      · exfalso
        have hu₁_notW : u₁ ∉ W_v := (Finset.mem_filter.1 hu₁).2.1
        exact hu₁_notW (h1 ▸ (hchoose u₂ hu₂).choose_spec.1)
      · exact Subtype.ext h2
    have hcard_le := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe] using hcard_le
  exact hGbd.trans (Nat.cast_le.2 hinj_bd)

/-! ### Probabilistic Existence of Bounded-Degree Simple Vertex Expanders (`γ = 4`) -/

private theorem choose_le_three_mul_div_pow {n k : ℕ} (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2 : (k : ℝ) ^ k / (k ! : ℝ) ≤ 3 ^ k := by
    refine (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans ?_
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkR k)]
  have h3 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k n
  calc (n.choose k : ℝ) * (k : ℝ) ^ k
      ≤ ((n : ℝ) ^ k / (k ! : ℝ)) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hkR.le k)
    _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / (k ! : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * 3 ^ k := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg n) k)
    _ = 3 ^ k * (n : ℝ) ^ k := mul_comm _ _

private theorem descFactorial_mono {a b k : ℕ} (h : a ≤ b) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private theorem card_perm_maps_into_le {n : ℕ} (W U : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v ∈ W, σ v ∈ U).card ≤
      U.card.descFactorial W.card * (n - W.card)! := by
  have hsub : (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v ∈ W, σ v ∈ U) ⊆
      (Finset.univ : Finset (W ↪ U)).biUnion fun g =>
        Finset.univ.filter fun σ : Perm (Fin n) => ∀ v : W, σ v = (g v).1 := by
    intro σ hσ
    have hmap := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_biUnion.2 ⟨⟨fun v => ⟨σ v, hmap v.1 v.2⟩,
      fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))⟩, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  have heach : ∀ g : W ↪ U,
      (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v : W, σ v = (g v).1).card ≤
      (n - W.card)! := by
    intro g
    let f : Fin n → Fin n := fun v => if h : v ∈ W then (g ⟨v, h⟩).1 else v
    have hf : Set.InjOn f W := fun a ha b hb hab => by
      simp only [f, Finset.mem_coe.1 ha, Finset.mem_coe.1 hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (g.injective (Subtype.ext hab))
    have hcnt := Perm.card_filter_forall_eq_of_injOn W f hf
    rw [Fintype.card_fin] at hcnt
    have hcnt' : (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v : W, σ v = (g v).1).card =
        (n - W.card)! := by
      rw [← hcnt]
      refine Finset.card_bij (fun σ _ => σ) ?_ (fun _ _ _ _ h => h) ?_
      · intro σ hσ
        refine (@Finset.mem_filter _ _ (fun _ => Fintype.decidableForallFintype) _ _).2
          ⟨Finset.mem_univ _, fun u hu => ?_⟩
        simpa [f, hu] using (Finset.mem_filter.1 hσ).2 ⟨u, hu⟩
      · intro σ hσ
        refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v => ?_⟩, rfl⟩
        have hσ' := ((@Finset.mem_filter _ _ (fun _ => Fintype.decidableForallFintype) _ _).1 hσ).2
        simpa [f, v.2] using hσ' v.1 v.2
    exact hcnt'.le
  calc (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v ∈ W, σ v ∈ U).card
      ≤ ∑ g : W ↪ U, (Finset.univ.filter fun σ : Perm (Fin n) => ∀ v : W, σ v = (g v).1).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _g : W ↪ U, (n - W.card)! := Finset.sum_le_sum fun g _ => heach g
    _ = U.card.descFactorial W.card * (n - W.card)! := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
          Fintype.card_coe, smul_eq_mul]

/-- The simple graph formed by the undirected union of `t` permutations of `Fin n`. -/
private def permSimpleGraph {n t : ℕ} (σ : Fin t → Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i : Fin t, σ i u = v ∨ σ i v = u
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨i, hi⟩ := h.2; ⟨i, hi.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n t : ℕ} (σ : Fin t → Perm (Fin n)) :
    DecidableRel (permSimpleGraph σ).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ∃ i : Fin t, σ i u = v ∨ σ i v = u))

private theorem degree_permSimpleGraph_le {n t : ℕ} (σ : Fin t → Perm (Fin n)) (v : Fin n) :
    (permSimpleGraph σ).degree v ≤ 2 * t := by
  classical
  have hsub : (permSimpleGraph σ).neighborFinset v ⊆
      (Finset.univ.image fun i : Fin t => σ i v) ∪
      (Finset.univ.image fun i : Fin t => (σ i).symm v) := by
    intro u hu
    obtain ⟨-, i, hi | hi⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by
        rw [← hi, Equiv.symm_apply_apply]⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((permSimpleGraph σ).neighborFinset v).card
      ≤ (Finset.univ.image fun i : Fin t => σ i v).card +
          (Finset.univ.image fun i : Fin t => (σ i).symm v).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ t + t := Nat.add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * t := by ring

/-- **Probabilistic existence of bounded-degree simple vertex expanders**: for every `n ≥ 50`,
there exists a simple graph `G` on `Fin n` of maximum degree at most `20` that is an
`(n / 50, 4)`-vertex expander. -/
theorem exists_simple_vertexExpander_four (n : ℕ) (hn : 50 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (∀ v : Fin n, G.degree v ≤ 20) ∧ IsSimpleVertexExpander G (n / 50) 4 := by
  classical
  -- Count bad 10-tuples of permutations `σ : Fin 10 → Perm (Fin n)`.
  let badTuple (W T : Finset (Fin n)) : Finset (Fin 10 → Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin 10, ∀ v ∈ W, σ i v ∈ W ∪ T
  let allBad : Finset (Fin 10 → Perm (Fin n)) :=
    (Finset.Icc 1 (n / 50)).biUnion fun w =>
      (Finset.univ.powersetCard w).biUnion fun W =>
        (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T
  -- Show `#allBad < (n!) ^ 10`, hence some `σ ∉ allBad` exists.
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hbad_lt : (allBad.card : ℝ) < ((n ! : ℝ)) ^ 10 := by
    have hstep_w : ∀ w ∈ Finset.Icc 1 (n / 50),
        (((Finset.univ.powersetCard w).biUnion fun W : Finset (Fin n) =>
          (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T).card : ℝ) ≤
        ((1 / 32 : ℝ) ^ w) * ((n ! : ℝ) ^ 10) := by
      intro w hw
      have hw1 : 1 ≤ w := (Finset.mem_Icc.1 hw).1
      have hw50 : 50 * w ≤ n := by
        have hle := (Finset.mem_Icc.1 hw).2
        omega
      have hwpos : 0 < w := by omega
      have h5w_le : 5 * w ≤ n := by omega
      have hwR : (0 : ℝ) < w := Nat.cast_pos.2 hwpos
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      -- Bound `#(badTuple W T)` for fixed `W` (`#W = w`) and `T` (`#T = 4w`).
      have hWT : ∀ W ∈ Finset.univ.powersetCard w, ∀ T ∈ Finset.univ.powersetCard (4 * w),
          ((badTuple W T).card : ℝ) ≤
          ((5 * (w : ℝ) / (n : ℝ)) ^ (10 * w)) * ((n ! : ℝ) ^ 10) := by
        intro W hW T hT
        have hWc : W.card = w := (Finset.mem_powersetCard.1 hW).2
        have hTc : T.card = 4 * w := (Finset.mem_powersetCard.1 hT).2
        have hUc : (W ∪ T).card ≤ 5 * w := by
          have := Finset.card_union_le W T; omega
        have hsingle_nat :
            (Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card * n ^ w ≤
            (5 * w) ^ w * n ! := by
          have h1 := card_perm_maps_into_le W (W ∪ T)
          rw [hWc] at h1
          have h2 : (W ∪ T).card.descFactorial w ≤ (5 * w).descFactorial w :=
            descFactorial_mono hUc
          have h3 := Nat.descFactorial_mul_pow_le h5w_le w
          calc (Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card * n ^ w
              ≤ ((W ∪ T).card.descFactorial w * (n - w)!) * n ^ w := Nat.mul_le_mul_right _ h1
            _ ≤ ((5 * w).descFactorial w * (n - w)!) * n ^ w :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
            _ = ((5 * w).descFactorial w * n ^ w) * (n - w)! := by ring
            _ ≤ ((5 * w) ^ w * n.descFactorial w) * (n - w)! := Nat.mul_le_mul_right _ h3
            _ = (5 * w) ^ w * ((n - w)! * n.descFactorial w) := by ring
            _ = (5 * w) ^ w * n ! := by rw [Nat.factorial_mul_descFactorial (by omega)]
        have hsingle :
            ((Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card : ℝ) ≤
            (5 * (w : ℝ) / (n : ℝ)) ^ w * (n ! : ℝ) := by
          have hR : ((Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card : ℝ) *
              (n : ℝ) ^ w ≤ (5 * (w : ℝ)) ^ w * (n ! : ℝ) := by exact_mod_cast hsingle_nat
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hnR w)]
          exact hR
        have hcard_prod : (badTuple W T).card =
            (Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card ^ 10 := by
          let S_bad : Finset (Perm (Fin n)) :=
            Finset.univ.filter fun π => ∀ v ∈ W, π v ∈ W ∪ T
          have heq : badTuple W T = Fintype.piFinset fun _ : Fin 10 => S_bad := by
            ext σ
            simp [badTuple, S_bad, Fintype.mem_piFinset]
          rw [heq, Fintype.card_piFinset]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rfl
        rw [hcard_prod, Nat.cast_pow]
        calc ((Finset.univ.filter fun π : Perm (Fin n) => ∀ v ∈ W, π v ∈ W ∪ T).card : ℝ) ^ 10
            ≤ ((5 * (w : ℝ) / (n : ℝ)) ^ w * (n ! : ℝ)) ^ 10 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle 10
          _ = (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) * (n ! : ℝ) ^ 10 := by
              rw [mul_pow, ← pow_mul, mul_comm w 10]
      have hcard_biUnion :
          (((Finset.univ.powersetCard w).biUnion fun W : Finset (Fin n) =>
            (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T).card : ℝ) ≤
          (n.choose w : ℝ) * (n.choose (4 * w) : ℝ) *
            ((5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) * (n ! : ℝ) ^ 10) := by
        have h1 : ((Finset.univ.powersetCard w).biUnion fun W : Finset (Fin n) =>
              (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T).card ≤
            ∑ W ∈ Finset.univ.powersetCard w, ∑ T ∈ Finset.univ.powersetCard (4 * w),
              (badTuple W T).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun W _ => Finset.card_biUnion_le)
        calc (((Finset.univ.powersetCard w).biUnion fun W : Finset (Fin n) =>
                (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T).card : ℝ)
            ≤ ∑ W ∈ Finset.univ.powersetCard w, ∑ T ∈ Finset.univ.powersetCard (4 * w),
                ((badTuple W T).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _W ∈ Finset.univ.powersetCard w, ∑ _T ∈ Finset.univ.powersetCard (4 * w),
                ((5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) * (n ! : ℝ) ^ 10) :=
              Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun T hT => hWT W hW T hT
          _ = (n.choose w : ℝ) * (n.choose (4 * w) : ℝ) *
                ((5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) * (n ! : ℝ) ^ 10) := by
              simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
      refine hcard_biUnion.trans ?_
      have hc1 := choose_le_three_mul_div_pow (n := n) hwpos
      have hc2 := choose_le_three_mul_div_pow (n := n) (show 0 < 4 * w by omega)
      have hwn : (w : ℝ) / (n : ℝ) ≤ 1 / 50 := by
        rw [div_le_div_iff₀ hnR (by norm_num)]
        have : (50 : ℝ) * (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw50
        linarith
      have hcomb : (3 * (n : ℝ) / (w : ℝ)) ^ w *
          (3 * (n : ℝ) / ((4 * w : ℕ) : ℝ)) ^ (4 * w) *
          (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) ≤ (1 / 32 : ℝ) ^ w := by
        have hbase :
            (3 * (n : ℝ) / (w : ℝ)) ^ w *
            (3 * (n : ℝ) / ((4 * w : ℕ) : ℝ)) ^ (4 * w) *
            (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) =
            ((243 / 256 : ℝ) * 5 ^ 10 * ((w : ℝ) / (n : ℝ)) ^ 5) ^ w := by
          push_cast
          have hpow4 : (3 * (n : ℝ) / (4 * (w : ℝ))) ^ (4 * w) =
              ((3 * (n : ℝ) / (4 * (w : ℝ))) ^ 4) ^ w := by rw [← pow_mul, mul_comm]
          have hpow10 : (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) =
              ((5 * (w : ℝ) / (n : ℝ)) ^ 10) ^ w := by rw [← pow_mul, mul_comm]
          rw [hpow4, hpow10, ← mul_pow, ← mul_pow]
          congr 1
          field_simp [hwR.ne', hnR.ne']
          ring
        rw [hbase]
        refine pow_le_pow_left₀ (by positivity) ?_ w
        have h5 : ((w : ℝ) / (n : ℝ)) ^ 5 ≤ (1 / 50 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hwn 5
        calc (243 / 256 : ℝ) * 5 ^ 10 * ((w : ℝ) / (n : ℝ)) ^ 5
            ≤ (243 / 256 : ℝ) * 5 ^ 10 * (1 / 50 : ℝ) ^ 5 := by
              exact mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ 1 / 32 := by norm_num
      have hprod_le : (n.choose w : ℝ) * (n.choose (4 * w) : ℝ) *
            (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) ≤ (1 / 32 : ℝ) ^ w := by
        calc (n.choose w : ℝ) * (n.choose (4 * w) : ℝ) * (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w)
            ≤ (3 * (n : ℝ) / (w : ℝ)) ^ w *
                (3 * (n : ℝ) / ((4 * w : ℕ) : ℝ)) ^ (4 * w) *
                (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ ≤ (1 / 32 : ℝ) ^ w := hcomb
      calc (n.choose w : ℝ) * (n.choose (4 * w) : ℝ) *
            ((5 * (w : ℝ) / (n : ℝ)) ^ (10 * w) * (n ! : ℝ) ^ 10)
          = ((n.choose w : ℝ) * (n.choose (4 * w) : ℝ) * (5 * (w : ℝ) / (n : ℝ)) ^ (10 * w)) *
              (n ! : ℝ) ^ 10 := by ring
        _ ≤ (1 / 32 : ℝ) ^ w * (n ! : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
    have hsum_geom : ∑ w ∈ Finset.Icc 1 (n / 50), (1 / 32 : ℝ) ^ w < 1 := by
      have hle_half : ∀ k : ℕ, ∑ w ∈ Finset.Icc 1 k, (1 / 32 : ℝ) ^ w ≤ 1 / 31 := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
          -- Exact geometric series formula: `∑_{w=1}^k (1/32)^w = (1 - (1/32)^k) / 31`.
          have hgeom : ∀ m : ℕ,
              ∑ w ∈ Finset.Icc 1 m, (1 / 32 : ℝ) ^ w = (1 - (1 / 32 : ℝ) ^ m) / 31 := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnm : m + 1 ∉ Finset.Icc 1 m := by simp
              rw [hs, Finset.sum_insert hnm, ihm, pow_succ]
              ring
          rw [hgeom (k + 1)]
          have hpos : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ (k + 1) := by positivity
          linarith
      linarith [hle_half (n / 50)]
    have h1 : (allBad.card : ℝ) ≤ ∑ w ∈ Finset.Icc 1 (n / 50),
        (((Finset.univ.powersetCard w).biUnion fun W : Finset (Fin n) =>
          (Finset.univ.powersetCard (4 * w)).biUnion fun T => badTuple W T).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.Icc 1 (n / 50)))
    calc (allBad.card : ℝ)
        ≤ ∑ w ∈ Finset.Icc 1 (n / 50), ((1 / 32 : ℝ) ^ w) * (n ! : ℝ) ^ 10 :=
          h1.trans (Finset.sum_le_sum hstep_w)
      _ = (∑ w ∈ Finset.Icc 1 (n / 50), (1 / 32 : ℝ) ^ w) * (n ! : ℝ) ^ 10 := by
          rw [Finset.sum_mul]
      _ < 1 * (n ! : ℝ) ^ 10 := mul_lt_mul_of_pos_right hsum_geom (pow_pos hfact_pos 10)
      _ = (n ! : ℝ) ^ 10 := one_mul _
  have hcard_lt : allBad.card < (Finset.univ : Finset (Fin 10 → Perm (Fin n))).card := by
    have htot : ((Finset.univ : Finset (Fin 10 → Perm (Fin n))).card : ℝ) = (n ! : ℝ) ^ 10 := by
      simp [Fintype.card_perm]
    exact_mod_cast (htot ▸ hbad_lt)
  obtain ⟨σ, -, hσ_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨permSimpleGraph σ, inferInstance, fun v => degree_permSimpleGraph_le σ v, ?_⟩
  intro W hWle
  by_cases hW0 : W.card = 0
  · simp [hW0]
  have hw_mem : W.card ∈ Finset.Icc 1 (n / 50) := Finset.mem_Icc.2 ⟨by omega, hWle⟩
  by_contra hlt
  push Not at hlt
  have hcard_lt4 : (vertexBoundary (permSimpleGraph σ) W).card < 4 * W.card := by
    have : ((vertexBoundary (permSimpleGraph σ) W).card : ℝ) < ((4 * W.card : ℕ) : ℝ) := by
      simpa using hlt
    exact_mod_cast this
  -- Extend `vertexBoundary (permSimpleGraph σ) W ⊆ univ \ W` to a set `T` of size `4 * W.card`.
  have hsub_compl : vertexBoundary (permSimpleGraph σ) W ⊆ Finset.univ \ W := by
    intro u hu
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.1⟩
  have hrem_le : 4 * W.card - (vertexBoundary (permSimpleGraph σ) W).card ≤
      ((Finset.univ \ W) \ vertexBoundary (permSimpleGraph σ) W).card := by
    have h1 : ((Finset.univ \ W) \ vertexBoundary (permSimpleGraph σ) W).card =
        (Finset.univ \ W).card - (vertexBoundary (permSimpleGraph σ) W).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_compl]
    have h2 : (Finset.univ \ W).card = n - W.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  obtain ⟨S_extra, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrem_le
  set T := vertexBoundary (permSimpleGraph σ) W ∪ S_extra
  have hdisj : Disjoint (vertexBoundary (permSimpleGraph σ) W) S_extra :=
    Finset.disjoint_right.2 fun x hx => (Finset.mem_sdiff.1 (hS_sub hx)).2
  have hTcard : T.card = 4 * W.card := by
    rw [Finset.card_union_of_disjoint hdisj, hS_card]; omega
  have hσ_bad : σ ∈ badTuple W T := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i v hv => ?_⟩
    by_cases hmemW : σ i v ∈ W
    · exact Finset.mem_union_left _ hmemW
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      have hne : v ≠ σ i v := fun heq => hmemW (heq ▸ hv)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmemW, v, hv, hne, i, Or.inl rfl⟩
  have hσ_in : σ ∈ allBad :=
    Finset.mem_biUnion.2 ⟨W.card, hw_mem,
      Finset.mem_biUnion.2 ⟨W, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩,
          hσ_bad⟩⟩⟩
  exact hσ_good hσ_in

/-- **Theorem 4 (`depth-lb`, `intro.tex:198-201`) and Theorem `cor:TseitinLowerBound`
(`Applications.tex:3-5`)**: for every `n ≥ 50`, there exists a simple graph `G` on `n` vertices of
maximum degree at most `20` and a vertex charge `ℓ : Fin n → Bool` such that `tseitinCNF G ℓ` is
unsatisfiable and every Semantic Cutting Planes refutation of `tseitinCNF G ℓ` requires depth at
least `n / 200` (`Ω(n)`). -/
theorem tseitin_scpDepth_lower_bound (n : ℕ) (hn : 50 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (ℓ : Fin n → Bool),
      (∀ v : Fin n, G.degree v ≤ 20) ∧
      ¬ (tseitinCNF G ℓ).Satisfiable ∧
      ∀ d : ℕ, SCPRefutableInDepth (tseitinCNF G ℓ) d → (n : ℝ) / 200 ≤ (d : ℝ) := by
  obtain ⟨G, hdec, hdeg, hexp⟩ := exists_simple_vertexExpander_four n hn
  let ℓ : Fin n → Bool := fun v => decide (v = ⟨0, by omega⟩)
  have hodd : parityOn Finset.univ ℓ = true := by
    have hfilt : (Finset.univ.filter fun v : Fin n => ℓ v = true) = {⟨0, by omega⟩} := by
      ext v; simp [ℓ]
    rw [parityOn, hfilt, Finset.card_singleton]
    rfl
  refine ⟨G, hdec, ℓ, hdeg, not_satisfiable_tseitinCNF_of_odd_charge G ℓ hodd, fun d hd => ?_⟩
  have hbd : IsBoundaryExpander (constraintGraph (tseitinParitySystem G ℓ)) (n / 50) (1 + 3) := by
    simpa [show (1 : ℝ) + 3 = 4 by norm_num] using
      isBoundaryExpander_tseitin_of_vertexExpander G ℓ hexp
  have hge := scpDepth_expander_ge (tseitinParitySystem G ℓ) (s := 1) zero_le_one hbd hd
  have hdiv : (n : ℝ) / 100 ≤ ((n / 50 : ℕ) : ℝ) := by
    have hq : 1 ≤ n / 50 := by omega
    have hnat : n ≤ 100 * (n / 50) := by omega
    have hR : (n : ℝ) ≤ 100 * ((n / 50 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  linarith

end Papers.arxiv_2102_05019
