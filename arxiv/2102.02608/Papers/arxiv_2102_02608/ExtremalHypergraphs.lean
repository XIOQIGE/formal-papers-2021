module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.ChromaticReduction
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extremal Hypergraphs $G_{q,k}$ and Chromatic Bounds

This module formalizes the extremal hypergraph family $G_{q,k}$, its optimality among
$k$-uniform hypergraphs with erasure alphabet size $q$, the lower and upper bounds on
$\chi_k(G_{q,k})$ over prime-power alphabets (together with $\chi_3(G_{2,3}) = 7$), the
non-uniform counterexample to Lemma 1(2) without $k$-uniformity, and the induced
normalized-linear subhypergraph exhibiting a gap between $q_{k,\mathrm{lin}}(G)$ and $\chi_k(G)$
from Gonen, Langberg, and Sprintson, *Minimizing the alphabet size in codes with restricted error
sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».isBalancedVec`, `Papers.«arxiv-2102.02608».extremalHypergraph`:
  balanced vectors in $(\mathrm{Fin}\,q)^{q^k}$ and the $k$-uniform extremal hypergraph $G_{q,k}$.
* `Papers.«arxiv-2102.02608».erasureMinAlphabet_extremalHypergraph_le`,
  `Papers.«arxiv-2102.02608».kChromaticNumber_le_extremalHypergraph`: extremality of $G_{q,k}$
  ($q_k(G_{q,k}) \le q$, and $\chi_k(G) \le \chi_k(G_{q,k})$ whenever $G$ is $k$-uniform with
  $q_k(G) = q$).
* `Papers.«arxiv-2102.02608».le_strongChromaticNumber_extremalHypergraph`,
  `Papers.«arxiv-2102.02608».strongChromaticNumber_extremalHypergraph_le`,
  `Papers.«arxiv-2102.02608».extremalHypergraph_strongChromaticNumber_bounds`,
  `Papers.«arxiv-2102.02608».le_kChromaticNumber_extremalHypergraph`,
  `Papers.«arxiv-2102.02608».kChromaticNumber_extremalHypergraph_le`,
  `Papers.«arxiv-2102.02608».extremalHypergraph_kChromaticNumber_bounds`,
  `Papers.«arxiv-2102.02608».kChromaticNumber_extremalHypergraph_two_three`: lower and upper
  bounds $\frac{q^k - 1}{q - 1} \le \chi_k(G_{q,k}) \le \binom{q^{k-1}+1}{q^{k-2}+1}$ for prime
  powers $q$ and $k \ge 2$, and the exact value $\chi_3(G_{2,3}) = 7$.
* `Papers.«arxiv-2102.02608».normalizedLinearHypergraph`,
  `Papers.«arxiv-2102.02608».linearErasureMinAlphabet_normalizedLinearHypergraph_le`,
  `Papers.«arxiv-2102.02608».le_kChromaticNumber_normalizedLinearHypergraph`,
  `Papers.«arxiv-2102.02608».exists_isUniform_linearErasureMinAlphabet_le_and_le_kChromaticNumber`:
  the induced normalized-linear subhypergraph establishing a gap between $q_{k,\mathrm{lin}}(G)$
  and $\chi_k(G)$ for $k \ge 3$ and prime powers $q$.
* `Papers.«arxiv-2102.02608».lemSubgraphTwoEdgeLists`,
  `Papers.«arxiv-2102.02608».lemSubgraphTwoEdgeFinsets`,
  `Papers.«arxiv-2102.02608».lemSubgraphTwoCounterexample`,
  `Papers.«arxiv-2102.02608».erasureMinAlphabet_lemSubgraphTwoCounterexample`,
  `Papers.«arxiv-2102.02608».eight_le_kChromaticNumber_lemSubgraphTwoCounterexample`,
  `Papers.«arxiv-2102.02608».lemSubgraphTwo_counterexample`: `14`-vertex non-uniform hypergraph
  with $q_3(G) = 2$ and $\chi_3(G) \ge 8 > 7 = \chi_3(G_{2,3})$.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{def:Hqk}` (`isBalancedVec`, `extremalHypergraph`),
  `\label{lem:subgraph_new}` (`erasureMinAlphabet_extremalHypergraph_le`,
  `kChromaticNumber_le_extremalHypergraph`, `lemSubgraphTwoCounterexample`,
  `erasureMinAlphabet_lemSubgraphTwoCounterexample`,
  `eight_le_kChromaticNumber_lemSubgraphTwoCounterexample`, `lemSubgraphTwo_counterexample`),
  `\label{prop:chi}` (`le_strongChromaticNumber_extremalHypergraph`,
  `strongChromaticNumber_extremalHypergraph_le`,
  `extremalHypergraph_strongChromaticNumber_bounds`, `le_kChromaticNumber_extremalHypergraph`,
  `kChromaticNumber_extremalHypergraph_le`, `extremalHypergraph_kChromaticNumber_bounds`,
  `kChromaticNumber_extremalHypergraph_two_three`),
  `\label{prop:GL_new}` (`normalizedLinearHypergraph`,
  `linearErasureMinAlphabet_normalizedLinearHypergraph_le`,
  `le_kChromaticNumber_normalizedLinearHypergraph`,
  `exists_isUniform_linearErasureMinAlphabet_le_and_le_kChromaticNumber`).

## Formalization Notes

* In `\label{lem:subgraph_new}` (`CodedCooperative31.tex`, line 436, `arXiv:2102.02608v1`), Lemma
  1(2) states $\chi_k(G) \le \chi_k(G_{q,k})$ for every hypergraph $G$ with $q_k(G) = q$ without
  explicitly assuming that $G$ is $k$-uniform. `kChromaticNumber_le_extremalHypergraph`
  formalizes the valid $k$-uniform statement (`hu : G.IsUniform k`), while
  `lemSubgraphTwo_counterexample` proves that without $k$-uniformity the inequality fails at
  `q = 2`, `k = 3` on the `14`-vertex non-uniform hypergraph `lemSubgraphTwoCounterexample`
  (`3`-edges and `4`-edges), which satisfies $q_3(G) = 2$ yet
  $\chi_3(G) \ge 8 > 7 = \chi_3(G_{2,3})$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph

section ExtremalHypergraphDef

/-- A vector `u : Fin (q ^ k) → Fin q` is **balanced** if every symbol `j : Fin q` occurs in
`u` exactly `q ^ (k - 1)` times. -/
def isBalancedVec (q k : ℕ) (u : Fin (q ^ k) → Fin q) : Prop :=
  ∀ j : Fin q, {i : Fin (q ^ k) | u i = j}.ncard = q ^ (k - 1)

theorem isBalancedVec_def (q k : ℕ) (u : Fin (q ^ k) → Fin q) :
    isBalancedVec q k u ↔ ∀ j : Fin q, {i : Fin (q ^ k) | u i = j}.ncard = q ^ (k - 1) := Iff.rfl

@[simp, grind =] theorem isBalancedVec_iff {q k : ℕ} {u : Fin (q ^ k) → Fin q} :
    isBalancedVec q k u ↔ ∀ j : Fin q, {i : Fin (q ^ k) | u i = j}.ncard = q ^ (k - 1) := Iff.rfl

private lemma ncard_fiber_eq_of_bijective_pi {ι α : Type*} [Fintype α] {q : ℕ}
    {f : ι → (α → Fin q)} (hf : Function.Bijective f) (a : α) (j : Fin q) :
    {i : ι | f i a = j}.ncard = q ^ (Fintype.card α - 1) := by
  classical
  let e1 : {i : ι | f i a = j} ≃ {g : α → Fin q | g a = j} :=
    Equiv.subtypeEquiv (Equiv.ofBijective f hf) fun _ ↦ Iff.rfl
  let e2 : {g : α → Fin q | g a = j} ≃ ({b : α // b ≠ a} → Fin q) :=
    { toFun := fun g b ↦ g.1 b.1
      invFun := fun h ↦ ⟨fun b ↦ if hb : b = a then j else h ⟨b, hb⟩, by simp⟩
      left_inv := fun g ↦ Subtype.ext (funext fun b ↦ by
        by_cases hb : b = a
        · subst hb; simp only [↓reduceDIte]; exact g.2.symm
        · simp [hb])
      right_inv := fun h ↦ funext fun b ↦ by simp [b.2] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr (e1.trans e2), Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The **extremal `k`-uniform hypergraph** $G_{q,k}$ on balanced vectors in
$(\mathrm{Fin}\,q)^{q^k}$, where $k$ vectors form an edge iff every $k$-tuple in
$(\mathrm{Fin}\,q)^k$ occurs as a coordinate column across $i \in \mathrm{Fin}(q^k)$. -/
def extremalHypergraph (q k : ℕ) : Hypergraph (Fin (q ^ k) → Fin q) where
  vertexSet := {u | isBalancedVec q k u}
  edgeSet := {e | e.ncard = k ∧ Function.Surjective (fun (i : Fin (q ^ k)) (u : e) ↦ u.1 i)}
  subset_vertexSet_of_mem_edgeSet' e he u hu := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 (u ⟨0, by simp⟩)
      · intro j; exact Fin.elim0 j
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hemp : e = ∅ := (Set.ncard_eq_zero (Set.toFinite e)).mp he.1
        subst hemp; exact False.elim hu
      · classical
        let f : Fin (q ^ k) → (e → Fin q) := fun i v ↦ v.1 i
        have hbij : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).mpr
          ⟨he.2, by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq e, he.1]⟩
        intro j
        have hfib := ncard_fiber_eq_of_bijective_pi hbij (⟨u, hu⟩ : e) j
        rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq e, he.1] at hfib

theorem extremalHypergraph_def (q k : ℕ) : extremalHypergraph q k =
    { vertexSet := {u | isBalancedVec q k u}
      edgeSet := {e | e.ncard = k ∧ Function.Surjective (fun (i : Fin (q ^ k)) (u : e) ↦ u.1 i)}
      subset_vertexSet_of_mem_edgeSet' :=
        (extremalHypergraph q k).subset_vertexSet_of_mem_edgeSet' } := rfl

@[simp] theorem extremalHypergraph_vertexSet (q k : ℕ) :
    V(extremalHypergraph q k) = {u | isBalancedVec q k u} := rfl

@[simp, grind =] theorem mem_extremalHypergraph_edgeSet {q k : ℕ}
    {e : Set (Fin (q ^ k) → Fin q)} :
    e ∈ E(extremalHypergraph q k) ↔
      e.ncard = k ∧ Function.Surjective (fun (i : Fin (q ^ k)) (u : e) ↦ u.1 i) := Iff.rfl

/-- `extremalHypergraph q k` is `k`-uniform for all `q, k : ℕ`. -/
theorem extremalHypergraph_isUniform (q k : ℕ) : (extremalHypergraph q k).IsUniform k :=
  fun _ he ↦ ⟨Set.toFinite _, he.1⟩

/-- `V(extremalHypergraph q k)` is finite for all `q, k : ℕ`. -/
theorem extremalHypergraph_vertexSet_finite (q k : ℕ) : V(extremalHypergraph q k).Finite :=
  Set.toFinite _

/-- When `2 ≤ q` and `1 ≤ k`, `V(extremalHypergraph q k)` is nonempty. -/
theorem extremalHypergraph_vertexSet_nonempty {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    V(extremalHypergraph q k).Nonempty := by
  have hq_pos : 0 < q := by omega
  let idx : Fin (q ^ k) ≃ (Fin k → Fin q) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i ↦ idx i ⟨0, hk⟩, fun j ↦ ?_⟩
  have hfib := ncard_fiber_eq_of_bijective_pi idx.bijective (⟨0, hk⟩ : Fin k) j
  rwa [Fintype.card_fin] at hfib

end ExtremalHypergraphDef

section Extremality

private lemma bijective_eval_of_mem_extremalHypergraph_edgeSet {q k : ℕ}
    {e : Set (Fin (q ^ k) → Fin q)} (he : e ∈ E(extremalHypergraph q k)) :
    Function.Bijective (fun (i : Fin (q ^ k)) (u : e) ↦ u.1 i) :=
  (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨he.2, by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq e, he.1]⟩

/-- Erasure alphabet upper bound for `extremalHypergraph q k`: for `2 ≤ q` and `1 ≤ k`,
$q_k(G_{q,k}) \le q$. -/
theorem erasureMinAlphabet_extremalHypergraph_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    erasureMinAlphabet (extremalHypergraph q k) k ≤ q := by
  have hk_pos : 0 < k := by omega
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let idx : (Fin k → Fin q) ≃ Fin (q ^ k) := Fintype.equivOfCardEq (by simp)
  let C : (Fin k → Fin q) → (V(extremalHypergraph q k) → Fin q) := fun m u ↦ u.1 (idx m)
  refine erasureMinAlphabet_le_natCast_iff.mpr ⟨q, le_rfl, hq, C, ?_⟩
  rw [isGoodErasureEncoder_iff_injective]
  intro e he m₁ m₂ hm
  dsimp only [C] at hm
  apply idx.injective ((bijective_eval_of_mem_extremalHypergraph_edgeSet he).1 (funext fun u ↦
    congrFun hm ⟨⟨u.1, (extremalHypergraph q k).mem_vertexSet_of_mem_edgeSet he u.2⟩, u.2⟩))

/-- Extremality of `extremalHypergraph q k` among `k`-uniform hypergraphs: for `2 ≤ q`, `1 ≤ k`,
and every finite `k`-uniform hypergraph `G` with $q_k(G) = q$, we have
$\chi_k(G) \le \chi_k(G_{q,k})$. -/
theorem kChromaticNumber_le_extremalHypergraph {V : Type*} {G : Hypergraph V} [Finite V(G)]
    {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hu : G.IsUniform k)
    (hq_eq : erasureMinAlphabet G k = q) :
    kChromaticNumber G k ≤ kChromaticNumber (extremalHypergraph q k) k := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q', hq'q, hq'2, C', hC'⟩ := erasureMinAlphabet_le_natCast_iff.mp hq_eq.le
  have : Nontrivial (Fin q') := Fin.nontrivial_iff_two_le.mpr hq'2
  have hqq' : q ≤ q' := by
    have hle' := (erasureMinAlphabet_le_card_of_isGoodErasureEncoder hC').trans_eq
      (by rw [Fintype.card_fin])
    rw [hq_eq, Nat.cast_le] at hle'; exact hle'
  obtain rfl : q = q' := Nat.le_antisymm hqq' hq'q
  let idx : (Fin k → Fin q) ≃ Fin (q ^ k) := Fintype.equivOfCardEq (by simp)
  let col : V(G) → (Fin (q ^ k) → Fin q) := fun v i ↦ C' (idx.symm i) v
  have hS_card : ∀ e ∈ E(G), ({v : V(G) | (v : V) ∈ e}).ncard = k := by
    intro e he
    have himg : Subtype.val '' {v : V(G) | (v : V) ∈ e} = e := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨_, _, hxe, hax⟩ ↦ hax ▸ hxe,
        fun hx ↦ ⟨x, G.mem_vertexSet_of_mem_edgeSet he hx, hx, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, hu.ncard_eq he]
  have hbij_edge : ∀ e ∈ E(G),
      Function.Bijective (fun (m : Fin k → Fin q) (v : {x : V(G) // (x : V) ∈ e}) ↦ C' m v.1) := by
    intro e he
    refine (Nat.bijective_iff_injective_and_card _).mpr
      ⟨(isGoodErasureEncoder_iff_injective G k C').mp hC' e he, ?_⟩
    simp only [Nat.card_fun, Nat.card_fin]
    change q ^ k = q ^ ({v : V(G) | (v : V) ∈ e}).ncard
    rw [hS_card e he]
  have hcol_injOn : ∀ e ∈ E(G), Set.InjOn col {v : V(G) | (v : V) ∈ e} := by
    intro e he v₁ hv₁ v₂ hv₂ hcol_eq
    by_contra hne
    let j₀ : Fin q := ⟨0, by omega⟩
    let j₁ : Fin q := ⟨1, by omega⟩
    obtain ⟨m, hm⟩ := (hbij_edge e he).2
      (fun v : {x : V(G) // (x : V) ∈ e} ↦ if v.1 = v₁ then j₀ else j₁)
    have h1 : col v₁ (idx m) = j₀ := by simpa [col] using congrFun hm ⟨v₁, hv₁⟩
    have h2 : col v₂ (idx m) = j₁ := by
      have hv21 : v₂ ≠ v₁ := Ne.symm hne
      simpa [col, hv21] using congrFun hm ⟨v₂, hv₂⟩
    have h12 : col v₁ (idx m) = col v₂ (idx m) := congrFun hcol_eq (idx m)
    rw [h1, h2] at h12
    exact absurd (congrArg Fin.val h12) (by dsimp [j₀, j₁]; omega)
  have hcol_edge : ∀ e ∈ E(G),
      (col '' {v : V(G) | (v : V) ∈ e}) ∈ E(extremalHypergraph q k) := by
    intro e he
    refine ⟨by rw [(hcol_injOn e he).ncard_image, hS_card e he], fun ψ ↦ ?_⟩
    obtain ⟨m, hm⟩ := (hbij_edge e he).2
      (fun v : {x : V(G) // (x : V) ∈ e} ↦ ψ ⟨col v.1, Set.mem_image_of_mem col v.2⟩)
    refine ⟨idx m, funext fun u ↦ ?_⟩
    obtain ⟨v, hv, hvu⟩ := u.2
    have hu_eq : (⟨col v, Set.mem_image_of_mem col hv⟩ :
        ↑(col '' {v : V(G) | (v : V) ∈ e})) = u := Subtype.ext hvu
    simpa [col, ← hvu, hu_eq] using congrFun hm ⟨v, hv⟩
  obtain ⟨u₀, hu₀⟩ := extremalHypergraph_vertexSet_nonempty hq hk
  let f : V(G) → V(extremalHypergraph q k) := fun v ↦
    if hv : col v ∈ V(extremalHypergraph q k) then ⟨col v, hv⟩ else ⟨u₀, hu₀⟩
  have hf_eq : ∀ {e : Set V}, e ∈ E(G) → ∀ {v : V(G)}, (v : V) ∈ e → (f v).1 = col v := by
    intro e he v hv
    have hmem : col v ∈ V(extremalHypergraph q k) :=
      (extremalHypergraph q k).mem_vertexSet_of_mem_edgeSet (hcol_edge e he)
        (Set.mem_image_of_mem col hv)
    dsimp only [f]; split_ifs; rfl
  let _ : Finite V(extremalHypergraph q k) := extremalHypergraph_vertexSet_finite q k
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform q k),
    ← natCast_strongChromaticNumber]
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (extremalHypergraph q k)
  refine kChromaticNumber_le_natCast_iff.mpr
    ⟨g ∘ f, (isKColoring_iff_isStrongColoring_of_isUniform hu).mpr fun e he v₁ hv₁ v₂ hv₂ hgf ↦ ?_⟩
  have hmem₁ : (f v₁).1 ∈ col '' {v : V(G) | (v : V) ∈ e} :=
    hf_eq he hv₁ ▸ Set.mem_image_of_mem col hv₁
  have hmem₂ : (f v₂).1 ∈ col '' {v : V(G) | (v : V) ∈ e} :=
    hf_eq he hv₂ ▸ Set.mem_image_of_mem col hv₂
  have hf_eq12 : f v₁ = f v₂ :=
    hg (col '' {v : V(G) | (v : V) ∈ e}) (hcol_edge e he) hmem₁ hmem₂ hgf
  exact hcol_injOn e he hv₁ hv₂
    ((hf_eq he hv₁).symm.trans ((congrArg Subtype.val hf_eq12).trans (hf_eq he hv₂)))

/-- Joint-hypothesis non-vacuity witness for `kChromaticNumber_le_extremalHypergraph`: the
complete `2`-uniform hypergraph $\kappa_{3,2}$ satisfies `IsUniform 2` and $q_2(\kappa_{3,2}) = 2$,
yielding $\chi_2(\kappa_{3,2}) \le \chi_2(G_{2,2})$. -/
theorem kChromaticNumber_completeUniformFin_three_two_le_extremalHypergraph :
    (completeUniformFin 3 2).IsUniform 2 ∧
      erasureMinAlphabet (completeUniformFin 3 2) 2 = 2 ∧
      kChromaticNumber (completeUniformFin 3 2) 2 ≤
        kChromaticNumber (extremalHypergraph 2 2) 2 := by
  have hu : (completeUniformFin 3 2).IsUniform 2 := completeUniformFin_isUniform 3 2
  have hq : erasureMinAlphabet (completeUniformFin 3 2) 2 = 2 := by
    refine le_antisymm ?_ (two_le_erasureMinAlphabet _ 2)
    have hle := (erasureMinAlphabet_le_linearErasureMinAlphabet (completeUniformFin 3 2) 2).trans
      (linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow 3 2)
    simpa using hle
  exact ⟨hu, hq, kChromaticNumber_le_extremalHypergraph le_rfl (by decide) hu hq⟩

end Extremality

section PrimePowerBounds

/-- A coefficient vector `c : Fin k → F` is **normalized** if its first nonzero entry equals `1`. -/
def IsNormalizedCoeff {k : ℕ} {F : Type*} [Zero F] [One F] (c : Fin k → F) : Prop :=
  ∃ i : Fin k, c i = 1 ∧ ∀ j < i, c j = 0

private lemma isNormalizedCoeff_unique_pivot {k : ℕ} {F : Type*} [Field F] {c : Fin k → F}
    {i₁ i₂ : Fin k} (h₁ : c i₁ = 1 ∧ ∀ j < i₁, c j = 0)
    (h₂ : c i₂ = 1 ∧ ∀ j < i₂, c j = 0) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h0 := h₂.2 i₁ hlt; rw [h₁.1] at h0; exact absurd h0 one_ne_zero
  · rfl
  · have h0 := h₁.2 i₂ hgt; rw [h₂.1] at h0; exact absurd h0 one_ne_zero

private lemma isNormalizedCoeff_piSingle {k : ℕ} {F : Type*} [Field F] (r : Fin k) :
    IsNormalizedCoeff (Pi.single r (1 : F)) :=
  ⟨r, Pi.single_eq_same r 1, fun _ hj ↦ Pi.single_eq_of_ne (ne_of_lt hj) 1⟩

private lemma linearIndependent_pair_of_isNormalizedCoeff {k : ℕ} {F : Type*} [Field F]
    {c₁ c₂ : Fin k → F} (h₁ : IsNormalizedCoeff c₁) (h₂ : IsNormalizedCoeff c₂)
    (hne : c₁ ≠ c₂) : LinearIndependent F ![c₁, c₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  obtain ⟨i₁, hi₁_one, hi₁_lt⟩ := h₁; obtain ⟨i₂, hi₂_one, hi₂_lt⟩ := h₂
  have h01 : g 0 = 0 ∧ g 1 = 0 := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have ev1 : g 0 * c₁ i₁ + g 1 * c₂ i₁ = 0 := congrFun hg i₁
      rw [hi₁_one, hi₂_lt i₁ hlt, mul_one, mul_zero, add_zero] at ev1
      have ev2 : g 0 * c₁ i₂ + g 1 * c₂ i₂ = 0 := congrFun hg i₂
      rw [ev1, hi₂_one, zero_mul, mul_one, zero_add] at ev2; exact ⟨ev1, ev2⟩
    · subst heq
      have ev1 : g 0 * c₁ i₁ + g 1 * c₂ i₁ = 0 := congrFun hg i₁
      rw [hi₁_one, hi₂_one, mul_one, mul_one] at ev1
      have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right ev1
      have hg0 : g 0 = 0 := by
        by_contra hne0; apply hne; ext r
        have evr : g 0 * c₁ r + g 1 * c₂ r = 0 := congrFun hg r
        rw [hg1, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at evr
        exact mul_left_cancel₀ hne0 evr
      exact ⟨hg0, by rw [hg1, hg0, neg_zero]⟩
    · have ev2 : g 0 * c₁ i₂ + g 1 * c₂ i₂ = 0 := congrFun hg i₂
      rw [hi₂_one, hi₁_lt i₂ hgt, mul_one, mul_zero, zero_add] at ev2
      have ev1 : g 0 * c₁ i₁ + g 1 * c₂ i₁ = 0 := congrFun hg i₁
      rw [ev2, hi₁_one, zero_mul, mul_one, add_zero] at ev1; exact ⟨ev1, ev2⟩
  intro i; fin_cases i <;> [exact h01.1; exact h01.2]

private lemma sum_pow_mul_sub_one (q k : ℕ) (hq : 2 ≤ q) :
    (∑ i : Fin k, q ^ (k - 1 - i.1)) * (q - 1) = q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0 : k + 1 - 1 - 0 = k := by omega
    have hsucc : ∀ i : Fin k, k + 1 - 1 - (i.1 + 1) = k - 1 - i.1 := fun _ ↦ by omega
    simp only [Fin.val_zero, h0, Fin.val_succ, hsucc]; rw [add_mul, ih]
    have hpow1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hpow2 : q ^ k ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hmul : q ^ k * (q - 1) = q ^ (k + 1) - q ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    omega

private lemma sigma_eq_of_fst_eq {k : ℕ} {F : Type*} {i i₀ : Fin k}
    {f : Fin (k - 1 - i.1) → F} {tail : Fin (k - 1 - i₀.1) → F}
    (h : i = i₀) (hf : ∀ r : Fin (k - 1 - i.1), f r = tail ⟨r.1, by omega⟩) :
    (⟨i, f⟩ : Σ j : Fin k, (Fin (k - 1 - j.1) → F)) = ⟨i₀, tail⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (funext fun r ↦ hf r))

private lemma card_normalizedCoeff {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [Fintype {c : Fin k → F // IsNormalizedCoeff c}] :
    Fintype.card {c : Fin k → F // IsNormalizedCoeff c} =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  classical
  let eNorm : {c : Fin k → F // IsNormalizedCoeff c} ≃
      Σ i : Fin k, (Fin (k - 1 - i.1) → F) :=
    { toFun := fun c ↦
        ⟨Classical.choose c.2, fun r ↦ c.1 ⟨(Classical.choose c.2).1 + 1 + r.1, by omega⟩⟩
      invFun := fun p ↦
        ⟨fun j ↦ if hlt : j.1 < p.1.1 then 0 else if heq : j.1 = p.1.1 then 1
          else p.2 ⟨j.1 - (p.1.1 + 1), by omega⟩,
          ⟨p.1, by simp, fun j hj ↦ by dsimp only; split_ifs <;> first | rfl | omega⟩⟩
      left_inv := fun c ↦ by
        set i := Classical.choose c.2; have hi := Classical.choose_spec c.2
        ext j; dsimp only
        split_ifs with hlt heq
        · exact (hi.2 j hlt).symm
        · have hji : j = i := Fin.ext heq; subst hji; exact hi.1.symm
        · exact congrArg c.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨i₀, tail⟩ ↦ by
        let c' : {c : Fin k → F // IsNormalizedCoeff c} :=
          ⟨fun j ↦ if hlt : j.1 < i₀.1 then 0 else if heq : j.1 = i₀.1 then 1
            else tail ⟨j.1 - (i₀.1 + 1), by omega⟩,
            ⟨i₀, by simp, fun j hj ↦ by dsimp only; split_ifs <;> first | rfl | omega⟩⟩
        have hi_eq : Classical.choose c'.2 = i₀ :=
          isNormalizedCoeff_unique_pivot (Classical.choose_spec c'.2)
            ⟨by simp [c'], fun j hj ↦ by dsimp [c']; split_ifs <;> first | rfl | omega⟩
        refine sigma_eq_of_fst_eq hi_eq fun r ↦ ?_
        dsimp only [c']; split_ifs with h1 h2
        · omega
        · omega
        · have hval : (Classical.choose c'.2).1 = i₀.1 := congrArg Fin.val hi_eq
          exact congrArg tail (Fin.ext (by dsimp only; omega)) }
  rw [Fintype.card_congr eNorm, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Nat.eq_div_of_mul_eq_left (by omega) (sum_pow_mul_sub_one (Fintype.card F) k hq2)

/-- Coordinate evaluation vector in `Fin (q ^ k) → Fin q` associated with a coefficient vector
`c : Fin k → F` under bijections `eF : F ≃ Fin q` and `eDom : Fin (q ^ k) ≃ (Fin k → F)`. -/
def coeffVec {q k : ℕ} {F : Type*} [Semiring F] (eF : F ≃ Fin q)
    (eDom : Fin (q ^ k) ≃ (Fin k → F)) (c : Fin k → F) : Fin (q ^ k) → Fin q :=
  fun idx ↦ eF (∑ r : Fin k, c r * eDom idx r)

private lemma coeffVec_injective {q k : ℕ} {F : Type*} [Semiring F] (eF : F ≃ Fin q)
    (eDom : Fin (q ^ k) ≃ (Fin k → F)) : Function.Injective (coeffVec eF eDom) := by
  intro c₁ c₂ h; ext r
  have hr₁ : coeffVec eF eDom c₁ (eDom.symm (Pi.single r 1)) = eF (c₁ r) := by
    simp [coeffVec, Pi.single_apply]
  have hr₂ : coeffVec eF eDom c₂ (eDom.symm (Pi.single r 1)) = eF (c₂ r) := by
    simp [coeffVec, Pi.single_apply]
  exact eF.injective (hr₁.symm.trans ((congrFun h _).trans hr₂))

private lemma isBalancedVec_coeffVec_of_ne_zero {q k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcardF : Fintype.card F = q) (eF : F ≃ Fin q) (eDom : Fin (q ^ k) ≃ (Fin k → F))
    {c : Fin k → F} (hc : ∃ i₀ : Fin k, c i₀ ≠ 0) :
    isBalancedVec q k (coeffVec eF eDom c) := by
  classical
  obtain ⟨i₀, hci₀⟩ := hc; intro j
  let a : F := eF.symm j
  let e1 : {idx : Fin (q ^ k) | coeffVec eF eDom c idx = j} ≃
      {x : Fin k → F | ∑ r : Fin k, c r * x r = a} :=
    Equiv.subtypeEquiv eDom fun idx ↦ by
      simp only [Set.mem_ofPred_eq, coeffVec, a, ← Equiv.eq_symm_apply]
  let e2 : {x : Fin k → F | ∑ r : Fin k, c r * x r = a} ≃ ({r : Fin k // r ≠ i₀} → F) :=
    { toFun := fun x r ↦ x.1 r.1
      invFun := fun y ↦
        ⟨fun r ↦ if hr : r = i₀ then
            (c i₀)⁻¹ * (a - ∑ s : {s : Fin k // s ≠ i₀}, c s.1 * y s)
          else y ⟨r, hr⟩, by
          change ∑ r : Fin k, c r * (if hr : r = i₀ then
            (c i₀)⁻¹ * (a - ∑ s : {s : Fin k // s ≠ i₀}, c s.1 * y s)
          else y ⟨r, hr⟩) = a
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte, mul_inv_cancel_left₀ hci₀]
          have hsub : ∑ r ∈ Finset.univ.erase i₀,
              c r * (if hr : r = i₀ then
                (c i₀)⁻¹ * (a - ∑ s : {s : Fin k // s ≠ i₀}, c s.1 * y s)
              else y ⟨r, hr⟩) = ∑ s : {s : Fin k // s ≠ i₀}, c s.1 * y s := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
            refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun r : Fin k ↦ by simp)
              _ _ fun s ↦ ?_).symm
            split_ifs with hr
            · exact absurd hr s.2
            · rfl
          rw [hsub, sub_add_cancel]⟩
      left_inv := fun x ↦ Subtype.ext (funext fun r ↦ by
        by_cases hr : r = i₀
        · subst hr; dsimp only; simp only [↓reduceDIte]
          have hsum : ∑ r : Fin k, c r * x.1 r = a := x.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hsum
          have herase : ∑ s ∈ Finset.univ.erase r, c s * x.1 s =
              ∑ s : {s : Fin k // s ≠ r}, c s.1 * x.1 s.1 := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase r)]
            exact ((Equiv.subtypeEquivRight fun s : Fin k ↦ by simp).sum_comp
              fun s : ↑(Finset.univ.erase r) ↦ c s.1 * x.1 s.1).symm
          rw [herase] at hsum
          rw [(eq_sub_of_add_eq hsum).symm, inv_mul_cancel_left₀ hci₀]
        · dsimp only; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hr])
      right_inv := fun y ↦ funext fun s ↦ by
        dsimp only; split_ifs with hr
        · exact absurd hr s.2
        · rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr (e1.trans e2), Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardF,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private lemma exists_normalized_basis_with_pair {k : ℕ} (hk : 2 ≤ k) {F : Type*} [Field F]
    {c₁ c₂ : Fin k → F} (h₁ : IsNormalizedCoeff c₁) (h₂ : IsNormalizedCoeff c₂)
    (hne : c₁ ≠ c₂) :
    ∃ w : Fin k → Fin k → F,
      w ⟨0, by omega⟩ = c₁ ∧ w ⟨1, by omega⟩ = c₂ ∧
      (∀ j : Fin k, IsNormalizedCoeff (w j)) ∧
      Function.Bijective (fun (x : Fin k → F) (j : Fin k) ↦ ∑ r : Fin k, w j r * x r) := by
  classical
  let s : Set (Fin k → F) := {c₁, c₂}
  let t : Set (Fin k → F) := s ∪ Set.range (fun r : Fin k ↦ Pi.single r (1 : F))
  have hs_lin : LinearIndepOn F id s := by
    have hpair := linearIndependent_pair_of_isNormalizedCoeff h₁ h₂ hne
    rw [linearIndepOn_iff]; intro l hl hsum
    have hmem : ∀ x ∈ l.support, x = c₁ ∨ x = c₂ := fun x hx ↦ by
      simpa [s] using hl (Finset.mem_coe.mpr hx)
    have h0 : l c₁ = 0 ∧ l c₂ = 0 := by
      have hcomb : l c₁ • c₁ + l c₂ • c₂ = 0 := by
        rw [← hsum, Finsupp.linearCombination_apply]
        have hsupp : l.support ⊆ ({c₁, c₂} : Finset (Fin k → F)) := fun x hx ↦ by
          rcases hmem x hx with rfl | rfl <;> simp
        rw [Finsupp.sum_of_support_subset l hsupp _ (fun _ _ ↦ by simp), Finset.sum_pair hne]
        simp
      have hvec := Fintype.linearIndependent_iff.mp hpair ![l c₁, l c₂]
        (by simpa [Fin.sum_univ_two] using hcomb)
      exact ⟨by simpa using hvec 0, by simpa using hvec 1⟩
    ext x; by_cases hx : x ∈ l.support
    · rcases hmem x hx with rfl | rfl <;> [exact h0.1; exact h0.2]
    · exact Finsupp.notMem_support_iff.mp hx
  have hst : s ⊆ t := Set.subset_union_left
  let B := hs_lin.extend hst
  have hB_span : ⊤ ≤ Submodule.span F (Set.range ((↑) : B → (Fin k → F))) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_lin.span_extend_eq_span hst]
    refine top_le_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)
    rw [← (Pi.basisFun F (Fin k)).sum_repr x]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨r, by simp [Pi.basisFun_apply]⟩))
  let b : Module.Basis B F (Fin k → F) := Module.Basis.mk (hs_lin.linearIndepOn_extend hst) hB_span
  have hcardB : Fintype.card B = k := by
    have hfr := Module.finrank_eq_card_basis b; rw [Module.finrank_fin_fun] at hfr; exact hfr.symm
  let eB0 : Fin k ≃ B := Fintype.equivOfCardEq (by simp [hcardB])
  let b₁ : B := ⟨c₁, hs_lin.subset_extend hst (by simp [s])⟩
  let b₂ : B := ⟨c₂, hs_lin.subset_extend hst (by simp [s])⟩
  have hb12 : b₁ ≠ b₂ := fun h ↦ hne (congrArg Subtype.val h)
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let eB1 : Fin k ≃ B := eB0.trans (Equiv.swap (eB0 i0) b₁)
  have heB1_0 : eB1 i0 = b₁ := by simp [eB1]
  have heB1_1_ne : eB1 i1 ≠ b₁ := fun h ↦ hi01 (eB1.injective (heB1_0.trans h.symm))
  let eB : Fin k ≃ B := eB1.trans (Equiv.swap (eB1 i1) b₂)
  have heB_0 : eB i0 = b₁ := by
    dsimp [eB]; rw [heB1_0, Equiv.swap_apply_of_ne_of_ne heB1_1_ne.symm hb12]
  have heB_1 : eB i1 = b₂ := by simp [eB]
  let w : Fin k → Fin k → F := fun j ↦ (eB j).1
  refine ⟨w, congrArg Subtype.val heB_0, congrArg Subtype.val heB_1, fun j ↦ ?_, ?_⟩
  · have hjB : w j ∈ t := hs_lin.extend_subset hst (eB j).2
    rcases hjB with (h | h) | ⟨r, hr⟩
    · rw [h]; exact h₁
    · rw [h]; exact h₂
    · rw [← hr]; exact isNormalizedCoeff_piSingle r
  · let M : (Fin k → F) →ₗ[F] (Fin k → F) :=
      { toFun := fun x j ↦ ∑ r : Fin k, w j r * x r
        map_add' := fun x y ↦ funext fun j ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ funext fun j ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring }
    change Function.Bijective M
    have hinjM : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
      ext r
      have hr_span : Pi.single r (1 : F) ∈ Submodule.span F (Set.range w) := by
        have : Set.range w = Set.range ((↑) : B → (Fin k → F)) := by
          ext u; exact ⟨fun ⟨j, hj⟩ ↦ ⟨eB j, hj⟩, fun ⟨uB, huB⟩ ↦ ⟨eB.symm uB, by simp [w, huB]⟩⟩
        rw [this]; exact hB_span trivial
      have horth : ∀ u ∈ Submodule.span F (Set.range w), ∑ idx : Fin k, u idx * x idx = 0 := by
        intro u hu; induction hu using Submodule.span_induction with
        | mem u hu => obtain ⟨j, rfl⟩ := hu; exact congrFun hx j
        | zero => simp
        | add u v _ _ ihu ihv => simp [add_mul, Finset.sum_add_distrib, ihu, ihv]
        | smul a u _ ihu =>
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ihu, mul_zero]
      have hsingle := horth (Pi.single r 1) hr_span
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hsingle
      exact hsingle
    exact ⟨hinjM, LinearMap.injective_iff_surjective.mp hinjM⟩

/-- The subset of `Fin (q ^ k) → Fin q` representing normalized linear functionals
$\mathbb{F}_q^k \to \mathbb{F}_q$ when `q` is a prime power (and empty otherwise). -/
def normalizedLinearVertices (q k : ℕ) : Set (Fin (q ^ k) → Fin q) :=
  if hq : IsPrimePow q then
    let p := ((isPrimePow_nat_iff q).mp hq).choose
    let hm := ((isPrimePow_nat_iff q).mp hq).choose_spec
    let m := hm.choose
    have hp : p.Prime := hm.choose_spec.1
    have hm1 : 1 ≤ m := hm.choose_spec.2.1
    have hpm : p ^ m = q := hm.choose_spec.2.2
    have : Fact p.Prime := ⟨hp⟩
    let F := GaloisField p m
    let _ : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = q := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p m (by omega), hpm]
    let eF : F ≃ Fin q := Fintype.equivOfCardEq (by simp [hcardF])
    let eDom : Fin (q ^ k) ≃ (Fin k → F) := Fintype.equivOfCardEq (by simp [hcardF])
    Set.range (fun c : {c : Fin k → F // IsNormalizedCoeff c} ↦ coeffVec eF eDom c.1)
  else ∅

private lemma exists_normalizedLinear_package {q k : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (eF : F ≃ Fin q)
      (eDom : Fin (q ^ k) ≃ (Fin k → F)),
      Fintype.card F = q ∧
      normalizedLinearVertices q k =
        Set.range (fun c : {c : Fin k → F // IsNormalizedCoeff c} ↦ coeffVec eF eDom c.1) ∧
      Nat.card {c : Fin k → F // IsNormalizedCoeff c} = (q ^ k - 1) / (q - 1) ∧
      (∀ c : {c : Fin k → F // IsNormalizedCoeff c}, isBalancedVec q k (coeffVec eF eDom c.1)) ∧
      (2 ≤ k → ∀ c₁ c₂ : {c : Fin k → F // IsNormalizedCoeff c}, c₁ ≠ c₂ →
        ∃ e ∈ E(extremalHypergraph q k),
          e ⊆ normalizedLinearVertices q k ∧
          coeffVec eF eDom c₁.1 ∈ e ∧ coeffVec eF eDom c₂.1 ∈ e) := by
  let p := ((isPrimePow_nat_iff q).mp hq).choose
  let hm := ((isPrimePow_nat_iff q).mp hq).choose_spec
  let m := hm.choose
  have hp : p.Prime := hm.choose_spec.1
  have hm1 : 1 ≤ m := hm.choose_spec.2.1
  have hpm : p ^ m = q := hm.choose_spec.2.2
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype {c : Fin k → F // IsNormalizedCoeff c} := Fintype.ofFinite _
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m (by omega), hpm]
  let eF : F ≃ Fin q := Fintype.equivOfCardEq (by simp [hcardF])
  let eDom : Fin (q ^ k) ≃ (Fin k → F) := Fintype.equivOfCardEq (by simp [hcardF])
  have hverts : normalizedLinearVertices q k =
      Set.range (fun c : {c : Fin k → F // IsNormalizedCoeff c} ↦ coeffVec eF eDom c.1) := by
    dsimp only [normalizedLinearVertices]; split_ifs; rfl
  refine ⟨GaloisField p m, inferInstance, inferInstance, eF, eDom, hcardF, hverts, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, card_normalizedCoeff, hcardF]
  · intro c; obtain ⟨i₀, hi₀, _⟩ := c.2
    exact isBalancedVec_coeffVec_of_ne_zero hcardF eF eDom ⟨i₀, by rw [hi₀]; exact one_ne_zero⟩
  · intro hk2 c₁ c₂ hc12
    obtain ⟨w, hw0, hw1, hw_norm, hM_bij⟩ :=
      exists_normalized_basis_with_pair hk2 c₁.2 c₂.2 fun h ↦ hc12 (Subtype.ext h)
    let e : Set (Fin (q ^ k) → Fin q) := Set.range (fun j : Fin k ↦ coeffVec eF eDom (w j))
    have hinj_w : Function.Injective (fun j : Fin k ↦ coeffVec eF eDom (w j)) := by
      intro j₁ j₂ hjj; dsimp only at hjj; by_contra hj_ne
      obtain ⟨x, hx⟩ := hM_bij.2 (Pi.single j₁ 1)
      have h1 : coeffVec eF eDom (w j₁) (eDom.symm x) = eF 1 := by
        have hxj₁ : ∑ r : Fin k, w j₁ r * x r = 1 := by simpa [Pi.single_apply] using congrFun hx j₁
        simp [coeffVec, hxj₁]
      have h2 : coeffVec eF eDom (w j₂) (eDom.symm x) = eF 0 := by
        have hxj₂ : ∑ r : Fin k, w j₂ r * x r = 0 := by
          simpa [Pi.single_apply, Ne.symm hj_ne] using congrFun hx j₂
        simp [coeffVec, hxj₂]
      rw [congrFun hjj (eDom.symm x), h2] at h1; exact zero_ne_one (eF.injective h1)
    have he_sub : e ⊆ normalizedLinearVertices q k := by
      rw [hverts]; rintro _ ⟨j, rfl⟩; exact ⟨⟨w j, hw_norm j⟩, rfl⟩
    have he_surj : Function.Surjective (fun (i : Fin (q ^ k)) (u : e) ↦ u.1 i) := by
      intro ψ
      let y : Fin k → F := fun j ↦ eF.symm (ψ ⟨coeffVec eF eDom (w j), ⟨j, rfl⟩⟩)
      obtain ⟨x, hx⟩ := hM_bij.2 y
      refine ⟨eDom.symm x, funext fun u ↦ ?_⟩
      obtain ⟨j, hj⟩ := u.2
      have hu_eq : (⟨coeffVec eF eDom (w j), ⟨j, rfl⟩⟩ : e) = u := Subtype.ext hj
      dsimp only; rw [← hu_eq]; simp [coeffVec, congrFun hx j, y]
    exact ⟨e, ⟨by rw [Set.ncard_range_of_injective hinj_w, Nat.card_fin], he_surj⟩, he_sub,
      ⟨⟨0, by omega⟩, by dsimp only; rw [hw0]⟩, ⟨⟨1, by omega⟩, by dsimp only; rw [hw1]⟩⟩

/-- Strong chromatic lower bound on `extremalHypergraph q k`: for every prime power `q` and
`2 ≤ k`, $\frac{q^k - 1}{q - 1} \le \chi(G_{q,k})$. -/
theorem le_strongChromaticNumber_extremalHypergraph {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    (q ^ k - 1) / (q - 1) ≤ strongChromaticNumber (extremalHypergraph q k) := by
  obtain ⟨F, _, _, eF, eDom, _, _, hcard_norm, hbal, hedge⟩ :=
    exists_normalizedLinear_package (k := k) hq
  let _ : Finite V(extremalHypergraph q k) := extremalHypergraph_vertexSet_finite q k
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (extremalHypergraph q k)
  let φ : {c : Fin k → F // IsNormalizedCoeff c} →
      Fin (strongChromaticNumber (extremalHypergraph q k)) :=
    fun c ↦ g ⟨coeffVec eF eDom c.1, hbal c⟩
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hφ; by_contra hne
    obtain ⟨e, he, _, hc₁, hc₂⟩ := hedge hk c₁ c₂ hne
    have hv_eq : (⟨coeffVec eF eDom c₁.1, hbal c₁⟩ : V(extremalHypergraph q k)) =
        ⟨coeffVec eF eDom c₂.1, hbal c₂⟩ := hg e he hc₁ hc₂ hφ
    exact hne (Subtype.ext (coeffVec_injective eF eDom (congrArg Subtype.val hv_eq)))
  rw [← hcard_norm]; simpa using Nat.card_le_card_of_injective φ hinj

/-- Strong chromatic upper bound on `extremalHypergraph q k`: for every prime power `q` and
`2 ≤ k`, $\chi(G_{q,k}) \le \binom{q^{k-1}+1}{q^{k-2}+1}$. -/
theorem strongChromaticNumber_extremalHypergraph_le {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    strongChromaticNumber (extremalHypergraph q k) ≤
      (q ^ (k - 1) + 1).choose (q ^ (k - 2) + 1) := by
  classical
  let _ : Finite V(extremalHypergraph q k) := extremalHypergraph_vertexSet_finite q k
  have hq2 : 2 ≤ q := hq.two_le
  let N := q ^ (k - 1) + 1; let r := q ^ (k - 2) + 1
  have hN_le : N ≤ q ^ k := by
    dsimp only [N]
    have h1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q (by omega)
    have hmul : q ^ k = q ^ (k - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    nlinarith
  let ι : Fin N → Fin (q ^ k) := Fin.castLE hN_le
  let Colors := (Finset.univ : Finset (Fin N)).powersetCard r
  let eCol : Colors ≃ Fin (N.choose r) := Fintype.equivOfCardEq (by simp [Colors])
  have hex_S : ∀ u : V(extremalHypergraph q k),
      ∃ S : Colors, ∃ j : Fin q, ∀ i ∈ S.1, u.1 (ι i) = j := by
    intro u
    have hex_j : ∃ j : Fin q, r ≤ (Finset.univ.filter fun i : Fin N ↦ u.1 (ι i) = j).card := by
      by_contra hnot; push Not at hnot
      have hsum := Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin N ↦ u.1 (ι i)) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_fin] at hsum
      have hle : ∑ j : Fin q, (Finset.univ.filter fun i : Fin N ↦ u.1 (ι i) = j).card ≤
          ∑ _ : Fin q, q ^ (k - 2) :=
        Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hnot j)
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
      have hpow : q * q ^ (k - 2) = q ^ (k - 1) := by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k - 1)]
        have hsub : k - 1 - 1 = k - 2 := by omega
        rw [hsub, pow_succ']
      omega
    obtain ⟨j, hj⟩ := hex_j
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hj
    exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩, j,
      fun i hi ↦ (Finset.mem_filter.mp (hS_sub hi)).2⟩
  let c₀ : V(extremalHypergraph q k) → Colors := fun u ↦ Classical.choose (hex_S u)
  refine (strongChromaticNumber_le_iff _).mpr ⟨fun u ↦ eCol (c₀ u), fun e he u hu v hv hguv ↦ ?_⟩
  by_contra huv
  have hc_eq : c₀ u = c₀ v := eCol.injective hguv
  set S : Finset (Fin N) := (c₀ u).1
  have hS_card : S.card = r := (Finset.mem_powersetCard.mp (c₀ u).2).2
  obtain ⟨j₁, hj₁⟩ := Classical.choose_spec (hex_S u)
  obtain ⟨j₂, hj₂⟩ := Classical.choose_spec (hex_S v)
  have hj₂' : ∀ i ∈ S, v.1 (ι i) = j₂ := fun i hi ↦ by
    have hi' : i ∈ (c₀ v).1 := hc_eq ▸ hi; exact hj₂ i hi'
  let Φ : Fin (q ^ k) → (e → Fin q) := fun idx w ↦ w.1 idx
  let u' : e := ⟨u.1, hu⟩; let v' : e := ⟨v.1, hv⟩
  have huv' : u' ≠ v' := fun h ↦ huv (Subtype.ext (congrArg (Subtype.val : e → _) h))
  let Fset : Finset (e → Fin q) :=
    Finset.univ.filter fun ψ : e → Fin q ↦ ψ u' = j₁ ∧ ψ v' = j₂
  have hcard_le : r ≤ Fset.card := by
    have hsub : (S.image ι).image Φ ⊆ Fset := by
      intro ψ hψ
      rcases Finset.mem_image.mp hψ with ⟨idx, hidx, rfl⟩
      rcases Finset.mem_image.mp hidx with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁ i hi, hj₂' i hi⟩
    rw [← hS_card, ← Finset.card_image_of_injective _ (Fin.castLE_injective hN_le),
      ← Finset.card_image_of_injective _ (bijective_eval_of_mem_extremalHypergraph_edgeSet he).1]
    exact Finset.card_le_card hsub
  have hcard_e : Fintype.card e = k := by rw [Set.fintypeCard_eq_ncard, he.1]
  let eFset : Fset ≃ ({w : e // w ≠ u' ∧ w ≠ v'} → Fin q) :=
    { toFun := fun ψ w ↦ ψ.1 w.1
      invFun := fun h ↦
        ⟨fun w ↦ if hwu : w = u' then j₁ else if hwv : w = v' then j₂ else h ⟨w, hwu, hwv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [Ne.symm huv']⟩⟩
      left_inv := fun ψ ↦ Subtype.ext (funext fun w ↦ by
        have hψ := (Finset.mem_filter.mp ψ.2).2
        by_cases hwu : w = u'
        · subst hwu; simp [hψ.1]
        · by_cases hwv : w = v'
          · subst hwv; simp [hwu, hψ.2]
          · simp [hwu, hwv])
      right_inv := fun h ↦ funext fun w ↦ by simp [w.2.1, w.2.2] }
  have hFset_card : Fset.card = q ^ (k - 2) := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card.symm, Nat.card_congr eFset, Nat.card_fun,
      Nat.card_fin, Nat.card_eq_fintype_card]
    have hiff : ∀ w : e, w ≠ u' ∧ w ≠ v' ↔ w ∉ ({u', v'} : Finset e) := fun w ↦ by simp [not_or]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl,
      Fintype.card_coe, Finset.card_pair huv', hcard_e]
  omega

/-- Combined strong chromatic bounds on `extremalHypergraph q k`: for every prime power `q` and
`2 ≤ k`, $\frac{q^k - 1}{q - 1} \le \chi(G_{q,k}) \le \binom{q^{k-1}+1}{q^{k-2}+1}$. -/
theorem extremalHypergraph_strongChromaticNumber_bounds {q k : ℕ} (hq : IsPrimePow q)
    (hk : 2 ≤ k) :
    (q ^ k - 1) / (q - 1) ≤ strongChromaticNumber (extremalHypergraph q k) ∧
      strongChromaticNumber (extremalHypergraph q k) ≤
        (q ^ (k - 1) + 1).choose (q ^ (k - 2) + 1) :=
  ⟨le_strongChromaticNumber_extremalHypergraph hq hk,
    strongChromaticNumber_extremalHypergraph_le hq hk⟩

/-- Lower bound on the $k$-chromatic number of `extremalHypergraph q k`: for every prime power `q`
and `2 ≤ k`, $\frac{q^k - 1}{q - 1} \le \chi_k(G_{q,k})$. -/
theorem le_kChromaticNumber_extremalHypergraph {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    ((q ^ k - 1) / (q - 1) : ℕ∞) ≤ kChromaticNumber (extremalHypergraph q k) k := by
  let _ : Finite V(extremalHypergraph q k) := extremalHypergraph_vertexSet_finite q k
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform q k),
    ← natCast_strongChromaticNumber, Nat.cast_le]
  exact le_strongChromaticNumber_extremalHypergraph hq hk

/-- Upper bound on the $k$-chromatic number of `extremalHypergraph q k`: for every prime power `q`
and `2 ≤ k`, $\chi_k(G_{q,k}) \le \binom{q^{k-1}+1}{q^{k-2}+1}$. -/
theorem kChromaticNumber_extremalHypergraph_le {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    kChromaticNumber (extremalHypergraph q k) k ≤
      ((q ^ (k - 1) + 1).choose (q ^ (k - 2) + 1) : ℕ) := by
  let _ : Finite V(extremalHypergraph q k) := extremalHypergraph_vertexSet_finite q k
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform q k),
    ← natCast_strongChromaticNumber, Nat.cast_le]
  exact strongChromaticNumber_extremalHypergraph_le hq hk

/-- Combined $k$-chromatic bounds on `extremalHypergraph q k`: for every prime power `q` and
`2 ≤ k`, $\frac{q^k - 1}{q - 1} \le \chi_k(G_{q,k}) \le \binom{q^{k-1}+1}{q^{k-2}+1}$. -/
theorem extremalHypergraph_kChromaticNumber_bounds {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    ((q ^ k - 1) / (q - 1) : ℕ∞) ≤ kChromaticNumber (extremalHypergraph q k) k ∧
      kChromaticNumber (extremalHypergraph q k) k ≤
        ((q ^ (k - 1) + 1).choose (q ^ (k - 2) + 1) : ℕ) :=
  ⟨le_kChromaticNumber_extremalHypergraph hq hk, kChromaticNumber_extremalHypergraph_le hq hk⟩

private lemma exists_fano_line_const_bool :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool,
      (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
        (if a3 then 1 else 0) + (if a4 then 1 else 0) + (if a5 then 1 else 0) +
        (if a6 then 1 else 0) + (if a7 then 1 else 0) = 4 →
      (a0 = a1 ∧ a0 = a3) ∨ (a1 = a2 ∧ a1 = a4) ∨ (a2 = a3 ∧ a2 = a5) ∨
        (a3 = a4 ∧ a3 = a6) ∨ (a4 = a5 ∧ a4 = a0) ∨ (a5 = a6 ∧ a5 = a1) ∨
        (a6 = a0 ∧ a6 = a2) := by
  decide

private lemma fanoBlock_card (c : Fin 7) :
    ({c, c + 1, c + 3} : Finset (Fin 7)).card = 3 := by
  fin_cases c <;> decide

private lemma fano_case_aux {u : Fin 8 → Fin 2} (c : Fin 7)
    (h1 : u (Fin.castLE (by decide) (c + 1)) = u (Fin.castLE (by decide) c))
    (h3 : u (Fin.castLE (by decide) (c + 3)) = u (Fin.castLE (by decide) c)) :
    ∀ x ∈ ({c, c + 1, c + 3} : Finset (Fin 7)),
      u (Fin.castLE (by decide) x) = u (Fin.castLE (by decide) c) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rfl
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h1
    · rw [Finset.mem_singleton.mp hx]; exact h3

private lemma exists_fano_line_const_fin8 {u : Fin 8 → Fin 2}
    (hu : (Finset.univ.filter fun i : Fin 8 ↦ u i = 0).card = 4) :
    ∃ c : Fin 7, ∀ x ∈ ({c, c + 1, c + 3} : Finset (Fin 7)),
      u (Fin.castLE (by decide) x) = u (Fin.castLE (by decide) c) := by
  have hsum :
      (Finset.univ.filter fun i : Fin 8 ↦ u i = 0).card =
        ∑ i : Fin 8, if decide (u i = 0) then 1 else 0 := by
    rw [Finset.card_filter]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum, Fin.sum_univ_eight] at hu
  have hbool := exists_fano_line_const_bool
    (decide (u 0 = 0)) (decide (u 1 = 0)) (decide (u 2 = 0)) (decide (u 3 = 0))
    (decide (u 4 = 0)) (decide (u 5 = 0)) (decide (u 6 = 0)) (decide (u 7 = 0)) hu
  have hiff : ∀ i j : Fin 8, decide (u i = 0) = decide (u j = 0) → u i = u j := fun i j h ↦ by
    have hi := (u i).2; have hj := (u j).2
    rcases Nat.eq_zero_or_pos (u i).1 with hi0 | hi1 <;>
      rcases Nat.eq_zero_or_pos (u j).1 with hj0 | hj1
    · exact Fin.ext (hi0.trans hj0.symm)
    · have h1 : decide (u i = 0) = true := decide_eq_true (Fin.ext hi0)
      have h2 : decide (u j = 0) = false := decide_eq_false fun hjz ↦ by
        have := congrArg Fin.val hjz; omega
      rw [h1, h2] at h; exact Bool.noConfusion h
    · have h1 : decide (u i = 0) = false := decide_eq_false fun hiz ↦ by
        have := congrArg Fin.val hiz; omega
      have h2 : decide (u j = 0) = true := decide_eq_true (Fin.ext hj0)
      rw [h1, h2] at h; exact Bool.noConfusion h
    · exact Fin.ext (by omega)
  rcases hbool with ⟨h01, h03⟩ | ⟨h12, h14⟩ | ⟨h23, h25⟩ | ⟨h34, h36⟩ |
      ⟨h45, h40⟩ | ⟨h56, h51⟩ | ⟨h60, h62⟩
  · exact ⟨0, fano_case_aux 0 (hiff 0 1 h01).symm (hiff 0 3 h03).symm⟩
  · exact ⟨1, fano_case_aux 1 (hiff 1 2 h12).symm (hiff 1 4 h14).symm⟩
  · exact ⟨2, fano_case_aux 2 (hiff 2 3 h23).symm (hiff 2 5 h25).symm⟩
  · exact ⟨3, fano_case_aux 3 (hiff 3 4 h34).symm (hiff 3 6 h36).symm⟩
  · exact ⟨4, fano_case_aux 4 (hiff 4 5 h45).symm (hiff 4 0 h40).symm⟩
  · exact ⟨5, fano_case_aux 5 (hiff 5 6 h56).symm (hiff 5 1 h51).symm⟩
  · exact ⟨6, fano_case_aux 6 (hiff 6 0 h60).symm (hiff 6 2 h62).symm⟩

/-- Exact `3`-chromatic number $\chi_3(G_{2,3}) = 7$. -/
theorem kChromaticNumber_extremalHypergraph_two_three :
    kChromaticNumber (extremalHypergraph 2 3) 3 = 7 := by
  classical
  refine le_antisymm ?_ ?_
  · let _ : Finite V(extremalHypergraph 2 3) := extremalHypergraph_vertexSet_finite 2 3
    rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform 2 3),
      ← natCast_strongChromaticNumber, show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl,
      Nat.cast_le, strongChromaticNumber_le_iff]
    have hex_c : ∀ u : V(extremalHypergraph 2 3),
        ∃ c : Fin 7, ∀ x ∈ ({c, c + 1, c + 3} : Finset (Fin 7)),
          u.1 (Fin.castLE (by decide) x) = u.1 (Fin.castLE (by decide) c) := by
      intro u
      have hu0 : (Finset.univ.filter fun i : Fin 8 ↦ u.1 i = 0).card = 4 := by
        have hnc : {i : Fin (2 ^ 3) | u.1 i = 0}.ncard = 4 := by
          simpa using u.2 (0 : Fin 2)
        rw [← Set.ncard_coe_finset]
        convert hnc using 2
        ext i; simp
      exact exists_fano_line_const_fin8 hu0
    let col : V(extremalHypergraph 2 3) → Fin 7 := fun u ↦ Classical.choose (hex_c u)
    refine ⟨col, fun e he u hu v hv hcol ↦ ?_⟩
    by_contra huv
    set c : Fin 7 := col u
    have hcu : ∀ x ∈ ({c, c + 1, c + 3} : Finset (Fin 7)),
        u.1 (Fin.castLE (by decide) x) = u.1 (Fin.castLE (by decide) c) :=
      Classical.choose_spec (hex_c u)
    have hcv : ∀ x ∈ ({c, c + 1, c + 3} : Finset (Fin 7)),
        v.1 (Fin.castLE (by decide) x) = v.1 (Fin.castLE (by decide) c) := by
      have hc' : col v = c := hcol.symm
      rw [← hc']
      exact Classical.choose_spec (hex_c v)
    let S : Finset (Fin 7) := {c, c + 1, c + 3}
    let ι : Fin 7 → Fin (2 ^ 3) := Fin.castLE (by decide)
    let Φ : Fin (2 ^ 3) → (e → Fin 2) := fun idx w ↦ w.1 idx
    let u' : e := ⟨u.1, hu⟩; let v' : e := ⟨v.1, hv⟩
    have huv' : u' ≠ v' := fun h ↦ huv (Subtype.ext (congrArg (Subtype.val : e → _) h))
    let j₁ : Fin 2 := u.1 (ι c); let j₂ : Fin 2 := v.1 (ι c)
    let Fset : Finset (e → Fin 2) :=
      Finset.univ.filter fun ψ : e → Fin 2 ↦ ψ u' = j₁ ∧ ψ v' = j₂
    have hcard_le : 3 ≤ Fset.card := by
      have hsub : (S.image ι).image Φ ⊆ Fset := by
        intro ψ hψ
        rcases Finset.mem_image.mp hψ with ⟨idx, hidx, rfl⟩
        rcases Finset.mem_image.mp hidx with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu x hx, hcv x hx⟩
      have h3 : S.card = 3 := fanoBlock_card c
      calc 3 = S.card := h3.symm
        _ = (S.image ι).card := (Finset.card_image_of_injective S (Fin.castLE_injective _)).symm
        _ = ((S.image ι).image Φ).card :=
          (Finset.card_image_of_injective _
            (bijective_eval_of_mem_extremalHypergraph_edgeSet he).1).symm
        _ ≤ Fset.card := Finset.card_le_card hsub
    have hcard_e : Fintype.card e = 3 := by rw [Set.fintypeCard_eq_ncard, he.1]
    let eFset : Fset ≃ ({w : e // w ≠ u' ∧ w ≠ v'} → Fin 2) :=
      { toFun := fun ψ w ↦ ψ.1 w.1
        invFun := fun h ↦
          ⟨fun w ↦ if hwu : w = u' then j₁ else if hwv : w = v' then j₂ else h ⟨w, hwu, hwv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp [Ne.symm huv']⟩⟩
        left_inv := fun ψ ↦ Subtype.ext (funext fun w ↦ by
          have hψ := (Finset.mem_filter.mp ψ.2).2
          by_cases hwu : w = u'
          · subst hwu; simp [hψ.1]
          · by_cases hwv : w = v'
            · subst hwv; simp [hwu, hψ.2]
            · simp [hwu, hwv])
        right_inv := fun h ↦ funext fun w ↦ by simp [w.2.1, w.2.2] }
    have hFset_card : Fset.card = 2 := by
      rw [← Fintype.card_coe, Nat.card_eq_fintype_card.symm, Nat.card_congr eFset, Nat.card_fun,
        Nat.card_fin, Nat.card_eq_fintype_card]
      have hiff : ∀ w : e, w ≠ u' ∧ w ≠ v' ↔ w ∉ ({u', v'} : Finset e) := fun w ↦ by simp [not_or]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl,
        Fintype.card_coe, Finset.card_pair huv', hcard_e]; norm_num
    omega
  · have hle := le_kChromaticNumber_extremalHypergraph Nat.prime_two.isPrimePow (by decide : 2 ≤ 3)
    simpa using hle

/-- The **normalized linear subhypergraph** of $G_{q,k}$ induced on vertices representing
normalized linear functionals $\mathbb{F}_q^k \to \mathbb{F}_q$. -/
def normalizedLinearHypergraph (q k : ℕ) : Hypergraph (Fin (q ^ k) → Fin q) :=
  (extremalHypergraph q k).induce (normalizedLinearVertices q k)

theorem normalizedLinearHypergraph_def (q k : ℕ) :
    normalizedLinearHypergraph q k =
      (extremalHypergraph q k).induce (normalizedLinearVertices q k) := rfl

/-- `normalizedLinearHypergraph q k` is `k`-uniform for all `q, k : ℕ`. -/
theorem normalizedLinearHypergraph_isUniform (q k : ℕ) :
    (normalizedLinearHypergraph q k).IsUniform k := fun e he ↦
  (extremalHypergraph_isUniform q k) e (Hypergraph.mem_induce_edgeSet_iff.mp he).1

/-- `V(normalizedLinearHypergraph q k)` is finite for all `q, k : ℕ`. -/
theorem normalizedLinearHypergraph_vertexSet_finite (q k : ℕ) :
    V(normalizedLinearHypergraph q k).Finite := Set.toFinite _

/-- Linear erasure alphabet upper bound on `normalizedLinearHypergraph q k`: for `3 ≤ k` and every
prime power `q`, $q_{k,\mathrm{lin}}(H_{q,k}) \le q$. -/
theorem linearErasureMinAlphabet_normalizedLinearHypergraph_le {q k : ℕ} (hq : IsPrimePow q)
    (hk : 3 ≤ k) :
    linearErasureMinAlphabet (normalizedLinearHypergraph q k) k ≤ q := by
  have hk_pos : 0 < k := by omega
  obtain ⟨F, _, _, eF, eDom, hcardF, hverts, _, _, _⟩ :=
    exists_normalizedLinear_package (k := k) hq
  let H := normalizedLinearHypergraph q k
  have hex_coeff : ∀ u : V(H),
      ∃ c : {c : Fin k → F // IsNormalizedCoeff c}, coeffVec eF eDom c.1 = u.1 := by
    intro u; have hu : u.1 ∈ normalizedLinearVertices q k := u.2.2; rwa [hverts] at hu
  let coeffOf : V(H) → Fin k → F := fun u ↦ (Classical.choose (hex_coeff u)).1
  have hcoeffOf : ∀ u : V(H), u.1 = coeffVec eF eDom (coeffOf u) := fun u ↦
    (Classical.choose_spec (hex_coeff u)).symm
  let C : (Fin k → F) →ₗ[F] (V(H) → F) :=
    { toFun := fun m u ↦ eF.symm (u.1 (eDom.symm m))
      map_add' := fun m₁ m₂ ↦ funext fun u ↦ by
        change eF.symm (u.1 (eDom.symm (m₁ + m₂))) =
          eF.symm (u.1 (eDom.symm m₁)) + eF.symm (u.1 (eDom.symm m₂))
        rw [hcoeffOf u]; simp [coeffVec, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a m ↦ funext fun u ↦ by
        change eF.symm (u.1 (eDom.symm (a • m))) = a * eF.symm (u.1 (eDom.symm m))
        rw [hcoeffOf u]; simp only [coeffVec, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hgood : IsGoodErasureEncoder H k C := by
    rw [isGoodErasureEncoder_iff_injective]; intro e he m₁ m₂ hm
    have heG : e ∈ E(extremalHypergraph q k) := (Hypergraph.mem_induce_edgeSet_iff.mp he).1
    apply eDom.symm.injective ((bijective_eval_of_mem_extremalHypergraph_edgeSet heG).1
      (funext fun u ↦ ?_))
    have hmu := congrFun hm ⟨⟨u.1, H.mem_vertexSet_of_mem_edgeSet he u.2⟩, u.2⟩
    dsimp only [C] at hmu
    exact eF.symm.injective hmu
  exact (linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder hgood).trans_eq
    (congrArg Nat.cast hcardF)

/-- Lower bound on the $k$-chromatic number of `normalizedLinearHypergraph q k`: for `3 ≤ k` and
every prime power `q`, $\frac{q^k - 1}{q - 1} \le \chi_k(H_{q,k})$. -/
theorem le_kChromaticNumber_normalizedLinearHypergraph {q k : ℕ} (hq : IsPrimePow q)
    (hk : 3 ≤ k) :
    ((q ^ k - 1) / (q - 1) : ℕ∞) ≤ kChromaticNumber (normalizedLinearHypergraph q k) k := by
  obtain ⟨F, _, _, eF, eDom, _, hverts, hcard_norm, hbal, hedge⟩ :=
    exists_normalizedLinear_package (k := k) hq
  let H := normalizedLinearHypergraph q k
  let _ : Finite V(H) := normalizedLinearHypergraph_vertexSet_finite q k
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform
      (normalizedLinearHypergraph_isUniform q k),
    ← natCast_strongChromaticNumber, Nat.cast_le]
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber H
  let φ : {c : Fin k → F // IsNormalizedCoeff c} → Fin (strongChromaticNumber H) :=
    fun c ↦ g ⟨coeffVec eF eDom c.1, hbal c, by rw [hverts]; exact ⟨c, rfl⟩⟩
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hφ; by_contra hne
    obtain ⟨e, heG, he_sub, hc₁, hc₂⟩ := hedge (by omega) c₁ c₂ hne
    have hv_eq : (⟨coeffVec eF eDom c₁.1, hbal c₁, by rw [hverts]; exact ⟨c₁, rfl⟩⟩ : V(H)) =
        ⟨coeffVec eF eDom c₂.1, hbal c₂, by rw [hverts]; exact ⟨c₂, rfl⟩⟩ :=
      hg e (Hypergraph.mem_induce_edgeSet_iff.mpr ⟨heG, he_sub⟩) hc₁ hc₂ hφ
    exact hne (Subtype.ext (coeffVec_injective eF eDom (congrArg Subtype.val hv_eq)))
  rw [← hcard_norm]; simpa using Nat.card_le_card_of_injective φ hinj

/-- Existence of `k`-uniform hypergraphs with small linear erasure alphabet and large
$k$-chromatic number: for every `3 ≤ k` and every prime power `q`, there exists a `k`-uniform
hypergraph `G` with $q_{k,\mathrm{lin}}(G) \le q$ and $\chi_k(G) \ge \frac{q^k - 1}{q - 1}$. -/
theorem exists_isUniform_linearErasureMinAlphabet_le_and_le_kChromaticNumber
    {q k : ℕ} (hq : IsPrimePow q) (hk : 3 ≤ k) :
    ∃ G : Hypergraph (Fin (q ^ k) → Fin q),
      G.IsUniform k ∧
        linearErasureMinAlphabet G k ≤ q ∧
        ((q ^ k - 1) / (q - 1) : ℕ∞) ≤ kChromaticNumber G k :=
  ⟨normalizedLinearHypergraph q k,
    normalizedLinearHypergraph_isUniform q k,
    linearErasureMinAlphabet_normalizedLinearHypergraph_le hq hk,
    le_kChromaticNumber_normalizedLinearHypergraph hq hk⟩

end PrimePowerBounds

section LemmaSubgraphCounterexample

/-- The `52` edge vertex lists (`31` triples and `21` quadruples) underlying
`lemSubgraphTwoCounterexample`. -/
def lemSubgraphTwoEdgeLists : List (List (Fin 14)) :=
  [ [0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5], [0, 1, 6], [2, 4, 6], [3, 5, 6], [0, 1, 4],
    [0, 1, 5], [0, 2, 3],
    [1, 4, 7], [1, 6, 7], [4, 6, 7], [0, 1, 8], [0, 2, 8], [1, 2, 8], [0, 1, 9], [0, 2, 9],
    [1, 2, 9], [2, 3, 10], [2, 6, 10], [3, 6, 10], [0, 3, 11], [0, 4, 11], [3, 4, 11],
    [0, 5, 12], [0, 6, 12], [5, 6, 12], [1, 3, 13], [1, 5, 13], [3, 5, 13],
    [0, 2, 7, 13], [3, 5, 7, 8], [4, 6, 8, 13], [0, 4, 10, 13], [1, 5, 10, 11], [2, 6, 11, 13],
    [0, 5, 7, 10], [1, 4, 10, 12], [2, 3, 7, 12], [1, 2, 11, 12], [3, 4, 8, 12], [5, 6, 8, 11],
    [2, 4, 12, 13], [3, 4, 8, 9], [5, 6, 8, 9], [1, 9, 11, 12], [4, 5, 9, 10], [0, 7, 9, 13],
    [2, 5, 7, 11], [3, 5, 8, 9], [4, 6, 8, 9] ]

theorem lemSubgraphTwoEdgeLists_def :
    lemSubgraphTwoEdgeLists =
      [ [0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5], [0, 1, 6], [2, 4, 6], [3, 5, 6], [0, 1, 4],
        [0, 1, 5], [0, 2, 3],
        [1, 4, 7], [1, 6, 7], [4, 6, 7], [0, 1, 8], [0, 2, 8], [1, 2, 8], [0, 1, 9], [0, 2, 9],
        [1, 2, 9], [2, 3, 10], [2, 6, 10], [3, 6, 10], [0, 3, 11], [0, 4, 11], [3, 4, 11],
        [0, 5, 12], [0, 6, 12], [5, 6, 12], [1, 3, 13], [1, 5, 13], [3, 5, 13],
        [0, 2, 7, 13], [3, 5, 7, 8], [4, 6, 8, 13], [0, 4, 10, 13], [1, 5, 10, 11],
        [2, 6, 11, 13], [0, 5, 7, 10], [1, 4, 10, 12], [2, 3, 7, 12], [1, 2, 11, 12],
        [3, 4, 8, 12], [5, 6, 8, 11], [2, 4, 12, 13], [3, 4, 8, 9], [5, 6, 8, 9], [1, 9, 11, 12],
        [4, 5, 9, 10], [0, 7, 9, 13], [2, 5, 7, 11], [3, 5, 8, 9], [4, 6, 8, 9] ] := rfl

/-- The `52` edge `Finset`s (`31` of size `3` and `21` of size `4`) forming the hyperedges of
`lemSubgraphTwoCounterexample`. -/
def lemSubgraphTwoEdgeFinsets : List (Finset (Fin 14)) :=
  lemSubgraphTwoEdgeLists.map List.toFinset

theorem lemSubgraphTwoEdgeFinsets_def :
    lemSubgraphTwoEdgeFinsets = lemSubgraphTwoEdgeLists.map List.toFinset := rfl

/-- Explicit `14`-vertex non-uniform hypergraph (`3`-edges and `4`-edges) showing that $q_3(G) = 2$
does not imply $\chi_3(G) \le \chi_3(G_{2,3})$ without `3`-uniformity. -/
def lemSubgraphTwoCounterexample : Hypergraph (Fin 14) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 14) | ∃ s ∈ lemSubgraphTwoEdgeFinsets, (s : Set (Fin 14)) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

theorem lemSubgraphTwoCounterexample_def : lemSubgraphTwoCounterexample =
    { vertexSet := Set.univ
      edgeSet := {e : Set (Fin 14) | ∃ s ∈ lemSubgraphTwoEdgeFinsets, (s : Set (Fin 14)) = e}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem lemSubgraphTwoCounterexample_vertexSet :
    V(lemSubgraphTwoCounterexample) = Set.univ := rfl

@[simp, grind =] theorem mem_lemSubgraphTwoCounterexample_edgeSet {e : Set (Fin 14)} :
    e ∈ E(lemSubgraphTwoCounterexample) ↔
      ∃ s ∈ lemSubgraphTwoEdgeFinsets, (s : Set (Fin 14)) = e := Iff.rfl

private def ctrVecMask (v : Fin 14) : ℕ :=
  [170, 204, 102, 240, 90, 60, 150, 46, 135, 30, 53, 99, 228, 86].getD v.1 0

private def ctrVecBit (v : Fin 14) (t : Fin 8) : Fin 2 :=
  if (ctrVecMask v / 2 ^ t.1) % 2 = 1 then 1 else 0

private def ctrMsgIdx (m : Fin 3 → Fin 2) : Fin 8 :=
  ⟨4 * (m 0).1 + 2 * (m 1).1 + (m 2).1, by
    have h0 := (m 0).2; have h1 := (m 1).2; have h2 := (m 2).2; omega⟩

private lemma ctrMsgIdx_injective : Function.Injective ctrMsgIdx := by
  intro m₁ m₂ h
  have hv := congrArg Fin.val h
  dsimp only [ctrMsgIdx] at hv
  have ha0 := (m₁ 0).2; have ha1 := (m₁ 1).2; have ha2 := (m₁ 2).2
  have hb0 := (m₂ 0).2; have hb1 := (m₂ 1).2; have hb2 := (m₂ 2).2
  ext i; fin_cases i <;> dsimp <;> omega

private def ctrFin8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private def ctrCheckEdge (l : List (Fin 14)) : Bool :=
  ctrFin8.all fun t₁ ↦ ctrFin8.all fun t₂ ↦
    decide (t₂ ≤ t₁) || l.any fun v ↦ ctrVecBit v t₁ != ctrVecBit v t₂

private lemma ctrCheckAllSeparate_eq_true :
    lemSubgraphTwoEdgeLists.all ctrCheckEdge = true := by
  decide

private lemma ctrEdges_separate {s : Finset (Fin 14)} (hs : s ∈ lemSubgraphTwoEdgeFinsets)
    {t₁ t₂ : Fin 8} (hlt : t₁ < t₂) : ∃ v ∈ s, ctrVecBit v t₁ ≠ ctrVecBit v t₂ := by
  rw [lemSubgraphTwoEdgeFinsets_def, List.mem_map] at hs
  obtain ⟨l, hl, rfl⟩ := hs
  have h1 : ctrCheckEdge l = true := List.all_eq_true.mp ctrCheckAllSeparate_eq_true l hl
  have ht₁ : t₁ ∈ ctrFin8 := by fin_cases t₁ <;> decide
  have ht₂ : t₂ ∈ ctrFin8 := by fin_cases t₂ <;> decide
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 t₁ ht₁) t₂ ht₂
  rw [Bool.or_eq_true, decide_eq_true_iff, List.any_eq_true] at h2
  rcases h2 with hle | ⟨v, hv, hvne⟩
  · exact absurd hlt (not_lt.mpr hle)
  · exact ⟨v, List.mem_toFinset.mpr hv, bne_iff_ne.mp hvne⟩

/-- The `14`-vertex non-uniform counterexample has `3`-erasure alphabet size `2`. -/
theorem erasureMinAlphabet_lemSubgraphTwoCounterexample :
    erasureMinAlphabet lemSubgraphTwoCounterexample 3 = 2 := by
  refine le_antisymm ?_ (two_le_erasureMinAlphabet lemSubgraphTwoCounterexample 3)
  refine erasureMinAlphabet_le_natCast_iff.mpr ⟨2, le_rfl, le_rfl, ?_⟩
  let C : (Fin 3 → Fin 2) → (V(lemSubgraphTwoCounterexample) → Fin 2) :=
    fun m v ↦ ctrVecBit v.1 (ctrMsgIdx m)
  refine ⟨C, (isGoodErasureEncoder_iff_injective _ 3 C).mpr fun e he m₁ m₂ hm ↦ ?_⟩
  rw [mem_lemSubgraphTwoCounterexample_edgeSet] at he
  obtain ⟨s, hs, rfl⟩ := he
  apply ctrMsgIdx_injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨v, hv, hvne⟩ := ctrEdges_separate hs hlt
    exact hvne (congrFun hm ⟨⟨v, Set.mem_univ v⟩, hv⟩)
  · obtain ⟨v, hv, hvne⟩ := ctrEdges_separate hs hgt
    exact hvne (congrFun hm ⟨⟨v, Set.mem_univ v⟩, hv⟩).symm

private lemma ctrLinPairsCovered :
    ∀ i j : Fin 7, i < j →
      ∃ s ∈ lemSubgraphTwoEdgeFinsets, s.card = 3 ∧
        (⟨i.1, by omega⟩ : Fin 14) ∈ s ∧ (⟨j.1, by omega⟩ : Fin 14) ∈ s := by
  decide

private def ctrAllowedColors (t : Fin 7) : List (Fin 7) :=
  match t.1 with
  | 0 => [0, 2, 3, 5]
  | 1 => [3, 4, 5, 6]
  | 2 => [3, 4, 5, 6]
  | 3 => [0, 1, 4, 5]
  | 4 => [1, 2, 5, 6]
  | 5 => [1, 2, 3, 4]
  | _ => [0, 2, 4, 6]

private lemma ctrCrossColors :
    ∀ t c : Fin 7, c ∉ ctrAllowedColors t →
      ∃ s ∈ lemSubgraphTwoEdgeFinsets, s.card = 3 ∧
        (⟨c.1, by omega⟩ : Fin 14) ∈ s ∧ (⟨t.1 + 7, by omega⟩ : Fin 14) ∈ s := by
  decide

private def ctrHas3 (a b c d : Fin 7) : Bool :=
  (a != b && a != c && b != c) || (a != b && a != d && b != d) ||
    (a != c && a != d && c != d) || (b != c && b != d && c != d)

private lemma ctrHas3_of_card_ge_three {a b c d : Fin 7}
    (h : 3 ≤ ({a, b, c, d} : Finset (Fin 7)).card) : ctrHas3 a b c d = true := by
  by_contra hfalse
  have hnot : ctrHas3 a b c d = false := Bool.eq_false_iff.mpr hfalse
  simp only [ctrHas3, Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hnot
  rcases hnot with ⟨⟨⟨habc, had⟩, hacd⟩, hbcd⟩
  have hle : ({a, b, c, d} : Finset (Fin 7)).card ≤ 2 := by
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        have hsub : ({a, a, a, d} : Finset (Fin 7)) ⊆ {a, d} := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hcd : d = a ∨ d = c := by
          rcases hbcd with (h1 | h2) | h3
          · exact absurd h1 hac
          · exact Or.inl h2.symm
          · exact Or.inr h3.symm
        have hsub : ({a, a, c, d} : Finset (Fin 7)) ⊆ {a, c} := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl <;> simp [hcd]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hc : c = a ∨ c = b := by
        rcases habc with (h1 | h2) | h3
        · exact absurd h1 hab
        · exact Or.inl h2.symm
        · exact Or.inr h3.symm
      have hd : d = a ∨ d = b := by
        rcases had with (h1 | h2) | h3
        · exact absurd h1 hab
        · exact Or.inl h2.symm
        · exact Or.inr h3.symm
      have hsub : ({a, b, c, d} : Finset (Fin 7)) ⊆ {a, b} := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl <;> simp [hc, hd]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private def ctrHasValidExt : Bool :=
  (ctrAllowedColors 1).any fun x8 ↦
  (ctrAllowedColors 2).any fun x9 ↦
    ctrHas3 3 4 x8 x9 && ctrHas3 5 6 x8 x9 && ctrHas3 3 5 x8 x9 && ctrHas3 4 6 x8 x9 &&
    (ctrAllowedColors 0).any fun x7 ↦
      ctrHas3 3 5 x7 x8 &&
      (ctrAllowedColors 6).any fun x13 ↦
        ctrHas3 0 2 x7 x13 && ctrHas3 4 6 x8 x13 && ctrHas3 0 x7 x9 x13 &&
        (ctrAllowedColors 3).any fun x10 ↦
          ctrHas3 0 5 x7 x10 && ctrHas3 0 4 x10 x13 && ctrHas3 4 5 x9 x10 &&
          (ctrAllowedColors 4).any fun x11 ↦
            ctrHas3 5 6 x8 x11 && ctrHas3 2 5 x7 x11 &&
              ctrHas3 2 6 x11 x13 && ctrHas3 1 5 x10 x11 &&
            (ctrAllowedColors 5).any fun x12 ↦
              ctrHas3 3 4 x8 x12 && ctrHas3 2 3 x7 x12 && ctrHas3 2 4 x12 x13 &&
                ctrHas3 1 4 x10 x12 && ctrHas3 1 2 x11 x12 && ctrHas3 1 x9 x11 x12

private lemma ctrHasValidExt_eq_false : ctrHasValidExt = false := by decide

private lemma ctrNoValidExtAssignment
    {x8 x9 x7 x13 x10 x11 x12 : Fin 7}
    (hx8 : x8 ∈ ctrAllowedColors 1) (hx9 : x9 ∈ ctrAllowedColors 2)
    (h3489 : ctrHas3 3 4 x8 x9 = true) (h5689 : ctrHas3 5 6 x8 x9 = true)
    (h3589 : ctrHas3 3 5 x8 x9 = true) (h4689 : ctrHas3 4 6 x8 x9 = true)
    (hx7 : x7 ∈ ctrAllowedColors 0) (h3578 : ctrHas3 3 5 x7 x8 = true)
    (hx13 : x13 ∈ ctrAllowedColors 6)
    (h02713 : ctrHas3 0 2 x7 x13 = true) (h46813 : ctrHas3 4 6 x8 x13 = true)
    (h07913 : ctrHas3 0 x7 x9 x13 = true)
    (hx10 : x10 ∈ ctrAllowedColors 3)
    (h05710 : ctrHas3 0 5 x7 x10 = true) (h041013 : ctrHas3 0 4 x10 x13 = true)
    (h45910 : ctrHas3 4 5 x9 x10 = true)
    (hx11 : x11 ∈ ctrAllowedColors 4)
    (h56811 : ctrHas3 5 6 x8 x11 = true) (h25711 : ctrHas3 2 5 x7 x11 = true)
    (h261113 : ctrHas3 2 6 x11 x13 = true) (h151011 : ctrHas3 1 5 x10 x11 = true)
    (hx12 : x12 ∈ ctrAllowedColors 5)
    (h34812 : ctrHas3 3 4 x8 x12 = true) (h23712 : ctrHas3 2 3 x7 x12 = true)
    (h241213 : ctrHas3 2 4 x12 x13 = true) (h141012 : ctrHas3 1 4 x10 x12 = true)
    (h121112 : ctrHas3 1 2 x11 x12 = true) (h191112 : ctrHas3 1 x9 x11 x12 = true) :
    False := by
  have htrue : ctrHasValidExt = true := by
    simp only [ctrHasValidExt, List.any_eq_true, Bool.and_eq_true, and_assoc]
    exact ⟨x8, hx8, x9, hx9, h3489, h5689, h3589, h4689, x7, hx7, h3578, x13, hx13, h02713,
      h46813, h07913, x10, hx10, h05710, h041013, h45910, x11, hx11, h56811, h25711, h261113,
      h151011, x12, hx12, h34812, h23712, h241213, h141012, h121112, h191112⟩
  rw [ctrHasValidExt_eq_false] at htrue
  exact Bool.false_ne_true htrue

private lemma card_image_ge_three_of_isKColoring {g : V(lemSubgraphTwoCounterexample) → Fin 7}
    (hg : IsKColoring lemSubgraphTwoCounterexample 3 g) :
    ∀ s ∈ lemSubgraphTwoEdgeFinsets, 3 ≤ (s.image fun i ↦ g ⟨i, Set.mem_univ i⟩).card := by
  intro s hs
  have he : (s : Set (Fin 14)) ∈ E(lemSubgraphTwoCounterexample) :=
    mem_lemSubgraphTwoCounterexample_edgeSet.mpr ⟨s, hs, rfl⟩
  have himg : (g '' {v : V(lemSubgraphTwoCounterexample) | (v : Fin 14) ∈ (s : Set (Fin 14))}) =
      ((s.image fun i ↦ g ⟨i, Set.mem_univ i⟩ : Finset (Fin 7)) : Set (Fin 7)) := by
    ext c; constructor
    · rintro ⟨v, hv, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v.1, hv, rfl⟩)
    · intro hc
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨a, ha, rfl⟩
      exact ⟨⟨a, Set.mem_univ a⟩, ha, rfl⟩
  have hk := (hg _ he).2
  rwa [himg, Set.ncard_coe_finset] at hk

private lemma ne_of_card_three_mem {h : Fin 14 → Fin 7}
    (hcard : ∀ s ∈ lemSubgraphTwoEdgeFinsets, 3 ≤ (s.image h).card)
    {s : Finset (Fin 14)} (hs : s ∈ lemSubgraphTwoEdgeFinsets) (hs3 : s.card = 3)
    {i j : Fin 14} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : h i ≠ h j := by
  intro heq
  have himg : s.image h = (s.erase i).image h := by
    ext c; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨x, hx, hxc⟩ ↦ ?_, fun ⟨x, ⟨_, hx⟩, hxc⟩ ↦ ⟨x, hx, hxc⟩⟩
    by_cases hxi : x = i
    · subst hxi; exact ⟨j, ⟨hij.symm, hj⟩, heq.symm.trans hxc⟩
    · exact ⟨x, ⟨hxi, hx⟩, hxc⟩
  have hle : (s.image h).card ≤ 2 := by
    rw [himg]
    exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hi, hs3])
  have hge := hcard s hs
  omega

private lemma ctrHas3_of_quad_edge (h' : Fin 14 → Fin 7) {a b c d : Fin 14}
    (he : ({a, b, c, d} : Finset (Fin 14)) ∈ lemSubgraphTwoEdgeFinsets)
    (hcard : ∀ s ∈ lemSubgraphTwoEdgeFinsets, 3 ≤ (s.image h').card) :
    ctrHas3 (h' a) (h' b) (h' c) (h' d) = true := by
  have h3 : 3 ≤ ({h' a, h' b, h' c, h' d} : Finset (Fin 7)).card := by
    simpa [Finset.image_insert] using hcard _ he
  exact ctrHas3_of_card_ge_three h3

/-- The `14`-vertex non-uniform counterexample requires at least `8` colors for a
`3`-coloring: `8 ≤ χ₃(lemSubgraphTwoCounterexample)`. -/
theorem eight_le_kChromaticNumber_lemSubgraphTwoCounterexample :
    8 ≤ kChromaticNumber lemSubgraphTwoCounterexample 3 := by
  by_contra hlt
  have hlt8 : kChromaticNumber lemSubgraphTwoCounterexample 3 < 8 := lt_of_not_ge hlt
  have htoNat : ((kChromaticNumber lemSubgraphTwoCounterexample 3).toNat : ℕ∞) =
      kChromaticNumber lemSubgraphTwoCounterexample 3 :=
    ENat.natCast_toNat_eq_self.mpr (ne_top_of_lt hlt8)
  have hle7 : kChromaticNumber lemSubgraphTwoCounterexample 3 ≤ (7 : ℕ) := by
    rw [← htoNat] at hlt8 ⊢
    rw [show (8 : ℕ∞) = ((8 : ℕ) : ℕ∞) from rfl, Nat.cast_lt] at hlt8
    exact Nat.cast_le.mpr (by omega)
  obtain ⟨g, hg⟩ := kChromaticNumber_le_natCast_iff.mp hle7
  have hcard := card_image_ge_three_of_isKColoring hg
  let h₀ : Fin 7 → Fin 7 := fun i ↦ g ⟨⟨i.1, by omega⟩, Set.mem_univ _⟩
  have hinj : Function.Injective h₀ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · obtain ⟨s, hs, hs3, hi, hj⟩ := ctrLinPairsCovered i j hlt'
      exact ne_of_card_three_mem hcard hs hs3 hi hj (by intro he; exact hne (Fin.ext (by
        have := congrArg Fin.val he; dsimp at this; omega))) hij
    · obtain ⟨s, hs, hs3, hj, hi⟩ := ctrLinPairsCovered j i hgt'
      exact ne_of_card_three_mem hcard hs hs3 hi hj (by intro he; exact hne (Fin.ext (by
        have := congrArg Fin.val he; dsimp at this; omega))) hij
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective h₀ (Finite.injective_iff_bijective.mp hinj)
  let g' : V(lemSubgraphTwoCounterexample) → Fin 7 := σ.symm ∘ g
  have hg' : IsKColoring lemSubgraphTwoCounterexample 3 g' := hg.comp_injective σ.symm.injective
  have hcard' := card_image_ge_three_of_isKColoring hg'
  let h' : Fin 14 → Fin 7 := fun i ↦ g' ⟨i, Set.mem_univ i⟩
  have hlin : ∀ i : Fin 7, h' ⟨i.1, by omega⟩ = i := fun i ↦ σ.symm_apply_apply i
  have hallow : ∀ t : Fin 7, h' ⟨t.1 + 7, by omega⟩ ∈ ctrAllowedColors t := by
    intro t
    by_contra hnot
    obtain ⟨s, hs, hs3, hc, ht⟩ := ctrCrossColors t (h' ⟨t.1 + 7, by omega⟩) hnot
    have hne_idx : (⟨(h' ⟨t.1 + 7, by omega⟩).1, by omega⟩ : Fin 14) ≠ ⟨t.1 + 7, by omega⟩ := by
      intro heq
      have h1 := congrArg Fin.val heq
      have h2 := (h' ⟨t.1 + 7, by omega⟩).2
      dsimp at h1; omega
    exact ne_of_card_three_mem hcard' hs hs3 hc ht hne_idx (hlin _)
  have h0 : h' 0 = 0 := hlin 0
  have h1 : h' 1 = 1 := hlin 1
  have h2 : h' 2 = 2 := hlin 2
  have h3 : h' 3 = 3 := hlin 3
  have h4 : h' 4 = 4 := hlin 4
  have h5 : h' 5 = 5 := hlin 5
  have h6 : h' 6 = 6 := hlin 6
  have quad : ∀ a b c d : Fin 14,
      ({a, b, c, d} : Finset (Fin 14)) ∈ lemSubgraphTwoEdgeFinsets →
      ctrHas3 (h' a) (h' b) (h' c) (h' d) = true :=
    fun _ _ _ _ he ↦ ctrHas3_of_quad_edge h' he hcard'
  exact ctrNoValidExtAssignment (hallow 1) (hallow 2)
    (by simpa [h3, h4] using quad 3 4 8 9 (by decide))
    (by simpa [h5, h6] using quad 5 6 8 9 (by decide))
    (by simpa [h3, h5] using quad 3 5 8 9 (by decide))
    (by simpa [h4, h6] using quad 4 6 8 9 (by decide))
    (hallow 0) (by simpa [h3, h5] using quad 3 5 7 8 (by decide))
    (hallow 6)
    (by simpa [h0, h2] using quad 0 2 7 13 (by decide))
    (by simpa [h4, h6] using quad 4 6 8 13 (by decide))
    (by simpa [h0] using quad 0 7 9 13 (by decide))
    (hallow 3)
    (by simpa [h0, h5] using quad 0 5 7 10 (by decide))
    (by simpa [h0, h4] using quad 0 4 10 13 (by decide))
    (by simpa [h4, h5] using quad 4 5 9 10 (by decide))
    (hallow 4)
    (by simpa [h5, h6] using quad 5 6 8 11 (by decide))
    (by simpa [h2, h5] using quad 2 5 7 11 (by decide))
    (by simpa [h2, h6] using quad 2 6 11 13 (by decide))
    (by simpa [h1, h5] using quad 1 5 10 11 (by decide))
    (hallow 5)
    (by simpa [h3, h4] using quad 3 4 8 12 (by decide))
    (by simpa [h2, h3] using quad 2 3 7 12 (by decide))
    (by simpa [h2, h4] using quad 2 4 12 13 (by decide))
    (by simpa [h1, h4] using quad 1 4 10 12 (by decide))
    (by simpa [h1, h2] using quad 1 2 11 12 (by decide))
    (by simpa [h1] using quad 1 9 11 12 (by decide))

/-- Refutation of the `k`-chromatic extremality inequality without `k`-uniformity:
`lemSubgraphTwoCounterexample` is non-`3`-uniform, satisfies $q_3(G) = 2$, and has
$\chi_3(G) \ge 8 > 7 = \chi_3(G_{2,3})$. -/
theorem lemSubgraphTwo_counterexample :
    ¬ lemSubgraphTwoCounterexample.IsUniform 3 ∧
      erasureMinAlphabet lemSubgraphTwoCounterexample 3 = 2 ∧
      8 ≤ kChromaticNumber lemSubgraphTwoCounterexample 3 ∧
      kChromaticNumber (extremalHypergraph 2 3) 3 = 7 ∧
      ¬ (kChromaticNumber lemSubgraphTwoCounterexample 3 ≤
        kChromaticNumber (extremalHypergraph 2 3) 3) := by
  have hnotu : ¬ lemSubgraphTwoCounterexample.IsUniform 3 := by
    intro hu
    have he : (({0, 2, 7, 13} : Finset (Fin 14)) : Set (Fin 14)) ∈
        E(lemSubgraphTwoCounterexample) :=
      mem_lemSubgraphTwoCounterexample_edgeSet.mpr ⟨{0, 2, 7, 13}, by decide, rfl⟩
    have hcard := hu.ncard_eq he
    have h4 : (({0, 2, 7, 13} : Finset (Fin 14)) : Set (Fin 14)).ncard = 4 := by
      rw [Set.ncard_coe_finset]; decide
    omega
  have hq : erasureMinAlphabet lemSubgraphTwoCounterexample 3 = 2 :=
    erasureMinAlphabet_lemSubgraphTwoCounterexample
  have h8 : 8 ≤ kChromaticNumber lemSubgraphTwoCounterexample 3 :=
    eight_le_kChromaticNumber_lemSubgraphTwoCounterexample
  have h7 : kChromaticNumber (extremalHypergraph 2 3) 3 = 7 :=
    kChromaticNumber_extremalHypergraph_two_three
  refine ⟨hnotu, hq, h8, h7, fun hle ↦ ?_⟩
  have h87 : (8 : ℕ∞) ≤ 7 := h8.trans (hle.trans_eq h7)
  exact absurd h87 (by decide)

end LemmaSubgraphCounterexample

end Papers.arxiv_2102_02608
