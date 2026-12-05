module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2111_08262.Defs

/-!
# Corner Hypergraphs, Corner Coloring Numbers, Cap Set Hypergraph, and NOF `Eval`

This module defines the `2`-dimensional and `k`-dimensional corner hypergraphs `H_{\cor, G}` and
`H_{k, \cor, G}`, corner-free numbers `r_{\angle}(G)` and `r_{k, \angle}(G)`, corner-coloring
numbers `c_{\angle}(G)` and `c_{k, \angle}(G)`, the cap set hypergraph `H_{\capset}`, and the
`k`-player NOF `Eval` problem `D_k(\mathsf{Eval}_G)` from Section 2.1 and Remark 20 of
Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`). It also proves Lemma 14
(`r_{\angle}(G^n) = \alpha(H_{\cor, G}^{\boxtimes n})` and its Shannon capacity growth limit) and
formalizes Example 15 (`H_{\cor, \mathbb{F}_2}` on `Fin 4`).

## Main declarations

* `Papers.arxiv_2111_08262.cornerHypergraph`, `Papers.arxiv_2111_08262.cornerFreeNumber`,
  `Papers.arxiv_2111_08262.cornerColoringNumber`: `2`-dimensional corner hypergraph and
  parameters over an additive commutative group `G`, bridged to Mathlib's `IsCornerFree`.
* `Papers.arxiv_2111_08262.cornerHypergraphPiIso`,
  `Papers.arxiv_2111_08262.cornerFreeNumber_pi_eq_indepNum_strongPow`,
  `Papers.arxiv_2111_08262.tendsto_cornerFreeNumber_pi_rpow`: Lemma 14 and asymptotic growth
  `r_{\angle}(G^n)^{1/n} \to \Theta(H_{\cor, G})`.
* `Papers.arxiv_2111_08262.f2CornerHypergraphFin4` and
  `Papers.arxiv_2111_08262.cornerHypergraphZModTwoIso`: Example 15 identifying
  `H_{\cor, \mathbb{F}_2}` with the `4`-vertex hypergraph `{(0,2,1), (1,3,0), (2,0,3), (3,1,2)}`.
* `Papers.arxiv_2111_08262.multiCornerHypergraph`,
  `Papers.arxiv_2111_08262.multiCornerFreeNumber`,
  `Papers.arxiv_2111_08262.multiCornerColoringNumber`: `k`-dimensional corner hypergraphs and
  parameters, together with `multiCornerFreeNumber_pi_eq_indepNum_strongPow`.
* `Papers.arxiv_2111_08262.capSetHypergraph`, `Papers.arxiv_2111_08262.evalFun`,
  `Papers.arxiv_2111_08262.evalNOFComplexity`: cap set hypergraph and NOF `Eval` complexity.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 2.1 (L975-1002), Lemma 14
  (`\label{lem:corner_indep_set}`, L1003-1012), Example 15 (L1015-1021), L1022, L1042, L1085-1086,
  and Remark 20 (`\label{rem:multiplayer}`, L1119-1133).
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology

/-! ### `2`-dimensional corner hypergraph, `r_{\angle}(G)`, and Lemma 14 -/

/-- The directed `3`-uniform corner hypergraph `H_{\cor, G}` on vertex set `G × G`, with edges
`((g₁, g₂), (g₁ + d, g₂), (g₁, g₂ + d))` for `d ≠ 0`. -/
def cornerHypergraph (G : Type*) [AddCommGroup G] : DirectedHypergraph 3 (G × G) where
  edges := {e | ∃ (g₁ g₂ d : G), d ≠ 0 ∧ e = ![(g₁, g₂), (g₁ + d, g₂), (g₁, g₂ + d)]}

lemma cornerHypergraph_edges (G : Type*) [AddCommGroup G] :
    (cornerHypergraph G).edges =
      {e | ∃ (g₁ g₂ d : G), d ≠ 0 ∧ e = ![(g₁, g₂), (g₁ + d, g₂), (g₁, g₂ + d)]} := by
  rfl

@[simp]
lemma mem_cornerHypergraph_edges_iff {G : Type*} [AddCommGroup G] {e : Fin 3 → G × G} :
    e ∈ (cornerHypergraph G).edges ↔
      ∃ (g₁ g₂ d : G), d ≠ 0 ∧ e = ![(g₁, g₂), (g₁ + d, g₂), (g₁, g₂ + d)] := by
  rfl

/-- Independent sets of `cornerHypergraph G` coincide with Mathlib's `IsCornerFree` subsets of
`G × G`. -/
theorem isIndepSet_cornerHypergraph_iff {G : Type*} [AddCommGroup G] {S : Set (G × G)} :
    (cornerHypergraph G).IsIndepSet S ↔ IsCornerFree S := by
  rw [DirectedHypergraph.isIndepSet_iff]
  constructor
  · intro hind x₁ y₁ x₂ y₂ hcor
    by_contra hne
    have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hy : y₂ = y₁ + (x₂ - x₁) := by
      calc
        y₂ = x₁ + y₂ - x₁ := (add_sub_cancel_left x₁ y₂).symm
        _ = x₂ + y₁ - x₁ := by rw [hcor.add_eq_add]
        _ = y₁ + (x₂ - x₁) := by abel
    have hx : x₂ = x₁ + (x₂ - x₁) := (add_sub_cancel x₁ x₂).symm
    have hedge : ![(x₁, y₁), (x₁ + (x₂ - x₁), y₁), (x₁, y₁ + (x₂ - x₁))] ∈
        (cornerHypergraph G).edges := by
      rw [mem_cornerHypergraph_edges_iff]
      exact ⟨x₁, y₁, x₂ - x₁, hd, rfl⟩
    obtain ⟨i, hi⟩ := hind _ hedge
    fin_cases i
    · exact hi hcor.fst_fst_mem
    · exact hi (hx ▸ hcor.snd_fst_mem)
    · exact hi (hy ▸ hcor.fst_snd_mem)
  · rintro hcf e he
    rw [mem_cornerHypergraph_edges_iff] at he
    rcases he with ⟨g₁, g₂, d, hd, rfl⟩
    by_contra hall
    push Not at hall
    have h0 : (g₁, g₂) ∈ S := hall 0
    have h1 : (g₁ + d, g₂) ∈ S := hall 1
    have h2 : (g₁, g₂ + d) ∈ S := hall 2
    have hcor : IsCorner S g₁ g₂ (g₁ + d) (g₂ + d) := ⟨h0, h2, h1, by abel⟩
    have heq := hcf hcor
    exact hd (by simpa using congr_arg (fun x ↦ x - g₁) heq.symm)

/-- Maximum size `r_{\angle}(G)` of a corner-free subset of `G × G`. -/
noncomputable def cornerFreeNumber (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset (G × G), S.card = s ∧ IsCornerFree (S : Set (G × G))}

lemma cornerFreeNumber_def (G : Type*) [AddCommGroup G] :
    cornerFreeNumber G =
      sSup {s : ℕ | ∃ S : Finset (G × G), S.card = s ∧ IsCornerFree (S : Set (G × G))} := by
  rfl

/-- `r_{\angle}(G)` equals the independence number `\alpha(H_{\cor, G})`. -/
theorem cornerFreeNumber_eq_indepNum (G : Type*) [AddCommGroup G] :
    cornerFreeNumber G = (cornerHypergraph G).indepNum := by
  simp only [cornerFreeNumber_def, DirectedHypergraph.indepNum_def, isIndepSet_cornerHypergraph_iff]

/-- Every finite abelian group `G` satisfies `1 ≤ r_{\angle}(G) ≤ |G|^2`. -/
theorem one_le_cornerFreeNumber_and_le_card_sq (G : Type*) [AddCommGroup G] [Fintype G] :
    1 ≤ cornerFreeNumber G ∧ cornerFreeNumber G ≤ Fintype.card G ^ 2 := by
  rw [cornerFreeNumber_eq_indepNum]
  refine ⟨?_, ?_⟩
  · have hsingle : (cornerHypergraph G).IsIndepSet
        (({(0, 0)} : Finset (G × G)) : Set (G × G)) := by
      rw [isIndepSet_cornerHypergraph_iff, Finset.coe_singleton]
      exact isCornerFree_singleton (0, 0)
    simpa using DirectedHypergraph.card_le_indepNum hsingle
  · simpa [sq] using (cornerHypergraph G).indepNum_le_card

/-- Canonical isomorphism `H_{\cor, G^n} \cong H_{\cor, G}^{\boxtimes n}` for `G^n = Fin n → G`. -/
def cornerHypergraphPiIso (G : Type*) [AddCommGroup G] (n : ℕ) :
    (cornerHypergraph (Fin n → G)).Iso ((cornerHypergraph G).strongPow n) where
  toEquiv :=
    { toFun := fun p j ↦ (p.1 j, p.2 j)
      invFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  mem_edges_iff e := by
    rw [DirectedHypergraph.mem_strongPow_edges_iff, mem_cornerHypergraph_edges_iff]
    constructor
    · rintro ⟨hall, j₀, hj₀⟩
      let g₁ : Fin n → G := fun j ↦ (e 0).1 j
      let g₂ : Fin n → G := fun j ↦ (e 0).2 j
      let d : Fin n → G := fun j ↦ (e 1).1 j - (e 0).1 j
      have hcoord : ∀ j : Fin n,
          (e 0).1 j = g₁ j ∧ (e 0).2 j = g₂ j ∧
          (e 1).1 j = g₁ j + d j ∧ (e 1).2 j = g₂ j ∧
          (e 2).1 j = g₁ j ∧ (e 2).2 j = g₂ j + d j := by
        intro j
        have hj := hall j
        rw [DirectedHypergraph.mem_adjSupport_iff, mem_cornerHypergraph_edges_iff] at hj
        rcases hj with ⟨x, y, dj, -, hje⟩ | ⟨⟨x, y⟩, hje⟩
        · have h0 := congr_fun hje 0
          have h1 := congr_fun hje 1
          have h2 := congr_fun hje 2
          simp only [Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Function.comp_apply,
            Prod.mk.injEq] at h0 h1 h2
          have hdj : d j = dj := by
            dsimp only [d]
            rw [h1.1, h0.1, add_sub_cancel_left]
          dsimp only [g₁, g₂]
          rw [hdj, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have h0 := congr_fun hje 0
          have h1 := congr_fun hje 1
          have h2 := congr_fun hje 2
          simp only [Equiv.coe_fn_mk, Function.comp_apply, Prod.mk.injEq] at h0 h1 h2
          have hdj : d j = 0 := by
            dsimp only [d]
            rw [h1.1, h0.1, sub_self]
          dsimp only [g₁, g₂]
          rw [hdj, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, add_zero, add_zero]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hd_ne : d ≠ 0 := by
        rw [mem_cornerHypergraph_edges_iff] at hj₀
        rcases hj₀ with ⟨x, y, dj, hdj_ne, hje⟩
        intro hd0
        have h0 := congr_fun hje 0
        have h1 := congr_fun hje 1
        simp only [Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Function.comp_apply, Prod.mk.injEq] at h0 h1
        have hdj_eq : d j₀ = dj := by
          dsimp only [d]
          rw [h1.1, h0.1, add_sub_cancel_left]
        exact hdj_ne (hdj_eq ▸ congr_fun hd0 j₀)
      refine ⟨g₁, g₂, d, hd_ne, ?_⟩
      ext i : 1
      fin_cases i
      · ext j <;> simp [(hcoord j).1, (hcoord j).2.1]
      · ext j <;> simp [(hcoord j).2.2.1, (hcoord j).2.2.2.1]
      · ext j <;> simp [(hcoord j).2.2.2.2.1, (hcoord j).2.2.2.2.2]
    · rintro ⟨g₁, g₂, d, hd, rfl⟩
      have hd_ex : ∃ j : Fin n, d j ≠ 0 := by
        by_contra hall0
        push Not at hall0
        exact hd (funext hall0)
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [DirectedHypergraph.mem_adjSupport_iff, mem_cornerHypergraph_edges_iff]
        by_cases hdj : d j = 0
        · refine Or.inr ⟨(g₁ j, g₂ j), ?_⟩
          ext i <;> fin_cases i <;> simp [hdj]
        · refine Or.inl ⟨g₁ j, g₂ j, d j, hdj, ?_⟩
          ext i <;> fin_cases i <;> rfl
      · obtain ⟨j₀, hdj₀⟩ := hd_ex
        refine ⟨j₀, ?_⟩
        rw [mem_cornerHypergraph_edges_iff]
        refine ⟨g₁ j₀, g₂ j₀, d j₀, hdj₀, ?_⟩
        ext i <;> fin_cases i <;> rfl

/-- Lemma 14 (`\label{lem:corner_indep_set}`): for every additive commutative group `G` and
`n : ℕ`, `r_{\angle}(G^n) = \alpha(H_{\cor, G}^{\boxtimes n})`. -/
theorem cornerFreeNumber_pi_eq_indepNum_strongPow (G : Type*) [AddCommGroup G] (n : ℕ) :
    cornerFreeNumber (Fin n → G) = ((cornerHypergraph G).strongPow n).indepNum := by
  rw [cornerFreeNumber_eq_indepNum]
  exact (cornerHypergraphPiIso G n).indepNum_eq

/-- Asymptotic growth consequence of Lemma 14 (L1011):
`r_{\angle}(G^n)^{1/n} \to \Theta(H_{\cor, G})` as `n \to \infty`. -/
theorem tendsto_cornerFreeNumber_pi_rpow (G : Type*) [AddCommGroup G] [Finite G] :
    Tendsto (fun n : ℕ ↦ (cornerFreeNumber (Fin n → G) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (cornerHypergraph G).shannonCapacity) := by
  simp_rw [cornerFreeNumber_pi_eq_indepNum_strongPow]
  exact tendsto_indepNum_strongPow_rpow (by decide) (cornerHypergraph G)

/-! ### Example 15: `H_{\cor, \mathbb{F}_2}` on `Fin 4` -/

/-- The vertex bijection `(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,0) ↦ 2`, `(1,1) ↦ 3` of Example 15. -/
def f2PairEquiv : ZMod 2 × ZMod 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 := ZMod.val_lt p.1
    have h2 := ZMod.val_lt p.2
    omega⟩
  invFun i := ((i.val / 2 : ℕ), (i.val % 2 : ℕ))
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  right_inv i := by
    fin_cases i <;> decide

/-- Explicit `4`-vertex representation of `H_{\cor, \mathbb{F}_2}` from Example 15 (L1020), with
edges `{(0,2,1), (1,3,0), (2,0,3), (3,1,2)}`. -/
def f2CornerHypergraphFin4 : DirectedHypergraph 3 (Fin 4) where
  edges := {![0, 2, 1], ![1, 3, 0], ![2, 0, 3], ![3, 1, 2]}

@[simp]
lemma mem_f2CornerHypergraphFin4_edges_iff {e : Fin 3 → Fin 4} :
    e ∈ f2CornerHypergraphFin4.edges ↔
      e = ![0, 2, 1] ∨ e = ![1, 3, 0] ∨ e = ![2, 0, 3] ∨ e = ![3, 1, 2] := by
  simp [f2CornerHypergraphFin4]

/-- Example 15 (L1015-1021): `cornerHypergraph (ZMod 2)` is isomorphic to `f2CornerHypergraphFin4`
via `f2PairEquiv`. -/
def cornerHypergraphZModTwoIso :
    (cornerHypergraph (ZMod 2)).Iso f2CornerHypergraphFin4 where
  toEquiv := f2PairEquiv
  mem_edges_iff e := by
    rw [mem_f2CornerHypergraphFin4_edges_iff, mem_cornerHypergraph_edges_iff]
    constructor
    · rintro (h | h | h | h)
      · refine ⟨0, 0, 1, by decide, ?_⟩
        ext i : 1
        fin_cases i <;>
          exact f2PairEquiv.injective ((congr_fun h _).trans (by decide))
      · refine ⟨0, 1, 1, by decide, ?_⟩
        ext i : 1
        fin_cases i <;>
          exact f2PairEquiv.injective ((congr_fun h _).trans (by decide))
      · refine ⟨1, 0, 1, by decide, ?_⟩
        ext i : 1
        fin_cases i <;>
          exact f2PairEquiv.injective ((congr_fun h _).trans (by decide))
      · refine ⟨1, 1, 1, by decide, ?_⟩
        ext i : 1
        fin_cases i <;>
          exact f2PairEquiv.injective ((congr_fun h _).trans (by decide))
    · rintro ⟨g₁, g₂, d, hd, rfl⟩
      have hd1 : d = 1 := by
        fin_cases d
        · exact False.elim (hd rfl)
        · rfl
      subst hd1
      fin_cases g₁ <;> fin_cases g₂
      · refine Or.inl ?_; ext i; fin_cases i <;> decide
      · refine Or.inr (Or.inl ?_); ext i; fin_cases i <;> decide
      · refine Or.inr (Or.inr (Or.inl ?_)); ext i; fin_cases i <;> decide
      · refine Or.inr (Or.inr (Or.inr ?_)); ext i; fin_cases i <;> decide

/-! ### Corner-coloring numbers, `k`-dimensional corners, cap sets, and NOF `Eval` -/

/-- Minimum number of colors `c_{\angle}(G)` needed to color `G × G` with no monochromatic
nontrivial corner. -/
noncomputable def cornerColoringNumber (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {c : ℕ | ∃ col : G × G → Fin c, ∀ i : Fin c, IsCornerFree {p | col p = i}}

lemma cornerColoringNumber_def (G : Type*) [AddCommGroup G] :
    cornerColoringNumber G =
      sInf {c : ℕ | ∃ col : G × G → Fin c, ∀ i : Fin c, IsCornerFree {p | col p = i}} := by
  rfl

/-- A subset `S ⊆ (Fin k → G)` is `k`-dimensional corner-free if it contains no `(k + 1)`-point
corner `{x, x + d e_1, ..., x + d e_k}` with `d ≠ 0`. -/
def IsMultiCornerFree (k : ℕ) {G : Type*} [AddCommGroup G] (S : Set (Fin k → G)) : Prop :=
  ∀ (x : Fin k → G) (d : G), d ≠ 0 → x ∈ S →
    ∃ i : Fin k, (fun j : Fin k ↦ if j = i then x j + d else x j) ∉ S

lemma isMultiCornerFree_def (k : ℕ) {G : Type*} [AddCommGroup G] (S : Set (Fin k → G)) :
    IsMultiCornerFree k S = ∀ (x : Fin k → G) (d : G), d ≠ 0 → x ∈ S →
      ∃ i : Fin k, (fun j : Fin k ↦ if j = i then x j + d else x j) ∉ S := by
  rfl

@[simp]
lemma isMultiCornerFree_iff {k : ℕ} {G : Type*} [AddCommGroup G] {S : Set (Fin k → G)} :
    IsMultiCornerFree k S ↔ ∀ (x : Fin k → G) (d : G), d ≠ 0 → x ∈ S →
      ∃ i : Fin k, (fun j : Fin k ↦ if j = i then x j + d else x j) ∉ S := by
  rfl

/-- The directed `(k + 1)`-uniform hypergraph `H_{k, \cor, G}` for `k`-dimensional corners over
`G`. -/
def multiCornerHypergraph (k : ℕ) (G : Type*) [AddCommGroup G] :
    DirectedHypergraph (k + 1) (Fin k → G) where
  edges := {e | ∃ (x : Fin k → G) (d : G), d ≠ 0 ∧
    e = Fin.cons x (fun i : Fin k ↦ fun j : Fin k ↦ if j = i then x j + d else x j)}

lemma multiCornerHypergraph_edges (k : ℕ) (G : Type*) [AddCommGroup G] :
    (multiCornerHypergraph k G).edges = {e | ∃ (x : Fin k → G) (d : G), d ≠ 0 ∧
      e = Fin.cons x (fun i : Fin k ↦ fun j : Fin k ↦ if j = i then x j + d else x j)} := by
  rfl

@[simp]
lemma mem_multiCornerHypergraph_edges_iff {k : ℕ} {G : Type*} [AddCommGroup G]
    {e : Fin (k + 1) → Fin k → G} :
    e ∈ (multiCornerHypergraph k G).edges ↔ ∃ (x : Fin k → G) (d : G), d ≠ 0 ∧
      e = Fin.cons x (fun i : Fin k ↦ fun j : Fin k ↦ if j = i then x j + d else x j) := by
  rfl

/-- Independent sets of `multiCornerHypergraph k G` coincide with `IsMultiCornerFree k` subsets. -/
theorem isIndepSet_multiCornerHypergraph_iff {k : ℕ} {G : Type*} [AddCommGroup G]
    {S : Set (Fin k → G)} :
    (multiCornerHypergraph k G).IsIndepSet S ↔ IsMultiCornerFree k S := by
  rw [DirectedHypergraph.isIndepSet_iff, isMultiCornerFree_iff]
  constructor
  · intro hind x d hd hx
    have hedge : Fin.cons x (fun i : Fin k ↦ fun j : Fin k ↦ if j = i then x j + d else x j) ∈
        (multiCornerHypergraph k G).edges := by
      rw [mem_multiCornerHypergraph_edges_iff]
      exact ⟨x, d, hd, rfl⟩
    obtain ⟨i, hi⟩ := hind _ hedge
    refine Fin.cases (fun h0 ↦ False.elim (h0 hx)) (fun j hj ↦ ⟨j, hj⟩) i hi
  · intro hcf e he
    rw [mem_multiCornerHypergraph_edges_iff] at he
    rcases he with ⟨x, d, hd, rfl⟩
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := hcf x d hd hx
      exact ⟨i.succ, hi⟩
    · exact ⟨0, hx⟩

/-- Maximum size `r_{k, \angle}(G)` of a `k`-dimensional corner-free subset of `Fin k → G`. -/
noncomputable def multiCornerFreeNumber (k : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {s : ℕ | ∃ S : Finset (Fin k → G), S.card = s ∧ IsMultiCornerFree k (S : Set (Fin k → G))}

lemma multiCornerFreeNumber_def (k : ℕ) (G : Type*) [AddCommGroup G] :
    multiCornerFreeNumber k G =
      sSup {s : ℕ | ∃ S : Finset (Fin k → G),
        S.card = s ∧ IsMultiCornerFree k (S : Set (Fin k → G))} := by
  rfl

/-- `r_{k, \angle}(G)` equals the independence number `\alpha(H_{k, \cor, G})`. -/
theorem multiCornerFreeNumber_eq_indepNum (k : ℕ) (G : Type*) [AddCommGroup G] :
    multiCornerFreeNumber k G = (multiCornerHypergraph k G).indepNum := by
  simp only [multiCornerFreeNumber_def, DirectedHypergraph.indepNum_def,
    isIndepSet_multiCornerHypergraph_iff]

/-- Canonical isomorphism `H_{k, \cor, G^n} \cong H_{k, \cor, G}^{\boxtimes n}` for `k ≥ 1`. -/
def multiCornerHypergraphPiIso {k : ℕ} (hk : 1 ≤ k) (G : Type*) [AddCommGroup G] (n : ℕ) :
    (multiCornerHypergraph k (Fin n → G)).Iso ((multiCornerHypergraph k G).strongPow n) where
  toEquiv :=
    { toFun := fun f r j ↦ f j r
      invFun := fun g j r ↦ g r j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  mem_edges_iff e := by
    rw [DirectedHypergraph.mem_strongPow_edges_iff, mem_multiCornerHypergraph_edges_iff]
    have j0 : Fin k := ⟨0, hk⟩
    constructor
    · rintro ⟨hall, r₀, hr₀⟩
      let x : Fin k → Fin n → G := e 0
      let d : Fin n → G := fun r ↦ e j0.succ j0 r - e 0 j0 r
      have hcoord : ∀ r : Fin n,
          (fun m : Fin (k + 1) ↦ fun j : Fin k ↦ e m j r) =
            Fin.cons (fun j ↦ x j r)
              (fun i : Fin k ↦ fun j : Fin k ↦ if j = i then x j r + d r else x j r) := by
        intro r
        have hr := hall r
        rw [DirectedHypergraph.mem_adjSupport_iff, mem_multiCornerHypergraph_edges_iff] at hr
        rcases hr with ⟨xr, dr, -, hre⟩ | ⟨vr, hre⟩
        · have h0 : (fun j : Fin k ↦ e 0 j r) = xr := by
            simpa [Equiv.coe_fn_mk] using congr_fun hre 0
          have hdr : d r = dr := by
            have hj0 := congr_fun (congr_fun hre j0.succ) j0
            simp only [Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply, ite_true] at hj0
            have hx0 : e 0 j0 r = xr j0 := congr_fun h0 j0
            dsimp only [d]
            rw [hj0, hx0, add_sub_cancel_left]
          ext m j
          refine Fin.cases ?_ (fun i ↦ ?_) m
          · rfl
          · have hi := congr_fun (congr_fun hre i.succ) j
            simp only [Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply] at hi
            have hxj : x j r = xr j := congr_fun h0 j
            simp only [Fin.cons_succ, hi, hdr, hxj]
        · have h0 : ∀ m : Fin (k + 1), (fun j : Fin k ↦ e m j r) = vr :=
            fun m ↦ by simpa [Equiv.coe_fn_mk] using congr_fun hre m
          have hdr : d r = 0 := by
            dsimp only [d]
            rw [congr_fun (h0 j0.succ) j0, congr_fun (h0 0) j0, sub_self]
          ext m j
          refine Fin.cases ?_ (fun i ↦ ?_) m
          · rfl
          · simp only [Fin.cons_succ, hdr, add_zero, ite_self]
            exact (congr_fun (h0 i.succ) j).trans (congr_fun (h0 0) j).symm
      have hd_ne : d ≠ 0 := by
        rw [mem_multiCornerHypergraph_edges_iff] at hr₀
        rcases hr₀ with ⟨xr, dr, hdr_ne, hre⟩
        intro hd0
        have h0 : e 0 j0 r₀ = xr j0 := by
          simpa [Equiv.coe_fn_mk] using congr_fun (congr_fun hre 0) j0
        have h1 : e j0.succ j0 r₀ = xr j0 + dr := by
          simpa [Equiv.coe_fn_mk] using congr_fun (congr_fun hre j0.succ) j0
        have hdr_eq : d r₀ = dr := by
          dsimp only [d]
          rw [h1, h0, add_sub_cancel_left]
        exact hdr_ne (hdr_eq ▸ congr_fun hd0 r₀)
      refine ⟨x, d, hd_ne, ?_⟩
      ext m j r
      have hm := congr_fun (congr_fun (hcoord r) m) j
      refine Fin.cases ?_ (fun i ↦ ?_) m hm
      · intro _; rfl
      · intro hmi
        simpa [Pi.add_apply, apply_ite (fun f : Fin n → G ↦ f r)] using hmi
    · rintro ⟨x, d, hd, rfl⟩
      have hd_ex : ∃ r : Fin n, d r ≠ 0 := by
        by_contra hall0
        push Not at hall0
        exact hd (funext hall0)
      refine ⟨fun r ↦ ?_, ?_⟩
      · rw [DirectedHypergraph.mem_adjSupport_iff, mem_multiCornerHypergraph_edges_iff]
        by_cases hdr : d r = 0
        · refine Or.inr ⟨fun j ↦ x j r, ?_⟩
          ext m j
          refine Fin.cases rfl (fun i ↦ ?_) m
          simp only [Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply]
          split_ifs <;> simp [hdr]
        · refine Or.inl ⟨fun j ↦ x j r, d r, hdr, ?_⟩
          ext m j
          refine Fin.cases rfl (fun i ↦ ?_) m
          simp only [Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply]
          split_ifs <;> rfl
      · obtain ⟨r₀, hdr₀⟩ := hd_ex
        refine ⟨r₀, ?_⟩
        rw [mem_multiCornerHypergraph_edges_iff]
        refine ⟨fun j ↦ x j r₀, d r₀, hdr₀, ?_⟩
        ext m j
        refine Fin.cases rfl (fun i ↦ ?_) m
        simp only [Equiv.coe_fn_mk, Fin.cons_succ, Function.comp_apply]
        split_ifs <;> rfl

/-- `r_{k, \angle}(G^n) = \alpha(H_{k, \cor, G}^{\boxtimes n})` for `k ≥ 1`. -/
theorem multiCornerFreeNumber_pi_eq_indepNum_strongPow {k : ℕ} (hk : 1 ≤ k) (G : Type*)
    [AddCommGroup G] (n : ℕ) :
    multiCornerFreeNumber k (Fin n → G) = ((multiCornerHypergraph k G).strongPow n).indepNum := by
  rw [multiCornerFreeNumber_eq_indepNum]
  exact (multiCornerHypergraphPiIso hk G n).indepNum_eq

/-- Minimum number of colors `c_{k, \angle}(G)` needed to color `Fin k → G` with no monochromatic
`k`-dimensional corner. -/
noncomputable def multiCornerColoringNumber (k : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {c : ℕ | ∃ col : (Fin k → G) → Fin c, ∀ i : Fin c, IsMultiCornerFree k {p | col p = i}}

lemma multiCornerColoringNumber_def (k : ℕ) (G : Type*) [AddCommGroup G] :
    multiCornerColoringNumber k G =
      sInf {c : ℕ | ∃ col : (Fin k → G) → Fin c,
        ∀ i : Fin c, IsMultiCornerFree k {p | col p = i}} := by
  rfl

/-- The undirected `3`-uniform cap set hypergraph `H_{\capset}` on `ZMod 3`, whose hyperedges are
the `6` permutations of `{0, 1, 2}` (the injective `3`-tuples in `ZMod 3`). -/
def capSetHypergraph : DirectedHypergraph 3 (ZMod 3) where
  edges := {e | Function.Injective e}

lemma capSetHypergraph_edges : capSetHypergraph.edges = {e | Function.Injective e} := by rfl

@[simp]
lemma mem_capSetHypergraph_edges_iff {e : Fin 3 → ZMod 3} :
    e ∈ capSetHypergraph.edges ↔ Function.Injective e := by
  rfl

/-- `H_{\capset}` is symmetric under all permutations of its `3` coordinates. -/
theorem isSymmetric_capSetHypergraph : capSetHypergraph.IsSymmetric := by
  rw [DirectedHypergraph.isSymmetric_iff]
  intro e σ he
  rw [mem_capSetHypergraph_edges_iff] at he ⊢
  exact he.comp σ.injective

/-- The `k`-party `Eval` Boolean function on an additive commutative monoid `G`, outputting `true`
on `(x_0, ..., x_{k-1})` iff `x_0 + ... + x_{k-1} = 0`. -/
noncomputable def evalFun (k : ℕ) (G : Type*) [AddCommMonoid G] (x : Fin k → G) : Bool := by
  classical exact decide (∑ i : Fin k, x i = 0)

lemma evalFun_def (k : ℕ) (G : Type*) [AddCommMonoid G] (x : Fin k → G) :
    evalFun k G x = by classical exact decide (∑ i : Fin k, x i = 0) := by
  rfl

@[simp]
lemma evalFun_eq_true_iff {k : ℕ} {G : Type*} [AddCommMonoid G] {x : Fin k → G} :
    evalFun k G x = true ↔ ∑ i : Fin k, x i = 0 := by
  classical simp [evalFun]

@[simp]
lemma evalFun_eq_false_iff {k : ℕ} {G : Type*} [AddCommMonoid G] {x : Fin k → G} :
    evalFun k G x = false ↔ ∑ i : Fin k, x i ≠ 0 := by
  classical simp [evalFun]

/-- Deterministic `k`-player number-on-the-forehead communication complexity `D_k(\mathsf{Eval}_G)`
of `evalFun k G`, defined via `CommunicationComplexity.nofComplexity`. -/
noncomputable def evalNOFComplexity (k : ℕ) (G : Type*) [AddCommMonoid G] : ℕ :=
  CommunicationComplexity.nofComplexity (evalFun k G)

lemma evalNOFComplexity_def (k : ℕ) (G : Type*) [AddCommMonoid G] :
    evalNOFComplexity k G = CommunicationComplexity.nofComplexity (evalFun k G) := by
  rfl

end Papers.arxiv_2111_08262
