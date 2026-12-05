module

/- Source paper attribution (adapted work):
Authors: Nolan Faught, Mark Kempton, Adam Knudson.
Title: A 1-Separation Formula for the Graph Kemeny Constant and Braess Edges.
Source: arXiv:2108.01061v1 (dated 2021-08-02), https://arxiv.org/abs/2108.01061v1.
Copyright (c) 2021 Nolan Faught, Mark Kempton, Adam Knudson.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty
  (CC BY 4.0 Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated adapted work modified from the
  original preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2108_01061.OneSeparation

/-!
# Applications of the 1-Separation Formula: Barbell Graphs and Tree Extremality

Formalization of Section 3 (canonical effective resistances, Kemeny constants, and vertex moments
of `K_n`, `P_n`, and `S_n`; barbell graphs `B(k, a, b, c)` and exact formulas for 1-connected
barbells `B(1, a, b, c)`; and path-graph extremality for vertex moments and Kemeny's constant
among finite trees) of Faught, Kempton, and Knudson, *A 1-Separation Formula for the Graph Kemeny
Constant and Braess Edges* (`arXiv:2108.01061v1`, dated 2021-08-02).

## Main declarations

- **Canonical effective resistances, moments, and Kemeny constants**:
  `Papers.arxiv_2108_01061.effectiveResistance_top_of_ne`,
  `Papers.arxiv_2108_01061.effectiveResistance_pathGraph_eq_dist`,
  `Papers.arxiv_2108_01061.kemenyConstant_completeGraph`,
  `Papers.arxiv_2108_01061.moment_completeGraph`,
  `Papers.arxiv_2108_01061.kemenyConstant_pathGraph_fin`,
  `Papers.arxiv_2108_01061.moment_pathGraph_fin`,
  `Papers.arxiv_2108_01061.kemenyConstant_starGraph_fin`,
  `Papers.arxiv_2108_01061.moment_starGraph_fin_zero`.
- **Barbell graphs and 1-sum chain decomposition**:
  `Papers.arxiv_2108_01061.barbellGraph`,
  `Papers.arxiv_2108_01061.instDecidableRelBarbellGraphAdj`,
  `Papers.arxiv_2108_01061.card_verts_barbellGraph`,
  `Papers.arxiv_2108_01061.connected_barbellGraph`,
  `Papers.arxiv_2108_01061.barbellChainVert`, `Papers.arxiv_2108_01061.barbellChainGraph`,
  `Papers.arxiv_2108_01061.instDecidableRelBarbellChainGraphAdj`,
  `Papers.arxiv_2108_01061.barbellChainAttachL`, `Papers.arxiv_2108_01061.barbellChainAttachR`,
  `Papers.arxiv_2108_01061.barbellOneChainEquiv`, `Papers.arxiv_2108_01061.barbellOneChainIso`,
  `Papers.arxiv_2108_01061.card_edgeFinset_barbellGraph_one`.
- **Closed formulas for 1-connected barbell graphs**:
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_one`,
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_big`,
  `Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_biggest`.
- **Path-graph extremality among finite trees**:
  `Papers.arxiv_2108_01061.IsTree.moment_le_pathGraph`,
  `Papers.arxiv_2108_01061.IsTree.kemenyConstant_le_pathGraph`.
- **Concrete verification witnesses**:
  `Papers.arxiv_2108_01061.barbellGraph_six_witness`,
  `Papers.arxiv_2108_01061.barbellGraph_nine_witness`,
  `Papers.arxiv_2108_01061.barbellGraph_three_witness`,
  `Papers.arxiv_2108_01061.starGraph_five_vs_pathGraph_five_witness`.

## Source correspondence

* `main.tex` (lines 584–892):
  - §3 (`584–603`): `prop:someresistances` (`Papers.arxiv_2108_01061.effectiveResistance_top_of_ne`,
    `Papers.arxiv_2108_01061.effectiveResistance_pathGraph_eq_dist`), `prop:somekemenys`
    (`Papers.arxiv_2108_01061.kemenyConstant_completeGraph`,
    `Papers.arxiv_2108_01061.moment_completeGraph`,
    `Papers.arxiv_2108_01061.kemenyConstant_pathGraph_fin`,
    `Papers.arxiv_2108_01061.moment_pathGraph_fin`,
    `Papers.arxiv_2108_01061.kemenyConstant_starGraph_fin`,
    `Papers.arxiv_2108_01061.moment_starGraph_fin_zero`).
  - §3.1 (`605–848`): `sec:barbell` (`Papers.arxiv_2108_01061.barbellGraph`,
    `Papers.arxiv_2108_01061.barbellOneChainIso`),
    `thm:barbell` (`Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_one`),
    `cor:bigbarbell` (`Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_big`),
    `cor:biggestbarbell` (`Papers.arxiv_2108_01061.kemenyConstant_barbellGraph_biggest`).
  - §3.2 (`849–891`): `lem:pathmaxmoment` (`Papers.arxiv_2108_01061.IsTree.moment_le_pathGraph`),
    `thm:pathmax` (`Papers.arxiv_2108_01061.IsTree.kemenyConstant_le_pathGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2108_01061

open SimpleGraph

/-! ### 1. Canonical Effective Resistances, Moments, and Kemeny Constants -/

section CanonicalValues

/-- Unit effective resistance between distinct vertices `i ≠ j` of `K_n` equals `2 / n`. -/
theorem effectiveResistance_top_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (⊤ : SimpleGraph (Fin n)).effectiveResistance 1 i j = 2 / (n : ℝ) :=
  effectiveResistance_top hij

/-- Unit effective resistance in the path graph `P_n` equals the shortest-path graph distance. -/
theorem effectiveResistance_pathGraph_eq_dist {n : ℕ} (i j : Fin n) :
    (pathGraph n).effectiveResistance 1 i j = ((pathGraph n).dist i j : ℝ) :=
  (isTree_pathGraph.mpr i.pos.ne').effectiveResistance_eq_dist i j

/-- Kemeny's constant of the complete graph `K_n` (`1 ≤ n`) equals `(n - 1) ^ 2 / n`. -/
theorem kemenyConstant_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).kemenyConstant = ((n : ℝ) - 1) ^ 2 / (n : ℝ) :=
  kemenyConstant_top hn

/-- Vertex moment at any vertex `j` of `K_n` equals `2 * (n - 1) ^ 2 / n`. -/
theorem moment_completeGraph {n : ℕ} (j : Fin n) :
    (⊤ : SimpleGraph (Fin n)).moment j = 2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) :=
  moment_top j

/-- Kemeny's constant of the path graph `P_n` (`2 ≤ n`) equals `(2 * n ^ 2 - 4 * n + 3) / 6`. -/
theorem kemenyConstant_pathGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).kemenyConstant = (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 3) / 6 :=
  kemenyConstant_pathGraph hn

/-- Vertex moment at vertex `j` of the path graph `P_n` equals `(n - 1 - j) ^ 2 + j ^ 2`. -/
theorem moment_pathGraph_fin {n : ℕ} (j : Fin n) :
    (pathGraph n).moment j = ((n : ℝ) - 1 - (j : ℝ)) ^ 2 + (j : ℝ) ^ 2 :=
  moment_pathGraph j

/-- Kemeny's constant of the star graph `S_n` (`2 ≤ n`) centered at `0` equals `n - 3 / 2`. -/
theorem kemenyConstant_starGraph_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (starGraph (0 : Fin n)).kemenyConstant = (n : ℝ) - 3 / 2 := by
  simpa using kemenyConstant_starGraph (0 : Fin n) (by simpa using hn)

/-- Vertex moment at the center `0` of the star graph `S_n` (`1 ≤ n`, encoded as `[NeZero n]`)
equals `n - 1`. -/
theorem moment_starGraph_fin_zero {n : ℕ} [NeZero n] :
    (starGraph (0 : Fin n)).moment 0 = (n : ℝ) - 1 := by
  simpa using moment_starGraph_center (0 : Fin n)

end CanonicalValues

/-! ### 2. Barbell Graphs and 1-Sum Chain Decomposition -/

section BarbellDefs

/-- The barbell graph `B(k, a, b, c)` on `Fin k × Fin a ⊕ Fin b ⊕ Fin c` formed by `k` copies
of `P_a` glued at their left ends (`i = 0`) and right ends (`i = a - 1`) via `K_k` cliques,
together with a `K_b` clique joined to all left ends and a `K_c` clique joined to all right
ends. -/
def barbellGraph (k a b c : ℕ) : SimpleGraph (Fin k × Fin a ⊕ Fin b ⊕ Fin c) where
  Adj
    | .inl (l₁, i₁), .inl (l₂, i₂) =>
        (l₁ = l₂ ∧ (pathGraph a).Adj i₁ i₂) ∨
          (l₁ ≠ l₂ ∧ ((i₁.val = 0 ∧ i₂.val = 0) ∨ (i₁.val + 1 = a ∧ i₂.val + 1 = a)))
    | .inl (_, i), .inr (.inl _) => i.val = 0
    | .inl (_, i), .inr (.inr _) => i.val + 1 = a
    | .inr (.inl _), .inl (_, i) => i.val = 0
    | .inr (.inl u), .inr (.inl v) => u ≠ v
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inl (_, i) => i.val + 1 = a
    | .inr (.inr _), .inr (.inl _) => False
    | .inr (.inr u), .inr (.inr v) => u ≠ v
  symm := ⟨by
    rintro (⟨l₁, i₁⟩ | u₁ | v₁) (⟨l₂, i₂⟩ | u₂ | v₂) h
    · rcases h with ⟨rfl, hadj⟩ | ⟨hne, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · exact Or.inl ⟨rfl, hadj.symm⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨h1, h0⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inr ⟨h1, h0⟩⟩
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨l, i⟩ | u | v) h
    · rcases h with ⟨_, hadj⟩ | ⟨hne, _⟩
      · exact (pathGraph a).loopless.irrefl i hadj
      · exact hne rfl
    · exact h rfl
    · exact h rfl⟩

/-- Decidability of adjacency in `barbellGraph k a b c`. -/
scoped instance instDecidableRelBarbellGraphAdj (k a b c : ℕ) :
    DecidableRel (barbellGraph k a b c).Adj
  | .inl (l₁, i₁), .inl (l₂, i₂) => inferInstanceAs (Decidable
      ((l₁ = l₂ ∧ (pathGraph a).Adj i₁ i₂) ∨
        (l₁ ≠ l₂ ∧ ((i₁.val = 0 ∧ i₂.val = 0) ∨ (i₁.val + 1 = a ∧ i₂.val + 1 = a)))))
  | .inl (_, i), .inr (.inl _) => inferInstanceAs (Decidable (i.val = 0))
  | .inl (_, i), .inr (.inr _) => inferInstanceAs (Decidable (i.val + 1 = a))
  | .inr (.inl _), .inl (_, i) => inferInstanceAs (Decidable (i.val = 0))
  | .inr (.inl u), .inr (.inl v) => inferInstanceAs (Decidable (u ≠ v))
  | .inr (.inl _), .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inr _), .inl (_, i) => inferInstanceAs (Decidable (i.val + 1 = a))
  | .inr (.inr _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inr u), .inr (.inr v) => inferInstanceAs (Decidable (u ≠ v))

@[scoped simp]
theorem barbellGraph_adj_inl_inl (k a b c : ℕ) (l₁ l₂ : Fin k) (i₁ i₂ : Fin a) :
    (barbellGraph k a b c).Adj (.inl (l₁, i₁)) (.inl (l₂, i₂)) ↔
      (l₁ = l₂ ∧ (pathGraph a).Adj i₁ i₂) ∨
        (l₁ ≠ l₂ ∧ ((i₁.val = 0 ∧ i₂.val = 0) ∨ (i₁.val + 1 = a ∧ i₂.val + 1 = a))) :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inl_inr_inl (k a b c : ℕ) (l : Fin k) (i : Fin a) (u : Fin b) :
    (barbellGraph k a b c).Adj (.inl (l, i)) (.inr (.inl u)) ↔ i.val = 0 :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inl_inr_inr (k a b c : ℕ) (l : Fin k) (i : Fin a) (v : Fin c) :
    (barbellGraph k a b c).Adj (.inl (l, i)) (.inr (.inr v)) ↔ i.val + 1 = a :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inl_inl (k a b c : ℕ) (u : Fin b) (l : Fin k) (i : Fin a) :
    (barbellGraph k a b c).Adj (.inr (.inl u)) (.inl (l, i)) ↔ i.val = 0 :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inl_inr_inl (k a b c : ℕ) (u₁ u₂ : Fin b) :
    (barbellGraph k a b c).Adj (.inr (.inl u₁)) (.inr (.inl u₂)) ↔ u₁ ≠ u₂ :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inl_inr_inr (k a b c : ℕ) (u : Fin b) (v : Fin c) :
    (barbellGraph k a b c).Adj (.inr (.inl u)) (.inr (.inr v)) ↔ False :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inr_inl (k a b c : ℕ) (v : Fin c) (l : Fin k) (i : Fin a) :
    (barbellGraph k a b c).Adj (.inr (.inr v)) (.inl (l, i)) ↔ i.val + 1 = a :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inr_inr_inl (k a b c : ℕ) (v : Fin c) (u : Fin b) :
    (barbellGraph k a b c).Adj (.inr (.inr v)) (.inr (.inl u)) ↔ False :=
  Iff.rfl

@[scoped simp]
theorem barbellGraph_adj_inr_inr_inr_inr (k a b c : ℕ) (v₁ v₂ : Fin c) :
    (barbellGraph k a b c).Adj (.inr (.inr v₁)) (.inr (.inr v₂)) ↔ v₁ ≠ v₂ :=
  Iff.rfl

/-- Vertex count of `B(k, a, b, c)` equals `k * a + b + c`. -/
theorem card_verts_barbellGraph (k a b c : ℕ) :
    Fintype.card (Fin k × Fin a ⊕ Fin b ⊕ Fin c) = k * a + b + c := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_assoc]

/-- The barbell graph `B(k, a, b, c)` is connected whenever `1 ≤ k` and `1 ≤ a`. -/
theorem connected_barbellGraph (k a b c : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    (barbellGraph k a b c).Connected := by
  let l₀ : Fin k := ⟨0, hk⟩
  let i₀ : Fin a := ⟨0, ha⟩
  let i₁ : Fin a := ⟨a - 1, by omega⟩
  let root : Fin k × Fin a ⊕ Fin b ⊕ Fin c := .inl (l₀, i₀)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨root, fun x ↦ ?_⟩
  have hpath : ∀ (l : Fin k) (i : Fin a),
      (barbellGraph k a b c).Reachable (.inl (l, i₀)) (.inl (l, i)) := by
    intro l i
    let f : pathGraph a →g barbellGraph k a b c :=
      ⟨fun j ↦ .inl (l, j), fun hadj ↦ Or.inl ⟨rfl, hadj⟩⟩
    exact (preconnected_pathGraph a i₀ i).map f
  have hbridge : ∀ l : Fin k, (barbellGraph k a b c).Reachable root (.inl (l, i₀)) := by
    intro l
    by_cases hl : l = l₀
    · subst hl; exact .rfl
    · exact Adj.reachable (Or.inr ⟨Ne.symm hl, Or.inl ⟨rfl, rfl⟩⟩)
  rcases x with ⟨l, i⟩ | u | v
  · exact (hbridge l).trans (hpath l i)
  · exact Adj.reachable (by simp [root, i₀])
  · have hi₁ : (barbellGraph k a b c).Adj (.inl (l₀, i₁)) (.inr (.inr v)) := by
      simp [i₁]; omega
    exact (hpath l₀ i₁).trans (Adj.reachable hi₁)

/-- Vertex type family for the 3-summand 1-sum chain `K_{b+1} ⊕ P_a ⊕ K_{c+1}` of
`B(1, a, b, c)`. -/
abbrev barbellChainVert (a b c : ℕ) : ℕ → Type
  | 0 => Fin (b + 1)
  | 1 => Fin a
  | 2 => Fin (c + 1)
  | _ + 3 => Unit

@[instance_reducible]
private def fintypeBarbellChainVert (a b c : ℕ) :
    (i : ℕ) → Fintype (barbellChainVert a b c i)
  | 0 => inferInstanceAs (Fintype (Fin (b + 1)))
  | 1 => inferInstanceAs (Fintype (Fin a))
  | 2 => inferInstanceAs (Fintype (Fin (c + 1)))
  | _ + 3 => inferInstanceAs (Fintype Unit)

/-- Summand graph family `K_{b+1}, P_a, K_{c+1}` for the 3-summand 1-sum chain decomposition of
`B(1, a, b, c)`. -/
def barbellChainGraph (a b c : ℕ) : (i : ℕ) → SimpleGraph (barbellChainVert a b c i)
  | 0 => ⊤
  | 1 => pathGraph a
  | 2 => ⊤
  | _ + 3 => ⊥

theorem barbellChainGraph_zero (a b c : ℕ) :
    barbellChainGraph a b c 0 = (⊤ : SimpleGraph (Fin (b + 1))) := rfl

theorem barbellChainGraph_one (a b c : ℕ) :
    barbellChainGraph a b c 1 = pathGraph a := rfl

theorem barbellChainGraph_two (a b c : ℕ) :
    barbellChainGraph a b c 2 = (⊤ : SimpleGraph (Fin (c + 1))) := rfl

/-- Left attachment vertices for the 3-summand 1-sum chain `K_{b+1} ⊕ P_a ⊕ K_{c+1}`
(`1 ≤ a`). -/
def barbellChainAttachL (a b c : ℕ) (ha : 1 ≤ a) : (i : ℕ) → barbellChainVert a b c i
  | 0 => (0 : Fin (b + 1))
  | 1 => ⟨0, ha⟩
  | 2 => (0 : Fin (c + 1))
  | _ + 3 => ()

theorem barbellChainAttachL_zero (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachL a b c ha 0 = (0 : Fin (b + 1)) := rfl

theorem barbellChainAttachL_one (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachL a b c ha 1 = (⟨0, ha⟩ : Fin a) := rfl

theorem barbellChainAttachL_two (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachL a b c ha 2 = (0 : Fin (c + 1)) := rfl

/-- Right attachment vertices for the 3-summand 1-sum chain `K_{b+1} ⊕ P_a ⊕ K_{c+1}`
(`1 ≤ a`). -/
def barbellChainAttachR (a b c : ℕ) (ha : 1 ≤ a) : (i : ℕ) → barbellChainVert a b c i
  | 0 => (0 : Fin (b + 1))
  | 1 => ⟨a - 1, by omega⟩
  | 2 => (0 : Fin (c + 1))
  | _ + 3 => ()

theorem barbellChainAttachR_zero (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachR a b c ha 0 = (0 : Fin (b + 1)) := rfl

theorem barbellChainAttachR_one (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachR a b c ha 1 = (⟨a - 1, by omega⟩ : Fin a) := rfl

theorem barbellChainAttachR_two (a b c : ℕ) (ha : 1 ≤ a) :
    barbellChainAttachR a b c ha 2 = (0 : Fin (c + 1)) := rfl

private lemma barbellChain_right1_eq_inl_iff {a b c : ℕ} (ha : 1 ≤ a) (x : Fin (b + 1)) :
    Sum.inl x =
        chainRightVertex (barbellChainVert a b c)
          (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1 ↔
      a = 1 ∧ x = 0 := by
  rw [chainRightVertex_succ, chainRightVertex_zero, barbellChainAttachR_zero,
    barbellChainAttachL_one, barbellChainAttachR_one, inl_eq_oneSumInr_iff, Fin.ext_iff]
  simp only [and_congr_left_iff]
  intro _
  omega

private lemma barbellChain_right1_eq_inr_iff {a b c : ℕ} (ha : 1 ≤ a)
    (i : {i : Fin a // i ≠ barbellChainAttachL a b c ha 1}) :
    Sum.inr i =
        chainRightVertex (barbellChainVert a b c)
          (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1 ↔
      i.1.val + 1 = a := by
  rw [chainRightVertex_succ, chainRightVertex_zero, barbellChainAttachR_zero,
    barbellChainAttachR_one, inr_eq_oneSumInr_iff, Fin.ext_iff]
  dsimp only
  omega

private lemma barbellChain2_adj_inl_inl {a b c : ℕ} (ha : 1 ≤ a)
    (x y : OneSumChainVertex (barbellChainVert a b c) (barbellChainAttachL a b c ha) 1) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2).Adj
        (.inl x) (.inl y) ↔
      (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1).Adj x y := by
  rw [oneSumChainGraph_succ, oneSum_adj_inl_inl]

private lemma barbellChain2_adj_inl_inr {a b c : ℕ} (ha : 1 ≤ a)
    (x : OneSumChainVertex (barbellChainVert a b c) (barbellChainAttachL a b c ha) 1)
    (y : {v : Fin (c + 1) // v ≠ barbellChainAttachL a b c ha 2}) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2).Adj
        (.inl x) (.inr y) ↔
      x = chainRightVertex (barbellChainVert a b c) (barbellChainAttachL a b c ha)
          (barbellChainAttachR a b c ha) 1 ∧
        (⊤ : SimpleGraph (Fin (c + 1))).Adj (barbellChainAttachL a b c ha 2) y.1 := by
  rw [oneSumChainGraph_succ, oneSum_adj_inl_inr, barbellChainGraph_two]

private lemma barbellChain2_adj_inr_inr {a b c : ℕ} (ha : 1 ≤ a)
    (x y : {v : Fin (c + 1) // v ≠ barbellChainAttachL a b c ha 2}) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2).Adj
        (.inr x) (.inr y) ↔ x.1 ≠ y.1 := by
  rw [oneSumChainGraph_succ, oneSum_adj_inr_inr, barbellChainGraph_two, top_adj]

private lemma barbellChain1_adj_inl_inl {a b c : ℕ} (ha : 1 ≤ a) (x y : Fin (b + 1)) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1).Adj
        (.inl x) (.inl y) ↔ x ≠ y := by
  rw [oneSumChainGraph_succ, oneSumChainGraph_zero, oneSum_adj_inl_inl, barbellChainGraph_zero,
    top_adj]

private lemma barbellChain1_adj_inl_inr {a b c : ℕ} (ha : 1 ≤ a) (x : Fin (b + 1))
    (y : {i : Fin a // i ≠ barbellChainAttachL a b c ha 1}) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1).Adj
        (.inl x) (.inr y) ↔
      x = 0 ∧ (pathGraph a).Adj (barbellChainAttachL a b c ha 1) y.1 := by
  rw [oneSumChainGraph_succ, oneSumChainGraph_zero, chainRightVertex_zero, oneSum_adj_inl_inr,
    barbellChainAttachR_zero, barbellChainGraph_one]

private lemma barbellChain1_adj_inr_inl {a b c : ℕ} (ha : 1 ≤ a)
    (x : {i : Fin a // i ≠ barbellChainAttachL a b c ha 1}) (y : Fin (b + 1)) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1).Adj
        (.inr x) (.inl y) ↔
      y = 0 ∧ (pathGraph a).Adj x.1 (barbellChainAttachL a b c ha 1) := by
  rw [oneSumChainGraph_succ, oneSumChainGraph_zero, chainRightVertex_zero, oneSum_adj_inr_inl,
    barbellChainAttachR_zero, barbellChainGraph_one]

private lemma barbellChain1_adj_inr_inr {a b c : ℕ} (ha : 1 ≤ a)
    (x y : {i : Fin a // i ≠ barbellChainAttachL a b c ha 1}) :
    (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 1).Adj
        (.inr x) (.inr y) ↔ (pathGraph a).Adj x.1 y.1 := by
  rw [oneSumChainGraph_succ, oneSumChainGraph_zero, oneSum_adj_inr_inr, barbellChainGraph_one]

/-- Underlying vertex bijection for `barbellOneChainIso` identifying the vertices of
`B(1, a, b, c)` (`1 ≤ a`) with `K_{b+1} ⊕ P_a ⊕ K_{c+1}`. -/
def barbellOneChainEquiv (a b c : ℕ) (ha : 1 ≤ a) :
    Fin 1 × Fin a ⊕ Fin b ⊕ Fin c ≃
      OneSumChainVertex (barbellChainVert a b c) (barbellChainAttachL a b c ha) 2 where
  toFun
    | .inl (_, i) =>
        if hi : i.val = 0 then .inl (.inl (0 : Fin (b + 1)))
        else .inl (.inr ⟨i, fun h ↦ hi (congrArg Fin.val h)⟩)
    | .inr (.inl u) => .inl (.inl u.succ)
    | .inr (.inr v) => .inr ⟨v.succ, Fin.succ_ne_zero v⟩
  invFun
    | .inl (.inl x) => Fin.cases (.inl (0, ⟨0, ha⟩)) (fun u ↦ .inr (.inl u)) x
    | .inl (.inr ⟨i, _⟩) => .inl (0, i)
    | .inr ⟨v, hv⟩ => .inr (.inr (v.pred hv))
  left_inv
    | .inl (l, i) => by
        have hl : l = 0 := Subsingleton.elim l 0
        subst hl
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, Fin.cases_zero]
          exact congrArg Sum.inl (Prod.ext rfl (Fin.ext hi.symm))
        · simp [hi]
    | .inr (.inl u) => by simp
    | .inr (.inr v) => by simp
  right_inv
    | .inl (.inl x) => by
        induction x using Fin.cases with
        | zero => rfl
        | succ u => rfl
    | .inl (.inr ⟨i, hi⟩) => by
        have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        dsimp only
        split_ifs with h
        · exact absurd h hi0
        · rfl
    | .inr ⟨v, hv⟩ => by
        exact congrArg Sum.inr (Subtype.ext (Fin.succ_pred v hv))

theorem barbellOneChainEquiv_apply_inl (a b c : ℕ) (ha : 1 ≤ a) (l : Fin 1) (i : Fin a) :
    barbellOneChainEquiv a b c ha (.inl (l, i)) =
      if hi : i.val = 0 then .inl (.inl (0 : Fin (b + 1)))
      else .inl (.inr ⟨i, fun h ↦ hi (congrArg Fin.val h)⟩) := rfl

theorem barbellOneChainEquiv_apply_inr_inl (a b c : ℕ) (ha : 1 ≤ a) (u : Fin b) :
    barbellOneChainEquiv a b c ha (.inr (.inl u)) = .inl (.inl u.succ) := rfl

theorem barbellOneChainEquiv_apply_inr_inr (a b c : ℕ) (ha : 1 ≤ a) (v : Fin c) :
    barbellOneChainEquiv a b c ha (.inr (.inr v)) = .inr ⟨v.succ, Fin.succ_ne_zero v⟩ := rfl

/-- Canonical graph isomorphism identifying `barbellGraph 1 a b c` (`1 ≤ a`) with the 3-summand
1-sum chain `K_{b+1} ⊕ P_a ⊕ K_{c+1}`, valid even when `a = 1`, `b = 0`, or `c = 0`. -/
noncomputable def barbellOneChainIso (a b c : ℕ) (ha : 1 ≤ a) :
    barbellGraph 1 a b c ≃g
      oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2 where
  toEquiv := barbellOneChainEquiv a b c ha
  map_rel_iff' {x y} := by
    let C := oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
      (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2
    have hadj_path : ∀ i₁ i₂ : Fin a,
        C.Adj
          (if hi₁ : i₁.val = 0 then .inl (.inl (0 : Fin (b + 1)))
            else .inl (.inr ⟨i₁, fun h ↦ hi₁ (congrArg Fin.val h)⟩))
          (if hi₂ : i₂.val = 0 then .inl (.inl (0 : Fin (b + 1)))
            else .inl (.inr ⟨i₂, fun h ↦ hi₂ (congrArg Fin.val h)⟩)) ↔
          (pathGraph a).Adj i₁ i₂ := by
      intro i₁ i₂
      by_cases hi₁ : i₁.val = 0 <;> by_cases hi₂ : i₂.val = 0 <;>
        simp only [hi₁, hi₂, ↓reduceDIte]
      · have h12 : i₁ = i₂ := Fin.ext (hi₁.trans hi₂.symm)
        subst h12
        rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inl_inl]
        simp
      · have h0 : i₁ = ⟨0, ha⟩ := Fin.ext hi₁
        subst h0
        rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inl_inr]
        simp [barbellChainAttachL_one]
      · have h0 : i₂ = ⟨0, ha⟩ := Fin.ext hi₂
        subst h0
        rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inr_inl]
        simp [barbellChainAttachL_one]
      · rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inr_inr]
    have hadj_inl_b : ∀ (i : Fin a) (u : Fin b),
        C.Adj
          (if hi : i.val = 0 then .inl (.inl (0 : Fin (b + 1)))
            else .inl (.inr ⟨i, fun h ↦ hi (congrArg Fin.val h)⟩))
          (.inl (.inl u.succ)) ↔ i.val = 0 := by
      intro i u
      by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte]
      · rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inl_inl]
        simp [Ne.symm (Fin.succ_ne_zero u)]
      · rw [barbellChain2_adj_inl_inl, barbellChain1_adj_inr_inl]
        simp [Fin.succ_ne_zero u]
    have hadj_inl_c : ∀ (i : Fin a) (v : Fin c),
        C.Adj
          (if hi : i.val = 0 then .inl (.inl (0 : Fin (b + 1)))
            else .inl (.inr ⟨i, fun h ↦ hi (congrArg Fin.val h)⟩))
          (.inr ⟨v.succ, Fin.succ_ne_zero v⟩) ↔ i.val + 1 = a := by
      intro i v
      by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte]
      · rw [barbellChain2_adj_inl_inr, barbellChain_right1_eq_inl_iff ha]
        change (a = 1 ∧ (0 : Fin (b + 1)) = 0) ∧
            (⊤ : SimpleGraph (Fin (c + 1))).Adj (barbellChainAttachL a b c ha 2) v.succ ↔
          0 + 1 = a
        simp only [barbellChainAttachL_two, top_adj, ne_eq]
        refine ⟨fun h ↦ by omega, fun h ↦ ⟨⟨by omega, trivial⟩, (Fin.succ_ne_zero v).symm⟩⟩
      · rw [barbellChain2_adj_inl_inr, barbellChain_right1_eq_inr_iff ha]
        change i.val + 1 = a ∧
            (⊤ : SimpleGraph (Fin (c + 1))).Adj (barbellChainAttachL a b c ha 2) v.succ ↔
          i.val + 1 = a
        simp [barbellChainAttachL_two, Ne.symm (Fin.succ_ne_zero v)]
    have hadj_bc : ∀ (u : Fin b) (v : Fin c),
        ¬ C.Adj (.inl (.inl u.succ)) (.inr ⟨v.succ, Fin.succ_ne_zero v⟩) := by
      intro u v
      rw [barbellChain2_adj_inl_inr, barbellChain_right1_eq_inl_iff ha]
      simp [Fin.succ_ne_zero u]
    rcases x with ⟨l₁, i₁⟩ | u₁ | v₁ <;> rcases y with ⟨l₂, i₂⟩ | u₂ | v₂
    · have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
      subst hl
      change C.Adj (barbellOneChainEquiv a b c ha (.inl (l₁, i₁)))
          (barbellOneChainEquiv a b c ha (.inl (l₁, i₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inl, barbellOneChainEquiv_apply_inl, hadj_path i₁ i₂]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inl (l₁, i₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inl u₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inl, barbellOneChainEquiv_apply_inr_inl, hadj_inl_b i₁ u₂]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inl (l₁, i₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inr v₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inl, barbellOneChainEquiv_apply_inr_inr, hadj_inl_c i₁ v₂]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inl u₁)))
          (barbellOneChainEquiv a b c ha (.inl (l₂, i₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inl, barbellOneChainEquiv_apply_inl, C.adj_comm,
        (barbellGraph 1 a b c).adj_comm, hadj_inl_b i₂ u₁]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inl u₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inl u₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inl, barbellOneChainEquiv_apply_inr_inl,
        barbellChain2_adj_inl_inl, barbellChain1_adj_inl_inl]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inl u₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inr v₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inl, barbellOneChainEquiv_apply_inr_inr]
      simpa [barbellGraph_adj_inr_inl_inr_inr] using hadj_bc u₁ v₂
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inr v₁)))
          (barbellOneChainEquiv a b c ha (.inl (l₂, i₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inr, barbellOneChainEquiv_apply_inl, C.adj_comm,
        (barbellGraph 1 a b c).adj_comm, hadj_inl_c i₂ v₁]
      simp
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inr v₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inl u₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inr, barbellOneChainEquiv_apply_inr_inl, C.adj_comm]
      simpa [barbellGraph_adj_inr_inr_inr_inl] using hadj_bc u₂ v₁
    · change C.Adj (barbellOneChainEquiv a b c ha (.inr (.inr v₁)))
          (barbellOneChainEquiv a b c ha (.inr (.inr v₂))) ↔ _
      rw [barbellOneChainEquiv_apply_inr_inr, barbellOneChainEquiv_apply_inr_inr,
        barbellChain2_adj_inr_inr]
      simp

/-- Decidability of adjacency in `barbellChainGraph a b c i`. -/
scoped instance instDecidableRelBarbellChainGraphAdj (a b c : ℕ) :
    (i : ℕ) → DecidableRel (barbellChainGraph a b c i).Adj
  | 0 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin (b + 1))).Adj)
  | 1 => inferInstanceAs (DecidableRel (pathGraph a).Adj)
  | 2 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin (c + 1))).Adj)
  | _ + 3 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Unit).Adj)

private lemma card_edgeFinset_eq_ncard' {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]

private lemma ncard_edgeSet_barbellChain (a b c : ℕ) (ha : 1 ≤ a) :
    (barbellChainGraph a b c 0).edgeSet.ncard = Nat.choose (b + 1) 2 ∧
      (barbellChainGraph a b c 1).edgeSet.ncard = a - 1 ∧
      (barbellChainGraph a b c 2).edgeSet.ncard = Nat.choose (c + 1) 2 := by
  have h0 : (barbellChainGraph a b c 0).edgeSet.ncard = Nat.choose (b + 1) 2 := by
    rw [barbellChainGraph_zero, ← card_edgeFinset_eq_ncard',
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have h1 : (barbellChainGraph a b c 1).edgeSet.ncard = a - 1 := by
    have ht : (pathGraph a).IsTree := isTree_pathGraph.mpr (by omega)
    have hcard := ht.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    rw [barbellChainGraph_one, ← card_edgeFinset_eq_ncard']
    omega
  have h2 : (barbellChainGraph a b c 2).edgeSet.ncard = Nat.choose (c + 1) 2 := by
    rw [barbellChainGraph_two, ← card_edgeFinset_eq_ncard',
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact ⟨h0, h1, h2⟩

/-- Edge cardinality of the 1-connected barbell graph `B(1, a, b, c)` (`1 ≤ a`). -/
theorem card_edgeFinset_barbellGraph_one (a b c : ℕ) (ha : 1 ≤ a) :
    (barbellGraph 1 a b c).edgeFinset.card =
      Nat.choose (b + 1) 2 + Nat.choose (c + 1) 2 + (a - 1) := by
  classical
  let _ : ∀ i, Fintype (barbellChainVert a b c i) := fintypeBarbellChainVert a b c
  obtain ⟨h0, h1, h2⟩ := ncard_edgeSet_barbellChain a b c ha
  have hiso : (barbellGraph 1 a b c).edgeSet.ncard =
      (oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
        (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2).edgeSet.ncard := by
    rw [← card_edgeFinset_eq_ncard', (barbellOneChainIso a b c ha).card_edgeFinset_eq,
      card_edgeFinset_eq_ncard']
  have hsum := card_edgeFinset_oneSumChainGraph (barbellChainVert a b c) (barbellChainGraph a b c)
    (barbellChainAttachL a b c ha) (barbellChainAttachR a b c ha) 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp_rw [card_edgeFinset_eq_ncard'] at hsum
  rw [card_edgeFinset_eq_ncard', hiso, hsum, h0, h1, h2]
  omega

end BarbellDefs

/-! ### 3. Kemeny's Constant of Barbell Graphs -/

section BarbellKemeny

private lemma choose_succ_two_cast_real (k : ℕ) :
    (Nat.choose (k + 1) 2 : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hdiv : 2 ∣ (k + 1) * k := by
    have h := Nat.even_mul_pred_self (k + 1)
    simpa [Nat.pred_succ] using h.two_dvd
  rw [Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.cast_div hdiv (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  push_cast; ring

/-- Closed-form expression for Kemeny's constant of the 1-connected barbell graph `B(1, a, b, c)`
with `1 ≤ a` and at least one edge (`0 < choose (b + 1) 2 + choose (c + 1) 2 + (a - 1)`). -/
theorem kemenyConstant_barbellGraph_one (a b c : ℕ) (ha : 1 ≤ a)
    (hm : 0 < Nat.choose (b + 1) 2 + Nat.choose (c + 1) 2 + (a - 1)) :
    let m : ℝ := (Nat.choose (b + 1) 2 : ℝ) + (Nat.choose (c + 1) 2 : ℝ) + ((a : ℝ) - 1)
    (barbellGraph 1 a b c).kemenyConstant =
      (1 / m) *
        ((Nat.choose (b + 1) 2 : ℝ) *
            ((b : ℝ) ^ 2 / ((b : ℝ) + 1) + ((a : ℝ) - 1) ^ 2 +
              2 * (c : ℝ) ^ 2 / ((c : ℝ) + 1)) +
          ((a : ℝ) - 1) *
            ((2 * (a : ℝ) ^ 2 - 4 * (a : ℝ) + 3) / 6 +
              2 * (b : ℝ) ^ 2 / ((b : ℝ) + 1) + 2 * (c : ℝ) ^ 2 / ((c : ℝ) + 1)) +
          (Nat.choose (c + 1) 2 : ℝ) *
            ((c : ℝ) ^ 2 / ((c : ℝ) + 1) + ((a : ℝ) - 1) ^ 2 +
              2 * (b : ℝ) ^ 2 / ((b : ℝ) + 1)) +
          2 * (Nat.choose (b + 1) 2 : ℝ) * (Nat.choose (c + 1) 2 : ℝ) * ((a : ℝ) - 1)) := by
  classical
  intro m
  let _ : ∀ i, Fintype (barbellChainVert a b c i) := fintypeBarbellChainVert a b c
  have hconn : ∀ i ≤ 2, (barbellChainGraph a b c i).Connected := by
    intro i hi
    rcases i with _ | _ | _ | i
    · exact connected_top
    · exact connected_pathGraph.mpr (by omega)
    · exact connected_top
    · omega
  obtain ⟨he0, he1, he2⟩ := ncard_edgeSet_barbellChain a b c ha
  have hm_chain : 0 < ∑ i ∈ Finset.range 3, (barbellChainGraph a b c i).edgeFinset.card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp_rw [card_edgeFinset_eq_ncard']
    rw [he0, he1, he2]
    omega
  rw [← Iso.kemenyConstant_eq (barbellOneChainIso a b c ha)
      (connected_barbellGraph 1 a b c le_rfl ha),
    kemenyConstant_oneSumChainGraph_eq_sum_resistance (barbellChainVert a b c)
      (barbellChainGraph a b c) (barbellChainAttachL a b c ha)
      (barbellChainAttachR a b c ha) hconn hm_chain]
  simp_rw [card_edgeFinset_eq_ncard']
  have hden : (∑ i ∈ Finset.range 3, ((barbellChainGraph a b c i).edgeSet.ncard : ℝ)) = m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, he0, he1, he2,
      Nat.cast_sub ha, Nat.cast_one]
    dsimp only [m]; ring
  have hK0 : (barbellChainGraph a b c 0).kemenyConstant = (b : ℝ) ^ 2 / ((b : ℝ) + 1) := by
    rw [barbellChainGraph_zero, kemenyConstant_top (by omega : 1 ≤ b + 1),
      Nat.cast_add, Nat.cast_one]
    ring_nf
  have hM0 : (barbellChainGraph a b c 0).moment (barbellChainAttachR a b c ha 0) =
      2 * (b : ℝ) ^ 2 / ((b : ℝ) + 1) := by
    rw [barbellChainGraph_zero, moment_top, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hK2 : (barbellChainGraph a b c 2).kemenyConstant = (c : ℝ) ^ 2 / ((c : ℝ) + 1) := by
    rw [barbellChainGraph_two, kemenyConstant_top (by omega : 1 ≤ c + 1),
      Nat.cast_add, Nat.cast_one]
    ring_nf
  have hM2 : (barbellChainGraph a b c 2).moment (barbellChainAttachL a b c ha 2) =
      2 * (c : ℝ) ^ 2 / ((c : ℝ) + 1) := by
    rw [barbellChainGraph_two, moment_top, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hM1L : (barbellChainGraph a b c 1).moment (barbellChainAttachL a b c ha 1) =
      ((a : ℝ) - 1) ^ 2 := by
    rw [barbellChainGraph_one, barbellChainAttachL_one, moment_pathGraph]
    simp
  have hM1R : (barbellChainGraph a b c 1).moment (barbellChainAttachR a b c ha 1) =
      ((a : ℝ) - 1) ^ 2 := by
    rw [barbellChainGraph_one, barbellChainAttachR_one, moment_pathGraph]
    simp [Nat.cast_sub ha]
  have hK1 : ((barbellChainGraph a b c 1).edgeSet.ncard : ℝ) *
      (barbellChainGraph a b c 1).kemenyConstant =
      ((a : ℝ) - 1) * ((2 * (a : ℝ) ^ 2 - 4 * (a : ℝ) + 3) / 6) := by
    rw [he1, Nat.cast_sub ha, Nat.cast_one]
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp
    · rw [barbellChainGraph_one, kemenyConstant_pathGraph ha2]
  have hR1 : (barbellChainGraph a b c 1).effectiveResistance 1
      (barbellChainAttachL a b c ha 1) (barbellChainAttachR a b c ha 1) = (a : ℝ) - 1 := by
    rw [barbellChainGraph_one, barbellChainAttachL_one, barbellChainAttachR_one,
      effectiveResistance_pathGraph]
    simp only [Nat.cast_zero, zero_sub, abs_neg]
    rw [Nat.cast_sub ha, Nat.cast_one, abs_of_nonneg (by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith)]
  have hsum1 : ∑ i ∈ Finset.range 3, ((barbellChainGraph a b c i).edgeSet.ncard : ℝ) *
      ((barbellChainGraph a b c i).kemenyConstant + ∑ j ∈ (Finset.range 3).erase i,
        (barbellChainGraph a b c j).moment
          (if i < j then barbellChainAttachL a b c ha j else barbellChainAttachR a b c ha j)) =
      (Nat.choose (b + 1) 2 : ℝ) *
          ((b : ℝ) ^ 2 / ((b : ℝ) + 1) + ((a : ℝ) - 1) ^ 2 + 2 * (c : ℝ) ^ 2 / ((c : ℝ) + 1)) +
        ((a : ℝ) - 1) *
          ((2 * (a : ℝ) ^ 2 - 4 * (a : ℝ) + 3) / 6 +
            2 * (b : ℝ) ^ 2 / ((b : ℝ) + 1) + 2 * (c : ℝ) ^ 2 / ((c : ℝ) + 1)) +
        (Nat.choose (c + 1) 2 : ℝ) *
          ((c : ℝ) ^ 2 / ((c : ℝ) + 1) + ((a : ℝ) - 1) ^ 2 + 2 * (b : ℝ) ^ 2 / ((b : ℝ) + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show (Finset.range 3).erase 0 = insert 2 {1} by decide,
      show (Finset.range 3).erase 1 = insert 2 {0} by decide,
      show (Finset.range 3).erase 2 = insert 1 {0} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton]
    simp only [show (0 : ℕ) < 1 by decide, show (0 : ℕ) < 2 by decide,
      show ¬ (1 : ℕ) < 0 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ (2 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 1 by decide, ↓reduceIte]
    simp_rw [mul_add]
    rw [hK1, he0, he1, he2, hK0, hK2, hM0, hM1L, hM1R, hM2, Nat.cast_sub ha, Nat.cast_one]
    ring
  have hsum2 : 2 * ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.Ico (i + 2) 3,
      ((barbellChainGraph a b c i).edgeSet.ncard : ℝ) *
        ((barbellChainGraph a b c j).edgeSet.ncard : ℝ) *
        ∑ k ∈ Finset.Ioo i j, (barbellChainGraph a b c k).effectiveResistance 1
          (barbellChainAttachL a b c ha k) (barbellChainAttachR a b c ha k) =
      2 * (Nat.choose (b + 1) 2 : ℝ) * (Nat.choose (c + 1) 2 : ℝ) * ((a : ℝ) - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show Finset.Ico 2 3 = {2} by decide, show Finset.Ico 3 3 = ∅ by decide,
      show Finset.Ico 4 3 = ∅ by decide, Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_empty, add_zero, add_zero, show Finset.Ioo 0 2 = {1} by decide,
      Finset.sum_singleton, he0, he2, hR1]
    ring
  rw [hden, hsum1, hsum2, div_eq_mul_inv, one_div, mul_comm]

/-- Closed-form Kemeny constant of the balanced barbell `B(1, n / 3, n / 3, n / 3)` when
`3 ≤ n` and `3 ∣ n`. -/
theorem kemenyConstant_barbellGraph_big {n : ℕ} (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) :
    (barbellGraph 1 (n / 3) (n / 3) (n / 3)).kemenyConstant =
      (1 / 54 : ℝ) *
        ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 36 +
          (-513 * (n : ℝ) ^ 2 + 1782 * (n : ℝ) - 1701) /
            ((n : ℝ) ^ 3 + 9 * (n : ℝ) ^ 2 + 9 * (n : ℝ) - 27)) := by
  set k : ℕ := n / 3
  have hk_mul : 3 * k = n := Nat.mul_div_cancel' hdvd
  have hk1 : 1 ≤ k := by omega
  have hch_pos : 0 < Nat.choose (k + 1) 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : 2 ≤ (k + 1) * k := by nlinarith
    exact Nat.div_pos hmul (by decide)
  have hm_pos_nat : 0 < Nat.choose (k + 1) 2 + Nat.choose (k + 1) 2 + (k - 1) := by omega
  rw [kemenyConstant_barbellGraph_one k k k hk1 hm_pos_nat]
  have hk_cast : (k : ℝ) = (n : ℝ) / 3 := by
    have : (3 : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hk_mul
    linarith
  have hch_cast : (Nat.choose (k + 1) 2 : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 :=
    choose_succ_two_cast_real k
  rw [hch_cast, hk_cast]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn3
  have hr_cast : (n : ℝ) = (r : ℝ) + 3 := by
    have : n = r + 3 := by omega
    exact_mod_cast this
  rw [hr_cast]
  have hm_simp : ((r : ℝ) + 3) / 3 * (((r : ℝ) + 3) / 3 + 1) / 2 +
      ((r : ℝ) + 3) / 3 * (((r : ℝ) + 3) / 3 + 1) / 2 + (((r : ℝ) + 3) / 3 - 1) =
      ((r : ℝ) ^ 2 + 12 * (r : ℝ) + 18) / 9 := by ring
  have hk_simp : ((r : ℝ) + 3) / 3 + 1 = ((r : ℝ) + 6) / 3 := by ring
  have hden_simp : ((r : ℝ) + 3) ^ 3 + 9 * ((r : ℝ) + 3) ^ 2 + 9 * ((r : ℝ) + 3) - 27 =
      (r : ℝ) ^ 3 + 18 * (r : ℝ) ^ 2 + 90 * (r : ℝ) + 108 := by ring
  rw [hm_simp, hk_simp, hden_simp]
  field_simp
  ring

/-- Closed-form Kemeny constant of the extremal barbell `B(1, n / 3 + 2, n / 3 - 1, n / 3 - 1)`
when `3 ≤ n` and `3 ∣ n`. -/
theorem kemenyConstant_barbellGraph_biggest {n : ℕ} (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) :
    (barbellGraph 1 (n / 3 + 2) (n / 3 - 1) (n / 3 - 1)).kemenyConstant =
      (1 / 54 : ℝ) *
        ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 60 * (n : ℝ) - 270 +
          (297 * (n : ℝ) ^ 2 - 729 * (n : ℝ) + 5832) /
            ((n : ℝ) ^ 3 + 9 * (n : ℝ))) := by
  set k : ℕ := n / 3
  have hk_mul : 3 * k = n := Nat.mul_div_cancel' hdvd
  have hk1 : 1 ≤ k := by omega
  have ha1 : 1 ≤ k + 2 := by omega
  have hm_pos_nat : 0 < Nat.choose (k - 1 + 1) 2 + Nat.choose (k - 1 + 1) 2 + (k + 2 - 1) := by
    omega
  rw [kemenyConstant_barbellGraph_one (k + 2) (k - 1) (k - 1) ha1 hm_pos_nat]
  have hk_cast : (k : ℝ) = (n : ℝ) / 3 := by
    have : (3 : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hk_mul
    linarith
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have hch_cast : (Nat.choose (k - 1 + 1) 2 : ℝ) = ((k : ℝ) - 1) * (k : ℝ) / 2 := by
    rw [Nat.sub_add_cancel hk1]
    have h := choose_succ_two_cast_real (k - 1)
    rw [Nat.sub_add_cancel hk1, hksub] at h
    simpa [mul_comm] using h
  rw [hch_cast, hksub]
  have hsub1 : ((k - 1 : ℝ) + 1) = (k : ℝ) := by ring
  rw [hsub1]
  push_cast
  rw [hk_cast]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn3
  have hr_cast : (n : ℝ) = (r : ℝ) + 3 := by
    have : n = r + 3 := by omega
    exact_mod_cast this
  rw [hr_cast]
  have hm_simp : (((r : ℝ) + 3) / 3 - 1) * (((r : ℝ) + 3) / 3) / 2 +
      (((r : ℝ) + 3) / 3 - 1) * (((r : ℝ) + 3) / 3) / 2 + (((r : ℝ) + 3) / 3 + 2 - 1) =
      ((r : ℝ) ^ 2 + 6 * (r : ℝ) + 18) / 9 := by ring
  rw [hm_simp]
  field_simp
  ring

end BarbellKemeny

/-! ### 4. Path-Graph Extremality Among Finite Trees -/

section TreeMax

private lemma IsTree.dist_le_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : T.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hlt : p.length < Fintype.card V := hp.length_lt
  omega

private noncomputable def isTreeCardTwoIsoPathGraphTwo {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) : T ≃g pathGraph 2 := by
  classical
  have hne_exists : ∃ u₀ u₁ : V, u₀ ≠ u₁ :=
    Fintype.one_lt_card_iff.mp (by omega)
  let u₀ : V := hne_exists.choose
  let u₁ : V := hne_exists.choose_spec.choose
  have hne : u₀ ≠ u₁ := hne_exists.choose_spec.choose_spec
  have huniv : ({u₀, u₁} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have hall : ∀ x : V, x = u₀ ∨ x = u₁ := fun x ↦ by
    have hx : x ∈ ({u₀, u₁} : Finset V) := huniv ▸ Finset.mem_univ x
    simpa using hx
  have hadj : T.Adj u₀ u₁ := by
    have hpos : 0 < T.dist u₀ u₁ := hT.connected.pos_dist_of_ne hne
    have hle : T.dist u₀ u₁ ≤ 1 := by
      have h := IsTree.dist_le_card_sub_one hT u₀ u₁
      omega
    exact dist_eq_one_iff_adj.mp (by omega)
  exact
    { toFun := fun x ↦ if x = u₀ then 0 else 1
      invFun := fun i ↦ if i = 0 then u₀ else u₁
      left_inv := fun x ↦ by rcases hall x with rfl | rfl <;> simp [hne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      map_rel_iff' := fun {x y} ↦ by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
          simp [hne.symm, hadj, hadj.symm, pathGraph_adj] }

private lemma moment_oneSum_le_pathGraph_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} [Fintype T₂.edgeSet]
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (w₁ : V₁) (w₂ : V₂) (u : V₁)
    (h1 : T₁.moment u ≤ ((Fintype.card V₁ : ℝ) - 1) ^ 2)
    (h2 : T₂.moment w₂ ≤ ((Fintype.card V₂ : ℝ) - 1) ^ 2) :
    T₁.moment u + T₂.moment w₂ +
        2 * (T₂.edgeFinset.card : ℝ) * T₁.effectiveResistance 1 u w₁ ≤
      ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) - 2) ^ 2 := by
  have he2 : (T₂.edgeFinset.card : ℝ) = (Fintype.card V₂ : ℝ) - 1 := by
    have h := hT₂.card_edgeFinset
    have : (T₂.edgeFinset.card : ℝ) + 1 = (Fintype.card V₂ : ℝ) := by exact_mod_cast h
    linarith
  have hr1 : T₁.effectiveResistance 1 u w₁ ≤ (Fintype.card V₁ : ℝ) - 1 := by
    rw [hT₁.effectiveResistance_eq_dist u w₁]
    have hc1 : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr hT₁.connected.nonempty
    have hle := IsTree.dist_le_card_sub_one hT₁ u w₁
    have hle_r : (T₁.dist u w₁ : ℝ) ≤ ((Fintype.card V₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_sub hc1, Nat.cast_one] at hle_r
  have hmul : 2 * (T₂.edgeFinset.card : ℝ) * T₁.effectiveResistance 1 u w₁ ≤
      2 * ((Fintype.card V₂ : ℝ) - 1) * ((Fintype.card V₁ : ℝ) - 1) := by
    rw [← he2]
    exact mul_le_mul_of_nonneg_left hr1 (by positivity)
  linarith [show ((Fintype.card V₁ : ℝ) - 1) ^ 2 + ((Fintype.card V₂ : ℝ) - 1) ^ 2 +
      2 * ((Fintype.card V₂ : ℝ) - 1) * ((Fintype.card V₁ : ℝ) - 1) =
      ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) - 2) ^ 2 by ring]

/-- **Path-graph moment maximality**: for any finite tree `T` on `V` and any vertex `v : V`,
`T.moment v ≤ (pathGraph (Fintype.card V)).moment ⟨0, ...⟩`. -/
theorem IsTree.moment_le_pathGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    T.moment v ≤
      (pathGraph (Fintype.card V)).moment ⟨0, Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : SimpleGraph W}
      (hn : 0 < n), Fintype.card W = n → G.IsTree → ∀ x : W,
        G.moment x ≤ (pathGraph n).moment ⟨0, hn⟩ from
    h (Fintype.card V) (Fintype.card_pos_iff.mpr hT.connected.nonempty) rfl hT v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W instW G hn hcard hG x
    rw [moment_pathGraph]
    simp only [Nat.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rcases le_or_gt n 2 with hle2 | hgt2
    · match n with
      | 0 => omega
      | 1 =>
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        have hzero : G.moment x = 0 := by
          classical
          rw [moment_eq_sum_degree]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Subsingleton.elim i x, effectiveResistance_def,
            (G.resistorNetwork 1).effectiveResistance_self, mul_zero]
        rw [hzero]; norm_num
      | 2 =>
        let e := isTreeCardTwoIsoPathGraphTwo hG hcard
        rw [← Iso.moment_eq e x, moment_pathGraph]
        generalize hj : e x = j
        fin_cases j <;> norm_num
      | n + 3 => exact absurd hle2 (by omega)
    · classical
      obtain ⟨w, S₁, S₂, hw₁, hw₂, hT₁, hT₂, hk2, hcard₁, hl2, hcard₂, ⟨e⟩⟩ :=
        hG.exists_oneSum_decomp (by omega)
      let T₁ := G.induce (S₁ : Set W)
      let T₂ := G.induce (S₂ : Set W)
      let w₁ : (S₁ : Set W) := ⟨w, hw₁⟩
      let w₂ : (S₂ : Set W) := ⟨w, hw₂⟩
      have hk_lt : Fintype.card (S₁ : Set W) < n := by
        simpa [Fintype.card_coe, hcard] using hcard₁
      have hl_lt : Fintype.card (S₂ : Set W) < n := by
        simpa [Fintype.card_coe, hcard] using hcard₂
      have hk_pos : 0 < Fintype.card (S₁ : Set W) :=
        Fintype.card_pos_iff.mpr hT₁.connected.nonempty
      have hl_pos : 0 < Fintype.card (S₂ : Set W) :=
        Fintype.card_pos_iff.mpr hT₂.connected.nonempty
      have hcard_sum : (Fintype.card (S₁ : Set W) : ℝ) + (Fintype.card (S₂ : Set W) : ℝ) - 2 =
          (n : ℝ) - 1 := by
        have hsum_nat := card_oneSum (V₁ := (S₁ : Set W)) (V₂ := (S₂ : Set W)) w₂
        have he_card : Fintype.card (OneSumVertex (S₁ : Set W) (S₂ : Set W) w₂) = n := by
          rw [← Fintype.card_congr e.toEquiv, hcard]
        rw [he_card] at hsum_nat
        have : (Fintype.card (S₁ : Set W) : ℝ) + (Fintype.card (S₂ : Set W) : ℝ) =
            (n : ℝ) + 1 := by exact_mod_cast hsum_nat.symm
        linarith
      have hih₁ : ∀ u : (S₁ : Set W),
          T₁.moment u ≤ ((Fintype.card (S₁ : Set W) : ℝ) - 1) ^ 2 := fun u ↦ by
        have h := ih (Fintype.card (S₁ : Set W)) hk_lt hk_pos rfl hT₁ u
        rw [moment_pathGraph] at h
        simpa using h
      have hih₂ : ∀ u : (S₂ : Set W),
          T₂.moment u ≤ ((Fintype.card (S₂ : Set W) : ℝ) - 1) ^ 2 := fun u ↦ by
        have h := ih (Fintype.card (S₂ : Set W)) hl_lt hl_pos rfl hT₂ u
        rw [moment_pathGraph] at h
        simpa using h
      rw [← Iso.moment_eq e x]
      rcases oneSumVertex_eq_inl_or_inr w₁ w₂ (e x) with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [hu, moment_oneSum_inl T₁ T₂ w₁ w₂ hT₁.connected hT₂.connected u, ← hcard_sum]
        exact moment_oneSum_le_pathGraph_aux hT₁ hT₂ w₁ w₂ u (hih₁ u) (hih₂ w₂)
      · rw [hu, moment_oneSum_inr T₁ T₂ w₁ w₂ hT₁.connected hT₂.connected u, ← hcard_sum,
          show (Fintype.card (S₁ : Set W) : ℝ) + (Fintype.card (S₂ : Set W) : ℝ) - 2 =
            (Fintype.card (S₂ : Set W) : ℝ) + (Fintype.card (S₁ : Set W) : ℝ) - 2 by ring]
        exact moment_oneSum_le_pathGraph_aux hT₂ hT₁ w₂ w₁ u (hih₂ u) (hih₁ w₁)

/-- **Path-graph Kemeny maximality**: among all finite trees `T` on `V`, the path graph
`pathGraph (Fintype.card V)` maximizes Kemeny's constant. -/
theorem IsTree.kemenyConstant_le_pathGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.kemenyConstant ≤ (pathGraph (Fintype.card V)).kemenyConstant := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : SimpleGraph W},
      Fintype.card W = n → G.IsTree → G.kemenyConstant ≤ (pathGraph n).kemenyConstant from
    h (Fintype.card V) rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W instW G hcard hG
    rcases le_or_gt n 2 with hle2 | hgt2
    · match n with
      | 0 => exact absurd hcard (Fintype.card_pos_iff.mpr hG.connected.nonempty).ne'
      | 1 =>
        have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        rw [kemenyConstant_of_subsingleton, kemenyConstant_of_subsingleton]
      | 2 =>
        let e := isTreeCardTwoIsoPathGraphTwo hG hcard
        rw [Iso.kemenyConstant_eq e hG.connected]
      | n + 3 => exact absurd hle2 (by omega)
    · classical
      obtain ⟨w, S₁, S₂, hw₁, hw₂, hT₁, hT₂, hk2, hcard₁, hl2, hcard₂, ⟨e⟩⟩ :=
        hG.exists_oneSum_decomp (by omega)
      let T₁ := G.induce (S₁ : Set W)
      let T₂ := G.induce (S₂ : Set W)
      let w₁ : (S₁ : Set W) := ⟨w, hw₁⟩
      let w₂ : (S₂ : Set W) := ⟨w, hw₂⟩
      have hk_val : 2 ≤ Fintype.card (S₁ : Set W) := by simpa [Fintype.card_coe] using hk2
      have hl_val : 2 ≤ Fintype.card (S₂ : Set W) := by simpa [Fintype.card_coe] using hl2
      have hk_lt : Fintype.card (S₁ : Set W) < n := by
        simpa [Fintype.card_coe, hcard] using hcard₁
      have hl_lt : Fintype.card (S₂ : Set W) < n := by
        simpa [Fintype.card_coe, hcard] using hcard₂
      have he1_nat : (G.induce (S₁ : Set W)).edgeFinset.card + 1 =
          Fintype.card (S₁ : Set W) := hT₁.card_edgeFinset
      have he2_nat : (G.induce (S₂ : Set W)).edgeFinset.card + 1 =
          Fintype.card (S₂ : Set W) := hT₂.card_edgeFinset
      have hm_pos_nat : 0 <
          (G.induce (S₁ : Set W)).edgeFinset.card + (G.induce (S₂ : Set W)).edgeFinset.card := by
        omega
      have hcard_sum : Fintype.card (S₁ : Set W) + Fintype.card (S₂ : Set W) = n + 1 := by
        have hsum_nat := card_oneSum (V₁ := (S₁ : Set W)) (V₂ := (S₂ : Set W)) ⟨w, hw₂⟩
        have he_card : Fintype.card (OneSumVertex (S₁ : Set W) (S₂ : Set W) ⟨w, hw₂⟩) = n := by
          rw [← Fintype.card_congr e.toEquiv, hcard]
        omega
      rw [← Iso.kemenyConstant_eq e hG.connected,
        kemenyConstant_oneSum (G.induce (S₁ : Set W)) (G.induce (S₂ : Set W))
          ⟨w, hw₁⟩ ⟨w, hw₂⟩ hT₁.connected hT₂.connected hm_pos_nat,
        kemenyConstant_pathGraph (by omega : 2 ≤ n)]
      change (((G.induce (S₁ : Set W)).edgeFinset.card : ℝ) *
            (T₁.kemenyConstant + T₂.moment w₂) +
          ((G.induce (S₂ : Set W)).edgeFinset.card : ℝ) *
            (T₂.kemenyConstant + T₁.moment w₁)) /
          (((G.induce (S₁ : Set W)).edgeFinset.card : ℝ) +
            ((G.induce (S₂ : Set W)).edgeFinset.card : ℝ)) ≤ _
      have hK1 : T₁.kemenyConstant ≤
          (2 * (Fintype.card (S₁ : Set W) : ℝ) ^ 2 -
            4 * (Fintype.card (S₁ : Set W) : ℝ) + 3) / 6 := by
        have h := ih (Fintype.card (S₁ : Set W)) hk_lt rfl hT₁
        rwa [kemenyConstant_pathGraph hk_val] at h
      have hK2 : T₂.kemenyConstant ≤
          (2 * (Fintype.card (S₂ : Set W) : ℝ) ^ 2 -
            4 * (Fintype.card (S₂ : Set W) : ℝ) + 3) / 6 := by
        have h := ih (Fintype.card (S₂ : Set W)) hl_lt rfl hT₂
        rwa [kemenyConstant_pathGraph hl_val] at h
      have hM1 : T₁.moment w₁ ≤ ((Fintype.card (S₁ : Set W) : ℝ) - 1) ^ 2 := by
        have h := IsTree.moment_le_pathGraph hT₁ w₁
        rw [moment_pathGraph] at h
        simpa using h
      have hM2 : T₂.moment w₂ ≤ ((Fintype.card (S₂ : Set W) : ℝ) - 1) ^ 2 := by
        have h := IsTree.moment_le_pathGraph hT₂ w₂
        rw [moment_pathGraph] at h
        simpa using h
      have he1_r : (T₁.edgeFinset.card : ℝ) = (Fintype.card (S₁ : Set W) : ℝ) - 1 := by
        have : (T₁.edgeFinset.card : ℝ) + 1 = (Fintype.card (S₁ : Set W) : ℝ) := by
          exact_mod_cast he1_nat
        linarith
      have he2_r : (T₂.edgeFinset.card : ℝ) = (Fintype.card (S₂ : Set W) : ℝ) - 1 := by
        have : (T₂.edgeFinset.card : ℝ) + 1 = (Fintype.card (S₂ : Set W) : ℝ) := by
          exact_mod_cast he2_nat
        linarith
      have hm1_nonneg : 0 ≤ (T₁.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      have hm2_nonneg : 0 ≤ (T₂.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      have hden_pos : (0 : ℝ) < (T₁.edgeFinset.card : ℝ) + (T₂.edgeFinset.card : ℝ) := by
        exact_mod_cast hm_pos_nat
      have hnum_le :
          (T₁.edgeFinset.card : ℝ) * (T₁.kemenyConstant + T₂.moment w₂) +
              (T₂.edgeFinset.card : ℝ) * (T₂.kemenyConstant + T₁.moment w₁) ≤
            (T₁.edgeFinset.card : ℝ) *
                ((2 * (Fintype.card (S₁ : Set W) : ℝ) ^ 2 -
                  4 * (Fintype.card (S₁ : Set W) : ℝ) + 3) / 6 +
                  ((Fintype.card (S₂ : Set W) : ℝ) - 1) ^ 2) +
              (T₂.edgeFinset.card : ℝ) *
                ((2 * (Fintype.card (S₂ : Set W) : ℝ) ^ 2 -
                  4 * (Fintype.card (S₂ : Set W) : ℝ) + 3) / 6 +
                  ((Fintype.card (S₁ : Set W) : ℝ) - 1) ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hK1 hM2) hm1_nonneg)
          (mul_le_mul_of_nonneg_left (add_le_add hK2 hM1) hm2_nonneg)
      have hdiv_le := div_le_div_of_nonneg_right hnum_le hden_pos.le
      refine hdiv_le.trans_eq ?_
      rw [he1_r, he2_r]
      have hn_r : (n : ℝ) =
          (Fintype.card (S₁ : Set W) : ℝ) + (Fintype.card (S₂ : Set W) : ℝ) - 1 := by
        have : (Fintype.card (S₁ : Set W) : ℝ) + (Fintype.card (S₂ : Set W) : ℝ) =
            (n : ℝ) + 1 := by exact_mod_cast hcard_sum
        linarith
      have hden_ne : ((Fintype.card (S₁ : Set W) : ℝ) - 1) +
          ((Fintype.card (S₂ : Set W) : ℝ) - 1) ≠ 0 := by
        rw [← he1_r, ← he2_r]
        exact hden_pos.ne'
      rw [hn_r]
      field_simp [hden_ne]
      ring

end TreeMax

/-! ### 5. Concrete Nontrivial Verification Witnesses -/

section Witnesses

/-- Concrete `n = 6` barbell witness comparing `B(1, 2, 2, 2)` against `B(1, 4, 1, 1)`:
`K(B(1, 2, 2, 2)) = 323 / 42 < 17 / 2 = K(B(1, 4, 1, 1))`. -/
theorem barbellGraph_six_witness :
    Fintype.card (Fin 1 × Fin 2 ⊕ Fin 2 ⊕ Fin 2) = 6 ∧
      Fintype.card (Fin 1 × Fin 4 ⊕ Fin 1 ⊕ Fin 1) = 6 ∧
      (barbellGraph 1 2 2 2).kemenyConstant = 323 / 42 ∧
      (barbellGraph 1 4 1 1).kemenyConstant = 17 / 2 ∧
      (barbellGraph 1 2 2 2).kemenyConstant < (barbellGraph 1 4 1 1).kemenyConstant := by
  have h1 : (barbellGraph 1 (6 / 3) (6 / 3) (6 / 3)).kemenyConstant = 323 / 42 := by
    rw [kemenyConstant_barbellGraph_big (by decide : 3 ≤ 6) (by decide : 3 ∣ 6)]
    norm_num
  have h2 : (barbellGraph 1 (6 / 3 + 2) (6 / 3 - 1) (6 / 3 - 1)).kemenyConstant = 17 / 2 := by
    rw [kemenyConstant_barbellGraph_biggest (by decide : 3 ≤ 6) (by decide : 3 ∣ 6)]
    norm_num
  have h1' : (barbellGraph 1 2 2 2).kemenyConstant = 323 / 42 := by simpa using h1
  have h2' : (barbellGraph 1 4 1 1).kemenyConstant = 17 / 2 := by simpa using h2
  refine ⟨card_verts_barbellGraph 1 2 2 2, card_verts_barbellGraph 1 4 1 1, h1', h2', ?_⟩
  rw [h1', h2']
  norm_num

/-- Concrete `n = 9` barbell witness comparing `B(1, 3, 3, 3)` against `B(1, 5, 2, 2)`:
`K(B(1, 3, 3, 3)) = 21 < 353 / 15 = K(B(1, 5, 2, 2))`. -/
theorem barbellGraph_nine_witness :
    Fintype.card (Fin 1 × Fin 3 ⊕ Fin 3 ⊕ Fin 3) = 9 ∧
      Fintype.card (Fin 1 × Fin 5 ⊕ Fin 2 ⊕ Fin 2) = 9 ∧
      (barbellGraph 1 3 3 3).kemenyConstant = 21 ∧
      (barbellGraph 1 5 2 2).kemenyConstant = 353 / 15 ∧
      (barbellGraph 1 3 3 3).kemenyConstant < (barbellGraph 1 5 2 2).kemenyConstant := by
  have h1 : (barbellGraph 1 (9 / 3) (9 / 3) (9 / 3)).kemenyConstant = 21 := by
    rw [kemenyConstant_barbellGraph_big (by decide : 3 ≤ 9) (by decide : 3 ∣ 9)]
    norm_num
  have h2 : (barbellGraph 1 (9 / 3 + 2) (9 / 3 - 1) (9 / 3 - 1)).kemenyConstant = 353 / 15 := by
    rw [kemenyConstant_barbellGraph_biggest (by decide : 3 ≤ 9) (by decide : 3 ∣ 9)]
    norm_num
  have h1' : (barbellGraph 1 3 3 3).kemenyConstant = 21 := by simpa using h1
  have h2' : (barbellGraph 1 5 2 2).kemenyConstant = 353 / 15 := by simpa using h2
  refine ⟨card_verts_barbellGraph 1 3 3 3, card_verts_barbellGraph 1 5 2 2, h1', h2', ?_⟩
  rw [h1', h2']
  norm_num

/-- Concrete `n = 3` boundary barbell witness on `B(1, 3, 0, 0)` (where `b = c = 0`) and
`B(1, 1, 1, 1)` (where `a = 1`): both have `3` vertices, `2` edges, and Kemeny constant
`3 / 2 = K(P_3)`. -/
theorem barbellGraph_three_witness :
    Fintype.card (Fin 1 × Fin 3 ⊕ Fin 0 ⊕ Fin 0) = 3 ∧
      (barbellGraph 1 3 0 0).edgeFinset.card = 2 ∧
      (barbellGraph 1 3 0 0).kemenyConstant = 3 / 2 ∧
      (barbellGraph 1 1 1 1).kemenyConstant = 3 / 2 ∧
      (barbellGraph 1 3 0 0).kemenyConstant = (pathGraph 3).kemenyConstant := by
  have h1 : (barbellGraph 1 (3 / 3 + 2) (3 / 3 - 1) (3 / 3 - 1)).kemenyConstant = 3 / 2 := by
    rw [kemenyConstant_barbellGraph_biggest (by decide : 3 ≤ 3) (by decide : 3 ∣ 3)]
    norm_num
  have h2 : (barbellGraph 1 (3 / 3) (3 / 3) (3 / 3)).kemenyConstant = 3 / 2 := by
    rw [kemenyConstant_barbellGraph_big (by decide : 3 ≤ 3) (by decide : 3 ∣ 3)]
    norm_num
  have h1' : (barbellGraph 1 3 0 0).kemenyConstant = 3 / 2 := by simpa using h1
  have h2' : (barbellGraph 1 1 1 1).kemenyConstant = 3 / 2 := by simpa using h2
  have hedge : (barbellGraph 1 3 0 0).edgeFinset.card = 2 := by
    rw [card_edgeFinset_barbellGraph_one 3 0 0 (by decide)]
    decide
  have hP3 : (pathGraph 3).kemenyConstant = 3 / 2 := by
    rw [kemenyConstant_pathGraph_fin (by decide : 2 ≤ 3)]; norm_num
  exact ⟨card_verts_barbellGraph 1 3 0 0, hedge, h1', h2', h1'.trans hP3.symm⟩

/-- Concrete 5-vertex tree witness comparing `starGraph (0 : Fin 5)` against `pathGraph 5`:
verifies `μ(S_5, 0) = 4 ≤ 16 = μ(P_5, 0)`, `μ(S_5, 1) = 10 ≤ 16 = μ(P_5, 0)`, and strict
separation `K(S_5) = 7 / 2 < 11 / 2 = K(P_5)`. -/
theorem starGraph_five_vs_pathGraph_five_witness :
    (starGraph (0 : Fin 5)).IsTree ∧
      (starGraph (0 : Fin 5)).moment 0 = 4 ∧
      (starGraph (0 : Fin 5)).moment 1 = 10 ∧
      (pathGraph 5).moment 0 = 16 ∧
      (starGraph (0 : Fin 5)).moment 0 ≤ (pathGraph 5).moment 0 ∧
      (starGraph (0 : Fin 5)).moment 1 ≤ (pathGraph 5).moment 0 ∧
      (starGraph (0 : Fin 5)).kemenyConstant = 7 / 2 ∧
      (pathGraph 5).kemenyConstant = 11 / 2 ∧
      (starGraph (0 : Fin 5)).kemenyConstant < (pathGraph 5).kemenyConstant := by
  have hT : (starGraph (0 : Fin 5)).IsTree := isTree_starGraph 0
  have hm0 : (starGraph (0 : Fin 5)).moment 0 = 4 := by
    rw [moment_starGraph_fin_zero]; norm_num
  have hm1 : (starGraph (0 : Fin 5)).moment 1 = 10 := by
    rw [moment_starGraph_of_ne (by decide : (1 : Fin 5) ≠ 0)]; norm_num
  have hmp : (pathGraph 5).moment 0 = 16 := by
    rw [moment_pathGraph_fin (0 : Fin 5)]; norm_num
  have hK_s : (starGraph (0 : Fin 5)).kemenyConstant = 7 / 2 := by
    rw [kemenyConstant_starGraph_fin (by decide : 2 ≤ 5)]; norm_num
  have hK_p : (pathGraph 5).kemenyConstant = 11 / 2 := by
    rw [kemenyConstant_pathGraph_fin (by decide : 2 ≤ 5)]; norm_num
  have hm_le0 : (starGraph (0 : Fin 5)).moment 0 ≤ (pathGraph 5).moment 0 := by
    have h := IsTree.moment_le_pathGraph hT 0
    rw [moment_pathGraph] at h
    simp only [Nat.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Fintype.card_fin] at h
    rw [hmp]
    norm_num at h
    exact h
  have hm_le1 : (starGraph (0 : Fin 5)).moment 1 ≤ (pathGraph 5).moment 0 := by
    have h := IsTree.moment_le_pathGraph hT 1
    rw [moment_pathGraph] at h
    simp only [Nat.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Fintype.card_fin] at h
    rw [hmp]
    norm_num at h
    exact h
  have hK_le : (starGraph (0 : Fin 5)).kemenyConstant < (pathGraph 5).kemenyConstant := by
    have hle := IsTree.kemenyConstant_le_pathGraph hT
    rw [Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle (by rw [hK_s, hK_p]; norm_num)
  exact ⟨hT, hm0, hm1, hmp, hm_le0, hm_le1, hK_s, hK_p, hK_le⟩

end Witnesses

end Papers.arxiv_2108_01061

end
