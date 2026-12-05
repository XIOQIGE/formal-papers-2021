module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.Defs

/-!
# Extremal Tree Families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ (`arXiv:2103.15288v1`)

Formalization (under standard Lean axioms) of Section 3 Definition 3.1 and the target bound
formulas of Chang Liu and Jianping Li, *Sharp bounds on the zeroth-order general Randić index of
trees in terms of domination number* (`Zeroth-order.tex`,
`arXiv:2103.15288v1`).

## Main declarations

- **Bound formulas**:
  - `Papers.arxiv_2103_15288.boundF1`, `Papers.arxiv_2103_15288.boundF2`,
    `Papers.arxiv_2103_15288.boundF3`,
    `Papers.arxiv_2103_15288.boundF2_branches_agree_of_three_mul_eq_add_two`.
- **Section 3 Definition 3.1 extremal tree families**:
  - `Papers.arxiv_2103_15288.InTreeFamilyF1`, `Papers.arxiv_2103_15288.inTreeFamilyF1_congr`.
  - `Papers.arxiv_2103_15288.InTreeFamilyF2Literal`,
    `Papers.arxiv_2103_15288.inTreeFamilyF2Literal_congr`.
  - `Papers.arxiv_2103_15288.InTreeFamilyF2`, `Papers.arxiv_2103_15288.inTreeFamilyF2_congr`.
  - `Papers.arxiv_2103_15288.InTreeFamilyF3`, `Papers.arxiv_2103_15288.inTreeFamilyF3_congr`.
- **Erratum counterexamples for literal Definition 3.1(ii) at $\gamma = \lceil n / 3 \rceil$**:
  - `Papers.arxiv_2103_15288.erratum_inTreeFamilyF2Literal_pathGraph_three`,
    `Papers.arxiv_2103_15288.erratum_inTreeFamilyF2Literal_pathGraph_five`,
    `Papers.arxiv_2103_15288.erratum_inTreeFamilyF2Literal_pathGraph_six`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Definition 3.1 (lines 243–249): `InTreeFamilyF1`, `InTreeFamilyF2Literal`,
    `InTreeFamilyF2`, `InTreeFamilyF3`.
  - Section 3, Theorems 3.2 & 3.3 and Section 4, Theorems 4.1 & 4.2: `boundF1`, `boundF2`,
    `boundF3`.

## Formalization Notes

- **Definition 3.1(ii) boundary at $\gamma = \lceil n / 3 \rceil$ (`Zeroth-order.tex`, lines
  246, 272–277, 362)**: when $n \equiv 0 \pmod 3$ ($3\gamma - n = 0$) or $n \equiv 2 \pmod 3$
  ($3\gamma - n = 1$) with $n \ge 2$, the literal counts $3\gamma - n - 2$ in Definition 3.1(ii)
  are negative while line 362 of the proof identifies the unique extremal tree at
  $\gamma = \lceil n / 3 \rceil$ as $P_n$. Both `InTreeFamilyF2Literal` (with counterexamples on
  $P_3, P_5, P_6$) and the unified family `InTreeFamilyF2` are formalized here; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-- Target bound formula for the small-domination tree family $\mathcal{F}_1(n, \gamma)$:
$\bigl(\lfloor \frac{n-1}{\gamma} \rfloor^\alpha -
(\lfloor \frac{n-1}{\gamma} \rfloor - 1)^\alpha\bigr)
\bigl(n - \gamma \lfloor \frac{n-1}{\gamma} \rfloor\bigr) +
\gamma (\lfloor \frac{n-1}{\gamma} \rfloor - 1)^\alpha + 2(2^\alpha - 1)(\gamma - 1) +
(n - \gamma)$. -/
noncomputable def boundF1 (n γ : ℕ) (α : ℝ) : ℝ :=
  let q := (n - 1) / γ
  (((q : ℝ) ^ α - ((q - 1 : ℕ) : ℝ) ^ α) * ((n : ℝ) - (γ : ℝ) * (q : ℝ))) +
    (γ : ℝ) * ((q - 1 : ℕ) : ℝ) ^ α +
    2 * ((2 : ℝ) ^ α - 1) * ((γ : ℝ) - 1) + ((n : ℝ) - (γ : ℝ))

theorem boundF1_def (n γ : ℕ) (α : ℝ) :
    boundF1 n γ α =
      ((((n - 1) / γ : ℕ) : ℝ) ^ α - (((n - 1) / γ - 1 : ℕ) : ℝ) ^ α) *
          ((n : ℝ) - (γ : ℝ) * (((n - 1) / γ : ℕ) : ℝ)) +
        (γ : ℝ) * (((n - 1) / γ - 1 : ℕ) : ℝ) ^ α +
        2 * ((2 : ℝ) ^ α - 1) * ((γ : ℝ) - 1) + ((n : ℝ) - (γ : ℝ)) := by rfl

/-- Target bound formula for the large-domination tree family $\mathcal{F}_2(n, \gamma)$:
$(n - 2)\,2^\alpha + 2$ when $\gamma = \lceil n / 3 \rceil = (n + 2) / 3$, and
$(-3^\alpha + 3\cdot 2^\alpha - 1) n + 3(3^\alpha - 2\cdot 2^\alpha + 1)\gamma +
2(2^\alpha - 3^\alpha)$ otherwise. -/
noncomputable def boundF2 (n γ : ℕ) (α : ℝ) : ℝ :=
  if γ = (n + 2) / 3 then
    ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2
  else
    (-(3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α - 1) * (n : ℝ) +
      3 * ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (γ : ℝ) +
      2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α)

theorem boundF2_def (n γ : ℕ) (α : ℝ) :
    boundF2 n γ α =
      if γ = (n + 2) / 3 then
        ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2
      else
        (-(3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α - 1) * (n : ℝ) +
          3 * ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (γ : ℝ) +
          2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α) := by rfl

@[simp]
theorem boundF2_of_eq_ceil {n γ : ℕ} (h : γ = (n + 2) / 3) (α : ℝ) :
    boundF2 n γ α = ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2 := by
  simp [boundF2_def, h]

theorem boundF2_of_ne_ceil {n γ : ℕ} (h : γ ≠ (n + 2) / 3) (α : ℝ) :
    boundF2 n γ α =
      (-(3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α - 1) * (n : ℝ) +
        3 * ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (γ : ℝ) +
        2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α) := by
  simp [boundF2_def, h]

/-- At the boundary $3\gamma = n + 2$ (where $\gamma = (n + 2) / 3$ and $3\gamma - n = 2$), both
branches of `boundF2` coincide identically. -/
theorem boundF2_branches_agree_of_three_mul_eq_add_two {n γ : ℕ} (h : 3 * γ = n + 2) (α : ℝ) :
    ((n : ℝ) - 2) * (2 : ℝ) ^ α + 2 =
      (-(3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α - 1) * (n : ℝ) +
        3 * ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (γ : ℝ) +
        2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α) := by
  have hr : 3 * (γ : ℝ) = (n : ℝ) + 2 := by exact_mod_cast h
  linear_combination -((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * hr

/-- Target bound formula for the subdivided-star tree family $\mathcal{F}_3(n, \gamma)$:
$(n - \gamma)^\alpha + (n - \gamma) + (\gamma - 1)\,2^\alpha$. -/
noncomputable def boundF3 (n γ : ℕ) (α : ℝ) : ℝ :=
  ((n - γ : ℕ) : ℝ) ^ α + ((n - γ : ℕ) : ℝ) + ((γ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α

theorem boundF3_def (n γ : ℕ) (α : ℝ) :
    boundF3 n γ α =
      ((n - γ : ℕ) : ℝ) ^ α + ((n - γ : ℕ) : ℝ) + ((γ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ α := by rfl

/-- Extremal tree family $\mathcal{F}_1(n, \gamma)$ (`InTreeFamilyF1 G n γ`): $n$-vertex trees
with domination number $\gamma$ ($1 \le \gamma \le n / 3$) obtained from $\gamma$ stars of leaf
counts $\lfloor (n - \gamma) / \gamma \rfloor$ and $\lceil (n - \gamma) / \gamma \rceil$
(total vertex orders $\lfloor n / \gamma \rfloor$ and $\lceil n / \gamma \rceil$) by joining
$\gamma - 1$ disjoint pairs of pendent vertices across neighbouring stars to form a tree. -/
def InTreeFamilyF1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) : Prop :=
  G.IsTree ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧ 1 ≤ γ ∧ 3 * γ ≤ n ∧
    ∃ C : Finset V,
      C.card = γ ∧
      G.IsIndepSet (C : Set V) ∧
      (∀ u ∈ C, ∀ v ∈ C, G.degree u ≤ G.degree v + 1) ∧
      (∀ w : V, w ∉ C → (∃! c : V, c ∈ C ∧ G.Adj w c) ∧ G.degree w ≤ 2)

theorem inTreeFamilyF1_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) :
    InTreeFamilyF1 G n γ ↔
      G.IsTree ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧ 1 ≤ γ ∧ 3 * γ ≤ n ∧
        ∃ C : Finset V,
          C.card = γ ∧
          G.IsIndepSet (C : Set V) ∧
          (∀ u ∈ C, ∀ v ∈ C, G.degree u ≤ G.degree v + 1) ∧
          (∀ w : V, w ∉ C → (∃! c : V, c ∈ C ∧ G.Adj w c) ∧ G.degree w ≤ 2) := by rfl

/-- Literal degree-partition predicate for $\mathcal{F}_2(n, \gamma)$:
$n$-vertex trees $T$ with domination number $\gamma$ ($3\gamma \ge n + 2$, $2\gamma \le n$) such
that every vertex has at most one pendent neighbour, and there exists a minimum dominating set $D$
satisfying either:
(1) $D$ consists of $3\gamma - n - 2$ vertices of degree $3$ and $2(n - 2\gamma)$ vertices of
    degree $2$, while $\overline{D}$ consists of $n - 2\gamma + 2$ vertices of degree $2$ and
    $3\gamma - n$ pendent vertices; or
(2) $D$ consists of $n - 2\gamma$ vertices of degree $2$ and $3\gamma - n$ pendent vertices, while
    $\overline{D}$ consists of $2(n - 2\gamma + 1)$ vertices of degree $2$ and $3\gamma - n - 2$
    vertices of degree $3$, and each vertex in $\overline{D}$ has a unique neighbour in $D$. -/
def InTreeFamilyF2Literal {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) : Prop :=
  G.IsTree ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧
    n + 2 ≤ 3 * γ ∧ 2 * γ ≤ n ∧
    (∀ u : V, (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.degree w = 1).card ≤ 1) ∧
    ∃ D : Finset V,
      G.IsDominatingSet (D : Set V) ∧ D.card = γ ∧
      (((∀ v ∈ D, G.degree v = 2 ∨ G.degree v = 3) ∧
          (D.filter fun v ↦ G.degree v = 3).card = 3 * γ - n - 2 ∧
          (D.filter fun v ↦ G.degree v = 2).card = 2 * (n - 2 * γ) ∧
          (∀ v : V, v ∉ D → G.degree v = 1 ∨ G.degree v = 2) ∧
          ((Finset.univ.filter fun v ↦ G.degree v = 2).card -
            (D.filter fun v ↦ G.degree v = 2).card) = n - 2 * γ + 2 ∧
          ((Finset.univ.filter fun v ↦ G.degree v = 1).card -
            (D.filter fun v ↦ G.degree v = 1).card) = 3 * γ - n) ∨
       ((∀ v ∈ D, G.degree v = 1 ∨ G.degree v = 2) ∧
          (D.filter fun v ↦ G.degree v = 2).card = n - 2 * γ ∧
          (D.filter fun v ↦ G.degree v = 1).card = 3 * γ - n ∧
          (∀ v : V, v ∉ D → G.degree v = 2 ∨ G.degree v = 3) ∧
          ((Finset.univ.filter fun v ↦ G.degree v = 2).card -
            (D.filter fun v ↦ G.degree v = 2).card) = 2 * (n - 2 * γ + 1) ∧
          ((Finset.univ.filter fun v ↦ G.degree v = 3).card -
            (D.filter fun v ↦ G.degree v = 3).card) = 3 * γ - n - 2 ∧
          (∀ v : V, v ∉ D → (D.filter fun u ↦ G.Adj v u).card = 1)))

theorem inTreeFamilyF2Literal_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) :
    InTreeFamilyF2Literal G n γ ↔
      G.IsTree ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧
        n + 2 ≤ 3 * γ ∧ 2 * γ ≤ n ∧
        (∀ u : V, (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.degree w = 1).card ≤ 1) ∧
        ∃ D : Finset V,
          G.IsDominatingSet (D : Set V) ∧ D.card = γ ∧
          (((∀ v ∈ D, G.degree v = 2 ∨ G.degree v = 3) ∧
              (D.filter fun v ↦ G.degree v = 3).card = 3 * γ - n - 2 ∧
              (D.filter fun v ↦ G.degree v = 2).card = 2 * (n - 2 * γ) ∧
              (∀ v : V, v ∉ D → G.degree v = 1 ∨ G.degree v = 2) ∧
              ((Finset.univ.filter fun v ↦ G.degree v = 2).card -
                (D.filter fun v ↦ G.degree v = 2).card) = n - 2 * γ + 2 ∧
              ((Finset.univ.filter fun v ↦ G.degree v = 1).card -
                (D.filter fun v ↦ G.degree v = 1).card) = 3 * γ - n) ∨
           ((∀ v ∈ D, G.degree v = 1 ∨ G.degree v = 2) ∧
              (D.filter fun v ↦ G.degree v = 2).card = n - 2 * γ ∧
              (D.filter fun v ↦ G.degree v = 1).card = 3 * γ - n ∧
              (∀ v : V, v ∉ D → G.degree v = 2 ∨ G.degree v = 3) ∧
              ((Finset.univ.filter fun v ↦ G.degree v = 2).card -
                (D.filter fun v ↦ G.degree v = 2).card) = 2 * (n - 2 * γ + 1) ∧
              ((Finset.univ.filter fun v ↦ G.degree v = 3).card -
                (D.filter fun v ↦ G.degree v = 3).card) = 3 * γ - n - 2 ∧
              (∀ v : V, v ∉ D → (D.filter fun u ↦ G.Adj v u).card = 1))) := by rfl

/-- Extremal tree family $\mathcal{F}_2(n, \gamma)$ (`InTreeFamilyF2 G n γ`): unifies the path
family $G \cong P_n$ at $\gamma = \lceil n / 3 \rceil = (n + 2) / 3$ ($n \ge 2$) with
`InTreeFamilyF2Literal G n γ` for $\frac{n + 3}{3} \le \gamma \le \frac{n}{2}$ (and agrees with
both at $3\gamma = n + 2$). -/
def InTreeFamilyF2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) : Prop :=
  (2 ≤ n ∧ Fintype.card V = n ∧ γ = (n + 2) / 3 ∧ Nonempty (G ≃g pathGraph n)) ∨
    InTreeFamilyF2Literal G n γ

theorem inTreeFamilyF2_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) :
    InTreeFamilyF2 G n γ ↔
      (2 ≤ n ∧ Fintype.card V = n ∧ γ = (n + 2) / 3 ∧ Nonempty (G ≃g pathGraph n)) ∨
        InTreeFamilyF2Literal G n γ := by rfl

/-- Extremal subdivided-star tree family $\mathcal{F}_3(n, \gamma)$ (`InTreeFamilyF3 G n γ`):
$n$-vertex trees ($n \ge 2$) with domination number $\gamma$ obtained from the star
$S_{n - \gamma + 1}$ by attaching a pendant edge to each of $\gamma - 1$ pendent vertices of
$S_{n - \gamma + 1}$. -/
def InTreeFamilyF3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) : Prop :=
  G.IsTree ∧ 2 ≤ n ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧
    ∃ c : V,
      G.degree c = n - γ ∧
      (∀ u : V, G.Adj c u →
        G.degree u = 1 ∨ (G.degree u = 2 ∧ ∃ w : V, w ≠ c ∧ G.Adj u w ∧ G.degree w = 1)) ∧
      (Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 2).card = γ - 1 ∧
      (Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 1).card = n - γ - (γ - 1)

theorem inTreeFamilyF3_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n γ : ℕ) :
    InTreeFamilyF3 G n γ ↔
      G.IsTree ∧ 2 ≤ n ∧ Fintype.card V = n ∧ G.dominationNumber = γ ∧
        ∃ c : V,
          G.degree c = n - γ ∧
          (∀ u : V, G.Adj c u →
            G.degree u = 1 ∨ (G.degree u = 2 ∧ ∃ w : V, w ≠ c ∧ G.Adj u w ∧ G.degree w = 1)) ∧
          (Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 2).card = γ - 1 ∧
          (Finset.univ.filter fun u ↦ G.Adj c u ∧ G.degree u = 1).card = n - γ - (γ - 1) := by rfl

private lemma inTreeFamilyF1_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) {n γ : ℕ} (h : InTreeFamilyF1 G n γ) : InTreeFamilyF1 H n γ := by
  classical
  rcases h with ⟨hT, hcard, hdom, h1, h3, C, hCcard, hindep, hbal, hw⟩
  refine ⟨f.symm.isTree_iff.mpr hT, Fintype.card_congr f.symm.toEquiv |>.trans hcard,
    f.dominationNumber_eq.symm.trans hdom, h1, h3, C.map f.toEquiv.toEmbedding,
    (Finset.card_map _).trans hCcard, ?_, ?_, ?_⟩
  · intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_map_equiv] at hx hy
    exact hindep hx hy (fun heq ↦ hne (f.symm.injective heq)) ((f.symm.map_adj_iff).mpr hadj)
  · intro u hu v hv
    rw [Finset.mem_map_equiv] at hu hv
    simpa [f.symm.degree_eq] using hbal (f.symm u) hu (f.symm v) hv
  · intro w hwC
    rw [Finset.mem_map_equiv] at hwC
    obtain ⟨⟨c, ⟨hcC, hadj⟩, huniq⟩, hdeg⟩ := hw (f.symm w) hwC
    have hfc : f c ∈ C.map f.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨c, hcC, rfl⟩
    refine ⟨⟨f c, ⟨hfc, ?_⟩, fun c' ⟨hc'C, hadj'⟩ ↦ ?_⟩, ?_⟩
    · simpa using (f.map_adj_iff).mpr hadj
    · rw [Finset.mem_map_equiv] at hc'C
      have heq := huniq (f.symm c') ⟨hc'C, by simpa using (f.symm.map_adj_iff).mpr hadj'⟩
      exact f.symm.injective (by simpa using heq)
    · simpa [f.symm.degree_eq] using hdeg

/-- Graph isomorphism invariance of `InTreeFamilyF1`. -/
theorem inTreeFamilyF1_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (n γ : ℕ) :
    InTreeFamilyF1 G n γ ↔ InTreeFamilyF1 H n γ :=
  ⟨inTreeFamilyF1_map e, inTreeFamilyF1_map e.symm⟩

private lemma inTreeFamilyF2Literal_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) {n γ : ℕ} (h : InTreeFamilyF2Literal G n γ) : InTreeFamilyF2Literal H n γ := by
  classical
  rcases h with ⟨hT, hcard, hdom, h3, h2, hleaf, D, hDdom, hDcard, hcases⟩
  have hmap_filter : ∀ (S : Finset V) (P : V → Prop) (Q : W → Prop)
      [DecidablePred P] [DecidablePred Q],
      (∀ x, P x ↔ Q (f x)) →
      (S.filter P).card = ((S.map f.toEquiv.toEmbedding).filter Q).card := by
    intro S P Q _ _ hPQ
    rw [← Finset.card_map f.toEquiv.toEmbedding]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨hxS, hPx⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, (hPQ x).mp hPx⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hQy⟩
      exact ⟨x, ⟨hxS, (hPQ x).mpr hQy⟩, rfl⟩
  have huniv_map : (Finset.univ : Finset V).map f.toEquiv.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨f.symm y, by simp⟩
  let D' := D.map f.toEquiv.toEmbedding
  have hD'_dom : H.IsDominatingSet (D' : Set W) := by
    have himg : (D' : Set W) = f '' (D : Set V) := by
      ext y; simp [D']
    rw [himg]
    exact (f.isDominatingSet_image_iff (D : Set V)).mpr hDdom
  refine ⟨f.symm.isTree_iff.mpr hT, Fintype.card_congr f.symm.toEquiv |>.trans hcard,
    f.dominationNumber_eq.symm.trans hdom, h3, h2, ?_, D', hD'_dom,
    (Finset.card_map _).trans hDcard, ?_⟩
  · intro u
    have h1 := hleaf (f.symm u)
    have hc := hmap_filter Finset.univ
      (fun w ↦ G.Adj (f.symm u) w ∧ G.degree w = 1)
      (fun w ↦ H.Adj u w ∧ H.degree w = 1)
      (fun x ↦ by simp [← f.map_adj_iff, f.degree_eq])
    rw [huniv_map] at hc
    omega
  · have hdeg_univ : ∀ k, (Finset.univ.filter fun v : V ↦ G.degree v = k).card =
        (Finset.univ.filter fun v : W ↦ H.degree v = k).card := by
      intro k
      have hc := hmap_filter Finset.univ (fun v ↦ G.degree v = k) (fun v ↦ H.degree v = k)
        (fun x ↦ by simp [f.degree_eq])
      simpa [huniv_map] using hc
    have hdeg_D : ∀ k, (D.filter fun v ↦ G.degree v = k).card =
        (D'.filter fun v ↦ H.degree v = k).card := fun k ↦
      hmap_filter D (fun v ↦ G.degree v = k) (fun v ↦ H.degree v = k)
        (fun x ↦ by simp [f.degree_eq])
    rcases hcases with ⟨hdD, hc3, hc2, hdC, hcC2, hcC1⟩ | ⟨hdD, hc2, hc1, hdC, hcC2, hcC3, h1nbr⟩
    · left
      refine ⟨?_, by simpa only [← hdeg_D 3] using hc3, by simpa only [← hdeg_D 2] using hc2,
        ?_, by simpa only [← hdeg_univ 2, ← hdeg_D 2] using hcC2,
        by simpa only [← hdeg_univ 1, ← hdeg_D 1] using hcC1⟩
      · intro v hv
        rw [Finset.mem_map_equiv] at hv
        simpa [f.symm.degree_eq] using hdD (f.symm v) hv
      · intro v hv
        rw [Finset.mem_map_equiv] at hv
        simpa [f.symm.degree_eq] using hdC (f.symm v) hv
    · right
      refine ⟨?_, by simpa only [← hdeg_D 2] using hc2, by simpa only [← hdeg_D 1] using hc1,
        ?_, by simpa only [← hdeg_univ 2, ← hdeg_D 2] using hcC2,
        by simpa only [← hdeg_univ 3, ← hdeg_D 3] using hcC3, ?_⟩
      · intro v hv
        rw [Finset.mem_map_equiv] at hv
        simpa [f.symm.degree_eq] using hdD (f.symm v) hv
      · intro v hv
        rw [Finset.mem_map_equiv] at hv
        simpa [f.symm.degree_eq] using hdC (f.symm v) hv
      · intro v hv
        rw [Finset.mem_map_equiv] at hv
        have h1 := h1nbr (f.symm v) hv
        rw [← hmap_filter D (fun u ↦ G.Adj (f.symm v) u) (fun u ↦ H.Adj v u)
          (fun x ↦ by simp [← f.map_adj_iff]), h1]

/-- Graph isomorphism invariance of `InTreeFamilyF2Literal`. -/
theorem inTreeFamilyF2Literal_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (n γ : ℕ) :
    InTreeFamilyF2Literal G n γ ↔ InTreeFamilyF2Literal H n γ :=
  ⟨inTreeFamilyF2Literal_map e, inTreeFamilyF2Literal_map e.symm⟩

/-- Graph isomorphism invariance of `InTreeFamilyF2`. -/
theorem inTreeFamilyF2_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (n γ : ℕ) :
    InTreeFamilyF2 G n γ ↔ InTreeFamilyF2 H n γ := by
  simp only [inTreeFamilyF2_iff, inTreeFamilyF2Literal_congr e]
  constructor
  · rintro (⟨h2, hc, hg, ⟨iso⟩⟩ | h)
    · exact Or.inl ⟨h2, Fintype.card_congr e.symm.toEquiv |>.trans hc, hg, ⟨e.symm.trans iso⟩⟩
    · exact Or.inr h
  · rintro (⟨h2, hc, hg, ⟨iso⟩⟩ | h)
    · exact Or.inl ⟨h2, Fintype.card_congr e.toEquiv |>.trans hc, hg, ⟨e.trans iso⟩⟩
    · exact Or.inr h

private lemma inTreeFamilyF3_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) {n γ : ℕ} (h : InTreeFamilyF3 G n γ) : InTreeFamilyF3 H n γ := by
  classical
  rcases h with ⟨hT, hn2, hcard, hdom, c, hdegc, hnbr, hc2, hc1⟩
  have hdeg_fc : H.degree (f c) = n - γ := by
    have := f.degree_eq c
    omega
  refine ⟨f.symm.isTree_iff.mpr hT, hn2, Fintype.card_congr f.symm.toEquiv |>.trans hcard,
    f.dominationNumber_eq.symm.trans hdom, f c, hdeg_fc, ?_, ?_, ?_⟩
  · intro u hadj
    have hadj' : G.Adj c (f.symm u) := by simpa using (f.symm.map_adj_iff).mpr hadj
    rcases hnbr (f.symm u) hadj' with hd1 | ⟨hd2, w, hwc, huw, hdw⟩
    · exact Or.inl (by simpa [f.symm.degree_eq] using hd1)
    · have hdeg_fw : H.degree (f w) = 1 := by
        have := f.degree_eq w
        omega
      refine Or.inr ⟨by simpa [f.symm.degree_eq] using hd2, f w,
        fun heq ↦ hwc (f.injective heq), ?_, hdeg_fw⟩
      simpa using (f.map_adj_iff).mpr huw
  · rw [← hc2]
    symm
    refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hd : H.degree (f x) = 2 := by
        have := f.degree_eq x
        have := hx.2.2
        omega
      exact ⟨Finset.mem_univ _, (f.map_adj_iff).mpr hx.2.1, hd⟩
    · intro x _ y _ heq; exact f.injective heq
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (f.symm.map_adj_iff).mpr hy.2.1,
        by simpa [f.symm.degree_eq] using hy.2.2⟩, by simp⟩
  · rw [← hc1]
    symm
    refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hd : H.degree (f x) = 1 := by
        have := f.degree_eq x
        have := hx.2.2
        omega
      exact ⟨Finset.mem_univ _, (f.map_adj_iff).mpr hx.2.1, hd⟩
    · intro x _ y _ heq; exact f.injective heq
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using (f.symm.map_adj_iff).mpr hy.2.1,
        by simpa [f.symm.degree_eq] using hy.2.2⟩, by simp⟩

/-- Graph isomorphism invariance of `InTreeFamilyF3`. -/
theorem inTreeFamilyF3_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (n γ : ℕ) :
    InTreeFamilyF3 G n γ ↔ InTreeFamilyF3 H n γ :=
  ⟨inTreeFamilyF3_map e, inTreeFamilyF3_map e.symm⟩

/-! ### Erratum Counterexamples for Literal Definition 3.1(ii) at $\gamma = \lceil n / 3 \rceil$ -/

/-- Erratum counterexample ($n = 3, \gamma = 1$): `pathGraph 3` is an extremal $3$-vertex tree with
$\gamma = \lceil 3 / 3 \rceil = 1$ attaining $(3 - 2)\,2^\alpha + 2$, and belongs to
`InTreeFamilyF2`, but does not satisfy `InTreeFamilyF2Literal` because $3\gamma = 3 < 3 + 2$. -/
theorem erratum_inTreeFamilyF2Literal_pathGraph_three (α : ℝ) :
    (pathGraph 3).IsTree ∧ (pathGraph 3).dominationNumber = 1 ∧ 1 = (3 + 2) / 3 ∧
      (pathGraph 3).genZerothOrderRandicIndex α = boundF2 3 1 α ∧
      InTreeFamilyF2 (pathGraph 3) 3 1 ∧
      ¬ InTreeFamilyF2Literal (pathGraph 3) 3 1 := by
  refine ⟨isTree_pathGraph.mpr (by decide), by simpa using dominationNumber_pathGraph 3, rfl,
    ?_, ?_, ?_⟩
  · rw [genZerothOrderRandicIndex_pathGraph (by decide), boundF2_of_eq_ceil rfl]
  · exact Or.inl ⟨by decide, Fintype.card_fin 3, rfl, ⟨Iso.refl⟩⟩
  · intro h; have := h.2.2.2.1; omega

/-- Erratum counterexample ($n = 5, \gamma = 2$): `pathGraph 5` is the unique $5$-vertex tree with
$\gamma = \lceil 5 / 3 \rceil = 2$ attaining $(5 - 2)\,2^\alpha + 2$, and belongs to
`InTreeFamilyF2`, but does not satisfy `InTreeFamilyF2Literal` because $3\gamma = 6 < 5 + 2$. -/
theorem erratum_inTreeFamilyF2Literal_pathGraph_five (α : ℝ) :
    (pathGraph 5).IsTree ∧ (pathGraph 5).dominationNumber = 2 ∧ 2 = (5 + 2) / 3 ∧
      (pathGraph 5).genZerothOrderRandicIndex α = boundF2 5 2 α ∧
      InTreeFamilyF2 (pathGraph 5) 5 2 ∧
      ¬ InTreeFamilyF2Literal (pathGraph 5) 5 2 := by
  refine ⟨isTree_pathGraph.mpr (by decide), by simpa using dominationNumber_pathGraph 5, rfl,
    ?_, ?_, ?_⟩
  · rw [genZerothOrderRandicIndex_pathGraph (by decide), boundF2_of_eq_ceil rfl]
  · exact Or.inl ⟨by decide, Fintype.card_fin 5, rfl, ⟨Iso.refl⟩⟩
  · intro h; have := h.2.2.2.1; omega

/-- Erratum counterexample ($n = 6, \gamma = 2$): `pathGraph 6` has $\gamma = \lceil 6 / 3 \rceil
= 2$ and attains $(6 - 2)\,2^\alpha + 2$, belonging to `InTreeFamilyF2`, whereas
`InTreeFamilyF2Literal (pathGraph 6) 6 2` fails ($3\gamma = 6 < 6 + 2$). -/
theorem erratum_inTreeFamilyF2Literal_pathGraph_six (α : ℝ) :
    (pathGraph 6).IsTree ∧ (pathGraph 6).dominationNumber = 2 ∧ 2 = (6 + 2) / 3 ∧
      (pathGraph 6).genZerothOrderRandicIndex α = boundF2 6 2 α ∧
      InTreeFamilyF2 (pathGraph 6) 6 2 ∧
      ¬ InTreeFamilyF2Literal (pathGraph 6) 6 2 := by
  refine ⟨isTree_pathGraph.mpr (by decide), by simpa using dominationNumber_pathGraph 6, rfl,
    ?_, ?_, ?_⟩
  · rw [genZerothOrderRandicIndex_pathGraph (by decide), boundF2_of_eq_ceil rfl]
  · exact Or.inl ⟨by decide, Fintype.card_fin 6, rfl, ⟨Iso.refl⟩⟩
  · intro h; have := h.2.2.2.1; omega

end Papers.arxiv_2103_15288
