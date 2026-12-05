module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Corona
public import Papers.arxiv_2111_04363.Defs

import Mathlib.Tactic.FinCases

/-!
# Restrained Double Roman Domination of Corona Graphs

General, complete, complete bipartite, and iterated corona formulas and sharp bounds for double
Roman domination and restrained double Roman domination on the Frucht–Harary corona
`SimpleGraph.corona` under standard Lean axioms.

## Main declarations

- **Unit-fiber and pendant corona infrastructure**:
  `coronaUniqueIso`, `doubleRomanDominationNumber_corona_of_unique`,
  `restrainedDoubleRomanDominationNumber_corona_of_unique`,
  `coronaUnitWeight`, `coronaUnitWeight_def`, `sum_coronaUnitWeight`,
  `two_le_coronaUnitWeight_of_drd`, `coronaUnitWeight_eq_two_iff_of_drd`,
  `three_le_coronaUnitWeight_of_two_le_inl`,
  `exists_adj_two_le_inl_of_coronaUnitWeight_eq_two`,
  `one_le_leaf_of_rdrd`, `exists_adj_inl_eq_zero_of_rdrd`,
  `two_le_coronaUnitWeight_of_rdrd`, `coronaUnitWeight_eq_two_iff_of_rdrd`,
  `three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton`.
- **General coronas $G \odot H$ with $|V(H)| \ge 2$**:
  `three_mul_card_le_doubleRomanDominationNumber_corona`,
  `doubleRomanDominationNumber_corona_of_nontrivial`,
  `three_mul_card_le_restrainedDoubleRomanDominationNumber_corona`,
  `restrainedDoubleRomanDominationNumber_corona_of_not_isIsolated`,
  `restrainedDoubleRomanDominationNumber_corona_of_connected`,
  `corona_thm51_counterexample_edgeless`, `corona_thm51_counterexample_k2_disj_k1`.
- **Bounds on $G \odot K_1$ and exact values on $K_n \odot K_1$**:
  `two_mul_card_add_one_le_doubleRomanDominationNumber_corona_unit`,
  `two_mul_card_add_one_le_restrainedDoubleRomanDominationNumber_corona_unit`,
  `restrainedDoubleRomanDominationNumber_corona_unit_le_three_mul_card`,
  `restrainedDoubleRomanDominationNumber_corona_unit_bounds`,
  `restrainedDoubleRomanDominationNumber_top_corona_unit`.
- **Complete bipartite coronas $K_{p,q} \odot K_1$**:
  `doubleRomanDominationNumber_completeBipartiteGraph_corona_unit`,
  `restrainedDoubleRomanDominationNumber_completeBipartiteGraph_corona_unit`,
  `completeBipartiteGraph_corona_unit_counterexample_one_two`.
- **Iterated coronas $(G \odot K_1) \odot K_1$**:
  `iteratedCoronaUnitWeight`, `sum_iteratedCoronaUnitWeight`,
  `doubleRomanDominationNumber_iterated_corona_unit`,
  `restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq`,
  `restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_not_isIsolated`,
  `restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_connected`,
  `iterated_corona_unit_counterexample_k1`,
  `iterated_corona_unit_counterexample_k2_disj_k1`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`):
- Section 5, Theorem 5.1 (lines 587–593): $\gamma_{rdR}(G \odot H) = 3n$ when $|V(H)| \ge 2$ and
  $H$ has no isolated vertices (in particular when $H$ is connected and nontrivial).
- Section 5, Theorem 5.2, `` (lines 595–600): sharp bounds
  $2n + 1 \le \gamma_{rdR}(G \odot K_1) \le 3n$ for any connected graph $G$ of order $n$.
- Section 5, Theorem 5.3 (lines 602–615): exact formula for $\gamma_{rdR}(K_n \odot K_1)$.
- Section 5, Theorem 5.8, `` (lines 730–739): exact formula for
  $\gamma_{dR}(K_{p,q} \odot K_1)$.
- Section 5, Theorem 5.9, `` (lines 741–743): $\gamma_{dR}((G \odot K_1) \odot K_1)
  = 5n$ for any finite graph $G$ of order $n$.
- Section 5, Proposition 5.10, `` (lines 745–775): repaired exact formula for
  $\gamma_{rdR}(K_{p,q} \odot K_1)$.
- Section 5, Theorem 5.11 (lines 779–796): exact general formula
  $\gamma_{rdR}((G \odot K_1) \odot K_1) = 5n + |\{u \in V(G) \mid u \text{ is isolated in } G\}|$
  and specialization $\gamma_{rdR}((G \odot K_1) \odot K_1) = 5n$ when $G$ has no isolated
  vertices.

## Formalization Notes

Three statements in Section 5 of `arXiv:2111.04363v1` require mild additional hypotheses or
repaired boundary values:
1. **Section 5, Theorem 5.1 (lines 587–593)**: The proof assigns $3$ to every vertex of $G$ and $0$
   to every fiber vertex of $H$, which requires each fiber copy of $H$ to have no isolated vertices
   so that `0`-labeled fiber vertices have `0`-neighbors. When $H$ contains an isolated vertex, the
   corresponding fiber leaf cannot receive $0$ under an RDRD-function: for $G = P_2$ ($n = 2$) and
   $H = \overline{K_2}$, $\gamma_{rdR}(G \odot H) = 8 \ne 6$
   (`corona_thm51_counterexample_edgeless`), and for $G = P_2$ and $H = P_2 \oplus P_1$
   ($\Delta(H) = 1$), $\gamma_{rdR}(G \odot H) = 8 \ne 6$
   (`corona_thm51_counterexample_k2_disj_k1`). Adding `∀ w, ¬ H.IsIsolated w` (satisfied in
   particular when $H$ is connected with $|V(H)| \ge 2$) yields $\gamma_{rdR}(G \odot H) = 3n$.
2. **Section 5, Proposition 5.10, `` (lines 745–775)**: Case 1 identifies
   $K_{1,q} \odot K_1$ with a wounded spider $ws(1, q, q - 1)$ and concludes
   $\gamma_{rdR}(K_{p,q} \odot K_1) = 3(p + q)$ whenever $p = 1$ or $q = 1$. While
   $\gamma_{rdR}(K_{1,1} \odot K_1) = \gamma_{rdR}(P_4) = 6 = 3(1 + 1)$, for $p = 1, q \ge 2$ (and
   symmetrically $q = 1, p \ge 2$) the true value is $3(p + q) - 1$: at $p = 1, q = 2$,
   $\gamma_{rdR}(K_{1,2} \odot K_1) = 8 \ne 9$
   (`completeBipartiteGraph_corona_unit_counterexample_one_two`).
3. **Section 5, Theorem 5.11 (lines 779–796)**: The proof assigns $0$ to every base vertex $u_i \in
   V(G)$ and $2$ or $1$ to all remaining vertices of $(G \odot K_1) \odot K_1$. When $u_i$ is
   isolated in $G$, $u_i$ has no neighbor in $V_0$, violating the restrained condition; each
   isolated vertex of $G$ induces an isolated $P_4$ component in $(G \odot K_1) \odot K_1$ of
   minimum RDRD weight $6$ rather than $5$. For any finite graph $G$,
   $\gamma_{rdR}((G \odot K_1) \odot K_1) = 5|V(G)| + |\{u \mid G.\mathrm{IsIsolated}\ u\}|$
   (`restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq`), giving $6 \ne 5$ on $G = P_1$
   (`iterated_corona_unit_counterexample_k1`) and $16 \ne 15$ on $G = P_2 \oplus P_1$
   (`iterated_corona_unit_counterexample_k2_disj_k1`).
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Unit-Fiber and Pendant Corona Infrastructure -/

section UnitCoronaHelpers

variable {V W : Type*}

/-- Any corona `G.corona H` over a singleton fiber `[Unique W]` is canonically isomorphic to the
standard unit-fiber corona `G.corona (⊤ : SimpleGraph Unit)`. -/
def coronaUniqueIso [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.corona H ≃g G.corona (⊤ : SimpleGraph Unit) :=
  SimpleGraph.Iso.coronaCongr SimpleGraph.Iso.refl
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ default
      left_inv := fun w ↦ Subsingleton.elim default w
      right_inv := fun u ↦ Subsingleton.elim () u
      map_rel_iff' := fun {x y} ↦ by simp [Subsingleton.elim x y] }

@[simp]
lemma coronaUniqueIso_apply_inl [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    coronaUniqueIso G H (.inl u) = .inl u := rfl

@[simp]
lemma coronaUniqueIso_apply_inr [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    coronaUniqueIso G H (.inr p) = .inr (p.1, ()) := rfl

@[simp]
lemma coronaUniqueIso_symm_apply_inl [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (coronaUniqueIso G H).symm (.inl u) = .inl u := rfl

@[simp]
lemma coronaUniqueIso_symm_apply_inr [Unique W] (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V × Unit) : (coronaUniqueIso G H).symm (.inr p) = .inr (p.1, default) := rfl

/-- Transfer of $\gamma_{dR}(G \odot H)$ for `[Unique W]` to `G.corona (⊤ : SimpleGraph Unit)`. -/
theorem doubleRomanDominationNumber_corona_of_unique [Fintype V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    doubleRomanDominationNumber (G.corona H) =
      doubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) :=
  doubleRomanDominationNumber_congr (coronaUniqueIso G H)

/-- Transfer of $\gamma_{rdR}(G \odot H)$ for `[Unique W]` to `G.corona (⊤ : SimpleGraph Unit)`. -/
theorem restrainedDoubleRomanDominationNumber_corona_of_unique [Fintype V] [Unique W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    restrainedDoubleRomanDominationNumber (G.corona H) =
      restrainedDoubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) :=
  restrainedDoubleRomanDominationNumber_congr (coronaUniqueIso G H)

/-- In `G.corona (⊤ : SimpleGraph Unit)`, the pendant leaf `.inr (u, ())` is adjacent solely to
its attachment vertex `.inl u`. -/
lemma corona_unit_adj_inr_iff (G : SimpleGraph V) (u : V) (z : V ⊕ V × Unit) :
    (G.corona (⊤ : SimpleGraph Unit)).Adj (.inr (u, ())) z ↔ z = .inl u := by
  cases z with
  | inl v => simp [eq_comm]
  | inr p => simp

/-- In `G.corona (⊤ : SimpleGraph Unit)`, a base vertex `.inl u` is adjacent strictly to its
pendant leaf `.inr (u, ())` and to base vertices `.inl v` with `G.Adj u v`. -/
lemma corona_unit_adj_inl_iff (G : SimpleGraph V) (u : V) (z : V ⊕ V × Unit) :
    (G.corona (⊤ : SimpleGraph Unit)).Adj (.inl u) z ↔
      z = .inr (u, ()) ∨ ∃ v : V, z = .inl v ∧ G.Adj u v := by
  cases z with
  | inl v => simp
  | inr p => cases p.2; simp [Prod.ext_iff, eq_comm]

/-- Combined weight $f(u) + f(u')$ of a base vertex `u` and its attached leaf `(u, ())` in the
unit-fiber corona `G.corona (⊤ : SimpleGraph Unit)`. -/
def coronaUnitWeight (f : V ⊕ V × Unit → ℕ) (u : V) : ℕ :=
  f (.inl u) + f (.inr (u, ()))

/-- Definitional unfolding of `coronaUnitWeight`. -/
lemma coronaUnitWeight_def (f : V ⊕ V × Unit → ℕ) (u : V) :
    coronaUnitWeight f u = f (.inl u) + f (.inr (u, ())) := rfl

/-- Summing `coronaUnitWeight f u` across all base vertices `u : V` recovers `drdWeight f`. -/
theorem sum_coronaUnitWeight [Fintype V] (f : V ⊕ V × Unit → ℕ) :
    ∑ u : V, coronaUnitWeight f u = drdWeight f := by
  simp only [coronaUnitWeight, drdWeight_def, Finset.sum_add_distrib, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique]

private lemma inl_eq_three_of_leaf_eq_zero_of_drd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) {u : V}
    (h0 : f (.inr (u, ())) = 0) : f (.inl u) = 3 := by
  rcases hf.zero_dom h0 with ⟨z₁, z₂, hne, ha₁, ha₂, -⟩ | ⟨z, ha, hfz⟩
  · rw [corona_unit_adj_inr_iff] at ha₁ ha₂
    exact absurd (ha₁.trans ha₂.symm) hne
  · rwa [(corona_unit_adj_inr_iff G u z).mp ha] at hfz

private lemma two_le_inl_of_leaf_eq_one_of_drd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) {u : V}
    (h1 : f (.inr (u, ())) = 1) : 2 ≤ f (.inl u) := by
  obtain ⟨z, ha, hfz⟩ := hf.one_dom h1
  rwa [(corona_unit_adj_inr_iff G u z).mp ha] at hfz

/-- Under any DRD-function on `G.corona (⊤ : SimpleGraph Unit)`, every base-and-leaf pair has
combined weight `2 ≤ coronaUnitWeight f u`. -/
theorem two_le_coronaUnitWeight_of_drd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    2 ≤ coronaUnitWeight f u := by
  rw [coronaUnitWeight_def]
  rcases (by omega : f (.inr (u, ())) = 0 ∨ f (.inr (u, ())) = 1 ∨ 2 ≤ f (.inr (u, ()))) with
    h0 | h1 | h2
  · have := inl_eq_three_of_leaf_eq_zero_of_drd hf h0; omega
  · have := two_le_inl_of_leaf_eq_one_of_drd hf h1; omega
  · omega

/-- Under any DRD-function on `G.corona (⊤ : SimpleGraph Unit)`, `coronaUnitWeight f u = 2` holds
if and only if `f (.inl u) = 0` and `f (.inr (u, ())) = 2`. -/
theorem coronaUnitWeight_eq_two_iff_of_drd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    coronaUnitWeight f u = 2 ↔ f (.inl u) = 0 ∧ f (.inr (u, ())) = 2 := by
  rw [coronaUnitWeight_def]
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by omega⟩
  rcases (by omega : f (.inr (u, ())) = 0 ∨ f (.inr (u, ())) = 1 ∨ 2 ≤ f (.inr (u, ()))) with
    h0 | h1 | h2
  · have := inl_eq_three_of_leaf_eq_zero_of_drd hf h0; omega
  · have := two_le_inl_of_leaf_eq_one_of_drd hf h1; omega
  · omega

/-- Under any DRD-function on `G.corona (⊤ : SimpleGraph Unit)`, if a base vertex receives at least
`2`, then its unit weight is at least `3`. -/
theorem three_le_coronaUnitWeight_of_two_le_inl {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) {u : V}
    (hu : 2 ≤ f (.inl u)) : 3 ≤ coronaUnitWeight f u := by
  rw [coronaUnitWeight_def]
  rcases Nat.eq_zero_or_pos (f (.inr (u, ()))) with h0 | hpos
  · have := inl_eq_three_of_leaf_eq_zero_of_drd hf h0; omega
  · omega

/-- Under any DRD-function on `G.corona (⊤ : SimpleGraph Unit)`, if `coronaUnitWeight f u = 2`,
then `u` has a neighbor `v` in `G` with `2 ≤ f (.inl v)` and `3 ≤ coronaUnitWeight f v`. -/
theorem exists_adj_two_le_inl_of_coronaUnitWeight_eq_two {G : SimpleGraph V}
    {f : V ⊕ V × Unit → ℕ} (hf : IsDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f)
    {u : V} (hu : coronaUnitWeight f u = 2) :
    ∃ v : V, G.Adj u v ∧ 2 ≤ f (.inl v) ∧ 3 ≤ coronaUnitWeight f v := by
  obtain ⟨hu0, hleaf2⟩ := (coronaUnitWeight_eq_two_iff_of_drd hf u).mp hu
  rcases hf.zero_dom hu0 with ⟨z₁, z₂, hne, ha₁, ha₂, hz₁, hz₂⟩ | ⟨z, ha, hz3⟩
  · rw [corona_unit_adj_inl_iff] at ha₁ ha₂
    rcases ha₁ with rfl | ⟨v, rfl, huv⟩
    · rcases ha₂ with rfl | ⟨v, rfl, huv⟩
      · exact absurd rfl hne
      · exact ⟨v, huv, by omega, three_le_coronaUnitWeight_of_two_le_inl hf (by omega)⟩
    · exact ⟨v, huv, by omega, three_le_coronaUnitWeight_of_two_le_inl hf (by omega)⟩
  · rw [corona_unit_adj_inl_iff] at ha
    rcases ha with rfl | ⟨v, rfl, huv⟩
    · omega
    · exact ⟨v, huv, by omega, three_le_coronaUnitWeight_of_two_le_inl hf (by omega)⟩

/-- Under any RDRD-function on `G.corona (⊤ : SimpleGraph Unit)`, every pendant leaf receives label
at least `1`. -/
theorem one_le_leaf_of_rdrd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    1 ≤ f (.inr (u, ())) := by
  by_contra hlt
  have h0 : f (.inr (u, ())) = 0 := by omega
  obtain ⟨z, ha, hfz⟩ := hf.zero_adj_zero h0
  rw [(corona_unit_adj_inr_iff G u z).mp ha] at hfz
  have h3 := inl_eq_three_of_leaf_eq_zero_of_drd hf.1 h0
  omega

/-- Under any RDRD-function on `G.corona (⊤ : SimpleGraph Unit)`, any base vertex labeled `0` must
be adjacent in `G` to another base vertex labeled `0`. -/
theorem exists_adj_inl_eq_zero_of_rdrd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) {u : V}
    (hu0 : f (.inl u) = 0) : ∃ w : V, G.Adj u w ∧ f (.inl w) = 0 := by
  obtain ⟨z, ha, hfz⟩ := hf.zero_adj_zero hu0
  rw [corona_unit_adj_inl_iff] at ha
  rcases ha with rfl | ⟨w, rfl, huw⟩
  · have := one_le_leaf_of_rdrd hf u; omega
  · exact ⟨w, huw, hfz⟩

/-- Under any RDRD-function on `G.corona (⊤ : SimpleGraph Unit)`, every base-and-leaf pair has
combined weight `2 ≤ coronaUnitWeight f u`. -/
theorem two_le_coronaUnitWeight_of_rdrd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    2 ≤ coronaUnitWeight f u :=
  two_le_coronaUnitWeight_of_drd hf.1 u

/-- Under any RDRD-function on `G.corona (⊤ : SimpleGraph Unit)`, `coronaUnitWeight f u = 2` holds
if and only if `f (.inl u) = 0` and `f (.inr (u, ())) = 2`. -/
theorem coronaUnitWeight_eq_two_iff_of_rdrd {G : SimpleGraph V} {f : V ⊕ V × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    coronaUnitWeight f u = 2 ↔ f (.inl u) = 0 ∧ f (.inr (u, ())) = 2 :=
  coronaUnitWeight_eq_two_iff_of_drd hf.1 u

/-- Under any RDRD-function on `G.corona (⊤ : SimpleGraph Unit)`, if a base vertex `u` has at most
one neighbor in `G`, then `3 ≤ coronaUnitWeight f u`. -/
theorem three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton {G : SimpleGraph V}
    {f : V ⊕ V × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f) {u : V}
    (huniq : ∀ y₁ y₂ : V, G.Adj u y₁ → G.Adj u y₂ → y₁ = y₂) :
    3 ≤ coronaUnitWeight f u := by
  have h2 := two_le_coronaUnitWeight_of_rdrd hf u
  by_contra hlt
  have heq2 : coronaUnitWeight f u = 2 := by omega
  have hu0 : f (.inl u) = 0 := ((coronaUnitWeight_eq_two_iff_of_rdrd hf u).mp heq2).1
  obtain ⟨y₁, hay₁, hy₁⟩ := exists_adj_inl_eq_zero_of_rdrd hf hu0
  obtain ⟨y₂, hay₂, hy₂, -⟩ := exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf.1 heq2
  rw [huniq y₁ y₂ hay₁ hay₂] at hy₁
  omega

end UnitCoronaHelpers

/-! ### 2. General Coronas $G \odot H$ for $|V(H)| \ge 2$ and Counterexamples -/

section GeneralCorona

variable {V W : Type*}

private def coronaFiberEmb (u : V) : W ↪ V ⊕ V × W where
  toFun w := .inr (u, w)
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj h)).2

@[simp]
private lemma coronaFiberEmb_apply (u : V) (w : W) :
    coronaFiberEmb u w = .inr (u, w) := rfl

private def coronaFiberFinset [Fintype W] (u : V) : Finset (V ⊕ V × W) :=
  Finset.cons (.inl u) (Finset.univ.map (coronaFiberEmb u)) (by simp)

private lemma sum_coronaFiberFinset [Fintype W] (f : V ⊕ V × W → ℕ) (u : V) :
    ∑ z ∈ coronaFiberFinset u, f z = f (.inl u) + ∑ w : W, f (.inr (u, w)) := by
  simp [coronaFiberFinset]

/-- For any finite graphs `G` and `H` with `[Nontrivial W]` ($|V(H)| \ge 2$), every DRD-function on
`G.corona H` has weight at least `3 * Fintype.card V`. -/
theorem three_mul_card_le_doubleRomanDominationNumber_corona [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nontrivial W] :
    3 * Fintype.card V ≤ doubleRomanDominationNumber (G.corona H) := by
  classical
  rw [le_doubleRomanDominationNumber_iff]
  intro f hf
  have hfib : ∀ u : V, 3 ≤ f (.inl u) + ∑ w : W, f (.inr (u, w)) := by
    intro u
    by_cases hex : ∃ w₀ : W, f (.inr (u, w₀)) ≤ 1
    · obtain ⟨w₀, hw₀⟩ := hex
      have hsub : insert (.inr (u, w₀)) ((G.corona H).neighborFinset (.inr (u, w₀))) ⊆
          coronaFiberFinset u := by
        intro z hz
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hz
        simp only [coronaFiberFinset, Finset.mem_cons, Finset.mem_map, Finset.mem_univ,
          coronaFiberEmb_apply, true_and]
        rcases hz with rfl | hadj
        · exact Or.inr ⟨w₀, rfl⟩
        · rcases z with v | ⟨v, w⟩
          · exact Or.inl (congrArg Sum.inl (SimpleGraph.corona_adj_inr_inl.mp hadj).symm)
          · have huv : u = v := (SimpleGraph.corona_adj_inr_inr.mp hadj).1
            subst huv
            exact Or.inr ⟨w, rfl⟩
      have h3 := hf.three_le_sum_closedNeighborFinset hw₀
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      rw [sum_coronaFiberFinset] at hle
      omega
    · push Not at hex
      have hcard : 2 ≤ Fintype.card W := Fintype.one_lt_card
      have hsum : 2 * Fintype.card W ≤ ∑ w : W, f (.inr (u, w)) := by
        calc 2 * Fintype.card W = ∑ _w : W, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ w : W, f (.inr (u, w)) := Finset.sum_le_sum fun w _ ↦ hex w
      omega
  have htot : drdWeight f = ∑ u : V, (f (.inl u) + ∑ w : W, f (.inr (u, w))) := by
    simp only [drdWeight_def, Finset.sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [htot]
  calc 3 * Fintype.card V = ∑ _u : V, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ u : V, (f (.inl u) + ∑ w : W, f (.inr (u, w))) :=
        Finset.sum_le_sum fun u _ ↦ hfib u

/-- For any finite graphs `G` and `H` with `[Nontrivial W]`, $\gamma_{dR}(G \odot H) = 3|V(G)|$. -/
theorem doubleRomanDominationNumber_corona_of_nontrivial [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nontrivial W] :
    doubleRomanDominationNumber (G.corona H) = 3 * Fintype.card V := by
  apply le_antisymm _ (three_mul_card_le_doubleRomanDominationNumber_corona G H)
  let f : V ⊕ V × W → ℕ := Sum.elim (fun _ ↦ 3) (fun _ ↦ 0)
  have hf : IsDoubleRomanDominating (G.corona H) f := by
    refine ⟨fun x ↦ by cases x <;> simp [f], fun x hx ↦ ?_,
      fun x hx ↦ by cases x <;> simp [f] at hx⟩
    cases x with
    | inl u => simp [f] at hx
    | inr p => exact Or.inr ⟨.inl p.1, SimpleGraph.corona_adj_inr_inl.mpr rfl, rfl⟩
  exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hf).trans_eq
    (by simp [f, drdWeight_sumElim])

/-- Universal lower bound $3|V(G)| \le \gamma_{rdR}(G \odot H)$ for `[Nontrivial W]`. -/
theorem three_mul_card_le_restrainedDoubleRomanDominationNumber_corona [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nontrivial W] :
    3 * Fintype.card V ≤ restrainedDoubleRomanDominationNumber (G.corona H) :=
  (three_mul_card_le_doubleRomanDominationNumber_corona G H).trans
    (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber (G.corona H))

/-- For any finite graph `G` and any nontrivial isolate-free finite graph `H`,
$\gamma_{rdR}(G \odot H) = 3|V(G)|$. -/
theorem restrainedDoubleRomanDominationNumber_corona_of_not_isIsolated [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Nontrivial W] (hH : ∀ w : W, ¬ H.IsIsolated w) :
    restrainedDoubleRomanDominationNumber (G.corona H) = 3 * Fintype.card V := by
  apply le_antisymm _ (three_mul_card_le_restrainedDoubleRomanDominationNumber_corona G H)
  let f : V ⊕ V × W → ℕ := Sum.elim (fun _ ↦ 3) (fun _ ↦ 0)
  have hf : IsRestrainedDoubleRomanDominating (G.corona H) f := by
    refine ⟨⟨fun x ↦ by cases x <;> simp [f], fun x hx ↦ ?_,
      fun x hx ↦ by cases x <;> simp [f] at hx⟩, fun x hx ↦ ?_⟩
    · cases x with
      | inl u => simp [f] at hx
      | inr p => exact Or.inr ⟨.inl p.1, SimpleGraph.corona_adj_inr_inl.mpr rfl, rfl⟩
    · cases x with
      | inl u => simp [f] at hx
      | inr p =>
        obtain ⟨w', hw'⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hH p.2)
        exact ⟨.inr (p.1, w'), SimpleGraph.corona_adj_inr_inr.mpr ⟨rfl, hw'⟩, rfl⟩
  exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq
    (by simp [f, drdWeight_sumElim])

private lemma not_isIsolated_of_connected_of_nontrivial {U : Type*} {K : SimpleGraph U}
    (hK : K.Connected) [Nontrivial U] (u : U) : ¬ K.IsIsolated u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hK u v
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ y _ hadj _ => exact fun hiso ↦ hiso y hadj

/-- When `H` is connected and nontrivial ($|V(H)| \ge 2$), $\gamma_{rdR}(G \odot H) = 3|V(G)|$ for
every finite graph `G`. -/
theorem restrainedDoubleRomanDominationNumber_corona_of_connected [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.Connected) [Nontrivial W] :
    restrainedDoubleRomanDominationNumber (G.corona H) = 3 * Fintype.card V :=
  restrainedDoubleRomanDominationNumber_corona_of_not_isIsolated G H
    (not_isIsolated_of_connected_of_nontrivial hH)

private lemma one_le_isolated_fiber_of_rdrd {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V ⊕ V × W → ℕ} (hf : IsRestrainedDoubleRomanDominating (G.corona H) f) (u : V) {w : W}
    (hw : H.IsIsolated w) : 1 ≤ f (.inr (u, w)) ∧ (f (.inr (u, w)) = 1 → 2 ≤ f (.inl u)) := by
  have hadj_iff : ∀ z : V ⊕ V × W, (G.corona H).Adj (.inr (u, w)) z ↔ z = .inl u := by
    intro z; cases z with
    | inl v => simp [eq_comm]
    | inr q =>
      simp only [SimpleGraph.corona_adj_inr_inr, reduceCtorEq, iff_false, not_and]
      exact fun _ ha ↦ hw q.2 ha
  have h1 : 1 ≤ f (.inr (u, w)) := by
    by_contra hlt
    have h0 : f (.inr (u, w)) = 0 := by omega
    obtain ⟨z₀, ha₀, hz₀⟩ := hf.zero_adj_zero h0
    rw [hadj_iff z₀ |>.mp ha₀] at hz₀
    rcases hf.zero_dom h0 with ⟨z₁, z₂, hne, ha₁, ha₂, -⟩ | ⟨z, ha, hfz⟩
    · exact hne ((hadj_iff z₁ |>.mp ha₁).trans (hadj_iff z₂ |>.mp ha₂).symm)
    · rw [hadj_iff z |>.mp ha] at hfz; omega
  refine ⟨h1, fun heq1 ↦ ?_⟩
  obtain ⟨z, ha, hfz⟩ := hf.one_dom heq1
  rwa [hadj_iff z |>.mp ha] at hfz

private lemma pathGraph_two_connected : (SimpleGraph.pathGraph 2).Connected := by
  rw [SimpleGraph.pathGraph_two_eq_top]
  exact ⟨fun x y ↦ if h : x = y then h ▸ SimpleGraph.Reachable.refl x else
    SimpleGraph.Adj.reachable h⟩

/-- Counterexample when `H` is edgeless: for connected `G = SimpleGraph.pathGraph 2` ($n = 2$) and
`H = (⊥ : SimpleGraph (Fin 2))` ($|V(H)| = 2$), $\gamma_{rdR}(G \odot H) = 8 \ne 6 = 3n$. -/
theorem corona_thm51_counterexample_edgeless :
    (SimpleGraph.pathGraph 2).Connected ∧
      2 ≤ Fintype.card (Fin 2) ∧
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))) = 8 ∧
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))) ≠
          3 * Fintype.card (Fin 2) := by
  have heq : restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))) = 8 := by
    apply le_antisymm
    · let f : Fin 2 ⊕ Fin 2 × Fin 2 → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
      have hf : IsRestrainedDoubleRomanDominating
          ((SimpleGraph.pathGraph 2).corona (⊥ : SimpleGraph (Fin 2))) f := by
        refine ⟨⟨fun x ↦ by cases x <;> simp [f], fun x hx ↦ by cases x <;> simp [f] at hx,
          fun x hx ↦ ?_⟩, fun x hx ↦ by cases x <;> simp [f] at hx⟩
        cases x with
        | inl u => simp [f] at hx
        | inr p => exact ⟨.inl p.1, SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq (by simp [f, drdWeight_sumElim])
    · rw [le_restrainedDoubleRomanDominationNumber_iff]
      intro f hf
      have hfib : ∀ u : Fin 2, 4 ≤ f (.inl u) + (f (.inr (u, 0)) + f (.inr (u, 1))) := by
        intro u
        obtain ⟨h0, h01⟩ := one_le_isolated_fiber_of_rdrd hf u
          (SimpleGraph.IsIsolated.bot (v := (0 : Fin 2)))
        obtain ⟨h1, h11⟩ := one_le_isolated_fiber_of_rdrd hf u
          (SimpleGraph.IsIsolated.bot (v := (1 : Fin 2)))
        omega
      have hw : drdWeight f =
          ∑ u : Fin 2, (f (.inl u) + (f (.inr (u, 0)) + f (.inr (u, 1)))) := by
        simp only [drdWeight_def, Finset.sum_add_distrib, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hw, Fin.sum_univ_two]
      have := hfib 0; have := hfib 1; omega
  exact ⟨pathGraph_two_connected, by simp, heq, by simp [heq]⟩

/-- Counterexample when `H` has positive maximum degree yet contains an isolated vertex: for
connected `G = SimpleGraph.pathGraph 2` ($n = 2$) and
`H = SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1` ($|V(H)| = 3$, $\Delta(H) \ge 1$),
$\gamma_{rdR}(G \odot H) = 8 \ne 6 = 3n$. -/
theorem corona_thm51_counterexample_k2_disj_k1 :
    (SimpleGraph.pathGraph 2).Connected ∧
      2 ≤ Fintype.card (Fin 2 ⊕ Fin 1) ∧
      1 ≤ (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1).maxDegree ∧
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph 2).corona
          (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1)) = 8 ∧
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph 2).corona
          (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1)) ≠
          3 * Fintype.card (Fin 2) := by
  let H := SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1
  have hmax : 1 ≤ H.maxDegree := by
    have hadj : H.Adj (.inl 0) (.inl 1) := by decide
    exact (H.degree_le_maxDegree (.inl 0)).trans'
      (by convert Nat.succ_le_of_lt hadj.degree_pos_left)
  have hiso : H.IsIsolated (.inr 0) := by
    intro z hz
    cases z with
    | inl _ => simp [H] at hz
    | inr y => exact SimpleGraph.IsIsolated.of_subsingleton (SimpleGraph.pathGraph 1) 0 y hz
  have heq : restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph 2).corona H) = 8 := by
    apply le_antisymm
    · let f : Fin 2 ⊕ Fin 2 × (Fin 2 ⊕ Fin 1) → ℕ :=
        Sum.elim (fun _ ↦ 3) (fun p ↦ match p.2 with | .inl _ => 0 | .inr _ => 1)
      have hf : IsRestrainedDoubleRomanDominating ((SimpleGraph.pathGraph 2).corona H) f := by
        refine ⟨⟨fun x ↦ by rcases x with _ | ⟨_, _ | _⟩ <;> simp [f], fun x hx ↦ ?_,
          fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
        · rcases x with u | ⟨u, w | w⟩
          · simp [f] at hx
          · exact Or.inr ⟨.inl u, SimpleGraph.corona_adj_inr_inl.mpr rfl, rfl⟩
          · simp [f] at hx
        · rcases x with u | ⟨u, w | w⟩
          · simp [f] at hx
          · simp [f] at hx
          · exact ⟨.inl u, SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
        · rcases x with u | ⟨u, w | w⟩
          · simp [f] at hx
          · refine ⟨.inr (u, .inl (1 - w)), SimpleGraph.corona_adj_inr_inr.mpr ⟨rfl, ?_⟩, rfl⟩
            dsimp; fin_cases w <;> decide
          · simp [f] at hx
      have hw : drdWeight f = 8 := by
        simp [f, drdWeight_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq hw
    · rw [le_restrainedDoubleRomanDominationNumber_iff]
      intro f hf
      have hfib : ∀ u : Fin 2, 4 ≤ f (.inl u) +
          ((f (.inr (u, .inl 0)) + f (.inr (u, .inl 1))) + f (.inr (u, .inr 0))) := by
        intro u
        obtain ⟨hz1, hz_imp⟩ := one_le_isolated_fiber_of_rdrd hf u hiso
        have hnb0 : ∀ z, ((SimpleGraph.pathGraph 2).corona H).Adj (.inr (u, .inl 0)) z →
            z = .inl u ∨ z = .inr (u, .inl 1) := by
          rintro (v | ⟨v, w | w⟩) ha
          · exact Or.inl (congrArg Sum.inl (SimpleGraph.corona_adj_inr_inl.mp ha).symm)
          · obtain ⟨rfl, hw⟩ := SimpleGraph.corona_adj_inr_inr.mp ha
            fin_cases w
            · exact absurd hw (H.loopless.irrefl _)
            · exact Or.inr rfl
          · obtain ⟨_, hw⟩ := SimpleGraph.corona_adj_inr_inr.mp ha
            simp [H] at hw
        have hnb1 : ∀ z, ((SimpleGraph.pathGraph 2).corona H).Adj (.inr (u, .inl 1)) z →
            z = .inl u ∨ z = .inr (u, .inl 0) := by
          rintro (v | ⟨v, w | w⟩) ha
          · exact Or.inl (congrArg Sum.inl (SimpleGraph.corona_adj_inr_inl.mp ha).symm)
          · obtain ⟨rfl, hw⟩ := SimpleGraph.corona_adj_inr_inr.mp ha
            fin_cases w
            · exact Or.inr rfl
            · exact absurd hw (H.loopless.irrefl _)
          · obtain ⟨_, hw⟩ := SimpleGraph.corona_adj_inr_inr.mp ha
            simp [H] at hw
        by_contra hlt4
        by_cases hx0 : f (.inr (u, .inl 0)) = 0
        · rcases hf.zero_dom hx0 with ⟨z₁, z₂, hne, ha₁, ha₂, hfz₁, hfz₂⟩ | ⟨z, ha, hfz⟩
          · rcases hnb0 z₁ ha₁ with rfl | rfl <;> rcases hnb0 z₂ ha₂ with rfl | rfl
            · exact hne rfl
            · omega
            · omega
            · exact hne rfl
          · rcases hnb0 z ha with rfl | rfl <;> omega
        · by_cases hy0 : f (.inr (u, .inl 1)) = 0
          · rcases hf.zero_dom hy0 with ⟨z₁, z₂, hne, ha₁, ha₂, hfz₁, hfz₂⟩ | ⟨z, ha, hfz⟩
            · rcases hnb1 z₁ ha₁ with rfl | rfl <;> rcases hnb1 z₂ ha₂ with rfl | rfl
              · exact hne rfl
              · omega
              · omega
              · exact hne rfl
            · rcases hnb1 z ha with rfl | rfl <;> omega
          · omega
      have hw : drdWeight f = ∑ u : Fin 2, (f (.inl u) +
          ((f (.inr (u, .inl 0)) + f (.inr (u, .inl 1))) + f (.inr (u, .inr 0)))) := by
        simp only [drdWeight_def, Finset.sum_add_distrib, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      rw [hw, Fin.sum_univ_two]
      have := hfib 0; have := hfib 1; omega
  exact ⟨pathGraph_two_connected, by simp, hmax, heq, by rw [heq]; decide⟩

end GeneralCorona

/-! ### 3. Sharp Bounds on $G \odot K_1$ and Exact Formula for $K_n \odot K_1$ -/

section UnitCoronaBoundsAndComplete

variable {V : Type*}

/-- For any finite nonempty graph `G`, $2|V(G)| + 1 \le \gamma_{dR}(G \odot K_1)$. -/
theorem two_mul_card_add_one_le_doubleRomanDominationNumber_corona_unit [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    2 * Fintype.card V + 1 ≤
      doubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) := by
  rw [le_doubleRomanDominationNumber_iff]
  intro f hf
  rw [← sum_coronaUnitWeight]
  have hle : ∀ u ∈ (Finset.univ : Finset V), 2 ≤ coronaUnitWeight f u :=
    fun u _ ↦ two_le_coronaUnitWeight_of_drd hf u
  by_contra hlt
  have hsum_ge : 2 * Fintype.card V ≤ ∑ u : V, coronaUnitWeight f u := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hle
  have hsum_eq : ∑ _u : V, 2 = ∑ u : V, coronaUnitWeight f u := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v, -, -, hv3⟩ :=
    exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf (hall u₀ (Finset.mem_univ u₀)).symm
  have hv2 := hall v (Finset.mem_univ v)
  omega

/-- For any finite nonempty graph `G`, $2|V(G)| + 1 \le \gamma_{rdR}(G \odot K_1)$. -/
theorem two_mul_card_add_one_le_restrainedDoubleRomanDominationNumber_corona_unit [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    2 * Fintype.card V + 1 ≤
      restrainedDoubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) :=
  (two_mul_card_add_one_le_doubleRomanDominationNumber_corona_unit G).trans
    (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _)

/-- Universal upper bound $\gamma_{rdR}(G \odot K_1) \le 3|V(G)|$ for any finite graph `G`. -/
theorem restrainedDoubleRomanDominationNumber_corona_unit_le_three_mul_card [Fintype V]
    (G : SimpleGraph V) :
    restrainedDoubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) ≤
      3 * Fintype.card V := by
  let f : V ⊕ V × Unit → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  have hf : IsRestrainedDoubleRomanDominating (G.corona (⊤ : SimpleGraph Unit)) f := by
    refine ⟨⟨fun x ↦ by cases x <;> simp [f], fun x hx ↦ by cases x <;> simp [f] at hx,
      fun x hx ↦ ?_⟩, fun x hx ↦ by cases x <;> simp [f] at hx⟩
    cases x with
    | inl u => simp [f] at hx
    | inr p => exact ⟨.inl p.1, SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
  have hw : drdWeight f = 3 * Fintype.card V := by
    rw [← sum_coronaUnitWeight]
    have hc : ∀ u : V, coronaUnitWeight f u = 3 := fun _ ↦ rfl
    simp [hc, Nat.mul_comm]
  exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq
    hw

/-- For any finite connected graph `G`, $2|V(G)| + 1 \le \gamma_{rdR}(G \odot K_1) \le 3|V(G)|$. -/
theorem restrainedDoubleRomanDominationNumber_corona_unit_bounds [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    2 * Fintype.card V + 1 ≤
      restrainedDoubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) ∧
    restrainedDoubleRomanDominationNumber (G.corona (⊤ : SimpleGraph Unit)) ≤
      3 * Fintype.card V := by
  have := hG.nonempty
  exact ⟨two_mul_card_add_one_le_restrainedDoubleRomanDominationNumber_corona_unit G,
    restrainedDoubleRomanDominationNumber_corona_unit_le_three_mul_card G⟩

private def topFinTwoCoronaUnitIsoPathFour :
    (⊤ : SimpleGraph (Fin 2)).corona (⊤ : SimpleGraph Unit) ≃g SimpleGraph.pathGraph 4 where
  toFun
    | .inl u => if u = 0 then 1 else 2
    | .inr (u, _) => if u = 0 then 0 else 3
  invFun i :=
    match i with
    | ⟨0, _⟩ => .inr (0, ())
    | ⟨1, _⟩ => .inl 0
    | ⟨2, _⟩ => .inl 1
    | ⟨3, _⟩ => .inr (1, ())
  left_inv x := by rcases x with u | ⟨u, ⟨⟩⟩ <;> fin_cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, ⟨⟩⟩ <;> rcases y with v | ⟨v, ⟨⟩⟩ <;>
      fin_cases u <;> fin_cases v <;> decide

/-- Exact restrained double Roman domination number of $K_n \odot K_1$ for $n \ge 1$:
$\gamma_{rdR}(K_n \odot K_1) = 6$ if $n = 2$, and $2n + 1$ otherwise. -/
theorem restrainedDoubleRomanDominationNumber_top_corona_unit {n : ℕ} (hn : 1 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph Unit)) =
    if n = 2 then 6 else 2 * n + 1 := by
  split_ifs with hn2
  · subst hn2
    rw [restrainedDoubleRomanDominationNumber_congr topFinTwoCoronaUnitIsoPathFour,
      restrainedDoubleRomanDominationNumber_pathGraph 4 (by decide)]
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply le_antisymm
    · let u₀ : Fin n := ⟨0, hn⟩
      have hu₀_val : u₀.1 = 0 := rfl
      let f : Fin n ⊕ Fin n × Unit → ℕ := fun x ↦
        match x with
        | .inl u => if u = u₀ then 2 else 0
        | .inr (u, _) => if u = u₀ then 1 else 2
      have hf : IsRestrainedDoubleRomanDominating
          ((⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph Unit)) f := by
        refine ⟨⟨fun x ↦ by rcases x with u | ⟨u, _⟩ <;> dsimp [f] <;> split_ifs <;> omega,
          fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
        · rcases x with u | ⟨u, _⟩
          · have hu : u ≠ u₀ := fun h ↦ by simp [f, h] at hx
            exact Or.inl ⟨.inr (u, ()), .inl u₀, by simp,
              SimpleGraph.corona_adj_inl_inr.mpr rfl,
              SimpleGraph.corona_adj_inl_inl.mpr hu,
              by simp [f, hu], by simp [f]⟩
          · dsimp [f] at hx; split_ifs at hx
        · rcases x with u | ⟨u, ⟨⟩⟩
          · dsimp [f] at hx; split_ifs at hx; omega
          · have hu : u = u₀ := by by_contra h; simp [f, h] at hx
            subst hu
            exact ⟨.inl u₀, SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
        · rcases x with u | ⟨u, _⟩
          · have hu : u ≠ u₀ := fun h ↦ by simp [f, h] at hx
            have hu_pos : 0 < u.1 := by
              by_contra h0; exact hu (Fin.ext (by omega))
            have hn3 : 3 ≤ n := by have := u.2; omega
            let w : Fin n := if u.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
            have hwu : u ≠ w := fun hEq ↦ by
              have := congrArg Fin.val hEq
              dsimp [w] at this; split_ifs at this <;> dsimp at this <;> omega
            have hwu₀ : w ≠ u₀ := fun hEq ↦ by
              have := congrArg Fin.val hEq
              dsimp [w, u₀] at this; split_ifs at this
            exact ⟨.inl w, SimpleGraph.corona_adj_inl_inl.mpr hwu, by simp [f, hwu₀]⟩
          · dsimp [f] at hx; split_ifs at hx
      have hw : drdWeight f = 2 * n + 1 := by
        rw [← sum_coronaUnitWeight]
        have hc : ∀ u : Fin n, coronaUnitWeight f u = 2 + if u = u₀ then 1 else 0 := by
          intro u; dsimp [coronaUnitWeight, f]; split_ifs <;> rfl
        simp [hc, Finset.sum_add_distrib, Nat.mul_comm]
      exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
        hf).trans_eq hw
    · simpa using two_mul_card_add_one_le_restrainedDoubleRomanDominationNumber_corona_unit
        (⊤ : SimpleGraph (Fin n))

end UnitCoronaBoundsAndComplete

/-! ### 4. Complete Bipartite Coronas $K_{p,q} \odot K_1$ and Counterexample -/

section CompleteBipartiteCorona

private def completeBipartiteGraphCommIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [or_comm]

private def completeBipartiteFinOneOneIsoTopFinTwo :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun
    | .inl _ => 0
    | .inr _ => 1
  invFun i := if i = 0 then .inl 0 else .inr 0
  left_inv x := by rcases x with a | a <;> fin_cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;> simp

private lemma rdrd_completeBipartiteGraph_corona_unit_le_of_two_le {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin p) (Fin q)).corona (⊤ : SimpleGraph Unit)) ≤
    2 * (p + q + 1) := by
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, hp⟩
  let j₀ : Fin q := ⟨0, by omega⟩
  let j₁ : Fin q := ⟨1, hq⟩
  let f : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) × Unit → ℕ := fun x ↦
    match x with
    | .inl (.inl i) => if i = i₀ then 2 else 0
    | .inl (.inr j) => if j = j₀ then 2 else 0
    | .inr (.inl i, _) => if i = i₀ then 1 else 2
    | .inr (.inr j, _) => if j = j₀ then 1 else 2
  have hf : IsRestrainedDoubleRomanDominating
      ((completeBipartiteGraph (Fin p) (Fin q)).corona (⊤ : SimpleGraph Unit)) f := by
    refine ⟨⟨fun x ↦ by rcases x with (_ | _) | ⟨_ | _, _⟩ <;> dsimp [f] <;> split_ifs <;> omega,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rcases x with (i | j) | ⟨_ | _, _⟩
      · have hi : i ≠ i₀ := fun h ↦ by simp [f, h] at hx
        exact Or.inl ⟨.inr (.inl i, ()), .inl (.inr j₀), by simp,
          SimpleGraph.corona_adj_inl_inr.mpr rfl,
          SimpleGraph.corona_adj_inl_inl.mpr (by simp),
          by simp [f, hi], by simp [f]⟩
      · have hj : j ≠ j₀ := fun h ↦ by simp [f, h] at hx
        exact Or.inl ⟨.inr (.inr j, ()), .inl (.inl i₀), by simp,
          SimpleGraph.corona_adj_inl_inr.mpr rfl,
          SimpleGraph.corona_adj_inl_inl.mpr (by simp),
          by simp [f, hj], by simp [f]⟩
      · dsimp [f] at hx; split_ifs at hx
      · dsimp [f] at hx; split_ifs at hx
    · rcases x with (_ | _) | ⟨i | j, ⟨⟩⟩
      · dsimp [f] at hx; split_ifs at hx; omega
      · dsimp [f] at hx; split_ifs at hx; omega
      · have hi : i = i₀ := by by_contra h; simp [f, h] at hx
        subst hi
        exact ⟨.inl (.inl i₀), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
      · have hj : j = j₀ := by by_contra h; simp [f, h] at hx
        subst hj
        exact ⟨.inl (.inr j₀), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
    · rcases x with (i | j) | ⟨_ | _, _⟩
      · exact ⟨.inl (.inr j₁), SimpleGraph.corona_adj_inl_inl.mpr (by simp),
          by simp [f, j₁, j₀]⟩
      · exact ⟨.inl (.inl i₁), SimpleGraph.corona_adj_inl_inl.mpr (by simp),
          by simp [f, i₁, i₀]⟩
      · dsimp [f] at hx; split_ifs at hx
      · dsimp [f] at hx; split_ifs at hx
  have hw : drdWeight f = 2 * (p + q + 1) := by
    rw [← sum_coronaUnitWeight, Fintype.sum_sum_type]
    have hL : ∀ i : Fin p, coronaUnitWeight f (.inl i) = 2 + if i = i₀ then 1 else 0 := by
      intro i; dsimp [coronaUnitWeight, f]; split_ifs <;> rfl
    have hR : ∀ j : Fin q, coronaUnitWeight f (.inr j) = 2 + if j = j₀ then 1 else 0 := by
      intro j; dsimp [coronaUnitWeight, f]; split_ifs <;> rfl
    simp only [hL, hR, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans_eq
    hw

private lemma drd_star_corona_unit_le {q : ℕ} :
    doubleRomanDominationNumber
      ((completeBipartiteGraph (Fin 1) (Fin q)).corona (⊤ : SimpleGraph Unit)) ≤
    2 * (1 + q) + 1 := by
  let f : (Fin 1 ⊕ Fin q) ⊕ (Fin 1 ⊕ Fin q) × Unit → ℕ := fun x ↦
    match x with
    | .inl (.inl _) => 2
    | .inl (.inr _) => 0
    | .inr (.inl _, _) => 1
    | .inr (.inr _, _) => 2
  have hf : IsDoubleRomanDominating
      ((completeBipartiteGraph (Fin 1) (Fin q)).corona (⊤ : SimpleGraph Unit)) f := by
    refine ⟨fun x ↦ by rcases x with (_ | _) | ⟨_ | _, _⟩ <;> simp [f],
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases x with (i | j) | ⟨_ | _, _⟩
      · simp [f] at hx
      · exact Or.inl ⟨.inr (.inr j, ()), .inl (.inl 0), by simp,
          SimpleGraph.corona_adj_inl_inr.mpr rfl,
          SimpleGraph.corona_adj_inl_inl.mpr (by simp), rfl, rfl⟩
      · simp [f] at hx
      · simp [f] at hx
    · rcases x with (_ | _) | ⟨i | _, ⟨⟩⟩
      · simp [f] at hx
      · simp [f] at hx
      · exact ⟨.inl (.inl i), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
      · simp [f] at hx
  have hw : drdWeight f = 2 * (1 + q) + 1 := by
    rw [← sum_coronaUnitWeight, Fintype.sum_sum_type]
    have hL : ∀ i : Fin 1, coronaUnitWeight f (.inl i) = 3 := fun _ ↦ rfl
    have hR : ∀ j : Fin q, coronaUnitWeight f (.inr j) = 2 := fun _ ↦ rfl
    simp only [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hf).trans_eq hw

/-- Exact double Roman domination number of $K_{p,q} \odot K_1$ for $p, q \ge 1$:
$\gamma_{dR}(K_{p,q} \odot K_1) = 2(p + q) + 1$ when $p = 1$ or $q = 1$, and $2(p + q + 1)$
otherwise. -/
theorem doubleRomanDominationNumber_completeBipartiteGraph_corona_unit
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    doubleRomanDominationNumber
      ((completeBipartiteGraph (Fin p) (Fin q)).corona (⊤ : SimpleGraph Unit)) =
    if p = 1 ∨ q = 1 then 2 * (p + q) + 1 else 2 * (p + q + 1) := by
  split_ifs with h1
  · have hne : Nonempty (Fin p ⊕ Fin q) := ⟨.inl ⟨0, hp⟩⟩
    apply le_antisymm
    · rcases h1 with rfl | rfl
      · exact drd_star_corona_unit_le
      · rw [doubleRomanDominationNumber_congr
          (SimpleGraph.Iso.coronaCongr (completeBipartiteGraphCommIso (Fin p) (Fin 1))
            SimpleGraph.Iso.refl)]
        exact drd_star_corona_unit_le.trans_eq (by omega)
    · simpa [Nat.mul_add] using
        two_mul_card_add_one_le_doubleRomanDominationNumber_corona_unit
          (completeBipartiteGraph (Fin p) (Fin q))
  · push Not at h1
    have hp2 : 2 ≤ p := by omega
    have hq2 : 2 ≤ q := by omega
    apply le_antisymm
    · exact (doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _).trans
        (rdrd_completeBipartiteGraph_corona_unit_le_of_two_le hp2 hq2)
    · rw [le_doubleRomanDominationNumber_iff]
      intro f hf
      rw [← sum_coronaUnitWeight, Fintype.sum_sum_type]
      have hL_ge : ∀ i ∈ (Finset.univ : Finset (Fin p)), 2 ≤ coronaUnitWeight f (.inl i) :=
        fun i _ ↦ two_le_coronaUnitWeight_of_drd hf (.inl i)
      have hR_ge : ∀ j ∈ (Finset.univ : Finset (Fin q)), 2 ≤ coronaUnitWeight f (.inr j) :=
        fun j _ ↦ two_le_coronaUnitWeight_of_drd hf (.inr j)
      by_cases hexL : ∃ i : Fin p, 3 ≤ coronaUnitWeight f (.inl i)
      · by_cases hexR : ∃ j : Fin q, 3 ≤ coronaUnitWeight f (.inr j)
        · obtain ⟨i₀, hi₀⟩ := hexL
          obtain ⟨j₀, hj₀⟩ := hexR
          have hsumL : 2 * p + 1 ≤ ∑ i : Fin p, coronaUnitWeight f (.inl i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hrest : 2 * (p - 1) ≤
                ∑ i ∈ Finset.univ.erase i₀, coronaUnitWeight f (.inl i) := by
              calc 2 * (p - 1) = ∑ _i ∈ Finset.univ.erase i₀, 2 := by
                    simp [Finset.card_erase_of_mem, Nat.mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hL_ge i (Finset.mem_univ i)
            omega
          have hsumR : 2 * q + 1 ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hrest : 2 * (q - 1) ≤
                ∑ j ∈ Finset.univ.erase j₀, coronaUnitWeight f (.inr j) := by
              calc 2 * (q - 1) = ∑ _j ∈ Finset.univ.erase j₀, 2 := by
                    simp [Finset.card_erase_of_mem, Nat.mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hR_ge j (Finset.mem_univ j)
            omega
          omega
        · push Not at hexR
          have hallL3 : ∀ i : Fin p, 3 ≤ coronaUnitWeight f (.inl i) := by
            intro i
            have h2 := two_le_coronaUnitWeight_of_drd hf (.inl i)
            by_contra hlt
            obtain ⟨z, haz, -, hz3⟩ :=
              exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf (u := .inl i) (by omega)
            rcases z with i' | j'
            · simp at haz
            · have := hexR j'; omega
          have hsumL : 3 * p ≤ ∑ i : Fin p, coronaUnitWeight f (.inl i) := by
            calc 3 * p = ∑ _i : Fin p, 3 := by simp [Nat.mul_comm]
              _ ≤ ∑ i : Fin p, coronaUnitWeight f (.inl i) :=
                  Finset.sum_le_sum fun i _ ↦ hallL3 i
          have hsumR : 2 * q ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) := by
            simpa [Nat.mul_comm] using Finset.sum_le_sum hR_ge
          omega
      · push Not at hexL
        have hallR3 : ∀ j : Fin q, 3 ≤ coronaUnitWeight f (.inr j) := by
          intro j
          have h2 := two_le_coronaUnitWeight_of_drd hf (.inr j)
          by_contra hlt
          obtain ⟨z, haz, -, hz3⟩ :=
            exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf (u := .inr j) (by omega)
          rcases z with i' | j'
          · have := hexL i'; omega
          · simp at haz
        have hsumL : 2 * p ≤ ∑ i : Fin p, coronaUnitWeight f (.inl i) := by
          simpa [Nat.mul_comm] using Finset.sum_le_sum hL_ge
        have hsumR : 3 * q ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) := by
          calc 3 * q = ∑ _j : Fin q, 3 := by simp [Nat.mul_comm]
            _ ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) :=
                Finset.sum_le_sum fun j _ ↦ hallR3 j
        omega

private lemma rdrd_star_corona_unit_eq {q : ℕ} (hq : 2 ≤ q) :
    restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin 1) (Fin q)).corona (⊤ : SimpleGraph Unit)) =
    3 * q + 2 := by
  apply le_antisymm
  · let j₀ : Fin q := ⟨0, by omega⟩
    let j₁ : Fin q := ⟨1, hq⟩
    let f : (Fin 1 ⊕ Fin q) ⊕ (Fin 1 ⊕ Fin q) × Unit → ℕ := fun x ↦
      match x with
      | .inl (.inl _) => 0
      | .inl (.inr j) => if j = j₀ then 2 else 0
      | .inr (.inl _, _) => 2
      | .inr (.inr j, _) => if j = j₀ then 1 else 3
    have hf : IsRestrainedDoubleRomanDominating
        ((completeBipartiteGraph (Fin 1) (Fin q)).corona (⊤ : SimpleGraph Unit)) f := by
      refine ⟨⟨fun x ↦ by
          rcases x with (_ | _) | ⟨_ | _, _⟩ <;> dsimp [f] <;> (try split_ifs) <;> omega,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rcases x with (i | j) | ⟨_ | _, _⟩
        · exact Or.inl ⟨.inr (.inl i, ()), .inl (.inr j₀), by simp,
            SimpleGraph.corona_adj_inl_inr.mpr rfl,
            SimpleGraph.corona_adj_inl_inl.mpr (by simp), rfl, by simp [f]⟩
        · have hj : j ≠ j₀ := fun h ↦ by simp [f, h] at hx
          exact Or.inr ⟨.inr (.inr j, ()), SimpleGraph.corona_adj_inl_inr.mpr rfl, by simp [f, hj]⟩
        · simp [f] at hx
        · dsimp [f] at hx; split_ifs at hx
      · rcases x with (_ | _) | ⟨_ | j, ⟨⟩⟩
        · simp [f] at hx
        · dsimp [f] at hx; split_ifs at hx; omega
        · simp [f] at hx
        · have hj : j = j₀ := by by_contra h; simp [f, h] at hx
          subst hj
          exact ⟨.inl (.inr j₀), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
      · rcases x with (i | j) | ⟨_ | _, _⟩
        · exact ⟨.inl (.inr j₁), SimpleGraph.corona_adj_inl_inl.mpr (by simp),
            by simp [f, j₁, j₀]⟩
        · exact ⟨.inl (.inl 0), SimpleGraph.corona_adj_inl_inl.mpr (by simp), rfl⟩
        · simp [f] at hx
        · dsimp [f] at hx; split_ifs at hx
    have hw : drdWeight f = 3 * q + 2 := by
      rw [← sum_coronaUnitWeight, Fintype.sum_sum_type]
      have hL : ∀ i : Fin 1, coronaUnitWeight f (.inl i) = 2 := fun _ ↦ rfl
      have hR : ∀ j : Fin q, coronaUnitWeight f (.inr j) = 3 := by
        intro j; dsimp [coronaUnitWeight, f]; split_ifs <;> rfl
      simp only [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      hf).trans_eq hw
  · rw [le_restrainedDoubleRomanDominationNumber_iff]
    intro f hf
    rw [← sum_coronaUnitWeight, Fintype.sum_sum_type]
    have hL : 2 ≤ ∑ i : Fin 1, coronaUnitWeight f (.inl i) := by
      rw [Fin.sum_univ_one]
      exact two_le_coronaUnitWeight_of_rdrd hf (.inl 0)
    have hR_pt : ∀ j : Fin q, 3 ≤ coronaUnitWeight f (.inr j) := fun j ↦
      three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton hf fun y₁ y₂ ha₁ ha₂ ↦ by
        rcases y₁ with a | b <;> rcases y₂ with c | d
        · exact congrArg Sum.inl (Subsingleton.elim a c)
        · simp at ha₂
        · simp at ha₁
        · simp at ha₁
    have hR : 3 * q ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) := by
      calc 3 * q = ∑ _j : Fin q, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ j : Fin q, coronaUnitWeight f (.inr j) :=
            Finset.sum_le_sum fun j _ ↦ hR_pt j
    omega

/-- Repaired exact restrained double Roman domination number of $K_{p,q} \odot K_1$ for
$p, q \ge 1$: $6$ when $p = q = 1$, $3(p + q) - 1$ when $p = 1, q \ge 2$ or $q = 1, p \ge 2$, and
$2(p + q + 1)$ when $p, q \ge 2$. -/
theorem restrainedDoubleRomanDominationNumber_completeBipartiteGraph_corona_unit
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin p) (Fin q)).corona (⊤ : SimpleGraph Unit)) =
    if p = 1 ∧ q = 1 then 6
    else if p = 1 ∨ q = 1 then 3 * (p + q) - 1
    else 2 * (p + q + 1) := by
  split_ifs with h11 h1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [restrainedDoubleRomanDominationNumber_congr
      (SimpleGraph.Iso.coronaCongr completeBipartiteFinOneOneIsoTopFinTwo SimpleGraph.Iso.refl),
      restrainedDoubleRomanDominationNumber_top_corona_unit (by decide)]
    simp
  · rcases h1 with rfl | rfl
    · have hq2 : 2 ≤ q := by omega
      rw [rdrd_star_corona_unit_eq hq2]; omega
    · have hp2 : 2 ≤ p := by omega
      rw [restrainedDoubleRomanDominationNumber_congr
        (SimpleGraph.Iso.coronaCongr (completeBipartiteGraphCommIso (Fin p) (Fin 1))
          SimpleGraph.Iso.refl), rdrd_star_corona_unit_eq hp2]
      omega
  · push Not at h1
    have hp2 : 2 ≤ p := by omega
    have hq2 : 2 ≤ q := by omega
    apply le_antisymm (rdrd_completeBipartiteGraph_corona_unit_le_of_two_le hp2 hq2)
    have hdrd := doubleRomanDominationNumber_completeBipartiteGraph_corona_unit hp hq
    simp only [h1.1, h1.2, or_self, ↓reduceIte] at hdrd
    exact hdrd ▸ doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _

/-- Counterexample to the $3(p + q)$ formula on $K_{1,2} \odot K_1$:
$\gamma_{rdR}(K_{1,2} \odot K_1) = 8 \ne 9 = 3(1 + 2)$. -/
theorem completeBipartiteGraph_corona_unit_counterexample_one_two :
    restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin 1) (Fin 2)).corona (⊤ : SimpleGraph Unit)) = 8 ∧
    restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin 1) (Fin 2)).corona (⊤ : SimpleGraph Unit)) ≠ 3 * (1 + 2) := by
  have heq : restrainedDoubleRomanDominationNumber
      ((completeBipartiteGraph (Fin 1) (Fin 2)).corona (⊤ : SimpleGraph Unit)) = 8 := by
    simpa using restrainedDoubleRomanDominationNumber_completeBipartiteGraph_corona_unit
      (p := 1) (q := 2) (by decide) (by decide)
  exact ⟨heq, by omega⟩

end CompleteBipartiteCorona

/-! ### 5. Iterated Coronas $(G \odot K_1) \odot K_1$ and Counterexamples -/

section IteratedCorona

variable {V : Type*}

/-- Combined weight of the 4-vertex gadget over a base vertex `u : V` in the iterated corona
`((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit))`. -/
def iteratedCoronaUnitWeight
    (f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ) (u : V) : ℕ :=
  coronaUnitWeight f (.inl u) + coronaUnitWeight f (.inr (u, ()))

/-- Definitional unfolding of `iteratedCoronaUnitWeight`. -/
lemma iteratedCoronaUnitWeight_def
    (f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ) (u : V) :
    iteratedCoronaUnitWeight f u =
      coronaUnitWeight f (.inl u) + coronaUnitWeight f (.inr (u, ())) := rfl

/-- Summing `iteratedCoronaUnitWeight f u` across `u : V` recovers `drdWeight f`. -/
theorem sum_iteratedCoronaUnitWeight [Fintype V]
    (f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ) :
    ∑ u : V, iteratedCoronaUnitWeight f u = drdWeight f := by
  simp only [iteratedCoronaUnitWeight, ← sum_coronaUnitWeight, Finset.sum_add_distrib,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]

private lemma five_le_iteratedCoronaUnitWeight_of_drd {G : SimpleGraph V}
    {f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ}
    (hf : IsDoubleRomanDominating
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) f) (u : V) :
    5 ≤ iteratedCoronaUnitWeight f u := by
  rw [iteratedCoronaUnitWeight_def]
  have h1 := two_le_coronaUnitWeight_of_drd hf (.inl u)
  have h2 := two_le_coronaUnitWeight_of_drd hf (.inr (u, ()))
  by_cases hleaf2 : coronaUnitWeight f (.inr (u, ())) = 2
  · obtain ⟨z, haz, -, hz3⟩ := exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf hleaf2
    rw [(corona_unit_adj_inr_iff G u z).mp haz] at hz3
    omega
  · omega

/-- For any finite graph `G`, $\gamma_{dR}((G \odot K_1) \odot K_1) = 5|V(G)|$. -/
theorem doubleRomanDominationNumber_iterated_corona_unit [Fintype V] (G : SimpleGraph V) :
    doubleRomanDominationNumber
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) =
    5 * Fintype.card V := by
  apply le_antisymm
  · let f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ := fun x ↦
      match x with
      | .inl (.inl _) => 0
      | .inl (.inr _) => 2
      | .inr (.inl _, _) => 2
      | .inr (.inr _, _) => 1
    have hf : IsDoubleRomanDominating
        ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) f := by
      refine ⟨fun x ↦ by rcases x with (_ | _) | ⟨_ | _, _⟩ <;> simp [f],
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases x with (u | _) | ⟨_ | _, _⟩
        · exact Or.inl ⟨.inr (.inl u, ()), .inl (.inr (u, ())), by simp,
            SimpleGraph.corona_adj_inl_inr.mpr rfl,
            SimpleGraph.corona_adj_inl_inl.mpr (SimpleGraph.corona_adj_inl_inr.mpr rfl), rfl, rfl⟩
        · simp [f] at hx
        · simp [f] at hx
        · simp [f] at hx
      · rcases x with (_ | _) | ⟨_ | p, ⟨⟩⟩
        · simp [f] at hx
        · simp [f] at hx
        · simp [f] at hx
        · exact ⟨.inl (.inr p), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f]⟩
    have hw : drdWeight f = 5 * Fintype.card V := by
      rw [← sum_iteratedCoronaUnitWeight]
      have hc : ∀ u : V, iteratedCoronaUnitWeight f u = 5 := fun _ ↦ rfl
      simp [hc, Nat.mul_comm]
    exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating hf).trans_eq hw
  · rw [le_doubleRomanDominationNumber_iff]
    intro f hf
    rw [← sum_iteratedCoronaUnitWeight]
    calc 5 * Fintype.card V = ∑ _u : V, 5 := by simp [Nat.mul_comm]
      _ ≤ ∑ u : V, iteratedCoronaUnitWeight f u :=
          Finset.sum_le_sum fun u _ ↦ five_le_iteratedCoronaUnitWeight_of_drd hf u

/-- Exact restrained double Roman domination number of $(G \odot K_1) \odot K_1$ for **every**
finite graph `G`:
$\gamma_{rdR}((G \odot K_1) \odot K_1) = 5|V(G)| + |\{u \mid G.\mathrm{IsIsolated}\ u\}|$. -/
theorem restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq [Fintype V]
    (G : SimpleGraph V) :
    restrainedDoubleRomanDominationNumber
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) =
    5 * Fintype.card V + {u : V | G.IsIsolated u}.ncard := by
  classical
  have hsum_target : 5 * Fintype.card V + {u : V | G.IsIsolated u}.ncard =
      ∑ u : V, (if G.IsIsolated u then 6 else 5) := by
    let S : Finset V := Finset.univ.filter fun u ↦ G.IsIsolated u
    have hcoe : (S : Set V) = {u : V | G.IsIsolated u} := by ext u; simp [S]
    rw [← hcoe, Set.ncard_coe_finset]
    have hcardS : S.card = ∑ u : V, (if G.IsIsolated u then 1 else 0) := by simp [S]
    have hpt : ∀ u : V, (if G.IsIsolated u then 6 else 5) =
        5 + if G.IsIsolated u then 1 else 0 := fun u ↦ by split_ifs <;> rfl
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← hcardS, Nat.mul_comm]
  rw [hsum_target]
  apply le_antisymm
  · let f : (V ⊕ V × Unit) ⊕ (V ⊕ V × Unit) × Unit → ℕ := fun x ↦
      match x with
      | .inl (.inl _) => 0
      | .inl (.inr (u, _)) => if G.IsIsolated u then 0 else 2
      | .inr (.inl u, _) => if G.IsIsolated u then 3 else 2
      | .inr (.inr (u, _), _) => if G.IsIsolated u then 3 else 1
    have hf : IsRestrainedDoubleRomanDominating
        ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) f := by
      refine ⟨⟨fun x ↦ by rcases x with (_ | ⟨_, _⟩) | ⟨_ | ⟨_, _⟩, _⟩ <;>
          dsimp [f] <;> (try split_ifs) <;> omega,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rcases x with (u | ⟨u, ⟨⟩⟩) | ⟨_ | ⟨_, _⟩, _⟩
        · by_cases hiso : G.IsIsolated u
          · exact Or.inr ⟨.inr (.inl u, ()), SimpleGraph.corona_adj_inl_inr.mpr rfl,
              by simp [f, hiso]⟩
          · exact Or.inl ⟨.inr (.inl u, ()), .inl (.inr (u, ())), by simp,
              SimpleGraph.corona_adj_inl_inr.mpr rfl,
              SimpleGraph.corona_adj_inl_inl.mpr (SimpleGraph.corona_adj_inl_inr.mpr rfl),
              by simp [f, hiso], by simp [f, hiso]⟩
        · have hiso : G.IsIsolated u := by by_contra h; simp [f, h] at hx
          exact Or.inr ⟨.inr (.inr (u, ()), ()), SimpleGraph.corona_adj_inl_inr.mpr rfl,
            by simp [f, hiso]⟩
        · dsimp [f] at hx; split_ifs at hx
        · dsimp [f] at hx; split_ifs at hx
      · rcases x with (_ | ⟨_, _⟩) | ⟨_ | ⟨u, ⟨⟩⟩, ⟨⟩⟩
        · simp [f] at hx
        · dsimp [f] at hx; split_ifs at hx; omega
        · dsimp [f] at hx; split_ifs at hx <;> omega
        · have hniso : ¬ G.IsIsolated u := fun h ↦ by simp [f, h] at hx
          exact ⟨.inl (.inr (u, ())), SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [f, hniso]⟩
      · rcases x with (u | ⟨u, ⟨⟩⟩) | ⟨_ | ⟨_, _⟩, _⟩
        · by_cases hiso : G.IsIsolated u
          · exact ⟨.inl (.inr (u, ())),
              SimpleGraph.corona_adj_inl_inl.mpr (SimpleGraph.corona_adj_inl_inr.mpr rfl),
              by simp [f, hiso]⟩
          · obtain ⟨w, huw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr hiso
            exact ⟨.inl (.inl w),
              SimpleGraph.corona_adj_inl_inl.mpr (SimpleGraph.corona_adj_inl_inl.mpr huw), rfl⟩
        · exact ⟨.inl (.inl u),
            SimpleGraph.corona_adj_inl_inl.mpr (SimpleGraph.corona_adj_inr_inl.mpr rfl), rfl⟩
        · dsimp [f] at hx; split_ifs at hx
        · dsimp [f] at hx; split_ifs at hx
    have hw : drdWeight f = ∑ u : V, (if G.IsIsolated u then 6 else 5) := by
      rw [← sum_iteratedCoronaUnitWeight]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [iteratedCoronaUnitWeight, coronaUnitWeight, f]
      split_ifs <;> rfl
    exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      hf).trans_eq hw
  · rw [le_restrainedDoubleRomanDominationNumber_iff]
    intro f hf
    rw [← sum_iteratedCoronaUnitWeight]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    split_ifs with hiso
    · rw [iteratedCoronaUnitWeight_def]
      have h1 : 3 ≤ coronaUnitWeight f (.inl u) :=
        three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton hf fun y₁ y₂ ha₁ ha₂ ↦ by
          rw [corona_unit_adj_inl_iff] at ha₁ ha₂
          rcases ha₁ with rfl | ⟨v₁, rfl, huv₁⟩
          · rcases ha₂ with rfl | ⟨v₂, rfl, huv₂⟩
            · rfl
            · exact absurd huv₂ (hiso v₂)
          · exact absurd huv₁ (hiso v₁)
      have h2 : 3 ≤ coronaUnitWeight f (.inr (u, ())) :=
        three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton hf fun y₁ y₂ ha₁ ha₂ ↦
          ((corona_unit_adj_inr_iff G u y₁).mp ha₁).trans
            ((corona_unit_adj_inr_iff G u y₂).mp ha₂).symm
      omega
    · exact five_le_iteratedCoronaUnitWeight_of_drd hf.1 u

/-- When `G` has no isolated vertices, $\gamma_{rdR}((G \odot K_1) \odot K_1) = 5|V(G)|$. -/
theorem restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_not_isIsolated [Fintype V]
    {G : SimpleGraph V} (hG : ∀ u : V, ¬ G.IsIsolated u) :
    restrainedDoubleRomanDominationNumber
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) =
    5 * Fintype.card V := by
  have hemp : {u : V | G.IsIsolated u} = ∅ := Set.eq_empty_of_forall_notMem hG
  rw [restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq, hemp, Set.ncard_empty,
    add_zero]

/-- When `G` is connected and nontrivial ($|V(G)| \ge 2$),
$\gamma_{rdR}((G \odot K_1) \odot K_1) = 5|V(G)|$. -/
theorem restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_connected [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) [Nontrivial V] :
    restrainedDoubleRomanDominationNumber
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) =
    5 * Fintype.card V :=
  restrainedDoubleRomanDominationNumber_iterated_corona_unit_of_not_isIsolated
    (not_isIsolated_of_connected_of_nontrivial hG)

/-- Counterexample on $G = P_1 \cong K_1$ (connected, $n = 1$):
$\gamma_{rdR}((P_1 \odot K_1) \odot K_1) = 6 \ne 5 = 5n$. -/
theorem iterated_corona_unit_counterexample_k1 :
    (SimpleGraph.pathGraph 1).Connected ∧
      restrainedDoubleRomanDominationNumber
        (((SimpleGraph.pathGraph 1).corona (⊤ : SimpleGraph Unit)).corona
          (⊤ : SimpleGraph Unit)) = 6 ∧
      restrainedDoubleRomanDominationNumber
        (((SimpleGraph.pathGraph 1).corona (⊤ : SimpleGraph Unit)).corona
          (⊤ : SimpleGraph Unit)) ≠ 5 * Fintype.card (Fin 1) := by
  have hconn : (SimpleGraph.pathGraph 1).Connected :=
    ⟨fun x y ↦ Subsingleton.elim x y ▸ SimpleGraph.Reachable.refl x⟩
  have hiso_set : {u : Fin 1 | (SimpleGraph.pathGraph 1).IsIsolated u} = Set.univ :=
    Set.eq_univ_of_forall (SimpleGraph.IsIsolated.of_subsingleton _)
  have heq : restrainedDoubleRomanDominationNumber
      (((SimpleGraph.pathGraph 1).corona (⊤ : SimpleGraph Unit)).corona
        (⊤ : SimpleGraph Unit)) = 6 := by
    rw [restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq, hiso_set, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hconn, heq, by simp [heq]⟩

/-- Counterexample on $G = P_2 \oplus P_1$ ($n = 3$, $\Delta(G) \ge 1$):
$\gamma_{rdR}((G \odot K_1) \odot K_1) = 16 \ne 15 = 5n$. -/
theorem iterated_corona_unit_counterexample_k2_disj_k1 :
    1 ≤ (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1).maxDegree ∧
      restrainedDoubleRomanDominationNumber
        (((SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1).corona
          (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) = 16 ∧
      restrainedDoubleRomanDominationNumber
        (((SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1).corona
          (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) ≠
        5 * Fintype.card (Fin 2 ⊕ Fin 1) := by
  let G := SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 1
  have hmax : 1 ≤ G.maxDegree := by
    have hadj : G.Adj (.inl 0) (.inl 1) := by decide
    exact (G.degree_le_maxDegree (.inl 0)).trans'
      (by convert Nat.succ_le_of_lt hadj.degree_pos_left)
  have hiso_set : {u : Fin 2 ⊕ Fin 1 | G.IsIsolated u} = {.inr 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rcases x with u | w
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by simp at h⟩
      fin_cases u
      · exact h (.inl 1) (by decide)
      · exact h (.inl 0) (by decide)
    · fin_cases w
      refine ⟨fun _ ↦ rfl, fun _ z hz ↦ ?_⟩
      cases z with
      | inl _ => simp [G] at hz
      | inr y => exact SimpleGraph.IsIsolated.of_subsingleton (SimpleGraph.pathGraph 1) 0 y hz
  have heq : restrainedDoubleRomanDominationNumber
      ((G.corona (⊤ : SimpleGraph Unit)).corona (⊤ : SimpleGraph Unit)) = 16 := by
    rw [restrainedDoubleRomanDominationNumber_iterated_corona_unit_eq, hiso_set,
      Set.ncard_singleton]
    simp
  exact ⟨hmax, heq, by rw [heq]; decide⟩

end IteratedCorona

end Papers.arxiv_2111_04363
