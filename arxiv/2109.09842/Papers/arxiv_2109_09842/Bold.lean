module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_09842.DigraphHomotopy

import Mathlib.Tactic.FinCases

/-!
# Bold Path Complex and Bold Path Homology of Directed Hypergraphs

This module formalizes the bold path complex $\mathfrak{B}(G)$ and bold path homology
$H_*^{\mathbf{b}}(G; R)$ of directed hypergraphs, under standard Lean axioms:

1. Path concatenation $p \vee q$ and its basic evaluation and associativity laws;
2. The bold path complex $\mathfrak{B}(G)$ via concatenated edge-chain presentations, its
   step-index characterization `isBoldPath_iff_stepIndices`, and closure under `dropFirst` and
   `dropLast`;
3. Functoriality $\mathfrak{B} : \mathcal{DH} \to \mathcal{P}$ and bold path homology
   $H_n^{\mathbf{b}}(G; R)$;
4. Coincidence of $\mathfrak{B}(G)$ with $\mathfrak{D}(G)$ on singleton-endpoint directed
   hypergraphs and non-isolated loopless digraphs;
5. Inclusion of the cylinder path complex $[\mathfrak{B}(G)]^{\uparrow}$ into
   $\mathfrak{B}(G \mathbin{\square} I_1)$ and unconditional homotopy invariance of
   $H_*^{\mathbf{b}}(G; R)$ on $\mathcal{DH}$ and ${h}\mathcal{DH}$.

## Main declarations

- `Papers.arxiv_2109_09842.concatPath`, `Papers.arxiv_2109_09842.HasEdgeChainPresentation`,
  `Papers.arxiv_2109_09842.IsBoldPath`, `Papers.arxiv_2109_09842.isBoldPath_iff_stepIndices`,
  `Papers.arxiv_2109_09842.boldPathComplex`
- `Papers.arxiv_2109_09842.boldPathComplexMap`,
  `Papers.arxiv_2109_09842.boldPathComplexFunctor`,
  `Papers.arxiv_2109_09842.boldPathHomology`, `Papers.arxiv_2109_09842.boldPathHomologyMap`,
  `Papers.arxiv_2109_09842.boldPathHomologyFunctor`
- `Papers.arxiv_2109_09842.boldPathComplex_paths_of_subsingleton`,
  `Papers.arxiv_2109_09842.boldPathComplex_digraphToDirHypergraph`,
  `Papers.arxiv_2109_09842.boldPathHomologyDigraphEquiv`
- `Papers.arxiv_2109_09842.cylinder_le_boldPathComplex_boxProd`,
  `Papers.arxiv_2109_09842.cylinderToBoldBoxProd`
- `Papers.arxiv_2109_09842.boldPathHomologyMap_eq_of_oneStepHomotopic`,
  `Papers.arxiv_2109_09842.boldPathHomologyMap_eq_of_homotopic`,
  `Papers.arxiv_2109_09842.boldPathHomologyIso_of_homotopyEquiv`,
  `Papers.arxiv_2109_09842.homotopyBoldHomologyFunctor`,
  `Papers.arxiv_2109_09842.boldPathHomologyIso_G₀_H₀`,
  `Papers.arxiv_2109_09842.finrank_boldPathHomology_G₀_and_H₀_zero`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.2, ``):
  - Path concatenation and equation ``: `concatPath`, `HasEdgeChainPresentation`,
    `IsBoldPath`, `isBoldPath_iff_stepIndices`, `boldPathComplex`.
  - ``: `boldPathComplexMap`, `boldPathComplexFunctor`, `boldPathHomology`,
    `boldPathHomologyMap`, `boldPathHomologyFunctor`.
  - ``: `boldPathComplex_paths_of_subsingleton`,
    `boldPathComplex_digraphToDirHypergraph`, `boldPathHomologyDigraphEquiv`.
  - ``: `cylinder_le_boldPathComplex_boxProd`, `cylinderToBoldBoxProd`,
    `cylinderToBoldBoxProd_comp_inlCylinder`, `cylinderToBoldBoxProd_comp_inrCylinder`.
  - ``: `boldPathHomologyMap_eq_of_oneStepHomotopic`,
    `boldPathHomologyMap_eq_of_homotopic`, `boldPathHomologyIso_of_homotopyEquiv`,
    `homotopyBoldHomologyFunctor`, `boldPathHomologyIso_G₀_H₀`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Path Concatenation $p \vee q$ -/

section PathConcatenation

/-- Concatenation $p \vee q$ of an `n`-path `p` and an `m`-path `q` along the shared endpoint
`p (Fin.last n) = q 0`, producing an `(n + m)`-path `i_0 ⋯ i_n j_1 ⋯ j_m`. -/
def concatPath {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) :
    Fin (n + m + 1) → V :=
  fun i ↦ if hi : i.1 ≤ n then p ⟨i.1, Nat.lt_succ_of_le hi⟩ else q ⟨i.1 - n, by omega⟩

/-- Unfolding lemma for `concatPath`. -/
lemma concatPath_def {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V) :
    concatPath p q = fun i ↦
      if hi : i.1 ≤ n then p ⟨i.1, Nat.lt_succ_of_le hi⟩ else q ⟨i.1 - n, by omega⟩ := rfl

/-- On indices `i.1 ≤ n`, `concatPath p q i` evaluates to `p` at `i.1`. -/
theorem concatPath_apply_left {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V)
    {i : Fin (n + m + 1)} (hi : i.1 ≤ n) :
    concatPath p q i = p ⟨i.1, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

/-- On indices `n ≤ i.1`, `concatPath p q i` evaluates to `q` at `i.1 - n` when
`p (Fin.last n) = q 0`. -/
theorem concatPath_apply_right {V : Type*} {n m : ℕ} {p : Fin (n + 1) → V} {q : Fin (m + 1) → V}
    (hpq : p (Fin.last n) = q 0) {i : Fin (n + m + 1)} (hi : n ≤ i.1) :
    concatPath p q i = q ⟨i.1 - n, by omega⟩ := by
  by_cases hle : i.1 ≤ n
  · have heq : i.1 = n := le_antisymm hle hi
    rw [concatPath_apply_left p q hle]
    have h1 : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)) = Fin.last n := Fin.ext heq
    have h2 : (⟨i.1 - n, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [heq])
    rw [h1, h2, hpq]
  · exact dite_eq_right hle

@[simp] theorem concatPath_zero {V : Type*} {n m : ℕ} (p : Fin (n + 1) → V)
    (q : Fin (m + 1) → V) : concatPath p q 0 = p 0 :=
  concatPath_apply_left p q (Nat.zero_le n)

/-- The terminal vertex of `concatPath p q` equals `q (Fin.last m)` when
`p (Fin.last n) = q 0`. -/
theorem concatPath_last {V : Type*} {n m : ℕ} {p : Fin (n + 1) → V} {q : Fin (m + 1) → V}
    (hpq : p (Fin.last n) = q 0) :
    concatPath p q (Fin.last (n + m)) = q (Fin.last m) := by
  rw [concatPath_apply_right hpq (by simp)]
  exact congrArg q (Fin.ext (by simp))

@[simp] theorem comp_concatPath {V W : Type*} {n m : ℕ} (f : V → W) (p : Fin (n + 1) → V)
    (q : Fin (m + 1) → V) : f ∘ concatPath p q = concatPath (f ∘ p) (f ∘ q) := by
  ext i; simp only [Function.comp_apply, concatPath]; split_ifs <;> rfl

/-- Associativity of path concatenation up to `Fin.cast` along `Nat.add_assoc`. -/
theorem concatPath_assoc {V : Type*} {n m k : ℕ} (p : Fin (n + 1) → V) (q : Fin (m + 1) → V)
    (r : Fin (k + 1) → V) :
    concatPath (concatPath p q) r ∘ Fin.cast (by omega) =
      concatPath p (concatPath q r) := by
  ext i
  by_cases hi1 : i.1 ≤ n
  · have hi2 : i.1 ≤ n + m := le_trans hi1 (Nat.le_add_right n m)
    simp only [Function.comp_apply, concatPath, Fin.val_cast, hi2, ↓reduceDIte, hi1]
  · by_cases hi2 : i.1 ≤ n + m
    · simp only [Function.comp_apply, concatPath, Fin.val_cast, hi2, ↓reduceDIte, hi1]
      rw [dite_eq_left (by simp; omega)]
    · simp only [Function.comp_apply, concatPath, Fin.val_cast, hi2, ↓reduceDIte, hi1]
      rw [dite_eq_right (by simp; omega)]
      exact congrArg r (Fin.ext (by simp; omega))

end PathConcatenation

/-! ## 2. Bold Path Complex $\mathfrak{B}(G)$ and Step-Index Characterization -/

section BoldPathComplex

/-- Auxiliary bounded edge-chain presentation predicate requiring the initial segment `p₀` to lie
inside `S ∩ (edges 0).1`, enabling recursive edge-chain presentations with intermediate paths in
`P_{B_{i-1}} ∩ P_{A_i}`. -/
def HasBoundedEdgeChain {V : Type*} (G : DirHypergraph V) (S : Set V) :
    (r : ℕ) → (Fin (r + 1) → Set V × Set V) → {n : ℕ} → (Fin (n + 1) → V) → Prop
  | 0, edges, n, q =>
    edges 0 ∈ G.arrows ∧
    ∃ (n₀ n₁ : ℕ) (p₀ : Fin (n₀ + 1) → V) (v₀ w₀ : V) (p₁ : Fin (n₁ + 1) → V)
      (h : n = n₀ + 1 + n₁),
      p₀ ∈ pathsInSet (S ∩ (edges 0).1) n₀ ∧
      v₀ ∈ (edges 0).1 ∧ w₀ ∈ (edges 0).2 ∧
      p₁ ∈ pathsInSet (edges 0).2 n₁ ∧
      p₀ (Fin.last n₀) = v₀ ∧ w₀ = p₁ 0 ∧
      q = concatPath (concatPath p₀ ![v₀, w₀]) p₁ ∘ Fin.cast (congrArg (· + 1) h)
  | r + 1, edges, n, q =>
    edges 0 ∈ G.arrows ∧ ((edges 0).2 ∩ (edges 1).1).Nonempty ∧
    ∃ (n₀ n' : ℕ) (p₀ : Fin (n₀ + 1) → V) (v₀ w₀ : V) (q' : Fin (n' + 1) → V)
      (h : n = n₀ + 1 + n'),
      p₀ ∈ pathsInSet (S ∩ (edges 0).1) n₀ ∧
      v₀ ∈ (edges 0).1 ∧ w₀ ∈ (edges 0).2 ∧
      p₀ (Fin.last n₀) = v₀ ∧ w₀ = q' 0 ∧
      HasBoundedEdgeChain G (edges 0).2 r (fun s ↦ edges s.succ) q' ∧
      q = concatPath (concatPath p₀ ![v₀, w₀]) q' ∘ Fin.cast (congrArg (· + 1) h)

/-- An `n`-path `q` has an edge-chain presentation along `edges : Fin (r + 1) → Set V × Set V` in
`G` when `edges` is a composable sequence of arrows of `G` with `((edges i).2 ∩ (edges (i + 1)).1)`
nonempty and `q` splits as the well-defined concatenation
$p_0 \vee v_0 w_0 \vee p_1 \vee \dots \vee v_r w_r \vee p_{r + 1}$ with $p_0 \in P_{A_0}$,
$p_i \in P_{B_{i - 1}} \cap P_{A_i}$, $v_i \in A_i$, $w_i \in B_i$, and $p_{r + 1} \in P_{B_r}$. -/
def HasEdgeChainPresentation {V : Type*} (G : DirHypergraph V) (r : ℕ)
    (edges : Fin (r + 1) → Set V × Set V) {n : ℕ} (q : Fin (n + 1) → V) : Prop :=
  HasBoundedEdgeChain G Set.univ r edges q

/-- Base-case unfolding of `HasEdgeChainPresentation` for a single arrow (`r = 0`). -/
theorem hasEdgeChainPresentation_zero_iff {V : Type*} {G : DirHypergraph V}
    {edges : Fin 1 → Set V × Set V} {n : ℕ} {q : Fin (n + 1) → V} :
    HasEdgeChainPresentation G 0 edges q ↔
      edges 0 ∈ G.arrows ∧
      ∃ (n₀ n₁ : ℕ) (p₀ : Fin (n₀ + 1) → V) (v₀ w₀ : V) (p₁ : Fin (n₁ + 1) → V)
        (h : n = n₀ + 1 + n₁),
        p₀ ∈ pathsInSet (edges 0).1 n₀ ∧
        v₀ ∈ (edges 0).1 ∧ w₀ ∈ (edges 0).2 ∧
        p₁ ∈ pathsInSet (edges 0).2 n₁ ∧
        p₀ (Fin.last n₀) = v₀ ∧ w₀ = p₁ 0 ∧
        q = concatPath (concatPath p₀ ![v₀, w₀]) p₁ ∘ Fin.cast (congrArg (· + 1) h) := by
  simp only [HasEdgeChainPresentation, HasBoundedEdgeChain, Set.univ_inter]

/-- Inductive-step unfolding of `HasEdgeChainPresentation` for `r + 1` arrows. -/
theorem hasEdgeChainPresentation_succ_iff {V : Type*} {G : DirHypergraph V} {r : ℕ}
    {edges : Fin (r + 2) → Set V × Set V} {n : ℕ} {q : Fin (n + 1) → V} :
    HasEdgeChainPresentation G (r + 1) edges q ↔
      edges 0 ∈ G.arrows ∧ ((edges 0).2 ∩ (edges 1).1).Nonempty ∧
      ∃ (n₀ n' : ℕ) (p₀ : Fin (n₀ + 1) → V) (v₀ w₀ : V) (q' : Fin (n' + 1) → V)
        (h : n = n₀ + 1 + n'),
        p₀ ∈ pathsInSet (edges 0).1 n₀ ∧
        v₀ ∈ (edges 0).1 ∧ w₀ ∈ (edges 0).2 ∧
        p₀ (Fin.last n₀) = v₀ ∧ w₀ = q' 0 ∧
        HasBoundedEdgeChain G (edges 0).2 r (fun s ↦ edges s.succ) q' ∧
        q = concatPath (concatPath p₀ ![v₀, w₀]) q' ∘ Fin.cast (congrArg (· + 1) h) := by
  simp only [HasEdgeChainPresentation, HasBoundedEdgeChain, Set.univ_inter]

/-- Predicate characterizing allowed `n`-paths in the bold path complex $\mathfrak{B}(G)$: either
`q` lies entirely in the origin or end set of some arrow of `G` (the empty-sequence case), or `q`
admits a nonempty edge-chain presentation in `G`. -/
def IsBoldPath {V : Type*} (G : DirHypergraph V) {n : ℕ} (q : Fin (n + 1) → V) : Prop :=
  (∃ e ∈ G.arrows, q ∈ pathsInSet e.1 n ∨ q ∈ pathsInSet e.2 n) ∨
    ∃ (r : ℕ) (edges : Fin (r + 1) → Set V × Set V), HasEdgeChainPresentation G r edges q

/-- Unfolding lemma for `IsBoldPath`. -/
lemma isBoldPath_def {V : Type*} (G : DirHypergraph V) {n : ℕ} (q : Fin (n + 1) → V) :
    IsBoldPath G q =
      ((∃ e ∈ G.arrows, q ∈ pathsInSet e.1 n ∨ q ∈ pathsInSet e.2 n) ∨
        ∃ (r : ℕ) (edges : Fin (r + 1) → Set V × Set V), HasEdgeChainPresentation G r edges q) :=
  rfl

private lemma hasBoundedEdgeChain_to_stepIndices {V : Type*} {G : DirHypergraph V} :
    ∀ {r : ℕ} {S : Set V} {edges : Fin (r + 1) → Set V × Set V} {n : ℕ}
      {q : Fin (n + 1) → V},
      HasBoundedEdgeChain G S r edges q →
      ∃ t : Fin (r + 1) → Fin n,
        StrictMono t ∧
        (∀ s : Fin (r + 1), edges s ∈ G.arrows) ∧
        (∀ j : Fin (n + 1), j.1 ≤ (t 0).1 → q j ∈ S ∩ (edges 0).1) ∧
        (∀ (s : Fin r) (j : Fin (n + 1)),
          (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
          q j ∈ (edges s.castSucc).2 ∧ q j ∈ (edges s.succ).1) ∧
        (∀ j : Fin (n + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → q j ∈ (edges (Fin.last r)).2)
  | 0, S, edges, n, q, hq => by
    rcases hq with ⟨he0, n₀, n₁, p₀, v₀, w₀, p₁, hn, hp₀, hv₀, hw₀, hp₁, hp₀v₀, hw₀p₁, rfl⟩
    let t₀ : Fin n := ⟨n₀, by omega⟩
    refine ⟨fun _ ↦ t₀, fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
      fun s ↦ by fin_cases s; exact he0, ?_, fun s ↦ Fin.elim0 s, ?_⟩
    · intro j hj
      have hj' : j.1 ≤ n₀ := hj
      have hsub : (Fin.cast (congrArg (· + 1) hn) j).1 ≤ n₀ + 1 := by simp; omega
      simp only [Function.comp_apply]
      rw [concatPath_apply_left _ p₁ hsub]
      have hj'' : (⟨(Fin.cast (congrArg (· + 1) hn) j).1, Nat.lt_succ_of_le hsub⟩ :
          Fin (n₀ + 1 + 1)).1 ≤ n₀ := by simp [hj']
      rw [concatPath_apply_left p₀ ![v₀, w₀] hj'']
      exact hp₀ _
    · intro j hj
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      have hj' : n₀ + 1 ≤ j.1 := by simpa [hlast, t₀] using hj
      have hsub : n₀ + 1 ≤ (Fin.cast (congrArg (· + 1) hn) j).1 := by simp [hj']
      have hbound : concatPath p₀ ![v₀, w₀] (Fin.last (n₀ + 1)) = p₁ 0 := by
        rw [concatPath_apply_right (by simpa [Fin.last] using hp₀v₀) (by simp)]
        simp [hw₀p₁]
      simp only [Function.comp_apply, hlast]
      rw [concatPath_apply_right hbound hsub]
      exact hp₁ _
  | r + 1, S, edges, n, q, hq => by
    rcases hq with ⟨he0, _, n₀, n', p₀, v₀, w₀, q', hn, hp₀, hv₀, hw₀, hp₀v₀, hw₀q', hq', rfl⟩
    obtain ⟨t', ht'mono, ht'arr, ht'0, ht'mid, ht'last⟩ := hasBoundedEdgeChain_to_stepIndices hq'
    let t : Fin (r + 2) → Fin n :=
      Fin.cases ⟨n₀, by omega⟩ (fun s ↦ ⟨n₀ + 1 + (t' s).1, by omega⟩)
    refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
      · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _)) (fun b' _ ↦ ?_) b hab
        simp only [Fin.lt_def, t, Fin.cases_zero, Fin.cases_succ]
        omega
      · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _)) (fun b' hab ↦ ?_) b hab
        have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        simp only [Fin.lt_def, t, Fin.cases_succ]
        have := ht'mono hlt
        omega
    · exact Fin.cases he0 ht'arr
    · intro j hj
      have hj' : j.1 ≤ n₀ := by simpa [t] using hj
      have hsub : (Fin.cast (congrArg (· + 1) hn) j).1 ≤ n₀ + 1 := by simp; omega
      simp only [Function.comp_apply]
      rw [concatPath_apply_left _ q' hsub]
      have hj'' : (⟨(Fin.cast (congrArg (· + 1) hn) j).1, Nat.lt_succ_of_le hsub⟩ :
          Fin (n₀ + 1 + 1)).1 ≤ n₀ := by simp [hj']
      rw [concatPath_apply_left p₀ ![v₀, w₀] hj'']
      exact hp₀ _
    · intro s j hj1 hj2
      have hbound : concatPath p₀ ![v₀, w₀] (Fin.last (n₀ + 1)) = q' 0 := by
        rw [concatPath_apply_right (by simpa [Fin.last] using hp₀v₀) (by simp)]
        simp [hw₀q']
      refine Fin.cases (fun hj1 hj2 ↦ ?_) (fun s' hj1 hj2 ↦ ?_) s hj1 hj2
      · have hj1' : n₀ + 1 ≤ j.1 := by simp only [t] at hj1; exact hj1
        have hj2' : j.1 ≤ n₀ + 1 + (t' 0).1 := by
          simp only [t, Fin.cases_succ] at hj2; exact hj2
        have hsub : n₀ + 1 ≤ (Fin.cast (congrArg (· + 1) hn) j).1 := by simp [hj1']
        simp only [Function.comp_apply]
        rw [concatPath_apply_right hbound hsub]
        exact ht'0 _ (by simp; omega)
      · have hcs : s'.succ.castSucc = s'.castSucc.succ := Fin.ext (by simp)
        have hs1 : (t s'.succ.castSucc).1 = n₀ + 1 + (t' s'.castSucc).1 := by
          rw [hcs]; simp only [t, Fin.cases_succ]
        have hs2 : (t s'.succ.succ).1 = n₀ + 1 + (t' s'.succ).1 := by
          simp only [t, Fin.cases_succ]
        rw [hs1] at hj1; rw [hs2] at hj2
        have hsub : n₀ + 1 ≤ (Fin.cast (congrArg (· + 1) hn) j).1 := by simp; omega
        simp only [Function.comp_apply]
        rw [concatPath_apply_right hbound hsub]
        have hmid := ht'mid s' ⟨j.1 - (n₀ + 1), by simp; omega⟩ (by simp; omega) (by simp; omega)
        simpa [hcs] using hmid
    · intro j hj
      have hle : Fin.last (r + 1) = (Fin.last r).succ := Fin.ext (by simp)
      have hlast : (t (Fin.last (r + 1))).1 = n₀ + 1 + (t' (Fin.last r)).1 := by
        rw [hle]; simp only [t, Fin.cases_succ]
      rw [hlast] at hj
      have hbound : concatPath p₀ ![v₀, w₀] (Fin.last (n₀ + 1)) = q' 0 := by
        rw [concatPath_apply_right (by simpa [Fin.last] using hp₀v₀) (by simp)]
        simp [hw₀q']
      have hsub : n₀ + 1 ≤ (Fin.cast (congrArg (· + 1) hn) j).1 := by simp; omega
      simp only [Function.comp_apply]
      rw [concatPath_apply_right hbound hsub]
      have h := ht'last ⟨j.1 - (n₀ + 1), by simp; omega⟩ (by simp; omega)
      simpa [← hle] using h

private lemma stepIndices_to_hasBoundedEdgeChain {V : Type*} {G : DirHypergraph V} :
    ∀ {r : ℕ} {S : Set V} {edges : Fin (r + 1) → Set V × Set V} {n : ℕ}
      {q : Fin (n + 1) → V} {t : Fin (r + 1) → Fin n},
      StrictMono t →
      (∀ s : Fin (r + 1), edges s ∈ G.arrows) →
      (∀ j : Fin (n + 1), j.1 ≤ (t 0).1 → q j ∈ S ∩ (edges 0).1) →
      (∀ (s : Fin r) (j : Fin (n + 1)),
        (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
        q j ∈ (edges s.castSucc).2 ∧ q j ∈ (edges s.succ).1) →
      (∀ j : Fin (n + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → q j ∈ (edges (Fin.last r)).2) →
      HasBoundedEdgeChain G S r edges q
  | 0, S, edges, n, q, t, _, harr, h0, _, hlast => by
    have ht0 : (t 0).1 < n := (t 0).isLt
    let n₀ : ℕ := (t 0).1
    let n₁ : ℕ := n - (n₀ + 1)
    have hn : n = n₀ + 1 + n₁ := by omega
    let p₀ : Fin (n₀ + 1) → V := fun i ↦ q ⟨i.1, by omega⟩
    let v₀ : V := q ⟨n₀, by omega⟩
    let w₀ : V := q ⟨n₀ + 1, by omega⟩
    let p₁ : Fin (n₁ + 1) → V := fun i ↦ q ⟨n₀ + 1 + i.1, by omega⟩
    refine ⟨harr 0, n₀, n₁, p₀, v₀, w₀, p₁, hn, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · intro i; exact h0 ⟨i.1, by omega⟩ (by simp [n₀]; omega)
    · exact (h0 ⟨n₀, by omega⟩ (le_refl _)).2
    · exact hlast ⟨n₀ + 1, by omega⟩ (by simp [Fin.last, n₀])
    · intro i; exact hlast ⟨n₀ + 1 + i.1, by omega⟩ (by simp [Fin.last, n₀])
    · ext i
      simp only [Function.comp_apply, Fin.val_cast, concatPath]
      split_ifs with h1 h2
      · rfl
      · have hi1 : i.1 = n₀ + 1 := by omega
        have hidx : (⟨i.1 - n₀, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hi1])
        rw [hidx]; exact congrArg q (Fin.ext (by simp [hi1]))
      · exact congrArg q (Fin.ext (by simp; omega))
  | r + 1, S, edges, n, q, t, htmono, harr, h0, hmid, hlast => by
    have h1eq : (0 : Fin (r + 1)).succ = (1 : Fin (r + 2)) := Fin.ext (by simp)
    have ht01 : (t 0).1 < (t 1).1 := by
      simpa [h1eq] using htmono (Fin.succ_pos (0 : Fin (r + 1)))
    have ht1 : (t 1).1 < n := (t 1).isLt
    let n₀ : ℕ := (t 0).1
    let n' : ℕ := n - (n₀ + 1)
    have hn : n = n₀ + 1 + n' := by omega
    have hnon : ((edges 0).2 ∩ (edges 1).1).Nonempty := by
      have hm := hmid 0 ⟨n₀ + 1, by omega⟩ (by simp [n₀]) (by dsimp; omega)
      exact ⟨q ⟨n₀ + 1, by omega⟩, hm.1, h1eq ▸ hm.2⟩
    let p₀ : Fin (n₀ + 1) → V := fun i ↦ q ⟨i.1, by omega⟩
    let v₀ : V := q ⟨n₀, by omega⟩
    let w₀ : V := q ⟨n₀ + 1, by omega⟩
    let q' : Fin (n' + 1) → V := fun i ↦ q ⟨n₀ + 1 + i.1, by omega⟩
    let t' : Fin (r + 1) → Fin n' := fun s ↦
      ⟨(t s.succ).1 - (n₀ + 1), by
        have hlt := htmono (Fin.succ_pos s)
        have hlt' := (t s.succ).isLt
        dsimp [n₀, n']; omega⟩
    have ht'mono : StrictMono t' := by
      intro a b hab
      have ha : n₀ < (t a.succ).1 := htmono (Fin.succ_pos a)
      have hlt : (t a.succ).1 < (t b.succ).1 := htmono (Fin.succ_lt_succ_iff.mpr hab)
      simp only [Fin.lt_def, t']; omega
    have hq' : HasBoundedEdgeChain G (edges 0).2 r (fun s ↦ edges s.succ) q' := by
      refine stepIndices_to_hasBoundedEdgeChain ht'mono (fun s ↦ harr s.succ) ?_ ?_ ?_
      · intro j hj
        have hj' : j.1 ≤ (t (0 : Fin (r + 1)).succ).1 - (n₀ + 1) := hj
        rw [h1eq] at hj'
        have hlt := hmid 0 ⟨n₀ + 1 + j.1, by omega⟩ (by simp [n₀]) (by dsimp; omega)
        exact ⟨hlt.1, hlt.2⟩
      · intro s j hj1 hj2
        have hcs : s.succ.castSucc = s.castSucc.succ := Fin.ext (by simp)
        have hlt1 : (t s.succ.castSucc).1 + 1 ≤ n₀ + 1 + j.1 := by
          change (t s.castSucc.succ).1 - (n₀ + 1) + 1 ≤ j.1 at hj1
          have hpos := htmono (Fin.succ_pos s.castSucc)
          rw [hcs]; omega
        have hlt2 : n₀ + 1 + j.1 ≤ (t s.succ.succ).1 := by
          change j.1 ≤ (t s.succ.succ).1 - (n₀ + 1) at hj2
          have hpos := htmono (Fin.succ_pos s.succ)
          omega
        have hm := hmid s.succ ⟨n₀ + 1 + j.1, by omega⟩ hlt1 hlt2
        simpa [hcs] using hm
      · intro j hj
        have hle : Fin.last (r + 1) = (Fin.last r).succ := Fin.ext (by simp)
        have hpos := htmono (Fin.succ_pos (Fin.last r))
        have hj' : (t (Fin.last (r + 1))).1 + 1 ≤ n₀ + 1 + j.1 := by
          change (t (Fin.last r).succ).1 - (n₀ + 1) + 1 ≤ j.1 at hj
          rw [hle]; omega
        simpa [← hle] using hlast ⟨n₀ + 1 + j.1, by omega⟩ hj'
    refine ⟨harr 0, hnon, n₀, n', p₀, v₀, w₀, q', hn, ?_, ?_, ?_, rfl, rfl, hq', ?_⟩
    · intro i; exact h0 ⟨i.1, by omega⟩ (by simp [n₀]; omega)
    · exact (h0 ⟨n₀, by omega⟩ (le_refl _)).2
    · exact (hmid 0 ⟨n₀ + 1, by omega⟩ (by simp [n₀]) (by dsimp; omega)).1
    · ext i
      simp only [Function.comp_apply, Fin.val_cast, concatPath]
      split_ifs with h1 h2
      · rfl
      · have hi1 : i.1 = n₀ + 1 := by omega
        have hidx : (⟨i.1 - n₀, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [hi1])
        rw [hidx]; exact congrArg q (Fin.ext (by simp [hi1]))
      · exact congrArg q (Fin.ext (by simp; omega))

/-- Crisp step-index characterization of `IsBoldPath`: an `n`-path `q` is bold in `G` if and only
if either all its vertices lie in a single endpoint subset $C \in \mathbf{P}_{01}(G)$, or there
exist arrows `edges : Fin (r + 1) → Set V × Set V` of `G` and strictly increasing transition
indices `t : Fin (r + 1) → Fin n` witnessing every prefix, overlap, and suffix along `q`. -/
theorem isBoldPath_iff_stepIndices {V : Type*} {G : DirHypergraph V} {n : ℕ}
    {q : Fin (n + 1) → V} :
    IsBoldPath G q ↔
      (∃ C ∈ G.endpointSets, ∀ i : Fin (n + 1), q i ∈ C) ∨
      ∃ (r : ℕ) (edges : Fin (r + 1) → Set V × Set V) (t : Fin (r + 1) → Fin n),
        StrictMono t ∧
        (∀ s : Fin (r + 1), edges s ∈ G.arrows) ∧
        (∀ j : Fin (n + 1), j.1 ≤ (t 0).1 → q j ∈ (edges 0).1) ∧
        (∀ (s : Fin r) (j : Fin (n + 1)),
          (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
          q j ∈ (edges s.castSucc).2 ∧ q j ∈ (edges s.succ).1) ∧
        (∀ j : Fin (n + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → q j ∈ (edges (Fin.last r)).2) := by
  constructor
  · rintro (⟨e, he, hq | hq⟩ | ⟨r, edges, hq⟩)
    · exact Or.inl ⟨e.1, G.fst_mem_endpointSets he, hq⟩
    · exact Or.inl ⟨e.2, G.snd_mem_endpointSets he, hq⟩
    · obtain ⟨t, htmono, harr, h0, hmid, hlast⟩ := hasBoundedEdgeChain_to_stepIndices hq
      exact Or.inr ⟨r, edges, t, htmono, harr, fun j hj ↦ (h0 j hj).2, hmid, hlast⟩
  · rintro (⟨C, hC, hq⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩)
    · rcases hC with ⟨B, hCB⟩ | ⟨A, hAC⟩
      · exact Or.inl ⟨(C, B), hCB, Or.inl hq⟩
      · exact Or.inl ⟨(A, C), hAC, Or.inr hq⟩
    · refine Or.inr ⟨r, edges, stepIndices_to_hasBoundedEdgeChain htmono harr
        (fun j hj ↦ ⟨Set.mem_univ _, h0 j hj⟩) hmid hlast⟩

/-- Every elementary `0`-path is bold in `G`. -/
theorem isBoldPath_zero {V : Type*} (G : DirHypergraph V) (q : Fin 1 → V) : IsBoldPath G q := by
  rw [isBoldPath_iff_stepIndices]
  obtain ⟨C, hC, hq0⟩ := G.exists_mem_endpointSets (q 0)
  exact Or.inl ⟨C, hC, fun i ↦ by fin_cases i; exact hq0⟩

/-- Bold paths are closed under dropping the first vertex (`dropFirst`). -/
theorem isBoldPath_dropFirst {V : Type*} {G : DirHypergraph V} {n : ℕ} {q : Fin (n + 2) → V}
    (hq : IsBoldPath G q) : IsBoldPath G (dropFirst q) := by
  rw [isBoldPath_iff_stepIndices] at hq ⊢
  rcases hq with ⟨C, hC, hqC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩
  · exact Or.inl ⟨C, hC, fun i ↦ hqC i.succ⟩
  · by_cases ht0 : (t 0).1 = 0
    · cases r with
      | zero =>
        refine Or.inl ⟨(edges 0).2, G.snd_mem_endpointSets (harr 0), fun i ↦ ?_⟩
        exact hlast i.succ (by simp [Fin.last, ht0])
      | succ r' =>
        refine Or.inr ⟨r', fun s ↦ edges s.succ,
          fun s ↦ ⟨(t s.succ).1 - 1, by
            have := htmono (Fin.succ_pos s); have := (t s.succ).isLt; omega⟩,
          ?_, fun s ↦ harr s.succ, ?_, ?_, ?_⟩
        · intro a b hab
          have ha := htmono (Fin.succ_pos a)
          have hlt := htmono (Fin.succ_lt_succ_iff.mpr hab)
          simp only [Fin.lt_def] at ha hlt ⊢; omega
        · intro j hj
          have h1 : (t 0).1 + 1 ≤ j.succ.1 := by simp [ht0]
          have h2 : j.succ.1 ≤ (t (0 : Fin (r' + 1)).succ).1 := by
            have := htmono (Fin.succ_pos (0 : Fin (r' + 1)))
            simp only [Fin.val_succ]; simp only at hj; omega
          exact (hmid 0 j.succ h1 h2).2
        · intro s j hj1 hj2
          have hpos := htmono (Fin.succ_pos s.castSucc)
          have hpos2 := htmono (Fin.succ_pos s.succ)
          have hm := hmid s.succ j.succ
            (by simp only [Fin.val_succ, Fin.castSucc_succ] at hj1 ⊢; omega)
            (by simp only [Fin.val_succ] at hj2 ⊢; omega)
          simpa [Fin.castSucc_succ] using hm
        · intro j hj
          have hpos := htmono (Fin.succ_pos (Fin.last r'))
          simpa [Fin.succ_last] using hlast j.succ
            (by simp only [Fin.val_succ] at hj ⊢; change (t (Fin.last r').succ).1 + 1 ≤ _; omega)
    · have ht0_pos : 0 < (t 0).1 := Nat.pos_of_ne_zero ht0
      refine Or.inr ⟨r, edges,
        fun s ↦ ⟨(t s).1 - 1, by
          have := htmono.monotone (Fin.zero_le s)
          have := (t s).isLt; omega⟩,
        ?_, harr, ?_, ?_, ?_⟩
      · intro a b hab
        have ha : (t 0).1 ≤ (t a).1 := htmono.monotone (Fin.zero_le a)
        have hlt := htmono hab
        simp only [Fin.lt_def] at ha hlt ⊢; omega
      · intro j hj; exact h0 j.succ (by simp only [Fin.val_succ]; simp only at hj; omega)
      · intro s j hj1 hj2
        have hs := htmono.monotone (Fin.zero_le s.castSucc)
        have hs2 := htmono.monotone (Fin.zero_le s.succ)
        exact hmid s j.succ
          (by simp only [Fin.val_succ] at hj1 ⊢; omega)
          (by simp only [Fin.val_succ] at hj2 ⊢; omega)
      · intro j hj
        have hl := htmono.monotone (Fin.zero_le (Fin.last r))
        exact hlast j.succ (by simp only [Fin.val_succ] at hj ⊢; omega)

/-- Bold paths are closed under dropping the last vertex (`dropLast`). -/
theorem isBoldPath_dropLast {V : Type*} {G : DirHypergraph V} {n : ℕ} {q : Fin (n + 2) → V}
    (hq : IsBoldPath G q) : IsBoldPath G (dropLast q) := by
  rw [isBoldPath_iff_stepIndices] at hq ⊢
  rcases hq with ⟨C, hC, hqC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩
  · exact Or.inl ⟨C, hC, fun i ↦ by rw [dropLast_apply]; exact hqC i.castSucc⟩
  · by_cases htn : (t (Fin.last r)).1 = n
    · cases r with
      | zero =>
        refine Or.inl ⟨(edges 0).1, G.fst_mem_endpointSets (harr 0), fun i ↦ ?_⟩
        rw [dropLast_apply]
        have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
        rw [hlast0] at htn
        exact h0 i.castSucc (by simp [htn, Nat.le_of_lt_succ i.isLt])
      | succ r' =>
        refine Or.inr ⟨r', fun s ↦ edges s.castSucc,
          fun s ↦ ⟨(t s.castSucc).1, by
            have := htmono (show s.castSucc < Fin.last (r' + 1) from Fin.castSucc_lt_last s)
            omega⟩,
          fun a b hab ↦ htmono (Fin.castSucc_lt_castSucc_iff.mpr hab),
          fun s ↦ harr s.castSucc,
          fun j hj ↦ by rw [dropLast_apply]; exact h0 j.castSucc hj,
          fun s j hj1 hj2 ↦ by
            rw [dropLast_apply]
            have hm := hmid s.castSucc j.castSucc hj1
              (by simpa [Fin.castSucc_succ] using hj2)
            simpa [Fin.castSucc_succ] using hm,
          fun j hj ↦ ?_⟩
        rw [dropLast_apply]
        have hlt1 : (t (Fin.last r').castSucc).1 + 1 ≤ j.castSucc.1 := hj
        have hlt2 : j.castSucc.1 ≤ (t (Fin.last r').succ).1 := by
          rw [Fin.succ_last, htn]; exact Nat.le_of_lt_succ j.isLt
        exact (hmid (Fin.last r') j.castSucc hlt1 hlt2).1
    · have htn_lt : (t (Fin.last r)).1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (t _).isLt) htn
      refine Or.inr ⟨r, edges,
        fun s ↦ ⟨(t s).1, by
          have := htmono.monotone (Fin.le_last s); omega⟩,
        fun a b hab ↦ htmono hab, harr,
        fun j hj ↦ by rw [dropLast_apply]; exact h0 j.castSucc hj,
        fun s j hj1 hj2 ↦ by rw [dropLast_apply]; exact hmid s j.castSucc hj1 hj2,
        fun j hj ↦ by rw [dropLast_apply]; exact hlast j.castSucc hj⟩

/-- The bold path complex $\mathfrak{B}(G) = (V_G^b, P_G^b)$ of a directed hypergraph `G`. -/
def boldPathComplex {V : Type*} (G : DirHypergraph V) : PathComplex V where
  paths _ := { q | IsBoldPath G q }
  dropFirst_mem := isBoldPath_dropFirst
  dropLast_mem := isBoldPath_dropLast

@[simp, grind =] theorem mem_boldPathComplex_paths_iff {V : Type*} (G : DirHypergraph V) {n : ℕ}
    {q : Fin (n + 1) → V} : q ∈ (boldPathComplex G).paths n ↔ IsBoldPath G q := .rfl

@[simp] theorem boldPathComplex_paths_zero {V : Type*} (G : DirHypergraph V) :
    (boldPathComplex G).paths 0 = Set.univ :=
  Set.ext fun q ↦ iff_of_true (isBoldPath_zero G q) trivial

end BoldPathComplex

/-! ## 3. Functoriality $\mathfrak{B} : \mathcal{DH} \to \mathcal{P}$ and Bold Path Homology -/

section Functoriality

/-- Every directed hypergraph morphism `f : G.Hom H` maps bold paths of `G` to bold paths of `H`.
-/
theorem isBoldPath_comp_of_hom {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) {n : ℕ} {q : Fin (n + 1) → V} (hq : IsBoldPath G q) :
    IsBoldPath H (f.mapVerts ∘ q) := by
  rw [isBoldPath_iff_stepIndices] at hq ⊢
  rcases hq with ⟨C, hC, hqC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩
  · exact Or.inl ⟨f.mapVerts '' C, f.map_endpointSets hC, fun i ↦ mem_image_of_mem _ (hqC i)⟩
  · refine Or.inr ⟨r, fun s ↦ (f.mapVerts '' (edges s).1, f.mapVerts '' (edges s).2),
      t, htmono, fun s ↦ f.map_arrow_mem (harr s),
      fun j hj ↦ mem_image_of_mem _ (h0 j hj),
      fun s j hj1 hj2 ↦ ⟨mem_image_of_mem _ (hmid s j hj1 hj2).1,
        mem_image_of_mem _ (hmid s j hj1 hj2).2⟩,
      fun j hj ↦ mem_image_of_mem _ (hlast j hj)⟩

/-- Induced morphism of bold path complexes $\mathfrak{B}(f) : \mathfrak{B}(G) \to \mathfrak{B}(H)$.
-/
def boldPathComplexMap {V W : Type*} {G : DirHypergraph V} {H : DirHypergraph W}
    (f : G.Hom H) : (boldPathComplex G).Hom (boldPathComplex H) where
  mapVerts := f.mapVerts
  map_paths hp := isBoldPath_comp_of_hom f hp

@[simp] theorem boldPathComplexMap_mapVerts {V W : Type*} {G : DirHypergraph V}
    {H : DirHypergraph W} (f : G.Hom H) :
    (boldPathComplexMap f).mapVerts = f.mapVerts := rfl

@[simp] theorem boldPathComplexMap_id {V : Type*} (G : DirHypergraph V) :
    boldPathComplexMap (DirHypergraph.Hom.id G) = PathComplex.Hom.id (boldPathComplex G) := rfl

/-- Composition law for `boldPathComplexMap`. -/
theorem boldPathComplexMap_comp {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) :
    boldPathComplexMap (g.comp f) = (boldPathComplexMap g).comp (boldPathComplexMap f) := rfl

/-- The bold path-complex functor $\mathfrak{B} : \mathcal{DH} \to \mathcal{P}$. -/
def boldPathComplexFunctor : DirHypergraphCat.{u} ⥤ PathComplexCat.{u} where
  obj G := ⟨G.V, boldPathComplex G.hypergraph⟩
  map f := boldPathComplexMap f
  map_id _ := PathComplex.Hom.ext rfl
  map_comp _ _ := PathComplex.Hom.ext rfl

/-- The bold path homology $H_n^{\mathbf{b}}(G; R) = H_n(\mathfrak{B}(G); R)$ of a directed
hypergraph `G` in degree `n` with coefficients in `R`. -/
abbrev boldPathHomology (R : Type*) [CommRing R] {V : Type*} (G : DirHypergraph V) (n : ℕ) :
    Type _ :=
  pathHomology R (boldPathComplex G) n

/-- Induced `R`-linear map $H_n^{\mathbf{b}}(f; R) : H_n^{\mathbf{b}}(G; R) \to
H_n^{\mathbf{b}}(H; R)$ on bold path homology. -/
noncomputable def boldPathHomologyMap (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (f : G.Hom H) (n : ℕ) :
    boldPathHomology R G n →ₗ[R] boldPathHomology R H n :=
  pathHomologyMap R (boldPathComplexMap f) n

@[simp] theorem boldPathHomologyMap_id (R : Type*) [CommRing R] {V : Type*}
    (G : DirHypergraph V) (n : ℕ) :
    boldPathHomologyMap R (DirHypergraph.Hom.id G) n = LinearMap.id := by
  rw [boldPathHomologyMap, boldPathComplexMap_id, pathHomologyMap_id]

/-- Composition law for `boldPathHomologyMap`. -/
theorem boldPathHomologyMap_comp (R : Type*) [CommRing R] {U V W : Type*}
    {F : DirHypergraph U} {G : DirHypergraph V} {H : DirHypergraph W}
    (g : G.Hom H) (f : F.Hom G) (n : ℕ) :
    boldPathHomologyMap R (g.comp f) n =
      (boldPathHomologyMap R g n).comp (boldPathHomologyMap R f n) := by
  rw [boldPathHomologyMap, boldPathComplexMap_comp, pathHomologyMap_comp]
  rfl

/-- Bold path homology functor $H_n^{\mathbf{b}}(-; R) : \mathcal{DH} \to \mathrm{Mod}_R$. -/
noncomputable def boldPathHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    DirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R where
  obj G := ModuleCat.of R (boldPathHomology R G.hypergraph n)
  map f := ModuleCat.ofHom (boldPathHomologyMap R f n)
  map_id G := by
    apply ModuleCat.hom_ext
    exact boldPathHomologyMap_id R G.hypergraph n
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact boldPathHomologyMap_comp R g f n

end Functoriality

/-! ## 4. Coincidence with Digraph Path Homology (``) -/

section SingletonAndDigraph

private lemma const_of_no_adj_diff {V : Type*} {n : ℕ} (q : Fin (n + 1) → V)
    {a b : Fin (n + 1)} (hab : a.1 ≤ b.1)
    (hnodiff : ∀ k : Fin n, a.1 ≤ k.1 → k.1 < b.1 → q k.castSucc = q k.succ) :
    q a = q b := by
  have aux : ∀ d : ℕ, ∀ b' : Fin (n + 1), a.1 + d = b'.1 →
      (∀ k : Fin n, a.1 ≤ k.1 → k.1 < b'.1 → q k.castSucc = q k.succ) → q a = q b' := by
    intro d
    induction d with
    | zero =>
      intro b' hdb' _
      exact congrArg q (Fin.ext (by omega))
    | succ d ih =>
      intro b' hdb' hnd
      let k : Fin n := ⟨a.1 + d, by have := b'.isLt; omega⟩
      have hk_cast : k.castSucc = ⟨a.1 + d, by have := b'.isLt; omega⟩ := rfl
      have hk_succ : k.succ = b' := Fin.ext (by simp [k]; omega)
      have hprev := ih k.castSucc (by simp [hk_cast]) (fun j hj1 hj2 ↦
        hnd j hj1 (by simp only [hk_cast] at hj2; omega))
      exact hprev.trans (hk_succ ▸ hnd k (by simp [k]) (by simp [k]; omega))
  exact aux (b.1 - a.1) b (by omega) hnodiff

/-- When every endpoint set $C \in \mathbf{P}_{01}(G)$ is a subsingleton (as for digraphs), bold
`n`-paths of `G` are precisely those elementary `n`-paths whose consecutive steps are either equal
or single-vertex arrows `({q k.castSucc}, {q k.succ}) ∈ G.arrows`. -/
theorem boldPathComplex_paths_of_subsingleton {V : Type*} (G : DirHypergraph V)
    (hsingle : ∀ C ∈ G.endpointSets, C.Subsingleton) (n : ℕ) :
    (boldPathComplex G).paths n =
      { q | ∀ k : Fin n, q k.castSucc = q k.succ ∨ ({q k.castSucc}, {q k.succ}) ∈ G.arrows } := by
  classical
  ext q
  rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
  constructor
  · rintro (⟨C, hC, hqC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩) k
    · exact Or.inl (hsingle C hC (hqC k.castSucc) (hqC k.succ))
    · by_cases hlt0 : k.1 < (t 0).1
      · have hk1 : q k.castSucc ∈ (edges 0).1 := h0 k.castSucc (by simp; omega)
        have hk2 : q k.succ ∈ (edges 0).1 := h0 k.succ (by simp; omega)
        exact Or.inl (hsingle _ (G.fst_mem_endpointSets (harr 0)) hk1 hk2)
      · by_cases hgtlast : (t (Fin.last r)).1 < k.1
        · have hk1 : q k.castSucc ∈ (edges (Fin.last r)).2 := hlast k.castSucc (by simp; omega)
          have hk2 : q k.succ ∈ (edges (Fin.last r)).2 := hlast k.succ (by simp; omega)
          exact Or.inl (hsingle _ (G.snd_mem_endpointSets (harr _)) hk1 hk2)
        · by_cases hex : ∃ s : Fin (r + 1), (t s).1 = k.1
          · obtain ⟨s, hs⟩ := hex
            have hq1 : q k.castSucc ∈ (edges s).1 := by
              refine Fin.cases (fun hs0 ↦ ?_) (fun s' hs' ↦ ?_) s hs
              · exact h0 k.castSucc (by simp [hs0])
              · have hlt := htmono (Fin.lt_def.mpr (by simp) : s'.castSucc < s'.succ)
                exact (hmid s' k.castSucc (by simp; omega) (by simp [hs'])).2
            have hq2 : q k.succ ∈ (edges s).2 := by
              refine Fin.lastCases (fun hsl ↦ ?_) (fun s' hs' ↦ ?_) s hs
              · exact hlast k.succ (by simp [hsl])
              · have hlt := htmono (Fin.lt_def.mpr (by simp) : s'.castSucc < s'.succ)
                exact (hmid s' k.succ (by simp [hs']) (by simp; omega)).1
            have he1 : (edges s).1 = {q k.castSucc} :=
              (hsingle _ (G.fst_mem_endpointSets (harr s))).eq_singleton_of_mem hq1
            have he2 : (edges s).2 = {q k.succ} :=
              (hsingle _ (G.snd_mem_endpointSets (harr s))).eq_singleton_of_mem hq2
            right
            rw [← he1, ← he2]
            exact harr s
          · have hnot : ∀ s : Fin (r + 1), (t s).1 ≠ k.1 := fun s h ↦ hex ⟨s, h⟩
            let Slt : Finset (Fin (r + 1)) := Finset.univ.filter fun s ↦ (t s).1 < k.1
            have hSlt_ne : Slt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (Nat.le_of_not_lt hlt0) (hnot 0)⟩⟩
            let s₀ : Fin (r + 1) := Slt.max' hSlt_ne
            have hs₀_lt : (t s₀).1 < k.1 := (Finset.mem_filter.mp (Slt.max'_mem hSlt_ne)).2
            have hs₀_ne_last : s₀ ≠ Fin.last r := by
              intro h; rw [h] at hs₀_lt; exact hgtlast hs₀_lt
            obtain ⟨s', hs'⟩ := Fin.exists_castSucc_eq.mpr hs₀_ne_last
            have hs'_lt : (t s'.castSucc).1 < k.1 := hs' ▸ hs₀_lt
            have hk_lt_succ : k.1 < (t s'.succ).1 := by
              by_contra hle
              have hlt' : (t s'.succ).1 < k.1 :=
                lt_of_le_of_ne (Nat.le_of_not_lt hle) (hnot s'.succ)
              have hmem : s'.succ ∈ Slt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
              have hmax := Slt.le_max' s'.succ hmem
              change s'.succ ≤ s₀ at hmax
              rw [← hs'] at hmax
              exact absurd hmax (not_le_of_gt (Fin.lt_def.mpr (by simp) : s'.castSucc < s'.succ))
            have hm1 := (hmid s' k.castSucc (by simp; omega) (by simp; omega)).2
            have hm2 := (hmid s' k.succ (by simp; omega) (by simp; omega)).2
            exact Or.inl (hsingle _ (G.fst_mem_endpointSets (harr s'.succ)) hm1 hm2)
  · intro hq
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ q k.castSucc ≠ q k.succ
    by_cases hSne : S.Nonempty
    · have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
      let r : ℕ := S.card - 1
      have hcard : S.card = r + 1 := (Nat.sub_add_cancel hcard_pos).symm
      let t : Fin (r + 1) → Fin n := S.orderEmbOfFin hcard
      have htmono : StrictMono t := (S.orderEmbOfFin hcard).strictMono
      have hmemS : ∀ s : Fin (r + 1), t s ∈ S := fun s ↦ S.orderEmbOfFin_mem hcard s
      have hrange : Set.range t = (S : Set (Fin n)) := Finset.range_orderEmbOfFin S hcard
      let edges : Fin (r + 1) → Set V × Set V := fun s ↦ ({q (t s).castSucc}, {q (t s).succ})
      refine Or.inr ⟨r, edges, t, htmono, ?_, ?_, ?_, ?_⟩
      · intro s
        have hne : q (t s).castSucc ≠ q (t s).succ := (Finset.mem_filter.mp (hmemS s)).2
        exact (hq (t s)).resolve_left hne
      · intro j hj
        have hEq : q j = q (t 0).castSucc := by
          refine const_of_no_adj_diff q (by simp [hj]) fun k hk1 hk2 ↦ ?_
          by_contra hdiff
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
          obtain ⟨s, hs⟩ := Set.ext_iff.mp hrange k |>.mpr hkS
          have hs0 : (t 0).1 ≤ (t s).1 := (htmono.monotone (Fin.zero_le s))
          rw [hs] at hs0
          simp only [Fin.val_castSucc] at hk2
          omega
        change q j = q (t 0).castSucc
        exact hEq
      · intro s j hj1 hj2
        have hbetween : ∀ k : Fin n,
            ¬ ((t s.castSucc).1 < k.1 ∧ k.1 < (t s.succ).1 ∧ q k.castSucc ≠ q k.succ) := by
          intro k ⟨hk1, hk2, hdiff⟩
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
          obtain ⟨s', hs'⟩ := Set.ext_iff.mp hrange k |>.mpr hkS
          rw [← hs'] at hk1 hk2
          have hlt1 : s.castSucc < s' := htmono.lt_iff_lt.mp (Fin.lt_def.mpr hk1)
          have hlt2 : s' < s.succ := htmono.lt_iff_lt.mp (Fin.lt_def.mpr hk2)
          have h1 : (s.castSucc : ℕ) < s'.1 := Fin.lt_def.mp hlt1
          have h2 : s'.1 < (s.succ : ℕ) := Fin.lt_def.mp hlt2
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          omega
        have heq1 : q (t s.castSucc).succ = q j := by
          refine const_of_no_adj_diff q (by simp [hj1]) fun k hk1 hk2 ↦ ?_
          by_contra hdiff
          exact hbetween k ⟨by simp only [Fin.val_succ] at hk1; omega, by omega, hdiff⟩
        have heq2 : q j = q (t s.succ).castSucc := by
          refine const_of_no_adj_diff q (by simp [hj2]) fun k hk1 hk2 ↦ ?_
          by_contra hdiff
          exact hbetween k ⟨by omega, by simp only [Fin.val_castSucc] at hk2; omega, hdiff⟩
        exact ⟨heq1.symm, heq2⟩
      · intro j hj
        have hEq : q (t (Fin.last r)).succ = q j := by
          refine const_of_no_adj_diff q (by simp [hj]) fun k hk1 hk2 ↦ ?_
          by_contra hdiff
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
          obtain ⟨s, hs⟩ := Set.ext_iff.mp hrange k |>.mpr hkS
          have hle : (t s).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last s)
          rw [hs] at hle
          simp only [Fin.val_succ] at hk1
          omega
        exact hEq.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      obtain ⟨C, hC, hq0⟩ := G.exists_mem_endpointSets (q 0)
      refine Or.inl ⟨C, hC, fun i ↦ ?_⟩
      have hconst : q 0 = q i := by
        refine const_of_no_adj_diff q (Nat.zero_le i.1) fun k _ _ ↦ ?_
        by_contra hdiff
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
        rw [hSne] at hkS
        exact Finset.notMem_empty k hkS
      exact hconst ▸ hq0

/-- For any loopless digraph `D` without isolated vertices, the bold path complex
$\mathfrak{B}(D)$ coincides with the digraph GLMY path complex $\mathfrak{D}(D)$. -/
theorem boldPathComplex_digraphToDirHypergraph {W : Type*} (D : Digraph W)
    (hloop : D.IsLoopless) (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w) :
    boldPathComplex (digraphToDirHypergraph D hloop hcov) = digraphPathComplex D := by
  ext n q
  have hsingle : ∀ C ∈ (digraphToDirHypergraph D hloop hcov).endpointSets, C.Subsingleton := by
    rw [digraphToDirHypergraph_endpointSets]
    rintro C ⟨w, rfl⟩
    exact Set.subsingleton_singleton
  rw [boldPathComplex_paths_of_subsingleton _ hsingle n, mem_digraphPathComplex_iff]
  simp only [Set.mem_ofPred_eq, mem_digraphToDirHypergraph_arrows_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro (heq | ⟨v, w, hadj, hpair⟩)
    · exact Or.inr heq
    · obtain ⟨hv, hw⟩ := Prod.mk.inj hpair
      rw [singleton_eq_singleton_iff] at hv hw
      exact Or.inl (hv ▸ hw ▸ hadj)
  · rintro (hadj | heq)
    · exact Or.inr ⟨q k.castSucc, q k.succ, hadj, rfl⟩
    · exact Or.inl heq

/-- Canonical `R`-linear isomorphism $H_n^{\mathbf{b}}(D; R) \simeq_R H_n(\mathfrak{D}(D); R)$
between bold path homology and regular digraph path homology for any non-isolated loopless
digraph `D`. -/
noncomputable def boldPathHomologyDigraphEquiv (R : Type*) [CommRing R] {W : Type*}
    (D : Digraph W) (hloop : D.IsLoopless)
    (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w) (n : ℕ) :
    boldPathHomology R (digraphToDirHypergraph D hloop hcov) n ≃ₗ[R]
      digraphPathHomology R D n :=
  pathHomologyIso R
    { hom := ⟨_root_.id, fun hp ↦ (boldPathComplex_digraphToDirHypergraph D hloop hcov ▸ hp)⟩
      inv := ⟨_root_.id, fun hp ↦ (boldPathComplex_digraphToDirHypergraph D hloop hcov ▸ hp)⟩
      inv_comp_hom := PathComplex.Hom.ext rfl
      hom_comp_inv := PathComplex.Hom.ext rfl } n

end SingletonAndDigraph

/-! ## 5. Cylinder Inclusion into $\mathfrak{B}(G \mathbin{\square} I_1)$ (``) -/

section CylinderInclusion

private lemma prismPath_mem_bold_of_endpointSet {V : Type*} {G : DirHypergraph V} {m : ℕ}
    (k : Fin (m + 1)) {p : Fin (m + 1) → V} {C : Set V}
    (hC : C ∈ G.endpointSets) (hp : ∀ i : Fin (m + 1), p i ∈ C) :
    IsBoldPath (G.boxProd (lineDirHypergraphOne true)) (prismPath k p) := by
  rw [isBoldPath_iff_stepIndices]
  refine Or.inr ⟨0, fun _ ↦ (C ×ˢ {0}, C ×ˢ {1}), fun _ ↦ k,
    fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _),
    fun _ ↦ mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inr (Or.inr ⟨C, hC, rfl⟩)),
    fun j hj ↦ ?_, fun s ↦ Fin.elim0 s, fun j hj ↦ ?_⟩
  · rw [prismPath_apply_le k p hj]; exact ⟨hp _, rfl⟩
  · have hkj : k.1 < j.1 := by simpa [Fin.last] using hj
    rw [prismPath_apply_gt k p hkj]; exact ⟨hp _, rfl⟩

private lemma prismPath_mem_bold_prefix {V : Type*} {G : DirHypergraph V} {m : ℕ}
    (k : Fin (m + 1)) {p : Fin (m + 1) → V} {r : ℕ} {edges : Fin (r + 1) → Set V × Set V}
    {t : Fin (r + 1) → Fin m} (htmono : StrictMono t) (harr : ∀ s, edges s ∈ G.arrows)
    (h0 : ∀ j : Fin (m + 1), j.1 ≤ (t 0).1 → p j ∈ (edges 0).1)
    (hmid : ∀ (s : Fin r) (j : Fin (m + 1)), (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
      p j ∈ (edges s.castSucc).2 ∧ p j ∈ (edges s.succ).1)
    (hlast : ∀ j : Fin (m + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → p j ∈ (edges (Fin.last r)).2)
    (hk0 : k.1 ≤ (t 0).1) :
    IsBoldPath (G.boxProd (lineDirHypergraphOne true)) (prismPath k p) := by
  rw [isBoldPath_iff_stepIndices]
  let edges' : Fin (r + 2) → Set (V × Fin 2) × Set (V × Fin 2) :=
    Fin.cases ((edges 0).1 ×ˢ {0}, (edges 0).1 ×ˢ {1})
      fun s ↦ ((edges s).1 ×ˢ {1}, (edges s).2 ×ˢ {1})
  let t' : Fin (r + 2) → Fin (m + 1) := Fin.cases k fun s ↦ (t s).succ
  refine Or.inr ⟨r + 1, edges', t', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine Fin.cases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
    · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _)) (fun b' _ ↦ ?_) b hab
      have h0b : (t 0).1 ≤ (t b').1 := htmono.monotone (Fin.zero_le b')
      simp only [Fin.lt_def, t', Fin.cases_zero, Fin.cases_succ, Fin.val_succ]; omega
    · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _)) (fun b' hab ↦ ?_) b hab
      have hlt := htmono (Fin.succ_lt_succ_iff.mp hab)
      simp only [Fin.lt_def, t', Fin.cases_succ, Fin.val_succ] at hlt ⊢; exact Nat.succ_lt_succ hlt
  · refine Fin.cases ?_ (fun s ↦ ?_)
    · exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr
        (Or.inr (Or.inr ⟨(edges 0).1, G.fst_mem_endpointSets (harr 0), rfl⟩))
    · exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr
        (Or.inr (Or.inl ⟨edges s, harr s, rfl⟩))
  · intro j hj
    have hj' : j.1 ≤ k.1 := by simp only [t', Fin.cases_zero] at hj; exact hj
    rw [prismPath_apply_le k p hj']
    exact ⟨h0 _ (le_trans hj' hk0), rfl⟩
  · refine Fin.cases (fun j hj1 hj2 ↦ ?_) (fun s' j hj1 hj2 ↦ ?_)
    · have hj1' : k.1 < j.1 := by
        change (t' (0 : Fin (r + 1)).castSucc).1 + 1 ≤ j.1 at hj1
        have h0eq : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
        rw [h0eq] at hj1
        simp only [t', Fin.cases_zero] at hj1; omega
      have hj2' : j.1 ≤ (t 0).1 + 1 := by
        simp only [t', Fin.cases_succ, Fin.val_succ] at hj2; exact hj2
      rw [prismPath_apply_gt k p hj1']
      have h1eq : (0 : Fin (r + 1)).succ = 1 := Fin.ext (by simp)
      have hmem : p ⟨j.1 - 1, by omega⟩ ∈ (edges 0).1 := h0 _ (by simp; omega)
      change _ ∈ (edges' 0).2 ∧ _ ∈ (edges' (0 : Fin (r + 1)).succ).1
      simp only [edges', Fin.cases_zero, Fin.cases_succ]
      exact ⟨⟨hmem, rfl⟩, ⟨hmem, rfl⟩⟩
    · have hcs : s'.succ.castSucc = s'.castSucc.succ := Fin.ext (by simp)
      have hs1 : (t' s'.succ.castSucc).1 = (t s'.castSucc).1 + 1 := by
        rw [hcs]; simp only [t', Fin.cases_succ, Fin.val_succ]
      have hs2 : (t' s'.succ.succ).1 = (t s'.succ).1 + 1 := by
        simp only [t', Fin.cases_succ, Fin.val_succ]
      rw [hs1] at hj1; rw [hs2] at hj2
      have h0s : (t 0).1 ≤ (t s'.castSucc).1 := htmono.monotone (Fin.zero_le _)
      have hkj : k.1 < j.1 := by omega
      rw [prismPath_apply_gt k p hkj]
      have hm := hmid s' ⟨j.1 - 1, by omega⟩ (by simp; omega) (by simp; omega)
      change _ ∈ (edges' s'.succ.castSucc).2 ∧ _ ∈ (edges' s'.succ.succ).1
      rw [hcs]
      simp only [edges', Fin.cases_succ]
      exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, rfl⟩⟩
  · intro j hj
    have hle : Fin.last (r + 1) = (Fin.last r).succ := Fin.ext (by simp)
    have hlast_val : (t' (Fin.last (r + 1))).1 = (t (Fin.last r)).1 + 1 := by
      rw [hle]; simp only [t', Fin.cases_succ, Fin.val_succ]
    rw [hlast_val] at hj
    have h0l : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
    have hkj : k.1 < j.1 := by omega
    rw [prismPath_apply_gt k p hkj]
    have hl := hlast ⟨j.1 - 1, by omega⟩ (by simp; omega)
    change _ ∈ (edges' (Fin.last (r + 1))).2
    rw [hle]
    simp only [edges', Fin.cases_succ]
    exact ⟨hl, rfl⟩

private lemma prismPath_mem_bold_suffix {V : Type*} {G : DirHypergraph V} {m : ℕ}
    (k : Fin (m + 1)) {p : Fin (m + 1) → V} {r : ℕ} {edges : Fin (r + 1) → Set V × Set V}
    {t : Fin (r + 1) → Fin m} (htmono : StrictMono t) (harr : ∀ s, edges s ∈ G.arrows)
    (h0 : ∀ j : Fin (m + 1), j.1 ≤ (t 0).1 → p j ∈ (edges 0).1)
    (hmid : ∀ (s : Fin r) (j : Fin (m + 1)), (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
      p j ∈ (edges s.castSucc).2 ∧ p j ∈ (edges s.succ).1)
    (hlast : ∀ j : Fin (m + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → p j ∈ (edges (Fin.last r)).2)
    (hkl : (t (Fin.last r)).1 + 1 ≤ k.1) :
    IsBoldPath (G.boxProd (lineDirHypergraphOne true)) (prismPath k p) := by
  rw [isBoldPath_iff_stepIndices]
  let edges' : Fin (r + 2) → Set (V × Fin 2) × Set (V × Fin 2) :=
    Fin.lastCases ((edges (Fin.last r)).2 ×ˢ {0}, (edges (Fin.last r)).2 ×ˢ {1})
      fun s ↦ ((edges s).1 ×ˢ {0}, (edges s).2 ×ˢ {0})
  let t' : Fin (r + 2) → Fin (m + 1) := Fin.lastCases k fun s ↦ (t s).castSucc
  refine Or.inr ⟨r + 1, edges', t', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine Fin.lastCases (fun b hab ↦ ?_) (fun a' b hab ↦ ?_) a b hab
    · refine Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _)) (fun b' hab ↦ ?_) b hab
      exact absurd hab (not_lt_of_ge (Fin.le_last _))
    · refine Fin.lastCases (fun _ ↦ ?_) (fun b' hab ↦ ?_) b hab
      · have hal : (t a').1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last a')
        simp only [Fin.lt_def, t', Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc]
        omega
      · have hlt := htmono (Fin.castSucc_lt_castSucc_iff.mp hab)
        simp only [Fin.lt_def, t', Fin.lastCases_castSucc, Fin.val_castSucc] at hlt ⊢; exact hlt
  · refine Fin.lastCases ?_ (fun s ↦ ?_)
    · simp only [edges', Fin.lastCases_last]
      exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr
        (Or.inr (Or.inr ⟨(edges (Fin.last r)).2, G.snd_mem_endpointSets (harr _), rfl⟩))
    · simp only [edges', Fin.lastCases_castSucc]
      exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inl ⟨edges s, harr s, rfl⟩)
  · intro j hj
    have h0eq : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := Fin.ext (by simp)
    have h0l : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
    have hj' : j.1 ≤ (t 0).1 := by
      rw [h0eq] at hj; simp only [t', Fin.lastCases_castSucc, Fin.val_castSucc] at hj; exact hj
    rw [prismPath_apply_le k p (by omega)]
    change _ ∈ (edges' (0 : Fin (r + 2))).1
    rw [h0eq]; simp only [edges', Fin.lastCases_castSucc]
    exact ⟨h0 _ hj', rfl⟩
  · refine Fin.lastCases (fun j hj1 hj2 ↦ ?_) (fun s' j hj1 hj2 ↦ ?_)
    · have hle : Fin.last (r + 1) = (Fin.last r).succ := Fin.ext (by simp)
      have hj1' : (t (Fin.last r)).1 + 1 ≤ j.1 := by
        simp only [t', Fin.lastCases_castSucc, Fin.val_castSucc] at hj1; exact hj1
      have hj2' : j.1 ≤ k.1 := by
        rw [← hle] at hj2; simp only [t', Fin.lastCases_last] at hj2; exact hj2
      rw [prismPath_apply_le k p hj2']
      have hl := hlast ⟨j.1, by omega⟩ hj1'
      change _ ∈ (edges' (Fin.last r).castSucc).2 ∧ _ ∈ (edges' (Fin.last r).succ).1
      rw [← hle]
      simp only [edges', Fin.lastCases_castSucc, Fin.lastCases_last]
      exact ⟨⟨hl, rfl⟩, ⟨hl, rfl⟩⟩
    · have hcs : s'.castSucc.succ = s'.succ.castSucc := Fin.ext (by simp)
      have hs1 : (t' s'.castSucc.castSucc).1 = (t s'.castSucc).1 := by
        simp only [t', Fin.lastCases_castSucc, Fin.val_castSucc]
      have hs2 : (t' s'.castSucc.succ).1 = (t s'.succ).1 := by
        rw [hcs]; simp only [t', Fin.lastCases_castSucc, Fin.val_castSucc]
      rw [hs1] at hj1; rw [hs2] at hj2
      have hsl : (t s'.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
      rw [prismPath_apply_le k p (by omega)]
      have hm := hmid s' ⟨j.1, by omega⟩ hj1 hj2
      change _ ∈ (edges' s'.castSucc.castSucc).2 ∧ _ ∈ (edges' s'.castSucc.succ).1
      rw [hcs]
      simp only [edges', Fin.lastCases_castSucc]
      exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, rfl⟩⟩
  · intro j hj
    have hkj : k.1 < j.1 := by simp only [t', Fin.lastCases_last] at hj; omega
    rw [prismPath_apply_gt k p hkj]
    have hl := hlast ⟨j.1 - 1, by omega⟩ (by simp; omega)
    change _ ∈ (edges' (Fin.last (r + 1))).2
    simp only [edges', Fin.lastCases_last]
    exact ⟨hl, rfl⟩

private lemma prismPath_mem_bold_mid {V : Type*} {G : DirHypergraph V} {m : ℕ}
    (k : Fin (m + 1)) {p : Fin (m + 1) → V} {r : ℕ} {edges : Fin (r + 1) → Set V × Set V}
    {t : Fin (r + 1) → Fin m} (htmono : StrictMono t) (harr : ∀ s, edges s ∈ G.arrows)
    (h0 : ∀ j : Fin (m + 1), j.1 ≤ (t 0).1 → p j ∈ (edges 0).1)
    (hmid : ∀ (s : Fin r) (j : Fin (m + 1)), (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
      p j ∈ (edges s.castSucc).2 ∧ p j ∈ (edges s.succ).1)
    (hlast : ∀ j : Fin (m + 1), (t (Fin.last r)).1 + 1 ≤ j.1 → p j ∈ (edges (Fin.last r)).2)
    (s₀ : Fin r) (hks1 : (t s₀.castSucc).1 + 1 ≤ k.1) (hks2 : k.1 ≤ (t s₀.succ).1) :
    IsBoldPath (G.boxProd (lineDirHypergraphOne true)) (prismPath k p) := by
  rw [isBoldPath_iff_stepIndices]
  let edges' : Fin (r + 2) → Set (V × Fin 2) × Set (V × Fin 2) := fun i ↦
    if hi : i.1 ≤ s₀.1 then ((edges ⟨i.1, by omega⟩).1 ×ˢ {0}, (edges ⟨i.1, by omega⟩).2 ×ˢ {0})
    else if heq : i.1 = s₀.1 + 1 then
      ((edges s₀.castSucc).2 ×ˢ {0}, (edges s₀.castSucc).2 ×ˢ {1})
    else ((edges ⟨i.1 - 1, by omega⟩).1 ×ˢ {1}, (edges ⟨i.1 - 1, by omega⟩).2 ×ˢ {1})
  let t' : Fin (r + 2) → Fin (m + 1) := fun i ↦
    if hi : i.1 ≤ s₀.1 then (t ⟨i.1, by omega⟩).castSucc
    else if heq : i.1 = s₀.1 + 1 then k
    else (t ⟨i.1 - 1, by omega⟩).succ
  refine Or.inr ⟨r + 1, edges', t', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hab_val : a.1 < b.1 := Fin.lt_def.mp hab
    rw [Fin.lt_def]
    dsimp only [t']
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
    · exact htmono (Fin.lt_def.mpr hab_val)
    · have : (t ⟨a.1, by omega⟩).1 ≤ (t s₀.castSucc).1 :=
        htmono.monotone (Fin.le_def.mpr (by simp [ha1]))
      simp only [Fin.val_castSucc] at this ⊢; omega
    · have hlt := htmono (Fin.lt_def.mpr (by simp; omega) :
        (⟨a.1, by omega⟩ : Fin (r + 1)) < ⟨b.1 - 1, by omega⟩)
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
    · omega
    · omega
    · have hle : (t s₀.succ).1 ≤ (t ⟨b.1 - 1, by omega⟩).1 :=
        htmono.monotone (Fin.le_def.mpr (by simp; omega))
      simp only [Fin.val_succ] at hle ⊢; omega
    · omega
    · omega
    · have hlt := htmono (Fin.lt_def.mpr (by simp; omega) :
        (⟨a.1 - 1, by omega⟩ : Fin (r + 1)) < ⟨b.1 - 1, by omega⟩)
      simp only [Fin.val_succ] at hlt ⊢; exact Nat.succ_lt_succ hlt
  · intro i
    dsimp only [edges']
    split_ifs
    · exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr (Or.inl ⟨edges _, harr _, rfl⟩)
    · exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr
        (Or.inr (Or.inr ⟨(edges s₀.castSucc).2, G.snd_mem_endpointSets (harr _), rfl⟩))
    · exact mem_boxProd_lineDirHypergraphOne_true_arrows_iff.mpr
        (Or.inr (Or.inl ⟨edges _, harr _, rfl⟩))
  · intro j hj
    have h0le : (0 : Fin (r + 2)).1 ≤ s₀.1 := Nat.zero_le _
    have h0s : (t 0).1 ≤ (t s₀.castSucc).1 := htmono.monotone (Fin.zero_le _)
    have hj' : j.1 ≤ (t 0).1 := by
      dsimp only [t'] at hj; rw [dite_eq_left h0le] at hj; exact hj
    rw [prismPath_apply_le k p (by omega)]
    dsimp only [edges']; rw [dite_eq_left h0le]
    exact ⟨h0 _ hj', rfl⟩
  · intro i j hj1 hj2
    have h0s : (t 0).1 ≤ (t s₀.castSucc).1 := htmono.monotone (Fin.zero_le _)
    rcases lt_trichotomy i.1 s₀.1 with hi_lt | hi_eq | hi_gt
    · have hc : i.castSucc.1 ≤ s₀.1 := Nat.le_of_lt hi_lt
      have hs : i.succ.1 ≤ s₀.1 := Nat.succ_le_of_lt hi_lt
      have hj1' : (t ⟨i.1, by omega⟩).1 + 1 ≤ j.1 := by
        dsimp only [t'] at hj1; rw [dite_eq_left hc] at hj1; exact hj1
      have hj2' : j.1 ≤ (t ⟨i.1 + 1, by omega⟩).1 := by
        dsimp only [t'] at hj2; rw [dite_eq_left hs] at hj2; exact hj2
      have hts : (t ⟨i.1 + 1, by omega⟩).1 ≤ (t s₀.castSucc).1 :=
        htmono.monotone
          (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; exact Nat.succ_le_of_lt hi_lt))
      rw [prismPath_apply_le k p (by omega)]
      let i' : Fin r := ⟨i.1, by omega⟩
      have hm := hmid i' ⟨j.1, by omega⟩ hj1' hj2'
      dsimp only [edges']
      rw [dite_eq_left hc, dite_eq_left hs]
      exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, rfl⟩⟩
    · have hc : i.castSucc.1 ≤ s₀.1 := by simp [hi_eq]
      have hs1 : ¬ i.succ.1 ≤ s₀.1 := by simp [hi_eq]
      have hs2 : i.succ.1 = s₀.1 + 1 := by simp [hi_eq]
      have hj1' : (t s₀.castSucc).1 + 1 ≤ j.1 := by
        dsimp only [t'] at hj1; rw [dite_eq_left hc] at hj1
        have hidx : (⟨i.castSucc.1, by omega⟩ : Fin (r + 1)) = s₀.castSucc :=
          Fin.ext (by simp [hi_eq])
        rw [hidx] at hj1; exact hj1
      have hj2' : j.1 ≤ k.1 := by
        dsimp only [t'] at hj2; rw [dite_eq_right hs1, dite_eq_left hs2] at hj2; exact hj2
      rw [prismPath_apply_le k p hj2']
      have hm := (hmid s₀ ⟨j.1, by omega⟩ hj1' (le_trans hj2' hks2)).1
      dsimp only [edges']
      rw [dite_eq_left hc, dite_eq_right hs1, dite_eq_left hs2]
      have hidx : (⟨i.castSucc.1, by omega⟩ : Fin (r + 1)) = s₀.castSucc :=
        Fin.ext (by simp [hi_eq])
      rw [hidx]
      exact ⟨⟨hm, rfl⟩, ⟨hm, rfl⟩⟩
    · by_cases hi_succ : i.1 = s₀.1 + 1
      · have hc1 : ¬ i.castSucc.1 ≤ s₀.1 := by simp [hi_succ]
        have hc2 : i.castSucc.1 = s₀.1 + 1 := by simp [hi_succ]
        have hs1 : ¬ i.succ.1 ≤ s₀.1 := by simp [hi_succ]
        have hs2 : ¬ i.succ.1 = s₀.1 + 1 := by simp [hi_succ]
        have hj1' : k.1 < j.1 := by
          dsimp only [t'] at hj1; rw [dite_eq_right hc1, dite_eq_left hc2] at hj1; omega
        have hj2' : j.1 ≤ (t s₀.succ).1 + 1 := by
          dsimp only [t'] at hj2; rw [dite_eq_right hs1, dite_eq_right hs2] at hj2
          have hsub : (⟨i.succ.1 - 1, by omega⟩ : Fin (r + 1)) = s₀.succ :=
            Fin.ext (by simp [hi_succ])
          rw [hsub] at hj2; exact hj2
        rw [prismPath_apply_gt k p hj1']
        have hm := hmid s₀ ⟨j.1 - 1, by omega⟩ (by simp; omega) (by simp; omega)
        dsimp only [edges']
        rw [dite_eq_right hc1, dite_eq_left hc2, dite_eq_right hs1, dite_eq_right hs2]
        have hsub : (⟨i.succ.1 - 1, by omega⟩ : Fin (r + 1)) = s₀.succ :=
          Fin.ext (by simp [hi_succ])
        rw [hsub]
        exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, rfl⟩⟩
      · have hc1 : ¬ i.castSucc.1 ≤ s₀.1 := by simp; omega
        have hc2 : ¬ i.castSucc.1 = s₀.1 + 1 := by simp; omega
        have hs1 : ¬ i.succ.1 ≤ s₀.1 := by simp; omega
        have hs2 : ¬ i.succ.1 = s₀.1 + 1 := by simp; omega
        have hj1' : (t ⟨i.1 - 1, by omega⟩).1 + 2 ≤ j.1 := by
          dsimp only [t'] at hj1; rw [dite_eq_right hc1, dite_eq_right hc2] at hj1; exact hj1
        have hj2' : j.1 ≤ (t ⟨i.1, by omega⟩).1 + 1 := by
          dsimp only [t'] at hj2; rw [dite_eq_right hs1, dite_eq_right hs2] at hj2; exact hj2
        have hts : (t s₀.succ).1 ≤ (t ⟨i.1 - 1, by omega⟩).1 :=
          htmono.monotone (Fin.le_def.mpr (by simp; omega))
        have hkj : k.1 < j.1 := by omega
        rw [prismPath_apply_gt k p hkj]
        let i' : Fin r := ⟨i.1 - 1, by omega⟩
        have hi1 : i'.castSucc = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
        have hi2 : i'.succ = ⟨i.1, by omega⟩ := Fin.ext (by simp [i']; omega)
        have hm := hmid i' ⟨j.1 - 1, by omega⟩
          (by rw [hi1]; simp; omega) (by rw [hi2]; simp; omega)
        dsimp only [edges']
        rw [dite_eq_right hc1, dite_eq_right hc2, dite_eq_right hs1, dite_eq_right hs2]
        have hidx1 : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (r + 1)) = i'.castSucc :=
          Fin.ext (by simp [i'])
        have hidx2 : (⟨i.succ.1 - 1, by omega⟩ : Fin (r + 1)) = i'.succ :=
          Fin.ext (by simp [i']; omega)
        rw [hidx1, hidx2]
        exact ⟨⟨hm.1, rfl⟩, ⟨hm.2, rfl⟩⟩
  · intro j hj
    have hl1 : ¬ (Fin.last (r + 1)).1 ≤ s₀.1 := by simp
    have hl2 : ¬ (Fin.last (r + 1)).1 = s₀.1 + 1 := by simp; omega
    have hj' : (t (Fin.last r)).1 + 2 ≤ j.1 := by
      dsimp only [t'] at hj; rw [dite_eq_right hl1, dite_eq_right hl2] at hj; exact hj
    have hsl : (t s₀.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
    have hkj : k.1 < j.1 := by omega
    rw [prismPath_apply_gt k p hkj]
    have hl := hlast ⟨j.1 - 1, by omega⟩ (by simp; omega)
    dsimp only [edges']
    rw [dite_eq_right hl1, dite_eq_right hl2]
    exact ⟨hl, rfl⟩

/-- Inclusion of the cylinder path complex $[\mathfrak{B}(G)]^{\uparrow}$ into the bold path
complex $\mathfrak{B}(G \mathbin{\square} I_1)$ on `V × Fin 2` for every directed hypergraph `G`.
-/
theorem cylinder_le_boldPathComplex_boxProd {V : Type*} (G : DirHypergraph V) :
    (boldPathComplex G).cylinder ≤ boldPathComplex (G.boxProd (lineDirHypergraphOne true)) := by
  intro n q hq
  cases n with
  | zero =>
    rw [boldPathComplex_paths_zero]
    exact Set.mem_univ _
  | succ m =>
    rw [PathComplex.mem_cylinder_paths_succ] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
    · exact isBoldPath_comp_of_hom (G.sliceZero true) hp
    · exact isBoldPath_comp_of_hom (G.sliceOne true) hp
    · rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices] at hp
      rcases hp with ⟨C, hC, hpC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩
      · exact prismPath_mem_bold_of_endpointSet k hC hpC
      · by_cases hk0 : k.1 ≤ (t 0).1
        · exact prismPath_mem_bold_prefix k htmono harr h0 hmid hlast hk0
        · by_cases hkl : (t (Fin.last r)).1 + 1 ≤ k.1
          · exact prismPath_mem_bold_suffix k htmono harr h0 hmid hlast hkl
          · let Slt : Finset (Fin (r + 1)) := Finset.univ.filter fun s ↦ (t s).1 < k.1
            have hSlt_ne : Slt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
            let s₀' : Fin (r + 1) := Slt.max' hSlt_ne
            have hs₀'_lt : (t s₀').1 < k.1 := (Finset.mem_filter.mp (Slt.max'_mem hSlt_ne)).2
            have hs₀'_ne_last : s₀' ≠ Fin.last r := by
              intro h; rw [h] at hs₀'_lt; omega
            obtain ⟨s₀, hs₀⟩ := Fin.exists_castSucc_eq.mpr hs₀'_ne_last
            have hks1 : (t s₀.castSucc).1 + 1 ≤ k.1 := by rw [hs₀]; exact Nat.succ_le_of_lt hs₀'_lt
            have hks2 : k.1 ≤ (t s₀.succ).1 := by
              by_contra hlt
              have hmem : s₀.succ ∈ Slt :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩
              have hmax := Slt.le_max' s₀.succ hmem
              change s₀.succ ≤ s₀' at hmax
              rw [← hs₀] at hmax
              exact absurd hmax (not_le_of_gt (Fin.lt_def.mpr (by simp) : s₀.castSucc < s₀.succ))
            exact prismPath_mem_bold_mid k htmono harr h0 hmid hlast s₀ hks1 hks2

/-- Canonical inclusion morphism
$\lambda : [\mathfrak{B}(G)]^{\uparrow} \to \mathfrak{B}(G \mathbin{\square} I_1)$ of path
complexes. -/
def cylinderToBoldBoxProd {V : Type*} (G : DirHypergraph V) :
    (boldPathComplex G).cylinder.Hom (boldPathComplex (G.boxProd (lineDirHypergraphOne true))) :=
  PathComplex.Hom.ofLe (cylinder_le_boldPathComplex_boxProd G)

@[simp] theorem cylinderToBoldBoxProd_mapVerts {V : Type*} (G : DirHypergraph V) :
    (cylinderToBoldBoxProd G).mapVerts = _root_.id := rfl

/-- Restricting `cylinderToBoldBoxProd G` to the bottom cylinder face yields
`boldPathComplexMap (G.sliceZero true)`. -/
theorem cylinderToBoldBoxProd_comp_inlCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToBoldBoxProd G).comp (boldPathComplex G).inlCylinder =
      boldPathComplexMap (G.sliceZero true) :=
  PathComplex.Hom.ext rfl

/-- Restricting `cylinderToBoldBoxProd G` to the top cylinder face yields
`boldPathComplexMap (G.sliceOne true)`. -/
theorem cylinderToBoldBoxProd_comp_inrCylinder {V : Type*} (G : DirHypergraph V) :
    (cylinderToBoldBoxProd G).comp (boldPathComplex G).inrCylinder =
      boldPathComplexMap (G.sliceOne true) :=
  PathComplex.Hom.ext rfl

end CylinderInclusion

/-! ## 6. Homotopy Invariance of Bold Path Homology (``) -/

section HomotopyInvariance

private theorem boldPathComplexMap_cylinderHomotopic_of_true {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (F : (G.boxProd (lineDirHypergraphOne true)).Hom H)
    (hf₀ : F.comp (G.sliceZero true) = f₀) (hf₁ : F.comp (G.sliceOne true) = f₁) :
    PathComplex.CylinderHomotopic (boldPathComplexMap f₀) (boldPathComplexMap f₁) := by
  refine ⟨(boldPathComplexMap F).comp (cylinderToBoldBoxProd G), ?_, ?_⟩
  · rw [PathComplex.Hom.comp_assoc, cylinderToBoldBoxProd_comp_inlCylinder,
      ← boldPathComplexMap_comp, hf₀]
  · rw [PathComplex.Hom.comp_assoc, cylinderToBoldBoxProd_comp_inrCylinder,
      ← boldPathComplexMap_comp, hf₁]

/-- Every one-step homotopy of directed hypergraph morphisms induces a cylinder homotopy of their
bold path-complex morphisms (up to direction symmetry). -/
theorem boldPathComplexMap_homotopic_of_oneStepHomotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (h : OneStepHomotopic f₀ f₁) :
    PathComplex.Homotopic (boldPathComplexMap f₀) (boldPathComplexMap f₁) := by
  rcases h with ⟨dir, F, hf₀, hf₁⟩
  cases dir
  · let F' : (G.boxProd (lineDirHypergraphOne true)).Hom H :=
      F.comp (DirHypergraph.Hom.boxProdMap (DirHypergraph.Hom.id G) (swapLineOneHom false))
    exact (boldPathComplexMap_cylinderHomotopic_of_true (f₀ := f₁) (f₁ := f₀) F'
      (by rw [← hf₁]; ext v; simp [F']) (by rw [← hf₀]; ext v; simp [F'])).homotopic.symm
  · exact (boldPathComplexMap_cylinderHomotopic_of_true F hf₀ hf₁).homotopic

/-- Homotopic morphisms of directed hypergraphs induce homotopic morphisms of bold path complexes.
-/
theorem boldPathComplexMap_homotopic {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H} (h : Homotopic f g) :
    PathComplex.Homotopic (boldPathComplexMap f) (boldPathComplexMap g) := by
  rw [homotopic_iff_eqvGen_oneStepHomotopic] at h
  induction h with
  | rel _ _ hstep => exact boldPathComplexMap_homotopic_of_oneStepHomotopic hstep
  | refl _ => exact PathComplex.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One-step homotopic morphisms of directed hypergraphs induce identical linear maps on bold path
homology. -/
theorem boldPathHomologyMap_eq_of_oneStepHomotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f₀ f₁ : G.Hom H}
    (h : OneStepHomotopic f₀ f₁) (n : ℕ) :
    boldPathHomologyMap R f₀ n = boldPathHomologyMap R f₁ n :=
  pathHomologyMap_eq_of_homotopic R (boldPathComplexMap_homotopic_of_oneStepHomotopic h) n

/-- Homotopic morphisms of directed hypergraphs induce identical linear maps on bold path homology
$H_n^{\mathbf{b}}(-; R)$ in every degree `n` and over every commutative ring `R`. -/
theorem boldPathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} {f g : G.Hom H}
    (h : Homotopic f g) (n : ℕ) :
    boldPathHomologyMap R f n = boldPathHomologyMap R g n :=
  pathHomologyMap_eq_of_homotopic R (boldPathComplexMap_homotopic h) n

/-- Homotopy-equivalent directed hypergraphs have isomorphic bold path homology groups
$H_n^{\mathbf{b}}(G; R) \simeq_R H_n^{\mathbf{b}}(H; R)$ in all degrees `n`. -/
noncomputable def boldPathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W} (h : HomotopyEquiv G H) (n : ℕ) :
    boldPathHomology R G n ≃ₗ[R] boldPathHomology R H n := by
  classical
  let f := h.choose
  let g := h.choose_spec.choose
  have hfg := boldPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.1 n
  have hgf := boldPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.2 n
  rw [boldPathHomologyMap_comp, boldPathHomologyMap_id] at hfg hgf
  exact LinearEquiv.ofLinearMap (boldPathHomologyMap R f n) (boldPathHomologyMap R g n) hfg hgf

/-- Bold path homology descends to a well-defined functor
${h}\mathcal{DH} \to \mathrm{Mod}_R$ on the homotopy category of directed hypergraphs. -/
noncomputable def homotopyBoldHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    HomotopyDirHypergraphCat.{u} ⥤ ModuleCat.{max u v} R :=
  CategoryTheory.Quotient.lift dirHypergraphHomRel.{u} (boldPathHomologyFunctor.{u, v} R n)
    (fun _ _ _ _ hfg ↦ ModuleCat.hom_ext (boldPathHomologyMap_eq_of_homotopic R hfg n))

/-- The descended functor `homotopyBoldHomologyFunctor` factors `boldPathHomologyFunctor`
through `homotopyQuotientFunctor`. -/
theorem homotopyQuotientFunctor_comp_homotopyBoldHomologyFunctor
    (R : Type v) [CommRing R] (n : ℕ) :
    homotopyQuotientFunctor.{u} ⋙ homotopyBoldHomologyFunctor.{u, v} R n =
      boldPathHomologyFunctor.{u, v} R n :=
  CategoryTheory.Quotient.lift_spec dirHypergraphHomRel.{u}
    (boldPathHomologyFunctor.{u, v} R n) _

/-! ### Non-vacuity instantiation on multi-vertex directed hypergraphs `G₀` and `H₀` -/

/-- Concrete bold path homology isomorphism $H_n^{\mathbf{b}}(G_0; R) \simeq_R
H_n^{\mathbf{b}}(H_0; R)$ between the homotopy-equivalent, non-isomorphic multi-vertex directed
hypergraphs `G₀` and `H₀`. -/
noncomputable def boldPathHomologyIso_G₀_H₀ (R : Type*) [CommRing R] (n : ℕ) :
    boldPathHomology R G₀ n ≃ₗ[R] boldPathHomology R H₀ n :=
  boldPathHomologyIso_of_homotopyEquiv R homotopyEquiv_G₀_H₀ n

/-- Both $H_0^{\mathbf{b}}(G_0; \mathbb{R})$ and $H_0^{\mathbf{b}}(H_0; \mathbb{R})$ are
1-dimensional real vector spaces, confirming non-triviality of bold path homology on multi-vertex
directed hypergraphs. -/
theorem finrank_boldPathHomology_G₀_and_H₀_zero :
    Module.finrank ℝ (boldPathHomology ℝ G₀ 0) = 1 ∧
    Module.finrank ℝ (boldPathHomology ℝ H₀ 0) = 1 := by
  have h01 : ![0, 1] ∈ (boldPathComplex G₀).paths 1 := by
    rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
    refine Or.inl ⟨{0, 1}, Or.inl ⟨{2, 3}, Or.inl rfl⟩, fun i ↦ by fin_cases i <;> simp⟩
  have h02 : ![0, 2] ∈ (boldPathComplex G₀).paths 1 := by
    rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
    refine Or.inr ⟨0, fun _ ↦ ({0, 1}, {2, 3}), fun _ ↦ 0,
      fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
      fun _ ↦ Or.inl rfl,
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢,
      fun s ↦ Fin.elim0 s,
      fun j hj ↦ by fin_cases j <;> simp at hj ⊢⟩
  have h23 : ![2, 3] ∈ (boldPathComplex G₀).paths 1 := by
    rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
    refine Or.inl ⟨{2, 3}, Or.inl ⟨{0, 1}, Or.inr rfl⟩, fun i ↦ by fin_cases i <;> simp⟩
  have hG₀_one : Module.finrank ℝ (boldPathHomology ℝ G₀ 0) = 1 := by
    refine finrank_pathHomology_zero_eq_one_of_connected
      (boldPathComplex G₀) (boldPathComplex_paths_zero G₀) ?_
    let rel := Relation.SymmGen
      fun a b : Fin 4 ↦ a ≠ b ∧ ![a, b] ∈ (boldPathComplex G₀).paths 1
    have h01' : Relation.ReflTransGen rel 0 1 := .single (.inl ⟨by decide, h01⟩)
    have h10' : Relation.ReflTransGen rel 1 0 := .single (.inr ⟨by decide, h01⟩)
    have h02' : Relation.ReflTransGen rel 0 2 := .single (.inl ⟨by decide, h02⟩)
    have h20' : Relation.ReflTransGen rel 2 0 := .single (.inr ⟨by decide, h02⟩)
    have h23' : Relation.ReflTransGen rel 2 3 := .single (.inl ⟨by decide, h23⟩)
    have h32' : Relation.ReflTransGen rel 3 2 := .single (.inr ⟨by decide, h23⟩)
    have hfrom0 : ∀ v : Fin 4, Relation.ReflTransGen rel 0 v := by
      intro v; fin_cases v
      · exact .refl
      · exact h01'
      · exact h02'
      · exact h02'.trans h23'
    have hto0 : ∀ u : Fin 4, Relation.ReflTransGen rel u 0 := by
      intro u; fin_cases u
      · exact .refl
      · exact h10'
      · exact h20'
      · exact h32'.trans h20'
    intro u v
    exact (hto0 u).trans (hfrom0 v)
  exact ⟨hG₀_one, (boldPathHomologyIso_G₀_H₀ ℝ 0).symm.finrank_eq.trans hG₀_one⟩

end HomotopyInvariance

end Papers.arxiv_2109_09842
