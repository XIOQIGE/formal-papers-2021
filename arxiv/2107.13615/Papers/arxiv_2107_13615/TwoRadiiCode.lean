module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2107_13615.LatticePTMC

/-!
# Two-Radii Construction $S \subset \mathbb{Z}^n$ for Theorems `t3` and `t4`

Definition of the $(1, n - 2)$-PTMC$[Q_{n-1}^2, Q_0^2; 2, 2]$ code `twoRadiiS n` in $\Lambda_n$
($n \ge 3$), component isomorphisms (`hypercubeIsoTwoRadiiH0`, `hypercubeZeroIsoTwoRadiiH1`),
piecewise distance-$3$ separation, and proof of `IsTwoRadiiPTMC` from Subsection 2 (`Theorems t3`,
`t4`) of Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`, `dm051022.tex`) in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.twoRadiiH0`, `Papers.arxiv_2107_13615.twoRadiiH1`,
  `Papers.arxiv_2107_13615.twoRadiiS`
- `Papers.arxiv_2107_13615.hypercubeIsoTwoRadiiH0`,
  `Papers.arxiv_2107_13615.hypercubeZeroIsoTwoRadiiH1`,
  `Papers.arxiv_2107_13615.twoRadiiS_isTwoRadiiPTMC`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section TwoRadiiCodeSection

/-- Prototype $Q_{n-1}^2 \cong \{1, 2\}^{n-1} \times \{1\} \subseteq \mathbb{Z}^n$ for the
$(n - 1)$-cube components of `twoRadiiS n`. -/
def twoRadiiH0 (n : ℕ) : Set (Fin n → ℤ) :=
  { v | (∀ i : Fin n, i.1 < n - 1 → v i = 1 ∨ v i = 2) ∧ (∀ i : Fin n, i.1 = n - 1 → v i = 1) }

/-- Prototype $Q_0^2 = \{0\} \subseteq \mathbb{Z}^n$ for the singleton components of
`twoRadiiS n`. -/
def twoRadiiH1 (n : ℕ) : Set (Fin n → ℤ) := {0}

lemma twoRadiiH1_def (n : ℕ) : twoRadiiH1 n = {0} := rfl

/-- Parity offset `1` or `2` in the last coordinate of a Type 0 component. -/
def twoRadiiLastParity {n : ℕ} (a : Fin (n - 1) → ℤ) : ℤ :=
  if (∑ j : Fin (n - 1), a j) % 2 = 0 then 1 else 2

lemma twoRadiiLastParity_def {n : ℕ} (a : Fin (n - 1) → ℤ) :
    twoRadiiLastParity a = if (∑ j : Fin (n - 1), a j) % 2 = 0 then 1 else 2 := rfl

/-- Singleton Type 1 vertex $(3a, 3k)$ in $\mathbb{Z}^n$. -/
def twoRadiiType1Vert (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) : Fin n → ℤ :=
  fun i ↦ if h : i.1 < n - 1 then 3 * a ⟨i.1, h⟩ else 3 * k

/-- Translation vector for the `(a, k)`-th Type 0 component. -/
def twoRadiiType0Shift (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) : Fin n → ℤ :=
  fun i ↦ if h : i.1 < n - 1 then 3 * a ⟨i.1, h⟩ else 3 * k + twoRadiiLastParity a - 1

/-- Vertex set of the `(a, k)`-th Type 0 component. -/
def twoRadiiType0Set (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) : Set (Fin n → ℤ) :=
  (· + twoRadiiType0Shift n a k) '' twoRadiiH0 n

/-- Index type for connected components of `twoRadiiS n`. -/
abbrev twoRadiiIdx (n : ℕ) := (Fin (n - 1) → ℤ) × ℤ ⊕ (Fin (n - 1) → ℤ) × ℤ

/-- Vertex set of the `idx`-th piece of `twoRadiiS n`. -/
def twoRadiiPieceVerts (n : ℕ) : twoRadiiIdx n → Set (Fin n → ℤ)
  | .inl (a, k) => twoRadiiType0Set n a k
  | .inr (a, k) => {twoRadiiType1Vert n a k}

@[simp] lemma twoRadiiPieceVerts_inl (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) :
    twoRadiiPieceVerts n (.inl (a, k)) = twoRadiiType0Set n a k := rfl

@[simp] lemma twoRadiiPieceVerts_inr (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) :
    twoRadiiPieceVerts n (.inr (a, k)) = {twoRadiiType1Vert n a k} := rfl

/-- Two-radii code $S \subseteq \mathbb{Z}^n$ formed by alternating parity-shifted $(n - 1)$-cubes
and $3\mathbb{Z}^n$ singletons. -/
def twoRadiiS (n : ℕ) : Set (Fin n → ℤ) :=
  (⋃ p : (Fin (n - 1) → ℤ) × ℤ,
    (· + fun i : Fin n ↦ if h : i.1 < n - 1 then 3 * p.1 ⟨i.1, h⟩ else
      3 * p.2 + (if (∑ j : Fin (n - 1), p.1 j) % 2 = 0 then 1 else 2) - 1) '' twoRadiiH0 n) ∪
  (⋃ p : (Fin (n - 1) → ℤ) × ℤ,
    {fun i : Fin n ↦ if h : i.1 < n - 1 then 3 * p.1 ⟨i.1, h⟩ else 3 * p.2})

/-- `twoRadiiS n` decomposes as the union of `twoRadiiPieceVerts n idx`. -/
lemma twoRadiiS_eq_iUnion (n : ℕ) :
    twoRadiiS n = ⋃ idx : twoRadiiIdx n, twoRadiiPieceVerts n idx := by
  ext v
  simp only [twoRadiiS, twoRadiiPieceVerts, twoRadiiType0Set, Set.mem_union,
    Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Sum.exists, Prod.exists]
  constructor
  · rintro (⟨a, k, x, hx, hEq⟩ | ⟨a, k, hEq⟩)
    · exact Or.inl ⟨a, k, x, hx, hEq⟩
    · exact Or.inr ⟨a, k, hEq⟩
  · rintro (⟨a, k, x, hx, hEq⟩ | ⟨a, k, hEq⟩)
    · exact Or.inl ⟨a, k, x, hx, hEq⟩
    · exact Or.inr ⟨a, k, hEq⟩

/-- Coordinate lower bound of the `(a, k)`-th Type 0 box. -/
def twoRadiiBoxLo (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) (i : Fin n) : ℤ :=
  if h : i.1 < n - 1 then 3 * a ⟨i.1, h⟩ + 1 else 3 * k + twoRadiiLastParity a

/-- Coordinate upper bound of the `(a, k)`-th Type 0 box. -/
def twoRadiiBoxHi (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) (i : Fin n) : ℤ :=
  if h : i.1 < n - 1 then 3 * a ⟨i.1, h⟩ + 2 else 3 * k + twoRadiiLastParity a

private lemma twoRadiiBoxLo_le_hi (n : ℕ) (a : Fin (n - 1) → ℤ) (k : ℤ) (i : Fin n) :
    twoRadiiBoxLo n a k i ≤ twoRadiiBoxHi n a k i := by
  dsimp only [twoRadiiBoxLo, twoRadiiBoxHi]; split_ifs <;> omega

lemma twoRadiiBoxLo_lt {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : i.1 < n - 1) : twoRadiiBoxLo n a k i = 3 * a ⟨i.1, h⟩ + 1 := by
  dsimp only [twoRadiiBoxLo]; split_ifs; rfl

lemma twoRadiiBoxLo_last {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : ¬ i.1 < n - 1) : twoRadiiBoxLo n a k i = 3 * k + twoRadiiLastParity a := by
  dsimp only [twoRadiiBoxLo]; split_ifs; rfl

lemma twoRadiiBoxHi_lt {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : i.1 < n - 1) : twoRadiiBoxHi n a k i = 3 * a ⟨i.1, h⟩ + 2 := by
  dsimp only [twoRadiiBoxHi]; split_ifs; rfl

lemma twoRadiiBoxHi_last {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : ¬ i.1 < n - 1) : twoRadiiBoxHi n a k i = 3 * k + twoRadiiLastParity a := by
  dsimp only [twoRadiiBoxHi]; split_ifs; rfl

lemma twoRadiiType1Vert_lt {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : i.1 < n - 1) : twoRadiiType1Vert n a k i = 3 * a ⟨i.1, h⟩ := by
  dsimp only [twoRadiiType1Vert]; split_ifs; rfl

lemma twoRadiiType1Vert_last {n : ℕ} {a : Fin (n - 1) → ℤ} {k : ℤ} {i : Fin n}
    (h : ¬ i.1 < n - 1) : twoRadiiType1Vert n a k i = 3 * k := by
  dsimp only [twoRadiiType1Vert]; split_ifs; rfl

/-- Box membership characterization for `twoRadiiType0Set`. -/
lemma mem_twoRadiiType0Set_iff {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → ℤ) (k : ℤ)
    (v : Fin n → ℤ) : v ∈ twoRadiiType0Set n a k ↔
      ∀ i : Fin n, twoRadiiBoxLo n a k i ≤ v i ∧ v i ≤ twoRadiiBoxHi n a k i := by
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩ i
    simp only [Pi.add_apply]
    dsimp only [twoRadiiBoxLo, twoRadiiBoxHi, twoRadiiType0Shift]; split_ifs with hi
    · have := hx1 i hi; omega
    · have := hx2 i (by have := i.isLt; omega); omega
  · intro hv; refine ⟨v - twoRadiiType0Shift n a k, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
      sub_add_cancel v _⟩
    · have hvi := hv i; simp only [Pi.sub_apply]
      dsimp only [twoRadiiBoxLo, twoRadiiBoxHi, twoRadiiType0Shift] at hvi ⊢
      split_ifs at hvi ⊢; omega
    · have hvi := hv i; have hnot : ¬ i.1 < n - 1 := by omega
      simp only [Pi.sub_apply]
      dsimp only [twoRadiiBoxLo, twoRadiiBoxHi, twoRadiiType0Shift] at hvi ⊢
      split_ifs at hvi ⊢; omega

/-- `twoRadiiH0 n` is finite for every `n`. -/
lemma twoRadiiH0_finite (n : ℕ) : (twoRadiiH0 n).Finite :=
  ((Set.Finite.pi' fun _ ↦ (Finset.Icc (1 : ℤ) 2).finite_toSet).subset fun v hv i ↦ by
    by_cases hi : i.1 < n - 1
    · rcases hv.1 i hi with h1 | h2
      · simp [h1]
      · simp [h2]
    · have := i.isLt; simp [hv.2 i (by omega)])

/-- Any translate of `twoRadiiH0 n` is nontrivial when `2 ≤ n`. -/
lemma twoRadiiH0_nontriv {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℤ) :
    ((· + z) '' twoRadiiH0 n).Nontrivial := by
  let x₁ : Fin n → ℤ := fun _ ↦ 1
  let x₂ : Fin n → ℤ := Function.update x₁ ⟨0, by omega⟩ 2
  refine ⟨x₁ + z, ⟨x₁, ⟨fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl⟩,
    x₂ + z, ⟨x₂, ⟨fun r _ ↦ by by_cases h0 : r = ⟨0, by omega⟩ <;> simp [x₂, x₁, h0],
      fun r hr ↦ by
        have hne0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [x₂, x₁, hne0]⟩, rfl⟩, fun hEq ↦ ?_⟩
  have := congr_fun (add_right_cancel hEq) ⟨0, by omega⟩; simp [x₁, x₂] at this

/-- For `2 ≤ n`, no translate of `twoRadiiH0 n` can equal a singleton. -/
lemma twoRadiiType0_ne_type1 {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℤ) (k : ℤ)
    (v z : Fin n → ℤ) : twoRadiiType0Set n a k ≠ ({v} : Set (Fin n → ℤ)) ∧
      ({v} : Set (Fin n → ℤ)) ≠ (· + z) '' twoRadiiH0 n :=
  ⟨fun hEq ↦ by
    have hsub : (twoRadiiType0Set n a k).Subsingleton := hEq ▸ Set.subsingleton_singleton
    exact (twoRadiiH0_nontriv hn (twoRadiiType0Shift n a k)).not_subsingleton hsub,
   fun hEq ↦ by
    have hsub : ((· + z) '' twoRadiiH0 n).Subsingleton :=
      hEq.symm ▸ Set.subsingleton_singleton
    exact (twoRadiiH0_nontriv hn z).not_subsingleton hsub⟩

/-- Isomorphism $Q_{n-1} \simeq_g [H_0]_{\Lambda_n}$ for $n \ge 1$. -/
theorem hypercubeIsoTwoRadiiH0 {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (SimpleGraph.hypercubeGraph (n - 1) ≃g
      (SimpleGraph.intLatticeGraph n).induce (twoRadiiH0 n)) := by
  let f : (Fin (n - 1) → Bool) → twoRadiiH0 n := fun x ↦
    ⟨fun i ↦ if h : i.1 < n - 1 then (if x ⟨i.1, h⟩ then 2 else 1) else 1,
      fun i hi ↦ by
        dsimp only; by_cases hx : x ⟨i.1, hi⟩ = true <;> simp [hi, hx],
      fun i hi ↦ by
        have hnot : ¬ i.1 < n - 1 := by omega
        dsimp only; simp [hnot]⟩
  have hf_lt : ∀ (x : Fin (n - 1) → Bool) (i : Fin n) (h : i.1 < n - 1),
      (f x).1 i = if x ⟨i.1, h⟩ then 2 else 1 := fun x i h ↦ by
    dsimp only [f]; simp [h]
  have hf_last : ∀ (x : Fin (n - 1) → Bool) (i : Fin n),
      ¬ i.1 < n - 1 → (f x).1 i = 1 := fun x i h ↦ by
    dsimp only [f]; simp [h]
  refine ⟨{
    toFun := f
    invFun := fun ⟨v, _⟩ j ↦ decide (v ⟨j.1, by omega⟩ = 2)
    left_inv := fun x ↦ funext fun j ↦ by
      dsimp only; rw [hf_lt x ⟨j.1, by omega⟩ j.isLt]
      have hj : (⟨(⟨j.1, by omega⟩ : Fin n).1, j.isLt⟩ : Fin (n - 1)) = j := Fin.ext rfl
      rw [hj]; cases x j <;> simp
    right_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only [f]; split_ifs with hi hdec
      · rcases v.2.1 i hi with h1 | h2
        · exfalso; have hd : decide (v.1 ⟨i.1, by omega⟩ = 2) = true := hdec
          rw [decide_eq_true_eq] at hd
          have h1' : v.1 ⟨i.1, by omega⟩ = 1 := h1
          omega
        · exact h2.symm
      · rcases v.2.1 i hi with h1 | h2
        · exact h1.symm
        · exfalso; refine hdec ?_
          rw [decide_eq_true_eq]; exact h2
      · exact (v.2.2 i (by have := i.isLt; omega)).symm
    map_rel_iff' := by
      intro x y
      rw [SimpleGraph.induce_adj, SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord,
        SimpleGraph.hypercubeGraph_adj]
      simp only [Equiv.coe_fn_mk]
      constructor
      · rintro ⟨i, heq, habs⟩
        have hi : i.1 < n - 1 := by
          by_contra hni
          rw [hf_last x i hni, hf_last y i hni] at habs; simp at habs
        refine ⟨⟨i.1, hi⟩, ?_, fun j hj ↦ ?_⟩
        · rw [hf_lt x i hi, hf_lt y i hi] at habs
          intro hEq; simp [hEq] at habs
        · have hjEq := heq ⟨j.1, by omega⟩ fun h ↦
            hj (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          rw [hf_lt x ⟨j.1, by omega⟩ j.isLt, hf_lt y ⟨j.1, by omega⟩ j.isLt] at hjEq
          have hjj : (⟨(⟨j.1, by omega⟩ : Fin n).1, j.isLt⟩ : Fin (n - 1)) = j := Fin.ext rfl
          rw [hjj] at hjEq; cases hxj : x j <;> cases hyj : y j <;>
            simp [hxj, hyj] at hjEq ⊢
      · rintro ⟨j, hne, heq⟩
        refine ⟨⟨j.1, by omega⟩, fun i hi ↦ ?_, ?_⟩
        · by_cases hil : i.1 < n - 1
          · rw [hf_lt x i hil, hf_lt y i hil]
            exact congrArg (if · then (2 : ℤ) else 1)
              (heq ⟨i.1, hil⟩ fun h ↦ hi (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h)))
          · rw [hf_last x i hil, hf_last y i hil]
        · rw [hf_lt x ⟨j.1, by omega⟩ j.isLt, hf_lt y ⟨j.1, by omega⟩ j.isLt]
          have hjj : (⟨(⟨j.1, by omega⟩ : Fin n).1, j.isLt⟩ : Fin (n - 1)) = j := Fin.ext rfl
          rw [hjj]; cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hne ⊢ }⟩

/-- Isomorphism $Q_0 \simeq_g [H_1]_{\Lambda_n}$. -/
theorem hypercubeZeroIsoTwoRadiiH1 (n : ℕ) :
    Nonempty (SimpleGraph.hypercubeGraph 0 ≃g
      (SimpleGraph.intLatticeGraph n).induce (twoRadiiH1 n)) :=
  ⟨{ toFun := fun _ ↦ ⟨0, rfl⟩
     invFun := fun _ i ↦ Fin.elim0 i
     left_inv := fun x ↦ funext fun i ↦ Fin.elim0 i
     right_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm
     map_rel_iff' := by simp [SimpleGraph.hypercubeGraph_adj] }⟩

/-- Each piece `twoRadiiPieceVerts n idx` induces a connected subgraph of $\Lambda_n$. -/
lemma twoRadiiPieceVerts_connected {n : ℕ} (hn : 1 ≤ n) (idx : twoRadiiIdx n) :
    ((SimpleGraph.intLatticeGraph n).induce (twoRadiiPieceVerts n idx)).Connected := by
  rcases idx with ⟨a, k⟩ | ⟨a, k⟩
  · dsimp only [twoRadiiPieceVerts]; obtain ⟨e⟩ := hypercubeIsoTwoRadiiH0 hn
    have htr : (SimpleGraph.intLatticeGraph n).induce (twoRadiiH0 n) ≃g
        (SimpleGraph.intLatticeGraph n).induce (twoRadiiType0Set n a k) :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v + twoRadiiType0Shift n a k, ⟨v, hv, rfl⟩⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v - twoRadiiType0Shift n a k, by
          obtain ⟨w, hw, rfl⟩ := hv; simpa using hw⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (sub_add_cancel _ _)
        map_rel_iff' := by
          rintro ⟨u, _⟩ ⟨v, _⟩
          rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj,
            SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
            SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]
          exact Iff.of_eq (congrArg (· = 1) (Combinatorics.Grid.intL1Dist_add_right u v _)) }
    exact htr.connected_iff.mp (e.connected_iff.mp (SimpleGraph.connected_hypercubeGraph _))
  · dsimp only [twoRadiiPieceVerts]; exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _⟩

/-- Every piece `twoRadiiPieceVerts n idx` is nonempty. -/
lemma twoRadiiPieceVerts_nonempty (n : ℕ) (idx : twoRadiiIdx n) :
    (twoRadiiPieceVerts n idx).Nonempty := by
  rcases idx with ⟨a, k⟩ | ⟨a, k⟩
  · exact ⟨(fun _ ↦ 1) + twoRadiiType0Shift n a k,
      ⟨fun _ ↦ 1, ⟨fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, rfl⟩⟩
  · exact ⟨twoRadiiType1Vert n a k, rfl⟩

/-- Distinct pieces of `twoRadiiS n` have $\ell_1$-distance at least `3` when `3 ≤ n`. -/
lemma twoRadiiPieceVerts_dist_ge_three {n : ℕ} (hn : 3 ≤ n)
    ⦃idx₁ idx₂ : twoRadiiIdx n⦄ (hne : idx₁ ≠ idx₂) (u : Fin n → ℤ)
    (hu : u ∈ twoRadiiPieceVerts n idx₁) (v : Fin n → ℤ) (hv : v ∈ twoRadiiPieceVerts n idx₂) :
    3 ≤ Combinatorics.Grid.intL1Dist u v := by
  have h01 : ∀ {a₁ a₂ k₁ k₂ x y}, x ∈ twoRadiiType0Set n a₁ k₁ →
      y ∈ ({twoRadiiType1Vert n a₂ k₂} : Set (Fin n → ℤ)) →
      3 ≤ Combinatorics.Grid.intL1Dist x y := by
    intro a₁ a₂ k₁ k₂ x y hx hy; rw [Set.mem_singleton_iff] at hy; subst hy
    rw [mem_twoRadiiType0Set_iff (by omega)] at hx
    have hcoord : ∀ i : Fin n, 1 ≤ (x i - twoRadiiType1Vert n a₂ k₂ i).natAbs := fun i ↦ by
      have := hx i; dsimp only [twoRadiiBoxLo, twoRadiiBoxHi, twoRadiiType1Vert,
        twoRadiiLastParity] at *; split_ifs at * <;> omega
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
    calc 3 ≤ n := hn
      _ = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (x i - twoRadiiType1Vert n a₂ k₂ i).natAbs :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
  rcases idx₁ with ⟨a₁, k₁⟩ | ⟨a₁, k₁⟩ <;> rcases idx₂ with ⟨a₂, k₂⟩ | ⟨a₂, k₂⟩
  · dsimp only [twoRadiiPieceVerts] at hu hv
    have hne' : (a₁, k₁) ≠ (a₂, k₂) := fun h ↦ hne (congrArg Sum.inl h)
    rw [mem_twoRadiiType0Set_iff (by omega)] at hu hv
    by_cases ha : a₁ = a₂
    · subst ha; have hk : k₁ ≠ k₂ := fun h ↦ hne' (Prod.ext rfl h)
      let il : Fin n := ⟨n - 1, by omega⟩
      have hui := hu il; have hvi := hv il
      have hil : ¬ il.1 < n - 1 := by simp [il]
      rw [twoRadiiBoxLo_last hil, twoRadiiBoxHi_last hil] at hui hvi
      have h3 : 3 ≤ (u il - v il).natAbs := by omega
      rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
      exact h3.trans (Finset.single_le_sum (f := fun j ↦ (u j - v j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ il))
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
      by_cases hex : ∃ j₁ : Fin (n - 1), j₁ ≠ j₀ ∧ a₁ j₁ ≠ a₂ j₁
      · obtain ⟨j₁, hjne, hj₁⟩ := hex
        let i₀ : Fin n := ⟨j₀.1, by omega⟩; let i₁ : Fin n := ⟨j₁.1, by omega⟩
        have hine : i₀ ≠ i₁ := fun h ↦ hjne.symm (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        have h_ge2 : ∀ j : Fin (n - 1), a₁ j ≠ a₂ j →
            2 ≤ (u ⟨j.1, by omega⟩ - v ⟨j.1, by omega⟩).natAbs := fun j hj ↦ by
          have hu0 := hu ⟨j.1, by omega⟩; have hv0 := hv ⟨j.1, by omega⟩
          have hjlt : (⟨j.1, by omega⟩ : Fin n).1 < n - 1 := j.isLt
          rw [twoRadiiBoxLo_lt hjlt, twoRadiiBoxHi_lt hjlt] at hu0 hv0
          have ha1 : a₁ ⟨(⟨j.1, by omega⟩ : Fin n).1, hjlt⟩ = a₁ j := rfl
          have ha2 : a₂ ⟨(⟨j.1, by omega⟩ : Fin n).1, hjlt⟩ = a₂ j := rfl
          rw [ha1] at hu0; rw [ha2] at hv0; omega
        have hsum := Finset.sum_le_sum (s := ({i₀, i₁} : Finset (Fin n)))
          (f := fun _ ↦ 2) (g := fun i ↦ (u i - v i).natAbs) fun i hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> [exact h_ge2 j₀ hj₀; exact h_ge2 j₁ hj₁]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i₀, i₁} : Finset (Fin n)))
          (f := fun i ↦ (u i - v i).natAbs) (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_const, Finset.card_pair hine, smul_eq_mul] at hsum
        rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
        simp only [Pi.sub_apply]; omega
      · push Not at hex; let i₀ : Fin n := ⟨j₀.1, by omega⟩
        have hu₀ := hu i₀; have hv₀ := hv i₀
        have hi0 : i₀.1 < n - 1 := j₀.isLt
        rw [twoRadiiBoxLo_lt hi0, twoRadiiBoxHi_lt hi0] at hu₀ hv₀
        have ha1 : a₁ ⟨i₀.1, hi0⟩ = a₁ j₀ := rfl
        have ha2 : a₂ ⟨i₀.1, hi0⟩ = a₂ j₀ := rfl
        rw [ha1] at hu₀; rw [ha2] at hv₀
        by_cases hfar : 2 ≤ (a₁ j₀ - a₂ j₀).natAbs
        · have h3 : 3 ≤ (u i₀ - v i₀).natAbs := by omega
          rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
          exact h3.trans (Finset.single_le_sum (f := fun j ↦ (u j - v j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
        · have h1diff : (a₁ j₀ - a₂ j₀).natAbs = 1 := by omega
          have hsum_diff : (∑ j : Fin (n - 1), a₁ j) - (∑ j : Fin (n - 1), a₂ j) =
              a₁ j₀ - a₂ j₀ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
            · intro j _ hj; rw [hex j hj, sub_self]
            · intro h; exact False.elim (h (Finset.mem_univ j₀))
          have hpar_ne : twoRadiiLastParity a₁ ≠ twoRadiiLastParity a₂ := by
            dsimp only [twoRadiiLastParity]; omega
          let il : Fin n := ⟨n - 1, by omega⟩
          have hul := hu il; have hvl := hv il
          have hil : ¬ il.1 < n - 1 := by simp [il]
          rw [twoRadiiBoxLo_last hil, twoRadiiBoxHi_last hil] at hul hvl
          have h2 : 2 ≤ (u i₀ - v i₀).natAbs := by omega
          have h1l : 1 ≤ (u il - v il).natAbs := by
            dsimp only [twoRadiiLastParity] at hpar_ne hul hvl
            split_ifs at hpar_ne hul hvl <;> omega
          have hine : i₀ ≠ il := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i₀, il] at this; omega
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i₀, il} : Finset (Fin n)))
            (f := fun i ↦ (u i - v i).natAbs) (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hine] at hle
          rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
          simp only [Pi.sub_apply]; omega
  · exact h01 hu hv
  · rw [Combinatorics.Grid.intL1Dist_comm]; exact h01 hv hu
  · dsimp only [twoRadiiPieceVerts] at hu hv
    rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv
    have hne' : (a₁, k₁) ≠ (a₂, k₂) := fun h ↦ hne (congrArg Sum.inr h)
    by_cases ha : a₁ = a₂
    · subst ha; have hk : k₁ ≠ k₂ := fun h ↦ hne' (Prod.ext rfl h)
      let il : Fin n := ⟨n - 1, by omega⟩
      have h3 : 3 ≤ (twoRadiiType1Vert n a₁ k₁ il - twoRadiiType1Vert n a₁ k₂ il).natAbs := by
        simp [twoRadiiType1Vert, il]; omega
      rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
      exact h3.trans (Finset.single_le_sum (f := fun j ↦ (twoRadiiType1Vert n a₁ k₁ j -
        twoRadiiType1Vert n a₁ k₂ j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ il))
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
      let i : Fin n := ⟨j.1, by omega⟩
      have h3 : 3 ≤ (twoRadiiType1Vert n a₁ k₁ i - twoRadiiType1Vert n a₂ k₂ i).natAbs := by
        simp [twoRadiiType1Vert, i, j.isLt]; omega
      rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
      exact h3.trans (Finset.single_le_sum (f := fun r ↦ (twoRadiiType1Vert n a₁ k₁ r -
        twoRadiiType1Vert n a₂ k₂ r).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma truncDist_update_le_one {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℤ) (i₀ : Fin n) (x : ℤ)
    (hx : (u i₀ - x).natAbs ≤ 1) : truncDist u (Function.update u i₀ x) ≤ 1 := by
  let s := Function.update u i₀ x
  have hinf : Combinatorics.Grid.intLInfDist u s ≤ 1 :=
    Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [s]
      · simp [s, hi]
  refine (truncDist_le_iff_of_le hn u s).mpr ⟨hinf, ?_⟩
  rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
    Finset.sum_eq_single i₀]
  · simpa [s]
  · intro i _ hi; simp [s, hi]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

/-- For `3 ≤ n`, `twoRadiiS n` is a $(1, n - 2)$-PTMC$[Q_{n-1}^2, Q_0^2]$ in $\Lambda_n$. -/
theorem twoRadiiS_isTwoRadiiPTMC {n : ℕ} (hn : 3 ≤ n) :
    IsTwoRadiiPTMC n 1 (n - 2) (twoRadiiH0 n) (twoRadiiH1 n) (twoRadiiS n) := by
  let S := twoRadiiS n
  let C := pieceComp S (twoRadiiPieceVerts n) (twoRadiiS_eq_iUnion n)
    (twoRadiiPieceVerts_nonempty n)
  have hconn := twoRadiiPieceVerts_connected (by omega : 1 ≤ n)
  have hdist := twoRadiiPieceVerts_dist_ge_three hn
  have hcomp : ∀ idx, inducedCompVerts S (C idx) = twoRadiiPieceVerts n idx :=
    inducedCompVerts_pieceComp (twoRadiiS_eq_iUnion n) hconn (twoRadiiPieceVerts_nonempty n) hdist
  have hsurj := pieceComp_surjective (twoRadiiS_eq_iUnion n) hconn (twoRadiiPieceVerts_nonempty n)
    hdist
  have hclass : ∀ idx, ∃ z, inducedCompVerts S (C idx) =
      (· + z) '' (if (match idx with | .inl _ => (0 : Fin 2) | .inr _ => 1) = 0
        then twoRadiiH0 n else twoRadiiH1 n) := fun idx ↦ by
    rcases idx with ⟨a, k⟩ | ⟨a, k⟩
    · exact ⟨twoRadiiType0Shift n a k, by rw [hcomp]; rfl⟩
    · exact ⟨twoRadiiType1Vert n a k, by rw [hcomp]; simp [twoRadiiPieceVerts, twoRadiiH1]⟩
  have hall_comp : ∀ D : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ (i : Fin 2) (z : Fin n → ℤ),
        inducedCompVerts S D = (· + z) '' (if i = 0 then twoRadiiH0 n else twoRadiiH1 n) :=
    fun D ↦ by
      obtain ⟨idx, rfl⟩ := hsurj D
      exact ⟨match idx with | .inl _ => 0 | .inr _ => 1, hclass idx⟩
  refine ⟨le_rfl, by omega, by omega, by omega, hall_comp, fun u ↦ ?_⟩
  let Zmult := Finset.univ.filter fun i : Fin n ↦ (3 : ℤ) ∣ u i
  have htype1_card : ∀ a k, u ∈ truncSphere ({twoRadiiType1Vert n a k} : Set (Fin n → ℤ)) (n - 2) →
      2 ≤ Zmult.card ∧ (∀ i : Fin n,
        (if h : i.1 < n - 1 then a ⟨i.1, h⟩ else k) = (u i + 1) / 3) := by
    intro a k hu; obtain ⟨v, hv, hd⟩ := mem_truncSphere.mp hu
    rw [Set.mem_singleton_iff] at hv; subst hv
    obtain ⟨hinf, hl1⟩ := (truncDist_le_iff_of_le (by omega) u _).mp hd
    have hcoord := Combinatorics.Grid.intLInfDist_le_iff.mp hinf
    have hm : ∀ i : Fin n, (if h : i.1 < n - 1 then a ⟨i.1, h⟩ else k) = (u i + 1) / 3 := fun i ↦ by
      have := hcoord i; dsimp only [twoRadiiType1Vert] at *; split_ifs at * <;> omega
    have hzero_sub : (Finset.univ.filter fun i : Fin n ↦ u i = twoRadiiType1Vert n a k i) ⊆
        Zmult := fun i hi ↦ by
      simp only [Zmult, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hi]; dsimp only [twoRadiiType1Vert]; split_ifs <;> exact dvd_mul_right 3 _
    have hne_le : (Finset.univ.filter fun i : Fin n ↦ u i ≠ twoRadiiType1Vert n a k i).card ≤
        Combinatorics.Grid.intL1Dist u (twoRadiiType1Vert n a k) := by
      rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
      calc (Finset.univ.filter fun i ↦ u i ≠ twoRadiiType1Vert n a k i).card
          = ∑ _i ∈ Finset.univ.filter (fun i ↦ u i ≠ twoRadiiType1Vert n a k i), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ twoRadiiType1Vert n a k i),
            (u i - twoRadiiType1Vert n a k i).natAbs :=
          Finset.sum_le_sum fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        _ ≤ ∑ i : Fin n, (u i - twoRadiiType1Vert n a k i).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    have hpart : (Finset.univ.filter fun i : Fin n ↦ u i = twoRadiiType1Vert n a k i).card +
        (Finset.univ.filter fun i : Fin n ↦ u i ≠ twoRadiiType1Vert n a k i).card = n := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n,
          (if u i = twoRadiiType1Vert n a k i then 1 else 0) +
            (if u i ≠ twoRadiiType1Vert n a k i then 1 else 0) = 1 :=
        fun i ↦ by by_cases h : u i = twoRadiiType1Vert n a k i <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; simp
    have := Finset.card_le_card hzero_sub; exact ⟨by omega, hm⟩
  have htype0_card : ∀ a k, u ∈ truncSphere (twoRadiiType0Set n a k) 1 → Zmult.card ≤ 1 := by
    intro a k hu; obtain ⟨s, hs, hd⟩ := mem_truncSphere.mp hu
    obtain ⟨-, hl1⟩ := (truncDist_le_iff_of_le (by omega) u s).mp hd
    rw [mem_twoRadiiType0Set_iff (by omega)] at hs
    have hnodvd : ∀ i, ¬ (3 : ℤ) ∣ s i := fun i ↦ by
      have := hs i; dsimp only [twoRadiiBoxLo, twoRadiiBoxHi, twoRadiiLastParity] at *
      split_ifs at * <;> omega
    have hsub : Zmult ⊆ Finset.univ.filter fun i : Fin n ↦ u i ≠ s i := fun i hi ↦ by
      simp only [Zmult, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun hEq ↦ hnodvd i (hEq ▸ hi)
    have hle1 : (Finset.univ.filter fun i : Fin n ↦ u i ≠ s i).card ≤ 1 := by
      rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def] at hl1
      calc (Finset.univ.filter fun i ↦ u i ≠ s i).card
          = ∑ _i ∈ Finset.univ.filter (fun i ↦ u i ≠ s i), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≠ s i), (u i - s i).natAbs :=
          Finset.sum_le_sum fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
        _ ≤ ∑ i : Fin n, (u i - s i).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
        _ ≤ 1 := hl1
    exact (Finset.card_le_card hsub).trans hle1
  have hpair_uniq :
      ∀ (p₁ p₂ : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
      ((∃ z, inducedCompVerts S p₁.2 =
          (· + z) '' (if p₁.1 = 0 then twoRadiiH0 n else twoRadiiH1 n)) ∧
        u ∈ truncSphere (inducedCompVerts S p₁.2) (if p₁.1 = 0 then 1 else n - 2)) →
      ((∃ z, inducedCompVerts S p₂.2 =
          (· + z) '' (if p₂.1 = 0 then twoRadiiH0 n else twoRadiiH1 n)) ∧
        u ∈ truncSphere (inducedCompVerts S p₂.2) (if p₂.1 = 0 then 1 else n - 2)) →
      p₁ = p₂ := by
    have htype_eq : ∀ (i : Fin 2) idx,
        (∃ z, inducedCompVerts S (C idx) =
          (· + z) '' (if i = 0 then twoRadiiH0 n else twoRadiiH1 n)) →
        (i = 0 ∧ ∃ a k, idx = .inl (a, k)) ∨ (i = 1 ∧ ∃ a k, idx = .inr (a, k)) := by
      intro i idx ⟨z, hz⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rcases idx with ⟨a, k⟩ | ⟨a, k⟩
        · exact Or.inl ⟨rfl, a, k, rfl⟩
        · exfalso; rw [hcomp] at hz
          exact (twoRadiiType0_ne_type1 (by omega) a k (twoRadiiType1Vert n a k) z).2 hz
      · rcases idx with ⟨a, k⟩ | ⟨a, k⟩
        · exfalso; rw [hcomp, twoRadiiPieceVerts] at hz
          simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false] at hz
          exact (twoRadiiType0_ne_type1 (by omega) a k z (twoRadiiType0Shift n a k)).1
            (hz.trans (by ext x; simp [twoRadiiH1]))
        · exact Or.inr ⟨rfl, a, k, rfl⟩
    rintro ⟨i₁, D₁⟩ ⟨i₂, D₂⟩ ⟨hz₁, hu₁⟩ ⟨hz₂, hu₂⟩
    obtain ⟨idx₁, rfl⟩ := hsurj D₁; obtain ⟨idx₂, rfl⟩ := hsurj D₂
    rcases htype_eq i₁ idx₁ hz₁ with ⟨rfl, a₁, k₁, rfl⟩ | ⟨rfl, a₁, k₁, rfl⟩ <;>
      rcases htype_eq i₂ idx₂ hz₂ with ⟨rfl, a₂, k₂, rfl⟩ | ⟨rfl, a₂, k₂, rfl⟩
    · rw [hcomp] at hu₁ hu₂; simp only [ite_true] at hu₁ hu₂
      obtain ⟨s₁, hs₁, hd₁⟩ := mem_truncSphere.mp hu₁
      obtain ⟨s₂, hs₂, hd₂⟩ := mem_truncSphere.mp hu₂
      have hl1 := ((truncDist_le_iff_of_le (by omega) u s₁).mp hd₁).2
      have hl2 := ((truncDist_le_iff_of_le (by omega) u s₂).mp hd₂).2
      have htri : Combinatorics.Grid.intL1Dist s₁ s₂ ≤ 2 := by
        rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def] at hl1 hl2 ⊢
        simp only [Pi.sub_apply] at hl1 hl2 ⊢
        have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          (by omega : (s₁ i - s₂ i).natAbs ≤ (u i - s₁ i).natAbs + (u i - s₂ i).natAbs)
        rw [Finset.sum_add_distrib] at hle; omega
      have hidx : (Sum.inl (a₁, k₁) : twoRadiiIdx n) = .inl (a₂, k₂) := by
        by_contra hne; have h3 := hdist hne _ hs₁ _ hs₂; omega
      rw [hidx]
    · rw [hcomp] at hu₁ hu₂
      simp only [ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false] at hu₁ hu₂
      have := htype0_card a₁ k₁ hu₁; have := (htype1_card a₂ k₂ hu₂).1; omega
    · rw [hcomp] at hu₁ hu₂
      simp only [ite_true, show ((1 : Fin 2) = 0) = False from by decide, ite_false] at hu₁ hu₂
      have := htype0_card a₂ k₂ hu₂; have := (htype1_card a₁ k₁ hu₁).1; omega
    · rw [hcomp] at hu₁ hu₂
      simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false] at hu₁ hu₂
      have hm₁ := (htype1_card a₁ k₁ hu₁).2; have hm₂ := (htype1_card a₂ k₂ hu₂).2
      have ha : a₁ = a₂ := funext fun j ↦ by
        have h1 : a₁ j = (u ⟨j.1, by omega⟩ + 1) / 3 := by
          have h := hm₁ ⟨j.1, by omega⟩
          split_ifs at h with hlt
          · exact h
          · exact absurd j.isLt hlt
        have h2 : a₂ j = (u ⟨j.1, by omega⟩ + 1) / 3 := by
          have h := hm₂ ⟨j.1, by omega⟩
          split_ifs at h with hlt
          · exact h
          · exact absurd j.isLt hlt
        rw [h1, h2]
      have hk : k₁ = k₂ := by
        have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).1 < n - 1 := by simp
        have h1 : k₁ = (u ⟨n - 1, by omega⟩ + 1) / 3 := by
          have h := hm₁ ⟨n - 1, by omega⟩
          split_ifs at h with hlt
          · exact absurd hlt hnot
          · exact h
        have h2 : k₂ = (u ⟨n - 1, by omega⟩ + 1) / 3 := by
          have h := hm₂ ⟨n - 1, by omega⟩
          split_ifs at h with hlt
          · exact absurd hlt hnot
          · exact h
        rw [h1, h2]
      rw [ha, hk]
  have hex : ∃ p : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      (∃ z, inducedCompVerts S p.2 =
        (· + z) '' (if p.1 = 0 then twoRadiiH0 n else twoRadiiH1 n)) ∧
      u ∈ truncSphere (inducedCompVerts S p.2) (if p.1 = 0 then 1 else n - 2) := by
    by_cases hc : 2 ≤ Zmult.card
    · let a₀ : Fin (n - 1) → ℤ := fun j ↦ (u ⟨j.1, by omega⟩ + 1) / 3
      let k₀ : ℤ := (u ⟨n - 1, by omega⟩ + 1) / 3
      let v₀ := twoRadiiType1Vert n a₀ k₀
      have hcoord : ∀ i : Fin n, (u i - v₀ i).natAbs ≤ 1 ∧ (i ∈ Zmult → u i = v₀ i) := fun i ↦ by
        by_cases hi : i.1 < n - 1
        · have hv0 : v₀ i = 3 * ((u i + 1) / 3) := by
            dsimp only [v₀]; rw [twoRadiiType1Vert_lt hi]
          refine ⟨by omega, fun hm ↦ ?_⟩
          simp only [Zmult, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega
        · have hi_eq : i = ⟨n - 1, by omega⟩ :=
            Fin.ext (show i.1 = n - 1 from by have := i.isLt; omega)
          have hv0 : v₀ i = 3 * ((u i + 1) / 3) := by
            dsimp only [v₀]; rw [twoRadiiType1Vert_last hi]; dsimp only [k₀]; rw [← hi_eq]
          refine ⟨by omega, fun hm ↦ ?_⟩
          simp only [Zmult, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega
      have hl1 : Combinatorics.Grid.intL1Dist u v₀ ≤ n - 2 := by
        rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
        have hsd := Finset.sum_sdiff (Finset.subset_univ Zmult) (f := fun i ↦ (u i - v₀ i).natAbs)
        have hcd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Zmult
        rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hcd
        have h0 : ∑ i ∈ Zmult, (u i - v₀ i).natAbs = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [(hcoord i).2 hi]; simp
        have h1 : ∑ i ∈ Finset.univ \ Zmult, (u i - v₀ i).natAbs ≤ (Finset.univ \ Zmult).card := by
          calc ∑ i ∈ Finset.univ \ Zmult, (u i - v₀ i).natAbs
              ≤ ∑ _i ∈ Finset.univ \ Zmult, 1 := Finset.sum_le_sum fun i _ ↦ (hcoord i).1
            _ = (Finset.univ \ Zmult).card := by simp
        simp only [Pi.sub_apply] at hsd h0 h1 ⊢; omega
      refine ⟨⟨1, C (.inr (a₀, k₀))⟩, hclass (.inr (a₀, k₀)), ?_⟩
      change u ∈ truncSphere (inducedCompVerts S (C (.inr (a₀, k₀)))) (n - 2)
      rw [hcomp]; exact mem_truncSphere.mpr ⟨v₀, rfl, (truncDist_le_iff_of_le (by omega) u v₀).mpr
        ⟨Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ (hcoord i).1, hl1⟩⟩
    · have hmake : ∃ a₀ k₀, u ∈ truncSphere (twoRadiiType0Set n a₀ k₀) 1 := by
        by_cases hinit : ∀ j : Fin (n - 1), ¬ (3 : ℤ) ∣ u ⟨j.1, by omega⟩
        · have hndvd : ∀ j : Fin (n - 1), u ⟨j.1, by omega⟩ % 3 = 1 ∨ u ⟨j.1, by omega⟩ % 3 = 2 :=
            fun j ↦ by have := hinit j; omega
          let a₀ : Fin (n - 1) → ℤ := fun j ↦ u ⟨j.1, by omega⟩ / 3
          let k₀ : ℤ := (u ⟨n - 1, by omega⟩ - twoRadiiLastParity a₀ + 1) / 3
          let il : Fin n := ⟨n - 1, by omega⟩
          let x_il : ℤ := 3 * k₀ + twoRadiiLastParity a₀
          let s := Function.update u il x_il
          have hs : s ∈ twoRadiiType0Set n a₀ k₀ :=
            (mem_twoRadiiType0Set_iff (by omega) a₀ k₀ s).mpr fun i ↦ by
              by_cases hi : i = il
              · have hnot : ¬ i.1 < n - 1 := by subst hi; simp [il]
                rw [twoRadiiBoxLo_last hnot, twoRadiiBoxHi_last hnot, hi]
                simp only [s, Function.update_self]; dsimp only [x_il]; exact ⟨le_rfl, le_rfl⟩
              · have hil : i.1 < n - 1 := by
                  have := i.isLt; have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega
                rw [twoRadiiBoxLo_lt hil, twoRadiiBoxHi_lt hil]
                simp only [s, Function.update_of_ne hi]
                have hua : a₀ ⟨i.1, hil⟩ = u i / 3 := rfl
                have hdn := hndvd ⟨i.1, hil⟩
                have hu_eq : u ⟨(⟨i.1, hil⟩ : Fin (n - 1)).1, by omega⟩ = u i := rfl
                rw [hua]; rw [hu_eq] at hdn; rcases hdn with hm1 | hm2 <;> omega
          have hdiff : (u il - x_il).natAbs ≤ 1 := by
            have hu_il : u ⟨n - 1, by omega⟩ = u il := rfl
            dsimp only [x_il, k₀, twoRadiiLastParity]; rw [hu_il]; split_ifs <;> omega
          exact ⟨a₀, k₀, mem_truncSphere.mpr
            ⟨s, hs, truncDist_update_le_one (by omega) u il x_il hdiff⟩⟩
        · push Not at hinit; obtain ⟨j₀, hj₀⟩ := hinit
          have huniq_z : ∀ i : Fin n, i ≠ ⟨j₀.1, by omega⟩ → ¬ (3 : ℤ) ∣ u i := fun i hi hd ↦ by
            have hsub : ({⟨j₀.1, by omega⟩, i} : Finset (Fin n)) ⊆ Zmult := fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Zmult, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with rfl | rfl <;> assumption
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair hi.symm] at h2; exact hc h2
          let i₀ : Fin n := ⟨j₀.1, by omega⟩
          let il : Fin n := ⟨n - 1, by omega⟩
          have hil_ne : il ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [il, i₀] at this; omega
          have hrn : u il % 3 = 1 ∨ u il % 3 = 2 := by have := huniq_z il hil_ne; omega
          let a_base : Fin (n - 1) → ℤ := fun j ↦ u ⟨j.1, by omega⟩ / 3
          let a₀ := Function.update a_base j₀
            (if twoRadiiLastParity a_base = u il % 3 then a_base j₀ else a_base j₀ - 1)
          have hpar : twoRadiiLastParity a₀ = u il % 3 := by
            by_cases hEq : twoRadiiLastParity a_base = u il % 3
            · have ha_eq : a₀ = a_base := by simp [a₀, hEq]
              rw [ha_eq, hEq]
            · have ha_eq : a₀ = Function.update a_base j₀ (a_base j₀ - 1) := by simp [a₀, hEq]
              have hsum : (∑ j : Fin (n - 1), Function.update a_base j₀ (a_base j₀ - 1) j) =
                  (∑ j : Fin (n - 1), a_base j) - 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ a_base (Finset.mem_univ j₀)]
                have hrest : ∑ j ∈ Finset.univ.erase j₀,
                    Function.update a_base j₀ (a_base j₀ - 1) j =
                    ∑ j ∈ Finset.univ.erase j₀, a_base j :=
                  Finset.sum_congr rfl fun j hj ↦
                    Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
                rw [Function.update_self, hrest]; omega
              rw [ha_eq, twoRadiiLastParity, hsum]
              dsimp only [twoRadiiLastParity] at hEq
              rcases hrn with h1 | h2 <;> split_ifs at * <;> omega
          let k₀ : ℤ := u il / 3
          let x₀ : ℤ := if twoRadiiLastParity a_base = u il % 3 then u i₀ + 1 else u i₀ - 1
          let s := Function.update u i₀ x₀
          have hs : s ∈ twoRadiiType0Set n a₀ k₀ :=
            (mem_twoRadiiType0Set_iff (by omega) a₀ k₀ s).mpr fun i ↦ by
              by_cases hi : i = i₀
              · subst hi; have hlt : i₀.1 < n - 1 := j₀.isLt
                rw [twoRadiiBoxLo_lt hlt, twoRadiiBoxHi_lt hlt]
                simp only [s, Function.update_self]
                have hj_eq : (⟨i₀.1, hlt⟩ : Fin (n - 1)) = j₀ := Fin.ext rfl
                dsimp only [a₀, x₀]; rw [hj_eq, Function.update_self]; simp only [a_base]
                have hu0 : u ⟨j₀.1, by omega⟩ = u i₀ := rfl
                rw [hu0]; split_ifs <;> omega
              · by_cases hi' : i.1 < n - 1
                · have hne_j : (⟨i.1, hi'⟩ : Fin (n - 1)) ≠ j₀ := fun h ↦
                    hi (Fin.ext (by dsimp only [i₀]; exact congrArg Fin.val h))
                  rw [twoRadiiBoxLo_lt hi', twoRadiiBoxHi_lt hi']
                  simp only [s, Function.update_of_ne hi]
                  dsimp only [a₀]; rw [Function.update_of_ne hne_j]; simp only [a_base]
                  have := huniq_z i hi; have : u ⟨i.1, by omega⟩ = u i := rfl; omega
                · have hi_eq : i = il := Fin.ext (by have := i.isLt; simp only [il]; omega)
                  rw [twoRadiiBoxLo_last hi', twoRadiiBoxHi_last hi', hi_eq]
                  simp only [s, Function.update_of_ne hil_ne]; rw [hpar]
                  dsimp only [k₀]; have := hrn; omega
          have hdiff : (u i₀ - x₀).natAbs ≤ 1 := by
            dsimp only [x₀]; split_ifs <;> omega
          exact ⟨a₀, k₀, mem_truncSphere.mpr
            ⟨s, hs, truncDist_update_le_one (by omega) u i₀ x₀ hdiff⟩⟩
      obtain ⟨a₀, k₀, hu₀⟩ := hmake
      refine ⟨⟨0, C (.inl (a₀, k₀))⟩, hclass (.inl (a₀, k₀)), ?_⟩
      change u ∈ truncSphere (inducedCompVerts S (C (.inl (a₀, k₀)))) 1; rwa [hcomp]
  refine ⟨⟨hex.choose, hex.choose_spec, fun p hp ↦ hpair_uniq p _ hp hex.choose_spec⟩, ?_⟩
  rintro ⟨i, D⟩ ⟨z, hz⟩ hu; obtain ⟨idx, rfl⟩ := hsurj D
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rcases idx with ⟨a, k⟩ | ⟨a, k⟩
    · rw [hcomp] at hu ⊢; simp only [ite_true] at hu
      obtain ⟨s₀, hs₀, hd₀⟩ := mem_truncSphere.mp hu
      have hs₀b := (mem_twoRadiiType0Set_iff (by omega) a k s₀).mp hs₀
      have hinf₀ := ((truncDist_le_iff_of_le (by omega) u s₀).mp hd₀).1
      have hcoord : ∀ r : Fin n, twoRadiiBoxLo n a k r - 1 ≤ u r ∧
          u r ≤ twoRadiiBoxHi n a k r + 1 := fun r ↦ by
        have := hs₀b r; have := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf₀) r; omega
      let w := fun r ↦ min (max (u r) (twoRadiiBoxLo n a k r)) (twoRadiiBoxHi n a k r)
      have hw : w ∈ twoRadiiType0Set n a k :=
        (mem_twoRadiiType0Set_iff (by omega) a k w).mpr fun r ↦ by
          have := twoRadiiBoxLo_le_hi n a k r; dsimp only [w]; omega
      have hdw : truncDist u w ≤ 1 :=
        (boxClosest_le (twoRadiiBoxLo_le_hi n a k) hcoord hs₀b hinf₀).1.trans hd₀
      refine ⟨w, ⟨hw, fun w' hw' ↦ ?_⟩, fun w' ⟨hw', hmin⟩ ↦ ?_⟩
      · by_cases hinf' : Combinatorics.Grid.intLInfDist u w' ≤ 1
        · exact (boxClosest_le (twoRadiiBoxLo_le_hi n a k) hcoord
            ((mem_twoRadiiType0Set_iff (by omega) a k w').mp hw') hinf').1
        · rw [truncDist_def u w', ite_eq_right_iff.mpr fun h ↦ absurd h hinf']; omega
      · have hle1 : truncDist u w' ≤ 1 := (hmin w hw).trans hdw
        have hinf' := ((truncDist_le_iff_of_le (by omega) u w').mp hle1).1
        exact (boxClosest_le (twoRadiiBoxLo_le_hi n a k) hcoord
          ((mem_twoRadiiType0Set_iff (by omega) a k w').mp hw') hinf').2 (hmin w hw)
    · exfalso; rw [hcomp] at hz
      exact (twoRadiiType0_ne_type1 (by omega) a k (twoRadiiType1Vert n a k) z).2 hz
  · rcases idx with ⟨a, k⟩ | ⟨a, k⟩
    · exfalso; rw [hcomp] at hz; dsimp only [twoRadiiPieceVerts] at hz
      exact (twoRadiiType0_ne_type1 (by omega) a k z (twoRadiiType0Shift n a k)).1
        (hz.trans (by ext x; simp [twoRadiiH1]))
    · rw [hcomp]
      refine ⟨twoRadiiType1Vert n a k, ⟨rfl, fun w' hw' ↦ by rw [Set.mem_singleton_iff.mp hw']⟩,
        fun w' ⟨hw', _⟩ ↦ Set.mem_singleton_iff.mp hw'⟩

end TwoRadiiCodeSection

end Papers.arxiv_2107_13615
