module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations
public import Papers.arxiv_2109_12993.MaxSumDP
public import Papers.arxiv_2109_12993.IntegerProgram

import Papers.arxiv_2109_12993.SimpleIntegerProgramProofs

/-!
# Simple Graph `(D, F)` Integer Programming Feasibility (Theorem 20)

Formalization of the simple-graph `(D, F)` integer programming characterization (Section 4,
Theorem 20, `main.tex:627-655`) from Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and
Varun Srikanth, *Constructing bounded degree graphs with prescribed degree and neighbor degree
sequences* (`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Ordered color pairs & polynomial `O(Δ^5)` auxiliary variables**: `OrderedFinPair`,
  `card_orderedFinPair_le`, `SimpleGraphAuxVar`, `card_simpleGraphAuxVar_le`,
  `exists_poly_bound_simpleGraphAuxVar`, `SimpleGraphIPVar`, `simpleGraphIPVarEquiv`,
  `card_simpleGraphIPVar`, `card_simpleGraphIPVar_le`.
- **Simple-graph `(D, F)` IP**: `tCandExpr`, `tTruncCandExpr`, `simpleGraphIP`,
  `simpleGraphIP_constraints_length`, `simpleGraphIP_satisfiedBy_iff`.
- **Main equivalence theorems**: `isSimpleDFRealizable_iff_simpleGraphIP`,
  `isSimpleDFRealizable_iff_simpleGraphIP_of_fintype`,
  `isSimpleDFRealizable_iff_simpleGraphIP_sup`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 4):
- Theorem 20 (`main.tex:627-655`), eqs. `eq:sg-forced-bipartite`, `eq:sg-parity`,
  `eq:dp-for-maxsum-init`, `eq:dp-for-maxsum`, `eq:tdp-for-maxsum-init`, `eq:tdp-for-maxsum`:
  `SimpleGraphAuxVar`, `exists_poly_bound_simpleGraphAuxVar`, `SimpleGraphIPVar`,
  `simpleGraphIP`, `isSimpleDFRealizable_iff_simpleGraphIP`,
  `isSimpleDFRealizable_iff_simpleGraphIP_of_fintype`,
  `isSimpleDFRealizable_iff_simpleGraphIP_sup`.

## Formalization Notes

- Since `BoundedPartition Δ` restricts to positive-degree partitions (`h(λ) ≥ 1`,
  `main.tex:207`), `isSimpleDFRealizable_iff_simpleGraphIP` and `_of_fintype` make
  `∀ v, 1 ≤ D v` and `∀ v, D v ≤ Δ` explicit, and `_sup` makes `∀ v, 1 ≤ D v` explicit.
- In `main.tex:621` and `main.tex:649`, the truncated DP table requires four indices
  `\tilde{t}^{i, k₀}_{l, m}` keeping the threshold `k₀` fixed while the capacity `m` varies
  (`tTrunc`), and the Erdős–Gallai RHS in `main.tex:649` prints `k(k + 1)` instead of the
  correct `k(k - 1)`.
- In `main.tex:591-592` and `main.tex:620-621`, `simpleGraphIP` makes the `l = 0` base cases
  `t^{i,j}_{0, k} = 0` and `\tilde{t}^{i,k₀}_{0, m} = 0` explicit alongside `k = 0`/`m = 0`,
  evaluating the DP recurrences for all `1 ≤ l ≤ i`.
-/

public section

namespace Papers.arxiv_2109_12993

universe u

/-! ### 1. Variable Index Types and `O(Δ^5)` Auxiliary Variable Bound -/

section Variables

/-- Ordered pair `(fst, snd)` of colors in `Fin Δ` with `fst ≤ snd`, indexing `1 ≤ i ≤ j ≤ Δ`. -/
@[ext] structure OrderedFinPair (Δ : ℕ) : Type where
  /-- Smaller color index `i - 1`. -/
  fst : Fin Δ
  /-- Larger color index `j - 1`. -/
  snd : Fin Δ
  /-- Ordering `i ≤ j`. -/
  le : fst ≤ snd
  deriving DecidableEq

/-- Canonical equivalence embedding `OrderedFinPair Δ` into `{ p : Fin Δ × Fin Δ // p.1 ≤ p.2 }`. -/
def orderedFinPairEquiv (Δ : ℕ) :
    OrderedFinPair Δ ≃ { p : Fin Δ × Fin Δ // p.1 ≤ p.2 } where
  toFun p := ⟨(p.fst, p.snd), p.le⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit `Fintype` instance on `OrderedFinPair Δ`. -/
instance instFintypeOrderedFinPair (Δ : ℕ) : Fintype (OrderedFinPair Δ) :=
  Fintype.ofEquiv _ (orderedFinPairEquiv Δ).symm

/-- Upper bound `Fintype.card (OrderedFinPair Δ) ≤ Δ * Δ`. -/
theorem card_orderedFinPair_le (Δ : ℕ) : Fintype.card (OrderedFinPair Δ) ≤ Δ * Δ := by
  rw [Fintype.card_congr (orderedFinPairEquiv Δ)]
  simpa [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_subtype_le (fun p : Fin Δ × Fin Δ ↦ p.1 ≤ p.2)

/-- Auxiliary DP and `min`/`max`-gate variable index type for `simpleGraphIP`: shared capped
multiplicity gates `u^{i,j}_{l, k'}` (`min(k', s^{i,j}_l)`), DP table entries `t^{i,j}_{l, k}`
and four-indexed truncated entries `tTrunc` (`\tilde{t}^{i,k₀}_{l, m}`), together with the
running `max`-gate chains `(zMax, bMax)` and `(zTrunc, bTrunc)`. -/
inductive SimpleGraphAuxVar (Δ : ℕ) : Type where
  | t : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 2) → Fin (Δ + 1) → SimpleGraphAuxVar Δ
  | u : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → Fin (Δ + 1) → SimpleGraphAuxVar Δ
  | bMin : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → Fin (Δ + 1) → SimpleGraphAuxVar Δ
  | zMax : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → (k₀ : Fin Δ) → Fin (k₀.1 + 1) →
      SimpleGraphAuxVar Δ
  | bMax : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → (k₀ : Fin Δ) → Fin (k₀.1 + 1) →
      SimpleGraphAuxVar Δ
  | tTrunc : (i k₀ : Fin Δ) → Fin (i.1 + 2) → Fin (k₀.1 + 2) → SimpleGraphAuxVar Δ
  | zTrunc : (i k₀ : Fin Δ) → Fin (i.1 + 1) → (m₀ : Fin (k₀.1 + 1)) → Fin (m₀.1 + 1) →
      SimpleGraphAuxVar Δ
  | bTrunc : (i k₀ : Fin Δ) → Fin (i.1 + 1) → (m₀ : Fin (k₀.1 + 1)) → Fin (m₀.1 + 1) →
      SimpleGraphAuxVar Δ
  deriving DecidableEq

/-- Canonical equivalence decomposing `SimpleGraphAuxVar Δ` into eight sigma types. -/
def simpleGraphAuxVarEquiv (Δ : ℕ) :
    SimpleGraphAuxVar Δ ≃
      (Σ p : OrderedFinPair Δ, Fin (p.fst.1 + 2) × Fin (Δ + 1)) ⊕
      (Σ p : OrderedFinPair Δ, Fin (p.fst.1 + 1) × Fin (Δ + 1)) ⊕
      (Σ p : OrderedFinPair Δ, Fin (p.fst.1 + 1) × Fin (Δ + 1)) ⊕
      (Σ p : OrderedFinPair Δ, Fin (p.fst.1 + 1) × (Σ k₀ : Fin Δ, Fin (k₀.1 + 1))) ⊕
      (Σ p : OrderedFinPair Δ, Fin (p.fst.1 + 1) × (Σ k₀ : Fin Δ, Fin (k₀.1 + 1))) ⊕
      (Σ p : Fin Δ × Fin Δ, Fin (p.1.1 + 2) × Fin (p.2.1 + 2)) ⊕
      (Σ p : Fin Δ × Fin Δ, Fin (p.1.1 + 1) × (Σ m₀ : Fin (p.2.1 + 1), Fin (m₀.1 + 1))) ⊕
      (Σ p : Fin Δ × Fin Δ, Fin (p.1.1 + 1) × (Σ m₀ : Fin (p.2.1 + 1), Fin (m₀.1 + 1))) where
  toFun
    | .t p l k => Sum.inl ⟨p, l, k⟩
    | .u p l k' => Sum.inr (Sum.inl ⟨p, l, k'⟩)
    | .bMin p l k' => Sum.inr (Sum.inr (Sum.inl ⟨p, l, k'⟩))
    | .zMax p l k₀ r => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, k₀, r⟩)))
    | .bMax p l k₀ r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, k₀, r⟩))))
    | .tTrunc i k₀ l m => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, k₀), l, m⟩)))))
    | .zTrunc i k₀ l m₀ r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, k₀), l, m₀, r⟩))))))
    | .bTrunc i k₀ l m₀ r =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, k₀), l, m₀, r⟩))))))
  invFun
    | Sum.inl ⟨p, l, k⟩ => .t p l k
    | Sum.inr (Sum.inl ⟨p, l, k'⟩) => .u p l k'
    | Sum.inr (Sum.inr (Sum.inl ⟨p, l, k'⟩)) => .bMin p l k'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, k₀, r⟩))) => .zMax p l k₀ r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, k₀, r⟩)))) => .bMax p l k₀ r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, m⟩))))) =>
        .tTrunc p.1 p.2 l m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨p, l, m₀, r⟩)))))) =>
        .zTrunc p.1 p.2 l m₀ r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨p, l, m₀, r⟩)))))) =>
        .bTrunc p.1 p.2 l m₀ r
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with ⟨p, l, k⟩ | ⟨p, l, k'⟩ | ⟨p, l, k'⟩ | ⟨p, l, k₀, r⟩ | ⟨p, l, k₀, r⟩ |
      ⟨⟨i, k₀⟩, l, m⟩ | ⟨⟨i, k₀⟩, l, m₀, r⟩ | ⟨⟨i, k₀⟩, l, m₀, r⟩ <;> rfl

/-- Explicit `Fintype` instance on `SimpleGraphAuxVar Δ`. -/
instance instFintypeSimpleGraphAuxVar (Δ : ℕ) : Fintype (SimpleGraphAuxVar Δ) :=
  Fintype.ofEquiv _ (simpleGraphAuxVarEquiv Δ).symm

private lemma sum_orderedFinPair_le {Δ B : ℕ} (f : OrderedFinPair Δ → ℕ)
    (hf : ∀ p, f p ≤ B) : (∑ p : OrderedFinPair Δ, f p) ≤ (Δ * Δ) * B := by
  calc ∑ p : OrderedFinPair Δ, f p
      ≤ ∑ _p : OrderedFinPair Δ, B := Finset.sum_le_sum fun p _ ↦ hf p
    _ = Fintype.card (OrderedFinPair Δ) * B := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (Δ * Δ) * B := Nat.mul_le_mul_right B (card_orderedFinPair_le Δ)

private lemma sum_finProd_le {Δ B : ℕ} (f : Fin Δ × Fin Δ → ℕ) (hf : ∀ p, f p ≤ B) :
    (∑ p : Fin Δ × Fin Δ, f p) ≤ (Δ * Δ) * B := by
  calc ∑ p : Fin Δ × Fin Δ, f p
      ≤ ∑ _p : Fin Δ × Fin Δ, B := Finset.sum_le_sum fun p _ ↦ hf p
    _ = (Δ * Δ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

/-- Explicit `O(Δ^5)` upper bound `16 * Δ ^ 5` on the auxiliary variable count of
`simpleGraphIP`. -/
theorem card_simpleGraphAuxVar_le (Δ : ℕ) :
    Fintype.card (SimpleGraphAuxVar Δ) ≤ 16 * Δ ^ 5 := by
  rw [Fintype.card_congr (simpleGraphAuxVarEquiv Δ)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · have : IsEmpty (OrderedFinPair 0) := ⟨fun p ↦ Fin.elim0 p.fst⟩
    simp
  · have hΔ1 : Δ + 1 ≤ 2 * Δ := by omega
    have h4 : Δ ^ 4 ≤ Δ ^ 5 := by
      have : Δ ^ 5 = Δ ^ 4 * Δ := by rw [pow_succ]
      rw [this]
      exact Nat.le_mul_of_pos_right (Δ ^ 4) hΔ
    have ht : (∑ p : OrderedFinPair Δ, (p.fst.1 + 2) * (Δ + 1)) ≤ 4 * Δ ^ 5 := by
      refine (sum_orderedFinPair_le (B := 2 * Δ * (2 * Δ)) _
        fun p ↦ Nat.mul_le_mul (by omega) hΔ1).trans ?_
      have : (Δ * Δ) * (2 * Δ * (2 * Δ)) = 4 * Δ ^ 4 := by ring
      omega
    have hu : (∑ p : OrderedFinPair Δ, (p.fst.1 + 1) * (Δ + 1)) ≤ 2 * Δ ^ 5 := by
      refine (sum_orderedFinPair_le (B := Δ * (2 * Δ)) _
        fun p ↦ Nat.mul_le_mul (by omega) hΔ1).trans ?_
      have : (Δ * Δ) * (Δ * (2 * Δ)) = 2 * Δ ^ 4 := by ring
      omega
    have hz : (∑ p : OrderedFinPair Δ, (p.fst.1 + 1) * ∑ k₀ : Fin Δ, (k₀.1 + 1)) ≤ Δ ^ 5 := by
      refine (sum_orderedFinPair_le (B := Δ * (Δ * Δ)) _
        fun p ↦ Nat.mul_le_mul (by omega) ?_).trans ?_
      · calc ∑ k₀ : Fin Δ, (k₀.1 + 1) ≤ ∑ _k₀ : Fin Δ, Δ :=
            Finset.sum_le_sum fun k₀ _ ↦ by omega
          _ = Δ * Δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · have : (Δ * Δ) * (Δ * (Δ * Δ)) = Δ ^ 5 := by ring
        omega
    have htt : (∑ p : Fin Δ × Fin Δ, (p.1.1 + 2) * (p.2.1 + 2)) ≤ 4 * Δ ^ 5 := by
      refine (sum_finProd_le (B := (2 * Δ) * (2 * Δ)) _
        fun p ↦ Nat.mul_le_mul (by omega) (by omega)).trans ?_
      have : (Δ * Δ) * (2 * Δ * (2 * Δ)) = 4 * Δ ^ 4 := by ring
      omega
    have hzt : (∑ p : Fin Δ × Fin Δ, (p.1.1 + 1) * ∑ m₀ : Fin (p.2.1 + 1), (m₀.1 + 1)) ≤
        Δ ^ 5 := by
      refine (sum_finProd_le (B := Δ * (Δ * Δ)) _
        fun p ↦ Nat.mul_le_mul (by omega) ?_).trans ?_
      · calc ∑ m₀ : Fin (p.2.1 + 1), (m₀.1 + 1)
            ≤ ∑ _m₀ : Fin (p.2.1 + 1), Δ := Finset.sum_le_sum fun m₀ _ ↦ by omega
          _ = (p.2.1 + 1) * Δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (by omega)
      · have : (Δ * Δ) * (Δ * (Δ * Δ)) = Δ ^ 5 := by ring
        omega
    omega

/-- Polynomial `O(Δ^5)` upper bound on the number of auxiliary variables in `simpleGraphIP`
(`main.tex:628`). -/
theorem exists_poly_bound_simpleGraphAuxVar :
    ∃ C : ℕ, ∀ Δ : ℕ, Fintype.card (SimpleGraphAuxVar Δ) ≤ C * Δ ^ 5 :=
  ⟨16, card_simpleGraphAuxVar_le⟩

/-- Variable index type for the simple-graph `(D, F)` integer program (Theorem 20,
`main.tex:628`): stub-star partition counts `x_λ`, monochromatic parity variables `p_i`, and
auxiliary DP / gate variables `SimpleGraphAuxVar Δ`. -/
inductive SimpleGraphIPVar (Δ : ℕ) : Type where
  | part : BoundedPartition Δ → SimpleGraphIPVar Δ
  | parity : Fin Δ → SimpleGraphIPVar Δ
  | aux : SimpleGraphAuxVar Δ → SimpleGraphIPVar Δ
  deriving DecidableEq

/-- Canonical equivalence decomposing `SimpleGraphIPVar Δ` into partition, parity, and auxiliary
variables. -/
def simpleGraphIPVarEquiv (Δ : ℕ) :
    SimpleGraphIPVar Δ ≃ BoundedPartition Δ ⊕ Fin Δ ⊕ SimpleGraphAuxVar Δ where
  toFun
    | .part p => Sum.inl p
    | .parity i => Sum.inr (Sum.inl i)
    | .aux a => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl p => .part p
    | Sum.inr (Sum.inl i) => .parity i
    | Sum.inr (Sum.inr a) => .aux a
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with p | i | a <;> rfl

/-- Explicit `Fintype` instance on `SimpleGraphIPVar Δ`. -/
instance instFintypeSimpleGraphIPVar (Δ : ℕ) : Fintype (SimpleGraphIPVar Δ) :=
  Fintype.ofEquiv _ (simpleGraphIPVarEquiv Δ).symm

/-- Exact variable count of `SimpleGraphIPVar Δ`. -/
theorem card_simpleGraphIPVar (Δ : ℕ) :
    Fintype.card (SimpleGraphIPVar Δ) =
      (boundedPartitionFinset Δ).card + Δ + Fintype.card (SimpleGraphAuxVar Δ) := by
  rw [Fintype.card_congr (simpleGraphIPVarEquiv Δ), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, add_assoc]
  have hbp : Fintype.card (BoundedPartition Δ) = (boundedPartitionFinset Δ).card := by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext s
    simp [mem_boundedPartitionFinset_iff]
  rw [hbp]

/-- Polynomial `O(Δ^5)` auxiliary bound on the total variable count of `SimpleGraphIPVar Δ`. -/
theorem card_simpleGraphIPVar_le (Δ : ℕ) :
    Fintype.card (SimpleGraphIPVar Δ) ≤
      (boundedPartitionFinset Δ).card + Δ + 16 * Δ ^ 5 := by
  rw [card_simpleGraphIPVar]
  exact Nat.add_le_add_left (card_simpleGraphAuxVar_le Δ) _

private def varElim {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α) (f₂ : Fin Δ → α)
    (f₃ : SimpleGraphAuxVar Δ → α) : SimpleGraphIPVar Δ → α
  | .part p => f₁ p
  | .parity i => f₂ i
  | .aux a => f₃ a

@[simp] private lemma varElim_part {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : SimpleGraphAuxVar Δ → α) (p : BoundedPartition Δ) :
    varElim f₁ f₂ f₃ (.part p) = f₁ p := rfl

@[simp] private lemma varElim_parity {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : SimpleGraphAuxVar Δ → α) (i : Fin Δ) :
    varElim f₁ f₂ f₃ (.parity i) = f₂ i := rfl

@[simp] private lemma varElim_aux {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : SimpleGraphAuxVar Δ → α) (a : SimpleGraphAuxVar Δ) :
    varElim f₁ f₂ f₃ (.aux a) = f₃ a := rfl

private lemma sum_simpleGraphIPVar {Δ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : SimpleGraphIPVar Δ → M) :
    (∑ v : SimpleGraphIPVar Δ, f v) =
      (∑ p : BoundedPartition Δ, f (.part p)) +
        (∑ i : Fin Δ, f (.parity i)) +
        ∑ a : SimpleGraphAuxVar Δ, f (.aux a) := by
  rw [← Equiv.sum_comp (simpleGraphIPVarEquiv Δ).symm f, Fintype.sum_sum_type,
    Fintype.sum_sum_type, ← add_assoc]
  rfl

end Variables

/-! ### 2. Simple-Graph `(D, F)` IP Construction and Constraint Characterization -/

section SimpleIP

private def sumPartExpr (Δ : ℕ) : AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_sumPartExpr {Δ : ℕ} (x : SimpleGraphIPVar Δ → ℤ) :
    (sumPartExpr Δ).eval x = ∑ p : BoundedPartition Δ, x (.part p) := by
  simp [sumPartExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar]

private def dfBucketExpr (Δ d f : ℕ) : AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = d ∧ p.1.labelSum = f then 1 else 0)
    (fun _ ↦ 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_dfBucketExpr {Δ d f : ℕ} (x : SimpleGraphIPVar Δ → ℤ) :
    (dfBucketExpr Δ d f).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x (.part p) := by
  simp [dfBucketExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar, Finset.sum_filter]

private def colorHalfDegExpr (Δ i j : ℕ) : AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
    (fun _ ↦ 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_colorHalfDegExpr {Δ i j : ℕ} (x : SimpleGraphIPVar Δ → ℤ) :
    (colorHalfDegExpr Δ i j).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (.part p) := by
  simp [colorHalfDegExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar, Finset.sum_filter, ite_mul]

private def twoParityExpr (Δ : ℕ) (i : Fin Δ) : AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun _ ↦ 0) (fun j ↦ if j = i then 2 else 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_twoParityExpr {Δ : ℕ} (i : Fin Δ) (x : SimpleGraphIPVar Δ → ℤ) :
    (twoParityExpr Δ i).eval x = 2 * x (.parity i) := by
  simp [twoParityExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar, ite_mul]

private def bipartiteCountExpr (Δ : ℕ) (i j : Fin Δ) (l : Fin (i.1 + 1)) :
    AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = i.1 + 1 ∧ p.1.count (j.1 + 1) = l.1 + 1 then 1 else 0)
    (fun _ ↦ 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_bipartiteCountExpr {Δ : ℕ} (i j : Fin Δ) (l : Fin (i.1 + 1))
    (x : SimpleGraphIPVar Δ → ℤ) :
    (bipartiteCountExpr Δ i j l).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1 ∧ p.1.count (j.1 + 1) = l.1 + 1,
        x (.part p) := by
  simp [bipartiteCountExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar, Finset.sum_filter]

private def minCapColorDegExpr (Δ jDeg iLab cap : ℕ) : AffineExpr (SimpleGraphIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = jDeg then (min cap (p.1.count iLab) : ℤ) else 0)
    (fun _ ↦ 0) (fun _ ↦ 0), 0⟩

@[simp] private lemma eval_minCapColorDegExpr {Δ jDeg iLab cap : ℕ}
    (x : SimpleGraphIPVar Δ → ℤ) :
    (minCapColorDegExpr Δ jDeg iLab cap).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = jDeg,
        (min cap (p.1.count iLab) : ℤ) * x (.part p) := by
  simp [minCapColorDegExpr, AffineExpr.eval_mk, sum_simpleGraphIPVar, Finset.sum_filter, ite_mul]

/-- Affine DP candidate expression `t^{i,j}_{l, k - k'} + (l + 1) * u^{i,j}_{l + 1, k'}` for
`maxAtMostSum` inside `simpleGraphIP`. -/
def tCandExpr (Δ : ℕ) (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k₀ : Fin Δ) :
    Fin (k₀.1 + 2) → AffineExpr (SimpleGraphIPVar Δ) :=
  fun k' ↦
    affineAdd
      (AffineExpr.ofVar (.aux (.t p l.castSucc ⟨k₀.1 + 1 - k'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt k₀.isLt))⟩)))
      (affineScale (l.1 + 1 : ℤ)
        (AffineExpr.ofVar (.aux (.u p l
          (k'.castLE (Nat.add_le_add_right (Nat.succ_le_of_lt k₀.isLt) 1))))))

@[simp] theorem eval_tCandExpr {Δ : ℕ} (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1))
    (k₀ : Fin Δ) (k' : Fin (k₀.1 + 2)) (x : SimpleGraphIPVar Δ → ℤ) :
    (tCandExpr Δ p l k₀ k').eval x =
      x (.aux (.t p l.castSucc ⟨k₀.1 + 1 - k'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt k₀.isLt))⟩)) +
      (l.1 + 1 : ℤ) * x (.aux (.u p l
        (k'.castLE (Nat.add_le_add_right (Nat.succ_le_of_lt k₀.isLt) 1)))) := by
  simp [tCandExpr]

/-- Affine DP candidate expression `\tilde{t}^{i, k₀}_{l, m - m'} + min(l + 1, k₀) *
u^{i,i}_{l + 1, m'}` for the four-indexed truncated DP table inside `simpleGraphIP`. -/
def tTruncCandExpr (Δ : ℕ) (i k₀ : Fin Δ) (l : Fin (i.1 + 1)) (m₀ : Fin (k₀.1 + 1)) :
    Fin (m₀.1 + 2) → AffineExpr (SimpleGraphIPVar Δ) :=
  fun m' ↦
    affineAdd
      (AffineExpr.ofVar (.aux (.tTrunc i k₀ l.castSucc ⟨m₀.1 + 1 - m'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt m₀.isLt))⟩)))
      (affineScale (min (l.1 + 1) (k₀.1 + 1) : ℤ)
        (AffineExpr.ofVar (.aux (.u ⟨i, i, le_rfl⟩ l
          (m'.castLE (Nat.add_le_add_right
            (Nat.le_trans (Nat.succ_le_of_lt m₀.isLt) (Nat.succ_le_of_lt k₀.isLt)) 1))))))

@[simp] theorem eval_tTruncCandExpr {Δ : ℕ} (i k₀ : Fin Δ) (l : Fin (i.1 + 1))
    (m₀ : Fin (k₀.1 + 1)) (m' : Fin (m₀.1 + 2)) (x : SimpleGraphIPVar Δ → ℤ) :
    (tTruncCandExpr Δ i k₀ l m₀ m').eval x =
      x (.aux (.tTrunc i k₀ l.castSucc ⟨m₀.1 + 1 - m'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt m₀.isLt))⟩)) +
      (min (l.1 + 1) (k₀.1 + 1) : ℤ) * x (.aux (.u ⟨i, i, le_rfl⟩ l
        (m'.castLE (Nat.add_le_add_right
          (Nat.le_trans (Nat.succ_le_of_lt m₀.isLt) (Nat.succ_le_of_lt k₀.isLt)) 1)))) := by
  simp [tTruncCandExpr]

/-- Integer programming feasibility problem for simple-graph `(D, F)` realizations with maximum
degree bound `Δ` (Theorem 20, `main.tex:627-655`, with four-indexed `\tilde{t}^{i, k₀}_{l, m}`,
explicit `l = 0` DP base cases, and corrected Erdős–Gallai RHS `k(k - 1)`). -/
noncomputable def simpleGraphIP {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (SimpleGraphIPVar Δ) where
  constraints :=
    ((Finset.univ : Finset (BoundedPartition Δ)).toList.map fun p ↦
      (AffineExpr.ofConst (SimpleGraphIPVar Δ) 0).leConstraint (AffineExpr.ofVar (.part p))) ++
    affineEq (sumPartExpr Δ) (AffineExpr.ofConst (SimpleGraphIPVar Δ) (Fintype.card V)) ++
    ((Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ)).toList.flatMap fun df ↦
      affineEq (dfBucketExpr Δ df.1 df.2)
        (AffineExpr.ofConst (SimpleGraphIPVar Δ) (dfPairCount D F df.1 df.2 : ℤ))) ++
    ((strictPairs Δ).toList.flatMap fun ij ↦
      affineEq (colorHalfDegExpr Δ ij.1 ij.2) (colorHalfDegExpr Δ ij.2 ij.1)) ++
    ((List.finRange Δ).flatMap fun i ↦
      affineEq (colorHalfDegExpr Δ (i.1 + 1) (i.1 + 1)) (twoParityExpr Δ i)) ++
    ((Finset.univ : Finset (OrderedFinPair Δ)).toList.flatMap fun p ↦
      (List.finRange (p.fst.1 + 1)).flatMap fun l ↦
        (List.finRange (Δ + 1)).flatMap fun k' ↦
          minGateConstraints (AffineExpr.ofConst (SimpleGraphIPVar Δ) (k'.1 : ℤ))
            (bipartiteCountExpr Δ p.fst p.snd l) (max Δ (Fintype.card V))
            (.aux (.u p l k')) (.aux (.bMin p l k'))) ++
    ((Finset.univ : Finset (OrderedFinPair Δ)).toList.flatMap fun p ↦
      (List.finRange (Δ + 1)).flatMap fun k ↦
        affineEq (AffineExpr.ofVar (.aux (.t p 0 k)))
          (AffineExpr.ofConst (SimpleGraphIPVar Δ) 0)) ++
    ((Finset.univ : Finset (OrderedFinPair Δ)).toList.flatMap fun p ↦
      (List.finRange (p.fst.1 + 1)).flatMap fun l ↦
        affineEq (AffineExpr.ofVar (.aux (.t p l.succ 0)))
          (AffineExpr.ofConst (SimpleGraphIPVar Δ) 0)) ++
    ((Finset.univ : Finset (OrderedFinPair Δ)).toList.flatMap fun p ↦
      (List.finRange (p.fst.1 + 1)).flatMap fun l ↦
        (List.finRange Δ).flatMap fun k₀ ↦
          maxChainConstraints (tCandExpr Δ p l k₀)
            (fun r ↦ .aux (.zMax p l k₀ r)) (fun r ↦ .aux (.bMax p l k₀ r))
            (.aux (.t p l.succ k₀.succ)) (Δ * Δ : ℤ)) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange Δ).flatMap fun k₀ ↦
        (List.finRange (k₀.1 + 2)).flatMap fun m ↦
          affineEq (AffineExpr.ofVar (.aux (.tTrunc i k₀ 0 m)))
            (AffineExpr.ofConst (SimpleGraphIPVar Δ) 0)) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange Δ).flatMap fun k₀ ↦
        (List.finRange (i.1 + 1)).flatMap fun l ↦
          affineEq (AffineExpr.ofVar (.aux (.tTrunc i k₀ l.succ 0)))
            (AffineExpr.ofConst (SimpleGraphIPVar Δ) 0)) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange Δ).flatMap fun k₀ ↦
        (List.finRange (i.1 + 1)).flatMap fun l ↦
          (List.finRange (k₀.1 + 1)).flatMap fun m₀ ↦
            maxChainConstraints (tTruncCandExpr Δ i k₀ l m₀)
              (fun r ↦ .aux (.zTrunc i k₀ l m₀ r)) (fun r ↦ .aux (.bTrunc i k₀ l m₀ r))
              (.aux (.tTrunc i k₀ l.succ m₀.succ)) (Δ * Δ : ℤ)) ++
    (((Finset.univ : Finset (OrderedFinPair Δ)).filter
        (fun p ↦ p.fst < p.snd)).toList.flatMap fun p ↦
      (List.finRange (Δ - 1)).map fun k ↦
        (AffineExpr.ofVar (.aux (.t p (Fin.last (p.fst.1 + 1))
          (k.castLE (by omega : Δ - 1 ≤ Δ)).succ))).leConstraint
            (minCapColorDegExpr Δ (p.snd.1 + 1) (p.fst.1 + 1) (k.1 + 1))) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange Δ).map fun k ↦
        (affineAdd
          (AffineExpr.ofVar (.aux (.t ⟨i, i, le_rfl⟩ (Fin.last (i.1 + 1)) k.succ)))
          (AffineExpr.ofVar (.aux (.tTrunc i k (Fin.last (i.1 + 1))
            (Fin.last (k.1 + 1)))))).leConstraint
          (affineAdd
            (AffineExpr.ofConst (SimpleGraphIPVar Δ) (((k.1 + 1) * k.1 : ℕ) : ℤ))
            (minCapColorDegExpr Δ (i.1 + 1) (i.1 + 1) (k.1 + 1))))

/-- The constraint count of `simpleGraphIP D F Δ` depends solely on `Δ`, independent of the
vertex set and sequences `(D, F)`. -/
theorem simpleGraphIP_constraints_length {V V' : Type*} [Fintype V] [Fintype V']
    (D F : V → ℕ) (D' F' : V' → ℕ) (Δ : ℕ) :
    (simpleGraphIP D F Δ).constraints.length =
      (simpleGraphIP D' F' Δ).constraints.length := by
  simp only [simpleGraphIP, List.length_append, List.length_map, List.length_flatMap,
    length_affineEq, length_minGateConstraints, length_maxChainConstraints]

/-- Explicit characterization of integer assignments satisfying `simpleGraphIP D F Δ`. -/
theorem simpleGraphIP_satisfiedBy_iff {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ)
    (x : SimpleGraphIPVar Δ → ℤ) :
    (simpleGraphIP D F Δ).SatisfiedBy x ↔
      (∀ p : BoundedPartition Δ, 0 ≤ x (.part p)) ∧
      (∑ p : BoundedPartition Δ, x (.part p)) = Fintype.card V ∧
      (∀ d ∈ Finset.Icc 1 Δ, ∀ f ∈ Finset.Icc 1 (Δ * Δ),
        (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x (.part p)) =
          dfPairCount D F d f) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
        (∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (.part p)) =
          ∑ p : BoundedPartition Δ with p.1.degree = j, (p.1.count i : ℤ) * x (.part p)) ∧
      (∀ i : Fin Δ,
        (∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1,
          (p.1.count (i.1 + 1) : ℤ) * x (.part p)) = 2 * x (.parity i)) ∧
      (∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k' : Fin (Δ + 1)),
        IsMinGateSolution (k'.1 : ℤ)
          (∑ q : BoundedPartition Δ with
            q.1.degree = p.fst.1 + 1 ∧ q.1.count (p.snd.1 + 1) = l.1 + 1, x (.part q))
          (max Δ (Fintype.card V)) (x (.aux (.u p l k'))) (x (.aux (.bMin p l k')))) ∧
      (∀ (p : OrderedFinPair Δ) (k : Fin (Δ + 1)), x (.aux (.t p 0 k)) = 0) ∧
      (∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)), x (.aux (.t p l.succ 0)) = 0) ∧
      (∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k₀ : Fin Δ),
        ∀ c ∈ maxChainConstraints (tCandExpr Δ p l k₀)
          (fun r ↦ .aux (.zMax p l k₀ r)) (fun r ↦ .aux (.bMax p l k₀ r))
          (.aux (.t p l.succ k₀.succ)) (Δ * Δ : ℤ), c.SatisfiedBy x) ∧
      (∀ (i k₀ : Fin Δ) (m : Fin (k₀.1 + 2)), x (.aux (.tTrunc i k₀ 0 m)) = 0) ∧
      (∀ (i k₀ : Fin Δ) (l : Fin (i.1 + 1)), x (.aux (.tTrunc i k₀ l.succ 0)) = 0) ∧
      (∀ (i k₀ : Fin Δ) (l : Fin (i.1 + 1)) (m₀ : Fin (k₀.1 + 1)),
        ∀ c ∈ maxChainConstraints (tTruncCandExpr Δ i k₀ l m₀)
          (fun r ↦ .aux (.zTrunc i k₀ l m₀ r)) (fun r ↦ .aux (.bTrunc i k₀ l m₀ r))
          (.aux (.tTrunc i k₀ l.succ m₀.succ)) (Δ * Δ : ℤ), c.SatisfiedBy x) ∧
      (∀ (p : OrderedFinPair Δ), p.fst < p.snd → ∀ (k : Fin (Δ - 1)),
        x (.aux (.t p (Fin.last (p.fst.1 + 1)) (k.castLE (by omega : Δ - 1 ≤ Δ)).succ)) ≤
          ∑ q : BoundedPartition Δ with q.1.degree = p.snd.1 + 1,
            (min (k.1 + 1) (q.1.count (p.fst.1 + 1)) : ℤ) * x (.part q)) ∧
      (∀ (i k : Fin Δ),
        x (.aux (.t ⟨i, i, le_rfl⟩ (Fin.last (i.1 + 1)) k.succ)) +
          x (.aux (.tTrunc i k (Fin.last (i.1 + 1)) (Fin.last (k.1 + 1)))) ≤
          ((k.1 + 1) * k.1 : ℕ) +
          ∑ q : BoundedPartition Δ with q.1.degree = i.1 + 1,
            (min (k.1 + 1) (q.1.count (i.1 + 1)) : ℤ) * x (.part q)) := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, simpleGraphIP, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, Finset.mem_filter, true_and, List.mem_flatMap,
    List.mem_finRange]
  constructor
  · intro hall
    refine ⟨?_, ?_, fun d hd f hf ↦ ?_, fun i hi j hj hij ↦ ?_, fun i ↦ ?_,
      fun p l k' ↦ ?_, fun p k ↦ ?_, fun p l ↦ ?_, fun p l k₀ ↦ ?_,
      fun i k₀ m ↦ ?_, fun i k₀ l ↦ ?_, fun i k₀ l m₀ ↦ ?_, fun p hp k ↦ ?_, fun i k ↦ ?_⟩
    · intro p
      have hc := hall _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))))))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(d, f), Finset.mem_product.mpr ⟨hd, hf⟩, hc⟩)
          )))))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), mem_strictPairs_iff.mpr
            ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
             (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hij⟩, hc⟩)))))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inl (Or.inr ⟨i, hc⟩))))))))))
      simpa using hc
    · have hc := (forall_mem_minGateConstraints_iff _ _ _ _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inr ⟨p, l, k', hc⟩)))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ⟨p, k, hc⟩))))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, l, hc⟩)))))))
      simpa using hc
    · exact fun c hc ↦ hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr ⟨p, l, k₀, hc⟩))))))
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, k₀, m, hc⟩)))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, k₀, l, hc⟩))))
      simpa using hc
    · exact fun c hc ↦ hall c (Or.inl (Or.inl (Or.inr ⟨i, k₀, l, m₀, hc⟩)))
    · have hc := hall _ (Or.inl (Or.inr ⟨p, hp, k, rfl⟩))
      simpa using hc
    · have hc := hall _ (Or.inr ⟨i, k, rfl⟩)
      simpa using hc
  · rintro ⟨hnonneg, htot, hbox, hbip, hpar, hmin, ht0, htk0, htchain,
        htt0, httm0, httchain, hgr, heg⟩ c hc
    rcases hc with (((((((((((((⟨p, rfl⟩ | hc) | ⟨df, hdf, hc⟩) | ⟨ij, hij, hc⟩) |
        ⟨i, hc⟩) | ⟨p, l, k', hc⟩) | ⟨p, k, hc⟩) | ⟨p, l, hc⟩) | ⟨p, l, k₀, hc⟩) |
        ⟨i, k₀, m, hc⟩) | ⟨i, k₀, l, hc⟩) | ⟨i, k₀, l, m₀, hc⟩) | ⟨p, hp, k, rfl⟩) |
        ⟨i, k, rfl⟩)
    · simpa using hnonneg p
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using htot
    · obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
      refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using hbox df.1 hd df.2 hf
    · obtain ⟨hi1, hi2, hj1, hj2, hij'⟩ := mem_strictPairs_iff.mp hij
      refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using hbip ij.1 (Finset.mem_Icc.mpr ⟨hi1, hi2⟩) ij.2
        (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hij'
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using hpar i
    · refine (forall_mem_minGateConstraints_iff _ _ _ _ _ x).mpr ?_ c hc
      simpa using hmin p l k'
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using ht0 p k
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using htk0 p l
    · exact htchain p l k₀ c hc
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using htt0 i k₀ m
    · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
      simpa using httm0 i k₀ l
    · exact httchain i k₀ l m₀ c hc
    · simpa using hgr p hp k
    · simpa using heg i k

end SimpleIP

/-! ### 3. Simple-Graph `(D, F)` IP Equivalence (`Theorem 20`) -/

section Equivalence

/-- Simple-graph `(D, F)` IP feasibility equivalence (`main.tex:627-655`): for
`D F : Fin n → ℕ` with `1 ≤ D v ≤ Δ`, `(D, F)` is simple-graph realizable if and only if
`simpleGraphIP D F Δ` is feasible. -/
theorem isSimpleDFRealizable_iff_simpleGraphIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsSimpleDFRealizable D F ↔ (simpleGraphIP D F Δ).IsFeasible := by
  classical
  rw [IPFeasibilityProblem.isFeasible_iff]
  constructor
  · intro hreal
    obtain ⟨S, halign, hens⟩ := (isSimpleDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    obtain ⟨β, G, _, hG⟩ := (isSimpleEnsembleRealizable_iff_graphSimple S).mp hens
    have hmulti : IsMultigraphEnsembleRealizable S :=
      isMultigraphEnsembleRealizable_iff.mpr ⟨β, G, hG⟩
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦ (halign v).1.le.trans (hD_le v)
    obtain ⟨hlab, _, _⟩ := ensembleMultigraphCondUnbounded_bounds hdeg_le
      ((isMultigraphEnsembleRealizable_iff_unbounded S).mp hmulti)
    have hS : ∀ v, S v ∈ boundedPartitionFinset Δ := fun v ↦
      mem_boundedPartitionFinset_iff.mpr
        ⟨(halign v).1 ▸ hD_pos v, hdeg_le v, fun x hx ↦ (hlab v x hx).2⟩
    have hx_eq := (exists_aligned_ensemble_iff_dfEquations D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr ⟨S, hS, halign, fun _ ↦ rfl⟩
    have hbox := (dfBoundedEquations_iff_forall D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr hx_eq.2
    have hcond : EnsembleSimpleCond Δ S :=
      (isSimpleEnsembleRealizable_iff_cond hdeg_le (fun v x hx ↦ (hlab v x hx).2)).mp hens
    obtain ⟨hmultiCond, heg, hgr⟩ := ensembleSimpleCond_iff.mp hcond
    obtain ⟨heven, hcross⟩ := ensembleMultigraphCond_iff.mp hmultiCond
    have hex_p : ∀ i : Fin Δ, ∃ z : ℤ,
        (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
          (ensembleCount S s : ℤ) * (s.count (i.1 + 1) : ℤ)) = 2 * z := fun i ↦ by
      obtain ⟨z, hz⟩ := (even_nat_iff_exists_int_double _).mp
        (heven (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      push_cast at hz
      exact ⟨z, hz⟩
    let bipCnt : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → ℕ := fun p l ↦
      (Finset.univ.filter fun v ↦ bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l.1 + 1).card
    have hex_bMin : ∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k' : Fin (Δ + 1)),
        ∃ b : ℤ, IsMinGateSolution (k'.1 : ℤ) (bipCnt p l : ℤ)
          (max Δ (Fintype.card (Fin n))) (min (k'.1 : ℤ) (bipCnt p l : ℤ)) b :=
      fun p l k' ↦ by
        apply exists_isMinGateSolution
        have hk'le : k'.1 ≤ Δ := Nat.le_of_lt_succ k'.isLt
        have hcnt_le : bipCnt p l ≤ Fintype.card (Fin n) := by
          simpa [bipCnt, Fintype.card_fin] using Finset.card_filter_le Finset.univ
            (fun v ↦ bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l.1 + 1)
        rw [abs_le]; constructor <;> omega
    let tVal : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 2) → Fin (Δ + 1) → ℕ :=
      fun p l k ↦ maxAtMostSum (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) l.1 k.1
    let vt : (p : OrderedFinPair Δ) → Fin (p.fst.1 + 1) → (k₀ : Fin Δ) → Fin (k₀.1 + 2) → ℤ :=
      fun p l k₀ k' ↦ ((tVal p l.castSucc ⟨k₀.1 + 1 - k'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt k₀.isLt))⟩ +
        (l.1 + 1) * min k'.1 (bipCnt p l) : ℕ) : ℤ)
    have hex_tChain : ∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k₀ : Fin Δ),
        ∃ (z : Fin (k₀.1 + 2) → ℤ) (b : Fin (k₀.1 + 1) → ℤ),
          IsMaxGateChain (Δ * Δ : ℤ) (vt p l k₀) z b ∧
          z (Fin.last (k₀.1 + 1)) = (tVal p l.succ k₀.succ : ℤ) := fun p l k₀ ↦ by
      refine (exists_isMaxGateChain_eq_iff (Δ * Δ : ℤ) (vt p l k₀) (fun k' ↦ ?_)
        (tVal p l.succ k₀.succ : ℤ)).mpr ?_
      · exact maxAtMostSum_cand_bounds (Δ := Δ) (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S)
          (bipCnt p l)
          (by simp only [Fin.val_castSucc]; have := l.isLt; have := p.fst.isLt; omega)
          (by have := k₀.isLt; omega) (by have := k'.isLt; omega)
      · symm
        calc Finset.univ.sup' Finset.univ_nonempty (vt p l k₀)
            = (((Finset.range (k₀.1 + 2)).sup (fun k' ↦
                maxAtMostSum (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) l.1
                  (k₀.1 + 1 - k') +
                (l.1 + 1) * min k' (bipCnt p l)) : ℕ) : ℤ) :=
              int_sup'_fin_eq_nat_sup_range (k₀.1 + 1) fun k' ↦
                maxAtMostSum (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) l.1
                  (k₀.1 + 1 - k') +
                (l.1 + 1) * min k' (bipCnt p l)
          _ = (tVal p l.succ k₀.succ : ℤ) := by
              rw [Nat.cast_inj]
              simpa [tVal, bipCnt] using
                (maxAtMostSum_rec (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S)
                  (show 1 ≤ l.1 + 1 by omega) (k₀.1 + 1)).symm
    let monoCntSeq : Fin Δ → ℕ → ℕ := fun i r ↦
      (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = r).card
    let ttVal : (i k₀ : Fin Δ) → Fin (i.1 + 2) → Fin (k₀.1 + 2) → ℕ :=
      fun i k₀ l m ↦ truncDPRec (monoCntSeq i) (k₀.1 + 1) l.1 m.1
    let vtt : (i k₀ : Fin Δ) → Fin (i.1 + 1) → (m₀ : Fin (k₀.1 + 1)) → Fin (m₀.1 + 2) → ℤ :=
      fun i k₀ l m₀ m' ↦ ((ttVal i k₀ l.castSucc ⟨m₀.1 + 1 - m'.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt m₀.isLt))⟩ +
        min (l.1 + 1) (k₀.1 + 1) * min m'.1 (monoCntSeq i (l.1 + 1)) : ℕ) : ℤ)
    have hex_ttChain : ∀ (i k₀ : Fin Δ) (l : Fin (i.1 + 1)) (m₀ : Fin (k₀.1 + 1)),
        ∃ (z : Fin (m₀.1 + 2) → ℤ) (b : Fin (m₀.1 + 1) → ℤ),
          IsMaxGateChain (Δ * Δ : ℤ) (vtt i k₀ l m₀) z b ∧
          z (Fin.last (m₀.1 + 1)) = (ttVal i k₀ l.succ m₀.succ : ℤ) := fun i k₀ l m₀ ↦ by
      refine (exists_isMaxGateChain_eq_iff (Δ * Δ : ℤ) (vtt i k₀ l m₀) (fun m' ↦ ?_)
        (ttVal i k₀ l.succ m₀.succ : ℤ)).mpr ?_
      · exact truncDPRec_cand_bounds (Δ := Δ) (monoCntSeq i)
          (by simp only [Fin.val_castSucc]; have := l.isLt; have := i.isLt; omega)
          (by have := m₀.isLt; have := k₀.isLt; omega) (by have := m'.isLt; omega)
      · symm
        calc Finset.univ.sup' Finset.univ_nonempty (vtt i k₀ l m₀)
            = (((Finset.range (m₀.1 + 2)).sup (fun m' ↦
                truncDPRec (monoCntSeq i) (k₀.1 + 1) l.1 (m₀.1 + 1 - m') +
                min (l.1 + 1) (k₀.1 + 1) * min m' (monoCntSeq i (l.1 + 1))) : ℕ) : ℤ) :=
              int_sup'_fin_eq_nat_sup_range (m₀.1 + 1) fun m' ↦
                truncDPRec (monoCntSeq i) (k₀.1 + 1) l.1 (m₀.1 + 1 - m') +
                min (l.1 + 1) (k₀.1 + 1) * min m' (monoCntSeq i (l.1 + 1))
          _ = (ttVal i k₀ l.succ m₀.succ : ℤ) := by
              rw [Nat.cast_inj]
              simpa [ttVal] using (truncDPRec_succ (monoCntSeq i) (k₀.1 + 1) l.1 (m₀.1 + 1)).symm
    let xAux : SimpleGraphAuxVar Δ → ℤ
      | .t p l k => (tVal p l k : ℤ)
      | .u p l k' => min (k'.1 : ℤ) (bipCnt p l : ℤ)
      | .bMin p l k' => Classical.choose (hex_bMin p l k')
      | .zMax p l k₀ r => (Classical.choose (hex_tChain p l k₀)) r.succ
      | .bMax p l k₀ r => (Classical.choose (Classical.choose_spec (hex_tChain p l k₀))) r
      | .tTrunc i k₀ l m => (ttVal i k₀ l m : ℤ)
      | .zTrunc i k₀ l m₀ r => (Classical.choose (hex_ttChain i k₀ l m₀)) r.succ
      | .bTrunc i k₀ l m₀ r => (Classical.choose (Classical.choose_spec (hex_ttChain i k₀ l m₀))) r
    let x : SimpleGraphIPVar Δ → ℤ
      | .part p => (ensembleCount S p.1 : ℤ)
      | .parity i => Classical.choose (hex_p i)
      | .aux a => xAux a
    refine ⟨x, ?_⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff]
    refine (simpleGraphIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_eq.1, hbox.1,
      fun d hd f hf ↦ hbox.2 (d, f) (Finset.mem_product.mpr ⟨hd, hf⟩),
      fun i hi j hj hij ↦ ?_, fun i ↦ ?_, fun p l k' ↦ ?_, fun p k ↦ ?_, fun p l ↦ ?_,
      fun p l k₀ ↦ ?_, fun i k₀ m ↦ ?_, fun i k₀ l ↦ ?_, fun i k₀ l m₀ ↦ ?_,
      fun p hp k ↦ ?_, fun i k ↦ ?_⟩
    · have hc := hcross i hi j hj (ne_of_lt hij)
      have hcast : (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i),
          (s.count j : ℤ) * (ensembleCount S s : ℤ)) =
          ∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = j),
            (s.count i : ℤ) * (ensembleCount S s : ℤ) := by
        have h1 := congrArg (Nat.cast : ℕ → ℤ) hc
        push_cast at h1
        simpa only [mul_comm] using h1
      rw [← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
        (fun s ↦ (s.count j : ℤ) * (ensembleCount S s : ℤ)),
        ← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
        (fun s ↦ (s.count i : ℤ) * (ensembleCount S s : ℤ))] at hcast
      exact hcast
    · have hp : (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
          (s.count (i.1 + 1) : ℤ) * (ensembleCount S s : ℤ)) = 2 * Classical.choose (hex_p i) := by
        rw [Finset.sum_congr rfl fun s _ ↦ mul_comm _ _]
        exact Classical.choose_spec (hex_p i)
      rw [← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i.1 + 1)
        (fun s ↦ (s.count (i.1 + 1) : ℤ) * (ensembleCount S s : ℤ))] at hp
      exact hp
    · have hcnt : (∑ q : BoundedPartition Δ with
            q.1.degree = p.fst.1 + 1 ∧ q.1.count (p.snd.1 + 1) = l.1 + 1, x (.part q)) =
          (bipCnt p l : ℤ) := by
        rw [sum_subtype_boundedPartition_eq
          (fun s ↦ s.degree = p.fst.1 + 1 ∧ s.count (p.snd.1 + 1) = l.1 + 1)
          (fun s ↦ (ensembleCount S s : ℤ)), ← Nat.cast_sum,
          ← card_filter_bipartiteDegLeft_eq S hS (p.fst.1 + 1) (p.snd.1 + 1) (by omega)]
      rw [hcnt]
      exact Classical.choose_spec (hex_bMin p l k')
    · simp [x, xAux, tVal]
    · simp [x, xAux, tVal]
    · have hspec := Classical.choose_spec (Classical.choose_spec (hex_tChain p l k₀))
      refine satisfies_maxChainConstraints_of_chain hspec.1 (fun k' ↦ ?_) (fun r ↦ rfl)
        (fun r ↦ rfl) hspec.2.symm
      simp only [eval_tCandExpr, vt, x, xAux, Fin.val_castLE]
      push_cast
      rfl
    · simp [x, xAux, ttVal]
    · simp [x, xAux, ttVal]
    · have hspec := Classical.choose_spec (Classical.choose_spec (hex_ttChain i k₀ l m₀))
      refine satisfies_maxChainConstraints_of_chain hspec.1 (fun m' ↦ ?_) (fun r ↦ rfl)
        (fun r ↦ rfl) hspec.2.symm
      have hcnt_eq : bipCnt ⟨i, i, le_rfl⟩ l = monoCntSeq i (l.1 + 1) := by
        simp only [bipCnt, monoCntSeq]
        congr 1; ext v
        simp [bipartiteDegLeft_apply, monoDegSeq_apply, chromaticDeg_self]
      simp only [eval_tTruncCandExpr, vtt, x, xAux, hcnt_eq, Fin.val_castLE]
      push_cast
      rfl
    · have hlt : p.fst.1 < p.snd.1 := Fin.lt_def.mp hp
      have hgr_k := hgr (p.fst.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, p.fst.isLt⟩)
        (p.snd.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, p.snd.isLt⟩)
        (by omega) (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hlhs : x (.aux (.t p (Fin.last (p.fst.1 + 1))
          (k.castLE (by omega : Δ - 1 ≤ Δ)).succ)) =
          ((∑ u : Fin n with u.1 < k.1 + 1,
            bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S
              (Tuple.sortDesc (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) u) : ℕ) : ℤ) := by
        simpa [x, xAux, tVal] using congrArg (Nat.cast : ℕ → ℤ)
          (maxAtMostSum_eq_prefixSum_sortDesc (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S)
            (bipartiteDegLeft_le (p.fst.1 + 1) (p.snd.1 + 1) S) (k.1 + 1))
      have hrhs : (∑ q : BoundedPartition Δ with q.1.degree = p.snd.1 + 1,
          (min (k.1 + 1) (q.1.count (p.fst.1 + 1)) : ℤ) * x (.part q)) =
          ((∑ w : Fin n, min (k.1 + 1) (bipartiteDegRight (p.fst.1 + 1) (p.snd.1 + 1) S w) :
            ℕ) : ℤ) := by
        simpa [x] using sum_min_bipartiteDegRight_eq S hS (p.fst.1 + 1) (p.snd.1 + 1) (k.1 + 1)
      rw [hlhs, hrhs]
      exact Int.ofNat_le.mpr hgr_k
    · have heg_k := heg (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩)
        (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
      rw [isErdosGallaiPrefix_iff_add_truncDPRec S (i.1 + 1) (k.1 + 1)] at heg_k
      have hmono_eq : bipartiteDegLeft (i.1 + 1) (i.1 + 1) S = monoDegSeq (i.1 + 1) S := by
        ext v; simp [bipartiteDegLeft_apply, monoDegSeq_apply, chromaticDeg_self]
      have hsum_eq := sum_min_monoDegSeq_eq S hS (i.1 + 1) (k.1 + 1)
      rw [← hsum_eq, ← hmono_eq, Nat.add_sub_cancel] at heg_k
      have hkZ : ((k.1 + 1 : ℕ) : ℤ) = (k.1 : ℤ) + 1 := by push_cast; rfl
      rw [hkZ] at heg_k
      simpa only [x, xAux, tVal, ttVal, monoCntSeq, hmono_eq, Fin.val_last, Fin.val_succ] using
        heg_k
  · rintro ⟨x, hx⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff] at hx
    obtain ⟨hnonneg, htot, hbox, hbip, hpar, hmin, ht0, htk0, htchain,
        htt0, httm0, httchain, hgr_ip, heg_ip⟩ :=
      (simpleGraphIP_satisfiedBy_iff D F Δ x).mp hx
    have hall := (dfBoundedEquations_iff_forall D F Δ (fun p ↦ x (.part p))).mp
      ⟨htot, fun df hdf ↦ hbox df.1 (Finset.mem_product.mp hdf).1
        df.2 (Finset.mem_product.mp hdf).2⟩
    obtain ⟨S, hS, halign, hxS⟩ :=
      (exists_aligned_ensemble_iff_dfEquations D F Δ (fun p ↦ x (.part p))).mp ⟨hnonneg, hall⟩
    have hmulti : EnsembleMultigraphCond Δ S := by
      rw [ensembleMultigraphCond_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
      · rw [Finset.mem_Icc] at hi
        let i' : Fin Δ := ⟨i - 1, by omega⟩
        have hi_eq : i'.1 + 1 = i := Nat.sub_add_cancel hi.1
        rw [even_nat_iff_exists_int_double]
        refine ⟨x (.parity i'), ?_⟩
        have hp := hpar i'
        rw [hi_eq] at hp
        have hp' : (∑ p : BoundedPartition Δ with p.1.degree = i,
            (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ)) = 2 * x (.parity i') := by
          rw [Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]] at hp
          exact hp
        rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
          (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ))] at hp'
        push_cast
        exact hp'
      · rcases lt_trichotomy i j with hlt | heq | hgt
        · have hb' : (∑ p : BoundedPartition Δ with p.1.degree = i,
              (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ)) =
              ∑ p : BoundedPartition Δ with p.1.degree = j,
                (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ) := by
            calc (∑ p : BoundedPartition Δ with p.1.degree = i,
                    (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ))
                = ∑ p : BoundedPartition Δ with p.1.degree = i,
                    (p.1.count j : ℤ) * x (.part p) :=
                  Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]
              _ = ∑ p : BoundedPartition Δ with p.1.degree = j,
                    (p.1.count i : ℤ) * x (.part p) := hbip i hi j hj hlt
              _ = ∑ p : BoundedPartition Δ with p.1.degree = j,
                    (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ) :=
                  Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]
          rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count j : ℤ)),
            sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ))] at hb'
          refine Int.ofNat_inj.mp ?_
          push_cast
          exact hb'
        · exact absurd heq hij
        · have hb' : (∑ p : BoundedPartition Δ with p.1.degree = j,
              (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ)) =
              ∑ p : BoundedPartition Δ with p.1.degree = i,
                (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ) := by
            calc (∑ p : BoundedPartition Δ with p.1.degree = j,
                    (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ))
                = ∑ p : BoundedPartition Δ with p.1.degree = j,
                    (p.1.count i : ℤ) * x (.part p) :=
                  Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]
              _ = ∑ p : BoundedPartition Δ with p.1.degree = i,
                    (p.1.count j : ℤ) * x (.part p) := hbip j hj i hi hgt
              _ = ∑ p : BoundedPartition Δ with p.1.degree = i,
                    (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ) :=
                  Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]
          rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ)),
            sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count j : ℤ))] at hb'
          refine (Int.ofNat_inj.mp ?_).symm
          push_cast
          exact hb'
    have hu_eq : ∀ (p : OrderedFinPair Δ) (l : Fin (p.fst.1 + 1)) (k' : Fin (Δ + 1)),
        x (.aux (.u p l k')) = ((min k'.1 (Finset.univ.filter fun v ↦
          bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l.1 + 1).card : ℕ) : ℤ) := by
      intro p l k'
      have hm := (hmin p l k').eq_min
      have hcnt : (∑ q : BoundedPartition Δ with
            q.1.degree = p.fst.1 + 1 ∧ q.1.count (p.snd.1 + 1) = l.1 + 1, x (.part q)) =
          ((Finset.univ.filter fun v ↦
            bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l.1 + 1).card : ℤ) := by
        rw [Finset.sum_congr rfl fun q _ ↦ hxS q, sum_subtype_boundedPartition_eq
          (fun s ↦ s.degree = p.fst.1 + 1 ∧ s.count (p.snd.1 + 1) = l.1 + 1)
          (fun s ↦ (ensembleCount S s : ℤ))]
        have hnat := card_filter_bipartiteDegLeft_eq S hS (p.fst.1 + 1) (p.snd.1 + 1)
          (show 1 ≤ l.1 + 1 by omega)
        have hnatZ := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hnatZ
        exact hnatZ.symm
      rw [hm, hcnt]
      omega
    have ht_eq : ∀ (p : OrderedFinPair Δ) (lVal : ℕ) (hl : lVal ≤ p.fst.1 + 1) (k : Fin (Δ + 1)),
        x (.aux (.t p ⟨lVal, by omega⟩ k)) =
          (maxAtMostSum (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) lVal k.1 : ℤ) := by
      intro p lVal
      induction lVal with
      | zero =>
        intro hl k
        simpa using ht0 p k
      | succ l0 ih =>
        intro hl k
        let lFin : Fin (p.fst.1 + 1) := ⟨l0, by omega⟩
        have hcast : (⟨l0 + 1, by omega⟩ : Fin (p.fst.1 + 2)) = lFin.succ := rfl
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k₀, rfl⟩
        · rw [hcast]
          simpa using htk0 p lFin
        · have hv : ∀ k' : Fin (k₀.1 + 2),
              0 ≤ (tCandExpr Δ p lFin k₀ k').eval x ∧
                (tCandExpr Δ p lFin k₀ k').eval x ≤ (Δ * Δ : ℤ) := fun k' ↦ by
            have ih' := ih (by omega) ⟨k₀.1 + 1 - k'.1,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt k₀.isLt))⟩
            have huk := hu_eq p lFin
              (k'.castLE (Nat.add_le_add_right (Nat.succ_le_of_lt k₀.isLt) 1))
            have hl0 : lFin.castSucc = ⟨l0, by omega⟩ := rfl
            simp only [eval_tCandExpr]
            rw [hl0, ih', huk]
            have hb := maxAtMostSum_cand_bounds (Δ := Δ) (l := l0) (k := k₀.1 + 1)
              (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S)
              (Finset.univ.filter fun v ↦
                bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l0 + 1).card
              (by have := p.fst.isLt; omega) (by have := k₀.isLt; omega)
              (k' := k'.1) (by have := k'.isLt; omega)
            simpa only [lFin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Fin.val_castLE] using hb
          have hsup := forall_mem_maxChainConstraints_imp (htchain p lFin k₀) hv
          let fCand : ℕ → ℕ := fun r ↦
            maxAtMostSum (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S) l0 (k₀.1 + 1 - r) +
              (l0 + 1) * min r (Finset.univ.filter fun v ↦
                bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S v = l0 + 1).card
          have hcand : ∀ k' : Fin (k₀.1 + 2),
              (tCandExpr Δ p lFin k₀ k').eval x = (fCand k'.1 : ℤ) := fun k' ↦ by
            have ih' := ih (by omega) ⟨k₀.1 + 1 - k'.1,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt k₀.isLt))⟩
            have huk := hu_eq p lFin
              (k'.castLE (Nat.add_le_add_right (Nat.succ_le_of_lt k₀.isLt) 1))
            have hl0 : lFin.castSucc = ⟨l0, by omega⟩ := rfl
            simp only [eval_tCandExpr]
            rw [hl0, ih', huk]
            simp [lFin, fCand]
          rw [hcast, hsup]
          simp_rw [hcand]
          rw [int_sup'_fin_eq_nat_sup_range (k₀.1 + 1) fCand, Nat.cast_inj]
          simpa [fCand] using (maxAtMostSum_rec (bipartiteDegLeft (p.fst.1 + 1) (p.snd.1 + 1) S)
            (show 1 ≤ l0 + 1 by omega) (k₀.1 + 1)).symm
    have htt_eq : ∀ (i k₀ : Fin Δ) (lVal : ℕ) (hl : lVal ≤ i.1 + 1) (m : Fin (k₀.1 + 2)),
        x (.aux (.tTrunc i k₀ ⟨lVal, by omega⟩ m)) =
          (truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = r).card)
            (k₀.1 + 1) lVal m.1 : ℤ) := by
      intro i k₀ lVal
      induction lVal with
      | zero =>
        intro hl m
        simpa using htt0 i k₀ m
      | succ l0 ih =>
        intro hl m
        let lFin : Fin (i.1 + 1) := ⟨l0, by omega⟩
        have hcast : (⟨l0 + 1, by omega⟩ : Fin (i.1 + 2)) = lFin.succ := rfl
        rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m₀, rfl⟩
        · rw [hcast]
          simpa using httm0 i k₀ lFin
        · have hcnt_eq : (Finset.univ.filter fun v ↦
              bipartiteDegLeft (i.1 + 1) (i.1 + 1) S v = l0 + 1).card =
              (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = l0 + 1).card := by
            congr 1; ext v
            simp [bipartiteDegLeft_apply, monoDegSeq_apply, chromaticDeg_self]
          have hv : ∀ m' : Fin (m₀.1 + 2),
              0 ≤ (tTruncCandExpr Δ i k₀ lFin m₀ m').eval x ∧
                (tTruncCandExpr Δ i k₀ lFin m₀ m').eval x ≤ (Δ * Δ : ℤ) := fun m' ↦ by
            have ih' := ih (by omega) ⟨m₀.1 + 1 - m'.1,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt m₀.isLt))⟩
            have huk := hu_eq ⟨i, i, le_rfl⟩ lFin (m'.castLE (Nat.add_le_add_right
              (Nat.le_trans (Nat.succ_le_of_lt m₀.isLt) (Nat.succ_le_of_lt k₀.isLt)) 1))
            have hl0 : lFin.castSucc = ⟨l0, by omega⟩ := rfl
            simp only [eval_tTruncCandExpr]
            rw [hl0, ih', huk, hcnt_eq]
            have hb := truncDPRec_cand_bounds (Δ := Δ)
              (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = r).card)
              (k₀ := k₀.1 + 1) (l := l0) (m := m₀.1 + 1)
              (by have := i.isLt; omega) (by have := m₀.isLt; have := k₀.isLt; omega)
              (m' := m'.1) (by have := m'.isLt; omega)
            simpa only [lFin, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_min,
              Fin.val_castLE] using hb
          have hsup := forall_mem_maxChainConstraints_imp (httchain i k₀ lFin m₀) hv
          let fCand : ℕ → ℕ := fun r ↦
            truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = r).card)
              (k₀.1 + 1) l0 (m₀.1 + 1 - r) +
              min (l0 + 1) (k₀.1 + 1) * min r (Finset.univ.filter fun v ↦
                monoDegSeq (i.1 + 1) S v = l0 + 1).card
          have hcand : ∀ m' : Fin (m₀.1 + 2),
              (tTruncCandExpr Δ i k₀ lFin m₀ m').eval x = (fCand m'.1 : ℤ) := fun m' ↦ by
            have ih' := ih (by omega) ⟨m₀.1 + 1 - m'.1,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.succ_le_of_lt m₀.isLt))⟩
            have huk := hu_eq ⟨i, i, le_rfl⟩ lFin (m'.castLE (Nat.add_le_add_right
              (Nat.le_trans (Nat.succ_le_of_lt m₀.isLt) (Nat.succ_le_of_lt k₀.isLt)) 1))
            have hl0 : lFin.castSucc = ⟨l0, by omega⟩ := rfl
            simp only [eval_tTruncCandExpr]
            rw [hl0, ih', huk, hcnt_eq]
            simp [lFin, fCand]
          rw [hcast, hsup]
          simp_rw [hcand]
          rw [int_sup'_fin_eq_nat_sup_range (m₀.1 + 1) fCand, Nat.cast_inj]
          simpa [fCand] using (truncDPRec_succ
            (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq (i.1 + 1) S v = r).card)
            (k₀.1 + 1) l0 (m₀.1 + 1)).symm
    have heg_cond : ∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
        SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k := by
      intro i hi k hk
      rw [Finset.mem_Icc] at hi hk
      let i' : Fin Δ := ⟨i - 1, by omega⟩
      let k' : Fin Δ := ⟨k - 1, by omega⟩
      have hi_eq : i'.1 + 1 = i := Nat.sub_add_cancel hi.1
      have hk_eq : k'.1 + 1 = k := Nat.sub_add_cancel hk.1
      rw [← hi_eq, ← hk_eq, isErdosGallaiPrefix_iff_add_truncDPRec]
      have h1 := ht_eq ⟨i', i', le_rfl⟩ (i'.1 + 1) le_rfl k'.succ
      have h2 := htt_eq i' k' (i'.1 + 1) le_rfl (Fin.last (k'.1 + 1))
      have hmono_eq : bipartiteDegLeft (i'.1 + 1) (i'.1 + 1) S = monoDegSeq (i'.1 + 1) S := by
        ext v; simp [bipartiteDegLeft_apply, monoDegSeq_apply, chromaticDeg_self]
      have hineq := heg_ip i' k'
      have hsum_eq : (∑ q : BoundedPartition Δ with q.1.degree = i'.1 + 1,
            (min (k'.1 + 1) (q.1.count (i'.1 + 1)) : ℤ) * x (.part q)) =
          ((∑ v : Fin n, min (k'.1 + 1) (monoDegSeq (i'.1 + 1) S v) : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl fun q _ ↦ by rw [hxS q]]
        exact sum_min_monoDegSeq_eq S hS (i'.1 + 1) (k'.1 + 1)
      have hlast_i : Fin.last (i'.1 + 1) = ⟨i'.1 + 1, Nat.lt_succ_self _⟩ := rfl
      have h1' : x (.aux (.t ⟨i', i', le_rfl⟩ (Fin.last (i'.1 + 1)) k'.succ)) =
          (maxAtMostSum (monoDegSeq (i'.1 + 1) S) (i'.1 + 1) (k'.1 + 1) : ℤ) := by
        rw [hlast_i, h1, hmono_eq]; rfl
      have h2' : x (.aux (.tTrunc i' k' (Fin.last (i'.1 + 1)) (Fin.last (k'.1 + 1)))) =
          (truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq (i'.1 + 1) S v = r).card)
            (k'.1 + 1) (i'.1 + 1) (k'.1 + 1) : ℤ) := by
        rw [hlast_i, h2]; rfl
      rw [← h1', ← h2', ← hsum_eq]
      exact hineq
    have hgr_lt : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
        ∀ k ∈ Finset.Icc 1 (Δ - 1),
          (∑ u : Fin n with u.1 < k,
            bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
            ∑ w : Fin n, min k (bipartiteDegRight i j S w) := by
      intro i hi j hj hij k hk
      rw [Finset.mem_Icc] at hi hj hk
      let i' : Fin Δ := ⟨i - 1, by omega⟩
      let j' : Fin Δ := ⟨j - 1, by omega⟩
      let p : OrderedFinPair Δ := ⟨i', j', by simp [Fin.le_def, i', j']; omega⟩
      let k' : Fin (Δ - 1) := ⟨k - 1, by omega⟩
      have hi_eq : p.fst.1 + 1 = i := Nat.sub_add_cancel hi.1
      have hj_eq : p.snd.1 + 1 = j := Nat.sub_add_cancel hj.1
      have hk_eq : k'.1 + 1 = k := Nat.sub_add_cancel hk.1
      have hp_lt : p.fst < p.snd := by simp [Fin.lt_def, p, i', j']; omega
      have h1 := ht_eq p (p.fst.1 + 1) le_rfl (k'.castLE (by omega : Δ - 1 ≤ Δ)).succ
      have hpre := maxAtMostSum_eq_prefixSum_sortDesc (bipartiteDegLeft i j S)
        (bipartiteDegLeft_le i j S) k
      have hlast_p : Fin.last (p.fst.1 + 1) = ⟨p.fst.1 + 1, Nat.lt_succ_self _⟩ := rfl
      have h1' : x (.aux (.t p (Fin.last (p.fst.1 + 1))
          (k'.castLE (by omega : Δ - 1 ≤ Δ)).succ)) =
          ((∑ u : Fin n with u.1 < k,
            bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u) : ℕ) : ℤ) := by
        rw [hlast_p, h1, hi_eq, hj_eq]
        change (maxAtMostSum (bipartiteDegLeft i j S) i (k'.1 + 1) : ℤ) = _
        rw [hk_eq, hpre]
      have hkZ : (k'.1 : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hk_eq
      have hsum_eq : (∑ q : BoundedPartition Δ with q.1.degree = p.snd.1 + 1,
            (min (k'.1 + 1) (q.1.count (p.fst.1 + 1)) : ℤ) * x (.part q)) =
          ((∑ w : Fin n, min k (bipartiteDegRight i j S w) : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl fun q _ ↦ by rw [hxS q], hi_eq, hj_eq, hkZ]
        exact sum_min_bipartiteDegRight_eq S hS i j k
      have hineq := hgr_ip p hp_lt k'
      rw [h1', hsum_eq] at hineq
      exact Int.ofNat_le.mp hineq
    have hcond : EnsembleSimpleCond Δ S :=
      ensembleSimpleCond_of_ordered_galeRyser hS hmulti heg_cond hgr_lt
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
    have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
    exact (isSimpleDFRealizable_iff_exists_aligned_ensemble D F).mpr
      ⟨S, halign, (isSimpleEnsembleRealizable_iff_cond hdeg_le hlab_le).mpr hcond⟩

/-- Simple-graph `(D, F)` IP feasibility equivalence on an arbitrary finite vertex type `V`. -/
theorem isSimpleDFRealizable_iff_simpleGraphIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsSimpleDFRealizable D F ↔ (simpleGraphIP D F Δ).IsFeasible := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hip : simpleGraphIP (D ∘ e) (F ∘ e) Δ = simpleGraphIP D F Δ := by
    simp only [simpleGraphIP, Fintype.card_fin, dfPairCount_comp_equiv]
  rw [isSimpleDFRealizable_iff_fin D F,
    isSimpleDFRealizable_iff_simpleGraphIP (D ∘ e) (F ∘ e) Δ
      (fun i ↦ hD_pos (e i)) (fun i ↦ hD_le (e i)), hip]

/-- Simple-graph `(D, F)` IP feasibility equivalence specialized to `Δ = Finset.univ.sup D`. -/
theorem isSimpleDFRealizable_iff_simpleGraphIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hD_pos : ∀ v, 1 ≤ D v) :
    IsSimpleDFRealizable D F ↔ (simpleGraphIP D F (Finset.univ.sup D)).IsFeasible :=
  isSimpleDFRealizable_iff_simpleGraphIP_of_fintype D F (Finset.univ.sup D) hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

end Equivalence

end Papers.arxiv_2109_12993
