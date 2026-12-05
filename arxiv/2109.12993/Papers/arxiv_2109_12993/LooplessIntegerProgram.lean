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

/-!
# Loopless Multigraph Integer Programming Feasibility (Theorem 18)

Formalization of the loopless multigraph `(D, F)` integer programming characterization
(Section 4, Theorem 18, `main.tex:549-574`) from Uroš Čibej, Aaron Li, István Miklós, Sohaib
Nasir, and Varun Srikanth, *Constructing bounded degree graphs with prescribed degree and
neighbor degree sequences* (`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Variable index types & cardinality bounds**: `LooplessIPAuxVar`, `looplessIPAuxVarEquiv`,
  `card_looplessIPVar_aux`, `card_looplessIPVar_aux_eq`, `LooplessIPVar`, `looplessIPVarEquiv`,
  `card_looplessIPVar`.
- **Loopless multigraph `(D, F)` IP**: `looplessMultigraphIP`,
  `length_looplessMultigraphIP_constraints`, `looplessMultigraphIP_constraints_length`,
  `looplessMultigraphIP_satisfiedBy_iff`.
- **Main equivalence theorems**: `isLooplessDFRealizable_iff_looplessMultigraphIP`,
  `isLooplessDFRealizable_iff_looplessMultigraphIP_of_fintype`,
  `isLooplessDFRealizable_iff_looplessMultigraphIP_sup`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 4):
- Theorem 18 (`main.tex:549-574`), eqs. `eq:lmg-forced-bipartite`, `eq:lmg-parity`,
  `eq:max-degree-lp`, and `eq:lmg-fesability`: `LooplessIPVar`, `card_looplessIPVar_aux`,
  `looplessMultigraphIP`, `isLooplessDFRealizable_iff_looplessMultigraphIP`,
  `isLooplessDFRealizable_iff_looplessMultigraphIP_of_fintype`,
  `isLooplessDFRealizable_iff_looplessMultigraphIP_sup`.

## Formalization Notes

- Since `BoundedPartition Δ` restricts to positive-degree partitions (`h(λ) ≥ 1`,
  `main.tex:207`), `isLooplessDFRealizable_iff_looplessMultigraphIP` and
  `isLooplessDFRealizable_iff_looplessMultigraphIP_of_fintype` make `∀ v, 1 ≤ D v` and
  `∀ v, D v ≤ Δ` explicit, and `isLooplessDFRealizable_iff_looplessMultigraphIP_sup` makes
  `∀ v, 1 ≤ D v` explicit.
- In `main.tex:550`, the auxiliary count `r = ∑_{i=1}^Δ (4i - 2)` counts the total number of
  `z` and `b` variables combined (`2i - 1` `z`-variables and `2i - 1` `b`-variables per degree
  `i`), rather than `r` `z`-variables and `r` `b`-variables separately.
-/

public section

namespace Papers.arxiv_2109_12993

universe u

/-! ### 1. Variable Index Types and Exact `2 * Δ ^ 2` Auxiliary Count -/

section Variables

/-- Auxiliary `min`/`max`-gate variable index type for `looplessMultigraphIP`: for each degree
`i + 1 ∈ [1, Δ]`, `i + 1` min-gate pairs `(zMin, bMin)` and `i` max-gate pairs `(zMax, bMax)`. -/
inductive LooplessIPAuxVar (Δ : ℕ) : Type where
  | zMin : (i : Fin Δ) → Fin (i.1 + 1) → LooplessIPAuxVar Δ
  | bMin : (i : Fin Δ) → Fin (i.1 + 1) → LooplessIPAuxVar Δ
  | zMax : (i : Fin Δ) → Fin i.1 → LooplessIPAuxVar Δ
  | bMax : (i : Fin Δ) → Fin i.1 → LooplessIPAuxVar Δ
  deriving DecidableEq

/-- Canonical equivalence decomposing `LooplessIPAuxVar Δ` into four sigma types. -/
def looplessIPAuxVarEquiv (Δ : ℕ) :
    LooplessIPAuxVar Δ ≃
      (Σ i : Fin Δ, Fin (i.1 + 1)) ⊕ (Σ i : Fin Δ, Fin (i.1 + 1)) ⊕
      (Σ i : Fin Δ, Fin i.1) ⊕ (Σ i : Fin Δ, Fin i.1) where
  toFun
    | .zMin i k => Sum.inl ⟨i, k⟩
    | .bMin i k => Sum.inr (Sum.inl ⟨i, k⟩)
    | .zMax i r => Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩))
    | .bMax i r => Sum.inr (Sum.inr (Sum.inr ⟨i, r⟩))
  invFun
    | Sum.inl ⟨i, k⟩ => .zMin i k
    | Sum.inr (Sum.inl ⟨i, k⟩) => .bMin i k
    | Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩)) => .zMax i r
    | Sum.inr (Sum.inr (Sum.inr ⟨i, r⟩)) => .bMax i r
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, r⟩ | ⟨i, r⟩ <;> rfl

/-- Explicit `Fintype` instance on `LooplessIPAuxVar Δ`. -/
instance instFintypeLooplessIPAuxVar (Δ : ℕ) : Fintype (LooplessIPAuxVar Δ) :=
  Fintype.ofEquiv _ (looplessIPAuxVarEquiv Δ).symm

private lemma sum_fin_succ_eq_sum_Icc (Δ : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin Δ, f (i.1 + 1)) = ∑ i ∈ Finset.Icc 1 Δ, f i := by
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i.1, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_four_mul_sub_two (Δ : ℕ) :
    ∑ i ∈ Finset.Icc 1 Δ, (4 * i - 2) = 2 * Δ ^ 2 := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Δ + 1), ih]
    simp only [pow_two, Nat.add_mul, Nat.mul_add, mul_one, one_mul]
    omega

/-- Exact auxiliary variable count `∑ i ∈ Finset.Icc 1 Δ, (4 * i - 2)` matching `main.tex:550`. -/
theorem card_looplessIPVar_aux (Δ : ℕ) :
    Fintype.card (LooplessIPAuxVar Δ) = ∑ i ∈ Finset.Icc 1 Δ, (4 * i - 2) := by
  rw [Fintype.card_congr (looplessIPAuxVarEquiv Δ), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum :
      (∑ i : Fin Δ, (i.1 + 1)) +
        ((∑ i : Fin Δ, (i.1 + 1)) + ((∑ i : Fin Δ, i.1) + ∑ i : Fin Δ, i.1)) =
        ∑ i : Fin Δ, (4 * (i.1 + 1) - 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  rw [hsum]
  exact sum_fin_succ_eq_sum_Icc Δ fun x ↦ 4 * x - 2

/-- Closed form `2 * Δ ^ 2` for the auxiliary variable count in `looplessMultigraphIP`. -/
theorem card_looplessIPVar_aux_eq (Δ : ℕ) :
    Fintype.card (LooplessIPAuxVar Δ) = 2 * Δ ^ 2 :=
  (card_looplessIPVar_aux Δ).trans (sum_Icc_four_mul_sub_two Δ)

/-- Variable index type for the loopless multigraph `(D, F)` integer program (Theorem 18,
`main.tex:550`): stub-star partition counts `x_λ`, parity variables `p_i`, and `min`/`max`-gate
auxiliary variables `zMin`, `bMin`, `zMax`, `bMax`. -/
inductive LooplessIPVar (Δ : ℕ) : Type where
  | part : BoundedPartition Δ → LooplessIPVar Δ
  | parity : Fin Δ → LooplessIPVar Δ
  | zMin : (i : Fin Δ) → Fin (i.1 + 1) → LooplessIPVar Δ
  | bMin : (i : Fin Δ) → Fin (i.1 + 1) → LooplessIPVar Δ
  | zMax : (i : Fin Δ) → Fin i.1 → LooplessIPVar Δ
  | bMax : (i : Fin Δ) → Fin i.1 → LooplessIPVar Δ
  deriving DecidableEq

/-- Canonical equivalence decomposing `LooplessIPVar Δ` into partition, parity, and auxiliary
variables. -/
def looplessIPVarEquiv (Δ : ℕ) :
    LooplessIPVar Δ ≃ BoundedPartition Δ ⊕ Fin Δ ⊕ LooplessIPAuxVar Δ where
  toFun
    | .part p => Sum.inl p
    | .parity i => Sum.inr (Sum.inl i)
    | .zMin i k => Sum.inr (Sum.inr (.zMin i k))
    | .bMin i k => Sum.inr (Sum.inr (.bMin i k))
    | .zMax i r => Sum.inr (Sum.inr (.zMax i r))
    | .bMax i r => Sum.inr (Sum.inr (.bMax i r))
  invFun
    | Sum.inl p => .part p
    | Sum.inr (Sum.inl i) => .parity i
    | Sum.inr (Sum.inr (.zMin i k)) => .zMin i k
    | Sum.inr (Sum.inr (.bMin i k)) => .bMin i k
    | Sum.inr (Sum.inr (.zMax i r)) => .zMax i r
    | Sum.inr (Sum.inr (.bMax i r)) => .bMax i r
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with p | i | (⟨i, k⟩ | ⟨i, k⟩ | ⟨i, r⟩ | ⟨i, r⟩) <;> rfl

/-- Explicit `Fintype` instance on `LooplessIPVar Δ`. -/
instance instFintypeLooplessIPVar (Δ : ℕ) : Fintype (LooplessIPVar Δ) :=
  Fintype.ofEquiv _ (looplessIPVarEquiv Δ).symm

/-- Total number of IP variables in `LooplessIPVar Δ`. -/
theorem card_looplessIPVar (Δ : ℕ) :
    Fintype.card (LooplessIPVar Δ) =
      (boundedPartitionFinset Δ).card + Δ + 2 * Δ ^ 2 := by
  rw [Fintype.card_congr (looplessIPVarEquiv Δ), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, card_looplessIPVar_aux_eq, add_assoc]
  have hbp : Fintype.card (BoundedPartition Δ) = (boundedPartitionFinset Δ).card := by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext s
    simp [mem_boundedPartitionFinset_iff]
  rw [hbp]

private def varElim {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α) (f₂ : Fin Δ → α)
    (f₃ : (i : Fin Δ) → Fin (i.1 + 1) → α) (f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ : (i : Fin Δ) → Fin i.1 → α) (f₆ : (i : Fin Δ) → Fin i.1 → α) :
    LooplessIPVar Δ → α
  | .part p => f₁ p
  | .parity i => f₂ i
  | .zMin i k => f₃ i k
  | .bMin i k => f₄ i k
  | .zMax i r => f₅ i r
  | .bMax i r => f₆ i r

@[simp] private lemma varElim_part {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (p : BoundedPartition Δ) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.part p) = f₁ p := rfl

@[simp] private lemma varElim_parity {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (i : Fin Δ) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.parity i) = f₂ i := rfl

@[simp] private lemma varElim_zMin {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (i : Fin Δ) (k : Fin (i.1 + 1)) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.zMin i k) = f₃ i k := rfl

@[simp] private lemma varElim_bMin {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (i : Fin Δ) (k : Fin (i.1 + 1)) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.bMin i k) = f₄ i k := rfl

@[simp] private lemma varElim_zMax {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (i : Fin Δ) (r : Fin i.1) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.zMax i r) = f₅ i r := rfl

@[simp] private lemma varElim_bMax {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ f₄ : (i : Fin Δ) → Fin (i.1 + 1) → α)
    (f₅ f₆ : (i : Fin Δ) → Fin i.1 → α) (i : Fin Δ) (r : Fin i.1) :
    varElim f₁ f₂ f₃ f₄ f₅ f₆ (.bMax i r) = f₆ i r := rfl

private lemma sum_looplessIPVar {Δ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : LooplessIPVar Δ → M) :
    (∑ v : LooplessIPVar Δ, f v) =
      (∑ p : BoundedPartition Δ, f (.part p)) +
        (∑ i : Fin Δ, f (.parity i)) +
        (∑ i : Fin Δ, ∑ k : Fin (i.1 + 1), f (.zMin i k)) +
        (∑ i : Fin Δ, ∑ k : Fin (i.1 + 1), f (.bMin i k)) +
        (∑ i : Fin Δ, ∑ r : Fin i.1, f (.zMax i r)) +
        (∑ i : Fin Δ, ∑ r : Fin i.1, f (.bMax i r)) := by
  let e : LooplessIPVar Δ ≃
      BoundedPartition Δ ⊕ Fin Δ ⊕
        (Σ i : Fin Δ, Fin (i.1 + 1)) ⊕ (Σ i : Fin Δ, Fin (i.1 + 1)) ⊕
        (Σ i : Fin Δ, Fin i.1) ⊕ (Σ i : Fin Δ, Fin i.1) :=
    (looplessIPVarEquiv Δ).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (looplessIPAuxVarEquiv Δ)))
  rw [← Equiv.sum_comp e.symm f]
  simp [e, looplessIPAuxVarEquiv, looplessIPVarEquiv, Fintype.sum_sigma, add_assoc]

end Variables

/-! ### 2. Loopless Multigraph IP Construction and Constraint Characterization -/

section LooplessIP

private def sumPartExpr (Δ : ℕ) : AffineExpr (LooplessIPVar Δ) :=
  ⟨varElim (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_sumPartExpr {Δ : ℕ} (x : LooplessIPVar Δ → ℤ) :
    (sumPartExpr Δ).eval x = ∑ p : BoundedPartition Δ, x (.part p) := by
  simp [sumPartExpr, AffineExpr.eval_mk, sum_looplessIPVar]

private def dfBucketExpr (Δ d f : ℕ) : AffineExpr (LooplessIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = d ∧ p.1.labelSum = f then 1 else 0)
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_dfBucketExpr {Δ d f : ℕ} (x : LooplessIPVar Δ → ℤ) :
    (dfBucketExpr Δ d f).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x (.part p) := by
  simp [dfBucketExpr, AffineExpr.eval_mk, sum_looplessIPVar, Finset.sum_filter]

private def colorHalfDegExpr (Δ i j : ℕ) : AffineExpr (LooplessIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_colorHalfDegExpr {Δ i j : ℕ} (x : LooplessIPVar Δ → ℤ) :
    (colorHalfDegExpr Δ i j).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (.part p) := by
  simp [colorHalfDegExpr, AffineExpr.eval_mk, sum_looplessIPVar, Finset.sum_filter, ite_mul]

private def twoParityExpr (Δ : ℕ) (i : Fin Δ) : AffineExpr (LooplessIPVar Δ) :=
  ⟨varElim (fun _ ↦ 0) (fun j ↦ if j = i then 2 else 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_twoParityExpr {Δ : ℕ} (i : Fin Δ) (x : LooplessIPVar Δ → ℤ) :
    (twoParityExpr Δ i).eval x = 2 * x (.parity i) := by
  simp [twoParityExpr, AffineExpr.eval_mk, sum_looplessIPVar, ite_mul]

private def cntExpr (Δ : ℕ) (i : Fin Δ) (k : Fin (i.1 + 1)) : AffineExpr (LooplessIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = i.1 + 1 ∧ p.1.count (i.1 + 1) = k.1 + 1 then 1 else 0)
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_cntExpr {Δ : ℕ} (i : Fin Δ) (k : Fin (i.1 + 1))
    (x : LooplessIPVar Δ → ℤ) :
    (cntExpr Δ i k).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1 ∧ p.1.count (i.1 + 1) = k.1 + 1,
        x (.part p) := by
  simp [cntExpr, AffineExpr.eval_mk, sum_looplessIPVar, Finset.sum_filter]

private def candExpr (Δ : ℕ) (i : Fin Δ) (k : Fin (i.1 + 1)) : AffineExpr (LooplessIPVar Δ) :=
  affineScale (k.1 + 1 : ℤ) (AffineExpr.ofVar (.zMin i k))

@[simp] private lemma eval_candExpr {Δ : ℕ} (i : Fin Δ) (k : Fin (i.1 + 1))
    (x : LooplessIPVar Δ → ℤ) :
    (candExpr Δ i k).eval x = x (.zMin i k) * (k.1 + 1 : ℤ) := by
  simp [candExpr, mul_comm]

private def looplessPrefixExpr (Δ : ℕ) (i : Fin Δ) :
    Fin (i.1 + 1) → AffineExpr (LooplessIPVar Δ) :=
  Fin.cases (candExpr Δ i 0) (fun r ↦ AffineExpr.ofVar (.zMax i r))

@[simp] private lemma eval_looplessPrefixExpr {Δ : ℕ} (i : Fin Δ) (s : Fin (i.1 + 1))
    (x : LooplessIPVar Δ → ℤ) :
    (looplessPrefixExpr Δ i s).eval x =
      Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)) s := by
  refine Fin.cases ?_ (fun r ↦ ?_) s
  · simp [looplessPrefixExpr]
  · simp [looplessPrefixExpr]

/-- Integer programming feasibility problem for loopless multigraph `(D, F)` realizations with
degree bound `Δ` (Theorem 18, `main.tex:549-574`). -/
noncomputable def looplessMultigraphIP {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (LooplessIPVar Δ) where
  constraints :=
    ((Finset.univ : Finset (BoundedPartition Δ)).toList.map fun p ↦
      (AffineExpr.ofConst (LooplessIPVar Δ) 0).leConstraint (AffineExpr.ofVar (.part p))) ++
    affineEq (sumPartExpr Δ) (AffineExpr.ofConst (LooplessIPVar Δ) (Fintype.card V)) ++
    ((Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ)).toList.flatMap fun df ↦
      affineEq (dfBucketExpr Δ df.1 df.2)
        (AffineExpr.ofConst (LooplessIPVar Δ) (dfPairCount D F df.1 df.2 : ℤ))) ++
    ((strictPairs Δ).toList.flatMap fun ij ↦
      affineEq (colorHalfDegExpr Δ ij.1 ij.2) (colorHalfDegExpr Δ ij.2 ij.1)) ++
    ((List.finRange Δ).flatMap fun i ↦
      affineEq (colorHalfDegExpr Δ (i.1 + 1) (i.1 + 1)) (twoParityExpr Δ i)) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange (i.1 + 1)).flatMap fun k ↦
        minGateConstraints (AffineExpr.ofConst (LooplessIPVar Δ) 1) (cntExpr Δ i k)
          (max 1 (Fintype.card V)) (.zMin i k) (.bMin i k)) ++
    ((List.finRange Δ).flatMap fun i ↦
      (List.finRange i.1).flatMap fun r ↦
        maxGateConstraints
          (looplessPrefixExpr Δ i r.castSucc) (candExpr Δ i r.succ)
          ((i.1 + 1 : ℤ)) (.zMax i r) (.bMax i r)) ++
    ((List.finRange Δ).map fun i ↦
      (affineScale 2 (looplessPrefixExpr Δ i (Fin.last i.1))).leConstraint
        (colorHalfDegExpr Δ (i.1 + 1) (i.1 + 1)))

private lemma sum_map_finRange_mul {Δ : ℕ} (c : ℕ) (f : Fin Δ → ℕ) :
    ((List.finRange Δ).map fun i ↦ f i * c).sum = (∑ i : Fin Δ, f i) * c := by
  have h1 : ((List.finRange Δ).map fun i ↦ f i * c) = List.ofFn (fun i : Fin Δ ↦ f i * c) := by
    rw [← List.ofFn_id, List.map_ofFn]; rfl
  rw [h1, List.sum_ofFn, Finset.sum_mul]

/-- Exact constraint count of `looplessMultigraphIP D F Δ`, depending solely on `Δ`. -/
theorem length_looplessMultigraphIP_constraints {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    (looplessMultigraphIP D F Δ).constraints.length =
      (boundedPartitionFinset Δ).card + 2 + 2 * (Δ * (Δ * Δ)) +
        2 * (strictPairs Δ).card + 3 * Δ + 6 * Δ ^ 2 := by
  have hbp : Fintype.card (BoundedPartition Δ) = (boundedPartitionFinset Δ).card := by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext s
    simp [mem_boundedPartitionFinset_iff]
  have hcard_aux := card_looplessIPVar_aux_eq Δ
  simp only [Fintype.card_congr (looplessIPAuxVarEquiv Δ), Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin] at hcard_aux
  simp only [looplessMultigraphIP, List.length_append, List.length_map, List.length_flatMap,
    Finset.length_toList, Finset.card_univ, hbp, length_affineEq, List.map_const',
    List.sum_replicate, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
    List.length_finRange, length_minGateConstraints, length_maxGateConstraints]
  simp only [sum_map_finRange_mul]
  omega

/-- The constraint count of `looplessMultigraphIP D F Δ` is independent of the vertex set and
sequences `(D, F)`. -/
theorem looplessMultigraphIP_constraints_length {V V' : Type*} [Fintype V] [Fintype V']
    (D F : V → ℕ) (D' F' : V' → ℕ) (Δ : ℕ) :
    (looplessMultigraphIP D F Δ).constraints.length =
      (looplessMultigraphIP D' F' Δ).constraints.length := by
  rw [length_looplessMultigraphIP_constraints, length_looplessMultigraphIP_constraints]

/-- Explicit characterization of integer assignments satisfying `looplessMultigraphIP D F Δ`. -/
theorem looplessMultigraphIP_satisfiedBy_iff {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ)
    (x : LooplessIPVar Δ → ℤ) :
    (looplessMultigraphIP D F Δ).SatisfiedBy x ↔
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
      (∀ i : Fin Δ, ∀ k : Fin (i.1 + 1),
        IsMinGateSolution 1
          (∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1 ∧ p.1.count (i.1 + 1) = k.1 + 1,
            x (.part p))
          (max 1 (Fintype.card V)) (x (.zMin i k)) (x (.bMin i k))) ∧
      (∀ i : Fin Δ,
        IsMaxGateChain (i.1 + 1 : ℤ)
          (fun k : Fin (i.1 + 1) ↦ x (.zMin i k) * (k.1 + 1 : ℤ))
          (Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)))
          (fun r ↦ x (.bMax i r))) ∧
      (∀ i : Fin Δ,
        2 * Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)) (Fin.last i.1) ≤
          ∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1,
            (p.1.count (i.1 + 1) : ℤ) * x (.part p)) := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, looplessMultigraphIP, List.mem_append,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_flatMap,
    List.mem_finRange]
  constructor
  · intro hall
    refine ⟨?_, ?_, fun d hd f hf ↦ ?_, fun i hi j hj hij ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · intro p
      have hc := hall _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨(d, f), Finset.mem_product.mpr ⟨hd, hf⟩, hc⟩))))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, j), mem_strictPairs_iff.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
           (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hij⟩, hc⟩)))))
      simpa using hc
    · have hc := (forall_mem_affineEq_iff _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hc⟩))))
      simpa using hc
    · have hc := (forall_mem_minGateConstraints_iff _ _ _ _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inl (Or.inr ⟨i, k, hc⟩)))
      simpa using hc
    · rw [isMaxGateChain_iff]
      refine ⟨by simp, fun r ↦ ?_⟩
      have hc := (forall_mem_maxGateConstraints_iff _ _ _ _ _ x).mp fun c hc ↦
        hall c (Or.inl (Or.inr ⟨i, r, hc⟩))
      simpa using hc
    · have hc := hall _ (Or.inr ⟨i, rfl⟩)
      simpa using hc
  · rintro ⟨hnonneg, htot, hbox, hbip, hpar, hmin, hmax, hfeas⟩ c hc
    rcases hc with (((((((⟨p, rfl⟩ | hc) | ⟨df, hdf, hc⟩) | ⟨ij, hij, hc⟩) | ⟨i, hc⟩) |
        ⟨i, k, hc⟩) | ⟨i, r, hc⟩) | ⟨i, rfl⟩)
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
      simpa using hmin i k
    · refine (forall_mem_maxGateConstraints_iff _ _ _ _ _ x).mpr ?_ c hc
      have hgate := (isMaxGateChain_iff.mp (hmax i)).2 r
      simpa using hgate
    · simpa using hfeas i

end LooplessIP

/-! ### 3. Loopless Multigraph `(D, F)` IP Equivalence (`Theorem 18`) -/

section Equivalence

/-- Loopless multigraph `(D, F)` IP feasibility equivalence (`main.tex:549-574`): for
`D F : Fin n → ℕ` with `1 ≤ D v ≤ Δ`, `(D, F)` is loopless multigraph realizable if and only if
`looplessMultigraphIP D F Δ` is feasible. -/
theorem isLooplessDFRealizable_iff_looplessMultigraphIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsLooplessDFRealizable D F ↔ (looplessMultigraphIP D F Δ).IsFeasible := by
  classical
  rw [IPFeasibilityProblem.isFeasible_iff]
  constructor
  · intro hreal
    obtain ⟨S, halign, hens⟩ := (isLooplessDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    obtain ⟨β, G, _, hG⟩ := isLooplessEnsembleRealizable_iff.mp hens
    have hmulti : IsMultigraphEnsembleRealizable S :=
      isMultigraphEnsembleRealizable_iff.mpr ⟨β, G, hG⟩
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦ (halign v).1.le.trans (hD_le v)
    obtain ⟨hlab, _, hmc⟩ := ensembleMultigraphCondUnbounded_bounds hdeg_le
      ((isMultigraphEnsembleRealizable_iff_unbounded S).mp hmulti)
    have hS : ∀ v, S v ∈ boundedPartitionFinset Δ := fun v ↦
      mem_boundedPartitionFinset_iff.mpr
        ⟨(halign v).1 ▸ hD_pos v, hdeg_le v, fun x hx ↦ (hlab v x hx).2⟩
    have hx_eq := (exists_aligned_ensemble_iff_dfEquations D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr ⟨S, hS, halign, fun _ ↦ rfl⟩
    have hbox := (dfBoundedEquations_iff_forall D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr hx_eq.2
    have hcond : EnsembleLooplessCond Δ S :=
      (isLooplessEnsembleRealizable_iff_cond hdeg_le (fun v x hx ↦ (hlab v x hx).2)).mp hens
    obtain ⟨heven, hcross⟩ := ensembleMultigraphCond_iff.mp (ensembleLooplessCond_iff.mp hcond).1
    have hex_p : ∀ i : Fin Δ, ∃ z : ℤ,
        (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
          (ensembleCount S s : ℤ) * (s.count (i.1 + 1) : ℤ)) = 2 * z := fun i ↦ by
      obtain ⟨z, hz⟩ := (even_nat_iff_exists_int_double _).mp
        (heven (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      push_cast at hz
      exact ⟨z, hz⟩
    have hex_circuit : ∀ i : Fin Δ,
        ∃ (u bMin : Fin (i.1 + 1) → ℤ) (z : Fin (i.1 + 1) → ℤ) (bMax : Fin i.1 → ℤ),
          (∀ k : Fin (i.1 + 1),
            IsMinGateSolution 1
              (∑ p ∈ (boundedPartitionFinset Δ).filter
                (fun p ↦ p.degree = i.1 + 1 ∧ p.count (i.1 + 1) = k.1 + 1),
                (ensembleCount S p : ℤ))
              (max 1 (Fintype.card (Fin n))) (u k) (bMin k)) ∧
          IsMaxGateChain (i.1 + 1 : ℤ)
            (fun k : Fin (i.1 + 1) ↦ u k * (k.1 + 1 : ℤ)) z bMax ∧
          2 * z (Fin.last i.1) ≤
            ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i.1 + 1),
              (ensembleCount S p : ℤ) * (p.count (i.1 + 1) : ℤ) := fun i ↦ by
      have hdom := (ensembleLooplessCond_iff.mp hcond).2 (i.1 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← sup_monoDegSeq_eq_sup_partition S hS (i.1 + 1)] at hdom
      simpa using (looplessMaxGateCircuit_iff (show 1 ≤ i.1 + 1 by omega) S hS).mpr hdom
    let uW : (i : Fin Δ) → Fin (i.1 + 1) → ℤ := fun i ↦ Classical.choose (hex_circuit i)
    let bMinW : (i : Fin Δ) → Fin (i.1 + 1) → ℤ :=
      fun i ↦ Classical.choose (Classical.choose_spec (hex_circuit i))
    let zW : (i : Fin Δ) → Fin (i.1 + 1) → ℤ :=
      fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_circuit i)))
    let bMaxW : (i : Fin Δ) → Fin i.1 → ℤ := fun i ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hex_circuit i))))
    have hW : ∀ i : Fin Δ,
        (∀ k : Fin (i.1 + 1),
          IsMinGateSolution 1
            (∑ p ∈ (boundedPartitionFinset Δ).filter
              (fun p ↦ p.degree = i.1 + 1 ∧ p.count (i.1 + 1) = k.1 + 1),
              (ensembleCount S p : ℤ))
            (max 1 (Fintype.card (Fin n))) (uW i k) (bMinW i k)) ∧
        IsMaxGateChain (i.1 + 1 : ℤ)
          (fun k : Fin (i.1 + 1) ↦ uW i k * (k.1 + 1 : ℤ)) (zW i) (bMaxW i) ∧
        2 * zW i (Fin.last i.1) ≤
          ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i.1 + 1),
            (ensembleCount S p : ℤ) * (p.count (i.1 + 1) : ℤ) := fun i ↦
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hex_circuit i))))
    let x : LooplessIPVar Δ → ℤ := fun v ↦ match v with
      | .part p => (ensembleCount S p.1 : ℤ)
      | .parity i => Classical.choose (hex_p i)
      | .zMin i k => uW i k
      | .bMin i k => bMinW i k
      | .zMax i r => zW i r.succ
      | .bMax i r => bMaxW i r
    refine ⟨x, ?_⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff]
    refine (looplessMultigraphIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_eq.1, hbox.1,
      fun d hd f hf ↦ hbox.2 (d, f) (Finset.mem_product.mpr ⟨hd, hf⟩),
      fun i hi j hj hij ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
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
    · rw [sum_subtype_boundedPartition_eq
        (fun s ↦ s.degree = i.1 + 1 ∧ s.count (i.1 + 1) = k.1 + 1)
        (fun s ↦ (ensembleCount S s : ℤ))]
      exact (hW i).1 k
    · have hz_eq : Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)) = zW i := by
        ext s; refine Fin.cases ?_ (fun r ↦ rfl) s
        simpa [x] using (isMaxGateChain_iff.mp (hW i).2.1).1.symm
      rw [hz_eq]
      exact (hW i).2.1
    · have hz_eq : Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)) = zW i := by
        ext s; refine Fin.cases ?_ (fun r ↦ rfl) s
        simpa [x] using (isMaxGateChain_iff.mp (hW i).2.1).1.symm
      rw [congrFun hz_eq (Fin.last i.1),
        sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i.1 + 1)
          (fun s ↦ (s.count (i.1 + 1) : ℤ) * (ensembleCount S s : ℤ))]
      rw [Finset.sum_congr rfl fun s _ ↦ mul_comm _ _]
      exact (hW i).2.2
  · rintro ⟨x, hx⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff] at hx
    obtain ⟨hnonneg, htot, hbox, hbip, hpar, hmin, hmax, hfeas⟩ :=
      (looplessMultigraphIP_satisfiedBy_iff D F Δ x).mp hx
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
    have hS_fin : ∀ v, S v ∈ boundedPartitionFinset Δ := fun v ↦ hS v
    have hdom : ∀ i : Fin Δ,
        2 * (Finset.univ.sup fun v ↦ monoDegSeq (i.1 + 1) S v) ≤
          ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i.1 + 1),
            ensembleCount S p * p.count (i.1 + 1) := fun i ↦ by
      refine (looplessMaxGateCircuit_iff (show 1 ≤ i.1 + 1 by omega) S hS_fin).mp ?_
      refine ⟨fun k ↦ x (.zMin i k), fun k ↦ x (.bMin i k),
        Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)), fun r ↦ x (.bMax i r),
        fun k ↦ ?_, ?_, ?_⟩
      · rw [← sum_subtype_boundedPartition_eq
          (fun s ↦ s.degree = i.1 + 1 ∧ s.count (i.1 + 1) = k.1 + 1)
          (fun s ↦ (ensembleCount S s : ℤ))]
        simpa only [hxS] using hmin i k
      · simpa using hmax i
      · rw [← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i.1 + 1)
          (fun s ↦ (ensembleCount S s : ℤ) * (s.count (i.1 + 1) : ℤ))]
        have hfi : 2 * Fin.cases (x (.zMin i 0)) (fun r ↦ x (.zMax i r)) (Fin.last (i.1 + 1 - 1)) ≤
            ∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1,
              (ensembleCount S p.1 : ℤ) * (p.1.count (i.1 + 1) : ℤ) := by
          have hf0 := hfeas i
          rw [Finset.sum_congr rfl fun p _ ↦ by rw [hxS p, mul_comm]] at hf0
          exact hf0
        exact hfi
    have hcond : EnsembleLooplessCond Δ S := by
      rw [ensembleLooplessCond_iff]
      refine ⟨hmulti, ?_⟩
      rw [forall_mem_Icc_one_iff_fin]
      intro i
      rw [← sup_monoDegSeq_eq_sup_partition S hS_fin (i.1 + 1)]
      exact hdom i
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
    have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
    exact (isLooplessDFRealizable_iff_exists_aligned_ensemble D F).mpr
      ⟨S, halign, (isLooplessEnsembleRealizable_iff_cond hdeg_le hlab_le).mpr hcond⟩

/-- Loopless multigraph `(D, F)` IP feasibility equivalence on an arbitrary finite type `V`. -/
theorem isLooplessDFRealizable_iff_looplessMultigraphIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsLooplessDFRealizable D F ↔ (looplessMultigraphIP D F Δ).IsFeasible := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hip : looplessMultigraphIP (D ∘ e) (F ∘ e) Δ = looplessMultigraphIP D F Δ := by
    simp only [looplessMultigraphIP, Fintype.card_fin, dfPairCount_comp_equiv]
  rw [isLooplessDFRealizable_iff_fin D F,
    isLooplessDFRealizable_iff_looplessMultigraphIP (D ∘ e) (F ∘ e) Δ
      (fun i ↦ hD_pos (e i)) (fun i ↦ hD_le (e i)), hip]

/-- Loopless multigraph `(D, F)` IP feasibility equivalence specialized to
`Δ = Finset.univ.sup D`. -/
theorem isLooplessDFRealizable_iff_looplessMultigraphIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hD_pos : ∀ v, 1 ≤ D v) :
    IsLooplessDFRealizable D F ↔ (looplessMultigraphIP D F (Finset.univ.sup D)).IsFeasible :=
  isLooplessDFRealizable_iff_looplessMultigraphIP_of_fintype D F (Finset.univ.sup D) hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

end Equivalence

end Papers.arxiv_2109_12993
