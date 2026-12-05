module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13803.CliffordDuality
public import Papers.arxiv_2103_13803.Defs
public import Papers.arxiv_2103_13803.Scalor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Intersections of Co-centric Conics in GAC

Formalization of Section 3.1 (``, lines 478–776) of Anna Derevianko
and Petr Vašík, *"Solver-free optimal control for Linear Dynamical Switched System by means of
Geometric Algebra"* (`arXiv:2103.13803v1`), under standard Lean axioms:

* `linePairIPNS`, contractions, `gacDual_linePair_bridge`, `inter_ipnsSet_eq_inter_linePairIPNS`.
* General Richter-Gebert rank-1 separation (`\eqref{matrix_decompose}`, lines 511–539):
  `decompSkewMatrix`, `decompMatrix`, `AllTwoByTwoMinorsZero`,
  `decompMatrix_allMinorsZero_factor`, `decompMatrix_rank1_line_separation_iff`, and
  `inter_ipnsSet_origin_eq_union`.
* Examples 1–3 (``, Fig. ``, ``):
  exact 4-point intersections, circle duality, CRA point-pair splitting (`ex3_pointPair_split`),
  and statement-discrepancy counterexamples (lines 643, 654–658, 714–715, 755, 756, 760).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

open Matrix

/-! ## 1. Degenerate Line-Pair Conic and Clifford Duality Bridge -/

/-- The IPNS vector of the degenerate conic $(E_1 \wedge E_2)^* \wedge \bar{n}_+$ obtained from
two conics $E_1, E_2 \in \mathbb{R}^{5,3}$ by eliminating the $n_+$ infinity term via contraction
with the origin $\bar{n}_+$ (`sws_plain.tex`, lines 494–498, 628–629). -/
def linePairIPNS (E₁ E₂ : ConicSpace) : ConicSpace := (E₂ 5) • E₁ - (E₁ 5) • E₂
theorem linePairIPNS_def (E₁ E₂ : ConicSpace) :
    linePairIPNS E₁ E₂ = (E₂ 5) • E₁ - (E₁ 5) • E₂ := by rfl
@[simp] theorem linePairIPNS_apply (E₁ E₂ : ConicSpace) (i : Fin 8) :
    linePairIPNS E₁ E₂ i = E₂ 5 * E₁ i - E₁ 5 * E₂ i := by rfl

theorem gacInner_nBarPlus_left (v : ConicSpace) : gacInner nBarPlus v = -v 5 := by
  rw [gacInner_def]; simp

theorem gacBilin_nBarPlus_apply (v : ConicSpace) : gacBilin nBarPlus v = -v 5 := by
  rw [gacBilin_apply, gacInner_nBarPlus_left]

/-- On 1-vectors $u, v \in \mathbb{R}^{5,3}$, `gacOuter` agrees with `gacWedge`. -/
theorem gacOuter_ιGAC_ιGAC_eq_gacWedge (u v : ConicSpace) :
    gacOuter (ιGAC u) (ιGAC v) = gacWedge u v := by
  rw [gacOuter_ιGAC_ιGAC, gacWedge_def]

/-- In `GAC` ($\mathbb{G}_{5,3}$), left contraction of $E_1 \wedge E_2 =
\frac{1}{2}(\iota(E_1)\iota(E_2) - \iota(E_2)\iota(E_1))$ by $\bar{n}_+ \cdot (-)$ equals
$\iota(\mathrm{linePairIPNS}(E_1, E_2))$ (`sws_plain.tex`, line 497). -/
theorem contractLeft_nBarPlus_wedge_eq_linePairIPNS (E₁ E₂ : ConicSpace) :
    CliffordAlgebra.contractLeft (gacBilin nBarPlus)
      ((1 / 2 : ℝ) • (ιGAC E₁ * ιGAC E₂ - ιGAC E₂ * ιGAC E₁)) =
      ιGAC (linePairIPNS E₁ E₂) := by
  have hmul : ∀ u v : ConicSpace,
      CliffordAlgebra.contractLeft (gacBilin nBarPlus) (ιGAC u * ιGAC v) =
        (-u 5) • ιGAC v - (-v 5) • ιGAC u := fun u v => by
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      gacBilin_nBarPlus_apply, gacBilin_nBarPlus_apply, ← Algebra.commutes, ← Algebra.smul_def]
  rw [map_smul, map_sub, hmul E₁ E₂, hmul E₂ E₁, linePairIPNS_def, map_sub, map_smul, map_smul]
  module

theorem contractLeft_nBarPlus_gacOuter_eq_linePairIPNS (E₁ E₂ : ConicSpace) :
    CliffordAlgebra.contractLeft (gacBilin nBarPlus) (gacOuter (ιGAC E₁) (ιGAC E₂)) =
      ιGAC (linePairIPNS E₁ E₂) := by
  rw [gacOuter_ιGAC_ιGAC]; exact contractLeft_nBarPlus_wedge_eq_linePairIPNS E₁ E₂

/-- Pseudoscalar duality bridge (`\eqref{duality}`, `sws_plain.tex`, line 497):
$((E_1 \wedge E_2)^* \wedge \bar{n}_+)^* = -\iota(\mathrm{linePairIPNS}(E_1, E_2))$ and
$(E_1 \wedge E_2)^* \wedge \bar{n}_+ = (\iota(\mathrm{linePairIPNS}(E_1, E_2)))^*$. -/
theorem gacDual_linePair_bridge (E₁ E₂ : ConicSpace) :
    gacDual (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nBarPlus)) =
      -ιGAC (linePairIPNS E₁ E₂) ∧
    gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nBarPlus) =
      gacDual (ιGAC (linePairIPNS E₁ E₂)) := by
  have h1 : gacDual (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nBarPlus)) =
      -ιGAC (linePairIPNS E₁ E₂) := by
    rw [gacDual_gacOuter_gacDual_gacOuter_nBarPlus, linePairIPNS_def, ← map_neg, neg_sub]
  exact ⟨h1, neg_inj.mp (by simpa [gacDual_gacDual, gacDual_neg] using congrArg gacDual h1)⟩

/-- OPNS/IPNS incidence equivalence for $(E_1 \wedge E_2)^* \wedge \bar{n}_+$
(`sws_plain.tex`, lines 288, 497). -/
theorem gacOuter_gacEmbed_linePair_opns_eq_zero_iff (E₁ E₂ : ConicSpace) (p : ℝ × ℝ) :
    gacOuter (gacEmbed p)
        (gacOuter (gacDual (gacOuter (ιGAC E₁) (ιGAC E₂))) (ιGAC nBarPlus)) = 0 ↔
      p ∈ ipnsSet (linePairIPNS E₁ E₂) := by
  rw [(gacDual_linePair_bridge E₁ E₂).2, gacOuter_gacEmbed_gacDual_eq_zero_iff]

/-- The $n_+$ component (index 5) of `linePairIPNS E₁ E₂` always vanishes. -/
theorem linePairIPNS_five (E₁ E₂ : ConicSpace) : linePairIPNS E₁ E₂ 5 = 0 := by simp; ring

/-- Inner product of any embedded point $\mathcal{C}(p)$ with `linePairIPNS E₁ E₂`. -/
theorem gacInner_conicEmbed_linePairIPNS (p : ℝ × ℝ) (E₁ E₂ : ConicSpace) :
    gacInner (conicEmbed p) (linePairIPNS E₁ E₂) =
      E₂ 5 * gacInner (conicEmbed p) E₁ - E₁ 5 * gacInner (conicEmbed p) E₂ := by
  rw [linePairIPNS_def, gacInner_sub_right, gacInner_smul_right, gacInner_smul_right]

/-- The degenerate conic `linePairIPNS E₁ E₂` always passes through the origin $(0, 0)$
(`sws_plain.tex`, lines 497, 644). -/
theorem origin_mem_ipnsSet_linePairIPNS (E₁ E₂ : ConicSpace) :
    (0, 0) ∈ ipnsSet (linePairIPNS E₁ E₂) := by
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]; simp; ring

/-- Every common intersection point of $E_1$ and $E_2$ lies on `linePairIPNS E₁ E₂`
(`sws_plain.tex`, lines 494–498, 644). -/
theorem inter_ipnsSet_subset_linePairIPNS (E₁ E₂ : ConicSpace) :
    ipnsSet E₁ ∩ ipnsSet E₂ ⊆ ipnsSet (linePairIPNS E₁ E₂) := fun p ⟨hp1, hp2⟩ => by
  rw [mem_ipnsSet_iff] at hp1 hp2 ⊢; rw [gacInner_conicEmbed_linePairIPNS, hp1, hp2]; ring

/-- Whenever $E_1$ does not pass through the origin ($E_1 5 \neq 0$), intersecting $E_1$ with
`linePairIPNS E₁ E₂` recovers `ipnsSet E₁ ∩ ipnsSet E₂`. -/
theorem inter_ipnsSet_eq_inter_linePairIPNS {E₁ E₂ : ConicSpace} (h15 : E₁ 5 ≠ 0) :
    ipnsSet E₁ ∩ ipnsSet E₂ = ipnsSet E₁ ∩ ipnsSet (linePairIPNS E₁ E₂) := by
  ext p; simp only [Set.mem_inter_iff, mem_ipnsSet_iff, gacInner_conicEmbed_linePairIPNS]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [h1, h2]; ring⟩, fun ⟨h1, hL⟩ => ?_⟩
  rw [h1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hL; exact ⟨h1, hL.resolve_left h15⟩

/-- When $E_1, E_2$ are origin-centered ($E_1 3 = E_1 4 = E_2 3 = E_2 4 = 0$), the $3 \times 3$
conic matrix of `linePairIPNS E₁ E₂` has vanishing third row and column (`sws_plain.tex`,
line 637). -/
theorem conicMatrix_linePairIPNS_last_row_col_zero {E₁ E₂ : ConicSpace}
    (h13 : E₁ 3 = 0) (h14 : E₁ 4 = 0) (h23 : E₂ 3 = 0) (h24 : E₂ 4 = 0) (i : Fin 3) :
    conicMatrix (linePairIPNS E₁ E₂) i 2 = 0 ∧
      conicMatrix (linePairIPNS E₁ E₂) 2 i = 0 := by
  rw [conicMatrix_def]; fin_cases i <;> simp [linePairIPNS_apply, h13, h14, h23, h24]; ring

/-- For origin-centered conics $E_1, E_2$, the IPNS polynomial of `linePairIPNS E₁ E₂` is the
pure homogeneous binary quadratic form $q_{11} x^2 + 2 q_{12} x y + q_{22} y^2$ (`sws_plain.tex`,
lines 637–643). -/
theorem gacInner_conicEmbed_linePairIPNS_eq_homogeneous_quad {E₁ E₂ : ConicSpace}
    (h13 : E₁ 3 = 0) (h14 : E₁ 4 = 0) (h23 : E₂ 3 = 0) (h24 : E₂ 4 = 0) (p : ℝ × ℝ) :
    gacInner (conicEmbed p) (linePairIPNS E₁ E₂) =
      conicMatrix (linePairIPNS E₁ E₂) 0 0 * p.1 ^ 2 +
        2 * conicMatrix (linePairIPNS E₁ E₂) 0 1 * p.1 * p.2 +
        conicMatrix (linePairIPNS E₁ E₂) 1 1 * p.2 ^ 2 := by
  rw [gacInner_conicEmbed_eq_poly, conicMatrix_def]
  simp only [linePairIPNS_apply, h13, h14, h23, h24, of_apply, cons_val', cons_val_zero,
    cons_val_one]; ring

/-! ## 2. Richter-Gebert Rank-1 Line-Pair Decomposition (`\eqref{matrix_decompose}`) -/

/-- Skew-symmetric perturbing matrix $P(\tau, \mu, \lambda)$ in `\eqref{matrix_decompose}`
(`sws_plain.tex`, line 517). -/
def decompSkewMatrix (τ μ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, τ, -μ; -τ, 0, -lam; μ, lam, 0]
theorem decompSkewMatrix_def (τ μ lam : ℝ) :
    decompSkewMatrix τ μ lam = !![0, τ, -μ; -τ, 0, -lam; μ, lam, 0] := by rfl

/-- **Equation (10)** (`\eqref{matrix_decompose}`, `sws_plain.tex`, lines 515–518): perturbed
conic matrix $N = Q + P(\tau, \mu, \lambda)$ separating a degenerate conic into two lines. -/
def decompMatrix (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ μ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Q + decompSkewMatrix τ μ lam
theorem decompMatrix_def (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ μ lam : ℝ) :
    decompMatrix Q τ μ lam = Q + decompSkewMatrix τ μ lam := by rfl

theorem decompSkewMatrix_transpose (τ μ lam : ℝ) :
    (decompSkewMatrix τ μ lam)ᵀ = -decompSkewMatrix τ μ lam := by
  ext i j; fin_cases i <;> fin_cases j <;> (rw [decompSkewMatrix_def]; simp)

@[simp]
theorem dotProduct_decompSkewMatrix_mulVec (τ μ lam : ℝ) (X : Fin 3 → ℝ) :
    dotProduct X ((decompSkewMatrix τ μ lam).mulVec X) = 0 := by
  rw [decompSkewMatrix_def]; simp only [dotProduct, mulVec, Fin.sum_univ_three]
  change X 0 * (0 * X 0 + τ * X 1 + -μ * X 2) + X 1 * (-τ * X 0 + 0 * X 1 + -lam * X 2) +
    X 2 * (μ * X 0 + lam * X 1 + 0 * X 2) = 0; ring

theorem dotProduct_decompMatrix_mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) (τ μ lam : ℝ)
    (X : Fin 3 → ℝ) :
    dotProduct X ((decompMatrix Q τ μ lam).mulVec X) = dotProduct X (Q.mulVec X) := by
  rw [decompMatrix_def, add_mulVec, dotProduct_add, dotProduct_decompSkewMatrix_mulVec, add_zero]

/-- Vanishing of the three principal $2 \times 2$ minors of $N = Q + P(\tau, \mu, \lambda)$ for a
symmetric matrix $Q$ (`sws_plain.tex`, lines 520–524). -/
theorem decompMatrix_principal_minors_zero_iff {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm)
    (τ μ lam : ℝ) :
    let N := decompMatrix Q τ μ lam
    ((N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 ↔ τ ^ 2 = -(Q 0 0 * Q 1 1 - Q 0 1 ^ 2)) ∧
     (N 0 0 * N 2 2 - N 0 2 * N 2 0 = 0 ↔ μ ^ 2 = -(Q 0 0 * Q 2 2 - Q 0 2 ^ 2)) ∧
     (N 1 1 * N 2 2 - N 1 2 * N 2 1 = 0 ↔ lam ^ 2 = -(Q 1 1 * Q 2 2 - Q 1 2 ^ 2))) := by
  dsimp only; rw [decompMatrix_def, decompSkewMatrix_def]
  change ((Q 0 0 + 0) * (Q 1 1 + 0) - (Q 0 1 + τ) * (Q 1 0 + -τ) = 0 ↔ _) ∧
    ((Q 0 0 + 0) * (Q 2 2 + 0) - (Q 0 2 + -μ) * (Q 2 0 + μ) = 0 ↔ _) ∧
    ((Q 1 1 + 0) * (Q 2 2 + 0) - (Q 1 2 + -lam) * (Q 2 1 + lam) = 0 ↔ _)
  rw [hQ.apply 0 1, hQ.apply 0 2, hQ.apply 1 2]
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Rank-at-most-1 condition on $N \in M_3(\mathbb{R})$: every $2 \times 2$ minor of $N$ vanishes
(`sws_plain.tex`, line 520). -/
def AllTwoByTwoMinorsZero (N : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ a b c d : Fin 3, N a b * N c d - N a d * N c b = 0
theorem allTwoByTwoMinorsZero_def (N : Matrix (Fin 3) (Fin 3) ℝ) :
    AllTwoByTwoMinorsZero N = (∀ a b c d : Fin 3, N a b * N c d - N a d * N c b = 0) := by rfl
theorem allTwoByTwoMinorsZero_iff (N : Matrix (Fin 3) (Fin 3) ℝ) :
    AllTwoByTwoMinorsZero N ↔ ∀ a b c d : Fin 3, N a b * N c d - N a d * N c b = 0 := Iff.rfl

/-- **General Rank-1 Quadratic Form Factorization**: when $N = \mathrm{decompMatrix}(Q, \tau,
\mu, \lambda)$ has all $2 \times 2$ minors zero, multiplying $X^T Q X$ by any entry $N_{a, b}$
(diagonal or off-diagonal) factors as row $a$ times column $b$ evaluated on $X$. -/
theorem decompMatrix_allMinorsZero_factor {Q : Matrix (Fin 3) (Fin 3) ℝ} {τ μ lam : ℝ}
    (hN : AllTwoByTwoMinorsZero (decompMatrix Q τ μ lam)) (a b : Fin 3) (X : Fin 3 → ℝ) :
    let N := decompMatrix Q τ μ lam
    N a b * dotProduct X (Q.mulVec X) =
      dotProduct (fun j => N a j) X * dotProduct (fun i => N i b) X := by
  dsimp only; rw [← dotProduct_decompMatrix_mulVec Q τ μ lam X]
  have hm := fun i j : Fin 3 => sub_eq_zero.mp (hN a b i j)
  simp only [dotProduct, mulVec, Fin.sum_univ_three]
  linear_combination (X 0 * X 0) * hm 0 0 + (X 0 * X 1) * hm 0 1 + (X 0 * X 2) * hm 0 2 +
    (X 1 * X 0) * hm 1 0 + (X 1 * X 1) * hm 1 1 + (X 1 * X 2) * hm 1 2 +
    (X 2 * X 0) * hm 2 0 + (X 2 * X 1) * hm 2 1 + (X 2 * X 2) * hm 2 2

/-- **General Richter-Gebert Rank-1 Line Separation** (`\eqref{matrix_decompose}`,
`sws_plain.tex`, lines 520–539): if $N = \mathrm{decompMatrix}(\mathrm{conicMatrix}(v), \tau,
\mu, \lambda)$ has all $2 \times 2$ minors zero and $N_{a,b} \neq 0$, then `ipnsSet v` separates
as the union of the two CRA lines from row $a$ and column $b$ of $N$. -/
theorem decompMatrix_rank1_line_separation_iff {v : ConicSpace} {τ μ lam : ℝ}
    (hN : AllTwoByTwoMinorsZero (decompMatrix (conicMatrix v) τ μ lam))
    {a b : Fin 3} (hab : decompMatrix (conicMatrix v) τ μ lam a b ≠ 0) (p : ℝ × ℝ) :
    let N := decompMatrix (conicMatrix v) τ μ lam
    p ∈ ipnsSet v ↔
      p ∈ ipnsSet (craLineIPNS (N a 0) (N a 1) (-N a 2)) ∨
        p ∈ ipnsSet (craLineIPNS (N 0 b) (N 1 b) (-N 2 b)) := by
  dsimp only
  have hmul0 : ∀ r : ℝ, decompMatrix (conicMatrix v) τ μ lam a b * r = 0 ↔ r = 0 := fun r => by
    rw [mul_eq_zero, or_iff_right hab]
  rw [mem_ipnsSet_iff, ← homogVec_conicMatrix_quad, ← hmul0,
    decompMatrix_allMinorsZero_factor hN a b (homogVec p), mul_eq_zero,
    mem_ipnsSet_craLineIPNS_iff, mem_ipnsSet_craLineIPNS_iff]
  simp only [dotProduct, Fin.sum_univ_three, homogVec_zero, homogVec_one, homogVec_two,
    mul_one, sub_neg_eq_add]

/-- When a symmetric $3 \times 3$ matrix $Q$ has vanishing last row and column, setting $\mu =
\lambda = 0$ and $\tau^2 = -(q_{11} q_{22} - q_{12}^2)$ makes every $2 \times 2$ minor of
`decompMatrix Q τ 0 0` vanish. -/
theorem allTwoByTwoMinorsZero_decompMatrix_of_last_zero {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.IsSymm) (hrow : ∀ j : Fin 3, Q 2 j = 0) (hcol : ∀ i : Fin 3, Q i 2 = 0)
    {τ : ℝ} (hτ : τ ^ 2 = -(Q 0 0 * Q 1 1 - Q 0 1 ^ 2)) :
    AllTwoByTwoMinorsZero (decompMatrix Q τ 0 0) := by
  have h01 : decompMatrix Q τ 0 0 0 0 * decompMatrix Q τ 0 0 1 1 =
      decompMatrix Q τ 0 0 0 1 * decompMatrix Q τ 0 0 1 0 :=
    sub_eq_zero.mp (((decompMatrix_principal_minors_zero_iff hQ τ 0 0).1).2 hτ)
  have hN2r : ∀ j : Fin 3, decompMatrix Q τ 0 0 2 j = 0 := fun j => by
    fin_cases j <;> simp [decompMatrix_def, decompSkewMatrix_def, hrow]
  have hN2c : ∀ i : Fin 3, decompMatrix Q τ 0 0 i 2 = 0 := fun i => by
    fin_cases i <;> simp [decompMatrix_def, decompSkewMatrix_def, hcol]
  have hsub : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := fun i hi => by fin_cases i <;> simp_all
  intro a b c d
  by_cases ha : a = 2; · simp [ha, hN2r]
  by_cases hb : b = 2; · simp [hb, hN2c]
  by_cases hc : c = 2; · simp [hc, hN2r]
  by_cases hd : d = 2; · simp [hd, hN2c]
  rcases hsub a ha with rfl | rfl <;> rcases hsub b hb with rfl | rfl <;>
    rcases hsub c hc with rfl | rfl <;> rcases hsub d hd with rfl | rfl <;>
    linarith [h01, mul_comm (decompMatrix Q τ 0 0 1 0) (decompMatrix Q τ 0 0 0 1),
      mul_comm (decompMatrix Q τ 0 0 1 1) (decompMatrix Q τ 0 0 0 0)]

/-- Combining `inter_ipnsSet_eq_inter_linePairIPNS` and `decompMatrix_rank1_line_separation_iff`:
if $E_1 5 \neq 0$, $N = \mathrm{decompMatrix}(\mathrm{conicMatrix}(\mathrm{linePairIPNS}(E_1,
E_2)), \tau, \mu, \lambda)$ has all $2 \times 2$ minors zero, and $N_{a,b} \neq 0$, then
`ipnsSet E₁ ∩ ipnsSet E₂` decomposes as the union of `ipnsSet E₁` intersected with the two
separated CRA lines. -/
theorem inter_ipnsSet_origin_eq_union {E₁ E₂ : ConicSpace} (h15 : E₁ 5 ≠ 0) {τ μ lam : ℝ}
    (hN : AllTwoByTwoMinorsZero (decompMatrix (conicMatrix (linePairIPNS E₁ E₂)) τ μ lam))
    {a b : Fin 3} (hab : decompMatrix (conicMatrix (linePairIPNS E₁ E₂)) τ μ lam a b ≠ 0) :
    let N := decompMatrix (conicMatrix (linePairIPNS E₁ E₂)) τ μ lam
    ipnsSet E₁ ∩ ipnsSet E₂ =
      (ipnsSet E₁ ∩ ipnsSet (craLineIPNS (N a 0) (N a 1) (-N a 2))) ∪
        (ipnsSet E₁ ∩ ipnsSet (craLineIPNS (N 0 b) (N 1 b) (-N 2 b))) := by
  dsimp only; rw [inter_ipnsSet_eq_inter_linePairIPNS h15]; ext p
  simp only [Set.mem_inter_iff, Set.mem_union, decompMatrix_rank1_line_separation_iff hN hab p]
  tauto

/-- When $\tau^2 = -(q_{11} q_{22} - q_{12}^2)$, the first row and column of
`decompMatrix Q τ 0 0` factor $q_{11} x^2 + 2 q_{12} x y + q_{22} y^2$ (`sws_plain.tex`,
lines 537–539). -/
theorem decompMatrix_origin_factor_identity (q₁₁ q₁₂ q₂₂ τ x y : ℝ)
    (hτ : τ ^ 2 = -(q₁₁ * q₂₂ - q₁₂ ^ 2)) :
    q₁₁ * (q₁₁ * x ^ 2 + 2 * q₁₂ * x * y + q₂₂ * y ^ 2) =
      (q₁₁ * x + (q₁₂ + τ) * y) * (q₁₁ * x + (q₁₂ - τ) * y) := by
  linear_combination y ^ 2 * hτ

/-- Binary form specialization of Richter-Gebert line separation (`sws_plain.tex`, lines 520–539)
for $q_{11} \neq 0$ and $\tau^2 = -(q_{11} q_{22} - q_{12}^2)$. -/
theorem line_separation_mem_ipnsSet_craLineIPNS_iff {q₁₁ q₁₂ q₂₂ τ : ℝ} (hq₁₁ : q₁₁ ≠ 0)
    (hτ : τ ^ 2 = -(q₁₁ * q₂₂ - q₁₂ ^ 2)) (p : ℝ × ℝ) :
    q₁₁ * p.1 ^ 2 + 2 * q₁₂ * p.1 * p.2 + q₂₂ * p.2 ^ 2 = 0 ↔
      p ∈ ipnsSet (craLineIPNS q₁₁ (q₁₂ + τ) 0) ∨
        p ∈ ipnsSet (craLineIPNS q₁₁ (q₁₂ - τ) 0) := by
  rw [mem_ipnsSet_craLineIPNS_iff, mem_ipnsSet_craLineIPNS_iff, sub_zero, sub_zero, ← mul_eq_zero,
    ← decompMatrix_origin_factor_identity q₁₁ q₁₂ q₂₂ τ p.1 p.2 hτ, mul_eq_zero]
  simp [hq₁₁]

/-! ## 3. Example 1 (``): Two Co-centric Ellipses -/

/-- Basis expansion of `conicIPNS` from its coordinate projections. -/
theorem conicIPNS_eq_basis_sum (vBarP vBarM vBarX v1 v2 vP : ℝ) :
    conicIPNS vBarP vBarM vBarX v1 v2 vP =
      vBarP • nBarPlus + vBarM • nBarMinus + vBarX • nBarCross +
        v1 • e1 + v2 • e2 + vP • nPlus := by
  ext i; fin_cases i <;> simp

/-- Basis expansion of `craEmbed (x, y)`. -/
theorem craEmbed_eq_basis_sum (x y : ℝ) :
    craEmbed (x, y) =
      nBarPlus + x • e1 + y • e2 + ((1 / 2) * (x ^ 2 + y ^ 2)) • nPlus := by
  ext i; have hi := congr_fun (conicEmbed_eq_craEmbed_add x y) i
  rw [conicEmbed_eq_basis_sum] at hi; simp only [Pi.add_apply] at hi ⊢; linarith

private theorem ipnsSet_smul_local {c : ℝ} (hc : c ≠ 0) (v : ConicSpace) :
    ipnsSet (c • v) = ipnsSet v := by
  ext p; simp [mem_ipnsSet_iff, gacInner_smul_right, hc]

/-- Normalized IPNS vector of an origin-centered ellipse with semi-axes $a, b$ and rotation
angle $\theta$, from `\eqref{ellipse_IPNS}` (`sws_plain.tex`, lines 348–352) at $(0, 0)$. -/
def originEllipseIPNS (a b θ : ℝ) : ConicSpace :=
  let α := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)
  let β := 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)
  conicIPNS 1 (-(α * Real.cos (2 * θ))) (-(α * Real.sin (2 * θ))) 0 0 (-(1 / 2 : ℝ) * β)
theorem originEllipseIPNS_def (a b θ : ℝ) :
    originEllipseIPNS a b θ =
      conicIPNS 1 (-(((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)) * Real.cos (2 * θ)))
        (-(((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)) * Real.sin (2 * θ))) 0 0
        (-(1 / 2 : ℝ) * (2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2))) := by rfl

/-- When $\theta = 0$ and $a, b \neq 0$, `originEllipseIPNS a b 0` defines the same IPNS locus as
`ellipseIPNS a b 0 0 0`. -/
theorem ipnsSet_originEllipseIPNS_zero_eq_ellipseIPNS {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ipnsSet (originEllipseIPNS a b 0) = ipnsSet (ellipseIPNS a b 0 0 0) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha; have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hab : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb))
  rw [← ipnsSet_smul_local hab (ellipseIPNS a b 0 0 0), smul_ellipseIPNS_origin_zero hab]; ext p
  rw [mem_ipnsSet_axisAlignedEllipseIPNS_iff ha hb, mem_ipnsSet_iff, originEllipseIPNS_def,
    gacInner_conicEmbed_eq_poly]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five, mul_zero, Real.cos_zero, Real.sin_zero, mul_one]
  rw [div_add_div _ _ ha2 hb2, div_eq_iff (mul_ne_zero ha2 hb2)]
  constructor <;> intro h <;> field_simp [hab] at h ⊢ <;> linarith

/-- First ellipse $Ell1$ of Example 1 (``, lines 589, 607). -/
def ell1Ex1 : ConicSpace := originEllipseIPNS 2 4 0

/-- Second ellipse $Ell2$ of Example 1 (``, lines 589, 609). -/
def ell2Ex1 : ConicSpace := originEllipseIPNS 4 2 (Real.pi / 6)

theorem ipnsSet_ell1Ex1_eq_ellipseIPNS :
    ipnsSet ell1Ex1 = ipnsSet (ellipseIPNS 2 4 0 0 0) :=
  ipnsSet_originEllipseIPNS_zero_eq_ellipseIPNS (by norm_num) (by norm_num)

/-- IPNS representation of $Ell1$ in Example 1 (`sws_plain.tex`, line 607). -/
theorem ell1Ex1_eq : ell1Ex1 = nBarPlus + (3 / 5 : ℝ) • nBarMinus - (16 / 5 : ℝ) • nPlus := by
  rw [ell1Ex1, originEllipseIPNS_def, conicIPNS_eq_basis_sum]; norm_num; module

/-- IPNS representation of $Ell2$ in Example 1 (`sws_plain.tex`, line 609). -/
theorem ell2Ex1_eq :
    ell2Ex1 = nBarPlus - (3 / 10 : ℝ) • nBarMinus -
      (3 * Real.sqrt 3 / 10 : ℝ) • nBarCross - (16 / 5 : ℝ) • nPlus := by
  have hangle : (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 := by ring
  rw [ell2Ex1, originEllipseIPNS_def, hangle, Real.cos_pi_div_three, Real.sin_pi_div_three,
    conicIPNS_eq_basis_sum]; norm_num; module

/-- IPNS representation of `linePairIPNS ell1Ex1 ell2Ex1` in Example 1 (L629). -/
theorem linePairIPNS_ex1_eq :
    linePairIPNS ell1Ex1 ell2Ex1 =
      -(72 / 25 : ℝ) • nBarMinus - (24 * Real.sqrt 3 / 25 : ℝ) • nBarCross := by
  have h15 : ell1Ex1 5 = -(16 / 5 : ℝ) := by rw [ell1Ex1_eq]; simp
  have h25 : ell2Ex1 5 = -(16 / 5 : ℝ) := by rw [ell2Ex1_eq]; simp
  rw [linePairIPNS_def, h15, h25, ell1Ex1_eq, ell2Ex1_eq]; module

/-- Conic matrix of the degenerate line-pair conic in Example 1 (`sws_plain.tex`, line 637). -/
theorem conicMatrix_linePairIPNS_ex1 :
    conicMatrix (linePairIPNS ell1Ex1 ell2Ex1) =
      !![36 / 25, 12 * Real.sqrt 3 / 25, 0;
         12 * Real.sqrt 3 / 25, -(36 / 25), 0; 0, 0, 0] := by
  ext i j; rw [conicMatrix_def, linePairIPNS_ex1_eq]
  fin_cases i <;> fin_cases j <;>
    (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarMinus_apply, nBarCross_apply]
     norm_num) <;> ring

/-- Perturbed rank-1 matrix $N = Q + P(-\frac{24\sqrt{3}}{25}, 0, 0)$ for Example 1 (L660–666). -/
theorem decompMatrix_ex1 :
    decompMatrix (conicMatrix (linePairIPNS ell1Ex1 ell2Ex1))
      (-(24 * Real.sqrt 3 / 25)) 0 0 =
      !![36 / 25, -(12 * Real.sqrt 3 / 25), 0;
         36 * Real.sqrt 3 / 25, -(36 / 25), 0; 0, 0, 0] := by
  ext i j; rw [decompMatrix_def, conicMatrix_linePairIPNS_ex1, decompSkewMatrix_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- First normalized separated CRA line $\frac{1}{2}x + \frac{\sqrt{3}}{2}y = 0$ (L668). -/
def line1Ex1 : ConicSpace := craLineIPNS (1 / 2) (Real.sqrt 3 / 2) 0

/-- Second normalized separated CRA line $\frac{\sqrt{3}}{2}x - \frac{1}{2}y = 0$ (L668). -/
def line2Ex1 : ConicSpace := craLineIPNS (Real.sqrt 3 / 2) (-(1 / 2)) 0

/-- Perpendicularity and line-pair union decomposition in Example 1 (lines 668–669). -/
theorem ipnsSet_linePairIPNS_ex1_eq_union :
    ((1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * (-(1 / 2)) = 0) ∧
      ipnsSet (linePairIPNS ell1Ex1 ell2Ex1) = ipnsSet line1Ex1 ∪ ipnsSet line2Ex1 := by
  refine ⟨by ring, ?_⟩
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext p; rw [mem_ipnsSet_iff, linePairIPNS_ex1_eq, gacInner_conicEmbed_eq_poly, Set.mem_union,
    line1Ex1, line2Ex1, mem_ipnsSet_craLineIPNS_iff, mem_ipnsSet_craLineIPNS_iff]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarMinus_apply, nBarCross_apply]; norm_num
  rw [show (36 / 25 : ℝ) * p.1 ^ 2 + 24 * Real.sqrt 3 / 25 * p.1 * p.2 - 36 / 25 * p.2 ^ 2 =
      (48 * Real.sqrt 3 / 25) * ((1 / 2 : ℝ) * p.1 + Real.sqrt 3 / 2 * p.2) *
        (Real.sqrt 3 / 2 * p.1 + -(1 / 2 * p.2)) by
      linear_combination (12 / 25 : ℝ) * (p.2 ^ 2 - p.1 ^ 2) * h3 -
        (12 / 25 : ℝ) * Real.sqrt 3 * p.1 * p.2 * h3, mul_assoc, mul_eq_zero, mul_eq_zero]
  simp [(by positivity : (48 * Real.sqrt 3 / 25 : ℝ) ≠ 0)]

/-- First intersection point $(\frac{4\sqrt{39}}{13}, -\frac{4\sqrt{13}}{13})$ (L713). -/
def pt1Ex1 : ℝ × ℝ := (4 * Real.sqrt 39 / 13, -(4 * Real.sqrt 13 / 13))

/-- Second intersection point $(-\frac{4\sqrt{39}}{13}, \frac{4\sqrt{13}}{13})$ (L713). -/
def pt2Ex1 : ℝ × ℝ := (-(4 * Real.sqrt 39 / 13), 4 * Real.sqrt 13 / 13)

/-- Third intersection point $(\frac{4\sqrt{7}}{7}, \frac{4\sqrt{21}}{7})$ (L668, 714–715). -/
def pt3Ex1Repaired : ℝ × ℝ := (4 * Real.sqrt 7 / 7, 4 * Real.sqrt 21 / 7)

/-- Fourth intersection point $(-\frac{4\sqrt{7}}{7}, -\frac{4\sqrt{21}}{7})$ (L668, 714–715). -/
def pt4Ex1Repaired : ℝ × ℝ := (-(4 * Real.sqrt 7 / 7), -(4 * Real.sqrt 21 / 7))

private theorem mem_ipnsSet_ell1Ex1_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet ell1Ex1 ↔ 4 * p.1 ^ 2 + p.2 ^ 2 = 16 := by
  rw [mem_ipnsSet_iff, ell1Ex1_eq, gacInner_conicEmbed_eq_poly]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply,
    nBarMinus_apply, nPlus_apply]; norm_num; constructor <;> intro h <;> linarith

private theorem mem_ipnsSet_ell2Ex1_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet ell2Ex1 ↔
      7 / 20 * p.1 ^ 2 - 3 * Real.sqrt 3 / 10 * p.1 * p.2 + 13 / 20 * p.2 ^ 2 = 16 / 5 := by
  rw [mem_ipnsSet_iff, ell2Ex1_eq, gacInner_conicEmbed_eq_poly]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply, nBarMinus_apply,
    nBarCross_apply, nPlus_apply]; norm_num; constructor <;> intro h <;> linarith

private theorem sqrt39_eq : Real.sqrt 39 = Real.sqrt 3 * Real.sqrt 13 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private theorem sqrt21_eq : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private theorem ex1_line1_pt_mem {ε : ℝ} (hε : ε ^ 2 = 1) :
    let p : ℝ × ℝ := (ε * (4 * Real.sqrt 39 / 13), -(ε * (4 * Real.sqrt 13 / 13)))
    p ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ p ∈ ipnsSet line1Ex1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    [rw [mem_ipnsSet_ell1Ex1_iff]; rw [mem_ipnsSet_ell2Ex1_iff];
      (rw [line1Ex1, mem_ipnsSet_craLineIPNS_iff]; dsimp only; rw [sqrt39_eq]; ring)] <;>
    (dsimp only; rw [sqrt39_eq]; ring_nf
     rw [hε, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

private theorem ex1_line2_pt_mem {ε : ℝ} (hε : ε ^ 2 = 1) :
    let p : ℝ × ℝ := (ε * (4 * Real.sqrt 7 / 7), ε * (4 * Real.sqrt 21 / 7))
    p ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ p ∈ ipnsSet line2Ex1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    [rw [mem_ipnsSet_ell1Ex1_iff]; rw [mem_ipnsSet_ell2Ex1_iff];
      (rw [line2Ex1, mem_ipnsSet_craLineIPNS_iff]; dsimp only; rw [sqrt21_eq]; ring)] <;>
    (dsimp only; rw [sqrt21_eq]; ring_nf
     rw [hε, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

/-- `pt1Ex1` and `pt2Ex1` (line 713) lie on `ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1` and `line1Ex1`. -/
theorem ex1_first_line_intersections_mem :
    pt1Ex1 ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ pt1Ex1 ∈ ipnsSet line1Ex1 ∧
    pt2Ex1 ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ pt2Ex1 ∈ ipnsSet line1Ex1 := by
  have h1 := ex1_line1_pt_mem (ε := 1) (by norm_num)
  have h2 := ex1_line1_pt_mem (ε := -1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_neg] at h1 h2; exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- `pt3Ex1Repaired` and `pt4Ex1Repaired` lie on `ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1` and
`ipnsSet line2Ex1` ($\frac{\sqrt{3}}{2}x - \frac{1}{2}y = 0$). -/
theorem ex1_second_line_repaired_intersections_mem :
    pt3Ex1Repaired ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ pt3Ex1Repaired ∈ ipnsSet line2Ex1 ∧
    pt4Ex1Repaired ∈ ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 ∧ pt4Ex1Repaired ∈ ipnsSet line2Ex1 := by
  have h3 := ex1_line2_pt_mem (ε := 1) (by norm_num)
  have h4 := ex1_line2_pt_mem (ε := -1) (by norm_num)
  simp only [one_mul, neg_one_mul] at h3 h4; exact ⟨h3.1, h3.2, h4.1, h4.2⟩

/-- Exact 4-point intersection set of Example 1 (``, `sws_plain.tex`,
lines 588–716). -/
theorem inter_ipnsSet_ex1_eq :
    ipnsSet ell1Ex1 ∩ ipnsSet ell2Ex1 =
      {pt1Ex1, pt2Ex1, pt3Ex1Repaired, pt4Ex1Repaired} := by
  have h15 : ell1Ex1 5 ≠ 0 := by rw [ell1Ex1_eq]; simp
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · intro hp
    rw [inter_ipnsSet_eq_inter_linePairIPNS h15, ipnsSet_linePairIPNS_ex1_eq_union.2] at hp
    rcases hp with ⟨hp1, hpL | hpL⟩ <;> rw [mem_ipnsSet_ell1Ex1_iff] at hp1
    · rw [line1Ex1, mem_ipnsSet_craLineIPNS_iff, sub_zero] at hpL
      have hx : p.1 = -(Real.sqrt 3 * p.2) := by linarith
      have hy2 : 13 * p.2 ^ 2 = 16 := by
        rw [hx] at hp1; linear_combination hp1 - 4 * p.2 ^ 2 * h3
      rcases mul_eq_zero.mp (show
          (p.2 - 4 * Real.sqrt 13 / 13) * (p.2 + 4 * Real.sqrt 13 / 13) = 0 by
          linear_combination (1 / 13 : ℝ) * hy2 - (16 / 169 : ℝ) * h13) with h | h
      · right; left; ext <;> dsimp [pt2Ex1] <;>
          [rw [hx, sub_eq_zero.mp h, sqrt39_eq]; skip] <;> linarith
      · left; ext <;> dsimp [pt1Ex1] <;>
          [rw [hx, eq_neg_of_add_eq_zero_left h, sqrt39_eq]; skip] <;> linarith
    · rw [line2Ex1, mem_ipnsSet_craLineIPNS_iff, sub_zero] at hpL
      have hy : p.2 = Real.sqrt 3 * p.1 := by linarith
      have hx2 : 7 * p.1 ^ 2 = 16 := by
        rw [hy] at hp1; linear_combination hp1 - p.1 ^ 2 * h3
      rcases mul_eq_zero.mp (show
          (p.1 - 4 * Real.sqrt 7 / 7) * (p.1 + 4 * Real.sqrt 7 / 7) = 0 by
          linear_combination (1 / 7 : ℝ) * hx2 - (16 / 49 : ℝ) * h7) with h | h
      · right; right; left; ext <;> dsimp [pt3Ex1Repaired] <;>
          [skip; rw [hy, sub_eq_zero.mp h, sqrt21_eq]] <;> linarith
      · right; right; right; ext <;> dsimp [pt4Ex1Repaired] <;>
          [skip; rw [hy, eq_neg_of_add_eq_zero_left h, sqrt21_eq]] <;> linarith
  · rintro (rfl | rfl | rfl | rfl) <;>
      first | exact ex1_first_line_intersections_mem.1 |
        exact ex1_first_line_intersections_mem.2.2.1 |
        exact ex1_second_line_repaired_intersections_mem.1 |
        exact ex1_second_line_repaired_intersections_mem.2.2.1

/-- Counterexample showing that the printed normalized line-pair equation
$x^2 - y^2 + \frac{24\sqrt{3}}{3}xy = 0$ on line 643 of `sws_plain.tex` fails at `pt1Ex1`,
whereas `ipnsSet (linePairIPNS ell1Ex1 ell2Ex1)` has equation
$x^2 - y^2 + \frac{2\sqrt{3}}{3}xy = 0$. See `README.md` (`## Formalization Notes`). -/
theorem errata_example1_normalized_linepair_eq_counterexample :
    pt1Ex1 ∈ ipnsSet (linePairIPNS ell1Ex1 ell2Ex1) ∧
    pt1Ex1.1 ^ 2 - pt1Ex1.2 ^ 2 + (24 * Real.sqrt 3 / 3) * pt1Ex1.1 * pt1Ex1.2 ≠ 0 ∧
    ∀ p : ℝ × ℝ, p ∈ ipnsSet (linePairIPNS ell1Ex1 ell2Ex1) ↔
      p.1 ^ 2 - p.2 ^ 2 + (2 * Real.sqrt 3 / 3) * p.1 * p.2 = 0 := by
  have hnorm : ∀ p : ℝ × ℝ, p ∈ ipnsSet (linePairIPNS ell1Ex1 ell2Ex1) ↔
      p.1 ^ 2 - p.2 ^ 2 + (2 * Real.sqrt 3 / 3) * p.1 * p.2 = 0 := fun p => by
    rw [mem_ipnsSet_iff, linePairIPNS_ex1_eq, gacInner_conicEmbed_eq_poly]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarMinus_apply, nBarCross_apply]
    norm_num; rw [show (36 / 25 : ℝ) * p.1 ^ 2 + 24 * Real.sqrt 3 / 25 * p.1 * p.2 -
        36 / 25 * p.2 ^ 2 = (36 / 25 : ℝ) * (p.1 ^ 2 - p.2 ^ 2 +
        2 * Real.sqrt 3 / 3 * p.1 * p.2) by ring, mul_eq_zero, or_iff_right (by norm_num)]
  have hpt := inter_ipnsSet_subset_linePairIPNS ell1Ex1 ell2Ex1 ex1_first_line_intersections_mem.1
  refine ⟨hpt, ?_, hnorm⟩
  have heq := (hnorm pt1Ex1).mp hpt; intro hbad
  dsimp [pt1Ex1] at heq hbad; rw [sqrt39_eq] at heq hbad
  have hdiff : (22 * Real.sqrt 3 / 3) * (4 * (Real.sqrt 3 * Real.sqrt 13) / 13) *
      -(4 * Real.sqrt 13 / 13) = 0 := by linear_combination hbad - heq
  ring_nf at hdiff; rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hdiff
  norm_num at hdiff

/-- Counterexample showing that the matrix added to $Q$ on lines 654–658 of `sws_plain.tex` is
neither skew-symmetric nor sums with $Q$ to $N$ on lines 662–666, whereas
`decompSkewMatrix (-(24 * Real.sqrt 3 / 25)) 0 0` is skew-symmetric and produces $N$.
See `README.md` (`## Formalization Notes`). -/
theorem errata_example1_skew_matrix_counterexample :
    let pPrinted : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, -(12 * Real.sqrt 3 / 25), 0; 36 * Real.sqrt 3 / 25, -(36 / 25), 0; 0, 0, 0]
    let nPrinted : Matrix (Fin 3) (Fin 3) ℝ :=
      !![36 / 25, -(12 * Real.sqrt 3 / 25), 0; 36 * Real.sqrt 3 / 25, -(36 / 25), 0; 0, 0, 0]
    pPrintedᵀ ≠ -pPrinted ∧
      conicMatrix (linePairIPNS ell1Ex1 ell2Ex1) + pPrinted ≠ nPrinted ∧
      (decompSkewMatrix (-(24 * Real.sqrt 3 / 25)) 0 0)ᵀ =
        -decompSkewMatrix (-(24 * Real.sqrt 3 / 25)) 0 0 ∧
      decompMatrix (conicMatrix (linePairIPNS ell1Ex1 ell2Ex1))
        (-(24 * Real.sqrt 3 / 25)) 0 0 = nPrinted := by
  dsimp only; refine ⟨?_, ?_, decompSkewMatrix_transpose _ 0 0, decompMatrix_ex1⟩
  · intro h; have h11 := congr_fun (congr_fun h 1) 1; simp at h11; norm_num at h11
  · intro h; have h11 := congr_fun (congr_fun h 1) 1
    rw [conicMatrix_linePairIPNS_ex1] at h11; simp at h11

/-- Counterexample showing that the printed second pair of points on line 715 of `sws_plain.tex`
do not lie on `ipnsSet ell2Ex1`. See `README.md` (`## Formalization Notes`). -/
theorem errata_example1_second_line_points_counterexample :
    (4 * Real.sqrt 39 / 13, 4 * Real.sqrt 13 / 13) ∉ ipnsSet ell2Ex1 ∧
    (-(4 * Real.sqrt 39 / 13), -(4 * Real.sqrt 13 / 13)) ∉ ipnsSet ell2Ex1 := by
  constructor <;> intro h <;>
  · rw [mem_ipnsSet_ell2Ex1_iff] at h; dsimp only at h; rw [sqrt39_eq] at h; ring_nf at h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h; norm_num at h

/-! ## 4. Example 2 (Fig. ``): Ellipse–Hyperbola & Hyperbola–Hyperbola -/

private theorem mem_ipnsSet_conicIPNS_origin_iff (a b c f : ℝ) (p : ℝ × ℝ) :
    p ∈ ipnsSet (conicIPNS a b c 0 0 f) ↔
      (-(a + b) / 2) * p.1 ^ 2 - c * p.1 * p.2 + ((b - a) / 2) * p.2 ^ 2 - f = 0 := by
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five]; constructor <;> intro h <;> linarith

private theorem conicIPNS_origin_rank1_union {E₁ E₂ : ConicSpace} {a₁ b₁ c₁ f₁ a₂ b₂ c₂ f₂ τ : ℝ}
    (h1 : E₁ = conicIPNS a₁ b₁ c₁ 0 0 f₁) (h2 : E₂ = conicIPNS a₂ b₂ c₂ 0 0 f₂) (hf₁ : f₁ ≠ 0)
    (hτ : τ ^ 2 = -(conicMatrix (linePairIPNS E₁ E₂) 0 0 *
      conicMatrix (linePairIPNS E₁ E₂) 1 1 - conicMatrix (linePairIPNS E₁ E₂) 0 1 ^ 2))
    (hN00 : decompMatrix (conicMatrix (linePairIPNS E₁ E₂)) τ 0 0 0 0 ≠ 0) :
    let N := decompMatrix (conicMatrix (linePairIPNS E₁ E₂)) τ 0 0
    ipnsSet E₁ ∩ ipnsSet E₂ =
      (ipnsSet E₁ ∩ ipnsSet (craLineIPNS (N 0 0) (N 0 1) (-N 0 2))) ∪
        (ipnsSet E₁ ∩ ipnsSet (craLineIPNS (N 0 0) (N 1 0) (-N 2 0))) := by
  subst h1 h2
  have hz := fun k => conicMatrix_linePairIPNS_last_row_col_zero
    (E₁ := conicIPNS a₁ b₁ c₁ 0 0 f₁) (E₂ := conicIPNS a₂ b₂ c₂ 0 0 f₂)
    (by simp) (by simp) (by simp) (by simp) k
  exact inter_ipnsSet_origin_eq_union (by simpa using hf₁)
    (allTwoByTwoMinorsZero_decompMatrix_of_last_zero (conicMatrix_isSymm _)
      (fun j => (hz j).2) (fun i => (hz i).1) hτ) hN00

/-- Co-centered ellipse $x^2 / 20 + y^2 / 5 = 1$ for Example 2 (Fig. `\ref{Python_general}`). -/
def ellEx2 : ConicSpace := conicIPNS (-5) 3 0 0 0 20
theorem ellEx2_def : ellEx2 = conicIPNS (-5) 3 0 0 0 20 := by rfl

/-- Co-centered hyperbola $x y = 4$ for Example 2 (Fig. `\ref{Python_general}`). -/
def hypEx2 : ConicSpace := conicIPNS 0 0 (-1) 0 0 4
theorem hypEx2_def : hypEx2 = conicIPNS 0 0 (-1) 0 0 4 := by rfl

theorem mem_ipnsSet_ellEx2_iff (p : ℝ × ℝ) : p ∈ ipnsSet ellEx2 ↔ p.1 ^ 2 + 4 * p.2 ^ 2 = 20 := by
  rw [ellEx2_def, mem_ipnsSet_conicIPNS_origin_iff]; constructor <;> intro h <;> linarith

theorem mem_ipnsSet_hypEx2_iff (p : ℝ × ℝ) : p ∈ ipnsSet hypEx2 ↔ p.1 * p.2 = 4 := by
  rw [hypEx2_def, mem_ipnsSet_conicIPNS_origin_iff]; constructor <;> intro h <;> linarith

/-- Rank-1 line-pair separation (`inter_ipnsSet_origin_eq_union`) and exact 4-point intersection
for `ellEx2` ($x^2 + 4y^2 = 20$) and `hypEx2` ($xy = 4$). -/
theorem inter_ipnsSet_ellHyp_ex2_eq :
    let N := decompMatrix (conicMatrix (linePairIPNS ellEx2 hypEx2)) 6 0 0
    ipnsSet ellEx2 ∩ ipnsSet hypEx2 =
      (ipnsSet ellEx2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 0 1) (-N 0 2))) ∪
        (ipnsSet ellEx2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 1 0) (-N 2 0))) ∧
    ipnsSet ellEx2 ∩ ipnsSet hypEx2 = {(2, 2), (-2, -2), (4, 1), (-4, -1)} := by
  set N := decompMatrix (conicMatrix (linePairIPNS ellEx2 hypEx2)) 6 0 0
  have hQ : conicMatrix (linePairIPNS ellEx2 hypEx2) = !![4, -10, 0; -10, 16, 0; 0, 0, 0] := by
    ext i j; rw [conicMatrix_def, linePairIPNS_def, ellEx2_def, hypEx2_def]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hunion : ipnsSet ellEx2 ∩ ipnsSet hypEx2 =
      (ipnsSet ellEx2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 0 1) (-N 0 2))) ∪
        (ipnsSet ellEx2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 1 0) (-N 2 0))) :=
    conicIPNS_origin_rank1_union ellEx2_def hypEx2_def (by norm_num)
      (by rw [hQ]; norm_num) (by rw [decompMatrix_def, hQ, decompSkewMatrix_def]; norm_num)
  have hN : N = !![4, -4, 0; -16, 16, 0; 0, 0, 0] := by
    dsimp only [N]; ext i j; rw [decompMatrix_def, hQ, decompSkewMatrix_def]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hL1 : craLineIPNS (N 0 0) (N 0 1) (-N 0 2) = craLineIPNS 4 (-4) 0 := by rw [hN]; simp
  have hL2 : craLineIPNS (N 0 0) (N 1 0) (-N 2 0) = craLineIPNS 4 (-16) 0 := by rw [hN]; simp
  refine ⟨hunion, ?_⟩; ext p; rw [hunion, hL1, hL2]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_ipnsSet_ellEx2_iff, mem_ipnsSet_craLineIPNS_iff, sub_zero]
  refine ⟨?_, fun h => by
    rcases h with rfl | rfl | rfl | rfl <;> [left; left; right; right] <;> norm_num⟩
  rintro (⟨hE, hL⟩ | ⟨hE, hL⟩)
  · have hxy : p.1 = p.2 := by linarith
    rcases mul_eq_zero.mp (show (p.2 - 2) * (p.2 + 2) = 0 by rw [hxy] at hE; linarith) with
        h | h <;> [left; (right; left)] <;> ext <;> dsimp <;> linarith
  · have hxy : p.1 = 4 * p.2 := by linarith
    rcases mul_eq_zero.mp (show (p.2 - 1) * (p.2 + 1) = 0 by rw [hxy] at hE; linarith) with
        h | h <;> [(right; right; left); (right; right; right)] <;> ext <;> dsimp <;> linarith

/-- Co-centered hyperbola $\frac{x^2}{4} - \frac{y^2}{16} = 1$ (Fig. `\ref{Python_general}`). -/
def hyp1Ex2 : ConicSpace := conicIPNS (-3) (-5) 0 0 0 16
theorem hyp1Ex2_def : hyp1Ex2 = conicIPNS (-3) (-5) 0 0 0 16 := by rfl

/-- Second co-centered hyperbola $-\frac{x^2}{16} + \frac{y^2}{4} = 1$
(Fig. `\ref{Python_general}`). -/
def hyp2Ex2 : ConicSpace := conicIPNS (-3) 5 0 0 0 16
theorem hyp2Ex2_def : hyp2Ex2 = conicIPNS (-3) 5 0 0 0 16 := by rfl

theorem mem_ipnsSet_hyp1Ex2_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet hyp1Ex2 ↔ p.1 ^ 2 / 4 - p.2 ^ 2 / 16 = 1 := by
  rw [hyp1Ex2_def, mem_ipnsSet_conicIPNS_origin_iff]; constructor <;> intro h <;> linarith

theorem mem_ipnsSet_hyp2Ex2_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet hyp2Ex2 ↔ -(p.1 ^ 2 / 16) + p.2 ^ 2 / 4 = 1 := by
  rw [hyp2Ex2_def, mem_ipnsSet_conicIPNS_origin_iff]; constructor <;> intro h <;> linarith

/-- Rank-1 line-pair separation (`inter_ipnsSet_origin_eq_union`) and exact 4-point intersection
for `hyp1Ex2` and `hyp2Ex2`. -/
theorem inter_ipnsSet_hypHyp_ex2_eq :
    let N := decompMatrix (conicMatrix (linePairIPNS hyp1Ex2 hyp2Ex2)) 80 0 0
    ipnsSet hyp1Ex2 ∩ ipnsSet hyp2Ex2 =
      (ipnsSet hyp1Ex2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 0 1) (-N 0 2))) ∪
        (ipnsSet hyp1Ex2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 1 0) (-N 2 0))) ∧
    ipnsSet hyp1Ex2 ∩ ipnsSet hyp2Ex2 =
      {(4 * Real.sqrt 3 / 3, 4 * Real.sqrt 3 / 3),
       (-(4 * Real.sqrt 3 / 3), -(4 * Real.sqrt 3 / 3)),
       (4 * Real.sqrt 3 / 3, -(4 * Real.sqrt 3 / 3)),
       (-(4 * Real.sqrt 3 / 3), 4 * Real.sqrt 3 / 3)} := by
  set N := decompMatrix (conicMatrix (linePairIPNS hyp1Ex2 hyp2Ex2)) 80 0 0
  have hQ : conicMatrix (linePairIPNS hyp1Ex2 hyp2Ex2) = !![80, 0, 0; 0, -80, 0; 0, 0, 0] := by
    ext i j; rw [conicMatrix_def, linePairIPNS_def, hyp1Ex2_def, hyp2Ex2_def]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hunion : ipnsSet hyp1Ex2 ∩ ipnsSet hyp2Ex2 =
      (ipnsSet hyp1Ex2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 0 1) (-N 0 2))) ∪
        (ipnsSet hyp1Ex2 ∩ ipnsSet (craLineIPNS (N 0 0) (N 1 0) (-N 2 0))) :=
    conicIPNS_origin_rank1_union hyp1Ex2_def hyp2Ex2_def (by norm_num)
      (by rw [hQ]; norm_num) (by rw [decompMatrix_def, hQ, decompSkewMatrix_def]; norm_num)
  have hN : N = !![80, 80, 0; -80, -80, 0; 0, 0, 0] := by
    dsimp only [N]; ext i j; rw [decompMatrix_def, hQ, decompSkewMatrix_def]
    fin_cases i <;> fin_cases j <;> simp
  have hL1 : craLineIPNS (N 0 0) (N 0 1) (-N 0 2) = craLineIPNS 80 80 0 := by rw [hN]; simp
  have hL2 : craLineIPNS (N 0 0) (N 1 0) (-N 2 0) = craLineIPNS 80 (-80) 0 := by rw [hN]; simp
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨hunion, ?_⟩; ext p; rw [hunion, hL1, hL2]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_ipnsSet_hyp1Ex2_iff, mem_ipnsSet_craLineIPNS_iff, sub_zero]
  refine ⟨?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> [right; right; left; left] <;>
    exact ⟨by linear_combination (1 / 3 : ℝ) * h3, by ring⟩⟩
  rintro (⟨hH, hL⟩ | ⟨hH, hL⟩)
  · have hxy : p.2 = -p.1 := by linarith
    rcases mul_eq_zero.mp (show (p.1 - 4 * Real.sqrt 3 / 3) * (p.1 + 4 * Real.sqrt 3 / 3) = 0 by
        rw [hxy] at hH; linear_combination (16 / 3 : ℝ) * hH - (16 / 9 : ℝ) * h3) with h | h <;>
      [(right; right; left); (right; right; right)] <;> ext <;> dsimp <;> linarith
  · have hxy : p.2 = p.1 := by linarith
    rcases mul_eq_zero.mp (show (p.1 - 4 * Real.sqrt 3 / 3) * (p.1 + 4 * Real.sqrt 3 / 3) = 0 by
        rw [hxy] at hH; linear_combination (16 / 3 : ℝ) * hH - (16 / 9 : ℝ) * h3) with h | h <;>
      [left; (right; left)] <;> ext <;> dsimp <;> linarith

/-! ## 5. Example 3 (``): Circle Reduction & Point-Pair Splitting -/

/-- First ellipse $Ell1$ of Example 3 (``, `sws_plain.tex`, L751–752). -/
def ell1CircleEx : ConicSpace := originEllipseIPNS 2 4 0

/-- Second ellipse $Ell2$ of Example 3 (``, `sws_plain.tex`, L751, 754). -/
def ell2CircleEx : ConicSpace := originEllipseIPNS 4 2 0

theorem ipnsSet_ell1CircleEx_eq_ellipseIPNS :
    ipnsSet ell1CircleEx = ipnsSet (ellipseIPNS 2 4 0 0 0) :=
  ipnsSet_originEllipseIPNS_zero_eq_ellipseIPNS (by norm_num) (by norm_num)

theorem ipnsSet_ell2CircleEx_eq_ellipseIPNS :
    ipnsSet ell2CircleEx = ipnsSet (ellipseIPNS 4 2 0 0 0) :=
  ipnsSet_originEllipseIPNS_zero_eq_ellipseIPNS (by norm_num) (by norm_num)

/-- IPNS representation of `ell2CircleEx` (`sws_plain.tex`, line 754). -/
theorem ell2CircleEx_eq :
    ell2CircleEx = nBarPlus - (3 / 5 : ℝ) • nBarMinus - (16 / 5 : ℝ) • nPlus := by
  rw [ell2CircleEx, originEllipseIPNS_def, conicIPNS_eq_basis_sum]; norm_num; module

/-- Circle $C$ ($x^2 + y^2 - \frac{32}{5} = 0$) through the four intersections (L755–758). -/
def circleEx3 : ConicSpace := (6 / 5 : ℝ) • nBarPlus - (96 / 25 : ℝ) • nPlus

theorem circleEx3_eq_linear_comb : circleEx3 = (3 / 5 : ℝ) • (ell1CircleEx + ell2CircleEx) := by
  rw [circleEx3, ell1CircleEx, ← ell1Ex1, ell1Ex1_eq, ell2CircleEx_eq]; module

/-- Circle equation $x^2 + y^2 - \frac{32}{5} = 0$ of `circleEx3` (`sws_plain.tex`, line 758). -/
theorem mem_ipnsSet_circleEx3_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet circleEx3 ↔ p.1 ^ 2 + p.2 ^ 2 - 32 / 5 = 0 := by
  rw [mem_ipnsSet_iff, circleEx3, gacInner_conicEmbed_eq_poly]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply, nPlus_apply]
  norm_num; constructor <;> intro h <;> linarith

private theorem linePairIPNS_circleEx_eq :
    linePairIPNS ell1CircleEx ell2CircleEx = -(96 / 25 : ℝ) • nBarMinus := by
  have h15 : ell1CircleEx 5 = -(16 / 5 : ℝ) := by rw [ell1CircleEx, ← ell1Ex1, ell1Ex1_eq]; simp
  have h25 : ell2CircleEx 5 = -(16 / 5 : ℝ) := by rw [ell2CircleEx_eq]; simp
  rw [linePairIPNS_def, h15, h25, ell1CircleEx, ← ell1Ex1, ell1Ex1_eq, ell2CircleEx_eq]; module

private theorem mem_ipnsSet_ell2CircleEx_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet ell2CircleEx ↔ p.1 ^ 2 + 4 * p.2 ^ 2 = 16 := by
  rw [mem_ipnsSet_iff, ell2CircleEx_eq, gacInner_conicEmbed_eq_poly]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply, nBarMinus_apply,
    nPlus_apply]; norm_num; constructor <;> intro h <;> linarith

/-- Line-pair conic `linePairIPNS ell1CircleEx ell2CircleEx` in Example 3 (L759–762). -/
theorem mem_ipnsSet_linePairIPNS_circleEx_iff (p : ℝ × ℝ) :
    p ∈ ipnsSet (linePairIPNS ell1CircleEx ell2CircleEx) ↔ -p.1 ^ 2 + p.2 ^ 2 = 0 := by
  rw [mem_ipnsSet_iff, linePairIPNS_circleEx_eq, gacInner_conicEmbed_eq_poly]
  simp only [Pi.smul_apply, smul_eq_mul, nBarMinus_apply]; norm_num; constructor <;> intro h <;>
    linarith

private theorem ellCircleEx_one : ell1CircleEx 1 = 3 / 5 ∧ ell2CircleEx 1 = -(3 / 5) :=
  ⟨by rw [ell1CircleEx, ← ell1Ex1, ell1Ex1_eq]; simp, by rw [ell2CircleEx_eq]; simp⟩

/-- Duality bridge for Example 3 (`sws_plain.tex`, line 755 repaired):
$((Ell1 \wedge Ell2)^* \wedge n_-)^* = \iota(\mathrm{circleEx3})$. -/
theorem gacDual_nMinus_ex3_eq_circleEx3 :
    gacDual (gacOuter (gacDual (gacOuter (ιGAC ell1CircleEx) (ιGAC ell2CircleEx)))
        (ιGAC nMinus)) = ιGAC circleEx3 := by
  rw [gacDual_gacOuter_gacDual_gacOuter_nMinus,
    show (ell1CircleEx 1) • ell2CircleEx - (ell2CircleEx 1) • ell1CircleEx = circleEx3 by
      rw [ellCircleEx_one.1, ellCircleEx_one.2, ell1CircleEx, ← ell1Ex1, ell1Ex1_eq,
        ell2CircleEx_eq, circleEx3]; module]

/-- Left contraction of $Ell1 \wedge Ell2$ by $n_-$ yields $-\iota(\mathrm{circleEx3})$. -/
theorem contractLeft_nMinus_ex3_eq_circleEx3 :
    CliffordAlgebra.contractLeft (gacBilin nMinus)
        (gacOuter (ιGAC ell1CircleEx) (ιGAC ell2CircleEx)) = -ιGAC circleEx3 := by
  have hmul : ∀ u v : ConicSpace,
      CliffordAlgebra.contractLeft (gacBilin nMinus) (ιGAC u * ιGAC v) =
        (-u 1) • ιGAC v - (-v 1) • ιGAC u := fun u v => by
    have hb : ∀ w : ConicSpace, gacBilin nMinus w = -w 1 := fun _ => by
      rw [gacBilin_apply, gacInner_def]; simp
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, hb, hb,
      ← Algebra.commutes, ← Algebra.smul_def]
  rw [gacOuter_ιGAC_ιGAC, map_smul, map_sub, hmul, hmul, ellCircleEx_one.1, ellCircleEx_one.2]
  simp only [neg_neg]; rw [circleEx3_eq_linear_comb, map_smul, map_add]; module

/-- First separated CRA line $l_1 = -\frac{\sqrt{2}}{2}e_1 + \frac{\sqrt{2}}{2}e_2$. -/
def craLine1Ex3 : ConicSpace := craLineIPNS (-Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0

/-- Second separated CRA line $l_2 = \frac{\sqrt{2}}{2}e_1 + \frac{\sqrt{2}}{2}e_2$. -/
def craLine2Ex3 : ConicSpace := craLineIPNS (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0

theorem mem_ipnsSet_craLine1Ex3_iff (p : ℝ × ℝ) : p ∈ ipnsSet craLine1Ex3 ↔ p.2 = p.1 := by
  rw [craLine1Ex3, mem_ipnsSet_craLineIPNS_iff,
    show -Real.sqrt 2 / 2 * p.1 + Real.sqrt 2 / 2 * p.2 - 0 =
      (Real.sqrt 2 / 2) * (p.2 - p.1) by ring, mul_eq_zero, sub_eq_zero]
  simp [(by positivity : (Real.sqrt 2 / 2 : ℝ) ≠ 0)]

theorem mem_ipnsSet_craLine2Ex3_iff (p : ℝ × ℝ) : p ∈ ipnsSet craLine2Ex3 ↔ p.2 = -p.1 := by
  rw [craLine2Ex3, mem_ipnsSet_craLineIPNS_iff,
    show Real.sqrt 2 / 2 * p.1 + Real.sqrt 2 / 2 * p.2 - 0 =
      (Real.sqrt 2 / 2) * (p.2 + p.1) by ring, mul_eq_zero, add_eq_zero_iff_eq_neg]
  simp [(by positivity : (Real.sqrt 2 / 2 : ℝ) ≠ 0)]

/-- Four intersections $(\pm\frac{4\sqrt{5}}{5}, \pm\frac{4\sqrt{5}}{5})$ & CRA embeddings. -/
theorem ex3_intersections_mem_and_craEmbed {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) :
    let p : ℝ × ℝ := (ε₁ * (4 * Real.sqrt 5 / 5), ε₂ * (4 * Real.sqrt 5 / 5))
    p ∈ ipnsSet ell1CircleEx ∩ ipnsSet ell2CircleEx ∧
    p ∈ ipnsSet circleEx3 ∧
    p ∈ ipnsSet (linePairIPNS ell1CircleEx ell2CircleEx) ∧
    craEmbed p =
      nBarPlus + (ε₁ * (4 * Real.sqrt 5 / 5)) • e1 +
        (ε₂ * (4 * Real.sqrt 5 / 5)) • e2 + (16 / 5 : ℝ) • nPlus := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx2 : (ε₁ * (4 * Real.sqrt 5 / 5)) ^ 2 = 16 / 5 := by ring_nf; rw [hε₁, h5]; norm_num
  have hy2 : (ε₂ * (4 * Real.sqrt 5 / 5)) ^ 2 = 16 / 5 := by ring_nf; rw [hε₂, h5]; norm_num
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    [rw [ell1CircleEx, ← ell1Ex1, mem_ipnsSet_ell1Ex1_iff]; rw [mem_ipnsSet_ell2CircleEx_iff];
     rw [mem_ipnsSet_circleEx3_iff]; rw [mem_ipnsSet_linePairIPNS_circleEx_iff];
     rw [craEmbed_eq_basis_sum]] <;> (simp only [hx2, hy2]; norm_num)

/-- Exact 4-point intersection set of Example 3 (``, L750–776). -/
theorem inter_ipnsSet_ex3_eq :
    ipnsSet ell1CircleEx ∩ ipnsSet ell2CircleEx =
      {(4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5),
       (-(4 * Real.sqrt 5 / 5), -(4 * Real.sqrt 5 / 5)),
       (4 * Real.sqrt 5 / 5, -(4 * Real.sqrt 5 / 5)),
       (-(4 * Real.sqrt 5 / 5), 4 * Real.sqrt 5 / 5)} := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · intro hp
    have hpL := (mem_ipnsSet_linePairIPNS_circleEx_iff p).mp
      (inter_ipnsSet_subset_linePairIPNS ell1CircleEx ell2CircleEx hp)
    have hpC : p.1 ^ 2 + p.2 ^ 2 - 32 / 5 = 0 := by
      rw [← mem_ipnsSet_circleEx3_iff, mem_ipnsSet_iff, circleEx3_eq_linear_comb,
        gacInner_smul_right, gacInner_add_right, (mem_ipnsSet_iff _ _).mp hp.1,
        (mem_ipnsSet_iff _ _).mp hp.2, add_zero, mul_zero]
    rcases mul_eq_zero.mp (show
        (p.1 - 4 * Real.sqrt 5 / 5) * (p.1 + 4 * Real.sqrt 5 / 5) = 0 by
        linear_combination (1 / 2 : ℝ) * (hpC - hpL) - (16 / 25 : ℝ) * h5) with hx | hx <;>
      rcases mul_eq_zero.mp (show
          (p.2 - 4 * Real.sqrt 5 / 5) * (p.2 + 4 * Real.sqrt 5 / 5) = 0 by
          linear_combination (1 / 2 : ℝ) * (hpC + hpL) - (16 / 25 : ℝ) * h5) with hy | hy <;>
      [left; (right; right; left); (right; right; right); (right; left)] <;>
      (ext <;> dsimp <;> linarith)
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨by rw [ell1CircleEx, ← ell1Ex1, mem_ipnsSet_ell1Ex1_iff]; dsimp; ring_nf; rw [h5];
                 norm_num,
        by rw [mem_ipnsSet_ell2CircleEx_iff]; dsimp; ring_nf; rw [h5]; norm_num⟩

private theorem ex3_circle_line_pair_aux {s : ℝ} (hs : s ^ 2 = 1) {L : ConicSpace}
    (hL : ∀ p : ℝ × ℝ, p ∈ ipnsSet L ↔ p.2 = s * p.1) :
    ipnsSet circleEx3 ∩ ipnsSet L =
      {(4 * Real.sqrt 5 / 5, s * (4 * Real.sqrt 5 / 5)),
       (-(4 * Real.sqrt 5 / 5), -(s * (4 * Real.sqrt 5 / 5)))} := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext p; simp only [Set.mem_inter_iff, mem_ipnsSet_circleEx3_iff, hL, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hC, hpL⟩ => ?_, fun h => ?_⟩
  · have hsC : (1 + s ^ 2) * p.1 ^ 2 - 32 / 5 = 0 := by rw [hpL] at hC; linear_combination hC
    rw [hs] at hsC
    rcases mul_eq_zero.mp (show
        (p.1 - 4 * Real.sqrt 5 / 5) * (p.1 + 4 * Real.sqrt 5 / 5) = 0 by
        linear_combination (1 / 2 : ℝ) * hsC - (16 / 25 : ℝ) * h5) with h | h
    · left; ext <;> dsimp <;> [linarith; rw [hpL, sub_eq_zero.mp h]]
    · right; ext <;> dsimp <;> [linarith; (rw [hpL, eq_neg_of_add_eq_zero_left h]; ring)]
  · rcases h with rfl | rfl <;> refine ⟨by dsimp; ring_nf; rw [hs, h5]; norm_num, by ring⟩

/-- Exact intersection point pairs of `circleEx3` with `craLine1Ex3` ($y = x$) and `craLine2Ex3`
($y = -x$), together with their CRA point-pair splitting via `gacPointPair_split`
(`sws_plain.tex`, lines 768–775). -/
theorem ex3_pointPair_split :
    let p₁ : ℝ × ℝ := (4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5)
    let p₂ : ℝ × ℝ := (-(4 * Real.sqrt 5 / 5), -(4 * Real.sqrt 5 / 5))
    let q₁ : ℝ × ℝ := (4 * Real.sqrt 5 / 5, -(4 * Real.sqrt 5 / 5))
    let q₂ : ℝ × ℝ := (-(4 * Real.sqrt 5 / 5), 4 * Real.sqrt 5 / 5)
    let P₁ := gacPointPair p₁ p₂
    let B₁ := CliffordAlgebra.contractLeft (gacBilin nPlus) P₁
    let P₂ := gacPointPair q₁ q₂
    let B₂ := CliffordAlgebra.contractLeft (gacBilin nPlus) P₂
    ipnsSet circleEx3 ∩ ipnsSet craLine1Ex3 = {p₁, p₂} ∧
    ipnsSet circleEx3 ∩ ipnsSet craLine2Ex3 = {q₁, q₂} ∧
    IsUnit B₁ ∧
    Ring.inverse B₁ * (-algebraMap ℝ GAC (64 / 5) + P₁) = gacEmbed p₂ ∧
    Ring.inverse B₁ * (algebraMap ℝ GAC (64 / 5) + P₁) = gacEmbed p₁ ∧
    IsUnit B₂ ∧
    Ring.inverse B₂ * (-algebraMap ℝ GAC (64 / 5) + P₂) = gacEmbed q₂ ∧
    Ring.inverse B₂ * (algebraMap ℝ GAC (64 / 5) + P₂) = gacEmbed q₁ := by
  intro p₁ p₂ q₁ q₂ P₁ B₁ P₂ B₂
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h16 : (4 * Real.sqrt 5 / 5) ^ 2 = 16 / 5 := by ring_nf; rw [h5]; norm_num
  have hs_pair : ∀ {x y : ℝ × ℝ}, x.1 ^ 2 = 16 / 5 → x.2 ^ 2 = 16 / 5 → y = (-x.1, -x.2) →
      Real.sqrt (gacInner (conicEmbed x) (conicEmbed y) ^ 2) = 64 / 5 := by
    rintro x y hx1 hx2 rfl
    rw [gacInner_conicEmbed, show -(1 / 2 : ℝ) * ((x.1 - -x.1) ^ 2 + (x.2 - -x.2) ^ 2) =
        -(2 * (x.1 ^ 2 + x.2 ^ 2)) by ring, hx1, hx2,
      show (-(2 * (16 / 5 + 16 / 5)) : ℝ) ^ 2 = (64 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨hu1, h12, h11⟩ := gacPointPair_split (p₁ := p₁) (p₂ := p₂) fun h => by
    have := congr_arg Prod.fst h; dsimp [p₁, p₂] at this; linarith [h5_pos]
  obtain ⟨hu2, h22, h21⟩ := gacPointPair_split (p₁ := q₁) (p₂ := q₂) fun h => by
    have := congr_arg Prod.fst h; dsimp [q₁, q₂] at this; linarith [h5_pos]
  rw [hs_pair h16 h16 rfl] at h12 h11
  rw [hs_pair h16 (by dsimp [q₁]; rw [neg_sq]; exact h16) (by dsimp [q₁, q₂]; ring_nf)] at h22 h21
  refine ⟨?_, ?_, hu1, h12, h11, hu2, h22, h21⟩
  · simpa [p₁, p₂] using ex3_circle_line_pair_aux (s := 1) (by norm_num)
      (fun p => by simpa using mem_ipnsSet_craLine1Ex3_iff p)
  · simpa [q₁, q₂] using ex3_circle_line_pair_aux (s := -1) (by norm_num)
      (fun p => by simpa using mem_ipnsSet_craLine2Ex3_iff p)

/-- Counterexample showing that contracting/wedging $(Ell1 \wedge Ell2)^*$ with $\bar{n}_+$
(`sws_plain.tex`, line 755) produces a scalar multiple of $\bar{n}_-$ (`linePairIPNS`) passing
through the origin $(0, 0)$, not the circle `circleEx3`. See `README.md`
(`## Formalization Notes`). -/
theorem errata_example3_circle_wedge_counterexample :
    CliffordAlgebra.contractLeft (gacBilin nBarPlus)
        (gacOuter (ιGAC ell1CircleEx) (ιGAC ell2CircleEx)) =
      ιGAC (-(96 / 25 : ℝ) • nBarMinus) ∧
    gacDual (gacOuter (gacDual (gacOuter (ιGAC ell1CircleEx) (ιGAC ell2CircleEx)))
        (ιGAC nBarPlus)) =
      ιGAC ((96 / 25 : ℝ) • nBarMinus) ∧
    (∀ c : ℝ, -(96 / 25 : ℝ) • nBarMinus ≠ c • circleEx3) ∧
    (0, 0) ∈ ipnsSet (-(96 / 25 : ℝ) • nBarMinus) ∧
    (0, 0) ∉ ipnsSet circleEx3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [contractLeft_nBarPlus_gacOuter_eq_linePairIPNS, linePairIPNS_circleEx_eq]
  · rw [(gacDual_linePair_bridge ell1CircleEx ell2CircleEx).1, linePairIPNS_circleEx_eq,
      ← map_neg, neg_smul, neg_neg]
  · intro c h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Pi.smul_apply, smul_eq_mul, nBarMinus_apply, circleEx3, Pi.sub_apply,
      nBarPlus_apply, nPlus_apply] at h0 h1; norm_num at h0 h1
  · rw [← linePairIPNS_circleEx_eq]
    exact origin_mem_ipnsSet_linePairIPNS ell1CircleEx ell2CircleEx
  · rw [mem_ipnsSet_circleEx3_iff]; norm_num

/-- Counterexample showing that the printed circle coefficient $-\frac{96}{5}n_+$ on line 756 of
`sws_plain.tex` gives $x^2 + y^2 - 32 = 0$, excluding $(\frac{4\sqrt{5}}{5},
\frac{4\sqrt{5}}{5})$. See `README.md` (`## Formalization Notes`). -/
theorem errata_example3_circle_coeff_counterexample :
    let cPrinted : ConicSpace := (6 / 5 : ℝ) • nBarPlus - (96 / 5 : ℝ) • nPlus
    (∀ p : ℝ × ℝ, p ∈ ipnsSet cPrinted ↔ p.1 ^ 2 + p.2 ^ 2 - 32 = 0) ∧
    (4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5) ∉ ipnsSet cPrinted ∧
    (4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5) ∈ ipnsSet circleEx3 := by
  have heq : ∀ p : ℝ × ℝ, p ∈ ipnsSet ((6 / 5 : ℝ) • nBarPlus - (96 / 5 : ℝ) • nPlus) ↔
      p.1 ^ 2 + p.2 ^ 2 - 32 = 0 := fun p => by
    rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply, nPlus_apply]
    norm_num; constructor <;> intro h <;> linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; intro h; have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have : -(128 / 5 : ℝ) = 0 := by linear_combination h - (32 / 25 : ℝ) * h5
    norm_num at this
  · simpa using (ex3_intersections_mem_and_craEmbed (ε₁ := 1) (ε₂ := 1)
      (by norm_num) (by norm_num)).2.1

/-- Counterexample showing that the printed line-pair IPNS vector
$\frac{6}{5}\bar{n}_- - \frac{96}{25}n_+$ on line 760 of `sws_plain.tex` gives $-x^2 + y^2 +
\frac{32}{5} = 0$ rather than $-x^2 + y^2 = 0$, excluding $(\frac{4\sqrt{5}}{5},
\frac{4\sqrt{5}}{5})$. See `README.md` (`## Formalization Notes`). -/
theorem errata_example3_linepair_coeff_counterexample :
    let lpPrinted : ConicSpace := (6 / 5 : ℝ) • nBarMinus - (96 / 25 : ℝ) • nPlus
    (∀ p : ℝ × ℝ, p ∈ ipnsSet lpPrinted ↔ -p.1 ^ 2 + p.2 ^ 2 + 32 / 5 = 0) ∧
    (4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5) ∉ ipnsSet lpPrinted ∧
    (4 * Real.sqrt 5 / 5, 4 * Real.sqrt 5 / 5) ∈
      ipnsSet (linePairIPNS ell1CircleEx ell2CircleEx) := by
  have heq : ∀ p : ℝ × ℝ, p ∈ ipnsSet ((6 / 5 : ℝ) • nBarMinus - (96 / 25 : ℝ) • nPlus) ↔
      -p.1 ^ 2 + p.2 ^ 2 + 32 / 5 = 0 := fun p => by
    rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nBarMinus_apply, nPlus_apply]
    norm_num; constructor <;> intro h <;> linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; norm_num
  · simpa using (ex3_intersections_mem_and_craEmbed (ε₁ := 1) (ε₂ := 1)
      (by norm_num) (by norm_num)).2.2.1

end Papers.arxiv_2103_13803

end
