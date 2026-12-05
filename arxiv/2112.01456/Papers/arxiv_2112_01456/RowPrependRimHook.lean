module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Row-Prepended Partitions, Rim-Hook Stability, and Lyndon Exponent Check

This module formalizes the row-prepended partition calculus $\mu[n] = (n - |\mu|, \mu)$, the
two-row iteration $\rho[r][s] = (s - r, r - |\rho|, \rho)$, and the rim-hook removal and addition
classifications on $\mu[n]$ from Section 2 and Section 5 of Christopher Ryba, *Kronecker
Comultiplication of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$*
(`arXiv:2112.01456`), together with the degree-`2` witness for the Lyndon symmetric function
exponent typo in Section 2.

## Main declarations

- `Papers.arxiv_2112_01456.CanPrependRow`, `Papers.arxiv_2112_01456.prependRow`,
  `Papers.arxiv_2112_01456.dropTopRow`, `Papers.arxiv_2112_01456.prependRowPartition`,
  `Papers.arxiv_2112_01456.prependRowPartitionEquiv`,
  `Papers.arxiv_2112_01456.diagramsOfCardLE`: row-prepended Young diagrams and partitions
  $\mu[n] = (n - |\mu|, \mu)$ and two-row iteration $\rho[r][s]$.
- `Papers.arxiv_2112_01456.isRimHook_prependRow_iff`,
  `Papers.arxiv_2112_01456.isRimHook_prependRow_iff_of_two_mul`,
  `Papers.arxiv_2112_01456.isRimHook_of_prependRow_cases`,
  `Papers.arxiv_2112_01456.isRimHook_right_prependRow_iff`,
  `Papers.arxiv_2112_01456.isRimHook_right_prependRow_iff_of_two_mul`: rim-hook removal and
  addition classifications on $\mu[n]$.
- `Papers.arxiv_2112_01456.literalLyndonTwo_degree_one_ne_zero`,
  `Papers.arxiv_2112_01456.genuineLyndonTwo_eq_stableEsymm_two`: degree-`2` counterexample and
  repair for the printed $L_n$ formula in Section 2.

## Source correspondence

- Introduction & Section 5 two-row notation (`kron_comult.tex`, lines 52, 86, 349, 482, 588):
  `CanPrependRow`, `prependRow`, `dropTopRow`, `prependRowPartition`,
  `prependRowPartitionEquiv`, `canPrependRow_prependRow_iff`,
  `rowLen_zero_prependRow_prependRow`, `rowLen_one_prependRow_prependRow`,
  `rowLen_add_two_prependRow_prependRow`.
- Observation 2.1 (`kron_comult.tex`, lines 181–206, and
  Section 5 line 479): `isRimHook_rowLen_zero_le_add`, `isRimHook_prependRow_iff`,
  `isRimHook_prependRow_iff_of_two_mul`, `isRimHook_of_prependRow_cases`,
  `isRimHook_right_prependRow_iff`, `isRimHook_right_prependRow_iff_of_two_mul`.
- Section 2 Definition of $L_n$ (`kron_comult.tex`, lines 324–336):
  `literalLyndonTwo_degree_one_ne_zero`, `genuineLyndonTwo_eq_stableEsymm_two`.

## Formalization Notes

- Section 2 Definition of $L_n$ (`arXiv:2112.01456`, `kron_comult.tex`, line 327): the displayed
  formula $L_n = \frac{1}{n} \sum_{d \mid n} \mu(n/d) p_d$ omits the exponent $n/d$ on $p_d$; at
  $n = 2$ it evaluates to $\frac{1}{2}(-p_1 + p_2)$, which has nonzero degree-$1$ component
  $-\frac{1}{2} p_1$ (`literalLyndonTwo_degree_one_ne_zero`), whereas the grading decomposition
  $L = p_1 + L_{\ge 2}$ (`kron_comult.tex`, line 336) uses the standard homogeneous degree-$n$
  Lyndon symmetric function $\frac{1}{n} \sum_{d \mid n} \mu(d) p_d^{n/d}$ (equal at $n = 2$ to
  $\frac{1}{2}(p_1^2 - p_2) = e_2$, witnessed by `genuineLyndonTwo_eq_stableEsymm_two`).
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti YoungDiagram

/-! ### 1. Row-prepended Young diagrams $\mu[n] = (n - |\mu|, \mu)$ and two-row iteration -/

/-- Every row of a Young diagram has at most as many cells as the whole diagram. -/
theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [μ.rowLen_eq_card]
  exact Finset.card_le_card fun c hc ↦ (μ.mem_cells c).mpr ((μ.mem_row_iff).mp hc).1

/-- Feasibility condition $|\mu| + \mu_0 \le n$ ensuring that $(n - |\mu|, \mu)$ is weakly
decreasing and therefore defines a Young diagram of size $n$. -/
def CanPrependRow (μ : YoungDiagram) (n : ℕ) : Prop :=
  μ.card + μ.rowLen 0 ≤ n

/-- Definitional expansion of `CanPrependRow`. -/
theorem canPrependRow_def (μ : YoungDiagram) (n : ℕ) :
    CanPrependRow μ n ↔ μ.card + μ.rowLen 0 ≤ n := Iff.rfl

/-- Decidability of `CanPrependRow`. -/
instance instDecidableCanPrependRow (μ : YoungDiagram) (n : ℕ) : Decidable (CanPrependRow μ n) :=
  inferInstanceAs (Decidable (μ.card + μ.rowLen 0 ≤ n))

@[simp] theorem bot_canPrependRow (n : ℕ) : CanPrependRow ⊥ n := by
  simp [CanPrependRow, YoungDiagram.card]

/-- If $2|\mu| \le n$, then $\mu[n]$ is a valid partition since $\mu_0 \le |\mu|$. -/
theorem canPrependRow_of_two_mul_le {μ : YoungDiagram} {n : ℕ} (h : 2 * μ.card ≤ n) :
    CanPrependRow μ n := by
  have h0 := rowLen_le_card μ 0; rw [canPrependRow_def]; omega

/-- Whenever $\mu[n]$ is defined, $|\mu| \le n$. -/
theorem CanPrependRow.card_le {μ : YoungDiagram} {n : ℕ} (h : CanPrependRow μ n) : μ.card ≤ n :=
  Nat.le_of_add_right_le h

/-- Monotonicity of `CanPrependRow` in the ambient size $n$. -/
theorem CanPrependRow.mono {μ : YoungDiagram} {m n : ℕ} (h : CanPrependRow μ m) (hmn : m ≤ n) :
    CanPrependRow μ n := le_trans h hmn

private theorem antitone_prependRowFun (μ : YoungDiagram) (n : ℕ) (h : CanPrependRow μ n) :
    Antitone (Fin.cases (n - μ.card) (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i)) := by
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => intro _; exact le_rfl
    | succ j' =>
      intro _
      simp only [Fin.cases_zero, Fin.cases_succ]
      have h0 := μ.rowLen_anti 0 j' (Nat.zero_le _)
      have hc : μ.card + μ.rowLen 0 ≤ n := h
      omega
  | succ i' =>
    induction j using Fin.cases with
    | zero => intro h'; exact absurd h' (not_le.mpr (Fin.succ_pos i'))
    | succ j' =>
      intro hij'
      simp only [Fin.cases_succ]
      exact μ.rowLen_anti i' j' (Fin.succ_le_succ_iff.mp hij')

private theorem antitone_dropTopRowFun (τ : YoungDiagram) :
    Antitone (fun i : Fin (τ.colLen 0) ↦ τ.rowLen (i + 1)) :=
  fun _ _ h ↦ τ.rowLen_anti _ _ (Nat.add_le_add_right h 1)

/-- **Row-prepended Young diagram** $\mu[n] = (n - |\mu|, \mu)$ of total size $n$, given
`h : CanPrependRow μ n`. -/
def prependRow (μ : YoungDiagram) (n : ℕ) (h : CanPrependRow μ n) : YoungDiagram :=
  ofRowLensFin (Fin.cases (n - μ.card) (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i))
    (antitone_prependRowFun μ n h)

/-- Delete row $0$ of a Young diagram $\tau$, shifting row $i + 1$ to row $i$. -/
def dropTopRow (τ : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (τ.colLen 0) ↦ τ.rowLen (i + 1)) (antitone_dropTopRowFun τ)

@[simp, grind =] theorem rowLen_zero_prependRow (μ : YoungDiagram) (n : ℕ)
    (h : CanPrependRow μ n) : (prependRow μ n h).rowLen 0 = n - μ.card := by
  simpa [prependRow] using
    rowLen_ofRowLensFin (Fin.cases (n - μ.card) (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i))
      (antitone_prependRowFun μ n h) 0

@[simp, grind =] theorem rowLen_succ_prependRow (μ : YoungDiagram) (n : ℕ)
    (h : CanPrependRow μ n) (i : ℕ) : (prependRow μ n h).rowLen (i + 1) = μ.rowLen i := by
  by_cases hi : i < μ.colLen 0
  · let idx : Fin (μ.colLen 0) := ⟨i, hi⟩
    simpa [prependRow, idx] using
      rowLen_ofRowLensFin (Fin.cases (n - μ.card) (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k))
        (antitone_prependRowFun μ n h) idx.succ
  · have hle : μ.colLen 0 ≤ i := Nat.le_of_not_lt hi
    rw [prependRow, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.add_le_add_right hle 1),
      rowLen_eq_zero_of_colLen_le hle]

@[simp, grind =] theorem card_prependRow (μ : YoungDiagram) (n : ℕ) (h : CanPrependRow μ n) :
    (prependRow μ n h).card = n := by
  rw [prependRow, card_ofRowLensFin, Fin.sum_univ_succ, Fin.cases_zero]
  simp only [Fin.cases_succ, Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i) (μ.colLen 0),
    ← card_eq_sum_range_rowLen μ le_rfl]
  have hc := h.card_le; omega

@[simp, grind =] theorem rowLen_dropTopRow (τ : YoungDiagram) (i : ℕ) :
    (dropTopRow τ).rowLen i = τ.rowLen (i + 1) := by
  by_cases hi : i < τ.colLen 0
  · simpa [dropTopRow] using rowLen_ofRowLensFin (fun k : Fin (τ.colLen 0) ↦ τ.rowLen (k + 1))
      (antitone_dropTopRowFun τ) ⟨i, hi⟩
  · have hle : τ.colLen 0 ≤ i := Nat.le_of_not_lt hi
    rw [dropTopRow, rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_dropTopRowFun τ) hle,
      rowLen_eq_zero_of_colLen_le (hle.trans (Nat.le_succ i))]

@[simp] theorem dropTopRow_bot : dropTopRow ⊥ = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

@[simp] theorem prependRow_bot_zero :
    prependRow ⊥ 0 (bot_canPrependRow 0) = ⊥ :=
  rowLen_injective (funext fun i ↦ by cases i <;> simp)

/-- Adding row $0$ back to the size of `dropTopRow τ` recovers `τ.card`. -/
theorem card_dropTopRow_add_rowLen_zero (τ : YoungDiagram) :
    (dropTopRow τ).card + τ.rowLen 0 = τ.card := by
  rw [dropTopRow, card_ofRowLensFin _ (antitone_dropTopRowFun τ),
    Fin.sum_univ_eq_sum_range (fun i ↦ τ.rowLen (i + 1)) (τ.colLen 0),
    card_eq_sum_range_rowLen τ (Nat.le_succ (τ.colLen 0)), Finset.sum_range_succ', add_comm]

@[simp, grind =] theorem card_dropTopRow (τ : YoungDiagram) :
    (dropTopRow τ).card = τ.card - τ.rowLen 0 := by
  have h := card_dropTopRow_add_rowLen_zero τ; omega

@[simp, grind =] theorem dropTopRow_prependRow (μ : YoungDiagram) (n : ℕ)
    (h : CanPrependRow μ n) : dropTopRow (prependRow μ n h) = μ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- For fixed ambient size $n$, `prependRow` is injective in the lower diagram $\mu$. -/
theorem prependRow_injective {n : ℕ} {μ₁ μ₂ : YoungDiagram} {h₁ : CanPrependRow μ₁ n}
    {h₂ : CanPrependRow μ₂ n} (heq : prependRow μ₁ n h₁ = prependRow μ₂ n h₂) : μ₁ = μ₂ := by
  simpa using congrArg dropTopRow heq

/-- Every Young diagram $\tau$ satisfies `CanPrependRow (dropTopRow τ) τ.card`. -/
theorem canPrependRow_dropTopRow (τ : YoungDiagram) : CanPrependRow (dropTopRow τ) τ.card := by
  rw [canPrependRow_def, rowLen_dropTopRow]
  have hcard := card_dropTopRow_add_rowLen_zero τ
  have hanti : τ.rowLen (0 + 1) ≤ τ.rowLen 0 := τ.rowLen_anti 0 1 (Nat.zero_le 1)
  omega

/-- Re-prepending row $0$ of $\tau$ to `dropTopRow τ` at size `τ.card` recovers $\tau$. -/
@[simp, grind =] theorem prependRow_dropTopRow (τ : YoungDiagram) :
    prependRow (dropTopRow τ) τ.card (canPrependRow_dropTopRow τ) = τ :=
  rowLen_injective (funext fun k ↦ by
    cases k with
    | zero => rw [rowLen_zero_prependRow]; have h := card_dropTopRow_add_rowLen_zero τ; omega
    | succ i => rw [rowLen_succ_prependRow, rowLen_dropTopRow])

/-- **Row-prepended partition** $\mu[n] \vdash n$ attached to `μ : YoungDiagram` and
`h : CanPrependRow μ n`. -/
def prependRowPartition (μ : YoungDiagram) (n : ℕ) (h : CanPrependRow μ n) : n.Partition :=
  (prependRow μ n h).toPartition (card_prependRow μ n h)

/-- Definitional expansion of `prependRowPartition`. -/
theorem prependRowPartition_def (μ : YoungDiagram) (n : ℕ) (h : CanPrependRow μ n) :
    prependRowPartition μ n h = (prependRow μ n h).toPartition (card_prependRow μ n h) := by rfl

@[simp, grind =] theorem ofPartition_prependRowPartition (μ : YoungDiagram) (n : ℕ)
    (h : CanPrependRow μ n) : ofPartition (prependRowPartition μ n h) = prependRow μ n h :=
  ofPartition_toPartition _

/-- **Bijection between row-prependable Young diagrams and partitions of $n$**: for every
$n \in \mathbb{N}$ (including $n = 0$), $\mu \mapsto \mu[n]$ identifies
`{μ : YoungDiagram // CanPrependRow μ n}` with `n.Partition`. -/
def prependRowPartitionEquiv (n : ℕ) : {μ : YoungDiagram // CanPrependRow μ n} ≃ n.Partition where
  toFun x := prependRowPartition x.1 n x.2
  invFun p := ⟨dropTopRow (ofPartition p), by
    have h := canPrependRow_dropTopRow (ofPartition p); rwa [card_ofPartition p] at h⟩
  left_inv x := Subtype.ext (by simp)
  right_inv p := ofPartition_injective (by
    rw [ofPartition_prependRowPartition]
    exact rowLen_injective (funext fun k ↦ by
      cases k with
      | zero =>
        rw [rowLen_zero_prependRow]
        have h := card_dropTopRow_add_rowLen_zero (ofPartition p)
        rw [card_ofPartition, add_comm] at h
        exact Nat.sub_eq_of_eq_add h.symm
      | succ i => rw [rowLen_succ_prependRow, rowLen_dropTopRow]))

@[simp, grind =] theorem prependRowPartitionEquiv_apply (n : ℕ)
    (x : {μ : YoungDiagram // CanPrependRow μ n}) :
    prependRowPartitionEquiv n x = prependRowPartition x.1 n x.2 := by rfl

@[simp, grind =] theorem coe_prependRowPartitionEquiv_symm (n : ℕ) (p : n.Partition) :
    ((prependRowPartitionEquiv n).symm p : YoungDiagram) = dropTopRow (ofPartition p) := by rfl

/-- Feasibility of the iterated two-row construction $\rho[r][s] = (\rho[r])[s]$:
`CanPrependRow (prependRow ρ r hr) s` holds iff $r + (r - |\rho|) \le s$. -/
theorem canPrependRow_prependRow_iff {ρ : YoungDiagram} {r s : ℕ} (hr : CanPrependRow ρ r) :
    CanPrependRow (prependRow ρ r hr) s ↔ r + (r - ρ.card) ≤ s := by
  rw [canPrependRow_def, card_prependRow, rowLen_zero_prependRow]

/-- Additive form of two-row feasibility: `CanPrependRow (prependRow ρ r hr) s` iff
$2 r \le s + |\rho|$. -/
theorem canPrependRow_prependRow_iff_two_mul {ρ : YoungDiagram} {r s : ℕ}
    (hr : CanPrependRow ρ r) : CanPrependRow (prependRow ρ r hr) s ↔ 2 * r ≤ s + ρ.card := by
  rw [canPrependRow_prependRow_iff]; have hc := hr.card_le; omega

/-- Row $0$ of the iterated two-row diagram $\rho[r][s]$ has length $s - r$. -/
theorem rowLen_zero_prependRow_prependRow (ρ : YoungDiagram) {r s : ℕ} (hr : CanPrependRow ρ r)
    (hs : CanPrependRow (prependRow ρ r hr) s) :
    (prependRow (prependRow ρ r hr) s hs).rowLen 0 = s - r := by
  rw [rowLen_zero_prependRow, card_prependRow]

/-- Row $1$ of the iterated two-row diagram $\rho[r][s]$ has length $r - |\rho|$. -/
theorem rowLen_one_prependRow_prependRow (ρ : YoungDiagram) {r s : ℕ} (hr : CanPrependRow ρ r)
    (hs : CanPrependRow (prependRow ρ r hr) s) :
    (prependRow (prependRow ρ r hr) s hs).rowLen 1 = r - ρ.card := by
  rw [rowLen_succ_prependRow, rowLen_zero_prependRow]

/-- Row $i + 2$ of the iterated two-row diagram $\rho[r][s]$ equals $\rho_i$. -/
theorem rowLen_add_two_prependRow_prependRow (ρ : YoungDiagram) {r s : ℕ}
    (hr : CanPrependRow ρ r) (hs : CanPrependRow (prependRow ρ r hr) s) (i : ℕ) :
    (prependRow (prependRow ρ r hr) s hs).rowLen (i + 2) = ρ.rowLen i := by
  rw [rowLen_succ_prependRow, rowLen_succ_prependRow]

/-- Finite set of all Young diagrams with at most $D$ cells. -/
noncomputable def diagramsOfCardLE (D : ℕ) : Finset YoungDiagram := by
  classical
  exact (Finset.range (D + 1)).biUnion fun m ↦ Finset.univ.image (ofPartition (n := m))

@[simp, grind =] theorem mem_diagramsOfCardLE {μ : YoungDiagram} {D : ℕ} :
    μ ∈ diagramsOfCardLE D ↔ μ.card ≤ D := by
  classical
  simp only [diagramsOfCardLE, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨m, hm, p, hp⟩ ↦ ?_, fun h ↦ ⟨μ.card, Nat.lt_succ_of_le h,
    shapePartition μ, ofPartition_shapePartition μ⟩⟩
  rw [← hp, card_ofPartition]; omega

/-- Reindexing a sum over `diagramsOfCardLE D` by ambient size $m \le D$ and `m.Partition`. -/
theorem sum_diagramsOfCardLE {M : Type*} [AddCommMonoid M] (D : ℕ) (g : YoungDiagram → M) :
    ∑ μ ∈ diagramsOfCardLE D, g μ =
      ∑ m ∈ Finset.range (D + 1), ∑ p : m.Partition, g (ofPartition p) := by
  classical
  rw [diagramsOfCardLE, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ ofPartition_injective h
  · intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; rintro μ h₁ h₂
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h₂
    have hc := congrArg YoungDiagram.card heq; rw [card_ofPartition, card_ofPartition] at hc
    exact hne hc.symm

/-! ### 2. Rim-hook removal and addition on row-prepended diagrams -/

/-- For any subdiagram $\sigma \le \tau$ and row $i$,
$\tau_i \le \sigma_i + (|\tau| - |\sigma|)$. -/
theorem rowLen_le_add_card_sub_of_le {σ τ : YoungDiagram} (hle : σ ≤ τ) (i : ℕ) :
    τ.rowLen i ≤ σ.rowLen i + (τ.card - σ.card) := by
  let N := max (τ.colLen 0) (σ.colLen 0) + i + 1
  have hτN : τ.colLen 0 ≤ N := (le_max_left (τ.colLen 0) (σ.colLen 0)).trans (by omega)
  have hσN : σ.colLen 0 ≤ N := (le_max_right (τ.colLen 0) (σ.colLen 0)).trans (by omega)
  have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hsingle : τ.rowLen i - σ.rowLen i ≤ ∑ k ∈ Finset.range N, (τ.rowLen k - σ.rowLen k) :=
    Finset.single_le_sum (f := fun k ↦ τ.rowLen k - σ.rowLen k) (fun _ _ ↦ Nat.zero_le _) hiN
  have hsum : (∑ k ∈ Finset.range N, (τ.rowLen k - σ.rowLen k)) + σ.card = τ.card := by
    rw [card_eq_sum_range_rowLen τ hτN, card_eq_sum_range_rowLen σ hσN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (rowLen_le_of_le hle k)
  have hrow : σ.rowLen i ≤ τ.rowLen i := rowLen_le_of_le hle i
  omega

/-- Unconditional row-$0$ length bounds for a rim hook $\tau / \sigma$ of size $r$:
$\sigma_0 \le \tau_0$ and $\tau_0 \le \sigma_0 + r$. -/
theorem isRimHook_rowLen_zero_le_add {τ σ : YoungDiagram} (h : τ.IsRimHook σ) {r : ℕ}
    (hr : σ.card + r = τ.card) :
    σ.rowLen 0 ≤ τ.rowLen 0 ∧ τ.rowLen 0 ≤ σ.rowLen 0 + r := by
  have h1 := rowLen_le_of_le h.le 0; have h2 := rowLen_le_add_card_sub_of_le h.le 0; omega

/-- When two Young diagrams agree below row $0$, $\pi / \tau$ is a rim hook iff $\tau_0 < \pi_0$,
in which case it lies wholly in row $0$ and has height $0$. -/
theorem isRimHook_of_dropTopRow_eq {π τ : YoungDiagram} (hdrop : dropTopRow τ = dropTopRow π)
    (hlt : τ.rowLen 0 < π.rowLen 0) :
    π.IsRimHook τ ∧ π.rimHookRows τ = {0} ∧ π.rimHookHeight τ = 0 := by
  have hrows : ∀ i, τ.rowLen (i + 1) = π.rowLen (i + 1) := fun i ↦ by
    simpa only [rowLen_dropTopRow] using congrArg (fun d : YoungDiagram ↦ d.rowLen i) hdrop
  have hle : τ ≤ π := le_iff_forall_rowLen_le.mpr fun k ↦ by
    cases k with | zero => exact hlt.le | succ i => exact (hrows i).le
  have hne : τ ≠ π := fun heq ↦ hlt.ne (congrArg (fun d : YoungDiagram ↦ d.rowLen 0) heq)
  have hset : {k | τ.rowLen k < π.rowLen k} = {0} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases k with | zero => simp [hlt] | succ i => simp [hrows i]
  have hfin : π.rimHookRows τ = {0} := by
    ext k; simp only [mem_rimHookRows, Finset.mem_singleton]; exact Set.ext_iff.mp hset k
  refine ⟨⟨hle, hne, hset ▸ Set.ordConnected_singleton, fun k hk hk1 ↦ ?_⟩, hfin,
    rimHookHeight_eq_sub (a := 0) (b := 0) (by simpa using hfin)⟩
  have hk0 : k = 0 := Set.mem_singleton_iff.mp (hset ▸ hk); subst hk0
  exact absurd hk1 (by simp [hrows 0])

/-- When two Young diagrams have the same row-$0$ length, $\pi / \tau$ is a rim hook iff
`dropTopRow π / dropTopRow τ` is a rim hook. -/
theorem isRimHook_iff_dropTopRow_of_rowLen_zero_eq {π τ : YoungDiagram}
    (h0 : τ.rowLen 0 = π.rowLen 0) :
    π.IsRimHook τ ↔ (dropTopRow π).IsRimHook (dropTopRow τ) := by
  have hle_iff : τ ≤ π ↔ dropTopRow τ ≤ dropTopRow π := by
    simp only [le_iff_forall_rowLen_le, rowLen_dropTopRow]
    exact ⟨fun h i ↦ h (i + 1),
      fun h k ↦ by cases k with | zero => exact h0.le | succ i => exact h i⟩
  have heq_iff : τ = π ↔ dropTopRow τ = dropTopRow π :=
    ⟨congrArg dropTopRow, fun h ↦ rowLen_injective (funext fun k ↦ by
      cases k with
      | zero => exact h0
      | succ i =>
        simpa only [rowLen_dropTopRow] using congrArg (fun d : YoungDiagram ↦ d.rowLen i) h)⟩
  refine ⟨fun h ↦ ⟨hle_iff.mp h.le, mt heq_iff.mpr h.ne, ⟨fun x hx y hy z hz ↦ ?_⟩,
      fun i hi hi' ↦ ?_⟩,
    fun h ↦ ⟨hle_iff.mpr h.le, mt heq_iff.mp h.ne, ⟨fun x hx y hy z hz ↦ ?_⟩,
      fun k hk hk' ↦ ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, rowLen_dropTopRow] at hx hy ⊢
    obtain ⟨hxz, hzy⟩ := Set.mem_Icc.mp hz
    exact h.ordConnected.out' hx hy (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa only [rowLen_dropTopRow] using h.rowLen_succ (i + 1)
      (by simpa only [rowLen_dropTopRow] using hi) (by simpa only [rowLen_dropTopRow] using hi')
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hx0 : x ≠ 0 := fun h' ↦ by subst h'; exact hx.ne h0
    have hy0 : y ≠ 0 := fun h' ↦ by subst h'; exact hy.ne h0
    obtain ⟨hxz, hzy⟩ := Set.mem_Icc.mp hz
    obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
    obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
    have hx' : (dropTopRow τ).rowLen x' < (dropTopRow π).rowLen x' := by
      simpa only [rowLen_dropTopRow] using hx
    have hy' : (dropTopRow τ).rowLen y' < (dropTopRow π).rowLen y' := by
      simpa only [rowLen_dropTopRow] using hy
    have hz' : z' ∈ Set.Icc x' y' := ⟨by omega, by omega⟩
    have hmem := h.ordConnected.out' hx' hy' hz'
    simpa only [Set.mem_ofPred_eq, rowLen_dropTopRow] using hmem
  · cases k with
    | zero => exact absurd h0 hk.ne
    | succ i =>
      simpa only [rowLen_dropTopRow] using h.rowLen_succ i
        (by simpa only [rowLen_dropTopRow] using hk) (by simpa only [rowLen_dropTopRow] using hk')

/-- When $\pi / \tau$ is a rim hook with $\tau_0 = \pi_0$, dropping row $0$ preserves
`rimHookHeight`. -/
theorem rimHookHeight_eq_dropTopRow_of_rowLen_zero_eq {π τ : YoungDiagram}
    (h : π.IsRimHook τ) (h0 : τ.rowLen 0 = π.rowLen 0) :
    π.rimHookHeight τ = (dropTopRow π).rimHookHeight (dropTopRow τ) := by
  have h' := (isRimHook_iff_dropTopRow_of_rowLen_zero_eq h0).mp h
  obtain ⟨a, b, _, hab⟩ := h'.exists_rimHookRows_eq_Icc
  have hπ : π.rimHookRows τ = Finset.Icc (a + 1) (b + 1) := by
    ext k; simp only [mem_rimHookRows, Finset.mem_Icc]
    cases k with
    | zero => simp [h0]
    | succ i =>
      have hmem := congrArg (fun s : Finset ℕ ↦ i ∈ s) hab
      simp only [mem_rimHookRows, rowLen_dropTopRow, Finset.mem_Icc] at hmem
      simp only [Nat.add_le_add_iff_right]
      exact iff_of_eq hmem
  rw [rimHookHeight_eq_sub hπ, rimHookHeight_eq_sub hab]; omega

private theorem dropTopRow_eq_of_mem_zero_notMem_one {π τ : YoungDiagram} (h : π.IsRimHook τ)
    (h0 : 0 ∈ π.rimHookRows τ) (h1 : 1 ∉ π.rimHookRows τ) :
    dropTopRow τ = dropTopRow π ∧ π.rimHookRows τ = {0} ∧ π.rimHookHeight τ = 0 := by
  have hno : ∀ i, i + 1 ∉ π.rimHookRows τ := fun i hi ↦ h1 <| mem_rimHookRows.mpr <|
    h.ordConnected.out' (mem_rimHookRows.mp h0) (mem_rimHookRows.mp hi) ⟨Nat.zero_le 1, by omega⟩
  have hdrop : dropTopRow τ = dropTopRow π := rowLen_injective (funext fun i ↦ by
    rw [rowLen_dropTopRow, rowLen_dropTopRow]; exact rowLen_eq_of_notMem_rimHookRows h.le (hno i))
  exact ⟨hdrop, (isRimHook_of_dropTopRow_eq hdrop (mem_rimHookRows.mp h0)).2⟩

/-- **Rim-hook removal from $\mu[n]$** (sharp gap bound $|\mu| + \mu_0 + r \le n$): for $r > 0$
and any diagram $\tau$ with $|\tau| + r = n$, $(\mu[n]) / \tau$ is a rim hook iff either
(1) row $0$ is met, $\tau = \mu[n - r]$, and $\mathrm{ht}(\mu[n] / \tau) = 0$, or
(2) row $0$ is not met and $\tau = \lambda[n - r]$ for a unique $\lambda$ with
$|\lambda| + r = |\mu|$, $\mu / \lambda$ a rim hook, and
$\mathrm{ht}(\mu[n] / \tau) = \mathrm{ht}(\mu / \lambda)$. -/
theorem isRimHook_prependRow_iff {μ τ : YoungDiagram} {n r : ℕ} (hr : 0 < r)
    (hgap : μ.card + μ.rowLen 0 + r ≤ n) (hτ : τ.card + r = n)
    (hμ : CanPrependRow μ n := by rw [canPrependRow_def]; omega)
    (hμ' : CanPrependRow μ (n - r) := by rw [canPrependRow_def]; omega) :
    (prependRow μ n hμ).IsRimHook τ ↔
      (0 ∈ (prependRow μ n hμ).rimHookRows τ ∧
          τ = prependRow μ (n - r) hμ' ∧
          (prependRow μ n hμ).rimHookHeight τ = 0) ∨
        (0 ∉ (prependRow μ n hμ).rimHookRows τ ∧
          ∃! lam : YoungDiagram, ∃ hlam : CanPrependRow lam (n - r),
            lam.card + r = μ.card ∧ μ.IsRimHook lam ∧
              τ = prependRow lam (n - r) hlam ∧
              (prependRow μ n hμ).rimHookHeight τ = μ.rimHookHeight lam) := by
  set π := prependRow μ n hμ
  constructor
  · intro h
    by_cases h0 : 0 ∈ π.rimHookRows τ
    · left
      have h1 : 1 ∉ π.rimHookRows τ := by
        intro h1
        have hstep := h.rowLen_succ 0 (mem_rimHookRows.mp h0) (mem_rimHookRows.mp h1)
        rw [rowLen_succ_prependRow] at hstep
        have hbound := (isRimHook_rowLen_zero_le_add h (by rw [card_prependRow]; exact hτ)).2
        rw [rowLen_zero_prependRow] at hbound; omega
      obtain ⟨hdrop, _, hht⟩ := dropTopRow_eq_of_mem_zero_notMem_one h h0 h1
      rw [dropTopRow_prependRow] at hdrop
      have hτ_eq : τ = prependRow μ (n - r) hμ' := by
        have hnr : τ.card = n - r := by omega
        conv_lhs => rw [← prependRow_dropTopRow τ]
        exact rowLen_injective (funext fun k ↦ by cases k <;> simp [hdrop, hnr])
      exact ⟨h0, hτ_eq, hht⟩
    · right
      refine ⟨h0, ⟨dropTopRow τ, ?_, fun lam ⟨hlam, _, _, heq, _⟩ ↦
        (heq ▸ dropTopRow_prependRow lam (n - r) hlam).symm⟩⟩
      have hrow0 : τ.rowLen 0 = π.rowLen 0 := rowLen_eq_of_notMem_rimHookRows h.le h0
      have hnr : τ.card = n - r := by omega
      have hlam : CanPrependRow (dropTopRow τ) (n - r) := hnr ▸ canPrependRow_dropTopRow τ
      have hcard_lam : (dropTopRow τ).card + r = μ.card := by
        have hc := card_dropTopRow_add_rowLen_zero τ
        rw [hrow0, rowLen_zero_prependRow] at hc; omega
      have hrim : μ.IsRimHook (dropTopRow τ) := by
        simpa [π] using (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0).mp h
      have hht : π.rimHookHeight τ = μ.rimHookHeight (dropTopRow τ) := by
        simpa [π] using rimHookHeight_eq_dropTopRow_of_rowLen_zero_eq h hrow0
      refine ⟨hlam, hcard_lam, hrim, ?_, hht⟩
      conv_lhs => rw [← prependRow_dropTopRow τ]
      exact rowLen_injective (funext fun k ↦ by cases k <;> simp [hnr])
  · rintro (⟨_, rfl, _⟩ | ⟨_, lam, ⟨hlam, hcard_lam, hrim, rfl, _⟩, _⟩)
    · refine (isRimHook_of_dropTopRow_eq (by simp [π]) ?_).1
      rw [rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
    · have hrow0 : (prependRow lam (n - r) hlam).rowLen 0 = π.rowLen 0 := by
        rw [rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
      exact (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0).mpr (by simpa [π] using hrim)

/-- **Rim-hook removal from $\mu[n]$ under $2|\mu| + r \le n$**: paper-bound specialization of
`isRimHook_prependRow_iff`. -/
theorem isRimHook_prependRow_iff_of_two_mul {μ τ : YoungDiagram} {n r : ℕ} (hr : 0 < r)
    (hn : 2 * μ.card + r ≤ n) (hτ : τ.card + r = n)
    (hμ : CanPrependRow μ n := canPrependRow_of_two_mul_le (by omega))
    (hμ' : CanPrependRow μ (n - r) := canPrependRow_of_two_mul_le (by omega)) :
    (prependRow μ n hμ).IsRimHook τ ↔
      (0 ∈ (prependRow μ n hμ).rimHookRows τ ∧
          τ = prependRow μ (n - r) hμ' ∧
          (prependRow μ n hμ).rimHookHeight τ = 0) ∨
        (0 ∉ (prependRow μ n hμ).rimHookRows τ ∧
          ∃! lam : YoungDiagram, ∃ hlam : CanPrependRow lam (n - r),
            lam.card + r = μ.card ∧ μ.IsRimHook lam ∧
              τ = prependRow lam (n - r) hlam ∧
              (prependRow μ n hμ).rimHookHeight τ = μ.rimHookHeight lam) := by
  have h0 := rowLen_le_card μ 0
  exact isRimHook_prependRow_iff hr (by omega) hτ hμ hμ'

/-- **Rim-hook addition decomposition on $\delta[m]$** under the sharp non-crossing bound
$|\delta| + \delta_0 + a \le m + 1$: any rim hook $\tau / \delta[m]$ of size $a > 0$ either lies
in row $0$ ($\tau = \delta[m + a]$, height $0$) or lies below row $0$ ($\tau = \eta[m + a]$ for
$\eta / \delta$ a rim hook of size $a$ with the same height). -/
theorem isRimHook_of_prependRow_cases {δ τ : YoungDiagram} {m a : ℕ}
    (hδ : CanPrependRow δ m) (hgap : δ.card + δ.rowLen 0 + a ≤ m + 1) (hτ : τ.card = m + a)
    (h : τ.IsRimHook (prependRow δ m hδ)) :
    (0 ∈ τ.rimHookRows (prependRow δ m hδ) ∧
        τ = prependRow δ (m + a) (hδ.mono (Nat.le_add_right m a)) ∧
        τ.rimHookHeight (prependRow δ m hδ) = 0) ∨
      (0 ∉ τ.rimHookRows (prependRow δ m hδ) ∧
        ∃ η : YoungDiagram, ∃ hη : CanPrependRow η (m + a),
          η.card = δ.card + a ∧ η.IsRimHook δ ∧
            τ = prependRow η (m + a) hη ∧
            τ.rimHookHeight (prependRow δ m hδ) = η.rimHookHeight δ) := by
  set σ := prependRow δ m hδ
  by_cases h0 : 0 ∈ τ.rimHookRows σ
  · left
    have h1 : 1 ∉ τ.rimHookRows σ := by
      intro h1
      obtain ⟨a', b', _, hab⟩ := h.exists_rimHookRows_eq_Icc
      have ha0 : a' = 0 := by have := (Finset.mem_Icc.mp (hab ▸ h0)).1; omega
      have hb1 : 1 ≤ b' := (Finset.mem_Icc.mp (hab ▸ h1)).2; subst ha0
      have hstep := h.rowLen_succ 0 (mem_rimHookRows.mp h0) (mem_rimHookRows.mp h1)
      simp only [Nat.zero_add] at hstep
      have hcard := h.card_add_rowLen hab; rw [hτ, card_prependRow] at hcard
      have hanti : τ.rowLen 1 ≤ τ.rowLen 0 := τ.rowLen_anti 0 1 (Nat.zero_le 1)
      have hσb : σ.rowLen b' ≤ δ.rowLen 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b' ≠ 0)
        rw [rowLen_succ_prependRow]; exact δ.rowLen_anti 0 k (Nat.zero_le k)
      have hσ0 : σ.rowLen 0 = m - δ.card := rowLen_zero_prependRow δ m hδ
      have hc := hδ.card_le; omega
    obtain ⟨hdrop, _, hht⟩ := dropTopRow_eq_of_mem_zero_notMem_one h h0 h1
    have hdrop' : dropTopRow τ = δ := by simpa [σ] using hdrop.symm
    refine ⟨h0, ?_, hht⟩
    conv_lhs => rw [← prependRow_dropTopRow τ]
    exact rowLen_injective (funext fun k ↦ by cases k <;> simp [hdrop', hτ])
  · right
    have hrow0 : σ.rowLen 0 = τ.rowLen 0 := rowLen_eq_of_notMem_rimHookRows h.le h0
    have hη : CanPrependRow (dropTopRow τ) (m + a) := hτ ▸ canPrependRow_dropTopRow τ
    have hcard_η : (dropTopRow τ).card = δ.card + a := by
      have hc := card_dropTopRow_add_rowLen_zero τ
      rw [← hrow0, rowLen_zero_prependRow, hτ] at hc; have hle := hδ.card_le; omega
    have hrim : (dropTopRow τ).IsRimHook δ := by
      simpa [σ] using (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0).mp h
    have hht : τ.rimHookHeight σ = (dropTopRow τ).rimHookHeight δ := by
      simpa [σ] using rimHookHeight_eq_dropTopRow_of_rowLen_zero_eq h hrow0
    refine ⟨h0, dropTopRow τ, hη, hcard_η, hrim, ?_, hht⟩
    conv_lhs => rw [← prependRow_dropTopRow τ]
    exact rowLen_injective (funext fun k ↦ by cases k <;> simp [hτ])

/-- **Rim-hook addition classification on $\delta[m]$**: when $a > 0$ and
$|\delta| + \delta_0 + a \le m$, every rim hook $\eta / \delta$ of size $a$ satisfies
`CanPrependRow η (m + a)`, and for any $\tau$ of size $m + a$, $\tau / \delta[m]$ is a rim hook iff
either $\tau = \delta[m + a]$ (height $0$) or $\tau = \eta[m + a]$ for a unique $\eta$ with
$|\eta| = |\delta| + a$ and $\eta / \delta$ a rim hook (preserving height). -/
theorem isRimHook_right_prependRow_iff {δ τ : YoungDiagram} {m a : ℕ} (ha : 0 < a)
    (hgap : δ.card + δ.rowLen 0 + a ≤ m) (hτ : τ.card = m + a)
    (hδ : CanPrependRow δ m := by rw [canPrependRow_def]; omega) :
    τ.IsRimHook (prependRow δ m hδ) ↔
      (0 ∈ τ.rimHookRows (prependRow δ m hδ) ∧
          τ = prependRow δ (m + a) (hδ.mono (Nat.le_add_right m a)) ∧
          τ.rimHookHeight (prependRow δ m hδ) = 0) ∨
        (0 ∉ τ.rimHookRows (prependRow δ m hδ) ∧
          ∃! η : YoungDiagram, ∃ hη : CanPrependRow η (m + a),
            η.card = δ.card + a ∧ η.IsRimHook δ ∧
              τ = prependRow η (m + a) hη ∧
              τ.rimHookHeight (prependRow δ m hδ) = η.rimHookHeight δ) := by
  constructor
  · intro h
    rcases isRimHook_of_prependRow_cases hδ (by omega) hτ h with
      htop | ⟨h0, η, hη, hc, hr, rfl, hht⟩
    · exact Or.inl htop
    · exact Or.inr ⟨h0, ⟨η, ⟨hη, hc, hr, rfl, hht⟩, fun _ ⟨_, _, _, heq, _⟩ ↦ by
        simpa using congrArg dropTopRow heq.symm⟩⟩
  · rintro (⟨_, rfl, _⟩ | ⟨_, η, ⟨hη, hc, hrim, rfl, _⟩, _⟩)
    · refine (isRimHook_of_dropTopRow_eq (by simp) ?_).1
      rw [rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
    · have hrow0 : (prependRow δ m hδ).rowLen 0 = (prependRow η (m + a) hη).rowLen 0 := by
        rw [rowLen_zero_prependRow, rowLen_zero_prependRow]; omega
      exact (isRimHook_iff_dropTopRow_of_rowLen_zero_eq hrow0).mpr (by simpa using hrim)

/-- Feasibility of $\eta[m + a]$ for any rim hook $\eta / \delta$ of size $a$ whenever
$|\delta| + \delta_0 + a \le m$. -/
theorem canPrependRow_of_isRimHook_right {δ η : YoungDiagram} {m a : ℕ}
    (hgap : δ.card + δ.rowLen 0 + a ≤ m) (hc : δ.card + a = η.card) (h : η.IsRimHook δ) :
    CanPrependRow η (m + a) := by
  have h0 := (isRimHook_rowLen_zero_le_add h hc).2; rw [canPrependRow_def]; omega

/-- Paper-bound specialization ($2|\delta| + a \le m$) of
`isRimHook_right_prependRow_iff`. -/
theorem isRimHook_right_prependRow_iff_of_two_mul {δ τ : YoungDiagram} {m a : ℕ} (ha : 0 < a)
    (hm : 2 * δ.card + a ≤ m) (hτ : τ.card = m + a)
    (hδ : CanPrependRow δ m := canPrependRow_of_two_mul_le (by omega)) :
    τ.IsRimHook (prependRow δ m hδ) ↔
      (0 ∈ τ.rimHookRows (prependRow δ m hδ) ∧
          τ = prependRow δ (m + a) (hδ.mono (Nat.le_add_right m a)) ∧
          τ.rimHookHeight (prependRow δ m hδ) = 0) ∨
        (0 ∉ τ.rimHookRows (prependRow δ m hδ) ∧
          ∃! η : YoungDiagram, ∃ hη : CanPrependRow η (m + a),
            η.card = δ.card + a ∧ η.IsRimHook δ ∧
              τ = prependRow η (m + a) hη ∧
              τ.rimHookHeight (prependRow δ m hδ) = η.rimHookHeight δ) := by
  have h0 := rowLen_le_card δ 0
  exact isRimHook_right_prependRow_iff ha (by omega) hτ hδ

/-! ### 3. Section 2 Lyndon exponent discrepancy witness at $n = 2$ -/

private theorem stablePsum_one_ne_zero : stablePsum ℚ (Nat.one_ne_zero) ≠ 0 := by
  intro h0
  have heval := congrArg
    (fun f ↦ MvPolynomial.eval ![1] (stableSymmetricProj ℚ 1 1 f : MvPolynomial (Fin 1) ℚ)) h0
  simp [psum] at heval

/-- Evaluating the literal printed expression $\frac{1}{n} \sum_{d \mid n} \mu(n/d) p_d$ from
Section 2 (`kron_comult.tex`, line 327) at $n = 2$ yields $\frac{1}{2}(-p_1 + p_2)$, whose
degree-$1$ component is $-\frac{1}{2} p_1 \ne 0$. -/
theorem literalLyndonTwo_degree_one_ne_zero :
    let litTwo : SymmetricFunction ℚ :=
      (2 : ℚ)⁻¹ • ∑ d ∈ (2 : ℕ).divisors.attach,
        (ArithmeticFunction.moebius (2 / d.1) : ℚ) •
          DirectSum.of _ d.1 (stablePsum ℚ (Nat.pos_of_mem_divisors d.2).ne')
    litTwo = (2 : ℚ)⁻¹ •
        ((-1 : ℚ) • DirectSum.of _ 1 (stablePsum ℚ Nat.one_ne_zero) +
          DirectSum.of _ 2 (stablePsum ℚ (by decide))) ∧
      litTwo 1 = -(2 : ℚ)⁻¹ • stablePsum ℚ Nat.one_ne_zero ∧
      litTwo 1 ≠ 0 := by
  intro litTwo
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  have hval : litTwo = (2 : ℚ)⁻¹ •
      ((-1 : ℚ) • DirectSum.of _ 1 (stablePsum ℚ Nat.one_ne_zero) +
        DirectSum.of _ 2 (stablePsum ℚ (by decide))) := by
    dsimp [litTwo]; congr 1
    let g : ℕ → SymmetricFunction ℚ := fun d ↦
      if hd : d = 0 then 0 else
        (ArithmeticFunction.moebius (2 / d) : ℚ) • DirectSum.of _ d (stablePsum ℚ hd)
    have hcongr : ∑ d ∈ (2 : ℕ).divisors.attach,
        (ArithmeticFunction.moebius (2 / d.1) : ℚ) •
          DirectSum.of _ d.1 (stablePsum ℚ (Nat.pos_of_mem_divisors d.2).ne') =
        ∑ d ∈ (2 : ℕ).divisors.attach, g d.1 :=
      Finset.sum_congr rfl fun d _ ↦ by simp [g, (Nat.pos_of_mem_divisors d.2).ne']
    rw [hcongr, Finset.sum_attach (2 : ℕ).divisors g, hdiv, Finset.sum_pair (by decide)]
    have hm2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
    simp [g, hm2, hm1]
  have hdeg1 : litTwo 1 = -(2 : ℚ)⁻¹ • stablePsum ℚ Nat.one_ne_zero := by
    rw [hval, DirectSum.smul_apply, DirectSum.add_apply, DirectSum.smul_apply,
      DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero, smul_smul]
    norm_num
  refine ⟨hval, hdeg1, ?_⟩
  rw [hdeg1, neg_smul, neg_ne_zero]
  exact smul_ne_zero (by norm_num) stablePsum_one_ne_zero

/-- By contrast, the genuine homogeneous degree-$2$ Lyndon symmetric function
$\frac{1}{2}(p_1^2 - p_2)$ equals $e_2$ and has vanishing degree-$1$ component. -/
theorem genuineLyndonTwo_eq_stableEsymm_two :
    let genTwo : SymmetricFunction ℚ :=
      (2 : ℚ)⁻¹ •
        (DirectSum.of _ 1 (stablePsum ℚ Nat.one_ne_zero) ^ 2 -
          DirectSum.of _ 2 (stablePsum ℚ (by decide)))
    genTwo = DirectSum.of _ 2 (stableEsymm ℚ 2) ∧ genTwo 1 = 0 := by
  intro genTwo
  have heq : genTwo = DirectSum.of _ 2 (stableEsymm ℚ 2) := by
    dsimp [genTwo]
    refine SymmetricFunction.ext_specialization fun d ↦ ?_
    rw [map_smul, map_sub, map_pow,
      SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stablePsum, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stableEsymm]
    have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin d) ℚ 2
    have hfilt : (Finset.antidiagonal 2).filter (fun a ↦ a.1 < 2) = {(0, 2), (1, 1)} := by decide
    rw [hfilt, Finset.sum_pair (by decide)] at hnewton
    have he1 : esymm (Fin d) ℚ 1 = psum (Fin d) ℚ 1 := by simp [esymm_one, psum]
    rw [esymm_zero, he1] at hnewton
    norm_num at hnewton
    have hp1 : psum (Fin d) ℚ 1 = ∑ i : Fin d, MvPolynomial.X i := by simp [psum]
    have h2 : (2 : ℚ) • esymm (Fin d) ℚ 2 = psum (Fin d) ℚ 1 ^ 2 - psum (Fin d) ℚ 2 := by
      have h2' : (2 : ℚ) • esymm (Fin d) ℚ 2 =
          (∑ i : Fin d, MvPolynomial.X i) ^ 2 - psum (Fin d) ℚ 2 := by
        calc (2 : ℚ) • esymm (Fin d) ℚ 2 = (2 : MvPolynomial (Fin d) ℚ) * esymm (Fin d) ℚ 2 :=
              nsmul_eq_mul 2 _
          _ = (∑ i, MvPolynomial.X i) * ∑ i, MvPolynomial.X i + -psum (Fin d) ℚ 2 := hnewton
          _ = (∑ i, MvPolynomial.X i) ^ 2 - psum (Fin d) ℚ 2 := by ring
      rw [h2', hp1]
    rw [← h2, smul_smul]; norm_num
  exact ⟨heq, by rw [heq, DirectSum.of_eq_of_ne _ _ _ (by decide)]⟩

end Papers.arxiv_2112_01456
