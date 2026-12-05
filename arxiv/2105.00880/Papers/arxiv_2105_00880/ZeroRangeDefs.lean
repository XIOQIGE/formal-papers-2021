module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Non-Conservative Zero Range Process: Definitions and Basic API

This module formalizes the preliminary path notation (Section 2) and the Non-Conservative Zero
Range process (NCZR, Section 3) of Dirk Erhard and Guilherme Reis, *Stochastic processes with
competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.seriesSum`: infinite series $\Sigma(g) = \sum_{k=0}^\infty g(k)$ in
  `ℝ≥0∞` for nonnegative sequences.
- `Papers.arxiv_2105_00880.nczrCreate`, `nczrAnnihilate`, `nczrJump`: particle creation
  $\eta^{+v}$, annihilation $\eta^{-v}$, and nearest-neighbour jump $\eta^{vu}$ on $\mathbb{N}^V$.
- `Papers.arxiv_2105_00880.nczrCreateWeight`, `nczrOtherWeight`, `nczrTotalWeight`: polynomial
  reinforcement weights under the convention $0^p = 1$ and $0^q = 0^r = 0$.
- `Papers.arxiv_2105_00880.nczrKernel`, `nczrLaw`: transition Markov kernel and canonical path
  law $\mathbb{P}_{\eta_0}$ of the NCZR process $H$.
- `Papers.arxiv_2105_00880.nczrRefKernel`, `nczrRefLaw`: auxiliary Balls-in-Bins kernel and path
  law $K^0$ (and stopped $K^\tau$) with feedback $k \mapsto k^p$ ($0^p = 1$).
- `Papers.arxiv_2105_00880.nczrPureCreateSet`, `nczrPureMonopolySet`, `nczrCreatEvent`,
  `nczrMonEvent`: pure-creation trajectory set $\mathcal{A}^+$, single-site creation set
  $\mathcal{B}^+$, eventual creation event $\mathrm{Creat}$, and monopoly event $\mathrm{Mon}$.
- `Papers.arxiv_2105_00880.nczrRnRatio`: finite-horizon Radon--Nikodym likelihood ratio
  $\frac{dH}{dK}(\eta_0^m)$.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 2 and Section 3
  (`\label{sec:NCZR}`, equations `\label{eq:defA+}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Section 2: Series and Path Shift Preliminaries -/

/-- Extended nonnegative series $\Sigma(g) = \sum_{k=0}^\infty g(k)$ of a real sequence `g`,
mapped via `ENNReal.ofReal`. -/
noncomputable def seriesSum (g : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (g k)

theorem seriesSum_def (g : ℕ → ℝ) : seriesSum g = ∑' k : ℕ, ENNReal.ofReal (g k) := by rfl

/-- For a nonnegative sequence `g : ℕ → ℝ`, `seriesSum g < ⊤` holds if and only if `g` is
summable in `ℝ`. -/
@[simp]
theorem seriesSum_lt_top_iff {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    seriesSum g < ⊤ ↔ Summable g := by
  rw [seriesSum_def]
  constructor
  · intro hlt
    have hnn : Summable (fun k ↦ Real.toNNReal (g k)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hlt.ne
    have heq : (fun k ↦ (Real.toNNReal (g k) : ℝ)) = g := by
      ext k; exact Real.coe_toNNReal (g k) (hg k)
    exact heq ▸ NNReal.summable_coe.mpr hnn
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hg hs]
    exact ENNReal.ofReal_lt_top

/-- Tail shift $\pi_a^\infty$ restricting a discrete-time trajectory `π : ℕ → α` to `[a, ∞)` via
`n ↦ π (n + a)`. -/
def pathTail {α : Type*} (π : ℕ → α) (a : ℕ) : ℕ → α :=
  fun n ↦ π (n + a)

theorem pathTail_def {α : Type*} (π : ℕ → α) (a : ℕ) : pathTail π a = fun n ↦ π (n + a) := by
  rfl

@[simp]
theorem pathTail_apply {α : Type*} (π : ℕ → α) (a n : ℕ) : pathTail π a n = π (n + a) := by
  rfl

@[simp]
theorem pathTail_zero {α : Type*} (π : ℕ → α) : pathTail π 0 = π := by
  ext n; simp

theorem pathTail_pathTail {α : Type*} (π : ℕ → α) (a b : ℕ) :
    pathTail (pathTail π a) b = pathTail π (a + b) := by
  ext n; simp [Nat.add_assoc, Nat.add_comm a b]

theorem pathTail_eq_shift_iterate {α : Type*} (π : ℕ → α) (a : ℕ) :
    pathTail π a = (shift α)^[a] π := by
  ext n
  rw [pathTail_apply, shift_iterate_apply]

/-! ### Section 3: Configuration Operations on $\mathbb{N}^V$ -/

section ConfigOps

variable {V : Type*}

/-- Particle creation $\eta^{+v}$ adding one particle at site `v` and leaving all other sites
unchanged. -/
noncomputable def nczrCreate (η : V → ℕ) (v : V) : V → ℕ := by
  classical exact Function.update η v (η v + 1)

theorem nczrCreate_def [DecidableEq V] (η : V → ℕ) (v : V) :
    nczrCreate η v = Function.update η v (η v + 1) := by
  ext w; simp only [nczrCreate]; classical congr!

@[simp]
theorem nczrCreate_self (η : V → ℕ) (v : V) : nczrCreate η v v = η v + 1 := by
  classical simp [nczrCreate]

@[simp]
theorem nczrCreate_of_ne (η : V → ℕ) {v w : V} (h : w ≠ v) : nczrCreate η v w = η w := by
  classical simp [nczrCreate, h]

theorem nczrCreate_apply [DecidableEq V] (η : V → ℕ) (v w : V) :
    nczrCreate η v w = if w = v then η v + 1 else η w := by
  by_cases h : w = v <;> simp [h]

/-- `v ↦ nczrCreate η v` is injective for every configuration `η`. -/
theorem nczrCreate_right_injective (η : V → ℕ) : Function.Injective (nczrCreate η) := by
  intro u v huv
  by_contra hne
  have h1 : nczrCreate η u u = nczrCreate η v u := congrFun huv u
  rw [nczrCreate_self, nczrCreate_of_ne η hne] at h1
  omega

/-- Particle annihilation $\eta^{-v}$ removing one particle at site `v` (totalized via truncated
subtraction on `ℕ`, used when `1 ≤ η v`). -/
noncomputable def nczrAnnihilate (η : V → ℕ) (v : V) : V → ℕ := by
  classical exact Function.update η v (η v - 1)

theorem nczrAnnihilate_def [DecidableEq V] (η : V → ℕ) (v : V) :
    nczrAnnihilate η v = Function.update η v (η v - 1) := by
  ext w; simp only [nczrAnnihilate]; classical congr!

@[simp]
theorem nczrAnnihilate_self (η : V → ℕ) (v : V) : nczrAnnihilate η v v = η v - 1 := by
  classical simp [nczrAnnihilate]

@[simp]
theorem nczrAnnihilate_of_ne (η : V → ℕ) {v w : V} (h : w ≠ v) :
    nczrAnnihilate η v w = η w := by
  classical simp [nczrAnnihilate, h]

/-- Nearest-neighbour particle jump $\eta^{vu}$ moving one particle from `v` to `u` (`u ≠ v`,
`1 ≤ η v`). -/
noncomputable def nczrJump (η : V → ℕ) (v u : V) : V → ℕ := by
  classical exact Function.update (Function.update η v (η v - 1)) u (η u + 1)

theorem nczrJump_def [DecidableEq V] (η : V → ℕ) (v u : V) :
    nczrJump η v u = Function.update (Function.update η v (η v - 1)) u (η u + 1) := by
  ext w; simp only [nczrJump]; classical congr!

@[simp]
theorem nczrJump_target (η : V → ℕ) (v u : V) : nczrJump η v u u = η u + 1 := by
  classical simp [nczrJump]

@[simp]
theorem nczrJump_source (η : V → ℕ) {v u : V} (hvu : v ≠ u) :
    nczrJump η v u v = η v - 1 := by
  classical simp [nczrJump, hvu]

@[simp]
theorem nczrJump_other (η : V → ℕ) {v u w : V} (hwv : w ≠ v) (hwu : w ≠ u) :
    nczrJump η v u w = η w := by
  classical simp [nczrJump, hwv, hwu]

/-- Creation never coincides with annihilation. -/
theorem nczrCreate_ne_nczrAnnihilate (η : V → ℕ) (v w : V) :
    nczrCreate η v ≠ nczrAnnihilate η w := by
  intro heq
  have hc := congrFun heq v
  rw [nczrCreate_self] at hc
  by_cases hvw : v = w
  · subst hvw; rw [nczrAnnihilate_self] at hc; omega
  · rw [nczrAnnihilate_of_ne η hvw] at hc; omega

/-- Creation never coincides with a nearest-neighbour jump. -/
theorem nczrCreate_ne_nczrJump (η : V → ℕ) (v : V) {w u : V} (hwu : w ≠ u) (hw : 1 ≤ η w) :
    nczrCreate η v ≠ nczrJump η w u := by
  intro heq
  have hcw := congrFun heq w
  rw [nczrJump_source η hwu] at hcw
  by_cases hvw : w = v
  · subst hvw; rw [nczrCreate_self] at hcw; omega
  · rw [nczrCreate_of_ne η hvw] at hcw; omega

/-- Annihilation never coincides with a nearest-neighbour jump. -/
theorem nczrAnnihilate_ne_nczrJump (η : V → ℕ) (v w u : V) :
    nczrAnnihilate η v ≠ nczrJump η w u := by
  intro heq
  have hcu := congrFun heq u
  rw [nczrJump_target] at hcu
  by_cases huv : u = v
  · subst huv; rw [nczrAnnihilate_self] at hcu; omega
  · rw [nczrAnnihilate_of_ne η huv] at hcu; omega

/-- Total particle count $N_\eta = \sum_{w \in V} \eta_w$ of a configuration $\eta \in \mathbb{N}^V$
on a finite vertex type `V`. -/
def particleCount [Fintype V] (η : V → ℕ) : ℕ :=
  ∑ w : V, η w

theorem particleCount_def [Fintype V] (η : V → ℕ) : particleCount η = ∑ w : V, η w := by rfl

@[simp]
theorem particleCount_nczrCreate [Fintype V] (η : V → ℕ) (v : V) :
    particleCount (nczrCreate η v) = particleCount η + 1 := by
  classical
  simp only [particleCount_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ η (Finset.mem_univ v), nczrCreate_self]
  have hrest : ∑ x ∈ Finset.univ.erase v, nczrCreate η v x =
      ∑ x ∈ Finset.univ.erase v, η x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact nczrCreate_of_ne η (Finset.ne_of_mem_erase hx)
  rw [hrest]
  omega

@[simp]
theorem particleCount_nczrAnnihilate [Fintype V] (η : V → ℕ) {v : V} (hv : 1 ≤ η v) :
    particleCount (nczrAnnihilate η v) = particleCount η - 1 := by
  classical
  simp only [particleCount_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ η (Finset.mem_univ v), nczrAnnihilate_self]
  have hrest : ∑ x ∈ Finset.univ.erase v, nczrAnnihilate η v x =
      ∑ x ∈ Finset.univ.erase v, η x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact nczrAnnihilate_of_ne η (Finset.ne_of_mem_erase hx)
  rw [hrest]
  omega

@[simp]
theorem particleCount_nczrJump [Fintype V] (η : V → ℕ) {v u : V} (hvu : v ≠ u) (hv : 1 ≤ η v) :
    particleCount (nczrJump η v u) = particleCount η := by
  have h1 : nczrJump η v u = nczrCreate (nczrAnnihilate η v) u := by
    ext w
    by_cases hwu : w = u
    · subst hwu
      rw [nczrJump_target, nczrCreate_self, nczrAnnihilate_of_ne η hvu.symm]
    · by_cases hwv : w = v
      · subst hwv
        rw [nczrJump_source η hvu, nczrCreate_of_ne _ hwu, nczrAnnihilate_self]
      · rw [nczrJump_other η hwv hwu, nczrCreate_of_ne _ hwu, nczrAnnihilate_of_ne _ hwv]
  rw [h1, particleCount_nczrCreate, particleCount_nczrAnnihilate η hv]
  have hle : η v ≤ ∑ w : V, η w :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hpos : 1 ≤ particleCount η := hv.trans hle
  omega

end ConfigOps

/-! ### Section 3: NCZR Reinforcement Weights -/

/-- Creation weight $k^p$ on `ℕ` under the paper's zero-configuration convention $0^p = 1$
(`ER_Polynomial_Reinforcement_RW-R2.tex`, line 649). -/
noncomputable def nczrCreateWeight (p : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (k : ℝ) ^ p

theorem nczrCreateWeight_def (p : ℝ) (k : ℕ) :
    nczrCreateWeight p k = if k = 0 then 1 else (k : ℝ) ^ p := by rfl

@[simp]
theorem nczrCreateWeight_zero (p : ℝ) : nczrCreateWeight p 0 = 1 := by rfl

@[simp]
theorem nczrCreateWeight_of_pos (p : ℝ) {k : ℕ} (hk : 0 < k) :
    nczrCreateWeight p k = (k : ℝ) ^ p := by
  rw [nczrCreateWeight_def]
  split_ifs with h
  · omega
  · rfl

theorem nczrCreateWeight_pos (p : ℝ) (k : ℕ) : 0 < nczrCreateWeight p k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · rw [nczrCreateWeight_of_pos p hk]
    positivity

/-- Annihilation and jump weight $k^s$ on `ℕ` under the paper's convention $0^q = 0^r = 0$
(`ER_Polynomial_Reinforcement_RW-R2.tex`, line 649). -/
noncomputable def nczrOtherWeight (s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ s

theorem nczrOtherWeight_def (s : ℝ) (k : ℕ) :
    nczrOtherWeight s k = if k = 0 then 0 else (k : ℝ) ^ s := by rfl

@[simp]
theorem nczrOtherWeight_zero (s : ℝ) : nczrOtherWeight s 0 = 0 := by rfl

@[simp]
theorem nczrOtherWeight_of_pos (s : ℝ) {k : ℕ} (hk : 0 < k) :
    nczrOtherWeight s k = (k : ℝ) ^ s := by
  rw [nczrOtherWeight_def]
  split_ifs with h
  · omega
  · rfl

theorem nczrOtherWeight_nonneg (s : ℝ) (k : ℕ) : 0 ≤ nczrOtherWeight s k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · rw [nczrOtherWeight_of_pos s hk]
    positivity

theorem nczrOtherWeight_pos (s : ℝ) {k : ℕ} (hk : 0 < k) : 0 < nczrOtherWeight s k := by
  rw [nczrOtherWeight_of_pos s hk]
  positivity

/-! ### Section 3: NCZR and Auxiliary Reference Kernels and Path Laws -/

section NCZRKernels

variable {V : Type*} [Fintype V]

/-- Total creation weight $\sum_{w \in V} \eta_w^p$ ($0^p = 1$). -/
noncomputable def nczrCreateSum (p : ℝ) (η : V → ℕ) : ℝ :=
  ∑ w : V, nczrCreateWeight p (η w)

theorem nczrCreateSum_def (p : ℝ) (η : V → ℕ) :
    nczrCreateSum p η = ∑ w : V, nczrCreateWeight p (η w) := by rfl

theorem nczrCreateSum_pos [Nonempty V] (p : ℝ) (η : V → ℕ) : 0 < nczrCreateSum p η :=
  Finset.sum_pos (fun w _ ↦ nczrCreateWeight_pos p (η w)) Finset.univ_nonempty

/-- Total NCZR normalizing denominator
$\sum_{w \in V} [\eta_w^p + \eta_w^q + \deg_G(w)\,\eta_w^r]$. -/
noncomputable def nczrTotalWeight (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) : ℝ :=
  ∑ w : V, (nczrCreateWeight p (η w) + nczrOtherWeight q (η w) +
    ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (η w))

theorem nczrTotalWeight_def (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    nczrTotalWeight G p q r η =
      ∑ w : V, (nczrCreateWeight p (η w) + nczrOtherWeight q (η w) +
        ((G.neighborSet w).ncard : ℝ) * nczrOtherWeight r (η w)) := by rfl

private theorem ncard_neighborSet_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (G.neighborSet w).ncard = G.degree w := by
  have h1 : (G.neighborSet w).ncard = ((G.neighborFinset w : Finset V) : Set V).ncard :=
    congrArg Set.ncard (G.coe_neighborFinset w).symm
  rw [h1, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]

theorem nczrTotalWeight_eq_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] (p q r : ℝ)
    (η : V → ℕ) :
    nczrTotalWeight G p q r η =
      ∑ w : V, (nczrCreateWeight p (η w) + nczrOtherWeight q (η w) +
        (G.degree w : ℝ) * nczrOtherWeight r (η w)) := by
  simp only [nczrTotalWeight_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ncard_neighborSet_eq_degree G w]

theorem nczrCreateSum_le_nczrTotalWeight (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    nczrCreateSum p η ≤ nczrTotalWeight G p q r η := by
  rw [nczrCreateSum_def, nczrTotalWeight_def]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hq := nczrOtherWeight_nonneg q (η w)
  have hr := nczrOtherWeight_nonneg r (η w)
  have hd : (0 : ℝ) ≤ ((G.neighborSet w).ncard : ℝ) := Nat.cast_nonneg _
  linarith [mul_nonneg hd hr]

theorem nczrTotalWeight_pos [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    0 < nczrTotalWeight G p q r η :=
  (nczrCreateSum_pos p η).trans_le (nczrCreateSum_le_nczrTotalWeight G p q r η)

private abbrev NCZRMove (V : Type*) (G : SimpleGraph V) :=
  V ⊕ V ⊕ {e : V × V // G.Adj e.1 e.2}

private noncomputable def nczrMoveTarget (G : SimpleGraph V) (η : V → ℕ) :
    NCZRMove V G → (V → ℕ)
  | Sum.inl v => nczrCreate η v
  | Sum.inr (Sum.inl v) => nczrAnnihilate η v
  | Sum.inr (Sum.inr e) => nczrJump η e.1.1 e.1.2

private noncomputable def nczrMoveProb (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    NCZRMove V G → ℝ≥0∞
  | Sum.inl v => ENNReal.ofReal (nczrCreateWeight p (η v) / nczrTotalWeight G p q r η)
  | Sum.inr (Sum.inl v) => ENNReal.ofReal (nczrOtherWeight q (η v) / nczrTotalWeight G p q r η)
  | Sum.inr (Sum.inr e) => ENNReal.ofReal (nczrOtherWeight r (η e.1.1) / nczrTotalWeight G p q r η)

private theorem sum_nczrMoveProb [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    by classical exact ∑ m : NCZRMove V G, nczrMoveProb G p q r η m = 1 := by
  classical
  have htot : 0 < nczrTotalWeight G p q r η := nczrTotalWeight_pos G p q r η
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  have h1 : ∑ v : V, nczrMoveProb G p q r η (Sum.inl v) =
      ENNReal.ofReal ((∑ v : V, nczrCreateWeight p (η v)) / nczrTotalWeight G p q r η) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
    · rfl
    · intro v _; exact div_nonneg (nczrCreateWeight_pos p (η v)).le htot.le
  have h2 : ∑ v : V, nczrMoveProb G p q r η (Sum.inr (Sum.inl v)) =
      ENNReal.ofReal ((∑ v : V, nczrOtherWeight q (η v)) / nczrTotalWeight G p q r η) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
    · rfl
    · intro v _; exact div_nonneg (nczrOtherWeight_nonneg q (η v)) htot.le
  have h3 : ∑ e : {e : V × V // G.Adj e.1 e.2}, nczrMoveProb G p q r η (Sum.inr (Sum.inr e)) =
      ENNReal.ofReal ((∑ v : V, ((G.neighborSet v).ncard : ℝ) * nczrOtherWeight r (η v)) /
        nczrTotalWeight G p q r η) := by
    have hbij : ∑ e : {e : V × V // G.Adj e.1 e.2}, nczrOtherWeight r (η e.1.1) =
        ∑ v : V, ((G.neighborSet v).ncard : ℝ) * nczrOtherWeight r (η v) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun e : {e : V × V // G.Adj e.1 e.2} ↦ e.1.1) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcard : ({e : {e : V × V // G.Adj e.1 e.2} | e.1.1 = v} : Finset _).card =
          (G.neighborSet v).ncard := by
        rw [ncard_neighborSet_eq_degree G v, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun e _ ↦ e.1.2) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [SimpleGraph.mem_neighborFinset, ← he]
          exact e.2
        · rintro ⟨⟨a₁, b₁⟩, h₁⟩ he₁ ⟨⟨a₂, b₂⟩, h₂⟩ he₂ hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          subst he₁ he₂ hb; rfl
        · intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨(v, u), hu⟩, by simp, rfl⟩
      have hconst : ∑ e ∈ Finset.univ.filter (fun e : {e : V × V // G.Adj e.1 e.2} ↦ e.1.1 = v),
            nczrOtherWeight r (η e.1.1) =
          ∑ _e ∈ Finset.univ.filter (fun e : {e : V × V // G.Adj e.1 e.2} ↦ e.1.1 = v),
            nczrOtherWeight r (η v) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [he]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      exact congrArg (· * nczrOtherWeight r (η v)) (congrArg Nat.cast hcard)
    have hedge : ∑ e : {e : V × V // G.Adj e.1 e.2},
          nczrOtherWeight r (η e.1.1) / nczrTotalWeight G p q r η =
        (∑ v : V, ((G.neighborSet v).ncard : ℝ) * nczrOtherWeight r (η v)) /
          nczrTotalWeight G p q r η := by
      rw [← Finset.sum_div, hbij]
    simp only [nczrMoveProb]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun e _ ↦ div_nonneg (nczrOtherWeight_nonneg r (η e.1.1)) htot.le), hedge]
  rw [h1, h2, h3]
  have hs1 : 0 ≤ (∑ v : V, nczrCreateWeight p (η v)) / nczrTotalWeight G p q r η :=
    div_nonneg (Finset.sum_nonneg fun v _ ↦ (nczrCreateWeight_pos p (η v)).le) htot.le
  have hs2 : 0 ≤ (∑ v : V, nczrOtherWeight q (η v)) / nczrTotalWeight G p q r η :=
    div_nonneg (Finset.sum_nonneg fun v _ ↦ nczrOtherWeight_nonneg q (η v)) htot.le
  have hs3 : 0 ≤ (∑ v : V, ((G.neighborSet v).ncard : ℝ) * nczrOtherWeight r (η v)) /
      nczrTotalWeight G p q r η :=
    div_nonneg (Finset.sum_nonneg fun v _ ↦
      mul_nonneg (Nat.cast_nonneg _) (nczrOtherWeight_nonneg r (η v))) htot.le
  rw [← ENNReal.ofReal_add hs1 hs2, ← ENNReal.ofReal_add (add_nonneg hs1 hs2) hs3]
  have hsum : (∑ v : V, nczrCreateWeight p (η v)) / nczrTotalWeight G p q r η +
      (∑ v : V, nczrOtherWeight q (η v)) / nczrTotalWeight G p q r η +
      (∑ v : V, ((G.neighborSet v).ncard : ℝ) * nczrOtherWeight r (η v)) /
        nczrTotalWeight G p q r η = 1 := by
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← nczrTotalWeight_def, div_self htot.ne']
  rw [hsum, ENNReal.ofReal_one]

/-- One-step transition `PMF` of the NCZR process from configuration `η`. -/
noncomputable def nczrPMF [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ) :
    PMF (V → ℕ) := by
  classical
  exact (PMF.ofFintype (nczrMoveProb G p q r η) (sum_nczrMoveProb G p q r η)).map
    (nczrMoveTarget G η)

/-- Transition Markov kernel of the NCZR process on $\mathbb{N}^V$. -/
noncomputable def nczrKernel [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) :
    Kernel (V → ℕ) (V → ℕ) :=
  Kernel.ofPMF (nczrPMF G p q r)

theorem nczrKernel_def [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) :
    nczrKernel G p q r = Kernel.ofPMF (nczrPMF G p q r) := by rfl

instance instIsMarkovKernelNczrKernel [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) :
    IsMarkovKernel (nczrKernel G p q r) := by
  rw [nczrKernel_def]; infer_instance

/-- Canonical path law $\mathbb{P}_{\eta_0}$ on $(\mathbb{N}^V)^{\mathbb{N}}$ of the NCZR Markov
chain $H$ started at configuration $\eta_0$. -/
noncomputable def nczrLaw [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) :
    Measure (ℕ → V → ℕ) :=
  markovChainLaw (Measure.dirac η₀) (nczrKernel G p q r)

theorem nczrLaw_def [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η₀ : V → ℕ) :
    nczrLaw G p q r η₀ = markovChainLaw (Measure.dirac η₀) (nczrKernel G p q r) := by rfl

instance instIsProbabilityMeasureNczrLaw [Nonempty V] (G : SimpleGraph V) (p q r : ℝ)
    (η₀ : V → ℕ) : IsProbabilityMeasure (nczrLaw G p q r η₀) := by
  rw [nczrLaw_def]; infer_instance

/-- Exact one-step creation transition probability
$\mathbb{P}(H(n+1) = \eta^{+v} \mid H(n) = \eta) = \eta_v^p / Z(\eta)$ of the NCZR kernel. -/
@[simp]
theorem nczrKernel_apply_create [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ)
    (v : V) :
    nczrKernel G p q r η {nczrCreate η v} =
      ENNReal.ofReal (nczrCreateWeight p (η v) / nczrTotalWeight G p q r η) := by
  classical
  rw [nczrKernel_def, Kernel.ofPMF_apply_singleton, nczrPMF, PMF.map_apply, tsum_fintype]
  rw [Fintype.sum_eq_single (Sum.inl v : NCZRMove V G)]
  · simp [nczrMoveTarget, nczrMoveProb]
  · intro m hm
    rcases m with u | (u | ⟨⟨u, w⟩, huw⟩)
    · have huv : u ≠ v := fun h ↦ hm (by rw [h])
      have hne : nczrCreate η v ≠ nczrCreate η u :=
        fun h ↦ huv (nczrCreate_right_injective η h.symm)
      simp [nczrMoveTarget, hne]
    · have hne := nczrCreate_ne_nczrAnnihilate η v u
      simp [nczrMoveTarget, hne]
    · by_cases hu : 1 ≤ η u
      · have hne := nczrCreate_ne_nczrJump η v (G.ne_of_adj huw) hu
        simp [nczrMoveTarget, hne]
      · have hu0 : η u = 0 := by omega
        simp [nczrMoveProb, hu0]

/-- Exact one-step annihilation transition probability
$\mathbb{P}(H(n+1) = \eta^{-v} \mid H(n) = \eta) = \eta_v^q / Z(\eta)$ when $1 \le \eta_v$. -/
@[simp]
theorem nczrKernel_apply_annihilate [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ)
    {v : V} (hv : 1 ≤ η v) :
    nczrKernel G p q r η {nczrAnnihilate η v} =
      ENNReal.ofReal (nczrOtherWeight q (η v) / nczrTotalWeight G p q r η) := by
  classical
  rw [nczrKernel_def, Kernel.ofPMF_apply_singleton, nczrPMF, PMF.map_apply, tsum_fintype]
  rw [Fintype.sum_eq_single (Sum.inr (Sum.inl v) : NCZRMove V G)]
  · simp [nczrMoveTarget, nczrMoveProb]
  · intro m hm
    rcases m with u | (u | ⟨⟨u, w⟩, huw⟩)
    · have hne := (nczrCreate_ne_nczrAnnihilate η u v).symm
      simp [nczrMoveTarget, hne]
    · have huv : u ≠ v := fun h ↦ hm (by rw [h])
      by_cases hu : 1 ≤ η u
      · have hne : nczrAnnihilate η v ≠ nczrAnnihilate η u := by
          intro h
          have hc := congrFun h v
          rw [nczrAnnihilate_self, nczrAnnihilate_of_ne η huv.symm] at hc
          omega
        simp [nczrMoveTarget, hne]
      · have hu0 : η u = 0 := by omega
        simp [nczrMoveProb, hu0]
    · have hne := nczrAnnihilate_ne_nczrJump η v u w
      simp [nczrMoveTarget, hne]

/-- Exact one-step jump transition probability
$\mathbb{P}(H(n+1) = \eta^{vu} \mid H(n) = \eta) = \eta_v^r / Z(\eta)$ when $1 \le \eta_v$ and
$v \sim_G u$. -/
@[simp]
theorem nczrKernel_apply_jump [Nonempty V] (G : SimpleGraph V) (p q r : ℝ) (η : V → ℕ)
    {v u : V} (hvu : G.Adj v u) (hv : 1 ≤ η v) :
    nczrKernel G p q r η {nczrJump η v u} =
      ENNReal.ofReal (nczrOtherWeight r (η v) / nczrTotalWeight G p q r η) := by
  classical
  rw [nczrKernel_def, Kernel.ofPMF_apply_singleton, nczrPMF, PMF.map_apply, tsum_fintype]
  rw [Fintype.sum_eq_single (Sum.inr (Sum.inr ⟨(v, u), hvu⟩) : NCZRMove V G)]
  · simp [nczrMoveTarget, nczrMoveProb]
  · intro m hm
    rcases m with w | (w | ⟨⟨w₁, w₂⟩, hw⟩)
    · have hne := (nczrCreate_ne_nczrJump η w (G.ne_of_adj hvu) hv).symm
      simp [nczrMoveTarget, hne]
    · have hne := (nczrAnnihilate_ne_nczrJump η w v u).symm
      simp [nczrMoveTarget, hne]
    · by_cases hpos : 1 ≤ η w₁
      · have hpair : (w₁, w₂) ≠ (v, u) := by
          intro hp; apply hm; congr 2; exact Subtype.ext hp
        have hne : nczrJump η v u ≠ nczrJump η w₁ w₂ := by
          intro h
          have hne_vu : v ≠ u := G.ne_of_adj hvu
          have hne_w : w₁ ≠ w₂ := G.ne_of_adj hw
          have hu_eq : w₂ = u := by
            by_contra hwu
            have hc := congrFun h u
            rw [nczrJump_target] at hc
            by_cases huw₁ : u = w₁
            · subst huw₁
              rw [nczrJump_source η hne_w] at hc
              omega
            · rw [nczrJump_other η huw₁ (Ne.symm hwu)] at hc
              omega
          subst hu_eq
          have hv_eq : w₁ = v := by
            by_contra hwv
            have hc := congrFun h v
            rw [nczrJump_source η hne_vu, nczrJump_other η (Ne.symm hwv) hne_vu] at hc
            omega
          subst hv_eq
          exact hpair rfl
        simp [nczrMoveTarget, hne]
      · have hw0 : η w₁ = 0 := by omega
        simp [nczrMoveProb, hw0]

end NCZRKernels

/-! ### Auxiliary Balls-in-Bins Reference Process $K^\tau$ -/

section NCZRRef

private noncomputable def nczrRefProb {V : Type*} [Fintype V] (p : ℝ) (η : V → ℕ)
    (v : V) : ℝ≥0∞ :=
  ENNReal.ofReal (nczrCreateWeight p (η v) / nczrCreateSum p η)

private theorem sum_nczrRefProb {V : Type*} [Fintype V] [Nonempty V] (p : ℝ) (η : V → ℕ) :
    ∑ v : V, nczrRefProb p η v = 1 := by
  have hpos : 0 < nczrCreateSum p η := nczrCreateSum_pos p η
  simp only [nczrRefProb]
  rw [← ENNReal.ofReal_sum_of_nonneg
      (fun v _ ↦ div_nonneg (nczrCreateWeight_pos p (η v)).le hpos.le),
    ← Finset.sum_div, ← nczrCreateSum_def, div_self hpos.ne', ENNReal.ofReal_one]

/-- One-step `PMF` of the auxiliary pure-creation Balls-in-Bins reference chain $K^\tau$ with
feedback $k \mapsto k^p$ ($0^p = 1$). -/
noncomputable def nczrRefPMF (V : Type*) [Fintype V] [Nonempty V] (p : ℝ) (η : V → ℕ) :
    PMF (V → ℕ) :=
  (PMF.ofFintype (nczrRefProb p η) (sum_nczrRefProb p η)).map (nczrCreate η)

/-- Transition Markov kernel of the auxiliary Balls-in-Bins reference process $K^\tau$. -/
noncomputable def nczrRefKernel (V : Type*) [Fintype V] [Nonempty V] (p : ℝ) :
    Kernel (V → ℕ) (V → ℕ) :=
  Kernel.ofPMF (nczrRefPMF V p)

theorem nczrRefKernel_def (V : Type*) [Fintype V] [Nonempty V] (p : ℝ) :
    nczrRefKernel V p = Kernel.ofPMF (nczrRefPMF V p) := by rfl

instance instIsMarkovKernelNczrRefKernel {V : Type*} [Fintype V] [Nonempty V] (p : ℝ) :
    IsMarkovKernel (nczrRefKernel V p) := by
  rw [nczrRefKernel_def]; infer_instance

/-- Path law of the auxiliary Balls-in-Bins reference chain $K^0$ started at $\eta_0$ (and of the
post-$\tau$ shifted chain $(K^\tau)_{\tau + \cdot}$ conditioned on $H(\tau) = \eta_0$). -/
noncomputable def nczrRefLaw {V : Type*} [Fintype V] [Nonempty V] (p : ℝ) (η₀ : V → ℕ) :
    Measure (ℕ → V → ℕ) :=
  markovChainLaw (Measure.dirac η₀) (nczrRefKernel V p)

theorem nczrRefLaw_def {V : Type*} [Fintype V] [Nonempty V] (p : ℝ) (η₀ : V → ℕ) :
    nczrRefLaw p η₀ = markovChainLaw (Measure.dirac η₀) (nczrRefKernel V p) := by rfl

instance instIsProbabilityMeasureNczrRefLaw {V : Type*} [Fintype V] [Nonempty V] (p : ℝ)
    (η₀ : V → ℕ) : IsProbabilityMeasure (nczrRefLaw p η₀) := by
  rw [nczrRefLaw_def]; infer_instance

@[simp]
theorem nczrRefKernel_apply_create {V : Type*} [Fintype V] [Nonempty V] (p : ℝ) (η : V → ℕ)
    (v : V) :
    nczrRefKernel V p η {nczrCreate η v} =
      ENNReal.ofReal (nczrCreateWeight p (η v) / nczrCreateSum p η) := by
  rw [nczrRefKernel_def, Kernel.ofPMF_apply_singleton, nczrRefPMF, PMF.map_apply, tsum_fintype]
  rw [Fintype.sum_eq_single v]
  · simp [nczrRefProb]
  · intro u huv
    have hne : nczrCreate η v ≠ nczrCreate η u :=
      fun h ↦ huv (nczrCreate_right_injective η h.symm)
    simp [hne]

/-- Finite-horizon Radon--Nikodym likelihood ratio
$\frac{dH}{dK}(\eta_0^m) =
\frac{\mathbb{P}_{\eta_0}(H_0^m = \eta)}{\mathbb{P}_{\eta_0}(K_0^m = \eta)}$
on $(m+1)$-step prefixes. -/
noncomputable def nczrRnRatio {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (p q r : ℝ) (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ) : ℝ :=
  (((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1).real {η}) /
    (((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η})

theorem nczrRnRatio_def {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (p q r : ℝ)
    (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ) :
    nczrRnRatio G p q r η₀ m η =
      (((nczrLaw G p q r η₀).map fun h (i : Fin (m + 1)) ↦ h i.1).real {η}) /
        (((nczrRefLaw p η₀).map fun k (i : Fin (m + 1)) ↦ k i.1).real {η}) := by rfl

end NCZRRef

/-! ### Section 3: NCZR Events ($\mathcal{A}^+$, $\mathcal{B}^+$, $\mathrm{Creat}$, $\mathrm{Mon}$)
and Spliced Paths -/

section NCZREvents

variable {V : Type*}

/-- Spliced trajectory agreeing with `h` on `[0, τ h]` and continuing along `k (n - τ h)` for
`n > τ h` (`ER_Polynomial_Reinforcement_RW-R2.tex`, Section 3, lines 661--670). -/
def nczrSplicePath (τ : (ℕ → V → ℕ) → ℕ) (h k : ℕ → V → ℕ) : ℕ → V → ℕ :=
  fun n ↦ if n ≤ τ h then h n else k (n - τ h)

theorem nczrSplicePath_def (τ : (ℕ → V → ℕ) → ℕ) (h k : ℕ → V → ℕ) :
    nczrSplicePath τ h k = fun n ↦ if n ≤ τ h then h n else k (n - τ h) := by rfl

@[simp]
theorem nczrSplicePath_of_le {τ : (ℕ → V → ℕ) → ℕ} {h k : ℕ → V → ℕ} {n : ℕ} (hn : n ≤ τ h) :
    nczrSplicePath τ h k n = h n := by
  rw [nczrSplicePath_def]
  dsimp only
  split_ifs
  rfl

@[simp]
theorem nczrSplicePath_of_gt {τ : (ℕ → V → ℕ) → ℕ} {h k : ℕ → V → ℕ} {n : ℕ} (hn : τ h < n) :
    nczrSplicePath τ h k n = k (n - τ h) := by
  rw [nczrSplicePath_def]
  dsimp only
  split_ifs with hle
  · omega
  · rfl

/-- Law of the spliced auxiliary process $K^\tau$ associated to $H$ started at $\eta_0$ and a
stopping time $\tau : (\mathbb{N} \to V \to \mathbb{N}) \to \mathbb{N}$. -/
noncomputable def nczrAuxStoppedLaw [Fintype V] [Nonempty V] (G : SimpleGraph V) (p q r : ℝ)
    (η₀ : V → ℕ) (τ : (ℕ → V → ℕ) → ℕ) : Measure (ℕ → V → ℕ) :=
  (nczrLaw G p q r η₀).bind fun h ↦
    (nczrRefLaw p (h (τ h))).map (nczrSplicePath τ h)

theorem nczrAuxStoppedLaw_def [Fintype V] [Nonempty V] (G : SimpleGraph V) (p q r : ℝ)
    (η₀ : V → ℕ) (τ : (ℕ → V → ℕ) → ℕ) :
    nczrAuxStoppedLaw G p q r η₀ τ =
      (nczrLaw G p q r η₀).bind fun h ↦ (nczrRefLaw p (h (τ h))).map (nczrSplicePath τ h) := by
  rfl

/-- Pure-creation trajectory set $\mathcal{A}^+$: at every step
$n \in \mathbb{N}$ there exists a site $v \in V$ such that $\eta(n+1) = \eta(n)^{+v}$. -/
def nczrPureCreateSet (V : Type*) : Set (ℕ → V → ℕ) :=
  {η | ∀ n : ℕ, ∃ v : V, η (n + 1) = nczrCreate (η n) v}

theorem nczrPureCreateSet_def (V : Type*) :
    nczrPureCreateSet V = {η | ∀ n : ℕ, ∃ v : V, η (n + 1) = nczrCreate (η n) v} := by rfl

@[simp]
theorem mem_nczrPureCreateSet_iff {η : ℕ → V → ℕ} :
    η ∈ nczrPureCreateSet V ↔ ∀ n : ℕ, ∃ v : V, η (n + 1) = nczrCreate (η n) v := by rfl

/-- Finite-horizon pure-creation prefix condition $\eta_0^m \in \mathcal{A}^+$ starting at $\eta_0$:
$\eta(0) = \eta_0$ and for every $0 \le k < m$ there exists $v \in V$ with
$\eta(k+1) = \eta(k)^{+v}$. -/
def nczrPureCreatePrefix (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ) : Prop :=
  η 0 = η₀ ∧ ∀ k : Fin m, ∃ v : V, η k.succ = nczrCreate (η k.castSucc) v

theorem nczrPureCreatePrefix_def (η₀ : V → ℕ) (m : ℕ) (η : Fin (m + 1) → V → ℕ) :
    nczrPureCreatePrefix η₀ m η ↔
      η 0 = η₀ ∧ ∀ k : Fin m, ∃ v : V, η k.succ = nczrCreate (η k.castSucc) v := by rfl

/-- Pure single-site creation trajectory set $\mathcal{B}^+$: there exists a
site $w \in V$ such that $\eta(n+1) = \eta(n)^{+w}$ for all $n \in \mathbb{N}$. -/
def nczrPureMonopolySet (V : Type*) : Set (ℕ → V → ℕ) :=
  {η | ∃ w : V, ∀ n : ℕ, η (n + 1) = nczrCreate (η n) w}

theorem nczrPureMonopolySet_def (V : Type*) :
    nczrPureMonopolySet V = {η | ∃ w : V, ∀ n : ℕ, η (n + 1) = nczrCreate (η n) w} := by rfl

@[simp]
theorem mem_nczrPureMonopolySet_iff {η : ℕ → V → ℕ} :
    η ∈ nczrPureMonopolySet V ↔ ∃ w : V, ∀ n : ℕ, η (n + 1) = nczrCreate (η n) w := by rfl

theorem nczrPureMonopolySet_subset_nczrPureCreateSet :
    nczrPureMonopolySet V ⊆ nczrPureCreateSet V := by
  rintro η ⟨w, hw⟩ n
  exact ⟨w, hw n⟩

/-- Eventual pure-creation event $\mathrm{Creat}$ (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 651 & `\label{eq:createA+}`). -/
def nczrCreatEvent (V : Type*) : Set (ℕ → V → ℕ) :=
  {η | ∃ m : ℕ, ∀ n ≥ m, ∃ v : V, η (n + 1) = nczrCreate (η n) v}

theorem nczrCreatEvent_def (V : Type*) :
    nczrCreatEvent V = {η | ∃ m : ℕ, ∀ n ≥ m, ∃ v : V, η (n + 1) = nczrCreate (η n) v} := by rfl

@[simp]
theorem mem_nczrCreatEvent_iff {η : ℕ → V → ℕ} :
    η ∈ nczrCreatEvent V ↔ ∃ m : ℕ, ∀ n ≥ m, ∃ v : V, η (n + 1) = nczrCreate (η n) v := by rfl

/-- Identity `\label{eq:createA+}`:
$\mathrm{Creat} = \{\eta : \exists n, \eta_n^\infty \in \mathcal{A}^+\}$. -/
theorem nczrCreatEvent_eq_exists_pathTail :
    nczrCreatEvent V = {η | ∃ m : ℕ, pathTail η m ∈ nczrPureCreateSet V} := by
  ext η
  simp only [mem_nczrCreatEvent_iff, Set.mem_ofPred_eq, mem_nczrPureCreateSet_iff, pathTail_apply]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, fun n ↦ by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hm (n + m) (Nat.le_add_left m n)⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun n hn ↦ ?_⟩
    simpa [Nat.sub_add_cancel hn, Nat.add_right_comm] using hm (n - m)

/-- Monopoly event $\mathrm{Mon}$ (`ER_Polynomial_Reinforcement_RW-R2.tex`, lines 188, 587, 651):
there exists a unique site $w \in V$ such that eventually $\eta(n+1) = \eta(n)^{+w}$ for all
$n \ge m$. -/
def nczrMonEvent (V : Type*) : Set (ℕ → V → ℕ) :=
  {η | ∃! w : V, ∃ m : ℕ, ∀ n ≥ m, η (n + 1) = nczrCreate (η n) w}

theorem nczrMonEvent_def (V : Type*) :
    nczrMonEvent V = {η | ∃! w : V, ∃ m : ℕ, ∀ n ≥ m, η (n + 1) = nczrCreate (η n) w} := by rfl

/-- Uniqueness of the monopolistic site $w$ is automatic once $\eta(n+1) = \eta(n)^{+w}$ holds for
all sufficiently large $n$. -/
theorem mem_nczrMonEvent_iff_exists {η : ℕ → V → ℕ} :
    η ∈ nczrMonEvent V ↔ ∃ w : V, ∃ m : ℕ, ∀ n ≥ m, η (n + 1) = nczrCreate (η n) w := by
  rw [nczrMonEvent_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, _⟩; exact ⟨w, hw⟩
  · rintro ⟨w, m, hm⟩
    refine ⟨w, ⟨m, hm⟩, fun w' ⟨m', hm'⟩ ↦ ?_⟩
    have h1 := hm (max m m') (le_max_left m m')
    have h2 := hm' (max m m') (le_max_right m m')
    exact nczrCreate_right_injective (η (max m m')) (h2.symm.trans h1)

theorem nczrMonEvent_eq_exists_pathTail :
    nczrMonEvent V = {η | ∃ m : ℕ, pathTail η m ∈ nczrPureMonopolySet V} := by
  ext η
  rw [mem_nczrMonEvent_iff_exists, Set.mem_ofPred_eq]
  simp only [mem_nczrPureMonopolySet_iff, pathTail_apply]
  constructor
  · rintro ⟨w, m, hm⟩
    refine ⟨m, w, fun n ↦ ?_⟩
    simpa [Nat.add_right_comm] using hm (n + m) (Nat.le_add_left m n)
  · rintro ⟨m, w, hm⟩
    refine ⟨w, m, fun n hn ↦ ?_⟩
    simpa [Nat.sub_add_cancel hn, Nat.add_right_comm] using hm (n - m)

theorem nczrMonEvent_subset_nczrCreatEvent : nczrMonEvent V ⊆ nczrCreatEvent V := by
  rw [nczrMonEvent_eq_exists_pathTail, nczrCreatEvent_eq_exists_pathTail]
  rintro η ⟨m, hm⟩
  exact ⟨m, nczrPureMonopolySet_subset_nczrPureCreateSet hm⟩

end NCZREvents

end Papers.arxiv_2105_00880
