module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ising Energy Landscape Definitions and Basic API

Core definitions for the finite-graph Ising Hamiltonian, total energy margin, perturbed coupling
and external-field parameters, ground states, and spin/link overlap difference sets.

## Main declarations
- `Papers.«arxiv-2105.00449».edgeMatrix`: symmetric coupling matrix embedding `J : G.edgeSet → ℝ`
  for `ProbabilityTheory.isingHamiltonian`.
- `Papers.«arxiv-2105.00449».isingEnergy`: Ising Hamiltonian $H(\sigma)$ on a finite simple
  graph, bridged to `ProbabilityTheory.isingHamiltonian`.
- `Papers.«arxiv-2105.00449».totalMargin`: total energy margin
  $R_H = \max_{\xi,\eta}|H(\xi)-H(\eta)|$.
- `Papers.«arxiv-2105.00449».graphSizeParam`: graph size parameter $k_G = |E| + |V|$.
- `Papers.«arxiv-2105.00449».couplingsEnergy`: coupling-and-field squared norm
  $v_H = \sum_b J_b^2 + \sum_x h_x^2$.
- `Papers.«arxiv-2105.00449».IsPerturbedWithin`: uniform perturbation bound
  $|J_b - J'_b| \le \delta$ and $|h_x - h'_x| \le \delta$.
- `Papers.«arxiv-2105.00449».binaryTrunc`: binary round-off truncation at $N$ fractional bits.
- `Papers.«arxiv-2105.00449».IsGroundState`: ground state predicate for a Hamiltonian.
- `Papers.«arxiv-2105.00449».spinDiffSet`, `Papers.«arxiv-2105.00449».linkDiffSet`:
  spin and link disagreement sets $D_{\sigma,\tau}$ and $W_{\sigma,\tau}$.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 2 (`sec:settings`, lines 191–210): `isingEnergy`, `IsPerturbedWithin`, `binaryTrunc`,
  `IsGroundState`.
- Section 3 (`sec:solutions`, lines 255–261, 285, 311–315): `totalMargin`, `graphSizeParam`,
  `couplingsEnergy`, `spinDiffSet`, `linkDiffSet`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset ProbabilityTheory SimpleGraph

section SpinAndEnergy

variable {V : Type*}

/-- Every `ProbabilityTheory.edgeSpinProd` takes values in `{1, -1}`. -/
theorem edgeSpinProd_eq_one_or_neg_one (σ : V → Bool) (b : Sym2 V) :
    edgeSpinProd σ b = 1 ∨ edgeSpinProd σ b = -1 := by
  have h : edgeSpinProd σ b ^ 2 = 1 ^ 2 := by simp
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- Symmetric coupling matrix embedding `J : G.edgeSet → ℝ` into `Matrix V V ℝ` with zero diagonal
and zero non-edge entries, matching `ProbabilityTheory.isingHamiltonian`. -/
noncomputable def edgeMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : G.edgeSet → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if hij : G.Adj i j then J ⟨s(i, j), hij⟩ else 0

/-- Definitional unfolding of `edgeMatrix`. -/
theorem edgeMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (J : G.edgeSet → ℝ) :
    edgeMatrix G J = Matrix.of fun i j ↦ if hij : G.Adj i j then J ⟨s(i, j), hij⟩ else 0 := by
  rfl

@[simp]
theorem edgeMatrix_apply_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (J : G.edgeSet → ℝ) {i j : V} (hij : G.Adj i j) :
    edgeMatrix G J i j = J ⟨s(i, j), hij⟩ := by
  rw [edgeMatrix_def, Matrix.of_apply, dite_eq_left hij]

@[simp]
theorem edgeMatrix_apply_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (J : G.edgeSet → ℝ) {i j : V} (hij : ¬ G.Adj i j) :
    edgeMatrix G J i j = 0 := by
  rw [edgeMatrix_def, Matrix.of_apply, dite_eq_right hij]

/-- Ising Hamiltonian
$H(\sigma) = -\sum_{b \in E} J_b \sigma_x \sigma_y - \sum_{x \in V} h_x \sigma_x$
on a finite simple graph $G = (V, E)$. -/
noncomputable def isingEnergy [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  -(∑ b : G.edgeSet, J b * edgeSpinProd σ b.1) - ∑ x : V, h x * isingSpin (σ x)

/-- Definitional unfolding of `isingEnergy`. -/
theorem isingEnergy_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingEnergy G J h σ =
      -(∑ b : G.edgeSet, J b * edgeSpinProd σ b.1) - ∑ x : V, h x * isingSpin (σ x) := by
  rfl

private lemma sum_edgeFinset_two_mul [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    2 * ∑ b ∈ G.edgeFinset, f b =
      ∑ i : V, ∑ j : V, if G.Adj i j then f s(i, j) else 0 := by
  classical
  have hdart : ∑ d : G.Dart, f d.edge = 2 * ∑ b ∈ G.edgeFinset, f b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (s := Finset.univ) (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b), f d.edge =
        ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b), f b :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      G.dart_edge_fiber_card b (G.mem_edgeFinset.mp hb)]
    push_cast; ring
  have hpair : ∑ d : G.Dart, f d.edge =
      ∑ i : V, ∑ j : V, if G.Adj i j then f s(i, j) else 0 := by
    rw [← Fintype.sum_prod_type']
    simp_rw [← Finset.sum_filter (p := fun p : V × V ↦ G.Adj p.1 p.2)]
    refine Finset.sum_bij (fun d _ ↦ d.toProd)
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun d₁ d₂ _ _ h ↦ Dart.ext _ _ h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  exact hdart.symm.trans hpair

/-- Bridge between the graph-edge Ising Hamiltonian `isingEnergy` and
`ProbabilityTheory.isingHamiltonian` on `edgeMatrix G J`. -/
theorem isingEnergy_eq_isingHamiltonian [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : G.edgeSet → ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingEnergy G J h σ = isingHamiltonian (edgeMatrix G J) h σ := by
  classical
  let f : Sym2 V → ℝ := fun b ↦
    if hb : b ∈ G.edgeSet then J ⟨b, hb⟩ * edgeSpinProd σ b else 0
  have he : ∑ b : G.edgeSet, J b * edgeSpinProd σ b.1 = ∑ b ∈ G.edgeFinset, f b := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    refine Finset.sum_bij (fun b _ ↦ ⟨b.1, G.mem_edgeFinset.mpr b.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa [Subtype.ext_iff] using h)
      (fun b _ ↦ ⟨⟨b.1, G.mem_edgeFinset.mp b.2⟩, Finset.mem_univ _, rfl⟩)
      (fun b _ ↦ by simp [f, b.2])
  have hmat : ∑ i : V, ∑ j : V, edgeMatrix G J i j * isingSpin (σ i) * isingSpin (σ j) =
      ∑ i : V, ∑ j : V, if G.Adj i j then f s(i, j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · have hmem : s(i, j) ∈ G.edgeSet := hij
      simp only [hij, ↓reduceIte, edgeMatrix_apply_adj J hij, f]
      rw [dite_eq_left hmem, edgeSpinProd_mk]
      ring
    · simp only [hij, ↓reduceIte, edgeMatrix_apply_not_adj J hij, zero_mul]
  have hmat' : ∑ i : V, ∑ j : V, edgeMatrix G J i j * isingSpin (σ i) * isingSpin (σ j) =
      2 * ∑ b ∈ G.edgeFinset, f b := by
    rw [hmat, sum_edgeFinset_two_mul G f]
  have hmat'' :
      ∑ i : V, ∑ j : V, edgeMatrix G J i j * isingSpin (σ i) * isingSpin (σ j) =
        2 * ∑ b : G.edgeSet, J b * edgeSpinProd σ b.1 := by
    rw [hmat', he]
  rw [isingEnergy_def, isingHamiltonian_def, hmat'']
  ring

end SpinAndEnergy

section MarginAndParams

variable {V : Type*}

/-- Total energy margin $R_H = \max_{\xi, \eta \in \{-1,1\}^V} |H(\xi) - H(\eta)|$ of a
Hamiltonian $H : (V \to \mathrm{Bool}) \to \mathbb{R}$. -/
noncomputable def totalMargin [Finite V] (H : (V → Bool) → ℝ) : ℝ :=
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  Finset.univ.sup' Finset.univ_nonempty fun p : (V → Bool) × (V → Bool) ↦ |H p.1 - H p.2|

/-- Definitional unfolding of `totalMargin`. -/
theorem totalMargin_def [Finite V] (H : (V → Bool) → ℝ) :
    let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
    totalMargin H =
      Finset.univ.sup' Finset.univ_nonempty fun p : (V → Bool) × (V → Bool) ↦ |H p.1 - H p.2| := by
  rfl

/-- Every pairwise energy difference $|H(\xi) - H(\eta)|$ is bounded by `totalMargin H`. -/
theorem abs_sub_le_totalMargin [Finite V] (H : (V → Bool) → ℝ) (ξ η : V → Bool) :
    |H ξ - H η| ≤ totalMargin H := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [totalMargin_def]
  exact Finset.le_sup' (fun p : (V → Bool) × (V → Bool) ↦ |H p.1 - H p.2|) (Finset.mem_univ (ξ, η))

/-- The total energy margin is always nonnegative. -/
theorem totalMargin_nonneg [Finite V] (H : (V → Bool) → ℝ) : 0 ≤ totalMargin H :=
  (abs_nonneg _).trans (abs_sub_le_totalMargin H (fun _ ↦ true) (fun _ ↦ true))

/-- If every pairwise difference $|H(\xi) - H(\eta)| \le B$, then `totalMargin H ≤ B`. -/
theorem totalMargin_le_of_forall [Finite V] (H : (V → Bool) → ℝ) {B : ℝ}
    (hB : ∀ ξ η, |H ξ - H η| ≤ B) : totalMargin H ≤ B := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [totalMargin_def]
  exact Finset.sup'_le _ _ fun p _ ↦ hB p.1 p.2

/-- The total energy margin is attained by a pair of configurations $(\xi, \eta)$. -/
theorem exists_eq_totalMargin [Finite V] (H : (V → Bool) → ℝ) :
    ∃ ξ η : V → Bool, totalMargin H = |H ξ - H η| := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun p : (V → Bool) × (V → Bool) ↦ |H p.1 - H p.2|
  exact ⟨p.1, p.2, by rw [totalMargin_def]; exact hp⟩

/-- `totalMargin H` equals `sSup` of `{|H ξ - H η| | ξ, η}`. -/
theorem totalMargin_eq_sSup [Finite V] (H : (V → Bool) → ℝ) :
    totalMargin H = sSup (Set.range fun p : (V → Bool) × (V → Bool) ↦ |H p.1 - H p.2|) := by
  apply le_antisymm
  · obtain ⟨ξ, η, h⟩ := exists_eq_totalMargin H
    rw [h]
    exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨(ξ, η), rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    exact abs_sub_le_totalMargin H ξ η

/-- Graph size parameter $k_G = |E| + |V|$ (number of edges plus number of vertices). -/
def graphSizeParam [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  Fintype.card G.edgeSet + Fintype.card V

/-- Definitional unfolding of `graphSizeParam`. -/
theorem graphSizeParam_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    graphSizeParam G = Fintype.card G.edgeSet + Fintype.card V := by
  rfl

@[simp]
theorem graphSizeParam_eq_card_edgeFinset_add [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphSizeParam G = #G.edgeFinset + Fintype.card V := by
  rw [graphSizeParam_def, SimpleGraph.card_edgeSet]

/-- Squared Euclidean norm of all coupling and external field parameters:
$v_H = \sum_{b \in E} J_b^2 + \sum_{x \in V} h_x^2$. -/
def couplingsEnergy [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) : ℝ :=
  ∑ b : G.edgeSet, J b ^ 2 + ∑ x : V, h x ^ 2

/-- Definitional unfolding of `couplingsEnergy`. -/
theorem couplingsEnergy_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) :
    couplingsEnergy G J h = ∑ b : G.edgeSet, J b ^ 2 + ∑ x : V, h x ^ 2 := by
  rfl

/-- The coupling-and-field squared norm `couplingsEnergy G J h` is always nonnegative. -/
theorem couplingsEnergy_nonneg [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : G.edgeSet → ℝ) (h : V → ℝ) : 0 ≤ couplingsEnergy G J h :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Parameter pair `(J', h')` is a $\delta$-perturbation of `(J, h)` when
$\sup_b |J_b - J'_b| \le \delta$ and $\sup_x |h_x - h'_x| \le \delta$. -/
def IsPerturbedWithin (G : SimpleGraph V) (δ : ℝ) (J J' : G.edgeSet → ℝ) (h h' : V → ℝ) : Prop :=
  (∀ b, |J b - J' b| ≤ δ) ∧ (∀ x, |h x - h' x| ≤ δ)

/-- Definitional unfolding of `IsPerturbedWithin`. -/
theorem isPerturbedWithin_def (G : SimpleGraph V) (δ : ℝ) (J J' : G.edgeSet → ℝ) (h h' : V → ℝ) :
    IsPerturbedWithin G δ J J' h h' = ((∀ b, |J b - J' b| ≤ δ) ∧ (∀ x, |h x - h' x| ≤ δ)) := by
  rfl

@[simp]
theorem isPerturbedWithin_iff (G : SimpleGraph V) (δ : ℝ) (J J' : G.edgeSet → ℝ) (h h' : V → ℝ) :
    IsPerturbedWithin G δ J J' h h' ↔ (∀ b, |J b - J' b| ≤ δ) ∧ (∀ x, |h x - h' x| ≤ δ) := by
  rw [isPerturbedWithin_def]

/-- Binary round-off truncation of a real parameter `x` at `N` fractional bits:
`⌊x * 2 ^ N⌋ / 2 ^ N`. -/
noncomputable def binaryTrunc (x : ℝ) (N : ℕ) : ℝ :=
  (⌊x * (2 : ℝ) ^ N⌋ : ℝ) / (2 : ℝ) ^ N

/-- Definitional unfolding of `binaryTrunc`. -/
theorem binaryTrunc_def (x : ℝ) (N : ℕ) :
    binaryTrunc x N = (⌊x * (2 : ℝ) ^ N⌋ : ℝ) / (2 : ℝ) ^ N := by
  rfl

/-- Binary truncation error at `N` fractional bits is at most $2^{-N}$. -/
theorem abs_sub_binaryTrunc_le (x : ℝ) (N : ℕ) :
    |x - binaryTrunc x N| ≤ (2 : ℝ)⁻¹ ^ N := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hfloor : (⌊x * (2 : ℝ) ^ N⌋ : ℝ) ≤ x * (2 : ℝ) ^ N := Int.floor_le _
  have hceil : x * (2 : ℝ) ^ N - (⌊x * (2 : ℝ) ^ N⌋ : ℝ) ≤ 1 := by
    linarith [Int.lt_floor_add_one (x * (2 : ℝ) ^ N)]
  have hnonneg : 0 ≤ x - binaryTrunc x N := by
    rw [binaryTrunc_def, sub_nonneg, div_le_iff₀ h2]
    exact hfloor
  rw [abs_of_nonneg hnonneg, binaryTrunc_def]
  calc x - (⌊x * (2 : ℝ) ^ N⌋ : ℝ) / (2 : ℝ) ^ N
      = (x * (2 : ℝ) ^ N - (⌊x * (2 : ℝ) ^ N⌋ : ℝ)) / (2 : ℝ) ^ N := by field_simp
    _ ≤ 1 / (2 : ℝ) ^ N := by gcongr
    _ = (2 : ℝ)⁻¹ ^ N := by rw [one_div, inv_pow]

/-- Truncating an infinite binary expansion $x = x_0 + \sum_{i \ge 0} b_i 2^{-(i+1)}$ with
$b_i \in \{0, 1\}$ after $N$ terms incurs error at most $2^{-N}$. -/
theorem abs_binarySeries_sub_partial_le (x₀ : ℤ) (b : ℕ → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (N : ℕ) :
    |((x₀ : ℝ) + ∑' i : ℕ, b i / (2 : ℝ) ^ (i + 1)) -
        ((x₀ : ℝ) + ∑ i ∈ Finset.range N, b i / (2 : ℝ) ^ (i + 1))| ≤ (2 : ℝ)⁻¹ ^ N := by
  have hgeom0 : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) := summable_geometric_two
  have hgeom : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) := by
    simpa only [one_div, pow_succ'] using hgeom0.mul_left ((2 : ℝ)⁻¹)
  have hle : ∀ i, ‖b i / (2 : ℝ) ^ (i + 1)‖ ≤ (2 : ℝ)⁻¹ ^ (i + 1) := fun i ↦ by
    rcases hb i with hi | hi <;> simp [hi, div_eq_mul_inv, inv_pow]
  have hsum : Summable (fun i : ℕ ↦ b i / (2 : ℝ) ^ (i + 1)) :=
    Summable.of_norm_bounded hgeom hle
  have htail : (∑' i : ℕ, b i / (2 : ℝ) ^ (i + 1)) -
      ∑ i ∈ Finset.range N, b i / (2 : ℝ) ^ (i + 1) =
      ∑' i : ℕ, b (i + N) / (2 : ℝ) ^ (i + N + 1) := by
    rw [sub_eq_iff_eq_add', ← hsum.sum_add_tsum_nat_add N]
  have htail_sum : Summable (fun i : ℕ ↦ b (i + N) / (2 : ℝ) ^ (i + N + 1)) := by
    have hs := (summable_nat_add_iff N).2 hsum
    simpa [add_assoc] using hs
  have hgeom_tail : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ N * ((2 : ℝ)⁻¹ ^ (i + 1))) :=
    hgeom.mul_left _
  have hterm : ∀ i : ℕ, 0 ≤ b (i + N) / (2 : ℝ) ^ (i + N + 1) ∧
      b (i + N) / (2 : ℝ) ^ (i + N + 1) ≤ (2 : ℝ)⁻¹ ^ N * ((2 : ℝ)⁻¹ ^ (i + 1)) := fun i ↦ by
    have hpow : (2 : ℝ) ^ (i + N + 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ (i + 1) := by ring
    rcases hb (i + N) with hi | hi
    · simp only [hi, zero_div, le_refl, true_and]; positivity
    · simp only [hi, one_div, hpow, mul_inv, ← inv_pow]
      exact ⟨by positivity, by ring_nf; rfl⟩
  rw [show ((x₀ : ℝ) + ∑' i, b i / 2 ^ (i + 1)) -
      ((x₀ : ℝ) + ∑ i ∈ range N, b i / 2 ^ (i + 1)) =
      (∑' i, b i / 2 ^ (i + 1)) - ∑ i ∈ range N, b i / 2 ^ (i + 1) by ring, htail]
  rw [abs_of_nonneg (tsum_nonneg fun i ↦ (hterm i).1)]
  calc ∑' i : ℕ, b (i + N) / (2 : ℝ) ^ (i + N + 1)
      ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ N * ((2 : ℝ)⁻¹ ^ (i + 1)) :=
        htail_sum.tsum_le_tsum (fun i ↦ (hterm i).2) hgeom_tail
    _ = (2 : ℝ)⁻¹ ^ N * ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) := tsum_mul_left
    _ = (2 : ℝ)⁻¹ ^ N * 1 := by
        congr 1
        have hs : (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1)) = (2 : ℝ)⁻¹ * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
          simp_rw [pow_succ', one_div]
          exact tsum_mul_left
        rw [hs, tsum_geometric_two]
        norm_num
    _ = (2 : ℝ)⁻¹ ^ N := mul_one _

/-- A configuration $\sigma$ is a ground state of $H$ if it minimizes $H$ globally. -/
def IsGroundState (H : (V → Bool) → ℝ) (σ : V → Bool) : Prop :=
  ∀ τ : V → Bool, H σ ≤ H τ

/-- Definitional unfolding of `IsGroundState`. -/
theorem isGroundState_def (H : (V → Bool) → ℝ) (σ : V → Bool) :
    IsGroundState H σ = ∀ τ : V → Bool, H σ ≤ H τ := by
  rfl

@[simp]
theorem isGroundState_iff (H : (V → Bool) → ℝ) (σ : V → Bool) :
    IsGroundState H σ ↔ ∀ τ : V → Bool, H σ ≤ H τ := by
  rw [isGroundState_def]

/-- Ground state energy minimization inequality: if `σ` is a ground state of `H`, then
`H σ ≤ H τ` for every configuration `τ`. -/
theorem isGroundState_le {H : (V → Bool) → ℝ} {σ : V → Bool} (hσ : IsGroundState H σ)
    (τ : V → Bool) : H σ ≤ H τ :=
  hσ τ

/-- Every Hamiltonian on a finite spin system has a ground state. -/
theorem exists_isGroundState [Finite V] (H : (V → Bool) → ℝ) :
    ∃ σ : V → Bool, IsGroundState H σ := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ H Finset.univ_nonempty
  exact ⟨σ, fun τ ↦ hσ τ (Finset.mem_univ τ)⟩

end MarginAndParams

section OverlapSets

variable {V : Type*}

/-- Spin disagreement set $D_{\sigma,\tau} = \{x \in V : \sigma_x \tau_x = -1\}$. -/
def spinDiffSet [Fintype V] (σ τ : V → Bool) : Finset V :=
  Finset.univ.filter fun x ↦ σ x ≠ τ x

/-- Definitional unfolding of `spinDiffSet`. -/
theorem spinDiffSet_def [Fintype V] (σ τ : V → Bool) :
    spinDiffSet σ τ = Finset.univ.filter fun x ↦ σ x ≠ τ x := by
  rfl

@[simp]
theorem mem_spinDiffSet_iff [Fintype V] (σ τ : V → Bool) (x : V) :
    x ∈ spinDiffSet σ τ ↔ σ x ≠ τ x := by
  rw [spinDiffSet_def, Finset.mem_filter]
  simp

/-- Characterization of $D_{\sigma,\tau}$ by $\sigma_x \tau_x = -1$. -/
theorem mem_spinDiffSet_iff_mul_eq_neg_one [Fintype V] (σ τ : V → Bool) (x : V) :
    x ∈ spinDiffSet σ τ ↔ isingSpin (σ x) * isingSpin (τ x) = -1 := by
  rw [mem_spinDiffSet_iff]
  cases σ x <;> cases τ x <;> norm_num

/-- Characterization of $V \setminus D_{\sigma,\tau}$ by $\sigma_x \tau_x = 1$. -/
theorem notMem_spinDiffSet_iff_mul_eq_one [Fintype V] (σ τ : V → Bool) (x : V) :
    x ∉ spinDiffSet σ τ ↔ isingSpin (σ x) * isingSpin (τ x) = 1 := by
  rw [mem_spinDiffSet_iff]
  cases σ x <;> cases τ x <;> norm_num

/-- Symmetry of the spin disagreement set: `spinDiffSet σ τ = spinDiffSet τ σ`. -/
theorem spinDiffSet_comm [Fintype V] (σ τ : V → Bool) :
    spinDiffSet σ τ = spinDiffSet τ σ := by
  ext x; simp [ne_comm]

/-- The size of the spin disagreement set is at most `Fintype.card V`. -/
theorem card_spinDiffSet_le [Fintype V] (σ τ : V → Bool) :
    (spinDiffSet σ τ).card ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- Cardinality of the complement of `spinDiffSet σ τ` in `Finset.univ`. -/
theorem card_compl_spinDiffSet [Fintype V] [DecidableEq V] (σ τ : V → Bool) :
    (Finset.univ \ spinDiffSet σ τ).card = Fintype.card V - (spinDiffSet σ τ).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Link disagreement set
$W_{\sigma,\tau} = \{\{x, y\} \in E : \sigma_x \sigma_y \tau_x \tau_y = -1\}$. -/
def linkDiffSet (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ τ : V → Bool) : Finset G.edgeSet :=
  Finset.univ.filter fun b ↦
    Sym2.lift ⟨fun x y ↦ xor (σ x != τ x) (σ y != τ y), fun _ _ ↦ Bool.xor_comm _ _⟩ b.1 = true

/-- Definitional unfolding of `linkDiffSet`. -/
theorem linkDiffSet_def (G : SimpleGraph V) [Fintype G.edgeSet] (σ τ : V → Bool) :
    linkDiffSet G σ τ = Finset.univ.filter fun b ↦
      Sym2.lift ⟨fun x y ↦ xor (σ x != τ x) (σ y != τ y), fun _ _ ↦ Bool.xor_comm _ _⟩ b.1 =
        true := by
  rfl

@[simp]
theorem mem_linkDiffSet_iff (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ τ : V → Bool) (b : G.edgeSet) :
    b ∈ linkDiffSet G σ τ ↔ edgeSpinProd σ b.1 ≠ edgeSpinProd τ b.1 := by
  rw [linkDiffSet_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  obtain ⟨e, _⟩ := b
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.lift_mk, edgeSpinProd_mk]
    cases σ x <;> cases τ x <;> cases σ y <;> cases τ y <;> simp <;> norm_num

/-- Characterization of $W_{\sigma,\tau}$ by $\sigma_x \sigma_y \tau_x \tau_y = -1$. -/
theorem mem_linkDiffSet_iff_mul_eq_neg_one (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ τ : V → Bool) (b : G.edgeSet) :
    b ∈ linkDiffSet G σ τ ↔ edgeSpinProd σ b.1 * edgeSpinProd τ b.1 = -1 := by
  rw [mem_linkDiffSet_iff]
  rcases edgeSpinProd_eq_one_or_neg_one σ b.1 with hσ | hσ <;>
    rcases edgeSpinProd_eq_one_or_neg_one τ b.1 with hτ | hτ <;>
    simp [hσ, hτ] <;> norm_num

/-- An edge `s(x, y)` lies in $W_{\sigma,\tau}$ iff exactly one of `x, y` belongs to
$D_{\sigma,\tau}$. -/
theorem mem_linkDiffSet_iff_xor [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ τ : V → Bool) {x y : V} (hxy : G.Adj x y) :
    (⟨s(x, y), hxy⟩ : G.edgeSet) ∈ linkDiffSet G σ τ ↔
      Xor (x ∈ spinDiffSet σ τ) (y ∈ spinDiffSet σ τ) := by
  rw [mem_linkDiffSet_iff, edgeSpinProd_mk, edgeSpinProd_mk,
    mem_spinDiffSet_iff, mem_spinDiffSet_iff]
  cases σ x <;> cases τ x <;> cases σ y <;> cases τ y <;> simp [Xor] <;> norm_num

/-- Symmetry of the link disagreement set: `linkDiffSet G σ τ = linkDiffSet G τ σ`. -/
theorem linkDiffSet_comm (G : SimpleGraph V) [Fintype G.edgeSet] (σ τ : V → Bool) :
    linkDiffSet G σ τ = linkDiffSet G τ σ := by
  ext b; simp [ne_comm]

/-- The size of the link disagreement set is at most `Fintype.card G.edgeSet`. -/
theorem card_linkDiffSet_le (G : SimpleGraph V) [Fintype G.edgeSet] (σ τ : V → Bool) :
    (linkDiffSet G σ τ).card ≤ Fintype.card G.edgeSet :=
  Finset.card_le_univ _

end OverlapSets

section NonVacuity

/-- Intended-domain sanity check on the triangle graph $K_3$: `graphSizeParam`, `IsGroundState`,
`spinDiffSet`, and `linkDiffSet` behave non-trivially on concrete parameters. -/
theorem triangle_defs_sanity :
    let G : SimpleGraph (Fin 3) := ⊤
    let J : G.edgeSet → ℝ := fun _ ↦ 1
    let h : Fin 3 → ℝ := fun _ ↦ 0
    let σ : Fin 3 → Bool := fun _ ↦ true
    let τ : Fin 3 → Bool := fun i ↦ i ≠ 0
    graphSizeParam G = 6 ∧
      IsGroundState (isingEnergy G J h) σ ∧
      (spinDiffSet σ τ).card = 1 ∧
      (linkDiffSet G σ τ).card = 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro τ
  simp only [isingEnergy_def, zero_mul, Finset.sum_const_zero, sub_zero,
    neg_le_neg_iff, one_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  obtain ⟨⟨x, y⟩, hb⟩ := b
  have hs : edgeSpinProd (fun _ : Fin 3 ↦ true) s(x, y) = 1 := by simp [edgeSpinProd_mk]
  rw [hs]
  rcases edgeSpinProd_eq_one_or_neg_one τ s(x, y) with h1 | h1 <;> linarith

end NonVacuity

end Papers.arxiv_2105_00449
