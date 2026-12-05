module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.MultiDomainMDP
public import Papers.arxiv_2103_12172.PiecewiseHelmholtz

/-!
# Intended-Domain Multi-Subdomain Helmholtz Benchmark Configurations

This module formalizes the multi-subdomain Helmholtz problem specification and all intended-domain
benchmark configurations of North, Tsynkov, and Turkel (`arXiv:2103.12172v1`) under standard Lean
axioms:

1. **Benchmark Grid Parameters and Problem Carrier**:
   auxiliary square half-width `paperAuxHalfWidth = 11 / 10`, coarse mesh cell count
   `paperCoarseCells = 64`, step `paperGridStep = 2.2 / 65 > 0`, collared `60 × 60` interior grid
   characterization `paperBaseGridSets_benchmark_collared`, the `MultiDomainHelmholtzProblem`
   carrier (with `augmentedMatrix` and `reducedMatrix`), and the general $N_d \times N_d$ square
   grid edge-count theorem `squareGridTiling_edge_cards`.
2. **Intended-Domain Benchmark Configurations**:
   complete non-degeneracy, exterior/interface edge counts, cross-point counts, wavenumber-sharing
   matrix reuse counts, eliminated unknown counts, and continuous PDE regularity theorems across:
   - single-tile diagonal plane wave (`table1SingleTileBenchmark`),
   - two-tile uniform Robin and genuine mixed Dirichlet/Neumann/Robin boundary conditions
     (`table2UniformTwoSquareBenchmark`, `table5MixedTwoSquareBenchmark`),
   - two-subdomain Fresnel wavenumber jumps and four-subdomain scattering
     (`table7TwoDomainJumpBenchmark`, `table8FourDomainScatteringBenchmark`),
   - `24`-tile uniform and `16`-tile alternating-wavenumber ducts
     (`table3UniformDuct24Benchmark`, `table9AlternatingDuct16Benchmark`),
   - `3 × 3` and `4 × 4` square grids with interior cross-points (`table4UniformSquare3Benchmark`,
     `table11UniqueSquare3Benchmark`, `table10CheckerboardSquare4Benchmark`), and
   - the `3`-subdomain reentrant-corner Block-L domain (`table12BlockLBenchmark`).

## Main declarations

* `Papers.arxiv_2103_12172.paperAuxHalfWidth`, `paperCoarseCells`, `paperGridStep`,
  `paperGridStep_pos`, `paperBaseGridSets_benchmark_collared`.
* `Papers.arxiv_2103_12172.MultiDomainHelmholtzProblem`,
  `MultiDomainHelmholtzProblem.augmentedMatrix`, `MultiDomainHelmholtzProblem.reducedMatrix`,
  `squareGridTiling_edge_cards`.
* `Papers.arxiv_2103_12172.table1SingleTileBenchmark`, `table1SingleTileBenchmark_properties`,
  `table2UniformTwoSquareBenchmark`, `table5MixedTwoSquareBenchmark`,
  `table2_and_table5_twoSquare_properties`, `table7TwoDomainJumpBenchmark`,
  `table7TwoDomainJumpBenchmark_properties`, `table8FourDomainScatteringBenchmark`,
  `table8FourDomainScatteringBenchmark_properties`, `table3UniformDuct24Benchmark`,
  `table9AlternatingDuct16Benchmark`, `table3_and_table9_duct_properties`,
  `table4UniformSquare3Benchmark`, `table11UniqueSquare3Benchmark`,
  `table10CheckerboardSquare4Benchmark`, `tables4_10_11_squareGrid_properties`,
  `table11UniqueSquare3Benchmark_k_profile_vs_prose`, `table12BlockLBenchmark`,
  `table12BlockLBenchmark_properties`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 919--1216) and `` (lines 1218--1248).

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped ContDiff Laplacian Matrix

namespace Papers.arxiv_2103_12172

open SquareSide
open scoped Papers.arxiv_2103_12172

/-! ### 1. Benchmark Grid Parameters and Multi-Subdomain Problem Carrier -/

/-- Auxiliary square half-width `L = 1.1` (side length `2.2`) used across all benchmarks. -/
noncomputable def paperAuxHalfWidth : ℝ := 11 / 10

/-- Coarsest benchmark cell count `N = 64`. -/
def paperCoarseCells : ℕ := 64

/-- Coarsest Cartesian mesh spacing `h = 2 L / (N + 1) = 2.2 / 65`. -/
noncomputable def paperGridStep : ℝ := 2 * paperAuxHalfWidth / ((paperCoarseCells : ℝ) + 1)

/-- Positivity of `paperGridStep = 2.2 / 65 > 0`. -/
theorem paperGridStep_pos : 0 < paperGridStep := by
  dsimp [paperGridStep, paperAuxHalfWidth, paperCoarseCells]; norm_num

/-- On the coarsest benchmark grid (`L = 1.1`, `N = 64`), `paperBaseGridSets` coincides with the
exact `60 × 60` interior box `[2, 61] × [2, 61]` and satisfies `IsCollaredGridSet` and
nonemptiness of `Mplus` and `gamma`. -/
theorem paperBaseGridSets_benchmark_collared :
    paperBaseGridSets paperAuxHalfWidth paperCoarseCells =
      rectSubdomainGridSets 64 64 2 61 2 61 ∧
    IsCollaredGridSet (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) ∧
    (paperBaseGridSets paperAuxHalfWidth paperCoarseCells).Mplus.Nonempty ∧
    (paperBaseGridSets paperAuxHalfWidth paperCoarseCells).gamma.Nonempty := by
  dsimp only [paperCoarseCells]
  have hbox : paperBaseGridSets paperAuxHalfWidth 64 = rectSubdomainGridSets 64 64 2 61 2 61 := by
    ext p
    rw [mem_paperBaseGridSets_Mplus, mem_rectSubdomainGridSets_Mplus, baseSquare_def,
      mem_openRect, gridPoint2D_zero, gridPoint2D_one]
    dsimp only [paperAuxHalfWidth]; simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    norm_num; constructor
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      have hx1' : 1 < p.1.1 := by exact_mod_cast (by linarith : (1 : ℝ) < p.1.1)
      have hx2' : p.1.1 < 62 := by exact_mod_cast (by linarith : (p.1.1 : ℝ) < 62)
      have hy1' : 1 < p.2.1 := by exact_mod_cast (by linarith : (1 : ℝ) < p.2.1)
      have hy2' : p.2.1 < 62 := by exact_mod_cast (by linarith : (p.2.1 : ℝ) < 62)
      omega
    · rintro ⟨hx1, hx2, hy1, hy2⟩
      have hx1' : (2 : ℝ) ≤ p.1.1 := by exact_mod_cast hx1
      have hx2' : (p.1.1 : ℝ) ≤ 61 := by exact_mod_cast hx2
      have hy1' : (2 : ℝ) ≤ p.2.1 := by exact_mod_cast hy1
      have hy2' : (p.2.1 : ℝ) ≤ 61 := by exact_mod_cast hy2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hbox, ?_, ⟨(⟨2, by norm_num⟩, ⟨2, by norm_num⟩), ?_⟩,
    ⟨(⟨2, by norm_num⟩, ⟨2, by norm_num⟩), ?_⟩⟩
  · rw [hbox, isCollaredGridSet_iff]; intro p hp; rw [mem_rectSubdomainGridSets_Mplus] at hp; omega
  · rw [hbox, mem_rectSubdomainGridSets_Mplus]; decide
  · rw [hbox, SubdomainGridSets.mem_gamma, SubdomainGridSets.mem_Nplus,
      SubdomainGridSets.mem_Nminus]
    exact ⟨⟨(⟨2, by norm_num⟩, ⟨2, by norm_num⟩),
        by rw [mem_rectSubdomainGridSets_Mplus]; decide, by simp [inStencil3x3_iff]⟩,
      ⟨(⟨1, by norm_num⟩, ⟨2, by norm_num⟩),
        by rw [SubdomainGridSets.mem_Mminus, mem_rectSubdomainGridSets_Mplus]; decide,
        by simp [inStencil3x3_iff]⟩⟩

/-- Complete specification of a multi-subdomain piecewise-constant wavenumber Helmholtz boundary
value problem on a congruent square tiling. -/
structure MultiDomainHelmholtzProblem (numTiles : ℕ) where
  /-- Non-overlapping congruent square tiling of `Ω`. -/
  tiling : SquareTiling numTiles
  /-- Piecewise-constant wavenumber `k i` on each tile `Ω_i`. -/
  wavenumber : Fin numTiles → ℝ
  /-- Nonvanishing of every tile wavenumber. -/
  wavenumber_ne_zero : ∀ i : Fin numTiles, wavenumber i ≠ 0
  /-- Edgewise Robin Dirichlet weight `α^{(i, s)}`. -/
  robinAlpha : Fin numTiles × SquareSide → ℂ
  /-- Edgewise Robin Neumann weight `β^{(i, s)}`. -/
  robinBeta : Fin numTiles × SquareSide → ℂ
  /-- Non-degeneracy `(α e, β e) ≠ (0, 0)` on every exterior boundary edge. -/
  robin_ne_zero : ∀ e ∈ exteriorEdges tiling, (robinAlpha e, robinBeta e) ≠ (0, 0)
  /-- Boundary basis truncation order `M^*`. -/
  truncOrder : ℕ
  /-- Right-hand side Helmholtz source `f : ℝ² → ℂ`. -/
  helmholtzSource : EuclideanSpace ℝ (Fin 2) → ℂ
  /-- Edgewise boundary expansion coefficients `d^{(i, s)}_m`. -/
  boundaryCoeffs : Fin numTiles × SquareSide → Fin truncOrder → ℂ

/-- Augmented linear system matrix $\overline{Q}_N$ of a `MultiDomainHelmholtzProblem`. -/
noncomputable def MultiDomainHelmholtzProblem.augmentedMatrix {numTiles M N : ℕ}
    (P : MultiDomainHelmholtzProblem numTiles) (G : SubdomainGridSets M N) (L h : ℝ)
    (hh : 0 < h) (ψ : ℕ → ℝ → ℂ) :
    Matrix ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin P.truncOrder))
      (AugmentedColIdx numTiles P.truncOrder) ℂ :=
  augmentedMultiDomainMatrix P.tiling G L h P.wavenumber hh P.wavenumber_ne_zero ψ
    P.robinAlpha P.robinBeta P.truncOrder

/-- Eliminated linear system matrix of a `MultiDomainHelmholtzProblem`. -/
noncomputable def MultiDomainHelmholtzProblem.reducedMatrix {numTiles M N : ℕ}
    (P : MultiDomainHelmholtzProblem numTiles) (G : SubdomainGridSets M N) (L h : ℝ)
    (hh : 0 < h) (ψ : ℕ → ℝ → ℂ) :
    Matrix (Fin numTiles × ↥G.gamma) (ReducedColIdx P.tiling P.robinBeta P.truncOrder) ℂ :=
  reducedMultiDomainMatrix P.tiling G L h P.wavenumber hh P.wavenumber_ne_zero ψ
    P.robinAlpha P.robinBeta P.truncOrder

/-- General edge-count theorem for `squareGridTiling Nd` (`Nd ≥ 1`): `4 * Nd` exterior boundary
edges and `4 * Nd * (Nd - 1)` interface edges (`2 * Nd * (Nd - 1)` unordered interior edges). -/
theorem squareGridTiling_edge_cards {Nd : ℕ} (hNd : 1 ≤ Nd) :
    (exteriorEdges (squareGridTiling Nd)).card = 4 * Nd ∧
      (interfaceEdges (squareGridTiling Nd)).card = 4 * Nd * (Nd - 1) := by
  suffices h : (interfaceEdges (squareGridTiling Nd)).card = 4 * Nd * (Nd - 1) by
    have hsum := card_exteriorEdges_add_interfaceEdges (squareGridTiling Nd)
    have h4 : 4 * (Nd * Nd) = 4 * Nd + 4 * Nd * (Nd - 1) := by
      cases Nd with | zero => omega | succ m => simp; ring
    exact ⟨by omega, h⟩
  let toIdx (p : Fin Nd × Fin Nd) : Fin (Nd * Nd) :=
    ⟨p.2.1 * Nd + p.1.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  let ofIdx (i : Fin (Nd * Nd)) : Fin Nd × Fin Nd :=
    (⟨(i : ℕ) % Nd, Nat.mod_lt _ (by omega)⟩,
      ⟨(i : ℕ) / Nd, (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt⟩)
  have hmod : ∀ p : Fin Nd × Fin Nd, (toIdx p : ℕ) % Nd = p.1.1 := fun p ↦ by
    dsimp only [toIdx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
  have hdiv : ∀ p : Fin Nd × Fin Nd, (toIdx p : ℕ) / Nd = p.2.1 := fun p ↦ by
    dsimp only [toIdx]
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.1.isLt, zero_add]
  have hto_of : ∀ i : Fin (Nd * Nd), toIdx (ofIdx i) = i := fun i ↦
    Fin.ext (by dsimp only [toIdx, ofIdx]; rw [mul_comm, Nat.div_add_mod])
  have hcenter : ∀ p : Fin Nd × Fin Nd,
      (squareGridTiling Nd).centerGrid (toIdx p) = ((p.1.1 : ℤ), (p.2.1 : ℤ)) := fun p ↦ by
    rw [squareGridTiling_centerGrid_apply, ← Int.natCast_emod, ← Int.natCast_ediv, hmod p, hdiv p]
  let P (ps : (Fin Nd × Fin Nd) × SquareSide) : Prop :=
    (ps.2 = .bottom ∧ 1 ≤ ps.1.2.1) ∨ (ps.2 = .right ∧ ps.1.1.1 + 1 < Nd) ∨
      (ps.2 = .top ∧ ps.1.2.1 + 1 < Nd) ∨ (ps.2 = .left ∧ 1 ≤ ps.1.1.1)
  have hbij : (interfaceEdges (squareGridTiling Nd)).card = (Finset.univ.filter P).card := by
    symm; refine Finset.card_bij (fun ps _ ↦ (toIdx ps.1, ps.2)) ?_ ?_ ?_
    · intro ⟨p, s⟩ hps
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hps
      rw [mem_interfaceEdges]; dsimp only
      rcases hps with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩
      · refine ⟨toIdx (p.1, ⟨p.2.1 - 1, by omega⟩), ?_⟩
        rw [hcenter, hcenter]; ext <;> simp [sideStep_def]; omega
      · exact ⟨toIdx (⟨p.1.1 + 1, h2⟩, p.2), by rw [hcenter, hcenter]; ext <;> simp [sideStep_def]⟩
      · exact ⟨toIdx (p.1, ⟨p.2.1 + 1, h3⟩), by rw [hcenter, hcenter]; ext <;> simp [sideStep_def]⟩
      · refine ⟨toIdx (⟨p.1.1 - 1, by omega⟩, p.2), ?_⟩
        rw [hcenter, hcenter]; ext <;> simp [sideStep_def]; omega
    · intro ⟨p₁, s₁⟩ _ ⟨p₂, s₂⟩ _ heq
      have hi : toIdx p₁ = toIdx p₂ := (Prod.ext_iff.mp heq).1
      exact Prod.ext (Prod.ext (Fin.ext (by rw [← hmod p₁, ← hmod p₂, hi]))
        (Fin.ext (by rw [← hdiv p₁, ← hdiv p₂, hi]))) (Prod.ext_iff.mp heq).2
    · intro ⟨i, s⟩ his
      refine ⟨(ofIdx i, s), ?_, Prod.ext (hto_of i) rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      obtain ⟨j, hj⟩ := (mem_interfaceEdges _ _).mp his
      rw [← hto_of i, ← hto_of j, hcenter, hcenter] at hj
      have hx := congrArg Prod.fst hj; have hy := congrArg Prod.snd hj
      have hjx := (ofIdx j).1.isLt; have hjy := (ofIdx j).2.isLt
      cases s <;> simp [sideStep_def] at hx hy
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  rw [hbij]
  have hprod : (Finset.univ.filter P) =
      ((Finset.univ : Finset (Fin Nd)) ×ˢ (Finset.univ.erase ⟨0, hNd⟩)) ×ˢ {.bottom} ∪
      (((Finset.univ.erase ⟨Nd - 1, by omega⟩) ×ˢ (Finset.univ : Finset (Fin Nd))) ×ˢ {.right}) ∪
      (((Finset.univ : Finset (Fin Nd)) ×ˢ (Finset.univ.erase ⟨Nd - 1, by omega⟩)) ×ˢ {.top}) ∪
      (((Finset.univ.erase ⟨0, hNd⟩) ×ˢ (Finset.univ : Finset (Fin Nd))) ×ˢ {.left}) := by
    ext ⟨⟨x, y⟩, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_union,
      Finset.mem_product, Finset.mem_erase, Finset.mem_singleton]
    cases s <;> simp [Fin.ext_iff] <;> omega
  have hdisj : ∀ {A B : Finset (Fin Nd × Fin Nd)} {s₁ s₂ : SquareSide}, s₁ ≠ s₂ →
      Disjoint (A ×ˢ ({s₁} : Finset SquareSide)) (B ×ˢ ({s₂} : Finset SquareSide)) := by
    intro A B s₁ s₂ hs; rw [Finset.disjoint_left]; rintro ⟨_, s⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2; exact hs (h1.2 ▸ h2.2)
  rw [hprod, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; ring
  · exact hdisj (by decide)
  · rw [Finset.disjoint_union_left]; exact ⟨hdisj (by decide), hdisj (by decide)⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩

private lemma card_two_wavenumbers {numTiles : ℕ} (k : Fin numTiles → ℝ) {k₁ k₂ : ℝ}
    (hne : k₁ ≠ k₂) (hmem : ∀ i, k i = k₁ ∨ k i = k₂)
    (h1 : ∃ i, k i = k₁) (h2 : ∃ i, k i = k₂) : (distinctWavenumbers k).card = 2 := by
  classical
  have heq : distinctWavenumbers k = {k₁, k₂} := by
    ext x; simp only [mem_distinctWavenumbers, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hmem i, fun h ↦ h.elim (fun hx ↦ hx ▸ h1) (fun hx ↦ hx ▸ h2)⟩
  rw [heq, Finset.card_pair hne]

/-! ### 2. Single-Subdomain and Two-Tile Uniform / Mixed Boundary Benchmarks -/

/-- Single-tile benchmark (`ductTiling 1`, `k = 13`, `M* = 40`, Robin `α = β = 1`,
plane wave `exp(i (13 / √2) (x + y))`). -/
noncomputable def table1SingleTileBenchmark : MultiDomainHelmholtzProblem 1 :=
  { tiling := ductTiling 1, wavenumber := ![13]
    wavenumber_ne_zero := fun i ↦ by fin_cases i; norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 1, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Non-degeneracy, edge counts (`|B| = 4`, `|B^\complement| = 0`), wavenumber reuse (`1`), matrix
dimensions, and global Helmholtz PDE satisfaction for `table1SingleTileBenchmark`. -/
theorem table1SingleTileBenchmark_properties (ψ : ℕ → ℝ → ℂ) :
    (exteriorEdges table1SingleTileBenchmark.tiling).card = 4 ∧
    (interfaceEdges table1SingleTileBenchmark.tiling).card = 0 ∧
    (distinctWavenumbers table1SingleTileBenchmark.wavenumber).card = 1 ∧
    Fintype.card (ReducedColIdx table1SingleTileBenchmark.tiling
      table1SingleTileBenchmark.robinBeta table1SingleTileBenchmark.truncOrder) = 160 ∧
    (distinctTileBaseMatrices table1SingleTileBenchmark.tiling
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      table1SingleTileBenchmark.wavenumber paperGridStep_pos
      table1SingleTileBenchmark.wavenumber_ne_zero ψ
      table1SingleTileBenchmark.truncOrder).card = 1 ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      Δ (diagonalPlaneWave 13) p + (13 : ℂ) ^ 2 * diagonalPlaneWave 13 p = 0) := by
  refine ⟨by decide, by decide,
    card_distinctWavenumbers_of_injective fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
    card_reducedColIdx _ _ _, ?_, laplacian_diagonalPlaneWave 13⟩
  exact card_distinctTileBaseMatrices_eq_one_of_uniform le_rfl _ _ _ _ _ paperGridStep_pos _ ψ _
    fun i j ↦ by fin_cases i; fin_cases j; rfl

/-- Two-subdomain uniform-wavenumber benchmark (`twoSquareTiling`, `k = ![13, 13]`, `M* = 40`,
uniform Robin `α = β = 1`). -/
noncomputable def table2UniformTwoSquareBenchmark : MultiDomainHelmholtzProblem 2 :=
  { tiling := twoSquareTiling, wavenumber := ![13, 13]
    wavenumber_ne_zero := fun i ↦ by fin_cases i <;> norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 1, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Two-subdomain mixed-BC benchmark (`twoSquareTiling`, `k = ![13, 13]`, `M* = 40`, matching Figure
`fig:uniform_mixed`: on tile `0`, Dirichlet `(1, 0)` on top, Neumann `(0, 1)` on bottom, and Robin
`(1, 1)` on left; on tile `1`, Neumann `(0, 1)` on top, Dirichlet `(1, 0)` on bottom, and Robin
`(1, 1)` on right). -/
noncomputable def table5MixedTwoSquareBenchmark : MultiDomainHelmholtzProblem 2 :=
  { tiling := twoSquareTiling, wavenumber := ![13, 13]
    wavenumber_ne_zero := fun i ↦ by fin_cases i <;> norm_num
    robinAlpha := fun e ↦ match e.1, e.2 with
      | 0, .bottom | 1, .top => 0
      | _, _ => 1
    robinBeta := fun e ↦ match e.1, e.2 with
      | 0, .top | 1, .bottom => 0
      | _, _ => 1
    robin_ne_zero := fun e _ ↦ by
      rcases e with ⟨i, s⟩; fin_cases i <;> cases s <;> simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Structural verification for `table2UniformTwoSquareBenchmark` and
`table5MixedTwoSquareBenchmark`: `|B| = 6`, `|B^\complement| = 2`, single shared base matrix
`Q^{(1,*,*)} = Q^{(2,*,*)}`, `320` eliminated unknowns, and all six exterior edge `(α, β)` pairs
matching Figure `fig:uniform_mixed`. -/
theorem table2_and_table5_twoSquare_properties (ψ : ℕ → ℝ → ℂ) :
    (exteriorEdges twoSquareTiling).card = 6 ∧ (interfaceEdges twoSquareTiling).card = 2 ∧
    (distinctTileBaseMatrices twoSquareTiling
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      table2UniformTwoSquareBenchmark.wavenumber paperGridStep_pos
      table2UniformTwoSquareBenchmark.wavenumber_ne_zero ψ 40).card = 1 ∧
    Fintype.card (ReducedColIdx twoSquareTiling
      table5MixedTwoSquareBenchmark.robinBeta 40) = 320 ∧
    ((0, .bottom) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (0, .bottom),
        table5MixedTwoSquareBenchmark.robinBeta (0, .bottom)) = (0, 1)) ∧
    ((0, .top) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (0, .top),
        table5MixedTwoSquareBenchmark.robinBeta (0, .top)) = (1, 0)) ∧
    ((0, .left) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (0, .left),
        table5MixedTwoSquareBenchmark.robinBeta (0, .left)) = (1, 1)) ∧
    ((1, .bottom) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (1, .bottom),
        table5MixedTwoSquareBenchmark.robinBeta (1, .bottom)) = (1, 0)) ∧
    ((1, .top) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (1, .top),
        table5MixedTwoSquareBenchmark.robinBeta (1, .top)) = (0, 1)) ∧
    ((1, .right) ∈ exteriorEdges twoSquareTiling ∧
      (table5MixedTwoSquareBenchmark.robinAlpha (1, .right),
        table5MixedTwoSquareBenchmark.robinBeta (1, .right)) = (1, 1)) := by
  refine ⟨twoSquareTiling_edge_cards.1, twoSquareTiling_edge_cards.2, ?_,
    card_reducedColIdx _ _ _, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
    ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩
  exact card_distinctTileBaseMatrices_eq_one_of_uniform (by norm_num) _ _ _ _ _
    paperGridStep_pos _ ψ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

/-! ### 3. Piecewise-Wavenumber Scattering and Long Duct Benchmarks -/

/-- Two-subdomain wavenumber-jump benchmark (`twoSquareTiling`, `k = ![5, k₂]`, Dirichlet
`α = 1, β = 0`, truncation `M*`). -/
noncomputable def table7TwoDomainJumpBenchmark (k₂ : ℝ) (hk₂ : k₂ ≠ 0) (Mstar : ℕ) :
    MultiDomainHelmholtzProblem 2 :=
  { tiling := twoSquareTiling, wavenumber := ![5, k₂]
    wavenumber_ne_zero := fun i ↦ by fin_cases i <;> simp [hk₂]
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 0, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := Mstar, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Verification of the wavenumber jumps `(5, 13)`, `(5, 20)`, `(5, 40)` with `M* ∈ {40, 50, 60}`,
two distinct base matrices, eliminated dimensions `{320, 400, 480}`, and global `C¹` Fresnel
transmission wave `twoDomainWave`. -/
theorem table7TwoDomainJumpBenchmark_properties (ψ : ℕ → ℝ → ℂ) :
    (distinctTileBaseMatrices twoSquareTiling
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      (table7TwoDomainJumpBenchmark 13 (by norm_num) 40).wavenumber paperGridStep_pos
      (table7TwoDomainJumpBenchmark 13 (by norm_num) 40).wavenumber_ne_zero ψ 40).card ≤ 2 ∧
    Fintype.card (ReducedColIdx twoSquareTiling
      (table7TwoDomainJumpBenchmark 13 (by norm_num) 40).robinBeta 40) = 320 ∧
    Fintype.card (ReducedColIdx twoSquareTiling
      (table7TwoDomainJumpBenchmark 20 (by norm_num) 50).robinBeta 50) = 400 ∧
    Fintype.card (ReducedColIdx twoSquareTiling
      (table7TwoDomainJumpBenchmark 40 (by norm_num) 60).robinBeta 60) = 480 ∧
    ContDiff ℝ 1 (twoDomainWave 5 13 (fresnelReflection 5 13) (fresnelTransmission 5 13)) ∧
    ContDiff ℝ 1 (twoDomainWave 5 20 (fresnelReflection 5 20) (fresnelTransmission 5 20)) ∧
    ContDiff ℝ 1 (twoDomainWave 5 40 (fresnelReflection 5 40) (fresnelTransmission 5 40)) := by
  have hc13 : (distinctWavenumbers
      (table7TwoDomainJumpBenchmark 13 (by norm_num) 40).wavenumber).card = 2 :=
    card_two_wavenumbers (k₁ := 5) (k₂ := 13) _ (by norm_num)
      (fun i ↦ by fin_cases i <;> simp [table7TwoDomainJumpBenchmark]) ⟨0, rfl⟩ ⟨1, rfl⟩
  exact ⟨(card_distinctTileBaseMatrices_le_wavenumbers _ _ _ _ _
      paperGridStep_pos _ ψ _).1.trans hc13.le,
    card_reducedColIdx _ _ _, card_reducedColIdx _ _ _, card_reducedColIdx _ _ _,
    (contDiff_one_twoDomainWave_iff_fresnel (by norm_num) (by norm_num) _ _).mpr ⟨rfl, rfl⟩,
    (contDiff_one_twoDomainWave_iff_fresnel (by norm_num) (by norm_num) _ _).mpr ⟨rfl, rfl⟩,
    (contDiff_one_twoDomainWave_iff_fresnel (by norm_num) (by norm_num) _ _).mpr ⟨rfl, rfl⟩⟩

/-- Four-subdomain scattering benchmark (`ductTiling 4`, wavenumbers `![3, 5, 13, 20]`,
Dirichlet `α = 1, β = 0`, `M* = 50`). -/
noncomputable def table8FourDomainScatteringBenchmark : MultiDomainHelmholtzProblem 4 :=
  { tiling := ductTiling 4, wavenumber := table8Wavenumbers
    wavenumber_ne_zero := fun i ↦ by rw [table8Wavenumbers_def]; fin_cases i <;> norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 0, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 50, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Verification of the four-subdomain scattering benchmark (`ductTiling 4`,
`k = ![3, 5, 13, 20]`, `M* = 50`): `|B| = 10`, `|B^\complement| = 6`, `0` cross-points, `4`
distinct wavenumbers, `800` eliminated unknowns, and unique `C¹` four-subdomain scattering
solution across interfaces `x = ![1, 3, 5]`. -/
theorem table8FourDomainScatteringBenchmark_properties :
    (exteriorEdges table8FourDomainScatteringBenchmark.tiling).card = 10 ∧
    (interfaceEdges table8FourDomainScatteringBenchmark.tiling).card = 6 ∧
    (∀ v : ℤ × ℤ, ¬ isCrossPoint table8FourDomainScatteringBenchmark.tiling v) ∧
    (distinctWavenumbers table8FourDomainScatteringBenchmark.wavenumber).card = 4 ∧
    Fintype.card (ReducedColIdx table8FourDomainScatteringBenchmark.tiling
      table8FourDomainScatteringBenchmark.robinBeta 50) = 800 ∧
    ∃! v : Fin 6 → ℂ,
      (scatteringMatrix (N := 2) table8Wavenumbers ![1, 3, 5]).mulVec v =
        scatteringRHS (N := 2) table8Wavenumbers ![1, 3, 5] ∧
      ContDiff ℝ 1 (multiDomainWave table8Wavenumbers ![1, 3, 5] v) := by
  obtain ⟨_, v, hv, huniq⟩ := existsUnique_table8_scattering ![1, 3, 5]
  have hx : StrictMono (![1, 3, 5] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hcards := ductTiling_edge_cards (N := 4) (by norm_num)
  refine ⟨hcards.1, hcards.2, ductTiling_no_crossPoints 4, card_distinctWavenumbers_of_injective ?_,
    card_reducedColIdx _ _ _,
    ⟨v, ⟨hv, contDiff_one_multiDomainWave table8Wavenumbers hx hv⟩, fun w ⟨hw, _⟩ ↦ huniq w hw⟩⟩
  change Function.Injective table8Wavenumbers; rw [table8Wavenumbers_def]
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Long uniform duct benchmark (`ductTiling 24`, uniform `k = 13`, `M* = 40`,
Robin `α = β = 1`). -/
noncomputable def table3UniformDuct24Benchmark : MultiDomainHelmholtzProblem 24 :=
  { tiling := ductTiling 24, wavenumber := fun _ ↦ 13, wavenumber_ne_zero := fun _ ↦ by norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 1, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Alternating-wavenumber duct benchmark (`ductTiling 16`, alternating `k ∈ {5, 40}`,
`M* = 60`, `repairedBumpSource`). -/
noncomputable def table9AlternatingDuct16Benchmark (α β : Fin 16 × SquareSide → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges (ductTiling 16), (α e, β e) ≠ (0, 0)) :
    MultiDomainHelmholtzProblem 16 :=
  { tiling := ductTiling 16, wavenumber := fun i ↦ if Even (i : ℕ) then 5 else 40
    wavenumber_ne_zero := fun _ ↦ by split_ifs <;> norm_num
    robinAlpha := α, robinBeta := β, robin_ne_zero := hrobin, truncOrder := 60
    helmholtzSource := fun p ↦ (repairedBumpSource p : ℂ), boundaryCoeffs := fun _ _ ↦ 0 }

/-- Verification of the `24`-tile uniform duct (`|B| = 50`, `|B^\complement| = 46`, single shared
base matrix across all 24 tiles, `3840` eliminated unknowns) and `16`-tile alternating duct
(`|B| = 34`, `|B^\complement| = 30`, two distinct wavenumbers `{5, 40}`, `3840` eliminated
unknowns, and `C^∞` compactly supported bump source). -/
theorem table3_and_table9_duct_properties (ψ : ℕ → ℝ → ℂ) :
    (exteriorEdges (ductTiling 24)).card = 50 ∧ (interfaceEdges (ductTiling 24)).card = 46 ∧
    (distinctTileBaseMatrices (ductTiling 24)
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      table3UniformDuct24Benchmark.wavenumber paperGridStep_pos
      table3UniformDuct24Benchmark.wavenumber_ne_zero ψ 40).card = 1 ∧
    Fintype.card (ReducedColIdx (ductTiling 24) table3UniformDuct24Benchmark.robinBeta 40) = 3840 ∧
    (exteriorEdges (ductTiling 16)).card = 34 ∧ (interfaceEdges (ductTiling 16)).card = 30 ∧
    (distinctWavenumbers (table9AlternatingDuct16Benchmark (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ by simp)).wavenumber).card = 2 ∧
    Fintype.card (ReducedColIdx (ductTiling 16) (fun _ : Fin 16 × SquareSide ↦ (1 : ℂ)) 60) =
      3840 ∧ ContDiff ℝ ∞ repairedBumpSource := by
  have hc24 := ductTiling_edge_cards (N := 24) (by norm_num)
  have hc16 := ductTiling_edge_cards (N := 16) (by norm_num)
  have hk16 : (distinctWavenumbers (table9AlternatingDuct16Benchmark (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ _ ↦ by simp)).wavenumber).card = 2 :=
    card_two_wavenumbers (k₁ := 5) (k₂ := 40) _ (by norm_num)
      (fun i ↦ by dsimp [table9AlternatingDuct16Benchmark]; split_ifs <;> simp)
      ⟨⟨0, by norm_num⟩, by simp [table9AlternatingDuct16Benchmark]⟩
      ⟨⟨1, by norm_num⟩, by simp [table9AlternatingDuct16Benchmark]⟩
  exact ⟨hc24.1, hc24.2, card_distinctTileBaseMatrices_eq_one_of_uniform (by norm_num) _ _ _ _ _
      paperGridStep_pos _ ψ _ fun _ _ ↦ rfl, card_reducedColIdx _ _ _, hc16.1, hc16.2, hk16,
    card_reducedColIdx _ _ _, contDiff_repairedBumpSource⟩

/-! ### 4. Square Grids with Interior Cross-Points and Reentrant-Corner Block-L Domain -/

/-- `3 × 3` uniform-wavenumber square grid benchmark (`squareGridTiling 3`, `k = 13`, `M* = 40`,
Robin `α = β = 1`). -/
noncomputable def table4UniformSquare3Benchmark : MultiDomainHelmholtzProblem 9 :=
  { tiling := squareGridTiling 3, wavenumber := fun _ ↦ 13
    wavenumber_ne_zero := fun _ ↦ by norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 1, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- `3 × 3` unique-wavenumber square grid benchmark (`squareGridTiling 3`, `9` distinct
wavenumbers `![7, 10, 13, 15, 18, 20, 21, 25, 28]` row-by-row from Figure `fig:k_profile` in
`figs/domains/k_profile.png`, `M* = 60`, Dirichlet `α = 1, β = 0`, `repairedBumpSource`). Note that
`EvanNorth-elsevier.tex` line 1196 remarks on reusing $Q^{(i,*,*)}$ matrices for $k = 5, 13, 20$,
whereas Figure `fig:k_profile` depicts `{7, 10, 13, 15, 18, 20, 21, 25, 28}` (containing `13` and
`20`, with `7` in the bottom-left tile instead of `5`). -/
noncomputable def table11UniqueSquare3Benchmark : MultiDomainHelmholtzProblem 9 :=
  { tiling := squareGridTiling 3, wavenumber := ![7, 10, 13, 15, 18, 20, 21, 25, 28]
    wavenumber_ne_zero := fun i ↦ by fin_cases i <;> norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 0, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 60, helmholtzSource := fun p ↦ (repairedBumpSource p : ℂ)
    boundaryCoeffs := fun _ _ ↦ 0 }

/-- `4 × 4` checkerboard square grid benchmark (`squareGridTiling 4`, checkerboard wavenumbers
`5` / `40` by grid parity `(x + y) % 2`, `M* = 60`, Dirichlet `α = 1, β = 0`,
`repairedBumpSource`). -/
noncomputable def table10CheckerboardSquare4Benchmark : MultiDomainHelmholtzProblem 16 :=
  { tiling := squareGridTiling 4
    wavenumber := fun i ↦ if Even ((i.1 % 4) + (i.1 / 4)) then 5 else 40
    wavenumber_ne_zero := fun _ ↦ by split_ifs <;> norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 0, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 60, helmholtzSource := fun p ↦ (repairedBumpSource p : ℂ)
    boundaryCoeffs := fun _ _ ↦ 0 }

/-- Verification of square grids with interior cross-points (`squareGridTiling 3` and
`squareGridTiling 4`): edge counts, exact interior cross-point sets and counts, completely
interior center tile `4`, wavenumber reuse, and eliminated dimensions. -/
theorem tables4_10_11_squareGrid_properties (ψ : ℕ → ℝ → ℂ) :
    (exteriorEdges (squareGridTiling 3)).card = 12 ∧
    (interfaceEdges (squareGridTiling 3)).card = 24 ∧
    ((Finset.product (Finset.Ico (0 : ℤ) 2) (Finset.Ico (0 : ℤ) 2)).card = 4 ∧
      ∀ v : ℤ × ℤ, v ∈ Finset.product (Finset.Ico (0 : ℤ) 2) (Finset.Ico (0 : ℤ) 2) ↔
        isCrossPoint (squareGridTiling 3) v) ∧
    (∀ s : SquareSide, (⟨4, by norm_num⟩, s) ∉ exteriorEdges (squareGridTiling 3)) ∧
    (distinctTileBaseMatrices (squareGridTiling 3)
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      table4UniformSquare3Benchmark.wavenumber paperGridStep_pos
      table4UniformSquare3Benchmark.wavenumber_ne_zero ψ 40).card = 1 ∧
    Fintype.card (ReducedColIdx (squareGridTiling 3)
      table4UniformSquare3Benchmark.robinBeta 40) = 1440 ∧
    (distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber).card = 9 ∧
    Fintype.card (ReducedColIdx (squareGridTiling 3)
      table11UniqueSquare3Benchmark.robinBeta 60) = 2160 ∧
    (exteriorEdges (squareGridTiling 4)).card = 16 ∧
    (interfaceEdges (squareGridTiling 4)).card = 48 ∧
    ((Finset.product (Finset.Ico (0 : ℤ) 3) (Finset.Ico (0 : ℤ) 3)).card = 9 ∧
      ∀ v : ℤ × ℤ, v ∈ Finset.product (Finset.Ico (0 : ℤ) 3) (Finset.Ico (0 : ℤ) 3) ↔
        isCrossPoint (squareGridTiling 4) v) ∧
    (distinctWavenumbers table10CheckerboardSquare4Benchmark.wavenumber).card = 2 ∧
    Fintype.card (ReducedColIdx (squareGridTiling 4)
      table10CheckerboardSquare4Benchmark.robinBeta 60) = 3840 := by
  have hc3 := squareGridTiling_edge_cards (Nd := 3) (by norm_num)
  have hc4 := squareGridTiling_edge_cards (Nd := 4) (by norm_num)
  have hcp3 :
      (Finset.product (Finset.Ico (0 : ℤ) 2) (Finset.Ico (0 : ℤ) 2)).card = 4 ∧
        ∀ v : ℤ × ℤ, v ∈ Finset.product (Finset.Ico (0 : ℤ) 2) (Finset.Ico (0 : ℤ) 2) ↔
          isCrossPoint (squareGridTiling 3) v := by
    have h := squareGridTiling_crossPoint_card (Nd := 3) (by norm_num)
    have h3 : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
    rw [h3] at h
    exact h
  have hcp4 :
      (Finset.product (Finset.Ico (0 : ℤ) 3) (Finset.Ico (0 : ℤ) 3)).card = 9 ∧
        ∀ v : ℤ × ℤ, v ∈ Finset.product (Finset.Ico (0 : ℤ) 3) (Finset.Ico (0 : ℤ) 3) ↔
          isCrossPoint (squareGridTiling 4) v := by
    have h := squareGridTiling_crossPoint_card (Nd := 4) (by norm_num)
    have h4 : ((4 : ℕ) : ℤ) - 1 = 3 := by norm_num
    rw [h4] at h
    exact h
  have hk9 : (distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber).card = 9 :=
    card_distinctWavenumbers_of_injective fun i j h ↦ by
      dsimp [table11UniqueSquare3Benchmark] at h
      fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hk2 : (distinctWavenumbers table10CheckerboardSquare4Benchmark.wavenumber).card = 2 :=
    card_two_wavenumbers (k₁ := 5) (k₂ := 40) _ (by norm_num)
      (fun i ↦ by dsimp [table10CheckerboardSquare4Benchmark]; split_ifs <;> simp)
      ⟨⟨0, by norm_num⟩, by simp [table10CheckerboardSquare4Benchmark]⟩
      ⟨⟨1, by norm_num⟩, by simp [table10CheckerboardSquare4Benchmark]⟩
  exact ⟨hc3.1, hc3.2, hcp3, fun s h ↦
      (mem_interfaceEdges_iff_notMem_exteriorEdges (squareGridTiling 3) _).mp
        (squareGridTiling_three_center_interior.1 s) h,
    card_distinctTileBaseMatrices_eq_one_of_uniform (by norm_num) _ _ _ _ _
      paperGridStep_pos _ ψ _ fun _ _ ↦ rfl,
    card_reducedColIdx _ _ _, hk9, card_reducedColIdx _ _ _,
    hc4.1, hc4.2, hcp4, hk2, card_reducedColIdx _ _ _⟩

/-- Comparison between Figure `fig:k_profile` and the text remark at `EvanNorth-elsevier.tex`
line 1196 for `table11UniqueSquare3Benchmark`: exact wavenumber set `{7, 10, 13, 15, 18, 20, 21, 25,
28}` (containing `13` and `20`, excluding `5`) and tile center coordinates/wavenumbers at indices
`0`, `2`, `5`, and `8`. -/
theorem table11UniqueSquare3Benchmark_k_profile_vs_prose :
    distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber =
      {7, 10, 13, 15, 18, 20, 21, 25, 28} ∧
    (13 : ℝ) ∈ distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber ∧
    (20 : ℝ) ∈ distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber ∧
    (5 : ℝ) ∉ distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber ∧
    (table11UniqueSquare3Benchmark.tiling.centerGrid 0 = (0, 0) ∧
      table11UniqueSquare3Benchmark.wavenumber 0 = 7) ∧
    (table11UniqueSquare3Benchmark.tiling.centerGrid 2 = (2, 0) ∧
      table11UniqueSquare3Benchmark.wavenumber 2 = 13) ∧
    (table11UniqueSquare3Benchmark.tiling.centerGrid 5 = (2, 1) ∧
      table11UniqueSquare3Benchmark.wavenumber 5 = 20) ∧
    (table11UniqueSquare3Benchmark.tiling.centerGrid 8 = (2, 2) ∧
      table11UniqueSquare3Benchmark.wavenumber 8 = 28) := by
  have hset : distinctWavenumbers table11UniqueSquare3Benchmark.wavenumber =
      {7, 10, 13, 15, 18, 20, 21, 25, 28} := by
    ext x
    simp only [mem_distinctWavenumbers, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [table11UniqueSquare3Benchmark]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨1, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨2, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨3, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨4, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨5, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨6, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨7, by simp [table11UniqueSquare3Benchmark]⟩
      · exact ⟨8, by simp [table11UniqueSquare3Benchmark]⟩
  refine ⟨hset, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_distinctWavenumbers _).mpr ⟨2, by simp [table11UniqueSquare3Benchmark]⟩
  · exact (mem_distinctWavenumbers _).mpr ⟨5, by simp [table11UniqueSquare3Benchmark]⟩
  · rw [hset]; norm_num
  · exact ⟨by dsimp [table11UniqueSquare3Benchmark]; decide,
      by simp [table11UniqueSquare3Benchmark]⟩
  · exact ⟨by dsimp [table11UniqueSquare3Benchmark]; decide,
      by simp [table11UniqueSquare3Benchmark]⟩
  · exact ⟨by dsimp [table11UniqueSquare3Benchmark]; decide,
      by simp [table11UniqueSquare3Benchmark]⟩
  · exact ⟨by dsimp [table11UniqueSquare3Benchmark]; decide,
      by simp [table11UniqueSquare3Benchmark]⟩

/-- Reentrant-corner Block-L benchmark (`blockLTiling`, `3` tiles, uniform `k = 13`, `M* = 40`,
Dirichlet `α = 1, β = 0`). -/
noncomputable def table12BlockLBenchmark : MultiDomainHelmholtzProblem 3 :=
  { tiling := blockLTiling, wavenumber := fun _ ↦ 13, wavenumber_ne_zero := fun _ ↦ by norm_num
    robinAlpha := fun _ ↦ 1, robinBeta := fun _ ↦ 0, robin_ne_zero := fun _ _ ↦ by simp
    truncOrder := 40, helmholtzSource := fun _ ↦ 0, boundaryCoeffs := fun _ _ ↦ 0 }

/-- Verification of the Block-L benchmark (`blockLTiling`, `3` subdomains, reentrant corner at
`(1, -1)`): `|B| = 8`, `|B^\complement| = 4`, `0` four-tile cross-points, `1` shared base matrix
across all 3 tiles, and `480` eliminated unknowns. -/
theorem table12BlockLBenchmark_properties (ψ : ℕ → ℝ → ℂ) :
    (exteriorEdges table12BlockLBenchmark.tiling).card = 8 ∧
    (interfaceEdges table12BlockLBenchmark.tiling).card = 4 ∧
    (∀ v : ℤ × ℤ, ¬ isCrossPoint table12BlockLBenchmark.tiling v) ∧
    (distinctTileBaseMatrices table12BlockLBenchmark.tiling
      (paperBaseGridSets paperAuxHalfWidth paperCoarseCells) paperAuxHalfWidth paperGridStep
      table12BlockLBenchmark.wavenumber paperGridStep_pos
      table12BlockLBenchmark.wavenumber_ne_zero ψ 40).card = 1 ∧
    Fintype.card (ReducedColIdx table12BlockLBenchmark.tiling
      table12BlockLBenchmark.robinBeta 40) = 480 := by
  refine ⟨blockLTiling_properties.1, blockLTiling_properties.2.1, ?_,
    card_distinctTileBaseMatrices_eq_one_of_uniform (by norm_num) _ _ _ _ _
      paperGridStep_pos _ ψ _ fun _ _ ↦ rfl, card_reducedColIdx _ _ _⟩
  rintro v ⟨⟨i0, h0⟩, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩⟩
  have hne01 : i0 ≠ i1 := fun h ↦ by rw [h, h1] at h0; have := congrArg Prod.fst h0; omega
  have hne02 : i0 ≠ i2 := fun h ↦ by rw [h, h2] at h0; have := congrArg Prod.snd h0; omega
  have hne03 : i0 ≠ i3 := fun h ↦ by rw [h, h3] at h0; have := congrArg Prod.fst h0; omega
  have hne12 : i1 ≠ i2 := fun h ↦ by rw [h, h2] at h1; have := congrArg Prod.fst h1; omega
  have hne13 : i1 ≠ i3 := fun h ↦ by rw [h, h3] at h1; have := congrArg Prod.snd h1; omega
  have hne23 : i2 ≠ i3 := fun h ↦ by rw [h, h3] at h2; have := congrArg Prod.fst h2; omega
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> simp_all

end Papers.arxiv_2103_12172
