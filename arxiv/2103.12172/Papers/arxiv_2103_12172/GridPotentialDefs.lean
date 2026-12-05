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

public import Papers.arxiv_2103_12172.DiscreteAuxSolver
public import Papers.arxiv_2103_12172.EquationExtension
public import Papers.arxiv_2103_12172.SquareTilingSystem

/-!
# Grid Sets, Difference Potential Operators, and Base Subdomain System Definitions

This module defines the shared discrete grid-set hierarchy, Ryaben'kii difference potential and
Calderon boundary projection operators, four-side boundary basis expansions, and single-subdomain
base linear system matrices and right-hand sides for North, Tsynkov, and Turkel
(`arXiv:2103.12172v1`) under standard Lean axioms:

1. **Cartesian grid sets (``)**:
   `inStencil3x3`, `SubdomainGridSets M N` ($\mathbb{M}^+, \mathbb{M}^-, \mathbb{N}^+,
   \mathbb{N}^-, \gamma = \mathbb{N}^+ \cap \mathbb{N}^-$), collar separation `IsCollaredGridSet`,
   rectangular interior grid sets `rectSubdomainGridSets`, and the concrete square-in-auxiliary
   grid sets `paperBaseGridSets` for $\Omega = (-1, 1)^2 \subset \Omega_0 = (-1.1, 1.1)^2$.
2. **Difference potentials and Calderon boundary projections (``,
   ``)**:
   `zeroExtGamma`, `truncInt`, `traceGamma`, `diffPotential` ($P_{\mathbb{N}^+}$), `calderonProj`
   ($P_\gamma$), `bepResidualOp` ($P_\gamma - I_\gamma$), and bundled `ℂ`-linear maps.
3. **Four-side boundary series and base linear system (``,
   ``)**:
   `fourSideScalarBasis` ($\Psi_j$), `fourSideCauchyBasis` ($\mathbf{\Psi}_j^{(0)},
   \mathbf{\Psi}_j^{(1)}$), `cauchySeriesReconstruct`, closest-edge assignment `closestSquareSide`,
   tile geometry helpers (`tileCenter`, `baseAuxNodeCoord`, `tileAuxNodeCoord`), homogeneous base
   matrix `subdomainBaseMatrix` ($Q^{(i,*,*)}$), printed affine matrix
   `printedSubdomainBaseMatrix`, and base right-hand side `subdomainBaseRHS` ($F^{(i)}$).

## Main declarations

* `Papers.arxiv_2103_12172.inStencil3x3`, `Papers.arxiv_2103_12172.SubdomainGridSets`,
  `Papers.arxiv_2103_12172.IsCollaredGridSet`, `Papers.arxiv_2103_12172.rectSubdomainGridSets`,
  `Papers.arxiv_2103_12172.paperBaseGridSets`.
* `Papers.arxiv_2103_12172.zeroExtGamma`, `Papers.arxiv_2103_12172.truncInt`,
  `Papers.arxiv_2103_12172.traceGamma`, `Papers.arxiv_2103_12172.diffPotential`,
  `Papers.arxiv_2103_12172.calderonProj`, `Papers.arxiv_2103_12172.bepResidualOp`.
* `Papers.arxiv_2103_12172.fourSideScalarBasis`, `Papers.arxiv_2103_12172.fourSideCauchyBasis`,
  `Papers.arxiv_2103_12172.cauchySeriesReconstruct`,
  `Papers.arxiv_2103_12172.closestSquareSide`, `Papers.arxiv_2103_12172.tileCenter`,
  `Papers.arxiv_2103_12172.baseAuxNodeCoord`, `Papers.arxiv_2103_12172.tileAuxNodeCoord`,
  `Papers.arxiv_2103_12172.subdomainBaseMatrix`,
  `Papers.arxiv_2103_12172.printedSubdomainBaseMatrix`,
  `Papers.arxiv_2103_12172.subdomainBaseRHS`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * `` (lines 502--563): ``,
    ``, ``, ``.
  * `` (lines 636--672): ``,
    ``, ``, ``.
  * `` (lines 680--716): ``,
    ``, ``, ``.

## Formalization Notes

* In `` and `` (lines 555, 560), the source
  grid function $g$ is written without truncation to $\mathbb{M}^+$ before applying
  $\mathcal{G}^{(h)}$; `subdomainBaseRHS` uses the Ryaben'kii interior truncation
  `truncInt G.Mplus` (disproof of the untruncated form is proved in `DifferencePotentials`).
* In `` (lines 707--708), the column formula omits the superscript
  $^{(H)}$ on $\mathbf{Ex}$, writing $(P_\gamma - I_\gamma)\mathbf{Ex}\,\mathbf{\Psi}_j^{(k)}$
  rather than $(P_\gamma - I_\gamma)\mathbf{Ex}^{(H)}\mathbf{\Psi}_j^{(k)}$ from
  `` (line 698); both `subdomainBaseMatrix` (using `extOpHom`)
  and `printedSubdomainBaseMatrix` (using `extOp`) are defined here and analyzed in
  `BoundarySeriesSystem`.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2103_12172

open scoped SquareSide

/-! ### 1. Cartesian Grid Sets and Discrete Boundary $\gamma = \mathbb{N}^+ \cap \mathbb{N}^-$ -/

/-- Membership of a grid node `q : Fin (M + 2) × Fin (N + 2)` in the `3 × 3` nine-point compact
stencil centered at interior node `p : Fin M × Fin N` (which sits at grid coordinates
`(p.1 + 1, p.2 + 1)`). -/
def inStencil3x3 {M N : ℕ} (p : Fin M × Fin N) (q : Fin (M + 2) × Fin (N + 2)) : Prop :=
  p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 2 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 2

/-- Decidability of `inStencil3x3`. -/
scoped instance instDecidableInStencil3x3 {M N : ℕ} (p : Fin M × Fin N)
    (q : Fin (M + 2) × Fin (N + 2)) : Decidable (inStencil3x3 p q) :=
  inferInstanceAs
    (Decidable (p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 2 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 2))

/-- Definitional unfolding of `inStencil3x3`. -/
theorem inStencil3x3_def {M N : ℕ} (p : Fin M × Fin N) (q : Fin (M + 2) × Fin (N + 2)) :
    inStencil3x3 p q =
      (p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 2 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 2) := by
  rfl

/-- Equivalence characterization of `inStencil3x3`. -/
@[grind =]
theorem inStencil3x3_iff {M N : ℕ} (p : Fin M × Fin N) (q : Fin (M + 2) × Fin (N + 2)) :
    inStencil3x3 p q ↔
      p.1.1 ≤ q.1.1 ∧ q.1.1 ≤ p.1.1 + 2 ∧ p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 2 := by
  rfl

/-- Partition of the interior auxiliary grid $\mathbb{M}_0 = \mathrm{Fin}\,M \times \mathrm{Fin}\,N$
into interior subdomain nodes `Mplus` ($\mathbb{M}^+$) and exterior nodes
`Mminus = univ \ Mplus` ($\mathbb{M}^-$), inducing stencil closures `Nplus` ($\mathbb{N}^+$),
`Nminus` ($\mathbb{N}^-$), and discrete grid boundary `gamma = Nplus ∩ Nminus` ($\gamma$). -/
@[ext]
structure SubdomainGridSets (M N : ℕ) where
  /-- Interior grid nodes $\mathbb{M}^+ \subseteq \mathbb{M}_0$ belonging to the subdomain. -/
  Mplus : Finset (Fin M × Fin N)

/-- Exterior interior-grid nodes $\mathbb{M}^- = \mathbb{M}_0 \setminus \mathbb{M}^+$. -/
def SubdomainGridSets.Mminus {M N : ℕ} (G : SubdomainGridSets M N) : Finset (Fin M × Fin N) :=
  Finset.univ \ G.Mplus

/-- Definitional unfolding of `SubdomainGridSets.Mminus`. -/
theorem SubdomainGridSets.Mminus_def {M N : ℕ} (G : SubdomainGridSets M N) :
    G.Mminus = Finset.univ \ G.Mplus := by
  rfl

@[simp, grind =]
theorem SubdomainGridSets.mem_Mminus {M N : ℕ} (G : SubdomainGridSets M N) (p : Fin M × Fin N) :
    p ∈ G.Mminus ↔ p ∉ G.Mplus := by
  simp [Mminus]

/-- Interior `3 × 3` stencil closure $\mathbb{N}^+ \subseteq \mathbb{N}_0$ of `G.Mplus`. -/
def SubdomainGridSets.Nplus {M N : ℕ} (G : SubdomainGridSets M N) :
    Finset (Fin (M + 2) × Fin (N + 2)) :=
  Finset.univ.filter fun q ↦ ∃ p ∈ G.Mplus, inStencil3x3 p q

/-- Definitional unfolding of `SubdomainGridSets.Nplus`. -/
theorem SubdomainGridSets.Nplus_def {M N : ℕ} (G : SubdomainGridSets M N) :
    G.Nplus = Finset.univ.filter fun q ↦ ∃ p ∈ G.Mplus, inStencil3x3 p q := by
  rfl

@[grind =]
theorem SubdomainGridSets.mem_Nplus {M N : ℕ} (G : SubdomainGridSets M N)
    (q : Fin (M + 2) × Fin (N + 2)) :
    q ∈ G.Nplus ↔ ∃ p ∈ G.Mplus, inStencil3x3 p q := by
  simp [Nplus]

/-- Exterior `3 × 3` stencil closure $\mathbb{N}^- \subseteq \mathbb{N}_0$ of `G.Mminus`. -/
def SubdomainGridSets.Nminus {M N : ℕ} (G : SubdomainGridSets M N) :
    Finset (Fin (M + 2) × Fin (N + 2)) :=
  Finset.univ.filter fun q ↦ ∃ p ∈ G.Mminus, inStencil3x3 p q

/-- Definitional unfolding of `SubdomainGridSets.Nminus`. -/
theorem SubdomainGridSets.Nminus_def {M N : ℕ} (G : SubdomainGridSets M N) :
    G.Nminus = Finset.univ.filter fun q ↦ ∃ p ∈ G.Mminus, inStencil3x3 p q := by
  rfl

@[grind =]
theorem SubdomainGridSets.mem_Nminus {M N : ℕ} (G : SubdomainGridSets M N)
    (q : Fin (M + 2) × Fin (N + 2)) :
    q ∈ G.Nminus ↔ ∃ p ∈ G.Mminus, inStencil3x3 p q := by
  simp [Nminus]

/-- Discrete grid boundary $\gamma = \mathbb{N}^+ \cap \mathbb{N}^-$. -/
def SubdomainGridSets.gamma {M N : ℕ} (G : SubdomainGridSets M N) :
    Finset (Fin (M + 2) × Fin (N + 2)) :=
  G.Nplus ∩ G.Nminus

/-- Definitional unfolding of `SubdomainGridSets.gamma`. -/
theorem SubdomainGridSets.gamma_def {M N : ℕ} (G : SubdomainGridSets M N) :
    G.gamma = G.Nplus ∩ G.Nminus := by
  rfl

@[simp, grind =]
theorem SubdomainGridSets.mem_gamma {M N : ℕ} (G : SubdomainGridSets M N)
    (q : Fin (M + 2) × Fin (N + 2)) :
    q ∈ G.gamma ↔ q ∈ G.Nplus ∧ q ∈ G.Nminus :=
  Finset.mem_inter

/-- Collar separation condition guaranteeing that every `3 × 3` stencil neighbor of `G.Mplus` stays
strictly away from the outer boundary columns (`m ≤ 1`, `M ≤ m`) and rows (`n = 0`, `n = N + 1`)
where the auxiliary problem's Sommerfeld and Dirichlet boundary stencils act. -/
def IsCollaredGridSet {M N : ℕ} (G : SubdomainGridSets M N) : Prop :=
  ∀ p ∈ G.Mplus, 2 ≤ p.1.1 ∧ p.1.1 + 3 ≤ M ∧ 1 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N

/-- Definitional unfolding of `IsCollaredGridSet`. -/
theorem isCollaredGridSet_def {M N : ℕ} (G : SubdomainGridSets M N) :
    IsCollaredGridSet G =
      (∀ p ∈ G.Mplus, 2 ≤ p.1.1 ∧ p.1.1 + 3 ≤ M ∧ 1 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N) := by
  rfl

@[grind =]
theorem isCollaredGridSet_iff {M N : ℕ} (G : SubdomainGridSets M N) :
    IsCollaredGridSet G ↔
      ∀ p ∈ G.Mplus, 2 ≤ p.1.1 ∧ p.1.1 + 3 ≤ M ∧ 1 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N := by
  rfl

/-- Rectangular box of interior grid nodes `[mLo, mHi] × [nLo, nHi]` inside `Fin M × Fin N`. -/
def rectSubdomainGridSets (M N mLo mHi nLo nHi : ℕ) : SubdomainGridSets M N where
  Mplus := Finset.univ.filter fun p ↦
    mLo ≤ p.1.1 ∧ p.1.1 ≤ mHi ∧ nLo ≤ p.2.1 ∧ p.2.1 ≤ nHi

@[grind =]
theorem mem_rectSubdomainGridSets_Mplus {M N mLo mHi nLo nHi : ℕ} (p : Fin M × Fin N) :
    p ∈ (rectSubdomainGridSets M N mLo mHi nLo nHi).Mplus ↔
      mLo ≤ p.1.1 ∧ p.1.1 ≤ mHi ∧ nLo ≤ p.2.1 ∧ p.2.1 ≤ nHi := by
  simp [rectSubdomainGridSets]

/-- Concrete grid sets for a centered square $(-1, 1)^2$ embedded inside the auxiliary square
$(-L, L)^2$ discretized with step $h = 2 L / (N + 1)$ on `Fin (N + 2) × Fin (N + 2)`:
$\mathbb{M}^+ = \mathbb{M}_0 \cap (-1, 1)^2$. -/
noncomputable def paperBaseGridSets (L : ℝ) (N : ℕ) : SubdomainGridSets N N where
  Mplus := by
    classical
    exact Finset.univ.filter fun p ↦
      gridPoint2D (-L) (-L) (2 * L / ((N : ℝ) + 1)) ((p.1.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) ∈
        baseSquare

@[simp]
theorem mem_paperBaseGridSets_Mplus (L : ℝ) (N : ℕ) (p : Fin N × Fin N) :
    p ∈ (paperBaseGridSets L N).Mplus ↔
      gridPoint2D (-L) (-L) (2 * L / ((N : ℝ) + 1))
        ((p.1.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) ∈ baseSquare := by
  classical
  simp [paperBaseGridSets]

/-! ### 2. Difference Potentials $P_{\mathbb{N}^+}$ and Calderon Projections $P_\gamma$ -/

/-- Zero-extension of a boundary density `ξ : ↥γ → ℂ` to the full auxiliary grid
`Fin (M + 2) × Fin (N + 2)` (`w` in `\eqref{eq:Potential_def}`). -/
def zeroExtGamma {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (ξ : ↥γ → ℂ)
    (q : Fin (M + 2) × Fin (N + 2)) : ℂ :=
  if hq : q ∈ γ then ξ ⟨q, hq⟩ else 0

/-- Definitional unfolding of `zeroExtGamma`. -/
theorem zeroExtGamma_def {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (ξ : ↥γ → ℂ)
    (q : Fin (M + 2) × Fin (N + 2)) :
    zeroExtGamma γ ξ q = if hq : q ∈ γ then ξ ⟨q, hq⟩ else 0 := by
  rfl

@[simp, grind =]
theorem zeroExtGamma_of_mem {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (ξ : ↥γ → ℂ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ γ) :
    zeroExtGamma γ ξ q = ξ ⟨q, hq⟩ := by
  simp [zeroExtGamma, hq]

@[simp, grind =]
theorem zeroExtGamma_of_notMem {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (ξ : ↥γ → ℂ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∉ γ) :
    zeroExtGamma γ ξ q = 0 := by
  simp [zeroExtGamma, hq]

@[simp]
theorem zeroExtGamma_zero {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) :
    zeroExtGamma γ (0 : ↥γ → ℂ) = 0 := by
  ext q; by_cases hq : q ∈ γ <;> simp [hq]

@[simp]
theorem zeroExtGamma_add {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (ξ η : ↥γ → ℂ) :
    zeroExtGamma γ (ξ + η) = zeroExtGamma γ ξ + zeroExtGamma γ η := by
  ext q; by_cases hq : q ∈ γ <;> simp [hq]

@[simp]
theorem zeroExtGamma_smul {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2))) (c : ℂ)
    (ξ : ↥γ → ℂ) :
    zeroExtGamma γ (c • ξ) = c • zeroExtGamma γ ξ := by
  ext q; by_cases hq : q ∈ γ <;> simp [hq]

/-- Truncation of an interior grid function `g : Fin M × Fin N → ℂ` to a subset `S` (zero outside
`S`). -/
def truncInt {M N : ℕ} (S : Finset (Fin M × Fin N)) (g : Fin M × Fin N → ℂ)
    (p : Fin M × Fin N) : ℂ :=
  if p ∈ S then g p else 0

/-- Definitional unfolding of `truncInt`. -/
theorem truncInt_def {M N : ℕ} (S : Finset (Fin M × Fin N)) (g : Fin M × Fin N → ℂ)
    (p : Fin M × Fin N) :
    truncInt S g p = if p ∈ S then g p else 0 := by
  rfl

@[simp, grind =]
theorem truncInt_of_mem {M N : ℕ} (S : Finset (Fin M × Fin N)) (g : Fin M × Fin N → ℂ)
    {p : Fin M × Fin N} (hp : p ∈ S) :
    truncInt S g p = g p := by
  simp [truncInt, hp]

@[simp, grind =]
theorem truncInt_of_notMem {M N : ℕ} (S : Finset (Fin M × Fin N)) (g : Fin M × Fin N → ℂ)
    {p : Fin M × Fin N} (hp : p ∉ S) :
    truncInt S g p = 0 := by
  simp [truncInt, hp]

@[simp]
theorem truncInt_zero {M N : ℕ} (S : Finset (Fin M × Fin N)) :
    truncInt S (0 : Fin M × Fin N → ℂ) = 0 := by
  ext p; by_cases hp : p ∈ S <;> simp [hp]

@[simp]
theorem truncInt_add {M N : ℕ} (S : Finset (Fin M × Fin N)) (f g : Fin M × Fin N → ℂ) :
    truncInt S (f + g) = truncInt S f + truncInt S g := by
  ext p; by_cases hp : p ∈ S <;> simp [hp]

@[simp]
theorem truncInt_smul {M N : ℕ} (S : Finset (Fin M × Fin N)) (c : ℂ) (g : Fin M × Fin N → ℂ) :
    truncInt S (c • g) = c • truncInt S g := by
  ext p; by_cases hp : p ∈ S <;> simp [hp]

/-- Discrete boundary trace operator $\mathrm{Tr}^{(h)} : (\mathbb{N}_0 \to \mathbb{C}) \to
(\gamma \to \mathbb{C})$ restricting a grid function to $\gamma$. -/
def traceGamma {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2)))
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : ↥γ → ℂ :=
  fun q ↦ u q.1

/-- Definitional unfolding of `traceGamma`. -/
theorem traceGamma_def {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2)))
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    traceGamma γ u = fun q ↦ u q.1 := by
  rfl

@[simp, grind =]
theorem traceGamma_apply {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2)))
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (q : ↥γ) :
    traceGamma γ u q = u q.1 := by
  rfl

@[simp]
theorem traceGamma_zeroExtGamma {M N : ℕ} (γ : Finset (Fin (M + 2) × Fin (N + 2)))
    (ξ : ↥γ → ℂ) :
    traceGamma γ (zeroExtGamma γ ξ) = ξ := by
  ext q; simp

/-- Ryaben'kii difference potential $P_{\mathbb{N}^+} \xi_\gamma := w - \mathcal{G}^{(h)}
\big((\mathcal{L}^{(h)} w)|_{\mathbb{M}^+}\big)$ with boundary density `ξ : ↥G.gamma → ℂ`
(``). -/
noncomputable def diffPotential {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) : Fin (M + 2) × Fin (N + 2) → ℂ :=
  let w := zeroExtGamma G.gamma ξ
  w - auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w))

/-- Definitional unfolding of `diffPotential`. -/
theorem diffPotential_def {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    diffPotential G h k hh hk ξ =
      zeroExtGamma G.gamma ξ -
        auxGreenOp M N h k hh hk
          (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) (zeroExtGamma G.gamma ξ))) := by
  rfl

@[simp]
theorem diffPotential_zero {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) :
    diffPotential G h k hh hk 0 = 0 := by
  simp [diffPotential_def]

@[simp]
theorem diffPotential_add {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ η : ↥G.gamma → ℂ) :
    diffPotential G h k hh hk (ξ + η) =
      diffPotential G h k hh hk ξ + diffPotential G h k hh hk η := by
  simp only [diffPotential_def, zeroExtGamma_add, compactHelmholtzLHS_add, truncInt_add, map_add]
  abel

@[simp]
theorem diffPotential_smul {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (c : ℂ) (ξ : ↥G.gamma → ℂ) :
    diffPotential G h k hh hk (c • ξ) = c • diffPotential G h k hh hk ξ := by
  simp only [diffPotential_def, zeroExtGamma_smul, compactHelmholtzLHS_smul, truncInt_smul,
    map_smul, smul_sub]

@[simp]
theorem diffPotential_sub {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ η : ↥G.gamma → ℂ) :
    diffPotential G h k hh hk (ξ - η) =
      diffPotential G h k hh hk ξ - diffPotential G h k hh hk η := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ η, diffPotential_add, diffPotential_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Bundled `ℂ`-linear difference potential operator $P_{\mathbb{N}^+}$. -/
noncomputable def diffPotentialLinearMap {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) :
    (↥G.gamma → ℂ) →ₗ[ℂ] (Fin (M + 2) × Fin (N + 2) → ℂ) where
  toFun := diffPotential G h k hh hk
  map_add' := diffPotential_add G h k hh hk
  map_smul' := diffPotential_smul G h k hh hk

@[simp, grind =]
theorem diffPotentialLinearMap_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    diffPotentialLinearMap G h k hh hk ξ = diffPotential G h k hh hk ξ := by
  rfl

/-- Discrete Calderon boundary projection
$P_\gamma \xi_\gamma := (P_{\mathbb{N}^+} \xi_\gamma)|_\gamma$ (``). -/
noncomputable def calderonProj {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) : ↥G.gamma → ℂ :=
  traceGamma G.gamma (diffPotential G h k hh hk ξ)

/-- Definitional unfolding of `calderonProj`. -/
theorem calderonProj_def {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk ξ = traceGamma G.gamma (diffPotential G h k hh hk ξ) := by
  rfl

@[simp, grind =]
theorem calderonProj_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) (q : ↥G.gamma) :
    calderonProj G h k hh hk ξ q = diffPotential G h k hh hk ξ q.1 := by
  rfl

@[simp]
theorem calderonProj_zero {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) :
    calderonProj G h k hh hk 0 = 0 := by
  ext q; simp

@[simp]
theorem calderonProj_add {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ η : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk (ξ + η) =
      calderonProj G h k hh hk ξ + calderonProj G h k hh hk η := by
  ext q; simp

@[simp]
theorem calderonProj_smul {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (c : ℂ) (ξ : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk (c • ξ) = c • calderonProj G h k hh hk ξ := by
  ext q; simp

@[simp]
theorem calderonProj_sub {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ η : ↥G.gamma → ℂ) :
    calderonProj G h k hh hk (ξ - η) =
      calderonProj G h k hh hk ξ - calderonProj G h k hh hk η := by
  ext q; simp

/-- Bundled `ℂ`-linear Calderon boundary projection operator $P_\gamma$. -/
noncomputable def calderonProjLinearMap {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) :
    (↥G.gamma → ℂ) →ₗ[ℂ] (↥G.gamma → ℂ) where
  toFun := calderonProj G h k hh hk
  map_add' := calderonProj_add G h k hh hk
  map_smul' := calderonProj_smul G h k hh hk

@[simp, grind =]
theorem calderonProjLinearMap_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    calderonProjLinearMap G h k hh hk ξ = calderonProj G h k hh hk ξ := by
  rfl

/-- Boundary residual operator $(P_\gamma - I_\gamma) : (\gamma \to \mathbb{C}) \to
(\gamma \to \mathbb{C})$ appearing in ``. -/
noncomputable def bepResidualOp {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) :
    (↥G.gamma → ℂ) →ₗ[ℂ] (↥G.gamma → ℂ) :=
  calderonProjLinearMap G h k hh hk - LinearMap.id

@[simp, grind =]
theorem bepResidualOp_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (ξ : ↥G.gamma → ℂ) :
    bepResidualOp G h k hh hk ξ = calderonProj G h k hh hk ξ - ξ := by
  rfl

/-! ### 3. Four-Side Boundary Series and Single-Subdomain Base Linear System -/

/-- Piecewise four-side scalar basis function $\Psi_{(s_0, m)}$ equal to `ψ m` on side `s₀` and `0`
on the other three sides (``). -/
def fourSideScalarBasis (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) (s : Fin 4) : ℝ → ℂ :=
  if s = SquareSide.toFin4Equiv s₀ then ψ m else 0

/-- Definitional unfolding of `fourSideScalarBasis`. -/
theorem fourSideScalarBasis_def (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) (s : Fin 4) :
    fourSideScalarBasis ψ s₀ m s = if s = SquareSide.toFin4Equiv s₀ then ψ m else 0 := by
  rfl

@[simp, grind =]
theorem fourSideScalarBasis_same (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) :
    fourSideScalarBasis ψ s₀ m (SquareSide.toFin4Equiv s₀) = ψ m := by
  simp [fourSideScalarBasis]

@[simp, grind =]
theorem fourSideScalarBasis_of_ne (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) {s : Fin 4}
    (hs : s ≠ SquareSide.toFin4Equiv s₀) :
    fourSideScalarBasis ψ s₀ m s = 0 := by
  simp [fourSideScalarBasis, hs]

/-- Four-side Cauchy pair basis $\mathbf{\Psi}^{(k)}_{(s_0, m)}$ (`k = 0` for Dirichlet pair
`(Ψ, 0)`, `k = 1` for Neumann pair `(0, Ψ)`; ``,
``). -/
def fourSideCauchyBasis (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (kind : Fin 2) (m : ℕ)
    (s : Fin 4) : (ℝ → ℂ) × (ℝ → ℂ) :=
  match kind with
  | ⟨0, _⟩ => (fourSideScalarBasis ψ s₀ m s, 0)
  | ⟨1, _⟩ => (0, fourSideScalarBasis ψ s₀ m s)

/-- Definitional unfolding of `fourSideCauchyBasis`. -/
theorem fourSideCauchyBasis_def (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (kind : Fin 2) (m : ℕ)
    (s : Fin 4) :
    fourSideCauchyBasis ψ s₀ kind m s =
      match kind with
      | ⟨0, _⟩ => (fourSideScalarBasis ψ s₀ m s, 0)
      | ⟨1, _⟩ => (0, fourSideScalarBasis ψ s₀ m s) := by
  rfl

@[simp, grind =]
theorem fourSideCauchyBasis_zero (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) (s : Fin 4) :
    fourSideCauchyBasis ψ s₀ 0 m s = (fourSideScalarBasis ψ s₀ m s, 0) := by
  rfl

@[simp, grind =]
theorem fourSideCauchyBasis_one (ψ : ℕ → ℝ → ℂ) (s₀ : SquareSide) (m : ℕ) (s : Fin 4) :
    fourSideCauchyBasis ψ s₀ 1 m s = (0, fourSideScalarBasis ψ s₀ m s) := by
  rfl

/-- Smoothness membership of `fourSideCauchyBasis` in `smoothCauchySubmodule` when `ψ m` is `C⁴`. -/
theorem fourSideCauchyBasis_mem_smoothCauchySubmodule {ψ : ℕ → ℝ → ℂ} (s₀ : SquareSide)
    (kind : Fin 2) {m : ℕ} (hψ : ContDiff ℝ 4 (ψ m)) :
    fourSideCauchyBasis ψ s₀ kind m ∈ smoothCauchySubmodule := by
  rw [mem_smoothCauchySubmodule]
  intro s
  fin_cases kind
  · simp only [Fin.zero_eta, fourSideCauchyBasis_zero, fourSideScalarBasis_def]
    by_cases hs : s = SquareSide.toFin4Equiv s₀
    · simp only [hs, ↓reduceIte]; exact ⟨hψ, contDiff_const⟩
    · simp only [hs, ↓reduceIte]; exact ⟨contDiff_const, contDiff_const⟩
  · simp only [Fin.mk_one, fourSideCauchyBasis_one, fourSideScalarBasis_def]
    by_cases hs : s = SquareSide.toFin4Equiv s₀
    · simp only [hs, ↓reduceIte]; exact ⟨contDiff_const, hψ.of_le (by norm_num)⟩
    · simp only [hs, ↓reduceIte]; exact ⟨contDiff_const, contDiff_const⟩

/-- Finite four-side Cauchy boundary series reconstruction (``)
from coefficient vector `c : SquareSide × Fin 2 × Fin Mstar → ℂ`. -/
def cauchySeriesReconstruct (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (c : SquareSide × Fin 2 × Fin Mstar → ℂ) : Fin 4 → (ℝ → ℂ) × (ℝ → ℂ) :=
  ∑ idx : SquareSide × Fin 2 × Fin Mstar, c idx • fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1

/-- Definitional unfolding of `cauchySeriesReconstruct`. -/
theorem cauchySeriesReconstruct_def (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (c : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    cauchySeriesReconstruct ψ Mstar c =
      ∑ idx : SquareSide × Fin 2 × Fin Mstar,
        c idx • fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1 := by
  rfl

@[simp]
theorem cauchySeriesReconstruct_zero (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    cauchySeriesReconstruct ψ Mstar 0 = 0 := by
  simp [cauchySeriesReconstruct]

@[simp]
theorem cauchySeriesReconstruct_add (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (c d : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    cauchySeriesReconstruct ψ Mstar (c + d) =
      cauchySeriesReconstruct ψ Mstar c + cauchySeriesReconstruct ψ Mstar d := by
  simp [cauchySeriesReconstruct, add_smul, Finset.sum_add_distrib]

@[simp]
theorem cauchySeriesReconstruct_smul (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (a : ℂ)
    (c : SquareSide × Fin 2 × Fin Mstar → ℂ) :
    cauchySeriesReconstruct ψ Mstar (a • c) = a • cauchySeriesReconstruct ψ Mstar c := by
  simp [cauchySeriesReconstruct, mul_smul, Finset.smul_sum]

/-- Closest square side `Fin 4` (`0 = bottom, 1 = right, 2 = top, 3 = left`) to a point `p`
relative to a square of center `0` and half-side `1`, breaking corner ties deterministically. -/
noncomputable def closestSquareSide (p : EuclideanSpace ℝ (Fin 2)) : Fin 4 := by
  classical
  exact
    let d0 := |p 1 + 1|
    let d1 := |p 0 - 1|
    let d2 := |p 1 - 1|
    let d3 := |p 0 + 1|
    if d0 ≤ d1 ∧ d0 ≤ d2 ∧ d0 ≤ d3 then 0
    else if d1 ≤ d2 ∧ d1 ≤ d3 then 1
    else if d2 ≤ d3 then 2
    else 3

/-- Definitional unfolding of `closestSquareSide`. -/
theorem closestSquareSide_def (p : EuclideanSpace ℝ (Fin 2)) :
    closestSquareSide p = by
      classical
      exact
        let d0 := |p 1 + 1|
        let d1 := |p 0 - 1|
        let d2 := |p 1 - 1|
        let d3 := |p 0 + 1|
        if d0 ≤ d1 ∧ d0 ≤ d2 ∧ d0 ≤ d3 then 0
        else if d1 ≤ d2 ∧ d1 ≤ d3 then 1
        else if d2 ≤ d3 then 2
        else 3 := by
  rfl

/-- Physical center `point2D (2 p) (2 q)` of tile `i` in `T : SquareTiling N`. -/
noncomputable def tileCenter {N : ℕ} (T : SquareTiling N) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  point2D (2 * ((T.centerGrid i).1 : ℝ)) (2 * ((T.centerGrid i).2 : ℝ))

/-- Definitional unfolding of `tileCenter`. -/
theorem tileCenter_def {N : ℕ} (T : SquareTiling N) (i : Fin N) :
    tileCenter T i = point2D (2 * ((T.centerGrid i).1 : ℝ)) (2 * ((T.centerGrid i).2 : ℝ)) := by
  rfl

/-- Physical coordinates of auxiliary grid node `q : Fin (M + 2) × Fin (N + 2)` on the centered
auxiliary domain `[-L, L]²` with step `h`. -/
noncomputable def baseAuxNodeCoord {M N : ℕ} (L h : ℝ)
    (q : Fin (M + 2) × Fin (N + 2)) : EuclideanSpace ℝ (Fin 2) :=
  gridPoint2D (-L) (-L) h q.1.1 q.2.1

/-- Definitional unfolding of `baseAuxNodeCoord`. -/
theorem baseAuxNodeCoord_def {M N : ℕ} (L h : ℝ) (q : Fin (M + 2) × Fin (N + 2)) :
    baseAuxNodeCoord L h q = gridPoint2D (-L) (-L) h q.1.1 q.2.1 := by
  rfl

/-- Physical coordinates `baseAuxNodeCoord L h q + tileCenter T i` of auxiliary grid node `q` on
tile `i` of `T : SquareTiling numTiles`. -/
noncomputable def tileAuxNodeCoord {numTiles M N : ℕ} (T : SquareTiling numTiles) (i : Fin numTiles)
    (L h : ℝ) (q : Fin (M + 2) × Fin (N + 2)) : EuclideanSpace ℝ (Fin 2) :=
  baseAuxNodeCoord L h q + tileCenter T i

/-- Definitional unfolding of `tileAuxNodeCoord`. -/
theorem tileAuxNodeCoord_def {numTiles M N : ℕ} (T : SquareTiling numTiles) (i : Fin numTiles)
    (L h : ℝ) (q : Fin (M + 2) × Fin (N + 2)) :
    tileAuxNodeCoord T i L h q = baseAuxNodeCoord L h q + tileCenter T i := by
  rfl

/-- Subdomain base linear system matrix $Q \in \mathbb{C}^{|\gamma| \times 8 M^*}$ whose column
`(s, kind, m)` is $(P_\gamma - I_\gamma)\,\mathbf{Ex}^{(H)}\,\mathbf{\Psi}^{(kind)}_{(s, m)}$
(`` and ``). -/
noncomputable def subdomainBaseMatrix {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    Matrix ↥G.gamma (SquareSide × Fin 2 × Fin Mstar) ℂ :=
  Matrix.of fun q idx ↦
    bepResidualOp G h k hh hk
      (extOpHom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
        (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1))
      q

/-- Definitional unfolding of `subdomainBaseMatrix` entries. -/
@[grind =]
theorem subdomainBaseMatrix_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (q : ↥G.gamma) (idx : SquareSide × Fin 2 × Fin Mstar) :
    subdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar q idx =
      bepResidualOp G h k hh hk
        (extOpHom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1))
        q := by
  rfl

/-- Verbatim printed column formula from `` (lines 707--708), where the
full affine extension `extOp ... f` appears in place of `extOpHom`. -/
noncomputable def printedSubdomainBaseMatrix {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Matrix ↥G.gamma (SquareSide × Fin 2 × Fin Mstar) ℂ :=
  Matrix.of fun q idx ↦
    bepResidualOp G h k hh hk
      (extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
        (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1) f)
      q

@[grind =]
theorem printedSubdomainBaseMatrix_apply {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ↥G.gamma)
    (idx : SquareSide × Fin 2 × Fin Mstar) :
    printedSubdomainBaseMatrix G h k hh hk center halfSide nodeCoord sideIdx ψ Mstar f q idx =
      bepResidualOp G h k hh hk
        (extOp (k : ℂ) center halfSide nodeCoord sideIdx G.gamma
          (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1) f)
        q := by
  rfl

/-- Subdomain base right-hand side vector
$F = (I_\gamma - P_\gamma)\,\mathbf{Ex}^{(I)} f -
\mathrm{Tr}^{(h)} \mathcal{G}^{(h)}\big((\mathcal{B}^{(h)} f)|_{\mathbb{M}^+}\big)$
(`` and line 714). -/
noncomputable def subdomainBaseRHS {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (x₀ y₀ : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ↥G.gamma → ℂ :=
  -bepResidualOp G h k hh hk (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) -
    traceGamma G.gamma
      (auxGreenOp M N h k hh hk
        (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f))))

/-- Definitional unfolding of `subdomainBaseRHS`. -/
theorem subdomainBaseRHS_def {M N : ℕ} (G : SubdomainGridSets M N) (h k : ℝ)
    (hh : 0 < h) (hk : k ≠ 0) (center : EuclideanSpace ℝ (Fin 2)) (halfSide : ℝ)
    (x₀ y₀ : ℝ)
    (nodeCoord : Fin (M + 2) × Fin (N + 2) → EuclideanSpace ℝ (Fin 2))
    (sideIdx : Fin (M + 2) × Fin (N + 2) → Fin 4)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    subdomainBaseRHS G h k hh hk center halfSide x₀ y₀ nodeCoord sideIdx f =
      -bepResidualOp G h k hh hk (extOpInhom (k : ℂ) center halfSide nodeCoord sideIdx G.gamma f) -
        traceGamma G.gamma
          (auxGreenOp M N h k hh hk
            (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f)))) := by
  rfl

end Papers.arxiv_2103_12172
