module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Li, Hongyu Qin, Jiwei Zhang,
   "Sharp pointwise-in-time error estimate of L1 scheme for nonlinear subdiffusion equations",
   arXiv:2101.04554, https://arxiv.org/abs/2101.04554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Definitions for `arxiv-2101.04554`

Core definitions for the sharp pointwise-in-time error analysis of the L1 scheme with central
finite differences for nonlinear subdiffusion equations (Li, Qin, and Zhang, `arXiv:2101.04554`):

- Unnormalized L1 coefficients `l1Coeff` ($a_i = (i+1)^{1-\alpha} - i^{1-\alpha}$) and their
  relation to the canonical `NumericalAnalysis.caputoL1Weight`.
- Discrete complementary convolution kernels `compConv` ($p_n$, eq. (3.10)).
- Strictly upper triangular convolution matrix `convMatrix` ($J$, eq. (3.18)) and power vectors
  `powerVec` ($Z_1, Z_2, Z_3$, Lemma 3.3).
- Spatial box domain $\Omega = (0, L_{\mathrm{dom}})^d$, Laplacian $\Delta u$, interior grid,
  homogeneous Dirichlet central finite difference Laplacian $\Delta_h$, continuous solution
  structure `IsSubdiffusionSolution` (eqs. (1.1)–(1.2), (1.4)), and fully discrete L1 finite
  difference scheme `IsFullyDiscreteSolution` (eq. (2.4)).
-/

namespace Papers.arxiv_2101_04554

open MeasureTheory NumericalAnalysis Set

@[expose] public section

/-- Interior spatial grid index type for a $d$-dimensional cube discretized with $M$
subintervals per coordinate direction, representing $(i_1, \dots, i_d) \in \{1, \dots, M-1\}^d$. -/
abbrev InteriorGrid (d M : ℕ) : Type := Fin d → Fin (M - 1)

end

public section

/-! ### L1 Coefficients and Discrete Complementary Convolutions -/

/-- Unnormalized L1 quadrature coefficients $a_i = (i + 1)^{1 - \alpha} - i^{1 - \alpha}$
for $i \in \mathbb{N}$ (eq. (2.2) of `main.tex`). -/
noncomputable def l1Coeff (α : ℝ) (i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)

/-- Definitional unfolding of `l1Coeff`. -/
lemma l1Coeff_def (α : ℝ) (i : ℕ) :
    l1Coeff α i = ((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α) := by
  rw [l1Coeff]

/-- At $i = 0$ and $\alpha < 1$, $a_0 = 1$. -/
@[simp] theorem l1Coeff_zero {α : ℝ} (hα : α < 1) : l1Coeff α 0 = 1 := by
  rw [l1Coeff_def]
  simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]

/-- Relation between `l1Coeff` and the canonical `NumericalAnalysis.caputoL1Weight`:
$a_i = \Gamma(2 - \alpha) \cdot a_i^{(\alpha)}$ for $\alpha < 1$. -/
theorem l1Coeff_eq_gamma_mul_caputoL1Weight {α : ℝ} (hα : α < 1) (i : ℕ) :
    l1Coeff α i = Real.Gamma (2 - α) * caputoL1Weight α i := by
  rw [l1Coeff_def, caputoL1Weight_eq_sub hα]
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG]

/-- For $\alpha < 1$, every L1 coefficient $a_i$ is strictly positive. -/
theorem l1Coeff_pos {α : ℝ} (hα : α < 1) (i : ℕ) : 0 < l1Coeff α i := by
  rw [l1Coeff_eq_gamma_mul_caputoL1Weight hα]
  exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (caputoL1Weight_pos hα i)

/-- For $0 < \alpha < 1$, the L1 coefficients $a_i$ are strictly decreasing. -/
theorem l1Coeff_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : StrictAnti (l1Coeff α) := by
  intro i j hij
  rw [l1Coeff_eq_gamma_mul_caputoL1Weight hα1, l1Coeff_eq_gamma_mul_caputoL1Weight hα1]
  exact mul_lt_mul_of_pos_left (caputoL1Weight_strictAnti hα0 hα1 hij)
    (Real.Gamma_pos_of_pos (by linarith))

/-- Telescoping partial sum of the L1 coefficients:
$\sum_{k = 0}^{n - 1} a_k = n^{1 - \alpha}$ for $\alpha < 1$. -/
theorem sum_l1Coeff_range {α : ℝ} (hα : α < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, l1Coeff α k = (n : ℝ) ^ (1 - α) := by
  simp_rw [l1Coeff_eq_gamma_mul_caputoL1Weight hα, ← Finset.mul_sum,
    sum_caputoL1Weight_of_lt_one hα]
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG]

/-- Discrete complementary convolution sequence $\{p_n\}$ defined recursively by
$p_0 = 1$ and $p_n = \sum_{j = 1}^n (a_{j - 1} - a_j) p_{n - j}$ for $n \ge 1$
(eq. (3.10) of `main.tex`). -/
noncomputable def compConv (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ∑ j : Fin (n + 1), (l1Coeff α j.1 - l1Coeff α (j.1 + 1)) * compConv α (n - j.1)

/-- At $n = 0$, $p_0 = 1$. -/
@[simp] theorem compConv_zero (α : ℝ) : compConv α 0 = 1 := by
  rw [compConv]

/-- Recurrence for `compConv` at $n + 1$ indexed over `Finset.range (n + 1)`. -/
theorem compConv_succ (α : ℝ) (n : ℕ) :
    compConv α (n + 1) =
      ∑ j ∈ Finset.range (n + 1), (l1Coeff α j - l1Coeff α (j + 1)) * compConv α (n - j) := by
  rw [compConv]
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ (l1Coeff α j - l1Coeff α (j + 1)) * compConv α (n - j)) (n + 1)

/-- Recurrence for `compConv` indexed over `Finset.Icc 1 n`, matching eq. (3.10) of `main.tex`:
$p_n = \sum_{j = 1}^n (a_{j - 1} - a_j) p_{n - j}$ for $n \ge 1$. -/
theorem compConv_eq_sum_Icc (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    compConv α n =
      ∑ j ∈ Finset.Icc 1 n, (l1Coeff α (j - 1) - l1Coeff α j) * compConv α (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [compConv_succ, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : 1 + j - 1 = j := by omega
  have h2 : m + 1 - (1 + j) = m - j := by omega
  rw [h1, h2, Nat.add_comm 1 j]

/-! ### Convolution Matrix $J$ and Power Vectors $Z_1, Z_2, Z_3$ -/

/-- Strictly upper triangular $n \times n$ matrix $J$ of Lemma 3.3 (eq. (3.18) of `main.tex`):
entry $(r, c)$ equals $2 \Gamma(2 - \alpha) \lambda \tau^\alpha p_{c - r}$ when $r < c$,
and $0$ otherwise. -/
noncomputable def convMatrix (α lam τ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r.1 < c.1 then
      2 * Real.Gamma (2 - α) * lam * τ ^ α * compConv α (c.1 - r.1)
    else 0

/-- Definitional entry formula for `convMatrix`. -/
lemma convMatrix_apply (α lam τ : ℝ) (n : ℕ) (r c : Fin n) :
    convMatrix α lam τ n r c =
      if r.1 < c.1 then
        2 * Real.Gamma (2 - α) * lam * τ ^ α * compConv α (c.1 - r.1)
      else 0 := by
  rw [convMatrix]; rfl

/-- Power vector $(n^{-\gamma}, (n - 1)^{-\gamma}, \dots, 1^{-\gamma})^T \in \mathbb{R}^n$
used in Lemma 3.3 ($Z_1$ for $\gamma = \sigma_1$, $Z_2$ for $\gamma = \sigma_2$, and $Z_3$ for
$\gamma = 0$). -/
noncomputable def powerVec (γ : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun r ↦ ((n - r.1 : ℕ) : ℝ) ^ (-γ)

/-- Entry evaluation of `powerVec`. -/
@[simp] lemma powerVec_apply (γ : ℝ) (n : ℕ) (r : Fin n) :
    powerVec γ n r = ((n - r.1 : ℕ) : ℝ) ^ (-γ) := by
  rw [powerVec]

/-- For $\gamma = 0$, `powerVec 0 n` is the all-ones vector $Z_3 = (1, \dots, 1)^T$. -/
theorem powerVec_zero (n : ℕ) (r : Fin n) : powerVec 0 n r = 1 := by
  simp [powerVec_apply]

/-! ### Spatial Domain, Laplacian, and Central Finite Difference Scheme -/

/-- Open hypercube domain $\Omega = (0, L_{\mathrm{dom}})^d \subset \mathbb{R}^d$. -/
def boxDomain (d : ℕ) (Ldom : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ j, x j ∈ Ioo 0 Ldom}

/-- Membership characterization for `boxDomain`. -/
@[simp] lemma mem_boxDomain_iff {d : ℕ} {Ldom : ℝ} {x : Fin d → ℝ} :
    x ∈ boxDomain d Ldom ↔ ∀ j, x j ∈ Ioo 0 Ldom := by
  rw [boxDomain]; rfl

/-- Closed hypercube $\overline{\Omega} = [0, L_{\mathrm{dom}}]^d \subset \mathbb{R}^d$. -/
def closedBoxDomain (d : ℕ) (Ldom : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ j, x j ∈ Icc 0 Ldom}

/-- Membership characterization for `closedBoxDomain`. -/
@[simp] lemma mem_closedBoxDomain_iff {d : ℕ} {Ldom : ℝ} {x : Fin d → ℝ} :
    x ∈ closedBoxDomain d Ldom ↔ ∀ j, x j ∈ Icc 0 Ldom := by
  rw [closedBoxDomain]; rfl

/-- Boundary $\partial \Omega = \overline{\Omega} \setminus \Omega$ of the hypercube. -/
def boxBoundary (d : ℕ) (Ldom : ℝ) : Set (Fin d → ℝ) :=
  closedBoxDomain d Ldom \ boxDomain d Ldom

/-- Membership characterization for `boxBoundary`. -/
@[simp] lemma mem_boxBoundary_iff {d : ℕ} {Ldom : ℝ} {x : Fin d → ℝ} :
    x ∈ boxBoundary d Ldom ↔ x ∈ closedBoxDomain d Ldom ∧ x ∉ boxDomain d Ldom := by
  rw [boxBoundary]; rfl

/-- Coordinate slice $s \mapsto u(x_1, \dots, x_{j-1}, s, x_{j+1}, \dots, x_d)$. -/
def coordSlice {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (j : Fin d) (s : ℝ) : ℝ :=
  u (Function.update x j s)

/-- Evaluation of `coordSlice`. -/
@[simp] lemma coordSlice_apply {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    coordSlice u x j s = u (Function.update x j s) := by
  rw [coordSlice]

/-- Spatial Laplacian $\Delta u(x) = \sum_{j = 1}^d \partial_{x_j}^2 u(x)$ on $\mathbb{R}^d$. -/
noncomputable def spatialLaplacian {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, iteratedDeriv 2 (coordSlice u x j) (x j)

/-- Definitional unfolding of `spatialLaplacian`. -/
lemma spatialLaplacian_def {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialLaplacian u x = ∑ j : Fin d, iteratedDeriv 2 (coordSlice u x j) (x j) := by
  rw [spatialLaplacian]

/-- Physical coordinates $(i_1 h, \dots, i_d h) \in \Omega$ of an interior grid index,
with $h = L_{\mathrm{dom}} / M$ and $i_j \in \{1, \dots, M - 1\}$. -/
noncomputable def gridPoint {d : ℕ} (Ldom : ℝ) (M : ℕ) (i : InteriorGrid d M) : Fin d → ℝ :=
  fun j ↦ (((i j).1 + 1 : ℕ) : ℝ) * (Ldom / (M : ℝ))

/-- Coordinate evaluation of `gridPoint`. -/
@[simp] lemma gridPoint_apply {d : ℕ} (Ldom : ℝ) (M : ℕ) (i : InteriorGrid d M) (j : Fin d) :
    gridPoint Ldom M i j = (((i j).1 + 1 : ℕ) : ℝ) * (Ldom / (M : ℝ)) := by
  rw [gridPoint]

/-- Every interior grid point lies in the open box $\Omega = (0, L_{\mathrm{dom}})^d$ when
$L_{\mathrm{dom}} > 0$ and $M \ge 2$. -/
theorem gridPoint_mem_boxDomain {d : ℕ} {Ldom : ℝ} {M : ℕ}
    (hL : 0 < Ldom) (hM : 2 ≤ M) (i : InteriorGrid d M) :
    gridPoint Ldom M i ∈ boxDomain d Ldom := by
  intro j
  rw [gridPoint_apply]
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hij : (i j).1 + 1 < M := by have := (i j).2; omega
  refine ⟨mul_pos (by positivity) (div_pos hL hMpos), ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ hMpos]
  have hcast : (((i j).1 + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hij
  nlinarith

/-- Homogeneous Dirichlet extension of an interior grid function to integer coordinates
$\mathbb{Z}^d$, returning $0$ outside $\{1, \dots, M - 1\}^d$. -/
def gridExt {d M : ℕ} (v : InteriorGrid d M → ℝ) (idx : Fin d → ℤ) : ℝ :=
  if h : ∀ j, 1 ≤ idx j ∧ idx j ≤ (M - 1 : ℕ) then
    v (fun j ↦ ⟨(idx j - 1).toNat, by
      have hj := h j
      omega⟩)
  else 0

/-- Integer coordinate representation $(i_1, \dots, i_d) \in \{1, \dots, M - 1\}^d$ of an
interior grid point. -/
def interiorToInt {d M : ℕ} (i : InteriorGrid d M) : Fin d → ℤ :=
  fun j ↦ ((i j).1 + 1 : ℤ)

/-- Coordinate evaluation of `interiorToInt`. -/
@[simp] lemma interiorToInt_apply {d M : ℕ} (i : InteriorGrid d M) (j : Fin d) :
    interiorToInt i j = ((i j).1 + 1 : ℤ) := by
  rw [interiorToInt]

/-- Evaluation of `gridExt` at an interior integer coordinate tuple. -/
lemma gridExt_of_mem {d M : ℕ} (v : InteriorGrid d M → ℝ) (idx : Fin d → ℤ)
    (h : ∀ j, 1 ≤ idx j ∧ idx j ≤ (M - 1 : ℕ)) :
    gridExt v idx = v (fun j ↦ ⟨(idx j - 1).toNat, by have := h j; omega⟩) := by
  rw [gridExt]
  split_ifs
  rfl

/-- Evaluation of `gridExt` outside the interior integer grid returns `0`. -/
lemma gridExt_of_not_mem {d M : ℕ} (v : InteriorGrid d M → ℝ) (idx : Fin d → ℤ)
    (h : ¬ ∀ j, 1 ≤ idx j ∧ idx j ≤ (M - 1 : ℕ)) :
    gridExt v idx = 0 := by
  rw [gridExt]
  split_ifs
  rfl

/-- `gridExt` agrees with `v` at interior indices. -/
@[simp] theorem gridExt_interiorToInt {d M : ℕ} (v : InteriorGrid d M → ℝ) (i : InteriorGrid d M) :
    gridExt v (interiorToInt i) = v i := by
  have hmem : ∀ j, 1 ≤ interiorToInt i j ∧ interiorToInt i j ≤ (M - 1 : ℕ) := by
    intro j
    have hj := (i j).2
    simp only [interiorToInt]
    omega
  rw [gridExt_of_mem v (interiorToInt i) hmem]
  congr 1
  funext j
  ext
  simp [interiorToInt]

/-- Central second-order finite difference operator in coordinate direction $j$:
$\delta_{x_j}^2 v_i = (v_{i - e_j} - 2 v_i + v_{i + e_j}) / h^2$ with homogeneous Dirichlet
boundary values (eq. (2.1) of `main.tex`). -/
noncomputable def centralDiffDir {d M : ℕ} (h : ℝ) (v : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) (j : Fin d) : ℝ :=
  (gridExt v (Function.update (interiorToInt i) j (interiorToInt i j - 1)) -
    2 * v i +
    gridExt v (Function.update (interiorToInt i) j (interiorToInt i j + 1))) / h ^ 2

/-- Definitional unfolding of `centralDiffDir`. -/
lemma centralDiffDir_def {d M : ℕ} (h : ℝ) (v : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) (j : Fin d) :
    centralDiffDir h v i j =
      (gridExt v (Function.update (interiorToInt i) j (interiorToInt i j - 1)) -
        2 * v i +
        gridExt v (Function.update (interiorToInt i) j (interiorToInt i j + 1))) / h ^ 2 := by
  rw [centralDiffDir]

/-- Discrete $d$-dimensional central finite difference Laplacian
$\Delta_h v_i = \sum_{j = 1}^d \delta_{x_j}^2 v_i$ (eq. (2.1) of `main.tex`). -/
noncomputable def discreteLaplacian {d M : ℕ} (h : ℝ) (v : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) : ℝ :=
  ∑ j : Fin d, centralDiffDir h v i j

/-- Definitional unfolding of `discreteLaplacian`. -/
lemma discreteLaplacian_def {d M : ℕ} (h : ℝ) (v : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) :
    discreteLaplacian h v i = ∑ j : Fin d, centralDiffDir h v i j := by
  rw [discreteLaplacian]

/-- Linearity of `gridExt` under subtraction. -/
theorem gridExt_sub {d M : ℕ} (v w : InteriorGrid d M → ℝ) (idx : Fin d → ℤ) :
    gridExt (fun i ↦ v i - w i) idx = gridExt v idx - gridExt w idx := by
  by_cases h : ∀ j, 1 ≤ idx j ∧ idx j ≤ (M - 1 : ℕ)
  · simp [gridExt, h]
  · simp [gridExt, h]

/-- Linearity of `discreteLaplacian` under subtraction. -/
theorem discreteLaplacian_sub {d M : ℕ} (h : ℝ) (v w : InteriorGrid d M → ℝ)
    (i : InteriorGrid d M) :
    discreteLaplacian h (fun k ↦ v k - w k) i =
      discreteLaplacian h v i - discreteLaplacian h w i := by
  simp only [discreteLaplacian_def, centralDiffDir_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gridExt_sub, gridExt_sub]
  ring

/-- `gridExt` is bounded in absolute value by the $\ell^\infty$ norm of `v`. -/
theorem abs_gridExt_le_norm {d M : ℕ} (v : InteriorGrid d M → ℝ) (idx : Fin d → ℤ) :
    |gridExt v idx| ≤ ‖v‖ := by
  rw [gridExt]
  split_ifs with h
  · exact norm_le_pi_norm v _
  · rw [abs_zero]
    exact norm_nonneg v

/-! ### Continuous PDE Solution and Fully Discrete Scheme Specifications -/

/-- Exact solution $u(x, t)$ of the nonlinear subdiffusion initial-boundary value problem
$\partial_t^\alpha u - \Delta u = f(u)$ on $\Omega \times (0, T]$ with $u(x, 0) = u_0(x)$ and
$u|_{\partial\Omega} = 0$ (eqs. (1.1)–(1.2)), together with spatial $C^4(\overline{\Omega})$
regularity and the pointwise temporal singularity bound
$|\partial_t^m u(x, t)| \le C_t t^{\sigma - m}$ for $m = 1, 2$ (eq. (1.4) and §2.1). -/
structure IsSubdiffusionSolution {d : ℕ} (α σ Ldom T C_t C_x : ℝ)
    (f : ℝ → ℝ) (u0 : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → ℝ → ℝ) : Prop where
  /-- Initial condition $u(x, 0) = u_0(x)$ for $x \in \Omega$. -/
  init : ∀ x ∈ boxDomain d Ldom, u x 0 = u0 x
  /-- Homogeneous Dirichlet boundary condition $u(x, t) = 0$ on $\partial\Omega \times [0, T]$. -/
  bdry : ∀ x ∈ boxBoundary d Ldom, ∀ t ∈ Icc 0 T, u x t = 0
  /-- PDE $\partial_t^\alpha u(x, t) - \Delta u(x, t) = f(u(x, t))$ on $\Omega \times (0, T]$. -/
  pde : ∀ x ∈ boxDomain d Ldom, ∀ t ∈ Ioc 0 T,
    caputoDeriv α 0 (u x) t - spatialLaplacian (fun y ↦ u y t) x = f (u x t)
  /-- Continuity of $t \mapsto u(x, t)$ on $[0, T]$ for each $x \in \Omega$. -/
  cont_time : ∀ x ∈ boxDomain d Ldom, ContinuousOn (u x) (Icc 0 T)
  /-- $C^2$ regularity of $t \mapsto u(x, t)$ on $(0, T]$ for each $x \in \Omega$. -/
  smooth_time : ∀ x ∈ boxDomain d Ldom, ContDiffOn ℝ 2 (u x) (Ioc 0 T)
  /-- First-order temporal derivative bound $|\partial_t u(x, t)| \le C_t t^{\sigma - 1}$. -/
  deriv1_bound : ∀ x ∈ boxDomain d Ldom, ∀ t ∈ Ioc 0 T,
    |deriv (u x) t| ≤ C_t * t ^ (σ - 1)
  /-- Second-order temporal derivative bound $|\partial_t^2 u(x, t)| \le C_t t^{\sigma - 2}$. -/
  deriv2_bound : ∀ x ∈ boxDomain d Ldom, ∀ t ∈ Ioc 0 T,
    |iteratedDeriv 2 (u x) t| ≤ C_t * t ^ (σ - 2)
  /-- Spatial $C^4$ regularity along each coordinate slice on $[0, L_{\mathrm{dom}}]$. -/
  smooth_space : ∀ x ∈ boxDomain d Ldom, ∀ t ∈ Icc 0 T, ∀ j : Fin d,
    ContDiffOn ℝ 4 (coordSlice (fun y ↦ u y t) x j) (Icc 0 Ldom)
  /-- Uniform bound $|\partial_{x_j}^4 u(x, t)| \le C_x$ on $\overline{\Omega} \times [0, T]$. -/
  deriv4_space_bound : ∀ x ∈ boxDomain d Ldom, ∀ t ∈ Icc 0 T, ∀ j : Fin d,
    ∀ s ∈ Icc 0 Ldom, |iteratedDeriv 4 (coordSlice (fun y ↦ u y t) x j) s| ≤ C_x

/-- Fully discrete L1 + central finite difference scheme (eq. (2.4) of `main.tex`):
$U^0_i = u_0(x_i)$ and $D_\tau^\alpha U^n_i = \Delta_h U^n_i + f(U^n_i)$ for $1 \le n \le N$
and every interior grid point $i \in \{1, \dots, M - 1\}^d$. -/
def IsFullyDiscreteSolution {d M N : ℕ} (α Ldom T : ℝ) (f : ℝ → ℝ)
    (u0 : (Fin d → ℝ) → ℝ) (U : ℕ → InteriorGrid d M → ℝ) : Prop :=
  (∀ i : InteriorGrid d M, U 0 i = u0 (gridPoint Ldom M i)) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ i : InteriorGrid d M,
    caputoL1Diff α (T / (N : ℝ)) (fun k ↦ U k i) n =
      discreteLaplacian (Ldom / (M : ℝ)) (U n) i + f (U n i))

/-- Unfolding equivalence for `IsFullyDiscreteSolution`. -/
@[simp] theorem isFullyDiscreteSolution_iff {d M N : ℕ} (α Ldom T : ℝ) (f : ℝ → ℝ)
    (u0 : (Fin d → ℝ) → ℝ) (U : ℕ → InteriorGrid d M → ℝ) :
    IsFullyDiscreteSolution (d := d) (M := M) (N := N) α Ldom T f u0 U ↔
      (∀ i : InteriorGrid d M, U 0 i = u0 (gridPoint Ldom M i)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ i : InteriorGrid d M,
        caputoL1Diff α (T / (N : ℝ)) (fun k ↦ U k i) n =
          discreteLaplacian (Ldom / (M : ℝ)) (U n) i + f (U n i)) := by
  rw [IsFullyDiscreteSolution]

end

end Papers.arxiv_2101_04554
