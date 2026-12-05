module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Occorsio, Giuliana Ramella, Woula
   Themistoclakis, "Lagrange-Chebyshev Interpolation for image resizing", arXiv:2109.03779,
   https://arxiv.org/abs/2109.03779. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

/-!
# Image Domain, Chebyshev Nodes, Two-Dimensional Grids, and Sampled Images

This module formalizes the continuous image domain, univariate nodal systems, two-dimensional
Chebyshev grids, and digital image sampling operators for Lagrange-Chebyshev image resizing:

1. **Continuous image domain**: the open unit square $A = (-1, 1)^2 \subset \mathbb{R}^2$
   (`imageDomain`) and its coordinatewise interval membership characterization.
2. **Univariate nodal systems**: internal equidistant nodes $X_\mu^{\mathrm{equ}}$ (`equiNode`),
   equidistant semicircle angles $t_k^\mu = (2k + 1)\pi / (2\mu)$ (`semicircleNode`), and
   first-kind Chebyshev zero nodes $x_k^\mu = \cos(t_k^\mu)$ (`chebyshevNode`), together with
   open-interval bounds, inverse-cosine recovery, strict monotonicity/antitonicity, injectivity,
   and exact identification with `Polynomial.Chebyshev.chebyshevZeroNode`.
3. **Two-dimensional Chebyshev grids and sampled digital images**: the Cartesian product grid
   $X_{n \times m}$ (`chebyshevGrid`), its inclusion in $(-1, 1)^2$ and injectivity for
   $n, m > 0$, sampled gray-level digital images (`sampleGrayImage`), sampled three-channel RGB
   digital images (`sampleRGBImage`), and an explicit $2 \times 3$ grid evaluation witness.

## Main declarations

* `Papers.arxiv_2109_03779.imageDomain`, `Papers.arxiv_2109_03779.imageDomain_def`,
  `Papers.arxiv_2109_03779.mem_imageDomain_iff`: open square $(-1, 1)^2$ and membership
  equivalence.
* `Papers.arxiv_2109_03779.equiNode`, `Papers.arxiv_2109_03779.equiNode_def`,
  `Papers.arxiv_2109_03779.equiNode_mem_Ioo`, `Papers.arxiv_2109_03779.strictMono_equiNode`,
  `Papers.arxiv_2109_03779.injective_equiNode`: internal equidistant nodes on $(-1, 1)$.
* `Papers.arxiv_2109_03779.semicircleNode`, `Papers.arxiv_2109_03779.semicircleNode_def`,
  `Papers.arxiv_2109_03779.semicircleNode_mem_Ioo_pi`,
  `Papers.arxiv_2109_03779.strictMono_semicircleNode`: equidistant angles on $(0, \pi)$.
* `Papers.arxiv_2109_03779.chebyshevNode`, `Papers.arxiv_2109_03779.chebyshevNode_def`,
  `Papers.arxiv_2109_03779.chebyshevNode_eq_cos`,
  `Papers.arxiv_2109_03779.chebyshevNode_succ_eq_chebyshevZeroNode`,
  `Papers.arxiv_2109_03779.chebyshevNode_eq_chebyshevZeroNode`,
  `Papers.arxiv_2109_03779.chebyshevNode_mem_Ioo`,
  `Papers.arxiv_2109_03779.chebyshevNode_mem_Icc`,
  `Papers.arxiv_2109_03779.arccos_chebyshevNode`,
  `Papers.arxiv_2109_03779.strictAnti_chebyshevNode`,
  `Papers.arxiv_2109_03779.injective_chebyshevNode`: first-kind Chebyshev zero nodes.
* `Papers.arxiv_2109_03779.chebyshevGrid`, `Papers.arxiv_2109_03779.chebyshevGrid_def`,
  `Papers.arxiv_2109_03779.chebyshevGrid_apply`,
  `Papers.arxiv_2109_03779.chebyshevGrid_mem_imageDomain`,
  `Papers.arxiv_2109_03779.injective_chebyshevGrid`: two-dimensional $n \times m$ Chebyshev
  sampling grid.
* `Papers.arxiv_2109_03779.sampleGrayImage`, `Papers.arxiv_2109_03779.sampleGrayImage_def`,
  `Papers.arxiv_2109_03779.sampleGrayImage_apply`, `Papers.arxiv_2109_03779.sampleRGBImage`,
  `Papers.arxiv_2109_03779.sampleRGBImage_def`, `Papers.arxiv_2109_03779.sampleRGBImage_apply`,
  `Papers.arxiv_2109_03779.sampleRGBImage_entry`: gray-level and RGB digital image sampling.
* `Papers.arxiv_2109_03779.chebyshevGrid_two_three_witness`: explicit $2 \times 3$ Chebyshev
  grid point evaluation and domain membership witness.

## Source correspondence

`LCI_arXiv.tex`:
* Section 1 (``): domain $A = ]-1, 1[^2$, equidistant nodes (``),
  first-kind Chebyshev zeros (``), equidistant semicircle angles (``),
  two-dimensional grid $X_{n \times m}$ (``), and gray-level sampling (``).
* Section 3 (``): three-channel RGB image representation (``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_03779

/-! ### Continuous image domain and equidistant nodes -/

/-- The open unit square $A = (-1, 1)^2 \subset \mathbb{R}^2$ serving as the continuous image
domain. -/
def imageDomain : Set (ℝ × ℝ) :=
  Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/-- Definitional formula for `imageDomain`. -/
theorem imageDomain_def :
    imageDomain = Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  rfl

/-- Membership characterization for `imageDomain`: $(x, y) \in (-1, 1)^2$ if and only if
$-1 < x < 1$ and $-1 < y < 1$. -/
@[simp, grind =]
theorem mem_imageDomain_iff (p : ℝ × ℝ) :
    p ∈ imageDomain ↔ (-1 < p.1 ∧ p.1 < 1) ∧ (-1 < p.2 ∧ p.2 < 1) := by
  rw [imageDomain_def, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]

/-- The $k$-th internal equidistant node $-1 + 2(k + 1) / (\mu + 1)$ of order $\mu \in \mathbb{N}$
in $(-1, 1)$ ($0$-based indexing $k \in \mathrm{Fin}\,\mu$). -/
noncomputable def equiNode (μ : ℕ) (k : Fin μ) : ℝ :=
  -1 + 2 * ((k : ℝ) + 1) / ((μ : ℝ) + 1)

/-- Definitional formula for `equiNode`. -/
theorem equiNode_def (μ : ℕ) (k : Fin μ) :
    equiNode μ k = -1 + 2 * ((k : ℝ) + 1) / ((μ : ℝ) + 1) := by
  rfl

/-- Every internal equidistant node `equiNode μ k` lies in the open interval $(-1, 1)$. -/
theorem equiNode_mem_Ioo (μ : ℕ) (k : Fin μ) :
    equiNode μ k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [equiNode_def, Set.mem_Ioo]
  have hden : (0 : ℝ) < (μ : ℝ) + 1 := by positivity
  have hpos : 0 < 2 * ((k : ℝ) + 1) / ((μ : ℝ) + 1) := by positivity
  have hk_lt : (k : ℝ) < (μ : ℝ) := Nat.cast_lt.mpr k.isLt
  have hlt : 2 * ((k : ℝ) + 1) / ((μ : ℝ) + 1) < 2 := by
    rw [div_lt_iff₀ hden]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The internal equidistant nodes `equiNode μ` are strictly increasing in $k$. -/
theorem strictMono_equiNode (μ : ℕ) : StrictMono (equiNode μ) := by
  intro i j hij
  rw [equiNode_def, equiNode_def]
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  gcongr

/-- The internal equidistant nodes `equiNode μ` are pairwise distinct. -/
theorem injective_equiNode (μ : ℕ) : Function.Injective (equiNode μ) :=
  (strictMono_equiNode μ).injective

/-! ### Semicircle angles and first-kind Chebyshev zero nodes -/

/-- The $k$-th equidistant semicircle angle $t_k^\mu = (2k + 1)\pi / (2\mu)$ of order
$\mu \in \mathbb{N}$ ($0$-based indexing $k \in \mathrm{Fin}\,\mu$). -/
noncomputable def semicircleNode (μ : ℕ) (k : Fin μ) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.pi / (2 * (μ : ℝ))

/-- Definitional formula for `semicircleNode`. -/
theorem semicircleNode_def (μ : ℕ) (k : Fin μ) :
    semicircleNode μ k = (2 * (k : ℝ) + 1) * Real.pi / (2 * (μ : ℝ)) := by
  rfl

/-- For every $\mu > 0$ and $k \in \mathrm{Fin}\,\mu$, the semicircle angle `semicircleNode μ k`
lies in the open interval $(0, \pi)$. -/
theorem semicircleNode_mem_Ioo_pi {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    semicircleNode μ k ∈ Set.Ioo 0 Real.pi := by
  rw [semicircleNode_def, Set.mem_Ioo]
  have hμ_pos : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (2 * (k : ℝ) + 1) * Real.pi / (2 * (μ : ℝ)) := by positivity
  have hk_le : (k : ℝ) + 1 ≤ μ := by exact_mod_cast k.isLt
  have hlt : (2 * (k : ℝ) + 1) * Real.pi / (2 * (μ : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨hpos, hlt⟩

/-- For every $\mu > 0$, the semicircle angles `semicircleNode μ` are strictly increasing in $k$. -/
theorem strictMono_semicircleNode {μ : ℕ} (hμ : 0 < μ) :
    StrictMono (semicircleNode μ) := by
  intro i j hij
  rw [semicircleNode_def, semicircleNode_def]
  have hμ_pos : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hpi) (by positivity)

/-- The $k$-th first-kind Chebyshev zero node $x_k^\mu = \cos(t_k^\mu)$ of order
$\mu \in \mathbb{N}$ ($0$-based indexing $k \in \mathrm{Fin}\,\mu$). -/
noncomputable def chebyshevNode (μ : ℕ) (k : Fin μ) : ℝ :=
  Real.cos (semicircleNode μ k)

/-- Definitional formula for `chebyshevNode` in terms of `semicircleNode`. -/
theorem chebyshevNode_def (μ : ℕ) (k : Fin μ) :
    chebyshevNode μ k = Real.cos (semicircleNode μ k) := by
  rfl

/-- Explicit cosine formula $\cos((2k + 1)\pi / (2\mu))$ for `chebyshevNode`. -/
theorem chebyshevNode_eq_cos (μ : ℕ) (k : Fin μ) :
    chebyshevNode μ k = Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (μ : ℝ))) := by
  rfl

/-- Identification of `chebyshevNode (n + 1) k` with
`Polynomial.Chebyshev.chebyshevZeroNode n k`. -/
theorem chebyshevNode_succ_eq_chebyshevZeroNode (n : ℕ) (k : Fin (n + 1)) :
    chebyshevNode (n + 1) k = Polynomial.Chebyshev.chebyshevZeroNode n k := by
  rw [chebyshevNode_eq_cos, Polynomial.Chebyshev.chebyshevZeroNode_def]
  congr 2
  push_cast
  ring

/-- Identification of `chebyshevNode μ k` with `Polynomial.Chebyshev.chebyshevZeroNode` for any
$\mu > 0$. -/
theorem chebyshevNode_eq_chebyshevZeroNode {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    chebyshevNode μ k = Polynomial.Chebyshev.chebyshevZeroNode (μ - 1) ⟨k.1, by omega⟩ := by
  rw [chebyshevNode_eq_cos, Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hsub : ((μ - 1 : ℕ) : ℝ) + 1 = (μ : ℝ) := by
    have h1 : μ - 1 + 1 = μ := Nat.sub_add_cancel hμ
    exact_mod_cast h1
  congr 1
  dsimp
  rw [hsub]

/-- For every $\mu > 0$ and $k \in \mathrm{Fin}\,\mu$, the Chebyshev node `chebyshevNode μ k` lies
in the open interval $(-1, 1)$. -/
theorem chebyshevNode_mem_Ioo {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    chebyshevNode μ k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [chebyshevNode_def, Set.mem_Ioo]
  have ht := semicircleNode_mem_Ioo_pi hμ k
  have hlo : -1 < Real.cos (semicircleNode μ k) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  have hhi : Real.cos (semicircleNode μ k) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  exact ⟨hlo, hhi⟩

/-- Every Chebyshev node `chebyshevNode μ k` lies in the closed interval $[-1, 1]$. -/
theorem chebyshevNode_mem_Icc (μ : ℕ) (k : Fin μ) :
    chebyshevNode μ k ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Inverse-cosine relation $\arccos(x_k^\mu) = t_k^\mu$ for every $\mu > 0$ and
$k \in \mathrm{Fin}\,\mu$. -/
theorem arccos_chebyshevNode {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    Real.arccos (chebyshevNode μ k) = semicircleNode μ k := by
  rw [chebyshevNode_def]
  have ht := semicircleNode_mem_Ioo_pi hμ k
  exact Real.arccos_cos ht.1.le ht.2.le

/-- For every $\mu > 0$, the first-kind Chebyshev nodes `chebyshevNode μ` are strictly decreasing
in $k$. -/
theorem strictAnti_chebyshevNode {μ : ℕ} (hμ : 0 < μ) :
    StrictAnti (chebyshevNode μ) := by
  intro i j hij
  have hi := semicircleNode_mem_Ioo_pi hμ i
  have hj := semicircleNode_mem_Ioo_pi hμ j
  exact Real.strictAntiOn_cos ⟨hi.1.le, hi.2.le⟩ ⟨hj.1.le, hj.2.le⟩
    (strictMono_semicircleNode hμ hij)

/-- For every $\mu > 0$, the first-kind Chebyshev nodes `chebyshevNode μ` are pairwise distinct. -/
theorem injective_chebyshevNode {μ : ℕ} (hμ : 0 < μ) :
    Function.Injective (chebyshevNode μ) :=
  (strictAnti_chebyshevNode hμ).injective

/-! ### Two-dimensional Chebyshev grids and sampled digital images -/

/-- The two-dimensional $n \times m$ first-kind Chebyshev grid
$X_{n \times m} = \{(x_i^n, x_j^m) : i \in \mathrm{Fin}\,n,\ j \in \mathrm{Fin}\,m\}$. -/
noncomputable def chebyshevGrid (n m : ℕ) (ij : Fin n × Fin m) : ℝ × ℝ :=
  (chebyshevNode n ij.1, chebyshevNode m ij.2)

/-- Definitional formula for `chebyshevGrid`. -/
theorem chebyshevGrid_def (n m : ℕ) :
    chebyshevGrid n m = fun ij ↦ (chebyshevNode n ij.1, chebyshevNode m ij.2) := by
  rfl

/-- Pointwise evaluation of `chebyshevGrid`. -/
@[simp, grind =]
theorem chebyshevGrid_apply (n m : ℕ) (ij : Fin n × Fin m) :
    chebyshevGrid n m ij = (chebyshevNode n ij.1, chebyshevNode m ij.2) := by
  rfl

/-- For every $n, m > 0$, every point of the $n \times m$ Chebyshev grid `chebyshevGrid n m` lies
in the open unit square `imageDomain`. -/
theorem chebyshevGrid_mem_imageDomain {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ij : Fin n × Fin m) :
    chebyshevGrid n m ij ∈ imageDomain := by
  rw [chebyshevGrid_apply, mem_imageDomain_iff]
  exact ⟨chebyshevNode_mem_Ioo hn ij.1, chebyshevNode_mem_Ioo hm ij.2⟩

/-- For every $n, m > 0$, the $n \times m$ Chebyshev grid map `chebyshevGrid n m` is injective. -/
theorem injective_chebyshevGrid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Function.Injective (chebyshevGrid n m) := by
  intro ij₁ ij₂ hij
  rw [chebyshevGrid_apply, chebyshevGrid_apply, Prod.mk.injEq] at hij
  exact Prod.ext (injective_chebyshevNode hn hij.1) (injective_chebyshevNode hm hij.2)

/-- Sampled $n \times m$ gray-level digital image
$I = f(X_{n \times m}) \in \mathbb{R}^{n \times m}$ obtained by evaluating a continuous scalar
image $f : \mathbb{R}^2 \to \mathbb{R}$ at the Chebyshev grid nodes $(x_i^n, x_j^m)$. -/
noncomputable def sampleGrayImage (f : ℝ × ℝ → ℝ) (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ f (chebyshevNode n i, chebyshevNode m j)

/-- Definitional formula for `sampleGrayImage`. -/
theorem sampleGrayImage_def (f : ℝ × ℝ → ℝ) (n m : ℕ) :
    sampleGrayImage f n m = Matrix.of fun i j ↦ f (chebyshevNode n i, chebyshevNode m j) := by
  rfl

/-- Entrywise evaluation of `sampleGrayImage`. -/
@[simp, grind =]
theorem sampleGrayImage_apply (f : ℝ × ℝ → ℝ) (n m : ℕ) (i : Fin n) (j : Fin m) :
    sampleGrayImage f n m i j = f (chebyshevNode n i, chebyshevNode m j) := by
  rfl

/-- Sampled $n \times m$ RGB color digital image $\mathbf{I} \in (\mathbb{R}^{n \times m})^3$
obtained by sampling each color channel $c \in \mathrm{Fin}\,3$ of
$\mathbf{f} : \mathbb{R}^2 \to \mathrm{Fin}\,3 \to \mathbb{R}$ on the Chebyshev grid
$X_{n \times m}$. -/
noncomputable def sampleRGBImage (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ) :
    Fin 3 → Matrix (Fin n) (Fin m) ℝ :=
  fun c ↦ sampleGrayImage (fun p ↦ f p c) n m

/-- Definitional formula for `sampleRGBImage`. -/
theorem sampleRGBImage_def (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ) :
    sampleRGBImage f n m = fun c ↦ sampleGrayImage (fun p ↦ f p c) n m := by
  rfl

/-- Channel-level evaluation of `sampleRGBImage`. -/
@[simp, grind =]
theorem sampleRGBImage_apply (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ) (c : Fin 3) :
    sampleRGBImage f n m c = sampleGrayImage (fun p ↦ f p c) n m := by
  rfl

/-- Entrywise evaluation of `sampleRGBImage` at color channel $c$ and grid indices $(i, j)$. -/
theorem sampleRGBImage_entry (f : ℝ × ℝ → Fin 3 → ℝ) (n m : ℕ) (c : Fin 3)
    (i : Fin n) (j : Fin m) :
    sampleRGBImage f n m c i j = f (chebyshevNode n i, chebyshevNode m j) c := by
  rfl

/-! ### Concrete grid evaluation witness -/

/-- Concrete witness on the $2 \times 3$ Chebyshev grid: the grid point at indices $(0, 1)$
evaluates explicitly to $(\sqrt{2} / 2, 0)$ and belongs to `imageDomain`. -/
theorem chebyshevGrid_two_three_witness :
    chebyshevGrid 2 3 (0, 1) = (Real.sqrt 2 / 2, 0) ∧
      chebyshevGrid 2 3 (0, 1) ∈ imageDomain := by
  have hgrid : chebyshevGrid 2 3 (0, 1) = (Real.sqrt 2 / 2, 0) := by
    rw [chebyshevGrid_apply, chebyshevNode_eq_cos, chebyshevNode_eq_cos]
    have h1 : Real.cos ((2 * ((0 : Fin 2) : ℝ) + 1) * Real.pi / (2 * (2 : ℝ))) =
        Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      congr 1
      simp only [Fin.val_zero, CharP.cast_eq_zero]
      ring
    have h2 : Real.cos ((2 * ((1 : Fin 3) : ℝ) + 1) * Real.pi / (2 * (3 : ℝ))) = 0 := by
      rw [← Real.cos_pi_div_two]
      congr 1
      simp only [Fin.val_one, Nat.cast_one]
      ring
    exact Prod.ext h1 h2
  exact ⟨hgrid, chebyshevGrid_mem_imageDomain (by omega) (by omega) (0, 1)⟩

end Papers.arxiv_2109_03779
