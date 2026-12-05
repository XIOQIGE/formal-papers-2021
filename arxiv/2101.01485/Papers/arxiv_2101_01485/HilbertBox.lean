module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Yu. Morozov, Oleg Kuzenkov, Simran
   K. Sandhu, "Global Optimisation in Hilbert Spaces using the Survival of the Fittest
   Algorithm", arXiv:2101.01485, https://arxiv.org/abs/2101.01485. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Hilbert Cube Geometry and Optimisation Metrics in $\ell^2$

This module develops the geometric, topological, and measure-theoretic foundations in the real
sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ for the Survival of the Fittest Algorithm (SoFA),
formalized under standard Lean axioms.

Given a centre $a \in \ell^2$ and a sequence of side lengths $c \in \ell^2$ with nonnegative
coordinates, the infinite-dimensional Hilbert parallelepiped
$$\Pi(a, c) = \{z \in \ell^2 \mid \forall n \in \mathbb{N},\; |z_n - a_n| \le c_n / 2\}$$
is bounded of diameter at most $\|c\|_{\ell^2}$, closed, totally bounded, convex, and compact in
the norm topology of $\ell^2$. Finite-dimensional trial vectors in $\mathbb{R}^{k+1}$ embed
affinely into $\Pi(a, c)$ by replacing the first $k + 1$ coordinates of $a$ while keeping tail
coordinates fixed at $a_n$. We also equip $\ell^2$ with its Borel $\sigma$-algebra, construct an
explicit infinite-dimensional benchmark cube from the harmonic decay sequence
$c_n = (n + 1)^{-1}$, and formalize the objective function error and probability of convergence
metrics used to evaluate stochastic global optimisation trajectories.

## Main declarations

* `Papers.arxiv_2101_01485.Ell2`: the real sequence space $\ell^2(\mathbb{N}, \mathbb{R})$,
  together with `separableSpace_ell2`, `hasSum_sq_ell2`, `summable_sq_ell2`, and
  `norm_sq_eq_tsum_ell2`.
* `Papers.arxiv_2101_01485.hilbertCube`: the Hilbert parallelepiped $\Pi(a, c)$ in `Ell2`,
  with diameter bound `dist_le_norm_of_mem_hilbertCube` (and
  `norm_sub_le_norm_of_mem_hilbertCube`), closedness `isClosed_hilbertCube`, total boundedness
  `totallyBounded_hilbertCube`, and compactness `isCompact_hilbertCube` /
  `compactSpace_hilbertCube`.
* `Papers.arxiv_2101_01485.auxExponent`: the Gaussian mutation exponent
  $f(r) = -r^2 / (2 R^2)$, with `auxExponent_zero`, `auxExponent_antitoneOn`, and lower bound
  `auxExponent_ge_neg_half`.
* `Papers.arxiv_2101_01485.finBox` and `Papers.arxiv_2101_01485.embedBox`: the
  $(k + 1)$-dimensional coordinate box $\Pi_{k+1}$ and its affine isometric embedding into
  `Ell2`, with coordinate evaluation lemmas `embedBox_apply_lt` and `embedBox_apply_ge`, cube
  membership `embedBox_mem_hilbertCube`, continuity `continuous_embedBox`, and norm-square
  decomposition `norm_embedBox_sub_sq`.
* `Papers.arxiv_2101_01485.instMeasurableSpaceEll2` and
  `Papers.arxiv_2101_01485.instBorelSpaceEll2`: scoped Borel measurable space structure on
  `Ell2`, with `measurable_eval_ell2`, `measurable_embedBox`, and `measurableSet_hilbertCube`.
* `Papers.arxiv_2101_01485.harmonicDecaySeq`: explicit positive $\ell^2$ sequence
  $c_n = 1 / (n + 1)$ witnessing non-emptiness, positive diameter, and infinite dimensionality
  (`infinite_hilbertCube_harmonicDecaySeq`) of `hilbertCube`.
* `Papers.arxiv_2101_01485.functionError` and `Papers.arxiv_2101_01485.probConvergence`:
  optimisation error $J(v^*) - J(v)$ and convergence probability
  $\mu(\{\omega \mid |J(v^*) - J(\omega_k)| < \delta\})$.

## Source correspondence

* Section 2.1 (, eq. (1) and inline definitions of $\Pi$, $R = \|c\|$,
  $\Pi_{k+1}$, and $f(r) = -r^2 / (2 R^2)$): `Ell2`, `hilbertCube`, `finBox`, `embedBox`,
  `auxExponent`.
* Section 2.2, Definition 2.1 (, eq. ):
  `functionError`, `functionError_nonneg`.
* Section 2.2, Definition 2.2 (, eq. ):
  `probConvergence`.
* Section 3.1 (, geometric preliminaries on $\Pi$ and coordinate cylinders):
  `dist_le_norm_of_mem_hilbertCube`, `auxExponent_ge_neg_half`, `exists_tsum_sq_tail_le`,
  `dist_lt_of_coord_sub_le_two_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2101_01485

/-! ### Ambient $\ell^2$ sequence space and coordinate evaluations -/

/-- The real sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ of square-summable real sequences,
serving as the ambient Hilbert space for global optimisation. -/
abbrev Ell2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- The sequence space `Ell2` is separable. -/
theorem separableSpace_ell2 : SeparableSpace Ell2 :=
  lp.separableSpace (by norm_num)

/-- Scoped `SeparableSpace` instance on `Ell2`, enabling automatic synthesis of
`SecondCountableTopology Ell2` within the paper namespace. -/
scoped instance instSeparableSpaceEll2 : SeparableSpace Ell2 :=
  separableSpace_ell2

/-- Scoped Borel measurable space on `Ell2` generated by the norm topology. -/
noncomputable scoped instance instMeasurableSpaceEll2 : MeasurableSpace Ell2 :=
  borel Ell2

/-- Scoped `BorelSpace` instance witnessing that `instMeasurableSpaceEll2` is the Borel
$\sigma$-algebra of the norm topology on `Ell2`. -/
scoped instance instBorelSpaceEll2 : BorelSpace Ell2 :=
  ⟨rfl⟩

/-- Coordinate evaluation $z \mapsto z_n$ on `Ell2` is $1$-Lipschitz and hence continuous. -/
theorem continuous_eval_ell2 (n : ℕ) : Continuous (fun z : Ell2 ↦ z n) :=
  (lp.lipschitzWith_one_eval 2 n).continuous

/-- Coordinate evaluation $z \mapsto z_n$ on `Ell2` is Borel measurable. -/
theorem measurable_eval_ell2 (n : ℕ) : Measurable (fun z : Ell2 ↦ z n) :=
  (continuous_eval_ell2 n).measurable

/-- For every $z \in \ell^2$, the series of squared coordinates $\sum_{n=0}^\infty z_n^2$
converges to $\|z\|^2$. -/
theorem hasSum_sq_ell2 (z : Ell2) : HasSum (fun n : ℕ ↦ (z n) ^ 2) (‖z‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- The squared coordinates of any $z \in \ell^2$ form a summable series. -/
theorem summable_sq_ell2 (z : Ell2) : Summable (fun n : ℕ ↦ (z n) ^ 2) :=
  (hasSum_sq_ell2 z).summable

/-- The squared $\ell^2$ norm equals the infinite sum of squared coordinates. -/
theorem norm_sq_eq_tsum_ell2 (z : Ell2) : ‖z‖ ^ 2 = ∑' n : ℕ, (z n) ^ 2 :=
  (hasSum_sq_ell2 z).tsum_eq.symm

/-- Each coordinate of $z \in \ell^2$ has absolute value at most $\|z\|$. -/
theorem abs_apply_le_norm_ell2 (z : Ell2) (n : ℕ) : |z n| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z n

/-- Given $c \in \ell^2$ and $\delta > 0$, there exists a cutoff index $N$ whose squared-coordinate
tail sum $\sum_{m=0}^\infty c_{N + m}^2$ is at most $\delta$. -/
theorem exists_tsum_sq_tail_le (c : Ell2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, (∑' m : ℕ, (c (N + m)) ^ 2) ≤ δ := by
  have htail : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, (c (m + N)) ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n : ℕ ↦ (c n) ^ 2)
  obtain ⟨N, hN⟩ := (htail.eventually (ge_mem_nhds hδ)).exists
  refine ⟨N, ?_⟩
  simpa only [add_comm N] using hN

/-! ### The infinite-dimensional Hilbert cube $\Pi(a, c)$ -/

/-- The infinite-dimensional Hilbert parallelepiped (cube) centred at $a \in \ell^2$ with
coordinate side lengths $c \in \ell^2$:
$$\Pi(a, c) = \{z \in \ell^2 \mid \forall n \in \mathbb{N},\; |z_n - a_n| \le c_n / 2\}.$$ -/
def hilbertCube (a c : Ell2) : Set Ell2 :=
  {z | ∀ n : ℕ, |z n - a n| ≤ c n / 2}

/-- Definitional unfolding of `hilbertCube`. -/
theorem hilbertCube_def (a c : Ell2) :
    hilbertCube a c = {z | ∀ n : ℕ, |z n - a n| ≤ c n / 2} := rfl

/-- Coordinatewise characterization of membership in `hilbertCube a c`. -/
@[simp, grind =]
theorem mem_hilbertCube_iff {a c z : Ell2} :
    z ∈ hilbertCube a c ↔ ∀ n : ℕ, |z n - a n| ≤ c n / 2 := Iff.rfl

/-- Equivalent interval characterization of membership in `hilbertCube`. -/
theorem mem_hilbertCube_iff_Icc {a c z : Ell2} :
    z ∈ hilbertCube a c ↔ ∀ n : ℕ, z n ∈ Icc (a n - c n / 2) (a n + c n / 2) := by
  simp only [mem_hilbertCube_iff, mem_Icc, abs_sub_le_iff]
  exact forall_congr' fun n ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- When all side lengths $c_n$ are nonnegative, the centre $a$ belongs to `hilbertCube a c`. -/
theorem self_mem_hilbertCube (a c : Ell2) (hc : ∀ n, 0 ≤ c n) : a ∈ hilbertCube a c :=
  fun n ↦ by simp [div_nonneg (hc n) zero_le_two]

/-- When all side lengths $c_n$ are nonnegative, `hilbertCube a c` is nonempty. -/
theorem hilbertCube_nonempty {a c : Ell2} (hc : ∀ n, 0 ≤ c n) : (hilbertCube a c).Nonempty :=
  ⟨a, self_mem_hilbertCube a c hc⟩

/-- Any two points in `hilbertCube a c` differ in their $n$-th coordinate by at most $c_n$. -/
theorem abs_sub_apply_le_of_mem_hilbertCube {a c h g : Ell2}
    (hh : h ∈ hilbertCube a c) (hg : g ∈ hilbertCube a c) (n : ℕ) :
    |h n - g n| ≤ c n := by
  calc |h n - g n|
      = |(h n - a n) - (g n - a n)| := by ring_nf
    _ ≤ |h n - a n| + |g n - a n| := abs_sub _ _
    _ ≤ c n / 2 + c n / 2 := add_le_add (hh n) (hg n)
    _ = c n := add_halves (c n)

/-- For nonnegative side lengths $c$, the $\ell^2$ norm of the difference of any two elements of
`hilbertCube a c` is bounded above by $\|c\|$. -/
theorem norm_sub_le_norm_of_mem_hilbertCube {a c h g : Ell2} (hc : ∀ n, 0 ≤ c n)
    (hh : h ∈ hilbertCube a c) (hg : g ∈ hilbertCube a c) :
    ‖h - g‖ ≤ ‖c‖ := by
  refine lp.norm_mono (by norm_num) fun n ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc n)]
  exact abs_sub_apply_le_of_mem_hilbertCube hh hg n

/-- For nonnegative side lengths $c$, the distance between any two points of `hilbertCube a c` is
at most $\|c\|$. -/
theorem dist_le_norm_of_mem_hilbertCube {a c h g : Ell2} (hc : ∀ n, 0 ≤ c n)
    (hh : h ∈ hilbertCube a c) (hg : g ∈ hilbertCube a c) :
    dist h g ≤ ‖c‖ := by
  rw [dist_eq_norm]
  exact norm_sub_le_norm_of_mem_hilbertCube hc hh hg

/-- The Hilbert cube `hilbertCube a c` is convex in `Ell2`. -/
theorem convex_hilbertCube (a c : Ell2) : Convex ℝ (hilbertCube a c) := by
  intro x hx y hy u v hu hv huv n
  have hsub : (u • x + v • y) n - a n = u * (x n - a n) + v * (y n - a n) := by
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a n * huv
  rw [hsub]
  calc |u * (x n - a n) + v * (y n - a n)|
      ≤ |u * (x n - a n)| + |v * (y n - a n)| := abs_add_le _ _
    _ = u * |x n - a n| + v * |y n - a n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * (c n / 2) + v * (c n / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx n) hu) (mul_le_mul_of_nonneg_left (hy n) hv)
    _ = (u + v) * (c n / 2) := (add_mul u v (c n / 2)).symm
    _ = c n / 2 := by rw [huv, one_mul]

/-- The Hilbert cube `hilbertCube a c` is closed in the norm topology of `Ell2`. -/
theorem isClosed_hilbertCube (a c : Ell2) : IsClosed (hilbertCube a c) := by
  have heq : hilbertCube a c = ⋂ n : ℕ, {z : Ell2 | |z n - a n| ≤ c n / 2} := by
    ext z
    simp [hilbertCube]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_le (((continuous_eval_ell2 n).sub continuous_const).abs) continuous_const

/-- The Hilbert cube `hilbertCube a c` is a Borel measurable subset of `Ell2`. -/
theorem measurableSet_hilbertCube (a c : Ell2) : MeasurableSet (hilbertCube a c) :=
  (isClosed_hilbertCube a c).measurableSet

/-! ### Finite-dimensional coordinate boxes and affine embeddings -/

/-- The $(k + 1)$-dimensional coordinate box
$$\Pi_{k+1}(a, c) = \prod_{i=0}^{k} [a_i - c_i / 2,\, a_i + c_i / 2]$$
inside $\mathbb{R}^{k+1}$. -/
noncomputable def finBox (a c : Ell2) (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  Set.pi univ fun i : Fin (k + 1) ↦ Icc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)

/-- Definitional unfolding of `finBox`. -/
theorem finBox_def (a c : Ell2) (k : ℕ) :
    finBox a c k =
      Set.pi univ fun i : Fin (k + 1) ↦ Icc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) := rfl

/-- Coordinatewise characterization of membership in `finBox a c k`. -/
@[simp, grind =]
theorem mem_finBox_iff {a c : Ell2} {k : ℕ} {y : Fin (k + 1) → ℝ} :
    y ∈ finBox a c k ↔ ∀ i : Fin (k + 1), |y i - a i.1| ≤ c i.1 / 2 := by
  simp only [finBox, mem_univ_pi, mem_Icc, abs_sub_le_iff]
  exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every finite-dimensional coordinate box `finBox a c k` is compact. -/
theorem isCompact_finBox (a c : Ell2) (k : ℕ) : IsCompact (finBox a c k) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every finite-dimensional coordinate box `finBox a c k` is closed. -/
theorem isClosed_finBox (a c : Ell2) (k : ℕ) : IsClosed (finBox a c k) :=
  (isCompact_finBox a c k).isClosed

/-- Every finite-dimensional coordinate box `finBox a c k` is Borel measurable. -/
theorem measurableSet_finBox (a c : Ell2) (k : ℕ) : MeasurableSet (finBox a c k) :=
  (isClosed_finBox a c k).measurableSet

/-- When all side lengths $c_n$ are nonnegative, `finBox a c k` is nonempty. -/
theorem finBox_nonempty {a c : Ell2} (hc : ∀ n, 0 ≤ c n) (k : ℕ) : (finBox a c k).Nonempty :=
  ⟨fun i ↦ a i.1, mem_finBox_iff.mpr fun i ↦ by simp [div_nonneg (hc i.1) zero_le_two]⟩

/-- Affine embedding of $\mathbb{R}^{k+1}$ into $\ell^2$ centred at $a$, replacing the first
$k + 1$ coordinates by $y_0, \dots, y_k$ and leaving coordinates $n \ge k + 1$ equal to $a_n$. -/
noncomputable def embedBox (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) : Ell2 :=
  a + ∑ i : Fin (k + 1), lp.single 2 i.1 (y i - a i.1)

/-- Definitional unfolding of `embedBox`. -/
theorem embedBox_def (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) :
    embedBox a k y = a + ∑ i : Fin (k + 1), lp.single 2 i.1 (y i - a i.1) := rfl

/-- At any coordinate $n < k + 1$, `embedBox a k y` evaluates to $y_{\langle n, hn \rangle}$. -/
theorem embedBox_apply_lt (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) {n : ℕ} (hn : n < k + 1) :
    embedBox a k y n = y ⟨n, hn⟩ := by
  simp only [embedBox, lp.coeFn_add, lp.coeFn_sum, Finset.sum_apply, Pi.add_apply,
    lp.single_apply]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · exact fun i _ hne ↦ Pi.single_eq_of_ne (fun hval ↦ hne (Fin.ext hval.symm)) _
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Evaluating `embedBox a k y` at a finite index $i : \mathrm{Fin}(k + 1)$ returns $y_i$. -/
@[simp, grind =]
theorem embedBox_apply_fin (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    embedBox a k y i.1 = y i :=
  embedBox_apply_lt a k y i.2

/-- At any tail coordinate $n \ge k + 1$, `embedBox a k y` agrees with the centre $a_n$. -/
theorem embedBox_apply_ge (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) {n : ℕ} (hn : k + 1 ≤ n) :
    embedBox a k y n = a n := by
  simp only [embedBox, lp.coeFn_add, lp.coeFn_sum, Finset.sum_apply, Pi.add_apply,
    lp.single_apply]
  suffices ∑ x : Fin (k + 1), (Pi.single x.1 (y x - a x.1) : ℕ → ℝ) n = 0 by
    linarith
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact Pi.single_eq_of_ne (Nat.ne_of_gt (lt_of_lt_of_le i.2 hn)) _

/-- When $c_n \ge 0$ for all $n$ and $|y_i - a_i| \le c_i / 2$ for each $i \in \mathrm{Fin}(k+1)$,
the embedded vector `embedBox a k y` belongs to `hilbertCube a c`. -/
theorem embedBox_mem_hilbertCube {a c : Ell2} {k : ℕ} {y : Fin (k + 1) → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hy : ∀ i : Fin (k + 1), |y i - a i.1| ≤ c i.1 / 2) :
    embedBox a k y ∈ hilbertCube a c := by
  intro n
  by_cases hn : n < k + 1
  · rw [embedBox_apply_lt a k y hn]
    exact hy ⟨n, hn⟩
  · rw [embedBox_apply_ge a k y (Nat.le_of_not_lt hn)]
    simp [div_nonneg (hc n) zero_le_two]

/-- Characterization of when `embedBox a k y` lies in `hilbertCube a c` via `finBox a c k`. -/
theorem embedBox_mem_hilbertCube_iff {a c : Ell2} (hc : ∀ n, 0 ≤ c n) {k : ℕ}
    {y : Fin (k + 1) → ℝ} :
    embedBox a k y ∈ hilbertCube a c ↔ y ∈ finBox a c k := by
  rw [mem_finBox_iff]
  refine ⟨fun h i ↦ ?_, embedBox_mem_hilbertCube hc⟩
  simpa only [embedBox_apply_fin] using h i.1

/-- The affine coordinate embedding `embedBox a k` is continuous from $\mathbb{R}^{k+1}$ to
`Ell2`. -/
theorem continuous_embedBox (a : Ell2) (k : ℕ) : Continuous (embedBox a k) := by
  unfold embedBox
  refine continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (lp.isometry_single (p := 2) i.1).continuous.comp
    ((continuous_apply i).sub continuous_const)

/-- The affine coordinate embedding `embedBox a k` is Borel measurable. -/
theorem measurable_embedBox (a : Ell2) (k : ℕ) : Measurable (embedBox a k) :=
  (continuous_embedBox a k).measurable

/-- Decomposition of the squared $\ell^2$ distance between an embedded vector `embedBox a k y`
and an arbitrary vector $z \in \ell^2$ into the $(k + 1)$-dimensional Euclidean sum and a
$y$-independent tail series. -/
theorem norm_embedBox_sub_sq (a z : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) :
    ‖embedBox a k y - z‖ ^ 2 =
      (∑ i : Fin (k + 1), (y i - z i.1) ^ 2) + ∑' m : ℕ, (a (k + 1 + m) - z (k + 1 + m)) ^ 2 := by
  set w : Ell2 := embedBox a k y - z
  have hsplit := (summable_sq_ell2 w).sum_add_tsum_nat_add (k + 1)
  rw [← norm_sq_eq_tsum_ell2 w] at hsplit
  rw [← hsplit]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun n ↦ (w n) ^ 2) (k + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, embedBox_apply_fin]
  · refine tsum_congr fun m ↦ ?_
    have hge : k + 1 ≤ k + 1 + m := Nat.le_add_right (k + 1) m
    rw [add_comm m (k + 1)]
    simp only [w, lp.coeFn_sub, Pi.sub_apply, embedBox_apply_ge a k y hge]

/-- When $z$ agrees with $a$ on all coordinates $n \ge k + 1$, the squared $\ell^2$ distance
`‖embedBox a k y - z‖ ^ 2` reduces to the finite Euclidean sum $\sum_{i=0}^k (y_i - z_i)^2$. -/
theorem norm_embedBox_sub_sq_of_eq_of_ge {a z : Ell2} {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hz : ∀ n, k + 1 ≤ n → z n = a n) :
    ‖embedBox a k y - z‖ ^ 2 = ∑ i : Fin (k + 1), (y i - z i.1) ^ 2 := by
  rw [norm_embedBox_sub_sq]
  have htail : (∑' m : ℕ, (a (k + 1 + m) - z (k + 1 + m)) ^ 2) = 0 := by
    have hzero : ∀ m : ℕ, (a (k + 1 + m) - z (k + 1 + m)) ^ 2 = 0 := fun m ↦ by
      rw [hz (k + 1 + m) (Nat.le_add_right (k + 1) m), sub_self, sq, mul_zero]
    simp [hzero]
  linarith

/-- Squared $\ell^2$ distance from `embedBox a k y` to the centre $a$. -/
theorem norm_embedBox_sub_self_sq (a : Ell2) (k : ℕ) (y : Fin (k + 1) → ℝ) :
    ‖embedBox a k y - a‖ ^ 2 = ∑ i : Fin (k + 1), (y i - a i.1) ^ 2 :=
  norm_embedBox_sub_sq_of_eq_of_ge y fun _ _ ↦ rfl

/-- Isometric property of `embedBox a k` with respect to the Euclidean $\ell^2$ sum of squares on
$\mathbb{R}^{k+1}$. -/
theorem norm_embedBox_sub_embedBox_sq (a : Ell2) (k : ℕ) (y y' : Fin (k + 1) → ℝ) :
    ‖embedBox a k y - embedBox a k y'‖ ^ 2 = ∑ i : Fin (k + 1), (y i - y' i) ^ 2 := by
  rw [norm_embedBox_sub_sq_of_eq_of_ge y (fun n hn ↦ embedBox_apply_ge a k y' hn)]
  simp only [embedBox_apply_fin]

/-- Truncating $z \in \ell^2$ to its first $k + 1$ coordinates and padding by $a$ leaves exact
tail error $\sum_{m=0}^\infty (z_{k+1+m} - a_{k+1+m})^2$. -/
theorem norm_sub_embedBox_proj_sq (a z : Ell2) (k : ℕ) :
    ‖z - embedBox a k (fun i ↦ z i.1)‖ ^ 2 =
      ∑' m : ℕ, (z (k + 1 + m) - a (k + 1 + m)) ^ 2 := by
  rw [norm_sub_rev, norm_embedBox_sub_sq]
  have hhead : (∑ i : Fin (k + 1), (z i.1 - z i.1) ^ 2) = 0 := by simp
  rw [hhead, zero_add]
  refine tsum_congr fun m ↦ ?_
  ring

/-! ### Total boundedness and compactness of the Hilbert cube -/

/-- For nonnegative side lengths $c \in \ell^2$, the infinite-dimensional Hilbert cube
`hilbertCube a c` is totally bounded in `Ell2`. -/
theorem totallyBounded_hilbertCube (a c : Ell2) (hc : ∀ n, 0 ≤ c n) :
    TotallyBounded (hilbertCube a c) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := exists_tsum_sq_tail_le c (sq_pos_of_pos hε2)
  set K : Set Ell2 := embedBox a N '' finBox a c N
  have hK_tb : TotallyBounded K :=
    ((isCompact_finBox a c N).image (continuous_embedBox a N)).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK_tb (ε / 2) hε2
  refine ⟨t, ht_fin, fun z hz ↦ ?_⟩
  let zN : Ell2 := embedBox a N (fun i ↦ z i.1)
  have hzN_mem : zN ∈ K := ⟨fun i ↦ z i.1, mem_finBox_iff.mpr fun i ↦ hz i.1, rfl⟩
  obtain ⟨w, hw_mem, hw_ball⟩ := mem_iUnion₂.mp (ht_cov hzN_mem)
  refine mem_iUnion₂.mpr ⟨w, hw_mem, ?_⟩
  rw [Metric.mem_ball] at hw_ball ⊢
  have htail_le : ‖z - zN‖ ≤ ε / 2 := by
    have hsq : ‖z - zN‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [norm_sub_embedBox_proj_sq]
      have hg : Summable (fun m : ℕ ↦ (c (N + m)) ^ 2) :=
        (summable_sq_ell2 c).comp_injective (add_right_injective N)
      have hshift : (∑' m : ℕ, (c (N + 1 + m)) ^ 2) ≤ ∑' m : ℕ, (c (N + m)) ^ 2 := by
        have h1 := hg.sum_add_tsum_nat_add 1
        have h0 : 0 ≤ ∑ i ∈ Finset.range 1, (c (N + i)) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have heq : (∑' m : ℕ, (c (N + 1 + m)) ^ 2) = ∑' m : ℕ, (c (N + (m + 1))) ^ 2 :=
          tsum_congr fun m ↦ by rw [show N + 1 + m = N + (m + 1) by omega]
        linarith
      refine le_trans ?_ (hshift.trans hN)
      refine Summable.tsum_le_tsum (fun m ↦ ?_)
        ((summable_sq_ell2 (z - a)).comp_injective (add_right_injective (N + 1)))
        ((summable_sq_ell2 c).comp_injective (add_right_injective (N + 1)))
      have h1 : |z (N + 1 + m) - a (N + 1 + m)| ≤ |c (N + 1 + m)| := by
        rw [abs_of_nonneg (hc (N + 1 + m))]
        linarith [hz (N + 1 + m), hc (N + 1 + m)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [norm_nonneg (z - zN)]
  calc dist z w
      ≤ dist z zN + dist zN w := dist_triangle z zN w
    _ = ‖z - zN‖ + dist zN w := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt htail_le hw_ball
    _ = ε := add_halves ε

/-- The infinite-dimensional Hilbert cube `hilbertCube a c` is compact in `Ell2` whenever all
coordinates of $c$ are nonnegative. -/
theorem isCompact_hilbertCube (a c : Ell2) (hc : ∀ n, 0 ≤ c n) :
    IsCompact (hilbertCube a c) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_hilbertCube a c hc, (isClosed_hilbertCube a c).isComplete⟩

/-- Subtype compactness of `hilbertCube a c` for nonnegative side lengths $c$. -/
theorem compactSpace_hilbertCube (a c : Ell2) (hc : ∀ n, 0 ≤ c n) :
    CompactSpace (hilbertCube a c) :=
  isCompact_iff_compactSpace.mp (isCompact_hilbertCube a c hc)

/-- Every function continuous on `hilbertCube a c` (with $c_n \ge 0$) attains a global maximum on
`hilbertCube a c`. -/
theorem exists_isMaxOn_hilbertCube {a c : Ell2} (hc : ∀ n, 0 ≤ c n) {J : Ell2 → ℝ}
    (hJ : ContinuousOn J (hilbertCube a c)) :
    ∃ zStar ∈ hilbertCube a c, IsMaxOn J (hilbertCube a c) zStar :=
  (isCompact_hilbertCube a c hc).exists_isMaxOn (hilbertCube_nonempty hc) hJ

/-! ### Coordinate-cylinder neighbourhoods in the Hilbert cube -/

private lemma sum_inv_four_pow_succ_lt_half (N : ℕ) :
    (∑ n ∈ Finset.range N, ((1 / 4 : ℝ) ^ (n + 1))) < 1 / 2 := by
  have hgeom : (∑ n ∈ Finset.range N, ((1 / 4 : ℝ) ^ (n + 1))) =
      (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
    induction N with
    | zero => norm_num
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      ring
  rw [hgeom]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-- If the squared-coordinate tail of $c$ from index $N$ is at most $\varepsilon^2 / 2$, then any
$y, z \in \Pi(a, c)$ satisfying $|y_n - z_n| \le \varepsilon / 2^{n+1}$ for all $n < N$ have
$\ell^2$ distance strictly less than $\varepsilon$. -/
theorem dist_lt_of_coord_sub_le_two_pow {a c y z : Ell2} {N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (htail : (∑' m : ℕ, (c (N + m)) ^ 2) ≤ ε ^ 2 / 2)
    (hy : y ∈ hilbertCube a c) (hz : z ∈ hilbertCube a c)
    (hcoord : ∀ n < N, |y n - z n| ≤ ε / (2 : ℝ) ^ (n + 1)) :
    dist y z < ε := by
  rw [dist_eq_norm]
  have hsplit := (summable_sq_ell2 (y - z)).sum_add_tsum_nat_add N
  rw [← norm_sq_eq_tsum_ell2 (y - z)] at hsplit
  have hhead : (∑ n ∈ Finset.range N, ((y - z) n) ^ 2) < ε ^ 2 / 2 := by
    have hle : (∑ n ∈ Finset.range N, ((y - z) n) ^ 2) ≤
        ∑ n ∈ Finset.range N, ε ^ 2 * (1 / 4 : ℝ) ^ (n + 1) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn' : n < N := Finset.mem_range.mp hn
      have hb := hcoord n hn'
      have hsq : |y n - z n| ^ 2 ≤ (ε / (2 : ℝ) ^ (n + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [lp.coeFn_sub, Pi.sub_apply, ← sq_abs]
      refine hsq.trans_eq ?_
      rw [div_pow, pow_right_comm, div_eq_mul_inv, ← inv_pow]
      norm_num
    rw [← Finset.mul_sum] at hle
    have hlt : ε ^ 2 * (∑ n ∈ Finset.range N, (1 / 4 : ℝ) ^ (n + 1)) < ε ^ 2 * (1 / 2) :=
      mul_lt_mul_of_pos_left (sum_inv_four_pow_succ_lt_half N) (sq_pos_of_pos hε)
    linarith
  have htail_yz : (∑' m : ℕ, ((y - z) (m + N)) ^ 2) ≤ ε ^ 2 / 2 := by
    refine le_trans ?_ htail
    refine Summable.tsum_le_tsum (fun m ↦ ?_)
      ((summable_sq_ell2 (y - z)).comp_injective (add_left_injective N))
      ((summable_sq_ell2 c).comp_injective (add_right_injective N))
    rw [lp.coeFn_sub, Pi.sub_apply, add_comm m N, ← sq_abs]
    have habs : |y (N + m) - z (N + m)| ≤ c (N + m) :=
      abs_sub_apply_le_of_mem_hilbertCube hy hz (N + m)
    have hc_nonneg : 0 ≤ c (N + m) := (abs_nonneg _).trans habs
    simpa only [abs_of_nonneg hc_nonneg] using
      pow_le_pow_left₀ (abs_nonneg _) (habs.trans_eq (abs_of_nonneg hc_nonneg).symm) 2
  have hnorm_sq : ‖y - z‖ ^ 2 < ε ^ 2 := by linarith
  nlinarith [norm_nonneg (y - z)]

/-! ### Auxiliary Gaussian exponent $f(r) = -r^2 / (2 R^2)$ -/

/-- The auxiliary quadratic exponent $f(r) = -r^2 / (2 R^2)$ governing the Gaussian-type mutation
kernel $(k + 1)^{f(\|z - \bar{z}\|)}$ on a Hilbert cube of diameter bound $R$. -/
noncomputable def auxExponent (R r : ℝ) : ℝ :=
  -(r ^ 2) / (2 * R ^ 2)

/-- Definitional unfolding of `auxExponent`. -/
theorem auxExponent_def (R r : ℝ) : auxExponent R r = -(r ^ 2) / (2 * R ^ 2) := rfl

/-- At $r = 0$, the auxiliary exponent vanishes. -/
@[simp, grind =]
theorem auxExponent_zero (R : ℝ) : auxExponent R 0 = 0 := by simp [auxExponent]

/-- Evenness of the auxiliary exponent in $r$. -/
@[simp]
theorem auxExponent_neg (R r : ℝ) : auxExponent R (-r) = auxExponent R r := by simp [auxExponent]

/-- Invariance of the auxiliary exponent under replacing $r$ by $|r|$. -/
@[simp]
theorem auxExponent_abs (R r : ℝ) : auxExponent R |r| = auxExponent R r := by
  simp [auxExponent, sq_abs]

/-- The auxiliary exponent `auxExponent R r` is always nonpositive. -/
theorem auxExponent_nonpos (R r : ℝ) : auxExponent R r ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r)) (by positivity)

/-- At $r = R \ne 0$, the auxiliary exponent equals $-1 / 2$. -/
theorem auxExponent_self {R : ℝ} (hR : R ≠ 0) : auxExponent R R = -(1 / 2 : ℝ) := by
  unfold auxExponent; field_simp [hR]

/-- Additive splitting of `auxExponent` across sums of squares: if $r^2 = \sum_i r_i^2$, then
$f(r) = \sum_i f(r_i)$. -/
theorem auxExponent_sum_sq {ι : Type*} (R : ℝ) (s : Finset ι) (g : ι → ℝ) :
    -(∑ i ∈ s, (g i) ^ 2) / (2 * R ^ 2) = ∑ i ∈ s, auxExponent R (g i) := by
  simp only [auxExponent, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The map $r \mapsto -r^2 / (2 R^2)$ is antitone on $[0, \infty)$. -/
theorem auxExponent_antitoneOn (R : ℝ) : AntitoneOn (auxExponent R) (Ici 0) :=
  fun _ hr₁ _ _ hle ↦ div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ hr₁ hle 2)) (by positivity)

/-- For $0 \le r \le R$ and $R > 0$, the auxiliary exponent satisfies $-1 / 2 \le f(r)$. -/
theorem auxExponent_ge_neg_half {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R) :
    -(1 / 2 : ℝ) ≤ auxExponent R r := by
  rw [← auxExponent_self hR.ne']
  exact auxExponent_antitoneOn R hr0 hR.le hrR

/-- For any two elements $h, g$ of `hilbertCube a c` with nonnegative side lengths $c$ and
$\|c\| > 0$, the exponent `auxExponent ‖c‖ ‖h - g‖` is bounded below by $-1 / 2$. -/
theorem auxExponent_norm_sub_ge_neg_half {a c h g : Ell2} (hc : ∀ n, 0 ≤ c n) (hc_pos : 0 < ‖c‖)
    (hh : h ∈ hilbertCube a c) (hg : g ∈ hilbertCube a c) :
    -(1 / 2 : ℝ) ≤ auxExponent ‖c‖ ‖h - g‖ :=
  auxExponent_ge_neg_half (norm_nonneg _) (norm_sub_le_norm_of_mem_hilbertCube hc hh hg) hc_pos

/-! ### Non-degenerate harmonic-decay witness in $\ell^2$ -/

/-- Infinite-dimensionality of `hilbertCube a c` whenever every coordinate side length $c_n$ is
strictly positive. -/
theorem infinite_hilbertCube_of_pos {a c : Ell2} (hc : ∀ n, 0 < c n) :
    (hilbertCube a c).Infinite := by
  let corner : ℕ → Ell2 := fun n ↦ a + lp.single 2 n (c n / 2)
  have hmem : ∀ n, corner n ∈ hilbertCube a c := by
    intro n m
    simp only [corner, lp.coeFn_add, Pi.add_apply, add_sub_cancel_left, lp.single_apply]
    by_cases hmn : m = n
    · subst hmn; rw [Pi.single_eq_same, abs_of_pos (half_pos (hc m))]
    · rw [Pi.single_eq_of_ne hmn, abs_zero]; exact (half_pos (hc m)).le
  have hinj : Function.Injective corner := by
    intro m n hmn
    by_contra hne
    have heval := congrArg (fun z : Ell2 ↦ z m) hmn
    simp only [corner, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, add_zero, add_eq_left] at heval
    linarith [half_pos (hc m)]
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- Explicit square-summable sequence $c_n = 1 / (n + 1)$ in `Ell2`, providing a canonical
non-degenerate side-length vector with strictly positive coordinates. -/
noncomputable def harmonicDecaySeq : Ell2 :=
  ⟨fun n : ℕ ↦ 1 / (n + 1 : ℝ), by
    refine memℓp_gen ?_
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine hsum.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [Real.norm_eq_abs, abs_of_pos hpos]⟩

/-- Coordinate formula for `harmonicDecaySeq`. -/
@[simp, grind =]
theorem harmonicDecaySeq_apply (n : ℕ) : harmonicDecaySeq n = 1 / (n + 1 : ℝ) := rfl

/-- Every coordinate of `harmonicDecaySeq` is strictly positive. -/
theorem harmonicDecaySeq_pos (n : ℕ) : 0 < harmonicDecaySeq n := by
  rw [harmonicDecaySeq_apply]; positivity

/-- Every coordinate of `harmonicDecaySeq` is nonnegative. -/
theorem harmonicDecaySeq_nonneg (n : ℕ) : 0 ≤ harmonicDecaySeq n :=
  (harmonicDecaySeq_pos n).le

/-- The sequence `harmonicDecaySeq` is nonzero in `Ell2`. -/
theorem harmonicDecaySeq_ne_zero : harmonicDecaySeq ≠ 0 := by
  intro h; have h0 := harmonicDecaySeq_pos 0; simp [h] at h0

/-- The $\ell^2$ norm of `harmonicDecaySeq` is strictly positive. -/
theorem norm_harmonicDecaySeq_pos : 0 < ‖harmonicDecaySeq‖ :=
  norm_pos_iff.mpr harmonicDecaySeq_ne_zero

/-- The benchmark Hilbert cube centred at $0$ with side lengths `harmonicDecaySeq` is infinite. -/
theorem infinite_hilbertCube_harmonicDecaySeq :
    (hilbertCube (0 : Ell2) harmonicDecaySeq).Infinite :=
  infinite_hilbertCube_of_pos harmonicDecaySeq_pos

/-- The benchmark Hilbert cube centred at $0$ with side lengths `harmonicDecaySeq` contains at
least two distinct elements. -/
theorem nontrivial_hilbertCube_harmonicDecaySeq :
    (hilbertCube (0 : Ell2) harmonicDecaySeq).Nontrivial :=
  infinite_hilbertCube_harmonicDecaySeq.nontrivial

/-! ### Optimisation performance metrics: function error and probability of convergence -/

/-- Objective function error $\mathrm{Err}(v) = J(v^*) - J(v)$ comparing a candidate point
$v \in \ell^2$ against a reference maximiser $v^* \in \ell^2$. -/
def functionError (J : Ell2 → ℝ) (vStar v : Ell2) : ℝ :=
  J vStar - J v

/-- Definitional unfolding of `functionError`. -/
theorem functionError_def (J : Ell2 → ℝ) (vStar v : Ell2) :
    functionError J vStar v = J vStar - J v := rfl

/-- At $v = v^*$, the function error vanishes. -/
@[simp, grind =]
theorem functionError_self (J : Ell2 → ℝ) (vStar : Ell2) :
    functionError J vStar vStar = 0 := sub_self (J vStar)

/-- Whenever $J(v) \le J(v^*)$, the function error `functionError J vStar v` is nonnegative. -/
theorem functionError_nonneg {J : Ell2 → ℝ} {vStar v : Ell2} (hmax : J v ≤ J vStar) :
    0 ≤ functionError J vStar v :=
  sub_nonneg.mpr hmax

/-- If $v^*$ maximises $J$ on a domain $s \subseteq \ell^2$, then `functionError J vStar v` is
nonnegative for every $v \in s$. -/
theorem functionError_nonneg_of_isMaxOn {J : Ell2 → ℝ} {s : Set Ell2} {vStar v : Ell2}
    (hmax : IsMaxOn J s vStar) (hv : v ∈ s) :
    0 ≤ functionError J vStar v :=
  functionError_nonneg (hmax hv)

/-- Probability of convergence at iteration $k$ within fitness tolerance $\delta$:
$$P_\delta(k) = \mu(\{\omega \in \ell^2^{\mathbb{N}} \mid |J(v^*) - J(\omega_k)| < \delta\}),$$
evaluated via the real-valued measure `μ.real` on sample paths $\omega : \mathbb{N} \to \ell^2$. -/
noncomputable def probConvergence (J : Ell2 → ℝ) (vStar : Ell2) (μ : Measure (ℕ → Ell2))
    (k : ℕ) (δ : ℝ) : ℝ :=
  μ.real {ω | |J vStar - J (ω k)| < δ}

/-- Definitional unfolding of `probConvergence`. -/
theorem probConvergence_def (J : Ell2 → ℝ) (vStar : Ell2) (μ : Measure (ℕ → Ell2))
    (k : ℕ) (δ : ℝ) :
    probConvergence J vStar μ k δ = μ.real {ω | |J vStar - J (ω k)| < δ} := rfl

/-- Reformulation of `probConvergence` in terms of `functionError`. -/
theorem probConvergence_eq_functionError (J : Ell2 → ℝ) (vStar : Ell2)
    (μ : Measure (ℕ → Ell2)) (k : ℕ) (δ : ℝ) :
    probConvergence J vStar μ k δ = μ.real {ω | |functionError J vStar (ω k)| < δ} := rfl

/-- The probability of convergence `probConvergence` is always nonnegative. -/
theorem probConvergence_nonneg (J : Ell2 → ℝ) (vStar : Ell2) (μ : Measure (ℕ → Ell2))
    (k : ℕ) (δ : ℝ) :
    0 ≤ probConvergence J vStar μ k δ :=
  measureReal_nonneg

/-- For nonpositive tolerance $\delta \le 0$, the convergence event is empty and
`probConvergence` vanishes. -/
theorem probConvergence_of_nonpos (J : Ell2 → ℝ) (vStar : Ell2) (μ : Measure (ℕ → Ell2))
    (k : ℕ) {δ : ℝ} (hδ : δ ≤ 0) :
    probConvergence J vStar μ k δ = 0 := by
  have hempty : {ω : ℕ → Ell2 | |J vStar - J (ω k)| < δ} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hδ.trans (abs_nonneg _)
  simp [probConvergence, hempty]

/-- When $J$ is Borel measurable, the convergence event
$\{\omega \mid |J(v^*) - J(\omega_k)| < \delta\}$ is measurable in the product $\sigma$-algebra on
$\mathbb{N} \to \ell^2$. -/
theorem measurableSet_probConvergence_event {J : Ell2 → ℝ} (hJ : Measurable J)
    (vStar : Ell2) (k : ℕ) (δ : ℝ) :
    MeasurableSet {ω : ℕ → Ell2 | |J vStar - J (ω k)| < δ} :=
  isOpen_Iio.measurableSet.preimage
    (continuous_abs.measurable.comp (measurable_const.sub (hJ.comp (measurable_pi_apply k))))

/-- Monotonicity of `probConvergence` in the tolerance $\delta$ under a finite path measure. -/
theorem probConvergence_mono {J : Ell2 → ℝ} {vStar : Ell2} {μ : Measure (ℕ → Ell2)}
    [IsFiniteMeasure μ] {k : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    probConvergence J vStar μ k δ₁ ≤ probConvergence J vStar μ k δ₂ := by
  refine measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hω hδ) (measure_ne_top μ _)

/-- Under a probability measure on sample paths, `probConvergence` is bounded above by $1$. -/
theorem probConvergence_le_one (J : Ell2 → ℝ) (vStar : Ell2) (μ : Measure (ℕ → Ell2))
    [IsProbabilityMeasure μ] (k : ℕ) (δ : ℝ) :
    probConvergence J vStar μ k δ ≤ 1 := by
  calc probConvergence J vStar μ k δ
      ≤ μ.real univ := measureReal_mono (subset_univ _) (measure_ne_top μ _)
    _ = 1 := by simp [Measure.real, measure_univ]

/-- Continuity of $J$ at $v^*$ transfers metric-ball concentration around $v^*$ into a lower bound
on `probConvergence`. -/
theorem exists_ball_measureReal_le_probConvergence {J : Ell2 → ℝ} {vStar : Ell2}
    (hJ : ContinuousAt J vStar) (μ : Measure (ℕ → Ell2)) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ k : ℕ, μ.real {ω | ω k ∈ Metric.ball vStar ε} ≤
      probConvergence J vStar μ k δ := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hJ δ hδ
  refine ⟨ε, hε, fun k ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)⟩
  have hd : dist (J (ω k)) (J vStar) < δ := hball hω
  rwa [Real.dist_eq, abs_sub_comm] at hd

end Papers.arxiv_2101_01485
