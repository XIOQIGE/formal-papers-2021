module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "An Upper Bound on the
   Number of Bent Functions", arXiv:2107.14583 (v1), https://arxiv.org/abs/2107.14583, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606445. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14583.Preliminaries
public import Papers.arxiv_2107_14583.DegreeAndRecovery

/-!
# Two-Dimensional Coset Sign Sums, Fiber Multiplicities, and Affine Averaging

This module formalizes the geometric and combinatorial structure of $2$-dimensional cosets
$z \oplus \Gamma^\perp$ of an $(n-2)$-dimensional coordinate face $\Gamma \subseteq \mathbb{F}_2^n$,
the spectrum and fiber multiplicities ($1, 4, 6$) of $4$-point coset sign sums, affine function
averaging on $2$-dimensional cosets, and the $2$-dimensional plane sign-sum distribution of bent
functions from Section 3 (lines 213–247) of Vladimir N. Potapov, *"An Upper Bound on the Number of
Bent Functions"* (`arXiv:2107.14583v1`), under standard Lean axioms:

1. **The $(n-2)$-dimensional coordinate face $\Gamma_{n-2}$ and its $2$-dimensional dual
   $\Gamma_{n-2}^\perp$**: `codimTwoFace`, `dualSubspace (codimTwoFace n)`, `perpEmbed`,
   `projFace`, `projPerp`, `hammingWeight_embedFace_projFace_le`, and degree-$\le r$ coset recovery
   `eq_of_max_algDegree_le_of_eqOn_hammingBall_cosets`.
2. **Four-element coset sign sums and fiber counts ($1, 4, 6$)**: `fourSignSum`, its spectrum
   $\{-4, -2, 0, 2, 4\}$ (`fourSignSum_mem`), exact fiber counts $1, 1, 4, 4, 6$, unified fiber
   bound `card_fourSignSum_eq_le`, parity characterizations (`abs_fourSignSum_eq_two_iff`,
   `fourSignSum_eq_zero_or_abs_eq_four_iff`), `cosetRestrict`, `cosetSignSum`, and
   `cosetSignSum_eq_of_walshHadamard_eqOn_codimTwoFace`.
3. **Affine function averaging on $2$-dimensional cosets**: `affineTwoFun`,
   `abs_fourSignSum_add_affineTwoFun_eq_two_iff`, `card_affineTwoFun_abs_fourSignSum_eq_four`,
   `card_affineTwoFun_fourSignSum_eq_zero`, `liftAffineTwo`, and
   `exists_isAffineBoolFun_cosetSignSum_bound`.
4. **Proportion of $2$-dimensional planes/cosets with sum $\pm 2$ and second-moment identity**:
   `planeSignSum`, `abs_planeSignSum_eq_two_iff`, `sum_zmod2Sign_plane_of_isBent`,
   `card_filter_abs_planeSignSum_eq_two`, `card_filter_pairs_abs_planeSignSum_eq_two`, and
   `sum_cosetSignSum_sq_of_isBent`.

## Main declarations

* `Papers.arxiv_2107_14583.codimTwoFace`: the $(n-2)$-dimensional coordinate subspace
  $\Gamma_{n-2} = \{x \in \mathbb{F}_2^n \mid \forall i \ge n - 2,\, x_i = 0\}$.
* `Papers.arxiv_2107_14583.perpEmbed`: embedding $\mathbb{F}_2^2 \hookrightarrow \mathbb{F}_2^n$
  into coordinates $n - 2$ and $n - 1$, parameterizing $\Gamma_{n-2}^\perp$.
* `Papers.arxiv_2107_14583.projFace`, `Papers.arxiv_2107_14583.projPerp`: projections onto the
  first $n - 2$ and last $2$ coordinates of $\mathbb{F}_2^n$.
* `Papers.arxiv_2107_14583.eq_of_max_algDegree_le_of_eqOn_hammingBall_cosets`: recovery of a
  degree-$\le r$ Boolean function from its values on the cosets of $\Gamma_{n-2}^\perp$ indexed by
  $z \in B_r(\mathbb{F}_2^{n-2})$.
* `Papers.arxiv_2107_14583.fourSignSum`: signed sum $\sum_{v \in \mathbb{F}_2^2} (-1)^{h(v)}$.
* `Papers.arxiv_2107_14583.card_fourSignSum_eq_le`: unified fiber multiplicity bound ($1, 4, 6$)
  for `fourSignSum`.
* `Papers.arxiv_2107_14583.cosetRestrict`, `Papers.arxiv_2107_14583.cosetSignSum`:
  restriction and signed sum of $f : \mathbb{F}_2^n \to \mathbb{F}_2$ on the coset
  $z \oplus \Gamma_{n-2}^\perp$.
* `Papers.arxiv_2107_14583.cosetSignSum_eq_of_walshHadamard_eqOn_codimTwoFace`: equality of
  Walsh–Hadamard transforms on $\Gamma_{n-2}$ determines all coset sign sums.
* `Papers.arxiv_2107_14583.affineTwoFun`, `Papers.arxiv_2107_14583.liftAffineTwo`: affine
  Boolean functions on $\mathbb{F}_2^2$ and their lift to $\mathbb{F}_2^n$.
* `Papers.arxiv_2107_14583.exists_isAffineBoolFun_cosetSignSum_bound`: existence of an affine
  Boolean function $\ell$ eliminating at least $\frac{1}{4}$ of the non-$\pm 2$ coset sign sums.
* `Papers.arxiv_2107_14583.planeSignSum`: $4$-point signed sum on an affine $2$-plane
  $\{w, w \oplus u, w \oplus v, w \oplus u \oplus v\}$.
* `Papers.arxiv_2107_14583.card_filter_abs_planeSignSum_eq_two`: for any bent function $b$,
  base point $w$, and $u \neq 0$, exactly $2^{n-1}$ vectors $v \notin \{0, u\}$ satisfy
  $|\mathrm{planeSignSum}(b, w, u, v)| = 2$.
* `Papers.arxiv_2107_14583.sum_cosetSignSum_sq_of_isBent`: second-moment identity for coset sign
  sums of a bent function across all $2^{n-2}$ cosets of $\Gamma_{n-2}^\perp$.

## Source correspondence

* Section 3, lines 213–227: `codimTwoFace`, `perpEmbed`, `mem_dualSubspace_codimTwoFace_iff`,
  `fourSignSum`, `fourSignSum_mem`, `card_fourSignSum_eq_four`, `card_fourSignSum_eq_neg_four`,
  `card_fourSignSum_eq_two`, `card_fourSignSum_eq_neg_two`, `card_fourSignSum_eq_zero`,
  `card_fourSignSum_eq_le`, `cosetRestrict`, `cosetSignSum`,
  `cosetSignSum_eq_of_walshHadamard_eqOn_codimTwoFace`.
* Section 3, lines 229–235: `planeSignSum`, `abs_planeSignSum_eq_two_iff`,
  `sum_zmod2Sign_plane_of_isBent`, `card_filter_abs_planeSignSum_eq_two`,
  `card_filter_pairs_abs_planeSignSum_eq_two`, `sum_cosetSignSum_sq_of_isBent`.
* Section 3, lines 237–242: `affineTwoFun`, `abs_fourSignSum_add_affineTwoFun_eq_two_iff`,
  `card_affineTwoFun_abs_fourSignSum_eq_four`, `card_affineTwoFun_fourSignSum_eq_zero`,
  `liftAffineTwo`, `exists_isAffineBoolFun_cosetSignSum_bound`.
* Section 3, lines 243–247: `projFace`, `projPerp`, `embedFace_projFace_add_perpEmbed_projPerp`,
  `hammingWeight_embedFace_projFace_le`, `projFace_mem_hammingBall`,
  `eq_of_max_algDegree_le_of_eqOn_hammingBall_cosets`.
-/

@[expose] public section

namespace Papers.arxiv_2107_14583

/-! ### Part 1: The $(n-2)$-Dimensional Coordinate Face $\Gamma_{n-2}$ and its Dual -/

/-- The $(n-2)$-dimensional coordinate subspace
$\Gamma_{n-2} = \{x \in \mathbb{F}_2^n \mid \forall i \ge n - 2,\, x_i = 0\}$ of
$(\mathbb{Z}/2\mathbb{Z})^n$. -/
def codimTwoFace (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x : Fin n → ZMod 2 | ∀ i : Fin n, n - 2 ≤ i.val → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c {x} hx i hi := by simp [hx i hi]

/-- Definitional unfolding of the carrier of `codimTwoFace`. -/
theorem codimTwoFace_carrier (n : ℕ) :
    (codimTwoFace n : Set (Fin n → ZMod 2)) =
      {x : Fin n → ZMod 2 | ∀ i : Fin n, n - 2 ≤ i.val → x i = 0} := rfl

/-- Membership characterization for `codimTwoFace n`. -/
@[simp, grind =]
theorem mem_codimTwoFace {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ codimTwoFace n ↔ ∀ i : Fin n, n - 2 ≤ i.val → x i = 0 := Iff.rfl

/-- Projection of a vector $x \in \mathbb{F}_2^n$ onto its first $n - 2$ coordinates in
$\mathbb{F}_2^{n-2}$. -/
def projFace (n : ℕ) (x : Fin n → ZMod 2) : Fin (n - 2) → ZMod 2 :=
  fun i ↦ x ⟨i.val, by omega⟩

/-- Definitional unfolding of `projFace`. -/
theorem projFace_def (n : ℕ) (x : Fin n → ZMod 2) (i : Fin (n - 2)) :
    projFace n x i = x ⟨i.val, by omega⟩ := rfl

/-- Coordinate evaluation of `projFace`. -/
@[simp, grind =]
theorem projFace_apply (n : ℕ) (x : Fin n → ZMod 2) (i : Fin (n - 2)) :
    projFace n x i = x ⟨i.val, by omega⟩ := rfl

/-- Projection of a vector $x \in \mathbb{F}_2^n$ onto its trailing two coordinates $n - 2$ and
$n - 1$ in $\mathbb{F}_2^2$. -/
def projPerp (n : ℕ) (x : Fin n → ZMod 2) : Fin 2 → ZMod 2 :=
  fun j ↦
    if (j : ℕ) = 0 then if h : n - 2 < n then x ⟨n - 2, h⟩ else 0
    else if h : n - 1 < n then x ⟨n - 1, h⟩ else 0

/-- Definitional unfolding of `projPerp`. -/
theorem projPerp_def (n : ℕ) (x : Fin n → ZMod 2) (j : Fin 2) :
    projPerp n x j =
      if (j : ℕ) = 0 then if h : n - 2 < n then x ⟨n - 2, h⟩ else 0
      else if h : n - 1 < n then x ⟨n - 1, h⟩ else 0 := rfl

/-- For $n \ge 2$, `projPerp n x` extracts coordinates $n - 2$ and $n - 1$. -/
theorem projPerp_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 2) (j : Fin 2) :
    projPerp n x j =
      if (j : ℕ) = 0 then x ⟨n - 2, by omega⟩ else x ⟨n - 1, by omega⟩ := by
  have h1 : n - 2 < n := by omega
  have h2 : n - 1 < n := by omega
  simp [projPerp_def, h1, h2]

/-- Evaluating `projPerp n x` at $0 \in \mathrm{Fin}\,2$ when $n \ge 2$. -/
@[simp]
theorem projPerp_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 2) :
    projPerp n x 0 = x ⟨n - 2, by omega⟩ := by rw [projPerp_apply_of_two_le hn]; rfl

/-- Evaluating `projPerp n x` at $1 \in \mathrm{Fin}\,2$ when $n \ge 2$. -/
@[simp]
theorem projPerp_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 2) :
    projPerp n x 1 = x ⟨n - 1, by omega⟩ := by rw [projPerp_apply_of_two_le hn]; rfl

/-- Every vector in the image of `embedFace n` lies in `codimTwoFace n`. -/
theorem embedFace_mem_codimTwoFace (n : ℕ) (y : Fin (n - 2) → ZMod 2) :
    embedFace n y ∈ codimTwoFace n := by
  intro i hi; have hnot : ¬(i.val < n - 2) := by omega
  simp [hnot]

/-- Left inverse property `projFace n (embedFace n y) = y`. -/
@[simp, grind =]
theorem projFace_embedFace (n : ℕ) (y : Fin (n - 2) → ZMod 2) :
    projFace n (embedFace n y) = y := by ext i; simp [i.isLt]

private theorem zmod2_add_self' (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

/-- A vector $x \in \mathbb{F}_2^n$ belongs to `codimTwoFace n` if and only if it is in the image of
`embedFace n`. -/
theorem mem_codimTwoFace_iff_exists_embedFace (n : ℕ) (x : Fin n → ZMod 2) :
    x ∈ codimTwoFace n ↔ ∃ y : Fin (n - 2) → ZMod 2, embedFace n y = x := by
  constructor
  · intro hx; refine ⟨projFace n x, ?_⟩; ext i
    by_cases hlt : i.val < n - 2
    · simp [hlt]
    · simp [hlt, hx i (by omega)]
  · rintro ⟨y, rfl⟩; exact embedFace_mem_codimTwoFace n y

/-- A vector $y \in \mathbb{F}_2^n$ lies in the dual subspace `dualSubspace (codimTwoFace n)` if and
only if $y_i = 0$ for all $i < n - 2$. -/
theorem mem_dualSubspace_codimTwoFace_iff_forall_lt (n : ℕ) (y : Fin n → ZMod 2) :
    y ∈ dualSubspace (codimTwoFace n) ↔ ∀ i : Fin n, i.val < n - 2 → y i = 0 := by
  rw [mem_dualSubspace]
  constructor
  · intro hy i hi
    have hsingle : Pi.single i (1 : ZMod 2) ∈ codimTwoFace n := fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [Pi.single_eq_of_ne hne]
    simpa [single_dotProduct] using hy (Pi.single i 1) hsingle
  · intro hy x hx; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hlt : i.val < n - 2
    · rw [hy i hlt, mul_zero]
    · rw [hx i (by omega), zero_mul]

/-- Embedding $\mathbb{F}_2^2 \hookrightarrow \mathbb{F}_2^n$ placing a $2$-bit vector $v$ into
coordinates $n - 2$ and $n - 1$ and padding all other coordinates with $0$. -/
def perpEmbed (n : ℕ) (v : Fin 2 → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if i.val = n - 2 then v 0 else if i.val = n - 1 then v 1 else 0

/-- Definitional unfolding of `perpEmbed`. -/
theorem perpEmbed_def (n : ℕ) (v : Fin 2 → ZMod 2) (i : Fin n) :
    perpEmbed n v i = if i.val = n - 2 then v 0 else if i.val = n - 1 then v 1 else 0 := rfl

/-- Coordinate evaluation of `perpEmbed`. -/
@[simp, grind =]
theorem perpEmbed_apply (n : ℕ) (v : Fin 2 → ZMod 2) (i : Fin n) :
    perpEmbed n v i = if i.val = n - 2 then v 0 else if i.val = n - 1 then v 1 else 0 := rfl

/-- `perpEmbed n` maps $0$ to $0$. -/
@[simp, grind =]
theorem perpEmbed_zero (n : ℕ) : perpEmbed n 0 = 0 := by ext i; simp [perpEmbed]

/-- `perpEmbed n` is additive. -/
theorem perpEmbed_add (n : ℕ) (v w : Fin 2 → ZMod 2) :
    perpEmbed n (v + w) = perpEmbed n v + perpEmbed n w := by
  ext i; dsimp [perpEmbed]; split_ifs <;> simp

/-- Every vector in the image of `perpEmbed n` belongs to `dualSubspace (codimTwoFace n)`. -/
theorem perpEmbed_mem_dualSubspace_codimTwoFace (n : ℕ) (v : Fin 2 → ZMod 2) :
    perpEmbed n v ∈ dualSubspace (codimTwoFace n) := by
  rw [mem_dualSubspace_codimTwoFace_iff_forall_lt]; intro i hi
  have h1 : i.val ≠ n - 2 := by omega
  have h2 : i.val ≠ n - 1 := by omega
  simp [perpEmbed, h1, h2]

/-- For $n \ge 2$, `perpEmbed n` is injective. -/
theorem perpEmbed_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (perpEmbed n) := by
  intro v w hvw
  have h0 : v 0 = w 0 := by simpa [perpEmbed] using congr_fun hvw ⟨n - 2, by omega⟩
  have h1 : v 1 = w 1 := by
    have hne : n - 1 ≠ n - 2 := by omega
    simpa [perpEmbed, hne] using congr_fun hvw ⟨n - 1, by omega⟩
  ext j; fin_cases j <;> [exact h0; exact h1]

/-- Left inverse property `projPerp n (perpEmbed n v) = v` when $n \ge 2$. -/
@[simp]
theorem projPerp_perpEmbed {n : ℕ} (hn : 2 ≤ n) (v : Fin 2 → ZMod 2) :
    projPerp n (perpEmbed n v) = v := by
  ext j; have hne : n - 1 ≠ n - 2 := by omega
  fin_cases j <;> simp [hn, hne]

/-- Orthogonality of projections: `projFace n (perpEmbed n v) = 0`. -/
@[simp, grind =]
theorem projFace_perpEmbed (n : ℕ) (v : Fin 2 → ZMod 2) : projFace n (perpEmbed n v) = 0 := by
  ext i
  have h1 : i.val ≠ n - 2 := by omega
  have h2 : i.val ≠ n - 1 := by omega
  simp [h1, h2]

/-- Orthogonality of projections: `projPerp n (embedFace n y) = 0`. -/
@[simp, grind =]
theorem projPerp_embedFace (n : ℕ) (y : Fin (n - 2) → ZMod 2) :
    projPerp n (embedFace n y) = 0 := by
  ext j; simp only [projPerp_def, embedFace_apply, Pi.zero_apply]
  split_ifs <;> first | rfl | omega

/-- Additivity of `projFace n`. -/
theorem projFace_add (n : ℕ) (x y : Fin n → ZMod 2) :
    projFace n (x + y) = projFace n x + projFace n y := rfl

/-- Additivity of `projPerp n`. -/
theorem projPerp_add (n : ℕ) (x y : Fin n → ZMod 2) :
    projPerp n (x + y) = projPerp n x + projPerp n y := by
  ext j; dsimp [projPerp]; split_ifs <;> simp

/-- Additivity of `embedFace n`. -/
theorem embedFace_add (n : ℕ) (x y : Fin (n - 2) → ZMod 2) :
    embedFace n (x + y) = embedFace n x + embedFace n y := by
  ext i; simp only [Pi.add_apply, embedFace_apply]; split_ifs <;> simp

/-- For $n \ge 2$, a vector $u \in \mathbb{F}_2^n$ belongs to `dualSubspace (codimTwoFace n)` if and
only if it lies in the image of `perpEmbed n`. -/
theorem mem_dualSubspace_codimTwoFace_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ZMod 2) :
    u ∈ dualSubspace (codimTwoFace n) ↔ ∃ v : Fin 2 → ZMod 2, perpEmbed n v = u := by
  rw [mem_dualSubspace_codimTwoFace_iff_forall_lt]
  constructor
  · intro hu; refine ⟨projPerp n u, ?_⟩; ext i; dsimp [perpEmbed]
    split_ifs with h1 h2
    · rw [projPerp_zero hn]; congr 1; ext; exact h1.symm
    · rw [projPerp_one hn]; congr 1; ext; exact h2.symm
    · exact (hu i (by omega)).symm
  · rintro ⟨v, rfl⟩
    exact (mem_dualSubspace_codimTwoFace_iff_forall_lt n (perpEmbed n v)).mp
      (perpEmbed_mem_dualSubspace_codimTwoFace n v)

/-- Direct sum coordinate decomposition on $\mathbb{F}_2^n$ ($n \ge 2$): every vector $x$ decomposes
as `embedFace n (projFace n x) + perpEmbed n (projPerp n x)`. -/
theorem embedFace_projFace_add_perpEmbed_projPerp {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ZMod 2) :
    embedFace n (projFace n x) + perpEmbed n (projPerp n x) = x := by
  ext i; rw [Pi.add_apply]
  by_cases hlt : i.val < n - 2
  · have h1 : i.val ≠ n - 2 := by omega
    have h2 : i.val ≠ n - 1 := by omega
    simp [hlt, h1, h2]
  · have hface : embedFace n (projFace n x) i = 0 := by simp [hlt]
    rw [hface, zero_add, perpEmbed_apply]
    split_ifs with h1 h2
    · rw [projPerp_zero hn]; congr 1; ext; exact h1.symm
    · rw [projPerp_one hn]; congr 1; ext; exact h2.symm
    · omega

/-- The coordinate projection `embedFace n (projFace n x)` belongs to the subcube face
$\Gamma_x$. -/
theorem embedFace_projFace_mem_subcubeFace (n : ℕ) (x : Fin n → ZMod 2) :
    embedFace n (projFace n x) ∈ subcubeFace x := by
  rw [mem_subcubeFace_iff]; intro i hi
  by_cases hlt : i.val < n - 2
  · simpa [hlt] using hi
  · simp [hlt] at hi

/-- Projecting onto the first $n - 2$ coordinates does not increase Hamming weight:
$\mathrm{wt}(\mathrm{embedFace}_n(\mathrm{projFace}_n(x))) \le \mathrm{wt}(x)$. -/
theorem hammingWeight_embedFace_projFace_le (n : ℕ) (x : Fin n → ZMod 2) :
    hammingWeight (embedFace n (projFace n x)) ≤ hammingWeight x :=
  hammingWeight_le_of_mem_subcubeFace (embedFace_projFace_mem_subcubeFace n x)

/-- Projecting onto $\mathbb{F}_2^{n-2}$ via `projFace n` does not increase Hamming weight. -/
theorem hammingWeight_projFace_le (n : ℕ) (x : Fin n → ZMod 2) :
    hammingWeight (projFace n x) ≤ hammingWeight x := by
  rw [← hammingWeight_embedFace (projFace n x)]; exact hammingWeight_embedFace_projFace_le n x

/-- If $x \in B_r(\mathbb{F}_2^n)$, then its $(n-2)$-coordinate projection `projFace n x` lies in
$B_r(\mathbb{F}_2^{n-2})$. -/
theorem projFace_mem_hammingBall {n r : ℕ} {x : Fin n → ZMod 2} (hx : x ∈ hammingBall n r) :
    projFace n x ∈ hammingBall (n - 2) r := by
  rw [mem_hammingBall_iff] at hx ⊢; exact (hammingWeight_projFace_le n x).trans hx

/-- Coset recovery theorem (Section 3, lines 243–247): for $n \ge 2$, any two Boolean functions
$f, g : \mathbb{F}_2^n \to \mathbb{F}_2$ of algebraic degree at most $r$ that agree on the cosets
$\mathrm{embedFace}_n(z) \oplus \Gamma_{n-2}^\perp$ for all $z \in B_r(\mathbb{F}_2^{n-2})$ are
equal on all of $\mathbb{F}_2^n$. -/
theorem eq_of_max_algDegree_le_of_eqOn_hammingBall_cosets {n r : ℕ} (hn : 2 ≤ n)
    {f g : (Fin n → ZMod 2) → ZMod 2} (hdeg : max (algDegree f) (algDegree g) ≤ r)
    (hcosets : ∀ z ∈ hammingBall (n - 2) r, ∀ v : Fin 2 → ZMod 2,
      f (embedFace n z + perpEmbed n v) = g (embedFace n z + perpEmbed n v)) : f = g := by
  refine eq_of_max_algDegree_le_of_eqOn_hammingBall hdeg fun x hx ↦ ?_
  rw [← embedFace_projFace_add_perpEmbed_projPerp hn x]
  exact hcosets (projFace n x) (projFace_mem_hammingBall hx) (projPerp n x)

/-! ### Part 2: Four-Element Coset Sign Sums and Fiber Counts ($1, 4, 6$) -/

/-- The $4$-point signed sum $\sum_{v \in \mathbb{F}_2^2} (-1)^{h(v)} \in \mathbb{Z}$ of a Boolean
function $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ on the $2$-dimensional Boolean hypercube. -/
def fourSignSum (h : (Fin 2 → ZMod 2) → ZMod 2) : ℤ :=
  ∑ v : Fin 2 → ZMod 2, zmod2SignInt (h v)

/-- Definitional unfolding of `fourSignSum`. -/
theorem fourSignSum_def (h : (Fin 2 → ZMod 2) → ZMod 2) :
    fourSignSum h = ∑ v : Fin 2 → ZMod 2, zmod2SignInt (h v) := rfl

/-- For every $h : \mathbb{F}_2^2 \to \mathbb{F}_2$, the signed sum `fourSignSum h` belongs to
$\{-4, -2, 0, 2, 4\}$. -/
theorem fourSignSum_mem (h : (Fin 2 → ZMod 2) → ZMod 2) :
    fourSignSum h ∈ ({-4, -2, 0, 2, 4} : Finset ℤ) := by revert h; decide

/-- `fourSignSum h = 4` if and only if $h(v) = 0$ for all $v \in \mathbb{F}_2^2$. -/
theorem fourSignSum_eq_four_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    fourSignSum h = 4 ↔ ∀ v : Fin 2 → ZMod 2, h v = 0 := by revert h; decide

/-- `fourSignSum h = -4` if and only if $h(v) = 1$ for all $v \in \mathbb{F}_2^2$. -/
theorem fourSignSum_eq_neg_four_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    fourSignSum h = -4 ↔ ∀ v : Fin 2 → ZMod 2, h v = 1 := by revert h; decide

/-- `|fourSignSum h| = 4` if and only if $h$ is constant ($h \equiv 0$ or $h \equiv 1$). -/
theorem abs_fourSignSum_eq_four_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    |fourSignSum h| = 4 ↔
      (∀ v : Fin 2 → ZMod 2, h v = 0) ∨ (∀ v : Fin 2 → ZMod 2, h v = 1) := by revert h; decide

/-- Exactly $1$ Boolean function $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ has `fourSignSum h = 4`. -/
theorem card_fourSignSum_eq_four :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = 4).card = 1 := by decide

/-- Exactly $1$ Boolean function $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ has `fourSignSum h = -4`. -/
theorem card_fourSignSum_eq_neg_four :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = -4).card = 1 := by
  decide

/-- Exactly $4$ Boolean functions $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ have `fourSignSum h = 2`. -/
theorem card_fourSignSum_eq_two :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = 2).card = 4 := by decide

/-- Exactly $4$ Boolean functions $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ have
`fourSignSum h = -2`. -/
theorem card_fourSignSum_eq_neg_two :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = -2).card = 4 := by
  decide

/-- Exactly $6$ Boolean functions $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ have `fourSignSum h = 0`. -/
theorem card_fourSignSum_eq_zero :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = 0).card = 6 := by decide

/-- Exact fiber cardinality of `fourSignSum` at any integer $s \in \mathbb{Z}$: $1$ when $|s| = 4$,
$4$ when $|s| = 2$, $6$ when $s = 0$, and $0$ otherwise. -/
theorem card_fourSignSum_eq (s : ℤ) :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = s).card =
      if |s| = 4 then 1 else if |s| = 2 then 4 else if s = 0 then 6 else 0 := by
  by_cases hs : s ∈ ({-4, -2, 0, 2, 4} : Finset ℤ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [card_fourSignSum_eq_neg_four]; norm_num
    · rw [card_fourSignSum_eq_neg_two]; norm_num
    · rw [card_fourSignSum_eq_zero]; norm_num
    · rw [card_fourSignSum_eq_two]; norm_num
    · rw [card_fourSignSum_eq_four]; norm_num
  · have hemp : (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun h _ heq ↦ hs (heq ▸ fourSignSum_mem h)
    have h4 : |s| ≠ 4 := fun habs ↦ hs <| by
      rcases abs_eq (by positivity : (0 : ℤ) ≤ 4) |>.mp habs with rfl | rfl <;> decide
    have h2 : |s| ≠ 2 := fun habs ↦ hs <| by
      rcases abs_eq (by positivity : (0 : ℤ) ≤ 2) |>.mp habs with rfl | rfl <;> decide
    have h0 : s ≠ 0 := by rintro rfl; exact hs (by decide)
    simp [hemp, h4, h2, h0]

/-- Unified fiber-count upper bound for `fourSignSum` at any integer $s \in \mathbb{Z}$. -/
theorem card_fourSignSum_eq_le (s : ℤ) :
    (Finset.univ.filter fun h : (Fin 2 → ZMod 2) → ZMod 2 ↦ fourSignSum h = s).card ≤
      if |s| = 4 then 1 else if |s| = 2 then 4 else if s = 0 then 6 else 0 :=
  (card_fourSignSum_eq s).le

/-- Parity characterization of $|\mathrm{fourSignSum}(h)| = 2$: the signed sum has absolute value
$2$ if and only if $\bigoplus_{v \in \mathbb{F}_2^2} h(v) = 1$. -/
theorem abs_fourSignSum_eq_two_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    |fourSignSum h| = 2 ↔ (∑ v : Fin 2 → ZMod 2, h v) = 1 := by revert h; decide

/-- Parity characterization of $\mathrm{fourSignSum}(h) \in \{0, \pm 4\}$: the signed sum is $0$ or
$\pm 4$ if and only if $\bigoplus_{v \in \mathbb{F}_2^2} h(v) = 0$. -/
theorem fourSignSum_eq_zero_or_abs_eq_four_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    (fourSignSum h = 0 ∨ |fourSignSum h| = 4) ↔ (∑ v : Fin 2 → ZMod 2, h v) = 0 := by
  revert h; decide

/-- Equivalence between $|\mathrm{fourSignSum}(h)| \neq 2$ and
$\mathrm{fourSignSum}(h) = 0 \lor |\mathrm{fourSignSum}(h)| = 4$. -/
theorem abs_fourSignSum_ne_two_iff (h : (Fin 2 → ZMod 2) → ZMod 2) :
    |fourSignSum h| ≠ 2 ↔ (fourSignSum h = 0 ∨ |fourSignSum h| = 4) := by revert h; decide

/-- Restriction of an $n$-ary Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ to the
$2$-dimensional coset $z \oplus \Gamma_{n-2}^\perp$, parameterized by $v \in \mathbb{F}_2^2 \mapsto
f(z \oplus \mathrm{perpEmbed}_n(v))$. -/
def cosetRestrict (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    (Fin 2 → ZMod 2) → ZMod 2 := fun v ↦ f (z + perpEmbed n v)

/-- Definitional unfolding of `cosetRestrict`. -/
theorem cosetRestrict_def (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (v : Fin 2 → ZMod 2) : cosetRestrict n f z v = f (z + perpEmbed n v) := rfl

/-- Evaluation of `cosetRestrict`. -/
@[simp, grind =]
theorem cosetRestrict_apply (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (v : Fin 2 → ZMod 2) : cosetRestrict n f z v = f (z + perpEmbed n v) := rfl

/-- Recovering $f(z)$ from `cosetRestrict n f z` at $v = 0$. -/
theorem cosetRestrict_zero (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    cosetRestrict n f z 0 = f z := by simp [cosetRestrict]

/-- The $4$-element signed coset sum
$\sum_{v \in \mathbb{F}_2^2} (-1)^{f(z \oplus \mathrm{perpEmbed}_n(v))} \in \mathbb{Z}$. -/
def cosetSignSum (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) : ℤ :=
  fourSignSum (cosetRestrict n f z)

/-- Definitional unfolding of `cosetSignSum`. -/
theorem cosetSignSum_def (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    cosetSignSum n f z = fourSignSum (cosetRestrict n f z) := rfl

/-- Every coset sign sum `cosetSignSum n f z` takes values in $\{-4, -2, 0, 2, 4\}$. -/
theorem cosetSignSum_mem (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    cosetSignSum n f z ∈ ({-4, -2, 0, 2, 4} : Finset ℤ) := fourSignSum_mem (cosetRestrict n f z)

/-- Invariance of `cosetSignSum` under translation by elements of $\Gamma_{n-2}^\perp$. -/
@[simp]
theorem cosetSignSum_add_perpEmbed (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (w : Fin 2 → ZMod 2) :
    cosetSignSum n f (z + perpEmbed n w) = cosetSignSum n f z := by
  simp only [cosetSignSum_def, fourSignSum_def, cosetRestrict_def]
  rw [← Equiv.sum_comp (Equiv.addLeft w)]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  change zmod2SignInt (f (z + perpEmbed n w + perpEmbed n (w + v))) =
    zmod2SignInt (f (z + perpEmbed n v))
  have hcancel : z + perpEmbed n w + perpEmbed n (w + v) = z + perpEmbed n v := by
    ext i
    rw [perpEmbed_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      ← add_assoc, add_assoc (z i), zmod2_add_self', add_zero]
  rw [hcancel]

/-- For $n \ge 2$, `cosetSignSum n f z` equals the integer signed sum over
$u \in \mathrm{dualSubspace}(\mathrm{codimTwoFace}\,n)$. -/
theorem cosetSignSum_eq_sum_dualSubspace {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    cosetSignSum n f z =
      ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace (codimTwoFace n), zmod2SignInt (f (z + u)) := by
  rw [cosetSignSum_def, fourSignSum_def]
  refine Finset.sum_bij (fun v _ ↦ perpEmbed n v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, perpEmbed_mem_dualSubspace_codimTwoFace n v⟩
  · intro v₁ _ v₂ _ h; exact perpEmbed_injective hn h
  · intro u hu
    rcases (mem_dualSubspace_codimTwoFace_iff hn u).mp (Finset.mem_filter.mp hu).2 with ⟨v, rfl⟩
    exact ⟨v, Finset.mem_univ v, rfl⟩

/-- For $n \ge 2$, casting `cosetSignSum n f z` to $\mathbb{R}$ yields the real signed coset sum
$\sum_{u \in \Gamma_{n-2}^\perp} (-1)^{f(z \oplus u)}$. -/
theorem cast_cosetSignSum_eq_sum_dualSubspace {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    ((cosetSignSum n f z : ℤ) : ℝ) =
      ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace (codimTwoFace n), zmod2Sign (f (z + u)) := by
  rw [cosetSignSum_eq_sum_dualSubspace hn f z, Int.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ cast_zmod2SignInt (f (z + u))

/-- Consequence of Lemma 1 (Section 3, lines 217–219): for $n \ge 2$, if the Walsh–Hadamard
transforms $W_f$ and $W_g$ agree on $\Gamma_{n-2}$, then `cosetSignSum n f z = cosetSignSum n g z`
for all $z \in \mathbb{F}_2^n$. -/
theorem cosetSignSum_eq_of_walshHadamard_eqOn_codimTwoFace {n : ℕ} (hn : 2 ≤ n)
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hW : ∀ y ∈ codimTwoFace n, walshHadamard f y = walshHadamard g y) (z : Fin n → ZMod 2) :
    cosetSignSum n f z = cosetSignSum n g z := by
  have hreal : ((cosetSignSum n f z : ℤ) : ℝ) = ((cosetSignSum n g z : ℤ) : ℝ) := by
    rw [cast_cosetSignSum_eq_sum_dualSubspace hn f z, cast_cosetSignSum_eq_sum_dualSubspace hn g z]
    exact sum_coset_dualSubspace_eq_of_walshHadamard_eqOn (codimTwoFace n) hW z
  exact_mod_cast hreal

/-- For $n \ge 2$, $W_f$ and $W_g$ agree on $\Gamma_{n-2}$ if and only if all coset sign sums
`cosetSignSum n f z` and `cosetSignSum n g z` are equal. -/
theorem walshHadamard_eqOn_codimTwoFace_iff_forall_cosetSignSum_eq {n : ℕ} (hn : 2 ≤ n)
    (f g : (Fin n → ZMod 2) → ZMod 2) :
    (∀ y ∈ codimTwoFace n, walshHadamard f y = walshHadamard g y) ↔
      ∀ z : Fin n → ZMod 2, cosetSignSum n f z = cosetSignSum n g z := by
  rw [walshHadamard_eqOn_iff_forall_sum_coset_dualSubspace_eq (codimTwoFace n) f g]
  refine forall_congr' fun z ↦ ?_
  rw [← cast_cosetSignSum_eq_sum_dualSubspace hn f z,
    ← cast_cosetSignSum_eq_sum_dualSubspace hn g z, Int.cast_inj]

/-! ### Part 3: Affine Function Averaging on $2$-Dimensional Cosets -/

/-- The affine Boolean function $\ell_{a, d}(v) = \langle a, v \rangle \oplus d$ on
$\mathbb{F}_2^2$, parameterized by $p = (a, d) \in \mathbb{F}_2^2 \times \mathbb{F}_2$. -/
def affineTwoFun (p : (Fin 2 → ZMod 2) × ZMod 2) (v : Fin 2 → ZMod 2) : ZMod 2 :=
  dotProduct p.1 v + p.2

/-- Definitional unfolding of `affineTwoFun`. -/
theorem affineTwoFun_def (p : (Fin 2 → ZMod 2) × ZMod 2) (v : Fin 2 → ZMod 2) :
    affineTwoFun p v = dotProduct p.1 v + p.2 := rfl

/-- Evaluation of `affineTwoFun`. -/
@[simp, grind =]
theorem affineTwoFun_apply (p : (Fin 2 → ZMod 2) × ZMod 2) (v : Fin 2 → ZMod 2) :
    affineTwoFun p v = dotProduct p.1 v + p.2 := rfl

/-- Adding any affine function `affineTwoFun p` on $\mathbb{F}_2^2$ preserves the property
$|\mathrm{fourSignSum}(h)| = 2$. -/
theorem abs_fourSignSum_add_affineTwoFun_eq_two_iff
    (h : (Fin 2 → ZMod 2) → ZMod 2) (p : (Fin 2 → ZMod 2) × ZMod 2) :
    |fourSignSum (fun v ↦ h v + affineTwoFun p v)| = 2 ↔ |fourSignSum h| = 2 := by
  revert h p; decide

/-- For any $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ with $|\mathrm{fourSignSum}(h)| \neq 2$ (i.e.,
$\mathrm{fourSignSum}(h) \in \{0, \pm 4\}$), exactly $2$ out of the $8$ affine functions
($\frac{1}{4}$ of all affine functions on $\mathbb{F}_2^2$) satisfy
$|\mathrm{fourSignSum}(h \oplus \ell)| = 4$ (Section 3, lines 237–240). -/
theorem card_affineTwoFun_abs_fourSignSum_eq_four
    {h : (Fin 2 → ZMod 2) → ZMod 2} (hh : |fourSignSum h| ≠ 2) :
    (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × ZMod 2 ↦
      |fourSignSum (fun v ↦ h v + affineTwoFun p v)| = 4).card = 2 := by revert h hh; decide

/-- Specific case $\mathrm{fourSignSum}(h) = 0$ of `card_affineTwoFun_abs_fourSignSum_eq_four`
(Section 3, lines 237–240): if $\mathrm{fourSignSum}(h) = 0$, then
$|\mathrm{fourSignSum}(h \oplus \ell)| = 4$ for exactly $2$ of the $8$ ($\frac{1}{4}$) affine
functions on $\mathbb{F}_2^2$. -/
theorem card_affineTwoFun_abs_fourSignSum_eq_four_of_eq_zero
    {h : (Fin 2 → ZMod 2) → ZMod 2} (hh : fourSignSum h = 0) :
    (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × ZMod 2 ↦
      |fourSignSum (fun v ↦ h v + affineTwoFun p v)| = 4).card = 2 :=
  card_affineTwoFun_abs_fourSignSum_eq_four (by rw [hh]; decide)

/-- For any $h : \mathbb{F}_2^2 \to \mathbb{F}_2$ with $|\mathrm{fourSignSum}(h)| \neq 2$, exactly
$6$ out of the $8$ affine functions ($\frac{3}{4}$ of all affine functions on $\mathbb{F}_2^2$)
satisfy $\mathrm{fourSignSum}(h \oplus \ell) = 0$. -/
theorem card_affineTwoFun_fourSignSum_eq_zero
    {h : (Fin 2 → ZMod 2) → ZMod 2} (hh : |fourSignSum h| ≠ 2) :
    (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × ZMod 2 ↦
      fourSignSum (fun v ↦ h v + affineTwoFun p v) = 0).card = 6 := by revert h hh; decide

/-- Lift of a $2$-variable affine Boolean function parameter $p \in \mathbb{F}_2^2 \times
\mathbb{F}_2$ to an $n$-ary Boolean function via the last two coordinates `projPerp n`. -/
def liftAffineTwo (n : ℕ) (p : (Fin 2 → ZMod 2) × ZMod 2) (x : Fin n → ZMod 2) : ZMod 2 :=
  dotProduct p.1 (projPerp n x) + p.2

/-- Definitional unfolding of `liftAffineTwo`. -/
theorem liftAffineTwo_def (n : ℕ) (p : (Fin 2 → ZMod 2) × ZMod 2) (x : Fin n → ZMod 2) :
    liftAffineTwo n p x = dotProduct p.1 (projPerp n x) + p.2 := rfl

/-- Evaluation of `liftAffineTwo`. -/
@[simp, grind =]
theorem liftAffineTwo_apply (n : ℕ) (p : (Fin 2 → ZMod 2) × ZMod 2) (x : Fin n → ZMod 2) :
    liftAffineTwo n p x = dotProduct p.1 (projPerp n x) + p.2 := rfl

private theorem dotProduct_perpEmbed {n : ℕ} (hn : 2 ≤ n)
    (a : Fin 2 → ZMod 2) (x : Fin n → ZMod 2) :
    dotProduct (perpEmbed n a) x = dotProduct a (projPerp n x) := by
  conv_lhs => rw [← embedFace_projFace_add_perpEmbed_projPerp hn x]
  rw [dotProduct_add]
  have h1 : dotProduct (perpEmbed n a) (embedFace n (projFace n x)) = 0 := by
    rw [dotProduct_comm]
    exact (mem_dualSubspace.mp (perpEmbed_mem_dualSubspace_codimTwoFace n a))
      (embedFace n (projFace n x)) (embedFace_mem_codimTwoFace n (projFace n x))
  rw [h1, zero_add, dotProduct, dotProduct, Fin.sum_univ_two]
  have hne : n - 1 ≠ n - 2 := by omega
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hne (Fin.ext_iff.mp h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
  have hrest : (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      perpEmbed n a i * perpEmbed n (projPerp n x) i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rcases Finset.mem_erase.mp hi with ⟨hne1, hi'⟩
      rcases Finset.mem_erase.mp hi' with ⟨hne0, _⟩
      have hval0 : i.val ≠ n - 2 := fun h ↦ hne0 (Fin.ext h)
      have hval1 : i.val ≠ n - 1 := fun h ↦ hne1 (Fin.ext h)
      simp [perpEmbed, hval0, hval1]
  rw [hrest, add_zero]; simp [i₀, i₁, perpEmbed, hne]

/-- For $n \ge 2$, `liftAffineTwo n p` is an affine Boolean function on $\mathbb{F}_2^n$. -/
theorem isAffineBoolFun_liftAffineTwo {n : ℕ} (hn : 2 ≤ n)
    (p : (Fin 2 → ZMod 2) × ZMod 2) : IsAffineBoolFun (liftAffineTwo n p) :=
  ⟨perpEmbed n p.1, p.2, fun x ↦ by rw [liftAffineTwo_def, dotProduct_perpEmbed hn]⟩

private def shiftAffineTwoParam (n : ℕ) (z : Fin n → ZMod 2) :
    (Fin 2 → ZMod 2) × ZMod 2 ≃ (Fin 2 → ZMod 2) × ZMod 2 where
  toFun p := (p.1, dotProduct p.1 (projPerp n z) + p.2)
  invFun p := (p.1, dotProduct p.1 (projPerp n z) + p.2)
  left_inv p := by ext <;> [rfl; (dsimp; rw [← add_assoc, zmod2_add_self', zero_add])]
  right_inv p := by ext <;> [rfl; (dsimp; rw [← add_assoc, zmod2_add_self', zero_add])]

private theorem cosetRestrict_add_liftAffineTwo {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (p : (Fin 2 → ZMod 2) × ZMod 2) (z : Fin n → ZMod 2) :
    cosetRestrict n (f + liftAffineTwo n p) z =
      fun v ↦ cosetRestrict n f z v + affineTwoFun (shiftAffineTwoParam n z p) v := by
  ext v; dsimp [cosetRestrict, liftAffineTwo, affineTwoFun, shiftAffineTwoParam]
  rw [projPerp_add, projPerp_perpEmbed hn, dotProduct_add]; abel

private theorem cosetSignSum_add_liftAffineTwo {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (p : (Fin 2 → ZMod 2) × ZMod 2) (z : Fin n → ZMod 2) :
    cosetSignSum n (f + liftAffineTwo n p) z =
      fourSignSum (fun v ↦ cosetRestrict n f z v + affineTwoFun (shiftAffineTwoParam n z p) v) := by
  rw [cosetSignSum_def, cosetRestrict_add_liftAffineTwo hn]

/-- Adding `liftAffineTwo n p` ($n \ge 2$) preserves $|\mathrm{cosetSignSum}| = 2$ on every coset
$z \oplus \Gamma_{n-2}^\perp$. -/
theorem abs_cosetSignSum_add_liftAffineTwo_eq_two_iff {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (p : (Fin 2 → ZMod 2) × ZMod 2) (z : Fin n → ZMod 2) :
    |cosetSignSum n (f + liftAffineTwo n p) z| = 2 ↔ |cosetSignSum n f z| = 2 := by
  rw [cosetSignSum_add_liftAffineTwo hn, abs_fourSignSum_add_affineTwoFun_eq_two_iff,
    cosetSignSum_def]

/-- For $n \ge 2$ and any coset $z$ with $|\mathrm{cosetSignSum}_n(f, z)| \neq 2$, exactly $6$ of
the $8$ lifted affine functions `liftAffineTwo n p` produce
$\mathrm{cosetSignSum}_n(f \oplus \ell_p, z) = 0$. -/
theorem card_liftAffineTwo_cosetSignSum_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) {z : Fin n → ZMod 2} (hz : |cosetSignSum n f z| ≠ 2) :
    (Finset.univ.filter fun p : (Fin 2 → ZMod 2) × ZMod 2 ↦
      cosetSignSum n (f + liftAffineTwo n p) z = 0).card = 6 := by
  simp_rw [cosetSignSum_add_liftAffineTwo hn]
  rw [← card_affineTwoFun_fourSignSum_eq_zero (h := cosetRestrict n f z) hz]
  refine Finset.card_bij (fun p _ ↦ shiftAffineTwoParam n z p) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h; exact (shiftAffineTwoParam n z).injective h
  · intro q hq; rw [Finset.mem_filter] at hq
    refine ⟨(shiftAffineTwoParam n z).symm q, ?_, (shiftAffineTwoParam n z).apply_symm_apply q⟩
    rw [Finset.mem_filter, (shiftAffineTwoParam n z).apply_symm_apply]
    exact ⟨Finset.mem_univ _, hq.2⟩

/-- Averaging over affine Boolean functions on a finite set of coset representatives $S$
(Section 3, lines 237–242): for $n \ge 2$, any $f : \mathbb{F}_2^n \to \mathbb{F}_2$, and any finite
set $S \subseteq \mathbb{F}_2^n$, there exists an affine Boolean function
$\ell : \mathbb{F}_2^n \to \mathbb{F}_2$ such that $|\mathrm{cosetSignSum}_n(f \oplus \ell, z)| = 2
\leftrightarrow |\mathrm{cosetSignSum}_n(f, z)| = 2$ for all $z \in S$, and at most $\frac{3}{4}$
of the cosets in $S$ with $|\mathrm{cosetSignSum}_n(f, z)| \neq 2$ have
$|\mathrm{cosetSignSum}_n(f \oplus \ell, z)| = 0$. -/
theorem exists_isAffineBoolFun_cosetSignSum_bound {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n → ZMod 2)) :
    ∃ ℓ : (Fin n → ZMod 2) → ZMod 2,
      IsAffineBoolFun ℓ ∧
      (∀ z ∈ S, |cosetSignSum n (f + ℓ) z| = 2 ↔ |cosetSignSum n f z| = 2) ∧
      4 * (S.filter fun z ↦ |cosetSignSum n (f + ℓ) z| = 0).card ≤
        3 * (S.filter fun z ↦ |cosetSignSum n f z| ≠ 2).card := by
  let F : (Fin 2 → ZMod 2) × ZMod 2 → ℕ := fun p ↦
    (S.filter fun z ↦ |cosetSignSum n (f + liftAffineTwo n p) z| = 0).card
  let M : ℕ := (S.filter fun z ↦ |cosetSignSum n f z| ≠ 2).card
  have hsum : (∑ p : (Fin 2 → ZMod 2) × ZMod 2, F p) = 6 * M := by
    dsimp [F, M]
    have hcard_p : ∀ p : (Fin 2 → ZMod 2) × ZMod 2,
        (S.filter fun z ↦ |cosetSignSum n (f + liftAffineTwo n p) z| = 0).card =
          ∑ z ∈ S, if cosetSignSum n (f + liftAffineTwo n p) z = 0 then 1 else 0 := by
      intro p; simp_rw [abs_eq_zero, Finset.card_filter]
    simp_rw [hcard_p]; rw [Finset.sum_comm]
    have hsplit : (∑ z ∈ S, ∑ p : (Fin 2 → ZMod 2) × ZMod 2,
        if cosetSignSum n (f + liftAffineTwo n p) z = 0 then 1 else 0) =
          ∑ z ∈ S, if |cosetSignSum n f z| ≠ 2 then 6 else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.card_filter]; split_ifs with h2
      · exact card_liftAffineTwo_cosetSignSum_eq_zero hn f h2
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        push Not at h2; intro p _ hzero
        have habs := (abs_cosetSignSum_add_liftAffineTwo_eq_two_iff hn f p z).mpr h2
        rw [hzero] at habs; norm_num at habs
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcardP : (Finset.univ : Finset ((Fin 2 → ZMod 2) × ZMod 2)).card = 8 := by decide
  have hex : ∃ p : (Fin 2 → ZMod 2) × ZMod 2, 8 * F p ≤ 6 * M := by
    by_contra hnot; push Not at hnot
    have hlt : (∑ _p : (Fin 2 → ZMod 2) × ZMod 2, (6 * M + 1)) ≤
        ∑ p : (Fin 2 → ZMod 2) × ZMod 2, 8 * F p := Finset.sum_le_sum fun p _ ↦ hnot p
    rw [Finset.sum_const, hcardP, smul_eq_mul, ← Finset.mul_sum, hsum] at hlt; omega
  rcases hex with ⟨p, hp⟩
  refine ⟨liftAffineTwo n p, isAffineBoolFun_liftAffineTwo hn p,
    fun z _ ↦ abs_cosetSignSum_add_liftAffineTwo_eq_two_iff hn f p z, ?_⟩
  have hp' : 4 * F p ≤ 3 * M := by omega
  exact hp'

/-! ### Part 4: Proportion of $2$-Dimensional Planes/Cosets with Sum $\pm 2$ -/

/-- The $4$-point signed sum
$(-1)^{b(w)} + (-1)^{b(w \oplus u)} + (-1)^{b(w \oplus v)} + (-1)^{b(w \oplus u \oplus v)} \in
\mathbb{Z}$ of a Boolean function $b : \mathbb{F}_2^n \to \mathbb{F}_2$ on the affine $2$-plane
spanned by $u, v$ at base point $w$. -/
def planeSignSum {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (w u v : Fin n → ZMod 2) : ℤ :=
  zmod2SignInt (b w) + zmod2SignInt (b (w + u)) +
    zmod2SignInt (b (w + v)) + zmod2SignInt (b (w + u + v))

/-- Definitional unfolding of `planeSignSum`. -/
theorem planeSignSum_def {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) (w u v : Fin n → ZMod 2) :
    planeSignSum b w u v =
      zmod2SignInt (b w) + zmod2SignInt (b (w + u)) +
        zmod2SignInt (b (w + v)) + zmod2SignInt (b (w + u + v)) := rfl

private theorem abs_zmod2SignInt_four_eq_two_iff (a₀ a₁ a₂ a₃ : ZMod 2) :
    |zmod2SignInt a₀ + zmod2SignInt a₁ + zmod2SignInt a₂ + zmod2SignInt a₃| = 2 ↔
      a₀ + a₁ + a₂ + a₃ = 1 := by revert a₀ a₁ a₂ a₃; decide

private theorem zmod2SignInt_four_eq_ite (a₀ a₁ a₂ a₃ : ZMod 2) :
    zmod2SignInt (a₀ + a₁ + a₂ + a₃) =
      if |zmod2SignInt a₀ + zmod2SignInt a₁ + zmod2SignInt a₂ + zmod2SignInt a₃| = 2 then -1
      else 1 := by revert a₀ a₁ a₂ a₃; decide

private theorem zmod2Sign_four_eq_ite (a₀ a₁ a₂ a₃ : ZMod 2) :
    zmod2Sign (a₀ + a₁ + a₂ + a₃) =
      if |zmod2SignInt a₀ + zmod2SignInt a₁ + zmod2SignInt a₂ + zmod2SignInt a₃| = 2 then -1
      else 1 := by
  rw [← cast_zmod2SignInt, zmod2SignInt_four_eq_ite]; split_ifs <;> norm_num

/-- Parity identity for `planeSignSum`: $|\mathrm{planeSignSum}(b, w, u, v)| = 2$ if and only if
$b(w) \oplus b(w \oplus u) \oplus b(w \oplus v) \oplus b(w \oplus u \oplus v) = 1$. -/
theorem abs_planeSignSum_eq_two_iff {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2)
    (w u v : Fin n → ZMod 2) :
    |planeSignSum b w u v| = 2 ↔ b w + b (w + u) + b (w + v) + b (w + u + v) = 1 :=
  abs_zmod2SignInt_four_eq_two_iff (b w) (b (w + u)) (b (w + v)) (b (w + u + v))

/-- Relation between `zmod2Sign` of the $4$-point XOR sum and `|planeSignSum b w u v| = 2`. -/
theorem zmod2Sign_plane_sum_eq_ite {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2)
    (w u v : Fin n → ZMod 2) :
    zmod2Sign (b w + b (w + u) + b (w + v) + b (w + u + v)) =
      if |planeSignSum b w u v| = 2 then -1 else 1 :=
  zmod2Sign_four_eq_ite (b w) (b (w + u)) (b (w + v)) (b (w + u + v))

/-- Degenerate plane sum at $v = 0$: `|planeSignSum b w u 0| ≠ 2`. -/
theorem abs_planeSignSum_zero_right_ne_two {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2)
    (w u : Fin n → ZMod 2) :
    |planeSignSum b w u 0| ≠ 2 := by
  rw [Ne, abs_planeSignSum_eq_two_iff, add_zero, add_zero]
  have hcomm : b w + b (w + u) + b w + b (w + u) = (b w + b w) + (b (w + u) + b (w + u)) := by abel
  rw [hcomm, zmod2_add_self', zmod2_add_self', add_zero]; decide

/-- Degenerate plane sum at $v = u$: `|planeSignSum b w u u| ≠ 2`. -/
theorem abs_planeSignSum_self_right_ne_two {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2)
    (w u : Fin n → ZMod 2) :
    |planeSignSum b w u u| ≠ 2 := by
  rw [Ne, abs_planeSignSum_eq_two_iff]
  have huu : w + u + u = w := by
    ext i; rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self', add_zero]
  have hcomm : b w + b (w + u) + b (w + u) + b w = (b w + b w) + (b (w + u) + b (w + u)) := by abel
  rw [huu, hcomm, zmod2_add_self', zmod2_add_self', add_zero]; decide

/-- For any bent function $b$, base point $w \in \mathbb{F}_2^n$, and nonzero shift $u \neq 0$, the
sum of $(-1)^{b(w) \oplus b(w \oplus u) \oplus b(w \oplus v) \oplus b(w \oplus u \oplus v)}$ over
all $v \in \mathbb{F}_2^n$ vanishes. -/
theorem sum_zmod2Sign_plane_of_isBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (w : Fin n → ZMod 2) {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (∑ v : Fin n → ZMod 2, zmod2Sign (b w + b (w + u) + b (w + v) + b (w + u + v))) = 0 := by
  have hfactor : ∀ v : Fin n → ZMod 2,
      zmod2Sign (b w + b (w + u) + b (w + v) + b (w + u + v)) =
        zmod2Sign (b w + b (w + u)) * zmod2Sign (b (w + v) + b ((w + v) + u)) := fun v ↦ by
    rw [show w + u + v = (w + v) + u by abel, add_assoc (b w + b (w + u)), zmod2Sign_add]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hbij : (∑ v : Fin n → ZMod 2, zmod2Sign (b (w + v) + b ((w + v) + u))) =
      ∑ x : Fin n → ZMod 2, zmod2Sign (b x + b (x + u)) :=
    Equiv.sum_comp (Equiv.addLeft w) (fun x ↦ zmod2Sign (b x + b (x + u)))
  rw [hbij, sum_zmod2Sign_add_of_isBent hb u]; simp [hu]

/-- For any bent function $b : \mathbb{F}_2^n \to \mathbb{F}_2$, base point $w \in \mathbb{F}_2^n$,
and nonzero vector $u \neq 0$, the number of vectors $v \in \mathbb{F}_2^n$ with
$|\mathrm{planeSignSum}(b, w, u, v)| = 2$ is $2^{n-1}$. -/
theorem card_filter_univ_abs_planeSignSum_eq_two {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (w : Fin n → ZMod 2) {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ |planeSignSum b w u v| = 2).card =
      2 ^ (n - 1) := by
  have hn1 : 1 ≤ n := by
    by_contra h0; have hzero : n = 0 := by omega
    subst hzero; exact hu (Subsingleton.elim u 0)
  have hsum := sum_zmod2Sign_plane_of_isBent hb w hu
  simp_rw [zmod2Sign_plane_sum_eq_ite] at hsum
  let A := Finset.univ.filter fun v : Fin n → ZMod 2 ↦ |planeSignSum b w u v| = 2
  let B := Finset.univ.filter fun v : Fin n → ZMod 2 ↦ ¬(|planeSignSum b w u v| = 2)
  have hpart : A.card + B.card = 2 ^ n := by
    have hcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← hcard]; exact Finset.card_filter_add_card_filter_not _
  have hsum_split : (∑ v : Fin n → ZMod 2,
      if |planeSignSum b w u v| = 2 then (-1 : ℝ) else 1) = (B.card : ℝ) - (A.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin n → ZMod 2 ↦ |planeSignSum b w u v| = 2)]
    have hA : (∑ v ∈ A, if |planeSignSum b w u v| = 2 then (-1 : ℝ) else 1) = -(A.card : ℝ) := by
      have hA_eq : ∀ v ∈ A, (if |planeSignSum b w u v| = 2 then (-1 : ℝ) else 1) = -1 := by
        intro v hv; have hv' := (Finset.mem_filter.mp hv).2; simp [hv']
      rw [Finset.sum_congr rfl hA_eq, Finset.sum_const, nsmul_eq_mul]; ring
    have hB : (∑ v ∈ B, if |planeSignSum b w u v| = 2 then (-1 : ℝ) else 1) = (B.card : ℝ) := by
      have hB_eq : ∀ v ∈ B, (if |planeSignSum b w u v| = 2 then (-1 : ℝ) else 1) = 1 := by
        intro v hv; have hv' := (Finset.mem_filter.mp hv).2; simp [hv']
      rw [Finset.sum_congr rfl hB_eq, Finset.sum_const, nsmul_eq_mul]; ring
    change (∑ v ∈ A, _) + (∑ v ∈ B, _) = _; linarith
  rw [hsum_split] at hsum
  have hAB : A.card = B.card := by exact_mod_cast (by linarith : (A.card : ℝ) = (B.card : ℝ))
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  change A.card = 2 ^ (n - 1); omega

/-- For any bent function $b : \mathbb{F}_2^n \to \mathbb{F}_2$, base point $w \in \mathbb{F}_2^n$,
and nonzero vector $u \neq 0$, exactly $2^{n-1}$ vectors $v \in \mathbb{F}_2^n \setminus \{0, u\}$
satisfy $|\mathrm{planeSignSum}(b, w, u, v)| = 2$ (Section 3, lines 229–231). -/
theorem card_filter_abs_planeSignSum_eq_two {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (w : Fin n → ZMod 2) {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
      v ≠ 0 ∧ v ≠ u ∧ |planeSignSum b w u v| = 2).card = 2 ^ (n - 1) := by
  have heq : (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
      v ≠ 0 ∧ v ≠ u ∧ |planeSignSum b w u v| = 2) =
      (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ |planeSignSum b w u v| = 2) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
    · intro hv0; rw [hv0] at h; exact abs_planeSignSum_zero_right_ne_two b w u h
    · intro hvu; rw [hvu] at h; exact abs_planeSignSum_self_right_ne_two b w u h
  rw [heq, card_filter_univ_abs_planeSignSum_eq_two hb w hu]

/-- The total number of ordered linearly independent pairs $(u, v) \in \mathbb{F}_2^n \times
\mathbb{F}_2^n$ ($u \neq 0$, $v \neq 0$, $v \neq u$) is $(2^n - 1)(2^n - 2)$. -/
theorem card_linearIndependentPairs (n : ℕ) :
    (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1).card = (2 ^ n - 1) * (2 ^ n - 2) := by
  have hcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hcard_ne0 : (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ u ≠ 0).card = 2 ^ n - 1 := by
    have h1 : (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ u ≠ 0) = Finset.univ.erase 0 := by
      ext u; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), hcard]
  have hfiber : ∀ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0),
      (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ u).card = 2 ^ n - 2 := by
    intro u hu; rw [Finset.mem_filter] at hu
    have h2 : (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ u) =
        (Finset.univ.erase 0).erase u := by ext v; simp [and_comm]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu.2, Finset.mem_univ u⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), hcard]; omega
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  have hinner : (∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
      if u ≠ 0 ∧ v ≠ 0 ∧ v ≠ u then 1 else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0),
          (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ≠ 0 ∧ v ≠ u).card := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hu
    · rw [Finset.card_filter]; exact Finset.sum_congr rfl fun v _ ↦ by simp [hu]
    · exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
  rw [hinner, Finset.sum_congr rfl hfiber, Finset.sum_const, hcard_ne0, smul_eq_mul]

/-- Across all $(2^n - 1)(2^n - 2)$ ordered linearly independent pairs $(u, v)$ in $\mathbb{F}_2^n$,
the number of pairs satisfying $|\mathrm{planeSignSum}(b, w, u, v)| = 2$ for a bent function $b$ is
exactly $(2^n - 1) 2^{n-1}$ (Section 3, lines 229–231). -/
theorem card_filter_pairs_abs_planeSignSum_eq_two {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (w : Fin n → ZMod 2) :
    (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧ |planeSignSum b w p.1 p.2| = 2).card =
        (2 ^ n - 1) * 2 ^ (n - 1) := by
  have hcard : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hcard_ne0 : (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ u ≠ 0).card = 2 ^ n - 1 := by
    have h1 : (Finset.univ.filter fun u : Fin n → ZMod 2 ↦ u ≠ 0) = Finset.univ.erase 0 := by
      ext u; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), hcard]
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  have hinner : (∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
      if u ≠ 0 ∧ v ≠ 0 ∧ v ≠ u ∧ |planeSignSum b w u v| = 2 then 1 else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0),
          (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
            v ≠ 0 ∧ v ≠ u ∧ |planeSignSum b w u v| = 2).card := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hu
    · rw [Finset.card_filter]; exact Finset.sum_congr rfl fun v _ ↦ by simp [hu]
    · exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
  have hfiber : ∀ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 2 ↦ u ≠ 0),
      (Finset.univ.filter fun v : Fin n → ZMod 2 ↦
        v ≠ 0 ∧ v ≠ u ∧ |planeSignSum b w u v| = 2).card = 2 ^ (n - 1) :=
    fun u hu ↦ card_filter_abs_planeSignSum_eq_two hb w (Finset.mem_filter.mp hu).2
  rw [hinner, Finset.sum_congr rfl hfiber, Finset.sum_const, hcard_ne0, smul_eq_mul]

private def facePerpEquiv {n : ℕ} (hn : 2 ≤ n) :
    (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun p := embedFace n p.1 + perpEmbed n p.2
  invFun x := (projFace n x, projPerp n x)
  left_inv p := by
    ext i
    · change (projFace n (embedFace n p.1 + perpEmbed n p.2)) i = p.1 i
      rw [projFace_add, projFace_embedFace, projFace_perpEmbed, add_zero]
    · change (projPerp n (embedFace n p.1 + perpEmbed n p.2)) i = p.2 i
      rw [projPerp_add, projPerp_embedFace, projPerp_perpEmbed hn, zero_add]
  right_inv x := embedFace_projFace_add_perpEmbed_projPerp hn x

/-- Second-moment identity for the coset sign sums of a bent function across the $2^{n-2}$ cosets of
$\Gamma_{n-2}^\perp$: for $n \ge 2$ and any bent function $b : \mathbb{F}_2^n \to \mathbb{F}_2$,
$\sum_{z \in \mathbb{F}_2^{n-2}} \mathrm{cosetSignSum}_n(b, \mathrm{embedFace}_n(z))^2 =
4 \cdot 2^{n-2}$. -/
theorem sum_cosetSignSum_sq_of_isBent {n : ℕ} (hn : 2 ≤ n)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) :
    (∑ z : Fin (n - 2) → ZMod 2, (cosetSignSum n b (embedFace n z)) ^ 2) = 4 * 2 ^ (n - 2) := by
  suffices hreal :
      (((∑ z : Fin (n - 2) → ZMod 2, (cosetSignSum n b (embedFace n z)) ^ 2 : ℤ) : ℝ)) =
        ((4 * 2 ^ (n - 2) : ℤ) : ℝ) by exact_mod_cast hreal
  push_cast
  have hterm : ∀ z : Fin (n - 2) → ZMod 2, ((cosetSignSum n b (embedFace n z) : ℝ)) ^ 2 =
      ∑ v : Fin 2 → ZMod 2, ∑ w : Fin 2 → ZMod 2,
        zmod2Sign (b (embedFace n z + perpEmbed n v) +
          b (embedFace n z + perpEmbed n v + perpEmbed n w)) := fun z ↦ by
    rw [sq, cosetSignSum_def, fourSignSum_def, Int.cast_sum]
    simp_rw [cast_zmod2SignInt, cosetRestrict_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft v)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change zmod2Sign (b (embedFace n z + perpEmbed n v)) *
        zmod2Sign (b (embedFace n z + perpEmbed n (v + w))) =
      zmod2Sign (b (embedFace n z + perpEmbed n v) +
        b (embedFace n z + perpEmbed n v + perpEmbed n w))
    rw [perpEmbed_add, ← add_assoc, ← zmod2Sign_add]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have houter : (∑ v : Fin 2 → ZMod 2, ∑ z : Fin (n - 2) → ZMod 2, ∑ w : Fin 2 → ZMod 2,
      zmod2Sign (b (embedFace n z + perpEmbed n v) +
        b (embedFace n z + perpEmbed n v + perpEmbed n w))) =
      ∑ w : Fin 2 → ZMod 2, (∑ p : (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2),
        zmod2Sign (b (facePerpEquiv hn p) + b (facePerpEquiv hn p + perpEmbed n w))) := by
    calc
      (∑ v : Fin 2 → ZMod 2, ∑ z : Fin (n - 2) → ZMod 2, ∑ w : Fin 2 → ZMod 2,
          zmod2Sign (b (embedFace n z + perpEmbed n v) +
            b (embedFace n z + perpEmbed n v + perpEmbed n w)))
        = ∑ v : Fin 2 → ZMod 2, ∑ w : Fin 2 → ZMod 2, ∑ z : Fin (n - 2) → ZMod 2,
            zmod2Sign (b (embedFace n z + perpEmbed n v) +
              b (embedFace n z + perpEmbed n v + perpEmbed n w)) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      _ = ∑ w : Fin 2 → ZMod 2, ∑ v : Fin 2 → ZMod 2, ∑ z : Fin (n - 2) → ZMod 2,
            zmod2Sign (b (embedFace n z + perpEmbed n v) +
              b (embedFace n z + perpEmbed n v + perpEmbed n w)) := Finset.sum_comm
      _ = ∑ w : Fin 2 → ZMod 2, (∑ p : (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2),
            zmod2Sign (b (facePerpEquiv hn p) + b (facePerpEquiv hn p + perpEmbed n w))) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Fintype.sum_prod_type_right]; rfl
  have dinner : ∀ w : Fin 2 → ZMod 2,
      (∑ p : (Fin (n - 2) → ZMod 2) × (Fin 2 → ZMod 2),
        zmod2Sign (b (facePerpEquiv hn p) + b (facePerpEquiv hn p + perpEmbed n w))) =
      if w = 0 then (2 : ℝ) ^ n else 0 := fun w ↦ by
    rw [Equiv.sum_comp (facePerpEquiv hn) (fun x ↦ zmod2Sign (b x + b (x + perpEmbed n w))),
      sum_zmod2Sign_add_of_isBent hb (perpEmbed n w)]
    have hinj : perpEmbed n w = 0 ↔ w = 0 := by
      rw [← perpEmbed_zero n]; exact (perpEmbed_injective hn).eq_iff
    simp [hinj]
  rw [houter]; simp_rw [dinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
  ring

end Papers.arxiv_2107_14583
