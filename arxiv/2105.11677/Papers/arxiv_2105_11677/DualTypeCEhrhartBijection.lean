module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Yumi Yamada, "The
   distribution of roots of Ehrhart polynomials for the dual of root polytopes of type C",
   arXiv:2105.11677v3, https://arxiv.org/abs/2105.11677, DOI:
   https://doi.org/10.1007/s00373-023-02679-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11677.TypeARootPolytope
public import Papers.arxiv_2105_11677.TypeCRootPolytope

/-!
# Boundary Bijection for the Dual Type C Root Polytope

This module formalizes the explicit bijection between the dilated boundary lattice points of the
dual type C root polytope $C_d^*$ and the disjoint union of one copy of $k \partial A_{d - 1}^*
\cap \mathbb{Z}^{d - 1}$ with two copies of $(k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1}$ in
Akihiro Higashitani and Yumi Yamada, *The distribution of roots of Ehrhart polynomials for the
dual of root polytopes of type C* (`arXiv:2105.11677v3`), verified under standard Lean axioms in
`namespace Papers.arxiv_2105_11677`.

## Main declarations

- `dropLast`, `snocLast` (+ `_def`, `_apply`, `dropLast_snocLast`, `snocLast_dropLast`):
  truncation $(\alpha_1, \dots, \alpha_d) \mapsto (\alpha_1, \dots, \alpha_{d - 1})$ and inverse
  extension $(\alpha_1, \dots, \alpha_{d - 1}), \alpha_d \mapsto (\alpha_1, \dots, \alpha_d)$ for
  $d \ge 1$.
- `coordPrefixSum`, `maxPrefixSum`, `minPrefixSum`: prefix sums of a lattice vector in
  $\mathbb{Z}^m$ and their extremal values over $\mathrm{Fin}(m + 1)$.
- `alphaDBoundary`, `alphaDInterior1`, `alphaDInterior2` (+ `_def`,
  `alphaDBoundary_eq_of_sum_Icc_eq`, `alphaDBoundary_eq_of_sum_Icc_eq_neg`,
  `alphaDInterior1_eq_ite`, `alphaDInterior2_eq_ite`, `alphaDInterior2_lt_alphaDInterior1`):
  the last-coordinate lift formulas on $k \partial A_{d - 1}^*$ and on the two copies of
  $(k - 1) A_{d - 1}^*$, together with their equivalence to the piecewise interval-sum and
  suffix-extremum formulas.
- `backwardMap`, `forwardMap`, `forwardMap_backwardMap`, `backwardMap_forwardMap`,
  `frontierTypeCDualEquiv` (+ `_def`, `_apply`, `_symm_apply`): the maps
  $g : \mathcal{B} \to \mathcal{A}$ and $f : \mathcal{A} \to \mathcal{B}$, their round-trip
  identities $f \circ g = \mathrm{id}$ and $g \circ f = \mathrm{id}$, and the resulting
  equivalence `Equiv`.
- `frontierEhrCount_typeCDualRootPolytope_eq_add`, `frontierEhrCount_typeCDualRootPolytope`:
  the boundary lattice-point identities
  $|k \partial C_d^* \cap \mathbb{Z}^d| = |k \partial A_{d - 1}^* \cap \mathbb{Z}^{d - 1}| +
  2 |(k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1}| = (k + 1)^d - (k - 1)^d$ for $d \ge 1, k \ge 1$.

## Source correspondence

`main.tex` (`arXiv:2105.11677v3`, Section 2, `lines 195–675`):
- Section 2.1 (`lines 212–275`, Eq. (3), Remark 2.1): reduction to the boundary cardinality
  identity `frontierEhrCount_typeCDualRootPolytope_eq_add` and evaluation
  `frontierEhrCount_typeCDualRootPolytope`.
- Section 2.2 (`lines 280–297`): coordinate truncation `dropLast` / `forwardMap` and coordinate
  lift `snocLast` / `backwardMap`.
- Section 2.3 (`lines 357–581`, Eqs. (4)–(12)): construction and well-definedness of
  `alphaDBoundary` (`lines 374–422`, `alphaDBoundary_eq_of_sum_Icc_eq`,
  `alphaDBoundary_eq_of_sum_Icc_eq_neg`), `alphaDInterior1` and `alphaDInterior2`
  (`lines 517–528`, Eq. (10), `alphaDInterior1_eq_ite`, `alphaDInterior2_eq_ite`), distinctness
  `alphaDInterior2_lt_alphaDInterior1` (`lines 531–537`), boundary membership of $g$, and
  `forwardMap_backwardMap` ($f \circ g = \mathrm{id}_{\mathcal{B}}$).
- Section 2.4 (`lines 590–675`, Eq. (13)): `backwardMap_forwardMap`
  ($g \circ f = \mathrm{id}_{\mathcal{A}}$).
-/

@[expose] public section

namespace Papers.arxiv_2105_11677

open LatticePolytope
open scoped Pointwise

/-! ### Coordinate truncation and last-coordinate extension -/

section DropSnoc

/-- Truncation of an integer vector $z \in \mathbb{Z}^d$ ($d \ge 1$) to its first $d - 1$
coordinates $(z_0, \dots, z_{d - 2}) \in \mathbb{Z}^{d - 1}$. -/
def dropLast {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ) : Fin (d - 1) → ℤ :=
  fun i ↦ z ⟨i.val, by omega⟩

/-- Definitional unfolding of `dropLast`. -/
theorem dropLast_def {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ) :
    dropLast hd z = fun i ↦ z ⟨i.val, by omega⟩ := rfl

/-- Coordinate evaluation of `dropLast`. -/
@[simp, grind =] theorem dropLast_apply {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ)
    (i : Fin (d - 1)) :
    dropLast hd z i = z ⟨i.val, by omega⟩ := rfl

/-- Extension of an integer vector $w \in \mathbb{Z}^{d - 1}$ by appending $a \in \mathbb{Z}$
as the last coordinate at index $d - 1$. -/
def snocLast {d : ℕ} (w : Fin (d - 1) → ℤ) (a : ℤ) : Fin d → ℤ :=
  fun l ↦ if h : l.val < d - 1 then w ⟨l.val, h⟩ else a

/-- Definitional unfolding of `snocLast`. -/
theorem snocLast_def {d : ℕ} (w : Fin (d - 1) → ℤ) (a : ℤ) :
    snocLast w a = fun l ↦ if h : l.val < d - 1 then w ⟨l.val, h⟩ else a := rfl

/-- Coordinate evaluation of `snocLast`. -/
@[simp, grind =] theorem snocLast_apply {d : ℕ} (w : Fin (d - 1) → ℤ) (a : ℤ) (l : Fin d) :
    snocLast w a l = if h : l.val < d - 1 then w ⟨l.val, h⟩ else a := rfl

/-- Truncating `snocLast w a` recovers `w`. -/
@[simp] theorem dropLast_snocLast {d : ℕ} (hd : 1 ≤ d) (w : Fin (d - 1) → ℤ) (a : ℤ) :
    dropLast hd (snocLast w a) = w := by
  ext i
  simp [i.isLt]

/-- Extending `dropLast hd z` by the last coordinate `z ⟨d - 1, _⟩` recovers `z`. -/
@[simp] theorem snocLast_dropLast {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ) :
    snocLast (dropLast hd z) (z ⟨d - 1, by omega⟩) = z := by
  ext l
  simp only [snocLast_apply, dropLast_apply]
  split_ifs with h
  · rfl
  · exact congrArg z (Fin.ext (by simp; omega))

end DropSnoc

/-! ### Prefix sums and last-coordinate lift formulas -/

section PrefixSumsAndAlphaD

/-- Prefix sum $P_r(w) = \sum_{l < r} w_l$ of an integer vector $w \in \mathbb{Z}^m$ at
$r \in \mathrm{Fin}(m + 1)$. -/
def coordPrefixSum {m : ℕ} (w : Fin m → ℤ) (r : Fin (m + 1)) : ℤ :=
  ∑ l : Fin m, if l.val < r.val then w l else 0

/-- Definitional unfolding of `coordPrefixSum`. -/
theorem coordPrefixSum_def {m : ℕ} (w : Fin m → ℤ) :
    coordPrefixSum w = fun r ↦ ∑ l : Fin m, if l.val < r.val then w l else 0 := rfl

/-- Evaluation of `coordPrefixSum` at index `r`. -/
@[simp, grind =] theorem coordPrefixSum_apply {m : ℕ} (w : Fin m → ℤ) (r : Fin (m + 1)) :
    coordPrefixSum w r = ∑ l : Fin m, if l.val < r.val then w l else 0 := rfl

/-- Maximum prefix sum $M(w) = \max_{r \in \mathrm{Fin}(m + 1)} P_r(w)$ of
$w \in \mathbb{Z}^m$. -/
def maxPrefixSum {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (coordPrefixSum w)

/-- Definitional unfolding of `maxPrefixSum`. -/
theorem maxPrefixSum_def {m : ℕ} (w : Fin m → ℤ) :
    maxPrefixSum w = Finset.univ.sup' Finset.univ_nonempty (coordPrefixSum w) := rfl

/-- Minimum prefix sum $\mu(w) = \min_{r \in \mathrm{Fin}(m + 1)} P_r(w)$ of $w \in
\mathbb{Z}^m$. -/
def minPrefixSum {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (coordPrefixSum w)

/-- Definitional unfolding of `minPrefixSum`. -/
theorem minPrefixSum_def {m : ℕ} (w : Fin m → ℤ) :
    minPrefixSum w = Finset.univ.inf' Finset.univ_nonempty (coordPrefixSum w) := rfl

private lemma coordPrefixSum_sub_eq_sum_Icc {m : ℕ} (w : Fin m → ℤ) {i j : Fin m}
    (hij : i ≤ j) :
    coordPrefixSum w j.succ - coordPrefixSum w i.castSucc = ∑ l ∈ Finset.Icc i j, w l := by
  have hij' : i.val ≤ j.val := hij
  have hterm : ∀ l : Fin m,
      (if l.val < j.succ.val then w l else 0) - (if l.val < i.castSucc.val then w l else 0) =
        if i ≤ l ∧ l ≤ j then w l else 0 := fun l ↦ by
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.le_def]; split_ifs <;> omega
  rw [coordPrefixSum_apply, coordPrefixSum_apply, ← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext l; simp [Finset.mem_Icc]) fun _ _ ↦ rfl

private lemma coordPrefixSum_sub_of_lt {m : ℕ} (w : Fin m → ℤ) {a b : Fin (m + 1)}
    (hab : a < b) :
    ∃ i j : Fin m, i ≤ j ∧ i.castSucc = a ∧ j.succ = b ∧
      coordPrefixSum w b - coordPrefixSum w a = ∑ l ∈ Finset.Icc i j, w l := by
  have hlt : a.val < b.val := hab
  have hb : b.val ≤ m := Nat.le_of_lt_succ b.isLt
  have hij : (⟨a.val, by omega⟩ : Fin m) ≤ ⟨b.val - 1, by omega⟩ :=
    Fin.le_def.mpr (by dsimp; omega)
  refine ⟨⟨a.val, by omega⟩, ⟨b.val - 1, by omega⟩, hij, Fin.ext rfl,
    Fin.ext (by simp; omega), ?_⟩
  simpa [show (⟨b.val - 1, by omega⟩ : Fin m).succ = b from Fin.ext (by simp; omega),
    show (⟨a.val, by omega⟩ : Fin m).castSucc = a from Fin.ext rfl] using
    coordPrefixSum_sub_eq_sum_Icc w hij

private lemma coordPrefixSum_last_sub_succ {m : ℕ} (w : Fin m → ℤ) (j : Fin m) :
    coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - coordPrefixSum w j.succ =
      ∑ l ∈ Finset.Ioi j, w l := by
  have hterm : ∀ l : Fin m,
      (if l.val < m then w l else 0) - (if l.val < j.succ.val then w l else 0) =
        if j < l then w l else 0 := fun l ↦ by
    have := l.isLt; simp only [Fin.val_succ, Fin.lt_def]; split_ifs <;> omega
  rw [coordPrefixSum_apply, coordPrefixSum_apply, ← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext l; simp [Finset.mem_Ioi]) fun _ _ ↦ rfl

private lemma coordPrefixSum_last_sub_castSucc {m : ℕ} (w : Fin m → ℤ) (i : Fin m) :
    coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - coordPrefixSum w i.castSucc =
      ∑ l ∈ Finset.Ici i, w l := by
  have hterm : ∀ l : Fin m,
      (if l.val < m then w l else 0) - (if l.val < i.castSucc.val then w l else 0) =
        if i ≤ l then w l else 0 := fun l ↦ by
    have := l.isLt; simp only [Fin.val_castSucc, Fin.le_def]; split_ifs <;> omega
  rw [coordPrefixSum_apply, coordPrefixSum_apply, ← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext l; simp [Finset.mem_Ici]) fun _ _ ↦ rfl

private lemma minPrefixSum_le {m : ℕ} (w : Fin m → ℤ) (r : Fin (m + 1)) :
    minPrefixSum w ≤ coordPrefixSum w r := Finset.inf'_le (coordPrefixSum w) (Finset.mem_univ r)

private lemma le_maxPrefixSum {m : ℕ} (w : Fin m → ℤ) (r : Fin (m + 1)) :
    coordPrefixSum w r ≤ maxPrefixSum w := Finset.le_sup' (coordPrefixSum w) (Finset.mem_univ r)

private lemma exists_coordPrefixSum_eq_minPrefixSum {m : ℕ} (w : Fin m → ℤ) :
    ∃ r : Fin (m + 1), coordPrefixSum w r = minPrefixSum w :=
  let ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (coordPrefixSum w)
  ⟨r, hr.symm⟩

private lemma exists_coordPrefixSum_eq_maxPrefixSum {m : ℕ} (w : Fin m → ℤ) :
    ∃ r : Fin (m + 1), coordPrefixSum w r = maxPrefixSum w :=
  let ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (coordPrefixSum w)
  ⟨r, hr.symm⟩

private lemma sum_Icc_abs_le_iff_max_sub_min_le {m : ℕ} {w : Fin m → ℤ} {c : ℤ} (hc : 0 ≤ c) :
    (∀ i j : Fin m, i ≤ j → |∑ l ∈ Finset.Icc i j, w l| ≤ c) ↔
      maxPrefixSum w - minPrefixSum w ≤ c := by
  refine ⟨fun hw ↦ ?_, fun hbound i j hij ↦ ?_⟩
  · obtain ⟨rmax, hmax⟩ := exists_coordPrefixSum_eq_maxPrefixSum w
    obtain ⟨rmin, hmin⟩ := exists_coordPrefixSum_eq_minPrefixSum w
    rw [← hmax, ← hmin]
    rcases lt_trichotomy rmin rmax with hlt | rfl | hgt
    · obtain ⟨i, j, hij, -, -, hsub⟩ := coordPrefixSum_sub_of_lt w hlt
      exact hsub ▸ (abs_le.mp (hw i j hij)).2
    · omega
    · obtain ⟨i, j, hij, -, -, hsub⟩ := coordPrefixSum_sub_of_lt w hgt
      have hlow := (abs_le.mp (hw i j hij)).1; omega
  · rw [← coordPrefixSum_sub_eq_sum_Icc w hij]
    have := minPrefixSum_le w j.succ; have := le_maxPrefixSum w j.succ
    have := minPrefixSum_le w i.castSucc; have := le_maxPrefixSum w i.castSucc
    exact abs_le.mpr ⟨by omega, by omega⟩

private lemma mem_latticeSet_typeADualRootPolytope_iff_prefix {m q : ℕ} {w : Fin m → ℤ} :
    w ∈ latticeSet (WithLp.ofLp '' typeADualRootPolytope m) q ↔
      maxPrefixSum w - minPrefixSum w ≤ (q : ℤ) := by
  rw [mem_latticeSet_image_ofLp_iff, intToEuclidean_mem_smul_typeADualRootPolytope_iff,
    sum_Icc_abs_le_iff_max_sub_min_le (Nat.cast_nonneg q)]

private lemma mem_frontierLatticeSet_typeADualRootPolytope_iff_prefix {m k : ℕ} (hk : 1 ≤ k)
    {w : Fin m → ℤ} :
    w ∈ frontierLatticeSet (typeADualRootPolytope m) k ↔
      maxPrefixSum w - minPrefixSum w = (k : ℤ) := by
  rw [mem_frontierLatticeSet_typeADualRootPolytope_iff hk,
    sum_Icc_abs_le_iff_max_sub_min_le (Nat.cast_nonneg k)]
  refine ⟨fun ⟨hle, i, j, hij, heq⟩ ↦ ?_, fun heq ↦ ⟨heq.le, ?_⟩⟩
  · rw [← coordPrefixSum_sub_eq_sum_Icc w hij] at heq
    have := minPrefixSum_le w j.succ; have := le_maxPrefixSum w j.succ
    have := minPrefixSum_le w i.castSucc; have := le_maxPrefixSum w i.castSucc
    rcases (abs_eq (Nat.cast_nonneg k)).mp heq with _ | _ <;> omega
  · obtain ⟨rmax, hmax⟩ := exists_coordPrefixSum_eq_maxPrefixSum w
    obtain ⟨rmin, hmin⟩ := exists_coordPrefixSum_eq_minPrefixSum w
    rcases lt_or_gt_of_ne (show rmax ≠ rmin from fun h ↦ by rw [h] at hmax; omega) with hlt | hgt
    · obtain ⟨i, j, hij, -, -, hsub⟩ := coordPrefixSum_sub_of_lt w hlt
      exact ⟨i, j, hij, by rw [← hsub, hmin, hmax, ← neg_sub, heq, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)]⟩
    · obtain ⟨i, j, hij, -, -, hsub⟩ := coordPrefixSum_sub_of_lt w hgt
      exact ⟨i, j, hij, by rw [← hsub, hmax, hmin, heq, abs_of_nonneg (Nat.cast_nonneg k)]⟩

/-- Last coordinate $\alpha_d$ assigned by the boundary lift $g$ to a boundary point
$w \in k \partial A_m^* \cap \mathbb{Z}^m$. -/
def alphaDBoundary {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  maxPrefixSum w + minPrefixSum w - 2 * coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩

/-- Definitional unfolding of `alphaDBoundary`. -/
theorem alphaDBoundary_def {m : ℕ} (w : Fin m → ℤ) :
    alphaDBoundary w =
      maxPrefixSum w + minPrefixSum w - 2 * coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ := rfl

/-- When $w \in k A_m^* \cap \mathbb{Z}^m$ attains $\sum_{l = i_0}^{j_0} w_l = k$ for some
$i_0 \le j_0$, `alphaDBoundary w` equals $-k - 2 \sum_{l > j_0} w_l$, independent of the choice
of $(i_0, j_0)$. -/
theorem alphaDBoundary_eq_of_sum_Icc_eq {m k : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i j : Fin m, i ≤ j → |∑ l ∈ Finset.Icc i j, w l| ≤ (k : ℤ))
    {i₀ j₀ : Fin m} (hij : i₀ ≤ j₀) (hsum : ∑ l ∈ Finset.Icc i₀ j₀, w l = (k : ℤ)) :
    alphaDBoundary w = -(k : ℤ) - 2 * ∑ l ∈ Finset.Ioi j₀, w l := by
  have hle : maxPrefixSum w - minPrefixSum w ≤ (k : ℤ) :=
    (sum_Icc_abs_le_iff_max_sub_min_le (Nat.cast_nonneg k)).mp hw
  have hsub := coordPrefixSum_sub_eq_sum_Icc w hij
  have h1 := minPrefixSum_le w i₀.castSucc
  have h2 := le_maxPrefixSum w j₀.succ
  rw [alphaDBoundary_def, ← coordPrefixSum_last_sub_succ w j₀]
  omega

/-- When $w \in k A_m^* \cap \mathbb{Z}^m$ attains $\sum_{l = i_0}^{j_0} w_l = -k$ for some
$i_0 \le j_0$, `alphaDBoundary w` equals $k - 2 \sum_{l > j_0} w_l$, independent of the choice
of $(i_0, j_0)$. -/
theorem alphaDBoundary_eq_of_sum_Icc_eq_neg {m k : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i j : Fin m, i ≤ j → |∑ l ∈ Finset.Icc i j, w l| ≤ (k : ℤ))
    {i₀ j₀ : Fin m} (hij : i₀ ≤ j₀) (hsum : ∑ l ∈ Finset.Icc i₀ j₀, w l = -(k : ℤ)) :
    alphaDBoundary w = (k : ℤ) - 2 * ∑ l ∈ Finset.Ioi j₀, w l := by
  have hle : maxPrefixSum w - minPrefixSum w ≤ (k : ℤ) :=
    (sum_Icc_abs_le_iff_max_sub_min_le (Nat.cast_nonneg k)).mp hw
  have hsub := coordPrefixSum_sub_eq_sum_Icc w hij
  have h1 := minPrefixSum_le w j₀.succ
  have h2 := le_maxPrefixSum w i₀.castSucc
  rw [alphaDBoundary_def, ← coordPrefixSum_last_sub_succ w j₀]
  omega

/-- First last-coordinate lift $\alpha_d^{(1)}$ assigned by $g$ to a point
$w \in (k - 1) A_m^* \cap \mathbb{Z}^m$. -/
def alphaDInterior1 {m : ℕ} (w : Fin m → ℤ) (k : ℕ) : ℤ :=
  (k : ℤ) - 2 * (coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - minPrefixSum w)

/-- Definitional unfolding of `alphaDInterior1`. -/
theorem alphaDInterior1_def {m : ℕ} (w : Fin m → ℤ) (k : ℕ) :
    alphaDInterior1 w k =
      (k : ℤ) - 2 * (coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - minPrefixSum w) := rfl

/-- Second last-coordinate lift $\alpha_d^{(2)}$ assigned by $g$ to a point
$w \in (k - 1) A_m^* \cap \mathbb{Z}^m$. -/
def alphaDInterior2 {m : ℕ} (w : Fin m → ℤ) (k : ℕ) : ℤ :=
  -(k : ℤ) - 2 * (coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - maxPrefixSum w)

/-- Definitional unfolding of `alphaDInterior2`. -/
theorem alphaDInterior2_def {m : ℕ} (w : Fin m → ℤ) (k : ℕ) :
    alphaDInterior2 w k =
      -(k : ℤ) - 2 * (coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - maxPrefixSum w) := rfl

/-- For $m \ge 1$, `alphaDInterior1 w k` agrees with the piecewise formula equal to $k$ when
$p \le 0$ and $k - 2p$ when $0 < p$, where $p = \max_{i} \sum_{l \ge i} w_l$. -/
theorem alphaDInterior1_eq_ite {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℤ) (k : ℕ) :
    let p := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i : Fin m ↦ ∑ l ∈ Finset.Ici i, w l)
    alphaDInterior1 w k = if p ≤ 0 then (k : ℤ) else (k : ℤ) - 2 * p := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let suf : Fin m → ℤ := fun i ↦ ∑ l ∈ Finset.Ici i, w l
  set p : ℤ := Finset.univ.sup' hne suf
  change alphaDInterior1 w k = if p ≤ 0 then (k : ℤ) else (k : ℤ) - 2 * p
  obtain ⟨ip, -, hip⟩ := Finset.exists_mem_eq_sup' hne suf
  obtain ⟨rmin, hrmin⟩ := exists_coordPrefixSum_eq_minPrefixSum w
  have hnonneg := minPrefixSum_le w ⟨m, Nat.lt_succ_self m⟩
  have hp_eq : p = coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - coordPrefixSum w ip.castSucc := by
    dsimp only [p]; rw [hip]; dsimp only [suf]; rw [← coordPrefixSum_last_sub_castSucc]
  have hp_min := minPrefixSum_le w ip.castSucc
  have hupper : coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - minPrefixSum w ≤ p ∨
      coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - minPrefixSum w = 0 := by
    by_cases hr : rmin.val < m
    · have hle_p : suf ⟨rmin.val, hr⟩ ≤ p := Finset.le_sup' suf (Finset.mem_univ _)
      have hsuf : suf ⟨rmin.val, hr⟩ =
          coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - minPrefixSum w := by
        dsimp only [suf]
        rw [← coordPrefixSum_last_sub_castSucc, show (⟨rmin.val, hr⟩ : Fin m).castSucc = rmin
          from Fin.ext rfl, hrmin]
      exact Or.inl (by omega)
    · rw [← hrmin, show rmin = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp; omega)]
      exact Or.inr (sub_self _)
  rw [alphaDInterior1_def]
  split_ifs <;> omega

/-- For $m \ge 1$, `alphaDInterior2 w k` agrees with the piecewise formula equal to $-k - 2q$ when
$q < 0$ and $-k$ when $0 \le q$, where $q = \min_{i} \sum_{l \ge i} w_l$. -/
theorem alphaDInterior2_eq_ite {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℤ) (k : ℕ) :
    let q := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i : Fin m ↦ ∑ l ∈ Finset.Ici i, w l)
    alphaDInterior2 w k = if q < 0 then -(k : ℤ) - 2 * q else -(k : ℤ) := by
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let suf : Fin m → ℤ := fun i ↦ ∑ l ∈ Finset.Ici i, w l
  set q : ℤ := Finset.univ.inf' hne suf
  change alphaDInterior2 w k = if q < 0 then -(k : ℤ) - 2 * q else -(k : ℤ)
  obtain ⟨iq, -, hiq⟩ := Finset.exists_mem_eq_inf' hne suf
  obtain ⟨rmax, hrmax⟩ := exists_coordPrefixSum_eq_maxPrefixSum w
  have hnonpos := le_maxPrefixSum w ⟨m, Nat.lt_succ_self m⟩
  have hq_eq : q = coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - coordPrefixSum w iq.castSucc := by
    dsimp only [q]; rw [hiq]; dsimp only [suf]; rw [← coordPrefixSum_last_sub_castSucc]
  have hq_max := le_maxPrefixSum w iq.castSucc
  have hlower : q ≤ coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - maxPrefixSum w ∨
      coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - maxPrefixSum w = 0 := by
    by_cases hr : rmax.val < m
    · have hq_le : q ≤ suf ⟨rmax.val, hr⟩ := Finset.inf'_le suf (Finset.mem_univ _)
      have hsuf : suf ⟨rmax.val, hr⟩ =
          coordPrefixSum w ⟨m, Nat.lt_succ_self m⟩ - maxPrefixSum w := by
        dsimp only [suf]
        rw [← coordPrefixSum_last_sub_castSucc, show (⟨rmax.val, hr⟩ : Fin m).castSucc = rmax
          from Fin.ext rfl, hrmax]
      exact Or.inl (by omega)
    · rw [← hrmax, show rmax = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp; omega)]
      exact Or.inr (sub_self _)
  rw [alphaDInterior2_def]
  split_ifs <;> omega

/-- For $k \ge 1$ and any $w \in (k - 1) A_m^* \cap \mathbb{Z}^m$, the two lifts satisfy
`alphaDInterior2 w k < alphaDInterior1 w k` and hence never coincide. -/
theorem alphaDInterior2_lt_alphaDInterior1 {m k : ℕ} (hk : 1 ≤ k) {w : Fin m → ℤ}
    (hw : w ∈ latticeSet (WithLp.ofLp '' typeADualRootPolytope m) (k - 1)) :
    alphaDInterior2 w k < alphaDInterior1 w k := by
  have hle := mem_latticeSet_typeADualRootPolytope_iff_prefix.mp hw
  rw [alphaDInterior1_def, alphaDInterior2_def]
  omega

end PrefixSumsAndAlphaD

/-! ### Boundary characterization, forward/backward maps, and equivalence -/

section Bijection

private lemma sum_Ico_eq_coordPrefixSum_sub {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ)
    {i : Fin d} (hi : i.val + 1 < d) :
    ∑ l ∈ Finset.Ico i ⟨d - 1, by omega⟩, z l =
      coordPrefixSum (dropLast hd z) ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ -
        coordPrefixSum (dropLast hd z) ⟨i.val, by omega⟩ := by
  let i₀ : Fin (d - 1) := ⟨i.val, by omega⟩
  have hcast : (⟨i.val, by omega⟩ : Fin (d - 1 + 1)) = i₀.castSucc := Fin.ext rfl
  rw [hcast, coordPrefixSum_last_sub_castSucc]
  refine Finset.sum_bij (fun l hl ↦ (⟨l.val, (Finset.mem_Ico.mp hl).2⟩ : Fin (d - 1)))
    (fun l hl ↦ ?_) (fun l₁ _ l₂ _ h ↦ ?_) (fun l' hl' ↦ ?_) (fun l _ ↦ rfl)
  · simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hl
    simp only [Finset.mem_Ici, Fin.le_def, i₀]
    exact hl.1
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp only [Finset.mem_Ici, Fin.le_def, i₀] at hl'
    refine ⟨⟨l'.val, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def]
    exact ⟨hl', l'.isLt⟩

private lemma mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha {d k : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) {z : Fin d → ℤ} :
    z ∈ frontierLatticeSet (typeCDualRootPolytope d) k ↔
      maxPrefixSum (dropLast hd z) - minPrefixSum (dropLast hd z) ≤ (k : ℤ) ∧
        (z ⟨d - 1, by omega⟩ = alphaDInterior1 (dropLast hd z) k ∨
          z ⟨d - 1, by omega⟩ = alphaDInterior2 (dropLast hd z) k) := by
  have hred : z ∈ frontierLatticeSet (typeCDualRootPolytope d) k ↔
      (∀ r : Fin (d - 1 + 1),
        |2 * (coordPrefixSum (dropLast hd z) ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ -
            coordPrefixSum (dropLast hd z) r) + z ⟨d - 1, by omega⟩| ≤ (k : ℤ)) ∧
      (∃ r : Fin (d - 1 + 1),
        |2 * (coordPrefixSum (dropLast hd z) ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ -
            coordPrefixSum (dropLast hd z) r) + z ⟨d - 1, by omega⟩| = (k : ℤ)) := by
    rw [mem_frontierLatticeSet_typeCDualRootPolytope_iff_reduced hd hk]
    have hterm : ∀ r : Fin (d - 1 + 1), r.val < d - 1 →
        2 * (coordPrefixSum (dropLast hd z) ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ -
            coordPrefixSum (dropLast hd z) r) + z ⟨d - 1, by omega⟩ =
          2 * (∑ l ∈ Finset.Ico ⟨r.val, by omega⟩ ⟨d - 1, by omega⟩, z l) +
            z ⟨d - 1, by omega⟩ := fun r hr ↦ by
      rw [sum_Ico_eq_coordPrefixSum_sub hd z (i := ⟨r.val, by omega⟩) (by simp; omega)]
    constructor
    · rintro ⟨⟨ha_le, hi_le⟩, heq_or⟩
      refine ⟨fun r ↦ ?_, ?_⟩
      · by_cases hr : r.val < d - 1
        · rw [hterm r hr]
          exact hi_le ⟨r.val, by omega⟩ (by simp; omega)
        · rw [show r = ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ from Fin.ext (by simp; omega),
            sub_self, mul_zero, zero_add]
          exact ha_le
      · rcases heq_or with ha_eq | ⟨i, hi, hi_eq⟩
        · exact ⟨⟨d - 1, Nat.lt_succ_self (d - 1)⟩, by simpa using ha_eq⟩
        · exact ⟨⟨i.val, by omega⟩, by rwa [← sum_Ico_eq_coordPrefixSum_sub hd z hi]⟩
    · rintro ⟨hall, r, hr_eq⟩
      refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_⟩
      · have hlast := hall ⟨d - 1, Nat.lt_succ_self (d - 1)⟩
        rwa [sub_self, mul_zero, zero_add] at hlast
      · rw [sum_Ico_eq_coordPrefixSum_sub hd z hi]
        exact hall ⟨i.val, by omega⟩
      · by_cases hr : r.val < d - 1
        · exact Or.inr ⟨⟨r.val, by omega⟩, by simp; omega, by rwa [← hterm r hr]⟩
        · rw [show r = ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ from Fin.ext (by simp; omega),
            sub_self, mul_zero, zero_add] at hr_eq
          exact Or.inl hr_eq
  rw [hred]
  set w := dropLast hd z
  set a := z ⟨d - 1, by omega⟩
  have hbounds : (∀ r : Fin (d - 1 + 1),
        |2 * (coordPrefixSum w ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ - coordPrefixSum w r) + a| ≤
          (k : ℤ)) ↔ alphaDInterior2 w k ≤ a ∧ a ≤ alphaDInterior1 w k := by
    refine ⟨fun hall ↦ ?_, fun ⟨h2, h1⟩ r ↦ ?_⟩
    · obtain ⟨rmax, hmax⟩ := exists_coordPrefixSum_eq_maxPrefixSum w
      obtain ⟨rmin, hmin⟩ := exists_coordPrefixSum_eq_minPrefixSum w
      have := abs_le.mp (hall rmax); have := abs_le.mp (hall rmin)
      rw [alphaDInterior1_def, alphaDInterior2_def]; omega
    · rw [alphaDInterior1_def] at h1; rw [alphaDInterior2_def] at h2
      have := minPrefixSum_le w r; have := le_maxPrefixSum w r
      exact abs_le.mpr ⟨by omega, by omega⟩
  rw [hbounds]
  refine ⟨fun ⟨⟨h2, h1⟩, r, hr_eq⟩ ↦ ?_, ?_⟩
  · have := minPrefixSum_le w r; have := le_maxPrefixSum w r
    rw [alphaDInterior1_def] at h1 ⊢; rw [alphaDInterior2_def] at h2 ⊢
    rcases (abs_eq (Nat.cast_nonneg k)).mp hr_eq with _ | _
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨hle, ha1 | ha2⟩
    · obtain ⟨rmin, hmin⟩ := exists_coordPrefixSum_eq_minPrefixSum w
      refine ⟨by rw [ha1, alphaDInterior1_def, alphaDInterior2_def]; omega, rmin, ?_⟩
      rw [show 2 * (coordPrefixSum w ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ - coordPrefixSum w rmin) +
          a = (k : ℤ) by rw [ha1, alphaDInterior1_def]; omega,
        abs_of_nonneg (Nat.cast_nonneg k)]
    · obtain ⟨rmax, hmax⟩ := exists_coordPrefixSum_eq_maxPrefixSum w
      refine ⟨by rw [ha2, alphaDInterior1_def, alphaDInterior2_def]; omega, rmax, ?_⟩
      rw [show 2 * (coordPrefixSum w ⟨d - 1, Nat.lt_succ_self (d - 1)⟩ - coordPrefixSum w rmax) +
          a = -(k : ℤ) by rw [ha2, alphaDInterior2_def]; omega,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

private lemma snocLast_mem_frontier_of_boundary {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : Fin (d - 1) → ℤ} (hw : w ∈ frontierLatticeSet (typeADualRootPolytope (d - 1)) k) :
    snocLast w (alphaDBoundary w) ∈ frontierLatticeSet (typeCDualRootPolytope d) k := by
  have heq := (mem_frontierLatticeSet_typeADualRootPolytope_iff_prefix hk).mp hw
  rw [mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha hd hk, dropLast_snocLast]
  refine ⟨heq.le, Or.inl ?_⟩
  simp only [snocLast_apply, lt_self_iff_false, ↓reduceDIte, alphaDBoundary_def,
    alphaDInterior1_def]; omega

private lemma snocLast_mem_frontier_of_int1 {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : Fin (d - 1) → ℤ}
    (hw : w ∈ latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :
    snocLast w (alphaDInterior1 w k) ∈ frontierLatticeSet (typeCDualRootPolytope d) k := by
  have hle := mem_latticeSet_typeADualRootPolytope_iff_prefix.mp hw
  rw [mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha hd hk, dropLast_snocLast]
  exact ⟨by omega, Or.inl (by simp)⟩

private lemma snocLast_mem_frontier_of_int2 {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : Fin (d - 1) → ℤ}
    (hw : w ∈ latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :
    snocLast w (alphaDInterior2 w k) ∈ frontierLatticeSet (typeCDualRootPolytope d) k := by
  have hle := mem_latticeSet_typeADualRootPolytope_iff_prefix.mp hw
  rw [mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha hd hk, dropLast_snocLast]
  exact ⟨by omega, Or.inr (by simp)⟩

/-- Backward map $g : \mathcal{B} \to \mathcal{A}$ lifting $k \partial A_{d - 1}^* \cap
\mathbb{Z}^{d - 1}$ and two copies of $(k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1}$ into
$k \partial C_d^* \cap \mathbb{Z}^d$ via `alphaDBoundary`, `alphaDInterior1`, and
`alphaDInterior2`. -/
def backwardMap {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    frontierLatticeSet (typeADualRootPolytope (d - 1)) k ⊕
      (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) ⊕
        latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) →
    frontierLatticeSet (typeCDualRootPolytope d) k
  | Sum.inl w => ⟨snocLast w.1 (alphaDBoundary w.1),
      by exact snocLast_mem_frontier_of_boundary hd hk w.2⟩
  | Sum.inr (Sum.inl w) => ⟨snocLast w.1 (alphaDInterior1 w.1 k),
      by exact snocLast_mem_frontier_of_int1 hd hk w.2⟩
  | Sum.inr (Sum.inr w) => ⟨snocLast w.1 (alphaDInterior2 w.1 k),
      by exact snocLast_mem_frontier_of_int2 hd hk w.2⟩

/-- Evaluation of `backwardMap` on the boundary summand $k \partial A_{d - 1}^*$. -/
@[simp, grind =] theorem backwardMap_inl_coe {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (w : frontierLatticeSet (typeADualRootPolytope (d - 1)) k) :
    (backwardMap hd hk (Sum.inl w) : Fin d → ℤ) = snocLast w.1 (alphaDBoundary w.1) := rfl

/-- Evaluation of `backwardMap` on the first copy of $(k - 1) A_{d - 1}^*$. -/
@[simp, grind =] theorem backwardMap_inr_inl_coe {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (w : latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :
    (backwardMap hd hk (Sum.inr (Sum.inl w)) : Fin d → ℤ) =
      snocLast w.1 (alphaDInterior1 w.1 k) := rfl

/-- Evaluation of `backwardMap` on the second copy of $(k - 1) A_{d - 1}^*$. -/
@[simp, grind =] theorem backwardMap_inr_inr_coe {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (w : latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :
    (backwardMap hd hk (Sum.inr (Sum.inr w)) : Fin d → ℤ) =
      snocLast w.1 (alphaDInterior2 w.1 k) := rfl

private lemma dropLast_mem_pred {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {z : Fin d → ℤ} (hz : z ∈ frontierLatticeSet (typeCDualRootPolytope d) k)
    (hne : maxPrefixSum (dropLast hd z) - minPrefixSum (dropLast hd z) ≠ (k : ℤ)) :
    dropLast hd z ∈ latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) := by
  have hle := ((mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha hd hk).mp hz).1
  exact mem_latticeSet_typeADualRootPolytope_iff_prefix.mpr (by omega)

/-- Forward map $f : \mathcal{A} \to \mathcal{B}$ projecting $z \in k \partial C_d^* \cap
\mathbb{Z}^d$ to its first $d - 1$ coordinates `dropLast hd z.1`, routing into
$k \partial A_{d - 1}^*$ when `dropLast hd z.1` lies on the boundary and into the first or second
copy of $(k - 1) A_{d - 1}^*$ according to whether the last coordinate equals `alphaDInterior1`
or `alphaDInterior2`. -/
def forwardMap {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (z : frontierLatticeSet (typeCDualRootPolytope d) k) :
    frontierLatticeSet (typeADualRootPolytope (d - 1)) k ⊕
      (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) ⊕
        latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :=
  if h : maxPrefixSum (dropLast hd z.1) - minPrefixSum (dropLast hd z.1) = (k : ℤ) then
    Sum.inl ⟨dropLast hd z.1,
      by exact (mem_frontierLatticeSet_typeADualRootPolytope_iff_prefix hk).mpr h⟩
  else if z.1 ⟨d - 1, by omega⟩ = alphaDInterior1 (dropLast hd z.1) k then
    Sum.inr (Sum.inl ⟨dropLast hd z.1, by exact dropLast_mem_pred hd hk z.2 h⟩)
  else
    Sum.inr (Sum.inr ⟨dropLast hd z.1, by exact dropLast_mem_pred hd hk z.2 h⟩)

/-- Definitional unfolding of `forwardMap`. -/
theorem forwardMap_def {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (z : frontierLatticeSet (typeCDualRootPolytope d) k) :
    forwardMap hd hk z =
      if h : maxPrefixSum (dropLast hd z.1) - minPrefixSum (dropLast hd z.1) = (k : ℤ) then
        Sum.inl ⟨dropLast hd z.1,
          by exact (mem_frontierLatticeSet_typeADualRootPolytope_iff_prefix hk).mpr h⟩
      else if z.1 ⟨d - 1, by omega⟩ = alphaDInterior1 (dropLast hd z.1) k then
        Sum.inr (Sum.inl ⟨dropLast hd z.1, by exact dropLast_mem_pred hd hk z.2 h⟩)
      else
        Sum.inr (Sum.inr ⟨dropLast hd z.1, by exact dropLast_mem_pred hd hk z.2 h⟩) := rfl

/-- On every branch, the underlying vector of `forwardMap hd hk z` is `dropLast hd z.1`. -/
@[simp] theorem forwardMap_coe_vec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (z : frontierLatticeSet (typeCDualRootPolytope d) k) :
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) (forwardMap hd hk z) =
      dropLast hd z.1 := by
  rw [forwardMap_def]
  split_ifs <;> rfl

/-- Right-inverse identity $f \circ g = \mathrm{id}_{\mathcal{B}}$. -/
theorem forwardMap_backwardMap {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x : frontierLatticeSet (typeADualRootPolytope (d - 1)) k ⊕
      (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) ⊕
        latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1))) :
    forwardMap hd hk (backwardMap hd hk x) = x := by
  rcases x with ⟨w, hw⟩ | (⟨w, hw⟩ | ⟨w, hw⟩)
  · have heq := (mem_frontierLatticeSet_typeADualRootPolytope_iff_prefix hk).mp hw
    simp [forwardMap, backwardMap, heq]
  · have hle := mem_latticeSet_typeADualRootPolytope_iff_prefix.mp hw
    have hne : maxPrefixSum w - minPrefixSum w ≠ (k : ℤ) := by omega
    simp [forwardMap, backwardMap, hne]
  · have hle := mem_latticeSet_typeADualRootPolytope_iff_prefix.mp hw
    have hne : maxPrefixSum w - minPrefixSum w ≠ (k : ℤ) := by omega
    have hlt := alphaDInterior2_lt_alphaDInterior1 hk hw
    have hne_alpha : alphaDInterior2 w k ≠ alphaDInterior1 w k := hlt.ne
    simp [forwardMap, backwardMap, hne, hne_alpha]

/-- Left-inverse identity $g \circ f = \mathrm{id}_{\mathcal{A}}$. -/
theorem backwardMap_forwardMap {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (z : frontierLatticeSet (typeCDualRootPolytope d) k) :
    backwardMap hd hk (forwardMap hd hk z) = z := by
  obtain ⟨z, hz⟩ := z
  have hchar := (mem_frontierLatticeSet_typeCDualRootPolytope_iff_alpha hd hk).mp hz
  ext l
  rw [forwardMap_def]
  dsimp only
  split_ifs with h ha
  · have h_alpha : z ⟨d - 1, by omega⟩ = alphaDBoundary (dropLast hd z) := by
      rcases hchar.2 with ha1 | ha2
      · rw [ha1, alphaDInterior1_def, alphaDBoundary_def]; omega
      · rw [ha2, alphaDInterior2_def, alphaDBoundary_def]; omega
    simp [backwardMap, ← h_alpha]
  · simp [backwardMap, ← ha]
  · have ha2 : z ⟨d - 1, by omega⟩ = alphaDInterior2 (dropLast hd z) k :=
      hchar.2.resolve_left ha
    simp [backwardMap, ← ha2]

/-- Explicit bijection between $k \partial C_d^* \cap \mathbb{Z}^d$ and
$(k \partial A_{d - 1}^* \cap \mathbb{Z}^{d - 1}) \sqcup
((k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1}) \sqcup
((k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1})$ for $d \ge 1$ and $k \ge 1$. -/
def frontierTypeCDualEquiv {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    frontierLatticeSet (typeCDualRootPolytope d) k ≃
      frontierLatticeSet (typeADualRootPolytope (d - 1)) k ⊕
        (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) ⊕
          latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) where
  toFun := forwardMap hd hk
  invFun := backwardMap hd hk
  left_inv := backwardMap_forwardMap hd hk
  right_inv := forwardMap_backwardMap hd hk

/-- Definitional characterization of `frontierTypeCDualEquiv` in terms of `forwardMap` and
`backwardMap`. -/
theorem frontierTypeCDualEquiv_def {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (frontierTypeCDualEquiv hd hk :
      frontierLatticeSet (typeCDualRootPolytope d) k → _) = forwardMap hd hk ∧
    ((frontierTypeCDualEquiv hd hk).symm : _ →
      frontierLatticeSet (typeCDualRootPolytope d) k) = backwardMap hd hk :=
  ⟨rfl, rfl⟩

/-- Forward evaluation of `frontierTypeCDualEquiv`. -/
@[simp, grind =] theorem frontierTypeCDualEquiv_apply {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (z : frontierLatticeSet (typeCDualRootPolytope d) k) :
    frontierTypeCDualEquiv hd hk z = forwardMap hd hk z := rfl

/-- Inverse evaluation of `frontierTypeCDualEquiv`. -/
@[simp, grind =] theorem frontierTypeCDualEquiv_symm_apply {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x : frontierLatticeSet (typeADualRootPolytope (d - 1)) k ⊕
      (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) ⊕
        latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1))) :
    (frontierTypeCDualEquiv hd hk).symm x = backwardMap hd hk x := rfl

/-- Boundary lattice-point decomposition for $C_d^*$ ($d \ge 1$, $k \ge 1$):
$|k \partial C_d^* \cap \mathbb{Z}^d| =
|k \partial A_{d - 1}^* \cap \mathbb{Z}^{d - 1}| +
2 |(k - 1) A_{d - 1}^* \cap \mathbb{Z}^{d - 1}|$. -/
theorem frontierEhrCount_typeCDualRootPolytope_eq_add {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    frontierEhrCount (typeCDualRootPolytope d) k =
      frontierEhrCount (typeADualRootPolytope (d - 1)) k +
        2 * ehrCount (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1) := by
  have hfinC : Finite (frontierLatticeSet (typeCDualRootPolytope d) k) :=
    (finite_frontierLatticeSet (isReflexivePolytope_typeCDualRootPolytope hd) k).to_subtype
  have hfinA_front : Finite (frontierLatticeSet (typeADualRootPolytope (d - 1)) k) :=
    (finite_frontierLatticeSet (isReflexivePolytope_typeADualRootPolytope (d - 1)) k).to_subtype
  have hfinA_int : Finite (latticeSet (WithLp.ofLp '' typeADualRootPolytope (d - 1)) (k - 1)) :=
    Finite.of_injective
      (fun y ↦ (frontierTypeCDualEquiv hd hk).symm (Sum.inr (Sum.inl y)))
      (fun _ _ h ↦ by simpa using (frontierTypeCDualEquiv hd hk).symm.injective h)
  rw [frontierEhrCount_def, frontierEhrCount_def, ehrCount_def,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (frontierTypeCDualEquiv hd hk), Nat.card_sum, Nat.card_sum]
  omega

/-- Closed-form boundary lattice-point count of $k \partial C_d^*$ for $d \ge 1$ and $k \ge 1$:
$|k \partial C_d^* \cap \mathbb{Z}^d| = (k + 1)^d - (k - 1)^d$. -/
theorem frontierEhrCount_typeCDualRootPolytope {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    frontierEhrCount (typeCDualRootPolytope d) k = (k + 1) ^ d - (k - 1) ^ d := by
  rw [frontierEhrCount_typeCDualRootPolytope_eq_add hd hk,
    frontierEhrCount_add_two_mul_ehrCount_typeADualRootPolytope hd hk]

end Bijection

end Papers.arxiv_2105_11677
