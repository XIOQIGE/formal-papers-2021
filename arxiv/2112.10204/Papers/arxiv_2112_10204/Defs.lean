module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal Taş, Hülya Aytimur, Şaban Güvenç,
   "New Fixed Figure Results with the Notion of $k$-Ellipse", arXiv:2112.10204,
   https://arxiv.org/abs/2112.10204, DOI: https://doi.org/10.5937/MatMor2301037A. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.FixedCircle
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# Definitions for $k$-Ellipses and Fixed-$k$-Ellipse Contraction Conditions

This module defines $k$-ellipses in pseudometric and metric spaces, the fixed-$k$-ellipse
predicate `IsFixedKEllipse`, the focal distance-sum functional $\xi(x) = \sum_{i=1}^k d(x, x_i)$,
the threshold function $\psi$, and the Caristi-, Kannan-, Chatterjea-, Ćirić-, and
identity-exclusion contraction predicates used in the fixed-$k$-ellipse theorems.

## Main declarations

- `kEllipse`: the $k$-ellipse $E[x_1, \dots, x_k; r] = \{x \in X : \sum_{i=1}^k d(x, x_i) = r\}$.
- `IsFixedKEllipse`: predicate asserting that a self-map $T : X \to X$ fixes every point of a
  given $k$-ellipse.
- `focusDistSum`: the focal distance sum $\xi(x) = \sum_{i=1}^k d(x, x_i)$.
- `SatisfiesEk1`, `SatisfiesEk2`, `SatisfiesEk3`: Caristi- and Kannan-type conditions for the
  first fixed-$k$-ellipse theorem.
- `SatisfiesEkPrime1`, `SatisfiesEkPrime2`, `SatisfiesEkPrime3`: Chatterjea-type conditions for
  the second fixed-$k$-ellipse theorem.
- `SatisfiesEkDoublePrime2`: relaxed inwardness condition for the third fixed-$k$-ellipse theorem.
- `psiThreshold`, `SatisfiesEkTriplePrime1`, `SatisfiesEkTriplePrime2`,
  `SatisfiesEkTriplePrime3`, `SatisfiesEkTriplePrime4`: auxiliary function $\psi$ and Ćirić-type
  conditions for the fourth fixed-$k$-ellipse theorem.
- `SatisfiesIk`: global inequality $(I_k)$ characterizing the identity self-map.

## Source correspondence

- `fixed_k-ellipse.tex` (`arXiv:2112.10204`):
  - Definition 2.1: `kEllipse`, `mem_kEllipse_iff`, `kEllipse_one_eq_sphere`,
    `kEllipse_two_iff`.
  - Section 1: `IsFixedKEllipse`, `isFixedKEllipse_one_iff_isFixedCircle`.
  - Theorem 2.1: `focusDistSum`, `SatisfiesEk1`, `SatisfiesEk2`,
    `SatisfiesEk3`.
  - Theorem 2.2: `SatisfiesEkPrime1`, `SatisfiesEkPrime2`,
    `SatisfiesEkPrime3`.
  - Theorem 2.3: `SatisfiesEkDoublePrime2`.
  - Theorem 2.4: `psiThreshold`, `SatisfiesEkTriplePrime1`,
    `SatisfiesEkTriplePrime2`, `SatisfiesEkTriplePrime3`, `SatisfiesEkTriplePrime4`.
  - Theorem 2.5: `SatisfiesIk`.

## Formalization Notes

- In Definition 2.1 (lines 196–200), the bracket notation is printed as
  $E[x_1, \dots, x_r; r]$ and the prose writes $i = 2$, $i = 1$ for $k = 2$, $k = 1$, while the
  defining formula sums $i = 1$ to $k$ of $d(x, x_i) = r$; `kEllipse` follows the defining sum.
-/

public section

namespace Papers.arxiv_2112_10204

section BasicDefs

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

/-- The $k$-ellipse $E[x_1, \dots, x_k; r] = \{x \in X : \sum_{i=1}^k d(x, x_i) = r\}$ with
foci `foci : Fin k → X` and focal distance sum `r : ℝ`. -/
def kEllipse (foci : Fin k → X) (r : ℝ) : Set X :=
  {x : X | ∑ i : Fin k, dist x (foci i) = r}

lemma kEllipse_def (foci : Fin k → X) (r : ℝ) :
    kEllipse foci r = {x : X | ∑ i : Fin k, dist x (foci i) = r} := by
  unfold kEllipse; rfl

@[simp]
lemma mem_kEllipse_iff {foci : Fin k → X} {r : ℝ} {x : X} :
    x ∈ kEllipse foci r ↔ ∑ i : Fin k, dist x (foci i) = r := by
  unfold kEllipse; rfl

/-- A $k$-ellipse with negative focal sum $r < 0$ is empty. -/
lemma kEllipse_of_neg {foci : Fin k → X} {r : ℝ} (hr : r < 0) : kEllipse foci r = ∅ := by
  ext x
  simp only [mem_kEllipse_iff, Set.mem_empty_iff_false, iff_false]
  have hnonneg : 0 ≤ ∑ i : Fin k, dist x (foci i) :=
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  linarith

/-- A $0$-ellipse is `Set.univ` when `r = 0` and empty otherwise. -/
lemma kEllipse_zero (foci : Fin 0 → X) (r : ℝ) :
    kEllipse foci r = if r = 0 then Set.univ else ∅ := by
  ext x
  simp only [mem_kEllipse_iff, Finset.univ_eq_empty, Finset.sum_empty]
  split_ifs with hr
  · simp [hr]
  · simp [Ne.symm hr]

/-- A $1$-ellipse $E[x_1; r]$ coincides with the metric sphere `Metric.sphere x₁ r`. -/
lemma kEllipse_one_eq_sphere (x₁ : X) (r : ℝ) :
    kEllipse ![x₁] r = Metric.sphere x₁ r := by
  ext x
  simp [dist_comm]

/-- Membership characterization for a $2$-ellipse $E[x_1, x_2; r]$. -/
lemma kEllipse_two_iff {x₁ x₂ x : X} {r : ℝ} :
    x ∈ kEllipse ![x₁, x₂] r ↔ dist x x₁ + dist x x₂ = r := by
  simp [Fin.sum_univ_two]

/-- Membership characterization for a $3$-ellipse $E[x_1, x_2, x_3; r]$. -/
lemma kEllipse_three_iff {x₁ x₂ x₃ x : X} {r : ℝ} :
    x ∈ kEllipse ![x₁, x₂, x₃] r ↔ dist x x₁ + dist x x₂ + dist x x₃ = r := by
  simp [Fin.sum_univ_three, add_assoc]

/-- Membership characterization for a $4$-ellipse $E[x_1, x_2, x_3, x_4; r]$. -/
lemma kEllipse_four_iff {x₁ x₂ x₃ x₄ x : X} {r : ℝ} :
    x ∈ kEllipse ![x₁, x₂, x₃, x₄] r ↔
      dist x x₁ + dist x x₂ + dist x x₃ + dist x x₄ = r := by
  simp [Fin.sum_univ_four, add_assoc]

/-- A $k$-ellipse $E[x_1, \dots, x_k; r]$ is a *fixed $k$-ellipse* of $T : X \to X$ if
$T(x) = x$ for every $x \in E[x_1, \dots, x_k; r]$. -/
def IsFixedKEllipse (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, T x = x

lemma isFixedKEllipse_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    IsFixedKEllipse T foci r = ∀ x ∈ kEllipse foci r, T x = x := by
  unfold IsFixedKEllipse; rfl

lemma isFixedKEllipse_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    IsFixedKEllipse T foci r ↔ ∀ x ∈ kEllipse foci r, T x = x := by
  unfold IsFixedKEllipse; rfl

lemma isFixedKEllipse_iff_subset_fixedPoints {T : X → X} {foci : Fin k → X} {r : ℝ} :
    IsFixedKEllipse T foci r ↔ kEllipse foci r ⊆ Function.fixedPoints T := by
  unfold IsFixedKEllipse; rfl

lemma IsFixedKEllipse.apply_eq {T : X → X} {foci : Fin k → X} {r : ℝ}
    (h : IsFixedKEllipse T foci r) {x : X} (hx : x ∈ kEllipse foci r) : T x = x :=
  h x hx

@[simp]
lemma isFixedKEllipse_id (foci : Fin k → X) (r : ℝ) :
    IsFixedKEllipse (id : X → X) foci r := fun _ _ ↦ rfl

lemma isFixedKEllipse_of_neg {T : X → X} {foci : Fin k → X} {r : ℝ} (hr : r < 0) :
    IsFixedKEllipse T foci r := by
  intro x hx
  rw [kEllipse_of_neg hr] at hx
  exact hx.elim

/-- Fixing a $1$-ellipse $E[x_1; r]$ is equivalent to fixing the circle `Metric.sphere x₁ r`. -/
lemma isFixedKEllipse_one_iff_isFixedCircle {T : X → X} {x₁ : X} {r : ℝ} :
    IsFixedKEllipse T ![x₁] r ↔ Function.IsFixedCircle T x₁ r := by
  rw [isFixedKEllipse_iff, Function.isFixedCircle_iff, kEllipse_one_eq_sphere]

/-- The focal distance-sum function $\xi(x) = \sum_{i=1}^k d(x, x_i)$ associated with foci
`foci : Fin k → X`. -/
def focusDistSum (foci : Fin k → X) (x : X) : ℝ :=
  ∑ i : Fin k, dist x (foci i)

lemma focusDistSum_def (foci : Fin k → X) :
    focusDistSum foci = fun x ↦ ∑ i : Fin k, dist x (foci i) := by
  unfold focusDistSum; rfl

@[simp]
lemma focusDistSum_apply (foci : Fin k → X) (x : X) :
    focusDistSum foci x = ∑ i : Fin k, dist x (foci i) := by
  unfold focusDistSum; rfl

lemma focusDistSum_nonneg (foci : Fin k → X) (x : X) :
    0 ≤ focusDistSum foci x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

lemma mem_kEllipse_iff_focusDistSum {foci : Fin k → X} {r : ℝ} {x : X} :
    x ∈ kEllipse foci r ↔ focusDistSum foci x = r := by
  unfold kEllipse focusDistSum; rfl

lemma focusDistSum_eq_of_mem {foci : Fin k → X} {r : ℝ} {x : X} (hx : x ∈ kEllipse foci r) :
    focusDistSum foci x = r := hx

/-- Triangle-inequality bound $\xi(x) - \xi(y) \le k \cdot d(x, y)$. -/
lemma focusDistSum_sub_le (foci : Fin k → X) (x y : X) :
    focusDistSum foci x - focusDistSum foci y ≤ (k : ℝ) * dist x y := by
  rw [focusDistSum_apply, focusDistSum_apply, ← Finset.sum_sub_distrib]
  calc
    ∑ i : Fin k, (dist x (foci i) - dist y (foci i))
      ≤ ∑ _i : Fin k, dist x y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [dist_triangle x y (foci i)]
    _ = (k : ℝ) * dist x y := by
        simp

/-- Condition $(E_k 1)$: $d(x, Tx) \le \xi(x) - \xi(Tx)$ for every $x \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEk1 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, dist x (T x) ≤ focusDistSum foci x - focusDistSum foci (T x)

lemma satisfiesEk1_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEk1 T foci r =
      ∀ x ∈ kEllipse foci r, dist x (T x) ≤ focusDistSum foci x - focusDistSum foci (T x) := by
  unfold SatisfiesEk1; rfl

lemma satisfiesEk1_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEk1 T foci r ↔
      ∀ x ∈ kEllipse foci r, dist x (T x) ≤ focusDistSum foci x - focusDistSum foci (T x) := by
  unfold SatisfiesEk1; rfl

/-- Condition $(E_k 2)$: $\sum_{i=1}^k d(Tx, x_i) \ge r$ for every $x \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEk2 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, r ≤ focusDistSum foci (T x)

lemma satisfiesEk2_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEk2 T foci r = ∀ x ∈ kEllipse foci r, r ≤ focusDistSum foci (T x) := by
  unfold SatisfiesEk2; rfl

lemma satisfiesEk2_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEk2 T foci r ↔ ∀ x ∈ kEllipse foci r, r ≤ focusDistSum foci (T x) := by
  unfold SatisfiesEk2; rfl

/-- Condition $(E_k 3)$: Kannan-type inequality $d(Tx, Ty) \le h (d(Tx, x) + d(Ty, y))$ for all
$x \in E[x_1, \dots, x_k; r]$ and $y \in X \setminus E[x_1, \dots, x_k; r]$ with
$h \in (0, 1/2)$. -/
def SatisfiesEk3 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
    dist (T x) (T y) ≤ h * (dist (T x) x + dist (T y) y)

lemma satisfiesEk3_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEk3 T foci r =
      (∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤ h * (dist (T x) x + dist (T y) y)) := by
  unfold SatisfiesEk3; rfl

lemma satisfiesEk3_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEk3 T foci r ↔
      ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤ h * (dist (T x) x + dist (T y) y) := by
  unfold SatisfiesEk3; rfl

/-- Condition $(E_k' 1)$: $d(x, Tx) \le \xi(x) + \xi(Tx) - 2r$ for every
$x \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEkPrime1 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, dist x (T x) ≤ focusDistSum foci x + focusDistSum foci (T x) - 2 * r

lemma satisfiesEkPrime1_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkPrime1 T foci r =
      ∀ x ∈ kEllipse foci r,
        dist x (T x) ≤ focusDistSum foci x + focusDistSum foci (T x) - 2 * r := by
  unfold SatisfiesEkPrime1; rfl

lemma satisfiesEkPrime1_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkPrime1 T foci r ↔
      ∀ x ∈ kEllipse foci r,
        dist x (T x) ≤ focusDistSum foci x + focusDistSum foci (T x) - 2 * r := by
  unfold SatisfiesEkPrime1; rfl

/-- Condition $(E_k' 2)$: $\sum_{i=1}^k d(Tx, x_i) \le r$ for every
$x \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEkPrime2 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) ≤ r

lemma satisfiesEkPrime2_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkPrime2 T foci r = ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) ≤ r := by
  unfold SatisfiesEkPrime2; rfl

lemma satisfiesEkPrime2_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkPrime2 T foci r ↔ ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) ≤ r := by
  unfold SatisfiesEkPrime2; rfl

/-- Condition $(E_k' 3)$: Chatterjea-type inequality $d(Tx, Ty) \le h (d(Tx, y) + d(Ty, x))$
for all $x \in E[x_1, \dots, x_k; r]$ and $y \in X \setminus E[x_1, \dots, x_k; r]$ with
$h \in [0, 1/2)$. -/
def SatisfiesEkPrime3 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∃ h ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
    dist (T x) (T y) ≤ h * (dist (T x) y + dist (T y) x)

lemma satisfiesEkPrime3_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkPrime3 T foci r =
      (∃ h ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤ h * (dist (T x) y + dist (T y) x)) := by
  unfold SatisfiesEkPrime3; rfl

lemma satisfiesEkPrime3_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkPrime3 T foci r ↔
      ∃ h ∈ Set.Ico (0 : ℝ) (1 / 2), ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤ h * (dist (T x) y + dist (T y) x) := by
  unfold SatisfiesEkPrime3; rfl

/-- Condition $(E_k'' 2)$: $\mu \, d(x, Tx) + \sum_{i=1}^k d(Tx, x_i) \ge r$ for every
$x \in E[x_1, \dots, x_k; r]$ and some $\mu \in [0, 1)$. -/
def SatisfiesEkDoublePrime2 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ kEllipse foci r,
    r ≤ μ * dist x (T x) + focusDistSum foci (T x)

lemma satisfiesEkDoublePrime2_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkDoublePrime2 T foci r =
      (∃ μ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ kEllipse foci r,
        r ≤ μ * dist x (T x) + focusDistSum foci (T x)) := by
  unfold SatisfiesEkDoublePrime2; rfl

lemma satisfiesEkDoublePrime2_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkDoublePrime2 T foci r ↔
      ∃ μ ∈ Set.Ico (0 : ℝ) 1, ∀ x ∈ kEllipse foci r,
        r ≤ μ * dist x (T x) + focusDistSum foci (T x) := by
  unfold SatisfiesEkDoublePrime2; rfl

/-- Auxiliary threshold function $\psi(t) = t - r$ for $t > 0$ and $\psi(0) = 0$. -/
noncomputable def psiThreshold (r t : ℝ) : ℝ :=
  if 0 < t then t - r else 0

lemma psiThreshold_def (r : ℝ) :
    psiThreshold r = fun t ↦ if 0 < t then t - r else 0 := by
  unfold psiThreshold; rfl

@[simp]
lemma psiThreshold_zero (r : ℝ) : psiThreshold r 0 = 0 := by
  simp [psiThreshold]

lemma psiThreshold_of_pos {r t : ℝ} (ht : 0 < t) : psiThreshold r t = t - r := by
  simp [psiThreshold, ht]

/-- Condition $(E_k''' 1)$: $\sum_{i=1}^k d(Tx, x_i) = r$ (i.e., $Tx \in E[x_1, \dots, x_k; r]$)
for every $x \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEkTriplePrime1 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) = r

lemma satisfiesEkTriplePrime1_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkTriplePrime1 T foci r =
      ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) = r := by
  unfold SatisfiesEkTriplePrime1; rfl

lemma satisfiesEkTriplePrime1_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkTriplePrime1 T foci r ↔
      ∀ x ∈ kEllipse foci r, focusDistSum foci (T x) = r := by
  unfold SatisfiesEkTriplePrime1; rfl

/-- Condition $(E_k''' 2)$: $d(Tx, Ty) > r$ for all distinct $x, y \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEkTriplePrime2 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r, x ≠ y → r < dist (T x) (T y)

lemma satisfiesEkTriplePrime2_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkTriplePrime2 T foci r =
      ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r, x ≠ y → r < dist (T x) (T y) := by
  unfold SatisfiesEkTriplePrime2; rfl

lemma satisfiesEkTriplePrime2_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkTriplePrime2 T foci r ↔
      ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r, x ≠ y → r < dist (T x) (T y) := by
  unfold SatisfiesEkTriplePrime2; rfl

/-- Condition $(E_k''' 3)$: $d(Tx, Ty) \le d(x, y) - \psi(d(x, Tx))$ for all
$x, y \in E[x_1, \dots, x_k; r]$. -/
def SatisfiesEkTriplePrime3 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r,
    dist (T x) (T y) ≤ dist x y - psiThreshold r (dist x (T x))

lemma satisfiesEkTriplePrime3_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkTriplePrime3 T foci r =
      ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r,
        dist (T x) (T y) ≤ dist x y - psiThreshold r (dist x (T x)) := by
  unfold SatisfiesEkTriplePrime3; rfl

lemma satisfiesEkTriplePrime3_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkTriplePrime3 T foci r ↔
      ∀ x ∈ kEllipse foci r, ∀ y ∈ kEllipse foci r,
        dist (T x) (T y) ≤ dist x y - psiThreshold r (dist x (T x)) := by
  unfold SatisfiesEkTriplePrime3; rfl

/-- Condition $(E_k''' 4)$: Ćirić-type inequality
$d(Tx, Ty) \le h \max \{d(x, Tx), d(y, Ty), d(x, Ty), d(y, Tx), d(x, y)\}$ for all
$x \in E[x_1, \dots, x_k; r]$ and $y \in X \setminus E[x_1, \dots, x_k; r]$ with
$h \in (0, 1)$. -/
def SatisfiesEkTriplePrime4 (T : X → X) (foci : Fin k → X) (r : ℝ) : Prop :=
  ∃ h ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
    dist (T x) (T y) ≤
      h * max (dist x (T x))
        (max (dist y (T y)) (max (dist x (T y)) (max (dist y (T x)) (dist x y))))

lemma satisfiesEkTriplePrime4_def (T : X → X) (foci : Fin k → X) (r : ℝ) :
    SatisfiesEkTriplePrime4 T foci r =
      (∃ h ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤
          h * max (dist x (T x))
            (max (dist y (T y)) (max (dist x (T y)) (max (dist y (T x)) (dist x y))))) := by
  unfold SatisfiesEkTriplePrime4; rfl

lemma satisfiesEkTriplePrime4_iff {T : X → X} {foci : Fin k → X} {r : ℝ} :
    SatisfiesEkTriplePrime4 T foci r ↔
      ∃ h ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ kEllipse foci r, ∀ y ∉ kEllipse foci r,
        dist (T x) (T y) ≤
          h * max (dist x (T x))
            (max (dist y (T y)) (max (dist x (T y)) (max (dist y (T x)) (dist x y)))) := by
  unfold SatisfiesEkTriplePrime4; rfl

/-- Condition $(I_k)$: $d(x, Tx) \le \frac{\xi(x) - \xi(Tx)}{k + 1}$ for all $x \in X$. -/
def SatisfiesIk (T : X → X) (foci : Fin k → X) : Prop :=
  ∀ x : X, dist x (T x) ≤ (focusDistSum foci x - focusDistSum foci (T x)) / ((k : ℝ) + 1)

lemma satisfiesIk_def (T : X → X) (foci : Fin k → X) :
    SatisfiesIk T foci =
      ∀ x : X, dist x (T x) ≤ (focusDistSum foci x - focusDistSum foci (T x)) / ((k : ℝ) + 1) := by
  unfold SatisfiesIk; rfl

lemma satisfiesIk_iff {T : X → X} {foci : Fin k → X} :
    SatisfiesIk T foci ↔
      ∀ x : X, dist x (T x) ≤ (focusDistSum foci x - focusDistSum foci (T x)) / ((k : ℝ) + 1) := by
  unfold SatisfiesIk; rfl

end BasicDefs

end Papers.arxiv_2112_10204
