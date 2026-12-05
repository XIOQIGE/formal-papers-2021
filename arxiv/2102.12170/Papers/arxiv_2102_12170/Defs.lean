module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   super-recurrent operators", arXiv:2102.12170v1, https://arxiv.org/abs/2102.12170v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Perfect

/-!
# Super-Recurrent Operators: Definitions, Basic Examples, and Comparison Diagram

This module defines super-recurrent operators and super-recurrent vectors on complex normed spaces,
bridges them to hypercyclic, supercyclic, and recurrent operators, establishes simultaneous
Kronecker approximation on finite-dimensional tori, and proves all positive implications and
strict non-reversals in the four-node comparison diagram of Section 2.

## Main declarations

- `IsSuperRecurrent`: predicate for super-recurrent continuous linear operators
  $T : X \to_L[\mathbb{C}] X$.
- `IsSuperRecurrentVector`, `superRecurrentVectors`: super-recurrent vectors
  $x \in X \setminus \{0\}$ and the locus $\mathrm{SRec}(T)$.
- `IsSupercyclicVector`, `IsSupercyclic`, `IsRecurrentOperator`: supercyclic vectors, supercyclic
  operators, and recurrent linear operators.
- `IsQuasiSimilar`, `IsSimilar`: quasi-similarity (quasi-conjugacy) and similarity (conjugacy)
  of bounded linear operators.
- `IsSupercyclic.isSuperRecurrent`, `IsRecurrentOperator.isSuperRecurrent`,
  `isSupercyclic_of_isHypercyclic`, `isRecurrentOperator_of_isHypercyclic`:
  implications in the Section 2 comparison diagram.
- `exists_strictMono_tendsto_pow_one`: simultaneous Dirichlet/Kronecker approximation on finite
  collections of unimodular complex numbers.
- `diagEuclideanCLM`, `isSuperRecurrent_diagEuclidean`, `not_isSupercyclic_of_two_le_finrank`,
  `isRecurrentOperator_diagEuclidean_iff`: diagonal operator examples on $\mathbb{C}^n$ and the
  obstruction to finite-dimensional supercyclicity for $\dim_{\mathbb{C}} X \ge 2$.
- `exists_isSupercyclic_not_isHypercyclic`, `exists_isRecurrentOperator_not_isHypercyclic`,
  `exists_isSuperRecurrent_not_isSupercyclic`, `exists_isSuperRecurrent_not_isRecurrentOperator`:
  strict separation witnesses for all four non-reversals in the Section 2 diagram.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.12170v1`), Section 2:
- Definition (L249–259): `IsSuperRecurrent`, `IsSuperRecurrentVector`, `superRecurrentVectors`.
- Remarks 2.2(1)–(2) (L261–286): `IsSupercyclic.isSuperRecurrent`,
  `isSuperRecurrent_diagEuclidean`, `not_isSupercyclic_of_two_le_finrank`,
  `IsRecurrentOperator.isSuperRecurrent`, `isRecurrentOperator_diagEuclidean_iff`.
- Comparison diagram (L288–303): `isSupercyclic_of_isHypercyclic`,
  `isRecurrentOperator_of_isHypercyclic`, `exists_isSupercyclic_not_isHypercyclic`,
  `exists_isRecurrentOperator_not_isHypercyclic`, `exists_isSuperRecurrent_not_isSupercyclic`,
  `exists_isSuperRecurrent_not_isRecurrentOperator`.

## Formalization notes

- Remark 2.2(1) (`main.tex` L264): on a one-dimensional space $X = \mathbb{C}$, the zero
  operator $T = 0$ has dense projective orbit $\mathbb{C} \cdot T^0(1) = \mathbb{C}$ at $n = 0$
  yet fails super-recurrence for $n \ge 1$; `IsSupercyclic.isSuperRecurrent` includes the
  non-degeneracy hypothesis `T ≠ 0` (which holds automatically whenever
  $\dim_{\mathbb{C}} X \ge 2$). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2102_12170

section CoreDefinitions

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is **super-recurrent** if for every
nonempty open subset $U \subseteq X$, there exist $n \ge 1$ and $\lambda \in \mathbb{C}$ such that
$\lambda T^n(U) \cap U \ne \emptyset$. -/
def IsSuperRecurrent (T : X →L[ℂ] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℂ, ((fun x : X ↦ c • (T ^ n) x) '' U ∩ U).Nonempty

/-- Definitional equality for `IsSuperRecurrent`. -/
lemma isSuperRecurrent_def (T : X →L[ℂ] X) :
    IsSuperRecurrent T =
      (∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℂ, ((fun x : X ↦ c • (T ^ n) x) '' U ∩ U).Nonempty) :=
  rfl

/-- Characterization of `IsSuperRecurrent`. -/
@[simp]
lemma isSuperRecurrent_iff {T : X →L[ℂ] X} :
    IsSuperRecurrent T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℂ, ((fun x : X ↦ c • (T ^ n) x) '' U ∩ U).Nonempty :=
  Iff.rfl

/-- A vector $x \in X \setminus \{0\}$ is a **super-recurrent vector** for
$T : X \to_L[\mathbb{C}] X$ if $x \ne 0$ and there exist a strictly increasing sequence
$(k_n)_{n \in \mathbb{N}}$ of positive integers ($k_n \ge 1$) and a sequence
$(\lambda_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$ such that $\lambda_n T^{k_n} x \to x$ as
$n \to \infty$. -/
def IsSuperRecurrentVector (T : X →L[ℂ] X) (x : X) : Prop :=
  x ≠ 0 ∧ ∃ (k : ℕ → ℕ) (c : ℕ → ℂ),
    StrictMono k ∧ (∀ n : ℕ, 1 ≤ k n) ∧
      Tendsto (fun n : ℕ ↦ c n • (T ^ k n) x) atTop (nhds x)

/-- Definitional equality for `IsSuperRecurrentVector`. -/
lemma isSuperRecurrentVector_def (T : X →L[ℂ] X) (x : X) :
    IsSuperRecurrentVector T x =
      (x ≠ 0 ∧ ∃ (k : ℕ → ℕ) (c : ℕ → ℂ),
        StrictMono k ∧ (∀ n : ℕ, 1 ≤ k n) ∧
          Tendsto (fun n : ℕ ↦ c n • (T ^ k n) x) atTop (nhds x)) :=
  rfl

/-- Characterization of `IsSuperRecurrentVector`. -/
@[simp]
lemma isSuperRecurrentVector_iff {T : X →L[ℂ] X} {x : X} :
    IsSuperRecurrentVector T x ↔
      x ≠ 0 ∧ ∃ (k : ℕ → ℕ) (c : ℕ → ℂ),
        StrictMono k ∧ (∀ n : ℕ, 1 ≤ k n) ∧
          Tendsto (fun n : ℕ ↦ c n • (T ^ k n) x) atTop (nhds x) :=
  Iff.rfl

/-- The set $\mathrm{SRec}(T) \subseteq X \setminus \{0\}$ of all super-recurrent vectors for
$T : X \to_L[\mathbb{C}] X$. -/
def superRecurrentVectors (T : X →L[ℂ] X) : Set X :=
  {x : X | IsSuperRecurrentVector T x}

/-- Definitional equality for `superRecurrentVectors`. -/
lemma superRecurrentVectors_def (T : X →L[ℂ] X) :
    superRecurrentVectors T = {x : X | IsSuperRecurrentVector T x} :=
  rfl

/-- Membership characterization for `superRecurrentVectors`. -/
@[simp]
lemma mem_superRecurrentVectors_iff {T : X →L[ℂ] X} {x : X} :
    x ∈ superRecurrentVectors T ↔ IsSuperRecurrentVector T x :=
  Iff.rfl

/-- Every super-recurrent vector is nonzero. -/
lemma IsSuperRecurrentVector.ne_zero {T : X →L[ℂ] X} {x : X} (hx : IsSuperRecurrentVector T x) :
    x ≠ 0 :=
  (isSuperRecurrentVector_iff.mp hx).1

/-- A vector $x \in X$ is a **supercyclic vector** for $T : X \to_L[\mathbb{C}] X$ if its
projective orbit $\mathbb{C} \cdot \mathrm{Orb}(T, x) = \{\lambda T^n x \mid \lambda \in
\mathbb{C},\ n \in \mathbb{N}\}$ is dense in $X$. -/
def IsSupercyclicVector (T : X →L[ℂ] X) (x : X) : Prop :=
  Dense (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x)

/-- Definitional equality for `IsSupercyclicVector`. -/
lemma isSupercyclicVector_def (T : X →L[ℂ] X) (x : X) :
    IsSupercyclicVector T x = Dense (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x) :=
  rfl

/-- Characterization of `IsSupercyclicVector`. -/
@[simp]
lemma isSupercyclicVector_iff {T : X →L[ℂ] X} {x : X} :
    IsSupercyclicVector T x ↔ Dense (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is **supercyclic** if it admits a
supercyclic vector. -/
def IsSupercyclic (T : X →L[ℂ] X) : Prop :=
  ∃ x : X, IsSupercyclicVector T x

/-- Definitional equality for `IsSupercyclic`. -/
lemma isSupercyclic_def (T : X →L[ℂ] X) :
    IsSupercyclic T = (∃ x : X, IsSupercyclicVector T x) :=
  rfl

/-- Characterization of `IsSupercyclic`. -/
@[simp]
lemma isSupercyclic_iff {T : X →L[ℂ] X} :
    IsSupercyclic T ↔ ∃ x : X, IsSupercyclicVector T x :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is **recurrent** if for every nonempty
open subset $U \subseteq X$, there exists $n \ge 1$ such that $T^n(U) \cap U \ne \emptyset$. -/
def IsRecurrentOperator (T : X →L[ℂ] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((⇑(T ^ n)) '' U ∩ U).Nonempty

/-- Definitional equality for `IsRecurrentOperator`. -/
lemma isRecurrentOperator_def (T : X →L[ℂ] X) :
    IsRecurrentOperator T =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((⇑(T ^ n)) '' U ∩ U).Nonempty) :=
  rfl

/-- Characterization of `IsRecurrentOperator`. -/
@[simp]
lemma isRecurrentOperator_iff {T : X →L[ℂ] X} :
    IsRecurrentOperator T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((⇑(T ^ n)) '' U ∩ U).Nonempty :=
  Iff.rfl

/-- Two bounded linear operators $T : X \to_L[\mathbb{C}] X$ and $S : Y \to_L[\mathbb{C}] Y$ are
**quasi-similar** (or **quasi-conjugate**) if there exists a continuous linear operator
$\phi : X \to_L[\mathbb{C}] Y$ with dense range such that $S \circ \phi = \phi \circ T$. -/
def IsQuasiSimilar {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : Prop :=
  ∃ φ : X →L[ℂ] Y, DenseRange φ ∧ S.comp φ = φ.comp T

/-- Characterization of `IsQuasiSimilar`. -/
@[simp]
lemma isQuasiSimilar_iff {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} :
    IsQuasiSimilar T S ↔ ∃ φ : X →L[ℂ] Y, DenseRange φ ∧ S.comp φ = φ.comp T :=
  Iff.rfl

/-- Two bounded linear operators $T : X \to_L[\mathbb{C}] X$ and $S : Y \to_L[\mathbb{C}] Y$ are
**similar** (or **conjugate**) if there exists a linear homeomorphism
$\phi : X \simeqL[\mathbb{C}] Y$ such that $S \circ \phi = \phi \circ T$. -/
def IsSimilar {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : Prop :=
  ∃ φ : X ≃L[ℂ] Y, S.comp (φ : X →L[ℂ] Y) = (φ : X →L[ℂ] Y).comp T

/-- Characterization of `IsSimilar`. -/
@[simp]
lemma isSimilar_iff {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} :
    IsSimilar T S ↔ ∃ φ : X ≃L[ℂ] Y, S.comp (φ : X →L[ℂ] Y) = (φ : X →L[ℂ] Y).comp T :=
  Iff.rfl

/-- Every similar pair of operators is quasi-similar. -/
lemma IsSimilar.isQuasiSimilar {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (h : IsSimilar T S) : IsQuasiSimilar T S := by
  obtain ⟨φ, hφ⟩ := isSimilar_iff.mp h
  exact ⟨φ, φ.surjective.denseRange, hφ⟩

/-- On a subsingleton space, every continuous linear operator is super-recurrent. -/
lemma isSuperRecurrent_of_subsingleton [Subsingleton X] (T : X →L[ℂ] X) : IsSuperRecurrent T := by
  intro U _ ⟨x, hxU⟩
  refine ⟨1, le_rfl, 1, x, ⟨x, hxU, ?_⟩, hxU⟩
  exact Subsingleton.elim _ _

end CoreDefinitions

section FiniteDimSupercyclicityObstruction

private lemma not_dense_range_two_coord_of_eigen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {φ₁ φ₂ : StrongDual ℂ X} {μ₁ μ₂ : ℂ}
    (hφ₁ : ∀ x : X, φ₁ (T x) = μ₁ * φ₁ x) (hφ₂ : ∀ x : X, φ₂ (T x) = μ₂ * φ₂ x)
    (hsurj : Function.Surjective fun x : X ↦ (φ₁ x, φ₂ x)) (x₀ : X) :
    ¬ Dense (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) := by
  have hpow₁ : ∀ k : ℕ, φ₁ ((T ^ k) x₀) = μ₁ ^ k * φ₁ x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hφ₁, ih, pow_succ', mul_assoc]
  have hpow₂ : ∀ k : ℕ, φ₂ ((T ^ k) x₀) = μ₂ ^ k * φ₂ x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hφ₂, ih, pow_succ', mul_assoc]
  let Φ : X →L[ℂ] (ℂ × ℂ) := φ₁.prod φ₂
  have hΦ_app : ∀ (c : ℂ) (k : ℕ),
      Φ (c • (T ^ k) x₀) = (c * (μ₁ ^ k * φ₁ x₀), c * (μ₂ ^ k * φ₂ x₀)) := by
    intro c k
    ext <;> simp [Φ, hpow₁, hpow₂]
  intro hdense
  have hΦ_dense : Dense (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨w, hwU⟩
    obtain ⟨x, rfl⟩ := hsurj w
    have hpre_open : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
    obtain ⟨z, hzU, hz_mem⟩ := hdense.inter_open_nonempty (Φ ⁻¹' U) hpre_open ⟨x, hwU⟩
    exact ⟨Φ z, hzU, z, hz_mem, rfl⟩
  by_cases ha : φ₁ x₀ = 0
  · have hsub : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆ {w : ℂ × ℂ | w.1 = 0} := by
      rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
      simp [hΦ_app, ha]
    have hcl : IsClosed {w : ℂ × ℂ | w.1 = 0} := isClosed_eq continuous_fst continuous_const
    have huniv : ({w : ℂ × ℂ | w.1 = 0} : Set (ℂ × ℂ)) = Set.univ := by
      refine Subset.antisymm (subset_univ _) ?_
      rw [← hΦ_dense.closure_eq]
      exact (hcl.closure_subset_iff).mpr hsub
    have : ((1 : ℂ), (0 : ℂ)) ∈ ({w : ℂ × ℂ | w.1 = 0} : Set (ℂ × ℂ)) := huniv ▸ mem_univ _
    simp at this
  · by_cases hb : φ₂ x₀ = 0
    · have hsub : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆ {w : ℂ × ℂ | w.2 = 0} := by
        rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
        simp [hΦ_app, hb]
      have hcl : IsClosed {w : ℂ × ℂ | w.2 = 0} := isClosed_eq continuous_snd continuous_const
      have huniv : ({w : ℂ × ℂ | w.2 = 0} : Set (ℂ × ℂ)) = Set.univ := by
        refine Subset.antisymm (subset_univ _) ?_
        rw [← hΦ_dense.closure_eq]
        exact (hcl.closure_subset_iff).mpr hsub
      have : ((0 : ℂ), (1 : ℂ)) ∈ ({w : ℂ × ℂ | w.2 = 0} : Set (ℂ × ℂ)) := huniv ▸ mem_univ _
      simp at this
    · let S : Set (ℂ × ℂ) := {w : ℂ × ℂ | ∃ k : ℕ,
        ‖w.2‖ * ‖φ₁ x₀‖ * ‖μ₁‖ ^ k = ‖w.1‖ * ‖φ₂ x₀‖ * ‖μ₂‖ ^ k}
      have hsub : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆ S := by
        rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
        refine ⟨k, ?_⟩
        rw [hΦ_app]
        simp only [norm_mul, norm_pow]
        ring
      by_cases hnorm_eq : ‖μ₁‖ = ‖μ₂‖
      · by_cases hμ0 : ‖μ₁‖ = 0
        · have hsub0 : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆
              {w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} := by
            rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
            rw [hΦ_app]
            rcases k with _ | k
            · right
              simp only [pow_zero, one_mul]
              ring
            · left
              have hμ₁0 : μ₁ = 0 := norm_eq_zero.mp hμ0
              simp [hμ₁0]
          have hcl0 : IsClosed {w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} :=
            (isClosed_eq continuous_fst continuous_const).union
              (isClosed_eq (continuous_const.mul continuous_fst)
                (continuous_const.mul continuous_snd))
          have huniv : ({w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} : Set (ℂ × ℂ)) =
              Set.univ := by
            refine Subset.antisymm (subset_univ _) ?_
            rw [← hΦ_dense.closure_eq]
            exact (hcl0.closure_subset_iff).mpr hsub0
          have hmem : ((1 : ℂ), (φ₂ x₀ / φ₁ x₀ + 1)) ∈
              ({w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} : Set (ℂ × ℂ)) :=
            huniv ▸ mem_univ _
          rcases hmem with h1 | h2
          · simp at h1
          · field_simp [ha] at h2
            exact ha (by linear_combination -h2)
        · have hsub1 : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆
              {w : ℂ × ℂ | ‖w.2‖ * ‖φ₁ x₀‖ = ‖w.1‖ * ‖φ₂ x₀‖} := by
            rintro w hw
            obtain ⟨k, hk⟩ := hsub hw
            rw [hnorm_eq] at hk
            have hpow_ne : ‖μ₂‖ ^ k ≠ 0 := pow_ne_zero k (hnorm_eq ▸ hμ0)
            exact mul_right_cancel₀ hpow_ne hk
          have hcl1 : IsClosed {w : ℂ × ℂ | ‖w.2‖ * ‖φ₁ x₀‖ = ‖w.1‖ * ‖φ₂ x₀‖} :=
            isClosed_eq (continuous_snd.norm.mul continuous_const)
              (continuous_fst.norm.mul continuous_const)
          have huniv : ({w : ℂ × ℂ | ‖w.2‖ * ‖φ₁ x₀‖ = ‖w.1‖ * ‖φ₂ x₀‖} : Set (ℂ × ℂ)) =
              Set.univ := by
            refine Subset.antisymm (subset_univ _) ?_
            rw [← hΦ_dense.closure_eq]
            exact (hcl1.closure_subset_iff).mpr hsub1
          have hmem : ((1 : ℂ), ((‖φ₂ x₀‖ / ‖φ₁ x₀‖ + 1 : ℝ) : ℂ)) ∈
              ({w : ℂ × ℂ | ‖w.2‖ * ‖φ₁ x₀‖ = ‖w.1‖ * ‖φ₂ x₀‖} : Set (ℂ × ℂ)) :=
            huniv ▸ mem_univ _
          have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
          have hb_pos : 0 < ‖φ₂ x₀‖ := norm_pos_iff.mpr hb
          simp only [mem_ofPred_eq, norm_one, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ ‖φ₂ x₀‖ / ‖φ₁ x₀‖ + 1)] at hmem
          have : (‖φ₂ x₀‖ / ‖φ₁ x₀‖ + 1) * ‖φ₁ x₀‖ = ‖φ₂ x₀‖ + ‖φ₁ x₀‖ := by
            field_simp
          linarith
      · by_cases hlt : ‖μ₁‖ < ‖μ₂‖
        · have hopen : IsOpen {w : ℂ × ℂ |
              ‖w.2‖ < ‖φ₂ x₀‖ / (2 * ‖φ₁ x₀‖) * ‖w.1‖ ∧ w.1 ≠ 0} := by
            refine IsOpen.and ?_ (isClosed_singleton.isOpen_compl.preimage continuous_fst)
            exact isOpen_lt continuous_snd.norm (continuous_const.mul continuous_fst.norm)
          have hne_open : {w : ℂ × ℂ |
              ‖w.2‖ < ‖φ₂ x₀‖ / (2 * ‖φ₁ x₀‖) * ‖w.1‖ ∧ w.1 ≠ 0}.Nonempty := by
            refine ⟨(1, 0), ?_, one_ne_zero⟩
            have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
            have hb_pos : 0 < ‖φ₂ x₀‖ := norm_pos_iff.mpr hb
            simp only [norm_zero, norm_one, mul_one]
            positivity
          obtain ⟨_, hw_mem, _, ⟨⟨c, k⟩, rfl⟩, rfl⟩ :=
            hΦ_dense.inter_open_nonempty _ hopen hne_open
          obtain ⟨hw_lt, hw1_ne⟩ := hw_mem
          obtain ⟨k', hk'⟩ := hsub ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
          have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
          have hb_pos : 0 < ‖φ₂ x₀‖ := norm_pos_iff.mpr hb
          have hw1_pos : 0 < ‖(Φ (c • (T ^ k) x₀)).1‖ := norm_pos_iff.mpr hw1_ne
          have hpow_le : ‖μ₁‖ ^ k' ≤ ‖μ₂‖ ^ k' := pow_le_pow_left₀ (norm_nonneg _) hlt.le k'
          have hμ₂_pos : 0 < ‖μ₂‖ := lt_of_le_of_lt (norm_nonneg _) hlt
          have hpow₂_pos : 0 < ‖μ₂‖ ^ k' := pow_pos hμ₂_pos k'
          have hstep1 : ‖(Φ (c • (T ^ k) x₀)).2‖ * ‖φ₁ x₀‖ * ‖μ₁‖ ^ k' <
              (‖φ₂ x₀‖ / (2 * ‖φ₁ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).1‖) * ‖φ₁ x₀‖ * ‖μ₂‖ ^ k' := by
            calc ‖(Φ (c • (T ^ k) x₀)).2‖ * ‖φ₁ x₀‖ * ‖μ₁‖ ^ k'
                ≤ ‖(Φ (c • (T ^ k) x₀)).2‖ * ‖φ₁ x₀‖ * ‖μ₂‖ ^ k' :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ < (‖φ₂ x₀‖ / (2 * ‖φ₁ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).1‖) * ‖φ₁ x₀‖ *
                    ‖μ₂‖ ^ k' :=
                  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw_lt ha_pos) hpow₂_pos
          have hsimp : (‖φ₂ x₀‖ / (2 * ‖φ₁ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).1‖) * ‖φ₁ x₀‖ =
              (1 / 2) * (‖(Φ (c • (T ^ k) x₀)).1‖ * ‖φ₂ x₀‖) := by
            field_simp
          rw [hsimp] at hstep1
          linarith [mul_pos hw1_pos (mul_pos hb_pos hpow₂_pos)]
        · have hgt : ‖μ₂‖ < ‖μ₁‖ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnorm_eq)
          have hopen' : IsOpen {w : ℂ × ℂ |
              ‖w.1‖ < ‖φ₁ x₀‖ / (2 * ‖φ₂ x₀‖) * ‖w.2‖ ∧ w.2 ≠ 0} := by
            refine IsOpen.and ?_ (isClosed_singleton.isOpen_compl.preimage continuous_snd)
            exact isOpen_lt continuous_fst.norm (continuous_const.mul continuous_snd.norm)
          have hne_open' : {w : ℂ × ℂ |
              ‖w.1‖ < ‖φ₁ x₀‖ / (2 * ‖φ₂ x₀‖) * ‖w.2‖ ∧ w.2 ≠ 0}.Nonempty := by
            refine ⟨(0, 1), ?_, one_ne_zero⟩
            have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
            have hb_pos : 0 < ‖φ₂ x₀‖ := norm_pos_iff.mpr hb
            simp only [norm_zero, norm_one, mul_one]
            positivity
          obtain ⟨_, hw_mem, _, ⟨⟨c, k⟩, rfl⟩, rfl⟩ :=
            hΦ_dense.inter_open_nonempty _ hopen' hne_open'
          obtain ⟨hw_lt, hw2_ne⟩ := hw_mem
          obtain ⟨k', hk'⟩ := hsub ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
          have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
          have hb_pos : 0 < ‖φ₂ x₀‖ := norm_pos_iff.mpr hb
          have hw2_pos : 0 < ‖(Φ (c • (T ^ k) x₀)).2‖ := norm_pos_iff.mpr hw2_ne
          have hpow_le : ‖μ₂‖ ^ k' ≤ ‖μ₁‖ ^ k' := pow_le_pow_left₀ (norm_nonneg _) hgt.le k'
          have hμ₁_pos : 0 < ‖μ₁‖ := lt_of_le_of_lt (norm_nonneg _) hgt
          have hpow₁_pos : 0 < ‖μ₁‖ ^ k' := pow_pos hμ₁_pos k'
          have hstep1 : ‖(Φ (c • (T ^ k) x₀)).1‖ * ‖φ₂ x₀‖ * ‖μ₂‖ ^ k' <
              (‖φ₁ x₀‖ / (2 * ‖φ₂ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).2‖) * ‖φ₂ x₀‖ * ‖μ₁‖ ^ k' := by
            calc ‖(Φ (c • (T ^ k) x₀)).1‖ * ‖φ₂ x₀‖ * ‖μ₂‖ ^ k'
                ≤ ‖(Φ (c • (T ^ k) x₀)).1‖ * ‖φ₂ x₀‖ * ‖μ₁‖ ^ k' :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ < (‖φ₁ x₀‖ / (2 * ‖φ₂ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).2‖) * ‖φ₂ x₀‖ *
                    ‖μ₁‖ ^ k' :=
                  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw_lt hb_pos) hpow₁_pos
          have hsimp : (‖φ₁ x₀‖ / (2 * ‖φ₂ x₀‖) * ‖(Φ (c • (T ^ k) x₀)).2‖) * ‖φ₂ x₀‖ =
              (1 / 2) * (‖(Φ (c • (T ^ k) x₀)).2‖ * ‖φ₁ x₀‖) := by
            field_simp
          rw [hsimp] at hstep1
          linarith [mul_pos hw2_pos (mul_pos ha_pos hpow₁_pos)]

private lemma not_dense_range_two_coord_of_jordan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {φ₁ φ₂ : StrongDual ℂ X} {μ : ℂ}
    (hφ₁ : ∀ x : X, φ₁ (T x) = μ * φ₁ x) (hφ₂ : ∀ x : X, φ₂ (T x) = μ * φ₂ x + φ₁ x)
    (hsurj : Function.Surjective fun x : X ↦ (φ₁ x, φ₂ x)) (x₀ : X) :
    ¬ Dense (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) := by
  have hpow₁ : ∀ k : ℕ, φ₁ ((T ^ k) x₀) = μ ^ k * φ₁ x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hφ₁, ih, pow_succ', mul_assoc]
  have hpow₂ : ∀ k : ℕ, φ₂ ((T ^ k) x₀) = μ ^ k * φ₂ x₀ + (k : ℂ) * μ ^ (k - 1) * φ₁ x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hφ₂, ih, hpow₁]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ']
        ring
  let Φ : X →L[ℂ] (ℂ × ℂ) := φ₁.prod φ₂
  have hΦ_app : ∀ (c : ℂ) (k : ℕ), Φ (c • (T ^ k) x₀) =
      (c * (μ ^ k * φ₁ x₀), c * (μ ^ k * φ₂ x₀ + (k : ℂ) * μ ^ (k - 1) * φ₁ x₀)) := by
    intro c k
    ext <;> simp [Φ, hpow₁, hpow₂]
  intro hdense
  have hΦ_dense : Dense (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨w, hwU⟩
    obtain ⟨x, rfl⟩ := hsurj w
    have hpre_open : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
    obtain ⟨z, hzU, hz_mem⟩ := hdense.inter_open_nonempty (Φ ⁻¹' U) hpre_open ⟨x, hwU⟩
    exact ⟨Φ z, hzU, z, hz_mem, rfl⟩
  by_cases ha : φ₁ x₀ = 0
  · have hsub : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆ {w : ℂ × ℂ | w.1 = 0} := by
      rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
      simp [hΦ_app, ha]
    have hcl : IsClosed {w : ℂ × ℂ | w.1 = 0} := isClosed_eq continuous_fst continuous_const
    have huniv : ({w : ℂ × ℂ | w.1 = 0} : Set (ℂ × ℂ)) = Set.univ := by
      refine Subset.antisymm (subset_univ _) ?_
      rw [← hΦ_dense.closure_eq]
      exact (hcl.closure_subset_iff).mpr hsub
    have : ((1 : ℂ), (0 : ℂ)) ∈ ({w : ℂ × ℂ | w.1 = 0} : Set (ℂ × ℂ)) := huniv ▸ mem_univ _
    simp at this
  · by_cases hμ : μ = 0
    · have hsub : (Φ '' Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆
          {w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} := by
        rintro _ ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
        rw [hΦ_app]
        rcases k with _ | k
        · right
          simp only [pow_zero, one_mul]
          ring
        · left
          simp [hμ]
      have hcl : IsClosed {w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} :=
        (isClosed_eq continuous_fst continuous_const).union
          (isClosed_eq (continuous_const.mul continuous_fst)
            (continuous_const.mul continuous_snd))
      have huniv : ({w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} : Set (ℂ × ℂ)) =
          Set.univ := by
        refine Subset.antisymm (subset_univ _) ?_
        rw [← hΦ_dense.closure_eq]
        exact (hcl.closure_subset_iff).mpr hsub
      have hmem : ((1 : ℂ), (φ₂ x₀ / φ₁ x₀ + 1)) ∈
          ({w : ℂ × ℂ | w.1 = 0 ∨ φ₂ x₀ * w.1 = φ₁ x₀ * w.2} : Set (ℂ × ℂ)) :=
        huniv ▸ mem_univ _
      rcases hmem with h1 | h2
      · simp at h1
      · field_simp [ha] at h2
        exact ha (by linear_combination -h2)
    · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
      let α : ℂ := φ₂ x₀ + (1 / (2 * μ)) * φ₁ x₀
      let V : Set (ℂ × ℂ) := {w : ℂ × ℂ |
        w.1 ≠ 0 ∧ ‖w.2 * φ₁ x₀ - w.1 * α‖ < (1 / (3 * ‖μ‖)) * ‖w.1 * φ₁ x₀‖}
      have hV_open : IsOpen V := by
        refine IsOpen.and (isClosed_singleton.isOpen_compl.preimage continuous_fst) ?_
        exact isOpen_lt
          ((continuous_snd.mul continuous_const).sub (continuous_fst.mul continuous_const)).norm
          (continuous_const.mul (continuous_fst.mul continuous_const).norm)
      have hV_ne : V.Nonempty := by
        refine ⟨(1, α / φ₁ x₀), one_ne_zero, ?_⟩
        have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
        simp only [one_mul, div_mul_cancel₀ _ ha, sub_self, norm_zero]
        positivity
      obtain ⟨_, hw_mem, hw_im⟩ :=
        hΦ_dense.inter_open_nonempty V hV_open hV_ne
      rcases hw_im with ⟨_, ⟨⟨c, k⟩, rfl⟩, rfl⟩
      obtain ⟨hw1_ne, hlt⟩ := hw_mem
      have hc_ne : c ≠ 0 := by
        rintro rfl
        simp [Φ] at hw1_ne
      have ha_pos : 0 < ‖φ₁ x₀‖ := norm_pos_iff.mpr ha
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      rcases k with _ | k
      · dsimp only at hlt
        rw [hΦ_app] at hlt
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, α] at hlt
        have hlhs : c * φ₂ x₀ * φ₁ x₀ - c * φ₁ x₀ * (φ₂ x₀ + 1 / (2 * μ) * φ₁ x₀) =
            -(c * φ₁ x₀ * φ₁ x₀) / (2 * μ) := by
          field_simp [hμ]
          ring
        rw [hlhs, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at hlt
        have hpos : 0 < ‖c‖ * ‖φ₁ x₀‖ * ‖φ₁ x₀‖ := by positivity
        have h1 : 1 / (2 * ‖μ‖) < 1 / (3 * ‖μ‖) := by
          have := div_lt_div_of_pos_right hlt hpos
          field_simp [hpos.ne'] at this ⊢
          exact this
        exact not_lt_of_gt h1 (one_div_lt_one_div_of_lt (by positivity) (by linarith))
      · dsimp only at hlt
        rw [hΦ_app] at hlt
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, α] at hlt
        have hlhs : c * (μ ^ (k + 1) * φ₂ x₀ + ((k : ℂ) + 1) * μ ^ k * φ₁ x₀) * φ₁ x₀ -
            c * (μ ^ (k + 1) * φ₁ x₀) * (φ₂ x₀ + 1 / (2 * μ) * φ₁ x₀) =
            (c * μ ^ k * φ₁ x₀ * φ₁ x₀) * (((k : ℂ) + 1) - 1 / 2) := by
          rw [pow_succ']
          field_simp [hμ]
          ring
        have hrhs : c * (μ ^ (k + 1) * φ₁ x₀) * φ₁ x₀ =
            (c * μ ^ k * φ₁ x₀ * φ₁ x₀) * μ := by
          rw [pow_succ']
          ring
        rw [hlhs, hrhs] at hlt
        simp only [norm_mul, norm_pow] at hlt
        have hpow_pos : 0 < ‖c‖ * ‖μ‖ ^ k * ‖φ₁ x₀‖ * ‖φ₁ x₀‖ := by positivity
        have h1 : ‖((k : ℂ) + 1) - 1 / 2‖ < (1 / (3 * ‖μ‖)) * ‖μ‖ := by
          have := div_lt_div_of_pos_right hlt hpow_pos
          field_simp [hpow_pos.ne'] at this ⊢
          exact this
        have h2 : (1 / (3 * ‖μ‖)) * ‖μ‖ = 1 / 3 := by
          field_simp [hμ_pos.ne']
        have h3 : (1 / 2 : ℝ) ≤ ‖((k : ℂ) + 1) - 1 / 2‖ := by
          have hre : (((k : ℂ) + 1) - 1 / 2).re = (k : ℝ) + 1 / 2 := by
            simp; ring
          calc (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
                rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
            _ = |(((k : ℂ) + 1) - 1 / 2).re| := by rw [hre]
            _ ≤ ‖((k : ℂ) + 1) - 1 / 2‖ := Complex.abs_re_le_norm _
        linarith

/-- **Hilden–Wallen obstruction (`\cite{HW}`)**: no continuous linear operator on a
finite-dimensional complex normed space of dimension $\ge 2$ is supercyclic
(Remark 2.2(1)). -/
theorem not_isSupercyclic_of_two_le_finrank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (hdim : 2 ≤ Module.finrank ℂ X) (T : X →L[ℂ] X) :
    ¬ IsSupercyclic T := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  intro ⟨x₀, hx₀⟩
  let A : Module.End ℂ (Module.Dual ℂ X) := T.toLinearMap.dualMap
  have hfin_dual : Module.finrank ℂ (Module.Dual ℂ X) = Module.finrank ℂ X :=
    Subspace.dual_finrank_eq
  have hnt_dual : Nontrivial (Module.Dual ℂ X) :=
    Module.finrank_pos_iff.mp (hfin_dual ▸ (by omega : 0 < Module.finrank ℂ X))
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue A
  obtain ⟨⟨φ₁, hφ₁_mem⟩, hφ₁_ne_sub⟩ := Submodule.nonzero_mem_of_bot_lt
    (bot_lt_iff_ne_bot.mpr (show Module.End.eigenspace A μ₁ ≠ ⊥ from hμ₁))
  have hφ₁_ne : φ₁ ≠ 0 := fun h ↦ hφ₁_ne_sub (Subtype.ext h)
  rw [Module.End.mem_eigenspace_iff] at hφ₁_mem
  let L₁ : Submodule ℂ (Module.Dual ℂ X) := Submodule.span ℂ {φ₁}
  have hL₁_inv : ∀ ψ ∈ L₁, A ψ ∈ L₁ := by
    intro ψ hψ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [map_smul, hφ₁_mem]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  let Q := (Module.Dual ℂ X) ⧸ L₁
  have hfin_L₁ : Module.finrank ℂ L₁ = 1 := finrank_span_singleton hφ₁_ne
  have hfin_Q : Module.finrank ℂ Q + 1 = Module.finrank ℂ (Module.Dual ℂ X) := by
    have h := Submodule.finrank_quotient_add_finrank L₁
    dsimp only [Q]
    omega
  have hnt_Q : Nontrivial Q := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ Q)
  let Abar : Module.End ℂ Q := Submodule.mapQ L₁ L₁ A fun ψ hψ ↦ hL₁_inv ψ hψ
  obtain ⟨μ₂, hμ₂⟩ := Module.End.exists_eigenvalue Abar
  obtain ⟨⟨q₂, hq₂_mem⟩, hq₂_ne_sub⟩ := Submodule.nonzero_mem_of_bot_lt
    (bot_lt_iff_ne_bot.mpr (show Module.End.eigenspace Abar μ₂ ≠ ⊥ from hμ₂))
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ hq₂_ne_sub (Subtype.ext h)
  rw [Module.End.mem_eigenspace_iff] at hq₂_mem
  obtain ⟨φ₂, rfl⟩ := Submodule.Quotient.mk_surjective L₁ q₂
  have hdiff_mem : A φ₂ - μ₂ • φ₂ ∈ L₁ := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    exact sub_eq_zero.mpr hq₂_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff_mem
  have hAφ₂ : A φ₂ = μ₂ • φ₂ + c • φ₁ := eq_add_of_sub_eq' hc.symm
  have hlin_indep : LinearIndependent ℂ ![φ₁, φ₂] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
    have hb : b = 0 := by
      by_contra hb0
      have hφ₂_in : φ₂ ∈ L₁ := by
        have heq : φ₂ = (-b⁻¹ * a) • φ₁ := by
          have h1 : b • φ₂ = (-a) • φ₁ := by
            calc b • φ₂ = (a • φ₁ + b • φ₂) - a • φ₁ := by abel
              _ = 0 - a • φ₁ := by rw [hab]
              _ = (-a) • φ₁ := by simp
          calc φ₂ = b⁻¹ • (b • φ₂) := by rw [inv_smul_smul₀ hb0]
            _ = b⁻¹ • ((-a) • φ₁) := by rw [h1]
            _ = (-b⁻¹ * a) • φ₁ := by rw [smul_smul]; ring_nf
        exact Submodule.mem_span_singleton.mpr ⟨-b⁻¹ * a, heq.symm⟩
      exact hq₂_ne ((Submodule.Quotient.mk_eq_zero L₁).mpr hφ₂_in)
    subst hb
    simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hφ₁_ne, rfl⟩
  have hsurj_of : ∀ (ψ₁ ψ₂ : Module.Dual ℂ X), LinearIndependent ℂ ![ψ₁, ψ₂] →
      Function.Surjective fun x : X ↦ (ψ₁.toContinuousLinearMap x, ψ₂.toContinuousLinearMap x) := by
    intro ψ₁ ψ₂ hli
    let M : X →ₗ[ℂ] (ℂ × ℂ) := LinearMap.prod ψ₁ ψ₂
    change Function.Surjective M
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hdual_inj : Function.Injective (fun p : ℂ × ℂ ↦ p.1 • ψ₁ + p.2 • ψ₂) := by
      intro p q hpq
      have h0 : (p.1 - q.1) • ψ₁ + (p.2 - q.2) • ψ₂ = 0 := by
        calc (p.1 - q.1) • ψ₁ + (p.2 - q.2) • ψ₂
            = (p.1 • ψ₁ + p.2 • ψ₂) - (q.1 • ψ₁ + q.2 • ψ₂) := by
              rw [sub_smul, sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hpq
      have hp := LinearIndependent.pair_iff.mp hli (p.1 - q.1) (p.2 - q.2) h0
      exact Prod.ext (sub_eq_zero.mp hp.1) (sub_eq_zero.mp hp.2)
    have hrange_fin : Module.finrank ℂ (LinearMap.range M) = 2 := by
      apply le_antisymm
      · simpa using Submodule.finrank_le (LinearMap.range M)
      · by_contra hlt2
        have hlt : Module.finrank ℂ (LinearMap.range M) < 2 := by omega
        have hdual_lt : Module.finrank ℂ (Module.Dual ℂ (LinearMap.range M)) <
            Module.finrank ℂ (Module.Dual ℂ (ℂ × ℂ)) := by
          rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
          simp [hlt]
        let res : Module.Dual ℂ (ℂ × ℂ) →ₗ[ℂ] Module.Dual ℂ (LinearMap.range M) :=
          (LinearMap.range M).subtype.dualMap
        have hker_ne : LinearMap.ker res ≠ ⊥ := by
          intro hker_bot
          have hrk := LinearMap.finrank_range_add_finrank_ker res
          rw [hker_bot, finrank_bot, add_zero] at hrk
          have hle := Submodule.finrank_le (LinearMap.range res)
          omega
        obtain ⟨⟨α, hα_ker_mem⟩, hα_ne_sub⟩ := Submodule.nonzero_mem_of_bot_lt
          (bot_lt_iff_ne_bot.mpr hker_ne)
        have hα_ker : res α = 0 := LinearMap.mem_ker.mp hα_ker_mem
        have hα_ne : α ≠ 0 := fun h ↦ hα_ne_sub (Subtype.ext h)
        let p : ℂ × ℂ := (α (1, 0), α (0, 1))
        have hp_ne : p ≠ 0 := by
          intro hp0
          apply hα_ne
          refine LinearMap.ext fun ⟨z₁, z₂⟩ ↦ ?_
          have hz : (z₁, z₂) = z₁ • (1, 0) + z₂ • (0, 1) := by ext <;> simp
          rw [hz, map_add, map_smul, map_smul]
          simp [p] at hp0
          simp [hp0.1, hp0.2]
        have hzero : p.1 • ψ₁ + p.2 • ψ₂ = 0 := by
          ext x
          have hmem : α (M x) = 0 :=
            LinearMap.congr_fun hα_ker ⟨M x, LinearMap.mem_range_self M x⟩
          have hMx : M x = ψ₁ x • (1, 0) + ψ₂ x • (0, 1) := by ext <;> simp [M]
          rw [hMx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmem
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.zero_apply, p]
          linear_combination hmem
        exact hp_ne (hdual_inj (hzero.trans (by simp)))
    simp [hrange_fin]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [zero_smul, add_zero] at hAφ₂
    exact not_dense_range_two_coord_of_eigen
      (fun x ↦ by simpa [A] using LinearMap.congr_fun hφ₁_mem x)
      (fun x ↦ by simpa [A] using LinearMap.congr_fun hAφ₂ x)
      (hsurj_of φ₁ φ₂ hlin_indep) x₀ hx₀
  · by_cases hμ_eq : μ₂ = μ₁
    · subst hμ_eq
      let ψ₁ : Module.Dual ℂ X := c • φ₁
      have hψ₁ : ∀ x : X, ψ₁.toContinuousLinearMap (T x) = μ₂ * ψ₁.toContinuousLinearMap x :=
        fun x ↦ by
          have h1 := LinearMap.congr_fun hφ₁_mem x
          simp only [A, LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe,
            LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_eq_mul, ψ₁] at h1 ⊢
          calc c * φ₁ (T x) = c * (μ₂ * φ₁ x) := by rw [h1]
            _ = μ₂ * (c * φ₁ x) := by ring
      have hψ₂ : ∀ x : X,
          φ₂.toContinuousLinearMap (T x) =
            μ₂ * φ₂.toContinuousLinearMap x + ψ₁.toContinuousLinearMap x := fun x ↦ by
        have h2 := LinearMap.congr_fun hAφ₂ x
        simpa [A, ψ₁] using h2
      have hli' : LinearIndependent ℂ ![ψ₁, φ₂] := by
        refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
        have h := LinearIndependent.pair_iff.mp hlin_indep (a * c) b (by
          simpa [ψ₁, mul_smul] using hab)
        exact ⟨(mul_eq_zero.mp h.1).resolve_right hc0, h.2⟩
      exact not_dense_range_two_coord_of_jordan hψ₁ hψ₂ (hsurj_of ψ₁ φ₂ hli') x₀ hx₀
    · let d : ℂ := c / (μ₂ - μ₁)
      let φ₂' : Module.Dual ℂ X := φ₂ + d • φ₁
      have hφ₂' : ∀ x : X,
          φ₂'.toContinuousLinearMap (T x) = μ₂ * φ₂'.toContinuousLinearMap x := fun x ↦ by
        have h1 := LinearMap.congr_fun hφ₁_mem x
        have h2 := LinearMap.congr_fun hAφ₂ x
        simp only [A, LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe,
          LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, φ₂'] at h1 h2 ⊢
        have hd : d * μ₁ - μ₂ * d + c = 0 := by
          dsimp [d]
          field_simp [sub_ne_zero.mpr hμ_eq]
          ring
        calc φ₂ (T x) + d * φ₁ (T x) = (μ₂ * φ₂ x + c * φ₁ x) + d * (μ₁ * φ₁ x) := by rw [h2, h1]
          _ = μ₂ * (φ₂ x + d * φ₁ x) + (d * μ₁ - μ₂ * d + c) * φ₁ x := by ring
          _ = μ₂ * (φ₂ x + d * φ₁ x) := by rw [hd, zero_mul, add_zero]
      have hli' : LinearIndependent ℂ ![φ₁, φ₂'] := by
        refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
        have hab' : (a + b * d) • φ₁ + b • φ₂ = 0 := by
          calc (a + b * d) • φ₁ + b • φ₂ = a • φ₁ + b • (φ₂ + d • φ₁) := by
                rw [add_smul, mul_smul, smul_add]; abel
            _ = 0 := hab
        obtain ⟨ha_eq, hb_eq⟩ := LinearIndependent.pair_iff.mp hlin_indep (a + b * d) b hab'
        subst hb_eq
        simp only [zero_mul, add_zero] at ha_eq
        exact ⟨ha_eq, rfl⟩
      exact not_dense_range_two_coord_of_eigen
        (fun x ↦ by simpa [A] using LinearMap.congr_fun hφ₁_mem x)
        hφ₂' (hsurj_of φ₁ φ₂' hli') x₀ hx₀

end FiniteDimSupercyclicityObstruction

section BasicImplicationsAndKronecker

/-- Every hypercyclic operator is supercyclic. -/
theorem isSupercyclic_of_isHypercyclic {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {T : X →L[ℂ] X} (hT : Dynamics.IsHypercyclic T) :
    IsSupercyclic T := by
  obtain ⟨x, hx⟩ := Dynamics.isHypercyclic_iff.mp hT
  refine isSupercyclic_iff.mpr ⟨x, isSupercyclicVector_iff.mpr (dense_iff_inter_open.mpr ?_)⟩
  intro U hU hUne
  obtain ⟨_, hyU, n, rfl⟩ := (Dynamics.isHypercyclicVector_iff.mp hx).inter_open_nonempty U hU hUne
  exact ⟨(T ^ n) x, hyU, ⟨1, n⟩, by simp⟩

/-- Every hypercyclic operator on a Hausdorff complex topological vector space is recurrent. -/
theorem isRecurrentOperator_of_isHypercyclic {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [T2Space X] [ContinuousAdd X] [ContinuousSMul ℂ X] {T : X →L[ℂ] X}
    (hT : Dynamics.IsHypercyclic T) :
    IsRecurrentOperator T := by
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  by_cases hnt : Nontrivial X
  · have : PerfectSpace X := perfectSpace_of_module ℂ X
    have htr := Dynamics.IsHypercyclic.isTopologicallyTransitive_of_perfectSpace hT
    have hU'ne : (U \ {x}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hUeq : U = {x} := Subset.antisymm hempty (singleton_subset_iff.mpr hxU)
      have hopenx : IsOpen ({x} : Set X) := hUeq ▸ hU
      apply (PerfectSpace.not_isolated x).ne
      rw [nhdsWithin, inf_principal_eq_bot, compl_compl]
      exact hopenx.mem_nhds rfl
    obtain ⟨z₀, hz₀U, hz₀_ne⟩ := hU'ne
    obtain ⟨W₁, W₂, hW₁, hW₂, hxW₁, hz₀W₂, hdisj⟩ :=
      t2_separation (Ne.symm (mem_singleton_iff.not.mp hz₀_ne))
    let V₁ : Set X := U ∩ W₁
    let V₂ : Set X := U ∩ W₂
    have hV₁ : IsOpen V₁ := hU.inter hW₁
    have hV₂ : IsOpen V₂ := hU.inter hW₂
    have hV₁ne : V₁.Nonempty := ⟨x, hxU, hxW₁⟩
    have hV₂ne : V₂.Nonempty := ⟨z₀, hz₀U, hz₀W₂⟩
    obtain ⟨n, y, ⟨z, hzV₁, hzy⟩, hyV₂⟩ :=
      (Dynamics.isTopologicallyTransitive_clm_iff T).mp htr V₁ V₂ hV₁ hV₁ne hV₂ hV₂ne
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have hn : n = 0 := by omega
      subst hn
      simp only [pow_zero, one_apply_eq_self] at hzy
      subst hzy
      exact Set.disjoint_left.mp hdisj hzV₁.2 hyV₂.2
    exact ⟨n, hn1, y, ⟨z, hzV₁.1, hzy⟩, hyV₂.1⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨1, le_rfl, x, ⟨x, hxU, Subsingleton.elim _ x⟩, hxU⟩

/-- Every recurrent operator is super-recurrent (Remark 2.2(2)). -/
theorem IsRecurrentOperator.isSuperRecurrent {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {T : X →L[ℂ] X} (hT : IsRecurrentOperator T) :
    IsSuperRecurrent T := by
  intro U hU hUne
  obtain ⟨n, hn, y, ⟨x, hxU, hxy⟩, hyU⟩ := hT U hU hUne
  exact ⟨n, hn, 1, y, ⟨x, hxU, by simpa using hxy⟩, hyU⟩

/-- Every nonzero supercyclic operator on a complex normed space is super-recurrent
(Remark 2.2(1)). -/
theorem IsSupercyclic.isSuperRecurrent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} (hT : IsSupercyclic T) (hT0 : T ≠ 0) :
    IsSuperRecurrent T := by
  classical
  obtain ⟨x₀, hx₀⟩ := isSupercyclic_iff.mp hT
  intro U hU hUne
  by_cases h0U : (0 : X) ∈ U
  · obtain ⟨y, hyU⟩ := hUne
    exact ⟨1, le_rfl, 0, 0, ⟨y, hyU, by simp⟩, h0U⟩
  · obtain ⟨_, hyU, ⟨c₁, n₁⟩, rfl⟩ := hx₀.inter_open_nonempty U hU hUne
    have hc₁ : c₁ ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hyU
      exact h0U hyU
    let L : Submodule ℂ X :=
      Submodule.span ℂ ((Finset.range (n₁ + 1)).image fun k ↦ (T ^ k) x₀)
    have hL_fin : Module.Finite ℂ L :=
      FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
    have hL_closed : IsClosed (L : Set X) := L.isClosed_of_finiteDimensional
    by_cases hLU : U ⊆ (L : Set X)
    · have hL_top : L = ⊤ := by
        obtain ⟨y, hyU'⟩ := hUne
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU'
        rw [eq_top_iff]
        intro v _
        by_cases hv : v = 0
        · subst hv; exact L.zero_mem
        · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let t : ℂ := ((r / (2 * ‖v‖) : ℝ) : ℂ)
          have ht_ne : t ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have hmem : y + t • v ∈ Metric.ball y r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            calc r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
              _ < r := half_lt_self hr
          have hv_in : t • v ∈ L := by
            have h1 := hLU (hball hmem)
            have h2 := hLU hyU'
            simpa using L.sub_mem h1 h2
          simpa [ht_ne] using L.smul_mem t⁻¹ hv_in
      have hfin_X : FiniteDimensional ℂ X := by
        have : Module.Finite ℂ (⊤ : Submodule ℂ X) := hL_top ▸ hL_fin
        exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
      have hfin_le : Module.finrank ℂ X ≤ 1 := by
        by_contra hgt
        exact not_isSupercyclic_of_two_le_finrank (by omega) T hT
      have hfin_eq : Module.finrank ℂ X = 1 := by
        have hpos : 0 < Module.finrank ℂ X :=
          Module.finrank_pos_iff.mpr ⟨⟨c₁ • (T ^ n₁) x₀, 0, fun h0 ↦ h0U (h0 ▸ hyU)⟩⟩
        omega
      -- In dimension 1 with T ≠ 0, T is bijective (every nonzero vector spans X)
      have hker : LinearMap.ker T.toLinearMap = ⊥ := by
        by_contra hker_ne
        obtain ⟨v, hv_ker, hv0⟩ := (Submodule.ne_bot_iff _).mp hker_ne
        have hpos : 0 < Module.finrank ℂ (LinearMap.ker T.toLinearMap) :=
          Module.finrank_pos_iff.mpr
            ⟨⟨⟨v, hv_ker⟩, 0, fun h0 ↦ hv0 (congrArg Subtype.val h0)⟩⟩
        have hle := Submodule.finrank_le (LinearMap.ker T.toLinearMap)
        have htop : LinearMap.ker T.toLinearMap = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by omega)
        apply hT0
        ext x
        have hx : x ∈ LinearMap.ker T.toLinearMap := htop ▸ Submodule.mem_top
        exact LinearMap.mem_ker.mp hx
      have hsurj : Function.Surjective T :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
      obtain ⟨y, hyU'⟩ := hUne
      have hy_ne : y ≠ 0 := fun h ↦ h0U (h ▸ hyU')
      obtain ⟨z, hTz⟩ := hsurj y
      have hspan_top : Submodule.span ℂ {z} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_singleton fun hz0 ↦ hy_ne (by rw [← hTz, hz0, map_zero]), hfin_eq])
      have hy_mem : y ∈ Submodule.span ℂ {z} := hspan_top ▸ Submodule.mem_top
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hy_mem
      have hα_ne : α ≠ 0 := by
        rintro rfl
        simp at hα
        exact hy_ne hα.symm
      -- z = α⁻¹ • y and T y = T (α • z) = α • T z = α • y
      have hTy : T y = α • y := by
        calc T y = T (α • z) := by rw [hα]
          _ = α • T z := T.map_smul α z
          _ = α • y := by rw [hTz]
      refine ⟨1, le_rfl, α⁻¹, y, ⟨y, hyU', ?_⟩, hyU'⟩
      simp [pow_one, hTy, inv_smul_smul₀ hα_ne]
    · have hUL_open : IsOpen (U \ (L : Set X)) := hU.sdiff hL_closed
      have hUL_ne : (U \ (L : Set X)).Nonempty := Set.sdiff_nonempty.mpr hLU
      obtain ⟨_, ⟨hwU, hwL⟩, ⟨c₂, n₂⟩, rfl⟩ := hx₀.inter_open_nonempty _ hUL_open hUL_ne
      have hn_gt : n₁ < n₂ := by
        by_contra hle
        apply hwL
        refine L.smul_mem c₂ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n₂, (Finset.mem_range (n := n₁ + 1)).mpr (by omega), rfl⟩)
      refine ⟨n₂ - n₁, by omega, c₂ * c₁⁻¹, c₂ • (T ^ n₂) x₀, ?_, hwU⟩
      refine ⟨c₁ • (T ^ n₁) x₀, hyU, ?_⟩
      have hpow : (T ^ (n₂ - n₁)) ((T ^ n₁) x₀) = (T ^ n₂) x₀ := by
        rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hn_gt.le]
      calc (c₂ * c₁⁻¹) • (T ^ (n₂ - n₁)) (c₁ • (T ^ n₁) x₀)
          = (c₂ * c₁⁻¹ * c₁) • (T ^ (n₂ - n₁)) ((T ^ n₁) x₀) := by
              rw [map_smul, smul_smul]
        _ = c₂ • (T ^ n₂) x₀ := by rw [mul_assoc, inv_mul_cancel₀ hc₁, mul_one, hpow]

/-- Every supercyclic operator on an infinite-dimensional complex normed space is
super-recurrent. -/
theorem IsSupercyclic.isSuperRecurrent_of_infiniteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hinf : ¬ FiniteDimensional ℂ X) {T : X →L[ℂ] X} (hT : IsSupercyclic T) :
    IsSuperRecurrent T := by
  refine hT.isSuperRecurrent fun hT0 ↦ ?_
  obtain ⟨x₀, hx₀⟩ := isSupercyclic_iff.mp hT
  have hsub : (Set.range fun p : ℂ × ℕ ↦ p.1 • (T ^ p.2) x₀) ⊆
      (Submodule.span ℂ {x₀} : Set X) := by
    rintro _ ⟨⟨c, k⟩, rfl⟩
    rcases k with _ | k
    · exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · simp [hT0]
  have hcl : IsClosed (Submodule.span ℂ {x₀} : Set X) :=
    (Submodule.span ℂ {x₀}).isClosed_of_finiteDimensional
  have huniv : (Submodule.span ℂ {x₀} : Set X) = Set.univ := by
    refine Subset.antisymm (subset_univ _) ?_
    rw [← hx₀.closure_eq]
    exact hcl.closure_subset_iff.mpr hsub
  have hfin : FiniteDimensional ℂ X := by
    have htop : Submodule.span ℂ {x₀} = ⊤ := SetLike.ext' huniv
    have hmf : Module.Finite ℂ (⊤ : Submodule ℂ X) := htop ▸ inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  exact hinf hfin

private lemma norm_exp_real_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * Complex.I)
  have hf : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt f (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
    convert (Complex.hasDerivAt_exp ((s : ℂ) * Complex.I)).scomp s h1 using 1
    · rfl
    · rw [smul_eq_mul, mul_comm]
  have hbound : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := by
    intro s _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt) hbound (convex_uIcc 0 t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [f, Real.norm_eq_abs] using hmvt

private lemma exists_pos_pow_norm_sub_one_le {ι : Type*} [Finite ι] (w : ι → ℂ)
    (hw : ∀ i : ι, ‖w i‖ = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ i : ι, ‖(w i) ^ d - 1‖ ≤ 2 * Real.pi / (N : ℝ) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  let y : ι → ℝ := fun i ↦ Complex.arg (w i) / (2 * Real.pi)
  have hw_exp : ∀ (i : ι) (m : ℕ),
      (w i) ^ m = Complex.exp (2 * Real.pi * ((m : ℝ) * y i) * Complex.I) := by
    intro i m
    have h1 : w i = Complex.exp (2 * Real.pi * (y i : ℂ) * Complex.I) := by
      have harg := Complex.norm_mul_exp_arg_mul_I (w i)
      rw [hw i, Complex.ofReal_one, one_mul] at harg
      have hy : (2 * Real.pi : ℂ) * (y i : ℂ) = (Complex.arg (w i) : ℂ) := by
        dsimp [y]
        push_cast
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero]
        exact mul_div_cancel₀ _ hpi
      rw [hy]
      exact harg.symm
    rw [h1, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let box : Fin (N ^ Fintype.card ι + 1) → (ι → Fin N) := fun k i ↦
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k.1 : ℝ) * y i)),
      (Nat.floor_lt (mul_nonneg hN_pos.le (Int.fract_nonneg _))).mpr
        (by nlinarith [Int.fract_lt_one ((k.1 : ℝ) * y i)])⟩
  have hcard : Fintype.card (ι → Fin N) < Fintype.card (Fin (N ^ Fintype.card ι + 1)) := by
    simp
  obtain ⟨a, b, hab, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hval_ne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hpair : ∀ (u v : Fin (N ^ Fintype.card ι + 1)), u.1 < v.1 → box u = box v →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ i : ι, ‖(w i) ^ d - 1‖ ≤ 2 * Real.pi / (N : ℝ) := by
    intro u v huv hbuv
    refine ⟨v.1 - u.1, by omega, fun i ↦ ?_⟩
    have hi := congrArg Fin.val (congrFun hbuv i)
    dsimp [box] at hi
    have hfl_u : ((Nat.floor ((N : ℝ) * Int.fract ((u.1 : ℝ) * y i)) : ℕ) : ℝ) ≤
        (N : ℝ) * Int.fract ((u.1 : ℝ) * y i) :=
      Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hlt_u : (N : ℝ) * Int.fract ((u.1 : ℝ) * y i) <
        ((Nat.floor ((N : ℝ) * Int.fract ((u.1 : ℝ) * y i)) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl_v : ((Nat.floor ((N : ℝ) * Int.fract ((v.1 : ℝ) * y i)) : ℕ) : ℝ) ≤
        (N : ℝ) * Int.fract ((v.1 : ℝ) * y i) :=
      Nat.floor_le (mul_nonneg hN_pos.le (Int.fract_nonneg _))
    have hlt_v : (N : ℝ) * Int.fract ((v.1 : ℝ) * y i) <
        ((Nat.floor ((N : ℝ) * Int.fract ((v.1 : ℝ) * y i)) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hi] at hfl_u hlt_u
    have habs_N : |(N : ℝ) * Int.fract ((v.1 : ℝ) * y i) -
        (N : ℝ) * Int.fract ((u.1 : ℝ) * y i)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have habs_fract :
        |Int.fract ((v.1 : ℝ) * y i) - Int.fract ((u.1 : ℝ) * y i)| ≤ 1 / (N : ℝ) := by
      have heq : (N : ℝ) * (Int.fract ((v.1 : ℝ) * y i) - Int.fract ((u.1 : ℝ) * y i)) =
          (N : ℝ) * Int.fract ((v.1 : ℝ) * y i) - (N : ℝ) * Int.fract ((u.1 : ℝ) * y i) := by
        ring
      rw [← mul_le_mul_iff_of_pos_left hN_pos, ← abs_of_pos hN_pos, ← abs_mul, heq]
      have h1 : |(N : ℝ)| * (1 / |(N : ℝ)|) = 1 := by
        rw [abs_of_pos hN_pos]
        exact mul_one_div_cancel hN_pos.ne'
      linarith
    let m : ℤ := ⌊(v.1 : ℝ) * y i⌋ - ⌊(u.1 : ℝ) * y i⌋
    have hdiff_eq : ((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ) =
        Int.fract ((v.1 : ℝ) * y i) - Int.fract ((u.1 : ℝ) * y i) := by
      rw [Nat.cast_sub huv.le]
      dsimp only [m]
      rw [Int.fract, Int.fract]
      push_cast
      ring
    have hexp_eq : (w i) ^ (v.1 - u.1) =
        Complex.exp (2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)) * Complex.I) := by
      rw [hw_exp i (v.1 - u.1)]
      have hsplit : (2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i) * Complex.I : ℂ) =
          (2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)) * Complex.I : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq]
    have hreal : (2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)) * Complex.I : ℂ) =
        (((2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hreal]
    calc ‖Complex.exp (((2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)) : ℝ) : ℂ) *
            Complex.I) - 1‖
        ≤ |2 * Real.pi * (((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ))| :=
          norm_exp_real_mul_I_sub_one_le _
      _ = 2 * Real.pi * |((v.1 - u.1 : ℕ) : ℝ) * y i - (m : ℝ)| := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * (1 / (N : ℝ)) := by
          rw [hdiff_eq]
          exact mul_le_mul_of_nonneg_left habs_fract Real.two_pi_pos.le
      _ = 2 * Real.pi / (N : ℝ) := by ring
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hpair a b hlt hbox
  · exact hpair b a hgt hbox.symm

/-- **Simultaneous Kronecker/Dirichlet approximation**: given a finite family of unimodular complex
numbers $(z_i)_{i \in \iota}$ ($|z_i| = 1$), there exists a strictly increasing sequence
$(k_n)_{n \in \mathbb{N}}$ of positive integers ($k_n \ge 1$) such that $z_i^{k_n} \to 1$ as
$n \to \infty$ for every $i \in \iota$. -/
theorem exists_strictMono_tendsto_pow_one {ι : Type*} [Finite ι] (z : ι → ℂ)
    (hz : ∀ i : ι, ‖z i‖ = 1) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n : ℕ, 1 ≤ k n) ∧
      ∀ i : ι, Tendsto (fun n : ℕ ↦ (z i) ^ k n) atTop (nhds 1) := by
  have hstep : ∀ (n prev : ℕ), ∃ d : ℕ, prev < d ∧ 1 ≤ d ∧
      ∀ i : ι, ‖(z i) ^ d - 1‖ ≤ 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    intro n prev
    obtain ⟨q, hq1, hq⟩ := exists_pos_pow_norm_sub_one_le
      (fun i ↦ (z i) ^ (prev + 1)) (fun i ↦ by rw [norm_pow, hz i, one_pow])
      (N := n + 1) (by omega)
    refine ⟨(prev + 1) * q, ?_, ?_, fun i ↦ ?_⟩
    · nlinarith
    · nlinarith
    · rw [pow_mul]
      exact hq i
  let k : ℕ → ℕ := fun n ↦
    Nat.rec (Classical.choose (hstep 0 0)) (fun m prev ↦ Classical.choose (hstep (m + 1) prev)) n
  have hk0 := Classical.choose_spec (hstep 0 0)
  have hks : ∀ m : ℕ, k m < k (m + 1) ∧ 1 ≤ k (m + 1) ∧
      ∀ i : ι, ‖(z i) ^ k (m + 1) - 1‖ ≤ 2 * Real.pi / ((m + 2 : ℕ) : ℝ) :=
    fun m ↦ Classical.choose_spec (hstep (m + 1) (k m))
  have hmono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ (hks m).1
  have hpos : ∀ n : ℕ, 1 ≤ k n
    | 0 => hk0.2.1
    | m + 1 => (hks m).2.1
  refine ⟨k, hmono, hpos, fun i ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦ (2 * Real.pi) / ((n : ℝ) + 1))
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rcases n with _ | m
    · convert hk0.2.2 i using 2
      norm_num
    · convert (hks m).2.2 i using 2
      push_cast
      ring
  · have hlim : Tendsto (fun n : ℕ ↦ (2 * Real.pi) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Nat.cast_add, Nat.cast_one] using hlim

end BasicImplicationsAndKronecker

section DiagonalExamplesAndDiagram

/-- Diagonal multiplication operator on `EuclideanSpace ℂ (Fin n)` with eigenvalues `d`. -/
noncomputable def diagEuclideanCLM {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin n ↦ d i • ContinuousLinearMap.proj i).comp
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
lemma diagEuclideanCLM_apply {n : ℕ} (d : Fin n → ℂ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagEuclideanCLM d x i = d i * x i :=
  rfl

lemma diagEuclideanCLM_pow_apply {n : ℕ} (d : Fin n → ℂ) (k : ℕ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (diagEuclideanCLM d ^ k) x i = d i ^ k * x i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, diagEuclideanCLM_apply, ih]
    ring

/-- **Remark 2.2(1) positive example**: on $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`),
every diagonal operator $T(x_1,\dots,x_n) = (\lambda_1 x_1, \dots, \lambda_n x_n)$ whose
eigenvalues all have the same strictly positive modulus $|\lambda_i| = R > 0$ is super-recurrent. -/
theorem isSuperRecurrent_diagEuclidean {n : ℕ} (d : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hd : ∀ i : Fin n, ‖d i‖ = R) :
    IsSuperRecurrent (diagEuclideanCLM d) := by
  let z : Fin n → ℂ := fun i ↦ ((R : ℂ)⁻¹) * d i
  have hz : ∀ i : Fin n, ‖z i‖ = 1 := fun i ↦ by
    dsimp [z]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, hd i,
      inv_mul_cancel₀ hR.ne']
  obtain ⟨k, hmono, hk1, hlim⟩ := exists_strictMono_tendsto_pow_one z hz
  let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
  have hvec : ∀ x : EuclideanSpace ℂ (Fin n),
      Tendsto (fun m : ℕ ↦ ((R : ℂ)⁻¹ ^ k m) • (diagEuclideanCLM d ^ k m) x) atTop (nhds x) := by
    intro x
    have hcoord : Tendsto
        (fun m : ℕ ↦ fun i : Fin n ↦ (((R : ℂ)⁻¹ ^ k m) • (diagEuclideanCLM d ^ k m) x) i)
        atTop (nhds (WithLp.ofLp x)) := by
      rw [tendsto_pi_nhds]
      intro i
      have hcoord_i : (fun m : ℕ ↦ (((R : ℂ)⁻¹ ^ k m) • (diagEuclideanCLM d ^ k m) x) i) =
          fun m : ℕ ↦ (z i) ^ k m * x i := by
        ext m
        simp only [WithLp.ofLp_smul, Pi.smul_apply, diagEuclideanCLM_pow_apply, smul_eq_mul, z,
          mul_pow]
        ring
      rw [hcoord_i]
      simpa using (hlim i).mul_const (x i)
    exact e.continuous.tendsto (WithLp.ofLp x) |>.comp hcoord
  intro U hU ⟨x, hxU⟩
  have hopen_mem : ∀ᶠ m in atTop,
      ((R : ℂ)⁻¹ ^ k m) • (diagEuclideanCLM d ^ k m) x ∈ U :=
    (hvec x).eventually (hU.mem_nhds hxU)
  obtain ⟨m, hm⟩ := hopen_mem.exists
  exact ⟨k m, hk1 m, (R : ℂ)⁻¹ ^ k m, _, ⟨x, hxU, rfl⟩, hm⟩

/-- **Remark 2.2(2) recurrence characterization**: on $\mathbb{C}^n$ ($n \ge 1$), a
diagonal operator with $|\lambda_i| = R > 0$ is recurrent if and only if $R = 1$. -/
theorem isRecurrentOperator_diagEuclidean_iff {n : ℕ} [NeZero n] (d : Fin n → ℂ) {R : ℝ}
    (hR : 0 < R) (hd : ∀ i : Fin n, ‖d i‖ = R) :
    IsRecurrentOperator (diagEuclideanCLM d) ↔ R = 1 := by
  constructor
  · intro hrec
    by_contra hR1
    let i₀ : Fin n := 0
    let x₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℂ) else 0)
    let δ : ℝ := |R - 1| / (R + 2)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have : 0 < |R - 1| := abs_pos.mpr (sub_ne_zero.mpr hR1)
      positivity
    obtain ⟨k, hk1, y, ⟨x, hx_ball, rfl⟩, hy_ball⟩ :=
      hrec (Metric.ball x₀ δ) Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hδ_pos⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx_ball hy_ball
    have hx_coord : ‖x i₀ - 1‖ < δ := by
      have hle : ‖x i₀ - x₀ i₀‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i₀
      simpa [x₀, i₀] using lt_of_le_of_lt hle hx_ball
    have hy_coord : ‖(diagEuclideanCLM d ^ k) x i₀ - 1‖ < δ := by
      have hle : ‖(diagEuclideanCLM d ^ k) x i₀ - x₀ i₀‖ ≤ ‖(diagEuclideanCLM d ^ k) x - x₀‖ :=
        PiLp.norm_apply_le ((diagEuclideanCLM d ^ k) x - x₀) i₀
      simpa [x₀, i₀] using lt_of_le_of_lt hle hy_ball
    rw [diagEuclideanCLM_pow_apply] at hy_coord
    have hx_low : 1 - δ < ‖x i₀‖ := by
      have := norm_sub_norm_le (1 : ℂ) (x i₀)
      rw [norm_one, norm_sub_rev] at this
      linarith
    have hx_high : ‖x i₀‖ < 1 + δ := by
      have := norm_sub_norm_le (x i₀) (1 : ℂ)
      rw [norm_one] at this
      linarith
    have hy_low : 1 - δ < R ^ k * ‖x i₀‖ := by
      have := norm_sub_norm_le (1 : ℂ) (d i₀ ^ k * x i₀)
      rw [norm_one, norm_sub_rev, norm_mul, norm_pow, hd i₀] at this
      linarith
    have hy_high : R ^ k * ‖x i₀‖ < 1 + δ := by
      have := norm_sub_norm_le (d i₀ ^ k * x i₀) (1 : ℂ)
      rw [norm_one, norm_mul, norm_pow, hd i₀] at this
      linarith
    rcases lt_or_gt_of_ne hR1 with hlt1 | hgt1
    · have hpow_le : R ^ k ≤ R := pow_le_of_le_one hR.le hlt1.le (by omega)
      have h1 : R ^ k * ‖x i₀‖ ≤ R * (1 + δ) :=
        mul_le_mul hpow_le hx_high.le (norm_nonneg _) hR.le
      have hδ_eq : δ = (1 - R) / (R + 2) := by
        dsimp [δ]
        rw [abs_of_neg (sub_neg.mpr hlt1)]
        ring
      rw [hδ_eq] at hy_low h1
      have hcontra :
          (1 - (1 - R) / (R + 2)) * (R + 2) < (R * (1 + (1 - R) / (R + 2))) * (R + 2) :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hy_low h1) (by positivity)
      have hl : (1 - (1 - R) / (R + 2)) * (R + 2) = 2 * R + 1 := by
        field_simp
        ring
      have hr : (R * (1 + (1 - R) / (R + 2))) * (R + 2) = 3 * R := by
        field_simp
        ring
      linarith
    · have hpow_ge : R ≤ R ^ k := le_self_pow₀ hgt1.le (by omega)
      have hδ_eq : δ = (R - 1) / (R + 2) := by
        dsimp [δ]
        rw [abs_of_pos (sub_pos.mpr hgt1)]
      have h1_minus_δ : 0 < 1 - δ := by
        rw [hδ_eq, sub_pos, div_lt_one (by positivity)]
        linarith
      have h1 : R * (1 - δ) ≤ R ^ k * ‖x i₀‖ :=
        mul_le_mul hpow_ge hx_low.le h1_minus_δ.le (pow_nonneg hR.le k)
      rw [hδ_eq] at hy_high h1
      have hcontra :
          (R * (1 - (R - 1) / (R + 2))) * (R + 2) < (1 + (R - 1) / (R + 2)) * (R + 2) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hy_high) (by positivity)
      have hl : (R * (1 - (R - 1) / (R + 2))) * (R + 2) = 3 * R := by
        field_simp
        ring
      have hr : (1 + (R - 1) / (R + 2)) * (R + 2) = 2 * R + 1 := by
        field_simp
        ring
      linarith
  · rintro rfl
    obtain ⟨k, hmono, hk1, hlim⟩ := exists_strictMono_tendsto_pow_one d hd
    let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv
    have hvec : ∀ x : EuclideanSpace ℂ (Fin n),
        Tendsto (fun m : ℕ ↦ (diagEuclideanCLM d ^ k m) x) atTop (nhds x) := by
      intro x
      have hcoord : Tendsto (fun m : ℕ ↦ fun i : Fin n ↦ ((diagEuclideanCLM d ^ k m) x) i)
          atTop (nhds (WithLp.ofLp x)) := by
        rw [tendsto_pi_nhds]
        intro i
        have hcoord_i : (fun m : ℕ ↦ ((diagEuclideanCLM d ^ k m) x) i) =
            fun m : ℕ ↦ (d i) ^ k m * x i := by
          ext m
          exact diagEuclideanCLM_pow_apply d (k m) x i
        rw [hcoord_i]
        simpa using (hlim i).mul_const (x i)
      exact e.continuous.tendsto (WithLp.ofLp x) |>.comp hcoord
    intro U hU ⟨x, hxU⟩
    obtain ⟨m, hm⟩ := ((hvec x).eventually (hU.mem_nhds hxU)).exists
    exact ⟨k m, hk1 m, _, ⟨x, hxU, rfl⟩, hm⟩

/-- **Section 2 comparison diagram (`\nleftarrow` bottom)**: super-recurrence does not imply
supercyclicity (`I : ℂ² → ℂ²` is super-recurrent by `isSuperRecurrent_diagEuclidean` and not
supercyclic by `not_isSupercyclic_of_two_le_finrank`). -/
theorem exists_isSuperRecurrent_not_isSupercyclic :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (T : X →L[ℂ] X), IsSuperRecurrent T ∧ ¬ IsSupercyclic T := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    diagEuclideanCLM (fun _ : Fin 2 ↦ (1 : ℂ)), ?_, ?_⟩
  · exact isSuperRecurrent_diagEuclidean _ zero_lt_one fun _ ↦ norm_one
  · exact not_isSupercyclic_of_two_le_finrank (by simp) _

/-- **Section 2 comparison diagram (`\not\uparrow` right)**: super-recurrence does not imply
recurrence (`2 • I : ℂ → ℂ` is super-recurrent and not recurrent). -/
theorem exists_isSuperRecurrent_not_isRecurrentOperator :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (T : X →L[ℂ] X), IsSuperRecurrent T ∧ ¬ IsRecurrentOperator T := by
  refine ⟨EuclideanSpace ℂ (Fin 1), inferInstance, inferInstance, inferInstance,
    diagEuclideanCLM (fun _ : Fin 1 ↦ (2 : ℂ)), ?_, ?_⟩
  · exact isSuperRecurrent_diagEuclidean _ (by norm_num : (0 : ℝ) < 2) (fun _ ↦ by norm_num)
  · rw [isRecurrentOperator_diagEuclidean_iff _ (by norm_num : (0 : ℝ) < 2) (fun _ ↦ by norm_num)]
    norm_num

/-- **Section 2 comparison diagram (`\not\uparrow` left)**: supercyclicity does not imply
hypercyclicity (`2 • I : ℂ → ℂ` is supercyclic and not hypercyclic). -/
theorem exists_isSupercyclic_not_isHypercyclic :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (T : X →L[ℂ] X), IsSupercyclic T ∧ ¬ Dynamics.IsHypercyclic T := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ,
    ?_, ?_⟩
  · refine isSupercyclic_iff.mpr
      ⟨1, isSupercyclicVector_iff.mpr (dense_iff_inter_open.mpr fun U hU ⟨z, hzU⟩ ↦ ?_)⟩
    exact ⟨z, hzU, ⟨z, 0⟩, by simp⟩
  · rintro ⟨x, hx⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hsub : (Set.range fun n : ℕ ↦ (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ^ n) 0) ⊆
          ({0} : Set ℂ) := by
        rintro _ ⟨n, rfl⟩
        simp
      have huniv : ({0} : Set ℂ) = Set.univ := by
        refine Subset.antisymm (subset_univ _) ?_
        rw [← (Dynamics.isHypercyclicVector_iff.mp hx).closure_eq]
        exact isClosed_singleton.closure_subset_iff.mpr hsub
      have h1 := huniv ▸ mem_univ (1 : ℂ)
      simp at h1
    · have hsub : (Set.range fun n : ℕ ↦ (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ^ n) x) ⊆
          {z : ℂ | ‖z‖ = 0 ∨ ‖x‖ ≤ ‖z‖} := by
        rintro _ ⟨n, rfl⟩
        right
        have hpow_app : (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ^ n) x = (2 : ℂ) ^ n * x := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, ih,
              pow_succ', smul_eq_mul]
            ring
        dsimp only [mem_ofPred_eq]
        rw [hpow_app, norm_mul, norm_pow, Complex.norm_ofNat]
        exact le_mul_of_one_le_left (norm_nonneg x) (one_le_pow₀ (by norm_num))
      have hcl : IsClosed {z : ℂ | ‖z‖ = 0 ∨ ‖x‖ ≤ ‖z‖} :=
        (isClosed_eq continuous_norm continuous_const).union
          (isClosed_le continuous_const continuous_norm)
      have huniv : ({z : ℂ | ‖z‖ = 0 ∨ ‖x‖ ≤ ‖z‖} : Set ℂ) = Set.univ := by
        refine Subset.antisymm (subset_univ _) ?_
        rw [← (Dynamics.isHypercyclicVector_iff.mp hx).closure_eq]
        exact hcl.closure_subset_iff.mpr hsub
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hm := huniv ▸ mem_univ (((‖x‖ / 2 : ℝ) : ℂ))
      simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < ‖x‖ / 2)] at hm
      rcases hm with h1 | h2 <;> linarith

/-- **Section 2 comparison diagram (`\nleftarrow` top)**: recurrence does not imply
hypercyclicity (`I : ℂ → ℂ` is recurrent and not hypercyclic). -/
theorem exists_isRecurrentOperator_not_isHypercyclic :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (T : X →L[ℂ] X), IsRecurrentOperator T ∧ ¬ Dynamics.IsHypercyclic T := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, ContinuousLinearMap.id ℂ ℂ, ?_, ?_⟩
  · intro U hU ⟨z, hzU⟩
    exact ⟨1, le_rfl, z, ⟨z, hzU, by simp⟩, hzU⟩
  · rintro ⟨x, hx⟩
    have hsub : (Set.range fun n : ℕ ↦ ((ContinuousLinearMap.id ℂ ℂ) ^ n) x) ⊆ {x} := by
      rintro _ ⟨n, rfl⟩
      rw [mem_singleton_iff]
      dsimp only
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.id_apply, ih]
    have huniv : ({x} : Set ℂ) = Set.univ := by
      refine Subset.antisymm (subset_univ _) ?_
      rw [← (Dynamics.isHypercyclicVector_iff.mp hx).closure_eq]
      exact isClosed_singleton.closure_subset_iff.mpr hsub
    have h0 := huniv ▸ mem_univ (0 : ℂ)
    have h1 := huniv ▸ mem_univ (1 : ℂ)
    simp at h0 h1
    exact zero_ne_one (h0.trans h1.symm)

end DiagonalExamplesAndDiagram

end Papers.arxiv_2102_12170
