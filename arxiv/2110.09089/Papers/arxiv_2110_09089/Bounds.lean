module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_09089.GauMap
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Bounds for Codes over the Ring $\mathcal{R}_\theta = \mathbb{Z}_4 + w\mathbb{Z}_4$

Formalization of metric coding-theoretic bounds with respect to Generalized Gau distance
$d_{G(\theta)}$ over $\mathcal{R}_\theta$ (`arXiv:2110.09089v1`, under standard Lean axioms):
minimum Generalized Gau distance `gauMinDist`, balls (`gauBall`) and shells (`gauShell`),
bridges to `TauCeti.hammingBall` and `TauCeti.hammingSphere`, the multinomial shell-count identity
`gauShellFormula` via $(1 + 6X + 9X^2)^n = (1 + 3X)^{2n}$, and the Sphere Packing-like,
Gilbert–Varshamov-like, Singleton-like (`IsMGDS`), and Plotkin-like bounds with linear-code
corollaries and optimal `(n, 4, 2n)` two-torsion codes.

## Main declarations

* `Papers.arxiv_2110_09089.reindexCode`, `Papers.arxiv_2110_09089.stdCodeBC`,
  `Papers.arxiv_2110_09089.gauMinDist`: coordinate reindexing, combined standard-form linear
  codes for Families (b) and (c), and minimum Generalized Gau distance.
* `Papers.arxiv_2110_09089.gauBall`, `Papers.arxiv_2110_09089.gauShell`,
  `Papers.arxiv_2110_09089.gauShellFormula`, `Papers.arxiv_2110_09089.natCard_gauShell`,
  `Papers.arxiv_2110_09089.disjoint_gauBall_of_ne`: Generalized Gau spheres, shells, disjointness
  below the packing radius, and exact multinomial shell cardinality.
* `Papers.arxiv_2110_09089.sphere_packing_gau_bound`,
  `Papers.arxiv_2110_09089.sphere_packing_gau_bound_expanded`,
  `Papers.arxiv_2110_09089.sphere_packing_stdCodeBC`,
  `Papers.arxiv_2110_09089.sphere_packing_stdCodeA`: Sphere Packing-like bound and linear-code
  corollaries.
* `Papers.arxiv_2110_09089.maxGauCodeSize`,
  `Papers.arxiv_2110_09089.gilbert_varshamov_gau_bound`,
  `Papers.arxiv_2110_09089.exists_gau_code_gilbert_bound`: Gilbert–Varshamov-like bound.
* `Papers.arxiv_2110_09089.deleteFirstCoords`,
  `Papers.arxiv_2110_09089.injOn_deleteFirstCoords_gauErrorRadius`,
  `Papers.arxiv_2110_09089.singleton_gau_bound`,
  `Papers.arxiv_2110_09089.singleton_stdCodeBC`, `Papers.arxiv_2110_09089.singleton_stdCodeA`,
  `Papers.arxiv_2110_09089.IsMGDS`, `Papers.arxiv_2110_09089.isMGDS_univ`: coordinate
  puncturing, Singleton-like bound, linear-code corollaries, and MGDS codes.
* `Papers.arxiv_2110_09089.plotkin_gau_bound`,
  `Papers.arxiv_2110_09089.plotkin_stdCodeBC_real`,
  `Papers.arxiv_2110_09089.plotkin_stdCodeA_real`,
  `Papers.arxiv_2110_09089.spanVecCode`, `Papers.arxiv_2110_09089.plotkin_optimal_span_familyB`,
  `Papers.arxiv_2110_09089.plotkin_optimal_span_familyC`,
  `Papers.arxiv_2110_09089.plotkin_optimal_span_familyA`: Plotkin-like bound, linear-code
  corollaries, and optimal `(n, 4, 2n)` codes.

## Source correspondence

* `main.tex` (Section 5, Definition 1, Eq. (13), Lemmas 4–5, Eq. (14), Theorem 10,
  Corollaries 11–12, Theorem 13, Lemma 6, Remark 12, Theorem 14, Corollaries 15–16,
  Definition 2, Remarks 13–16, Theorem 17, Corollaries 18–19, and Remarks 17–19,
  lines 936–1286).

## Formalization notes

* For $n \ge 1$, the `(n, 4, 2n)` one-generator two-torsion codes attain the Plotkin-like bound
  and the 4-ary DNA Singleton bound with equality (`optimal_of_card_four_gauMinDist_two_mul`),
  rather than being MGDS (`16^{n - (2n - 1)/2} = 16 \ne 4`); moreover, in Remarks 16 and 19
  (lines 1193 and 1284), the first chain-ring family misprints `1+2w` instead of `1+3w`
  (counterexamples formalized in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti Polynomial
open scoped QuadraticAlgebra

private lemma constVec_apply_eq {R : Type*} {n : ℕ} (c : R) (i : Fin n) : constVec c i = c := rfl
private lemma gauVecDist_eq_sum (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    gauVecDist θ x y = ∑ i : Fin n, gauDist θ (x i) (y i) := rfl
private lemma mul_coords_eq_mulTable (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    ((x * y).re, (x * y).im) = mulTable θ (x.re, x.im) (y.re, y.im) := by ext <;> rfl

/-! ### Coordinate Reindexing and Standard-Form Linear Codes -/

/-- Transport a linear code over a commutative semiring `R` along `e : κ ≃ ι`. -/
@[expose] def reindexCode {R ι κ : Type*} [CommSemiring R] (C : LinearCode R ι) (e : κ ≃ ι) :
    LinearCode R κ := C.map (LinearEquiv.funCongrLeft R R e).toLinearMap

@[simp] theorem mem_reindexCode {R ι κ : Type*} [CommSemiring R] {C : LinearCode R ι}
    {e : κ ≃ ι} {y : κ → R} : y ∈ reindexCode C e ↔ ∃ x ∈ C, ∀ j, x (e j) = y j := by
  rw [reindexCode, Submodule.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, fun j ↦ congrFun h j⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, funext h⟩⟩
theorem natCard_reindexCode {R ι κ : Type*} [CommSemiring R] (C : LinearCode R ι) (e : κ ≃ ι) :
    Nat.card (reindexCode C e) = Nat.card C :=
  let φ := LinearEquiv.funCongrLeft R R e
  (Nat.card_congr (C.equivMapOfInjective φ.toLinearMap φ.injective).toEquiv).symm

/-- Standard-form linear code of type `{k₀, k₁, k₂, k₃}` over `chainFamilyB ∪ chainFamilyC`. -/
@[expose] def stdCodeBC {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    LinearCode (RingTheta θ) (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) :=
  if θ ∈ chainFamilyB then rowSpanCode (stdGenMatrixB A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)
  else rowSpanCode (stdGenMatrixC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)

theorem natCard_stdCodeBC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB ∪ chainFamilyC)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Nat.card (stdCodeBC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) =
      16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃ := by
  rw [stdCodeBC]; rcases Finset.mem_union.mp hθ with hB | hC
  · simp only [hB, ↓reduceIte]; exact natCard_stdCodeB hB _ _ _ _ _ _ _ _ _ _
  · have hnotB : θ ∉ chainFamilyB := (by decide : ∀ p ∈ chainFamilyC, p ∉ chainFamilyB) θ hC
    simp only [hnotB, ↓reduceIte]; exact natCard_stdCodeC hC _ _ _ _ _ _ _ _ _ _

/-! ### Minimum Generalized Gau Distance, Spheres, and Shells -/

/-- Minimum Generalized Gau distance $d_{G(\theta)}(\mathscr{C}_\theta)$. -/
@[expose] noncomputable def gauMinDist (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ gauVecDist θ x y = d}

private lemma nontrivial_image_gauVec {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (hC : C.Nontrivial) : (gauVec θ '' C).Nontrivial :=
  let ⟨x, hx, y, hy, hne⟩ := hC
  ⟨gauVec θ x, ⟨x, hx, rfl⟩, gauVec θ y, ⟨y, hy, rfl⟩, fun h ↦ hne (gauVec_injective θ n h)⟩

/-- Isometry bridge: `gauMinDist θ C = (gauVec θ '' C).hammingMinDist`. -/
theorem gauMinDist_eq_hammingMinDist_image (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) : gauMinDist θ C = (gauVec θ '' C).hammingMinDist := by
  rw [gauMinDist, Set.hammingMinDist_def]; congr 1; ext d
  exact ⟨fun ⟨x, hx, y, hy, hne, hd⟩ ↦ ⟨gauVec θ x, ⟨x, hx, rfl⟩, gauVec θ y, ⟨y, hy, rfl⟩,
      fun h ↦ hne (gauVec_injective θ n h), (hammingDist_gauVec θ x y).trans hd⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩ ↦
      ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h), (hammingDist_gauVec θ x y).symm.trans hd⟩⟩
theorem gauMinDist_eq_zero_of_subsingleton {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (hC : C.Subsingleton) : gauMinDist θ C = 0 :=
  gauMinDist_eq_hammingMinDist_image θ C ▸ Set.hammingMinDist_eq_zero_of_subsingleton (hC.image _)
theorem gauMinDist_le {θ : ZMod 4 × ZMod 4} {n : ℕ} {C : Set (Fin n → RingTheta θ)}
    {x y : Fin n → RingTheta θ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    gauMinDist θ C ≤ gauVecDist θ x y := by
  rw [gauMinDist_eq_hammingMinDist_image, ← hammingDist_gauVec θ x y]
  exact Set.hammingMinDist_le ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ fun h ↦ hxy (gauVec_injective θ n h)
theorem exists_gauVecDist_eq_gauMinDist {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ gauVecDist θ x y = gauMinDist θ C := by
  rw [gauMinDist_eq_hammingMinDist_image]
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩ :=
    Set.exists_hammingDist_eq_hammingMinDist (nontrivial_image_gauVec hC)
  exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h), (hammingDist_gauVec θ x y).symm.trans hd⟩
theorem le_gauMinDist_iff {θ : ZMod 4 × ZMod 4} {n : ℕ} {C : Set (Fin n → RingTheta θ)}
    (hC : C.Nontrivial) {d : ℕ} :
    d ≤ gauMinDist θ C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ gauVecDist θ x y := by
  rw [gauMinDist_eq_hammingMinDist_image, Set.le_hammingMinDist_iff (nontrivial_image_gauVec hC)]
  refine ⟨fun h x hx y hy hne ↦ ?_, ?_⟩
  · rw [← hammingDist_gauVec θ x y]
    exact h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ fun heq ↦ hne (gauVec_injective θ n heq)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne; rw [hammingDist_gauVec θ x y]
    exact h x hx y hy fun heq ↦ hne (congrArg _ heq)
theorem gauMinDist_pos_iff {θ : ZMod 4 × ZMod 4} {n : ℕ} {C : Set (Fin n → RingTheta θ)} :
    0 < gauMinDist θ C ↔ C.Nontrivial := by
  rw [gauMinDist_eq_hammingMinDist_image, Set.hammingMinDist_pos_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ ↦
    ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h)⟩, nontrivial_image_gauVec⟩
theorem gauMinDist_le_two_mul (θ : ZMod 4 × ZMod 4) {n : ℕ} (C : Set (Fin n → RingTheta θ)) :
    gauMinDist θ C ≤ 2 * n := by
  rw [gauMinDist_eq_hammingMinDist_image]
  simpa using Set.hammingMinDist_le_card (C := gauVec θ '' C)
theorem gauErrorRadius_le (θ : ZMod 4 × ZMod 4) {n : ℕ} (C : Set (Fin n → RingTheta θ)) :
    (gauMinDist θ C - 1) / 2 ≤ n := by have := gauMinDist_le_two_mul θ C; omega

/-- Closed Generalized Gau ball
$S_r(\mathbf{c}) = \{\mathbf{x} : d_{G(\theta)}(\mathbf{c}, \mathbf{x}) \le r\}$. -/
@[expose] def gauBall (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    Set (Fin n → RingTheta θ) := {x | gauVecDist θ c x ≤ r}
/-- Generalized Gau shell $C_r(\mathbf{c})$ of words at exact distance `r` from `c`. -/
@[expose] def gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    Set (Fin n → RingTheta θ) := {x | gauVecDist θ c x = r}

@[simp] theorem mem_gauBall {θ : ZMod 4 × ZMod 4} {n : ℕ} {c x : Fin n → RingTheta θ} {r : ℕ} :
    x ∈ gauBall θ c r ↔ gauVecDist θ c x ≤ r := Iff.rfl
@[simp] theorem mem_gauShell {θ : ZMod 4 × ZMod 4} {n : ℕ} {c x : Fin n → RingTheta θ} {r : ℕ} :
    x ∈ gauShell θ c r ↔ gauVecDist θ c x = r := Iff.rfl
theorem self_mem_gauBall (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    c ∈ gauBall θ c r := by simp [gauVecDist_self]
@[simp] theorem gauShell_zero (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) :
    gauShell θ c 0 = {c} := by
  ext x; rw [mem_gauShell, gauVecDist_eq_zero_iff, Set.mem_singleton_iff, eq_comm]
@[simp] theorem gauBall_zero (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) :
    gauBall θ c 0 = {c} := by
  ext x; rw [mem_gauBall, Nat.le_zero, gauVecDist_eq_zero_iff, Set.mem_singleton_iff, eq_comm]

/-- Direct bridge from `gauBall` to `TauCeti.hammingBall` under `gauVec`. -/
theorem image_gauVec_gauBall (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    gauVec θ '' gauBall θ c r =
      (TauCeti.hammingBall (gauVec θ c) r : Set (Fin (2 * n) → DnaBase)) := by
  ext y; simp only [Set.mem_image, mem_gauBall, Finset.mem_coe, TauCeti.mem_hammingBall]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hammingDist_gauVec θ c x).trans_le hx, fun hy ↦
    ⟨gauVecInv θ y, by rwa [← hammingDist_gauVec, gauVec_gauVecInv], gauVec_gauVecInv θ y⟩⟩

/-- Direct bridge from `gauShell` to `TauCeti.hammingSphere` under `gauVec`. -/
theorem image_gauVec_gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    gauVec θ '' gauShell θ c r =
      (TauCeti.hammingSphere (gauVec θ c) r : Set (Fin (2 * n) → DnaBase)) := by
  ext y; simp only [Set.mem_image, mem_gauShell, Finset.mem_coe, TauCeti.mem_hammingSphere]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hammingDist_gauVec θ c x).trans hx, fun hy ↦
    ⟨gauVecInv θ y, by rwa [← hammingDist_gauVec, gauVec_gauVecInv], gauVec_gauVecInv θ y⟩⟩

theorem pairwiseDisjoint_gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (c : Fin n → RingTheta θ) (s : Set ℕ) : s.PairwiseDisjoint (gauShell θ c) :=
  fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)
/-- Decomposition of a Generalized Gau ball into shells of radii `0, …, r`. -/
theorem gauBall_eq_biUnion_gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ)
    (r : ℕ) : gauBall θ c r = ⋃ i ∈ Finset.range (r + 1), gauShell θ c i := by
  ext x; simp only [mem_gauBall, Set.mem_iUnion, Finset.mem_range, mem_gauShell]
  exact ⟨fun h ↦ ⟨gauVecDist θ c x, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨_, hi, hx⟩ ↦ hx ▸ Nat.lt_succ_iff.mp hi⟩

/-- Exact cardinality $|S_r(\mathbf{c})| = \sum_{i=0}^r |C_i(\mathbf{c})|$. -/
theorem natCard_gauBall_eq_sum_natCard_gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (c : Fin n → RingTheta θ) (r : ℕ) :
    Nat.card (gauBall θ c r) = ∑ i ∈ Finset.range (r + 1), Nat.card (gauShell θ c i) := by
  rw [← Nat.card_image_of_injective (gauVec_injective θ n) (gauBall θ c r), image_gauVec_gauBall,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, TauCeti.card_hammingBall,
    TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_image_of_injective (gauVec_injective θ n) (gauShell θ c i),
    image_gauVec_gauShell, Nat.card_coe_set_eq, Set.ncard_coe_finset, TauCeti.card_hammingSphere]

/-! ### Ball Disjointness, Shell-Count Identity, and Sphere Packing-like Bound -/

/-- Distinct codewords have disjoint radius-`r` balls whenever `r ≤ (gauMinDist θ C - 1) / 2`. -/
theorem disjoint_gauBall_of_ne {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} {c₁ c₂ : Fin n → RingTheta θ} {r : ℕ}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) (hr : r ≤ (gauMinDist θ C - 1) / 2) :
    Disjoint (gauBall θ c₁ r) (gauBall θ c₂ r) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hpos : 0 < gauMinDist θ C := gauMinDist_pos_iff.mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have hd : gauMinDist θ C ≤ gauVecDist θ c₁ c₂ := gauMinDist_le hc₁ hc₂ hne
  have ht := gauVecDist_triangle θ c₁ x c₂; rw [gauVecDist_comm θ x c₂] at ht
  rw [mem_gauBall] at hx₁ hx₂; omega

/-- Multinomial shell-count formula for Generalized Gau spheres of radius `r` in length `n`. -/
@[expose] def gauShellFormula (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc (r - n) (r / 2),
    (n.factorial / (i.factorial * (r - 2 * i).factorial * (n + i - r).factorial)) *
      9 ^ i * 6 ^ (r - 2 * i)
@[simp] theorem gauShellFormula_zero_right (n : ℕ) : gauShellFormula n 0 = 1 := by
  simp [gauShellFormula, Nat.div_self (Nat.factorial_pos n)]

private lemma multinomial_three_eq {n r i : ℕ} (hin : i ≤ n) (h2i : 2 * i ≤ r) (hrn : r - n ≤ i) :
    n.choose i * (n - i).choose (r - 2 * i) *
      (i.factorial * (r - 2 * i).factorial * (n + i - r).factorial) = n.factorial := by
  have hc1 := Nat.choose_mul_factorial_mul_factorial hin
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show r - 2 * i ≤ n - i by omega)
  rw [show n - i - (r - 2 * i) = n + i - r by omega] at hc2; rw [← hc1, ← hc2]; ring

/-- When `r ≤ n`, `gauShellFormula n r` equals the inner sum over `0 ≤ i ≤ r / 2`. -/
theorem gauShellFormula_eq_sum_range_of_le {n r : ℕ} (hr : r ≤ n) :
    gauShellFormula n r = ∑ i ∈ Finset.range (r / 2 + 1),
      (n.factorial * 9 ^ i * 6 ^ (r - 2 * i)) /
        (i.factorial * (r - 2 * i).factorial * (n - r + i).factorial) := by
  have hIcc : Finset.Icc 0 (r / 2) = Finset.range (r / 2 + 1) := by ext i; simp
  rw [gauShellFormula, Nat.sub_eq_zero_of_le hr, hIcc]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 * i ≤ r := by have := Finset.mem_range.mp hi; omega
  have hpos : 0 < i.factorial * (r - 2 * i).factorial * (n + i - r).factorial := by positivity
  have hch := multinomial_three_eq (show i ≤ n by omega) hi2 (by omega)
  have hnum : n.factorial * 9 ^ i * 6 ^ (r - 2 * i) =
      (n.choose i * (n - i).choose (r - 2 * i) * 9 ^ i * 6 ^ (r - 2 * i)) *
        (i.factorial * (r - 2 * i).factorial * (n + i - r).factorial) := by rw [← hch]; ring
  rw [show n - r + i = n + i - r by omega, hnum, Nat.mul_div_cancel _ hpos, ← hch,
    Nat.mul_div_cancel _ hpos]

/-- Exact shell cardinality via `TauCeti.hammingSphereVolume 4 (2 * n) r`. -/
theorem natCard_gauShell_eq_hammingSphereVolume (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (c : Fin n → RingTheta θ) (r : ℕ) :
    Nat.card (gauShell θ c r) = TauCeti.hammingSphereVolume 4 (2 * n) r := by
  rw [← Nat.card_image_of_injective (gauVec_injective θ n) (gauShell θ c r),
    image_gauVec_gauShell, Nat.card_coe_set_eq, Set.ncard_coe_finset, TauCeti.card_hammingSphere,
    DnaBase.card_eq, Fintype.card_fin]
private lemma coeff_one_add_C_mul_X_pow (a m k : ℕ) :
    ((1 + C a * X : Polynomial ℕ) ^ m).coeff k = m.choose k * a ^ k := by
  rw [add_comm, add_pow]; simp only [one_pow, mul_one, mul_pow, ← C_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (C (a ^ i) * X ^ i * (m.choose i : Polynomial ℕ)).coeff k =
        if k = i then m.choose k * a ^ k else 0 := fun i _ ↦ by
    rw [← C_eq_natCast, mul_right_comm, ← C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with hik <;> simp [hik, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hk; · rfl
  · simp only [Finset.mem_range] at hk
    exact (mul_eq_zero_of_left (Nat.choose_eq_zero_of_lt (by omega)) _).symm

/-- Identity $(1 + 6X + 9X^2)^n = (1 + 3X)^{2n}$ equating `gauShellFormula` with sphere volume. -/
theorem gauShellFormula_eq_hammingSphereVolume (n r : ℕ) :
    gauShellFormula n r = TauCeti.hammingSphereVolume 4 (2 * n) r := by
  rw [TauCeti.hammingSphereVolume_def]; change gauShellFormula n r = (2 * n).choose r * 3 ^ r
  have hsq : ((1 + C 6 * X) + C 9 * X ^ 2 : Polynomial ℕ) = (1 + C 3 * X) ^ 2 := by
    simp only [map_ofNat]; ring
  have hpoly : (((1 + C 6 * X) + C 9 * X ^ 2 : Polynomial ℕ) ^ n).coeff r =
      ((1 + C 3 * X : Polynomial ℕ) ^ (2 * n)).coeff r := by rw [hsq, ← pow_mul, mul_comm 2 n]
  rw [coeff_one_add_C_mul_X_pow] at hpoly; rw [← hpoly, add_comm (1 + C 6 * X), add_pow,
    finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((C 9 * X ^ 2) ^ i * (1 + C 6 * X) ^ (n - i) * (n.choose i : Polynomial ℕ)).coeff r =
        if i ∈ Finset.Icc (r - n) (r / 2) then
          (n.factorial / (i.factorial * (r - 2 * i).factorial * (n + i - r).factorial)) *
            9 ^ i * 6 ^ (r - 2 * i) else 0 := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hassoc : (C 9 * X ^ 2) ^ i * (1 + C 6 * X) ^ (n - i) * (n.choose i : Polynomial ℕ) =
        C (n.choose i * 9 ^ i) * (X ^ (2 * i) * (1 + C 6 * X) ^ (n - i)) := by
      rw [mul_pow, ← C_pow, ← pow_mul, C_mul, ← C_eq_natCast]; simp only [Nat.cast_id]; ring
    rw [hassoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases h2i : 2 * i ≤ r
    · simp only [h2i, ↓reduceIte, coeff_one_add_C_mul_X_pow]
      by_cases hrn : r - n ≤ i
      · have hmem : i ∈ Finset.Icc (r - n) (r / 2) := Finset.mem_Icc.mpr ⟨hrn, by omega⟩
        have hpos : 0 < i.factorial * (r - 2 * i).factorial * (n + i - r).factorial := by
          positivity
        simp only [hmem, ↓reduceIte, ← multinomial_three_eq hin h2i hrn,
          Nat.mul_div_cancel _ hpos]; ring
      · simp [show i ∉ Finset.Icc (r - n) (r / 2) from fun hm ↦ hrn (Finset.mem_Icc.mp hm).1,
          Nat.choose_eq_zero_of_lt (show n - i < r - 2 * i by omega)]
    · simp [h2i, show i ∉ Finset.Icc (r - n) (r / 2) from fun hm ↦
        h2i (by have := (Finset.mem_Icc.mp hm).2; omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, gauShellFormula]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- Exact shell cardinality `Nat.card (gauShell θ c r) = gauShellFormula n r`. -/
theorem natCard_gauShell (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    Nat.card (gauShell θ c r) = gauShellFormula n r := by
  rw [natCard_gauShell_eq_hammingSphereVolume, gauShellFormula_eq_hammingSphereVolume]
theorem natCard_gauBall (θ : ZMod 4 × ZMod 4) {n : ℕ} (c : Fin n → RingTheta θ) (r : ℕ) :
    Nat.card (gauBall θ c r) = ∑ i ∈ Finset.range (r + 1), gauShellFormula n i :=
  (natCard_gauBall_eq_sum_natCard_gauShell θ c r).trans
    (Finset.sum_congr rfl fun i _ ↦ natCard_gauShell θ c i)
theorem sum_gauShellFormula_eq_hammingBallVolume (n r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), gauShellFormula n i) = TauCeti.hammingBallVolume 4 (2 * n) r :=
  (Finset.sum_congr rfl fun i _ ↦ gauShellFormula_eq_hammingSphereVolume n i).trans
    (TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume 4 (2 * n) r).symm

/-- Sphere Packing-like bound with respect to `gauMinDist` over `RingTheta θ`. -/
theorem sphere_packing_gau_bound (θ : ZMod 4 × ZMod 4) {n : ℕ} (C : Set (Fin n → RingTheta θ)) :
    Nat.card C *
      (∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1), gauShellFormula n r) ≤ 16 ^ n := by
  set t := (gauMinDist θ C - 1) / 2
  have hhyp : (gauVec θ '' C).Subsingleton ∨ 2 * t + 1 ≤ (gauVec θ '' C).hammingMinDist := by
    rcases C.subsingleton_or_nontrivial with hsub | hnt; · exact Or.inl (hsub.image _)
    · right; rw [← gauMinDist_eq_hammingMinDist_image]; have := gauMinDist_pos_iff.mpr hnt; omega
  have hsp := TauCeti.sphere_packing_bound (C := gauVec θ '' C) (t := t) hhyp
  rwa [Nat.card_image_of_injective (gauVec_injective θ n) C, DnaBase.card_eq, Fintype.card_fin,
    ← sum_gauShellFormula_eq_hammingBallVolume,
    show 4 ^ (2 * n) = 16 ^ n by rw [pow_mul]; rfl] at hsp
/-- Expanded double-sum form of the Sphere Packing-like bound with `0 ≤ i ≤ r / 2`. -/
theorem sphere_packing_gau_bound_expanded (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) :
    Nat.card C * (∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1),
      ∑ i ∈ Finset.range (r / 2 + 1), (n.factorial * 9 ^ i * 6 ^ (r - 2 * i)) /
        (i.factorial * (r - 2 * i).factorial * (n - r + i).factorial)) ≤ 16 ^ n := by
  have hrad := gauErrorRadius_le θ C
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun r hr ↦ ?_)).trans
    (sphere_packing_gau_bound θ C)
  exact (gauShellFormula_eq_sum_range_of_le (by have := Finset.mem_range.mp hr; omega)).symm.le
private lemma nat_pow_type4 (k₀ k₁ k₂ k₃ : ℕ) :
    16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃ = 2 ^ (4 * k₀ + 3 * k₁ + 2 * k₂ + k₃) := by
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]; rfl
private lemma nat_pow_type2 (k₀ k₁ : ℕ) : 16 ^ k₀ * 4 ^ k₁ = 2 ^ (4 * k₀ + 2 * k₁) := by
  rw [pow_add, pow_mul, pow_mul]; rfl
private lemma rpow_sixteen_type4 (k₀ k₁ k₂ k₃ : ℕ) :
    (16 : ℝ) ^ ((k₀ : ℝ) + 3 * (k₁ : ℝ) / 4 + (k₂ : ℝ) / 2 + (k₃ : ℝ) / 4) =
      ((16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃ : ℕ) : ℝ) := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (4 : ℝ) * ((k₀ : ℝ) + 3 * (k₁ : ℝ) / 4 + (k₂ : ℝ) / 2 + (k₃ : ℝ) / 4) =
      ((4 * k₀ + 3 * k₁ + 2 * k₂ + k₃ : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, nat_pow_type4, Nat.cast_pow, Nat.cast_ofNat]
private lemma rpow_sixteen_type2 (k₀ k₁ : ℕ) :
    (16 : ℝ) ^ ((k₀ : ℝ) + (k₁ : ℝ) / 2) = ((16 ^ k₀ * 4 ^ k₁ : ℕ) : ℝ) := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (4 : ℝ) * ((k₀ : ℝ) + (k₁ : ℝ) / 2) = ((4 * k₀ + 2 * k₁ : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, nat_pow_type2, Nat.cast_pow, Nat.cast_ofNat]
private lemma sphere_packing_linear_aux {θ : ZMod 4 × ZMod 4} {n M : ℕ} {α : ℝ}
    (S : Set (Fin n → RingTheta θ)) (hcard : Nat.card S = M) (hM : 0 < M)
    (hrpow : (16 : ℝ) ^ α = (M : ℝ)) :
    M * (∑ r ∈ Finset.range ((gauMinDist θ S - 1) / 2 + 1), gauShellFormula n r) ≤ 16 ^ n ∧
      ((∑ r ∈ Finset.range ((gauMinDist θ S - 1) / 2 + 1), gauShellFormula n r : ℕ) : ℝ) ≤
        (16 : ℝ) ^ ((n : ℝ) - α) := by
  have hsp : M * (∑ r ∈ Finset.range ((gauMinDist θ S - 1) / 2 + 1), gauShellFormula n r) ≤
      16 ^ n := by simpa [hcard] using sphere_packing_gau_bound θ S
  refine ⟨hsp, ?_⟩
  have hspR : (M : ℝ) * ((∑ r ∈ Finset.range ((gauMinDist θ S - 1) / 2 + 1),
      gauShellFormula n r : ℕ) : ℝ) ≤ (16 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hsp
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 16), hrpow]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Integer and real Sphere Packing-like bounds for 4-tier standard-form codes over
`chainFamilyB ∪ chainFamilyC`. -/
theorem sphere_packing_stdCodeBC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB ∪ chainFamilyC)
    {n k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) :
    let C : Set (Fin n → RingTheta θ) :=
      reindexCode (stdCodeBC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) e
    (16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃) *
        (∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1), gauShellFormula n r) ≤ 16 ^ n ∧
      ((∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1), gauShellFormula n r : ℕ) : ℝ) ≤
        (16 : ℝ) ^ ((n : ℝ) - ((k₀ : ℝ) + 3 * (k₁ : ℝ) / 4 + (k₂ : ℝ) / 2 + (k₃ : ℝ) / 4)) :=
  sphere_packing_linear_aux _
    (by change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeBC hθ])
    (by positivity) (rpow_sixteen_type4 k₀ k₁ k₂ k₃)
/-- Integer and real Sphere Packing-like bounds for 2-tier standard-form codes over
`chainFamilyA`. -/
theorem sphere_packing_stdCodeA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) {n k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) :
    let C : Set (Fin n → RingTheta θ) := reindexCode (stdCodeA A₀₁ A₀₂ A₁₂) e
    (16 ^ k₀ * 4 ^ k₁) *
        (∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1), gauShellFormula n r) ≤ 16 ^ n ∧
      ((∑ r ∈ Finset.range ((gauMinDist θ C - 1) / 2 + 1), gauShellFormula n r : ℕ) : ℝ) ≤
        (16 : ℝ) ^ ((n : ℝ) - ((k₀ : ℝ) + (k₁ : ℝ) / 2)) :=
  sphere_packing_linear_aux _
    (by change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeA hθ])
    (by positivity) (rpow_sixteen_type2 k₀ k₁)

/-! ### Gilbert–Varshamov-like Bound -/

/-- Maximum cardinality $A_{16}(n, d)$ of a nontrivial length-`n` code with `gauMinDist ≥ d`. -/
@[expose] noncomputable def maxGauCodeSize (θ : ZMod 4 × ZMod 4) (n d : ℕ) : ℕ :=
  sSup {M : ℕ | ∃ C : Set (Fin n → RingTheta θ),
    C.Nontrivial ∧ Nat.card C = M ∧ d ≤ gauMinDist θ C}
theorem natCard_le_univ_ringTheta_vec (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) : Nat.card C ≤ 16 ^ n := by
  classical rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact (Finset.card_le_univ _).trans_eq (by simp [card_ringTheta])
theorem natCard_le_maxGauCodeSize {θ : ZMod 4 × ZMod 4} {n d : ℕ}
    {C : Set (Fin n → RingTheta θ)} (hC : C.Nontrivial) (hd : d ≤ gauMinDist θ C) :
    Nat.card C ≤ maxGauCodeSize θ n d :=
  le_csSup ⟨16 ^ n, fun _ ⟨D, _, hM, _⟩ ↦ hM ▸ natCard_le_univ_ringTheta_vec θ D⟩ ⟨C, hC, rfl, hd⟩
private lemma exists_nontrivial_code_two_mul (θ : ZMod 4 × ZMod 4) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Set (Fin n → RingTheta θ), C.Nontrivial ∧ gauMinDist θ C = 2 * n := by
  have hne : (0 : Fin n → RingTheta θ) ≠ constVec 2 := fun h ↦ by
    have h0 := congrArg QuadraticAlgebra.re (congrFun h ⟨0, hn⟩)
    rw [Pi.zero_apply, constVec_apply_eq] at h0; change (0 : ZMod 4) = 2 at h0
    exact absurd h0 (by decide)
  have hd2 : gauDist θ 0 2 = 2 :=
    (by decide : min 1 (((gauCoordToIdx (0, 0)).1 + 3 * (gauCoordToIdx (2, 0)).1 : Fin 4).1) +
      min 1 (((gauCoordToIdx (0, 0)).2 + 3 * (gauCoordToIdx (2, 0)).2 : Fin 4).1) = 2)
  have hv : gauVecDist θ (0 : Fin n → RingTheta θ) (constVec 2) = 2 * n := by
    rw [gauVecDist_eq_sum]; simp [constVec_apply_eq, hd2, mul_comm]
  refine ⟨{0, constVec 2}, ⟨0, by simp, constVec 2, by simp, hne⟩, ?_⟩
  rw [gauMinDist_eq_hammingMinDist_image, Set.image_pair, Set.hammingMinDist_pair,
    hammingDist_gauVec, hv]
/-- Covering-by-balls bound for any maximal code `C` of minimum distance at least `d`. -/
theorem gilbert_varshamov_maximal_code {θ : ZMod 4 × ZMod 4} {n d : ℕ} (hd : 1 ≤ d)
    {C : Set (Fin n → RingTheta θ)} (hC : C.Nontrivial) (hmin : d ≤ gauMinDist θ C)
    (hmax : ∀ x : Fin n → RingTheta θ, x ∉ C → ¬ d ≤ gauMinDist θ (insert x C)) :
    (⋃ c ∈ C, gauBall θ c (d - 1)) = Set.univ ∧
      16 ^ n ≤ Nat.card C * ∑ r ∈ Finset.range d, gauShellFormula n r := by
  classical
  have hcov : (⋃ c ∈ C, gauBall θ c (d - 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, mem_gauBall, Set.mem_univ, iff_true]
    by_contra hno; push Not at hno
    have hxC : x ∉ C := fun hx ↦ by have := hno x hx; rw [gauVecDist_self] at this; omega
    refine hmax x hxC ((le_gauMinDist_iff (hC.mono (Set.subset_insert x C))).mpr fun u hu v hv h ↦
      ?_)
    rcases Set.mem_insert_iff.mp hu with rfl | huC <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvC
    · exact False.elim (h rfl)
    · have := hno v hvC; rw [gauVecDist_comm]; omega
    · have := hno u huC; omega
    · exact (le_gauMinDist_iff hC).mp hmin u huC v hvC h
  have huniv : (Finset.univ : Finset (Fin n → RingTheta θ)) =
      C.toFinset.biUnion fun c ↦ (gauBall θ c (d - 1)).toFinset := by
    ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_iff]
    simpa using (Set.ext_iff.mp hcov x).mpr trivial
  have hcard : 16 ^ n ≤ ∑ c ∈ C.toFinset, (gauBall θ c (d - 1)).toFinset.card := by
    calc 16 ^ n = (Finset.univ : Finset (Fin n → RingTheta θ)).card := by simp [card_ringTheta]
      _ ≤ ∑ c ∈ C.toFinset, (gauBall θ c (d - 1)).toFinset.card := huniv ▸ Finset.card_biUnion_le
  have hball : ∀ c ∈ C.toFinset, (gauBall θ c (d - 1)).toFinset.card =
      ∑ r ∈ Finset.range d, gauShellFormula n r := fun c _ ↦ by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, natCard_gauBall]; congr 2; omega
  rw [Finset.sum_congr rfl hball, Finset.sum_const, smul_eq_mul, Set.toFinset_card,
    ← Nat.card_eq_fintype_card] at hcard; exact ⟨hcov, hcard⟩
/-- Gilbert–Varshamov-like lower bound on `maxGauCodeSize θ n d` for `1 ≤ d ≤ 2 * n`. -/
theorem gilbert_varshamov_gau_bound (θ : ZMod 4 × ZMod 4) {n d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * n) :
    16 ^ n ≤ maxGauCodeSize θ n d * ∑ r ∈ Finset.range d, gauShellFormula n r := by
  classical
  obtain ⟨C₀, hC₀_nt, hC₀_d⟩ := exists_nontrivial_code_two_mul θ (n := n) (by omega)
  let S : Set ℕ := {M | ∃ C : Set (Fin n → RingTheta θ),
    C.Nontrivial ∧ Nat.card C = M ∧ d ≤ gauMinDist θ C}
  obtain ⟨C, hC_nt, hC_card, hC_d⟩ := Nat.sSup_mem
    (⟨Nat.card C₀, C₀, hC₀_nt, rfl, by omega⟩ : S.Nonempty)
    ⟨16 ^ n, fun _ ⟨D, _, hM, _⟩ ↦ hM ▸ natCard_le_univ_ringTheta_vec θ D⟩
  change Nat.card C = maxGauCodeSize θ n d at hC_card; rw [← hC_card]
  refine (gilbert_varshamov_maximal_code hd1 hC_nt hC_d fun x hxC hins_d ↦ ?_).2
  have hle := natCard_le_maxGauCodeSize (hC_nt.mono (Set.subset_insert x C)) hins_d
  have hcard_ins : Nat.card (insert x C : Set (Fin n → RingTheta θ)) = Nat.card C + 1 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_insert,
      Finset.card_insert_of_notMem (by simpa using hxC), Set.toFinset_card,
      Nat.card_eq_fintype_card]
  omega
/-- Direct bridge to `TauCeti.exists_code_gilbert_bound` for any `1 ≤ d`. -/
theorem exists_gau_code_gilbert_bound (θ : ZMod 4 × ZMod 4) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Set (Fin n → RingTheta θ), C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ gauVecDist θ x y) ∧
      16 ^ n ≤ Nat.card C * ∑ r ∈ Finset.range d, gauShellFormula n r := by
  have : Nonempty DnaBase := ⟨DnaBase.A⟩
  obtain ⟨D, hD_ne, hD_sep, _, hD_gv⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin (2 * n)) (α := DnaBase) hd
  refine ⟨gauVecInv θ '' D, hD_ne.image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [← hammingDist_gauVec, gauVec_gauVecInv, gauVec_gauVecInv]
    exact hD_sep x hx y hy fun h ↦ hne (congrArg _ h)
  · rwa [DnaBase.card_eq, Fintype.card_fin,
      (Nat.card_image_of_injective (gauVecEquiv θ n).symm.injective D).symm,
      ← sum_gauShellFormula_eq_hammingBallVolume, show d - 1 + 1 = d by omega,
      show 4 ^ (2 * n) = 16 ^ n by rw [pow_mul]; rfl] at hD_gv

/-! ### Coordinate Deletion, Singleton-like Bound, Corollaries, and MGDS Codes -/

/-- Delete the first `r` coordinates of `x : Fin n → R`, leaving a word of length `n - r`. -/
@[expose] def deleteFirstCoords {R : Type*} {n : ℕ} (r : ℕ) (x : Fin n → R) : Fin (n - r) → R :=
  fun j ↦ x ⟨r + j.1, by have := j.isLt; omega⟩
/-- Deleting the first `(gauMinDist θ C - 1) / 2` coordinates is injective on any code
`C : Set (Fin n → RingTheta θ)`. -/
theorem injOn_deleteFirstCoords_gauErrorRadius (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) :
    Set.InjOn (deleteFirstCoords ((gauMinDist θ C - 1) / 2)) C := by
  classical intro x hx y hy hxy; by_contra hne
  set d := gauMinDist θ C; set r := (d - 1) / 2
  have hpos : 0 < d := gauMinDist_pos_iff.mpr ⟨x, hx, y, hy, hne⟩
  have hrn : r ≤ n := gauErrorRadius_le θ C
  have hd : d ≤ gauVecDist θ x y := gauMinDist_le hx hy hne
  have htail : ∀ i : Fin n, ¬ i.1 < r → gauDist θ (x i) (y i) = 0 := fun i hi ↦ by
    have hj := congrFun hxy ⟨i.1 - r, by omega⟩
    rw [deleteFirstCoords, deleteFirstCoords,
      show (⟨r + (i.1 - r), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hj
    exact (gauDist_eq_zero_iff θ _ _).mpr hj
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card ≤ r := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine (Finset.card_le_card fun m hm ↦ ?_).trans_eq (Finset.card_range r)
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hsum : gauVecDist θ x y ≤ 2 * r := by
    rw [gauVecDist_eq_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin n ↦ i.1 < r),
      Finset.sum_eq_zero fun i hi ↦ htail i (Finset.mem_filter.mp hi).2, add_zero]
    refine (Finset.sum_le_sum fun i _ ↦ gauDist_le_two θ (x i) (y i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]; omega
  omega
/-- Preserved cardinality under deletion of the first `(gauMinDist θ C - 1) / 2` coordinates. -/
theorem natCard_image_deleteFirstCoords_gauErrorRadius (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) :
    Nat.card (deleteFirstCoords ((gauMinDist θ C - 1) / 2) '' C) = Nat.card C :=
  (Nat.card_congr (Equiv.Set.imageOfInjOn _ C (injOn_deleteFirstCoords_gauErrorRadius θ C))).symm
/-- Any two distinct codewords differ at an index `l ≥ (gauMinDist θ C - 1) / 2`. -/
theorem exists_coord_ge_gauDist_ne_zero {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} {x y : Fin n → RingTheta θ}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ∃ l : Fin n, (gauMinDist θ C - 1) / 2 ≤ l.1 ∧ gauDist θ (x l) (y l) ≠ 0 := by
  by_contra hno; push Not at hno; apply hne
  refine injOn_deleteFirstCoords_gauErrorRadius θ C hx hy (funext fun j ↦ ?_)
  exact (gauDist_eq_zero_iff θ _ _).mp
    (hno ⟨(gauMinDist θ C - 1) / 2 + j.1, by have := j.isLt; omega⟩ (by dsimp; omega))
/-- Singleton-like bound `Nat.card C ≤ 16 ^ (n - (gauMinDist θ C - 1) / 2)`. -/
theorem singleton_gau_bound (θ : ZMod 4 × ZMod 4) {n : ℕ} (C : Set (Fin n → RingTheta θ)) :
    Nat.card C ≤ 16 ^ (n - (gauMinDist θ C - 1) / 2) :=
  natCard_image_deleteFirstCoords_gauErrorRadius θ C ▸ natCard_le_univ_ringTheta_vec θ _
/-- Canonical 4-ary DNA Singleton bound transported to `C` via `gauVec`. -/
theorem singleton_dna_gau_bound {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (hC : C.Nontrivial) :
    Nat.card C ≤ 4 ^ (2 * n - gauMinDist θ C + 1) := by
  have hs := Set.natCard_le_pow_card_sub_hammingMinDist_add_one (nontrivial_image_gauVec hC)
  rwa [Nat.card_image_of_injective (gauVec_injective θ n) C, DnaBase.card_eq, Fintype.card_fin,
    ← gauMinDist_eq_hammingMinDist_image] at hs
private lemma singleton_linear_aux {θ : ZMod 4 × ZMod 4} {n m : ℕ}
    (S : Set (Fin n → RingTheta θ)) (hcard : Nat.card S = 2 ^ m) :
    4 * ((gauMinDist θ S - 1) / 2) + m ≤ 4 * n := by
  set r := (gauMinDist θ S - 1) / 2; have hrn : r ≤ n := gauErrorRadius_le θ S
  have hs : 2 ^ m ≤ 2 ^ (4 * (n - r)) := by
    have h := singleton_gau_bound θ S
    rw [show 16 = 2 ^ 4 by rfl, ← pow_mul] at h; rwa [hcard] at h
  have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hs; omega
/-- Integer and real Singleton-like bounds for 4-tier standard-form codes over
`chainFamilyB ∪ chainFamilyC`. -/
theorem singleton_stdCodeBC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB ∪ chainFamilyC)
    {n k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) :
    let C : Set (Fin n → RingTheta θ) :=
      reindexCode (stdCodeBC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) e
    4 * ((gauMinDist θ C - 1) / 2) + (4 * k₀ + 3 * k₁ + 2 * k₂ + k₃) ≤ 4 * n ∧
      (((gauMinDist θ C - 1) / 2 : ℕ) : ℝ) ≤
        (n : ℝ) - ((k₀ : ℝ) + 3 * (k₁ : ℝ) / 4 + (k₂ : ℝ) / 2 + (k₃ : ℝ) / 4) := by
  intro C
  have hnat := singleton_linear_aux C (by
    change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeBC hθ,
      nat_pow_type4])
  refine ⟨hnat, ?_⟩
  have hR : (4 : ℝ) * (((gauMinDist θ C - 1) / 2 : ℕ) : ℝ) +
      (4 * (k₀ : ℝ) + 3 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + (k₃ : ℝ)) ≤ 4 * (n : ℝ) := by
    exact_mod_cast hnat
  linarith
/-- Integer and real Singleton-like bounds for 2-tier standard-form codes over `chainFamilyA`. -/
theorem singleton_stdCodeA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) {n k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) :
    let C : Set (Fin n → RingTheta θ) := reindexCode (stdCodeA A₀₁ A₀₂ A₁₂) e
    2 * ((gauMinDist θ C - 1) / 2) + (2 * k₀ + k₁) ≤ 2 * n ∧
      (((gauMinDist θ C - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) - ((k₀ : ℝ) + (k₁ : ℝ) / 2) := by
  intro C
  have h4 := singleton_linear_aux C (by
    change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeA hθ,
      nat_pow_type2])
  have hnat : 2 * ((gauMinDist θ C - 1) / 2) + (2 * k₀ + k₁) ≤ 2 * n := by omega
  refine ⟨hnat, ?_⟩
  have hR : (2 : ℝ) * (((gauMinDist θ C - 1) / 2 : ℕ) : ℝ) + (2 * (k₀ : ℝ) + (k₁ : ℝ)) ≤
      2 * (n : ℝ) := by exact_mod_cast hnat
  linarith

/-- Maximum Gau Distance Separable (MGDS) code predicate. -/
@[expose] def IsMGDS (θ : ZMod 4 × ZMod 4) {n : ℕ} (C : Set (Fin n → RingTheta θ)) : Prop :=
  C.Nontrivial ∧ Nat.card C = 16 ^ (n - (gauMinDist θ C - 1) / 2)
/-- For `1 ≤ n`, `Set.univ` has `(n, 16 ^ n, 1)` and satisfies `IsMGDS`. -/
theorem isMGDS_univ (θ : ZMod 4 × ZMod 4) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Set.univ : Set (Fin n → RingTheta θ)) = 16 ^ n ∧
      gauMinDist θ (Set.univ : Set (Fin n → RingTheta θ)) = 1 ∧
      IsMGDS θ (Set.univ : Set (Fin n → RingTheta θ)) := by
  have hcard : Nat.card (Set.univ : Set (Fin n → RingTheta θ)) = 16 ^ n := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun, natCard_ringTheta,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial DnaBase := ⟨⟨DnaBase.A, DnaBase.G, by decide⟩⟩
  have hd : gauMinDist θ (Set.univ : Set (Fin n → RingTheta θ)) = 1 := by
    rw [gauMinDist_eq_hammingMinDist_image, Set.image_univ,
      (gauVec_bijective θ n).surjective.range_eq, Set.hammingMinDist_univ]
  exact ⟨hcard, hd, gauMinDist_pos_iff.mp (by omega), by rw [hcard, hd]; simp⟩
/-- Any code `C` of length `n ≥ 1` with `Nat.card C = 4` and `gauMinDist θ C = 2 * n` achieves
Plotkin-like and 4-ary DNA Singleton equality while satisfying `¬ IsMGDS θ C`. -/
theorem optimal_of_card_four_gauMinDist_two_mul {θ : ZMod 4 × ZMod 4} {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin n → RingTheta θ)} (hcard : Nat.card C = 4) (hd : gauMinDist θ C = 2 * n) :
    ¬ IsMGDS θ C ∧ Nat.card (gauVec θ '' C) = 4 ^ (2 * n - (gauVec θ '' C).hammingMinDist + 1) ∧
      3 * n < 2 * gauMinDist θ C ∧
      Nat.card C = (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) := by
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, ?_, by omega, ?_⟩
  · rw [hcard, hd, show n - (2 * n - 1) / 2 = 1 by omega, pow_one] at heq; omega
  · rw [Nat.card_image_of_injective (gauVec_injective θ n) _,
      ← gauMinDist_eq_hammingMinDist_image, hd, show 2 * n - 2 * n + 1 = 1 by omega, pow_one,
      hcard]
  · rw [hd, hcard, show 2 * (2 * n) - 3 * n = n by omega, show 2 * (2 * n) = 4 * n by ring,
      Nat.mul_div_cancel _ hn]

/-! ### Plotkin-like Bound, Corollaries, and Optimal Two-Torsion Code Families -/

/-- Elementwise shell sizes on `RingTheta θ`: `6` at distance `1` and `9` at distance `2`. -/
theorem card_gauDist_shells_elem (θ : ZMod 4 × ZMod 4) (m : RingTheta θ) :
    Nat.card {y : RingTheta θ | gauDist θ m y = 1} = 6 ∧
      Nat.card {y : RingTheta θ | gauDist θ m y = 2} = 9 := by
  let e : RingTheta θ ≃ (Fin 1 → RingTheta θ) :=
    { toFun := fun y _ ↦ y, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim 0 i) }
  have hshell : ∀ r, Nat.card {y : RingTheta θ | gauDist θ m y = r} =
      Nat.card (gauShell θ (e m) r) := fun r ↦ Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, by simpa [gauShell, gauVecDist_eq_sum, e] using hy⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨e.symm f, by simpa [gauShell, gauVecDist_eq_sum, e] using hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (e.apply_symm_apply f) }
  rw [hshell 1, hshell 2, natCard_gauShell_eq_hammingSphereVolume,
    natCard_gauShell_eq_hammingSphereVolume]; norm_num [TauCeti.hammingSphereVolume_def]
/-- Lower bound on total pairwise Generalized Gau distance across a finite code `S`. -/
theorem gauMinDist_mul_card_mul_sub_one_le_sum (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) (S : Finset (Fin n → RingTheta θ)) (hS : (S : Set _) ⊆ C) :
    S.card * (S.card - 1) * gauMinDist θ C ≤ ∑ x ∈ S, ∑ y ∈ S, gauVecDist θ x y := by
  classical
  have hrow : ∀ x ∈ S, (S.card - 1) * gauMinDist θ C ≤ ∑ y ∈ S, gauVecDist θ x y := fun x hx ↦ by
    rw [← Finset.add_sum_erase _ _ hx, gauVecDist_self, zero_add,
      ← Finset.card_erase_of_mem hx, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun y hy ↦
      gauMinDist_le (hS hx) (hS (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1.symm
  simpa [smul_eq_mul, mul_assoc] using Finset.card_nsmul_le_sum S _ _ hrow
/-- Column-sum Cauchy–Schwarz upper bound $2 \sum_{x,y \in S} d_{G(\theta)}(x,y) \leq 3n|S|^2$. -/
theorem two_mul_sum_gauVecDist_le (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (S : Finset (Fin n → RingTheta θ)) :
    2 * (∑ x ∈ S, ∑ y ∈ S, gauVecDist θ x y) ≤ 3 * n * S.card ^ 2 := by
  classical have hinj : Set.InjOn (gauVec θ (n := n)) S := (gauVec_injective θ n).injOn
  have hsum : (∑ x ∈ S.image (gauVec θ), ∑ y ∈ S.image (gauVec θ), hammingDist x y) =
      ∑ x ∈ S, ∑ y ∈ S, gauVecDist θ x y := by
    rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun y _ ↦ hammingDist_gauVec θ x y
  have hcs := TauCeti.card_mul_sum_hammingDist_le (S.image (gauVec θ))
  rw [DnaBase.card_eq, Fintype.card_fin, hsum,
    Finset.card_image_of_injective _ (gauVec_injective θ n)] at hcs; linarith
/-- Division-free Plotkin-like bound when `3 * n < 2 * gauMinDist θ C`. -/
theorem plotkin_gau_mul_sub_le {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (h : 3 * n < 2 * gauMinDist θ C) :
    Nat.card C * (2 * gauMinDist θ C - 3 * n) ≤ 2 * gauMinDist θ C := by
  have hcond : (Fintype.card DnaBase - 1) * Fintype.card (Fin (2 * n)) <
      Fintype.card DnaBase * (gauVec θ '' C).hammingMinDist := by
    rw [DnaBase.card_eq, Fintype.card_fin, ← gauMinDist_eq_hammingMinDist_image]; omega
  have hp := TauCeti.plotkin_natCard_mul_sub_le hcond
  rw [Nat.card_image_of_injective (gauVec_injective θ n) C, DnaBase.card_eq, Fintype.card_fin,
    ← gauMinDist_eq_hammingMinDist_image,
    show 4 * gauMinDist θ C - (4 - 1) * (2 * n) = 2 * (2 * gauMinDist θ C - 3 * n) by omega] at hp
  linarith
/-- Plotkin-like bound when `3 * n < 2 * gauMinDist θ C`. -/
theorem plotkin_gau_bound {θ : ZMod 4 × ZMod 4} {n : ℕ}
    {C : Set (Fin n → RingTheta θ)} (h : 3 * n < 2 * gauMinDist θ C) :
    Nat.card C ≤ (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (plotkin_gau_mul_sub_le h)
private lemma plotkin_linear_real_aux {θ : ZMod 4 × ZMod 4} {n M : ℕ} {α : ℝ}
    (S : Set (Fin n → RingTheta θ)) (hcard : Nat.card S = M) (hrpow : (16 : ℝ) ^ α = (M : ℝ))
    (hd : 3 * n < 2 * gauMinDist θ S) :
    α ≤ Real.logb 16 ((2 * (gauMinDist θ S : ℝ)) / (2 * (gauMinDist θ S : ℝ) - 3 * (n : ℝ))) := by
  set d := gauMinDist θ S
  have hcast : ((Nat.card S : ℝ)) * ((2 * d - 3 * n : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
    exact_mod_cast plotkin_gau_mul_sub_le hd
  rw [hcard, Nat.cast_sub (by omega)] at hcast; push_cast at hcast
  have hden : (0 : ℝ) < 2 * (d : ℝ) - 3 * (n : ℝ) := by
    have : (3 * n : ℝ) < (2 * d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_pos : 0 < d := by omega
  have hquot : (0 : ℝ) < (2 * (d : ℝ)) / (2 * (d : ℝ) - 3 * (n : ℝ)) :=
    div_pos (by positivity) hden
  rwa [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 16) hquot, hrpow, le_div_iff₀ hden]

/-- Base-16 logarithmic Plotkin-like bound for 4-tier standard-form codes over
`chainFamilyB ∪ chainFamilyC`. -/
theorem plotkin_stdCodeBC_real {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB ∪ chainFamilyC)
    {n k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ)) (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ)) (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ)) (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ)) (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g)
    (hd : 3 * n < 2 * gauMinDist θ
      (reindexCode (stdCodeBC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) e :
        Set (Fin n → RingTheta θ))) :
    let C : Set (Fin n → RingTheta θ) :=
      reindexCode (stdCodeBC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄) e
    (k₀ : ℝ) + 3 * (k₁ : ℝ) / 4 + (k₂ : ℝ) / 2 + (k₃ : ℝ) / 4 ≤
      Real.logb 16 ((2 * (gauMinDist θ C : ℝ)) / (2 * (gauMinDist θ C : ℝ) - 3 * (n : ℝ))) :=
  plotkin_linear_real_aux _
    (by change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeBC hθ])
    (rpow_sixteen_type4 k₀ k₁ k₂ k₃) hd
/-- Base-16 logarithmic Plotkin-like bound for 2-tier standard-form codes over `chainFamilyA`. -/
theorem plotkin_stdCodeA_real {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) {n k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ)) (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (e : Fin n ≃ Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁)
    (hd : 3 * n < 2 * gauMinDist θ
      (reindexCode (stdCodeA A₀₁ A₀₂ A₁₂) e : Set (Fin n → RingTheta θ))) :
    let C : Set (Fin n → RingTheta θ) := reindexCode (stdCodeA A₀₁ A₀₂ A₁₂) e
    (k₀ : ℝ) + (k₁ : ℝ) / 2 ≤
      Real.logb 16 ((2 * (gauMinDist θ C : ℝ)) / (2 * (gauMinDist θ C : ℝ) - 3 * (n : ℝ))) :=
  plotkin_linear_real_aux _
    (by change Nat.card (reindexCode _ e) = _; rw [natCard_reindexCode, natCard_stdCodeA hθ])
    (rpow_sixteen_type2 k₀ k₁) hd

/-- One-generator linear code $\langle \mathbf{a} \rangle \subseteq \mathcal{R}_\theta^n$. -/
@[expose] def spanVecCode {θ : ZMod 4 × ZMod 4} {n : ℕ} (a : Fin n → RingTheta θ) :
    LinearCode (RingTheta θ) (Fin n) := Submodule.span (RingTheta θ) {a}
private abbrev repCoord : Fin 4 → ZMod 4 × ZMod 4 := ![(0, 0), (1, 0), (0, 1), (1, 1)]
private abbrev OrbitInjOn (θ : ZMod 4 × ZMod 4) (S : Finset (ZMod 4 × ZMod 4)) : Prop :=
  ∀ q ∈ S, ∀ k₁ k₂ : Fin 4, mulTable θ (repCoord k₁) q = mulTable θ (repCoord k₂) q → k₁ = k₂
private lemma two_torsion_coords (θ : ZMod 4 × ZMod 4) :
    ((2 : RingTheta θ).re, (2 : RingTheta θ).im) = (2, 0) ∧
      ((2 * wElem θ).re, (2 * wElem θ).im) = (0, 2) ∧
      ((2 + 2 * wElem θ).re, (2 + 2 * wElem θ).im) = (2, 2) := by
  refine ⟨rfl, ?_, ?_⟩ <;> (ext <;> simp [wElem_def])
private lemma spanVecCode_optimal_aux {θ : ZMod 4 × ZMod 4} {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → RingTheta θ) (S : Finset (ZMod 4 × ZMod 4))
    (hS : S ⊆ {(2, 0), (0, 2), (2, 2)}) (haS : ∀ i, ((a i).re, (a i).im) ∈ S)
    (horb : OrbitInjOn θ S) :
    let C : Set (Fin n → RingTheta θ) := spanVecCode a
    Nat.card C = 4 ∧ gauMinDist θ C = 2 * n ∧ ¬ IsMGDS θ C ∧
      Nat.card C = (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) := by
  intro C; let reps : Fin 4 → RingTheta θ := fun k ↦ mkR θ (repCoord k).1 (repCoord k).2
  have hrep_inj_at : ∀ i : Fin n, ∀ k₁ k₂ : Fin 4,
      reps k₁ * a i = reps k₂ * a i → k₁ = k₂ := fun i k₁ k₂ heq ↦
    horb _ (haS i) k₁ k₂ (by
      change mulTable θ ((reps k₁).re, (reps k₁).im) _ = mulTable θ ((reps k₂).re, (reps k₂).im) _
      rw [← mul_coords_eq_mulTable, ← mul_coords_eq_mulTable, heq])
  have hrep_inj : Function.Injective fun k : Fin 4 ↦ reps k • a := fun k₁ k₂ hk ↦
    hrep_inj_at ⟨0, hn⟩ k₁ k₂ (congrFun hk ⟨0, hn⟩)
  have hmem : ∀ x, x ∈ spanVecCode a ↔ ∃ k : Fin 4, reps k • a = x := fun x ↦ by
    rw [spanVecCode, Submodule.mem_span_singleton]; refine ⟨?_, fun ⟨k, h⟩ ↦ ⟨reps k, h⟩⟩
    rintro ⟨r, rfl⟩
    obtain ⟨k, hk⟩ := (by decide : ∀ (θ' p : ZMod 4 × ZMod 4), ∃ k : Fin 4,
      ∀ q ∈ ({(2, 0), (0, 2), (2, 2)} : Finset (ZMod 4 × ZMod 4)),
        mulTable θ' p q = mulTable θ' (repCoord k) q) θ (r.re, r.im)
    refine ⟨k, funext fun i ↦ ?_⟩
    have hi := hk _ (hS (haS i))
    change mulTable θ (r.re, r.im) _ = mulTable θ ((reps k).re, (reps k).im) _ at hi
    rw [← mul_coords_eq_mulTable, ← mul_coords_eq_mulTable] at hi
    exact (QuadraticAlgebra.ext (congrArg Prod.fst hi) (congrArg Prod.snd hi)).symm
  let e : Fin 4 ≃ spanVecCode a := Equiv.ofBijective (fun k ↦ ⟨reps k • a, (hmem _).mpr ⟨k, rfl⟩⟩)
    ⟨fun _ _ h ↦ hrep_inj (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by obtain ⟨k, rfl⟩ := (hmem x).mp hx; exact ⟨k, rfl⟩⟩
  have hcard : Nat.card C = 4 := by
    change Nat.card (spanVecCode a) = 4
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd_pair : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → gauVecDist θ (reps k₁ • a) (reps k₂ • a) = 2 * n := by
    intro k₁ k₂ hne
    have hd1 : ∀ (θ' p : ZMod 4 × ZMod 4), ∀ q ∈ ({(2, 0), (0, 2), (2, 2)} : Finset _),
        mulTable θ' p q ∈ ({(0, 0), (2, 0), (0, 2), (2, 2)} : Finset _) := by decide
    have hd2 : ∀ p ∈ ({(0, 0), (2, 0), (0, 2), (2, 2)} : Finset (ZMod 4 × ZMod 4)),
        ∀ q ∈ ({(0, 0), (2, 0), (0, 2), (2, 2)} : Finset (ZMod 4 × ZMod 4)), p ≠ q →
          min 1 (((gauCoordToIdx p).1 + 3 * (gauCoordToIdx q).1 : Fin 4).1) +
            min 1 (((gauCoordToIdx p).2 + 3 * (gauCoordToIdx q).2 : Fin 4).1) = 2 := by decide
    have hcoord : ∀ i : Fin n, gauDist θ (reps k₁ * a i) (reps k₂ * a i) = 2 := fun i ↦
      hd2 _ (mul_coords_eq_mulTable θ _ _ ▸ hd1 θ _ _ (hS (haS i)))
        _ (mul_coords_eq_mulTable θ _ _ ▸ hd1 θ _ _ (hS (haS i))) fun hpq ↦
        hne (hrep_inj_at i k₁ k₂ (QuadraticAlgebra.ext (congrArg Prod.fst hpq)
          (congrArg Prod.snd hpq)))
    rw [gauVecDist_eq_sum]
    simpa [mul_comm] using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hnt : C.Nontrivial :=
    ⟨reps 0 • a, (hmem _).mpr ⟨0, rfl⟩, reps 1 • a, (hmem _).mpr ⟨1, rfl⟩,
      fun h ↦ absurd (hrep_inj h) (by decide)⟩
  have hd : gauMinDist θ C = 2 * n := by
    refine le_antisymm (gauMinDist_le_two_mul θ _)
      ((le_gauMinDist_iff hnt).mpr fun x hx y hy h ↦ ?_)
    obtain ⟨k₁, rfl⟩ := (hmem x).mp hx; obtain ⟨k₂, rfl⟩ := (hmem y).mp hy
    exact (hd_pair k₁ k₂ fun hk ↦ h (congrArg (fun k ↦ reps k • a) hk)).ge
  have hopt := optimal_of_card_four_gauMinDist_two_mul hn hcard hd
  exact ⟨hcard, hd, hopt.1, hopt.2.2.2⟩

/-- Optimal `(n, 4, 2n)` Plotkin code over `chainFamilyB` generated by `a i ∈ {2, 2+2w}`. -/
theorem plotkin_optimal_span_familyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → RingTheta θ)
    (ha : ∀ i, a i ∈ ({2, 2 + 2 * wElem θ} : Set (RingTheta θ))) :
    let C : Set (Fin n → RingTheta θ) := spanVecCode a
    Nat.card C = 4 ∧ gauMinDist θ C = 2 * n ∧ ¬ IsMGDS θ C ∧
      Nat.card C = (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) := by
  obtain ⟨hc2, _, hc22w⟩ := two_torsion_coords θ
  refine spanVecCode_optimal_aux hn a {(2, 0), (2, 2)} (by decide) (fun i ↦ ?_)
    ((by decide : ∀ p ∈ chainFamilyB, OrbitInjOn p {(2, 0), (2, 2)}) θ hθ)
  rcases ha i with h | h; · rw [h, hc2]; decide
  · rw [Set.mem_singleton_iff.mp h, hc22w]; decide
/-- Optimal `(n, 4, 2n)` Plotkin code over `chainFamilyC` generated by `a i ∈ {2, 2w}`. -/
theorem plotkin_optimal_span_familyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → RingTheta θ)
    (ha : ∀ i, a i ∈ ({2, 2 * wElem θ} : Set (RingTheta θ))) :
    let C : Set (Fin n → RingTheta θ) := spanVecCode a
    Nat.card C = 4 ∧ gauMinDist θ C = 2 * n ∧ ¬ IsMGDS θ C ∧
      Nat.card C = (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) := by
  obtain ⟨hc2, hc2w, _⟩ := two_torsion_coords θ
  refine spanVecCode_optimal_aux hn a {(2, 0), (0, 2)} (by decide) (fun i ↦ ?_)
    ((by decide : ∀ p ∈ chainFamilyC, OrbitInjOn p {(2, 0), (0, 2)}) θ hθ)
  rcases ha i with h | h; · rw [h, hc2]; decide
  · rw [Set.mem_singleton_iff.mp h, hc2w]; decide
/-- Optimal `(n, 4, 2n)` Plotkin code over `chainFamilyA` generated by `a i ∈ {2, 2w, 2+2w}`. -/
theorem plotkin_optimal_span_familyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → RingTheta θ)
    (ha : ∀ i, a i ∈ ({2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ))) :
    let C : Set (Fin n → RingTheta θ) := spanVecCode a
    Nat.card C = 4 ∧ gauMinDist θ C = 2 * n ∧ ¬ IsMGDS θ C ∧
      Nat.card C = (2 * gauMinDist θ C) / (2 * gauMinDist θ C - 3 * n) := by
  obtain ⟨hc2, hc2w, hc22w⟩ := two_torsion_coords θ
  refine spanVecCode_optimal_aux hn a {(2, 0), (0, 2), (2, 2)} (by decide) (fun i ↦ ?_)
    ((by decide : ∀ p ∈ chainFamilyA, OrbitInjOn p {(2, 0), (0, 2), (2, 2)}) θ hθ)
  rcases ha i with h | h | h; · rw [h, hc2]; decide
  · rw [h, hc2w]; decide
  · rw [Set.mem_singleton_iff.mp h, hc22w]; decide

end Papers.arxiv_2110_09089
