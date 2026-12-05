module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478,
   https://arxiv.org/abs/2103.14478. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14478.OperatorNormFProperty
public import PaperLib.Analysis.SequenceSpace.WeightedLp

/-!
# Pointwise Weighted $\ell^p(X, \omega)$ Banach Algebras

This module formalizes Theorem 2.8 from Section 2 (lines 256–265) of Dedania and Patel
(`arXiv:2103.14478`): for any nonempty set $X$, weight $\omega : X \to [1, \infty)$, and
$1 \le p < \infty$, the pointwise Banach algebra $\ell^p(X, \omega)$ satisfies
$\|f\|_{p\omega\mathrm{op}} = \|f\|_\infty$ for every $f \in \ell^p(X, \omega)$, and is never a
regular normed algebra when $X$ is infinite.

## Main declarations

* `Papers.arxiv_2103_14478.PointwiseWeightedLp`: commutative non-unital Banach algebra
  $\ell^p(X, \omega)$ for $1 \le p < \infty$ and $\omega : X \to [1, \infty)$, isometrically
  equivalent to `SequenceSpace.WeightedLp (ENNReal.ofReal p) ω _ ℂ`.
* `Papers.arxiv_2103_14478.PointwiseWeightedLp.opNorm_mul_eq_iSup_norm`:
  $\|f\|_{p\omega\mathrm{op}} = \sup_{x \in X} |f(x)|$.
* `Papers.arxiv_2103_14478.PointwiseWeightedLp.norm_sum_inv_weight_single`,
  `Papers.arxiv_2103_14478.PointwiseWeightedLp.norm_sum_inv_weight_single_lt_card`,
  `Papers.arxiv_2103_14478.PointwiseWeightedLp.opNorm_mul_sum_inv_weight_single_lt_one`,
  `Papers.arxiv_2103_14478.PointwiseWeightedLp.not_regularNormedAlgebra_of_infinite`:
  norm evaluation on weighted unit point-mass sums and non-regularity on infinite sets.

## Source correspondence

* `Latest_Draft_HVD+JGP.tex` (lines 256–265):
  * Definition of $\ell^p(X, \omega)$ (lines 256–257): `PointwiseWeightedLp`,
    `PointwiseWeightedLp.instNonUnitalNormedCommRing`, `PointwiseWeightedLp.instCompleteSpace`.
  * Theorem 2.8 (lines 259–265): `PointwiseWeightedLp.opNorm_mul_eq_iSup_norm`,
    `PointwiseWeightedLp.not_regularNormedAlgebra_of_infinite`.

## Formalization Notes

* Line 264: In the proof of non-regularity on infinite $X$, the element $f_n = \sum_{k=1}^n
  \delta_{x_k}/\omega(x_k)$ has $\|f_n\|_{p\omega} = n^{1/p} < n$ when $p > 1$ and $n \ge 2$
  (`norm_sum_inv_weight_single`, `norm_sum_inv_weight_single_lt_card`), and
  $\|f_n\|_{p\omega\mathrm{op}} = \max_k \omega(x_k)^{-1} < 1$ when $\omega > 1$ on the support
  (`opNorm_mul_sum_inv_weight_single_lt_one`), though $\|f_n\|_{p\omega\mathrm{op}} \le 1 <
  n^{1/p} = \|f_n\|_{p\omega}$ still refutes regularity for $n \ge 2$
  (`not_regularNormedAlgebra_of_infinite`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_14478

/-- The commutative pointwise Banach algebra $\ell^p(X, \omega)$ for `1 ≤ p` and
`ω : X → [1, ∞)`, wrapping `SequenceSpace.WeightedLp (ENNReal.ofReal p) ω _ ℂ` to prevent
orphan algebraic instances. -/
@[ext]
structure PointwiseWeightedLp {X : Type*} {p : ℝ} (hp : 1 ≤ p) {ω : X → ℝ}
    (hω : ∀ x : X, 1 ≤ ω x) : Type _ where
  /-- Construct an element of `PointwiseWeightedLp` from `SequenceSpace.WeightedLp`. -/
  toPointwise ::
  /-- Underlying `SequenceSpace.WeightedLp` element. -/
  ofPointwise : SequenceSpace.WeightedLp (ENNReal.ofReal p) ω
    (fun x ↦ zero_lt_one.trans_le (hω x)) ℂ

namespace PointwiseWeightedLp

section AlgebraStructure

variable {X : Type*} {p : ℝ} {hp : 1 ≤ p} {ω : X → ℝ} {hω : ∀ x : X, 1 ≤ ω x}

/-- `1 ≤ ENNReal.ofReal p` whenever `1 ≤ p`. -/
theorem fact_one_le (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using hp⟩

/-- Strict positivity of `(ENNReal.ofReal p).toReal` when `1 ≤ p`. -/
theorem toReal_ofReal_pos (hp : 1 ≤ p) : 0 < (ENNReal.ofReal p).toReal := by
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  exact zero_lt_one.trans_le hp

/-- Equivalence with `SequenceSpace.WeightedLp`. -/
@[expose] def equiv (hp : 1 ≤ p) (hω : ∀ x : X, 1 ≤ ω x) :
    PointwiseWeightedLp hp hω ≃
      SequenceSpace.WeightedLp (ENNReal.ofReal p) ω (fun x ↦ zero_lt_one.trans_le (hω x)) ℂ :=
  ⟨ofPointwise, toPointwise, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `AddCommGroup` structure on `PointwiseWeightedLp hp hω`. -/
instance instAddCommGroup : AddCommGroup (PointwiseWeightedLp hp hω) :=
  (equiv hp hω).addCommGroup

/-- Additive equivalence with `SequenceSpace.WeightedLp`. -/
@[expose] def addEquiv (hp : 1 ≤ p) (hω : ∀ x : X, 1 ≤ ω x) :
    PointwiseWeightedLp hp hω ≃+
      SequenceSpace.WeightedLp (ENNReal.ofReal p) ω (fun x ↦ zero_lt_one.trans_le (hω x)) ℂ :=
  { equiv hp hω with map_add' _ _ := rfl }

/-- `Module ℂ` structure on `PointwiseWeightedLp hp hω`. -/
instance instModule : Module ℂ (PointwiseWeightedLp hp hω) :=
  (addEquiv hp hω).module ℂ

/-- `LinearEquiv` with `SequenceSpace.WeightedLp`. -/
@[expose] def linearEquiv (hp : 1 ≤ p) (hω : ∀ x : X, 1 ≤ ω x) :
    PointwiseWeightedLp hp hω ≃ₗ[ℂ]
      SequenceSpace.WeightedLp (ENNReal.ofReal p) ω (fun x ↦ zero_lt_one.trans_le (hω x)) ℂ :=
  { addEquiv hp hω with map_smul' _ _ := rfl }

/-- `NormedAddCommGroup` structure on `PointwiseWeightedLp hp hω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PointwiseWeightedLp hp hω) :=
  have _ := fact_one_le hp
  NormedAddCommGroup.induced _ _
    (linearEquiv hp hω : PointwiseWeightedLp hp hω ≃ₗ[ℂ] _)
    (linearEquiv hp hω).injective

/-- `NormedSpace ℂ` structure on `PointwiseWeightedLp hp hω`. -/
instance instNormedSpace : NormedSpace ℂ (PointwiseWeightedLp hp hω) :=
  have _ := fact_one_le hp
  NormedSpace.induced ℂ _ _ (linearEquiv hp hω : PointwiseWeightedLp hp hω ≃ₗ[ℂ] _)

/-- Norm of `f : PointwiseWeightedLp hp hω` equals `‖f.ofPointwise‖`. -/
@[simp]
theorem norm_ofPointwise (f : PointwiseWeightedLp hp hω) : ‖f.ofPointwise‖ = ‖f‖ :=
  rfl

/-- Linear isometric equivalence with `SequenceSpace.WeightedLp`. -/
def linearIsometryEquiv (hp : 1 ≤ p) (hω : ∀ x : X, 1 ≤ ω x)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    PointwiseWeightedLp hp hω ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedLp (ENNReal.ofReal p) ω (fun x ↦ zero_lt_one.trans_le (hω x)) ℂ :=
  { linearEquiv hp hω with norm_map' _ := rfl }

/-- Completeness of `PointwiseWeightedLp hp hω`. -/
instance instCompleteSpace : CompleteSpace (PointwiseWeightedLp hp hω) := by
  have _ := fact_one_le hp
  exact (linearIsometryEquiv hp hω).toIsometryEquiv.completeSpace_iff.2 inferInstance

@[simp]
theorem ofPointwise_zero_apply (x : X) :
    (0 : PointwiseWeightedLp hp hω).ofPointwise x = 0 :=
  rfl

@[simp]
theorem ofPointwise_add_apply (f g : PointwiseWeightedLp hp hω) (x : X) :
    (f + g).ofPointwise x = f.ofPointwise x + g.ofPointwise x :=
  rfl

@[simp]
theorem ofPointwise_neg_apply (f : PointwiseWeightedLp hp hω) (x : X) :
    (-f).ofPointwise x = -f.ofPointwise x :=
  rfl

@[simp]
theorem ofPointwise_smul_apply (c : ℂ) (f : PointwiseWeightedLp hp hω) (x : X) :
    (c • f).ofPointwise x = c * f.ofPointwise x :=
  rfl

@[simp]
theorem ofPointwise_sum_apply {ι : Type*} (u : Finset ι)
    (F : ι → PointwiseWeightedLp hp hω) (x : X) :
    (∑ i ∈ u, F i).ofPointwise x = ∑ i ∈ u, (F i).ofPointwise x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih => simp [Finset.sum_insert hi, ih]

/-- Each coordinate norm satisfies `‖f.ofPointwise x‖ ≤ ‖f‖`. -/
theorem norm_apply_le_norm (f : PointwiseWeightedLp hp hω) (x : X) :
    ‖f.ofPointwise x‖ ≤ ‖f‖ := by
  have h1 : ‖f.ofPointwise x‖ ≤ ω x * ‖f.ofPointwise x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (hω x)
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le (fact_one_le hp).out).ne'
  exact h1.trans (SequenceSpace.WeightedLp.norm_mul_apply_le_norm hp0 f.ofPointwise x)

/-- The range of `x ↦ ‖f.ofPointwise x‖` is bounded above. -/
theorem bddAbove_norm_range (f : PointwiseWeightedLp hp hω) :
    BddAbove (Set.range fun x : X ↦ ‖f.ofPointwise x‖) :=
  ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact norm_apply_le_norm f x⟩

/-- Supremum-norm domination `‖f‖_∞ ≤ ‖f‖_{p,ω}`. -/
theorem iSup_norm_le_norm (f : PointwiseWeightedLp hp hω) :
    (⨆ x : X, ‖f.ofPointwise x‖) ≤ ‖f‖ := by
  by_cases hX : Nonempty X
  · exact ciSup_le fun x ↦ norm_apply_le_norm f x
  · let _ : IsEmpty X := not_nonempty_iff.mp hX
    rw [Real.iSup_of_isEmpty]
    exact norm_nonneg f

/-- Summability of weighted `p`-th powers for the pointwise product of two elements. -/
theorem summable_pointwise_mul (f g : PointwiseWeightedLp hp hω) :
    Summable fun x : X ↦
      (ω x * ‖f.ofPointwise x * g.ofPointwise x‖) ^ (ENNReal.ofReal p).toReal := by
  have hp_pos := toReal_ofReal_pos hp
  let M : ℝ := ⨆ x : X, ‖f.ofPointwise x‖
  have hsum := (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g.ofPointwise).mul_left
    (M ^ (ENNReal.ofReal p).toReal)
  refine Summable.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg
      (mul_nonneg (zero_lt_one.trans_le (hω x)).le (norm_nonneg _)) _) (fun x ↦ ?_) hsum
  have hx_le : ‖f.ofPointwise x‖ ≤ M := le_ciSup (bddAbove_norm_range f) x
  have hterm : ω x * ‖f.ofPointwise x * g.ofPointwise x‖ =
      ‖f.ofPointwise x‖ * (ω x * ‖g.ofPointwise x‖) := by
    rw [norm_mul]; ring
  have hg_nn : 0 ≤ ω x * ‖g.ofPointwise x‖ :=
    mul_nonneg (zero_lt_one.trans_le (hω x)).le (norm_nonneg _)
  rw [hterm, Real.mul_rpow (norm_nonneg _) hg_nn]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) hx_le hp_pos.le) (Real.rpow_nonneg hg_nn _)

/-- Pointwise multiplication on `PointwiseWeightedLp hp hω`. -/
instance instMul : Mul (PointwiseWeightedLp hp hω) where
  mul f g :=
    toPointwise (SequenceSpace.WeightedLp.ofSummableRpow
      (fun x ↦ f.ofPointwise x * g.ofPointwise x) (toReal_ofReal_pos hp)
      (summable_pointwise_mul f g))

@[simp]
theorem ofPointwise_mul_apply (f g : PointwiseWeightedLp hp hω) (x : X) :
    (f * g).ofPointwise x = f.ofPointwise x * g.ofPointwise x :=
  rfl

/-- Sharp pointwise-product norm bound `‖f * g‖ ≤ (⨆ x, ‖f.ofPointwise x‖) * ‖g‖`. -/
theorem norm_mul_le_iSup_mul (f g : PointwiseWeightedLp hp hω) :
    ‖f * g‖ ≤ (⨆ x : X, ‖f.ofPointwise x‖) * ‖g‖ := by
  have hp_pos := toReal_ofReal_pos hp
  let M : ℝ := ⨆ x : X, ‖f.ofPointwise x‖
  have hM_nn : 0 ≤ M := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsum_g := SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g.ofPointwise
  have htsum_g : ∑' x : X, (ω x * ‖g.ofPointwise x‖) ^ (ENNReal.ofReal p).toReal =
      ‖g‖ ^ (ENNReal.ofReal p).toReal :=
    (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_pos g.ofPointwise).tsum_eq
  have htsum_fg :
      ∑' x : X, (ω x * ‖(f * g).ofPointwise x‖) ^ (ENNReal.ofReal p).toReal ≤
        (M * ‖g‖) ^ (ENNReal.ofReal p).toReal := by
    calc ∑' x : X, (ω x * ‖(f * g).ofPointwise x‖) ^ (ENNReal.ofReal p).toReal
        ≤ ∑' x : X, M ^ (ENNReal.ofReal p).toReal *
            (ω x * ‖g.ofPointwise x‖) ^ (ENNReal.ofReal p).toReal := by
          refine (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos
              (f * g).ofPointwise).tsum_le_tsum
            (fun x ↦ ?_) (hsum_g.mul_left _)
          have hx_le : ‖f.ofPointwise x‖ ≤ M := le_ciSup (bddAbove_norm_range f) x
          have hterm : ω x * ‖(f * g).ofPointwise x‖ =
              ‖f.ofPointwise x‖ * (ω x * ‖g.ofPointwise x‖) := by
            rw [ofPointwise_mul_apply, norm_mul]; ring
          have hg_nn : 0 ≤ ω x * ‖g.ofPointwise x‖ :=
            mul_nonneg (zero_lt_one.trans_le (hω x)).le (norm_nonneg _)
          rw [hterm, Real.mul_rpow (norm_nonneg _) hg_nn]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hx_le hp_pos.le) (Real.rpow_nonneg hg_nn _)
      _ = M ^ (ENNReal.ofReal p).toReal *
            ∑' x : X, (ω x * ‖g.ofPointwise x‖) ^ (ENNReal.ofReal p).toReal := tsum_mul_left
      _ = (M * ‖g‖) ^ (ENNReal.ofReal p).toReal := by
          rw [htsum_g, Real.mul_rpow hM_nn (norm_nonneg _)]
  rw [← norm_ofPointwise (f * g), SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos]
  have htsum_nn : 0 ≤ ∑' x : X, (ω x * ‖(f * g).ofPointwise x‖) ^ (ENNReal.ofReal p).toReal :=
    tsum_nonneg fun x ↦ Real.rpow_nonneg
      (mul_nonneg (zero_lt_one.trans_le (hω x)).le (norm_nonneg _)) _
  calc (∑' x : X, (ω x * ‖(f * g).ofPointwise x‖) ^ (ENNReal.ofReal p).toReal) ^
        (1 / (ENNReal.ofReal p).toReal)
      ≤ ((M * ‖g‖) ^ (ENNReal.ofReal p).toReal) ^ (1 / (ENNReal.ofReal p).toReal) :=
        Real.rpow_le_rpow htsum_nn htsum_fg (one_div_nonneg.mpr hp_pos.le)
    _ = M * ‖g‖ := by
        rw [← Real.rpow_mul (mul_nonneg hM_nn (norm_nonneg g)),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Commutative non-unital Banach algebra structure on `PointwiseWeightedLp hp hω`. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (PointwiseWeightedLp hp hω) where
  __ := instNormedAddCommGroup
  __ := instMul
  mul_assoc f g h := by ext x; simp [mul_assoc]
  left_distrib f g h := by ext x; simp [mul_add]
  right_distrib f g h := by ext x; simp [add_mul]
  zero_mul f := by ext x; simp
  mul_zero f := by ext x; simp
  mul_comm f g := by ext x; simp [mul_comm]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g :=
    (norm_mul_le_iSup_mul f g).trans
      (mul_le_mul_of_nonneg_right (iSup_norm_le_norm f) (norm_nonneg g))

/-- `ℂ` acts compatibly on the left of pointwise products in `PointwiseWeightedLp hp hω`. -/
instance instIsScalarTower :
    IsScalarTower ℂ (PointwiseWeightedLp hp hω) (PointwiseWeightedLp hp hω) where
  smul_assoc c f g := by ext x; simp [mul_assoc]

/-- `ℂ` commutes with left multiplication in `PointwiseWeightedLp hp hω`. -/
instance instSMulCommClass :
    SMulCommClass ℂ (PointwiseWeightedLp hp hω) (PointwiseWeightedLp hp hω) where
  smul_comm c f g := by ext x; simp [mul_left_comm]

/-- Point mass in `PointwiseWeightedLp hp hω`. -/
def single (x : X) (c : ℂ) : PointwiseWeightedLp hp hω :=
  let := Classical.decEq X
  toPointwise (SequenceSpace.WeightedLp.single (ENNReal.ofReal p) x c)

@[simp]
theorem ofPointwise_single_self (x : X) (c : ℂ) :
    (single (hp := hp) (hω := hω) x c).ofPointwise x = c := by
  classical
  simp [single, SequenceSpace.WeightedLp.single_apply]

theorem ofPointwise_single_of_ne {x y : X} (c : ℂ) (hne : y ≠ x) :
    (single (hp := hp) (hω := hω) x c).ofPointwise y = 0 := by
  classical
  simp [single, SequenceSpace.WeightedLp.single_apply, hne]

@[simp]
theorem norm_single (x : X) (c : ℂ) :
    ‖(single (hp := hp) (hω := hω) x c)‖ = ω x * ‖c‖ := by
  classical
  rw [← norm_ofPointwise]
  have hsingle : (single (hp := hp) (hω := hω) x c).ofPointwise =
      SequenceSpace.WeightedLp.single (ENNReal.ofReal p) x c := by
    ext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [ofPointwise_single_of_ne _ hy, SequenceSpace.WeightedLp.single_apply, hy]
  rw [hsingle]
  exact SequenceSpace.WeightedLp.norm_single (zero_lt_one.trans_le (fact_one_le hp).out) x c

/-- Exact norm of a finite sum of distinct weighted unit point masses
$\sum_{x \in u} \delta_x / \omega(x)$ in $\ell^p(X, \omega)$ equals `(#u)^{1/p}`. -/
theorem norm_sum_inv_weight_single (u : Finset X) :
    ‖∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1‖ =
      (u.card : ℝ) ^ (1 / p) := by
  classical
  let s : PointwiseWeightedLp hp hω :=
    ∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1
  have hp_pos := toReal_ofReal_pos hp
  have hval : ∀ y : X, s.ofPointwise y = if y ∈ u then (ω y : ℂ)⁻¹ else 0 := fun y ↦ by
    dsimp only [s]
    rw [ofPointwise_sum_apply]
    split_ifs with hy
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hxy.symm, mul_zero]
      · intro h; exact absurd hy h
    · exact Finset.sum_eq_zero fun x hx ↦ by
        have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
        rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hne, mul_zero]
  have hout : ∀ y ∉ u, (ω y * ‖s.ofPointwise y‖) ^ (ENNReal.ofReal p).toReal = 0 := fun y hy ↦ by
    simp [hval y, hy, hp_pos.ne']
  rw [← norm_ofPointwise s, SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos,
    tsum_eq_sum hout]
  have hsum1 : ∑ y ∈ u, (ω y * ‖s.ofPointwise y‖) ^ (ENNReal.ofReal p).toReal = u.card := by
    trans ∑ _y ∈ u, (1 : ℝ)
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [hval y, hy, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans_le (hω y)).le,
        mul_inv_cancel₀ (zero_lt_one.trans_le (hω y)).ne']
    · simp
  rw [hsum1, ENNReal.toReal_ofReal (zero_le_one.trans hp)]

/-- In the pointwise Banach algebra $\ell^p(X, \omega)$ ($1 \le p < \infty$, $\omega \ge 1$),
the operator norm of left multiplication by `f` equals `‖f‖_∞ = ⨆ x, ‖f x‖`. -/
theorem opNorm_mul_eq_iSup_norm (f : PointwiseWeightedLp hp hω) :
    ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f‖ =
      ⨆ x : X, ‖f.ofPointwise x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      fun g ↦ norm_mul_le_iSup_mul f g
  · by_cases hX : Nonempty X
    · refine ciSup_le fun x ↦ ?_
      let ux : PointwiseWeightedLp hp hω := ((ω x : ℂ)⁻¹) • single x 1
      have hωx_pos : 0 < ω x := zero_lt_one.trans_le (hω x)
      have hux_norm : ‖ux‖ = 1 := by
        dsimp only [ux]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hωx_pos.le, norm_single,
          norm_one, mul_one, inv_mul_cancel₀ hωx_pos.ne']
      have hmul_ux : f * ux = ((ω x : ℂ)⁻¹) • single x (f.ofPointwise x) := by
        ext y
        by_cases hy : y = x
        · subst hy
          simp [ux, mul_comm]
        · simp [ux, ofPointwise_single_of_ne _ hy]
      have hmul_norm : ‖f * ux‖ = ‖f.ofPointwise x‖ := by
        rw [hmul_ux, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hωx_pos.le,
          norm_single, ← mul_assoc, inv_mul_cancel₀ hωx_pos.ne', one_mul]
      have hle := (ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f).le_opNorm ux
      change ‖f * ux‖ ≤ ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f‖ * ‖ux‖ at hle
      rwa [hux_norm, mul_one, hmul_norm] at hle
    · let _ : IsEmpty X := not_nonempty_iff.mp hX
      rw [Real.iSup_of_isEmpty]
      exact norm_nonneg _

/-- Whenever `X` is infinite, the norm on the pointwise Banach algebra $\ell^p(X, \omega)$ is
not regular. -/
theorem not_regularNormedAlgebra_of_infinite [Infinite X]
    (hp : 1 ≤ p) (hω : ∀ x : X, 1 ≤ ω x) :
    ¬ RegularNormedAlgebra ℂ (PointwiseWeightedLp hp hω) := by
  classical
  intro hreg
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  let u : Finset X := {x₁, x₂}
  let f : PointwiseWeightedLp hp hω :=
    ∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1
  have hnorm_f : ‖f‖ = (2 : ℝ) ^ (1 / p) := by
    have hu : u.card = 2 := Finset.card_pair hne
    simpa [u, hu] using norm_sum_inv_weight_single (hp := hp) (hω := hω) u
  have hop_f : ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f‖ ≤ 1 := by
    rw [opNorm_mul_eq_iSup_norm]
    refine ciSup_le fun y ↦ ?_
    dsimp only [f]
    rw [ofPointwise_sum_apply]
    by_cases hy1 : y = x₁
    · subst hy1
      rw [Finset.sum_pair hne, ofPointwise_smul_apply, ofPointwise_single_self,
        ofPointwise_smul_apply, ofPointwise_single_of_ne _ hne, mul_one, mul_zero, add_zero,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans_le (hω y)).le]
      exact inv_le_one_of_one_le₀ (hω y)
    · by_cases hy2 : y = x₂
      · subst hy2
        rw [Finset.sum_pair hne, ofPointwise_smul_apply, ofPointwise_single_of_ne _ hne.symm,
          ofPointwise_smul_apply, ofPointwise_single_self, mul_zero, zero_add, mul_one,
          norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans_le (hω y)).le]
        exact inv_le_one_of_one_le₀ (hω y)
      · rw [Finset.sum_eq_zero fun x hx ↦ ?_]
        · simp
        · simp only [u, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hy1, mul_zero]
          · rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hy2, mul_zero]
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / p) :=
    Real.one_lt_rpow (by norm_num) (one_div_pos.mpr (zero_lt_one.trans_le hp))
  have heq : ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f‖ = ‖f‖ :=
    ContinuousLinearMap.opNorm_mul_apply ℂ (PointwiseWeightedLp hp hω) f
  linarith

/-- Whenever `1 < p` and `2 ≤ u.card`, the finite sum
$f_u = \sum_{x \in u} \delta_x / \omega(x)$ satisfies $\|f_u\|_{p\omega} < \#u$. -/
theorem norm_sum_inv_weight_single_lt_card (hp1 : 1 < p) {u : Finset X} (hu : 2 ≤ u.card) :
    ‖∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1‖ < (u.card : ℝ) := by
  rw [norm_sum_inv_weight_single]
  have hcard : (1 : ℝ) < (u.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hu)
  have hlt : 1 / p < 1 := (div_lt_one (zero_lt_one.trans hp1)).mpr hp1
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hcard hlt

/-- Whenever `u.Nonempty` and `1 < ω x` for all `x ∈ u`, the finite sum
$f_u = \sum_{x \in u} \delta_x / \omega(x)$ has operator norm strictly less than `1`. -/
theorem opNorm_mul_sum_inv_weight_single_lt_one {u : Finset X} (hu : u.Nonempty)
    (hω_gt : ∀ x ∈ u, 1 < ω x) :
    ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω)
      (∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1)‖ < 1 := by
  classical
  let f : PointwiseWeightedLp hp hω :=
    ∑ x ∈ u, ((ω x : ℂ)⁻¹) • single (hp := hp) (hω := hω) x 1
  let M : ℝ := u.sup' hu fun x ↦ (ω x)⁻¹
  have hM_lt : M < 1 := (Finset.sup'_lt_iff hu).mpr fun x hx ↦
    inv_lt_one_of_one_lt₀ (hω_gt x hx)
  have hle : ‖ContinuousLinearMap.mul ℂ (PointwiseWeightedLp hp hω) f‖ ≤ M := by
    rw [opNorm_mul_eq_iSup_norm]
    have _ : Nonempty X := ⟨hu.choose⟩
    refine ciSup_le fun y ↦ ?_
    dsimp only [f]
    rw [ofPointwise_sum_apply]
    by_cases hy : y ∈ u
    · rw [Finset.sum_eq_single y]
      · rw [ofPointwise_smul_apply, ofPointwise_single_self, mul_one, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans_le (hω y)).le]
        exact Finset.le_sup' (fun x ↦ (ω x)⁻¹) hy
      · intro x _ hxy
        rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hxy.symm, mul_zero]
      · intro h; exact absurd hy h
    · rw [Finset.sum_eq_zero fun x hx ↦ ?_]
      · rw [norm_zero]
        exact le_trans (inv_nonneg.mpr (zero_lt_one.trans_le (hω hu.choose)).le)
          (Finset.le_sup' (fun x ↦ (ω x)⁻¹) hu.choose_spec)
      · have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
        rw [ofPointwise_smul_apply, ofPointwise_single_of_ne _ hne, mul_zero]
  exact hle.trans_lt hM_lt

end AlgebraStructure

end PointwiseWeightedLp

end Papers.arxiv_2103_14478
