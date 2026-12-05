module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2103_11449.TernaryIndex
public import TauCeti.Analysis.LocallyConvex.DualProjectiveLimit
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import PaperLib.Analysis.LocallyConvex.SilvaSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Kondratiev Hilbert Scale, Fréchet Space $\mathfrak{S}_1$, and Silva Space $\mathfrak{S}_{-1}$

Topological vector space foundation for Section 3.1 (``) of Daniel Alpay,
Paula Cerejeiras, and Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic
processes*, `arXiv:2103.11449`.

## Main declarations

- `KondratievWeight`, `weight_zero_eq_one_of_mul`, `expBase3Weight`,
  `tsum_expBase3Weight_pow_neg_two`: admissible weights (``, ``),
  Proposition ``, and the canonical base-3 exponential weight.
- `WeightedHilbert`, `WeightedHilbert.embedLe`, `WeightedHilbert.isCompactOperator_embedLe`,
  `stepEmbed`: weighted Hilbert scale $\mathcal{H}_p(\mathbf{c})$ (``) and compact
  inclusions for $q < p$.
- `tendsto_norm_sq_embedLe`, `tendsto_norm_embedLe`, `counterexample_missing_sqrt_norm`,
  `counterexample_limit_norm_missing_sqrt`: repaired Proposition `` and
  counterexamples to the missing square root in the un-rooted norm expression.
- `KondratievTest` ($\mathfrak{S}_1 = \bigcap_{p \ge 0} \mathcal{H}_p$, ``) and
  `KondratievDual` ($\mathfrak{S}_{-1} = \bigcup_{p \ge 0} \mathcal{H}_{-p}$, ``):
  Fréchet/Silva spaces, Propositions `` and ``, compact-domain
  continuous factorization, and topological duality `KondratievTest.strongDualEquiv` via
  `dualityPairing`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_11449

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal

/-! ### Kondratiev weights -/

/-- An admissible Kondratiev weight sequence $\mathbf{c} = (c_\nu)_{\nu \in \mathcal{I}}$
satisfying $c_\nu \ge 1$, submultiplicativity $c_\nu c_\mu \le c_{\nu + \mu}$ whenever
$\nu + \mu \in \mathcal{I}$, and $\sum_\nu c_\nu^{-2d} < \infty$ for all $d \ge 1$. -/
structure KondratievWeight where
  /-- The weight value $c_\nu \in \mathbb{R}$ at each ternary multi-index $\nu$. -/
  val : TernaryIndex ℕ → ℝ
  /-- Every weight satisfies $1 \le c_\nu$. -/
  one_le : ∀ ν, 1 ≤ val ν
  /-- Submultiplicativity $c_\nu c_\mu \le c_{\nu+\mu}$ on addable ternary multi-indices. -/
  submul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ), val ν * val μ ≤ val (ν.addOfCanAdd h)
  /-- Summability $\sum_{\nu \in \mathcal{I}} c_\nu^{-2d} < \infty$ for all $d \ge 1$. -/
  summable_pow_neg_two :
    ∀ d : ℕ, 1 ≤ d → Summable (fun ν : TernaryIndex ℕ ↦ val ν ^ (-(2 * (d : ℤ))))

namespace KondratievWeight

variable (w : KondratievWeight)

theorem pos (ν : TernaryIndex ℕ) : 0 < w.val ν := lt_of_lt_of_le zero_lt_one (w.one_le ν)
theorem ne_zero (ν : TernaryIndex ℕ) : w.val ν ≠ 0 := (w.pos ν).ne'
theorem zpow_pos (ν : TernaryIndex ℕ) (p : ℤ) : 0 < w.val ν ^ p := _root_.zpow_pos (w.pos ν) p
theorem zpow_nonneg (ν : TernaryIndex ℕ) (p : ℤ) : 0 ≤ w.val ν ^ p := (w.zpow_pos ν p).le
theorem zpow_ne_zero (ν : TernaryIndex ℕ) (p : ℤ) : w.val ν ^ p ≠ 0 := (w.zpow_pos ν p).ne'

theorem zpow_le_zpow (ν : TernaryIndex ℕ) {p q : ℤ} (h : p ≤ q) :
    w.val ν ^ p ≤ w.val ν ^ q := zpow_le_zpow_right₀ (w.one_le ν) h

theorem zpow_le_one (ν : TernaryIndex ℕ) {p : ℤ} (h : p ≤ 0) :
    w.val ν ^ p ≤ 1 := by simpa using w.zpow_le_zpow ν h

/-- For any integer $k \ge 1$, the inverse weight $c_\nu^{-k}$ vanishes along `cofinite`. -/
theorem tendsto_zpow_neg_cofinite {k : ℤ} (hk : 1 ≤ k) :
    Tendsto (fun ν : TernaryIndex ℕ ↦ w.val ν ^ (-k)) cofinite (𝓝 0) := by
  have hsum := w.summable_pow_neg_two 1 le_rfl
  have hsq_zero : Tendsto (fun ν : TernaryIndex ℕ ↦ w.val ν ^ (-2 : ℤ)) cofinite (𝓝 0) := by
    simpa using hsum.tendsto_cofinite_zero
  have hsqrt_zero :
      Tendsto (fun ν : TernaryIndex ℕ ↦ Real.sqrt (w.val ν ^ (-2 : ℤ))) cofinite (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  refine squeeze_zero (fun ν ↦ w.zpow_nonneg ν (-k)) (fun ν ↦ ?_) hsqrt_zero
  rw [← Real.sqrt_sq (w.zpow_nonneg ν (-k))]
  apply Real.sqrt_le_sqrt
  rw [← zpow_natCast, ← zpow_mul]
  exact w.zpow_le_zpow ν (by omega)

end KondratievWeight

/-- Any weight sequence $c : \mathcal{I} \to \mathbb{R}$ with $c_{\mathbf{0}} \ne 0$ that is
strictly multiplicative on addable ternary multi-indices satisfies $c_{\mathbf{0}} = 1$. -/
theorem weight_zero_eq_one_of_mul {c : TernaryIndex ℕ → ℝ} (hc0 : c 0 ≠ 0)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ), c ν * c μ = c (ν.addOfCanAdd h)) :
    c 0 = 1 := by
  have h := hmul (TernaryIndex.canAdd_zero_left (0 : TernaryIndex ℕ))
  rw [TernaryIndex.addOfCanAdd_zero_left] at h
  exact mul_right_cancel₀ hc0 (by simpa using h)

/-- A multiplicative `KondratievWeight` satisfies $c_{\mathbf{0}} = 1$. -/
theorem KondratievWeight.val_zero_eq_one_of_mul (w : KondratievWeight)
    (hmul : ∀ {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ),
      w.val ν * w.val μ = w.val (ν.addOfCanAdd h)) :
    w.val 0 = 1 := weight_zero_eq_one_of_mul (w.ne_zero 0) hmul

private theorem exp_zpow_neg_two_mul (n d : ℕ) :
    Real.exp (n : ℝ) ^ (-(2 * (d : ℤ))) = (Real.exp (-(2 * (d : ℝ)))) ^ n := by
  rw [show -(2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

private theorem exp_neg_two_mul_lt_one {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-(2 * (d : ℝ))) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- The canonical exponential base-3 Kondratiev weight
$c_\nu = \exp\bigl(\sum_k 3^k \nu_k\bigr)$. -/
noncomputable def expBase3Weight : KondratievWeight where
  val ν := Real.exp (TernaryIndex.ternaryIndexNatEquiv ν : ℝ)
  one_le ν := Real.one_le_exp (Nat.cast_nonneg _)
  submul {ν μ} h := by
    rw [← Real.exp_add, TernaryIndex.ternaryIndexNatEquiv_addOfCanAdd h, Nat.cast_add]
  summable_pow_neg_two d hd := by
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-(2 * (d : ℝ)))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_mul_lt_one hd)
    rw [← TernaryIndex.ternaryIndexNatEquiv.summable_iff] at hgeom
    exact hgeom.congr fun ν ↦ (exp_zpow_neg_two_mul (TernaryIndex.ternaryIndexNatEquiv ν) d).symm

@[simp] theorem expBase3Weight_val (ν : TernaryIndex ℕ) :
    expBase3Weight.val ν = Real.exp (TernaryIndex.ternaryIndexNatEquiv ν : ℝ) := by rfl

theorem expBase3Weight_zero : expBase3Weight.val 0 = 1 := by
  simp [expBase3Weight_val]

theorem one_lt_expBase3Weight {ν : TernaryIndex ℕ} (hν : ν ≠ 0) :
    1 < expBase3Weight.val ν := by
  rw [expBase3Weight_val, Real.one_lt_exp_iff]
  have hpos : 0 < TernaryIndex.ternaryIndexNatEquiv ν :=
    Nat.pos_of_ne_zero (mt TernaryIndex.ternaryIndexNatEquiv_eq_zero_iff.mp hν)
  exact_mod_cast hpos

theorem expBase3Weight_mul {ν μ : TernaryIndex ℕ} (h : ν.CanAdd μ) :
    expBase3Weight.val ν * expBase3Weight.val μ =
      expBase3Weight.val (ν.addOfCanAdd h) := by
  simp only [expBase3Weight_val, ← Real.exp_add,
    TernaryIndex.ternaryIndexNatEquiv_addOfCanAdd h, Nat.cast_add]

/-- Exact geometric sum identity for the canonical base-3 Kondratiev weight:
$\sum_{\nu \in \mathcal{I}} c_\nu^{-2d} = (1 - e^{-2d})^{-1}$ for every $d \ge 1$. -/
theorem tsum_expBase3Weight_pow_neg_two (d : ℕ) (hd : 1 ≤ d) :
    ∑' ν : TernaryIndex ℕ, expBase3Weight.val ν ^ (-(2 * (d : ℤ))) =
      (1 - Real.exp (-(2 * (d : ℝ))))⁻¹ := by
  have hcongr : (fun ν : TernaryIndex ℕ ↦ expBase3Weight.val ν ^ (-(2 * (d : ℤ)))) =
      fun ν ↦ (Real.exp (-(2 * (d : ℝ)))) ^ (TernaryIndex.ternaryIndexNatEquiv ν) :=
    funext fun ν ↦ by rw [expBase3Weight_val, exp_zpow_neg_two_mul]
  rw [hcongr, TernaryIndex.ternaryIndexNatEquiv.tsum_eq
    (fun n : ℕ ↦ (Real.exp (-(2 * (d : ℝ)))) ^ n)]
  exact tsum_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_mul_lt_one hd)

/-! ### Weighted Hilbert spaces $\mathcal{H}_p(\mathbf{c})$ -/

/-- The weighted Hilbert space $\mathcal{H}_p(\mathbf{c})$ of complex sequences
$(f_\nu)_{\nu \in \mathcal{I}}$ with $\sum_\nu |f_\nu|^2 c_\nu^{2p} < \infty$, represented
isometrically via the weighted $\ell^2$ sequence `toLp` with entries $c_\nu^p f_\nu$. -/
structure WeightedHilbert (w : KondratievWeight) (p : ℤ) where
  /-- The isometric representative in $\ell^2(\mathcal{I}, \mathbb{C})$ given by
  $\nu \mapsto c_\nu^p f_\nu$. -/
  toLp : lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2

namespace WeightedHilbert

variable {w : KondratievWeight} {p : ℤ}

/-- The $\nu$-th sequence coefficient $f_\nu = c_\nu^{-p} (\mathrm{toLp}\ f)_\nu$. -/
noncomputable def coeff (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) : ℂ :=
  ((w.val ν ^ (-p) : ℝ) : ℂ) * f.toLp ν

theorem coeff_def (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    f.coeff ν = ((w.val ν ^ (-p) : ℝ) : ℂ) * f.toLp ν := by rfl

theorem toLp_apply (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    f.toLp ν = ((w.val ν ^ p : ℝ) : ℂ) * f.coeff ν := by
  rw [coeff_def, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (w.ne_zero ν),
    add_neg_cancel, zpow_zero, Complex.ofReal_one, one_mul]

theorem toLp_injective : Function.Injective (toLp : WeightedHilbert w p → _) :=
  fun f g h ↦ by cases f; cases g; congr

@[ext]
theorem ext {f g : WeightedHilbert w p} (h : ∀ ν, f.coeff ν = g.coeff ν) : f = g := by
  apply toLp_injective
  ext ν
  rw [f.toLp_apply ν, g.toLp_apply ν, h ν]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedHilbert w p) := by
  let _ : Zero (WeightedHilbert w p) := ⟨⟨0⟩⟩
  let _ : Add (WeightedHilbert w p) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
  let _ : Neg (WeightedHilbert w p) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
  let _ : Sub (WeightedHilbert w p) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
  let _ : SMul ℕ (WeightedHilbert w p) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
  let _ : SMul ℤ (WeightedHilbert w p) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
  let _ : AddCommGroup (WeightedHilbert w p) :=
    toLp_injective.addCommGroup toLp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let f : WeightedHilbert w p →+ lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2 :=
    { toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact NormedAddCommGroup.induced (WeightedHilbert w p) (lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2)
    f toLp_injective

@[simp] theorem toLp_zero : (0 : WeightedHilbert w p).toLp = 0 := by rfl
@[simp] theorem toLp_add (f g : WeightedHilbert w p) : (f + g).toLp = f.toLp + g.toLp := by rfl
@[simp] theorem toLp_neg (f : WeightedHilbert w p) : (-f).toLp = -f.toLp := by rfl
@[simp] theorem toLp_sub (f g : WeightedHilbert w p) : (f - g).toLp = f.toLp - g.toLp := by rfl
@[simp] theorem norm_eq_toLp (f : WeightedHilbert w p) : ‖f‖ = ‖f.toLp‖ := by rfl

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (WeightedHilbert w p) := by
  let _ : SMul ℂ (WeightedHilbert w p) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩
  let _ : Module ℂ (WeightedHilbert w p) :=
    toLp_injective.module ℂ { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add }
      (fun _ _ ↦ rfl)
  let f : WeightedHilbert w p →ₗ[ℂ] lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2 :=
    { toFun := toLp, map_add' := toLp_add, map_smul' := fun _ _ ↦ rfl }
  exact InnerProductSpace.induced f

@[simp] theorem toLp_smul (c : ℂ) (f : WeightedHilbert w p) : (c • f).toLp = c • f.toLp := by rfl
@[simp] theorem inner_eq_toLp (f g : WeightedHilbert w p) :
    inner ℂ f g = inner ℂ f.toLp g.toLp := by rfl

noncomputable instance instModuleReal : Module ℝ (WeightedHilbert w p) :=
  Module.compHom (WeightedHilbert w p) (algebraMap ℝ ℂ)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedHilbert w p) :=
  ⟨fun r c f ↦ by
    apply toLp_injective
    change ((r : ℂ) * c) • f.toLp = (r : ℂ) • (c • f.toLp)
    rw [mul_smul]⟩

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (WeightedHilbert w p) :=
  NormedSpace.restrictScalars ℝ ℂ (WeightedHilbert w p)

@[simp] theorem toLp_smul_real (r : ℝ) (f : WeightedHilbert w p) :
    (r • f).toLp = r • f.toLp := by
  change ((r : ℂ) • f).toLp = r • f.toLp
  rw [toLp_smul]
  ext ν
  change ((r : ℂ) • f.toLp) ν = (r • f.toLp) ν
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]

@[simp] theorem coeff_zero (ν : TernaryIndex ℕ) : (0 : WeightedHilbert w p).coeff ν = 0 := by
  simp [coeff_def]
@[simp] theorem coeff_add (f g : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    (f + g).coeff ν = f.coeff ν + g.coeff ν := by simp [coeff_def, mul_add]
@[simp] theorem coeff_neg (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    (-f).coeff ν = -f.coeff ν := by simp [coeff_def]
@[simp] theorem coeff_sub (f g : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    (f - g).coeff ν = f.coeff ν - g.coeff ν := by simp [coeff_def, mul_sub]
@[simp] theorem coeff_smul (c : ℂ) (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    (c • f).coeff ν = c * f.coeff ν := by
  simp only [coeff_def, toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem coeff_smul_real (r : ℝ) (f : WeightedHilbert w p) (ν : TernaryIndex ℕ) :
    (r • f).coeff ν = (r : ℂ) * f.coeff ν := by
  simp only [coeff_def, toLp_smul_real, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]; ring

/-- Isometric linear equivalence between `WeightedHilbert w p` and
$\ell^2(\mathcal{I}, \mathbb{C})$. -/
noncomputable def toLpEquiv :
    WeightedHilbert w p ≃ₗᵢ[ℂ] lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2 where
  toFun := toLp
  invFun x := ⟨x⟩
  map_add' := toLp_add
  map_smul' := toLp_smul
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' := norm_eq_toLp

@[simp] theorem toLpEquiv_apply (f : WeightedHilbert w p) : toLpEquiv f = f.toLp := by rfl
@[simp] theorem toLpEquiv_symm_apply (x : lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2) :
    (toLpEquiv (w := w) (p := p)).symm x = ⟨x⟩ := by rfl

noncomputable instance instCompleteSpace : CompleteSpace (WeightedHilbert w p) := by
  rw [completeSpace_iff_isComplete_range (toLpEquiv (w := w) (p := p)).isometry.isUniformInducing]
  rw [(toLpEquiv (w := w) (p := p)).surjective.range_eq]
  exact isComplete_univ

private theorem norm_weighted_sq (w : KondratievWeight) (p : ℤ) (ν : TernaryIndex ℕ) (z : ℂ) :
    ‖((w.val ν ^ p : ℝ) : ℂ) * z‖ ^ (2 : ℝ) = ‖z‖ ^ 2 * w.val ν ^ (2 * p) := by
  rw [Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (w.zpow_nonneg ν p), mul_pow, ← zpow_natCast, ← zpow_mul,
    show p * (2 : ℕ) = 2 * p by push_cast; ring, mul_comm]

/-- Norm-squared formula $\|f\|_{\mathcal{H}_p}^2 = \sum_\nu |f_\nu|^2 c_\nu^{2p}$. -/
theorem norm_sq_eq_tsum (f : WeightedHilbert w p) :
    ‖f‖ ^ 2 = ∑' ν : TernaryIndex ℕ, ‖f.coeff ν‖ ^ 2 * w.val ν ^ (2 * p) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hlp := lp.norm_rpow_eq_tsum h2 f.toLp
  have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [htoReal, Real.rpow_two] at hlp
  rw [norm_eq_toLp, hlp]
  exact tsum_congr fun ν ↦ by rw [f.toLp_apply ν, norm_weighted_sq]

/-- Norm-squared formula at negative index $-p$ ($p \in \mathbb{N}$). -/
theorem norm_sq_neg_eq_tsum {p : ℕ} (f : WeightedHilbert w (-↑p)) :
    ‖f‖ ^ 2 = ∑' ν : TernaryIndex ℕ, ‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p : ℤ))) := by
  simpa [mul_neg] using norm_sq_eq_tsum f

theorem summable_coeff_sq (f : WeightedHilbert w p) :
    Summable (fun ν : TernaryIndex ℕ ↦ ‖f.coeff ν‖ ^ 2 * w.val ν ^ (2 * p)) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun ν : TernaryIndex ℕ ↦ ‖f.toLp ν‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff h2).mp (lp.memℓp f.toLp)
  have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [htoReal] at hsum
  exact hsum.congr fun ν ↦ by rw [f.toLp_apply ν, norm_weighted_sq]

theorem summable_coeff_sq_neg {p : ℕ} (f : WeightedHilbert w (-↑p)) :
    Summable (fun ν : TernaryIndex ℕ ↦ ‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p : ℤ)))) := by
  simpa [mul_neg] using summable_coeff_sq f

/-- Construct an element of $\mathcal{H}_p(\mathbf{c})$ from a coefficient sequence with
summable weighted $\ell^2$ norm. -/
noncomputable def ofCoeff (c : TernaryIndex ℕ → ℂ)
    (hc : Summable (fun ν : TernaryIndex ℕ ↦ ‖c ν‖ ^ 2 * w.val ν ^ (2 * p))) :
    WeightedHilbert w p :=
  ⟨⟨fun ν ↦ ((w.val ν ^ p : ℝ) : ℂ) * c ν, by
    change Memℓp (fun ν : TernaryIndex ℕ ↦ ((w.val ν ^ p : ℝ) : ℂ) * c ν) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htoReal]
    exact hc.congr fun ν ↦ (norm_weighted_sq w p ν (c ν)).symm⟩⟩

@[simp] theorem coeff_ofCoeff (c : TernaryIndex ℕ → ℂ)
    (hc : Summable (fun ν : TernaryIndex ℕ ↦ ‖c ν‖ ^ 2 * w.val ν ^ (2 * p)))
    (ν : TernaryIndex ℕ) : (ofCoeff c hc).coeff ν = c ν := by
  rw [coeff_def]
  change ((w.val ν ^ (-p) : ℝ) : ℂ) * (((w.val ν ^ p : ℝ) : ℂ) * c ν) = c ν
  rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (w.ne_zero ν),
    neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul]

/-- The $\nu$-th coordinate evaluation functional on $\mathcal{H}_p(\mathbf{c})$. -/
noncomputable def coeffCLM (ν : TernaryIndex ℕ) : WeightedHilbert w p →L[ℂ] ℂ :=
  (((w.val ν ^ (-p) : ℝ) : ℂ) • lp.evalCLM ℂ (fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν).comp
    toLpEquiv.toLinearIsometry.toContinuousLinearMap

@[simp] theorem coeffCLM_apply (ν : TernaryIndex ℕ) (f : WeightedHilbert w p) :
    coeffCLM (w := w) (p := p) ν f = f.coeff ν := by
  rw [coeffCLM, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    toLpEquiv_apply, coeff_def]
  rfl

/-- The basis vector $\mathbf{e}^\nu \in \mathcal{H}_p(\mathbf{c})$ with coefficient `1` at
$\nu$ and `0` elsewhere, having norm $c_\nu^p$. -/
noncomputable def basis (ν : TernaryIndex ℕ) : WeightedHilbert w p :=
  ⟨lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν ((w.val ν ^ p : ℝ) : ℂ)⟩

theorem coeff_basis (ν μ : TernaryIndex ℕ) :
    (basis (w := w) (p := p) ν).coeff μ = if μ = ν then 1 else 0 := by
  rw [coeff_def]
  change ((w.val μ ^ (-p) : ℝ) : ℂ) *
    lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν ((w.val ν ^ p : ℝ) : ℂ) μ = _
  rw [lp.single_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, ← Complex.ofReal_mul, ← zpow_add₀ (w.ne_zero μ), neg_add_cancel,
      zpow_zero, Complex.ofReal_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]

@[simp] theorem coeff_basis_self (ν : TernaryIndex ℕ) :
    (basis (w := w) (p := p) ν).coeff ν = 1 := by simp [coeff_basis]

@[simp] theorem coeff_basis_of_ne {ν μ : TernaryIndex ℕ} (h : μ ≠ ν) :
    (basis (w := w) (p := p) ν).coeff μ = 0 := by simp [coeff_basis, h]

theorem norm_basis (ν : TernaryIndex ℕ) :
    ‖basis (w := w) (p := p) ν‖ = w.val ν ^ p := by
  rw [norm_eq_toLp]
  change ‖lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 2 ν ((w.val ν ^ p : ℝ) : ℂ)‖ = w.val ν ^ p
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Complex.norm_real,
    Real.norm_of_nonneg (w.zpow_nonneg ν p)]

private noncomputable def embedDiag (w : KondratievWeight) {p q : ℤ} (h : q ≤ p) :
    lp (fun _ : TernaryIndex ℕ ↦ ℂ) ∞ :=
  ⟨fun ν ↦ ((w.val ν ^ (q - p) : ℝ) : ℂ), by
    change Memℓp (fun ν : TernaryIndex ℕ ↦ ((w.val ν ^ (q - p) : ℝ) : ℂ)) ∞
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨ν, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (w.zpow_nonneg ν (q - p))]
    exact w.zpow_le_one ν (by omega)⟩

private theorem norm_embedDiag_le (w : KondratievWeight) {p q : ℤ} (h : q ≤ p) :
    ‖embedDiag w h‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun ν ↦ ?_
  change ‖((w.val ν ^ (q - p) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (w.zpow_nonneg ν (q - p))]
  exact w.zpow_le_one ν (by omega)

/-- Continuous linear inclusion $\mathcal{H}_p(\mathbf{c}) \hookrightarrow
\mathcal{H}_q(\mathbf{c})$ for $q \le p$, preserving sequence coefficients. -/
noncomputable def embedLe (w : KondratievWeight) {p q : ℤ} (h : q ≤ p) :
    WeightedHilbert w p →L[ℂ] WeightedHilbert w q :=
  (toLpEquiv (w := w) (p := q)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) (embedDiag w h)).comp
      (toLpEquiv (w := w) (p := p)).toLinearIsometry.toContinuousLinearMap)

@[simp] theorem coeff_embedLe {p q : ℤ} (h : q ≤ p) (f : WeightedHilbert w p)
    (ν : TernaryIndex ℕ) : (embedLe w h f).coeff ν = f.coeff ν := by
  rw [coeff_def, embedLe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    toLpEquiv_apply, toLpEquiv_symm_apply]
  change ((w.val ν ^ (-q) : ℝ) : ℂ) *
    (lp.diagonalCLM (p := 2) (embedDiag w h) f.toLp ν) = f.coeff ν
  rw [lp.diagonalCLM_apply]
  change ((w.val ν ^ (-q) : ℝ) : ℂ) * (((w.val ν ^ (q - p) : ℝ) : ℂ) * f.toLp ν) = f.coeff ν
  rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (w.ne_zero ν),
    show -q + (q - p) = -p by ring, coeff_def]

theorem norm_embedLe_le {p q : ℤ} (h : q ≤ p) (f : WeightedHilbert w p) :
    ‖embedLe w h f‖ ≤ ‖f‖ := by
  have h1 : ‖embedLe w h f‖ = ‖lp.diagonalCLM (p := 2) (embedDiag w h) f.toLp‖ := by
    rw [embedLe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.norm_map, toLpEquiv_apply]
  rw [h1]
  calc ‖lp.diagonalCLM (p := 2) (embedDiag w h) f.toLp‖
      ≤ ‖lp.diagonalCLM (p := 2) (embedDiag w h)‖ * ‖f.toLp‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖embedDiag w h‖ * ‖f‖ := by rw [lp.norm_diagonalCLM, norm_eq_toLp]
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_embedDiag_le w h) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

theorem embedLe_injective {p q : ℤ} (h : q ≤ p) :
    Function.Injective (embedLe w h) := fun _ _ hfg ↦ by
  ext ν
  simpa only [coeff_embedLe] using congr_arg (fun x : WeightedHilbert w q ↦ x.coeff ν) hfg

theorem embedLe_comp {p q r : ℤ} (hqr : r ≤ q) (hpq : q ≤ p) :
    (embedLe w hqr).comp (embedLe w hpq) = embedLe w (hqr.trans hpq) := by
  ext f ν; simp

@[simp] theorem embedLe_basis {p q : ℤ} (h : q ≤ p) (ν : TernaryIndex ℕ) :
    embedLe w h (basis (w := w) (p := p) ν) = basis (w := w) (p := q) ν := by
  ext μ; simp [coeff_basis]

/-- For every strict drop $q < p$, the inclusion
$\mathcal{H}_p(\mathbf{c}) \hookrightarrow \mathcal{H}_q(\mathbf{c})$ is a compact operator. -/
theorem isCompactOperator_embedLe (w : KondratievWeight) {p q : ℤ} (h : q < p) :
    IsCompactOperator (embedLe w h.le) := by
  have hd : Tendsto (fun ν : TernaryIndex ℕ ↦ ‖embedDiag w h.le ν‖) cofinite (𝓝 0) := by
    have hEq : (fun ν : TernaryIndex ℕ ↦ ‖embedDiag w h.le ν‖) =
        fun ν ↦ w.val ν ^ (-(p - q)) := funext fun ν ↦ by
      change ‖((w.val ν ^ (q - p) : ℝ) : ℂ)‖ = w.val ν ^ (-(p - q))
      rw [Complex.norm_real, Real.norm_of_nonneg (w.zpow_nonneg ν (q - p)),
        show q - p = -(p - q) by ring]
    rw [hEq]
    exact w.tendsto_zpow_neg_cofinite (by omega)
  exact ((lp.isCompactOperator_diagonalCLM (embedDiag w h.le) hd).comp_clm
    (toLpEquiv (w := w) (p := p)).toLinearIsometry.toContinuousLinearMap).clm_comp
      (toLpEquiv (w := w) (p := q)).symm.toLinearIsometry.toContinuousLinearMap

end WeightedHilbert

/-- The compact step bonding map $\mathcal{H}_{-p}(\mathbf{c}) \hookrightarrow
\mathcal{H}_{-(p+1)}(\mathbf{c})$ for $p \in \mathbb{N}$. -/
noncomputable abbrev stepEmbed (w : KondratievWeight) (p : ℕ) :
    WeightedHilbert w (-↑p) →L[ℂ] WeightedHilbert w (-↑(p + 1)) :=
  WeightedHilbert.embedLe w (by omega)

theorem isCompactOperator_stepEmbed (w : KondratievWeight) (p : ℕ) :
    IsCompactOperator (stepEmbed w p) :=
  WeightedHilbert.isCompactOperator_embedLe w (by omega)

/-! ### Asymptotic norm limit and counterexample to missing square root -/

/-- Repaired squared-norm limit: if $c_{\mathbf{0}} = 1$ and $c_\nu > 1$ for all
$\nu \ne \mathbf{0}$, then $\lim_{p \to \infty} \|f\|_{\mathcal{H}_{-(p_0 + p)}}^2 =
|f_{\mathbf{0}}|^2$. -/
theorem tendsto_norm_sq_embedLe {w : KondratievWeight}
    (hw0 : w.val 0 = 1) (hw1 : ∀ ν : TernaryIndex ℕ, ν ≠ 0 → 1 < w.val ν)
    (p₀ : ℕ) (f : WeightedHilbert w (-↑p₀)) :
    Tendsto
      (fun p : ℕ ↦
        ‖WeightedHilbert.embedLe w (by omega : (-↑(p₀ + p) : ℤ) ≤ -↑p₀) f‖ ^ 2)
      atTop (𝓝 (‖f.coeff 0‖ ^ 2)) := by
  have hfn :
      (fun p : ℕ ↦
        ‖WeightedHilbert.embedLe w (by omega : (-↑(p₀ + p) : ℤ) ≤ -↑p₀) f‖ ^ 2) =
      fun p : ℕ ↦ ∑' ν : TernaryIndex ℕ,
        ‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * ((p₀ + p : ℕ) : ℤ))) := funext fun p ↦ by
    rw [WeightedHilbert.norm_sq_neg_eq_tsum]
    exact tsum_congr fun ν ↦ by rw [WeightedHilbert.coeff_embedLe]
  have htarget : ‖f.coeff 0‖ ^ 2 =
      ∑' ν : TernaryIndex ℕ, if ν = 0 then ‖f.coeff 0‖ ^ 2 else 0 :=
    (tsum_ite_eq (0 : TernaryIndex ℕ) (fun _ ↦ ‖f.coeff 0‖ ^ 2)).symm
  rw [hfn, htarget]
  refine tendsto_tsum_of_dominated_convergence (f.summable_coeff_sq_neg) (fun ν ↦ ?_)
    (Eventually.of_forall fun p ν ↦ ?_)
  · by_cases hν : ν = 0
    · subst hν; simp [hw0]
    · simp only [hν, ↓reduceIte]
      have hterm :
          (fun p : ℕ ↦ ‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * ((p₀ + p : ℕ) : ℤ)))) =
          fun p : ℕ ↦ (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p₀ : ℤ)))) *
            (w.val ν ^ (-2 : ℤ)) ^ p := funext fun p ↦ by
        rw [mul_assoc]; congr 1
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (w.ne_zero ν)]
        congr 1; push_cast; ring
      rw [hterm]
      have hlt1 : w.val ν ^ (-2 : ℤ) < 1 := by
        rw [zpow_neg, zpow_two, inv_lt_one_iff₀]; right; nlinarith [hw1 ν hν]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (w.zpow_nonneg ν (-2)) hlt1
      simpa using hpow.const_mul (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p₀ : ℤ))))
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (w.zpow_nonneg ν _))]
    exact mul_le_mul_of_nonneg_left (w.zpow_le_zpow ν (by omega)) (sq_nonneg _)

/-- Repaired norm limit: if $c_{\mathbf{0}} = 1$ and $c_\nu > 1$ for all $\nu \ne \mathbf{0}$,
then $\lim_{p \to \infty} \|f\|_{\mathcal{H}_{-(p_0 + p)}} = |f_{\mathbf{0}}|$. -/
theorem tendsto_norm_embedLe {w : KondratievWeight}
    (hw0 : w.val 0 = 1) (hw1 : ∀ ν : TernaryIndex ℕ, ν ≠ 0 → 1 < w.val ν)
    (p₀ : ℕ) (f : WeightedHilbert w (-↑p₀)) :
    Tendsto
      (fun p : ℕ ↦
        ‖WeightedHilbert.embedLe w (by omega : (-↑(p₀ + p) : ℤ) ≤ -↑p₀) f‖)
      atTop (𝓝 ‖f.coeff 0‖) := by
  have h := (Real.continuous_sqrt.tendsto (‖f.coeff 0‖ ^ 2)).comp
    (tendsto_norm_sq_embedLe hw0 hw1 p₀ f)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h

/-- Counterexample showing that the un-rooted functional
$N(f) = \sum_\nu |f_\nu|^2 c_\nu^{-2p}$ fails positive homogeneity of a norm:
on `expBase3Weight` at $p = 0$ with $f = 2 \mathbf{e}^{\mathbf{0}}$,
$N(2f) = 4 N(f) \ne \|2\| N(f)$. -/
theorem counterexample_missing_sqrt_norm :
    let N : WeightedHilbert expBase3Weight 0 → ℝ :=
      fun g ↦ ∑' ν : TernaryIndex ℕ, ‖g.coeff ν‖ ^ 2 * expBase3Weight.val ν ^ (-(2 * (0 : ℤ)))
    let f : WeightedHilbert expBase3Weight 0 := (2 : ℂ) • WeightedHilbert.basis 0
    N ((2 : ℂ) • f) = 4 * N f ∧ N ((2 : ℂ) • f) ≠ ‖(2 : ℂ)‖ * N f := by
  intro N f
  have hN (g : WeightedHilbert expBase3Weight 0) : N g = ‖g‖ ^ 2 := by
    simpa [N] using g.norm_sq_eq_tsum.symm
  have hf_norm : ‖f‖ = 2 := by
    rw [show f = (2 : ℂ) • WeightedHilbert.basis 0 from rfl, norm_smul,
      WeightedHilbert.norm_basis, zpow_zero, mul_one]
    norm_num
  have h2f_norm : ‖(2 : ℂ) • f‖ = 4 := by rw [norm_smul, hf_norm]; norm_num
  rw [hN, hN, h2f_norm, hf_norm]
  norm_num

/-- Counterexample showing that for the genuine Hilbert norm $\|\cdot\|_{\mathcal{H}_{-p}}$ on
`expBase3Weight`, $f = 2 \mathbf{e}^{\mathbf{0}} \in \mathcal{H}_0$ satisfies
$\|f\|_{\mathcal{H}_{-p}} = 2 \ne 4 = |f_{\mathbf{0}}|^2$ for every $p \in \mathbb{N}$, so the
true norm does not converge to $|f_{\mathbf{0}}|^2$. -/
theorem counterexample_limit_norm_missing_sqrt :
    let f : WeightedHilbert expBase3Weight 0 := (2 : ℂ) • WeightedHilbert.basis 0
    (∀ p : ℕ,
      ‖WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f‖ = 2 ∧
      ‖WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f‖ ≠
        ‖f.coeff 0‖ ^ 2) ∧
    ¬ Tendsto
      (fun p : ℕ ↦ ‖WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f‖)
      atTop (𝓝 (‖f.coeff 0‖ ^ 2)) := by
  intro f
  have hcoeff0 : ‖f.coeff 0‖ = 2 := by
    simp [f, WeightedHilbert.coeff_smul, WeightedHilbert.coeff_basis_self]
  have hnorm_p (p : ℕ) :
      ‖WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f‖ = 2 := by
    have hmap :
        WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f =
          (2 : ℂ) • WeightedHilbert.basis (w := expBase3Weight) (p := -↑p) 0 := by
      rw [map_smul, WeightedHilbert.embedLe_basis]
    rw [hmap, norm_smul, WeightedHilbert.norm_basis, expBase3Weight_zero, one_zpow]; norm_num
  refine ⟨fun p ↦ ⟨hnorm_p p, by rw [hnorm_p p, hcoeff0]; norm_num⟩, fun htend ↦ ?_⟩
  have hconst : Tendsto
      (fun p : ℕ ↦ ‖WeightedHilbert.embedLe expBase3Weight (by omega : (-↑p : ℤ) ≤ 0) f‖)
      atTop (𝓝 2) := by simp_rw [hnorm_p]; exact tendsto_const_nhds
  have heq : (2 : ℝ) = ‖f.coeff 0‖ ^ 2 := tendsto_nhds_unique hconst htend
  rw [hcoeff0] at heq; norm_num at heq

/-! ### Fréchet space $\mathfrak{S}_1 = \bigcap_{p \ge 0} \mathcal{H}_p$ -/

private theorem norm_add_sq_le_two_mul (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The Kondratiev test-function Fréchet space
$\mathfrak{S}_1 = \bigcap_{p \ge 0} \mathcal{H}_p(\mathbf{c})$. -/
structure KondratievTest (w : KondratievWeight) where
  /-- Sequence of coefficients $(f_\nu)_{\nu \in \mathcal{I}}$. -/
  coeff : TernaryIndex ℕ → ℂ
  /-- Summability of $\sum_\nu |f_\nu|^2 c_\nu^{2p}$ for every $p \in \mathbb{N}$. -/
  summable_sq : ∀ p : ℕ, Summable (fun ν ↦ ‖coeff ν‖ ^ 2 * w.val ν ^ (2 * (p : ℤ)))

namespace KondratievTest

variable {w : KondratievWeight}

@[ext]
theorem ext {f g : KondratievTest w} (h : ∀ ν, f.coeff ν = g.coeff ν) : f = g := by
  cases f; cases g; congr; exact funext h

theorem coeff_injective : Function.Injective (coeff : KondratievTest w → _) :=
  fun _ _ h ↦ ext (congr_fun h)

instance instZero : Zero (KondratievTest w) := ⟨⟨0, fun _ ↦ by simp⟩⟩

instance instAdd : Add (KondratievTest w) where
  add f g := ⟨f.coeff + g.coeff, fun p ↦
    Summable.of_nonneg_of_le (fun ν ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg ν _)) (fun ν ↦ by
      have hsq := norm_add_sq_le_two_mul (f.coeff ν) (g.coeff ν)
      have hw := w.zpow_nonneg ν (2 * (p : ℤ))
      calc ‖(f.coeff + g.coeff) ν‖ ^ 2 * w.val ν ^ (2 * (p : ℤ))
          ≤ (2 * ‖f.coeff ν‖ ^ 2 + 2 * ‖g.coeff ν‖ ^ 2) * w.val ν ^ (2 * (p : ℤ)) :=
            mul_le_mul_of_nonneg_right hsq hw
        _ = 2 * (‖f.coeff ν‖ ^ 2 * w.val ν ^ (2 * (p : ℤ))) +
            2 * (‖g.coeff ν‖ ^ 2 * w.val ν ^ (2 * (p : ℤ))) := by ring)
      (((f.summable_sq p).mul_left 2).add ((g.summable_sq p).mul_left 2))⟩

instance instNeg : Neg (KondratievTest w) :=
  ⟨fun f ↦ ⟨-f.coeff, fun p ↦ by simpa using f.summable_sq p⟩⟩
instance instSub : Sub (KondratievTest w) := ⟨fun f g ↦ f + -g⟩
instance instSMulComplex : SMul ℂ (KondratievTest w) :=
  ⟨fun c f ↦ ⟨c • f.coeff, fun p ↦ by
    simpa [norm_mul, mul_pow, mul_assoc] using (f.summable_sq p).mul_left (‖c‖ ^ 2)⟩⟩
noncomputable instance instSMulReal : SMul ℝ (KondratievTest w) :=
  ⟨fun r f ↦ ⟨r • f.coeff, fun p ↦ by
    simpa [Complex.real_smul, norm_mul, mul_pow, mul_assoc] using
      (f.summable_sq p).mul_left (r ^ 2)⟩⟩
instance instSMulNat : SMul ℕ (KondratievTest w) := ⟨nsmulRec⟩
instance instSMulInt : SMul ℤ (KondratievTest w) := ⟨zsmulRec⟩

@[simp] theorem coeff_zero (ν : TernaryIndex ℕ) : (0 : KondratievTest w).coeff ν = 0 := by rfl
@[simp] theorem coeff_add (f g : KondratievTest w) (ν : TernaryIndex ℕ) :
    (f + g).coeff ν = f.coeff ν + g.coeff ν := by rfl
@[simp] theorem coeff_neg (f : KondratievTest w) (ν : TernaryIndex ℕ) :
    (-f).coeff ν = -f.coeff ν := by rfl
@[simp] theorem coeff_sub (f g : KondratievTest w) (ν : TernaryIndex ℕ) :
    (f - g).coeff ν = f.coeff ν - g.coeff ν := by
  change f.coeff ν + -g.coeff ν = _; rw [sub_eq_add_neg]
@[simp] theorem coeff_smul (c : ℂ) (f : KondratievTest w) (ν : TernaryIndex ℕ) :
    (c • f).coeff ν = c * f.coeff ν := by rfl
@[simp] theorem coeff_smul_real (r : ℝ) (f : KondratievTest w) (ν : TernaryIndex ℕ) :
    (r • f).coeff ν = (r : ℂ) * f.coeff ν := by
  change (r • f.coeff) ν = _; simp [Complex.real_smul]

instance instAddCommGroup : AddCommGroup (KondratievTest w) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (KondratievTest w) :=
  coeff_injective.module ℂ { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instModuleReal : Module ℝ (KondratievTest w) :=
  coeff_injective.module ℝ { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (KondratievTest w) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ by simp [mul_assoc]⟩

/-- Canonical linear inclusion $\mathfrak{S}_1 \hookrightarrow \mathcal{H}_p(\mathbf{c})$. -/
noncomputable def toPosStep (p : ℕ) : KondratievTest w →ₗ[ℂ] WeightedHilbert w p where
  toFun f := WeightedHilbert.ofCoeff f.coeff (f.summable_sq p)
  map_add' _ _ := by ext ν; simp
  map_smul' _ _ := by ext ν; simp

@[simp] theorem coeff_toPosStep (p : ℕ) (f : KondratievTest w) (ν : TernaryIndex ℕ) :
    (toPosStep p f).coeff ν = f.coeff ν :=
  WeightedHilbert.coeff_ofCoeff f.coeff (f.summable_sq p) ν

theorem toPosStep_injective (p : ℕ) : Function.Injective (toPosStep (w := w) p) :=
  fun _ _ h ↦ ext fun ν ↦ by
    simpa only [coeff_toPosStep] using congr_arg (fun x : WeightedHilbert w p ↦ x.coeff ν) h

theorem embedLe_toPosStep {p q : ℕ} (h : q ≤ p) (f : KondratievTest w) :
    WeightedHilbert.embedLe w (by exact_mod_cast h : (q : ℤ) ≤ p) (toPosStep p f) =
      toPosStep q f := by ext ν; simp

/-- The projective embedding $\mathfrak{S}_1 \hookrightarrow \prod_{p \in \mathbb{N}}
\mathcal{H}_p(\mathbf{c})$. -/
noncomputable def toPi (w : KondratievWeight) :
    KondratievTest w →ₗ[ℂ] ∀ p : ℕ, WeightedHilbert w p :=
  LinearMap.pi (toPosStep (w := w))

@[simp] theorem toPi_apply (f : KondratievTest w) (p : ℕ) : toPi w f p = toPosStep p f := by rfl

theorem toPi_injective : Function.Injective (toPi w) := fun _ _ h ↦
  toPosStep_injective 0 (congr_fun h 0)

/-- The projective uniformity on $\mathfrak{S}_1$ induced by `toPi`. -/
noncomputable instance instUniformSpace : UniformSpace (KondratievTest w) :=
  UniformSpace.comap (toPi w) inferInstance

theorem isUniformInducing_toPi : IsUniformInducing (toPi w) := ⟨rfl⟩
theorem isInducing_toPi : Topology.IsInducing (toPi w) := isUniformInducing_toPi.isInducing

theorem topologicalSpace_eq_iInf :
    (inferInstance : TopologicalSpace (KondratievTest w)) =
      ⨅ p : ℕ, TopologicalSpace.induced (toPosStep p) inferInstance := by
  have h1 : (inferInstance : TopologicalSpace (KondratievTest w)) =
      TopologicalSpace.induced (toPi w) inferInstance := isInducing_toPi.eq_induced
  rw [h1, show (inferInstance : TopologicalSpace (∀ p : ℕ, WeightedHilbert w p)) =
      ⨅ p : ℕ, TopologicalSpace.induced (fun x : ∀ k : ℕ, WeightedHilbert w k ↦ x p) inferInstance
    from rfl, induced_iInf]
  exact iInf_congr fun p ↦ by rw [induced_compose]; rfl

noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (KondratievTest w) :=
  isUniformInducing_toPi.isUniformAddGroup (toPi w).toAddMonoidHom

noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (KondratievTest w) :=
  inferInstance

noncomputable instance instContinuousSMulComplex : ContinuousSMul ℂ (KondratievTest w) where
  continuous_smul := by
    rw [isInducing_toPi.continuous_iff]
    have hEq : (⇑(toPi w) ∘ fun x : ℂ × KondratievTest w ↦ x.1 • x.2) =
        fun x ↦ x.1 • toPi w x.2 := funext fun ⟨c, f⟩ ↦ by ext p ν; simp
    rw [hEq]
    exact continuous_fst.smul (isInducing_toPi.continuous.comp continuous_snd)

noncomputable instance instContinuousSMulReal : ContinuousSMul ℝ (KondratievTest w) where
  continuous_smul := by
    rw [isInducing_toPi.continuous_iff]
    have hEq : (⇑(toPi w) ∘ fun x : ℝ × KondratievTest w ↦ x.1 • x.2) =
        fun x ↦ x.1 • toPi w x.2 := funext fun ⟨r, f⟩ ↦ by ext p ν; simp
    rw [hEq]
    exact continuous_fst.smul (isInducing_toPi.continuous.comp continuous_snd)

/-- The defining family of Hilbert norms $f \mapsto \|f\|_{\mathcal{H}_p}$ on
$\mathfrak{S}_1$. -/
noncomputable def seminormFamily (w : KondratievWeight) :
    SeminormFamily ℂ (KondratievTest w) ℕ :=
  fun p ↦ (normSeminorm ℂ (WeightedHilbert w p)).comp (toPosStep p)

@[simp] theorem seminormFamily_apply (p : ℕ) (f : KondratievTest w) :
    seminormFamily w p f = ‖toPosStep p f‖ := by rfl

/-- The topology on $\mathfrak{S}_1$ is generated by `seminormFamily`. -/
theorem withSeminorms (w : KondratievWeight) : WithSeminorms (seminormFamily w) := by
  rw [SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf]
  refine (topologicalSpace_eq_iInf (w := w)).trans (iInf_congr fun p ↦ ?_)
  let t : TopologicalSpace (KondratievTest w) :=
    TopologicalSpace.induced (toPosStep (w := w) p) inferInstance
  have hp : @WithSeminorms ℂ (KondratievTest w) Unit _ _ _ (fun _ : Unit ↦ seminormFamily w p) t :=
    (toPosStep (w := w) p).withSeminorms_induced (norm_withSeminorms ℂ (WeightedHilbert w p))
  have hadd : @IsTopologicalAddGroup (KondratievTest w) t _ :=
    @WithSeminorms.isTopologicalAddGroup ℂ (KondratievTest w) Unit _ _ _ t
      (fun _ : Unit ↦ seminormFamily w p) hp
  have htop :=
    (@SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf ℂ (KondratievTest w) Unit _ _ _
      t hadd (fun _ : Unit ↦ seminormFamily w p)).mp hp
  simpa [t] using htop

noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (KondratievTest w) :=
  (withSeminorms w).toLocallyConvexSpace

noncomputable instance instT2Space : T2Space (KondratievTest w) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_toPi, toPi_injective⟩

/-- Continuous linear inclusion $\mathfrak{S}_1 \hookrightarrow \mathcal{H}_p(\mathbf{c})$. -/
noncomputable def toPosStepCLM (p : ℕ) : KondratievTest w →L[ℂ] WeightedHilbert w p where
  toLinearMap := toPosStep p
  cont := (continuous_apply p).comp isInducing_toPi.continuous

@[simp] theorem toPosStepCLM_apply (p : ℕ) (f : KondratievTest w) :
    toPosStepCLM p f = toPosStep p f := by rfl

/-- The projective image of $\mathfrak{S}_1$ in $\prod_{p \in \mathbb{N}}
\mathcal{H}_p(\mathbf{c})$ is closed. -/
theorem isClosed_range_toPi (w : KondratievWeight) : IsClosed (range (toPi w)) := by
  have hEq : range (toPi w) =
      ⋂ p : ℕ, {x : ∀ k : ℕ, WeightedHilbert w k |
        WeightedHilbert.embedLe w (by omega : (p : ℤ) ≤ (p + 1 : ℕ)) (x (p + 1)) = x p} := by
    ext x
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨f, rfl⟩ p; exact embedLe_toPosStep (Nat.le_succ p) f
    · intro hx
      have hcoeff : ∀ p : ℕ, ∀ ν : TernaryIndex ℕ, (x p).coeff ν = (x 0).coeff ν := by
        intro p
        induction p with
        | zero => intro _; rfl
        | succ p ih =>
          intro ν
          have hstep := congr_arg (fun y : WeightedHilbert w p ↦ y.coeff ν) (hx p)
          rw [WeightedHilbert.coeff_embedLe] at hstep
          exact hstep.trans (ih ν)
      refine ⟨⟨(x 0).coeff, fun p ↦ (x p).summable_coeff_sq.congr fun ν ↦ by rw [hcoeff p ν]⟩, ?_⟩
      ext p ν; simp [hcoeff p ν]
  rw [hEq]
  refine isClosed_iInter fun p ↦ isClosed_eq ?_ (continuous_apply p)
  exact (WeightedHilbert.embedLe w (by omega : (p : ℤ) ≤ (p + 1 : ℕ))).continuous.comp
    (continuous_apply (p + 1))

/-- Completeness of the Fréchet space $\mathfrak{S}_1$. -/
noncomputable instance instCompleteSpace : CompleteSpace (KondratievTest w) :=
  (completeSpace_iff_isComplete_range isUniformInducing_toPi).mpr
    (isClosed_range_toPi w).isComplete

end KondratievTest

/-! ### Silva / inductive limit space $\mathfrak{S}_{-1} = \bigcup_{p \ge 0} \mathcal{H}_{-p}$ -/

/-- The Kondratiev distribution Silva space
$\mathfrak{S}_{-1} = \bigcup_{p \ge 0} \mathcal{H}_{-p}(\mathbf{c})$. -/
structure KondratievDual (w : KondratievWeight) where
  /-- Sequence of coefficients $(f_\nu)_{\nu \in \mathcal{I}}$. -/
  coeff : TernaryIndex ℕ → ℂ
  /-- Existence of $p \in \mathbb{N}$ with $\sum_\nu |f_\nu|^2 c_\nu^{-2p} < \infty$. -/
  exists_summable_sq :
    ∃ p : ℕ, Summable (fun ν ↦ ‖coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p : ℤ))))

namespace KondratievDual

variable {w : KondratievWeight}

@[ext]
theorem ext {f g : KondratievDual w} (h : ∀ ν, f.coeff ν = g.coeff ν) : f = g := by
  cases f; cases g; congr; exact funext h

theorem coeff_injective : Function.Injective (coeff : KondratievDual w → _) :=
  fun _ _ h ↦ ext (congr_fun h)

instance instZero : Zero (KondratievDual w) := ⟨⟨0, ⟨0, by simp⟩⟩⟩

instance instAdd : Add (KondratievDual w) where
  add f g := ⟨f.coeff + g.coeff, by
    rcases f.exists_summable_sq with ⟨p₁, hp₁⟩
    rcases g.exists_summable_sq with ⟨p₂, hp₂⟩
    refine ⟨max p₁ p₂, Summable.of_nonneg_of_le
      (fun ν ↦ mul_nonneg (sq_nonneg _) (w.zpow_nonneg ν _)) (fun ν ↦ ?_)
      ((hp₁.mul_left 2).add (hp₂.mul_left 2))⟩
    have hsq := norm_add_sq_le_two_mul (f.coeff ν) (g.coeff ν)
    have hw := w.zpow_nonneg ν (-(2 * ((max p₁ p₂ : ℕ) : ℤ)))
    have hle₁ := w.zpow_le_zpow ν (p := -(2 * ((max p₁ p₂ : ℕ) : ℤ))) (q := -(2 * (p₁ : ℤ)))
      (by have := le_max_left p₁ p₂; omega)
    have hle₂ := w.zpow_le_zpow ν (p := -(2 * ((max p₁ p₂ : ℕ) : ℤ))) (q := -(2 * (p₂ : ℤ)))
      (by have := le_max_right p₁ p₂; omega)
    calc ‖(f.coeff + g.coeff) ν‖ ^ 2 * w.val ν ^ (-(2 * ((max p₁ p₂ : ℕ) : ℤ)))
        ≤ (2 * ‖f.coeff ν‖ ^ 2 + 2 * ‖g.coeff ν‖ ^ 2) *
            w.val ν ^ (-(2 * ((max p₁ p₂ : ℕ) : ℤ))) := mul_le_mul_of_nonneg_right hsq hw
      _ = 2 * (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * ((max p₁ p₂ : ℕ) : ℤ)))) +
          2 * (‖g.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * ((max p₁ p₂ : ℕ) : ℤ)))) := by ring
      _ ≤ 2 * (‖f.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p₁ : ℤ)))) +
          2 * (‖g.coeff ν‖ ^ 2 * w.val ν ^ (-(2 * (p₂ : ℤ)))) := by gcongr⟩

instance instNeg : Neg (KondratievDual w) :=
  ⟨fun f ↦ ⟨-f.coeff, let ⟨p, hp⟩ := f.exists_summable_sq; ⟨p, by simpa using hp⟩⟩⟩
instance instSub : Sub (KondratievDual w) := ⟨fun f g ↦ f + -g⟩
instance instSMulComplex : SMul ℂ (KondratievDual w) :=
  ⟨fun c f ↦ ⟨c • f.coeff, let ⟨p, hp⟩ := f.exists_summable_sq
    ⟨p, by simpa [norm_mul, mul_pow, mul_assoc] using hp.mul_left (‖c‖ ^ 2)⟩⟩⟩
noncomputable instance instSMulReal : SMul ℝ (KondratievDual w) :=
  ⟨fun r f ↦ ⟨r • f.coeff, let ⟨p, hp⟩ := f.exists_summable_sq
    ⟨p, by simpa [Complex.real_smul, norm_mul, mul_pow, mul_assoc] using
      hp.mul_left (r ^ 2)⟩⟩⟩
instance instSMulNat : SMul ℕ (KondratievDual w) := ⟨nsmulRec⟩
instance instSMulInt : SMul ℤ (KondratievDual w) := ⟨zsmulRec⟩

@[simp] theorem coeff_zero (ν : TernaryIndex ℕ) : (0 : KondratievDual w).coeff ν = 0 := by rfl
@[simp] theorem coeff_add (f g : KondratievDual w) (ν : TernaryIndex ℕ) :
    (f + g).coeff ν = f.coeff ν + g.coeff ν := by rfl
@[simp] theorem coeff_neg (f : KondratievDual w) (ν : TernaryIndex ℕ) :
    (-f).coeff ν = -f.coeff ν := by rfl
@[simp] theorem coeff_sub (f g : KondratievDual w) (ν : TernaryIndex ℕ) :
    (f - g).coeff ν = f.coeff ν - g.coeff ν := by
  change f.coeff ν + -g.coeff ν = _; rw [sub_eq_add_neg]
@[simp] theorem coeff_smul (c : ℂ) (f : KondratievDual w) (ν : TernaryIndex ℕ) :
    (c • f).coeff ν = c * f.coeff ν := by rfl
@[simp] theorem coeff_smul_real (r : ℝ) (f : KondratievDual w) (ν : TernaryIndex ℕ) :
    (r • f).coeff ν = (r : ℂ) * f.coeff ν := by
  change (r • f.coeff) ν = _; simp [Complex.real_smul]

instance instAddCommGroup : AddCommGroup (KondratievDual w) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (KondratievDual w) :=
  coeff_injective.module ℂ { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instModuleReal : Module ℝ (KondratievDual w) :=
  coeff_injective.module ℝ { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (KondratievDual w) :=
  ⟨fun _ _ _ ↦ ext fun _ ↦ by simp [mul_assoc]⟩

/-- Canonical linear step inclusion $\mathcal{H}_{-p}(\mathbf{c}) \hookrightarrow
\mathfrak{S}_{-1}$. -/
noncomputable def embedStep (p : ℕ) : WeightedHilbert w (-↑p) →ₗ[ℂ] KondratievDual w where
  toFun f := ⟨f.coeff, ⟨p, f.summable_coeff_sq_neg⟩⟩
  map_add' _ _ := ext fun _ ↦ by simp
  map_smul' _ _ := ext fun _ ↦ by simp

@[simp] theorem coeff_embedStep (p : ℕ) (f : WeightedHilbert w (-↑p)) (ν : TernaryIndex ℕ) :
    (embedStep p f).coeff ν = f.coeff ν := by rfl

/-- The inductive limit locally convex topology on $\mathfrak{S}_{-1}$. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (KondratievDual w) :=
  TauCeti.finalLocallyConvexTopology (fun p : ℕ ↦ (embedStep (w := w) p).restrictScalars ℝ)

noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (KondratievDual w) :=
  inferInstance
noncomputable instance instContinuousSMulReal : ContinuousSMul ℝ (KondratievDual w) :=
  inferInstance
noncomputable instance instContinuousSMulComplex : ContinuousSMul ℂ (KondratievDual w) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (embedStep (w := w))
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (KondratievDual w) :=
  inferInstance

/-- Continuous linear step inclusion $\mathcal{H}_{-p}(\mathbf{c}) \hookrightarrow
\mathfrak{S}_{-1}$. -/
noncomputable def embedStepCLM (p : ℕ) : WeightedHilbert w (-↑p) →L[ℂ] KondratievDual w where
  toLinearMap := embedStep p
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun k : ℕ ↦ (embedStep (w := w) k).restrictScalars ℝ) p

@[simp] theorem coeff_embedStepCLM (p : ℕ) (f : WeightedHilbert w (-↑p)) (ν : TernaryIndex ℕ) :
    (embedStepCLM p f).coeff ν = f.coeff ν := by rfl

theorem embedStepCLM_comp_stepEmbed (w : KondratievWeight) (p : ℕ) :
    (embedStepCLM (w := w) (p + 1)).comp (stepEmbed w p) = embedStepCLM (w := w) p := by
  ext f ν
  rw [ContinuousLinearMap.comp_apply, coeff_embedStepCLM, stepEmbed, WeightedHilbert.coeff_embedLe,
    coeff_embedStepCLM]

theorem embedStepCLM_injective (w : KondratievWeight) (p : ℕ) :
    Function.Injective (embedStepCLM (w := w) p) := fun _ _ h ↦ by
  ext ν
  simpa only [coeff_embedStepCLM] using congr_arg (fun x : KondratievDual w ↦ x.coeff ν) h

theorem exists_embedStepCLM_eq (f : KondratievDual w) :
    ∃ p : ℕ, ∃ x : WeightedHilbert w (-↑p), embedStepCLM (w := w) p x = f := by
  rcases f.exists_summable_sq with ⟨p, hp⟩
  refine ⟨p, WeightedHilbert.ofCoeff f.coeff (by simpa [mul_neg] using hp), ?_⟩
  ext ν; simp

/-- Final continuity criterion for linear functionals on $\mathfrak{S}_{-1}$. -/
theorem continuous_of_continuous_comp_embedStepCLM (ψ : KondratievDual w →ₗ[ℂ] ℂ)
    (hψ : ∀ p : ℕ, Continuous (ψ ∘ embedStepCLM (w := w) p)) : Continuous ψ :=
  (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun p : ℕ ↦ (embedStep (w := w) p).restrictScalars ℝ) ψ).mpr hψ

/-- The $\nu$-th coordinate evaluation functional on $\mathfrak{S}_{-1}$. -/
noncomputable def coeffCLM (ν : TernaryIndex ℕ) : KondratievDual w →L[ℂ] ℂ :=
  let ev : KondratievDual w →ₗ[ℂ] ℂ :=
    { toFun f := f.coeff ν, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  { toLinearMap := ev
    cont := continuous_of_continuous_comp_embedStepCLM ev fun p ↦ by
      have hcomp : (⇑ev ∘ ⇑(embedStepCLM (w := w) p)) =
          WeightedHilbert.coeffCLM (w := w) (p := -↑p) ν :=
        funext fun f ↦ by simp [ev]
      rw [hcomp]
      exact (WeightedHilbert.coeffCLM (w := w) (p := -↑p) ν).continuous }

@[simp] theorem coeffCLM_apply (ν : TernaryIndex ℕ) (f : KondratievDual w) :
    coeffCLM ν f = f.coeff ν := by rfl

noncomputable instance instSeparatingDual : SeparatingDual ℂ (KondratievDual w) where
  exists_ne_zero' {f} hf := by
    have hex : ∃ ν : TernaryIndex ℕ, f.coeff ν ≠ 0 := by
      by_contra h; push Not at h; exact hf (ext h)
    obtain ⟨ν, hν⟩ := hex
    exact ⟨coeffCLM ν, hν⟩

noncomputable instance instT2Space : T2Space (KondratievDual w) :=
  SeparatingDual.t2Space (R := ℂ)

end KondratievDual

/-! ### Compactness, sequential convergence, and compact-domain factorization in
$\mathfrak{S}_{-1}$ -/

section SilvaProperties

variable {w : KondratievWeight}

/-- Strong compactness in $\mathfrak{S}_{-1}$ is equivalent to norm compactness inside a single
Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_isCompact_iff {K : Set (KondratievDual w)} :
    IsCompact K ↔
      ∃ p : ℕ, ∃ K' : Set (WeightedHilbert w (-↑p)),
        IsCompact K' ∧ KondratievDual.embedStepCLM (w := w) p '' K' = K :=
  LocallyConvex.isCompact_iff_exists_isCompact_step
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Weak compactness in $\mathfrak{S}_{-1}$ is equivalent to norm compactness inside a single
Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_isCompact_weakSpace_iff {K : Set (KondratievDual w)} :
    IsCompact (toWeakSpace ℂ (KondratievDual w) '' K) ↔
      ∃ p : ℕ, ∃ K' : Set (WeightedHilbert w (-↑p)),
        IsCompact K' ∧ KondratievDual.embedStepCLM (w := w) p '' K' = K :=
  LocallyConvex.isCompact_weakSpace_iff_exists_isCompact_step
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Weak compactness and strong compactness coincide in $\mathfrak{S}_{-1}$. -/
theorem kondratievDual_isCompact_weakSpace_iff_isCompact {K : Set (KondratievDual w)} :
    IsCompact (toWeakSpace ℂ (KondratievDual w) '' K) ↔ IsCompact K :=
  LocallyConvex.isCompact_weakSpace_iff_isCompact
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Strong sequential convergence in $\mathfrak{S}_{-1}$ is equivalent to norm convergence in a
single Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_tendsto_iff {u : ℕ → KondratievDual w} {x : KondratievDual w} :
    Tendsto u atTop (𝓝 x) ↔
      ∃ p : ℕ, ∃ v : ℕ → WeightedHilbert w (-↑p), ∃ y : WeightedHilbert w (-↑p),
        Tendsto v atTop (𝓝 y) ∧
          (∀ k, KondratievDual.embedStepCLM (w := w) p (v k) = u k) ∧
          KondratievDual.embedStepCLM (w := w) p y = x :=
  LocallyConvex.tendsto_iff_exists_tendsto_step
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Weak sequential convergence in $\mathfrak{S}_{-1}$ is equivalent to norm convergence in a
single Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_tendsto_weakSpace_iff
    {u : ℕ → KondratievDual w} {x : KondratievDual w} :
    Tendsto (fun k ↦ toWeakSpace ℂ (KondratievDual w) (u k)) atTop
        (𝓝 (toWeakSpace ℂ (KondratievDual w) x)) ↔
      ∃ p : ℕ, ∃ v : ℕ → WeightedHilbert w (-↑p), ∃ y : WeightedHilbert w (-↑p),
        Tendsto v atTop (𝓝 y) ∧
          (∀ k, KondratievDual.embedStepCLM (w := w) p (v k) = u k) ∧
          KondratievDual.embedStepCLM (w := w) p y = x :=
  LocallyConvex.tendsto_weakSpace_iff_exists_tendsto_step
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Weak and strong sequential convergence coincide in $\mathfrak{S}_{-1}$. -/
theorem kondratievDual_tendsto_weakSpace_iff_tendsto
    {u : ℕ → KondratievDual w} {x : KondratievDual w} :
    Tendsto (fun k ↦ toWeakSpace ℂ (KondratievDual w) (u k)) atTop
        (𝓝 (toWeakSpace ℂ (KondratievDual w) x)) ↔ Tendsto u atTop (𝓝 x) :=
  LocallyConvex.tendsto_weakSpace_iff_tendsto
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM

/-- Every continuous map from a compact subset $s \subseteq X$ into $\mathfrak{S}_{-1}$ factors
continuously through a single Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_continuousOn_of_isCompact_factors
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → KondratievDual w} (hf : ContinuousOn f s) :
    ∃ p : ℕ, ∃ g : X → WeightedHilbert w (-↑p),
      ContinuousOn g s ∧
        ∀ x ∈ s, KondratievDual.embedStepCLM (w := w) p (g x) = f x :=
  LocallyConvex.continuousOn_of_isCompact_factors
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM hs hf

/-- Every continuous map from a compact space $X$ into $\mathfrak{S}_{-1}$ factors continuously
through a single Hilbert step $\mathcal{H}_{-p}(\mathbf{c})$. -/
theorem kondratievDual_continuous_of_compact_factors
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → KondratievDual w} (hf : Continuous f) :
    ∃ p : ℕ, ∃ g : X → WeightedHilbert w (-↑p),
      Continuous g ∧ ∀ x, KondratievDual.embedStepCLM (w := w) p (g x) = f x :=
  LocallyConvex.continuous_of_compact_factors
    (isCompactOperator_stepEmbed w) (KondratievDual.embedStepCLM_comp_stepEmbed w)
    (KondratievDual.embedStepCLM_injective w) KondratievDual.exists_embedStepCLM_eq
    KondratievDual.continuous_of_continuous_comp_embedStepCLM hf

end SilvaProperties

/-! ### Topological duality $\mathfrak{S}_1 \simeq_L (\mathfrak{S}_{-1})'$ -/

section Duality

variable {w : KondratievWeight}

private noncomputable def conjLp (x : lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2) :
    lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2 :=
  ⟨fun ν ↦ conj (x ν), by
    have hx := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx
    change Memℓp (fun ν : TernaryIndex ℕ ↦ conj (x ν)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact hx.congr fun ν ↦ by simp⟩

private theorem norm_conjLp (x : lp (fun _ : TernaryIndex ℕ ↦ ℂ) 2) : ‖conjLp x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum h2 (conjLp x)
  have h2' := lp.norm_rpow_eq_tsum h2 x
  have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [htoReal, Real.rpow_two] at h1 h2'
  have hsq : ‖conjLp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, h2']
    exact tsum_congr fun ν ↦ by change ‖conj (x ν)‖ ^ 2 = ‖x ν‖ ^ 2; simp
  nlinarith [norm_nonneg (conjLp x), norm_nonneg x]

private theorem inner_conjLp_eq_mul (w : KondratievWeight) (p : ℕ)
    (f : WeightedHilbert w p) (g : WeightedHilbert w (-↑p)) (ν : TernaryIndex ℕ) :
    inner ℂ (conjLp f.toLp ν) (g.toLp ν) = f.coeff ν * g.coeff ν := by
  change inner ℂ (conj (f.toLp ν)) (g.toLp ν) = f.coeff ν * g.coeff ν
  rw [RCLike.inner_apply, Complex.conj_conj, f.toLp_apply ν, g.toLp_apply ν]
  have hcancel :
      ((w.val ν ^ (-↑p : ℤ) : ℝ) : ℂ) * ((w.val ν ^ (p : ℤ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (w.ne_zero ν), neg_add_cancel, zpow_zero,
      Complex.ofReal_one]
  calc ((w.val ν ^ (-↑p : ℤ) : ℝ) : ℂ) * g.coeff ν *
        (((w.val ν ^ (p : ℤ) : ℝ) : ℂ) * f.coeff ν)
      = (((w.val ν ^ (-↑p : ℤ) : ℝ) : ℂ) * ((w.val ν ^ (p : ℤ) : ℝ) : ℂ)) *
          (f.coeff ν * g.coeff ν) := by ring
    _ = f.coeff ν * g.coeff ν := by rw [hcancel, one_mul]

/-- Step-level $\mathbb{C}$-linear isometric duality
$\mathcal{H}_p(\mathbf{c}) \simeq_{\mathrm{li}} \mathcal{H}_{-p}(\mathbf{c})'$ given by the
bilinear pairing $\langle f, g \rangle = \sum_{\nu \in \mathcal{I}} f_\nu g_\nu$. -/
noncomputable def WeightedHilbert.bilinearDualEquiv (w : KondratievWeight) (p : ℕ) :
    WeightedHilbert w p ≃ₗᵢ[ℂ] StrongDual ℂ (WeightedHilbert w (-↑p)) where
  toFun f := InnerProductSpace.toDual ℂ (WeightedHilbert w (-↑p)) ⟨conjLp f.toLp⟩
  invFun φ := ⟨conjLp ((InnerProductSpace.toDual ℂ (WeightedHilbert w (-↑p))).symm φ).toLp⟩
  map_add' f₁ f₂ := by
    have hconj : (⟨conjLp (f₁ + f₂).toLp⟩ : WeightedHilbert w (-↑p)) =
        ⟨conjLp f₁.toLp⟩ + ⟨conjLp f₂.toLp⟩ :=
      WeightedHilbert.toLp_injective (by ext ν; exact map_add _ _ _)
    rw [hconj, map_add]
  map_smul' c f := by
    have hconj : (⟨conjLp (c • f).toLp⟩ : WeightedHilbert w (-↑p)) =
        conj c • (⟨conjLp f.toLp⟩ : WeightedHilbert w (-↑p)) :=
      WeightedHilbert.toLp_injective (by ext ν; exact map_mul _ _ _)
    rw [hconj, map_smulₛₗ, RingHom.id_apply]; simp
  left_inv f := by
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact WeightedHilbert.toLp_injective (by ext ν; exact Complex.conj_conj _)
  right_inv φ := by
    dsimp only
    have hconj :
        (⟨conjLp (conjLp ((InnerProductSpace.toDual ℂ (WeightedHilbert w (-↑p))).symm φ).toLp)⟩ :
          WeightedHilbert w (-↑p)) =
          (InnerProductSpace.toDual ℂ (WeightedHilbert w (-↑p))).symm φ :=
      WeightedHilbert.toLp_injective (by ext ν; exact Complex.conj_conj _)
    rw [hconj, LinearIsometryEquiv.apply_symm_apply]
  norm_map' f := by
    change ‖InnerProductSpace.toDual ℂ (WeightedHilbert w (-↑p)) ⟨conjLp f.toLp⟩‖ = ‖f‖
    rw [LinearIsometryEquiv.norm_map]; exact norm_conjLp f.toLp

theorem WeightedHilbert.bilinearDualEquiv_apply (p : ℕ)
    (f : WeightedHilbert w p) (g : WeightedHilbert w (-↑p)) :
    WeightedHilbert.bilinearDualEquiv w p f g =
      ∑' ν : TernaryIndex ℕ, f.coeff ν * g.coeff ν := by
  change inner ℂ (⟨conjLp f.toLp⟩ : WeightedHilbert w (-↑p)) g = _
  rw [WeightedHilbert.inner_eq_toLp, lp.inner_eq_tsum]
  exact tsum_congr (inner_conjLp_eq_mul w p f g)

/-- The natural bilinear pairing $\langle f, g \rangle = \sum_{\nu \in \mathcal{I}} f_\nu g_\nu$
between $\mathfrak{S}_1$ and $\mathfrak{S}_{-1}$. -/
noncomputable def dualityPairing (f : KondratievTest w) (g : KondratievDual w) : ℂ :=
  ∑' ν : TernaryIndex ℕ, f.coeff ν * g.coeff ν

theorem dualityPairing_def (f : KondratievTest w) (g : KondratievDual w) :
    dualityPairing f g = ∑' ν : TernaryIndex ℕ, f.coeff ν * g.coeff ν := by rfl

theorem summable_dualityPairing (f : KondratievTest w) (g : KondratievDual w) :
    Summable (fun ν : TernaryIndex ℕ ↦ f.coeff ν * g.coeff ν) := by
  obtain ⟨p, y, rfl⟩ := g.exists_embedStepCLM_eq
  exact (lp.summable_inner (conjLp (f.toPosStep p).toLp) y.toLp).congr fun ν ↦ by
    simpa using inner_conjLp_eq_mul w p (f.toPosStep p) y ν

/-- Continuous linear isomorphism between $\mathfrak{S}_1$ and the projective limit of the step
duals $\mathcal{H}_{-p}(\mathbf{c})'$. -/
noncomputable def KondratievTest.toDualProjectiveLimit (w : KondratievWeight) :
    KondratievTest w ≃L[ℂ] TauCeti.dualProjectiveLimit (stepEmbed w) := by
  let toFun : KondratievTest w → TauCeti.dualProjectiveLimit (stepEmbed w) := fun f ↦
    ⟨fun p ↦ WeightedHilbert.bilinearDualEquiv w p (f.toPosStep p),
      (TauCeti.mem_dualProjectiveLimit (T := stepEmbed w)).mpr fun p ↦ by
        ext g
        simp only [ContinuousLinearMap.comp_apply, WeightedHilbert.bilinearDualEquiv_apply,
          KondratievTest.coeff_toPosStep, WeightedHilbert.coeff_embedLe]⟩
  have hcoord_eq (u : TauCeti.dualProjectiveLimit (stepEmbed w)) (p : ℕ) (ν : TernaryIndex ℕ) :
      ((WeightedHilbert.bilinearDualEquiv w p).symm (u.1 p)).coeff ν =
        ((WeightedHilbert.bilinearDualEquiv w 0).symm (u.1 0)).coeff ν := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have hbasis (k : ℕ) (x : WeightedHilbert w k) :
          WeightedHilbert.bilinearDualEquiv w k x (WeightedHilbert.basis ν) = x.coeff ν := by
        rw [WeightedHilbert.bilinearDualEquiv_apply]
        have hsum : (fun μ : TernaryIndex ℕ ↦ x.coeff μ *
            (WeightedHilbert.basis (w := w) (p := -↑k) ν).coeff μ) =
            fun μ ↦ if μ = ν then x.coeff ν else 0 := funext fun μ ↦ by
          rw [WeightedHilbert.coeff_basis]; split_ifs with h <;> simp [h]
        rw [hsum, tsum_ite_eq]
      have h1 := hbasis (p + 1) ((WeightedHilbert.bilinearDualEquiv w (p + 1)).symm (u.1 (p + 1)))
      have h2 := hbasis p ((WeightedHilbert.bilinearDualEquiv w p).symm (u.1 p))
      rw [LinearIsometryEquiv.apply_symm_apply] at h1 h2
      have hcompat := TauCeti.dualProjectiveLimit.apply_succ_apply (T := stepEmbed w) u
        (j := p) (WeightedHilbert.basis (w := w) (p := -↑p) ν)
      rw [WeightedHilbert.embedLe_basis] at hcompat
      exact h1.symm.trans (hcompat.trans (h2.trans ih))
  let invFun : TauCeti.dualProjectiveLimit (stepEmbed w) → KondratievTest w := fun u ↦
    ⟨((WeightedHilbert.bilinearDualEquiv w 0).symm (u.1 0)).coeff, fun p ↦
      (((WeightedHilbert.bilinearDualEquiv w p).symm (u.1 p)).summable_coeff_sq).congr fun ν ↦ by
        rw [hcoord_eq u p ν]⟩
  have hinv_step (u : TauCeti.dualProjectiveLimit (stepEmbed w)) (p : ℕ) :
      (invFun u).toPosStep p = (WeightedHilbert.bilinearDualEquiv w p).symm (u.1 p) := by
    ext ν; simpa [invFun] using (hcoord_eq u p ν).symm
  refine
    { toFun := toFun, invFun := invFun
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [toFun])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [toFun])
      left_inv := fun f ↦ KondratievTest.ext fun ν ↦ by
        change ((WeightedHilbert.bilinearDualEquiv w 0).symm
          (WeightedHilbert.bilinearDualEquiv w 0 (f.toPosStep 0))).coeff ν = f.coeff ν
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact KondratievTest.coeff_toPosStep 0 f ν
      right_inv := fun u ↦ Subtype.ext (funext fun p ↦ by
        change WeightedHilbert.bilinearDualEquiv w p ((invFun u).toPosStep p) = u.1 p
        rw [hinv_step u p, LinearIsometryEquiv.apply_symm_apply])
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun p ↦
        (WeightedHilbert.bilinearDualEquiv w p).continuous.comp
          (KondratievTest.toPosStepCLM p).continuous) _
      continuous_invFun := by
        rw [KondratievTest.isInducing_toPi.continuous_iff]
        refine continuous_pi fun p ↦ ?_
        have hEq : (fun u : TauCeti.dualProjectiveLimit (stepEmbed w) ↦
            (⇑(KondratievTest.toPi w) ∘ invFun) u p) =
            fun u ↦ (WeightedHilbert.bilinearDualEquiv w p).symm
              (TauCeti.dualProjectiveLimit.coord (stepEmbed w) p u) :=
          funext fun u ↦ by
            simp only [Function.comp_apply, KondratievTest.toPi_apply,
              TauCeti.dualProjectiveLimit.coord_apply]
            exact hinv_step u p
        rw [hEq]
        exact (WeightedHilbert.bilinearDualEquiv w p).symm.continuous.comp
          (TauCeti.dualProjectiveLimit.coord (stepEmbed w) p).continuous }

/-- Topological duality isomorphism $\mathfrak{S}_1 \simeq_L (\mathfrak{S}_{-1})'$ between the
Kondratiev Fréchet test space and the strong dual of the Kondratiev Silva distribution space. -/
noncomputable def KondratievTest.strongDualEquiv (w : KondratievWeight) :
    KondratievTest w ≃L[ℂ] StrongDual ℂ (KondratievDual w) :=
  (KondratievTest.toDualProjectiveLimit w).trans
    (TauCeti.dualProjectiveLimit.strongDualEquiv
      (fun p ↦ (isCompactOperator_stepEmbed w p).isWeaklyCompact)
      (KondratievDual.embedStepCLM_comp_stepEmbed w)
      (KondratievDual.embedStepCLM_injective w)
      KondratievDual.exists_embedStepCLM_eq
      KondratievDual.continuous_of_continuous_comp_embedStepCLM).symm

/-- Evaluation of `KondratievTest.strongDualEquiv` is given by `dualityPairing`. -/
@[simp] theorem KondratievTest.strongDualEquiv_apply (f : KondratievTest w)
    (g : KondratievDual w) :
    KondratievTest.strongDualEquiv w f g = dualityPairing f g := by
  obtain ⟨p, y, rfl⟩ := g.exists_embedStepCLM_eq
  rw [KondratievTest.strongDualEquiv, ContinuousLinearEquiv.trans_apply,
    TauCeti.dualProjectiveLimit.strongDualEquiv_symm_apply_apply]
  change WeightedHilbert.bilinearDualEquiv w p (f.toPosStep p) y =
    dualityPairing f (KondratievDual.embedStepCLM p y)
  rw [WeightedHilbert.bilinearDualEquiv_apply, dualityPairing_def]
  exact tsum_congr fun ν ↦ by simp

end Duality

end
end Papers.arxiv_2103_11449
