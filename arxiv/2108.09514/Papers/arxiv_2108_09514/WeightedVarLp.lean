module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VariableLebesgue.DomainSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Weighted Variable Lebesgue Spaces `L^{p(·)}(v; E)` (`arXiv:2108.09514v1`)

Formalization in Lean with standard Lean axioms of the weighted variable Lebesgue space
$L^{p(\cdot)}(v; E)$, its Banach space structure, separability when $p_+ < \infty$, reflexivity
when $1 < p_- \le p_+ < \infty$, continuous weighted integral averages $f_{E,v}$, and product/pi
reflexivity transfer lemmas.

## Main declarations

- `Papers.arxiv_2108_09514.WeightedVarLp`,
  `Papers.arxiv_2108_09514.WeightedVarLp.ofFun`,
  `Papers.arxiv_2108_09514.WeightedVarLp.constOne`: elements of $L^{p(\cdot)}(v; E)$
  represented via their weighted product $f v \in L^{p(\cdot)}(E)$ vanishing a.e. on
  $\{x \in E : v(x) = 0\}$.
- `Papers.arxiv_2108_09514.weightedVarLpSubmodule`,
  `Papers.arxiv_2108_09514.isClosed_weightedVarLpSubmodule`,
  `Papers.arxiv_2108_09514.WeightedVarLp.toSubmoduleEquiv`: linear isometric identification of
  $L^{p(\cdot)}(v; E)$ with a closed subspace of $L^{p(\cdot)}(E)$.
- `Papers.arxiv_2108_09514.completeSpace_weightedVarLp`,
  `Papers.arxiv_2108_09514.separableSpace_weightedVarLp`,
  `Papers.arxiv_2108_09514.surjective_inclusionInDoubleDual_weightedVarLp`,
  `Papers.arxiv_2108_09514.weightedVarLp_bsr`: completeness, separability, and reflexivity of
  $L^{p(\cdot)}(v; E)$.
- `Papers.arxiv_2108_09514.weightedAvg`,
  `Papers.arxiv_2108_09514.weightedAvgCLM`: $v$-weighted integral average functional
  $f \mapsto f_{E,v}$ on $L^{p(\cdot)}(v; E)$.
- `Papers.arxiv_2108_09514.surjective_inclusionInDoubleDual_pi`,
  `Papers.arxiv_2108_09514.surjective_inclusionInDoubleDual_withLpOneProd`: reflexivity
  transfer for finite products and $\ell^1$-products.

## Source correspondence

- `main.tex` (`arXiv:2108.09514v1`):
  - Weighted average `f_{E,v}` (`main.tex:335`), weighted space definition (`main.tex:579`),
    and Theorem `\label{weightedLpp-BSR}` (`main.tex:605`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_09514

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal Topology

section WeightedSpace

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))}

/-- The weighted variable Lebesgue space $L^{p(\cdot)}(v; E)$: elements correspond to
`volume.restrict E`-equivalence classes of measurable functions `f` with `f * v ∈ L^{p(·)}(E)`
identified modulo `(f₁ - f₂) * v = 0` a.e. on `E`. -/
@[ext]
structure WeightedVarLp (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Underlying weighted product $f v \in L^{p(\cdot)}(E)$. -/
  toVarLp : VarLp p E
  /-- Vanishing of the weighted product almost everywhere where the weight $v$ vanishes. -/
  ae_zero_of_weight_zero : ∀ᵐ x ∂(volume.restrict E), v x = 0 → toVarLp x = 0

/-- Canonical unweighted representative of `f : WeightedVarLp p v E`, setting `0` where `v x = 0`
and `f.toVarLp x / v x` otherwise. -/
noncomputable def WeightedVarLp.toFun (f : WeightedVarLp p v E) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ f.toVarLp x / v x

noncomputable instance : CoeFun (WeightedVarLp p v E) (fun _ ↦ EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨WeightedVarLp.toFun⟩

namespace WeightedVarLp

/-- Evaluation of the coercion of `WeightedVarLp p v E` to a function. -/
@[simp]
lemma coeFn_apply (f : WeightedVarLp p v E) (x : EuclideanSpace ℝ (Fin n)) :
    (f : EuclideanSpace ℝ (Fin n) → ℝ) x = f.toVarLp x / v x := rfl

/-- Almost-everywhere equality `(f : ℝ^n → ℝ) * v = f.toVarLp` on `E`. -/
lemma mul_weight_ae_eq (f : WeightedVarLp p v E) :
    (fun x ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x * v x) =ᵐ[volume.restrict E] f.toVarLp := by
  filter_upwards [f.ae_zero_of_weight_zero] with x hx
  rcases eq_or_ne (v x) 0 with hv0 | hvne
  · simp [hv0, hx hv0]
  · simp [div_mul_cancel₀ _ hvne]

/-- Strong a.e. measurability of `(f : ℝ^n → ℝ) * v` on `E`. -/
lemma aestronglyMeasurable_mul_weight (f : WeightedVarLp p v E) :
    AEStronglyMeasurable (fun x ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) x * v x)
      (volume.restrict E) :=
  f.toVarLp.aestronglyMeasurable.congr f.mul_weight_ae_eq.symm

/-- Strong a.e. measurability of the representative `f : ℝ^n → ℝ` on `E` when `v` is a.e.
strongly measurable on `E`. -/
lemma aestronglyMeasurable (f : WeightedVarLp p v E)
    (hv : AEStronglyMeasurable v (volume.restrict E)) :
    AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin n) → ℝ) (volume.restrict E) :=
  (f.toVarLp.aestronglyMeasurable.aemeasurable.div hv.aemeasurable).aestronglyMeasurable

/-- Extensionality for `WeightedVarLp p v E` via a.e. equality of `toVarLp`. -/
theorem ext_ae {f g : WeightedVarLp p v E}
    (h : (f.toVarLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] g.toVarLp) : f = g :=
  WeightedVarLp.ext (VarLp.ext_ae h)

/-- Extensionality for `WeightedVarLp p v E` via a.e. equality of weighted products `f * v`. -/
theorem ext_mul_ae {f g : WeightedVarLp p v E}
    (h : (fun x ↦ f x * v x) =ᵐ[volume.restrict E] fun x ↦ g x * v x) : f = g :=
  ext_ae (f.mul_weight_ae_eq.symm.trans (h.trans g.mul_weight_ae_eq))

noncomputable instance instNorm : Norm (WeightedVarLp p v E) :=
  ⟨fun f ↦ ‖f.toVarLp‖⟩

noncomputable instance instNNNorm : NNNorm (WeightedVarLp p v E) :=
  ⟨fun f ↦ ‖f.toVarLp‖₊⟩

/-- Definitional unfolding of the norm on `WeightedVarLp p v E`. -/
lemma norm_def (f : WeightedVarLp p v E) : ‖f‖ = ‖f.toVarLp‖ := rfl

/-- Characterization `‖f‖ = (domLpNorm p E (fun x ↦ f x * v x)).toReal`. -/
lemma norm_eq_domLpNorm (f : WeightedVarLp p v E) :
    ‖f‖ = (domLpNorm p E (fun x ↦ f x * v x)).toReal := by
  rw [norm_def, VarLp.norm_def, domLpNorm_congr_ae f.mul_weight_ae_eq]

/-- Construct an element of `WeightedVarLp p v E` from a function `f` satisfying
`MemDomVarLp p E (fun x ↦ f x * v x)`. -/
noncomputable def ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemDomVarLp p E (fun x ↦ f x * v x)) : WeightedVarLp p v E where
  toVarLp := VarLp.ofFun (fun x ↦ f x * v x) hf
  ae_zero_of_weight_zero := by
    filter_upwards [VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf] with x hx hv0
    rw [hx, hv0, mul_zero]

/-- Definitional `toVarLp` of `WeightedVarLp.ofFun`. -/
@[simp]
lemma toVarLp_ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemDomVarLp p E (fun x ↦ f x * v x)) :
    (ofFun f hf : WeightedVarLp p v E).toVarLp = VarLp.ofFun (fun x ↦ f x * v x) hf := rfl

/-- Almost-everywhere equality `(ofFun f hf) x * v x = f x * v x` on `E`. -/
lemma mul_weight_ofFun_ae (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemDomVarLp p E (fun x ↦ f x * v x)) :
    (fun x ↦ (ofFun f hf : WeightedVarLp p v E) x * v x) =ᵐ[volume.restrict E]
      fun x ↦ f x * v x :=
  (ofFun f hf).mul_weight_ae_eq.trans (VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf)

/-- Norm formula for `WeightedVarLp.ofFun`. -/
lemma norm_ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemDomVarLp p E (fun x ↦ f x * v x)) :
    ‖ofFun f hf‖ = (domLpNorm p E (fun x ↦ f x * v x)).toReal := by
  rw [norm_def, toVarLp_ofFun, VarLp.norm_ofFun]

/-- Membership of `f * v` in `L^{p(\cdot)}(E)` when `f` is bounded a.e. on `E` and
`v ∈ L^{p(\cdot)}(E)`. -/
lemma memDomVarLp_mul_of_ae_bound (hp : IsDomExponent E p)
    (hv : MemDomVarLp p E v) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict E))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ᵐ x ∂(volume.restrict E), |f x| ≤ M) :
    MemDomVarLp p E (fun x ↦ f x * v x) := by
  refine ⟨hf_meas.mul hv.1, ?_⟩
  have hle_smul : (fun x ↦ ENNReal.ofReal |f x * v x|) ≤ᵐ[volume.restrict E]
      fun x ↦ ENNReal.ofReal |((M : ℝ) • v) x| := by
    filter_upwards [hbd] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hnorm_le : domLpNorm p E (fun x ↦ f x * v x) ≤ domLpNorm p E (M • v) :=
    domLpNormENNReal_mono_ae hle_smul
  rw [domLpNorm_smul hp M v] at hnorm_le
  exact hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2)

/-- The constant function `1` belongs to `WeightedVarLp p v E` when `v ∈ L^{p(\cdot)}(E)`. -/
noncomputable def constOne (hv : MemDomVarLp p E v) : WeightedVarLp p v E :=
  ofFun (fun _ ↦ 1) (by simpa only [one_mul] using hv)

/-- Norm of the constant `1` element in `WeightedVarLp p v E`. -/
@[simp]
lemma norm_constOne (hv : MemDomVarLp p E v) :
    ‖constOne hv‖ = (domLpNorm p E v).toReal := by
  rw [constOne, norm_ofFun]
  simp

section AlgebraicInstances

variable [hp : Fact (IsDomExponent E p)]

noncomputable instance instZero : Zero (WeightedVarLp p v E) where
  zero :=
    { toVarLp := (0 : VarLp p E)
      ae_zero_of_weight_zero := by
        filter_upwards [VarLp.coeFn_zero (p := p) (E := E)] with x hx _
        exact hx }

noncomputable instance instAdd : Add (WeightedVarLp p v E) where
  add f g :=
    { toVarLp := f.toVarLp + g.toVarLp
      ae_zero_of_weight_zero := by
        filter_upwards [VarLp.coeFn_add f.toVarLp g.toVarLp, f.ae_zero_of_weight_zero,
          g.ae_zero_of_weight_zero] with x hadd hf hg hv0
        rw [hadd, Pi.add_apply, hf hv0, hg hv0, add_zero] }

noncomputable instance instNeg : Neg (WeightedVarLp p v E) where
  neg f :=
    { toVarLp := -f.toVarLp
      ae_zero_of_weight_zero := by
        filter_upwards [VarLp.coeFn_neg f.toVarLp, f.ae_zero_of_weight_zero] with x hneg hf hv0
        rw [hneg, Pi.neg_apply, hf hv0, neg_zero] }

noncomputable instance instSub : Sub (WeightedVarLp p v E) where
  sub f g :=
    { toVarLp := f.toVarLp - g.toVarLp
      ae_zero_of_weight_zero := by
        filter_upwards [VarLp.coeFn_sub f.toVarLp g.toVarLp, f.ae_zero_of_weight_zero,
          g.ae_zero_of_weight_zero] with x hsub hf hg hv0
        rw [hsub, Pi.sub_apply, hf hv0, hg hv0, sub_zero] }

noncomputable instance instSMul : SMul ℝ (WeightedVarLp p v E) where
  smul c f :=
    { toVarLp := c • f.toVarLp
      ae_zero_of_weight_zero := by
        filter_upwards [VarLp.coeFn_smul c f.toVarLp, f.ae_zero_of_weight_zero] with x hsm hf hv0
        rw [hsm, Pi.smul_apply, hf hv0, smul_zero] }

@[simp]
lemma toVarLp_zero : (0 : WeightedVarLp p v E).toVarLp = 0 := rfl

@[simp]
lemma toVarLp_add (f g : WeightedVarLp p v E) :
    (f + g).toVarLp = f.toVarLp + g.toVarLp := rfl

@[simp]
lemma toVarLp_neg (f : WeightedVarLp p v E) : (-f).toVarLp = -f.toVarLp := rfl

@[simp]
lemma toVarLp_sub (f g : WeightedVarLp p v E) :
    (f - g).toVarLp = f.toVarLp - g.toVarLp := rfl

@[simp]
lemma toVarLp_smul (c : ℝ) (f : WeightedVarLp p v E) :
    (c • f).toVarLp = c • f.toVarLp := rfl

noncomputable instance instAddCommGroup : AddCommGroup (WeightedVarLp p v E) where
  add_assoc f g h := by ext1; exact add_assoc _ _ _
  zero_add f := by ext1; rw [toVarLp_add, toVarLp_zero, zero_add]
  add_zero f := by ext1; rw [toVarLp_add, toVarLp_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext1; rw [toVarLp_add, toVarLp_neg, toVarLp_zero, neg_add_cancel]
  add_comm f g := by ext1; exact add_comm _ _
  sub_eq_add_neg f g := by ext1; exact sub_eq_add_neg _ _

noncomputable instance instModule : Module ℝ (WeightedVarLp p v E) where
  one_smul f := by ext1; exact one_smul ℝ _
  mul_smul c d f := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; rw [toVarLp_smul, toVarLp_zero, smul_zero]
  smul_add c f g := by ext1; exact smul_add c _ _
  add_smul c d f := by ext1; exact add_smul c d _
  zero_smul f := by ext1; rw [toVarLp_smul, toVarLp_zero, zero_smul]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedVarLp p v E) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [norm_def, toVarLp_zero, norm_zero]
      neg' := fun f ↦ by rw [norm_def, norm_def, toVarLp_neg, norm_neg]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toVarLp_add]
        exact norm_add_le f.toVarLp g.toVarLp
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, norm_eq_zero] at hf
        exact WeightedVarLp.ext hf }

noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedVarLp p v E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toVarLp_smul]
    exact norm_smul_le c f.toVarLp

/-- Distance characterization for `WeightedVarLp p v E`. -/
lemma dist_def (f g : WeightedVarLp p v E) : dist f g = dist f.toVarLp g.toVarLp := by
  rw [dist_eq_norm, dist_eq_norm, norm_def, toVarLp_sub]

/-- Almost-everywhere congruence for `WeightedVarLp.ofFun` under addition. -/
lemma ofFun_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E (fun x ↦ f x * v x))
    (hg : MemDomVarLp p E (fun x ↦ g x * v x))
    (hfg : MemDomVarLp p E (fun x ↦ (f x + g x) * v x)) :
    ofFun (fun x ↦ f x + g x) hfg = ofFun f hf + ofFun g hg := by
  refine ext_ae ?_
  rw [toVarLp_ofFun, toVarLp_add, toVarLp_ofFun, toVarLp_ofFun]
  filter_upwards [VarLp.coeFn_ofFun (fun x ↦ (f x + g x) * v x) hfg,
    VarLp.coeFn_add (VarLp.ofFun (fun x ↦ f x * v x) hf)
      (VarLp.ofFun (fun x ↦ g x * v x) hg),
    VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf,
    VarLp.coeFn_ofFun (fun x ↦ g x * v x) hg] with x hx1 hx2 hxf hxg
  rw [hx1, hx2, Pi.add_apply, hxf, hxg, add_mul]

/-- Almost-everywhere congruence for `WeightedVarLp.ofFun` under negation. -/
lemma ofFun_neg {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E (fun x ↦ f x * v x))
    (hnf : MemDomVarLp p E (fun x ↦ -f x * v x)) :
    ofFun (fun x ↦ -f x) hnf = -ofFun f hf := by
  refine ext_ae ?_
  rw [toVarLp_ofFun, toVarLp_neg, toVarLp_ofFun]
  filter_upwards [VarLp.coeFn_ofFun (fun x ↦ -f x * v x) hnf,
    VarLp.coeFn_neg (VarLp.ofFun (fun x ↦ f x * v x) hf),
    VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf] with x hx1 hx2 hxf
  rw [hx1, hx2, Pi.neg_apply, hxf, neg_mul]

/-- Almost-everywhere congruence for `WeightedVarLp.ofFun` under subtraction. -/
lemma ofFun_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E (fun x ↦ f x * v x))
    (hg : MemDomVarLp p E (fun x ↦ g x * v x))
    (hfg : MemDomVarLp p E (fun x ↦ (f x - g x) * v x)) :
    ofFun (fun x ↦ f x - g x) hfg = ofFun f hf - ofFun g hg := by
  refine ext_ae ?_
  rw [toVarLp_ofFun, toVarLp_sub, toVarLp_ofFun, toVarLp_ofFun]
  filter_upwards [VarLp.coeFn_ofFun (fun x ↦ (f x - g x) * v x) hfg,
    VarLp.coeFn_sub (VarLp.ofFun (fun x ↦ f x * v x) hf)
      (VarLp.ofFun (fun x ↦ g x * v x) hg),
    VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf,
    VarLp.coeFn_ofFun (fun x ↦ g x * v x) hg] with x hx1 hx2 hxf hxg
  rw [hx1, hx2, Pi.sub_apply, hxf, hxg, sub_mul]

/-- Almost-everywhere congruence for `WeightedVarLp.ofFun` under scalar multiplication. -/
lemma ofFun_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E (fun x ↦ f x * v x))
    (hcf : MemDomVarLp p E (fun x ↦ (c * f x) * v x)) :
    ofFun (fun x ↦ c * f x) hcf = c • ofFun f hf := by
  refine ext_ae ?_
  rw [toVarLp_ofFun, toVarLp_smul, toVarLp_ofFun]
  filter_upwards [VarLp.coeFn_ofFun (fun x ↦ (c * f x) * v x) hcf,
    VarLp.coeFn_smul c (VarLp.ofFun (fun x ↦ f x * v x) hf),
    VarLp.coeFn_ofFun (fun x ↦ f x * v x) hf] with x hx1 hx2 hxf
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hxf, mul_assoc]

/-- Canonical linear isometry `WeightedVarLp p v E →ₗᵢ[ℝ] VarLp p E` sending `f ↦ f v`. -/
noncomputable def toVarLpₗᵢ : WeightedVarLp p v E →ₗᵢ[ℝ] VarLp p E where
  toFun f := f.toVarLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
lemma toVarLpₗᵢ_apply (f : WeightedVarLp p v E) : toVarLpₗᵢ f = f.toVarLp := rfl

end AlgebraicInstances

end WeightedVarLp

end WeightedSpace

section WeightedSubmoduleAndBSR

/-- The `ℝ`-submodule of `VarLp p E` consisting of functions vanishing a.e. where `v = 0`. -/
noncomputable def weightedVarLpSubmodule {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) [hp : Fact (IsDomExponent E p)] :
    Submodule ℝ (VarLp p E) where
  carrier := {g | ∀ᵐ x ∂(volume.restrict E), v x = 0 → g x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂(volume.restrict E), v x = 0 → (0 : VarLp p E) x = 0
    filter_upwards [VarLp.coeFn_zero (p := p) (E := E)] with x hx _
    exact hx
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    change ∀ᵐ x ∂(volume.restrict E), v x = 0 → (g₁ + g₂ : VarLp p E) x = 0
    have h1 : ∀ᵐ x ∂(volume.restrict E), v x = 0 → g₁ x = 0 := hg₁
    have h2 : ∀ᵐ x ∂(volume.restrict E), v x = 0 → g₂ x = 0 := hg₂
    filter_upwards [VarLp.coeFn_add g₁ g₂, h1, h2] with x hadd hx1 hx2 hv0
    rw [hadd, Pi.add_apply, hx1 hv0, hx2 hv0, add_zero]
  smul_mem' c {g} hg := by
    change ∀ᵐ x ∂(volume.restrict E), v x = 0 → (c • g : VarLp p E) x = 0
    have h1 : ∀ᵐ x ∂(volume.restrict E), v x = 0 → g x = 0 := hg
    filter_upwards [VarLp.coeFn_smul c g, h1] with x hsm hx1 hv0
    rw [hsm, Pi.smul_apply, hx1 hv0, smul_zero]

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))} [hp : Fact (IsDomExponent E p)]

@[simp]
lemma mem_weightedVarLpSubmodule_iff {g : VarLp p E} :
    g ∈ weightedVarLpSubmodule p v E ↔ ∀ᵐ x ∂(volume.restrict E), v x = 0 → g x = 0 := Iff.rfl

/-- `weightedVarLpSubmodule p v E` is a closed subspace of `VarLp p E`. -/
theorem isClosed_weightedVarLpSubmodule :
    IsClosed (weightedVarLpSubmodule p v E : Set (VarLp p E)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  obtain ⟨φ, _, hae⟩ := tendsto_ae_subseq_of_tendsto_varLp hlim
  have hae_zero : ∀ᵐ x ∂(volume.restrict E), ∀ k : ℕ, v x = 0 → u (φ k) x = 0 :=
    ae_all_iff.mpr fun k ↦ mem_weightedVarLpSubmodule_iff.mp (hu (φ k))
  rw [SetLike.mem_coe, mem_weightedVarLpSubmodule_iff]
  filter_upwards [hae, hae_zero] with x hx hzero hv0
  have hconst : (fun k ↦ u (φ k) x) = fun _ ↦ (0 : ℝ) := funext fun k ↦ hzero k hv0
  rw [hconst] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

/-- Linear isometric equivalence between `WeightedVarLp p v E` and the closed submodule
`weightedVarLpSubmodule p v E` of `VarLp p E`. -/
noncomputable def WeightedVarLp.toSubmoduleEquiv :
    WeightedVarLp p v E ≃ₗᵢ[ℝ] weightedVarLpSubmodule p v E where
  toFun f := ⟨f.toVarLp, mem_weightedVarLpSubmodule_iff.mpr f.ae_zero_of_weight_zero⟩
  map_add' _ _ := by ext1; rfl
  map_smul' _ _ := by ext1; rfl
  invFun g := ⟨g.1, mem_weightedVarLpSubmodule_iff.mp g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp]
lemma WeightedVarLp.toSubmoduleEquiv_apply (f : WeightedVarLp p v E) :
    ((WeightedVarLp.toSubmoduleEquiv f : weightedVarLpSubmodule p v E) : VarLp p E) =
      f.toVarLp := rfl

/-- Completeness of `WeightedVarLp p v E` (`Theorem \ref{weightedLpp-BSR}`(1)). -/
theorem completeSpace_weightedVarLp : CompleteSpace (WeightedVarLp p v E) := by
  have hsub_comp : CompleteSpace (weightedVarLpSubmodule p v E) :=
    isClosed_weightedVarLpSubmodule.completeSpace_coe
  let e := WeightedVarLp.toSubmoduleEquiv (p := p) (v := v) (E := E)
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr hsub_comp

/-- Separability of `WeightedVarLp p v E` when $p_+ < \infty$
(`Theorem \ref{weightedLpp-BSR}`(2)). -/
theorem separableSpace_weightedVarLp (hsup : domEssSup p E < ⊤) :
    TopologicalSpace.SeparableSpace (WeightedVarLp p v E) := by
  have : TopologicalSpace.SeparableSpace (VarLp p E) := separableSpace_varLp hsup
  have : TopologicalSpace.SeparableSpace (weightedVarLpSubmodule p v E) := inferInstance
  let e := WeightedVarLp.toSubmoduleEquiv (p := p) (v := v) (E := E)
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Reflexivity of `WeightedVarLp p v E` when $1 < p_- \le p_+ < \infty$
(`Theorem \ref{weightedLpp-BSR}`(3)). -/
theorem surjective_inclusionInDoubleDual_weightedVarLp
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WeightedVarLp p v E)) := by
  have hRefl_varLp : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VarLp p E)) :=
    surjective_inclusionInDoubleDual_varLp hinf hsup
  have hRefl_sub : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (weightedVarLpSubmodule p v E)) :=
    Submodule.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := VarLp p E)
      (weightedVarLpSubmodule p v E) isClosed_weightedVarLpSubmodule hRefl_varLp
  exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff
    (WeightedVarLp.toSubmoduleEquiv (p := p) (v := v) (E := E)).toContinuousLinearEquiv).mpr
    hRefl_sub

/-- **Banach, separability, and reflexivity properties of $L^{p(\cdot)}(v; E)$**
(`Theorem \ref{weightedLpp-BSR}`): for `p(·) ∈ P(E)` and any weight `v`, `WeightedVarLp p v E`
is a Banach space, is separable if `p_+ < ∞`, and is reflexive if `1 < p_- ≤ p_+ < ∞`. -/
theorem weightedVarLp_bsr :
    CompleteSpace (WeightedVarLp p v E) ∧
    (domEssSup p E < ⊤ → TopologicalSpace.SeparableSpace (WeightedVarLp p v E)) ∧
    (1 < domEssInf p E → domEssSup p E < ⊤ →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WeightedVarLp p v E))) :=
  ⟨completeSpace_weightedVarLp, separableSpace_weightedVarLp,
    surjective_inclusionInDoubleDual_weightedVarLp⟩

end WeightedSubmoduleAndBSR

section WeightedAverage

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {v : EuclideanSpace ℝ (Fin n) → ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))}

/-- On a bounded set `E`, the constant function `1` belongs to `L^{p(·)}(E)` for any
admissible domain exponent `p`. -/
lemma memDomVarLp_const_one {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hp : IsDomExponent E p)
    (hEb : Bornology.IsBounded E) :
    MemDomVarLp p E (fun _ ↦ (1 : ℝ)) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  set V : ℝ := (volume E).toReal
  set η : ℝ := V + 2
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hη_ge2 : 2 ≤ η := by dsimp only [η]; linarith
  have hη0 : 0 < η := by linarith
  have hη1 : 1 ≤ η := by linarith
  have hmod : domModular p E (fun _ ↦ (1 : ℝ) / η) ≤ 1 := by
    rw [domModular_def, domModularENNReal_def]
    have hF_ae : (fun x ↦ ENNReal.ofReal |(1 : ℝ) / η| ^ (p x).toReal) ≤ᵐ[
        volume.restrict (domFinSet p E)] fun _ ↦ ENNReal.ofReal (η⁻¹) := by
      have hp1F : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), 1 ≤ p x :=
        hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
      filter_upwards [hp1F, ae_lt_top_domFinSet hp.1] with x hx1 hfin
      have hq1 : 1 ≤ (p x).toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hx1
      rw [one_div, abs_of_pos (inv_pos.mpr hη0),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hη0.le) (zero_le_one.trans hq1)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hη0)
        (inv_le_one_of_one_le₀ hη1) hq1
    have hF_int : ∫⁻ x in domFinSet p E, ENNReal.ofReal |(1 : ℝ) / η| ^ (p x).toReal ≤
        ENNReal.ofReal (V / η) := by
      calc ∫⁻ x in domFinSet p E, ENNReal.ofReal |(1 : ℝ) / η| ^ (p x).toReal
          ≤ ∫⁻ _ in domFinSet p E, ENNReal.ofReal (η⁻¹) := lintegral_mono_ae hF_ae
        _ = ENNReal.ofReal (η⁻¹) * volume (domFinSet p E) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        _ ≤ ENNReal.ofReal (η⁻¹) * volume E :=
            mul_le_mul_right (measure_mono domFinSet_subset) _
        _ = ENNReal.ofReal (V / η) := by
            rw [← ENNReal.ofReal_toReal hEb.measure_lt_top.ne,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hη0.le)]
            congr 1
            rw [inv_mul_eq_div]
    have hI_ess : essSup (fun _ ↦ ENNReal.ofReal |(1 : ℝ) / η|)
        (volume.restrict (domInfSet p E)) ≤ ENNReal.ofReal (1 / η) := by
      refine essSup_le_of_ae_le _ (ae_of_all _ fun _ ↦ ?_)
      rw [abs_of_pos (div_pos one_pos hη0)]
    calc (∫⁻ x in domFinSet p E, ENNReal.ofReal |(1 : ℝ) / η| ^ (p x).toReal) +
          essSup (fun _ ↦ ENNReal.ofReal |(1 : ℝ) / η|) (volume.restrict (domInfSet p E))
        ≤ ENNReal.ofReal (V / η) + ENNReal.ofReal (1 / η) := add_le_add hF_int hI_ess
      _ = ENNReal.ofReal ((V + 1) / η) := by
          rw [← ENNReal.ofReal_add (div_nonneg hV_nonneg hη0.le) (div_nonneg zero_le_one hη0.le),
            ← add_div]
      _ ≤ 1 := ENNReal.ofReal_le_one.mpr ((div_le_one hη0).mpr (by dsimp only [η]; linarith))
  exact (domLpNorm_le_of_domModular_le_one hη0 hmod).trans_lt ENNReal.ofReal_lt_top

/-- Every function in `L^{p(\cdot)}(E)` on a bounded set `E` is integrable on `E`. -/
lemma integrableOn_of_memDomVarLp {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hp : IsDomExponent E p)
    (hEb : Bornology.IsBounded E) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemDomVarLp p E g) : IntegrableOn g E volume := by
  have hone : MemDomVarLp (ennConj ∘ p) E (fun _ ↦ 1) :=
    memDomVarLp_const_one hp.ennConj hEb
  have h := integrable_mul_of_memDomVarLp hp hg hone
  simp only [mul_one] at h
  exact h

/-- For `f ∈ WeightedVarLp p v E` and bounded `E`, `x ↦ f x * v x` is integrable on `E`. -/
lemma integrableOn_mul_weight [hp : Fact (IsDomExponent E p)]
    (hEb : Bornology.IsBounded E) (f : WeightedVarLp p v E) :
    IntegrableOn (fun x ↦ f x * v x) E volume :=
  integrableOn_of_memDomVarLp hp.out hEb
    ⟨f.aestronglyMeasurable_mul_weight, by
      rw [domLpNorm_congr_ae f.mul_weight_ae_eq]
      exact f.toVarLp.domLpNorm_lt_top⟩

/-- Weighted integral average $f_{E, v} = v(E)^{-1} \int_E f(x) v(x) \, dx$ for
`f : WeightedVarLp p v E`. -/
noncomputable def weightedAvg (E : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (f : WeightedVarLp p v E) : ℝ :=
  (∫ x in E, v x)⁻¹ * ∫ x in E, f x * v x

/-- Definitional unfolding of `weightedAvg`. -/
lemma weightedAvg_def (E : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (f : WeightedVarLp p v E) :
    weightedAvg E v f = (∫ x in E, v x)⁻¹ * ∫ x in E, f x * v x := rfl

/-- Evaluation of `weightedAvg` on `WeightedVarLp.ofFun`. -/
lemma weightedAvg_ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemDomVarLp p E (fun x ↦ f x * v x)) :
    weightedAvg E v (WeightedVarLp.ofFun f hf) = (∫ x in E, v x)⁻¹ * ∫ x in E, f x * v x := by
  rw [weightedAvg_def, integral_congr_ae (WeightedVarLp.mul_weight_ofFun_ae f hf)]

/-- Weighted average expressed via `f.toVarLp`. -/
lemma weightedAvg_eq_integral_toVarLp (f : WeightedVarLp p v E) :
    weightedAvg E v f = (∫ x in E, v x)⁻¹ * ∫ x in E, f.toVarLp x := by
  rw [weightedAvg_def, integral_congr_ae f.mul_weight_ae_eq]

/-- Weighted average of a constant equals that constant whenever `∫ x in E, v x ≠ 0`. -/
lemma weightedAvg_const [hp : Fact (IsDomExponent E p)] (hv : MemDomVarLp p E v)
    (hv_ne : ∫ x in E, v x ≠ 0) (c : ℝ) :
    weightedAvg E v (c • WeightedVarLp.constOne hv) = c := by
  rw [weightedAvg_eq_integral_toVarLp, WeightedVarLp.toVarLp_smul, WeightedVarLp.constOne,
    WeightedVarLp.toVarLp_ofFun]
  have hae : ((c • VarLp.ofFun (fun x ↦ 1 * v x) (by simpa only [one_mul] using hv) :
      VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] fun x ↦ c * v x := by
    filter_upwards [VarLp.coeFn_smul c (VarLp.ofFun (fun x ↦ 1 * v x)
        (by simpa only [one_mul] using hv)),
      VarLp.coeFn_ofFun (fun x ↦ 1 * v x) (by simpa only [one_mul] using hv)] with x hsm hof
    rw [hsm, Pi.smul_apply, smul_eq_mul, hof, one_mul]
  rw [integral_congr_ae hae, integral_const_mul, mul_comm c, inv_mul_cancel_left₀ hv_ne]

/-- Linearity of `weightedAvg` under addition. -/
lemma weightedAvg_add [hp : Fact (IsDomExponent E p)] (hEb : Bornology.IsBounded E)
    (f g : WeightedVarLp p v E) :
    weightedAvg E v (f + g) = weightedAvg E v f + weightedAvg E v g := by
  rw [weightedAvg_eq_integral_toVarLp, weightedAvg_eq_integral_toVarLp,
    weightedAvg_eq_integral_toVarLp, WeightedVarLp.toVarLp_add]
  have hf_int := (integrableOn_mul_weight hEb f).congr f.mul_weight_ae_eq
  have hg_int := (integrableOn_mul_weight hEb g).congr g.mul_weight_ae_eq
  rw [integral_congr_ae (VarLp.coeFn_add f.toVarLp g.toVarLp)]
  simp only [Pi.add_apply]
  rw [integral_add hf_int hg_int, mul_add]

/-- Linearity of `weightedAvg` under scalar multiplication. -/
lemma weightedAvg_smul [hp : Fact (IsDomExponent E p)] (c : ℝ) (f : WeightedVarLp p v E) :
    weightedAvg E v (c • f) = c * weightedAvg E v f := by
  rw [weightedAvg_eq_integral_toVarLp, weightedAvg_eq_integral_toVarLp, WeightedVarLp.toVarLp_smul,
    integral_congr_ae (VarLp.coeFn_smul c f.toVarLp)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

/-- Hölder bound for `weightedAvg` on `WeightedVarLp p v E`. -/
theorem abs_weightedAvg_le [hp : Fact (IsDomExponent E p)] (hEb : Bornology.IsBounded E)
    (f : WeightedVarLp p v E) :
    |weightedAvg E v f| ≤
      |(∫ x in E, v x)⁻¹| *
        (4 * (domLpNorm (ennConj ∘ p) E (fun _ ↦ (1 : ℝ))).toReal) * ‖f‖ := by
  rw [weightedAvg_eq_integral_toVarLp, abs_mul]
  have hone : MemDomVarLp (ennConj ∘ p) E (fun _ ↦ (1 : ℝ)) :=
    memDomVarLp_const_one hp.out.ennConj hEb
  have hf_mem : MemDomVarLp p E (f.toVarLp : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ⟨f.toVarLp.aestronglyMeasurable, f.toVarLp.domLpNorm_lt_top⟩
  have hholder := abs_integral_mul_le_domLpNorm hp.out hf_mem hone
  simp only [mul_one] at hholder
  rw [← VarLp.norm_def, ← WeightedVarLp.norm_def] at hholder
  calc |(∫ x in E, v x)⁻¹| * |∫ x in E, f.toVarLp x|
      ≤ |(∫ x in E, v x)⁻¹| * (4 * ‖f‖ *
          (domLpNorm (ennConj ∘ p) E (fun _ ↦ (1 : ℝ))).toReal) :=
        mul_le_mul_of_nonneg_left hholder (abs_nonneg _)
    _ = |(∫ x in E, v x)⁻¹| *
          (4 * (domLpNorm (ennConj ∘ p) E (fun _ ↦ (1 : ℝ))).toReal) * ‖f‖ := by ring

/-- Continuous linear functional `f ↦ f_{E,v}` on `WeightedVarLp p v E`. -/
noncomputable def weightedAvgCLM (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (E : Set (EuclideanSpace ℝ (Fin n)))
    [hp : Fact (IsDomExponent E p)] (hEb : Bornology.IsBounded E) :
    WeightedVarLp p v E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := weightedAvg E v
      map_add' := weightedAvg_add hEb
      map_smul' := fun c f ↦ by simp only [weightedAvg_smul, RingHom.id_apply, smul_eq_mul] }
    (|(∫ x in E, v x)⁻¹| *
      (4 * (domLpNorm (ennConj ∘ p) E (fun _ ↦ (1 : ℝ))).toReal))
    fun f ↦ by
      rw [Real.norm_eq_abs]
      exact abs_weightedAvg_le hEb f

@[simp]
lemma weightedAvgCLM_apply [hp : Fact (IsDomExponent E p)] (hEb : Bornology.IsBounded E)
    (f : WeightedVarLp p v E) :
    weightedAvgCLM p v E hEb f = weightedAvg E v f := rfl

end WeightedAverage

section ReflexivityTransfer

/-- A finite product of reflexive real normed spaces is reflexive. -/
theorem surjective_inclusionInDoubleDual_pi {ι : Type*} [Fintype ι]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (hE : ∀ i, Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (E i))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (∀ i, E i)) := by
  classical
  let singleL : ∀ i : ι, E i →L[𝕜] (∀ j, E j) := fun i ↦
    LinearMap.mkContinuous
      { toFun := Pi.single i
        map_add' := fun x y ↦ Pi.single_add i x y
        map_smul' := fun c x ↦ Pi.single_smul i c x }
      1 fun x ↦ by
        rw [one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
  intro Φ
  have hex : ∀ i : ι, ∃ x : E i,
      NormedSpace.inclusionInDoubleDual 𝕜 (E i) x =
        Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.proj i)) :=
    fun i ↦ hE i _
  choose a ha using hex
  refine ⟨a, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf_sum : f = ∑ i : ι, (f.comp (singleL i)).comp (ContinuousLinearMap.proj i) := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    have hx : x = ∑ i : ι, singleL i (x i) := by
      ext j
      simp [singleL, Finset.sum_apply]
    conv_lhs => rw [hx, map_sum]
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hf_sum, map_sum]
  have hterm : ∀ i : ι, f (singleL i (a i)) =
      Φ ((f.comp (singleL i)).comp (ContinuousLinearMap.proj i)) := fun i ↦ by
    have hi := congrArg (fun Ψ ↦ Ψ (f.comp (singleL i))) (ha i)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      NormedSpace.dual_def] using hi
  have hx_a : a = ∑ i : ι, singleL i (a i) := by
    ext j
    simp [singleL, Finset.sum_apply]
  calc f a = f (∑ i : ι, singleL i (a i)) := by rw [← hx_a]
    _ = ∑ i : ι, f (singleL i (a i)) := map_sum f _ _
    _ = ∑ i : ι, Φ ((f.comp (singleL i)).comp (ContinuousLinearMap.proj i)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i

/-- The binary product of two reflexive normed spaces is reflexive. -/
theorem surjective_inclusionInDoubleDual_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (hA : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 A))
    (hB : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 B)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (A × B)) := by
  intro Φ
  obtain ⟨a, ha⟩ := hA (Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.fst 𝕜 A B)))
  obtain ⟨b, hb⟩ := hB (Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.snd 𝕜 A B)))
  refine ⟨(a, b), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 A B)).comp (ContinuousLinearMap.fst 𝕜 A B) +
      (f.comp (ContinuousLinearMap.inr 𝕜 A B)).comp (ContinuousLinearMap.snd 𝕜 A B) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [← map_add]
  have ha' : f (a, 0) =
      Φ ((f.comp (ContinuousLinearMap.inl 𝕜 A B)).comp (ContinuousLinearMap.fst 𝕜 A B)) := by
    have h := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 A B))) ha
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.inl_apply, NormedSpace.dual_def] using h
  have hb' : f (0, b) =
      Φ ((f.comp (ContinuousLinearMap.inr 𝕜 A B)).comp (ContinuousLinearMap.snd 𝕜 A B)) := by
    have h := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 A B))) hb
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.inr_apply, NormedSpace.dual_def] using h
  rw [NormedSpace.dual_def]
  calc f (a, b) = f ((a, 0) + (0, b)) := by simp
    _ = f (a, 0) + f (0, b) := f.map_add _ _
    _ = Φ ((f.comp (ContinuousLinearMap.inl 𝕜 A B)).comp (ContinuousLinearMap.fst 𝕜 A B)) +
          Φ ((f.comp (ContinuousLinearMap.inr 𝕜 A B)).comp (ContinuousLinearMap.snd 𝕜 A B)) := by
        rw [ha', hb']
    _ = Φ f := by rw [← map_add, ← hf]

/-- The $\ell^1$-normed product `WithLp 1 (A × B)` of two reflexive normed spaces is reflexive. -/
theorem surjective_inclusionInDoubleDual_withLpOneProd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (hA : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 A))
    (hB : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 B)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (WithLp 1 (A × B))) :=
  (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff
    (WithLp.prodContinuousLinearEquiv 1 𝕜 A B)).mpr
    (surjective_inclusionInDoubleDual_prod hA hB)

/-- Separability of `WithLp 1 (A × B)` when `A` and `B` are separable normed spaces. -/
theorem separableSpace_withLpOneProd {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace B] :
    TopologicalSpace.SeparableSpace (WithLp 1 (A × B)) := by
  have : TopologicalSpace.SeparableSpace (A × B) := inferInstance
  exact (WithLp.homeomorphProd 1 A B).symm.surjective.denseRange.separableSpace
    (WithLp.homeomorphProd 1 A B).symm.continuous

end ReflexivityTransfer

end Papers.arxiv_2108_09514
