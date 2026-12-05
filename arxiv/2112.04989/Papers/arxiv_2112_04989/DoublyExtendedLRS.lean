module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Papers.arxiv_2112_04989.SystemSections
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Skew Polynomials, Operator Evaluation, and Linearized Reed-Solomon Codes

Formalization of the first half of Section 4 (`sec:4`) of Alessandro Neri, Paolo Santonastaso, and
Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`,
JCTA 2023), under standard Lean axioms. Using `TauCeti.OreExtension σ.toAlgHom 0`, we construct
generalized operator evaluation via `OreExtension.lift`, prove the Lam–Leroy / Martínez-Peñas
multi-point root-space bound, and define evaluation pairs, linearized Reed-Solomon codes, their
generator matrices, curve subspaces, and weight lower bound. MSRD properties, extensions to $0$
and $\infty$, and one-weight doubly-extended LRS codes continue in `DoublyExtendedLRS1w.lean`.

## Main declarations

* `truncNorm`, `truncNorm_succ`, `truncNorm_succ'`, `truncNorm_finrank_eq_algebraMap_norm`:
  truncated $\sigma$-norms $\mathrm{N}_i(a)$ and Galois norm identity.
* `SkewPoly`, `skewDegree`, `skewPolyLtSubmodule`, `skewPolyLtBasis`, `finrank_skewPolyLtSubmodule`,
  `skewShiftEnd`, `skewOpHom`, `skewEvalOp`, `skewEvalOpLinear`, `skewEvalOp_mul`, `skewRootSpace`,
  `sum_finrank_skewEvalOp_ker_le`, `finrank_skewRootSpace_le`: skew polynomials and root bounds.
* `skewMultiEval`, `IsRawEvaluationPair`, `IsEvaluationPair`, `linearizedRSCode`, `lrsGenMatrix`,
  `lrsCurveMap`, `lrsBlockSubspace`, `polyOfVec`, `linearizedRSCode_isGeneratorMatrix`,
  `lrsGenMatrix_col_linearIndependent`, `linearizedRSCode_isVecSumRankNondegenerate`,
  `systemOfGeneratorMatrix_lrsGenMatrix_eq`, `vecRank_evalBlock_add_finrank_inter_ker`,
  `weight_skewMultiEval_ge` (Definition `def:linRScodes` and generator/weight API).

## Source correspondence & errata

* `main.tex` (Section 4, lines 652–720).
* In Section 4, line 703, $a$ is written in $\mathbb{F}_{q^m}^t$ rather than
  $(\mathbb{F}_{q^m}^\times)^t$ (`IsRawEvaluationPair` vs. `IsEvaluationPair`, `∀ i, a i ≠ 0`);
  finite-field counterexamples for $a_i = 0$ appear in `Papers/arxiv_2112_04989/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix TauCeti

/-! ### 1. Truncated $\sigma$-norms and connection to the field norm -/

section TruncNorm

/-- The truncated $\sigma$-norm $\mathrm{N}_i(a) = \prod_{j=0}^{i-1} \sigma^j(a)$ of $a \in E$. -/
def truncNorm {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (i : ℕ) (a : E) : E := ∏ j ∈ Finset.range i, (σ^[j]) a

variable {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] (σ : E ≃ₐ[F] E)

theorem truncNorm_def (i : ℕ) (a : E) : truncNorm σ i a = ∏ j ∈ Finset.range i, (σ^[j]) a := rfl
@[simp, grind =] theorem truncNorm_zero (a : E) : truncNorm σ 0 a = 1 := by simp [truncNorm]
@[simp, grind =] theorem truncNorm_one (a : E) : truncNorm σ 1 a = a := by simp [truncNorm]

/-- Right recursion $\mathrm{N}_{i+1}(a) = \mathrm{N}_i(a) \cdot \sigma^i(a)$. -/
theorem truncNorm_succ (i : ℕ) (a : E) :
    truncNorm σ (i + 1) a = truncNorm σ i a * (σ^[i]) a :=
  Finset.prod_range_succ (fun j ↦ (σ^[j]) a) i

/-- Left recursion $\mathrm{N}_{i+1}(a) = a \cdot \sigma(\mathrm{N}_i(a))$. -/
theorem truncNorm_succ' (i : ℕ) (a : E) : truncNorm σ (i + 1) a = a * σ (truncNorm σ i a) := by
  rw [truncNorm_def, Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm, truncNorm_def,
    map_prod]
  exact congrArg (a * ·) (Finset.prod_congr rfl fun j _ ↦ Function.iterate_succ_apply' σ j a)

@[simp] theorem truncNorm_one_arg (i : ℕ) : truncNorm σ i 1 = 1 := by
  induction i <;> simp [truncNorm_succ', *]

@[simp] theorem truncNorm_zero_arg {i : ℕ} (hi : 0 < i) : truncNorm σ i 0 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; rw [truncNorm_succ', zero_mul]

/-- Multiplicativity of the truncated $\sigma$-norm over a commutative ring $E$. -/
theorem truncNorm_mul (i : ℕ) (a b : E) :
    truncNorm σ i (a * b) = truncNorm σ i a * truncNorm σ i b := by
  induction i with
  | zero => simp
  | succ i ih => rw [truncNorm_succ', ih, map_mul, truncNorm_succ', truncNorm_succ']; ring

/-- Nonvanishing of $\mathrm{N}_i(a)$ for $a \ne 0$ in a field $L$. -/
theorem truncNorm_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    (τ : L ≃ₐ[K] L) (i : ℕ) {a : L} (ha : a ≠ 0) : truncNorm τ i a ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [truncNorm_succ']; exact mul_ne_zero ha (τ.injective.ne_iff' (map_zero τ) |>.mpr ih)

/-- When $\sigma$ generates $\mathrm{Gal}(E/F)$ on a finite Galois extension $E/F$, the
$[E:F]$-th truncated $\sigma$-norm equals `algebraMap F E (Algebra.norm F a)`. -/
theorem truncNorm_finrank_eq_algebraMap_norm {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {τ : L ≃ₐ[K] L}
    (hgen : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers τ) (a : L) :
    truncNorm τ (Module.finrank K L) a = algebraMap K L (Algebra.norm K a) := by
  have hord : orderOf τ = Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank K L, orderOf_eq_card_of_forall_mem_zpowers hgen]
  let he := (finCongr hord).symm.trans (finEquivPowers (isOfFinOrder_of_finite τ))
  have hbij : Function.Bijective (fun j : Fin (Module.finrank K L) ↦ τ ^ (j : ℕ)) :=
    ⟨fun _ _ hxy ↦ he.injective (Subtype.ext hxy), fun g ↦
      ⟨he.symm ⟨g, mem_powers_iff_mem_zpowers.mpr (hgen g)⟩,
        congrArg Subtype.val (he.apply_symm_apply _)⟩⟩
  rw [Algebra.norm_eq_prod_automorphisms K a, truncNorm_def, ← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_bijective _ hbij _ _ fun j ↦ (congrFun (AlgEquiv.coe_pow τ j.1) a).symm

end TruncNorm

/-! ### 2. Skew polynomials and generalized operator evaluation -/

section SkewPolynomials

/-- The skew polynomial ring $E[x; \sigma]$ via `TauCeti.OreExtension σ.toAlgHom 0`. -/
abbrev SkewPoly {F : Type*} (E : Type*) [CommSemiring F] [Semiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) := OreExtension σ.toAlgHom 0

/-- The degree of a skew polynomial (defaulting to `0` at `0`, matching `natDegree`). -/
def skewDegree {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (f : SkewPoly E σ) : ℕ := f.toFinsupp.support.sup id

/-- The $E$-submodule $E[x; \sigma]_{< k}$ of skew polynomials of degree strictly less than $k$. -/
noncomputable def skewPolyLtSubmodule {F : Type*} (E : Type*) [CommSemiring F] [Semiring E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (k : ℕ) : Submodule E (SkewPoly E σ) where
  carrier := {f | ∀ i, k ≤ i → f.coeff i = 0}
  zero_mem' _ _ := OreExtension.coeff_zero _
  add_mem' hf hg i hi := by rw [OreExtension.coeff_add, hf i hi, hg i hi, add_zero]
  smul_mem' c f hf i hi := by rw [OreExtension.coeff_smul, hf i hi, smul_zero]

/-- The $F$-linear operator $D_a : E \to_F E$ sending $y \mapsto \sigma(y) \cdot a$. -/
def skewShiftEnd {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) : Module.End F E where
  toFun y := σ y * a
  map_add' x y := by rw [map_add, add_mul]
  map_smul' c y := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes, mul_assoc]

/-- Ore commutation relation $D_a \circ (b \cdot -) = (\sigma(b) \cdot -) \circ D_a$ in
$\mathrm{End}_F(E)$. -/
theorem skewShiftEnd_ore_rel {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a b : E) :
    skewShiftEnd σ a * (Algebra.lsmul F F E).toRingHom b =
      (Algebra.lsmul F F E).toRingHom (σ.toAlgHom b) * skewShiftEnd σ a +
        (Algebra.lsmul F F E).toRingHom ((0 : SigmaDerivation σ.toAlgHom) b) := by
  ext y; simp [skewShiftEnd, mul_assoc]

/-- Universal ring homomorphism $\Phi_a : E[x; \sigma] \to \mathrm{End}_F(E)$ sending
$C(b) \mapsto (y \mapsto b y)$ and $X \mapsto D_a$, constructed via `TauCeti.OreExtension.lift`. -/
noncomputable def skewOpHom {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) : SkewPoly E σ →+* Module.End F E :=
  OreExtension.lift (Algebra.lsmul F F E).toRingHom (skewShiftEnd σ a) (skewShiftEnd_ore_rel σ a)

/-- Leroy's generalized operator evaluation $f(\beta)_a = \sum_{i \ge 0} f_i \sigma^i(\beta)
\mathrm{N}_i(a)$ of $f \in E[x; \sigma]$ at $\beta \in E$ with parameter $a \in E$. -/
def skewEvalOp {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) (f : SkewPoly E σ) (β : E) : E :=
  ∑ i ∈ f.toFinsupp.support, f.coeff i * (σ^[i]) β * truncNorm σ i a

/-- Generalized operator evaluation $f(\cdot)_a : E \to_F E$ as an $F$-linear endomorphism. -/
noncomputable def skewEvalOpLinear {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) (f : SkewPoly E σ) : E →ₗ[F] E := skewOpHom σ a f

/-- The root space $\ker(f) = \{\beta \in E \mid f(\beta)_1 = 0\} \le_F E$ of
$f \in E[x; \sigma]$. -/
noncomputable def skewRootSpace {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (f : SkewPoly E σ) : Submodule F E :=
  LinearMap.ker (skewEvalOpLinear σ 1 f)

variable {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] (σ : E ≃ₐ[F] E)

theorem skewDegree_def (f : SkewPoly E σ) : skewDegree f = f.toFinsupp.support.sup id := rfl
@[simp] theorem skewDegree_zero : skewDegree (0 : SkewPoly E σ) = 0 := by simp [skewDegree]

/-- Coefficients strictly above `skewDegree f` vanish. -/
theorem coeff_eq_zero_of_skewDegree_lt {f : SkewPoly E σ} {i : ℕ} (hi : skewDegree f < i) :
    f.coeff i = 0 := by
  by_contra hne; rw [OreExtension.coeff_def] at hne
  have hle : i ≤ skewDegree f := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

theorem skewDegree_le_iff {f : SkewPoly E σ} {d : ℕ} :
    skewDegree f ≤ d ↔ ∀ i, d < i → f.coeff i = 0 := by
  rw [skewDegree_def, Finset.sup_le_iff]
  refine ⟨fun h i hi ↦ by_contra fun hne ↦ ?_, fun h i hi ↦ by_contra fun hgt ↦ ?_⟩
  · rw [OreExtension.coeff_def] at hne
    have hle := h i (Finsupp.mem_support_iff.mpr hne); dsimp at hle; omega
  · dsimp at hgt; have h0 := h i (by omega)
    rw [OreExtension.coeff_def] at h0; exact Finsupp.mem_support_iff.mp hi h0

@[simp, grind =] theorem mem_skewPolyLtSubmodule_iff {k : ℕ} {f : SkewPoly E σ} :
    f ∈ skewPolyLtSubmodule E σ k ↔ ∀ i, k ≤ i → f.coeff i = 0 := Iff.rfl

/-- Every $f \in E[x; \sigma]_{< k}$ equals $\sum_{i=0}^{k-1} f_i x^i$. -/
theorem sum_range_monomial_eq_of_mem_skewPolyLt {k : ℕ} {f : SkewPoly E σ}
    (hf : f ∈ skewPolyLtSubmodule E σ k) :
    ∑ i ∈ Finset.range k, OreExtension.monomial i (f.coeff i) = f := by
  have hsub : f.toFinsupp.support ⊆ Finset.range k := fun i hi ↦ Finset.mem_range.mpr <|
    by_contra fun hge ↦ Finsupp.mem_support_iff.mp hi <| by
      rw [← OreExtension.coeff_def]; exact (mem_skewPolyLtSubmodule_iff σ).mp hf i (by omega)
  rw [← Finset.sum_subset hsub]
  · exact OreExtension.sum_monomial_eq f
  · intro i _ hi
    have h0 : f.coeff i = 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
    rw [h0, map_zero]

/-- Explicit $E$-basis $\{1, x, \dots, x^{k-1}\}$ of $E[x; \sigma]_{< k}$. -/
noncomputable def skewPolyLtBasis (k : ℕ) :
    Module.Basis (Fin k) E (skewPolyLtSubmodule E σ k) :=
  Module.Basis.ofEquivFun
    { toFun := fun f i ↦ f.1.coeff i
      invFun := fun v ↦ ⟨∑ i : Fin k, OreExtension.monomial (i : ℕ) (v i),
        (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦ by
          rw [OreExtension.finsetSum_coeff]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [OreExtension.coeff_monomial, ite_eq_right (by omega)]⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (by
        dsimp only; rw [Fin.sum_univ_eq_sum_range (fun i ↦ OreExtension.monomial i (f.coeff i)) k]
        exact sum_range_monomial_eq_of_mem_skewPolyLt σ hf)
      right_inv := fun v ↦ funext fun i ↦ by
        dsimp only; rw [OreExtension.finsetSum_coeff, Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [OreExtension.coeff_monomial, ite_eq_right (Fin.val_ne_of_ne hji)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
      map_add' := fun f g ↦ funext fun i ↦ OreExtension.coeff_add f.1 g.1 i
      map_smul' := fun c f ↦ funext fun i ↦ OreExtension.coeff_smul c f.1 i }

@[simp] theorem skewPolyLtBasis_apply_val (k : ℕ) (i : Fin k) :
    ((skewPolyLtBasis σ k i) : SkewPoly E σ) = OreExtension.monomial (i : ℕ) 1 := by
  ext j; by_cases hj : j < k
  · let jf : Fin k := ⟨j, hj⟩
    have hrepr : ((skewPolyLtBasis σ k).repr (skewPolyLtBasis σ k i)) jf =
        ((skewPolyLtBasis σ k i) : SkewPoly E σ).coeff j := by simp [skewPolyLtBasis, jf]
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    rw [← hrepr, OreExtension.coeff_monomial]
    by_cases hij : i = jf
    · subst hij; simp [jf]
    · simp [hij, show (i : ℕ) ≠ j from fun h ↦ hij (Fin.ext h)]
  · rw [(mem_skewPolyLtSubmodule_iff σ).mp (skewPolyLtBasis σ k i).2 j (by omega),
      OreExtension.coeff_monomial, ite_eq_right (by omega)]

@[simp] theorem finrank_skewPolyLtSubmodule {K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
    (τ : L ≃ₐ[K] L) (k : ℕ) : Module.finrank L (skewPolyLtSubmodule L τ k) = k := by
  rw [Module.finrank_eq_card_basis (skewPolyLtBasis τ k), Fintype.card_fin]

@[simp] theorem skewShiftEnd_apply (a y : E) : skewShiftEnd σ a y = σ y * a := rfl

@[simp] theorem skewShiftEnd_pow_apply (a : E) (i : ℕ) (y : E) :
    ((skewShiftEnd σ a) ^ i) y = (σ^[i]) y * truncNorm σ i a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, skewShiftEnd_apply, map_mul,
      Function.iterate_succ_apply', mul_assoc, mul_comm (σ (truncNorm σ i a)) a,
      ← truncNorm_succ']

theorem skewEvalOp_def (a : E) (f : SkewPoly E σ) (β : E) :
    skewEvalOp σ a f β = ∑ i ∈ f.toFinsupp.support, f.coeff i * (σ^[i]) β * truncNorm σ i a := rfl

@[simp, grind =] theorem skewEvalOpLinear_apply (a : E) (f : SkewPoly E σ) (β : E) :
    skewEvalOpLinear σ a f β = skewEvalOp σ a f β := by
  change skewOpHom σ a f β = skewEvalOp σ a f β
  conv_lhs => rw [← OreExtension.sum_monomial_eq f]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, skewEvalOp_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [skewOpHom, OreExtension.lift_apply, OreExtension.eval₂_monomial]
  simp [mul_apply_eq_comp, mul_assoc]

@[simp] theorem skewEvalOp_zero_poly (a β : E) : skewEvalOp σ a 0 β = 0 := by
  rw [← skewEvalOpLinear_apply, skewEvalOpLinear, map_zero, LinearMap.zero_apply]

@[simp] theorem skewEvalOp_eval_zero (a : E) (f : SkewPoly E σ) : skewEvalOp σ a f 0 = 0 := by
  rw [← skewEvalOpLinear_apply, map_zero]

/-- Additivity of generalized operator evaluation in the skew polynomial argument. -/
theorem skewEvalOp_add (a : E) (f g : SkewPoly E σ) (β : E) :
    skewEvalOp σ a (f + g) β = skewEvalOp σ a f β + skewEvalOp σ a g β := by
  rw [← skewEvalOpLinear_apply, ← skewEvalOpLinear_apply, ← skewEvalOpLinear_apply]
  change (skewOpHom σ a (f + g)) β = (skewOpHom σ a f) β + (skewOpHom σ a g) β
  rw [map_add, LinearMap.add_apply]

@[simp] theorem skewEvalOp_C (a c β : E) : skewEvalOp σ a (OreExtension.C c) β = c * β := by
  rw [← skewEvalOpLinear_apply, skewEvalOpLinear, skewOpHom, OreExtension.lift_C]; simp

@[simp] theorem skewEvalOp_X (a β : E) : skewEvalOp σ a OreExtension.X β = σ β * a := by
  rw [← skewEvalOpLinear_apply, skewEvalOpLinear, skewOpHom, OreExtension.lift_X]; rfl

/-- Operator product composition rule (Leroy 1995): $(f \cdot g)(\beta)_a = f(g(\beta)_a)_a$. -/
theorem skewEvalOp_mul (a : E) (f g : SkewPoly E σ) (β : E) :
    skewEvalOp σ a (f * g) β = skewEvalOp σ a f (skewEvalOp σ a g β) := by
  rw [← skewEvalOpLinear_apply, ← skewEvalOpLinear_apply, ← skewEvalOpLinear_apply]
  change (skewOpHom σ a (f * g)) β = (skewOpHom σ a f) ((skewOpHom σ a g) β)
  rw [map_mul, mul_apply_eq_comp]

/-- Explicit finite-sum formula for $f(\beta)_a$ when $f \in E[x; \sigma]_{< k}$. -/
theorem skewEvalOp_eq_sum_range {k : ℕ} {f : SkewPoly E σ}
    (hf : f ∈ skewPolyLtSubmodule E σ k) (a β : E) :
    skewEvalOp σ a f β = ∑ i ∈ Finset.range k, f.coeff i * (σ^[i]) β * truncNorm σ i a := by
  have hsub : f.toFinsupp.support ⊆ Finset.range k := fun i hi ↦ Finset.mem_range.mpr <|
    by_contra fun hge ↦ Finsupp.mem_support_iff.mp hi <| by
      rw [← OreExtension.coeff_def]; exact (mem_skewPolyLtSubmodule_iff σ).mp hf i (by omega)
  rw [skewEvalOp_def, ← Finset.sum_subset hsub]
  intro i _ hi
  have h0 : f.coeff i = 0 := by
    rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
  rw [h0, zero_mul, zero_mul]

@[simp, grind =] theorem mem_skewRootSpace_iff {f : SkewPoly E σ} {β : E} :
    β ∈ skewRootSpace σ f ↔ skewEvalOp σ 1 f β = 0 := by simp [skewRootSpace]

end SkewPolynomials

/-! ### 3. Right division by linear skew polynomials and multi-point root bound -/

section SkewRootBound

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem coeff_mul_X_sub_C {σ : E ≃ₐ[F] E} (q : SkewPoly E σ) (b : E) (j : ℕ) :
    (q * (OreExtension.X - OreExtension.C b)).coeff j =
      (if 0 < j then q.coeff (j - 1) else 0) - q.coeff j * (σ^[j]) b := by
  have hmon (n : ℕ) (c : E) : (OreExtension.monomial (σ := σ.toAlgHom) (δ := 0) n c *
      (OreExtension.X - OreExtension.C b)).coeff j =
      (if n + 1 = j then c else 0) - (if n = j then c * (σ^[j]) b else 0) := by
    have hpow (m : ℕ) : (OreExtension.X (σ := σ.toAlgHom) (δ := 0)) ^ m * OreExtension.C b =
        OreExtension.C ((σ^[m]) b) * OreExtension.X ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, OreExtension.X_mul_C]
        simp [Function.iterate_succ_apply', mul_assoc]
    have h1 : OreExtension.monomial (σ := σ.toAlgHom) (δ := 0) n c * OreExtension.X =
        OreExtension.monomial (n + 1) c := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
        OreExtension.C_mul_X_pow_eq_monomial]
    have h2 : OreExtension.monomial (σ := σ.toAlgHom) (δ := 0) n c * OreExtension.C b =
        OreExtension.monomial n (c * (σ^[n]) b) := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, hpow n, ← mul_assoc,
        ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial]
    rw [mul_sub, h1, h2, OreExtension.coeff_sub, OreExtension.coeff_monomial,
      OreExtension.coeff_monomial]
    by_cases hnj : n = j <;> simp [hnj]
  conv_lhs => rw [← OreExtension.sum_monomial_eq q]
  rw [Finset.sum_mul, OreExtension.finsetSum_coeff]; simp_rw [hmon]; rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hj : 0 < j
    · rw [ite_eq_left hj]
      by_cases hmem : j - 1 ∈ q.toFinsupp.support
      · rw [Finset.sum_eq_single (j - 1) (fun n _ hne ↦ ite_eq_right (by omega))
          (fun h ↦ absurd hmem h), ite_eq_left (by omega)]
      · rw [Finset.sum_eq_zero]
        · rw [OreExtension.coeff_def]; exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro n hn; exact ite_eq_right fun heq : n + 1 = j ↦
            hmem ((show n = j - 1 by omega) ▸ hn)
    · rw [ite_eq_right hj]; exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right (by omega)
  · by_cases hmem : j ∈ q.toFinsupp.support
    · rw [Finset.sum_eq_single j (fun n _ hnj ↦ by simp [hnj]) (fun h ↦ absurd hmem h)]; simp
    · rw [Finset.sum_eq_zero]
      · have h0 : q.coeff j = 0 := by
          rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hmem
        rw [h0, zero_mul]
      · intro n hn; exact ite_eq_right fun hnj : n = j ↦ hmem (hnj ▸ hn)

private theorem exists_right_div_X_sub_C {σ : E ≃ₐ[F] E} :
    ∀ (d : ℕ) {f : SkewPoly E σ}, f ∈ skewPolyLtSubmodule E σ (d + 1) → ∀ b : E,
      ∃ (q : SkewPoly E σ) (r : E), q ∈ skewPolyLtSubmodule E σ d ∧
        f = q * (OreExtension.X - OreExtension.C b) + OreExtension.C r := by
  intro d; induction d with
  | zero =>
    intro f hf b
    refine ⟨0, f.coeff 0, (mem_skewPolyLtSubmodule_iff σ).mpr fun _ _ ↦ OreExtension.coeff_zero _,
      by ext j; rw [zero_mul, zero_add, OreExtension.coeff_C]; by_cases hj : j = 0
         · subst hj; simp
         · rw [ite_eq_right hj, (mem_skewPolyLtSubmodule_iff σ).mp hf j (by omega)]⟩
  | succ d ih =>
    intro f hf b
    let c := f.coeff (d + 1)
    let f' : SkewPoly E σ := f - OreExtension.monomial d c * (OreExtension.X - OreExtension.C b)
    have hf' : f' ∈ skewPolyLtSubmodule E σ (d + 1) :=
      (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦ by
        dsimp only [f']
        rw [OreExtension.coeff_sub, coeff_mul_X_sub_C, OreExtension.coeff_monomial,
          OreExtension.coeff_monomial]
        by_cases hjd : j = d + 1
        · subst hjd; simp [c]
        · rw [(mem_skewPolyLtSubmodule_iff σ).mp hf j (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    obtain ⟨q₀, r, hq₀, hfeq⟩ := ih hf' b
    refine ⟨q₀ + OreExtension.monomial d c, r, (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦ by
      rw [OreExtension.coeff_add, (mem_skewPolyLtSubmodule_iff σ).mp hq₀ j (by omega),
        OreExtension.coeff_monomial, ite_eq_right (by omega), add_zero],
      calc f = f' + OreExtension.monomial d c * (OreExtension.X - OreExtension.C b) := by
              dsimp only [f']; abel
        _ = (q₀ + OreExtension.monomial d c) * (OreExtension.X - OreExtension.C b) +
              OreExtension.C r := by rw [hfeq, add_mul]; abel⟩

private theorem finrank_ker_skewShift_sub_le_one [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {a y₀ : E} (ha : a ≠ 0) (hy₀ : y₀ ≠ 0) :
    Module.finrank F (LinearMap.ker
      (skewEvalOpLinear σ a (OreExtension.X - OreExtension.C (σ y₀ * a * y₀⁻¹)))) ≤ 1 := by
  set b := σ y₀ * a * y₀⁻¹
  have hle : LinearMap.ker (skewEvalOpLinear σ a (OreExtension.X - OreExtension.C b)) ≤
      Submodule.span F {y₀} := fun y hy ↦ by
    have h0 : skewEvalOp σ a (OreExtension.X - OreExtension.C b) y = 0 := by
      simpa using LinearMap.mem_ker.mp hy
    rw [show (OreExtension.X - OreExtension.C b : SkewPoly E σ) =
        OreExtension.X + OreExtension.C (-b) by ext j; simp [sub_eq_add_neg],
      skewEvalOp_add, skewEvalOp_X, skewEvalOp_C] at h0
    have hy_eq : σ y * a = b * y := by linear_combination h0
    have hfix_σ : σ (y * y₀⁻¹) = y * y₀⁻¹ := by
      have h1 : σ y * a * y₀ = σ y₀ * a * y := by
        calc σ y * a * y₀ = (b * y) * y₀ := by rw [hy_eq]
          _ = (σ y₀ * a * y₀⁻¹) * y₀ * y := by dsimp only [b]; ring
          _ = σ y₀ * a * y := by rw [mul_assoc (σ y₀ * a), inv_mul_cancel₀ hy₀, mul_one]
      have h2 : σ y * y₀ = σ y₀ * y := mul_right_cancel₀ ha (by linear_combination h1)
      have hσy₀ : σ y₀ ≠ 0 := σ.injective.ne_iff' (map_zero σ) |>.mpr hy₀
      rw [map_mul, map_inv₀]; apply mul_right_cancel₀ hy₀
      rw [mul_assoc y, inv_mul_cancel₀ hy₀, mul_one]; apply mul_right_cancel₀ hσy₀
      calc σ y * (σ y₀)⁻¹ * y₀ * σ y₀ = σ y * ((σ y₀)⁻¹ * σ y₀) * y₀ := by ring
        _ = y * σ y₀ := by rw [inv_mul_cancel₀ hσy₀, mul_one, h2, mul_comm]
    have hpow (n : ℕ) : (σ ^ n) (y * y₀⁻¹) = y * y₀⁻¹ := by
      induction n with
      | zero => rfl
      | succ n ihn => rw [pow_succ', AlgEquiv.mul_apply, ihn, hfix_σ]
    have hfix_all (g : Gal(E/F)) : g (y * y₀⁻¹) = y * y₀⁻¹ := by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen g)
      cases m with
      | ofNat n => exact hpow n
      | negSucc n =>
        calc (σ ^ Int.negSucc n) (y * y₀⁻¹)
            = (σ ^ (n + 1))⁻¹ ((σ ^ (n + 1)) (y * y₀⁻¹)) := by rw [zpow_negSucc, hpow (n + 1)]
          _ = y * y₀⁻¹ := (σ ^ (n + 1)).symm_apply_apply (y * y₀⁻¹)
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (y * y₀⁻¹)).mpr hfix_all
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ hy₀, mul_one]⟩
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card {y₀} |>.trans (by simp))

private theorem ker_skewShift_sub_eq_bot_of_norm_ne [FiniteDimensional F E]
    {σ : E ≃ₐ[F] E} {a₁ a₂ y₀ : E} (hy₀ : y₀ ≠ 0)
    (hnorm : Algebra.norm F a₁ ≠ Algebra.norm F a₂) :
    LinearMap.ker (skewEvalOpLinear σ a₂
      (OreExtension.X - OreExtension.C (σ y₀ * a₁ * y₀⁻¹))) = ⊥ := by
  set b := σ y₀ * a₁ * y₀⁻¹
  rw [Submodule.eq_bot_iff]; intro y hy; by_contra hy_ne
  have h0 : skewEvalOp σ a₂ (OreExtension.X - OreExtension.C b) y = 0 := by
    simpa using LinearMap.mem_ker.mp hy
  rw [show (OreExtension.X - OreExtension.C b : SkewPoly E σ) =
      OreExtension.X + OreExtension.C (-b) by ext j; simp [sub_eq_add_neg],
    skewEvalOp_add, skewEvalOp_X, skewEvalOp_C] at h0
  have hy_eq : σ y * a₂ = b * y := by linear_combination h0
  have hb_eq : b * y₀ = σ y₀ * a₁ := by dsimp only [b]; rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one]
  have hnb1 : Algebra.norm F b = Algebra.norm F a₁ := by
    have h : Algebra.norm F b * Algebra.norm F y₀ = Algebra.norm F (σ y₀) * Algebra.norm F a₁ := by
      rw [← map_mul, ← map_mul, hb_eq]
    rw [Algebra.norm_eq_of_algEquiv σ y₀] at h
    exact mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hy₀) (by linear_combination h)
  have hnb2 : Algebra.norm F a₂ = Algebra.norm F b := by
    have h : Algebra.norm F (σ y) * Algebra.norm F a₂ = Algebra.norm F b * Algebra.norm F y := by
      rw [← map_mul, ← map_mul, hy_eq]
    rw [Algebra.norm_eq_of_algEquiv σ y] at h
    exact mul_left_cancel₀ (Algebra.norm_ne_zero_iff.mpr hy_ne) (by linear_combination h)
  exact hnorm (hnb1.symm.trans hnb2.symm)

private theorem finrank_ker_comp_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A B : V →ₗ[F] V) :
    Module.finrank F (LinearMap.ker (A.comp B)) ≤
      Module.finrank F (LinearMap.ker A) + Module.finrank F (LinearMap.ker B) := by
  let res : LinearMap.ker (A.comp B) →ₗ[F] LinearMap.ker A :=
    { toFun := fun x ↦ ⟨B x.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add B x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul B c x.1) }
  have hker : LinearMap.ker res ≤ (LinearMap.ker B).comap (LinearMap.ker (A.comp B)).subtype :=
    fun x hx ↦ LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  let f : (LinearMap.ker B).comap (LinearMap.ker (A.comp B)).subtype →ₗ[F] LinearMap.ker B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomap_le := LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker B → V) h))
  have hrn := res.finrank_range_add_finrank_ker
  have hran : Module.finrank F (LinearMap.range res) ≤ Module.finrank F (LinearMap.ker A) :=
    Submodule.finrank_le _
  have hk_le := (Submodule.finrank_mono hker).trans hcomap_le
  omega

/-- **Lam–Leroy / Martínez-Peñas multi-point skew-polynomial root bound**: for a finite Galois
extension $E/F$ with cyclic Galois group generated by $\sigma$, if $a_1, \dots, a_t \in E^\times$
have pairwise distinct norms over $F$, then every nonzero $f \in E[x; \sigma]_{< d + 1}$ satisfies
$\sum_{i=1}^t \dim_F \ker(f(\cdot)_{a_i}) \le d$. -/
theorem sum_finrank_skewEvalOp_ker_le [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {t : ℕ} {a : Fin t → E} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Pairwise fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j)) :
    ∀ (d : ℕ) {f : SkewPoly E σ}, f ∈ skewPolyLtSubmodule E σ (d + 1) → f ≠ 0 →
      ∑ i : Fin t, Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i) f)) ≤ d := by
  intro d; induction d with
  | zero =>
    intro f hf hf0
    have hf_eq : f = OreExtension.C (f.coeff 0) := by
      simpa using (sum_range_monomial_eq_of_mem_skewPolyLt σ hf).symm
    have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [hf_eq, h0, map_zero])
    suffices ∀ i : Fin t, LinearMap.ker (skewEvalOpLinear σ (a i) f) = ⊥ by simp [this]
    intro i; rw [Submodule.eq_bot_iff]; intro y hy
    have h0 : skewEvalOp σ (a i) f y = 0 := by simpa using LinearMap.mem_ker.mp hy
    rw [hf_eq, skewEvalOp_C] at h0; exact (mul_eq_zero.mp h0).resolve_left hc0
  | succ d ih =>
    intro f hf hf0
    by_cases hall : ∀ i : Fin t, LinearMap.ker (skewEvalOpLinear σ (a i) f) = ⊥
    · rw [Finset.sum_eq_zero (fun i _ ↦ by rw [hall i, finrank_bot])]; exact Nat.zero_le _
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi₀
      set b := σ y₀ * a i₀ * y₀⁻¹
      obtain ⟨q, r, hq_deg, hdiv⟩ := exists_right_div_X_sub_C (d + 1) hf b
      have hb_root : skewEvalOp σ (a i₀) (OreExtension.X - OreExtension.C b) y₀ = 0 := by
        rw [show (OreExtension.X - OreExtension.C b : SkewPoly E σ) =
            OreExtension.X + OreExtension.C (-b) by ext j; simp [sub_eq_add_neg],
          skewEvalOp_add, skewEvalOp_X, skewEvalOp_C]
        dsimp only [b]
        rw [neg_mul, mul_assoc (σ y₀ * a i₀), inv_mul_cancel₀ hy₀_ne, mul_one, add_neg_cancel]
      have hr0 : r = 0 := by
        have hfy₀ : skewEvalOp σ (a i₀) f y₀ = 0 := by simpa using LinearMap.mem_ker.mp hy₀_mem
        rw [hdiv, skewEvalOp_add, skewEvalOp_mul, hb_root, skewEvalOp_eval_zero, zero_add,
          skewEvalOp_C] at hfy₀
        exact (mul_eq_zero.mp hfy₀).resolve_right hy₀_ne
      have hfac : f = q * (OreExtension.X - OreExtension.C b) := by
        rw [hdiv, hr0, map_zero, add_zero]
      have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by rw [hfac, h0, zero_mul])
      have hcomp (i : Fin t) : skewEvalOpLinear σ (a i) f =
          (skewEvalOpLinear σ (a i) q).comp
            (skewEvalOpLinear σ (a i) (OreExtension.X - OreExtension.C b)) := by
        ext y; simp [hfac, skewEvalOp_mul]
      have hterm_i₀ : Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i₀) f)) ≤
          Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i₀) q)) + 1 := by
        rw [hcomp i₀]; exact (finrank_ker_comp_le _ _).trans
          (Nat.add_le_add_left (finrank_ker_skewShift_sub_le_one hgen (ha_ne i₀) hy₀_ne) _)
      have hterm_ne (i : Fin t) (hi : i ≠ i₀) :
          Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i) f)) ≤
            Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i) q)) := by
        rw [hcomp i]
        have hbot := ker_skewShift_sub_eq_bot_of_norm_ne (σ := σ) hy₀_ne (ha_norm hi.symm)
        have h := finrank_ker_comp_le (skewEvalOpLinear σ (a i) q)
          (skewEvalOpLinear σ (a i) (OreExtension.X - OreExtension.C b))
        rwa [hbot, finrank_bot, add_zero] at h
      have hsum_q := ih hq_deg hq0
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_q
      have herase := Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i hi ↦
        hterm_ne i (Finset.ne_of_mem_erase hi)
      omega

/-- Single-point root-space dimension bound: $\dim_F \ker(f) \le \deg(f)$ for $f \ne 0$. -/
theorem finrank_skewRootSpace_le [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {f : SkewPoly E σ} (hf0 : f ≠ 0) :
    Module.finrank F (skewRootSpace σ f) ≤ skewDegree f := by
  have hdeg : f ∈ skewPolyLtSubmodule E σ (skewDegree f + 1) :=
    (mem_skewPolyLtSubmodule_iff σ).mpr fun i hi ↦ coeff_eq_zero_of_skewDegree_lt σ (by omega)
  have h1 := sum_finrank_skewEvalOp_ker_le hgen (a := fun _ : Fin 1 ↦ (1 : E))
    (fun _ ↦ one_ne_zero) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (skewDegree f) hdeg hf0
  rwa [Fin.sum_univ_one] at h1

end SkewRootBound

/-! ### 4. Multi-point evaluation, evaluation pairs, and LRS generator/weight API -/

section LinearizedRSDefs

/-- Scalar multiplication in `SkewPoly E σ` equals left multiplication by `OreExtension.C c`. -/
theorem smul_eq_C_mul {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (c : E) (f : SkewPoly E σ) : c • f = OreExtension.C c * f := by
  ext m; rw [OreExtension.coeff_smul, smul_eq_mul]
  conv_rhs => rw [← OreExtension.sum_monomial_eq f]
  rw [Finset.mul_sum, OreExtension.finsetSum_coeff]
  have hterm (r : ℕ) : (OreExtension.C c * OreExtension.monomial (σ := σ.toAlgHom) (δ := 0)
      r (f.coeff r)).coeff m = if r = m then c * f.coeff r else 0 := by
    rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, ← OreExtension.C_mul,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp_rw [hterm]
  by_cases hm : m ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single m (fun r _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hm h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero]
    · have h0 : f.coeff m = 0 := by
        rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hm
      rw [h0, mul_zero]
    · intro r hr; exact ite_eq_right fun heq : r = m ↦ hm (heq ▸ hr)

/-- Multi-point operator evaluation $\mathrm{ev}_{a, \beta} : E[x; \sigma] \to_E
\mathrm{VecSumRank}\,E\,(\lambda\_, n)$ sending $f \mapsto (f(\beta_j)_{a_i})_{i, j}$. -/
noncomputable def skewMultiEval {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    SkewPoly E σ →ₗ[E] VecSumRank E (fun _ : Fin t ↦ n) where
  toFun f i j := skewEvalOp σ (a i) f (β j)
  map_add' f g := funext fun i ↦ funext fun j ↦ skewEvalOp_add σ (a i) f g (β j)
  map_smul' c f := funext fun i ↦ funext fun j ↦ by simp [smul_eq_C_mul, skewEvalOp_mul]

/-- Literal wording of the evaluation-pair definition (Section 4, line 703), omitting
$a_i \ne 0$. Used in `Errata.lean` to exhibit finite-field counterexamples when $a_i = 0$. -/
def IsRawEvaluationPair (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t n : ℕ} (a : Fin t → E) (β : Fin n → E) : Prop :=
  Pairwise (fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j)) ∧ LinearIndependent F β

/-- Repaired evaluation pair $(a, \beta) \in (E^\times)^t \times E^n$: each $a_i$ is nonzero, the
components of $a$ have pairwise distinct norms over $F$, and $\beta$ is $F$-linearly independent. -/
def IsEvaluationPair (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t n : ℕ} (a : Fin t → E) (β : Fin n → E) : Prop :=
  (∀ i, a i ≠ 0) ∧
  Pairwise (fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j)) ∧ LinearIndependent F β

/-- The **linearized Reed-Solomon code** $\mathcal{C}_{k, a, \beta} =
\{\mathrm{ev}_{a, \beta}(f) \mid f \in E[x; \sigma]_{< k}\}$. -/
noncomputable def linearizedRSCode {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    Submodule E (VecSumRank E (fun _ : Fin t ↦ n)) :=
  (skewPolyLtSubmodule E σ k).map (skewMultiEval σ a β)

/-- Explicit block generator matrix $G_i(r, j) = \sigma^r(\beta_j) \mathrm{N}_r(a_i)$ of
$\mathcal{C}_{k, a, \beta}$. -/
def lrsGenMatrix {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    (i : Fin t) → Matrix (Fin k) (Fin n) E :=
  fun i ↦ Matrix.of fun r j ↦ (σ^[r.1]) (β j) * truncNorm σ r.1 (a i)

/-- The $F$-linear Moore/operator curve map $y \mapsto (\sigma^r(y) \mathrm{N}_r(a))_{r < k}$. -/
def lrsCurveMap {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) (a : E) : E →ₗ[F] (Fin k → E) :=
  LinearMap.pi fun r : Fin k ↦ (skewShiftEnd σ a) ^ r.1

/-- The $i$-th subspace $\mathcal{U}_i = \{(y, \sigma(y)\mathrm{N}_1(a), \dots,
\sigma^{k-1}(y)\mathrm{N}_{k-1}(a)) \mid y \in \mathcal{S}\} \le_F E^k$. -/
def lrsBlockSubspace {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) (S : Submodule F E) (a : E) : Submodule F (Fin k → E) :=
  S.map (lrsCurveMap σ k a)

/-- Skew polynomial $\sum_{r < k} v_r x^r$ formed from a coefficient vector $v \in E^k$. -/
noncomputable def polyOfVec {F E : Type*} [CommSemiring F] [Semiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) {k : ℕ} (v : Fin k → E) : SkewPoly E σ :=
  ∑ r : Fin k, OreExtension.monomial r.1 (v r)

end LinearizedRSDefs

section LRSGenAPI

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

@[simp] theorem skewMultiEval_apply (σ : E ≃ₐ[F] E) {t n : ℕ} (a : Fin t → E) (β : Fin n → E)
    (f : SkewPoly E σ) (i : Fin t) (j : Fin n) :
    skewMultiEval σ a β f i j = skewEvalOp σ (a i) f (β j) := rfl

@[simp] theorem lrsGenMatrix_apply (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E)
    (i : Fin t) (r : Fin k) (j : Fin n) :
    lrsGenMatrix σ k a β i r j = (σ^[r.1]) (β j) * truncNorm σ r.1 (a i) := rfl

@[simp] theorem lrsCurveMap_apply (σ : E ≃ₐ[F] E) (k : ℕ) (a y : E) (r : Fin k) :
    lrsCurveMap σ k a y r = (σ^[r.1]) y * truncNorm σ r.1 a := by simp [lrsCurveMap]

theorem lrsBlockSubspace_def (σ : E ≃ₐ[F] E) (k : ℕ) (S : Submodule F E) (a : E) :
    lrsBlockSubspace σ k S a = S.map (lrsCurveMap σ k a) := rfl

theorem linearizedRSCode_def (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    linearizedRSCode σ k a β = (skewPolyLtSubmodule E σ k).map (skewMultiEval σ a β) := rfl

theorem polyOfVec_def (σ : E ≃ₐ[F] E) {k : ℕ} (v : Fin k → E) :
    polyOfVec σ v = ∑ r : Fin k, OreExtension.monomial r.1 (v r) := rfl

theorem isEvaluationPair_def {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    IsEvaluationPair F a β ↔ (∀ i, a i ≠ 0) ∧
      Pairwise (fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j)) ∧ LinearIndependent F β :=
  Iff.rfl

theorem isRawEvaluationPair_def {t n : ℕ} (a : Fin t → E) (β : Fin n → E) :
    IsRawEvaluationPair F a β ↔
      Pairwise (fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j)) ∧ LinearIndependent F β :=
  Iff.rfl

theorem IsEvaluationPair.isRawEvaluationPair {t n : ℕ} {a : Fin t → E} {β : Fin n → E}
    (h : IsEvaluationPair F a β) : IsRawEvaluationPair F a β := ⟨h.2.1, h.2.2⟩

theorem polyOfVec_mem_skewPolyLt (σ : E ≃ₐ[F] E) {k : ℕ} (v : Fin k → E) :
    polyOfVec σ v ∈ skewPolyLtSubmodule E σ k := (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦ by
  rw [polyOfVec_def, OreExtension.finsetSum_coeff]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [OreExtension.coeff_monomial, ite_eq_right (by omega)]

@[simp] theorem polyOfVec_coeff (σ : E ≃ₐ[F] E) {k : ℕ} (v : Fin k → E) (r : Fin k) :
    (polyOfVec σ v).coeff r.1 = v r := by
  rw [polyOfVec_def, OreExtension.finsetSum_coeff, Finset.sum_eq_single r
    (fun r' _ hne ↦ by rw [OreExtension.coeff_monomial, ite_eq_right (Fin.val_ne_of_ne hne)])
    (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp

/-- `blockMatrix (lrsGenMatrix ...)` is a generator matrix of `flatCode (linearizedRSCode ...)`. -/
theorem linearizedRSCode_isGeneratorMatrix (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ}
    (a : Fin t → E) (β : Fin n → E) :
    (flatCode (linearizedRSCode σ k a β)).IsGeneratorMatrix
      (blockMatrix (lrsGenMatrix σ k a β)) := by
  have hmul (v : Fin k → E) (i : Fin t) (j : Fin n) :
      (v ᵥ* blockMatrix (lrsGenMatrix σ k a β)) ⟨i, j⟩ =
        skewEvalOp σ (a i) (polyOfVec σ v) (β j) := by
    rw [skewEvalOp_eq_sum_range σ (polyOfVec_mem_skewPolyLt σ v), ← Fin.sum_univ_eq_sum_range _ k]
    simp only [vecMul, dotProduct, blockMatrix_apply, lrsGenMatrix_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [polyOfVec_coeff, mul_assoc]
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext y
  rw [mem_flatCode_iff, Matrix.mem_generatedBy_iff]
  change (∃ v : Fin k → E, v ᵥ* blockMatrix (lrsGenMatrix σ k a β) = y) ↔
    vecFlatEquiv.symm y ∈ (skewPolyLtSubmodule E σ k).map (skewMultiEval σ a β)
  rw [Submodule.mem_map]; refine ⟨fun ⟨v, hv⟩ ↦ ⟨polyOfVec σ v, polyOfVec_mem_skewPolyLt σ v,
    funext fun i ↦ funext fun j ↦ hv ▸ (hmul v i j).symm⟩, fun ⟨f, hf, hfy⟩ ↦
    ⟨fun r : Fin k ↦ f.coeff r.1, funext fun ⟨i, j⟩ ↦ ?_⟩⟩
  have hf_eq : polyOfVec σ (fun r : Fin k ↦ f.coeff r.1) = f := by
    dsimp only [polyOfVec]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ OreExtension.monomial r (f.coeff r)) k]
    exact sum_range_monomial_eq_of_mem_skewPolyLt σ hf
  rw [hmul, hf_eq]; exact congrFun (congrFun hfy i) j

/-- Columns of `lrsGenMatrix` are $F$-linearly independent when $1 \le k$ and $\beta$ is
$F$-linearly independent. -/
theorem lrsGenMatrix_col_linearIndependent (σ : E ≃ₐ[F] E) {k t n : ℕ} (hk1 : 1 ≤ k)
    (a : Fin t → E) {β : Fin n → E} (hβ : LinearIndependent F β) (i : Fin t) :
    LinearIndependent F (lrsGenMatrix σ k a β i).col := by
  rw [show (lrsGenMatrix σ k a β i).col = (lrsCurveMap σ k (a i) : E → Fin k → E) ∘ β by
    ext j r; simp]
  exact (LinearMap.linearIndependent_iff (lrsCurveMap σ k (a i))
    (LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦ by simpa using congrFun hxy ⟨0, hk1⟩)).mpr hβ

/-- Linearized Reed-Solomon codes with $1 \le k$ and linearly independent $\beta$ are sum-rank
nondegenerate over $F$. -/
theorem linearizedRSCode_isVecSumRankNondegenerate (σ : E ≃ₐ[F] E) {k t n : ℕ} (hk1 : 1 ≤ k)
    (a : Fin t → E) {β : Fin n → E} (hβ : LinearIndependent F β) :
    IsVecSumRankNondegenerate F (linearizedRSCode σ k a β) :=
  isVecSumRankNondegenerate_of_generatorMatrix_col_linearIndependent (lrsGenMatrix σ k a β)
    (linearizedRSCode_isGeneratorMatrix σ k a β) (lrsGenMatrix_col_linearIndependent σ hk1 a hβ)

/-- Each block column space of `lrsGenMatrix` equals `lrsBlockSubspace`. -/
theorem systemOfGeneratorMatrix_lrsGenMatrix_eq (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ}
    (a : Fin t → E) (β : Fin n → E) : systemOfGeneratorMatrix F (lrsGenMatrix σ k a β) =
      fun i : Fin t ↦ lrsBlockSubspace σ k (Submodule.span F (Set.range β)) (a i) := by
  ext i x
  rw [systemOfGeneratorMatrix_apply, genBlockSubspace_def, lrsBlockSubspace_def, Submodule.map_span,
    show (lrsGenMatrix σ k a β i).col = (lrsCurveMap σ k (a i) : E → Fin k → E) ∘ β by
      ext j r; simp, Set.range_comp]

/-- Rank-nullity on a single block of `skewMultiEval`. -/
theorem vecRank_evalBlock_add_finrank_inter_ker [FiniteDimensional F E] {σ : E ≃ₐ[F] E} {n : ℕ}
    {β : Fin n → E} (hβ : LinearIndependent F β) (a : E) (f : SkewPoly E σ) :
    vecRank F (fun j : Fin n ↦ skewEvalOp σ a f (β j)) + Module.finrank F
      ↥(Submodule.span F (Set.range β) ⊓ LinearMap.ker (skewEvalOpLinear σ a f)) = n := by
  let S := Submodule.span F (Set.range β)
  let res : S →ₗ[F] E := (skewEvalOpLinear σ a f).comp S.subtype
  have hran : LinearMap.range res =
      Submodule.span F (Set.range fun j : Fin n ↦ skewEvalOp σ a f (β j)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    congr 2; ext j; simp
  have hker_iso : LinearMap.ker res ≃ₗ[F] ↥(S ⊓ LinearMap.ker (skewEvalOpLinear σ a f)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := res.finrank_range_add_finrank_ker
  rwa [show Module.finrank F S = n by rw [finrank_span_eq_card hβ, Fintype.card_fin], hran,
    ← vecRank_def, hker_iso.finrank_eq] at hrn

/-- Lower bound on the sum-rank weight of a nonzero evaluation codeword ($1 \le k$). -/
theorem weight_skewMultiEval_ge [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk1 : 1 ≤ k) {a : Fin t → E} {β : Fin n → E}
    (hev : IsEvaluationPair F a β) {f : SkewPoly E σ}
    (hf : f ∈ skewPolyLtSubmodule E σ k) (hf0 : f ≠ 0) :
    t * n - (k - 1) ≤ vecSumRankWeight F (skewMultiEval σ a β f) := by
  obtain ⟨ha_ne, ha_norm, hβ⟩ := hev
  have hk_eq : k - 1 + 1 = k := by omega
  have hker_sum := sum_finrank_skewEvalOp_ker_le hgen ha_ne ha_norm (k - 1) (hk_eq.symm ▸ hf) hf0
  have hsum : vecSumRankWeight F (skewMultiEval σ a β f) +
      ∑ i : Fin t, Module.finrank F ↥(Submodule.span F (Set.range β) ⊓
        LinearMap.ker (skewEvalOpLinear σ (a i) f)) = t * n := by
    rw [vecSumRankWeight_def, ← Finset.sum_add_distrib]
    have hs : ∑ i : Fin t, (vecRank F (skewMultiEval σ a β f i) + Module.finrank F
        ↥(Submodule.span F (Set.range β) ⊓ LinearMap.ker (skewEvalOpLinear σ (a i) f))) =
        ∑ _i : Fin t, n := Finset.sum_congr rfl fun i _ ↦
      vecRank_evalBlock_add_finrank_inter_ker hβ (a i) f
    simpa using hs
  have hinter_le : ∑ i : Fin t, Module.finrank F ↥(Submodule.span F (Set.range β) ⊓
      LinearMap.ker (skewEvalOpLinear σ (a i) f)) ≤ k - 1 :=
    (Finset.sum_le_sum fun _ _ ↦ Submodule.finrank_mono inf_le_right).trans hker_sum
  omega

end LRSGenAPI
end Papers.arxiv_2112_04989
