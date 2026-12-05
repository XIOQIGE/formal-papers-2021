module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Section 3 Field Tower, Dual Trace Reconstruction, and Subspace Decomposition

Field-theoretic foundations of Section 3 (``) of `arXiv:2109.08302v1` (*Rack-Aware
MSR Codes with Multiple Erasure Tolerance* by Jiaojiao Wang, Dabin Zheng, and Shenghua Li):
1. Dual-basis trace reconstruction and tower trace expansion (Lemma 3.2, ``, Eq. (26):
   `sum_algebraMap_trace_mul_traceDual_eq`, `trace_algebraMap_mul`,
   `trace_eq_sum_algebraMap_trace_tower_traceDual`).
2. Section 3 field tower `Fq ⊂ F_i ⊂ F ⊂ K`, linear disjointness, automatic injectivity of
   evaluation points and `u`-th powers, and the canonical shift product basis `rsTowerShiftBasis`.
3. Subspace `S_i`, Minkowski sum decomposition, shifted basis (Lemma 3.1, ``), and
   direct tower corollaries without smuggled hypotheses.
4. Existence of the Section 3 finite-field tower in `GaloisField` (`exists_rsFieldTower`).
All results are proved under standard Lean axioms.

## Source correspondence
* `main.tex`: Section 3 (``, lines 411–446, 514–521).

## Formalization Notes
None.
-/

public section
open Polynomial IntermediateField
namespace Papers.arxiv_2109_08302

/-! ### 1. Dual-Basis Trace Reconstruction and Tower Trace (Lemma 3.2) -/
section DualTraceBasis
variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [Algebra.IsSeparable F K]
/-- Dual trace basis expansion: `∑ t : ι, (Algebra.trace F K (b t * β)) • b.traceDual t = β`. -/
theorem sum_trace_mul_traceDual_eq [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K) (β : K) :
    ∑ t : ι, (Algebra.trace F K (b t * β)) • b.traceDual t = β := by
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans (b.traceDual.sum_repr β)
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
/-- `algebraMap`/multiplication form of dual trace basis expansion. -/
theorem sum_algebraMap_trace_mul_traceDual_eq [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F K) (β : K) :
    ∑ t : ι, algebraMap F K (Algebra.trace F K (b t * β)) * b.traceDual t = β := by
  simpa only [Algebra.smul_def] using sum_trace_mul_traceDual_eq b β
/-- If `Algebra.trace F K (b t * β) = 0` for every element of an `F`-basis `b`, then `β = 0`. -/
theorem eq_zero_of_forall_trace_basis_mul_eq_zero (b : Module.Basis ι F K) {β : K}
    (h : ∀ t : ι, Algebra.trace F K (b t * β) = 0) : β = 0 := by
  classical
  have : Finite ι := Module.Finite.finite_basis b; cases nonempty_fintype ι
  rw [← sum_trace_mul_traceDual_eq b β]; exact Finset.sum_eq_zero fun t _ ↦ by rw [h t, zero_smul]
variable [Fintype ι] [DecidableEq ι]
/-- `F`-linear reconstruction map `(ι → F) →ₗ[F] K` via the dual trace basis `b.traceDual`. -/
noncomputable def traceBasisReconstruct (b : Module.Basis ι F K) : (ι → F) →ₗ[F] K where
  toFun y := ∑ t : ι, (y t) • b.traceDual t
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]
/-- Defining equation for `traceBasisReconstruct`. -/
theorem traceBasisReconstruct_def (b : Module.Basis ι F K) : traceBasisReconstruct b =
    { toFun := fun y ↦ ∑ t : ι, (y t) • b.traceDual t
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] } := by rfl
/-- Evaluation of `traceBasisReconstruct b` on a tuple `y : ι → F`. -/
@[simp, grind =] theorem traceBasisReconstruct_apply (b : Module.Basis ι F K) (y : ι → F) :
    traceBasisReconstruct b y = ∑ t : ι, (y t) • b.traceDual t := by rfl
/-- Applying `traceBasisReconstruct b` to `fun t ↦ Algebra.trace F K (b t * β)` recovers `β`. -/
theorem traceBasisReconstruct_spec (b : Module.Basis ι F K) (β : K) :
    traceBasisReconstruct b (fun t ↦ Algebra.trace F K (b t * β)) = β :=
  sum_trace_mul_traceDual_eq b β
end DualTraceBasis

section TowerTrace
variable {Fq Fi K τ : Type*} [Field Fq] [Field Fi] [Field K]
  [Algebra Fq Fi] [Algebra Fi K] [Algebra Fq K] [IsScalarTower Fq Fi K]
/-- `Fi`-linearity of `Algebra.trace Fi K` via `algebraMap Fi K`. -/
theorem trace_algebraMap_mul (y : Fi) (x : K) :
    Algebra.trace Fi K (algebraMap Fi K y * x) = y * Algebra.trace Fi K x := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
variable [FiniteDimensional Fq Fi] [FiniteDimensional Fi K]
private lemma trace_tower_algebraMap_mul (y : Fi) (x : K) :
    Algebra.trace Fq Fi (y * Algebra.trace Fi K x) =
      Algebra.trace Fq K (algebraMap Fi K y * x) := by
  rw [← trace_algebraMap_mul, Algebra.trace_trace]
variable [Algebra.IsSeparable Fq Fi] [Fintype τ] [DecidableEq τ]
/-- Tower trace expansion: for a tower `Fq → Fi → K` with `Fi / Fq` separable and an `Fq`-basis
`ε` of `Fi`, `Algebra.trace Fi K x` expands in `ε.traceDual` via traces over `Fq`. -/
theorem trace_eq_sum_trace_tower_traceDual (ε : Module.Basis τ Fq Fi) (x : K) :
    Algebra.trace Fi K x =
      ∑ t : τ, (Algebra.trace Fq K (algebraMap Fi K (ε t) * x)) • ε.traceDual t := by
  conv_lhs => rw [← sum_trace_mul_traceDual_eq ε (Algebra.trace Fi K x)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [trace_tower_algebraMap_mul]
/-- `algebraMap`/multiplication form of the tower trace expansion for `Algebra.trace Fi K x`. -/
theorem trace_eq_sum_algebraMap_trace_tower_traceDual (ε : Module.Basis τ Fq Fi) (x : K) :
    Algebra.trace Fi K x =
      ∑ t : τ, algebraMap Fq Fi (Algebra.trace Fq K (algebraMap Fi K (ε t) * x)) *
        ε.traceDual t := by
  simpa only [Algebra.smul_def] using trace_eq_sum_trace_tower_traceDual ε x
end TowerTrace

/-! ### 2. Section 3 Field Tower `Fq ⊂ F_i ⊂ F ⊂ K` -/
section PrimitivePowerHelpers
variable {Fi K : Type*} [Field Fi] [Field K] [Algebra Fi K]
private lemma pow_notMem_range_algebraMap_of_lt_natDegree_minpoly
    {x : K} {u : ℕ} (hu1 : 1 ≤ u) (hdeg : u < (minpoly Fi x).natDegree) :
    x ^ u ∉ Set.range (algebraMap Fi K) := by
  rintro ⟨c, hc⟩
  have hP_deg : (Polynomial.X ^ u - Polynomial.C c : Fi[X]).natDegree = u :=
    Polynomial.natDegree_X_pow_sub_C c
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd Fi x (by simp [hc]))
    (Polynomial.monic_X_pow_sub_C (n := u) c (by omega)).ne_zero
  omega
private lemma finrank_adjoin_pow_eq_prime_of_lt {x : K} (hx : IsIntegral Fi x) {p_i u : ℕ}
    (hp : Nat.Prime p_i) (hfin : Module.finrank Fi Fi⟮x⟯ = p_i) (hu1 : 1 ≤ u) (hup : u < p_i) :
    Fi⟮x ^ u⟯ = Fi⟮x⟯ ∧ Module.finrank Fi Fi⟮x ^ u⟯ = p_i ∧
      (minpoly Fi (x ^ u)).natDegree = p_i := by
  have hdeg_x : (minpoly Fi x).natDegree = p_i := by
    rw [← IntermediateField.adjoin.finrank hx, hfin]
  have hnot_mem := pow_notMem_range_algebraMap_of_lt_natDegree_minpoly hu1 (hdeg_x ▸ hup)
  have hle : Fi⟮x ^ u⟯ ≤ Fi⟮x⟯ := IntermediateField.adjoin_le_iff.mpr fun _ h ↦
    h ▸ pow_mem (IntermediateField.mem_adjoin_simple_self Fi x) u
  have : FiniteDimensional Fi Fi⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  let inc : Fi⟮x ^ u⟯ →ₐ[Fi] Fi⟮x⟯ := IntermediateField.inclusion hle
  let : Algebra Fi⟮x ^ u⟯ Fi⟮x⟯ := inc.toRingHom.toAlgebra
  have : IsScalarTower Fi Fi⟮x ^ u⟯ Fi⟮x⟯ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (inc.commutes a).symm
  have hmul : Module.finrank Fi Fi⟮x ^ u⟯ * Module.finrank Fi⟮x ^ u⟯ Fi⟮x⟯ = p_i := by
    rw [Module.finrank_mul_finrank Fi Fi⟮x ^ u⟯ Fi⟮x⟯, hfin]
  have hne1 : Module.finrank Fi Fi⟮x ^ u⟯ ≠ 1 := fun h1 ↦ hnot_mem <|
    IntermediateField.mem_bot.mp ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
      IntermediateField.mem_adjoin_simple_self Fi (x ^ u))
  have hfin_u : Module.finrank Fi Fi⟮x ^ u⟯ = p_i :=
    (hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_left hne1
  exact ⟨IntermediateField.eq_of_le_of_finrank_eq hle (hfin_u.trans hfin.symm), hfin_u, by
    rw [← IntermediateField.adjoin.finrank (hx.pow u), hfin_u]⟩
private lemma pow_mem_span_pow_fin_of_pow_mem {y : K} {p_i : ℕ} (hp_i : 1 ≤ p_i)
    (hpow : y ^ p_i ∈ Submodule.span Fi (Set.range fun c : Fin p_i ↦ y ^ (c : ℕ))) (m : ℕ) :
    y ^ m ∈ Submodule.span Fi (Set.range fun c : Fin p_i ↦ y ^ (c : ℕ)) := by
  let U : Submodule Fi K := Submodule.span Fi (Set.range fun c : Fin p_i ↦ y ^ (c : ℕ))
  have hmul : ∀ x ∈ U, x * y ∈ U := fun x hx ↦
    (show U ≤ U.comap (LinearMap.mulRight Fi y) from Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ by
      subst hc; rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, ← pow_succ]
      by_cases hlt : (c : ℕ) + 1 < p_i
      · exact Submodule.subset_span ⟨⟨(c : ℕ) + 1, hlt⟩, rfl⟩
      · rw [show (c : ℕ) + 1 = p_i by omega]; exact hpow) hx
  induction m with
  | zero => exact Submodule.subset_span ⟨⟨0, hp_i⟩, rfl⟩
  | succ m ih => rw [pow_succ]; exact hmul (y ^ m) ih
private lemma pow_mem_span_pow_fin_of_natDegree_minpoly_eq
    {y : K} (hy : IsIntegral Fi y) {p_i : ℕ} (hdeg : (minpoly Fi y).natDegree = p_i) :
    y ^ p_i ∈ Submodule.span Fi (Set.range fun c : Fin p_i ↦ y ^ (c : ℕ)) := by
  let P : Fi[X] := minpoly Fi y
  have haeval : Polynomial.aeval y P = 0 := minpoly.aeval Fi y
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hy).coeff_natDegree,
    one_smul, hdeg, ← Fin.sum_univ_eq_sum_range (fun c ↦ P.coeff c • y ^ c) p_i] at haeval
  rw [eq_neg_of_add_eq_zero_right haeval]
  exact neg_mem (Submodule.sum_mem _ fun c _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
private noncomputable def rsTowerProductBasis {F : Type*} [Field F] [Algebra Fi F] [Algebra F K]
    [IsScalarTower Fi F K] {s_bar p_i : ℕ} (pbF : PowerBasis Fi F) (pbK : PowerBasis F K)
    (hF : pbF.dim = p_i) (hK : pbK.dim = s_bar) : Module.Basis (Fin s_bar × Fin p_i) Fi K :=
  (pbF.basis.smulTower pbK.basis).reindex
    ((Equiv.prodComm (Fin pbF.dim) (Fin pbK.dim)).trans ((finCongr hK).prodCongr (finCongr hF)))
private lemma rsTowerProductBasis_apply {F : Type*} [Field F] [Algebra Fi F] [Algebra F K]
    [IsScalarTower Fi F K] {s_bar p_i : ℕ} (pbF : PowerBasis Fi F) (pbK : PowerBasis F K)
    (hF : pbF.dim = p_i) (hK : pbK.dim = s_bar) (p : Fin s_bar × Fin p_i) :
    rsTowerProductBasis pbF pbK hF hK p =
      pbK.gen ^ (p.1 : ℕ) * (algebraMap F K pbF.gen) ^ (p.2 : ℕ) := by
  simp [rsTowerProductBasis, Module.Basis.smulTower_apply, Algebra.smul_def, mul_comm]
end PrimitivePowerHelpers

section FieldTower
variable (Fq : Type*) {K : Type*} [Field Fq] [Field K] [Algebra Fq K] {n_bar : ℕ}
/-- Intermediate field `Fq(λ_j : j ∈ S) ≤ K` generated by a subset `S : Finset (Fin n_bar)`. -/
def rsSubfieldOfFinset (lam : Fin n_bar → K) (S : Finset (Fin n_bar)) : IntermediateField Fq K :=
  IntermediateField.adjoin Fq (lam '' (S : Set (Fin n_bar)))
/-- Defining equation for `rsSubfieldOfFinset`. -/
theorem rsSubfieldOfFinset_def (lam : Fin n_bar → K) (S : Finset (Fin n_bar)) :
    rsSubfieldOfFinset Fq lam S =
      IntermediateField.adjoin Fq (lam '' (S : Set (Fin n_bar))) := by rfl
/-- Composite intermediate field `F = Fq(λ_0, …, λ_{n_bar - 1}) ≤ K`. -/
def rsSubfieldF (lam : Fin n_bar → K) : IntermediateField Fq K :=
  IntermediateField.adjoin Fq (Set.range lam)
/-- Defining equation for `rsSubfieldF`. -/
theorem rsSubfieldF_def (lam : Fin n_bar → K) :
    rsSubfieldF Fq lam = IntermediateField.adjoin Fq (Set.range lam) := by rfl
/-- Rack-excluded intermediate field `F_i = Fq(λ_j : j ≠ i) ≤ K`. -/
def rsSubfieldFi (lam : Fin n_bar → K) (i : Fin n_bar) : IntermediateField Fq K :=
  IntermediateField.adjoin Fq (lam '' {j : Fin n_bar | j ≠ i})
/-- Defining equation for `rsSubfieldFi`. -/
theorem rsSubfieldFi_def (lam : Fin n_bar → K) (i : Fin n_bar) :
    rsSubfieldFi Fq lam i = IntermediateField.adjoin Fq (lam '' {j : Fin n_bar | j ≠ i}) := by rfl
/-- Inclusion `F_i ≤ F` of intermediate fields of `K / Fq`. -/
theorem rsSubfieldFi_le_rsSubfieldF (lam : Fin n_bar → K) (i : Fin n_bar) :
    rsSubfieldFi Fq lam i ≤ rsSubfieldF Fq lam :=
  IntermediateField.adjoin.mono Fq _ _ (Set.image_subset_range _ _)
/-- Canonical `F_i`-algebra structure on `F` induced by `F_i ≤ F`. -/
scoped instance instAlgebraRsSubfieldFiRsSubfieldF (lam : Fin n_bar → K) (i : Fin n_bar) :
    Algebra (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) :=
  (IntermediateField.inclusion (rsSubfieldFi_le_rsSubfieldF Fq lam i)).toRingHom.toAlgebra
/-- Scalar tower `Fq → F_i → F`. -/
scoped instance instIsScalarTowerFqRsSubfieldFiRsSubfieldF (lam : Fin n_bar → K) (i : Fin n_bar) :
    IsScalarTower Fq (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
/-- Scalar tower `F_i → F → K`. -/
scoped instance instIsScalarTowerRsSubfieldFiRsSubfieldFK (lam : Fin n_bar → K) (i : Fin n_bar) :
    IsScalarTower (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) K :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
/-- Coercion of `algebraMap (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam)` into `K`. -/
@[simp, grind =] theorem coe_algebraMap_rsSubfieldFi_rsSubfieldF (lam : Fin n_bar → K)
    (i : Fin n_bar) (x : rsSubfieldFi Fq lam i) :
    ((algebraMap (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) x : rsSubfieldF Fq lam) : K) =
      x := by rfl
/-- Every generator `lam i` belongs to `rsSubfieldF Fq lam`. -/
theorem mem_rsSubfieldF (lam : Fin n_bar → K) (i : Fin n_bar) : lam i ∈ rsSubfieldF Fq lam :=
  IntermediateField.subset_adjoin Fq _ ⟨i, rfl⟩
/-- For `j ≠ i`, the generator `lam j` belongs to `rsSubfieldFi Fq lam i`. -/
theorem mem_rsSubfieldFi_of_ne (lam : Fin n_bar → K) (i : Fin n_bar) {j : Fin n_bar} (hj : j ≠ i) :
    lam j ∈ rsSubfieldFi Fq lam i :=
  IntermediateField.subset_adjoin Fq _ ⟨j, hj, rfl⟩
/-- Element `lam j` viewed inside `rsSubfieldFi Fq lam i` for `j ≠ i`. -/
def rsSubfieldFiLam (lam : Fin n_bar → K) (i j : Fin n_bar) (hj : j ≠ i) :
    rsSubfieldFi Fq lam i := ⟨lam j, mem_rsSubfieldFi_of_ne Fq lam i hj⟩
/-- Coercion of `rsSubfieldFiLam` into `K`. -/
@[simp, grind =] theorem coe_rsSubfieldFiLam (lam : Fin n_bar → K) (i j : Fin n_bar) (hj : j ≠ i) :
    (rsSubfieldFiLam Fq lam i j hj : K) = lam j := by rfl
/-- `algebraMap (rsSubfieldFi Fq lam i) K` sends `rsSubfieldFiLam` to `lam j`. -/
theorem algebraMap_rsSubfieldFiLam (lam : Fin n_bar → K) (i j : Fin n_bar) (hj : j ≠ i) :
    algebraMap (rsSubfieldFi Fq lam i) K (rsSubfieldFiLam Fq lam i j hj) = lam j := by rfl
private lemma adjoin_lam_restrictScalars_eq_rsSubfieldF (lam : Fin n_bar → K) (i : Fin n_bar) :
    ((IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i}).restrictScalars Fq) =
      rsSubfieldF Fq lam := by
  rw [rsSubfieldFi_def, rsSubfieldF_def, IntermediateField.adjoin_adjoin_left]; congr 1; ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨by rintro (⟨j, _, rfl⟩ | rfl); exacts [⟨j, rfl⟩, ⟨i, rfl⟩], ?_⟩
  rintro ⟨j, rfl⟩; by_cases h : j = i; exacts [Or.inr (h ▸ rfl), Or.inl ⟨j, h, rfl⟩]
private lemma finrank_restrictScalars_eq {F L E : Type*} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E] (M : IntermediateField L E) :
    Module.finrank F (M.restrictScalars F) = Module.finrank F M :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma prod_dvd_of_pairwise_coprime {ι : Type*} {f : ι → ℕ} {m : ℕ}
    (S : Finset ι) (hcop : (S : Set ι).Pairwise (Function.onFun Nat.Coprime f))
    (hdvd : ∀ i ∈ S, f i ∣ m) : (∏ i ∈ S, f i) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (Nat.Coprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self a s)
      (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
private lemma finrank_rsSubfieldOfFinset_le [FiniteDimensional Fq K]
    {p : Fin n_bar → ℕ} {lam : Fin n_bar → K}
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (S : Finset (Fin n_bar)) : Module.finrank Fq (rsSubfieldOfFinset Fq lam S) ≤ ∏ i ∈ S, p i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [rsSubfieldOfFinset_def, Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | @insert a s ha ih =>
    let L := rsSubfieldOfFinset Fq lam s; let M := IntermediateField.adjoin L {lam a}
    have hM_eq : M.restrictScalars Fq = rsSubfieldOfFinset Fq lam (insert a s) :=
      (IntermediateField.adjoin_adjoin_left Fq (lam '' (s : Set (Fin n_bar))) {lam a}).trans
        (by rw [rsSubfieldOfFinset_def]; congr 1; ext x; simp)
    have hint_Fq : IsIntegral Fq (lam a) := Algebra.IsIntegral.isIntegral (lam a)
    have hdeg_le : Module.finrank L M ≤ p a := by
      calc Module.finrank L M = (minpoly L (lam a)).natDegree :=
            IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (lam a))
        _ ≤ ((minpoly Fq (lam a)).map (algebraMap Fq L)).natDegree :=
            Polynomial.natDegree_le_of_dvd (minpoly.dvd L (lam a) (by
              rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ..))
              ((minpoly.monic hint_Fq).map _).ne_zero
        _ = (minpoly Fq (lam a)).natDegree :=
            Polynomial.natDegree_map_eq_of_injective (algebraMap Fq L).injective _
        _ = p a := by rw [← IntermediateField.adjoin.finrank hint_Fq, hlam_deg a]
    rw [← hM_eq, finrank_restrictScalars_eq, ← Module.finrank_mul_finrank Fq L M,
      Finset.prod_insert ha, mul_comm (p a)]
    exact Nat.mul_le_mul ih hdeg_le
private lemma cancel_erase_prod {p : Fin n_bar → ℕ} (hp_prime : ∀ i, Nat.Prime (p i))
    {i : Fin n_bar} {d : ℕ} (hmul : (∏ j ∈ Finset.univ.erase i, p j) * d = ∏ j : Fin n_bar, p j) :
    d = p i :=
  Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hp_prime j).ne_zero))
    (hmul.trans (by rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]))
/-- Every prime-degree generator `lam i` is nonzero. -/
theorem rsLam_ne_zero {p : Fin n_bar → ℕ} {lam : Fin n_bar → K} (hp_prime : ∀ i, Nat.Prime (p i))
    (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
    (i : Fin n_bar) : lam i ≠ 0 := fun h0 ↦ by
  have h1 : Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = 1 := by
    rw [h0, IntermediateField.finrank_adjoin_simple_eq_one_iff]; exact zero_mem _
  have := hlam_deg i; have := (hp_prime i).two_le; omega

section TowerDegrees
variable [FiniteDimensional Fq K] {p : Fin n_bar → ℕ} {lam : Fin n_bar → K}
  (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
  (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
include hp_prime hp_inj hlam_deg
/-- **Linear Disjointness of Prime-Degree Subfields**: for pairwise-distinct primes `p i` with
`[Fq(lam i) : Fq] = p i`, the composite field `Fq(lam_j : j ∈ S)` has degree `∏ i ∈ S, p i`. -/
theorem finrank_rsSubfieldOfFinset (S : Finset (Fin n_bar)) :
    Module.finrank Fq (rsSubfieldOfFinset Fq lam S) = ∏ i ∈ S, p i := by
  have hdvd_each : ∀ i ∈ S, p i ∣ Module.finrank Fq (rsSubfieldOfFinset Fq lam S) := fun i hi ↦ by
    have hle : IntermediateField.adjoin Fq {lam i} ≤ rsSubfieldOfFinset Fq lam S :=
      IntermediateField.adjoin_le_iff.mpr fun _ h ↦ h ▸ IntermediateField.subset_adjoin Fq _
        ⟨i, hi, rfl⟩
    let inc := IntermediateField.inclusion hle
    let : Algebra (IntermediateField.adjoin Fq {lam i}) (rsSubfieldOfFinset Fq lam S) :=
      inc.toRingHom.toAlgebra
    have : IsScalarTower Fq (IntermediateField.adjoin Fq {lam i}) (rsSubfieldOfFinset Fq lam S) :=
      IsScalarTower.of_algebraMap_eq fun a ↦ (inc.commutes a).symm
    exact ⟨Module.finrank (IntermediateField.adjoin Fq {lam i}) (rsSubfieldOfFinset Fq lam S), by
      rw [← hlam_deg i, Module.finrank_mul_finrank]⟩
  exact le_antisymm (finrank_rsSubfieldOfFinset_le Fq hlam_deg S)
    (Nat.le_of_dvd Module.finrank_pos (prod_dvd_of_pairwise_coprime S
      (fun i _ j _ h ↦ (Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_inj.ne h))
      hdvd_each))
/-- Degree `[F : Fq] = ∏ i, p i`. -/
theorem finrank_rsSubfieldF : Module.finrank Fq (rsSubfieldF Fq lam) = ∏ i : Fin n_bar, p i := by
  have heq : rsSubfieldF Fq lam = rsSubfieldOfFinset Fq lam Finset.univ := by
    rw [rsSubfieldF_def, rsSubfieldOfFinset_def, Finset.coe_univ, Set.image_univ]
  rw [heq]; exact finrank_rsSubfieldOfFinset Fq hp_prime hp_inj hlam_deg _
/-- Degree `[F_i : Fq] = ∏ j ∈ Finset.univ.erase i, p j`. -/
theorem finrank_rsSubfieldFi (i : Fin n_bar) :
    Module.finrank Fq (rsSubfieldFi Fq lam i) = ∏ j ∈ Finset.univ.erase i, p j := by
  have heq : rsSubfieldFi Fq lam i = rsSubfieldOfFinset Fq lam (Finset.univ.erase i) := by
    rw [rsSubfieldFi_def, rsSubfieldOfFinset_def]; congr 1; ext x; simp
  rw [heq]; exact finrank_rsSubfieldOfFinset Fq hp_prime hp_inj hlam_deg _
/-- Relative degree `[F : F_i] = p i`. -/
theorem finrank_rsSubfieldF_over_Fi (i : Fin n_bar) :
    Module.finrank (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) = p i :=
  cancel_erase_prod hp_prime (by
    rw [← finrank_rsSubfieldFi Fq hp_prime hp_inj hlam_deg i,
      ← finrank_rsSubfieldF Fq hp_prime hp_inj hlam_deg, Module.finrank_mul_finrank])
/-- Degree `[K : F_i] = s_bar * p i` when `[K : F] = s_bar`. -/
theorem finrank_K_over_Fi {s_bar : ℕ} (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
    (i : Fin n_bar) : Module.finrank (rsSubfieldFi Fq lam i) K = s_bar * p i := by
  rw [← Module.finrank_mul_finrank (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) K,
    finrank_rsSubfieldF_over_Fi Fq hp_prime hp_inj hlam_deg i, hK_deg, mul_comm]
/-- Sub-packetization degree `[K : Fq] = s_bar * ∏ i, p i`. -/
theorem finrank_K_over_Fq {s_bar : ℕ} (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar) :
    Module.finrank Fq K = s_bar * ∏ i : Fin n_bar, p i := by
  rw [← Module.finrank_mul_finrank Fq (rsSubfieldF Fq lam) K,
    finrank_rsSubfieldF Fq hp_prime hp_inj hlam_deg, hK_deg, mul_comm]
/-- Degree `[F_i(lam i) : F_i] = p i`. -/
theorem finrank_adjoin_rsLam_over_Fi (i : Fin n_bar) :
    Module.finrank (rsSubfieldFi Fq lam i)
      (IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i}) = p i :=
  cancel_erase_prod hp_prime (by
    let M := IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i}
    rw [← finrank_rsSubfieldFi Fq hp_prime hp_inj hlam_deg i,
      Module.finrank_mul_finrank Fq (rsSubfieldFi Fq lam i) M, ← finrank_restrictScalars_eq M,
      adjoin_lam_restrictScalars_eq_rsSubfieldF Fq lam i,
      finrank_rsSubfieldF Fq hp_prime hp_inj hlam_deg])
/-- Each generator `lam i` does not lie in the excluded subfield `F_i`. -/
theorem rsLam_not_mem_Fi (i : Fin n_bar) : lam i ∉ rsSubfieldFi Fq lam i := fun hmem ↦ by
  have h1 : Module.finrank (rsSubfieldFi Fq lam i)
      (IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i}) = 1 :=
    IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr
      (IntermediateField.mem_bot.mpr ⟨⟨lam i, hmem⟩, rfl⟩)
  have := finrank_adjoin_rsLam_over_Fi Fq hp_prime hp_inj hlam_deg i
  have := (hp_prime i).two_le; omega
/-- Automatic injectivity of the Reed–Solomon evaluation points
`(i, g) ↦ lam i * (algebraMap Fq K γ_Fq) ^ g` from `orderOf γ_Fq = u` and `0 < u`. -/
theorem rsEvalPoint_injective {u : ℕ} {γ_Fq : Fq} (hu : 0 < u) (hγ_ord : orderOf γ_Fq = u) :
    Function.Injective
      (fun x : Fin n_bar × Fin u ↦ lam x.1 * algebraMap Fq K γ_Fq ^ (x.2 : ℕ)) := by
  have hγ0 : γ_Fq ≠ 0 := fun h0 ↦ by
    have hord0 : orderOf (0 : Fq) = 0 := orderOf_eq_zero_iff'.mpr fun n hn ↦ by
      rw [zero_pow (Nat.ne_of_gt hn)]; exact zero_ne_one
    rw [h0, hord0] at hγ_ord; omega
  rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ heq; dsimp only at heq
  by_cases hi : i₁ = i₂
  · subst hi
    have hpow := mul_left_cancel₀ (rsLam_ne_zero Fq hp_prime hlam_deg i₁) heq
    rw [← map_pow, ← map_pow] at hpow
    exact Prod.ext rfl (Fin.ext (pow_injOn_Iio_orderOf (hγ_ord ▸ g₁.2) (hγ_ord ▸ g₂.2)
      ((algebraMap Fq K).injective hpow)))
  · exfalso
    have hγ := (rsSubfieldFi Fq lam i₁).algebraMap_mem γ_Fq
    have hlam₁_eq : lam i₁ =
        lam i₂ * algebraMap Fq K γ_Fq ^ (g₂ : ℕ) * (algebraMap Fq K γ_Fq ^ (g₁ : ℕ))⁻¹ := by
      rw [← heq, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ ((map_ne_zero (algebraMap Fq K)).mpr hγ0)), mul_one]
    exact rsLam_not_mem_Fi Fq hp_prime hp_inj hlam_deg i₁ (hlam₁_eq ▸
      mul_mem (mul_mem (mem_rsSubfieldFi_of_ne Fq lam i₁ (Ne.symm hi)) (pow_mem hγ _))
        (inv_mem (pow_mem hγ _)))

variable {u : ℕ} (hu : 0 < u) (hp_gt : ∀ i, u < p i)
include hu hp_gt
/-- When `1 ≤ u < p i`, the `u`-th power `lam i ^ u` does not lie in `F_i`. -/
theorem rsLamPow_not_mem_Fi (i : Fin n_bar) : lam i ^ u ∉ rsSubfieldFi Fq lam i := fun hmem ↦ by
  have hdeg : (minpoly (rsSubfieldFi Fq lam i) (lam i)).natDegree = p i := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (lam i))]
    exact finrank_adjoin_rsLam_over_Fi Fq hp_prime hp_inj hlam_deg i
  exact pow_notMem_range_algebraMap_of_lt_natDegree_minpoly (Fi := rsSubfieldFi Fq lam i)
    (x := lam i) (u := u) hu (hdeg ▸ hp_gt i) ⟨⟨lam i ^ u, hmem⟩, rfl⟩
/-- Automatic injectivity of the shifted powers `i ↦ lam i ^ u` when `0 < u < p i`. -/
theorem rsLamPow_injective : Function.Injective (fun i : Fin n_bar ↦ lam i ^ u) := by
  intro i₁ i₂ heq; dsimp only at heq; by_contra hne
  exact rsLamPow_not_mem_Fi Fq hp_prime hp_inj hlam_deg hu hp_gt i₁
    (heq ▸ pow_mem (mem_rsSubfieldFi_of_ne Fq lam i₁ (Ne.symm hne)) u)
/-- `F_i(lam i ^ u) = F_i(lam i)` as intermediate fields of `K / F_i`, with degree `p i`. -/
theorem adjoin_lamPow_eq_adjoin_lam (i : Fin n_bar) :
    IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i ^ u} =
        IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i} ∧
      Module.finrank (rsSubfieldFi Fq lam i)
        (IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i ^ u}) = p i ∧
      (minpoly (rsSubfieldFi Fq lam i) (lam i ^ u)).natDegree = p i :=
  finrank_adjoin_pow_eq_prime_of_lt (Fi := rsSubfieldFi Fq lam i)
    (Algebra.IsIntegral.isIntegral (lam i)) (hp_prime i)
    (finrank_adjoin_rsLam_over_Fi Fq hp_prime hp_inj hlam_deg i) hu (hp_gt i)
private noncomputable def adjoinLamPowEquivRsSubfieldF (i : Fin n_bar) :
    IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i ^ u} ≃ₐ[rsSubfieldFi Fq lam i]
      rsSubfieldF Fq lam := by
  have hmem : ∀ x : K, x ∈ IntermediateField.adjoin (rsSubfieldFi Fq lam i) {lam i ^ u} ↔
      x ∈ rsSubfieldF Fq lam := fun x ↦ by
    rw [(adjoin_lamPow_eq_adjoin_lam Fq hp_prime hp_inj hlam_deg hu hp_gt i).1,
      ← adjoin_lam_restrictScalars_eq_rsSubfieldF Fq lam i]; rfl
  exact
    { toFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

variable {s_bar : ℕ} {α : K} (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
  (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤)
include hK_deg hα_gen
/-- Canonical shift product basis of `K` over `F_i` indexed by `Fin s_bar × Fin (p i)`,
sending `(m, r)` to `α ^ m * (lam i ^ u) ^ r`. -/
noncomputable def rsTowerShiftBasis (i : Fin n_bar) :
    Module.Basis (Fin s_bar × Fin (p i)) (rsSubfieldFi Fq lam i) K :=
  let pbF : PowerBasis (rsSubfieldFi Fq lam i) (rsSubfieldF Fq lam) :=
    (IntermediateField.adjoin.powerBasis (K := rsSubfieldFi Fq lam i)
      (Algebra.IsIntegral.isIntegral (lam i ^ u))).map
      (adjoinLamPowEquivRsSubfieldF Fq hp_prime hp_inj hlam_deg hu hp_gt i)
  let pbK : PowerBasis (rsSubfieldF Fq lam) K :=
    (IntermediateField.adjoin.powerBasis (K := rsSubfieldF Fq lam)
      (Algebra.IsIntegral.isIntegral α)).map
      ((IntermediateField.equivOfEq hα_gen).trans IntermediateField.topEquiv)
  rsTowerProductBasis pbF pbK
    (by rw [← PowerBasis.finrank pbF, finrank_rsSubfieldF_over_Fi Fq hp_prime hp_inj hlam_deg i])
    (by rw [← PowerBasis.finrank pbK, hK_deg])
/-- Pointwise evaluation of `rsTowerShiftBasis` as `α ^ m * (lam i ^ u) ^ r`. -/
@[simp, grind =] theorem rsTowerShiftBasis_apply (i : Fin n_bar) (q : Fin s_bar × Fin (p i)) :
    rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i q =
      α ^ (q.1 : ℕ) * (lam i ^ u) ^ (q.2 : ℕ) := by
  dsimp only [rsTowerShiftBasis]; rw [rsTowerProductBasis_apply]; rfl
/-- Pointwise evaluation of `rsTowerShiftBasis` in the form `α ^ m * lam i ^ (u * r)`. -/
theorem rsTowerShiftBasis_apply_pow_mul (i : Fin n_bar) (q : Fin s_bar × Fin (p i)) :
    rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i q =
      α ^ (q.1 : ℕ) * lam i ^ (u * (q.2 : ℕ)) := by
  rw [rsTowerShiftBasis_apply, ← pow_mul]
end TowerDegrees
end FieldTower

/-! ### 3. Subspace `S_i`, Minkowski Sum Decomposition, and Shifted Basis (Lemma 3.1) -/
section SubspaceDecomposition
/-- Combined indexed family of `p_i` generators of the subspace `S_i`. -/
def rsSubspaceGen {R : Type*} [Semiring R] (α lam_i : R) (u p_i s_bar : ℕ) :
    Option (Fin s_bar × Fin ((p_i - 1) / s_bar)) → R
  | none => (∑ r ∈ Finset.range s_bar, α ^ r) * lam_i ^ (u * (p_i - 1))
  | some p => α ^ p.1.1 * lam_i ^ (u * (p.1.1 + p.2.1 * s_bar))
/-- Defining equation for `rsSubspaceGen`. -/
theorem rsSubspaceGen_def {R : Type*} [Semiring R] (α lam_i : R) (u p_i s_bar : ℕ)
    (x : Option (Fin s_bar × Fin ((p_i - 1) / s_bar))) : rsSubspaceGen α lam_i u p_i s_bar x =
      match x with
      | none => (∑ r ∈ Finset.range s_bar, α ^ r) * lam_i ^ (u * (p_i - 1))
      | some p => α ^ p.1.1 * lam_i ^ (u * (p.1.1 + p.2.1 * s_bar)) := by rfl
/-- Evaluation of `rsSubspaceGen` at `none`. -/
@[simp, grind =] theorem rsSubspaceGen_none {R : Type*} [Semiring R] (α lam_i : R)
    (u p_i s_bar : ℕ) : rsSubspaceGen α lam_i u p_i s_bar none =
      (∑ r ∈ Finset.range s_bar, α ^ r) * lam_i ^ (u * (p_i - 1)) := by rfl
/-- Evaluation of `rsSubspaceGen` at `some p`. -/
@[simp, grind =] theorem rsSubspaceGen_some {R : Type*} [Semiring R] (α lam_i : R)
    (u p_i s_bar : ℕ) (p : Fin s_bar × Fin ((p_i - 1) / s_bar)) :
    rsSubspaceGen α lam_i u p_i s_bar (some p) =
      α ^ p.1.1 * lam_i ^ (u * (p.1.1 + p.2.1 * s_bar)) := by rfl
/-- Cardinality `p_i` of the generator index type when `1 ≤ p_i` and `s_bar ∣ (p_i - 1)`. -/
theorem card_rsSubspaceGen_index {p_i s_bar : ℕ} (hp_i : 1 ≤ p_i) (hdvd : s_bar ∣ (p_i - 1)) :
    Fintype.card (Option (Fin s_bar × Fin ((p_i - 1) / s_bar))) = p_i := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hp_i]
variable (Fi : Type*) {K : Type*} [Field Fi] [Field K] [Algebra Fi K]
/-- The `Fi`-linear subspace `S_i ≤ K`, spanned over `Fi` by `rsSubspaceGen`. -/
def rsSubspaceS (α lam_i : K) (u p_i s_bar : ℕ) : Submodule Fi K :=
  Submodule.span Fi (Set.range (rsSubspaceGen α lam_i u p_i s_bar))
/-- Defining equation for `rsSubspaceS`. -/
theorem rsSubspaceS_def (α lam_i : K) (u p_i s_bar : ℕ) : rsSubspaceS Fi α lam_i u p_i s_bar =
    Submodule.span Fi (Set.range (rsSubspaceGen α lam_i u p_i s_bar)) := by rfl
private lemma grid_exp_lt_sub_one {p_i s_bar : ℕ} (hdvd : s_bar ∣ (p_i - 1))
    (p : Fin s_bar × Fin ((p_i - 1) / s_bar)) : p.1.1 + p.2.1 * s_bar < p_i - 1 := by
  calc p.1.1 + p.2.1 * s_bar < s_bar + p.2.1 * s_bar := Nat.add_lt_add_right p.1.2 _
    _ = (p.2.1 + 1) * s_bar := by ring
    _ ≤ p_i - 1 := (Nat.mul_le_mul_right s_bar p.2.2).trans_eq (Nat.div_mul_cancel hdvd)

section SubspaceWithBasis
variable {Fi} {α lam_i : K} {u p_i s_bar : ℕ}
  (hs_bar : 1 ≤ s_bar) (hdvd : s_bar ∣ (p_i - 1))
  (b : Module.Basis (Fin s_bar × Fin p_i) Fi K)
  (hb : ∀ j : Fin s_bar, ∀ c : Fin p_i, b (j, c) = α ^ (j : ℕ) * lam_i ^ (u * (c : ℕ)))
include hs_bar hdvd b hb
/-- Linear independence of the generators `rsSubspaceGen` of `S_i` over `Fi`. -/
theorem linearIndependent_rsSubspaceGen (hp_i : 1 ≤ p_i) :
    LinearIndependent Fi (rsSubspaceGen α lam_i u p_i s_bar) := by
  have hp_sub_lt : p_i - 1 < p_i := Nat.sub_lt hp_i Nat.one_pos
  let c_top : Fin p_i := ⟨p_i - 1, hp_sub_lt⟩; let j0 : Fin s_bar := ⟨0, hs_bar⟩
  let gridIdx : Fin s_bar × Fin ((p_i - 1) / s_bar) → Fin s_bar × Fin p_i :=
    fun p ↦ (p.1, ⟨p.1.1 + p.2.1 * s_bar, (grid_exp_lt_sub_one hdvd p).trans hp_sub_lt⟩)
  have hgridIdx_inj : Function.Injective gridIdx := fun p₁ p₂ heq ↦ by
    have hj : p₁.1 = p₂.1 := congrArg (Prod.fst : Fin s_bar × Fin p_i → Fin s_bar) heq
    have hc : p₁.1.1 + p₁.2.1 * s_bar = p₂.1.1 + p₂.2.1 * s_bar :=
      congrArg (fun q : Fin s_bar × Fin p_i ↦ (q.2 : ℕ)) heq
    rw [hj] at hc
    exact Prod.ext hj (Fin.ext (Nat.eq_of_mul_eq_mul_right hs_bar (Nat.add_left_cancel hc)))
  have hgrid_eq : ∀ p, rsSubspaceGen α lam_i u p_i s_bar (some p) = b (gridIdx p) :=
    fun p ↦ by simp [rsSubspaceGen, gridIdx, hb]
  have htop_eq : rsSubspaceGen α lam_i u p_i s_bar none = ∑ r : Fin s_bar, b (r, c_top) := by
    simp only [rsSubspaceGen, ← Fin.sum_univ_eq_sum_range (fun r ↦ α ^ r) s_bar, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hb r c_top]
  have hgrid_ne_top : ∀ p (r : Fin s_bar), gridIdx p ≠ (r, c_top) := fun p _ heq ↦
    ne_of_lt (grid_exp_lt_sub_one hdvd p) (congrArg (fun q : Fin s_bar × Fin p_i ↦ (q.2 : ℕ)) heq)
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fintype.sum_option] at hg
  have hnone : g none = 0 := by
    have h0 := congrFun (congrArg b.equivFun hg) (j0, c_top)
    simp only [map_add, map_smul, map_sum, map_zero, htop_eq, hgrid_eq, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.zero_apply, smul_eq_mul, Module.Basis.equivFun_self,
      Prod.mk.injEq, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one] at h0
    have h2 : (∑ x : Fin s_bar × Fin ((p_i - 1) / s_bar),
        g (some x) * if gridIdx x = (j0, c_top) then (1 : Fi) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hgrid_ne_top x j0]
    rwa [h2, add_zero] at h0
  rintro (_ | q)
  · exact hnone
  · have hq := congrFun (congrArg b.equivFun hg) (gridIdx q)
    simp only [map_add, map_smul, map_sum, map_zero, htop_eq, hgrid_eq, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.zero_apply, smul_eq_mul, Module.Basis.equivFun_self,
      hnone, zero_mul, zero_add, hgridIdx_inj.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
    exact hq
/-- Dimension of `S_i` over `Fi`: `Module.finrank Fi (rsSubspaceS ...) = p_i`. -/
theorem finrank_rsSubspaceS (hp_i : 1 ≤ p_i) :
    Module.finrank Fi (rsSubspaceS Fi α lam_i u p_i s_bar) = p_i := by
  rw [rsSubspaceS_def, finrank_span_eq_card (linearIndependent_rsSubspaceGen hs_bar hdvd b hb hp_i),
    card_rsSubspaceGen_index hp_i hdvd]
/-- Canonical `Fi`-basis of `rsSubspaceS Fi α lam_i u p_i s_bar` indexed by `Fin p_i`. -/
noncomputable def rsSubspaceBasis (hp_i : 1 ≤ p_i) :
    Module.Basis (Fin p_i) Fi (rsSubspaceS Fi α lam_i u p_i s_bar) :=
  (Module.Basis.span (linearIndependent_rsSubspaceGen hs_bar hdvd b hb hp_i)).reindex
    (Fintype.equivFinOfCardEq (card_rsSubspaceGen_index hp_i hdvd))
variable (hsp : s_bar ≤ p_i) (hlam0 : lam_i ≠ 0)
  (hpow : (lam_i ^ u) ^ p_i ∈
    Submodule.span Fi (Set.range fun c : Fin p_i ↦ (lam_i ^ u) ^ (c : ℕ)))
include hsp hlam0 hpow
/-- Minkowski sum decomposition `∑_{w=0}^{s_bar - 1} S_i lam_i^{u w} = K`. -/
theorem sup_rsSubspaceS_mul_pow_eq_top :
    (⨆ w : Fin s_bar, (rsSubspaceS Fi α lam_i u p_i s_bar).map
        (LinearMap.mulLeft Fi (lam_i ^ (u * (w : ℕ))))) = ⊤ := by
  let S := rsSubspaceS Fi α lam_i u p_i s_bar
  let W : Submodule Fi K := ⨆ w : Fin s_bar, S.map (LinearMap.mulLeft Fi (lam_i ^ (u * (w : ℕ))))
  let U := Submodule.span Fi (Set.range fun c : Fin p_i ↦ (lam_i ^ u) ^ (c : ℕ))
  have hmem_W : ∀ {x : K}, x ∈ S → ∀ w : Fin s_bar, x * (lam_i ^ u) ^ (w : ℕ) ∈ W :=
    fun hx w ↦ Submodule.mem_iSup_of_mem w ⟨_, hx, by simp [pow_mul, mul_comm]⟩
  have hU_pow : ∀ m : ℕ, (lam_i ^ u) ^ m ∈ U :=
    pow_mem_span_pow_fin_of_pow_mem (hs_bar.trans hsp) hpow
  have hStepA : ∀ {j d : ℕ}, j < s_bar → d < p_i - 1 → α ^ j * (lam_i ^ u) ^ (j + d) ∈ W := by
    intro j d hj hd
    have ht : d / s_bar < (p_i - 1) / s_bar :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, Nat.div_mul_cancel hdvd]; exact hd)
    have hdiv : (d / s_bar) * s_bar + d % s_bar = d := by rw [mul_comm, Nat.div_add_mod]
    have hprod := hmem_W (Submodule.subset_span ⟨some (⟨j, hj⟩, ⟨d / s_bar, ht⟩), rfl⟩)
      ⟨d % s_bar, Nat.mod_lt d hs_bar⟩
    simpa only [rsSubspaceGen, pow_mul, mul_assoc, ← pow_add, add_assoc, hdiv] using hprod
  have : FiniteDimensional Fi U := FiniteDimensional.span_of_finite Fi (Set.finite_range _)
  have hU_surj : ∀ (j : ℕ) {y : K}, y ∈ U → ∃ x ∈ U, (lam_i ^ u) ^ j * x = y := fun j y hy ↦ by
    have hmap : ∀ x ∈ U, (lam_i ^ u) ^ j * x ∈ U := fun x hx ↦
      (show U ≤ U.comap (LinearMap.mulLeft Fi ((lam_i ^ u) ^ j)) from
        Submodule.span_le.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ by
          change (lam_i ^ u) ^ j * (lam_i ^ u) ^ (c : ℕ) ∈ U; rw [← pow_add]; exact hU_pow _) hx
    let f : U →ₗ[Fi] U :=
      { toFun := fun x ↦ ⟨(lam_i ^ u) ^ j * x.1, hmap x.1 x.2⟩,
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _),
        map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
    have hf_inj : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun x hx ↦
      Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val hx)).resolve_left
        (pow_ne_zero j (pow_ne_zero u hlam0)))
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hf_inj) ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  have hMain : ∀ j : ℕ, j < s_bar → ∀ c : Fin p_i, α ^ j * (lam_i ^ u) ^ (c : ℕ) ∈ W := by
    intro j; induction j using Nat.strong_induction_on with | ind j ih =>
      intro hj
      have hih_U : ∀ r < j, ∀ {x : K}, x ∈ U → α ^ r * x ∈ W := fun r hr x hx ↦
        (show U ≤ W.comap (LinearMap.mulLeft Fi (α ^ r)) from Submodule.span_le.mpr
          fun _ ⟨c, hc⟩ ↦ hc ▸ ih r hr (hr.trans hj) c) hx
      have hStepB : α ^ j * (lam_i ^ u) ^ (j + (p_i - 1)) ∈ W := by
        have htop_mem := hmem_W (Submodule.subset_span ⟨none, rfl⟩) ⟨j, hj⟩
        have htop_sum : rsSubspaceGen α lam_i u p_i s_bar none * (lam_i ^ u) ^ j =
            ∑ r ∈ Finset.range s_bar, α ^ r * (lam_i ^ u) ^ (j + (p_i - 1)) := by
          rw [rsSubspaceGen_none, mul_assoc, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_mul, ← pow_add, add_comm (p_i - 1) j]
        rw [htop_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)] at htop_mem
        have herase : (∑ r ∈ (Finset.range s_bar).erase j,
            α ^ r * (lam_i ^ u) ^ (j + (p_i - 1))) ∈ W := Submodule.sum_mem W fun r hr ↦ by
          rcases Finset.mem_erase.mp hr with ⟨hr_ne, hr_lt⟩; rw [Finset.mem_range] at hr_lt
          rcases lt_or_gt_of_ne hr_ne with hlt | hgt
          · exact hih_U r hlt (hU_pow (j + (p_i - 1)))
          · have : s_bar ≤ p_i - 1 := Nat.le_of_dvd (by omega) hdvd
            rw [show j + (p_i - 1) = r + (j + (p_i - 1) - r) by omega]
            exact hStepA hr_lt (by omega)
        simpa only [add_sub_cancel_right] using Submodule.sub_mem W htop_mem herase
      have hStepC : ∀ {x : K}, x ∈ U → α ^ j * ((lam_i ^ u) ^ j * x) ∈ W := fun hx ↦
        (show U ≤ W.comap ((LinearMap.mulLeft Fi (α ^ j)).comp
          (LinearMap.mulLeft Fi ((lam_i ^ u) ^ j))) from Submodule.span_le.mpr fun _ ⟨d, hd'⟩ ↦ by
            subst hd'; change α ^ j * ((lam_i ^ u) ^ j * (lam_i ^ u) ^ (d : ℕ)) ∈ W
            rw [← pow_add]; by_cases hd : (d : ℕ) < p_i - 1
            · exact hStepA hj hd
            · rw [show (d : ℕ) = p_i - 1 by have := d.2; omega]; exact hStepB) hx
      intro c
      obtain ⟨x, hxU, hxe⟩ := hU_surj j (Submodule.subset_span ⟨c, rfl⟩)
      dsimp only at hxe; rw [← hxe]; exact hStepC hxU
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨⟨j, c⟩, rfl⟩; rw [hb j c, pow_mul]; exact hMain j.1 j.2 c
/-- Shifted basis of `K` over `Fi`: `fun p ↦ (e p.1 : K) * lam_i ^ (u * (p.2 : ℕ) + m)`. -/
noncomputable def rsShiftedBasis
    (e : Module.Basis (Fin p_i) Fi (rsSubspaceS Fi α lam_i u p_i s_bar)) (m : ℕ) :
    Module.Basis (Fin p_i × Fin s_bar) Fi K := by
  let v : Fin p_i × Fin s_bar → K := fun p ↦ (e p.1 : K) * lam_i ^ (u * (p.2 : ℕ) + m)
  have htop_le : ⊤ ≤ Submodule.span Fi (Set.range v) := fun x _ ↦ by
    have hx_mem : x * (lam_i ^ m)⁻¹ ∈ (⨆ w : Fin s_bar, (rsSubspaceS Fi α lam_i u p_i s_bar).map
        (LinearMap.mulLeft Fi (lam_i ^ (u * (w : ℕ))))) := by
      rw [sup_rsSubspaceS_mul_pow_eq_top hs_bar hdvd b hb hsp hlam0 hpow]; trivial
    have hiSup_le : (⨆ w : Fin s_bar, (rsSubspaceS Fi α lam_i u p_i s_bar).map
          (LinearMap.mulLeft Fi (lam_i ^ (u * (w : ℕ))))) ≤
        (Submodule.span Fi (Set.range v)).comap (LinearMap.mulLeft Fi (lam_i ^ m)) :=
      iSup_le fun w _ ⟨s, hs, hs'⟩ ↦ hs' ▸ by
        change lam_i ^ m * (lam_i ^ (u * (w : ℕ)) * s) ∈ Submodule.span Fi (Set.range v)
        have hs_eq :=
          congrArg (rsSubspaceS Fi α lam_i u p_i s_bar).subtype (e.sum_repr ⟨s, hs⟩).symm
        simp only [Submodule.coe_subtype, map_sum, map_smul] at hs_eq
        rw [hs_eq, Finset.mul_sum, Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hterm : lam_i ^ m * (lam_i ^ (u * (w : ℕ)) * ((e.repr ⟨s, hs⟩ j) • (e j : K))) =
            (e.repr ⟨s, hs⟩ j) • v (j, w) := by
          dsimp [v]; rw [mul_smul_comm, mul_smul_comm, pow_add]; congr 1; ring
        rw [hterm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, w), rfl⟩)
    have hmul_mem := hiSup_le hx_mem
    have hcancel : lam_i ^ m * (x * (lam_i ^ m)⁻¹) = x := by
      rw [mul_comm (lam_i ^ m), mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hlam0), mul_one]
    rwa [Submodule.mem_comap, LinearMap.mulLeft_apply, hcancel] at hmul_mem
  have hcard : Fintype.card (Fin p_i × Fin s_bar) = Module.finrank Fi K := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have : FiniteDimensional Fi K := Module.Finite.of_basis b
  exact Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank htop_le hcard) htop_le
/-- Pointwise evaluation of `rsShiftedBasis`. -/
@[simp, grind =] theorem rsShiftedBasis_apply
    (e : Module.Basis (Fin p_i) Fi (rsSubspaceS Fi α lam_i u p_i s_bar))
    (m : ℕ) (p : Fin p_i × Fin s_bar) :
    rsShiftedBasis hs_bar hdvd b hb hsp hlam0 hpow e m p =
      (e p.1 : K) * lam_i ^ (u * (p.2 : ℕ) + m) := by simp [rsShiftedBasis]
end SubspaceWithBasis
end SubspaceDecomposition

section TowerCorollaries
variable (Fq : Type*) {K : Type*} [Field Fq] [Field K] [Algebra Fq K] [FiniteDimensional Fq K]
  {n_bar u s_bar : ℕ} {p : Fin n_bar → ℕ} {lam : Fin n_bar → K} {α : K}
  (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p)
  (hlam_deg : ∀ i, Module.finrank Fq (IntermediateField.adjoin Fq {lam i}) = p i)
  (hu : 0 < u) (hp_gt : ∀ i, u < p i)
  (hK_deg : Module.finrank (rsSubfieldF Fq lam) K = s_bar)
  (hα_gen : IntermediateField.adjoin (rsSubfieldF Fq lam) {α} = ⊤)
  (hs_bar : 1 ≤ s_bar) {i : Fin n_bar} (hdvd : s_bar ∣ (p i - 1))
include hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen hs_bar hdvd
/-- Direct tower corollary: `dim_{F_i} S_i = p_i` from the field-tower hypotheses. -/
theorem finrank_rsSubspaceS_of_tower :
    Module.finrank (rsSubfieldFi Fq lam i)
      (rsSubspaceS (rsSubfieldFi Fq lam i) α (lam i) u (p i) s_bar) = p i :=
  finrank_rsSubspaceS hs_bar hdvd
    (rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i)
    (fun _ _ ↦ rsTowerShiftBasis_apply_pow_mul ..) (hp_prime i).one_le
/-- Canonical `F_i`-basis of `S_i` directly from the field-tower hypotheses. -/
noncomputable def rsSubspaceBasis_of_tower :
    Module.Basis (Fin (p i)) (rsSubfieldFi Fq lam i)
      (rsSubspaceS (rsSubfieldFi Fq lam i) α (lam i) u (p i) s_bar) :=
  rsSubspaceBasis hs_bar hdvd
    (rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i)
    (fun _ _ ↦ rsTowerShiftBasis_apply_pow_mul ..) (hp_prime i).one_le
/-- Direct tower corollary: Minkowski sum `∑_{w=0}^{s_bar - 1} S_i λ_i^{u w} = K`. -/
theorem sup_rsSubspaceS_mul_pow_eq_top_of_tower :
    (⨆ w : Fin s_bar, (rsSubspaceS (rsSubfieldFi Fq lam i) α (lam i) u (p i) s_bar).map
        (LinearMap.mulLeft (rsSubfieldFi Fq lam i) (lam i ^ (u * (w : ℕ))))) = ⊤ :=
  sup_rsSubspaceS_mul_pow_eq_top hs_bar hdvd
    (rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i)
    (fun _ _ ↦ rsTowerShiftBasis_apply_pow_mul ..)
    (by have := (hp_prime i).two_le; have := Nat.le_of_dvd (by omega) hdvd; omega)
    (rsLam_ne_zero Fq hp_prime hlam_deg i)
    (pow_mem_span_pow_fin_of_natDegree_minpoly_eq (Fi := rsSubfieldFi Fq lam i)
      (Algebra.IsIntegral.isIntegral (lam i ^ u))
      (adjoin_lamPow_eq_adjoin_lam Fq hp_prime hp_inj hlam_deg hu hp_gt i).2.2)
/-- Shifted `F_i`-basis of `K` directly from the field-tower hypotheses, sending `(j, w)` to
`(e j : K) * lam i ^ (u * w + m)`. -/
noncomputable def rsShiftedBasis_of_tower
    (e : Module.Basis (Fin (p i)) (rsSubfieldFi Fq lam i)
      (rsSubspaceS (rsSubfieldFi Fq lam i) α (lam i) u (p i) s_bar)) (m : ℕ) :
    Module.Basis (Fin (p i) × Fin s_bar) (rsSubfieldFi Fq lam i) K :=
  rsShiftedBasis hs_bar hdvd
    (rsTowerShiftBasis Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen i)
    (fun _ _ ↦ rsTowerShiftBasis_apply_pow_mul ..)
    (by have := (hp_prime i).two_le; have := Nat.le_of_dvd (by omega) hdvd; omega)
    (rsLam_ne_zero Fq hp_prime hlam_deg i)
    (pow_mem_span_pow_fin_of_natDegree_minpoly_eq (Fi := rsSubfieldFi Fq lam i)
      (Algebra.IsIntegral.isIntegral (lam i ^ u))
      (adjoin_lamPow_eq_adjoin_lam Fq hp_prime hp_inj hlam_deg hu hp_gt i).2.2) e m
/-- Pointwise evaluation of `rsShiftedBasis_of_tower`. -/
@[simp, grind =] theorem rsShiftedBasis_of_tower_apply
    (e : Module.Basis (Fin (p i)) (rsSubfieldFi Fq lam i)
      (rsSubspaceS (rsSubfieldFi Fq lam i) α (lam i) u (p i) s_bar))
    (m : ℕ) (q : Fin (p i) × Fin s_bar) :
    rsShiftedBasis_of_tower Fq hp_prime hp_inj hlam_deg hu hp_gt hK_deg hα_gen hs_bar hdvd e m q =
      (e q.1 : K) * lam i ^ (u * (q.2 : ℕ) + m) := by
  dsimp only [rsShiftedBasis_of_tower]; exact rsShiftedBasis_apply ..
end TowerCorollaries

/-! ### 4. Existence of the Section 3 Finite-Field Tower over `ZMod q` -/
section TowerExistence
/-- Existence of the finite-field tower: for any prime `q`, rack size `u ∣ q - 1`, positive
`s_bar`, and pairwise-distinct primes `p : Fin n_bar → ℕ`, the finite field
`K = GaloisField q (s_bar * ∏ i, p i)` admits `γ_Fq : ZMod q` of order `u`, generators
`lam : Fin n_bar → K` of degrees `p i` over `ZMod q`, and `α : K` generating `K` over
`F = rsSubfieldF (ZMod q) lam` with `[K : F] = s_bar`. -/
theorem exists_rsFieldTower (q : ℕ) [Fact q.Prime]
    {u n_bar s_bar : ℕ} (hu_dvd : u ∣ q - 1) (hs_bar : 0 < s_bar)
    {p : Fin n_bar → ℕ} (hp_prime : ∀ i, Nat.Prime (p i)) (hp_inj : Function.Injective p) :
    let K := GaloisField q (s_bar * ∏ i : Fin n_bar, p i)
    ∃ (γ_Fq : ZMod q) (lam : Fin n_bar → K) (α : K),
      orderOf γ_Fq = u ∧
      (∀ i, Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) {lam i}) = p i) ∧
      Module.finrank (rsSubfieldF (ZMod q) lam) K = s_bar ∧
      IntermediateField.adjoin (rsSubfieldF (ZMod q) lam) {α} = ⊤ := by
  intro K
  have hprod_ne : (∏ i : Fin n_bar, p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp_prime i).ne_zero
  have hdeg_ne : s_bar * ∏ i : Fin n_bar, p i ≠ 0 := mul_ne_zero (Nat.ne_of_gt hs_bar) hprod_ne
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord_g : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  let g_u : (ZMod q)ˣ := g ^ (orderOf g / u)
  have hord_gu : orderOf (g_u : ZMod q) = u := by
    rw [orderOf_units]
    exact orderOf_pow_orderOf_div (by have := (Fact.out : q.Prime).two_le; omega) (hord_g ▸ hu_dvd)
  have hlam_ex : ∀ i : Fin n_bar,
      ∃ y : K, Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) {y}) = p i := fun i ↦ by
    let Li := GaloisField q (p i)
    have hfin_Li : Module.finrank (ZMod q) Li = p i := GaloisField.finrank q (hp_prime i).ne_zero
    have hdvd_fin : Module.finrank (ZMod q) Li ∣ Module.finrank (ZMod q) K := by
      rw [hfin_Li, GaloisField.finrank q hdeg_ne]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) s_bar
    obtain ⟨φ⟩ : Nonempty (Li →ₐ[ZMod q] K) := Fintype.card_pos_iff.mp (by
      rw [FiniteField.card_algHom_of_finrank_dvd hdvd_fin, hfin_Li]; exact (hp_prime i).pos)
    obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod q) Li
    refine ⟨φ x, ?_⟩
    have heq : IntermediateField.adjoin (ZMod q) {φ x} = φ.fieldRange := by
      rw [← Set.image_singleton, ← IntermediateField.adjoin_map, hx, AlgHom.fieldRange_eq_map]
    let fLin : Li →ₗ[ZMod q] φ.fieldRange :=
      { toFun := fun y ↦ ⟨φ y, y, rfl⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _),
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul φ _ _) }
    have hbij : Function.Bijective fLin :=
      ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h), fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
    rw [heq, ← (LinearEquiv.ofBijective fLin hbij).finrank_eq, hfin_Li]
  choose lam hlam_deg using hlam_ex
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element_of_finite_top (rsSubfieldF (ZMod q) lam) K
  have hK_deg : Module.finrank (rsSubfieldF (ZMod q) lam) K = s_bar := by
    have hmul := Module.finrank_mul_finrank (ZMod q) (rsSubfieldF (ZMod q) lam) K
    rw [finrank_rsSubfieldF (ZMod q) hp_prime hp_inj hlam_deg,
      GaloisField.finrank q hdeg_ne] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hprod_ne) (hmul.trans (mul_comm s_bar _))
  exact ⟨(g_u : ZMod q), lam, α, hord_gu, hlam_deg, hK_deg, hα_gen⟩
end TowerExistence
end Papers.arxiv_2109_08302
