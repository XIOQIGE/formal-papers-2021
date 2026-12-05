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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2112_04989.DoublyExtendedLRS

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linearized Reed-Solomon Systems, Doubly-Extended Codes, and One-Weight MSRD Codes

Continuation of Section 4 (`sec:4`) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under
standard Lean axioms: MSRD property and associated system of LRS codes (`prop:LRScodes`),
evaluation at $\infty$, extended and doubly-extended LRS codes (`th:MSRDLRS`), the disjoint
pseudoregulus partition via cyclic Hilbert's Theorem 90 (`lem:disjointpseudo`), one-weight MSRD
$2$-dimensional doubly-extended LRS codes (`th:RS1w`), and a concrete $\mathbb{F}_9 / \mathbb{F}_3$
witness. See `DoublyExtendedLRS.lean` and `Errata.lean` for `a i ≠ 0` in `IsEvaluationPair`.

## Main declarations

* `linearizedRSCode_finrank`, `linearizedRSCode_system_eq`, `linearizedRSCode_isMSRD`,
  `linearizedRSCode_hyperplane_sum_finrank_le` (`prop:LRScodes`).
* `skewEvalInfty`, `extLRSBlockLen`, `skewExtMultiEval`, `extendedLRSCode`,
  `doublyExtendedLRSCode`, `extLRSGenMatrix`, `extLRSSystem`, `extendedLRSCode_isMSRD`,
  `extendedLRSCode_system_eq`, `extendedLRSCode_hyperplane_sum_finrank_le` (`th:MSRDLRS`).
* `disjoint_pseudoregulus_inter_eq_one` (`lem:disjointpseudo`),
  `doublyExtendedLRSCode_two_isOneWeight_isMSRD` (`th:RS1w`),
  `exists_doublyExtendedLRS_oneWeight_msrd_gf9`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix TauCeti

/-! ### 1. Dimension, MSRD property, and system of linearized Reed-Solomon codes -/

section LRSProperties

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Dimension of a linearized Reed-Solomon code ($k \le t n$). -/
theorem linearizedRSCode_finrank [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk_le : k ≤ t * n) {a : Fin t → E} {β : Fin n → E}
    (hev : IsEvaluationPair F a β) : Module.finrank E (linearizedRSCode σ k a β) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [linearizedRSCode_def, show skewPolyLtSubmodule E σ 0 = ⊥ by
      rw [Submodule.eq_bot_iff]; intro f hf; ext i
      rw [(mem_skewPolyLtSubmodule_iff σ).mp hf i (Nat.zero_le i), OreExtension.coeff_zero],
      Submodule.map_bot, finrank_bot]
  · have hinj : Function.Injective
        ((skewMultiEval σ a β).comp (skewPolyLtSubmodule E σ k).subtype) := by
      rw [injective_iff_map_eq_zero]; intro ⟨f, hf⟩ h0; apply Subtype.ext; by_contra hf0
      have hw := weight_skewMultiEval_ge hgen hkpos hev hf hf0
      have h0' : skewMultiEval σ a β f = 0 := h0; rw [h0', vecSumRankWeight_zero] at hw; omega
    rw [show linearizedRSCode σ k a β =
        LinearMap.range ((skewMultiEval σ a β).comp (skewPolyLtSubmodule E σ k).subtype) by
      rw [LinearMap.range_comp, Submodule.range_subtype, linearizedRSCode_def],
      LinearMap.finrank_range_of_inj hinj, finrank_skewPolyLtSubmodule]

/-- Associated system representative of a linearized Reed-Solomon code ($1 \le k \le t n$). -/
theorem linearizedRSCode_system_eq [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ t * n)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β) :
    let C := linearizedRSCode σ k a β
    let U := fun i : Fin t ↦ lrsBlockSubspace σ k (Submodule.span F (Set.range β)) (a i)
    IsSumRankSystem F E (fun _ : Fin t ↦ n) k (vecCodeMinDist F C) U ∧
    AreEquivalentSystems F E U (systemOfGeneratorMatrix F
      (chooseBlockGenMatrix (linearizedRSCode_finrank hgen hk_le hev))) := by
  intro C U
  have hfin := linearizedRSCode_finrank (σ := σ) hgen hk_le hev
  have hnd := linearizedRSCode_isVecSumRankNondegenerate σ hk1 a hev.2.2
  have hG := linearizedRSCode_isGeneratorMatrix σ k a β
  have hsys_eq := systemOfGeneratorMatrix_lrsGenMatrix_eq (F := F) σ k a β
  refine ⟨by rw [show U = _ from hsys_eq.symm]
             exact isSumRankSystem_systemOfGeneratorMatrix hnd hfin hk1 _ hG, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; omega
  · rw [show U = _ from hsys_eq.symm]
    exact (areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ Nat.pos_of_ne_zero hn0)
      hnd hnd hfin hG (chooseBlockGenMatrix_spec hfin)).mp (AreSumRankEquivalent.refl C)

/-- Linearized Reed-Solomon codes are MSRD ($1 \le k \le t n$). -/
theorem linearizedRSCode_isMSRD [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ t * n)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β) :
    IsMSRD F (linearizedRSCode σ k a β) := by
  let C := linearizedRSCode σ k a β
  have hfin : Module.finrank E C = k := linearizedRSCode_finrank hgen hk_le hev
  rw [isMSRD_def, hfin]; refine ⟨hk1, ?_⟩
  have hsum_n : (∑ _i : Fin t, n) = t * n := by simp
  have hsing := singleton_bound_sumRank (F := F) (C := C) (hfin.symm ▸ hk1)
  rw [hfin, hsum_n] at hsing; rw [hsum_n]
  obtain ⟨c, hc, hc0, hwt⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) (C := C)
    (fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega)
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hc
  have hge := weight_skewMultiEval_ge hgen hk1 hev hf fun h0 ↦ hc0 (by rw [h0, map_zero])
  exact le_antisymm hsing (by rw [← hwt]; omega)

/-- Hyperplane intersection bound for linearized Reed-Solomon systems ($1 \le k \le t n$). -/
theorem linearizedRSCode_hyperplane_sum_finrank_le [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ t * n)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β)
    (H : Submodule E (Fin k → E)) (hH : Module.finrank E H + 1 = k) :
    ∑ i : Fin t, Module.finrank F ↥(lrsBlockSubspace σ k
      (Submodule.span F (Set.range β)) (a i) ⊓ H.restrictScalars F) ≤ k - 1 :=
  (isMSRD_iff_forall_hyperplane_sum_finrank_le (linearizedRSCode_finrank (σ := σ) hgen hk_le hev)
    hk1 (linearizedRSCode_system_eq (σ := σ) hgen hk1 hk_le hev).1).mp
    (linearizedRSCode_isMSRD (σ := σ) hgen hk1 hk_le hev) H hH

end LRSProperties

/-! ### 2. Evaluation at $\infty$ and extended / doubly-extended linearized Reed-Solomon codes -/

section ExtendedLRSDefs

/-- Evaluation at $\infty$: $f(\delta)_\infty = \delta f_{k-1}$. -/
def skewEvalInfty {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (k : ℕ) (f : SkewPoly E σ) (δ : E) : E := δ * f.coeff (k - 1)
/-- Block-length tuple $(n, \dots, n, 1, 1) \in \mathbb{N}^{t + 2}$ of an extended LRS code. -/
def extLRSBlockLen (t n : ℕ) (i : Fin (t + 2)) : ℕ := if i.1 < t then n else 1
/-- Underlying evaluation function of `skewExtMultiEval`. -/
def skewExtMultiEvalFun {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) (γ δ : E)
    (f : SkewPoly E σ) (i : Fin (t + 2)) (j : Fin (extLRSBlockLen t n i)) : E :=
  if h : i.1 < t then skewEvalOp σ (a ⟨i.1, h⟩) f (β (Fin.cast (ite_eq_left h) j))
  else if i.1 = t then skewEvalOp σ 0 f γ else skewEvalInfty k f δ

/-- Extended multi-point evaluation
$f \mapsto (\mathrm{ev}_{a, \beta}(f) \mid f(\gamma)_0 \mid f(\delta)_\infty)$. -/
noncomputable def skewExtMultiEval {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    SkewPoly E σ →ₗ[E] VecSumRank E (extLRSBlockLen t n) where
  toFun := skewExtMultiEvalFun σ k a β γ δ
  map_add' f g := funext fun i ↦ funext fun j ↦ by
    dsimp only [skewExtMultiEvalFun, Pi.add_apply]; split_ifs
    · exact skewEvalOp_add σ _ f g _
    · exact skewEvalOp_add σ 0 f g γ
    · simp [skewEvalInfty, OreExtension.coeff_add, mul_add]
  map_smul' c f := funext fun i ↦ funext fun j ↦ by
    dsimp only [skewExtMultiEvalFun, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs
    · simp [smul_eq_C_mul, skewEvalOp_mul]
    · simp [smul_eq_C_mul, skewEvalOp_mul]
    · simp only [skewEvalInfty, OreExtension.coeff_smul, smul_eq_mul]; ring
/-- The **extended linearized Reed-Solomon code** $\mathcal{C}_{k, a, \beta}^{\gamma, \delta}$. -/
noncomputable def extendedLRSCode {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    Submodule E (VecSumRank E (extLRSBlockLen t n)) :=
  (skewPolyLtSubmodule E σ k).map (skewExtMultiEval σ k a β γ δ)
/-- The **doubly-extended linearized Reed-Solomon code** at $t = |F| - 1$. -/
noncomputable abbrev doublyExtendedLRSCode {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (k : ℕ) {n : ℕ}
    (a : Fin (Nat.card F - 1) → E) (β : Fin n → E) (γ δ : E) :
    Submodule E (VecSumRank E (extLRSBlockLen (Nat.card F - 1) n)) := extendedLRSCode σ k a β γ δ

/-- Explicit block generator matrix of $\mathcal{C}_{k, a, \beta}^{\gamma, \delta}$. -/
def extLRSGenMatrix {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    (i : Fin (t + 2)) → Matrix (Fin k) (Fin (extLRSBlockLen t n i)) E :=
  fun i ↦ Matrix.of fun r j ↦
    if h : i.1 < t then
      (σ^[r.1]) (β (Fin.cast (ite_eq_left h) j)) * truncNorm σ r.1 (a ⟨i.1, h⟩)
    else if i.1 = t then (if r.1 = 0 then γ else 0) else (if r.1 = k - 1 then δ else 0)

/-- Subspace tuple $(\mathcal{U}_1, \dots, \mathcal{U}_t, \mathcal{U}_0, \mathcal{U}_\infty)$
associated with $\mathcal{C}_{k, a, \beta}^{\gamma, \delta}$. -/
def extLRSSystem {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (k : ℕ) {t : ℕ} (a : Fin t → E) (S : Submodule F E) (γ δ : E) :
    (i : Fin (t + 2)) → Submodule F (Fin k → E) := fun i ↦
  if h : i.1 < t then lrsBlockSubspace σ k S (a ⟨i.1, h⟩)
  else if i.1 = t then Submodule.span F {fun r : Fin k ↦ if r.1 = 0 then γ else 0}
  else Submodule.span F {fun r : Fin k ↦ if r.1 = k - 1 then δ else 0}

end ExtendedLRSDefs

section ExtendedLRSProps

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem skewEvalInfty_def {σ : E ≃ₐ[F] E} (k : ℕ) (f : SkewPoly E σ) (δ : E) :
    skewEvalInfty k f δ = δ * f.coeff (k - 1) := rfl
theorem extLRSBlockLen_def (t n : ℕ) (i : Fin (t + 2)) :
    extLRSBlockLen t n i = if i.1 < t then n else 1 := rfl
theorem skewExtMultiEvalFun_def (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ} (a : Fin t → E) (β : Fin n → E)
    (γ δ : E) (f : SkewPoly E σ) (i : Fin (t + 2)) (j : Fin (extLRSBlockLen t n i)) :
    skewExtMultiEvalFun σ k a β γ δ f i j =
      if h : i.1 < t then skewEvalOp σ (a ⟨i.1, h⟩) f (β (Fin.cast (ite_eq_left h) j))
      else if i.1 = t then skewEvalOp σ 0 f γ else skewEvalInfty k f δ := rfl
theorem extendedLRSCode_def (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ}
    (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    extendedLRSCode σ k a β γ δ = (skewPolyLtSubmodule E σ k).map (skewExtMultiEval σ k a β γ δ) :=
  rfl
theorem extLRSSystem_def (σ : E ≃ₐ[F] E) (k : ℕ) {t : ℕ} (a : Fin t → E) (S : Submodule F E)
    (γ δ : E) (i : Fin (t + 2)) : extLRSSystem σ k a S γ δ i =
      if h : i.1 < t then lrsBlockSubspace σ k S (a ⟨i.1, h⟩)
      else if i.1 = t then Submodule.span F {fun r : Fin k ↦ if r.1 = 0 then γ else 0}
      else Submodule.span F {fun r : Fin k ↦ if r.1 = k - 1 then δ else 0} := rfl

@[simp] theorem extLRSBlockLen_castAdd (t n : ℕ) (i : Fin t) :
    extLRSBlockLen t n (Fin.castAdd 2 i) = n := by simp [extLRSBlockLen, i.2]
@[simp] theorem extLRSBlockLen_natAdd (t n : ℕ) (j : Fin 2) :
    extLRSBlockLen t n (Fin.natAdd t j) = 1 := by simp [extLRSBlockLen]
@[simp] theorem sum_extLRSBlockLen (t n : ℕ) :
    ∑ i : Fin (t + 2), extLRSBlockLen t n i = t * n + 2 := by rw [Fin.sum_univ_add]; simp
@[simp] theorem skewExtMultiEval_apply (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ}
    (a : Fin t → E) (β : Fin n → E) (γ δ : E) (f : SkewPoly E σ)
    (i : Fin (t + 2)) (j : Fin (extLRSBlockLen t n i)) :
    skewExtMultiEval σ k a β γ δ f i j = skewExtMultiEvalFun σ k a β γ δ f i j := rfl

@[simp] theorem skewEvalOp_zero_param (σ : E ≃ₐ[F] E) (f : SkewPoly E σ) (γ : E) :
    skewEvalOp σ 0 f γ = f.coeff 0 * γ := by
  by_cases h0 : 0 ∈ f.toFinsupp.support
  · rw [skewEvalOp_def, Finset.sum_eq_single 0
      (fun i _ hi ↦ by rw [truncNorm_zero_arg σ (Nat.pos_of_ne_zero hi), mul_zero])
      (fun h ↦ absurd h0 h)]; simp
  · rw [skewEvalOp_def, Finset.sum_eq_zero (fun i hi ↦ by
      rw [truncNorm_zero_arg σ (Nat.pos_of_ne_zero fun heq ↦ h0 (heq ▸ hi)), mul_zero]),
      show f.coeff 0 = 0 by rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp h0,
      zero_mul]

/-- `blockMatrix (extLRSGenMatrix ...)` generates `flatCode (extendedLRSCode ...)`. -/
theorem extendedLRSCode_isGeneratorMatrix (σ : E ≃ₐ[F] E) {k t n : ℕ} (hk1 : 1 ≤ k)
    (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    (flatCode (extendedLRSCode σ k a β γ δ)).IsGeneratorMatrix
      (blockMatrix (extLRSGenMatrix σ k a β γ δ)) := by
  have heval_eq (v : Fin k → E) (i : Fin (t + 2)) (j : Fin (extLRSBlockLen t n i)) :
      (v ᵥ* blockMatrix (extLRSGenMatrix σ k a β γ δ)) ⟨i, j⟩ =
        skewExtMultiEval σ k a β γ δ (polyOfVec σ v) i j := by
    simp only [vecMul, dotProduct, blockMatrix_apply, extLRSGenMatrix, Matrix.of_apply,
      skewExtMultiEval_apply, skewExtMultiEvalFun]
    split_ifs with h1 h2
    · rw [skewEvalOp_eq_sum_range σ (polyOfVec_mem_skewPolyLt σ v),
        ← Fin.sum_univ_eq_sum_range _ k]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [polyOfVec_coeff, mul_assoc]
    · rw [skewEvalOp_zero_param, polyOfVec_coeff σ v ⟨0, hk1⟩, Finset.sum_eq_single ⟨0, hk1⟩
        (fun r _ hr ↦ by simp [show r.1 ≠ 0 from fun h0 ↦ hr (Fin.ext h0)])
        (fun hr ↦ absurd (Finset.mem_univ _) hr)]; simp
    · dsimp only [skewEvalInfty]; have hk_lt : k - 1 < k := by omega
      have hc := polyOfVec_coeff σ v ⟨k - 1, hk_lt⟩; dsimp only at hc
      rw [hc, mul_comm, Finset.sum_eq_single ⟨k - 1, hk_lt⟩
        (fun r _ hr ↦ by simp [show r.1 ≠ k - 1 from fun heq ↦ hr (Fin.ext heq)])
        (fun hr ↦ absurd (Finset.mem_univ _) hr)]; simp
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]; ext y
  rw [mem_flatCode_iff, Matrix.mem_generatedBy_iff]
  change (∃ v : Fin k → E, v ᵥ* blockMatrix (extLRSGenMatrix σ k a β γ δ) = y) ↔
    vecFlatEquiv.symm y ∈ (skewPolyLtSubmodule E σ k).map (skewExtMultiEval σ k a β γ δ)
  rw [Submodule.mem_map]; refine ⟨fun ⟨v, hv⟩ ↦ ⟨polyOfVec σ v, polyOfVec_mem_skewPolyLt σ v,
    funext fun i ↦ funext fun j ↦ hv ▸ (heval_eq v i j).symm⟩, fun ⟨f, hf, hfy⟩ ↦
    ⟨fun r : Fin k ↦ f.coeff r.1, funext fun ⟨i, j⟩ ↦ ?_⟩⟩
  have hf_eq : polyOfVec σ (fun r : Fin k ↦ f.coeff r.1) = f := by
    rw [polyOfVec_def, Fin.sum_univ_eq_sum_range (fun r ↦ OreExtension.monomial r (f.coeff r)) k]
    exact sum_range_monomial_eq_of_mem_skewPolyLt σ hf
  rw [heval_eq, hf_eq]; exact congrFun (congrFun hfy i) j

private theorem exists_mul_X_of_coeff_zero {σ : E ≃ₐ[F] E} {d : ℕ} {f : SkewPoly E σ}
    (hf : f ∈ skewPolyLtSubmodule E σ (d + 1)) (hf0 : f.coeff 0 = 0) :
    ∃ q : SkewPoly E σ, q ∈ skewPolyLtSubmodule E σ d ∧
      (∀ j, (q * OreExtension.X).coeff (j + 1) = q.coeff j) ∧ f = q * OreExtension.X := by
  let q : SkewPoly E σ := ∑ j ∈ Finset.range d, OreExtension.monomial j (f.coeff (j + 1))
  have hq : q ∈ skewPolyLtSubmodule E σ d := (mem_skewPolyLtSubmodule_iff σ).mpr fun m hm ↦ by
    dsimp only [q]; rw [OreExtension.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [OreExtension.coeff_monomial, ite_eq_right (by omega)]
  have hqx_coeff (j : ℕ) : (q * OreExtension.X).coeff (j + 1) = q.coeff j := by
    conv_lhs => rw [← OreExtension.sum_monomial_eq q]
    rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
    have hmon (r : ℕ) : (OreExtension.monomial (σ := σ.toAlgHom) (δ := 0) r (q.coeff r) *
        OreExtension.X).coeff (j + 1) = if r = j then q.coeff r else 0 := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
        OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
      by_cases hrj : r = j <;> simp [hrj]
    simp_rw [hmon]
    by_cases hm : j ∈ q.toFinsupp.support
    · rw [Finset.sum_eq_single j (fun r _ hr ↦ ite_eq_right hr) (fun h ↦ absurd hm h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun r hr ↦ ite_eq_right fun heq : r = j ↦ hm (heq ▸ hr)),
        OreExtension.coeff_def]
      exact (Finsupp.notMem_support_iff.mp hm).symm
  refine ⟨q, hq, hqx_coeff, ?_⟩
  have hqx : q * OreExtension.X =
      ∑ j ∈ Finset.range d, OreExtension.monomial (j + 1) (f.coeff (j + 1)) := by
    dsimp only [q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
      OreExtension.C_mul_X_pow_eq_monomial]
  have hf_sum := (sum_range_monomial_eq_of_mem_skewPolyLt σ hf).symm
  rw [Finset.sum_range_succ', hf0, map_zero, add_zero] at hf_sum
  exact hf_sum.trans hqx.symm

private theorem finrank_ker_mul_X_eq {σ : E ≃ₐ[F] E}
    {a : E} (ha : a ≠ 0) (q : SkewPoly E σ) :
    Module.finrank F (LinearMap.ker (skewEvalOpLinear σ a (q * OreExtension.X))) =
      Module.finrank F (LinearMap.ker (skewEvalOpLinear σ a q)) := by
  let φ : E ≃ₗ[F] E :=
    { toFun := skewShiftEnd σ a, invFun := fun z ↦ σ.symm (z * a⁻¹)
      left_inv := fun y ↦ by dsimp; rw [mul_assoc, mul_inv_cancel₀ ha, mul_one, σ.symm_apply_apply]
      right_inv := fun z ↦ by dsimp; rw [σ.apply_symm_apply, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      map_add' := map_add (skewShiftEnd σ a), map_smul' := map_smul (skewShiftEnd σ a) }
  exact LinearEquiv.finrank_eq
    { toFun := fun y ↦ ⟨φ y.1, LinearMap.mem_ker.mpr (by
        have hy := LinearMap.mem_ker.mp y.2
        rw [skewEvalOpLinear_apply, skewEvalOp_mul, skewEvalOp_X] at hy
        rw [skewEvalOpLinear_apply]; exact hy)⟩
      invFun := fun z ↦ ⟨φ.symm z.1, LinearMap.mem_ker.mpr (by
        have hz := LinearMap.mem_ker.mp z.2; rw [skewEvalOpLinear_apply] at hz ⊢
        rw [skewEvalOp_mul, skewEvalOp_X]
        have happ : σ (φ.symm z.1) * a = z.1 := φ.apply_symm_apply z.1; rwa [happ])⟩
      left_inv := fun y ↦ Subtype.ext (φ.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul φ c y.1) }

private theorem vecRank_const_fin_one {c : E} (hc : c ≠ 0) : vecRank F (fun _ : Fin 1 ↦ c) = 1 := by
  rw [show (fun _ : Fin 1 ↦ c) = c • (Pi.single 0 (1 : E) : Fin 1 → E) by ext j; fin_cases j; simp,
    vecRank_smul hc, vecRank_piSingle_one]

private theorem range_comp_fin_cast {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : Fin n₂ → α) :
    Set.range (g ∘ Fin.cast h) = Set.range g := by subst h; rfl

/-- Lower bound on the sum-rank weight of any nonzero extended evaluation codeword ($2 \le k$). -/
theorem weight_skewExtMultiEval_ge [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ t * n + 2) {a : Fin t → E} {β : Fin n → E}
    (hev : IsEvaluationPair F a β) {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    {f : SkewPoly E σ} (hf : f ∈ skewPolyLtSubmodule E σ k) (hf0 : f ≠ 0) :
    t * n + 2 - k + 1 ≤ vecSumRankWeight F (skewExtMultiEval σ k a β γ δ f) := by
  obtain ⟨ha_ne, ha_norm, hβ⟩ := hev
  have hwt_split : vecSumRankWeight F (skewExtMultiEval σ k a β γ δ f) =
      vecSumRankWeight F (skewMultiEval σ a β f) +
        vecRank F (fun _ : Fin 1 ↦ skewEvalOp σ 0 f γ) +
        vecRank F (fun _ : Fin 1 ↦ skewEvalInfty k f δ) := by
    rw [vecSumRankWeight_def, Fin.sum_univ_add, Fin.sum_univ_two, add_assoc]; congr 1
    · rw [vecSumRankWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hblk : skewExtMultiEval σ k a β γ δ f (Fin.castAdd 2 i) =
          (skewMultiEval σ a β f i) ∘ Fin.cast (extLRSBlockLen_castAdd t n i) := by
        ext j; simp only [skewExtMultiEval_apply, skewExtMultiEvalFun, Fin.val_castAdd, i.2,
          ↓reduceDIte, Function.comp_apply, skewMultiEval_apply]; congr 2
      rw [hblk, vecRank_def, vecRank_def, range_comp_fin_cast]
    · congr 1
      · rw [show skewExtMultiEval σ k a β γ δ f (Fin.natAdd t 0) =
            (fun _ : Fin 1 ↦ skewEvalOp σ 0 f γ) ∘ Fin.cast (extLRSBlockLen_natAdd t n 0) by
          ext j; simp [skewExtMultiEvalFun], vecRank_def, vecRank_def, range_comp_fin_cast]
      · rw [show skewExtMultiEval σ k a β γ δ f (Fin.natAdd t 1) =
            (fun _ : Fin 1 ↦ skewEvalInfty k f δ) ∘ Fin.cast (extLRSBlockLen_natAdd t n 1) by
          ext j; simp [skewExtMultiEvalFun], vecRank_def, vecRank_def, range_comp_fin_cast]
  rw [hwt_split]
  by_cases hc0 : f.coeff 0 = 0
  · have hkd : k - 1 + 1 = k := by omega
    obtain ⟨q, hq, hqx_coeff, hfq⟩ := exists_mul_X_of_coeff_zero (hkd.symm ▸ hf) hc0
    have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by rw [hfq, h0, zero_mul])
    have hsum_rn : vecSumRankWeight F (skewMultiEval σ a β f) +
        ∑ i : Fin t, Module.finrank F ↥(Submodule.span F (Set.range β) ⊓
          LinearMap.ker (skewEvalOpLinear σ (a i) f)) = t * n := by
      rw [vecSumRankWeight_def, ← Finset.sum_add_distrib]
      have hs : ∑ i : Fin t, (vecRank F (skewMultiEval σ a β f i) + Module.finrank F
          ↥(Submodule.span F (Set.range β) ⊓ LinearMap.ker (skewEvalOpLinear σ (a i) f))) =
          ∑ _i : Fin t, n := Finset.sum_congr rfl fun i _ ↦
        vecRank_evalBlock_add_finrank_inter_ker hβ (a i) f
      simpa using hs
    have hsub_le : ∑ i : Fin t, Module.finrank F ↥(Submodule.span F (Set.range β) ⊓
        LinearMap.ker (skewEvalOpLinear σ (a i) f)) ≤
        ∑ i : Fin t, Module.finrank F (LinearMap.ker (skewEvalOpLinear σ (a i) q)) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [← finrank_ker_mul_X_eq (ha_ne i) q, ← hfq]; exact Submodule.finrank_mono inf_le_right
    by_cases hck : f.coeff (k - 1) = 0
    · by_cases hk_eq2 : k = 2
      · exfalso; apply hf0; ext m; rcases m with _ | _ | m
        · rw [hc0, OreExtension.coeff_zero]
        · subst hk_eq2; simpa using hck
        · rw [(mem_skewPolyLtSubmodule_iff σ).mp hf (m + 2) (by omega), OreExtension.coeff_zero]
      · have hq_lt : q ∈ skewPolyLtSubmodule E σ (k - 3 + 1) :=
          (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦ by
            by_cases hjk : j = k - 2
            · rw [← hqx_coeff j, ← hfq, show j + 1 = k - 1 by omega, hck]
            · exact (mem_skewPolyLtSubmodule_iff σ).mp hq j (by omega)
        have hinter_k3 := hsub_le.trans (sum_finrank_skewEvalOp_ker_le hgen ha_ne ha_norm
          (k - 3) hq_lt hq0)
        rw [show t * n + 2 - k + 1 = t * n - (k - 3) by omega]; omega
    · have hrk_inf := vecRank_const_fin_one (F := F) (mul_ne_zero hδ hck)
      have hinter_k2 := hsub_le.trans (sum_finrank_skewEvalOp_ker_le hgen ha_ne ha_norm
        (k - 2) ((show k - 2 + 1 = k - 1 by omega).symm ▸ hq) hq0)
      change vecRank F (fun _ : Fin 1 ↦ skewEvalInfty k f δ) = 1 at hrk_inf; omega
  · have hrk_0 : vecRank F (fun _ : Fin 1 ↦ skewEvalOp σ 0 f γ) = 1 := by
      rw [skewEvalOp_zero_param]; exact vecRank_const_fin_one (mul_ne_zero hc0 hγ)
    by_cases hck : f.coeff (k - 1) = 0
    · have hf_lt : f ∈ skewPolyLtSubmodule E σ (k - 1) :=
        (mem_skewPolyLtSubmodule_iff σ).mpr fun j hj ↦
          if hjk : j = k - 1 then hjk ▸ hck else (mem_skewPolyLtSubmodule_iff σ).mp hf j (by omega)
      have hw_main := weight_skewMultiEval_ge hgen (by omega : 1 ≤ k - 1) ⟨ha_ne, ha_norm, hβ⟩
        hf_lt hf0
      omega
    · have hrk_inf : vecRank F (fun _ : Fin 1 ↦ skewEvalInfty k f δ) = 1 :=
        vecRank_const_fin_one (mul_ne_zero hδ hck)
      have hw_main := weight_skewMultiEval_ge hgen (by omega : 1 ≤ k) ⟨ha_ne, ha_norm, hβ⟩ hf hf0
      omega

/-- Dimension of an extended linearized Reed-Solomon code ($2 \le k \le t n + 2$). -/
theorem extendedLRSCode_finrank [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ t * n + 2)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Module.finrank E (extendedLRSCode σ k a β γ δ) = k := by
  have hinj : Function.Injective
      ((skewExtMultiEval σ k a β γ δ).comp (skewPolyLtSubmodule E σ k).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨f, hf⟩ h0; apply Subtype.ext; by_contra hf0
    have hw := weight_skewExtMultiEval_ge hgen hk2 hk_le hev hγ hδ hf hf0
    have h0' : skewExtMultiEval σ k a β γ δ f = 0 := h0
    rw [h0', vecSumRankWeight_zero] at hw; omega
  rw [show extendedLRSCode σ k a β γ δ =
      LinearMap.range ((skewExtMultiEval σ k a β γ δ).comp (skewPolyLtSubmodule E σ k).subtype) by
    rw [LinearMap.range_comp, Submodule.range_subtype, extendedLRSCode],
    LinearMap.finrank_range_of_inj hinj, finrank_skewPolyLtSubmodule]

private theorem extLRSGenMatrix_col_linearIndependent (σ : E ≃ₐ[F] E) {k t n : ℕ} (hk1 : 1 ≤ k)
    (a : Fin t → E) {β : Fin n → E} (hβ : LinearIndependent F β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (i : Fin (t + 2)) :
    LinearIndependent F (extLRSGenMatrix σ k a β γ δ i).col := by
  by_cases h1 : i.1 < t
  · have hlen : extLRSBlockLen t n i = n := ite_eq_left h1
    rw [show (extLRSGenMatrix σ k a β γ δ i).col =
        (lrsGenMatrix σ k a β ⟨i.1, h1⟩).col ∘ Fin.cast hlen by
      ext j r; simp only [Matrix.col_apply, extLRSGenMatrix, Matrix.of_apply, h1, ↓reduceDIte,
        Function.comp_apply, lrsGenMatrix_apply]; congr 2]
    exact (lrsGenMatrix_col_linearIndependent σ hk1 a hβ ⟨i.1, h1⟩).comp _ (finCongr hlen).injective
  · rw [Fintype.linearIndependent_iff]; intro g hg j
    have hjlen : extLRSBlockLen t n i = 1 := by simp [extLRSBlockLen, h1]
    have hcol (r : Fin k) {c : E} (hc : c ≠ 0) (hent : extLRSGenMatrix σ k a β γ δ i r j = c) :
        g j = 0 := by
      have h0 := congrFun hg r
      rw [Finset.sum_eq_single j (fun _ _ hne ↦ absurd (Fin.ext (by omega)) hne)
        (fun h ↦ absurd (Finset.mem_univ j) h)] at h0
      simp only [Pi.smul_apply, Matrix.col_apply, hent, Pi.zero_apply, Algebra.smul_def] at h0
      exact (RingHom.injective (algebraMap F E))
        ((mul_eq_zero.mp h0).resolve_right hc |>.trans (map_zero _).symm)
    by_cases h2 : i.1 = t
    · exact hcol ⟨0, hk1⟩ hγ (by simp [extLRSGenMatrix, h2])
    · exact hcol ⟨k - 1, by omega⟩ hδ (by simp [extLRSGenMatrix, h1, h2])

/-- Extended LRS codes with $1 \le k$, $\gamma, \delta \in E^\times$, and linearly independent
$\beta$ are sum-rank nondegenerate over $F$. -/
theorem extendedLRSCode_isVecSumRankNondegenerate (σ : E ≃ₐ[F] E) {k t n : ℕ} (hk1 : 1 ≤ k)
    (a : Fin t → E) {β : Fin n → E} (hβ : LinearIndependent F β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    IsVecSumRankNondegenerate F (extendedLRSCode σ k a β γ δ) :=
  isVecSumRankNondegenerate_of_generatorMatrix_col_linearIndependent
    (extLRSGenMatrix σ k a β γ δ) (extendedLRSCode_isGeneratorMatrix σ hk1 a β γ δ)
    (extLRSGenMatrix_col_linearIndependent σ hk1 a hβ hγ hδ)

/-- Each block column space of `extLRSGenMatrix` equals `extLRSSystem`. -/
theorem systemOfGeneratorMatrix_extLRSGenMatrix_eq (σ : E ≃ₐ[F] E) (k : ℕ) {t n : ℕ}
    (a : Fin t → E) (β : Fin n → E) (γ δ : E) :
    systemOfGeneratorMatrix F (extLRSGenMatrix σ k a β γ δ) =
      extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ := by
  ext i x; rw [systemOfGeneratorMatrix_apply, genBlockSubspace_def]
  by_cases h1 : i.1 < t
  · have hlen : extLRSBlockLen t n i = n := ite_eq_left h1
    rw [show extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ i =
        lrsBlockSubspace σ k (Submodule.span F (Set.range β)) (a ⟨i.1, h1⟩) by
      simp [extLRSSystem, h1], lrsBlockSubspace_def, Submodule.map_span,
      show (extLRSGenMatrix σ k a β γ δ i).col =
        ((lrsCurveMap σ k (a ⟨i.1, h1⟩) : E → Fin k → E) ∘ β) ∘ Fin.cast hlen by
      ext j r; simp only [Matrix.col_apply, extLRSGenMatrix, Matrix.of_apply, h1, ↓reduceDIte,
        Function.comp_apply, lrsCurveMap_apply]; congr 2, range_comp_fin_cast, Set.range_comp]
  · have hjlen : extLRSBlockLen t n i = 1 := by simp [extLRSBlockLen, h1]
    by_cases h2 : i.1 = t
    · rw [show extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ i =
          Submodule.span F {fun r : Fin k ↦ if r.1 = 0 then γ else 0} by simp [extLRSSystem, h2],
        show Set.range (extLRSGenMatrix σ k a β γ δ i).col =
          {fun r : Fin k ↦ if r.1 = 0 then γ else 0} by
          ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, hj⟩ ↦ hj.symm.trans (by ext r; simp [extLRSGenMatrix, h2]),
            fun hv ↦ ⟨⟨0, by omega⟩, by ext r; rw [hv]; simp [extLRSGenMatrix, h2]⟩⟩]
    · rw [show extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ i =
          Submodule.span F {fun r : Fin k ↦ if r.1 = k - 1 then δ else 0} by
          simp [extLRSSystem, h1, h2],
        show Set.range (extLRSGenMatrix σ k a β γ δ i).col =
          {fun r : Fin k ↦ if r.1 = k - 1 then δ else 0} by
          ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, hj⟩ ↦ hj.symm.trans (by ext r; simp [extLRSGenMatrix, h1, h2]),
            fun hv ↦ ⟨⟨0, by omega⟩, by ext r; rw [hv]; simp [extLRSGenMatrix, h1, h2]⟩⟩]

/-- Extended and doubly-extended LRS codes are MSRD ($2 \le k \le t n + 2$). -/
theorem extendedLRSCode_isMSRD [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ t * n + 2)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    IsMSRD F (extendedLRSCode σ k a β γ δ) := by
  let C := extendedLRSCode σ k a β γ δ
  have hfin : Module.finrank E C = k := extendedLRSCode_finrank hgen hk2 hk_le hev hγ hδ
  have hk1 : 1 ≤ k := by omega
  rw [isMSRD_def, hfin, sum_extLRSBlockLen]; refine ⟨hk1, ?_⟩
  have hsing := singleton_bound_sumRank (F := F) (C := C) (hfin.symm ▸ hk1)
  rw [hfin, sum_extLRSBlockLen] at hsing
  obtain ⟨c, hc, hc0, hwt⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) (C := C)
    (fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega)
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hc
  exact le_antisymm hsing (hwt ▸ weight_skewExtMultiEval_ge hgen hk2 hk_le hev hγ hδ hf
    fun h0 ↦ hc0 (by rw [h0, map_zero]))

/-- Associated system representative of an extended LRS code ($2 \le k \le t n + 2$, $1 \le n$). -/
theorem extendedLRSCode_system_eq [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (hk_le : k ≤ t * n + 2)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    let C := extendedLRSCode σ k a β γ δ
    let U := extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ
    IsSumRankSystem F E (extLRSBlockLen t n) k (vecCodeMinDist F C) U ∧
    AreEquivalentSystems F E U (systemOfGeneratorMatrix F
      (chooseBlockGenMatrix (extendedLRSCode_finrank hgen hk2 hk_le hev hγ hδ))) := by
  intro C U
  have hk1 : 1 ≤ k := by omega
  have hfin := extendedLRSCode_finrank (σ := σ) hgen hk2 hk_le hev hγ hδ
  have hnd := extendedLRSCode_isVecSumRankNondegenerate σ hk1 a hev.2.2 hγ hδ
  have hG := extendedLRSCode_isGeneratorMatrix σ hk1 a β γ δ
  have hsys_eq := systemOfGeneratorMatrix_extLRSGenMatrix_eq (F := F) σ k a β γ δ
  refine ⟨by rw [show U = _ from hsys_eq.symm]
             exact isSumRankSystem_systemOfGeneratorMatrix hnd hfin hk1 _ hG, ?_⟩
  rw [show U = _ from hsys_eq.symm]
  exact (areSumRankEquivalent_iff_areEquivalentSystems
    (fun i ↦ by dsimp only [extLRSBlockLen]; split_ifs <;> omega) hnd hnd hfin hG
    (chooseBlockGenMatrix_spec hfin)).mp (AreSumRankEquivalent.refl C)

/-- Hyperplane intersection bound for extended LRS systems ($2 \le k \le t n + 2$). -/
theorem extendedLRSCode_hyperplane_sum_finrank_le [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {k t n : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ t * n + 2)
    {a : Fin t → E} {β : Fin n → E} (hev : IsEvaluationPair F a β)
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (H : Submodule E (Fin k → E)) (hH : Module.finrank E H + 1 = k) :
    ∑ i : Fin (t + 2), Module.finrank F ↥(extLRSSystem σ k a
      (Submodule.span F (Set.range β)) γ δ i ⊓ H.restrictScalars F) ≤ k - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hfin := extendedLRSCode_finrank (σ := σ) hgen hk2 hk_le hev hγ hδ
  have hsys : IsSumRankSystem F E (extLRSBlockLen t n) k
      (vecCodeMinDist F (extendedLRSCode σ k a β γ δ))
      (extLRSSystem σ k a (Submodule.span F (Set.range β)) γ δ) := by
    rw [← systemOfGeneratorMatrix_extLRSGenMatrix_eq (F := F) σ k a β γ δ]
    exact isSumRankSystem_systemOfGeneratorMatrix
      (extendedLRSCode_isVecSumRankNondegenerate σ hk1 a hev.2.2 hγ hδ) hfin hk1 _
      (extendedLRSCode_isGeneratorMatrix σ hk1 a β γ δ)
  exact (isMSRD_iff_forall_hyperplane_sum_finrank_le hfin hk1 hsys).mp
    (extendedLRSCode_isMSRD (σ := σ) hgen hk2 hk_le hev hγ hδ) H hH

end ExtendedLRSProps

/-! ### 3. Disjoint pseudoregulus linear sets and one-weight MSRD codes -/

section Hilbert90Cyclic

/-- Universe-polymorphic cyclic Hilbert's Theorem 90 via `linearIndependent_monoidHom`. -/
private theorem exists_sigma_div_of_norm_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {x : E} (hx : Algebra.norm F x = 1) : ∃ y : E, y ≠ 0 ∧ σ y * y⁻¹ = x := by
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := F) (M := E)).ne'
  have hd' : Module.finrank F E = d + 1 := hd
  have hord : orderOf σ = d + 1 := by
    rw [← hd', ← IsGalois.card_aut_eq_finrank F E, orderOf_eq_card_of_forall_mem_zpowers hgen]
  have hσm : σ ^ (d + 1) = 1 := hord ▸ pow_orderOf_eq_one σ
  have hNm : truncNorm σ (d + 1) x = 1 := by
    rw [← hd', truncNorm_finrank_eq_algebraMap_norm hgen x, hx, map_one]
  let c : Fin (d + 1) → E := fun j ↦ (truncNorm σ j.1 x)⁻¹
  let ψ : Fin (d + 1) → E →* E := fun j ↦ (σ ^ j.1).toAlgHom.toRingHom.toMonoidHom
  have hli : LinearIndependent E (fun j : Fin (d + 1) ↦ (ψ j : E → E)) :=
    (linearIndependent_monoidHom E E).comp ψ fun i j hij ↦
      ((finCongr hord).symm.trans (finEquivPowers (isOfFinOrder_of_finite σ))).injective
        (Subtype.ext (AlgEquiv.ext fun z ↦ DFunLike.congr_fun hij z))
  have hne_fn : (∑ j : Fin (d + 1), c j • (ψ j : E → E)) ≠ 0 := fun h0 ↦ inv_ne_zero
    (truncNorm_ne_zero σ 0 hx0) (Fintype.linearIndependent_iff.mp hli c h0 ⟨0, by omega⟩)
  obtain ⟨z, hz⟩ : ∃ z : E, (∑ j : Fin (d + 1), c j • (ψ j : E → E)) z ≠ 0 := by
    by_contra hall; push Not at hall; exact hne_fn (funext hall)
  let y : E := ∑ j : Fin (d + 1), c j * (σ ^ j.1) z
  have hy0 : y ≠ 0 := by simpa [y, ψ, Finset.sum_apply] using hz
  have hterm (j : ℕ) : σ (truncNorm σ j x)⁻¹ * (σ ^ (j + 1)) z =
      x * ((truncNorm σ (j + 1) x)⁻¹ * (σ ^ (j + 1)) z) := by
    rw [← mul_assoc, truncNorm_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, map_inv₀]
  have hσy : σ y = x * y := by
    have hlhs : σ y = ∑ j ∈ Finset.range (d + 1), σ (truncNorm σ j x)⁻¹ * (σ ^ (j + 1)) z := by
      dsimp only [y, c]; rw [map_sum, ← Fin.sum_univ_eq_sum_range _ (d + 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, pow_succ', AlgEquiv.mul_apply]
    have hrhs : x * y = ∑ j ∈ Finset.range (d + 1), x * ((truncNorm σ j x)⁻¹ * (σ ^ j) z) := by
      dsimp only [y, c]; rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ (d + 1)]
    rw [hlhs, hrhs, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_congr rfl fun j _ ↦ hterm j, hterm d, hNm, hσm, truncNorm_zero, pow_zero]
  exact ⟨y, hy0, by rw [hσy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩

end Hilbert90Cyclic

section OneWeightDoublyExtended

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

private theorem exists_norm_eq_of_card_sub_one
    {a : Fin (Nat.card F - 1) → E} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Pairwise fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j))
    {lam : E} (hlam : lam ≠ 0) :
    ∃ i : Fin (Nat.card F - 1), Algebra.norm F (a i) = Algebra.norm F lam := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  let fn : Fin (Nat.card F - 1) → Fˣ := fun i ↦
    Units.mk0 (Algebra.norm F (a i)) (Algebra.norm_ne_zero_iff.mpr (ha_ne i))
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card fn).mpr
    ⟨fun _ _ hij ↦ by_contra fun hne ↦ ha_norm hne (congrArg Units.val hij), by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units]⟩).2
    (Units.mk0 (Algebra.norm F lam) (Algebra.norm_ne_zero_iff.mpr hlam))
  exact ⟨i, congrArg Units.val hi⟩

/-- **Disjoint pseudoregulus partition of $1$-dimensional subspaces of $E^2$**: for every
$1$-dimensional $E$-subspace $\mathcal{L} \le E^2$, there is a unique $i$ with
$\dim_F(\mathcal{L} \cap \mathcal{U}_i) = 1$ and $\dim_F(\mathcal{L} \cap \mathcal{U}_j) = 0$
for all $j \ne i$. -/
theorem disjoint_pseudoregulus_inter_eq_one [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {a : Fin (Nat.card F - 1) → E} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Pairwise fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j))
    {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (L : Submodule E (Fin 2 → E)) (hL : Module.finrank E L = 1) :
    ∃! idx : Fin ((Nat.card F - 1) + 2),
      Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ idx ⊓ L.restrictScalars F) = 1 ∧
      ∀ j : Fin ((Nat.card F - 1) + 2), j ≠ idx →
        Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ j ⊓ L.restrictScalars F) = 0 := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hsum_le : ∑ j : Fin ((Nat.card F - 1) + 2),
      Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ j ⊓ L.restrictScalars F) ≤ 1 := by
    let bE := Module.finBasis F E
    have hbound := extendedLRSCode_hyperplane_sum_finrank_le hgen (le_refl 2) (by omega)
      ⟨ha_ne, ha_norm, bE.linearIndependent⟩ hγ hδ L (by omega)
    rwa [bE.span_eq] at hbound
  suffices hex : ∃ idx : Fin ((Nat.card F - 1) + 2),
      1 ≤ Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ idx ⊓ L.restrictScalars F) by
    obtain ⟨idx, hidx_ge⟩ := hex
    have hle_sum := Finset.single_le_sum
      (f := fun j ↦ Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ j ⊓ L.restrictScalars F))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
    obtain ⟨idx', h1, h0⟩ := nat_sum_eq_one_iff (by omega : ∑ j : Fin ((Nat.card F - 1) + 2),
      Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ j ⊓ L.restrictScalars F) = 1)
    exact ⟨idx', ⟨h1, h0⟩, fun y ⟨hy1, _⟩ ↦ by_contra fun hne ↦ by have := h0 y hne; omega⟩
  obtain ⟨v, hvL, hv0⟩ := L.ne_bot_iff.mp (fun hbot ↦ by rw [hbot, finrank_bot] at hL; omega)
  have hpos {idx : Fin ((Nat.card F - 1) + 2)} {w : Fin 2 → E}
      (hwU : w ∈ extLRSSystem σ 2 a ⊤ γ δ idx) (hwL : w ∈ L) (hw0 : w ≠ 0) :
      1 ≤ Module.finrank F ↥(extLRSSystem σ 2 a ⊤ γ δ idx ⊓ L.restrictScalars F) :=
    Nat.pos_of_ne_zero fun h0 ↦ ((extLRSSystem σ 2 a ⊤ γ δ idx ⊓ L.restrictScalars F).ne_bot_iff.mpr
      ⟨w, ⟨hwU, hwL⟩, hw0⟩) (Submodule.finrank_eq_zero.mp h0)
  by_cases hv0_0 : v 0 = 0
  · have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun r ↦ by fin_cases r <;> assumption)
    let idx_inf : Fin ((Nat.card F - 1) + 2) := Fin.natAdd (Nat.card F - 1) 1
    let w : Fin 2 → E := fun r ↦ if r.1 = 1 then δ else 0
    have hwU : w ∈ extLRSSystem σ 2 a ⊤ γ δ idx_inf := by
      rw [show extLRSSystem σ 2 a ⊤ γ δ idx_inf = Submodule.span F {w} by
        simp [extLRSSystem, idx_inf, w]]; exact Submodule.subset_span (Set.mem_singleton w)
    have hw_eq : w = (δ * (v 1)⁻¹) • v := by
      ext r; fin_cases r <;> simp [w, hv0_0, mul_assoc, inv_mul_cancel₀ hv1_ne]
    exact ⟨idx_inf, hpos hwU (hw_eq ▸ L.smul_mem _ hvL)
      (fun h0 ↦ hδ (by simpa [w] using congrFun h0 1))⟩
  · by_cases hv1_0 : v 1 = 0
    · let idx_0 : Fin ((Nat.card F - 1) + 2) := Fin.natAdd (Nat.card F - 1) 0
      let w : Fin 2 → E := fun r ↦ if r.1 = 0 then γ else 0
      have hwU : w ∈ extLRSSystem σ 2 a ⊤ γ δ idx_0 := by
        rw [show extLRSSystem σ 2 a ⊤ γ δ idx_0 = Submodule.span F {w} by
          simp [extLRSSystem, idx_0, w]]; exact Submodule.subset_span (Set.mem_singleton w)
      have hw_eq : w = (γ * (v 0)⁻¹) • v := by
        ext r; fin_cases r <;> simp [w, hv1_0, mul_assoc, inv_mul_cancel₀ hv0_0]
      exact ⟨idx_0, hpos hwU (hw_eq ▸ L.smul_mem _ hvL)
        (fun h0 ↦ hγ (by simpa [w] using congrFun h0 0))⟩
    · let lam : E := v 1 * (v 0)⁻¹
      obtain ⟨i, hi_norm⟩ := exists_norm_eq_of_card_sub_one ha_ne ha_norm
        (mul_ne_zero hv1_0 (inv_ne_zero hv0_0) : lam ≠ 0)
      have hnorm_one : Algebra.norm F (lam * (a i)⁻¹) = 1 := by
        have hmul : Algebra.norm F (lam * (a i)⁻¹) * Algebra.norm F (a i) = Algebra.norm F lam := by
          rw [← map_mul, mul_assoc, inv_mul_cancel₀ (ha_ne i), mul_one]
        exact mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr (ha_ne i))
          (by rw [hmul, ← hi_norm, one_mul])
      obtain ⟨y, hy0, hy_eq⟩ := exists_sigma_div_of_norm_eq_one hgen hnorm_one
      have hlam_y : y * lam = σ y * a i := by
        calc y * lam = y * (lam * (a i)⁻¹ * a i) := by
              rw [mul_assoc, inv_mul_cancel₀ (ha_ne i), mul_one]
          _ = σ y * a i * (y * y⁻¹) := by rw [← hy_eq]; ring
          _ = σ y * a i := by rw [mul_inv_cancel₀ hy0, mul_one]
      let idx_i : Fin ((Nat.card F - 1) + 2) := Fin.castAdd 2 i
      let w : Fin 2 → E := lrsCurveMap σ 2 (a i) y
      have hwU : w ∈ extLRSSystem σ 2 a ⊤ γ δ idx_i := by
        simp only [extLRSSystem, show idx_i.1 < Nat.card F - 1 from i.2, ↓reduceDIte,
          lrsBlockSubspace_def]; exact ⟨y, trivial, rfl⟩
      have hw_eq : w = (y * (v 0)⁻¹) • v := by
        ext r; fin_cases r
        · simp [w, mul_assoc, inv_mul_cancel₀ hv0_0]
        · dsimp only [Fin.mk_one]; rw [show w 1 = σ y * a i by simp [w], ← hlam_y]
          simp only [Pi.smul_apply, smul_eq_mul, lam]; ring
      exact ⟨idx_i, hpos hwU (hw_eq ▸ L.smul_mem _ hvL)
        (fun h0 ↦ hy0 (by simpa [w] using congrFun h0 0))⟩

/-- **$2$-dimensional doubly-extended linearized Reed-Solomon codes are one-weight MSRD**
(constant nonzero weight $(|F| - 1)[E : F] + 1$). -/
theorem doublyExtendedLRSCode_two_isOneWeight_isMSRD [IsGalois F E]
    {σ : E ≃ₐ[F] E} (hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ)
    {a : Fin (Nat.card F - 1) → E} {β : Fin (Module.finrank F E) → E}
    (hev : IsEvaluationPair F a β) {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    let C := doublyExtendedLRSCode σ 2 a β γ δ
    Module.finrank E C = 2 ∧ IsVecSumRankNondegenerate F C ∧ IsMSRD F C ∧
    IsOneWeight F C ((Nat.card F - 1) * Module.finrank F E + 1) := by
  have : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have : FiniteDimensional F E := Module.Finite.of_finite
  intro C
  have hk_le : 2 ≤ (Nat.card F - 1) * Module.finrank F E + 2 := by omega
  have hnd := extendedLRSCode_isVecSumRankNondegenerate σ (by decide : 1 ≤ 2) a hev.2.2 hγ hδ
  refine ⟨extendedLRSCode_finrank (σ := σ) hgen (le_refl 2) hk_le hev hγ hδ, hnd,
    extendedLRSCode_isMSRD (σ := σ) hgen (le_refl 2) hk_le hev hγ hδ, fun c hc hc0 ↦ ?_⟩
  have hG := extendedLRSCode_isGeneratorMatrix σ (by decide : 1 ≤ 2) a β γ δ
  have hc_gen : vecFlatEquiv c ∈ (blockMatrix (extLRSGenMatrix σ 2 a β γ δ)).generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    exact mem_flatCode_iff.mpr (by simpa using hc)
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
  have hv0 : v ≠ 0 := fun h0 ↦ hc0 (vecFlatEquiv.injective
    (by rw [map_zero, ← hv, h0, Matrix.zero_vecMul]))
  have hw := vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd (extLRSGenMatrix σ 2 a β γ δ) hG v
  rw [show vecFlatEquiv.symm (v ᵥ* blockMatrix (extLRSGenMatrix σ 2 a β γ δ)) = c by
    rw [hv, LinearEquiv.symm_apply_apply], sum_extLRSBlockLen] at hw
  have hsys_eq := systemOfGeneratorMatrix_extLRSGenMatrix_eq (F := F) σ 2 a β γ δ
  rw [show Submodule.span F (Set.range β) = ⊤ from Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hev.2.2, Fintype.card_fin])] at hsys_eq
  obtain ⟨idx, ⟨h1, h0⟩, -⟩ := disjoint_pseudoregulus_inter_eq_one hgen hev.1 hev.2.1 hγ hδ
    (TauCeti.orthHyperplane v) (by have := TauCeti.finrank_orthHyperplane_add_one hv0; omega)
  have hsum_one : ∑ i : Fin ((Nat.card F - 1) + 2), Module.finrank F
      ↥(genBlockSubspace F (extLRSGenMatrix σ 2 a β γ δ i) ⊓
        (TauCeti.orthHyperplane v).restrictScalars F) = 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [show genBlockSubspace F (extLRSGenMatrix σ 2 a β γ δ i) =
        extLRSSystem σ 2 a ⊤ γ δ i from congrFun hsys_eq i],
      Finset.sum_eq_single idx (fun j _ hji ↦ h0 j hji) (fun h ↦ absurd (Finset.mem_univ idx) h)]
    exact h1
  rw [hsum_one] at hw; omega

end OneWeightDoublyExtended

section ConcreteGF9Witness

/-- Concrete non-vacuity witness on $\mathbb{F}_9 / \mathbb{F}_3$ ($q = 3, m = 2, t = 2, n = 2,
k = 2, N = 6$), yielding a $2$-dimensional one-weight MSRD code of constant weight $5$. -/
theorem exists_doublyExtendedLRS_oneWeight_msrd_gf9 :
    ∃ (σ : GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2)
      (a : Fin (Nat.card (ZMod 3) - 1) → GaloisField 3 2)
      (β : Fin (Module.finrank (ZMod 3) (GaloisField 3 2)) → GaloisField 3 2),
      (∀ g : Gal(GaloisField 3 2 / ZMod 3), g ∈ Subgroup.zpowers σ) ∧
      IsEvaluationPair (ZMod 3) a β ∧
      Module.finrank (GaloisField 3 2) (doublyExtendedLRSCode σ 2 a β 1 1) = 2 ∧
      IsVecSumRankNondegenerate (ZMod 3) (doublyExtendedLRSCode σ 2 a β 1 1) ∧
      IsMSRD (ZMod 3) (doublyExtendedLRSCode σ 2 a β 1 1) ∧
      IsOneWeight (ZMod 3) (doublyExtendedLRSCode σ 2 a β 1 1) 5 := by
  let F := ZMod 3; let E := GaloisField 3 2; let _ : Fintype E := Fintype.ofFinite E
  let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ := fun g ↦
    ⟨((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose.1,
      ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose_spec⟩
  obtain ⟨u₂, hu₂⟩ := FiniteField.unitsMap_norm_surjective F E (Units.mk0 (2 : F) (by decide))
  let a : Fin (Nat.card F - 1) → E := fun i ↦ if i.1 = 0 then 1 else (u₂ : E)
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ by
    dsimp only [a]; split_ifs; exacts [one_ne_zero, u₂.ne_zero]
  have ha_norm : Pairwise fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j) := fun i j hij ↦ by
    have hcardF : Nat.card F = 3 := Nat.card_zmod 3
    have hi_lt : i.1 < 2 := by have := i.2; omega
    have hj_lt : j.1 < 2 := by have := j.2; omega
    have hn1 : Algebra.norm F (1 : E) = 1 := map_one _
    have hn2 : Algebra.norm F (u₂ : E) = 2 := congrArg Units.val hu₂
    dsimp only [a]; by_cases hi0 : i.1 = 0 <;> by_cases hjj : j.1 = 0
    all_goals try exact absurd (Fin.ext (by omega)) hij
    all_goals simp only [hi0, hjj, ↓reduceIte, hn1, hn2]; decide
  have hev : IsEvaluationPair F a (Module.finBasis F E) :=
    ⟨ha_ne, ha_norm, (Module.finBasis F E).linearIndependent⟩
  have hmain := doublyExtendedLRSCode_two_isOneWeight_isMSRD hgen hev
    (one_ne_zero : (1 : E) ≠ 0) (one_ne_zero : (1 : E) ≠ 0)
  rw [show (Nat.card F - 1) * Module.finrank F E + 1 = 5 by
    rw [Nat.card_zmod 3, GaloisField.finrank 3 two_ne_zero]] at hmain
  exact ⟨σ, a, Module.finBasis F E, hgen, hev, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end ConcreteGF9Witness

end Papers.arxiv_2112_04989
