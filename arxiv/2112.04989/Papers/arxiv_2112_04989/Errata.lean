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

public import Papers.arxiv_2112_04989.ClubConstruction
public import Papers.arxiv_2112_04989.DoublyExtendedLRS1w

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Formalization Notes Counterexamples

Formalization of concrete finite-field counterexamples to three under-hypothesized statements in
Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of one-weight codes in
the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean axioms.

1. **Section 4 evaluation pairs missing `a i ≠ 0` (line 703)**:
   `errata_rawEvaluationPair_lrs_not_msrd_gf4`, `errata_rawEvaluationPair_extendedLRS_not_msrd_gf4`,
   and `errata_rawEvaluationPair_lrs_hyperplane_gf9` show that under `IsRawEvaluationPair`
   ($\mathrm{N}_{q^m/q}(a_i) \ne \mathrm{N}_{q^m/q}(a_j)$ without $a_i \ne 0$), Proposition
   `prop:LRScodes`, Theorem `th:MSRDLRS`, and Theorem `th:RS1w` fail when some $a_i = 0$.
2. **Section 7.1 Corollary `eq:boundt` missing `2 ≤ [E : F]` (line 1248)**:
   `errata_boundt_one_block_degree_one` constructs $C = \mathbb{F}_2^2$ ($q = 2, m = 1, t = 1,
   n = (2), k = 2, d = 1$), a nondegenerate one-weight MSRD $[(2), 2, 1]_{2/2}$ code with
   $t = 1 < 3 = q + 1$.
3. **Section 7.1 Theorem `th:constrNeri` / Lemma `lem:Neriex` condition `a_i ≠ a_j` vs. `i ≠ j`
   (lines 1363, 1378)**:
   `errata_twistedLRS_equal_blocks_gf9` constructs $a = (1, 1) \in (\mathbb{F}_9^\times)^2$ over
   $\mathbb{F}_9 / \mathbb{F}_3$ and $\eta \in \mathbb{F}_9^\times$ with
   $\mathrm{N}(\eta) \notin \langle \mathrm{N}(1) \rangle$, where $a_i \ne a_j \implies
   \mathrm{N}(a_i) \ne \mathrm{N}(a_j)$ holds vacuously, yet `twistedLRSSystem` is not scattered
   and `twistedLRSCode` is not MSRD (failing at $k = 2, t = 2, m = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix TauCeti

section Counterexamples

private theorem X_eq_monomial_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) :
    (OreExtension.X : SkewPoly E σ) = OreExtension.monomial 1 1 := by
  have h := OreExtension.C_mul_X_pow_eq_monomial (σ := σ.toAlgHom) (δ := 0) (1 : E) 1
  rwa [OreExtension.C_one, one_mul, pow_one] at h

private theorem X_mem_skewPolyLt_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) :
    (OreExtension.X : SkewPoly E σ) ∈ skewPolyLtSubmodule E σ 2 := by
  rw [mem_skewPolyLtSubmodule_iff]; intro i hi
  rw [X_eq_monomial_one σ, OreExtension.coeff_monomial, ite_eq_right (by omega)]

private theorem one_mem_skewPolyLt_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) :
    (1 : SkewPoly E σ) ∈ skewPolyLtSubmodule E σ 2 := by
  rw [mem_skewPolyLtSubmodule_iff]; intro i hi
  rw [← OreExtension.C_one, OreExtension.coeff_C, ite_eq_right (by omega)]

private theorem X_coeff_zero {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    (OreExtension.X : SkewPoly E σ).coeff 0 = 0 := by
  rw [X_eq_monomial_one σ, OreExtension.coeff_monomial]; simp

private theorem X_coeff_one {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    (OreExtension.X : SkewPoly E σ).coeff 1 = 1 := by
  rw [X_eq_monomial_one σ, OreExtension.coeff_monomial]; simp

private theorem lrsBlockSubspace_zero_le_orthHyperplane_e1 {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (S : Submodule F E) :
    lrsBlockSubspace σ 2 S 0 ≤ (TauCeti.orthHyperplane ![0, (1 : E)]).restrictScalars F := by
  rintro v ⟨y, -, rfl⟩
  change lrsCurveMap σ 2 0 y ∈ TauCeti.orthHyperplane ![0, (1 : E)]
  rw [TauCeti.mem_orthHyperplane]; simp [dotProduct, Fin.sum_univ_two]

private theorem finrank_lrsBlockSubspace_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) :
    Module.finrank F (lrsBlockSubspace σ 2 (⊤ : Submodule F E) a) = Module.finrank F E := by
  rw [lrsBlockSubspace_def, ← LinearMap.range_eq_map]
  exact LinearMap.finrank_range_of_inj fun x y hxy ↦ by simpa using congrFun hxy 0

/-- **Counterexample 1 ($\mathbb{F}_4 / \mathbb{F}_2$, $t = 1 = q - 1, n = 2, k = 2, a = (0)$)**:
under the literal `IsRawEvaluationPair` definition without $a_i \ne 0$, the linearized Reed-Solomon
code $\mathcal{C}_{2, (0), \beta}$ fails to have dimension $k = 2$ (having dimension $1$) because
$x \in \mathbb{F}_4[x; \sigma]_{< 2}$ lies in $\ker(\mathrm{ev}_{(0), \beta})$. -/
theorem errata_rawEvaluationPair_lrs_not_msrd_gf4 :
    let F := ZMod 2
    let E := GaloisField 2 2
    let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let a : Fin 1 → E := ![0]
    let β : Fin (Module.finrank F E) → E := Module.finBasis F E
    (∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ) ∧
    1 = Nat.card F - 1 ∧
    IsRawEvaluationPair F a β ∧
    Module.finrank E (linearizedRSCode σ 2 a β) = 1 := by
  intro F E σ a β
  have hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ := fun g ↦
    ⟨((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose.1,
      ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose_spec⟩
  have hraw : IsRawEvaluationPair F a β :=
    ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, (Module.finBasis F E).linearIndependent⟩
  have hcard : 1 = Nat.card F - 1 := by rw [Nat.card_zmod 2]
  have hfin_pos : 0 < Module.finrank F E := by rw [GaloisField.finrank 2 two_ne_zero]; decide
  refine ⟨hgen, hcard, hraw, ?_⟩
  let c1 : VecSumRank E (fun _ : Fin 1 ↦ Module.finrank F E) := skewMultiEval σ a β 1
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) ⟨0, hfin_pos⟩
    dsimp only [c1, skewMultiEval_apply, Pi.zero_apply] at hval
    rw [show (1 : SkewPoly E σ) = OreExtension.C 1 from rfl, skewEvalOp_C, one_mul] at hval
    exact (Module.finBasis F E).ne_zero ⟨0, hfin_pos⟩ hval
  have hspan_eq : linearizedRSCode σ 2 a β = Submodule.span E {c1} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨1, one_mem_skewPolyLt_two σ, rfl⟩))
    rintro _ ⟨f, _, rfl⟩
    have hf_eq : skewMultiEval σ a β f = f.coeff 0 • c1 := by
      ext i j; fin_cases i
      dsimp only [Fin.zero_eta, skewMultiEval_apply, Pi.smul_apply, smul_eq_mul, c1, a,
        Matrix.cons_val_zero]
      rw [skewEvalOp_zero_param, show (1 : SkewPoly E σ) = OreExtension.C 1 from rfl,
        skewEvalOp_C, one_mul]
    rw [hf_eq]; exact Submodule.mem_span_singleton.mpr ⟨f.coeff 0, rfl⟩
  rw [hspan_eq, finrank_span_singleton hc1_ne]

/-- **Counterexample 2 ($\mathbb{F}_4 / \mathbb{F}_2$, $t = 1 = q - 1, n = 2, k = 2, N = 4,
a = (0), \gamma = \delta = 1$)**: under `IsRawEvaluationPair`, the doubly-extended code
$\mathcal{C}_{2, (0), \beta}^{1, 1}$ has dimension $k = 2$ and is sum-rank nondegenerate, yet
$f(x) = x$ produces a nonzero codeword of sum-rank weight $1 < 3 = N - k + 1$ while $f(x) = 1$
has sum-rank weight $\ge 2$, refuting both Theorem `th:MSRDLRS` and Theorem `th:RS1w` when
$a_i = 0$. -/
theorem errata_rawEvaluationPair_extendedLRS_not_msrd_gf4 :
    let F := ZMod 2
    let E := GaloisField 2 2
    let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let a : Fin 1 → E := ![0]
    let β : Fin (Module.finrank F E) → E := Module.finBasis F E
    let C := extendedLRSCode σ 2 a β 1 1
    (∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ) ∧
    1 = Nat.card F - 1 ∧
    IsRawEvaluationPair F a β ∧
    Module.finrank E C = 2 ∧
    IsVecSumRankNondegenerate F C ∧
    ¬ IsMSRD F C ∧
    (∀ w, ¬ IsOneWeight F C w) := by
  intro F E σ a β C
  have hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ := fun g ↦
    ⟨((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose.1,
      ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose_spec⟩
  have hraw : IsRawEvaluationPair F a β :=
    ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, (Module.finBasis F E).linearIndependent⟩
  have hcard : 1 = Nat.card F - 1 := by rw [Nat.card_zmod 2]
  have hfinE : Module.finrank F E = 2 := GaloisField.finrank 2 two_ne_zero
  have hnd : IsVecSumRankNondegenerate F C :=
    extendedLRSCode_isVecSumRankNondegenerate σ (by decide : 1 ≤ 2) a hraw.2 one_ne_zero one_ne_zero
  have hinj : Function.Injective
      ((skewExtMultiEval σ 2 a β 1 1).comp (skewPolyLtSubmodule E σ 2).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨f, hf⟩ h0; apply Subtype.ext; ext m
    change f.coeff m = (0 : SkewPoly E σ).coeff m
    rw [OreExtension.coeff_zero]
    rcases m with _ | _ | m
    · have h_at_0 := congrFun (congrFun h0 (Fin.natAdd 1 0)) ⟨0, by simp [extLRSBlockLen_def]⟩
      simpa [skewExtMultiEvalFun_def] using h_at_0
    · have h_at_inf := congrFun (congrFun h0 (Fin.natAdd 1 1)) ⟨0, by simp [extLRSBlockLen_def]⟩
      simpa [skewExtMultiEvalFun_def, skewEvalInfty_def] using h_at_inf
    · exact (mem_skewPolyLtSubmodule_iff σ).mp hf (m + 2) (by omega)
  have hdimC : Module.finrank E C = 2 := by
    rw [show C = LinearMap.range
        ((skewExtMultiEval σ 2 a β 1 1).comp (skewPolyLtSubmodule E σ 2).subtype) by
      rw [LinearMap.range_comp, Submodule.range_subtype]; rfl,
      LinearMap.finrank_range_of_inj hinj, finrank_skewPolyLtSubmodule]
  -- Codeword cX = ev(X) = (0, 0 | 0 | 1) has sum-rank weight 1
  let cX := skewExtMultiEval σ 2 a β 1 1 OreExtension.X
  have hcX_mem : cX ∈ C := ⟨OreExtension.X, X_mem_skewPolyLt_two σ, rfl⟩
  have hcX_blk0 : cX 0 = 0 := by ext j; simp [cX, skewExtMultiEvalFun_def, a]
  have hcX_blk1 : cX 1 = 0 := by
    ext j; dsimp only [cX, skewExtMultiEval_apply, Pi.zero_apply]; rw [skewExtMultiEvalFun_def]
    simp only [Fin.isValue, Fin.val_one, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
      skewEvalOp_zero_param, mul_one, X_coeff_zero σ]
  have hcX_blk2 : cX 2 = fun _ ↦ (1 : E) := by
    ext j; dsimp only [cX, skewExtMultiEval_apply]; rw [skewExtMultiEvalFun_def]
    simp [skewEvalInfty_def, X_coeff_one σ]
  have hcX_ne : cX ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrFun h0 2) ⟨0, by simp [extLRSBlockLen_def]⟩
    rw [hcX_blk2] at hv; exact one_ne_zero hv
  have hcX_wt : vecSumRankWeight F cX = 1 := by
    rw [vecSumRankWeight_def, Fin.sum_univ_three, hcX_blk0, hcX_blk1, hcX_blk2,
      vecRank_zero, vecRank_zero, zero_add, zero_add]
    have heq : (fun _ : Fin (extLRSBlockLen 1 (Module.finrank F E) 2) ↦ (1 : E)) =
        (1 : E) • Pi.single ⟨0, by simp [extLRSBlockLen_def]⟩ (1 : E) := by
      ext j
      have hj0 : j = ⟨0, by simp [extLRSBlockLen_def]⟩ :=
        Fin.ext (by have := j.2; simp [extLRSBlockLen_def] at this; omega)
      subst hj0; simp
    rw [heq, one_smul, vecRank_piSingle_one]
  have hnot_msrd : ¬ IsMSRD F C := fun hmsrd ↦ by
    have hd := hmsrd.2
    rw [hdimC, sum_extLRSBlockLen] at hd
    have hd_val : vecCodeMinDist F C = 3 := by omega
    have hle := vecCodeMinDist_le (F := F) hcX_mem hcX_ne
    rw [hcX_wt, hd_val] at hle; omega
  -- Codeword c1 = ev(1) has sum-rank weight ≥ 2 ≠ 1
  let c1 := skewExtMultiEval σ 2 a β 1 1 1
  have hc1_mem : c1 ∈ C := ⟨1, one_mem_skewPolyLt_two σ, rfl⟩
  have hc1_blk0 : c1 0 = β ∘ Fin.cast (by simp [extLRSBlockLen_def]) := by
    ext j; dsimp only [c1, skewExtMultiEval_apply, Function.comp_apply]
    rw [skewExtMultiEvalFun_def]
    simp only [Fin.isValue, Fin.val_zero, Nat.lt_one_iff, ↓reduceDIte]
    rw [← OreExtension.C_one, skewEvalOp_C, one_mul]; congr 2
  have hc1_wt_ge : 2 ≤ vecSumRankWeight F c1 := by
    rw [vecSumRankWeight_def, Fin.sum_univ_three]
    have hrk0 : vecRank F (c1 0) = 2 := by
      rw [hc1_blk0, vecRank_def]
      have hlen : extLRSBlockLen 1 (Module.finrank F E) 0 = Module.finrank F E := by
        simp [extLRSBlockLen_def]
      have hrng : Set.range (β ∘ Fin.cast hlen) = Set.range β := by
        ext x; simp only [Set.mem_range]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hlen j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast hlen.symm j, by simpa⟩⟩
      rw [hrng, (Module.finBasis F E).span_eq, finrank_top, hfinE]
    omega
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by rw [h0, vecSumRankWeight_zero] at hc1_wt_ge; omega
  refine ⟨hgen, hcard, hraw, hdimC, hnd, hnot_msrd, fun w hw ↦ ?_⟩
  have hw1 := hw cX hcX_mem hcX_ne
  have hw2 := hw c1 hc1_mem hc1_ne
  omega

/-- **Counterexample 3 ($\mathbb{F}_9 / \mathbb{F}_3$, $t = 2 = q - 1, n = 2 = m, k = 2,
a = (1, 0)$)**: with non-vacuously pairwise distinct norms $\mathrm{N}(1) = 1 \ne 0 = \mathrm{N}(0)$
in $\mathbb{F}_3$, `IsRawEvaluationPair` holds and $\dim_{\mathbb{F}_9}(\mathcal{C}_{2, a, \beta}) =
2$, yet for the hyperplane $\mathcal{H} = \{(x_0, 0)\} \le \mathbb{F}_9^2$ one has
$\sum_{i=1}^2 \dim_{\mathbb{F}_3}(\mathcal{U}_i \cap \mathcal{H}) \ge 2 > 1 = k - 1$, refuting
Proposition `prop:LRScodes` (line 724) and the MSRD property of both $\mathcal{C}_{2, a, \beta}$
and $\mathcal{C}_{2, a, \beta}^{1, 1}$ when $a_i = 0$. -/
theorem errata_rawEvaluationPair_lrs_hyperplane_gf9 :
    let F := ZMod 3
    let E := GaloisField 3 2
    let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let a : Fin 2 → E := ![1, 0]
    let β : Fin (Module.finrank F E) → E := Module.finBasis F E
    let H : Submodule E (Fin 2 → E) := TauCeti.orthHyperplane ![0, (1 : E)]
    (∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ) ∧
    2 = Nat.card F - 1 ∧
    IsRawEvaluationPair F a β ∧
    Module.finrank E (linearizedRSCode σ 2 a β) = 2 ∧
    Module.finrank E H + 1 = 2 ∧
    2 ≤ ∑ i : Fin 2, Module.finrank F ↥(lrsBlockSubspace σ 2
      (Submodule.span F (Set.range β)) (a i) ⊓ H.restrictScalars F) ∧
    ¬ IsMSRD F (linearizedRSCode σ 2 a β) ∧
    ¬ IsMSRD F (extendedLRSCode σ 2 a β 1 1) := by
  intro F E σ a β H
  let _ : Fintype E := Fintype.ofFinite E
  have hgen : ∀ g : Gal(E/F), g ∈ Subgroup.zpowers σ := fun g ↦
    ⟨((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose.1,
      ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 g).choose_spec⟩
  have hcard : 2 = Nat.card F - 1 := by rw [Nat.card_zmod 3]
  have hfinE : Module.finrank F E = 2 := GaloisField.finrank 3 two_ne_zero
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = 0 := rfl
  have ha_norm : Pairwise fun i j ↦ Algebra.norm F (a i) ≠ Algebra.norm F (a j) := fun i j hij ↦ by
    have hn1 : Algebra.norm F (1 : E) = 1 := map_one _
    have hn0 : Algebra.norm F (0 : E) = 0 := Algebra.norm_zero (R := F) (S := E)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Algebra.norm F (a 0) ≠ Algebra.norm F (a 1); rw [ha0, ha1, hn1, hn0]; exact one_ne_zero
    · change Algebra.norm F (a 1) ≠ Algebra.norm F (a 0); rw [ha1, ha0, hn0, hn1]; exact zero_ne_one
    · exact absurd rfl hij
  have hraw : IsRawEvaluationPair F a β := ⟨ha_norm, (Module.finBasis F E).linearIndependent⟩
  have hinj_lrs : Function.Injective
      ((skewMultiEval σ a β).comp (skewPolyLtSubmodule E σ 2).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨f, hf⟩ h0; apply Subtype.ext; by_contra hf0
    have hker_le := finrank_skewRootSpace_le hgen hf0
    have hdeg_le : skewDegree f ≤ 1 := (skewDegree_le_iff σ).mpr fun i hi ↦
      (mem_skewPolyLtSubmodule_iff σ).mp hf i (by omega)
    have htop_le : (⊤ : Submodule F E) ≤ skewRootSpace σ f := by
      rw [← (Module.finBasis F E).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj0 := congrFun (congrFun h0 0) j
      simpa [skewMultiEval_apply, ha0] using hj0
    have hdim_le := (Submodule.finrank_mono htop_le).trans (hker_le.trans hdeg_le)
    rw [finrank_top, hfinE] at hdim_le; omega
  have hdim_lrs : Module.finrank E (linearizedRSCode σ 2 a β) = 2 := by
    rw [show linearizedRSCode σ 2 a β =
        LinearMap.range ((skewMultiEval σ a β).comp (skewPolyLtSubmodule E σ 2).subtype) by
      rw [LinearMap.range_comp, Submodule.range_subtype, linearizedRSCode_def],
      LinearMap.finrank_range_of_inj hinj_lrs, finrank_skewPolyLtSubmodule]
  have he1_ne : (![0, (1 : E)] : Fin 2 → E) ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 (1 : Fin 2); exact one_ne_zero hv
  have hH_dim : Module.finrank E H + 1 = 2 := TauCeti.finrank_orthHyperplane_add_one he1_ne
  have hspan_top : Submodule.span F (Set.range β) = ⊤ := (Module.finBasis F E).span_eq
  have hsum_ge : 2 ≤ ∑ i : Fin 2, Module.finrank F ↥(lrsBlockSubspace σ 2
      (Submodule.span F (Set.range β)) (a i) ⊓ H.restrictScalars F) := by
    rw [Fin.sum_univ_two, hspan_top]
    have hleH : lrsBlockSubspace σ 2 (⊤ : Submodule F E) (a 1) ≤ H.restrictScalars F := by
      rw [ha1]; exact lrsBlockSubspace_zero_le_orthHyperplane_e1 (F := F) σ ⊤
    rw [inf_of_le_left hleH, finrank_lrsBlockSubspace_top, hfinE]; omega
  have hnd_lrs := linearizedRSCode_isVecSumRankNondegenerate σ (by decide : 1 ≤ 2) a hraw.2
  have hsys_lrs : IsSumRankSystem F E (fun _ : Fin 2 ↦ Module.finrank F E) 2
      (vecCodeMinDist F (linearizedRSCode σ 2 a β))
      (fun i : Fin 2 ↦ lrsBlockSubspace σ 2 (Submodule.span F (Set.range β)) (a i)) := by
    rw [← systemOfGeneratorMatrix_lrsGenMatrix_eq (F := F) σ 2 a β]
    exact isSumRankSystem_systemOfGeneratorMatrix hnd_lrs hdim_lrs (by decide) _
      (linearizedRSCode_isGeneratorMatrix σ 2 a β)
  have hnot_msrd_lrs : ¬ IsMSRD F (linearizedRSCode σ 2 a β) := fun hmsrd ↦ by
    have hle := (isMSRD_iff_forall_hyperplane_sum_finrank_le hdim_lrs (by decide) hsys_lrs).mp
      hmsrd H hH_dim
    omega
  have hinj_ext : Function.Injective
      ((skewExtMultiEval σ 2 a β 1 1).comp (skewPolyLtSubmodule E σ 2).subtype) := by
    rw [injective_iff_map_eq_zero]; intro ⟨f, hf⟩ h0
    refine hinj_lrs ?_; rw [map_zero]
    ext i j
    have hij := congrFun (congrFun h0 (Fin.castAdd 2 i))
      (Fin.cast (extLRSBlockLen_castAdd 2 (Module.finrank F E) i).symm j)
    dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, skewExtMultiEval_apply,
      Pi.zero_apply] at hij
    rw [skewExtMultiEvalFun_def] at hij
    simp only [Fin.val_castAdd, i.2, ↓reduceDIte] at hij
    dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, skewMultiEval_apply, Pi.zero_apply]
    convert hij using 3; exact Fin.ext rfl
  have hdim_ext : Module.finrank E (extendedLRSCode σ 2 a β 1 1) = 2 := by
    rw [show extendedLRSCode σ 2 a β 1 1 =
        LinearMap.range ((skewExtMultiEval σ 2 a β 1 1).comp (skewPolyLtSubmodule E σ 2).subtype) by
      rw [LinearMap.range_comp, Submodule.range_subtype, extendedLRSCode_def],
      LinearMap.finrank_range_of_inj hinj_ext, finrank_skewPolyLtSubmodule]
  have hnd_ext := extendedLRSCode_isVecSumRankNondegenerate σ (by decide : 1 ≤ 2) a hraw.2
    one_ne_zero one_ne_zero
  have hsys_ext : IsSumRankSystem F E (extLRSBlockLen 2 (Module.finrank F E)) 2
      (vecCodeMinDist F (extendedLRSCode σ 2 a β 1 1))
      (extLRSSystem σ 2 a (Submodule.span F (Set.range β)) 1 1) := by
    rw [← systemOfGeneratorMatrix_extLRSGenMatrix_eq (F := F) σ 2 a β 1 1]
    exact isSumRankSystem_systemOfGeneratorMatrix hnd_ext hdim_ext (by decide) _
      (extendedLRSCode_isGeneratorMatrix σ (by decide) a β 1 1)
  have hnot_msrd_ext : ¬ IsMSRD F (extendedLRSCode σ 2 a β 1 1) := fun hmsrd ↦ by
    have hle := (isMSRD_iff_forall_hyperplane_sum_finrank_le hdim_ext (by decide) hsys_ext).mp
      hmsrd H hH_dim
    have h1_ge : 2 ≤ Module.finrank F ↥(extLRSSystem σ 2 a
        (Submodule.span F (Set.range β)) 1 1 ⟨1, by omega⟩ ⊓ H.restrictScalars F) := by
      have hsys1 : extLRSSystem σ 2 a (Submodule.span F (Set.range β)) 1 1 ⟨1, by omega⟩ =
          lrsBlockSubspace σ 2 ⊤ (a 1) := by simp [extLRSSystem_def, hspan_top]
      have hleH : lrsBlockSubspace σ 2 (⊤ : Submodule F E) (a 1) ≤ H.restrictScalars F := by
        rw [ha1]; exact lrsBlockSubspace_zero_le_orthHyperplane_e1 (F := F) σ ⊤
      rw [hsys1, inf_of_le_left hleH, finrank_lrsBlockSubspace_top, hfinE]
    have h_single := Finset.single_le_sum
      (f := fun idx : Fin (2 + 2) ↦ Module.finrank F ↥(extLRSSystem σ 2 a
        (Submodule.span F (Set.range β)) 1 1 idx ⊓ H.restrictScalars F))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (2 + 2)))
    omega
  exact ⟨hgen, hcard, hraw, hdim_lrs, hH_dim, hsum_ge, hnot_msrd_lrs, hnot_msrd_ext⟩

/-- **Counterexample 4 ($\mathbb{F}_2 / \mathbb{F}_2$, $m = 1, t = 1 < 3 = q + 1$)**:
when $m = [E : F] = 1$, the full space $C = \mathbb{F}_2^2$ (with $1$-block length vector
$\mathbf{n} = (2)$) is a nondegenerate one-weight MSRD $[(2), 2, 1]_{2/2}$ code associated with the
$[(2), 2, 1]_{2/2}$ system $\mathcal{U} = (\mathbb{F}_2^2)$, violating the unqualified lower bound
$q + 1 \le t$ of Corollary 7.2 (`eq:boundt`, line 1248). -/
theorem errata_boundt_one_block_degree_one :
    let F := ZMod 2
    let n : Fin 1 → ℕ := ![2]
    let U : Fin 1 → Submodule F (Fin 2 → F) := fun _ ↦ ⊤
    let C : Submodule F (VecSumRank F n) := ⊤
    Module.finrank F F = 1 ∧
    IsSumRankSystem F F n 2 1 U ∧
    IsVecSumRankNondegenerate F C ∧
    Module.finrank F C = 2 ∧
    vecCodeMinDist F C = 1 ∧
    IsOneWeight F C 1 ∧
    IsMSRD F C ∧
    1 < Fintype.card F + 1 := by
  intro F n U C
  have hm : Module.finrank F F = 1 := Module.finrank_self F
  have hdim : ∀ i : Fin 1, Module.finrank F (U i) = n i := fun i ↦ by
    fin_cases i; dsimp [U, n]; rw [finrank_top, Module.finrank_fin_fun]
  have hspan_top : (⨆ i : Fin 1, Submodule.span F (U i : Set (Fin 2 → F))) = ⊤ := by
    rw [eq_top_iff]; intro x _
    exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Submodule.mem_top))
  have h_sum_H : ∀ H : Submodule F (Fin 2 → F), Module.finrank F H + 1 = 2 →
      ∑ i : Fin 1, Module.finrank F ↥(U i ⊓ H.restrictScalars F) = 1 := fun H hH ↦ by
    have h1 : Module.finrank F H = 1 := by omega
    rw [Fin.sum_univ_one]
    change Module.finrank F ↥((⊤ : Submodule F (Fin 2 → F)) ⊓ H) = 1
    rwa [top_inf_eq]
  have he0 : (![1, 0] : Fin 2 → F) ≠ 0 := by decide
  have hsys : IsSumRankSystem F F n 2 1 U := by
    refine (isSumRankSystem_def U).mpr ⟨by decide, hdim, hspan_top,
      ⟨TauCeti.orthHyperplane ![1, 0], TauCeti.finrank_orthHyperplane_add_one he0, ?_⟩,
      fun H hH ↦ ?_⟩
    · rw [h_sum_H _ (TauCeti.finrank_orthHyperplane_add_one he0)]; rfl
    · rw [h_sum_H H hH]; rfl
  have hnd : IsVecSumRankNondegenerate F C := by
    intro i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    rw [vecCodeSupport_def, eq_top_iff]; intro v _
    have hv_sum : v = ∑ j : Fin (n 0), v j • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    refine Submodule.mem_iSup_of_mem (fun _ k ↦ if k.1 = j.1 then (1 : F) else 0) ?_
    refine Submodule.mem_iSup_of_mem (Submodule.mem_top) ?_
    change Pi.single j (1 : F) ∈ vecBlockSupport F (fun k ↦ if k.1 = j.1 then (1 : F) else 0)
    have heq : (fun k : Fin (n 0) ↦ if k.1 = j.1 then (1 : F) else 0) = Pi.single j (1 : F) :=
      funext fun k ↦ by simp [Pi.single_apply, Fin.ext_iff]
    rw [heq, mem_vecBlockSupport_iff]
    intro g hg; simpa [dotProduct, Pi.single_apply] using hg
  have hfinC : Module.finrank F C = 2 := by
    simp only [C, finrank_top]
    rw [Module.finrank_pi_fintype, Fin.sum_univ_one, Module.finrank_fin_fun]
    rfl
  have hwt_one : ∀ c : VecSumRank F n, c ≠ 0 → vecSumRankWeight F c = 1 := fun c hc ↦ by
    have hc0 : c 0 ≠ 0 := fun h ↦ hc (funext fun i ↦ by fin_cases i; exact h)
    rw [vecSumRankWeight_def, Fin.sum_univ_one, vecRank_def]
    have hpos : 0 < Module.finrank F (Submodule.span F (Set.range (c 0))) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (by
        rw [ne_eq, Submodule.span_eq_bot]; push Not
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hc0
        exact ⟨c 0 j, Set.mem_range_self j, hj⟩))
    have hle1 : Module.finrank F (Submodule.span F (Set.range (c 0))) ≤ 1 := by
      simpa using Submodule.finrank_le (Submodule.span F (Set.range (c 0)))
    omega
  have hcne : C ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]; intro h0
    have h1 := h0 (fun _ _ ↦ (1 : F)) (Submodule.mem_top)
    exact one_ne_zero (congrFun (congrFun h1 0) ⟨0, by decide⟩)
  have hmin : vecCodeMinDist F C = 1 := by
    obtain ⟨c₀, _, hc₀0, hwt⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hcne
    rw [← hwt, hwt_one c₀ hc₀0]
  have h1w : IsOneWeight F C 1 := fun c _ hc0 ↦ hwt_one c hc0
  have hmsrd : IsMSRD F C := by
    rw [isMSRD_def, hfinC, hmin]
    refine ⟨by decide, by simp [n]⟩
  exact ⟨hm, hsys, hnd, hfinC, hmin, h1w, hmsrd, by decide⟩

/-- **Counterexample 5 ($\mathbb{F}_9 / \mathbb{F}_3$, $t = 2, m = 2, a = (1, 1)$)**:
under the literal condition "$a_i \ne a_j \implies \mathrm{N}(a_i) \ne \mathrm{N}(a_j)$" in
Theorem `th:constrNeri` (line 1363) and Lemma `lem:Neriex` (line 1378), taking $a = (1, 1)$ and
$\eta \in \mathbb{F}_9^\times$ with $\mathrm{N}(\eta) = 2 \notin \langle \mathrm{N}(1) \rangle =
\{1\}$ satisfies all hypotheses vacuously, yet `twistedLRSSystem` has multi-weight $2$ at points
of $L_{\mathcal{U}_0}$ (not scattered) and `twistedLRSCode` has minimum weight $\le 2 < 3 = t m - 1$
(not MSRD). -/
theorem errata_twistedLRS_equal_blocks_gf9 :
    let F := ZMod 3
    let E := GaloisField 3 2
    let σ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let a : Fin 2 → E := ![1, 1]
    let ha0 : ∀ i : Fin 2, a i ≠ 0 := fun i ↦ by fin_cases i <;> exact one_ne_zero
    let γ : Module.Basis (Fin 2) F E :=
      Module.finBasisOfFinrankEq F E (GaloisField.finrank 3 (by decide : 2 ≠ 0))
    ∃ η : E, η ≠ 0 ∧
      Algebra.norm F η ∉ (((↑) : Fˣ → F) '' (normSubgroup F a ha0 : Set Fˣ)) ∧
      (∀ i j : Fin 2, a i ≠ a j → Algebra.norm F (a i) ≠ Algebra.norm F (a j)) ∧
      ¬ IsScatteredMultiLinearSet E (twistedLRSSystem σ a η) ∧
      ¬ IsMSRD F (twistedLRSCode σ a γ η) := by
  classical
  intro F E σ a ha0 γ
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have hsurj : Function.Surjective (Units.map (Algebra.norm F (S := E))) :=
    FiniteField.unitsMap_norm_surjective F E
  obtain ⟨ηu, hηu⟩ := hsurj (Units.mk0 (2 : F) (by decide))
  refine ⟨(ηu : E), ηu.ne_zero, ?_, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> exact absurd rfl hij, ?_, ?_⟩
  · rintro ⟨w, hw_mem, hw_eq⟩
    have hnorm_bot : normSubgroup F a ha0 ≤ ⊥ := by
      rw [normSubgroup_def, Subgroup.closure_le]
      rintro x ⟨i, rfl⟩
      have hai : a i = 1 := by fin_cases i <;> rfl
      ext; simp [hai, map_one]
    have hw1 : (w : F) = 1 := congrArg Units.val (Subgroup.mem_bot.mp (hnorm_bot hw_mem))
    have hη2 : Algebra.norm F (ηu : E) = (2 : F) := congrArg Units.val hηu
    rw [hη2, hw1] at hw_eq
    exact (by decide : (2 : F) ≠ 1) hw_eq.symm
  · intro hsc
    have hv0 : twistedLRSSubspaceMap σ (ηu : E) (a 0) 1 ≠ 0 := fun h ↦
      one_ne_zero (twistedLRSSubspaceMap_injective σ (ηu : E) (ha0 0)
        (h.trans (map_zero _).symm))
    let P := Projectivization.mk E (twistedLRSSubspaceMap σ (ηu : E) (a 0) 1) hv0
    have hwt0 : 1 ≤ Projectivization.linearSetWeight E (twistedLRSSystem σ a (ηu : E) 0) P :=
      (Projectivization.linearSetWeight_pos_iff_mem_linearSet _ P).mpr ⟨_, ⟨1, rfl⟩, hv0, rfl⟩
    have hU_eq : twistedLRSSystem σ a (ηu : E) 1 = twistedLRSSystem σ a (ηu : E) 0 := rfl
    have hle1 := hsc P
    rw [multiLinearSetWeight_def, Fin.sum_univ_two, hU_eq] at hle1
    omega
  · intro hmsrd
    have hnorm1 : Algebra.norm F (-1 : E) = 1 := by
      have hm2 : Module.finrank F E = 2 := GaloisField.finrank 3 (by decide : 2 ≠ 0)
      rw [show (-1 : E) = algebraMap F E (-1) by simp, Algebra.norm_algebraMap, hm2]
      decide
    have h1_eta : 1 + (ηu : E) ≠ 0 := fun h ↦ by
      have heta : (ηu : E) = -1 := eq_neg_of_add_eq_zero_right h
      have hn : Algebra.norm F (ηu : E) = (2 : F) := congrArg Units.val hηu
      rw [heta, hnorm1] at hn
      exact (by decide : (1 : F) ≠ 2) hn
    let b := twistedLRSBasis σ ha0 γ (ηu : E)
    let x : Fin 2 → E := ![1, -(1 + (ηu : E))]
    let c : VecSumRank E (fun _ : Fin 2 ↦ 2) :=
      fun i j ↦ x 0 * ((b i j : Fin 2 → E) 0) + x 1 * ((b i j : Fin 2 → E) 1)
    have hc_eq_sum : c = x 0 • (fun i j ↦ (b i j : Fin 2 → E) 0) +
        x 1 • (fun i j ↦ (b i j : Fin 2 → E) 1) := rfl
    have hc_mem : c ∈ twistedLRSCode σ a γ (ηu : E) := by
      rw [twistedLRSCode_eq_codeOfSystemBasis σ ha0 γ (ηu : E), codeOfSystemBasis_def, hc_eq_sum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    let evalX : E →ₗ[F] E :=
      { toFun := fun y ↦ y - (1 + (ηu : E)) * σ y + (ηu : E) * σ (σ y)
        map_add' := fun y z ↦ by simp only [map_add]; ring
        map_smul' := fun r y ↦ by
          rw [map_smul σ r y, map_smul σ r (σ y)]
          simp only [RingHom.id_apply, Algebra.smul_def]; ring }
    have hc_eval (i j : Fin 2) : c i j = evalX (γ j) := by
      have hbi : (b i j : Fin 2 → E) = twistedLRSSubspaceMap σ (ηu : E) (a i) (γ j) := rfl
      have hai : a i = 1 := by fin_cases i <;> rfl
      change x 0 * (b i j : Fin 2 → E) 0 + x 1 * (b i j : Fin 2 → E) 1 = _
      rw [hbi, hai]
      change (1 : E) * (γ j + σ (σ (γ j)) * (ηu : E) * (1 * σ 1)) +
          (-(1 + (ηu : E))) * (1 * σ (γ j)) = _
      simp only [evalX, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one]
      ring
    have hc_at_one : evalX 1 = 0 := by
      simp only [evalX, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one]; ring
    have hcard_F : Fintype.card F = 3 := ZMod.card 3
    have hcard_E : Fintype.card E = 9 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E), hcard_F,
        GaloisField.finrank 3 (by decide : 2 ≠ 0)]
      norm_num
    have hsigma_pow (y : E) : σ y = y ^ 3 := by
      change y ^ Fintype.card F = y ^ 3
      rw [hcard_F]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h_all (y : E) : evalX y = 0 := by
        have hy : y = ∑ j : Fin 2, γ.repr y j • γ j := (γ.sum_repr y).symm
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, ← hc_eval 0 j, hc0]
        simp
      have hex_notin : ∃ y : E, σ y ≠ y := by
        by_contra! hall
        let P : Polynomial E := Polynomial.X ^ 3 - Polynomial.X
        have hdeg : P.natDegree = 3 := Polynomial.natDegree_X_pow_sub_X (by decide)
        have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
        have huniv_sub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := fun z _ ↦ by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
          have hz3 : z ^ 3 = z := by rw [← hsigma_pow z]; exact hall z
          simp [P, hz3]
        have hle3 : Fintype.card E ≤ 3 := by
          calc Fintype.card E = (Finset.univ : Finset E).card := rfl
            _ ≤ P.roots.toFinset.card := Finset.card_le_card huniv_sub
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ = 3 := hdeg
        omega
      obtain ⟨y, hy⟩ := hex_notin
      have hssy : σ (σ y) = y := by
        have h9 : y ^ 9 = y := by rw [← hcard_E]; exact FiniteField.pow_card y
        rw [hsigma_pow, hsigma_pow, ← pow_mul]; norm_num; exact h9
      have hev := h_all y
      dsimp only [evalX, LinearMap.coe_mk, AddHom.coe_mk] at hev
      rw [hssy] at hev
      have hmul : (1 + (ηu : E)) * (y - σ y) = 0 := by linear_combination hev
      rcases mul_eq_zero.mp hmul with h10 | hdiff
      · exact h1_eta h10
      · exact hy (sub_eq_zero.mp hdiff).symm
    have hrk_le (i : Fin 2) : vecRank F (c i) ≤ 1 := by
      have hr1 : γ.repr 1 0 • c i 0 + γ.repr 1 1 • c i 1 = 0 := by
        have h0 := hc_at_one
        have h1 : (1 : E) = γ.repr 1 0 • γ 0 + γ.repr 1 1 • γ 1 := by
          rw [← Fin.sum_univ_two (f := fun j ↦ γ.repr 1 j • γ j), γ.sum_repr]
        conv_lhs at h0 => rw [h1, map_add, map_smul, map_smul]
        simpa [hc_eval] using h0
      have hr_ne : γ.repr 1 0 ≠ 0 ∨ γ.repr 1 1 ≠ 0 := by
        by_contra h0; push Not at h0
        have hrepr : γ.repr (1 : E) = 0 := Finsupp.ext fun j ↦ by fin_cases j <;> simp [h0]
        exact one_ne_zero (γ.repr.injective (by simp [hrepr]))
      rw [vecRank_def]
      rcases hr_ne with h0 | h1
      · have hc0_eq : c i 0 = -(((γ.repr 1 0)⁻¹ * γ.repr 1 1) • c i 1) := by
          have hs := congrArg ((γ.repr 1 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hr1)
          simpa [smul_smul, inv_mul_cancel₀ h0, smul_neg] using hs
        have hsub : Submodule.span F (Set.range (c i)) ≤ Submodule.span F {c i 1} := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
          · rw [hc0_eq]
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          · exact Submodule.subset_span rfl
        exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card {c i 1}).trans (by simp))
      · have hc1_eq : c i 1 = -(((γ.repr 1 1)⁻¹ * γ.repr 1 0) • c i 0) := by
          have hs := congrArg ((γ.repr 1 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hr1)
          simpa [smul_smul, inv_mul_cancel₀ h1, smul_neg] using hs
        have hsub : Submodule.span F (Set.range (c i)) ≤ Submodule.span F {c i 0} := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
          · exact Submodule.subset_span rfl
          · rw [hc1_eq]
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card {c i 0}).trans (by simp))
    have hwt_le : vecSumRankWeight F c ≤ 2 := by
      rw [vecSumRankWeight_def, Fin.sum_univ_two]
      have h0 := hrk_le 0; have h1 := hrk_le 1; omega
    obtain ⟨_, hd_eq⟩ := (isMSRD_def (twistedLRSCode σ a γ (ηu : E))).mp hmsrd
    have hle2 : Module.finrank E (twistedLRSCode σ a γ (ηu : E)) ≤ 2 := by
      rw [twistedLRSCode_eq_codeOfSystemBasis σ ha0 γ (ηu : E), codeOfSystemBasis_def,
        ← Fintype.range_linearCombination]
      simpa [Module.finrank_fin_fun] using
        (Fintype.linearCombination E
          (fun r : Fin 2 ↦ fun i j ↦ ((b i j : Fin 2 → E) r))).finrank_range_le
    have hsum : (∑ _i : Fin 2, (2 : ℕ)) = 4 := by decide
    have hmin_le := vecCodeMinDist_le (F := F) hc_mem hc_ne
    omega

end Counterexamples
end Papers.arxiv_2112_04989
