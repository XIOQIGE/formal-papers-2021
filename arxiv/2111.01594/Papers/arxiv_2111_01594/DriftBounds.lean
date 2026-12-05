module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.CoordCalculus
public import Papers.arxiv_2111_01594.InteractionWeights
public import Papers.arxiv_2111_01594.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Smoothness and Scaling Bounds for Drift and Moment Tensors

Smoothness (`C^∞`) of the heterogeneous drift vector field $f^{(n)}$ and moment rate tensors
$Q^{(n)}$ and $R^{(n)}$, binary-corner jump sign factorization for Lemma E.2, multilinear
coordinate-derivative identities, and $n$-independent partial derivative scaling bounds up to
fourth order on `simplexHull n S` from Appendix E of Allmeier and Gast
(`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation.contDiff_channelFlux`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.contDiff_drift`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.contDiff_covTensor`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.contDiff_thirdMomentTensor`: `C^∞` smoothness
  of channel fluxes, drift, covariance tensor, and third-moment tensor.
* `Papers.arxiv_2111_01594.abs_binaryState_sub_eq`,
  `HeterogeneousPopulation.sum_configRate_mul_abs_sq_eq_abs_covTensor`,
  `HeterogeneousPopulation.sum_configRate_mul_abs_cube_eq_abs_thirdMomentTensor`:
  exact binary-corner sign factorization identities.
* `Papers.arxiv_2111_01594.driftDerivConst`, `Papers.arxiv_2111_01594.covDerivConst`,
  `Papers.arxiv_2111_01594.thirdMomentConst` and uniform partial-derivative bounds for `drift`,
  `covTensor`, and `thirdMomentTensor` on `simplexHull n S` (Appendix E.1, E.2, and E.4).

## Formalization Notes

None in this module (pairwise coordinate formulas and errata counterexamples live in
`Papers/arxiv_2111_01594/PairwiseFormulas.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace Papers.arxiv_2111_01594

open Set

/-! ### 1. Smoothness of Channel Fluxes, Drift, and Moment Tensors -/

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Every transition `channelFlux` is smooth (`C^∞`) on $\mathbb{R}^{n \times |\mathcal{S}|}$. -/
theorem contDiff_channelFlux [Fintype S] (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (κ : Fin d → Fin n) (s s' : Fin d → S) :
    ContDiff ℝ ∞ (M.channelFlux κ s s') := by
  have heq : M.channelFlux κ s s' =
      fun x : Fin n × S → ℝ ↦
        ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s') * ∏ a : Fin d, x (κ a, s a) := by
    ext x
    exact M.channelFlux_def κ s s' x
  rw [heq]
  exact contDiff_const.mul (contDiff_prod fun a _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) (κ a, s a))

/-- Each coordinate component `x ↦ M.drift x i` is smooth (`C^∞`). -/
theorem contDiff_drift_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (i : Fin n × S) :
    ContDiff ℝ ∞ (fun x ↦ M.drift x i) := by
  have heq : (fun x ↦ M.drift x i) =
      fun x ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i := by
    ext x
    exact M.drift_apply x i
  rw [heq]
  exact ContDiff.sum fun d _ ↦ ContDiff.sum fun κ _ ↦ ContDiff.sum fun s _ ↦
    ContDiff.sum fun s' _ ↦ (M.contDiff_channelFlux κ s s').mul contDiff_const

/-- The drift vector field `M.drift` is smooth (`C^∞`). -/
theorem contDiff_drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    ContDiff ℝ ∞ M.drift :=
  contDiff_pi.mpr fun i ↦ M.contDiff_drift_apply i

/-- Every entry `x ↦ M.covTensor x i j` of $Q^{(n)}$ is smooth (`C^∞`). -/
theorem contDiff_covTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (i j : Fin n × S) :
    ContDiff ℝ ∞ (fun x ↦ M.covTensor x i j) := by
  have heq : (fun x ↦ M.covTensor x i j) =
      fun x ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j := by
    ext x
    exact M.covTensor_def x i j
  rw [heq]
  exact ContDiff.sum fun d _ ↦ ContDiff.sum fun κ _ ↦ ContDiff.sum fun s _ ↦
    ContDiff.sum fun s' _ ↦
      ((M.contDiff_channelFlux κ s s').mul contDiff_const).mul contDiff_const

/-- Every entry `x ↦ M.thirdMomentTensor x i j u` of $R^{(n)}$ is smooth (`C^∞`). -/
theorem contDiff_thirdMomentTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (i j u : Fin n × S) :
    ContDiff ℝ ∞ (fun x ↦ M.thirdMomentTensor x i j u) := by
  have heq : (fun x ↦ M.thirdMomentTensor x i j u) =
      fun x ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j *
          channelDisp κ s s' u := by
    ext x
    exact M.thirdMomentTensor_def x i j u
  rw [heq]
  exact ContDiff.sum fun d _ ↦ ContDiff.sum fun κ _ ↦ ContDiff.sum fun s _ ↦
    ContDiff.sum fun s' _ ↦
      (((M.contDiff_channelFlux κ s s').mul contDiff_const).mul contDiff_const).mul contDiff_const

end HeterogeneousPopulation

/-! ### 2. Binary-Corner Sign Factorization for Jump Moment Tensors -/

/-- At any binary configuration `binaryState cfg`, the jump increment
`binaryState cfg' i - binaryState cfg i` has constant sign `-1` if `cfg i.1 = i.2` and `+1`
otherwise, independent of the target configuration `cfg'`
(Appendix E.2). -/
theorem abs_binaryState_sub_eq {n : ℕ} {S : Type*} [DecidableEq S]
    (cfg cfg' : Fin n → S) (i : Fin n × S) :
    |binaryState cfg' i - binaryState cfg i| =
      (if cfg i.1 = i.2 then -1 else 1) * (binaryState cfg' i - binaryState cfg i) := by
  rw [binaryState_apply, binaryState_apply]
  split_ifs <;> norm_num

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Exact identity $\sum_{\mathrm{cfg}'} K_{\mathrm{cfg}, \mathrm{cfg}'}
|X'_i - X_i|\,|X'_j - X_j| = |Q_{i, j}(X)|$ at any binary state
$X = \mathrm{binaryState}(\mathrm{cfg})$ (Appendix E.2). -/
theorem sum_configRate_mul_abs_sq_eq_abs_covTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) (i j : Fin n × S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j|)) =
      |M.covTensor (binaryState cfg) i j| := by
  let σ : Fin n × S → ℝ := fun p ↦ if cfg p.1 = p.2 then -1 else 1
  have hσ_abs : ∀ p, |σ p| = 1 := fun p ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hnn : 0 ≤ ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j|) :=
    Finset.sum_nonneg fun cfg' _ ↦ mul_nonneg (M.configRate_nonneg cfg cfg')
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hfactor : (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j|)) =
      (σ i * σ j) * M.covTensor (binaryState cfg) i j := by
    rw [← M.sum_configRate_mul_sq_eq_covTensor cfg i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cfg' _ ↦ ?_
    rw [abs_binaryState_sub_eq cfg cfg' i, abs_binaryState_sub_eq cfg cfg' j]
    dsimp [σ]
    ring
  calc (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j|))
      = |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j|)| :=
        (abs_of_nonneg hnn).symm
    _ = |(σ i * σ j) * M.covTensor (binaryState cfg) i j| := by rw [hfactor]
    _ = |M.covTensor (binaryState cfg) i j| := by
        rw [abs_mul, abs_mul, hσ_abs i, hσ_abs j, one_mul, one_mul]

/-- Exact identity $\sum_{\mathrm{cfg}'} K_{\mathrm{cfg}, \mathrm{cfg}'}
|X'_i - X_i|\,|X'_j - X_j|\,|X'_u - X_u| = |R_{i, j, u}(X)|$ at any binary state
$X = \mathrm{binaryState}(\mathrm{cfg})$ (Appendix E.2). -/
theorem sum_configRate_mul_abs_cube_eq_abs_thirdMomentTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) (i j u : Fin n × S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j| *
        |binaryState cfg' u - binaryState cfg u|)) =
      |M.thirdMomentTensor (binaryState cfg) i j u| := by
  let σ : Fin n × S → ℝ := fun p ↦ if cfg p.1 = p.2 then -1 else 1
  have hσ_abs : ∀ p, |σ p| = 1 := fun p ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hnn : 0 ≤ ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j| *
        |binaryState cfg' u - binaryState cfg u|) :=
    Finset.sum_nonneg fun cfg' _ ↦ mul_nonneg (M.configRate_nonneg cfg cfg')
      (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  have hfactor : (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j| *
        |binaryState cfg' u - binaryState cfg u|)) =
      (σ i * σ j * σ u) * M.thirdMomentTensor (binaryState cfg) i j u := by
    rw [← M.sum_configRate_mul_cube_eq_thirdMomentTensor cfg i j u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cfg' _ ↦ ?_
    rw [abs_binaryState_sub_eq cfg cfg' i, abs_binaryState_sub_eq cfg cfg' j,
      abs_binaryState_sub_eq cfg cfg' u]
    dsimp [σ]
    ring
  calc (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j| *
            |binaryState cfg' u - binaryState cfg u|))
      = |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (|binaryState cfg' i - binaryState cfg i| * |binaryState cfg' j - binaryState cfg j| *
            |binaryState cfg' u - binaryState cfg u|)| :=
        (abs_of_nonneg hnn).symm
    _ = |(σ i * σ j * σ u) * M.thirdMomentTensor (binaryState cfg) i j u| := by rw [hfactor]
    _ = |M.thirdMomentTensor (binaryState cfg) i j u| := by
        rw [abs_mul, abs_mul, abs_mul, hσ_abs i, hσ_abs j, hσ_abs u]
        ring

end HeterogeneousPopulation

/-! ### 3. Multilinear Object-Derivative Identities -/

private theorem coordPartial_finset_prod_notMem {n d : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    (I : Finset (Fin d)) (κ : Fin d → Fin n) (s₀ : Fin d → S) (i : Fin n × S)
    (hi : ∀ a ∈ I, (κ a, s₀ a) ≠ i) :
    coordPartial i (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) = fun _ ↦ 0 := by
  let _ := Fintype.ofFinite S
  induction I using Finset.induction_on with
  | empty =>
    ext x
    simp
  | @insert b I hb ih =>
    ext x
    have hfun : (fun y : Fin n × S → ℝ ↦ ∏ a ∈ insert b I, y (κ a, s₀ a)) =
        fun y ↦ y (κ b, s₀ b) * ∏ a ∈ I, y (κ a, s₀ a) := by
      ext y
      exact Finset.prod_insert hb
    have hd1 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ y (κ b, s₀ b)) x :=
      (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) (κ b, s₀ b)).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) x :=
      (contDiff_prod (n := ∞) fun a _ ↦
        contDiff_apply ℝ (fun _ ↦ ℝ) (κ a, s₀ a)).differentiable (by simp) x
    have hbi : (κ b, s₀ b) ≠ i := hi b (Finset.mem_insert_self b I)
    have hI0 := congrFun (ih fun a ha ↦ hi a (Finset.mem_insert_of_mem ha)) x
    rw [hfun, coordPartial_mul i hd1 hd2, coordPartial_eval,
      ite_eq_right_iff.mpr (fun h ↦ (hbi h).elim), hI0, zero_mul, mul_zero, add_zero]

private theorem coordPartial_finset_prod_mem {n d : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    {I : Finset (Fin d)} {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) {i : Fin n × S} {a₀ : Fin d} (ha₀ : a₀ ∈ I)
    (hi : (κ a₀, s₀ a₀) = i) :
    coordPartial i (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) =
      fun y ↦ ∏ a ∈ I.erase a₀, y (κ a, s₀ a) := by
  let _ := Fintype.ofFinite S
  ext x
  have hfun : (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) =
      fun y ↦ y (κ a₀, s₀ a₀) * ∏ a ∈ I.erase a₀, y (κ a, s₀ a) := by
    ext y
    exact (Finset.mul_prod_erase I (fun a ↦ y (κ a, s₀ a)) ha₀).symm
  have hd1 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ y (κ a₀, s₀ a₀)) x :=
    (contDiff_apply (n := ∞) ℝ (fun _ ↦ ℝ) (κ a₀, s₀ a₀)).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I.erase a₀, y (κ a, s₀ a)) x :=
    (contDiff_prod (n := ∞) fun a _ ↦
      contDiff_apply ℝ (fun _ ↦ ℝ) (κ a, s₀ a)).differentiable (by simp) x
  have herase : ∀ a ∈ I.erase a₀, (κ a, s₀ a) ≠ i := by
    intro a ha heq
    have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    exact hne (hκ ((congrArg Prod.fst heq).trans (congrArg Prod.fst hi.symm)))
  have h0 := congrFun (coordPartial_finset_prod_notMem (I.erase a₀) κ s₀ i herase) x
  rw [hfun, coordPartial_mul i hd1 hd2, coordPartial_eval,
    ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), h0, one_mul, mul_zero, add_zero]

private theorem iteratedCoordPartial_finset_prod_dichotomy {n d : ℕ} {S : Type*}
    [Finite S] [DecidableEq S] {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) (I : Finset (Fin d)) (is : List (Fin n × S)) :
    iteratedCoordPartial is (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) = (fun _ ↦ 0) ∨
      ∃ J ⊆ I, (∀ u ∈ is, ∃ a ∈ I \ J, (κ a, s₀ a) = u) ∧
        (is.map Prod.fst).Nodup ∧
        iteratedCoordPartial is (fun y : Fin n × S → ℝ ↦ ∏ a ∈ I, y (κ a, s₀ a)) =
          fun y ↦ ∏ a ∈ J, y (κ a, s₀ a) := by
  induction is with
  | nil =>
    exact Or.inr ⟨I, Finset.Subset.rfl, by simp, List.nodup_nil, rfl⟩
  | cons i is ih =>
    rcases ih with hzero | ⟨J, hJI, hcov, hnd, heq⟩
    · left
      rw [iteratedCoordPartial_cons, hzero]
      ext x
      simp
    · by_cases hmem : ∃ a ∈ J, (κ a, s₀ a) = i
      · rcases hmem with ⟨a₀, ha₀, hi⟩
        right
        refine ⟨J.erase a₀, (Finset.erase_subset a₀ J).trans hJI, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu_is
          · exact ⟨a₀, Finset.mem_sdiff.mpr ⟨hJI ha₀, Finset.notMem_erase a₀ J⟩, hi⟩
          · rcases hcov u hu_is with ⟨a, ha, hau⟩
            exact ⟨a, Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp ha).1,
                fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.erase_subset a₀ J h)⟩, hau⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          rintro hi_mem
          rcases List.mem_map.mp hi_mem with ⟨u, hu_is, hu_fst⟩
          rcases hcov u hu_is with ⟨a, ha_sdiff, hau⟩
          have hka : κ a = κ a₀ := by
            calc κ a = u.1 := congrArg Prod.fst hau
              _ = i.1 := hu_fst
              _ = κ a₀ := (congrArg Prod.fst hi).symm
          exact (Finset.mem_sdiff.mp ha_sdiff).2 (hκ hka ▸ ha₀)
        · rw [iteratedCoordPartial_cons, heq]
          exact coordPartial_finset_prod_mem hκ s₀ ha₀ hi
      · left
        push Not at hmem
        rw [iteratedCoordPartial_cons, heq]
        exact coordPartial_finset_prod_notMem J κ s₀ i hmem

/-- For an injective object tuple `κ`, an iterated coordinate partial derivative of the multilinear
monomial $\prod_{a=1}^d y_{(\kappa_a, s_{0, a})}$ vanishes whenever two differentiation directions
act on the same object (`¬ (is.map Prod.fst).Nodup`) or some differentiation object lies outside
`Set.range κ` (Appendix E.1 & E.4). -/
theorem iteratedCoordPartial_prod_eq_zero {n d : ℕ} {S : Type*} [Finite S] [DecidableEq S]
    {κ : Fin d → Fin n} (hκ : Function.Injective κ) (s₀ : Fin d → S)
    {is : List (Fin n × S)}
    (h : ¬ (is.map Prod.fst).Nodup ∨ ∃ u ∈ is, u.1 ∉ Set.range κ)
    (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s₀ a)) x = 0 := by
  rcases iteratedCoordPartial_finset_prod_dichotomy hκ s₀ Finset.univ is with hzero |
    ⟨J, _, hcov, hnd, _⟩
  · exact congrFun hzero x
  · rcases h with hnot_nd | ⟨u, hu, hu_range⟩
    · exact absurd hnd hnot_nd
    · rcases hcov u hu with ⟨a, _, hau⟩
      exact absurd ⟨a, congrArg Prod.fst hau⟩ hu_range

/-- Repeat-object vanishing of `iteratedCoordPartial` on a multilinear interaction monomial. -/
theorem iteratedCoordPartial_prod_eq_zero_of_not_nodup {n d : ℕ} {S : Type*}
    [Finite S] [DecidableEq S] {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) {is : List (Fin n × S)} (hnd : ¬ (is.map Prod.fst).Nodup)
    (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s₀ a)) x = 0 :=
  iteratedCoordPartial_prod_eq_zero hκ s₀ (Or.inl hnd) x

/-- Support-exclusion vanishing of `iteratedCoordPartial` on a multilinear interaction monomial. -/
theorem iteratedCoordPartial_prod_eq_zero_of_notMem_range {n d : ℕ} {S : Type*}
    [Finite S] [DecidableEq S] {κ : Fin d → Fin n} (hκ : Function.Injective κ)
    (s₀ : Fin d → S) {is : List (Fin n × S)} (hu : ∃ u ∈ is, u.1 ∉ Set.range κ)
    (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s₀ a)) x = 0 :=
  iteratedCoordPartial_prod_eq_zero hκ s₀ (Or.inr hu) x

/-- On `simplexHull n S`, every iterated coordinate partial derivative of a multilinear interaction
monomial with injective `κ` has absolute value at most `1`. -/
theorem abs_iteratedCoordPartial_prod_le_one {n d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {κ : Fin d → Fin n} (hκ : Function.Injective κ) (s₀ : Fin d → S)
    (is : List (Fin n × S)) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s₀ a)) x| ≤ 1 := by
  rcases iteratedCoordPartial_finset_prod_dichotomy hκ s₀ Finset.univ is with hzero |
    ⟨J, _, _, _, heq⟩
  · have h0 := congrFun hzero x
    change |iteratedCoordPartial is (fun y ↦ ∏ a ∈ Finset.univ, y (κ a, s₀ a)) x| ≤ 1
    rw [h0]
    norm_num
  · have hJ := congrFun heq x
    change |iteratedCoordPartial is (fun y ↦ ∏ a ∈ Finset.univ, y (κ a, s₀ a)) x| ≤ 1
    rw [hJ, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun a _ ↦ abs_apply_le_one_of_mem_simplexHull hx (κ a, s₀ a)

/-! ### 4. Uniform Scaling Bounds for Drift and Moment Tensor Partial Derivatives -/

/-- Population-size-independent scaling constant
$\bar{r}\, d_{\max}^{m + 2}\, |\mathcal{S}|^{2 d_{\max}}$ bounding $m$-th order partial derivatives
of `HeterogeneousPopulation.drift` on `simplexHull n S` (Appendix E.1). -/
def driftDerivConst (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) : ℝ :=
  rBar * (dMax : ℝ) ^ (m + 2) * (Fintype.card S : ℝ) ^ (2 * dMax)

/-- Definitional expansion of `driftDerivConst`. -/
theorem driftDerivConst_def (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) :
    driftDerivConst S dMax rBar m =
      rBar * (dMax : ℝ) ^ (m + 2) * (Fintype.card S : ℝ) ^ (2 * dMax) := rfl

/-- Nonnegativity of `driftDerivConst` when `0 ≤ rBar`. -/
theorem driftDerivConst_nonneg (S : Type*) [Fintype S] (dMax : ℕ) {rBar : ℝ}
    (hrBar : 0 ≤ rBar) (m : ℕ) :
    0 ≤ driftDerivConst S dMax rBar m := by
  rw [driftDerivConst_def]
  positivity

/-- Population-size-independent scaling constant
$\bar{r}\, d_{\max}^{m + 3}\, |\mathcal{S}|^{2 d_{\max}}$ bounding $m$-th order partial derivatives
of `HeterogeneousPopulation.covTensor` on `simplexHull n S` (Appendix E.2 & E.4). -/
def covDerivConst (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) : ℝ :=
  rBar * (dMax : ℝ) ^ (m + 3) * (Fintype.card S : ℝ) ^ (2 * dMax)

/-- Definitional expansion of `covDerivConst`. -/
theorem covDerivConst_def (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) (m : ℕ) :
    covDerivConst S dMax rBar m =
      rBar * (dMax : ℝ) ^ (m + 3) * (Fintype.card S : ℝ) ^ (2 * dMax) := rfl

/-- Nonnegativity of `covDerivConst` when `0 ≤ rBar`. -/
theorem covDerivConst_nonneg (S : Type*) [Fintype S] (dMax : ℕ) {rBar : ℝ}
    (hrBar : 0 ≤ rBar) (m : ℕ) :
    0 ≤ covDerivConst S dMax rBar m := by
  rw [covDerivConst_def]
  positivity

/-- Population-size-independent scaling constant
$\bar{r}\, d_{\max}^4\, |\mathcal{S}|^{2 d_{\max}}$ bounding
`HeterogeneousPopulation.thirdMomentTensor` on `simplexHull n S`
(Appendix E.2). -/
def thirdMomentConst (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) : ℝ :=
  rBar * (dMax : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ (2 * dMax)

/-- Definitional expansion of `thirdMomentConst`. -/
theorem thirdMomentConst_def (S : Type*) [Fintype S] (dMax : ℕ) (rBar : ℝ) :
    thirdMomentConst S dMax rBar =
      rBar * (dMax : ℝ) ^ 4 * (Fintype.card S : ℝ) ^ (2 * dMax) := rfl

/-- Nonnegativity of `thirdMomentConst` when `0 ≤ rBar`. -/
theorem thirdMomentConst_nonneg (S : Type*) [Fintype S] (dMax : ℕ) {rBar : ℝ}
    (hrBar : 0 ≤ rBar) :
    0 ≤ thirdMomentConst S dMax rBar := by
  rw [thirdMomentConst_def]
  positivity

private theorem iteratedCoordPartial_channelSum_eq {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (Δ : {d : ℕ} → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ)
    (is : List (Fin n × S)) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is
      (fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y * Δ κ s s') x =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
          iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x := by
  rw [iteratedCoordPartial_sum is (Finset.Icc 1 dMax) (fun d _ ↦
    ContDiff.sum fun κ _ ↦ ContDiff.sum fun s _ ↦ ContDiff.sum fun s' _ ↦
      (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun κ _ ↦
    ContDiff.sum fun s _ ↦ ContDiff.sum fun s' _ ↦
      (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun s _ ↦
    ContDiff.sum fun s' _ ↦ (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [iteratedCoordPartial_sum is Finset.univ (fun s' _ ↦
    (M.contDiff_channelFlux κ s s').mul contDiff_const)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hflux : (fun y ↦ M.channelFlux κ s s' y * Δ κ s s') =
      fun y ↦ ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
        ∏ a : Fin d, y (κ a, s a) := by
    ext y
    rw [M.channelFlux_def]
    ring
  rw [hflux, iteratedCoordPartial_const_mul]

private theorem iteratedCoordPartial_channelSum_eq_zero_of_not_nodup {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    (Δ : {d : ℕ} → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ)
    {is : List (Fin n × S)} (hnd : ¬ (is.map Prod.fst).Nodup) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is
      (fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y * Δ κ s s') x = 0 := by
  rw [iteratedCoordPartial_channelSum_eq]
  refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun κ _ ↦
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
  by_cases hκ : Function.Injective κ
  · rw [iteratedCoordPartial_prod_eq_zero_of_not_nodup hκ s hnd x, mul_zero]
  · rw [M.rate_of_not_injective hκ s s', mul_zero, zero_mul, zero_mul]

private theorem abs_iteratedCoordPartial_channelSum_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    (hS : Nonempty S) {A₀ : Finset (Fin n)} (hA₀ : A₀.Nonempty)
    (Δ : {d : ℕ} → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ)
    (hΔ_zero : ∀ {d : ℕ} {κ : Fin d → Fin n} (s s' : Fin d → S),
      (¬ ∀ a ∈ A₀, a ∈ Set.range κ) → Δ κ s s' = 0)
    (hΔ_le : ∀ {d : ℕ} {κ : Fin d → Fin n}, Function.Injective κ →
      ∀ s s' : Fin d → S, |Δ κ s s'| ≤ 1)
    {is : List (Fin n × S)} {c : ℕ}
    (hc : (A₀ ∪ (is.map Prod.fst).toFinset).card ≤ c)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |iteratedCoordPartial is
      (fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y * Δ κ s s') x| ≤
      (rBar * (dMax : ℝ) ^ (c + 1) * (Fintype.card S : ℝ) ^ (2 * dMax)) *
        (1 / (n : ℝ) ^ ((A₀ ∪ (is.map Prod.fst).toFinset).card - 1)) := by
  let A : Finset (Fin n) := A₀ ∪ (is.map Prod.fst).toFinset
  rcases hA₀ with ⟨a₀, ha₀⟩
  have hn_pos : 0 < n := Fin.pos a₀
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hS_one : (1 : ℝ) ≤ (Fintype.card S : ℝ) :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr hS)
  by_cases hdMax : dMax = 0
  · subst hdMax
    rw [iteratedCoordPartial_channelSum_eq]
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, abs_zero]
    positivity
  · have hdMax_one : (1 : ℝ) ≤ (dMax : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hdMax)
    rw [iteratedCoordPartial_channelSum_eq]
    have hd_bound : ∀ d ∈ Finset.Icc 1 dMax,
        |∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
          ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
            iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x| ≤
          (rBar * (dMax : ℝ) ^ c * (Fintype.card S : ℝ) ^ (2 * dMax)) *
            (1 / (n : ℝ) ^ (A.card - 1)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_le : d ≤ dMax := (Finset.mem_Icc.mp hd).2
      let K := Finset.univ.filter fun κ : Fin d → Fin n ↦ ∀ a ∈ A, a ∈ Set.range κ
      have hfilter : (∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
            ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
              iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x) =
          ∑ κ ∈ K, ∑ s : Fin d → S, ∑ s' : Fin d → S,
            ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
              iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x := by
        rw [← Finset.sum_subset (Finset.subset_univ K)]
        intro κ _ hκK
        rw [Finset.mem_filter] at hκK
        push Not at hκK
        rcases hκK (Finset.mem_univ κ) with ⟨a, haA, ha_not⟩
        rcases Finset.mem_union.mp haA with haA₀ | ha_is
        · refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
          rw [hΔ_zero s s' (fun h ↦ ha_not (h a haA₀)), mul_zero, zero_mul]
        · refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
          by_cases hκ : Function.Injective κ
          · rcases List.mem_toFinset.mp ha_is with hmem_map
            rcases List.mem_map.mp hmem_map with ⟨u, hu_is, rfl⟩
            rw [iteratedCoordPartial_prod_eq_zero_of_notMem_range hκ s ⟨u, hu_is, ha_not⟩ x,
              mul_zero]
          · rw [M.rate_of_not_injective hκ s s', mul_zero, zero_mul, zero_mul]
      rw [hfilter]
      have hterm : ∀ κ ∈ K, ∀ s s' : Fin d → S,
          |((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
            iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x| ≤
          rBar * (1 / (n : ℝ) ^ (d - 1)) := by
        intro κ _ s s'
        by_cases hκ : Function.Injective κ
        · have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
          have hinv : 1 / ((d : ℝ) * (n : ℝ) ^ (d - 1)) ≤ 1 / (n : ℝ) ^ (d - 1) := by
            have hle : (n : ℝ) ^ (d - 1) ≤ (d : ℝ) * (n : ℝ) ^ (d - 1) := by
              simpa using mul_le_mul_of_nonneg_right hdR (by positivity : 0 ≤ (n : ℝ) ^ (d - 1))
            exact one_div_le_one_div_of_le (by positivity) hle
          have hrate : |M.rate d κ s s'| ≤ rBar := by
            rw [abs_of_nonneg (M.rate_nonneg d κ s s')]
            exact hM d κ s s'
          have h1 : |1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))| * |M.rate d κ s s'| ≤
              (1 / (n : ℝ) ^ (d - 1)) * rBar := by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul hinv hrate (abs_nonneg _) (by positivity)
          have h2 : |Δ κ s s'| *
              |iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x| ≤ 1 := by
            calc |Δ κ s s'| * |iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|
                ≤ 1 * 1 := mul_le_mul (hΔ_le hκ s s')
                  (abs_iteratedCoordPartial_prod_le_one hκ s is hx) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
                iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|
              = (|1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))| * |M.rate d κ s s'|) *
                  (|Δ κ s s'| *
                    |iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|) := by
                rw [abs_mul, abs_mul, abs_mul, mul_assoc]
            _ ≤ ((1 / (n : ℝ) ^ (d - 1)) * rBar) * 1 :=
                mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
            _ = rBar * (1 / (n : ℝ) ^ (d - 1)) := by ring
        · rw [M.rate_of_not_injective hκ s s', mul_zero, zero_mul, zero_mul, abs_zero]
          positivity
      have hss' : ∀ κ ∈ K,
          |∑ s : Fin d → S, ∑ s' : Fin d → S,
            ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
              iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x| ≤
            (rBar * (Fintype.card S : ℝ) ^ (2 * d)) * (1 / (n : ℝ) ^ (d - 1)) := by
        intro κ hκK
        calc |∑ s : Fin d → S, ∑ s' : Fin d → S,
                ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
                  iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|
            ≤ ∑ s : Fin d → S, ∑ s' : Fin d → S, rBar * (1 / (n : ℝ) ^ (d - 1)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun s' _ ↦ hterm κ hκK s s'))
          _ = ((Fintype.card S : ℝ) ^ d * (Fintype.card S : ℝ) ^ d) *
              (rBar * (1 / (n : ℝ) ^ (d - 1))) := by
              simp [Fintype.card_pi, mul_assoc]
          _ = (rBar * (Fintype.card S : ℝ) ^ (2 * d)) * (1 / (n : ℝ) ^ (d - 1)) := by
              rw [← pow_add, ← two_mul]; ring
      have hcov_sum := sum_inv_pow_filter_subset_range_le (n := n) (A := A) hd1
        ⟨a₀, Finset.mem_union_left _ ha₀⟩
      have hd_pow : (d : ℝ) ^ A.card ≤ (dMax : ℝ) ^ c := by
        calc (d : ℝ) ^ A.card ≤ (d : ℝ) ^ c :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hd1) hc
          _ ≤ (dMax : ℝ) ^ c :=
              pow_le_pow_left₀ (Nat.cast_nonneg d) (Nat.cast_le.mpr hd_le) c
      have hS_pow : (Fintype.card S : ℝ) ^ (2 * d) ≤ (Fintype.card S : ℝ) ^ (2 * dMax) :=
        pow_le_pow_right₀ hS_one (by omega)
      calc |∑ κ ∈ K, ∑ s : Fin d → S, ∑ s' : Fin d → S,
              ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
                iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|
          ≤ ∑ κ ∈ K, (rBar * (Fintype.card S : ℝ) ^ (2 * d)) * (1 / (n : ℝ) ^ (d - 1)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hss')
        _ = (rBar * (Fintype.card S : ℝ) ^ (2 * d)) * ∑ _κ ∈ K, (1 / (n : ℝ) ^ (d - 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (rBar * (Fintype.card S : ℝ) ^ (2 * d)) *
            ((d : ℝ) ^ A.card / (n : ℝ) ^ (A.card - 1)) :=
            mul_le_mul_of_nonneg_left hcov_sum (by positivity)
        _ = rBar * ((Fintype.card S : ℝ) ^ (2 * d) * (d : ℝ) ^ A.card) *
            (1 / (n : ℝ) ^ (A.card - 1)) := by ring
        _ ≤ rBar * ((Fintype.card S : ℝ) ^ (2 * dMax) * (dMax : ℝ) ^ c) *
            (1 / (n : ℝ) ^ (A.card - 1)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hS_pow hd_pow (by positivity) (by positivity)) hrBar)
              (by positivity)
        _ = (rBar * (dMax : ℝ) ^ c * (Fintype.card S : ℝ) ^ (2 * dMax)) *
            (1 / (n : ℝ) ^ (A.card - 1)) := by ring
    calc |∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
            ((1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * Δ κ s s') *
              iteratedCoordPartial is (fun y ↦ ∏ a : Fin d, y (κ a, s a)) x|
        ≤ ∑ _d ∈ Finset.Icc 1 dMax,
            (rBar * (dMax : ℝ) ^ c * (Fintype.card S : ℝ) ^ (2 * dMax)) *
              (1 / (n : ℝ) ^ (A.card - 1)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd_bound)
      _ = ((Finset.Icc 1 dMax).card : ℝ) *
          ((rBar * (dMax : ℝ) ^ c * (Fintype.card S : ℝ) ^ (2 * dMax)) *
            (1 / (n : ℝ) ^ (A.card - 1))) := by simp
      _ = (rBar * (dMax : ℝ) ^ (c + 1) * (Fintype.card S : ℝ) ^ (2 * dMax)) *
          (1 / (n : ℝ) ^ (A.card - 1)) := by
          have hcard : (Finset.Icc 1 dMax).card = dMax := by
            rw [Nat.card_Icc]; omega
          rw [hcard, pow_succ]
          ring

private theorem abs_iteratedCoordPartial_drift_le {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    (k : Fin n) (s₀ : S) (is : List (Fin n × S))
    (hnd : (is.map Prod.fst).Nodup) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |iteratedCoordPartial is (fun y ↦ M.drift y (k, s₀)) x| ≤
      driftDerivConst S dMax rBar is.length *
        (if k ∈ (is.map Prod.fst).toFinset then 1 / (n : ℝ) ^ (is.length - 1)
         else 1 / (n : ℝ) ^ is.length) := by
  have hcard_le : (({k} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card ≤ is.length + 1 := by
    calc (({k} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card
        ≤ ({k} : Finset (Fin n)).card + (is.map Prod.fst).toFinset.card := Finset.card_union_le _ _
      _ = 1 + is.length := by
          rw [Finset.card_singleton, List.toFinset_card_of_nodup hnd, List.length_map]
      _ = is.length + 1 := Nat.add_comm 1 is.length
  have hmain := abs_iteratedCoordPartial_channelSum_le M hM hrBar ⟨s₀⟩
    (Finset.singleton_nonempty k)
    (fun κ s s' ↦ channelDisp κ s s' (k, s₀))
    (fun s s' hcov ↦ channelDisp_eq_zero_of_notMem_range s s' (p := (k, s₀))
      (fun hk ↦ hcov fun a ha ↦ Finset.mem_singleton.mp ha ▸ hk))
    (fun hκ s s' ↦ abs_channelDisp_le_one hκ s s' (k, s₀))
    hcard_le hx
  have hcard_eq : (({k} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card - 1 =
      if k ∈ (is.map Prod.fst).toFinset then is.length - 1 else is.length := by
    rw [Finset.singleton_union k]
    split_ifs with hk
    · rw [Finset.insert_eq_of_mem hk, List.toFinset_card_of_nodup hnd, List.length_map]
    · rw [Finset.card_insert_of_notMem hk, List.toFinset_card_of_nodup hnd, List.length_map,
        Nat.add_sub_cancel]
  have hdr : (fun y ↦ M.drift y (k, s₀)) =
      fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y * channelDisp κ s s' (k, s₀) := by
    ext y; exact M.drift_apply y (k, s₀)
  rw [hdr, driftDerivConst_def]
  refine hmain.trans_eq ?_
  rw [hcard_eq]
  split_ifs <;> rfl

private theorem abs_iteratedCoordPartial_drift_le_any {n dMax : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (M : HeterogeneousPopulation n S dMax)
    {rBar : ℝ} (hM : M.IsRateBounded rBar) (hrBar : 0 ≤ rBar)
    (k : Fin n) (s₀ : S) (is : List (Fin n × S))
    {P : Prop} [Decidable P] (hP : k ∈ (is.map Prod.fst).toFinset ↔ P)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |iteratedCoordPartial is (fun y ↦ M.drift y (k, s₀)) x| ≤
      driftDerivConst S dMax rBar is.length *
        (if P then 1 / (n : ℝ) ^ (is.length - 1) else 1 / (n : ℝ) ^ is.length) := by
  by_cases hnd : (is.map Prod.fst).Nodup
  · refine (abs_iteratedCoordPartial_drift_le M hM hrBar k s₀ is hnd hx).trans_eq ?_
    congr 1
    by_cases hmem : k ∈ (is.map Prod.fst).toFinset
    · simp [hmem, hP.mp hmem]
    · simp [hmem, mt hP.mpr hmem]
  · have hdr : (fun y ↦ M.drift y (k, s₀)) =
        fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ st : Fin d → S, ∑ st' : Fin d → S,
          M.channelFlux κ st st' y * channelDisp κ st st' (k, s₀) := by
      ext y; exact M.drift_apply y (k, s₀)
    rw [hdr, iteratedCoordPartial_channelSum_eq_zero_of_not_nodup M _ hnd x, abs_zero]
    refine mul_nonneg (driftDerivConst_nonneg S dMax hrBar is.length) ?_
    split_ifs <;> positivity

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- First partial derivative bound on `M.drift`:
$\left|\frac{\partial f_{(k, s)}}{\partial x_u}(x)\right| \le C_1 c^k_{u_1}$ on
`simplexHull n S` (Appendix E.1, proof of Lemma E.1). -/
theorem abs_coordPartial_drift_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k : Fin n) (s : S) (u : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial u (fun y ↦ M.drift y (k, s)) x| ≤
      driftDerivConst S dMax rBar 1 * interactionWeight k u.1 := by
  have h := abs_iteratedCoordPartial_drift_le M hM hrBar k s [u] (by simp) hx
  simpa [interactionWeight_def] using h

/-- Second partial derivative bound on `M.drift`:
$\left|\frac{\partial^2 f_{(k, s)}}{\partial x_v \partial x_u}(x)\right| \le C_2 / n$ if
$u_1 = k \lor v_1 = k$ and $C_2 / n^2$ otherwise on `simplexHull n S` (Appendix E.1). -/
theorem abs_coordPartial2_drift_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k : Fin n) (s : S) (u v : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial v (coordPartial u (fun y ↦ M.drift y (k, s))) x| ≤
      driftDerivConst S dMax rBar 2 *
        (if u.1 = k ∨ v.1 = k then 1 / (n : ℝ) else 1 / (n : ℝ) ^ 2) := by
  simpa using abs_iteratedCoordPartial_drift_le_any M hM hrBar k s [v, u]
    (P := u.1 = k ∨ v.1 = k) (by simp; tauto) hx

/-- Third partial derivative bound on `M.drift`:
$\left|\frac{\partial^3 f_{(k, s)}}{\partial x_w \partial x_v \partial x_u}(x)\right| \le
C_3 / n^2$ if $u_1 = k \lor v_1 = k \lor w_1 = k$ and $C_3 / n^3$ otherwise on `simplexHull n S`
(Appendix E.1). -/
theorem abs_coordPartial3_drift_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k : Fin n) (s : S) (u v w : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial w (coordPartial v (coordPartial u (fun y ↦ M.drift y (k, s)))) x| ≤
      driftDerivConst S dMax rBar 3 *
        (if u.1 = k ∨ v.1 = k ∨ w.1 = k then 1 / (n : ℝ) ^ 2 else 1 / (n : ℝ) ^ 3) := by
  simpa using abs_iteratedCoordPartial_drift_le_any M hM hrBar k s [w, v, u]
    (P := u.1 = k ∨ v.1 = k ∨ w.1 = k) (by simp; tauto) hx

/-- Fourth partial derivative bound on `M.drift`:
$\left|\frac{\partial^4 f_{(k, s)}}{\partial x_l \partial x_w \partial x_v \partial x_u}(x)\right|
\le C_4 / n^3$ if $u_1 = k \lor v_1 = k \lor w_1 = k \lor l_1 = k$ and $C_4 / n^4$ otherwise on
`simplexHull n S` (Appendix E.1). -/
theorem abs_coordPartial4_drift_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k : Fin n) (s : S) (u v w l : Fin n × S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial l (coordPartial w (coordPartial v (coordPartial u
        (fun y ↦ M.drift y (k, s))))) x| ≤
      driftDerivConst S dMax rBar 4 *
        (if u.1 = k ∨ v.1 = k ∨ w.1 = k ∨ l.1 = k then 1 / (n : ℝ) ^ 3
         else 1 / (n : ℝ) ^ 4) := by
  simpa using abs_iteratedCoordPartial_drift_le_any M hM hrBar k s [l, w, v, u]
    (P := u.1 = k ∨ v.1 = k ∨ w.1 = k ∨ l.1 = k) (by simp; tauto) hx

private theorem covTensor_eq_channelSum [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (k₁ k₂ : Fin n) (s₁ s₂ : S) :
    (fun y ↦ M.covTensor y (k₁, s₁) (k₂, s₂)) =
      fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' y *
          (channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂)) := by
  ext y
  rw [M.covTensor_def]
  exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _

private theorem abs_iteratedCoordPartial_covTensor_le_aux [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k₁ k₂ : Fin n) (s₁ s₂ : S) (is : List (Fin n × S))
    (hcard : (({k₁, k₂} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card ≤ is.length + 2)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |iteratedCoordPartial is (fun y ↦ M.covTensor y (k₁, s₁) (k₂, s₂)) x| ≤
      covDerivConst S dMax rBar is.length *
        (1 / (n : ℝ) ^ ((({k₁, k₂} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card - 1)) := by
  rw [covTensor_eq_channelSum, covDerivConst_def]
  exact abs_iteratedCoordPartial_channelSum_le M hM hrBar ⟨s₁⟩ ⟨k₁, by simp⟩
    (fun κ s s' ↦ channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂))
    (fun {d} {κ} s s' hcov ↦ by
      by_cases hk₁ : k₁ ∈ Set.range κ
      · have hk₂ : k₂ ∉ Set.range κ := fun hk₂ ↦ hcov fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha2
          · exact hk₁
          · exact Finset.mem_singleton.mp ha2 ▸ hk₂
        rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₂, s₂)) hk₂, mul_zero]
      · rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₁, s₁)) hk₁, zero_mul])
    (fun {d} {κ} hκ s s' ↦ by
      rw [abs_mul]
      simpa using mul_le_mul (abs_channelDisp_le_one hκ s s' (k₁, s₁))
        (abs_channelDisp_le_one hκ s s' (k₂, s₂)) (abs_nonneg _) zero_le_one)
    (is := is) hcard hx

/-- Zeroth-order bound $|Q_{(k_1, s_1), (k_2, s_2)}(x)| \le C_0 c^{k_1}_{k_2}$ on `simplexHull n S`
(Appendix E.2). -/
theorem abs_covTensor_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k₁ k₂ : Fin n) (s₁ s₂ : S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |M.covTensor x (k₁, s₁) (k₂, s₂)| ≤
      covDerivConst S dMax rBar 0 * interactionWeight k₁ k₂ := by
  have h := abs_iteratedCoordPartial_covTensor_le_aux M hM hrBar k₁ k₂ s₁ s₂ []
    (by simpa using Finset.card_le_two) hx
  simpa [interactionWeight_eq_inv_pow] using h

/-- First partial derivative bound
$\left|\frac{\partial Q_{(k_1, s_1), (k_2, s_2)}}{\partial x_{(k_3, s_3)}}(x)\right| \le
C_1 c_{k_1, k_2, k_3}$ on `simplexHull n S` (Appendix E.4, proof of Lemma E.4). -/
theorem abs_coordPartial_covTensor_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k₁ k₂ k₃ : Fin n) (s₁ s₂ s₃ : S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial (k₃, s₃) (fun y ↦ M.covTensor y (k₁, s₁) (k₂, s₂)) x| ≤
      covDerivConst S dMax rBar 1 * tripleInteractionWeight k₁ k₂ k₃ := by
  have hset : ({k₁, k₂} : Finset (Fin n)) ∪ ([(k₃, s₃)].map Prod.fst).toFinset =
      {k₁, k₂, k₃} := by
    ext a; simp
  have h := abs_iteratedCoordPartial_covTensor_le_aux M hM hrBar k₁ k₂ s₁ s₂ [(k₃, s₃)]
    (by rw [hset]; exact Finset.card_le_three) hx
  rw [hset] at h
  simpa [tripleInteractionWeight_eq_inv_pow] using h

/-- Same-object second partial derivative of `M.covTensor` vanishes identically:
$\frac{\partial^2 Q_{(k_1, s_1), (k_2, s_2)}}{\partial x_{(k_3, s_4)} \partial x_{(k_3, s_3)}}(x)
= 0$ (Appendix E.4). -/
theorem coordPartial2_covTensor_eq_zero_of_eq [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax)
    (k₁ k₂ k₃ : Fin n) (s₁ s₂ s₃ s₄ : S) (x : Fin n × S → ℝ) :
    coordPartial (k₃, s₄)
      (coordPartial (k₃, s₃) (fun y ↦ M.covTensor y (k₁, s₁) (k₂, s₂))) x = 0 := by
  rw [covTensor_eq_channelSum]
  exact iteratedCoordPartial_channelSum_eq_zero_of_not_nodup M _
    (is := [(k₃, s₄), (k₃, s₃)]) (by simp) x

/-- Distinct-object second partial derivative bound on `M.covTensor` ($k_3 \ne k_4$):
$\left|\frac{\partial^2 Q_{(k_1, s_1), (k_2, s_2)}}{\partial x_{(k_4, s_4)}
\partial x_{(k_3, s_3)}}(x)\right| \le C_2 \cdot \mathrm{quadInteractionWeight}(k_1, k_2, k_3, k_4)$
on `simplexHull n S` (Appendix E.4, proof of Lemma E.4). -/
theorem abs_coordPartial2_covTensor_le_of_ne [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k₁ k₂ : Fin n) {k₃ k₄ : Fin n} (_h34 : k₃ ≠ k₄)
    (s₁ s₂ s₃ s₄ : S) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |coordPartial (k₄, s₄)
      (coordPartial (k₃, s₃) (fun y ↦ M.covTensor y (k₁, s₁) (k₂, s₂))) x| ≤
      covDerivConst S dMax rBar 2 * quadInteractionWeight k₁ k₂ k₃ k₄ := by
  let is : List (Fin n × S) := [(k₄, s₄), (k₃, s₃)]
  have hset : ({k₁, k₂} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset = {k₁, k₂, k₃, k₄} := by
    ext a; simp [is]; tauto
  have hcard : (({k₁, k₂} : Finset (Fin n)) ∪ (is.map Prod.fst).toFinset).card ≤ 4 := by
    rw [hset]
    calc ({k₁, k₂, k₃, k₄} : Finset (Fin n)).card
        ≤ 1 + ({k₂, k₃, k₄} : Finset (Fin n)).card := by
          simpa [Nat.add_comm] using Finset.card_insert_le k₁ ({k₂, k₃, k₄} : Finset (Fin n))
      _ ≤ 1 + 3 := Nat.add_le_add_left Finset.card_le_three 1
      _ = 4 := rfl
  have h := abs_iteratedCoordPartial_covTensor_le_aux M hM hrBar k₁ k₂ s₁ s₂ is hcard hx
  rw [hset] at h
  simpa [is, quadInteractionWeight_def] using h

/-- Third-moment tensor bound
$|R_{(k_1, s_1), (k_2, s_2), (k_3, s_3)}(x)| \le C_R c_{k_1, k_2, k_3}$ on `simplexHull n S`
(Appendix E.2). -/
theorem abs_thirdMomentTensor_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (hrBar : 0 ≤ rBar) (k₁ k₂ k₃ : Fin n) (s₁ s₂ s₃ : S)
    {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) :
    |M.thirdMomentTensor x (k₁, s₁) (k₂, s₂) (k₃, s₃)| ≤
      thirdMomentConst S dMax rBar * tripleInteractionWeight k₁ k₂ k₃ := by
  let is0 : List (Fin n × S) := []
  have hcard : (({k₁, k₂, k₃} : Finset (Fin n)) ∪ (is0.map Prod.fst).toFinset).card ≤ 3 := by
    simpa [is0] using Finset.card_le_three
  have h := abs_iteratedCoordPartial_channelSum_le M hM hrBar ⟨s₁⟩ ⟨k₁, by simp⟩
    (fun κ s s' ↦ channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂) *
      channelDisp κ s s' (k₃, s₃))
    (fun {d} {κ} s s' hcov ↦ by
      by_cases hk₁ : k₁ ∈ Set.range κ
      · by_cases hk₂ : k₂ ∈ Set.range κ
        · have hk₃ : k₃ ∉ Set.range κ := fun hk₃ ↦ hcov fun a ha ↦ by
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact hk₁
            · rcases Finset.mem_insert.mp ha2 with rfl | ha3
              · exact hk₂
              · exact Finset.mem_singleton.mp ha3 ▸ hk₃
          rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₃, s₃)) hk₃, mul_zero]
        · rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₂, s₂)) hk₂, mul_zero, zero_mul]
      · rw [channelDisp_eq_zero_of_notMem_range s s' (p := (k₁, s₁)) hk₁, zero_mul, zero_mul])
    (fun {d} {κ} hκ s s' ↦ by
      rw [abs_mul, abs_mul]
      have h12 : |channelDisp κ s s' (k₁, s₁)| * |channelDisp κ s s' (k₂, s₂)| ≤ 1 := by
        simpa using mul_le_mul (abs_channelDisp_le_one hκ s s' (k₁, s₁))
          (abs_channelDisp_le_one hκ s s' (k₂, s₂)) (abs_nonneg _) zero_le_one
      simpa using mul_le_mul h12 (abs_channelDisp_le_one hκ s s' (k₃, s₃))
        (abs_nonneg _) zero_le_one)
    (is := is0) hcard hx
  have hR_eq : M.thirdMomentTensor x (k₁, s₁) (k₂, s₂) (k₃, s₃) =
      iteratedCoordPartial is0
        (fun y ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
          M.channelFlux κ s s' y *
            (channelDisp κ s s' (k₁, s₁) * channelDisp κ s s' (k₂, s₂) *
              channelDisp κ s s' (k₃, s₃))) x := by
    rw [iteratedCoordPartial_nil, M.thirdMomentTensor_def]
    exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  have hunion : ({k₁, k₂, k₃} : Finset (Fin n)) ∪ (is0.map Prod.fst).toFinset = {k₁, k₂, k₃} := by
    simp [is0]
  rw [hunion] at h
  rw [hR_eq, thirdMomentConst_def, tripleInteractionWeight_eq_inv_pow]
  exact h

end HeterogeneousPopulation

end Papers.arxiv_2111_01594

