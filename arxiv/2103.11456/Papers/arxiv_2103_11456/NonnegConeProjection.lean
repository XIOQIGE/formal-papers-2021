module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import «Papers».arxiv_2103_11456.GaussianSubspace

/-!
# Non-Negative Gaussian Weight Cone and Quadratic Program Projection

Formalizes the closed convex cone `C_{Q+2}` of Gaussian kernel expansions with non-negative
weights in `\mathcal{G} \subset L^2(\mathbb{R})` and proves that orthogonal projection onto
`C_{Q+2}` reduces to solving a convex quadratic program over the non-negative orthant.

## Main declarations

- `Papers.arxiv_2103_11456.nonnegConeSet`: the non-negative Gaussian weight cone
  `C_{Q+2} = \{\varphi \in \mathcal{G} \mid \varphi = \sum_{i=1}^N w_i \kappa(\cdot, x_i),\;
  \forall i,\; w_i \ge 0\}`.
- `Papers.arxiv_2103_11456.nonempty_nonnegConeSet`,
  `Papers.arxiv_2103_11456.ae_nonneg_of_mem_nonnegConeSet`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_weightSynthMap`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet`,
  `Papers.arxiv_2103_11456.mem_nonnegConeSet_iff_exists_weightSynthMap`,
  `Papers.arxiv_2103_11456.convex_nonnegConeSet`, and
  `Papers.arxiv_2103_11456.isClosed_nonnegConeSet`: nonemptiness, almost-everywhere and
  pointwise non-negativity, weight-synthesis equivalence, convexity, and closedness of `C_{Q+2}`.
- `Papers.arxiv_2103_11456.nonnegGramQuadratic` and
  `Papers.arxiv_2103_11456.half_norm_sub_sq_eq_nonnegGramQuadratic`: the Gram quadratic
  objective `\frac{1}{2} \mathbf{w}^\top \mathbf{G} \mathbf{w} - \mathbf{w}^\top \mathbf{G}
  \mathbf{v}` and its exact Hilbert-norm identity.
- `Papers.arxiv_2103_11456.exists_isMinOn_nonnegGramQuadratic`,
  `Papers.arxiv_2103_11456.nearestPointProj_nonnegConeSet_of_isMinOn`,
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_of_nearestPointProj`, and
  `Papers.arxiv_2103_11456.exists_nonneg_proj_nonnegConeSet`: existence and bidirectional
  equivalence between quadratic program minimizers `\mathbf{w}^* \ge 0` and orthogonal
  projection `P_{C_{Q+2}}(\varphi_{(n)}) = \sum_{i=1}^N w_i^* \kappa(\cdot, x_i)`.
- `Papers.arxiv_2103_11456.nonnegGramQuadratic_eq_qpObj`,
  `Papers.arxiv_2103_11456.isQPFeasible_neg_one_zero_iff`,
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_iff_isQPPrimalOpt`, and
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_iff_exists_isQPKKT`: canonical
  `Optimization` quadratic-program and KKT multiplier characterization of `P_{C_{Q+2}}`.

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):

- ``, ``:
  `Papers.arxiv_2103_11456.nonnegConeSet`,
  `Papers.arxiv_2103_11456.nonempty_nonnegConeSet`,
  `Papers.arxiv_2103_11456.ae_nonneg_of_mem_nonnegConeSet`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_weightSynthMap`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet`,
  `Papers.arxiv_2103_11456.mem_nonnegConeSet_iff_exists_weightSynthMap`,
  `Papers.arxiv_2103_11456.convex_nonnegConeSet`,
  `Papers.arxiv_2103_11456.isClosed_nonnegConeSet`,
  `Papers.arxiv_2103_11456.nonnegGramQuadratic`,
  `Papers.arxiv_2103_11456.half_norm_sub_sq_eq_nonnegGramQuadratic`,
  `Papers.arxiv_2103_11456.exists_isMinOn_nonnegGramQuadratic`,
  `Papers.arxiv_2103_11456.nearestPointProj_nonnegConeSet_of_isMinOn`,
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_of_nearestPointProj`,
  `Papers.arxiv_2103_11456.exists_nonneg_proj_nonnegConeSet`,
  `Papers.arxiv_2103_11456.nonnegGramQuadratic_eq_qpObj`,
  `Papers.arxiv_2103_11456.isQPFeasible_neg_one_zero_iff`,
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_iff_isQPPrimalOpt`,
  `Papers.arxiv_2103_11456.isMinOn_nonnegGramQuadratic_iff_exists_isQPKKT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11456

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Non-Negative Gaussian Weights Cone `C_{Q+2}` and Quadratic Program Characterization -/

/-- Non-negative Gaussian weight cone
`C_{Q+2} = {φ ∈ 𝒢 | ∃ w ≥ 0, φ = ∑_{i=1}^N w_i κ(·, x_i)}`. -/
def nonnegConeSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : Set (gaussianSubspace σ x) :=
  {φ | ∃ w : Fin N → ℝ, (∀ i : Fin N, 0 ≤ w i) ∧
    (φ : L2Real) = ∑ i : Fin N, w i • gaussianAtom σ (x i)}

/-- Characterization of membership in `nonnegConeSet`. -/
@[simp, grind =]
theorem mem_nonnegConeSet_iff {N : ℕ} {σ : ℝ} {x : Fin N → ℝ}
    {φ : gaussianSubspace σ x} :
    φ ∈ nonnegConeSet σ x ↔
      ∃ w : Fin N → ℝ, (∀ i : Fin N, 0 ≤ w i) ∧
        (φ : L2Real) = ∑ i : Fin N, w i • gaussianAtom σ (x i) :=
  Iff.rfl

/-- `C_{Q+2}` is nonempty (contains `0`). -/
theorem nonempty_nonnegConeSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    (nonnegConeSet σ x).Nonempty :=
  ⟨0, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩⟩

/-- Every function `φ ∈ C_{Q+2}` is almost everywhere non-negative on `ℝ`. -/
theorem ae_nonneg_of_mem_nonnegConeSet {N : ℕ} (σ : ℝ) {x : Fin N → ℝ}
    {φ : gaussianSubspace σ x} (hφ : φ ∈ nonnegConeSet σ x) :
    ∀ᵐ t : ℝ ∂volume, 0 ≤ ((φ : L2Real) : ℝ → ℝ) t := by
  rcases hφ with ⟨w, hw_nn, hφ_eq⟩
  have hsum_ae :
      (∑ i : Fin N, w i • gaussianAtom σ (x i) : L2Real) =ᵐ[volume]
        fun t : ℝ ↦ ∑ i : Fin N, w i * gaussianPDFReal (x i) (gaussianVar σ) t := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 volume
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (w a • gaussianAtom σ (x a))
          (∑ i ∈ s, w i • gaussianAtom σ (x i)),
        Lp.coeFn_smul (w a) (gaussianAtom σ (x a)),
        coeFn_gaussianAtom σ (x a), ih] with t hadd hsmul hatom hs
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hatom, hs]
  filter_upwards [hsum_ae] with t ht
  rw [hφ_eq, ht]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (gaussianPDFReal_nonneg (x i) (gaussianVar σ) t)

/-- `C_{Q+2}` is convex in `𝒢`. -/
theorem convex_nonnegConeSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    Convex ℝ (nonnegConeSet σ x) := by
  intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ _
  rcases hφ₁ with ⟨w₁, hw₁, heq₁⟩
  rcases hφ₂ with ⟨w₂, hw₂, heq₂⟩
  refine ⟨fun i ↦ c₁ * w₁ i + c₂ * w₂ i, fun i ↦ add_nonneg (mul_nonneg hc₁ (hw₁ i))
    (mul_nonneg hc₂ (hw₂ i)), ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_smul, heq₁, heq₂, Finset.smul_sum,
    ← Finset.sum_add_distrib, add_smul, smul_smul]

/-- Synthesis linear map sending weight vector `w : Fin N → ℝ` to `∑ i, w i • κ(·, x_i)` in `𝒢`. -/
noncomputable def weightSynthMap {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] gaussianSubspace σ x where
  toFun w := ∑ i : Fin N, w i • gaussianSubspaceGenerator σ x i
  map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

/-- `C_{Q+2}` is closed in `𝒢` when `0 < σ`. -/
theorem isClosed_nonnegConeSet {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) :
    IsClosed (nonnegConeSet σ x) := by
  by_cases hN : N = 0
  · subst hN
    have huniv : nonnegConeSet σ x = Set.univ := by
      ext φ
      simp only [mem_nonnegConeSet_iff, mem_univ, iff_true]
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
      have hsub : Subsingleton (gaussianSubspace σ x) := by
        rw [gaussianSubspace_def]
        have hempty : (Set.range fun i : Fin 0 ↦ gaussianAtom σ (x i)) = ∅ := Set.range_eq_empty _
        rw [hempty, Submodule.span_empty]
        infer_instance
      rw [Subsingleton.elim φ 0]
      simp
    rw [huniv]
    exact isClosed_univ
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let i₀ : Fin N := ⟨0, hNpos⟩
  let K : Set (Fin N → ℝ) := ⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}
  have hK_mem : ∀ {w : Fin N → ℝ}, w ∈ K ↔ ∀ i : Fin N, 0 ≤ w i := by
    intro w
    simp [K]
  have hK_closed : IsClosed K :=
    isClosed_iInter fun i ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)
  let S : Set (Fin N → ℝ) := K ∩ Metric.sphere 0 1
  have hS_compact : IsCompact S := (isCompact_sphere (0 : Fin N → ℝ) 1).inter_left hK_closed
  let f : (Fin N → ℝ) → ℝ := fun w ↦ ‖weightSynthMap σ x w‖
  have hf_cont : Continuous f :=
    continuous_norm.comp (weightSynthMap σ x).continuous_of_finiteDimensional
  have hf_pos : ∀ w ∈ S, 0 < f w := by
    intro w hw
    rcases hw with ⟨hwK, hwS⟩
    rw [hK_mem] at hwK
    rw [norm_pos_iff]
    intro hzero
    have hinner :
        ⟪((weightSynthMap σ x w : gaussianSubspace σ x) : L2Real),
          gaussianAtom σ (x i₀)⟫_ℝ = 0 := by
      rw [hzero, Submodule.coe_zero, inner_zero_left]
    have hsum :
        ∑ i : Fin N, w i * gramMatrix σ x i i₀ = 0 := by
      simpa [weightSynthMap, gaussianSubspaceGenerator, sum_inner, inner_smul_left,
        RCLike.conj_to_real] using hinner
    have hall_zero : ∀ i : Fin N, w i = 0 := by
      have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ w i * gramMatrix σ x i i₀ := fun i _ ↦
        mul_nonneg (hwK i) (gramMatrix_pos hσ x i i₀).le
      have heach := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum
      intro i
      rcases mul_eq_zero.mp (heach i (Finset.mem_univ i)) with hwi | hGi
      · exact hwi
      · exact absurd hGi (gramMatrix_pos hσ x i i₀).ne'
    have hw0 : w = 0 := funext hall_zero
    simp [hw0] at hwS
  rcases eq_empty_or_nonempty S with hS_empty | hS_ne
  · have hK_zero : K ⊆ {0} := by
      intro w hwK
      rw [hK_mem] at hwK
      by_contra hw_ne
      have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hmemS : (‖w‖⁻¹ • w) ∈ S := by
        refine ⟨hK_mem.mpr fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hwK i), ?_⟩
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      rw [hS_empty] at hmemS
      exact hmemS
    have himg : nonnegConeSet σ x = {0} := by
      ext φ
      simp only [mem_nonnegConeSet_iff, mem_singleton_iff]
      constructor
      · rintro ⟨w, hwK, hφ⟩
        have hw0 : w = 0 := hK_zero (hK_mem.mpr hwK)
        ext
        simp [hφ, hw0]
      · rintro rfl
        exact ⟨0, fun _ ↦ le_rfl, by simp⟩
    rw [himg]
    exact isClosed_singleton
  obtain ⟨w₀, hw₀S, hw₀_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  set c : ℝ := f w₀
  have hc_pos : 0 < c := hf_pos w₀ hw₀S
  have hcoercive : ∀ w ∈ K, c * ‖w‖ ≤ ‖weightSynthMap σ x w‖ := by
    intro w hwK
    rw [hK_mem] at hwK
    by_cases hw0 : w = 0
    · simp [hw0]
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hunit_mem : (‖w‖⁻¹ • w) ∈ S := by
      refine ⟨hK_mem.mpr fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hwK i), ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hc_le : c ≤ f (‖w‖⁻¹ • w) := hw₀_min hunit_mem
    have hf_scale : f (‖w‖⁻¹ • w) = ‖w‖⁻¹ * ‖weightSynthMap σ x w‖ := by
      simp [f, map_smul, norm_smul]
    rw [hf_scale, le_inv_mul_iff₀ hnorm_pos] at hc_le
    linarith
  rw [← isSeqClosed_iff_isClosed]
  intro φSeq φLim hφSeq htend
  choose wSeq hwK hwEq using hφSeq
  have hsynth_eq : ∀ n : ℕ, weightSynthMap σ x (wSeq n) = φSeq n := by
    intro n
    apply Subtype.ext
    simpa [weightSynthMap, gaussianSubspaceGenerator] using (hwEq n).symm
  have hw_bdd : ∀ n : ℕ, ‖wSeq n‖ ≤ ‖φSeq n‖ / c := by
    intro n
    rw [le_div_iff₀ hc_pos, mul_comm, ← hsynth_eq n]
    exact hcoercive (wSeq n) (hK_mem.mpr (hwK n))
  have hφ_bdd : Bornology.IsBounded (Set.range φSeq) :=
    htend.cauchySeq.isBounded_range
  obtain ⟨R, hR⟩ := hφ_bdd.subset_closedBall 0
  have hw_mem_ball : ∀ n : ℕ, wSeq n ∈ Metric.closedBall (0 : Fin N → ℝ) (max R 0 / c) := by
    intro n
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hφn : ‖φSeq n‖ ≤ max R 0 := by
      have hmem := hR ⟨n, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R 0)
    exact (hw_bdd n).trans (div_le_div_of_nonneg_right hφn hc_pos.le)
  obtain ⟨wLim, _, idx, hidx_mono, hw_sub⟩ :=
    (isCompact_closedBall (0 : Fin N → ℝ) (max R 0 / c)).tendsto_subseq hw_mem_ball
  have hwLimK : ∀ i : Fin N, 0 ≤ wLim i :=
    hK_mem.mp (hK_closed.isSeqClosed (fun k ↦ hK_mem.mpr (hwK (idx k))) hw_sub)
  have hcont_map : Continuous (weightSynthMap σ x) :=
    (weightSynthMap σ x).continuous_of_finiteDimensional
  have hlim_eq : weightSynthMap σ x wLim = φLim := by
    have h1 : Tendsto (fun k ↦ weightSynthMap σ x (wSeq (idx k))) atTop
        (𝓝 (weightSynthMap σ x wLim)) :=
      (hcont_map.tendsto wLim).comp hw_sub
    have h2 : Tendsto (fun k ↦ φSeq (idx k)) atTop (𝓝 φLim) :=
      htend.comp hidx_mono.tendsto_atTop
    have heq_fun : (fun k ↦ weightSynthMap σ x (wSeq (idx k))) = fun k ↦ φSeq (idx k) :=
      funext fun k ↦ hsynth_eq (idx k)
    rw [heq_fun] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨wLim, hwLimK, ?_⟩
  rw [← hlim_eq]
  simp [weightSynthMap, gaussianSubspaceGenerator]

/-- Quadratic objective `(1 / 2) * w ⬝ᵥ (G *ᵥ w) - w ⬝ᵥ (G *ᵥ v)` characterizing orthogonal
projection onto the non-negative Gaussian weight cone `C_{Q+2}`. -/
noncomputable def nonnegGramQuadratic {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (v w : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct w (Matrix.mulVec (gramMatrix σ x) w) -
    dotProduct w (Matrix.mulVec (gramMatrix σ x) v)

/-- Definitional unfolding for `nonnegGramQuadratic`. -/
theorem nonnegGramQuadratic_def {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (v w : Fin N → ℝ) :
    nonnegGramQuadratic σ x v w =
      (1 / 2 : ℝ) * dotProduct w (Matrix.mulVec (gramMatrix σ x) w) -
        dotProduct w (Matrix.mulVec (gramMatrix σ x) v) :=
  rfl

/-- Exact Hilbert-norm identity relating `(1 / 2) * ‖∑ w_i κ_i - ∑ v_i κ_i‖²` to
`nonnegGramQuadratic σ x v w`. -/
theorem half_norm_sub_sq_eq_nonnegGramQuadratic {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (v w : Fin N → ℝ) :
    (1 / 2 : ℝ) *
        ‖(∑ i : Fin N, w i • gaussianAtom σ (x i)) -
          (∑ i : Fin N, v i • gaussianAtom σ (x i))‖ ^ 2 =
      nonnegGramQuadratic σ x v w +
        (1 / 2 : ℝ) * dotProduct v (Matrix.mulVec (gramMatrix σ x) v) := by
  have hsum :
      (∑ i : Fin N, w i • gaussianAtom σ (x i)) - (∑ i : Fin N, v i • gaussianAtom σ (x i)) =
        ∑ i : Fin N, (w i - v i) • gaussianAtom σ (x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul]
  rw [hsum, ← dotProduct_gramMatrix_mulVec σ x (fun i ↦ w i - v i), nonnegGramQuadratic_def]
  have hsymm : ∀ i j : Fin N, gramMatrix σ x i j = gramMatrix σ x j i := fun i j ↦
    congr_fun (congr_fun (gramMatrix_isSymm σ x) j) i
  simp only [dotProduct, Matrix.mulVec]
  have hcross :
      ∑ i : Fin N, v i * ∑ j : Fin N, gramMatrix σ x i j * w j =
        ∑ i : Fin N, w i * ∑ j : Fin N, gramMatrix σ x i j * v j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm j i]
    ring
  have hexpand :
      ∑ i : Fin N, (w i - v i) * ∑ j : Fin N, gramMatrix σ x i j * (w j - v j) =
        (∑ i : Fin N, w i * ∑ j : Fin N, gramMatrix σ x i j * w j) -
          (∑ i : Fin N, w i * ∑ j : Fin N, gramMatrix σ x i j * v j) -
          (∑ i : Fin N, v i * ∑ j : Fin N, gramMatrix σ x i j * w j) +
          (∑ i : Fin N, v i * ∑ j : Fin N, gramMatrix σ x i j * v j) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  linarith

/-- Existence of a non-negative minimizer `w* ≥ 0` for `nonnegGramQuadratic σ x v` whenever
`0 < σ`. -/
theorem exists_isMinOn_nonnegGramQuadratic {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (v : Fin N → ℝ) :
    ∃ wStar : Fin N → ℝ, (∀ i : Fin N, 0 ≤ wStar i) ∧
      IsMinOn (nonnegGramQuadratic σ x v) {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar := by
  let φ : gaussianSubspace σ x := weightSynthMap σ x v
  have hproj_mem : Metric.nearestPointProj (nonnegConeSet σ x) φ ∈ nonnegConeSet σ x :=
    Metric.nearestPointProj_mem_of_isClosed_convex (nonempty_nonnegConeSet σ x)
      (isClosed_nonnegConeSet hσ x) (convex_nonnegConeSet σ x) φ
  rcases hproj_mem with ⟨wStar, hwStar_nn, hwStar_eq⟩
  refine ⟨wStar, hwStar_nn, fun w hw ↦ ?_⟩
  let ψ : gaussianSubspace σ x := weightSynthMap σ x w
  have hψ_val : (ψ : L2Real) = ∑ i : Fin N, w i • gaussianAtom σ (x i) := by
    simp [ψ, weightSynthMap, gaussianSubspaceGenerator]
  have hφ_val : (φ : L2Real) = ∑ i : Fin N, v i • gaussianAtom σ (x i) := by
    simp [φ, weightSynthMap, gaussianSubspaceGenerator]
  have hψ_mem : ψ ∈ nonnegConeSet σ x := ⟨w, hw, hψ_val⟩
  have hdist_le :
      ‖Metric.nearestPointProj (nonnegConeSet σ x) φ - φ‖ ≤ ‖ψ - φ‖ := by
    rw [norm_sub_rev (Metric.nearestPointProj (nonnegConeSet σ x) φ) φ, norm_sub_rev ψ φ,
      Metric.norm_sub_nearestPointProj_eq_infDist (nonempty_nonnegConeSet σ x)
        (isClosed_nonnegConeSet hσ x) (convex_nonnegConeSet σ x) φ, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hψ_mem
  have hsq_le :
      ‖Metric.nearestPointProj (nonnegConeSet σ x) φ - φ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
  change ‖((Metric.nearestPointProj (X := gaussianSubspace σ x) (nonnegConeSet σ x) φ :
      gaussianSubspace σ x) : L2Real) - (φ : L2Real)‖ ^ 2 ≤
    ‖(ψ : L2Real) - (φ : L2Real)‖ ^ 2 at hsq_le
  rw [hwStar_eq, hψ_val, hφ_val] at hsq_le
  have hhalf_le :
      (1 / 2 : ℝ) * ‖(∑ i : Fin N, wStar i • gaussianAtom σ (x i)) -
          (∑ i : Fin N, v i • gaussianAtom σ (x i))‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖(∑ i : Fin N, w i • gaussianAtom σ (x i)) -
          (∑ i : Fin N, v i • gaussianAtom σ (x i))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by norm_num)
  have h1 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v wStar
  have h2 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v w
  rw [h1, h2] at hhalf_le
  exact le_of_add_le_add_right hhalf_le

/-- Quadratic program characterization of orthogonal projection onto `C_{Q+2}`:
for any `φ = ∑_{i=1}^N v_i κ(·, x_i) ∈ 𝒢` and any `w* ∈ argmin_{w ≥ 0}
((1/2) wᵀ G w - wᵀ G v)`, the projection `P_{C_{Q+2}}(φ)` equals `∑_{i=1}^N w*_i κ(·, x_i)`. -/
theorem nearestPointProj_nonnegConeSet_of_isMinOn {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (v wStar : Fin N → ℝ) (φ : gaussianSubspace σ x)
    (hφ : (φ : L2Real) = ∑ i : Fin N, v i • gaussianAtom σ (x i))
    (hwStar_nn : ∀ i : Fin N, 0 ≤ wStar i)
    (hwStar_min : IsMinOn (nonnegGramQuadratic σ x v)
      {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar) :
    ((Metric.nearestPointProj (nonnegConeSet σ x) φ : gaussianSubspace σ x) : L2Real) =
      ∑ i : Fin N, wStar i • gaussianAtom σ (x i) := by
  let ψStar : gaussianSubspace σ x :=
    ⟨∑ i : Fin N, wStar i • gaussianAtom σ (x i),
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (gaussianAtom_mem_gaussianSubspace σ x i)⟩
  have hψStar_val : (ψStar : L2Real) = ∑ i : Fin N, wStar i • gaussianAtom σ (x i) := rfl
  have hψStar_mem : ψStar ∈ nonnegConeSet σ x := ⟨wStar, hwStar_nn, hψStar_val⟩
  have hunp : φ ∈ Metric.unpSet (nonnegConeSet σ x) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_nonnegConeSet σ x)
      (isClosed_nonnegConeSet hσ x) (convex_nonnegConeSet σ x)]
    exact mem_univ φ
  have heq : ψStar = Metric.nearestPointProj (nonnegConeSet σ x) φ := by
    refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hψStar_mem, fun y hy ↦ ?_⟩
    rcases hy with ⟨w, hw_nn, hy_eq⟩
    have hmin_le : nonnegGramQuadratic σ x v wStar ≤ nonnegGramQuadratic σ x v w :=
      hwStar_min hw_nn
    have h1 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v wStar
    have h2 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v w
    have hsq : ‖ψStar - φ‖ ^ 2 ≤ ‖y - φ‖ ^ 2 := by
      change ‖(ψStar : L2Real) - (φ : L2Real)‖ ^ 2 ≤ ‖(y : L2Real) - (φ : L2Real)‖ ^ 2
      rw [hψStar_val, hy_eq, hφ]
      linarith
    rw [norm_sub_rev ψStar φ, norm_sub_rev y φ] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
  exact congr_arg Subtype.val heq.symm

/-! ### Pointwise Evaluation, Converse Projection, and Canonical QP / KKT Bridge -/

/-- Pointwise evaluation of the weight-synthesis map `weightSynthMap σ x w` at `t : ℝ`. -/
@[simp]
theorem gaussianSubspaceEval_weightSynthMap {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (w : Fin N → ℝ) (t : ℝ) :
    gaussianSubspaceEval σ x (weightSynthMap σ x w) t =
      ∑ i : Fin N, w i * gaussianKernelVal σ (x i) t :=
  gaussianSubspaceEval_eq_of_eq σ x (weightSynthMap σ x w) w rfl t

/-- Every function `φ ∈ C_{Q+2}` has non-negative canonical pointwise evaluation everywhere on
`ℝ`. -/
theorem gaussianSubspaceEval_nonneg_of_mem_nonnegConeSet {N : ℕ} (σ : ℝ) {x : Fin N → ℝ}
    {φ : gaussianSubspace σ x} (hφ : φ ∈ nonnegConeSet σ x) (t : ℝ) :
    0 ≤ gaussianSubspaceEval σ x φ t := by
  rcases hφ with ⟨w, hw_nn, hφ_eq⟩
  have hsynth : weightSynthMap σ x w = φ := by
    apply Subtype.ext
    simpa [weightSynthMap, gaussianSubspaceGenerator] using hφ_eq.symm
  rw [← hsynth, gaussianSubspaceEval_weightSynthMap]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (gaussianKernelVal_nonneg σ (x i) t)

/-- Characterization of membership in `nonnegConeSet` via `weightSynthMap`. -/
theorem mem_nonnegConeSet_iff_exists_weightSynthMap {N : ℕ} {σ : ℝ} {x : Fin N → ℝ}
    {φ : gaussianSubspace σ x} :
    φ ∈ nonnegConeSet σ x ↔
      ∃ w : Fin N → ℝ, (∀ i : Fin N, 0 ≤ w i) ∧ weightSynthMap σ x w = φ := by
  simp only [mem_nonnegConeSet_iff, Subtype.ext_iff, weightSynthMap, LinearMap.coe_mk,
    AddHom.coe_mk, Submodule.coe_sum, gaussianSubspaceGenerator]
  constructor
  · rintro ⟨w, hw, hφ⟩
    exact ⟨w, hw, hφ.symm⟩
  · rintro ⟨w, hw, hφ⟩
    exact ⟨w, hw, hφ.symm⟩

/-- Identification of `nonnegGramQuadratic σ x v` with the canonical `Optimization.qpObj`
objective with Hessian `G = gramMatrix σ x` and linear term `-(G *ᵥ v)`. -/
theorem nonnegGramQuadratic_eq_qpObj {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (v w : Fin N → ℝ) :
    nonnegGramQuadratic σ x v w =
      Optimization.qpObj (gramMatrix σ x) (-(Matrix.mulVec (gramMatrix σ x) v)) w := by
  rw [nonnegGramQuadratic_def, Optimization.qpObj_def, neg_dotProduct,
    dotProduct_comm (Matrix.mulVec (gramMatrix σ x) v) w]
  ring

/-- Non-negativity `∀ i, 0 ≤ w i` is equivalent to `Optimization.IsQPFeasible (-1) 0 w`. -/
theorem isQPFeasible_neg_one_zero_iff {N : ℕ} (w : Fin N → ℝ) :
    Optimization.IsQPFeasible (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 w ↔ ∀ i : Fin N, 0 ≤ w i := by
  rw [Optimization.isQPFeasible_neg_iff]
  simp

/-- Equivalence between minimizing `nonnegGramQuadratic σ x v` over `{w | ∀ i, 0 ≤ w i}` and
primal optimality `Optimization.IsQPPrimalOpt` for `(G, -(G *ᵥ v), -1, 0)`. -/
theorem isMinOn_nonnegGramQuadratic_iff_isQPPrimalOpt {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (v wStar : Fin N → ℝ) (hwStar : ∀ i : Fin N, 0 ≤ wStar i) :
    IsMinOn (nonnegGramQuadratic σ x v) {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar ↔
      Optimization.IsQPPrimalOpt (gramMatrix σ x) (-(Matrix.mulVec (gramMatrix σ x) v))
        (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 wStar := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_neg_one_zero_iff]
  refine ⟨fun hmin ↦ ⟨hwStar, fun q hq ↦ ?_⟩, fun ⟨_, hmin⟩ q hq ↦ ?_⟩
  · rw [← nonnegGramQuadratic_eq_qpObj, ← nonnegGramQuadratic_eq_qpObj]
    exact hmin ((isQPFeasible_neg_one_zero_iff q).mp hq)
  · change nonnegGramQuadratic σ x v wStar ≤ nonnegGramQuadratic σ x v q
    rw [nonnegGramQuadratic_eq_qpObj, nonnegGramQuadratic_eq_qpObj]
    exact hmin q ((isQPFeasible_neg_one_zero_iff q).mpr hq)

/-- Characterization of minimizers of `nonnegGramQuadratic σ x v` over `{w | ∀ i, 0 ≤ w i}` via
existence of a KKT multiplier vector `lam` satisfying `Optimization.IsQPKKT`. -/
theorem isMinOn_nonnegGramQuadratic_iff_exists_isQPKKT {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (v wStar : Fin N → ℝ) (hwStar : ∀ i : Fin N, 0 ≤ wStar i) :
    IsMinOn (nonnegGramQuadratic σ x v) {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar ↔
      ∃ lam : Fin N → ℝ,
        Optimization.IsQPKKT (gramMatrix σ x) (-(Matrix.mulVec (gramMatrix σ x) v))
          (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 wStar lam :=
  (isMinOn_nonnegGramQuadratic_iff_isQPPrimalOpt σ x v wStar hwStar).trans
    (Optimization.isQPPrimalOpt_iff_exists_isQPKKT (gramMatrix_posSemidef σ x) _ _ _ _)

/-- Converse of Proposition 1: if `P_{C_{Q+2}}(φ) = ∑_{i=1}^N w*_i κ(·, x_i)` with `w* ≥ 0` and
`φ = ∑_{i=1}^N v_i κ(·, x_i)`, then `w*` minimizes `nonnegGramQuadratic σ x v` over `w ≥ 0`. -/
theorem isMinOn_nonnegGramQuadratic_of_nearestPointProj {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (v wStar : Fin N → ℝ) (φ : gaussianSubspace σ x)
    (hφ : (φ : L2Real) = ∑ i : Fin N, v i • gaussianAtom σ (x i))
    (hwStar_nn : ∀ i : Fin N, 0 ≤ wStar i)
    (hproj : ((Metric.nearestPointProj (nonnegConeSet σ x) φ : gaussianSubspace σ x) : L2Real) =
      ∑ i : Fin N, wStar i • gaussianAtom σ (x i)) :
    IsMinOn (nonnegGramQuadratic σ x v) {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar := by
  refine (isMinOn_nonnegGramQuadratic_iff_isQPPrimalOpt σ x v wStar hwStar_nn).mpr ?_
  rw [Optimization.isQPPrimalOpt_iff]
  refine ⟨(isQPFeasible_neg_one_zero_iff wStar).mpr hwStar_nn, fun w hq ↦ ?_⟩
  have hw : ∀ i : Fin N, 0 ≤ w i := (isQPFeasible_neg_one_zero_iff w).mp hq
  rw [← nonnegGramQuadratic_eq_qpObj, ← nonnegGramQuadratic_eq_qpObj]
  let ψ : gaussianSubspace σ x := weightSynthMap σ x w
  have hψ_val : (ψ : L2Real) = ∑ i : Fin N, w i • gaussianAtom σ (x i) := by
    simp [ψ, weightSynthMap, gaussianSubspaceGenerator]
  have hψ_mem : ψ ∈ nonnegConeSet σ x := ⟨w, hw, hψ_val⟩
  have hdist_le :
      ‖Metric.nearestPointProj (nonnegConeSet σ x) φ - φ‖ ≤ ‖ψ - φ‖ := by
    rw [norm_sub_rev (Metric.nearestPointProj (nonnegConeSet σ x) φ) φ, norm_sub_rev ψ φ,
      Metric.norm_sub_nearestPointProj_eq_infDist (nonempty_nonnegConeSet σ x)
        (isClosed_nonnegConeSet hσ x) (convex_nonnegConeSet σ x) φ, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hψ_mem
  have hsq_le :
      ‖Metric.nearestPointProj (nonnegConeSet σ x) φ - φ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
  change ‖((Metric.nearestPointProj (X := gaussianSubspace σ x) (nonnegConeSet σ x) φ :
      gaussianSubspace σ x) : L2Real) - (φ : L2Real)‖ ^ 2 ≤
    ‖(ψ : L2Real) - (φ : L2Real)‖ ^ 2 at hsq_le
  rw [hproj, hψ_val, hφ] at hsq_le
  have hhalf_le :
      (1 / 2 : ℝ) * ‖(∑ i : Fin N, wStar i • gaussianAtom σ (x i)) -
          (∑ i : Fin N, v i • gaussianAtom σ (x i))‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖(∑ i : Fin N, w i • gaussianAtom σ (x i)) -
          (∑ i : Fin N, v i • gaussianAtom σ (x i))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by norm_num)
  have h1 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v wStar
  have h2 := half_norm_sub_sq_eq_nonnegGramQuadratic σ x v w
  rw [h1, h2] at hhalf_le
  exact le_of_add_le_add_right hhalf_le

/-- Existential form of Proposition 1: every `φ ∈ 𝒢` admits a weight representation `v` and
non-negative quadratic-program minimizer `w* ≥ 0` representing `P_{C_{Q+2}}(φ)`. -/
theorem exists_nonneg_proj_nonnegConeSet {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) :
    ∃ v wStar : Fin N → ℝ,
      (φ : L2Real) = ∑ i : Fin N, v i • gaussianAtom σ (x i) ∧
        (∀ i : Fin N, 0 ≤ wStar i) ∧
        IsMinOn (nonnegGramQuadratic σ x v) {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} wStar ∧
        ((Metric.nearestPointProj (nonnegConeSet σ x) φ : gaussianSubspace σ x) : L2Real) =
          ∑ i : Fin N, wStar i • gaussianAtom σ (x i) := by
  obtain ⟨v, hv⟩ := exists_weights_eq_gaussianSubspace σ x φ
  have hφ : (φ : L2Real) = ∑ i : Fin N, v i • gaussianAtom σ (x i) := by
    simpa [gaussianSubspaceGenerator] using congr_arg Subtype.val hv
  obtain ⟨wStar, hwStar_nn, hwStar_min⟩ := exists_isMinOn_nonnegGramQuadratic hσ x v
  have hproj := nearestPointProj_nonnegConeSet_of_isMinOn hσ x v wStar φ hφ hwStar_nn hwStar_min
  exact ⟨v, wStar, hφ, hwStar_nn, hwStar_min, hproj⟩

end Papers.arxiv_2103_11456
