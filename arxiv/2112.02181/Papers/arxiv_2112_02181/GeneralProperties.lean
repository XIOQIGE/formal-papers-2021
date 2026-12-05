module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces",
   arXiv:2112.02181, https://arxiv.org/abs/2112.02181. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02181.Defs
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# General Topological and Variational Properties of Bilinear Constraint Sets

Formalization of Section 2 (`\label{sec:aux}`, Propositions 2.1 `\label{p:weak}` and 2.2
`\label{p:regular}`) of Bauschke, Krishan Lal, and Wang, *Projections onto hyperbolas or bilinear
constraint sets in Hilbert spaces* (`arXiv:2112.02181`):

- **Proposition 2.1**: `isClosed_bilinearSet`,
  `closure_weakSpace_bilinearSet_eq_univ`, and `not_isClosed_weakSpace_bilinearSet`.
- **Proposition 2.2**: `isProxRegularAt_bilinearSet` and
  `exists_nhds_projSet_singleton_monotone_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2112_02181

/-! ### Proposition 2.1: Norm Closedness and Weak Density in Infinite Dimensions -/

section Proposition2_1

/-- **Proposition 2.1(i)**: For every $\gamma \in \mathbb{R}$, the bilinear
constraint set $C_\gamma = \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$ is
closed in the norm topology of $X \times X$. -/
theorem isClosed_bilinearSet {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
    (γ : ℝ) : IsClosed (bilinearSet (X := X) γ) :=
  isClosed_singleton.preimage (continuous_fst.inner continuous_snd)

private lemma exists_unit_mem_orthogonal_of_not_finiteDimensional {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (hY : ¬ FiniteDimensional ℝ Y) (K : Submodule ℝ Y) [FiniteDimensional ℝ K] :
    ∃ u ∈ Kᗮ, ‖u‖ = 1 := by
  have hcomp : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hcompl : IsCompl K Kᗮ := K.isCompl_orthogonal
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    have htop : K = ⊤ := by
      calc K = K ⊔ Kᗮ := by rw [hbot, sup_bot_eq]
        _ = ⊤ := hcompl.codisjoint.eq_top
    exact hY (Module.Finite.equiv ((LinearEquiv.ofEq K ⊤ htop).trans Submodule.topEquiv))
  obtain ⟨w, hwK, hw0⟩ := (Submodule.ne_bot_iff Kᗮ).mp hne
  refine ⟨(‖w‖)⁻¹ • w, Kᗮ.smul_mem _ hwK, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

private noncomputable def orthonormalPrefix {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (hY : ¬ FiniteDimensional ℝ Y) :
    ∀ n : ℕ, {f : Fin n → Y // Orthonormal ℝ f}
  | 0 => ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | n + 1 =>
    let prev := orthonormalPrefix hY n
    let K : Submodule ℝ Y := Submodule.span ℝ (Set.range prev.1)
    have hK_fin : FiniteDimensional ℝ K :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range prev.1)
    let hu := exists_unit_mem_orthogonal_of_not_finiteDimensional hY K
    let u : Y := Classical.choose hu
    have hu_spec : u ∈ Kᗮ ∧ ‖u‖ = 1 := Classical.choose_spec hu
    have horth : ∀ i : Fin n, ⟪prev.1 i, u⟫_ℝ = 0 := fun i ↦ by
      rw [real_inner_comm]
      exact (K.mem_orthogonal' u).mp hu_spec.1 (prev.1 i) (Submodule.subset_span ⟨i, rfl⟩)
    ⟨Fin.snoc prev.1 u, by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simpa using hu_spec.2
        · simpa using prev.2.1 k
      · revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [real_inner_comm]
          exact horth j'
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' h ↦ ?_) j
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact horth i'
          · simp only [Fin.snoc_castSucc]
            exact prev.2.2 (fun h' ↦ h (congrArg Fin.castSucc h'))⟩

private lemma orthonormalPrefix_castSucc {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (hY : ¬ FiniteDimensional ℝ Y) (n : ℕ)
    (i : Fin n) :
    (orthonormalPrefix hY (n + 1)).1 (Fin.castSucc i) = (orthonormalPrefix hY n).1 i := by
  simp [orthonormalPrefix]

private lemma orthonormalPrefix_eq_of_lt {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (hY : ¬ FiniteDimensional ℝ Y) :
    ∀ (m k : ℕ) (hk : k < m),
      (orthonormalPrefix hY m).1 ⟨k, hk⟩ = (orthonormalPrefix hY (k + 1)).1 (Fin.last k)
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | m + 1, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have hcast : (⟨k, hk⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hlt⟩ := rfl
      rw [hcast, orthonormalPrefix_castSucc, orthonormalPrefix_eq_of_lt hY m k hlt]
    · rfl

private lemma exists_orthonormal_seq_of_not_finiteDimensional {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ v : ℕ → Y, Orthonormal ℝ v := by
  refine ⟨fun k ↦ (orthonormalPrefix hY (k + 1)).1 (Fin.last k), ?_⟩
  refine ⟨fun k ↦ (orthonormalPrefix hY (k + 1)).2.1 (Fin.last k), fun i j hij ↦ ?_⟩
  dsimp only
  let m := max i j + 1
  have hi : i < m := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < m := Nat.lt_succ_of_le (le_max_right i j)
  rw [← orthonormalPrefix_eq_of_lt hY m i hi, ← orthonormalPrefix_eq_of_lt hY m j hj]
  exact (orthonormalPrefix hY m).2.2 (fun h ↦ hij (Fin.mk.inj h))

private lemma tendsto_inner_of_orthonormal {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] {v : ℕ → X} (hv : Orthonormal ℝ v) (w : X) :
    Tendsto (fun n ↦ ⟪w, v n⟫_ℝ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦ ‖⟪v n, w⟫_ℝ‖ ^ 2) atTop (𝓝 0) :=
    (hv.inner_products_summable w).tendsto_atTop_zero
  have hnorm : Tendsto (fun n ↦ ‖⟪v n, w⟫_ℝ‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ √(‖⟪v n, w⟫_ℝ‖ ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [real_inner_comm] using hnorm

/-- **Proposition 2.1(ii)**: When $X$ is an infinite-dimensional real Hilbert
space, the closure of $C_\gamma$ in the weak topology `WeakSpace ℝ (X × X)` is the whole space
$X \times X$. -/
theorem closure_weakSpace_bilinearSet_eq_univ {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (hinf : ¬ FiniteDimensional ℝ X) (γ : ℝ) :
    closure (toWeakSpace ℝ (X × X) '' bilinearSet γ) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro z
  let p : X × X := (toWeakSpace ℝ (X × X)).symm z
  let x : X := p.1
  let y : X := p.2
  let S : Submodule ℝ X := Submodule.span ℝ ({x, y} : Set X)
  have hS_fin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (by simp)
  have hS_comp : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have hS_orth_comp : CompleteSpace Sᗮ := S.isClosed_orthogonal.completeSpace_coe
  have hS_orth_inf : ¬ FiniteDimensional ℝ Sᗮ := by
    intro hfin
    have hprod : FiniteDimensional ℝ (S × Sᗮ) := Module.Finite.prod
    exact hinf (Module.Finite.equiv (S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal))
  obtain ⟨e, he⟩ := exists_orthonormal_seq_of_not_finiteDimensional hS_orth_inf
  let v : ℕ → X := fun n ↦ (e n : X)
  have hv : Orthonormal ℝ v := he.comp_linearIsometry Sᗮ.subtypeₗᵢ
  have hxv : ∀ n, ⟪x, v n⟫_ℝ = 0 := fun n ↦ by
    rw [real_inner_comm]
    exact (S.mem_orthogonal' (v n)).mp (e n).2 x (Submodule.subset_span (by simp [x]))
  have hyv : ∀ n, ⟪v n, y⟫_ℝ = 0 := fun n ↦
    (S.mem_orthogonal' (v n)).mp (e n).2 y (Submodule.subset_span (by simp [y]))
  let ξ : ℝ := γ - ⟪x, y⟫_ℝ
  let seq : ℕ → X × X := fun n ↦ (x - ξ • v n, y - v n)
  have hseq_mem : ∀ n, seq n ∈ bilinearSet γ := fun n ↦ by
    rw [mem_bilinearSet_iff]
    dsimp only [seq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, hxv n, hyv n, real_inner_self_eq_norm_sq, hv.1 n]
    dsimp only [ξ]
    ring
  have hseq_tendsto : Tendsto (fun n ↦ toWeakSpace ℝ (X × X) (seq n)) atTop (𝓝 z) := by
    have hweak : ∀ (f : ℕ → WeakBilin (topDualPairing ℝ (X × X)).flip)
        (w : WeakBilin (topDualPairing ℝ (X × X)).flip),
        (∀ φ : (X × X) →L[ℝ] ℝ, Tendsto (fun n ↦ (topDualPairing ℝ (X × X)).flip (f n) φ) atTop
          (𝓝 ((topDualPairing ℝ (X × X)).flip w φ))) →
        Tendsto f atTop (𝓝 w) := by
      intro f w hφ
      rw [nhds_induced, tendsto_comap_iff]
      exact tendsto_pi_nhds.mpr hφ
    refine hweak _ _ fun φ ↦ ?_
    let w₁ : X := (InnerProductSpace.toDual ℝ X).symm (φ.comp (ContinuousLinearMap.inl ℝ X X))
    let w₂ : X := (InnerProductSpace.toDual ℝ X).symm (φ.comp (ContinuousLinearMap.inr ℝ X X))
    have hφ_split : ∀ a b : X, φ (a, b) = ⟪w₁, a⟫_ℝ + ⟪w₂, b⟫_ℝ := fun a b ↦ by
      have hab : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [hab, map_add]
      have h1 : φ (a, 0) = ⟪w₁, a⟫_ℝ := by
        change (φ.comp (ContinuousLinearMap.inl ℝ X X)) a =
          InnerProductSpace.toDual ℝ X w₁ a
        simp [w₁]
      have h2 : φ (0, b) = ⟪w₂, b⟫_ℝ := by
        change (φ.comp (ContinuousLinearMap.inr ℝ X X)) b =
          InnerProductSpace.toDual ℝ X w₂ b
        simp [w₂]
      rw [h1, h2]
    have hlim1 : Tendsto (fun n ↦ ⟪w₁, v n⟫_ℝ) atTop (𝓝 0) := tendsto_inner_of_orthonormal hv w₁
    have hlim2 : Tendsto (fun n ↦ ⟪w₂, v n⟫_ℝ) atTop (𝓝 0) := tendsto_inner_of_orthonormal hv w₂
    have heval_seq : ∀ n,
        (topDualPairing ℝ (X × X)).flip (toWeakSpace ℝ (X × X) (seq n)) φ =
          φ (x, y) - ξ * ⟪w₁, v n⟫_ℝ - ⟪w₂, v n⟫_ℝ := fun n ↦ by
      change φ (x - ξ • v n, y - v n) = φ (x, y) - ξ * ⟪w₁, v n⟫_ℝ - ⟪w₂, v n⟫_ℝ
      rw [hφ_split, hφ_split x y, inner_sub_right, inner_sub_right, real_inner_smul_right]
      ring
    simp_rw [heval_seq]
    change Tendsto (fun n ↦ φ (x, y) - ξ * ⟪w₁, v n⟫_ℝ - ⟪w₂, v n⟫_ℝ) atTop (𝓝 (φ (x, y)))
    have hlim := ((tendsto_const_nhds (x := φ (x, y))).sub (hlim1.const_mul ξ)).sub hlim2
    simpa only [mul_zero, sub_zero] using hlim
  exact mem_closure_of_tendsto hseq_tendsto
    (Eventually.of_forall fun n ↦ ⟨seq n, hseq_mem n, rfl⟩)

/-- **Proposition 2.1(iii)**: When $X$ is an infinite-dimensional real Hilbert
space, $C_\gamma$ is not closed in `WeakSpace ℝ (X × X)`. -/
theorem not_isClosed_weakSpace_bilinearSet {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (hinf : ¬ FiniteDimensional ℝ X) (γ : ℝ) :
    ¬ IsClosed (toWeakSpace ℝ (X × X) '' bilinearSet γ) := by
  intro hcl
  have huniv : toWeakSpace ℝ (X × X) '' bilinearSet γ = Set.univ := by
    rw [← hcl.closure_eq, closure_weakSpace_bilinearSet_eq_univ hinf γ]
  have hall : ∀ q : X × X, q ∈ bilinearSet γ := fun q ↦ by
    have hmem : toWeakSpace ℝ (X × X) q ∈ toWeakSpace ℝ (X × X) '' bilinearSet γ := by
      rw [huniv]
      trivial
    obtain ⟨q', hq', hqq'⟩ := hmem
    have heq : q' = q := (toWeakSpace ℝ (X × X)).injective hqq'
    rwa [← heq]
  by_cases hγ : γ = 0
  · subst hγ
    have hnt : Nontrivial X := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact hinf inferInstance
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have h0 : ⟪x, x⟫_ℝ = 0 := hall (x, x)
    exact inner_self_ne_zero.mpr hx h0
  · have h0 : ⟪(0 : X), (0 : X)⟫_ℝ = γ := hall (0, 0)
    rw [inner_zero_left] at h0
    exact hγ h0.symm

end Proposition2_1

/-! ### Proposition 2.2: Prox-Regularity and Local Regularity of Projections -/

section Proposition2_2

private lemma innerSL_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Function.Injective (innerSL ℝ : H → H →L[ℝ] ℝ) := fun x y hxy ↦ by
  have h1 := DFunLike.congr_fun hxy (x - y)
  simp only [innerSL_apply_apply] at h1
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by
    rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma continuous_ofLp_prod {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Continuous (WithLp.ofLp : WithLp 2 (X × X) → X × X) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).continuous

private lemma continuous_toLp_prod {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Continuous (WithLp.toLp 2 : X × X → WithLp 2 (X × X)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous

private lemma isClosed_withLp_bilinearSet {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] (γ : ℝ) :
    IsClosed (WithLp.toLp 2 '' bilinearSet (X := X) γ) := by
  have heq : WithLp.toLp 2 '' bilinearSet (X := X) γ =
      WithLp.ofLp ⁻¹' bilinearSet (X := X) γ := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨q, hq, hqz⟩ ↦ hqz ▸ hq, fun hz ↦ ⟨WithLp.ofLp z, hz, rfl⟩⟩
  rw [heq]
  exact (isClosed_bilinearSet γ).preimage continuous_ofLp_prod

private lemma exists_bilinearSet_curve {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ ≠ 0) {x y u v : X}
    (hxy : (x, y) ∈ bilinearSet γ) (huv : ⟪y, u⟫_ℝ + ⟪x, v⟫_ℝ = 0) :
    ∃ (t₁ Ks : ℝ), 0 < t₁ ∧ 0 ≤ Ks ∧ ∀ t : ℝ, 0 < t → t < t₁ →
      ∃ s : ℝ, |s| ≤ Ks * t ^ 2 ∧
        WithLp.toLp 2 (x + t • u + s • y, y + t • v + s • x) ∈
          WithLp.toLp 2 '' bilinearSet γ := by
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [mem_bilinearSet_iff, hx0, inner_zero_left] at hxy; exact hγ hxy.symm
  let M : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have hM_pos : 0 < M := by positivity [norm_pos_iff.mpr hx_ne]
  let α : ℝ := ⟪u, x⟫_ℝ + ⟪y, v⟫_ℝ
  let β : ℝ := ⟪u, v⟫_ℝ
  let Ks : ℝ := 4 * |β| / M
  have hKs_nn : 0 ≤ Ks := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hM_pos.le
  let t₁ : ℝ :=
    min 1 (min (M / 2) (min (M / (2 * (|α| + 1))) ((M / 2) / (8 * |γ| * (|β| + 1)))))
  have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (lt_min (half_pos hM_pos)
    (lt_min (div_pos hM_pos (by positivity)) (div_pos (half_pos hM_pos) (by positivity))))
  refine ⟨t₁, Ks, ht₁_pos, hKs_nn, fun t ht_pos ht_lt ↦ ?_⟩
  let B : ℝ := M + t * α
  let C : ℝ := t ^ 2 * β
  have hB_ge : M / 2 ≤ B := by
    have hmul : t * (|α| + 1) ≤ M / 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (|α| + 1))).mp
        (ht_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      linarith
    have habs : |t * α| ≤ t * (|α| + 1) := by
      rw [abs_mul, abs_of_pos ht_pos]; nlinarith [abs_nonneg α]
    linarith [(abs_le.mp habs).1]
  have hdisc_ge : (M / 2) ^ 2 / 2 ≤ B ^ 2 - 4 * γ * C := by
    have ht_half : t ≤ M / 2 := ht_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul : t * (8 * |γ| * (|β| + 1)) ≤ M / 2 :=
      (le_div_iff₀ (by positivity : 0 < 8 * |γ| * (|β| + 1))).mp
        (ht_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h1 : (8 * |γ| * |β|) * t ≤ M / 2 := by nlinarith [abs_nonneg γ, abs_nonneg β]
    have h4ac : |4 * γ * C| ≤ (M / 2) ^ 2 / 2 := by
      have hC_abs : |4 * γ * C| = ((8 * |γ| * |β|) * t) * t / 2 := by
        dsimp only [C]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (sq_nonneg t)]; ring
      rw [hC_abs, sq]; nlinarith [abs_nonneg γ, abs_nonneg β, sq_nonneg (M / 2)]
    have hB2 : (M / 2) ^ 2 ≤ B ^ 2 := by nlinarith
    linarith [(abs_le.mp h4ac).2]
  let D : ℝ := Real.sqrt (B ^ 2 - 4 * γ * C)
  have hD_sq : D ^ 2 = B ^ 2 - 4 * γ * C := Real.sq_sqrt (le_trans (by positivity) hdisc_ge)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  let s : ℝ := (D - B) / (2 * γ)
  have hs_quad : γ * s ^ 2 + B * s + C = 0 := by
    dsimp only [s]; field_simp [h2γ, hγ]; linarith [hD_sq]
  have hs_alt : s = -2 * C / (B + D) := by
    dsimp only [s]; rw [div_eq_div_iff h2γ (by linarith : B + D ≠ 0)]; linarith [hD_sq]
  refine ⟨s, ?_, ⟨(x + t • u + s • y, y + t • v + s • x), ?_, rfl⟩⟩
  · rw [hs_alt, abs_div, abs_of_pos (by linarith : 0 < B + D),
      div_le_iff₀ (by linarith : 0 < B + D)]
    have hnum : |-2 * C| = (4 * |β|) * (t ^ 2 / 2) := by
      dsimp only [C]
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
        abs_of_nonneg (sq_nonneg t)]; ring
    have hKs_mul : Ks * M = 4 * |β| := div_mul_cancel₀ _ hM_pos.ne'
    have hnum_eq : |-2 * C| = (Ks * t ^ 2) * (M / 2) := by rw [hnum, ← hKs_mul]; ring
    rw [hnum_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hKs_nn (sq_nonneg t))
  · rw [mem_bilinearSet_iff]
    have hxy_eq : ⟪x, y⟫_ℝ = γ := hxy
    have hyx_eq : ⟪y, x⟫_ℝ = γ := by rw [real_inner_comm]; exact hxy
    have hxv_yu : ⟪x, v⟫_ℝ + ⟪u, y⟫_ℝ = 0 := by rw [real_inner_comm y u]; linarith
    calc ⟪x + t • u + s • y, y + t • v + s • x⟫_ℝ
        = ⟪x, y⟫_ℝ + t * (⟪x, v⟫_ℝ + ⟪u, y⟫_ℝ) +
            s * (⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ + t * (⟪u, x⟫_ℝ + ⟪y, v⟫_ℝ)) +
            s ^ 2 * ⟪y, x⟫_ℝ + t ^ 2 * ⟪u, v⟫_ℝ := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial]; ring
      _ = γ + (γ * s ^ 2 + B * s + C) := by
          rw [hxy_eq, hyx_eq, hxv_yu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          dsimp only [B, C, M, α, β]; ring
      _ = γ := by rw [hs_quad, add_zero]

private lemma frechetSubdiff_bilinearSet_apply_eq_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ ≠ 0) {x y : X} (hxy : (x, y) ∈ bilinearSet γ)
    {η : WithLp 2 (X × X) →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.charIndicator (WithLp.toLp 2 '' bilinearSet γ))
      (WithLp.toLp 2 (x, y)))
    {u v : X} (huv : ⟪y, u⟫_ℝ + ⟪x, v⟫_ℝ = 0) :
    η (WithLp.toLp 2 (u, v)) = 0 := by
  let S₂ : Set (WithLp 2 (X × X)) := WithLp.toLp 2 '' bilinearSet γ
  let z : WithLp 2 (X × X) := WithLp.toLp 2 (x, y)
  let n : WithLp 2 (X × X) := WithLp.toLp 2 (y, x)
  have hη_nc :=
    (VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone).mp hη
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hη_nc
  have hnonpos : ∀ (w₁ w₂ : X), ⟪y, w₁⟫_ℝ + ⟪x, w₂⟫_ℝ = 0 →
      η (WithLp.toLp 2 (w₁, w₂)) ≤ 0 := fun w₁ w₂ hw ↦ by
    obtain ⟨t₁, Ks, ht₁_pos, hKs_nn, hcurve⟩ := exists_bilinearSet_curve hγ hxy hw
    refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
    rw [zero_add]
    let d' : WithLp 2 (X × X) := WithLp.toLp 2 (w₁, w₂)
    let C₁ : ℝ := Ks * |η n| + ‖d'‖ + Ks * ‖n‖ + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let ε : ℝ := min 1 (ε₀ / (2 * C₁))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hε₀ (by positivity))
    obtain ⟨δ, hδ_pos, hball⟩ := hη_nc.2 ε hε_pos
    let t : ℝ := min (min 1 (t₁ / 2)) (min (δ / (2 * C₁)) (ε₀ / (2 * C₁)))
    have ht_pos : 0 < t := lt_min (lt_min zero_lt_one (half_pos ht₁_pos))
      (lt_min (div_pos hδ_pos (by positivity)) (div_pos hε₀ (by positivity)))
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    obtain ⟨s, hs_abs, hzt_mem⟩ := hcurve t ht_pos
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ht₁_pos))
    let zt : WithLp 2 (X × X) := WithLp.toLp 2 (x + t • w₁ + s • y, y + t • w₂ + s • x)
    have hdiff : zt - z = t • d' + s • n := by
      apply WithLp.ofLp_injective 2; ext <;> simp [zt, z, d', n, add_assoc, add_sub_cancel_left]
    have hs_t : |s| ≤ Ks * t :=
      hs_abs.trans (mul_le_mul_of_nonneg_left (by nlinarith [ht_pos, ht_le_one]) hKs_nn)
    have hnorm_diff : ‖zt - z‖ ≤ t * C₁ := by
      rw [hdiff]
      have h1 : ‖t • d' + s • n‖ ≤ ‖t • d'‖ + ‖s • n‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs] at h1
      have h2 : |s| * ‖n‖ ≤ (Ks * ‖n‖) * t :=
        (mul_le_mul_of_nonneg_right hs_t (norm_nonneg n)).trans_eq (by ring)
      have h3 : t * C₁ = t * ‖d'‖ + (Ks * ‖n‖) * t + t * (Ks * |η n| + 1) := by
        dsimp only [C₁]; ring
      linarith [mul_nonneg ht_pos.le (by positivity : 0 ≤ Ks * |η n| + 1)]
    have hlt_δ : ‖zt - z‖ < δ := by
      have ht_δ : t ≤ δ / (2 * C₁) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C₁)).mp ht_δ
      linarith
    have hineq := hball zt hzt_mem hlt_δ
    rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hdiff] at hineq
    have hs_term : -s * η n ≤ (t * (Ks * |η n|)) * t := by
      have h1 : -s * η n ≤ |s| * |η n| := (le_abs_self _).trans (by rw [abs_mul, abs_neg])
      exact h1.trans ((mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)).trans_eq (by ring))
    have hε_term : ε * ‖zt - z‖ ≤ (ε₀ / 2) * t := by
      have hε_bd : ε ≤ ε₀ / (2 * C₁) := min_le_right _ _
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C₁)).mp hε_bd
      calc ε * ‖zt - z‖ ≤ (ε * C₁) * t := by
            nlinarith [mul_le_mul_of_nonneg_left hnorm_diff hε_pos.le]
        _ ≤ (ε₀ / 2) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    have hC_ge : Ks * |η n| ≤ C₁ := by
      dsimp only [C₁]; linarith [norm_nonneg d', mul_nonneg hKs_nn (norm_nonneg n)]
    have hprod : (t * (Ks * |η n|)) * t ≤ (t * C₁) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_ge ht_pos.le) ht_pos.le
    have hη_le : η d' ≤ t * C₁ + ε₀ / 2 := (mul_le_mul_iff_right₀ ht_pos).mp (by linarith)
    have ht_ε₀ : t * C₁ ≤ ε₀ / 2 := by
      have ht_bd : t ≤ ε₀ / (2 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C₁)).mp ht_bd
      linarith
    linarith
  have h1 := hnonpos u v huv
  have h2 := hnonpos (-u) (-v) (by rw [inner_neg_right, inner_neg_right]; linarith)
  have hneg : WithLp.toLp 2 (-u, -v) = -WithLp.toLp 2 (u, v) := by
    apply WithLp.ofLp_injective 2; ext <;> simp
  rw [hneg, map_neg] at h2; linarith

private lemma exists_smul_eq_of_mem_frechetSubdiff_bilinearSet {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ ≠ 0) {x y : X} (hxy : (x, y) ∈ bilinearSet γ)
    {η : WithLp 2 (X × X) →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.charIndicator (WithLp.toLp 2 '' bilinearSet γ))
      (WithLp.toLp 2 (x, y))) :
    ∃ μ : ℝ, η = innerSL ℝ (μ • WithLp.toLp 2 (y, x)) := by
  let n : WithLp 2 (X × X) := WithLp.toLp 2 (y, x)
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [mem_bilinearSet_iff, hx0, inner_zero_left] at hxy; exact hγ hxy.symm
  have hn_inner_pos : 0 < ⟪n, n⟫_ℝ := by
    rw [WithLp.prod_inner_apply (𝕜 := ℝ)]
    dsimp only [n]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity [norm_pos_iff.mpr hx_ne]
  refine ⟨η n / ⟪n, n⟫_ℝ, ContinuousLinearMap.ext fun w ↦ ?_⟩
  let c : ℝ := ⟪n, w⟫_ℝ / ⟪n, n⟫_ℝ
  let d : WithLp 2 (X × X) := w - c • n
  have hd_orth : ⟪y, (WithLp.ofLp d).1⟫_ℝ + ⟪x, (WithLp.ofLp d).2⟫_ℝ = 0 := by
    have hnd : ⟪n, d⟫_ℝ = 0 := by
      dsimp only [d, c]
      rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hn_inner_pos.ne', sub_self]
    simpa [WithLp.prod_inner_apply (𝕜 := ℝ), n] using hnd
  have hηd : η d = 0 := frechetSubdiff_bilinearSet_apply_eq_zero hγ hxy hη hd_orth
  calc η w = η (d + c • n) := by rw [sub_add_cancel]
    _ = (η n / ⟪n, n⟫_ℝ) * ⟪n, w⟫_ℝ := by
        rw [map_add, map_smul, smul_eq_mul, hηd, zero_add]; dsimp only [c]; ring
    _ = innerSL ℝ ((η n / ⟪n, n⟫_ℝ) • n) w := by rw [innerSL_apply_apply, real_inner_smul_left]

private lemma exists_smul_eq_of_mem_innerLimitingSubdiff_bilinearSet {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ ≠ 0) {x y : X}
    (hxy : (x, y) ∈ bilinearSet γ) {w : WithLp 2 (X × X)}
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff
      (VariationalAnalysis.charIndicator (WithLp.toLp 2 '' bilinearSet γ))
      (WithLp.toLp 2 (x, y))) :
    ∃ μ : ℝ, w = μ • WithLp.toLp 2 (y, x) := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_iff] at hw
  rcases hw with ⟨_, _, u, η, hmem, hu, _, hη⟩
  have hu_mem : ∀ k, WithLp.ofLp (u k) ∈ bilinearSet γ := fun k ↦ by
    obtain ⟨q, hq, hqu⟩ :=
      ((VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone).mp
        (hmem k)).1
    rwa [← congrArg WithLp.ofLp hqu]
  let N : ℕ → WithLp 2 (X × X) := fun k ↦
    WithLp.toLp 2 ((WithLp.ofLp (u k)).2, (WithLp.ofLp (u k)).1)
  let N₀ : WithLp 2 (X × X) := WithLp.toLp 2 (y, x)
  have hN_lim : Tendsto N atTop (𝓝 N₀) :=
    (continuous_toLp_prod.tendsto (y, x)).comp
      ((continuous_snd.comp continuous_ofLp_prod |>.tendsto _ |>.comp hu).prodMk_nhds
        (continuous_fst.comp continuous_ofLp_prod |>.tendsto _ |>.comp hu))
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [mem_bilinearSet_iff, hx0, inner_zero_left] at hxy; exact hγ hxy.symm
  have hN₀_inner_pos : 0 < ⟪N₀, N₀⟫_ℝ := by
    rw [WithLp.prod_inner_apply (𝕜 := ℝ)]
    dsimp only [N₀]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity [norm_pos_iff.mpr hx_ne]
  have hrepr : ∀ k, η k = innerSL ℝ (((η k) (N k) / ⟪N k, N k⟫_ℝ) • N k) := fun k ↦ by
    obtain ⟨μk, hμk⟩ := exists_smul_eq_of_mem_frechetSubdiff_bilinearSet hγ (hu_mem k) (hmem k)
    have hNk_ne : ⟪N k, N k⟫_ℝ ≠ 0 := by
      have hxk_ne : (WithLp.ofLp (u k)).1 ≠ 0 := fun hx0 ↦ by
        have hk := hu_mem k
        rw [mem_bilinearSet_iff, hx0, inner_zero_left] at hk; exact hγ hk.symm
      rw [WithLp.prod_inner_apply (𝕜 := ℝ)]
      dsimp only [N]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      positivity [norm_pos_iff.mpr hxk_ne]
    have hμk_eq : μk = (η k) (N k) / ⟪N k, N k⟫_ℝ := by
      rw [hμk, innerSL_apply_apply, real_inner_smul_left, mul_div_cancel_right₀ _ hNk_ne]
    rwa [← hμk_eq]
  let μ : ℝ := ⟪w, N₀⟫_ℝ / ⟪N₀, N₀⟫_ℝ
  have hμ_lim : Tendsto (fun k ↦ (η k) (N k) / ⟪N k, N k⟫_ℝ) atTop (𝓝 μ) := by
    have heval_lim : Tendsto (fun k ↦ (η k) (N k)) atTop (𝓝 ⟪w, N₀⟫_ℝ) := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ w, N₀)).comp
          (hη.prodMk_nhds hN_lim)
    exact heval_lim.div
      ((continuous_id.inner continuous_id).continuousAt.tendsto.comp hN_lim) hN₀_inner_pos.ne'
  have hη_lim2 : Tendsto η atTop (𝓝 (innerSL ℝ (μ • N₀))) :=
    (((innerSL ℝ).continuous.tendsto (μ • N₀)).comp (hμ_lim.smul hN_lim)).congr
      fun k ↦ (hrepr k).symm
  exact ⟨μ, innerSL_injective (tendsto_nhds_unique hη hη_lim2)⟩

private lemma norm_withLp_swap_eq {X : Type*} [SeminormedAddCommGroup X] (q : X × X) :
    ‖WithLp.toLp 2 (q.2, q.1)‖ = ‖WithLp.toLp 2 q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖q.2‖ ^ 2 + ‖q.1‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2; ring

private lemma inner_smul_swap_sub_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {γ : ℝ} {q q' : X × X} (hq : q ∈ bilinearSet γ) (hq' : q' ∈ bilinearSet γ) (μ : ℝ) :
    ⟪WithLp.toLp 2 (μ • q.2, μ • q.1), WithLp.toLp 2 q' - WithLp.toLp 2 q⟫_ℝ =
      -μ * ⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ := by
  rw [WithLp.prod_inner_apply (𝕜 := ℝ)]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_smul_left,
    inner_sub_right, inner_sub_left]
  rw [real_inner_comm q.2 q'.1, ← real_inner_comm q.2 q.1]
  have h1 : ⟪q.1, q.2⟫_ℝ = γ := hq
  have h2 : ⟪q'.1, q'.2⟫_ℝ = γ := hq'
  rw [h1, h2]; ring

/-- **Proposition 2.2(i)**: When $\gamma \neq 0$, the
indicator function of $C_\gamma$ is prox-regular at every point $(x, y) \in C_\gamma$. -/
theorem isProxRegularAt_bilinearSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {γ : ℝ} (hγ : γ ≠ 0) {p : X × X} (hp : p ∈ bilinearSet γ) :
    VariationalAnalysis.IsProxRegularAt
      (VariationalAnalysis.charIndicator (WithLp.toLp 2 '' bilinearSet γ)) (WithLp.toLp 2 p) := by
  let S₂ : Set (WithLp 2 (X × X)) := WithLp.toLp 2 '' bilinearSet γ
  let f : WithLp 2 (X × X) → EReal := VariationalAnalysis.charIndicator S₂
  let z₀ : WithLp 2 (X × X) := WithLp.toLp 2 p
  have hfz₀ : f z₀ = 0 := VariationalAnalysis.charIndicator_of_mem ⟨p, hp, rfl⟩
  have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f z₀ := by
    refine ⟨by simp [hfz₀], by simp [hfz₀], 1, zero_lt_one, fun α _ ↦ ?_⟩
    by_cases hα : α < 0
    · have hemp : {v : WithLp 2 (X × X) | ‖v - z₀‖ ≤ 1 ∧ f v ≤ (α : EReal)} = ∅ := by
        ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hle
        by_cases hv : v ∈ S₂
        · rw [show f v = 0 from VariationalAnalysis.charIndicator_of_mem hv, ← EReal.coe_zero,
            EReal.coe_le_coe_iff] at hle; linarith
        · exact EReal.coe_ne_top α
            (top_le_iff.mp (VariationalAnalysis.charIndicator_of_notMem hv ▸ hle))
      rw [hemp]; exact isClosed_empty
    · push Not at hα
      have hset : {v : WithLp 2 (X × X) | ‖v - z₀‖ ≤ 1 ∧ f v ≤ (α : EReal)} =
          Metric.closedBall z₀ 1 ∩ S₂ := by
        ext v; simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
        refine and_congr_right' ⟨fun hle ↦ ?_, fun hv ↦ ?_⟩
        · by_contra hv
          exact EReal.coe_ne_top α
            (top_le_iff.mp (VariationalAnalysis.charIndicator_of_notMem hv ▸ hle))
        · rw [show f v = 0 from VariationalAnalysis.charIndicator_of_mem hv, ← EReal.coe_zero,
            EReal.coe_le_coe_iff]; exact hα
      rw [hset]; exact Metric.isClosed_closedBall.inter (isClosed_withLp_bilinearSet γ)
  have hp1_ne : p.1 ≠ 0 := fun hp0 ↦ by
    rw [mem_bilinearSet_iff, hp0, inner_zero_left] at hp; exact hγ hp.symm
  have hz₀_norm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun hz0 ↦
    hp1_ne (congrArg (fun u : WithLp 2 (X × X) ↦ (WithLp.ofLp u).1) hz0)
  refine ⟨hlsc, fun wBar hwBar ↦ ⟨hlsc, hwBar, ?_⟩⟩
  let ε : ℝ := min (‖z₀‖ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hz₀_norm_pos) zero_lt_one
  let r : ℝ := (‖wBar‖ + ε) / (‖z₀‖ / 2)
  refine ⟨ε, hε_pos, r, div_nonneg (by positivity) (half_pos hz₀_norm_pos).le, ?_⟩
  intro z hz z' hz' _ w ⟨hw, hw_ball⟩
  by_cases hz'_mem : z' ∈ S₂
  · have hz_mem : z ∈ S₂ := by
      by_contra hnot; exact hw.2.1 (VariationalAnalysis.charIndicator_of_notMem hnot)
    obtain ⟨q, hq, rfl⟩ := hz_mem
    obtain ⟨q', hq', rfl⟩ := hz'_mem
    obtain ⟨μ, rfl⟩ := exists_smul_eq_of_mem_innerLimitingSubdiff_bilinearSet hγ hq hw
    have hq_norm_ge : ‖z₀‖ / 2 ≤ ‖WithLp.toLp 2 q‖ := by
      have hd : ‖WithLp.toLp 2 q - z₀‖ ≤ ‖z₀‖ / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz :
          ‖WithLp.toLp 2 q - z₀‖ ≤ ε).trans (min_le_left _ _)
      have htri : ‖z₀‖ ≤ ‖WithLp.toLp 2 q‖ + ‖z₀ - WithLp.toLp 2 q‖ := by
        simpa [sub_add_cancel] using norm_add_le (WithLp.toLp 2 q) (z₀ - WithLp.toLp 2 q)
      rw [norm_sub_rev z₀] at htri; linarith
    have hw_norm_le : ‖μ • WithLp.toLp 2 (q.2, q.1)‖ ≤ ‖wBar‖ + ε := by
      have hd : ‖μ • WithLp.toLp 2 (q.2, q.1) - wBar‖ ≤ ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw_ball
      have htri := norm_add_le wBar (μ • WithLp.toLp 2 (q.2, q.1) - wBar)
      rw [add_sub_cancel] at htri; linarith
    have hμ_abs : |μ| ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, norm_withLp_swap_eq] at hw_norm_le
      exact (le_div_iff₀ (half_pos hz₀_norm_pos)).mpr
        ((mul_le_mul_of_nonneg_left hq_norm_ge (abs_nonneg μ)).trans hw_norm_le)
    have hinner_le : ⟪μ • WithLp.toLp 2 (q.2, q.1), WithLp.toLp 2 q' - WithLp.toLp 2 q⟫_ℝ ≤
        (r / 2) * ‖WithLp.toLp 2 q' - WithLp.toLp 2 q‖ ^ 2 := by
      have hsmul : μ • WithLp.toLp 2 (q.2, q.1) = WithLp.toLp 2 (μ • q.2, μ • q.1) := rfl
      rw [hsmul, inner_smul_swap_sub_eq hq hq' μ]
      have hamgm : ‖q'.1 - q.1‖ * ‖q'.2 - q.2‖ ≤
          ‖WithLp.toLp 2 q' - WithLp.toLp 2 q‖ ^ 2 / 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖q'.1 - q.1‖ * ‖q'.2 - q.2‖ ≤ (‖q'.1 - q.1‖ ^ 2 + ‖q'.2 - q.2‖ ^ 2) / 2
        nlinarith [sq_nonneg (‖q'.1 - q.1‖ - ‖q'.2 - q.2‖)]
      have habs_prod : -μ * ⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ ≤
          |μ| * |⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ| := by
        have h1 := le_abs_self (-μ * ⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ); rwa [abs_mul, abs_neg] at h1
      calc -μ * ⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ
          ≤ |μ| * |⟪q'.1 - q.1, q'.2 - q.2⟫_ℝ| := habs_prod
        _ ≤ r * (‖WithLp.toLp 2 q' - WithLp.toLp 2 q‖ ^ 2 / 2) :=
            mul_le_mul hμ_abs ((abs_real_inner_le_norm _ _).trans hamgm) (abs_nonneg _)
              (div_nonneg (by positivity) (half_pos hz₀_norm_pos).le)
        _ = (r / 2) * ‖WithLp.toLp 2 q' - WithLp.toLp 2 q‖ ^ 2 := by ring
    have hq_mem2 : WithLp.toLp 2 q ∈ S₂ := ⟨q, hq, rfl⟩
    have hq'_mem2 : WithLp.toLp 2 q' ∈ S₂ := ⟨q', hq', rfl⟩
    rw [VariationalAnalysis.charIndicator_of_mem hq_mem2,
      VariationalAnalysis.charIndicator_of_mem hq'_mem2,
      EReal.toReal_zero, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
  · rw [VariationalAnalysis.charIndicator_of_notMem hz'_mem]; exact le_top

private lemma nonempty_projSet_hyperbolaSet_of_pos {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {c : ℝ} (hc : 0 < c) (w₀ : X × X) :
    (projSet (hyperbolaSet c) w₀).Nonempty := by
  classical
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
  let e₀ : X := (‖x₁‖)⁻¹ • x₁
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₁)]
  let dir : X → X := fun w ↦ if w = 0 then e₀ else (‖w‖)⁻¹ • w
  have hdir_norm : ∀ w : X, ‖dir w‖ = 1 := fun w ↦ by
    dsimp only [dir]; split_ifs with hw
    · exact he₀
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hdir_inner : ∀ w : X, ⟪w, dir w⟫_ℝ = ‖w‖ := fun w ↦ by
    dsimp only [dir]; split_ifs with hw
    · simp [hw]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 - q.2 ^ 2 = 2 * c}
  let g : ℝ × ℝ → ℝ := fun q ↦ (q.1 - ‖w₀.1‖) ^ 2 + (q.2 - ‖w₀.2‖) ^ 2
  let q₀ : ℝ × ℝ := (√(2 * c), 0)
  have hq₀_K : q₀ ∈ K := ⟨Real.sqrt_nonneg _, le_rfl, by
    dsimp only [q₀]; rw [Real.sq_sqrt (by linarith)]; ring⟩
  let R : ℝ := √(g q₀) + 1
  let K' : Set (ℝ × ℝ) := K ∩ Metric.closedBall (‖w₀.1‖, ‖w₀.2‖) R
  have hK'_comp : IsCompact K' := Metric.isCompact_of_isClosed_isBounded
    (((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq ((continuous_fst.pow 2).sub (continuous_snd.pow 2)) continuous_const))).inter
      Metric.isClosed_closedBall)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hdist_le_sqrt_g : ∀ q : ℝ × ℝ, dist q (‖w₀.1‖, ‖w₀.2‖) ≤ √(g q) := fun q ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    exact ⟨by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩
  have hq₀_K' : q₀ ∈ K' := ⟨hq₀_K, Metric.mem_closedBall.mpr <|
    (hdist_le_sqrt_g q₀).trans (by dsimp only [R]; linarith)⟩
  obtain ⟨qstar, hqstar_K', hqstar_min⟩ :=
    hK'_comp.exists_isMinOn ⟨q₀, hq₀_K'⟩ (by fun_prop : ContinuousOn g K')
  have hqstar_all : ∀ q ∈ K, g qstar ≤ g q := fun q hq ↦ by
    by_cases hq' : q ∈ K'
    · exact hqstar_min hq'
    · have hnot_ball : q ∉ Metric.closedBall (‖w₀.1‖, ‖w₀.2‖) R := fun hb ↦ hq' ⟨hq, hb⟩
      rw [Metric.mem_closedBall, not_le] at hnot_ball
      have hlt : √(g q₀) < √(g q) := by linarith [hdist_le_sqrt_g q]
      exact (hqstar_min hq₀_K').trans
        ((Real.sqrt_lt_sqrt_iff (by dsimp only [g]; positivity)).mp hlt).le
  refine ⟨(qstar.1 • dir w₀.1, qstar.2 • dir w₀.2), mem_projSet_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_hyperbolaSet_iff, norm_smul, norm_smul, hdir_norm, hdir_norm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hqstar_K'.1.1, abs_of_nonneg hqstar_K'.1.2.1,
      mul_one, mul_one]; exact hqstar_K'.1.2.2
  · intro u hv
    have hnorm_smul_sub : ∀ (a : ℝ) (w : X),
        ‖a • dir w - w‖ ^ 2 = (a - ‖w‖) ^ 2 := fun a w ↦ by
      rw [norm_sub_sq_real, norm_smul, hdir_norm, Real.norm_eq_abs, mul_one, sq_abs,
        real_inner_smul_left, ← real_inner_comm (dir w) w, hdir_inner]; ring
    have hquad_eq : quadObj w₀.1 w₀.2 (qstar.1 • dir w₀.1) (qstar.2 • dir w₀.2) = g qstar := by
      rw [quadObj_apply, hnorm_smul_sub, hnorm_smul_sub]
    have hquad_ge : g (‖u.1‖, ‖u.2‖) ≤ quadObj w₀.1 w₀.2 u.1 u.2 := by
      rw [quadObj_apply, norm_sub_sq_real, norm_sub_sq_real]
      have hcs1 := (le_abs_self ⟪u.1, w₀.1⟫_ℝ).trans (abs_real_inner_le_norm _ _)
      have hcs2 := (le_abs_self ⟪u.2, w₀.2⟫_ℝ).trans (abs_real_inner_le_norm _ _)
      dsimp only [g]; nlinarith
    linarith [hqstar_all (‖u.1‖, ‖u.2‖) ⟨norm_nonneg _, norm_nonneg _, hv⟩]

private lemma nonempty_projSet_bilinearSet {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {γ : ℝ} (hγ : γ ≠ 0) (z : X × X) :
    (projSet (bilinearSet γ) z).Nonempty := by
  rw [projSet_bilinearSet_eq_rotOp]
  refine Set.Nonempty.image _ ?_
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · rw [projSet_hyperbolaSet_neg_eq]
    exact Set.Nonempty.image _ (nonempty_projSet_hyperbolaSet_of_pos (neg_pos.mpr hneg) _)
  · exact nonempty_projSet_hyperbolaSet_of_pos hpos _

private lemma mem_frechetNormalCone_of_mem_nearestPts {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {w y : H} (hy : y ∈ VariationalAnalysis.nearestPts S w) :
    innerSL ℝ (w - y) ∈ VariationalAnalysis.frechetNormalCone S y := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hy.1, fun ε hε ↦ ⟨2 * ε, by positivity, fun z hzS hdist ↦ ?_⟩⟩
  have hle : dist w y ≤ dist w z := hy.2 z hzS
  rw [dist_eq_norm, dist_eq_norm] at hle
  have hsq : ‖w - y‖ ^ 2 ≤ ‖(w - y) - (z - y)‖ ^ 2 := by
    rw [show (w - y) - (z - y) = w - z by abel]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  rw [norm_sub_sq_real (w - y) (z - y), innerSL_apply_apply] at *
  have h2 : (1 / 2) * ‖z - y‖ ^ 2 ≤ ε * ‖z - y‖ := by rw [sq]; nlinarith [norm_nonneg (z - y)]
  linarith

/-- **Proposition 2.2(ii)**: When $\gamma \neq 0$,
for every $p = (x, y) \in C_\gamma$ there exists a neighborhood $U \in \mathcal{N}(p)$ on which
the projection onto $C_\gamma$ is single-valued, monotone, and Lipschitz continuous. -/
theorem exists_nhds_projSet_singleton_monotone_lipschitz {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ ≠ 0) {p : X × X}
    (hp : p ∈ bilinearSet γ) :
    ∃ (U : Set (X × X)) (P : X × X → X × X),
      U ∈ 𝓝 p ∧
      (∀ z ∈ U, projSet (bilinearSet γ) z = {P z}) ∧
      (∀ z₁ ∈ U, ∀ z₂ ∈ U,
        0 ≤ ⟪WithLp.toLp 2 (P z₁) - WithLp.toLp 2 (P z₂),
             WithLp.toLp 2 z₁ - WithLp.toLp 2 z₂⟫_ℝ) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun z : WithLp 2 (X × X) ↦ WithLp.toLp 2 (P (WithLp.ofLp z))) (WithLp.ofLp ⁻¹' U) := by
  classical
  have hp1_ne : p.1 ≠ 0 := fun hp0 ↦ by
    rw [mem_bilinearSet_iff, hp0, inner_zero_left] at hp; exact hγ hp.symm
  have : Nontrivial X := ⟨⟨p.1, 0, hp1_ne⟩⟩
  let z₀ : WithLp 2 (X × X) := WithLp.toLp 2 p
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun hz0 ↦
    hp1_ne (congrArg (fun u : WithLp 2 (X × X) ↦ (WithLp.ofLp u).1) hz0)
  let δ : ℝ := ‖z₀‖ / 8
  have hδ_pos : 0 < δ := by positivity
  let U : Set (X × X) := WithLp.toLp 2 ⁻¹' Metric.ball z₀ δ
  have hU_nhds : U ∈ 𝓝 p :=
    (continuous_toLp_prod.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds z₀ hδ_pos)
  have hproj_ne := nonempty_projSet_bilinearSet (X := X) hγ
  let P : X × X → X × X := fun z ↦ Classical.choose (hproj_ne z)
  have hP_mem : ∀ z : X × X, P z ∈ projSet (bilinearSet γ) z :=
    fun z ↦ Classical.choose_spec (hproj_ne z)
  have hkey : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ q₁ ∈ projSet (bilinearSet γ) z₁,
      ∀ q₂ ∈ projSet (bilinearSet γ) z₂,
      (5 / 6 : ℝ) * ‖WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂‖ ^ 2 ≤
        ⟪WithLp.toLp 2 q₁ - WithLp.toLp 2 q₂, WithLp.toLp 2 z₁ - WithLp.toLp 2 z₂⟫_ℝ := by
    have hrepr_bd : ∀ z ∈ U, ∀ q ∈ projSet (bilinearSet γ) z,
        ∃ μ : ℝ, |μ| ≤ 1 / 6 ∧
          WithLp.toLp 2 z - WithLp.toLp 2 q = μ • WithLp.toLp 2 (q.2, q.1) := by
      intro z hz q hq
      have hq_near := mem_projSet_iff_mem_nearestPts.mp hq
      have hz_lt : ‖WithLp.toLp 2 z - z₀‖ < δ := by
        simpa [U, Metric.mem_ball, dist_eq_norm] using hz
      have hdist_zq : ‖WithLp.toLp 2 z - WithLp.toLp 2 q‖ < δ := by
        have hle := hq_near.2 z₀ ⟨p, hp, rfl⟩
        rw [dist_eq_norm, dist_eq_norm] at hle; exact hle.trans_lt hz_lt
      have hq_norm_ge : (3 / 4 : ℝ) * ‖z₀‖ ≤ ‖WithLp.toLp 2 q‖ := by
        have htri1 : ‖WithLp.toLp 2 q - z₀‖ ≤
            ‖WithLp.toLp 2 q - WithLp.toLp 2 z‖ + ‖WithLp.toLp 2 z - z₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (WithLp.toLp 2 q - WithLp.toLp 2 z) (WithLp.toLp 2 z - z₀)
        rw [norm_sub_rev (WithLp.toLp 2 q) (WithLp.toLp 2 z)] at htri1
        have htri2 : ‖z₀‖ ≤ ‖WithLp.toLp 2 q‖ + ‖z₀ - WithLp.toLp 2 q‖ := by
          simpa [sub_add_cancel] using norm_add_le (WithLp.toLp 2 q) (z₀ - WithLp.toLp 2 q)
        rw [norm_sub_rev z₀ (WithLp.toLp 2 q)] at htri2
        dsimp only [δ] at hdist_zq hz_lt; linarith
      obtain ⟨μ, hμ⟩ :=
        exists_smul_eq_of_mem_frechetSubdiff_bilinearSet hγ (mem_projSet_iff.mp hq).1
          (VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.mpr
            (mem_frechetNormalCone_of_mem_nearestPts hq_near))
      have hvec : WithLp.toLp 2 z - WithLp.toLp 2 q = μ • WithLp.toLp 2 (q.2, q.1) :=
        innerSL_injective hμ
      refine ⟨μ, ?_, hvec⟩
      have hnorm_eq := congrArg norm hvec
      rw [norm_smul, Real.norm_eq_abs, norm_withLp_swap_eq] at hnorm_eq
      have hmul : |μ| * ((3 / 4 : ℝ) * ‖z₀‖) ≤ δ :=
        (mul_le_mul_of_nonneg_left hq_norm_ge (abs_nonneg μ)).trans
          (hnorm_eq.symm.trans_le hdist_zq.le)
      dsimp only [δ] at hmul; nlinarith
    intro z₁ hz₁ z₂ hz₂ q₁ hq₁ q₂ hq₂
    obtain ⟨μ₁, hμ₁_bd, hvec₁⟩ := hrepr_bd z₁ hz₁ q₁ hq₁
    obtain ⟨μ₂, hμ₂_bd, hvec₂⟩ := hrepr_bd z₂ hz₂ q₂ hq₂
    let y₁ : WithLp 2 (X × X) := WithLp.toLp 2 q₁
    let y₂ : WithLp 2 (X × X) := WithLp.toLp 2 q₂
    let w₁ : WithLp 2 (X × X) := WithLp.toLp 2 z₁
    let w₂ : WithLp 2 (X × X) := WithLp.toLp 2 z₂
    have ht1 : ⟪y₁ - y₂, w₁ - y₁⟫_ℝ = μ₁ * ⟪q₂.1 - q₁.1, q₂.2 - q₁.2⟫_ℝ := by
      have hsmul : μ₁ • WithLp.toLp 2 (q₁.2, q₁.1) = WithLp.toLp 2 (μ₁ • q₁.2, μ₁ • q₁.1) := rfl
      rw [hvec₁, hsmul, real_inner_comm, show y₁ - y₂ = -(y₂ - y₁) by abel, inner_neg_right,
        inner_smul_swap_sub_eq (mem_projSet_iff.mp hq₁).1 (mem_projSet_iff.mp hq₂).1 μ₁]; ring
    have ht2 : ⟪y₁ - y₂, w₂ - y₂⟫_ℝ = -μ₂ * ⟪q₁.1 - q₂.1, q₁.2 - q₂.2⟫_ℝ := by
      have hsmul : μ₂ • WithLp.toLp 2 (q₂.2, q₂.1) = WithLp.toLp 2 (μ₂ • q₂.2, μ₂ • q₂.1) := rfl
      rw [hvec₂, hsmul, real_inner_comm]
      exact inner_smul_swap_sub_eq (mem_projSet_iff.mp hq₂).1 (mem_projSet_iff.mp hq₁).1 μ₂
    have hcross_eq : ⟪q₂.1 - q₁.1, q₂.2 - q₁.2⟫_ℝ = ⟪q₁.1 - q₂.1, q₁.2 - q₂.2⟫_ℝ := by
      rw [show q₂.1 - q₁.1 = -(q₁.1 - q₂.1) by abel,
        show q₂.2 - q₁.2 = -(q₁.2 - q₂.2) by abel, inner_neg_left, inner_neg_right, neg_neg]
    have hrem_abs : |⟪y₁ - y₂, (w₁ - y₁) - (w₂ - y₂)⟫_ℝ| ≤ (1 / 6 : ℝ) * ‖y₁ - y₂‖ ^ 2 := by
      have hrem : ⟪y₁ - y₂, (w₁ - y₁) - (w₂ - y₂)⟫_ℝ =
          (μ₁ + μ₂) * ⟪q₁.1 - q₂.1, q₁.2 - q₂.2⟫_ℝ := by
        rw [inner_sub_right, ht1, ht2, hcross_eq]; ring
      have hamgm : ‖q₁.1 - q₂.1‖ * ‖q₁.2 - q₂.2‖ ≤ ‖y₁ - y₂‖ ^ 2 / 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖q₁.1 - q₂.1‖ * ‖q₁.2 - q₂.2‖ ≤ (‖q₁.1 - q₂.1‖ ^ 2 + ‖q₁.2 - q₂.2‖ ^ 2) / 2
        nlinarith [sq_nonneg (‖q₁.1 - q₂.1‖ - ‖q₁.2 - q₂.2‖)]
      rw [hrem, abs_mul]
      calc |μ₁ + μ₂| * |⟪q₁.1 - q₂.1, q₁.2 - q₂.2⟫_ℝ|
          ≤ (1 / 3 : ℝ) * (‖y₁ - y₂‖ ^ 2 / 2) :=
            mul_le_mul ((abs_add_le μ₁ μ₂).trans (by linarith))
              ((abs_real_inner_le_norm _ _).trans hamgm) (abs_nonneg _) (by norm_num)
        _ = (1 / 6 : ℝ) * ‖y₁ - y₂‖ ^ 2 := by ring
    have hinner_split : ⟪y₁ - y₂, w₁ - w₂⟫_ℝ =
        ‖y₁ - y₂‖ ^ 2 + ⟪y₁ - y₂, (w₁ - y₁) - (w₂ - y₂)⟫_ℝ := by
      rw [show w₁ - w₂ = (y₁ - y₂) + ((w₁ - y₁) - (w₂ - y₂)) by abel,
        inner_add_right, real_inner_self_eq_norm_sq]
    linarith [(abs_le.mp hrem_abs).1]
  refine ⟨U, P, hU_nhds, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_, 6 / 5, ?_⟩
  · ext q; simp only [Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hP_mem z⟩
    have hle := hkey z hz z hz q hq (P z) (hP_mem z)
    rw [sub_self, inner_zero_right] at hle
    have hnorm0 : ‖WithLp.toLp 2 q - WithLp.toLp 2 (P z)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 q - WithLp.toLp 2 (P z))])
        (norm_nonneg _)
    exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  · exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans
      (hkey z₁ hz₁ z₂ hz₂ (P z₁) (hP_mem z₁) (P z₂) (hP_mem z₂))
  · refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    let dP : WithLp 2 (X × X) :=
      WithLp.toLp 2 (P (WithLp.ofLp w₁)) - WithLp.toLp 2 (P (WithLp.ofLp w₂))
    have hle := hkey (WithLp.ofLp w₁) hw₁ (WithLp.ofLp w₂) hw₂
      (P (WithLp.ofLp w₁)) (hP_mem _) (P (WithLp.ofLp w₂)) (hP_mem _)
    have hcs := (le_abs_self ⟪dP, w₁ - w₂⟫_ℝ).trans (abs_real_inner_le_norm _ _)
    change (5 / 6 : ℝ) * ‖dP‖ ^ 2 ≤ ⟪dP, w₁ - w₂⟫_ℝ at hle
    by_cases hd0 : ‖dP‖ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < ‖dP‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hmul : (5 / 6 : ℝ) * ‖dP‖ ≤ ‖w₁ - w₂‖ :=
        (mul_le_mul_iff_right₀ hd_pos).mp (by rw [sq] at hle; linarith)
      change ‖dP‖ ≤ ((6 / 5 : ℝ≥0) : ℝ) * ‖w₁ - w₂‖
      norm_num; linarith

end Proposition2_2

end Papers.arxiv_2112_02181
