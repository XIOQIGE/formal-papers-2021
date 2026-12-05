module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.EquilibriumPressure

import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Circle.MapLift
import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Gibbs Property, Theorem 2, and Literal `Prop1` Erratum Witness (`arXiv:2111.12882`)

Formalizes the Gibbs property of the equilibrium measure $\mu = h\nu$, Theorem 3
(`t:Theorem 2`, `main.tex:221-229`), and the source erratum counterexample for the
literal radius claim in Proposition 16 (`Prop1`, `main.tex:917-921`):

- `proposition_gibbs_repaired`: repaired Gibbs bounds for every
  $r \in (0, \min(\varrho_1, \varrho_0 / 2))$ where $\varrho_0$ is a preimage separation radius.
- `theorem_2_equilibrium_and_gibbs`: full statement of Theorem 2 combining invariance,
  variational pressure equality, strict uniqueness of the equilibrium measure, and the Gibbs
  property for sufficiently small $r > 0$.
- `counterexample_literal_prop1`: disproof under standard Lean axioms showing that the literal
  Gibbs statement over all $r \in (0, \varrho_1)$ fails (realized by $V(x) = 20 \sqrt{x}$,
  $\omega(x) = x^{3/4}$, $\Omega(x) = x^{1/4}$, $f = 0$, $\varrho_1 = 0.045$, $C_1 = 1.8$,
  and $r = 0.04$).
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function MeasureTheory Set

/-! ### Shared Jacobian-Iterate and Topological Positivity Helpers -/

private lemma measurableSet_image_circleMapOfCoeff {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    MeasurableSet (circleMapOfCoeff V '' A) := by
  have hP := isMeasurablePartition_branchPartition hV
  have hbr := hasMeasurableInverseBranches_branchPartition hV
  have hdecomp : A = ⋃ i : Fin (branchCount V), A ∩ branchPartition V i := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hP.exists_mem x; ⟨i, hx, hi⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hdecomp, Set.image_iUnion]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have himg : circleMapOfCoeff V '' (A ∩ branchPartition V i) =
      branchInv V i.1 ⁻¹' (A ∩ branchPartition V i) := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ?_,
      fun hx ↦ ⟨branchInv V i.1 x, hx, circleMapOfCoeff_branchInv hV i.1 x⟩⟩
    simpa only [Set.mem_preimage, hbr.left_inv i hy.2] using hy
  rw [himg]
  exact ((hA.inter (hP.measurableSet i)).preimage (measurable_branchInv hV i.1))

private lemma lintegral_image_mul_of_isJacobian {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {μ : Measure UnitAddCircle}
    {J : UnitAddCircle → ℝ} (hJ : IsJacobian (circleMapOfCoeff V) μ J)
    {A : Set UnitAddCircle} (hA : MeasurableSet A)
    (hA_inj : Set.InjOn (circleMapOfCoeff V) A) {φ : UnitAddCircle → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ y in circleMapOfCoeff V '' A, φ y ∂μ =
      ∫⁻ x in A, φ (circleMapOfCoeff V x) * ENNReal.ofReal (J x) ∂μ := by
  let T := circleMapOfCoeff V
  have hT_meas : Measurable T := (continuous_circleMapOfCoeff hV).measurable
  have hJ_meas : Measurable J := (isJacobian_iff.mp hJ).1
  have hJ_eq := (isJacobian_iff.mp hJ).2.2
  let m₁ : Measure UnitAddCircle :=
    Measure.map T ((μ.restrict A).withDensity (fun x ↦ ENNReal.ofReal (J x)))
  let m₂ : Measure UnitAddCircle := μ.restrict (T '' A)
  have hm_eq : m₁ = m₂ := by
    refine Measure.ext fun s hs ↦ ?_
    have hTA_inter : T '' (A ∩ T ⁻¹' s) = (T '' A) ∩ s := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨x, ⟨hxA, hxs⟩, hxy⟩ ↦ ⟨⟨x, hxA, hxy⟩, hxy ▸ hxs⟩,
        fun ⟨⟨x, hxA, hxy⟩, hys⟩ ↦ ⟨x, ⟨hxA, hxy ▸ hys⟩, hxy⟩⟩
    rw [Measure.map_apply hT_meas hs,
      withDensity_apply (fun x ↦ ENNReal.ofReal (J x)) (hs.preimage hT_meas),
      Measure.restrict_restrict (hs.preimage hT_meas), Set.inter_comm (T ⁻¹' s) A,
      ← hJ_eq (A ∩ T ⁻¹' s) (hA.inter (hs.preimage hT_meas))
        (hA_inj.mono Set.inter_subset_left),
      hTA_inter, Measure.restrict_apply hs, Set.inter_comm s (T '' A)]
  change ∫⁻ y, φ y ∂m₂ = _
  rw [← hm_eq, lintegral_map hφ hT_meas]
  change ∫⁻ x, (φ ∘ T) x ∂((μ.restrict A).withDensity fun x ↦ ENNReal.ofReal (J x)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hJ_meas.ennreal_ofReal (hφ.comp hT_meas)]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Function.comp_apply, Pi.mul_apply]
  exact mul_comm _ _

private lemma isJacobian_iterate {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {f h : C(UnitAddCircle, ℝ)} {μ : Measure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hJ : IsJacobian (circleMapOfCoeff V) μ
      (fun y ↦ χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y))) :
    ∀ n : ℕ, IsJacobian ((circleMapOfCoeff V)^[n]) μ
      (fun y ↦ χ ^ n * (h ((circleMapOfCoeff V)^[n] y) / h y) *
        Real.exp (-birkhoffSum (circleMapOfCoeff V) f n y)) := by
  let T := circleMapOfCoeff V
  have hT_cont := continuous_circleMapOfCoeff hV
  have hB_cont : ∀ m : ℕ, Continuous (birkhoffSum T f m) := fun m ↦ by
    induction m with
    | zero => rw [birkhoffSum_zero]; exact continuous_zero
    | succ k ihk =>
      have heq : birkhoffSum T f (k + 1) = fun x ↦ birkhoffSum T f k x + f (T^[k] x) :=
        funext fun x ↦ birkhoffSum_succ_apply T f k x
      rw [heq]
      exact ihk.add (f.continuous.comp (hT_cont.iterate k))
  let J₁ : UnitAddCircle → ℝ := fun y ↦ χ * (h (T y) / h y) * Real.exp (-f y)
  let Jn : ℕ → UnitAddCircle → ℝ := fun n y ↦
    χ ^ n * (h (T^[n] y) / h y) * Real.exp (-birkhoffSum T f n y)
  intro n
  induction n with
  | zero =>
    have hfun : (fun y ↦ χ ^ 0 * (h ((circleMapOfCoeff V)^[0] y) / h y) *
        Real.exp (-birkhoffSum (circleMapOfCoeff V) f 0 y)) = fun _ ↦ 1 := by
      ext y; simp [(hh_pos y).ne']
    rw [hfun]
    refine isJacobian_iff.mpr ⟨measurable_const, fun _ ↦ zero_le_one, fun A hA _ ↦ ?_⟩
    simp
  | succ n ih =>
    have hJn_meas : Measurable (Jn n) :=
      ((measurable_const.mul ((h.continuous.comp (hT_cont.iterate n)).measurable.div
        h.continuous.measurable)).mul (Real.continuous_exp.measurable.comp
        (hB_cont n).neg.measurable))
    have hJn1_meas : Measurable (Jn (n + 1)) :=
      ((measurable_const.mul ((h.continuous.comp (hT_cont.iterate (n + 1))).measurable.div
        h.continuous.measurable)).mul (Real.continuous_exp.measurable.comp
        (hB_cont (n + 1)).neg.measurable))
    have hJn_nn : ∀ y, 0 ≤ Jn (n + 1) y := fun y ↦
      mul_nonneg (mul_nonneg (pow_pos hχ_pos _).le (div_nonneg (hh_pos _).le (hh_pos _).le))
        (Real.exp_pos _).le
    refine isJacobian_iff.mpr ⟨hJn1_meas, hJn_nn, fun A hA hA_inj ↦ ?_⟩
    have hInj_T : Set.InjOn T A := fun x₁ hx₁ x₂ hx₂ hTx ↦ by
      refine hA_inj hx₁ hx₂ ?_
      dsimp only [T] at hTx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hTx]
    have hInj_Tn : Set.InjOn (T^[n]) (T '' A) := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hTnx
      have h12 : T^[n + 1] x₁ = T^[n + 1] x₂ := by
        simpa only [Function.iterate_succ_apply] using hTnx
      rw [hA_inj hx₁ hx₂ h12]
    have hTA_meas : MeasurableSet (T '' A) := measurableSet_image_circleMapOfCoeff hV hA
    have himg : T^[n + 1] '' A = T^[n] '' (T '' A) := by
      rw [Function.iterate_succ, Set.image_comp]
    rw [himg, (isJacobian_iff.mp ih).2.2 (T '' A) hTA_meas hInj_Tn,
      lintegral_image_mul_of_isJacobian hV hJ hA hInj_T hJn_meas.ennreal_ofReal]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    have hprod_eq : Jn n (T x) * J₁ x = Jn (n + 1) x := by
      dsimp only [Jn, J₁]
      rw [← Function.iterate_succ_apply T n x, birkhoffSum_succ', Pi.add_apply,
        Function.comp_apply, neg_add, Real.exp_add]
      have hhTx := (hh_pos (T x)).ne'
      rw [pow_succ]
      field_simp [hhTx]
    have hJn_n_nn : 0 ≤ Jn n (T x) :=
      mul_nonneg (mul_nonneg (pow_pos hχ_pos n).le (div_nonneg (hh_pos _).le (hh_pos _).le))
        (Real.exp_pos _).le
    have hJ1_nn : 0 ≤ J₁ x :=
      mul_nonneg (mul_nonneg hχ_pos.le (div_nonneg (hh_pos _).le (hh_pos _).le))
        (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hJn_n_nn, hprod_eq]

private lemma injOn_iterate_dynamicalCylinder {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∀ (M : ℕ) (u : Fin M → Fin (branchCount V)),
      Set.InjOn ((circleMapOfCoeff V)^[M])
        (Dynamics.dynamicalCylinder (circleMapOfCoeff V) (branchPartition V) M u)
  | 0, _, x₁, _, x₂, _, h => by simpa using h
  | M + 1, u, x₁, hx₁, x₂, hx₂, h => by
    rw [Dynamics.dynamicalCylinder_succ] at hx₁ hx₂
    have hbr := hasMeasurableInverseBranches_branchPartition hV
    have hTeq : (circleMapOfCoeff V)^[M] (circleMapOfCoeff V x₁) =
        (circleMapOfCoeff V)^[M] (circleMapOfCoeff V x₂) := by
      simpa only [Function.iterate_succ_apply] using h
    have hTx : circleMapOfCoeff V x₁ = circleMapOfCoeff V x₂ :=
      injOn_iterate_dynamicalCylinder hV M (fun k ↦ u k.succ) hx₁.2 hx₂.2 hTeq
    exact (hbr.bijOn (u 0)).injOn hx₁.1 hx₂.1 hTx

private lemma measureReal_pos_of_isOpen_nonempty {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {f h : C(UnitAddCircle, ℝ)}
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hJ : IsJacobian (circleMapOfCoeff V) μ
      (fun y ↦ χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y)))
    {U : Set UnitAddCircle} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < μ.real U := by
  let T := circleMapOfCoeff V
  obtain ⟨M, _, hTM⟩ := topologicallyExact_circleMapOfCoeff hV hU_open hU_ne
  have hP := isMeasurablePartition_branchPartition hV
  have hP_cyl := hP.dynamicalCylinder (continuous_circleMapOfCoeff hV).measurable M
  have hJ_M := isJacobian_iterate hV hχ_pos hh_pos hJ M
  have hμ_ne_zero : μ U ≠ 0 := by
    intro hU0
    have hpiece_zero (u : Fin M → Fin (branchCount V)) :
        μ (T^[M] '' (U ∩ Dynamics.dynamicalCylinder T (branchPartition V) M u)) = 0 := by
      let A := U ∩ Dynamics.dynamicalCylinder T (branchPartition V) M u
      have hA_meas : MeasurableSet A := hU_open.measurableSet.inter (hP_cyl.measurableSet u)
      have hA_zero : μ A = 0 := measure_mono_null Set.inter_subset_left hU0
      rw [(isJacobian_iff.mp hJ_M).2.2 A hA_meas
          ((injOn_iterate_dynamicalCylinder hV M u).mono Set.inter_subset_right),
        Measure.restrict_eq_zero.mpr hA_zero, lintegral_zero_measure]
    have hcov_U : U = ⋃ u : Fin M → Fin (branchCount V),
        U ∩ Dynamics.dynamicalCylinder T (branchPartition V) M u := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hx ↦ let ⟨u, hu⟩ := hP_cyl.exists_mem x; ⟨u, hx, hu⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have huniv_zero : μ Set.univ = 0 := by
      rw [← hTM, hcov_U, Set.image_iUnion]
      exact measure_iUnion_null hpiece_zero
    simp at huniv_zero
  exact ENNReal.toReal_pos hμ_ne_zero (measure_ne_top μ U)

/-! ### Repaired Gibbs Property and Theorem 2 -/

private lemma dynamicBall_eq_preorbit_variation {V : ℝ → ℝ} {σ : ℝ} {ω Ω : ℝ → ℝ}
    {ϱ₀ ϱ₁ C₁ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hsep : ∀ z₁ z₂ : UnitAddCircle,
      circleMapOfCoeff V z₁ = circleMapOfCoeff V z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hcompat : IsTCompatibleWith (circleMapOfCoeff V) ω Ω ϱ₁ C₁)
    {f : UnitAddCircle → ℝ} (hf : HasModulus ω f)
    {r : ℝ} (hr1 : r < ϱ₁) (hr0 : r ≤ ϱ₀ / 2)
    (x : UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    (∀ z ∈ dynamicBall (circleMapOfCoeff V) x n r,
      |birkhoffSum (circleMapOfCoeff V) f n x - birkhoffSum (circleMapOfCoeff V) f n z| ≤
        (modulusSeminorm ω f / C₁) * Ω (1 / 2)) ∧
    ((circleMapOfCoeff V)^[n] '' dynamicBall (circleMapOfCoeff V) x n r =
      circleMapOfCoeff V ''
        dynamicBall (circleMapOfCoeff V) ((circleMapOfCoeff V)^[n - 1] x) 1 r) := by
  let T := circleMapOfCoeff V
  obtain ⟨_, _, hex, _⟩ := isTCompatibleWith_iff.mp hcompat
  have hvar : ∀ z ∈ dynamicBall T x n r,
      |birkhoffSum T f n x - birkhoffSum T f n z| ≤
        (modulusSeminorm ω f / C₁) * Ω (1 / 2) := by
    intro z hz
    rw [mem_dynamicBall_iff] at hz
    let xseq : ℕ → UnitAddCircle := fun k ↦
      if k ≤ n then T^[n - k] x else (branchInv V 0)^[k - n] x
    have hxseq_0 : xseq 0 = T^[n] x := by simp [xseq]
    have hxseq_n : xseq n = x := by simp [xseq]
    have hxseq_pre : ∀ k : ℕ, T (xseq (k + 1)) = xseq k := fun k ↦ by
      by_cases hk : k + 1 ≤ n
      · simp only [xseq, hk, (by omega : k ≤ n), ↓reduceIte,
          show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
      · by_cases hk0 : k ≤ n
        · obtain rfl : k = n := by omega
          simp only [xseq, Nat.not_succ_le_self, ↓reduceIte, le_refl, Nat.sub_self,
            Function.iterate_zero, id_eq, Nat.add_sub_cancel_left, Function.iterate_one]
          exact circleMapOfCoeff_branchInv hV 0 x
        · simp only [xseq, hk, hk0, ↓reduceIte,
            show k + 1 - n = (k - n) + 1 by omega, Function.iterate_succ_apply']
          exact circleMapOfCoeff_branchInv hV 0 _
    have hdist0 : dist (xseq 0) (T^[n] z) < ϱ₁ := by
      rw [hxseq_0]
      exact (hz n le_rfl).trans hr1
    obtain ⟨y', ⟨hy'0, hy'_pre, hy'_dist, hy'_sum⟩, _⟩ := hex xseq (T^[n] z) hxseq_pre hdist0
    have hy'_eq : ∀ k : ℕ, k ≤ n → y' k = T^[n - k] z := fun k ↦ by
      induction k with
      | zero => intro _; simpa using hy'0
      | succ k ih =>
        intro hk
        have hTeq : T (y' (k + 1)) = T (T^[n - (k + 1)] z) := by
          dsimp only [T]
          rw [hy'_pre k, ih (by omega),
            ← Function.iterate_succ_apply' (circleMapOfCoeff V) (n - (k + 1)) z,
            show (n - (k + 1)).succ = n - k by omega]
        have hd1 : dist (xseq (k + 1)) (y' (k + 1)) < ϱ₀ / 2 :=
          ((hy'_dist (k + 1) (Nat.succ_pos k)).1.trans_lt (hxseq_0 ▸ hz n le_rfl)).trans_le hr0
        have hd2 : dist (xseq (k + 1)) (T^[n - (k + 1)] z) < ϱ₀ / 2 := by
          have hk1 : k + 1 ≤ n := hk
          simp only [xseq, hk1, ↓reduceIte]
          exact (hz (n - (k + 1)) (Nat.sub_le _ _)).trans_le hr0
        have htri : dist (y' (k + 1)) (T^[n - (k + 1)] z) < ϱ₀ := by
          have := dist_triangle (y' (k + 1)) (xseq (k + 1)) (T^[n - (k + 1)] z)
          rw [dist_comm (y' (k + 1)) (xseq (k + 1))] at this
          linarith
        by_contra hne
        linarith [hsep _ _ hTeq hne]
    have hvb := isTCompatibleWith_variation_bound hcompat hω hΩ hf
      (fun k _ ↦ hxseq_pre k) (fun k _ ↦ hy'_pre k)
      (fun _ ↦ hy'0 ▸ hy'_sum n hn)
    have hvar_pre := hvb.1.trans hvb.2
    rw [hxseq_n, hy'_eq n le_rfl, Nat.sub_self, Function.iterate_zero, id_eq] at hvar_pre
    have hΩ_le : Ω (dist (xseq 0) (y' 0)) ≤ Ω (1 / 2) :=
      hΩ.monotoneOn dist_nonneg (by norm_num) (Dynamics.dist_le_half_unitAddCircle _ _)
    have hC₁_pos : 0 < C₁ := (isTCompatibleWith_iff.mp hcompat).2.1
    have hκ_nn : 0 ≤ modulusSeminorm ω f / C₁ :=
      div_nonneg (modulusSeminorm_nonneg hω f) hC₁_pos.le
    exact hvar_pre.trans (mul_le_mul_of_nonneg_left hΩ_le hκ_nn)
  refine ⟨hvar, Set.Subset.antisymm ?_ ?_⟩
  · rintro w ⟨z, hz, rfl⟩
    rw [mem_dynamicBall_iff] at hz
    refine ⟨T^[n - 1] z, mem_dynamicBall_iff.mpr fun j hj ↦ ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa using hz (n - 1) (Nat.sub_le _ _)
      · have hj1 : j = 1 := by omega
        subst hj1
        rw [Function.iterate_one]
        dsimp only [T]
        rw [← Function.iterate_succ_apply' (circleMapOfCoeff V) (n - 1) x,
          ← Function.iterate_succ_apply' (circleMapOfCoeff V) (n - 1) z,
          show (n - 1).succ = n by omega]
        exact hz n le_rfl
    · dsimp only [T]
      rw [← Function.iterate_succ_apply' (circleMapOfCoeff V) (n - 1) z,
        show (n - 1).succ = n by omega]
  · rintro w ⟨u, hu, rfl⟩
    rw [mem_dynamicBall_iff] at hu
    let m : ℕ := n - 1
    let xseq : ℕ → UnitAddCircle := fun k ↦
      if k ≤ m then T^[m - k] x else (branchInv V 0)^[k - m] x
    have hxseq_0 : xseq 0 = T^[m] x := by simp [xseq]
    have hxseq_pre : ∀ k : ℕ, T (xseq (k + 1)) = xseq k := fun k ↦ by
      by_cases hk : k + 1 ≤ m
      · simp only [xseq, hk, (by omega : k ≤ m), ↓reduceIte,
          show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
      · by_cases hk0 : k ≤ m
        · obtain rfl : k = m := by omega
          simp only [xseq, Nat.not_succ_le_self, ↓reduceIte, le_refl, Nat.sub_self,
            Function.iterate_zero, id_eq, Nat.add_sub_cancel_left, Function.iterate_one]
          exact circleMapOfCoeff_branchInv hV 0 x
        · simp only [xseq, hk, hk0, ↓reduceIte,
            show k + 1 - m = (k - m) + 1 by omega, Function.iterate_succ_apply']
          exact circleMapOfCoeff_branchInv hV 0 _
    have hdist0 : dist (xseq 0) u < ϱ₁ := by
      rw [hxseq_0]
      exact (by simpa using hu 0 (Nat.zero_le 1) : dist (T^[m] x) u < r).trans hr1
    obtain ⟨y', ⟨hy'0, hy'_pre, hy'_dist, _⟩, _⟩ := hex xseq u hxseq_pre hdist0
    have hy'_iter : ∀ j ≤ m, T^[j] (y' m) = y' (m - j) := fun j ↦ by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        dsimp only [T]
        rw [Function.iterate_succ_apply', ih (by omega),
          show m - j = (m - (j + 1)) + 1 by omega, hy'_pre (m - (j + 1))]
    refine ⟨y' m, mem_dynamicBall_iff.mpr fun j hj ↦ ?_, ?_⟩
    · by_cases hjm : j ≤ m
      · rw [hy'_iter j hjm]
        have hxm : T^[j] x = xseq (m - j) := by
          simp only [xseq, Nat.sub_le, ↓reduceIte, show m - (m - j) = j by omega]
        rw [hxm]
        rcases Nat.eq_zero_or_pos (m - j) with hm0 | hmpos
        · rw [hm0, hxseq_0, hy'0]
          simpa using hu 0 (Nat.zero_le 1)
        · exact (hy'_dist (m - j) hmpos).1.trans_lt
            (hxseq_0 ▸ (by simpa using hu 0 (Nat.zero_le 1)))
      · have hjn : j = n := by omega
        rw [hjn]
        have hTn : T^[n] (y' m) = T u := by
          dsimp only [T]
          rw [← Nat.sub_add_cancel hn, Function.iterate_succ_apply', hy'_iter m le_rfl,
            Nat.sub_self, hy'0]
        dsimp only [T] at hTn
        rw [hTn, ← Nat.sub_add_cancel hn, Function.iterate_succ_apply']
        simpa using hu 1 le_rfl
    · rw [← Nat.sub_add_cancel hn, Function.iterate_succ_apply', hy'_iter m le_rfl,
        Nat.sub_self, hy'0]

private lemma uniform_pos_dynamicBall_one {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ)
    {f h : C(UnitAddCircle, ℝ)} {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hJ : IsJacobian (circleMapOfCoeff V) μ
      (fun y ↦ χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y)))
    {r : ℝ} (hr : 0 < r) :
    ∃ c_ball : ℝ, 0 < c_ball ∧
      ∀ y : UnitAddCircle, c_ball ≤ μ.real (dynamicBall (circleMapOfCoeff V) y 1 r) := by
  let T := circleMapOfCoeff V
  have hT_cont := continuous_circleMapOfCoeff hV
  have hdelta : ∀ y : UnitAddCircle, ∃ η : ℝ,
      0 < η ∧ η ≤ r / 2 ∧ ∀ z : UnitAddCircle, dist z y < η → dist (T z) (T y) < r / 2 := by
    intro y
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hT_cont.continuousAt (r / 2) (half_pos hr)
    exact ⟨min δ (r / 2), lt_min hδ_pos (half_pos hr), min_le_right _ _,
      fun z hz ↦ hδ (hz.trans_le (min_le_left _ _))⟩
  choose η hη_pos hη_le hη_cont using hdelta
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : UnitAddCircle ↦ Metric.ball y (η y)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hη_pos x)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ (0 : UnitAddCircle)))
    exact ⟨y, hy⟩
  let c_ball : ℝ := s.inf' hs_ne (fun y ↦ μ.real (Metric.ball y (η y)))
  have hc_pos : 0 < c_ball := by
    rw [Finset.lt_inf'_iff]
    intro y _
    exact measureReal_pos_of_isOpen_nonempty hV hχ_pos hh_pos hJ Metric.isOpen_ball
      ⟨y, Metric.mem_ball_self (hη_pos y)⟩
  refine ⟨c_ball, hc_pos, fun y ↦ ?_⟩
  obtain ⟨yi, hyi_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
  have hsub : Metric.ball yi (η yi) ⊆ dynamicBall T y 1 r := by
    intro z hz
    rw [mem_dynamicBall_iff]
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [Function.iterate_zero, id_eq]
      have h1 : dist y yi < r / 2 := (Metric.mem_ball.mp hy_ball).trans_le (hη_le yi)
      have h2 : dist yi z < r / 2 := by
        rw [dist_comm]; exact (Metric.mem_ball.mp hz).trans_le (hη_le yi)
      exact (dist_triangle y yi z).trans_lt (by linarith)
    · simp only [Function.iterate_one]
      have h1 : dist (T y) (T yi) < r / 2 := hη_cont yi y (Metric.mem_ball.mp hy_ball)
      have h2 : dist (T yi) (T z) < r / 2 := by
        rw [dist_comm]; exact hη_cont yi z (Metric.mem_ball.mp hz)
      exact (dist_triangle (T y) (T yi) (T z)).trans_lt (by linarith)
  exact (Finset.inf'_le (fun u ↦ μ.real (Metric.ball u (η u))) hyi_mem).trans
    (measureReal_mono hsub)

/-- Repaired Gibbs property for the equilibrium measure $\mu = h \nu$: for every
$r \in (0, \min(\varrho_1, \varrho_0 / 2))$, where $\varrho_0$ is a preimage separation radius and
$(\varrho_1, C_1)$ realizes $T$-compatibility, the dynamic balls $B(x, n, r)$ satisfy uniform
two-sided Gibbs bounds with respect to $e^{S_n f(x) - n P(T, f)}$. -/
theorem proposition_gibbs_repaired {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ ϱ₀ ϱ₁ C₁ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hcompat : IsTCompatibleWith T ω Ω ϱ₁ C₁) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    let μ := eigenEquilibriumMeasure ν h
    ∀ r ∈ Set.Ioo 0 (min ϱ₁ (ϱ₀ / 2)), ∃ K_r : ℝ, 0 < K_r ∧
      ∀ (x : UnitAddCircle) (n : ℕ), 1 ≤ n →
        K_r⁻¹ ≤ μ.real (dynamicBall T x n r) /
          Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ∧
        μ.real (dynamicBall T x n r) /
          Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ≤ K_r := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  have hT : InFamilyF (circleMapOfCoeff V) := inFamilyF_iff.mpr ⟨V, σ, hV, rfl⟩
  let T := circleMapOfCoeff V
  let μ := eigenEquilibriumMeasure ν h
  obtain ⟨hprob, hmp, _, _, hJ⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  have hP_eq := variationalPressure_eq_log_chi hT hχ_pos hh_pos hh_int hν_eig hh_eig
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  have hhmin_pos : 0 < h x_min := hh_pos x_min
  have hhmax_pos : 0 < h x_max := hh_pos x_max
  let C_h : ℝ := h x_max / h x_min
  have hCh_pos : 0 < C_h := div_pos hhmax_pos hhmin_pos
  have hCh_ge1 : 1 ≤ C_h := (one_le_div hhmin_pos).mpr (hx_min (Set.mem_univ x_max))
  have hCh_ratio : ∀ a b : UnitAddCircle, C_h⁻¹ ≤ h a / h b ∧ h a / h b ≤ C_h := fun a b ↦ by
    refine ⟨?_, div_le_div₀ hhmax_pos.le (hx_max (Set.mem_univ a)) hhmin_pos
      (hx_min (Set.mem_univ b))⟩
    rw [show C_h⁻¹ = h x_min / h x_max by dsimp [C_h]; field_simp]
    exact div_le_div₀ (hh_pos a).le (hx_min (Set.mem_univ a)) (hh_pos b)
      (hx_max (Set.mem_univ b))
  have hC₁_pos : 0 < C₁ := (isTCompatibleWith_iff.mp hcompat).2.1
  let Mf : ℝ := (modulusSeminorm ω f / C₁) * Ω (1 / 2)
  have hMf_nn : 0 ≤ Mf :=
    mul_nonneg (div_nonneg (modulusSeminorm_nonneg hω f) hC₁_pos.le) (hΩ.nonneg (by norm_num))
  let K₁ : ℝ := Real.exp Mf * C_h
  have hK₁_ge1 : 1 ≤ K₁ := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hMf_nn) hCh_ge1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  let j_min : ℝ := χ * C_h⁻¹ * Real.exp (-‖f‖)
  have hjmin_pos : 0 < j_min := by positivity
  have hJ₁_ge : ∀ z : UnitAddCircle,
      j_min ≤ χ * (h (T z) / h z) * Real.exp (-f z) := fun z ↦ by
    have hfz : -‖f‖ ≤ -f z := neg_le_neg ((le_abs_self _).trans (f.norm_coe_le_norm z))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hCh_ratio (T z) z).1 hχ_pos.le)
      (Real.exp_le_exp.mpr hfz) (Real.exp_pos _).le
      (mul_nonneg hχ_pos.le (div_nonneg (hh_pos _).le (hh_pos _).le))
  dsimp only
  intro r hr
  have hr_pos : 0 < r := hr.1
  have hr1 : r < ϱ₁ := hr.2.trans_le (min_le_left _ _)
  have hr0 : r ≤ ϱ₀ / 2 := (hr.2.trans_le (min_le_right _ _)).le
  obtain ⟨c_ball, hc_pos, hc_ball⟩ :=
    uniform_pos_dynamicBall_one hV hχ_pos hh_pos hJ hr_pos
  let K_r : ℝ := K₁ / (j_min * c_ball)
  have hKr_pos : 0 < K_r := div_pos hK₁_pos (mul_pos hjmin_pos hc_pos)
  refine ⟨K_r, hKr_pos, fun x n hn ↦ ?_⟩
  have hT_cont := continuous_circleMapOfCoeff hV
  have hisOpen_ball : ∀ (y : UnitAddCircle) (m : ℕ), IsOpen (dynamicBall T y m r) := by
    intro y m
    have heq : dynamicBall T y m r =
        ⋂ j ∈ Finset.range (m + 1), {z : UnitAddCircle | dist (T^[j] y) (T^[j] z) < r} := by
      ext z
      simp only [mem_dynamicBall_iff, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_ofPred_eq]
    rw [heq]
    exact isOpen_biInter_finset fun j _ ↦
      isOpen_lt (continuous_const.dist (hT_cont.iterate j)) continuous_const
  let denom : ℝ := Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f)
  have hdenom_eq : denom = Real.exp (birkhoffSum T f n x) / χ ^ n := by
    dsimp [denom]
    rw [hP_eq, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hχ_pos]
  have hdenom_pos : 0 < denom := Real.exp_pos _
  obtain ⟨hvar, himg⟩ :=
    dynamicBall_eq_preorbit_variation hV hω hΩ hsep hcompat hf hr1 hr0 x hn
  have hB_meas : MeasurableSet (dynamicBall T x n r) := (hisOpen_ball x n).measurableSet
  have hB_inj : Set.InjOn (T^[n]) (dynamicBall T x n r) :=
    injOn_iterate_dynamicBall hsep hr0 x n
  have hJ_n := isJacobian_iterate hV hχ_pos hh_pos hJ n
  let Jn : UnitAddCircle → ℝ := fun z ↦
    χ ^ n * (h (T^[n] z) / h z) * Real.exp (-birkhoffSum T f n z)
  have hJn_meas : Measurable Jn := (isJacobian_iff.mp hJ_n).1
  have hJn_bounds : ∀ z ∈ dynamicBall T x n r,
      denom⁻¹ * K₁⁻¹ ≤ Jn z ∧ Jn z ≤ denom⁻¹ * K₁ := by
    intro z hz
    have hdiff := abs_le.mp (hvar z hz)
    have hexp_lo : Real.exp (-Mf) ≤ Real.exp (birkhoffSum T f n x - birkhoffSum T f n z) :=
      Real.exp_le_exp.mpr hdiff.1
    have hexp_hi : Real.exp (birkhoffSum T f n x - birkhoffSum T f n z) ≤ Real.exp Mf :=
      Real.exp_le_exp.mpr hdiff.2
    have hhr := hCh_ratio (T^[n] z) z
    have hJn_eq : Jn z = denom⁻¹ *
        (Real.exp (birkhoffSum T f n x - birkhoffSum T f n z) * (h (T^[n] z) / h z)) := by
      dsimp only [Jn]
      rw [hdenom_eq, inv_div, Real.exp_sub, Real.exp_neg]
      have hex_ne := (Real.exp_pos (birkhoffSum T f n x)).ne'
      field_simp [hex_ne]
    have hK₁_inv : K₁⁻¹ = Real.exp (-Mf) * C_h⁻¹ := by
      dsimp only [K₁]
      rw [mul_inv, Real.exp_neg]
    rw [hJn_eq]
    refine ⟨mul_le_mul_of_nonneg_left
        (hK₁_inv ▸ mul_le_mul hexp_lo hhr.1 (inv_nonneg.mpr hCh_pos.le) (Real.exp_pos _).le)
        (inv_nonneg.mpr hdenom_pos.le),
      mul_le_mul_of_nonneg_left (mul_le_mul hexp_hi hhr.2
        (div_nonneg (hh_pos _).le (hh_pos _).le) (Real.exp_pos _).le)
        (inv_nonneg.mpr hdenom_pos.le)⟩
  have himg_eq : μ (T^[n] '' dynamicBall T x n r) =
      ∫⁻ z in dynamicBall T x n r, ENNReal.ofReal (Jn z) ∂μ :=
    (isJacobian_iff.mp hJ_n).2.2 (dynamicBall T x n r) hB_meas hB_inj
  have hlint_lo : ENNReal.ofReal (denom⁻¹ * K₁⁻¹) * μ (dynamicBall T x n r) ≤
      μ (T^[n] '' dynamicBall T x n r) := by
    rw [himg_eq, ← setLIntegral_const (dynamicBall T x n r) (ENNReal.ofReal (denom⁻¹ * K₁⁻¹))]
    exact setLIntegral_mono hJn_meas.ennreal_ofReal fun z hz ↦
      ENNReal.ofReal_le_ofReal (hJn_bounds z hz).1
  have hlint_hi : μ (T^[n] '' dynamicBall T x n r) ≤
      ENNReal.ofReal (denom⁻¹ * K₁) * μ (dynamicBall T x n r) := by
    rw [himg_eq, ← setLIntegral_const (dynamicBall T x n r) (ENNReal.ofReal (denom⁻¹ * K₁))]
    exact setLIntegral_mono measurable_const fun z hz ↦
      ENNReal.ofReal_le_ofReal (hJn_bounds z hz).2
  have hreal_lo : denom⁻¹ * K₁⁻¹ * μ.real (dynamicBall T x n r) ≤
      μ.real (T^[n] '' dynamicBall T x n r) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) hlint_lo
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hreal_hi : μ.real (T^[n] '' dynamicBall T x n r) ≤
      denom⁻¹ * K₁ * μ.real (dynamicBall T x n r) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hlint_hi
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hstep_lo : ∀ y : UnitAddCircle,
      j_min * c_ball ≤ μ.real (T '' dynamicBall T y 1 r) := fun y ↦ by
    have hy_meas : MeasurableSet (dynamicBall T y 1 r) := (hisOpen_ball y 1).measurableSet
    have hy_inj : Set.InjOn T (dynamicBall T y 1 r) := injOn_iterate_dynamicBall hsep hr0 y 1
    have himg_y := (isJacobian_iff.mp hJ).2.2 (dynamicBall T y 1 r) hy_meas hy_inj
    have hlint_y : ENNReal.ofReal j_min * μ (dynamicBall T y 1 r) ≤
        μ (T '' dynamicBall T y 1 r) := by
      rw [himg_y, ← setLIntegral_const (dynamicBall T y 1 r) (ENNReal.ofReal j_min)]
      exact setLIntegral_mono (isJacobian_iff.mp hJ).1.ennreal_ofReal fun z _ ↦
        ENNReal.ofReal_le_ofReal (hJ₁_ge z)
    have hreal_y := ENNReal.toReal_mono (measure_ne_top μ _) hlint_y
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hjmin_pos.le] at hreal_y
    exact (mul_le_mul_of_nonneg_left (hc_ball y) hjmin_pos.le).trans hreal_y
  have hjc_le1 : j_min * c_ball ≤ 1 :=
    (hstep_lo 0).trans (by
      calc
        μ.real (T '' dynamicBall T 0 1 r) ≤ μ.real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp)
  have himg_le1 : μ.real (T^[n] '' dynamicBall T x n r) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have himg_ge : j_min * c_ball ≤ μ.real (T^[n] '' dynamicBall T x n r) := by
    rw [himg]
    exact hstep_lo (T^[n - 1] x)
  constructor
  · rw [le_div_iff₀ hdenom_pos]
    have h1 : K_r⁻¹ * denom = K₁⁻¹ * (j_min * c_ball) * denom := by
      dsimp only [K_r]
      rw [inv_div]
      ring
    rw [h1]
    have h2 : K₁⁻¹ * (j_min * c_ball) * denom ≤
        K₁⁻¹ * μ.real (T^[n] '' dynamicBall T x n r) * denom :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left himg_ge (inv_nonneg.mpr hK₁_pos.le)) hdenom_pos.le
    have h3 : K₁⁻¹ * μ.real (T^[n] '' dynamicBall T x n r) * denom ≤
        μ.real (dynamicBall T x n r) := by
      have hmul := mul_le_mul_of_nonneg_left hreal_hi
        (mul_nonneg (inv_nonneg.mpr hK₁_pos.le) hdenom_pos.le)
      have hcancel : K₁⁻¹ * denom * (denom⁻¹ * K₁ * μ.real (dynamicBall T x n r)) =
          μ.real (dynamicBall T x n r) := by
        field_simp [hK₁_pos.ne', hdenom_pos.ne']
      linarith
    exact h2.trans h3
  · rw [div_le_iff₀ hdenom_pos]
    have hK_le : K₁ ≤ K_r := le_div_iff₀ (mul_pos hjmin_pos hc_pos) |>.mpr
      (mul_le_of_le_one_right hK₁_pos.le hjc_le1)
    have h1 : μ.real (dynamicBall T x n r) ≤
        K₁ * μ.real (T^[n] '' dynamicBall T x n r) * denom := by
      have hmul := mul_le_mul_of_nonneg_left hreal_lo (mul_nonneg hK₁_pos.le hdenom_pos.le)
      have hcancel : K₁ * denom * (denom⁻¹ * K₁⁻¹ * μ.real (dynamicBall T x n r)) =
          μ.real (dynamicBall T x n r) := by
        field_simp [hK₁_pos.ne', hdenom_pos.ne']
      linarith
    have h2 : K₁ * μ.real (T^[n] '' dynamicBall T x n r) * denom ≤ K₁ * 1 * denom :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left himg_le1 hK₁_pos.le) hdenom_pos.le
    have h3 : K₁ * 1 * denom ≤ K_r * denom := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hK_le hdenom_pos.le
    exact h1.trans (h2.trans h3)

/-- Existence and uniqueness of the Gibbs-equilibrium measure $\mu = h\nu$: $\mu$ is an
invariant probability measure attaining the variational pressure $\log \chi = P(T, f)$, strictly
maximizes the free energy over all invariant Borel probability measures, and satisfies the
two-sided Gibbs bounds on dynamic balls $B(x, n, r)$ for all sufficiently small $r > 0$. -/
theorem theorem_2_equilibrium_and_gibbs {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hT : InFamilyF T) (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hcomp : IsTCompatible T ω Ω) (hf : HasModulus ω f)
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    let μ := eigenEquilibriumMeasure ν h
    (IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ) ∧
      (circleMeasureFreeEnergy T f μ = Real.log χ ∧
        Real.log χ = variationalPressure T f) ∧
      (∀ m : Measure UnitAddCircle, IsProbabilityMeasure m → MeasurePreserving T m m →
        m ≠ μ → circleMeasureFreeEnergy T f m < variationalPressure T f) ∧
      (∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo 0 r₀, ∃ K_r : ℝ, 0 < K_r ∧
        ∀ (x : UnitAddCircle) (n : ℕ), 1 ≤ n →
          K_r⁻¹ ≤ μ.real (dynamicBall T x n r) /
            Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ∧
          μ.real (dynamicBall T x n r) /
            Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ≤ K_r) := by
  obtain ⟨V, σ, hV, hTeq⟩ := inFamilyF_iff.mp hT
  have hV_eq := hTeq
  subst hTeq
  obtain ⟨hprob, hmp, _, _, _⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  obtain ⟨hfree, hvar, _, huniq⟩ :=
    proposition_equilibrium_state hT hω hΩ hcomp hf hχ_pos hh_pos hh_int hν_eig hh_eig
  obtain ⟨ϱ₀, ϱ₁, C₁, hϱ₀_pos, hϱ₁_pos, _, _, hsep, hcompat⟩ :=
    exists_compat_small_radius hT hcomp
  refine ⟨⟨hprob, hmp⟩, ⟨hfree, hvar⟩, huniq, min ϱ₁ (ϱ₀ / 2),
    lt_min hϱ₁_pos (half_pos hϱ₀_pos),
    proposition_gibbs_repaired hT hω hΩ hsep hcompat hf hχ_pos hh_pos hh_int hν_eig hh_eig⟩

/-! ### Source Erratum Counterexample for Literal Radius Range -/

private noncomputable def ceCoeff (x : ℝ) : ℝ :=
  20 * Real.sqrt x

private noncomputable def ceRpow (p x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ p else 0

private noncomputable def ceOmegaLow (x : ℝ) : ℝ :=
  ceRpow (3 / 4) x

private noncomputable def ceOmegaHigh (x : ℝ) : ℝ :=
  ceRpow (1 / 4) x

private lemma isIndifferentExpandingCoeff_ceCoeff :
    IsIndifferentExpandingCoeff ceCoeff (1 / 2) := by
  refine isIndifferentExpandingCoeff_iff.mpr
    ⟨by norm_num, (continuous_const.mul Real.continuous_sqrt).continuousOn,
      fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (by norm_num),
      by simp [ceCoeff], ⟨20, by norm_num, by simp [ceCoeff]⟩, ?_⟩
  refine Asymptotics.isRegularlyVaryingAtZero_iff.mpr
    ⟨eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦
        mul_pos (by norm_num) (Real.sqrt_pos.mpr hu),
      fun c hc ↦ tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_)⟩
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  dsimp only [ceCoeff]
  rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow]
  field_simp [hsu]

private lemma branchCount_ceCoeff : branchCount ceCoeff = 21 := by
  rw [branchCount_def]; norm_num [ceCoeff]

private lemma isConcaveModulus_ceRpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsConcaveModulus (ceRpow p) :=
  isConcaveModulus_iff.mpr
    ⟨((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn).congr
        (fun _ hx ↦ by simp [ceRpow, Set.mem_Ici.mp hx]),
      fun _ hx _ hy hxy ↦ by
        simp only [ceRpow, Set.mem_Ici.mp hx, Set.mem_Ici.mp hy, ↓reduceIte]
        exact Real.rpow_le_rpow hx hxy hp0.le,
      by simp [ceRpow, hp0.ne'],
      (Real.concaveOn_rpow hp0.le hp1).congr fun _ hx ↦ by simp [ceRpow, Set.mem_Ici.mp hx]⟩

private lemma isConcaveModulus_ceOmegaLow : IsConcaveModulus ceOmegaLow :=
  isConcaveModulus_ceRpow (by norm_num) (by norm_num)

private lemma isConcaveModulus_ceOmegaHigh : IsConcaveModulus ceOmegaHigh :=
  isConcaveModulus_ceRpow (by norm_num) (by norm_num)

private lemma hasModulus_ceOmegaLow_zero :
    HasModulus ceOmegaLow (0 : C(UnitAddCircle, ℝ)) :=
  hasModulus_iff.mpr ⟨1, zero_lt_one, fun _ _ ↦ by
    simp [isConcaveModulus_ceOmegaLow.nonneg dist_nonneg]⟩

private lemma ce_sqrt_cubed_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * Real.sqrt v - u * Real.sqrt u ≤ (3 / 2 : ℝ) * Real.sqrt v * (v - u) := by
  have hv : 0 ≤ v := hu.trans huv
  have hdiff : (3 / 2 : ℝ) * Real.sqrt v * (v - u) - (v * Real.sqrt v - u * Real.sqrt u) =
      (Real.sqrt v - Real.sqrt u) ^ 2 * (Real.sqrt v + 2 * Real.sqrt u) / 2 := by
    calc (3 / 2 : ℝ) * Real.sqrt v * (v - u) - (v * Real.sqrt v - u * Real.sqrt u)
        = (3 / 2 : ℝ) * Real.sqrt v * (Real.sqrt v ^ 2 - Real.sqrt u ^ 2) -
            (Real.sqrt v ^ 2 * Real.sqrt v - Real.sqrt u ^ 2 * Real.sqrt u) := by
          rw [Real.sq_sqrt hv, Real.sq_sqrt hu]
      _ = (Real.sqrt v - Real.sqrt u) ^ 2 * (Real.sqrt v + 2 * Real.sqrt u) / 2 := by ring
  have hnn : 0 ≤ (Real.sqrt v - Real.sqrt u) ^ 2 * (Real.sqrt v + 2 * Real.sqrt u) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [Real.sqrt_nonneg v, Real.sqrt_nonneg u]))
      (by norm_num)
  linarith

private lemma liftOfCoeff_ceCoeff_eq_on_unit {k : ℤ} {x : ℝ}
    (hx : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    liftOfCoeff ceCoeff x =
      (k : ℝ) * 21 + (x - k) * (1 + 20 * Real.sqrt (x - k)) := by
  have hV1 : 1 + ceCoeff 1 = 21 := by norm_num [ceCoeff]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · rw [show (k : ℝ) + 1 = 0 + ((k + 1 : ℤ) : ℝ) by push_cast; ring, liftOfCoeff_add_int,
      liftOfCoeff_zero, zero_add, hV1]
    push_cast; norm_num [ceCoeff]; ring
  · nth_rw 1 [show x = (x - k) + k by ring]
    rw [liftOfCoeff_add_int,
      liftOfCoeff_eq_of_mem_Ico ceCoeff ⟨sub_nonneg.mpr hx, by linarith⟩, hV1]
    dsimp only [ceCoeff]; ring

private lemma liftOfCoeff_ceCoeff_unit_sub_le {k : ℤ} {x y : ℝ}
    (hx : (k : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (k : ℝ) + 1) :
    liftOfCoeff ceCoeff y - liftOfCoeff ceCoeff x ≤ 31 * (y - x) := by
  rw [liftOfCoeff_ceCoeff_eq_on_unit hx (hxy.trans hy),
    liftOfCoeff_ceCoeff_eq_on_unit (hx.trans hxy) hy]
  let u : ℝ := x - k
  let v : ℝ := y - k
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have huv : u ≤ v := sub_le_sub_right hxy _
  have hsv1 : Real.sqrt v ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show v ≤ 1 by dsimp [v]; linarith)
  have hcub := ce_sqrt_cubed_sub_le hu huv
  have hmul : (3 / 2 : ℝ) * Real.sqrt v * (v - u) ≤ (3 / 2 : ℝ) * (v - u) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr huv)
  have heq : ((k : ℝ) * 21 + v * (1 + 20 * Real.sqrt v)) -
      ((k : ℝ) * 21 + u * (1 + 20 * Real.sqrt u)) =
      (v - u) + 20 * (v * Real.sqrt v - u * Real.sqrt u) := by ring
  rw [heq]; dsimp only [u, v] at hcub hmul ⊢; linarith

private lemma abs_liftOfCoeff_ceCoeff_sub_le (a b : ℝ) :
    |liftOfCoeff ceCoeff a - liftOfCoeff ceCoeff b| ≤ 31 * |a - b| := by
  have hle_on : ∀ x y : ℝ, x ≤ y →
      liftOfCoeff ceCoeff y - liftOfCoeff ceCoeff x ≤ 31 * (y - x) := by
    have hdiff : ∀ n : ℕ, ∀ x₀ y₀ : ℝ, ⌊y₀⌋ - ⌊x₀⌋ = n → x₀ ≤ y₀ →
        liftOfCoeff ceCoeff y₀ - liftOfCoeff ceCoeff x₀ ≤ 31 * (y₀ - x₀) := by
      intro n
      induction n with
      | zero =>
        intro x₀ y₀ hn hle
        have hfl : ⌊x₀⌋ = ⌊y₀⌋ := by omega
        exact liftOfCoeff_ceCoeff_unit_sub_le (Int.floor_le x₀) hle
          (hfl ▸ (Int.lt_floor_add_one y₀).le)
      | succ n ih =>
        intro x₀ y₀ hn hle
        let m : ℤ := ⌊x₀⌋ + 1
        have hxm : x₀ ≤ (m : ℝ) := by dsimp [m]; push_cast; exact (Int.lt_floor_add_one x₀).le
        have hmy : (m : ℝ) ≤ y₀ := (Int.cast_le.mpr (by omega : m ≤ ⌊y₀⌋)).trans (Int.floor_le y₀)
        have h1 := liftOfCoeff_ceCoeff_unit_sub_le (Int.floor_le x₀) hxm
          (by dsimp [m]; push_cast; rfl)
        have h2 := ih m y₀ (by rw [Int.floor_intCast]; dsimp [m]; omega) hmy
        linarith
    exact fun x y hxy ↦ hdiff (⌊y⌋ - ⌊x⌋).toNat x y (by have := Int.floor_mono hxy; omega) hxy
  have hV := isIndifferentExpandingCoeff_ceCoeff
  rcases le_total a b with hab | hba
  · have hG := (strictMono_liftOfCoeff hV).monotone hab
    rw [abs_of_nonpos (sub_nonpos.mpr hG), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith [hle_on a b hab]
  · have hG := (strictMono_liftOfCoeff hV).monotone hba
    rw [abs_of_nonneg (sub_nonneg.mpr hG), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle_on b a hba

private lemma liftOfCoeff_ceCoeff_sub_ge_sharp {a b : ℝ} (hab : a ≤ b)
    (hG : liftOfCoeff ceCoeff b - liftOfCoeff ceCoeff a < 9 / 200) :
    (b - a) * (1 + 20 * Real.sqrt (b - a)) ≤ liftOfCoeff ceCoeff b - liftOfCoeff ceCoeff a := by
  have hV := isIndifferentExpandingCoeff_ceCoeff
  have hba_lt : b - a < 1 / 16 := (liftOfCoeff_sub_ge hV hab).trans_lt (hG.trans (by norm_num))
  let k : ℤ := ⌊a⌋
  let u : ℝ := a - k
  let v : ℝ := b - k
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le a)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  have huv : u ≤ v := sub_le_sub_right hab _
  have hGdiff : liftOfCoeff ceCoeff b - liftOfCoeff ceCoeff a =
      liftOfCoeff ceCoeff v - liftOfCoeff ceCoeff u := by
    rw [show a = u + k by dsimp [u]; ring, show b = v + k by dsimp [v]; ring,
      liftOfCoeff_add_int, liftOfCoeff_add_int]; ring
  rw [hGdiff, show b - a = v - u by dsimp [u, v]; ring]
  have hGu : liftOfCoeff ceCoeff u = u * (1 + 20 * Real.sqrt u) := by
    simpa using liftOfCoeff_ceCoeff_eq_on_unit (k := 0) (x := u)
      (by push_cast; linarith) (by push_cast; linarith)
  by_cases hv1 : v ≤ 1
  · have hGv : liftOfCoeff ceCoeff v = v * (1 + 20 * Real.sqrt v) := by
      simpa using liftOfCoeff_ceCoeff_eq_on_unit (k := 0) (x := v)
        (by push_cast; linarith) (by push_cast; linarith)
    rw [hGu, hGv]
    have hs1 : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
    have hs2 : Real.sqrt (v - u) ≤ Real.sqrt v := Real.sqrt_le_sqrt (sub_le_self v hu0)
    have h1 : (v - u) * (1 + 20 * Real.sqrt (v - u)) ≤ (v - u) * (1 + 20 * Real.sqrt v) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr huv)
    have hdiff : v * (1 + 20 * Real.sqrt v) - u * (1 + 20 * Real.sqrt u) -
        (v - u) * (1 + 20 * Real.sqrt v) = 20 * u * (Real.sqrt v - Real.sqrt u) := by ring
    have hnn : 0 ≤ 20 * u * (Real.sqrt v - Real.sqrt u) :=
      mul_nonneg (mul_nonneg (by norm_num) hu0) (sub_nonneg.mpr hs1)
    linarith
  · push Not at hv1
    have hv2 : v ≤ 2 := by dsimp [u, v] at hba_lt hu1 ⊢; linarith
    have hGv : liftOfCoeff ceCoeff v = 21 + (v - 1) * (1 + 20 * Real.sqrt (v - 1)) := by
      have h := liftOfCoeff_ceCoeff_eq_on_unit (k := 1) (x := v)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at h; linarith
    let α : ℝ := 1 - u
    let β : ℝ := v - 1
    have hα_nn : 0 ≤ α := sub_nonneg.mpr hu1.le
    have hβ_nn : 0 ≤ β := sub_nonneg.mpr hv1.le
    have hαβ_eq : α + β = v - u := by dsimp [α, β]; ring
    have hαβ_lt : α + β < 1 / 16 := by dsimp [α, β, u, v] at hba_lt ⊢; linarith
    have hsv_le : Real.sqrt (α + β) ≤ 1 / 4 := by
      simpa [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        using Real.sqrt_le_sqrt hαβ_lt.le
    have hcub := ce_sqrt_cubed_sub_le hβ_nn (by linarith : β ≤ α + β)
    have hmul : (3 / 2 : ℝ) * Real.sqrt (α + β) * (α + β - β) ≤ α := by
      rw [show α + β - β = α by ring]
      exact (mul_le_mul_of_nonneg_right (by linarith : (3 / 2 : ℝ) * Real.sqrt (α + β) ≤ 1)
        hα_nn).trans_eq (one_mul α)
    have hGu_le : 21 - u * (1 + 20 * Real.sqrt u) ≥ 21 * α := by
      have hsu1 : Real.sqrt u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1.le
      have : u * Real.sqrt u ≤ u := mul_le_of_le_one_right hu0 hsu1
      dsimp [α]; linarith
    have hRHS : (α + β) * (1 + 20 * Real.sqrt (α + β)) =
        (α + β) + 20 * ((α + β) * Real.sqrt (α + β)) := by ring
    have hLHS : 21 * α + β * (1 + 20 * Real.sqrt β) =
        (α + β) + 20 * (β * Real.sqrt β + α) := by ring
    rw [hGu, hGv, ← hαβ_eq, hRHS]
    linarith

private lemma ceOmegaHigh_add_ceOmegaLow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 16) :
    ceOmegaHigh γ + (9 / 5 : ℝ) * ceOmegaLow γ ≤ ceOmegaHigh (γ * (1 + 20 * Real.sqrt γ)) := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp [ceOmegaHigh, ceOmegaLow, ceRpow]
  · let s : ℝ := Real.sqrt γ
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg γ
    have hs_le : s ≤ 1 / 4 := by
      simpa [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        using Real.sqrt_le_sqrt hγ1
    have hs2 : s ^ 2 ≤ (1 / 4 : ℝ) * s := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hs_le hs_nn
    have hs3 : s ^ 3 ≤ (1 / 16 : ℝ) * s := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * s) := mul_le_mul hs_le hs2 (sq_nonneg s) (by norm_num)
        _ = (1 / 16 : ℝ) * s := by ring
    have hs4 : s ^ 4 ≤ (1 / 64 : ℝ) * s := by
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ (1 / 4 : ℝ) * ((1 / 16 : ℝ) * s) := mul_le_mul hs_le hs3 (by positivity) (by norm_num)
        _ = (1 / 64 : ℝ) * s := by ring
    have hpow4 : (1 + (9 / 5 : ℝ) * s) ^ (4 : ℕ) ≤ 1 + 20 * s := by
      have hexp : (1 + (9 / 5 : ℝ) * s) ^ (4 : ℕ) =
          1 + (36 / 5 : ℝ) * s + (486 / 25 : ℝ) * s ^ 2 +
            (2916 / 125 : ℝ) * s ^ 3 + (6561 / 625 : ℝ) * s ^ 4 := by ring
      linarith
    have hrpow_le : 1 + (9 / 5 : ℝ) * s ≤ (1 + 20 * s) ^ (1 / 4 : ℝ) := by
      calc 1 + (9 / 5 : ℝ) * s = ((1 + (9 / 5 : ℝ) * s) ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = ((1 + (9 / 5 : ℝ) * s) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (1 + 20 * s) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
    have hγ_fac : γ ^ (1 / 4 : ℝ) * (1 + (9 / 5 : ℝ) * s) =
        ceOmegaHigh γ + (9 / 5 : ℝ) * ceOmegaLow γ := by
      simp only [ceOmegaHigh, ceOmegaLow, ceRpow, hγ0, ↓reduceIte]
      rw [mul_add, mul_one, show s = γ ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow γ,
        show γ ^ (1 / 4 : ℝ) * ((9 / 5 : ℝ) * γ ^ (1 / 2 : ℝ)) =
          (9 / 5 : ℝ) * (γ ^ (1 / 4 : ℝ) * γ ^ (1 / 2 : ℝ)) by ring, ← Real.rpow_add hγ_pos]
      norm_num
    have hprod : γ ^ (1 / 4 : ℝ) * (1 + 20 * s) ^ (1 / 4 : ℝ) =
        ceOmegaHigh (γ * (1 + 20 * Real.sqrt γ)) := by
      have hmul_nn : 0 ≤ γ * (1 + 20 * Real.sqrt γ) := by positivity
      simp only [ceOmegaHigh, ceRpow, hmul_nn, ↓reduceIte]
      rw [← Real.mul_rpow hγ0 (by positivity)]
    rw [← hγ_fac, ← hprod]
    exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hγ0 _)

private lemma ce_one_step_uniq {w z₁ z₂ : UnitAddCircle}
    (hTz : circleMapOfCoeff ceCoeff z₁ = circleMapOfCoeff ceCoeff z₂)
    (hdist : dist (circleMapOfCoeff ceCoeff z₁) (circleMapOfCoeff ceCoeff w) < 9 / 200)
    (h1 : ceOmegaHigh (dist z₁ w) + (9 / 5 : ℝ) * ceOmegaLow (dist z₁ w) ≤ 1 / 2)
    (h2 : ceOmegaHigh (dist z₂ w) + (9 / 5 : ℝ) * ceOmegaLow (dist z₂ w) ≤ 1 / 2) :
    z₁ = z₂ := by
  have hV := isIndifferentExpandingCoeff_ceCoeff
  by_contra hne
  let vw : ℝ := circleRep w
  let u₁ : ℝ := Dynamics.circleNearestLift vw z₁
  let u₂ : ℝ := Dynamics.circleNearestLift vw z₂
  have hvw : (vw : UnitAddCircle) = w := coe_circleRep w
  have hu₁ : (u₁ : UnitAddCircle) = z₁ := Dynamics.coe_circleNearestLift vw z₁
  have hu₂ : (u₂ : UnitAddCircle) = z₂ := Dynamics.coe_circleNearestLift vw z₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [← hu₁, ← hu₂, h])
  have hdu₁ : |u₁ - vw| = dist z₁ w := by
    have hd := Dynamics.dist_circleNearestLift_self vw z₁; rwa [hvw, Real.dist_eq] at hd
  have hdu₂ : |u₂ - vw| = dist z₂ w := by
    have hd := Dynamics.dist_circleNearestLift_self vw z₂; rwa [hvw, Real.dist_eq] at hd
  let x₀ : UnitAddCircle := circleMapOfCoeff ceCoeff z₁
  let w₀ : ℝ := Dynamics.circleNearestLift (liftOfCoeff ceCoeff vw) x₀
  have hw₀ : (w₀ : UnitAddCircle) = x₀ := Dynamics.coe_circleNearestLift _ x₀
  have hGvw : ((liftOfCoeff ceCoeff vw : ℝ) : UnitAddCircle) = circleMapOfCoeff ceCoeff w := by
    rw [coe_liftOfCoeff hV, hvw]
  have hw₀_dist : |w₀ - liftOfCoeff ceCoeff vw| = dist x₀ (circleMapOfCoeff ceCoeff w) := by
    have hd := Dynamics.dist_circleNearestLift_self (liftOfCoeff ceCoeff vw) x₀
    rwa [hGvw, Real.dist_eq] at hd
  obtain ⟨m₁, hm₁⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp
    (by rw [coe_liftOfCoeff hV, hu₁, hw₀] : ((liftOfCoeff ceCoeff u₁ : ℝ) : UnitAddCircle) = w₀)
  obtain ⟨m₂, hm₂⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp
    (by rw [coe_liftOfCoeff hV, hu₂, hTz.symm, hw₀] :
      ((liftOfCoeff ceCoeff u₂ : ℝ) : UnitAddCircle) = w₀)
  have hm_ne : m₁ ≠ m₂ := fun heq ↦
    (strictMono_liftOfCoeff hV).injective.ne hu_ne (by subst heq; linarith)
  have hstep_ge : ∀ (u : ℝ) (m : ℤ), m ≠ 0 → liftOfCoeff ceCoeff u - w₀ = m →
      (16 / 625 : ℝ) ≤ |u - vw| := fun u m hm hmu ↦ by
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have htri : |(m : ℝ)| ≤ |liftOfCoeff ceCoeff u - liftOfCoeff ceCoeff vw| +
        |w₀ - liftOfCoeff ceCoeff vw| := by
      rw [← hmu, show liftOfCoeff ceCoeff u - w₀ =
        (liftOfCoeff ceCoeff u - liftOfCoeff ceCoeff vw) - (w₀ - liftOfCoeff ceCoeff vw) by ring]
      exact abs_sub _ _
    have hG_ge : 1 - (9 / 200 : ℝ) < |liftOfCoeff ceCoeff u - liftOfCoeff ceCoeff vw| := by
      linarith [hw₀_dist]
    have hlip := abs_liftOfCoeff_ceCoeff_sub_le u vw
    linarith
  have hγ₀_val : ceOmegaHigh (16 / 625) + (9 / 5 : ℝ) * ceOmegaLow (16 / 625) = 322 / 625 := by
    simp only [ceOmegaHigh, ceOmegaLow, ceRpow, show (0 : ℝ) ≤ 16 / 625 by norm_num, ↓reduceIte]
    rw [show (16 / 625 : ℝ) = (2 / 5 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hmono_val : ∀ γ : ℝ, (16 / 625 : ℝ) ≤ γ →
      322 / 625 ≤ ceOmegaHigh γ + (9 / 5 : ℝ) * ceOmegaLow γ := fun γ hγ ↦ by
    have hγ0 : 0 ≤ γ := (by norm_num : (0 : ℝ) ≤ 16 / 625).trans hγ
    linarith [isConcaveModulus_ceOmegaHigh.monotoneOn (by norm_num) hγ0 hγ,
      isConcaveModulus_ceOmegaLow.monotoneOn (by norm_num) hγ0 hγ]
  by_cases hm10 : m₁ = 0
  · linarith [hmono_val (dist z₂ w) (hdu₂ ▸ hstep_ge u₂ m₂ (by omega) hm₂)]
  · linarith [hmono_val (dist z₁ w) (hdu₁ ▸ hstep_ge u₁ m₁ hm10 hm₁)]

private lemma ceOmegaHigh_le_half_of_lt {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 9 / 200) :
    ceOmegaHigh d ≤ 1 / 2 := by
  have hval : ceOmegaHigh (1 / 16) = 1 / 2 := by
    simp only [ceOmegaHigh, ceRpow, show (0 : ℝ) ≤ 1 / 16 by norm_num, ↓reduceIte]
    rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact hval ▸ isConcaveModulus_ceOmegaHigh.monotoneOn hd0 (by norm_num)
    (hd.le.trans (by norm_num))

private lemma isTCompatibleWith_ceCoeff :
    IsTCompatibleWith (circleMapOfCoeff ceCoeff) ceOmegaLow ceOmegaHigh (9 / 200) (9 / 5) := by
  have hV := isIndifferentExpandingCoeff_ceCoeff
  have hone_step : ∀ x₀ x₁ y₀ : UnitAddCircle,
      circleMapOfCoeff ceCoeff x₁ = x₀ → dist x₀ y₀ < 9 / 200 →
      ∃ y₁ : UnitAddCircle, circleMapOfCoeff ceCoeff y₁ = y₀ ∧
        dist x₁ y₁ ≤ dist x₀ y₀ ∧ dist x₁ y₁ < 9 / 200 ∧
        ceOmegaHigh (dist x₁ y₁) + (9 / 5 : ℝ) * ceOmegaLow (dist x₁ y₁) ≤
          ceOmegaHigh (dist x₀ y₀) := by
    intro x₀ x₁ y₀ hx₁ hxy₀
    let u₁ : ℝ := circleRep x₁
    have hu₁ : (u₁ : UnitAddCircle) = x₁ := coe_circleRep x₁
    have hGu₁ : ((liftOfCoeff ceCoeff u₁ : ℝ) : UnitAddCircle) = x₀ := by
      rw [coe_liftOfCoeff hV, hu₁, hx₁]
    let w₀ : ℝ := Dynamics.circleNearestLift (liftOfCoeff ceCoeff u₁) y₀
    have hw₀ : (w₀ : UnitAddCircle) = y₀ := Dynamics.coe_circleNearestLift _ y₀
    have hw₀_dist : |w₀ - liftOfCoeff ceCoeff u₁| = dist x₀ y₀ := by
      have hd := Dynamics.dist_circleNearestLift_self (liftOfCoeff ceCoeff u₁) y₀
      rwa [hGu₁, Real.dist_eq, dist_comm] at hd
    let v₁ : ℝ := invLiftOfCoeff ceCoeff w₀
    let y₁ : UnitAddCircle := (v₁ : UnitAddCircle)
    have hTy₁ : circleMapOfCoeff ceCoeff y₁ = y₀ := by
      dsimp only [y₁, v₁]; rw [← coe_liftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV, hw₀]
    have hv₁_dist : |u₁ - v₁| ≤ dist x₀ y₀ := by
      rw [← invLiftOfCoeff_liftOfCoeff hV u₁]
      exact (abs_invLiftOfCoeff_sub_le hV _ _).trans (by rw [abs_sub_comm, hw₀_dist])
    have hdist₁ : dist x₁ y₁ = |u₁ - v₁| := by
      rw [← hu₁]; dsimp only [y₁]
      exact UnitAddCircle.dist_coe_eq_abs_of_le_half
        (hv₁_dist.trans (hxy₀.le.trans (by norm_num)))
    have hle₁ : dist x₁ y₁ ≤ dist x₀ y₀ := hdist₁ ▸ hv₁_dist
    have hlt₁ : dist x₁ y₁ < 9 / 200 := hle₁.trans_lt hxy₀
    let a : ℝ := min u₁ v₁; let b : ℝ := max u₁ v₁
    have hba : b - a = dist x₁ y₁ := by
      rw [hdist₁]; dsimp only [a, b]
      rcases le_total u₁ v₁ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hGba : liftOfCoeff ceCoeff b - liftOfCoeff ceCoeff a = dist x₀ y₀ := by
      rw [← hw₀_dist, abs_sub_comm]; dsimp only [a, b, v₁]
      rcases le_total u₁ v₁ with h | h
      · rw [max_eq_right h, min_eq_left h, liftOfCoeff_invLiftOfCoeff hV, abs_of_nonpos
          (sub_nonpos.mpr (by simpa [v₁, liftOfCoeff_invLiftOfCoeff hV] using
            (strictMono_liftOfCoeff hV).monotone h))]; ring
      · rw [max_eq_left h, min_eq_right h, liftOfCoeff_invLiftOfCoeff hV, abs_of_nonneg
          (sub_nonneg.mpr (by simpa [v₁, liftOfCoeff_invLiftOfCoeff hV] using
            (strictMono_liftOfCoeff hV).monotone h))]
    have hexp := liftOfCoeff_ceCoeff_sub_ge_sharp min_le_max (hGba.symm ▸ hxy₀)
    rw [hba, hGba] at hexp
    exact ⟨y₁, hTy₁, hle₁, hlt₁,
      (ceOmegaHigh_add_ceOmegaLow_le dist_nonneg (hlt₁.le.trans (by norm_num))).trans
        (isConcaveModulus_ceOmegaHigh.monotoneOn (Set.mem_Ici.mpr (by positivity))
          dist_nonneg hexp)⟩
  have hdrop : ∀ (x z : ℕ → UnitAddCircle) (k : ℕ),
      (ceOmegaHigh (dist (x (k + 1)) (z (k + 1))) +
        (9 / 5 : ℝ) * ∑ j ∈ Finset.Icc 1 (k + 1), ceOmegaLow (dist (x j) (z j)) ≤
          ceOmegaHigh (dist (x 0) (z 0))) →
      ceOmegaHigh (dist (x (k + 1)) (z (k + 1))) +
        (9 / 5 : ℝ) * ceOmegaLow (dist (x (k + 1)) (z (k + 1))) ≤
          ceOmegaHigh (dist (x 0) (z 0)) := fun x z k hk ↦ by
    have hs := Finset.single_le_sum (fun j _ ↦ isConcaveModulus_ceOmegaLow.nonneg
      (dist_nonneg (x := x j) (y := z j))) (show k + 1 ∈ Finset.Icc 1 (k + 1) by simp)
    linarith
  refine isTCompatibleWith_iff.mpr ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x y₀ hx h0
    classical
    let step : UnitAddCircle → UnitAddCircle → UnitAddCircle := fun x₁ z₀ ↦
      if h : ∃ y₁ : UnitAddCircle, circleMapOfCoeff ceCoeff y₁ = z₀ ∧
          dist x₁ y₁ ≤ dist (circleMapOfCoeff ceCoeff x₁) z₀ ∧ dist x₁ y₁ < 9 / 200 ∧
          ceOmegaHigh (dist x₁ y₁) + (9 / 5 : ℝ) * ceOmegaLow (dist x₁ y₁) ≤
            ceOmegaHigh (dist (circleMapOfCoeff ceCoeff x₁) z₀) then h.choose else z₀
    let y : ℕ → UnitAddCircle := Nat.rec y₀ (fun k prev ↦ step (x (k + 1)) prev)
    have hstep_props : ∀ k : ℕ,
        dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < 9 / 200 ∧
        (∀ j < k, circleMapOfCoeff ceCoeff (y (j + 1)) = y j ∧
          ceOmegaHigh (dist (x (j + 1)) (y (j + 1))) +
              (9 / 5 : ℝ) * ceOmegaLow (dist (x (j + 1)) (y (j + 1))) ≤
            ceOmegaHigh (dist (x j) (y j))) := fun k ↦ by
      induction k with
      | zero => exact ⟨le_rfl, h0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨hk_le, hk_lt, hk_prev⟩ := ih
        obtain ⟨y₁, hTy₁, hle₁, hlt₁, hΩ₁⟩ := hone_step (x k) (x (k + 1)) (y k) (hx k) hk_lt
        have hex : ∃ z : UnitAddCircle, circleMapOfCoeff ceCoeff z = y k ∧
            dist (x (k + 1)) z ≤ dist (circleMapOfCoeff ceCoeff (x (k + 1))) (y k) ∧
            dist (x (k + 1)) z < 9 / 200 ∧
            ceOmegaHigh (dist (x (k + 1)) z) + (9 / 5 : ℝ) * ceOmegaLow (dist (x (k + 1)) z) ≤
              ceOmegaHigh (dist (circleMapOfCoeff ceCoeff (x (k + 1))) (y k)) :=
          ⟨y₁, hTy₁, (hx k).symm ▸ hle₁, hlt₁, (hx k).symm ▸ hΩ₁⟩
        have hy_succ : y (k + 1) = hex.choose := by
          change step (x (k + 1)) (y k) = hex.choose; simp only [step, hex, ↓reduceDIte]
        obtain ⟨hTy_s, hle_s, hlt_s, hΩ_s⟩ := hex.choose_spec
        have hle_s' : dist (x (k + 1)) hex.choose ≤ dist (x k) (y k) :=
          hle_s.trans_eq (by rw [hx k])
        have hΩ_s' : ceOmegaHigh (dist (x (k + 1)) hex.choose) +
            (9 / 5 : ℝ) * ceOmegaLow (dist (x (k + 1)) hex.choose) ≤
            ceOmegaHigh (dist (x k) (y k)) := hΩ_s.trans_eq (by rw [hx k])
        rw [hy_succ]
        refine ⟨hle_s'.trans hk_le, hlt_s, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hk_prev j hlt
        · rw [hy_succ]; exact ⟨hTy_s, hΩ_s'⟩
    have hy_pre : ∀ k : ℕ, circleMapOfCoeff ceCoeff (y (k + 1)) = y k :=
      fun k ↦ ((hstep_props (k + 1)).2.2 k (Nat.lt_succ_self k)).1
    have hy_dist : ∀ k ≥ 1, dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < 9 / 200 :=
      fun k _ ↦ ⟨(hstep_props k).1, (hstep_props k).2.1⟩
    have hy_sum_all : ∀ k : ℕ,
        ceOmegaHigh (dist (x k) (y k)) +
            (9 / 5 : ℝ) * ∑ j ∈ Finset.Icc 1 k, ceOmegaLow (dist (x j) (y j)) ≤
          ceOmegaHigh (dist (x 0) y₀) := fun k ↦ by
      induction k with
      | zero => simp [y]
      | succ k ih =>
        have hstep := ((hstep_props (k + 1)).2.2 k (Nat.lt_succ_self k)).2
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add]; linarith
    refine ⟨y, ⟨rfl, hy_pre, hy_dist, fun k _ ↦ hy_sum_all k⟩,
      fun y' ⟨hy'0, hy'_pre, _, hy'_sum⟩ ↦ funext fun k ↦ ?_⟩
    induction k with
    | zero => exact hy'0
    | succ k ih =>
      have hhalf := ceOmegaHigh_le_half_of_lt dist_nonneg h0
      have hd1 := hdrop x y' k (hy'0 ▸ hy'_sum (k + 1) (Nat.succ_pos k))
      have hd2 := hdrop x y k (hy_sum_all (k + 1))
      rw [hy'0] at hd1
      have hy0_eq : y 0 = y₀ := rfl
      rw [hy0_eq] at hd2
      have hdist_k : dist (circleMapOfCoeff ceCoeff (y' (k + 1)))
          (circleMapOfCoeff ceCoeff (x (k + 1))) < 9 / 200 := by
        rw [hy'_pre k, ih, hx k, dist_comm]
        exact (hstep_props k).2.1
      exact ce_one_step_uniq (w := x (k + 1)) (by rw [hy'_pre k, ih, hy_pre k]) hdist_k
        (by rw [dist_comm]; exact hd1.trans hhalf) (by rw [dist_comm]; exact hd2.trans hhalf)
  · intro x₁ x₂ y₀ y₁ y₂ hx₁ hx₂ hx0 h0 hy₁0 hy₂0 hy₁p hy₂p h1 h2 hy_eq
    subst hy_eq
    refine funext fun k ↦ ?_
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have hhalf := ceOmegaHigh_le_half_of_lt dist_nonneg h0
      have hd1 := hdrop x₁ y₁ k (hy₁0 ▸ (h1 (k + 1) (Nat.succ_pos k)).2.2)
      have hd2 := hdrop x₂ y₁ k (hy₁0 ▸ hx0 ▸ (h2 (k + 1) (Nat.succ_pos k)).2.2)
      rw [hy₁0] at hd1
      rw [hy₁0, ← hx0] at hd2
      have hk_dist : dist (circleMapOfCoeff ceCoeff (x₁ (k + 1)))
          (circleMapOfCoeff ceCoeff (y₁ (k + 1))) < 9 / 200 := by
        rw [hx₁ k, hy₁p k]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [hy₁0]; exact h0
        · exact (h1 k hk_pos).2.1
      exact ce_one_step_uniq (w := y₁ (k + 1)) (by rw [hx₁ k, hx₂ k, ih]) hk_dist
        (hd1.trans hhalf) (hd2.trans hhalf)

private lemma iterate_comp_right_inv {α : Type*} {T ψ : α → α} (hR : ∀ x, T (ψ x) = x) :
    ∀ (j m : ℕ) (x : α), j ≤ m → T^[j] (ψ^[m] x) = ψ^[m - j] x := fun j ↦ by
  induction j with
  | zero => intro m x _; simp
  | succ j ih =>
    intro m x hjm
    rw [Function.iterate_succ_apply]
    nth_rw 1 [show m = (m - 1) + 1 by omega]
    rw [Function.iterate_succ_apply', hR, ih (m - 1) x (by omega),
      show m - 1 - j = m - (j + 1) by omega]

/-- Non-vacuous witness showing that under all standing hypotheses for the transfer operator and
eigenmeasure with `V(x) = 20 √x`, `ω(x) = x^{3/4}`, `Ω(x) = x^{1/4}`, `f = 0`, `ϱ₁ = 0.045`,
and `C₁ = 1.8`, the dynamic-ball ratio at radius `r = 0.04 ∈ (0, ϱ₁)` grows unboundedly as
`n → ∞`. -/
theorem exists_counterexample_literal_prop1 :
    ∃ (T : UnitAddCircle → UnitAddCircle) (hT : InFamilyF T)
      (ω Ω : ℝ → ℝ) (f h : C(UnitAddCircle, ℝ))
      (ν : ProbabilityMeasure UnitAddCircle) (χ ϱ₁ C₁ r : ℝ),
      IsConcaveModulus ω ∧ IsConcaveModulus Ω ∧
      IsTCompatibleWith T ω Ω ϱ₁ C₁ ∧ HasModulus ω f ∧
      0 < χ ∧ (∀ x, 0 < h x) ∧ HasModulus Ω h ∧
      ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1 ∧
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) ∧
      transferOp hT f h = χ • h ∧
      (∀ ψ : C(UnitAddCircle, ℝ), transferOp hT f ψ = χ • ψ → ∃ a : ℝ, ψ = a • h) ∧
      (∀ (c : ℂ) (ψ : C(UnitAddCircle, ℂ)), ψ ≠ 0 →
        transferOpComplex hT f ψ = c • ψ → χ ≤ ‖c‖ → c = (χ : ℂ)) ∧
      (∀ ψ : C(UnitAddCircle, ℝ),
        Tendsto (fun n : ℕ ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] ψ) atTop
          (𝓝 ((∫ x, ψ x ∂(ν : Measure UnitAddCircle)) • h))) ∧
      r ∈ Set.Ioo 0 ϱ₁ ∧
      ∀ K_r : ℝ, 0 < K_r → ∃ n : ℕ, 1 ≤ n ∧
        K_r < (eigenEquilibriumMeasure ν h).real (dynamicBall T 0 n r) /
          Real.exp (birkhoffSum T f n 0 - (n : ℝ) * variationalPressure T f) := by
  have hV := isIndifferentExpandingCoeff_ceCoeff
  let T : UnitAddCircle → UnitAddCircle := circleMapOfCoeff ceCoeff
  have hT : InFamilyF T := inFamilyF_iff.mpr ⟨ceCoeff, 1 / 2, hV, rfl⟩
  have hcompat := isTCompatibleWith_ceCoeff
  obtain ⟨ν, χ, h, hχ_pos, hh_pos, hh_mod, hh_int, hν_eig, hh_eig, hsimple, hmax, hconv⟩ :=
    theorem_1_ruelle_perron_frobenius hT isConcaveModulus_ceOmegaLow isConcaveModulus_ceOmegaHigh
      (isTCompatible_iff.mpr ⟨9 / 200, 9 / 5, hcompat⟩) hasModulus_ceOmegaLow_zero
  have hL1 : transferOp hT (0 : C(UnitAddCircle, ℝ)) (1 : C(UnitAddCircle, ℝ)) =
      (21 : ℝ) • (1 : C(UnitAddCircle, ℝ)) := by
    ext x
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [transferOp_apply, transferOpFun_eq_sum hV]; simp [branchCount_ceCoeff]
  have hχ_eq : χ = 21 := by
    have h1 : ∫ x, transferOp hT (0 : C(UnitAddCircle, ℝ)) (1 : C(UnitAddCircle, ℝ)) x
        ∂(ν : Measure UnitAddCircle) = 21 := by rw [hL1]; simp
    have h2 : ∫ x, transferOp hT (0 : C(UnitAddCircle, ℝ)) (1 : C(UnitAddCircle, ℝ)) x
        ∂(ν : Measure UnitAddCircle) = χ := by
      rw [← integral_transferDualMeasure hT 0 (ν : Measure UnitAddCircle) 1, hν_eig,
        integral_smul_measure, ENNReal.toReal_ofReal hχ_pos.le, smul_eq_mul]; simp
    linarith
  have hh_eq : h = 1 := by
    obtain ⟨a, ha⟩ := hsimple 1 (by rw [hχ_eq, hL1])
    have ha_int : ∫ x, (a • h) x ∂(ν : Measure UnitAddCircle) = a := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, hh_int, mul_one]
    have h1_int : ∫ x, (1 : C(UnitAddCircle, ℝ)) x ∂(ν : Measure UnitAddCircle) = 1 := by simp
    have ha1 : a = 1 := by rw [← ha_int, ← ha, h1_int]
    calc h = (1 : ℝ) • h := (one_smul ℝ h).symm
      _ = a • h := by rw [ha1]
      _ = 1 := ha.symm
  let μ := eigenEquilibriumMeasure ν h
  obtain ⟨hprob, _, _, _, hJ⟩ :=
    lemma_4_eigenmeasure_jacobian hV hχ_pos hh_pos hh_int hν_eig hh_eig
  have hP_eq : variationalPressure T (0 : C(UnitAddCircle, ℝ)) = Real.log 21 := by
    rw [variationalPressure_eq_log_chi hT hχ_pos hh_pos hh_int hν_eig hh_eig, hχ_eq]
  let U : Set UnitAddCircle := Dynamics.circleIoo 0 (1 / 25)
  have hU_open : IsOpen U := Dynamics.isOpen_circleIoo 0 (1 / 25)
  have hU_pos : 0 < μ.real U := measureReal_pos_of_isOpen_nonempty hV hχ_pos hh_pos hJ
    hU_open (Dynamics.circleIoo_nonempty (by norm_num))
  let i0 : Fin (branchCount ceCoeff) := ⟨0, by rw [branchCount_ceCoeff]; decide⟩
  let i20 : Fin (branchCount ceCoeff) := ⟨20, by rw [branchCount_ceCoeff]; decide⟩
  have hP_disj : Disjoint (branchPartition ceCoeff i0) (branchPartition ceCoeff i20) :=
    (isMeasurablePartition_branchPartition hV).pairwise_disjoint (by decide)
  let ψ₀ : UnitAddCircle → UnitAddCircle := branchInv ceCoeff 0
  let ψ₂₀ : UnitAddCircle → UnitAddCircle := branchInv ceCoeff 20
  have hU_sub_P0 : U ⊆ branchPartition ceCoeff i0 := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := (Dynamics.mem_circleIoo_iff 0 (1 / 25) z).mp hz
    have hG_lt : liftOfCoeff ceCoeff (1 / 25) < 1 := by
      rw [liftOfCoeff_eq_of_mem_Ico ceCoeff (by norm_num : (1 / 25 : ℝ) ∈ Set.Ico 0 1)]
      dsimp only [ceCoeff]
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have h_inv_0 : invLiftOfCoeff ceCoeff 0 = 0 := by
      nth_rw 1 [← liftOfCoeff_zero ceCoeff]; rw [invLiftOfCoeff_liftOfCoeff hV]
    have ht_lt_a1 : t < invLiftOfCoeff ceCoeff 1 := by
      have h1 := strictMono_invLiftOfCoeff hV hG_lt
      rw [invLiftOfCoeff_liftOfCoeff hV] at h1
      exact ht.2.trans h1
    refine (mem_branchPartition_iff hV).mpr ?_
    rw [circleRep_coe_of_mem ⟨ht.1.le, ht.2.trans (by norm_num)⟩]
    exact ⟨by simpa [i0, h_inv_0] using ht.1.le, by simpa [i0] using ht_lt_a1⟩
  have hU_dist : ∀ z ∈ U, dist (0 : UnitAddCircle) z < 1 / 25 := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := (Dynamics.mem_circleIoo_iff 0 (1 / 25) z).mp hz
    change dist ((0 : ℝ) : UnitAddCircle) (t : UnitAddCircle) < 1 / 25
    rw [UnitAddCircle.dist_coe_eq_abs_of_le_half
      (by rw [zero_sub, abs_neg, abs_of_pos ht.1]; exact ht.2.le.trans (by norm_num)),
      zero_sub, abs_neg, abs_of_pos ht.1]; exact ht.2
  have hψ₀_mem : ∀ z ∈ U, ψ₀ z ∈ U := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := (Dynamics.mem_circleIoo_iff 0 (1 / 25) z).mp hz
    let w : ℝ := invLiftOfCoeff ceCoeff t
    have hw_pos : 0 < w := by
      have h0 := strictMono_invLiftOfCoeff hV ht.1
      rwa [← liftOfCoeff_zero ceCoeff, invLiftOfCoeff_liftOfCoeff hV] at h0
    have hw_le : w ≤ t := by
      have h1 := liftOfCoeff_sub_ge hV hw_pos.le
      rw [liftOfCoeff_zero, liftOfCoeff_invLiftOfCoeff hV] at h1; linarith
    rw [show ψ₀ (t : UnitAddCircle) = (w : UnitAddCircle) by
      dsimp only [ψ₀]
      rw [branchInv_def, circleRep_coe_of_mem ⟨ht.1.le, ht.2.trans (by norm_num)⟩,
        Nat.cast_zero, add_zero]]
    exact (Dynamics.mem_circleIoo_iff 0 (1 / 25) _).mpr ⟨w, ⟨hw_pos, hw_le.trans_lt ht.2⟩, rfl⟩
  have hψ₀_iter_mem : ∀ (m : ℕ) (z : UnitAddCircle), z ∈ U → ψ₀^[m] z ∈ U := fun m z hz ↦ by
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [Function.iterate_succ_apply']; exact hψ₀_mem _ ih
  have hψ₂₀_P20 : ∀ z : UnitAddCircle, ψ₂₀ z ∈ branchPartition ceCoeff i20 := fun z ↦
    (hasMeasurableInverseBranches_branchPartition hV).inv_mem_atom i20 (Set.mem_univ z)
  have hψ₂₀_dist : ∀ z : UnitAddCircle, dist (0 : UnitAddCircle) (ψ₂₀ z) < 1 / 25 := fun z ↦ by
    let y : ℝ := circleRep z + 20
    have hy_ge : 20 ≤ y := by linarith [circleRep_nonneg z]
    have hy_lt : y < 21 := by linarith [circleRep_lt_one z]
    let x₀ : ℝ := (49 / 50 : ℝ) ^ 2
    have hGx₀ : liftOfCoeff ceCoeff x₀ < 20 := by
      rw [liftOfCoeff_eq_of_mem_Ico ceCoeff ⟨by norm_num [x₀], by norm_num [x₀]⟩]
      dsimp only [ceCoeff, x₀]; rw [Real.sqrt_sq (by norm_num)]; norm_num
    have h24_lt : (24 / 25 : ℝ) < invLiftOfCoeff ceCoeff y := by
      have h1 := strictMono_invLiftOfCoeff hV (hGx₀.trans_le hy_ge)
      rw [invLiftOfCoeff_liftOfCoeff hV] at h1; exact lt_trans (by norm_num [x₀]) h1
    have hw_lt1 : invLiftOfCoeff ceCoeff y < 1 := by
      have hG1 : liftOfCoeff ceCoeff 1 = 21 := by rw [liftOfCoeff_one]; norm_num [ceCoeff]
      have h1 := strictMono_invLiftOfCoeff hV (hG1.symm ▸ hy_lt)
      rwa [invLiftOfCoeff_liftOfCoeff hV] at h1
    let w : ℝ := invLiftOfCoeff ceCoeff y
    have hψ_eq : ψ₂₀ z = ((w - 1 : ℝ) : UnitAddCircle) := by
      dsimp only [ψ₂₀, w, y]
      rw [branchInv_def, show ((20 : ℕ) : ℝ) = 20 by norm_num]
      simpa using
        (UnitAddCircle.coe_sub_int (invLiftOfCoeff ceCoeff (circleRep z + 20)) 1).symm
    change dist ((0 : ℝ) : UnitAddCircle) (ψ₂₀ z) < 1 / 25
    rw [hψ_eq, UnitAddCircle.dist_coe_eq_abs_of_le_half
      (by rw [zero_sub, abs_neg, abs_of_neg (sub_neg.mpr hw_lt1)]; linarith),
      zero_sub, abs_neg, abs_of_neg (sub_neg.mpr hw_lt1)]; linarith
  have hR₀ : ∀ z, T (ψ₀ z) = z := fun z ↦ circleMapOfCoeff_branchInv hV 0 z
  have hR₂₀ : ∀ z, T (ψ₂₀ z) = z := fun z ↦ circleMapOfCoeff_branchInv hV 20 z
  refine ⟨T, hT, ceOmegaLow, ceOmegaHigh, 0, h, ν, χ, 9 / 200, 9 / 5, 1 / 25,
    isConcaveModulus_ceOmegaLow, isConcaveModulus_ceOmegaHigh, hcompat,
    hasModulus_ceOmegaLow_zero, hχ_pos, hh_pos, hh_mod, hh_int, hν_eig, hh_eig, hsimple, hmax,
    hconv, ⟨by norm_num, by norm_num⟩, fun K_r hKr_pos ↦ ?_⟩
  let n : ℕ := Nat.floor (K_r / μ.real U) + 1
  have hn_gt : K_r < ((n : ℝ) + 1) * μ.real U := by
    have hfl := Nat.lt_floor_add_one (K_r / μ.real U)
    have hn_cast : (n : ℝ) = (Nat.floor (K_r / μ.real U) : ℝ) + 1 := by
      dsimp only [n]; push_cast; ring
    exact (div_lt_iff₀ hU_pos).mp (by linarith)
  let Φ : Fin (n + 1) → UnitAddCircle → UnitAddCircle := fun k u ↦ ψ₂₀^[k.1] (ψ₀^[n - k.1] u)
  let c : Fin (n + 1) → Fin n → Fin (branchCount ceCoeff) := fun k j ↦
    if j.1 < k.1 then i20 else i0
  have hΦ_lt : ∀ (k : Fin (n + 1)) {j : ℕ}, j < k.1 → ∀ u : UnitAddCircle,
      T^[j] (Φ k u) = ψ₂₀^[k.1 - j] (ψ₀^[n - k.1] u) := fun k j hj u ↦
    iterate_comp_right_inv hR₂₀ j k.1 (ψ₀^[n - k.1] u) hj.le
  have hΦ_ge : ∀ (k : Fin (n + 1)) {j : ℕ}, k.1 ≤ j → j ≤ n → ∀ u : UnitAddCircle,
      T^[j] (Φ k u) = ψ₀^[n - j] u := fun k j hkj _ u ↦ by
    nth_rw 1 [show j = (j - k.1) + k.1 by omega]
    rw [Function.iterate_add_apply]
    dsimp only [Φ]
    rw [iterate_comp_right_inv hR₂₀ k.1 k.1 _ le_rfl, Nat.sub_self, Function.iterate_zero_apply,
      iterate_comp_right_inv hR₀ (j - k.1) (n - k.1) u (by omega),
      show n - k.1 - (j - k.1) = n - j by omega]
  have hΦ_cyl_mem : ∀ (k : Fin (n + 1)) (u : UnitAddCircle), u ∈ U →
      Φ k u ∈ Dynamics.dynamicalCylinder T (branchPartition ceCoeff) n (c k) := fun k u hu ↦ by
    refine Dynamics.mem_dynamicalCylinder_iff.mpr fun j ↦ ?_
    dsimp only [c]; split_ifs with hjk
    · rw [hΦ_lt k hjk u, show k.1 - j.1 = (k.1 - j.1 - 1) + 1 by omega,
        Function.iterate_succ_apply']
      exact hψ₂₀_P20 _
    · push Not at hjk
      rw [hΦ_ge k hjk j.isLt.le u]; exact hU_sub_P0 (hψ₀_iter_mem _ u hu)
  have hΦ_sub_ball : ∀ k : Fin (n + 1), Φ k '' U ⊆ dynamicBall T 0 n (1 / 25) := by
    rintro k _ ⟨u, hu, rfl⟩
    rw [mem_dynamicBall_iff]
    intro j hj
    rw [Function.iterate_fixed (circleMapOfCoeff_zero ceCoeff) j]
    by_cases hjk : j < k.1
    · rw [hΦ_lt k hjk u, show k.1 - j = (k.1 - j - 1) + 1 by omega, Function.iterate_succ_apply']
      exact hψ₂₀_dist _
    · push Not at hjk
      rw [hΦ_ge k hjk hj u]; exact hU_dist _ (hψ₀_iter_mem _ u hu)
  have hΦ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1)))
      (fun k ↦ Φ k '' U) := fun k₁ _ k₂ _ hne ↦
      Set.disjoint_left.mpr fun z ⟨u₁, hu₁, h1⟩ ⟨u₂, _, h2⟩ ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hL : T^[k₁.1] z ∈ branchPartition ceCoeff i0 := by
        rw [← h1, hΦ_ge k₁ le_rfl (Nat.lt_succ_iff.mp k₁.isLt) u₁]
        exact hU_sub_P0 (hψ₀_iter_mem _ u₁ hu₁)
      have hR : T^[k₁.1] z ∈ branchPartition ceCoeff i20 := by
        rw [← h2, hΦ_lt k₂ hlt u₂, show k₂.1 - k₁.1 = (k₂.1 - k₁.1 - 1) + 1 by omega,
          Function.iterate_succ_apply']
        exact hψ₂₀_P20 _
      exact Set.disjoint_left.mp hP_disj hL hR
    · have hL : T^[k₂.1] z ∈ branchPartition ceCoeff i0 := by
        rw [← h2, hΦ_ge k₂ le_rfl (Nat.lt_succ_iff.mp k₂.isLt) u₂]
        exact hU_sub_P0 (hψ₀_iter_mem _ _ ‹u₂ ∈ U›)
      have hR : T^[k₂.1] z ∈ branchPartition ceCoeff i20 := by
        rw [← h1, hΦ_lt k₁ hlt u₁, show k₁.1 - k₂.1 = (k₁.1 - k₂.1 - 1) + 1 by omega,
          Function.iterate_succ_apply']
        exact hψ₂₀_P20 _
      exact Set.disjoint_left.mp hP_disj hL hR
  have hΦ_eq_cyl : ∀ k : Fin (n + 1),
      Φ k '' U = T^[n] ⁻¹' U ∩
        Dynamics.dynamicalCylinder T (branchPartition ceCoeff) n (c k) := fun k ↦
    Set.Subset.antisymm
      (fun _ ⟨u, hu, heq⟩ ↦ heq ▸ ⟨by
          simp only [Set.mem_preimage]
          rw [hΦ_ge k (Nat.lt_succ_iff.mp k.isLt) le_rfl u, Nat.sub_self,
            Function.iterate_zero_apply]
          exact hu,
        hΦ_cyl_mem k u hu⟩)
      (fun z ⟨hzU, hzcyl⟩ ↦ ⟨T^[n] z, hzU, injOn_iterate_dynamicalCylinder hV n (c k)
        (hΦ_cyl_mem k (T^[n] z) hzU) hzcyl (by rw [hΦ_ge k (Nat.lt_succ_iff.mp k.isLt) le_rfl
          (T^[n] z), Nat.sub_self, Function.iterate_zero_apply])⟩)
  have hP_cyl := (isMeasurablePartition_branchPartition hV).dynamicalCylinder
    (continuous_circleMapOfCoeff hV).measurable n
  have hΦ_meas : ∀ k : Fin (n + 1), MeasurableSet (Φ k '' U) := fun k ↦ by
    rw [hΦ_eq_cyl k]
    exact (hU_open.measurableSet.preimage
      ((continuous_circleMapOfCoeff hV).iterate n).measurable).inter (hP_cyl.measurableSet (c k))
  have hJ_n := isJacobian_iterate hV hχ_pos hh_pos hJ n
  have hΦ_mass : ∀ k : Fin (n + 1), μ.real (Φ k '' U) = μ.real U / (21 : ℝ) ^ n := fun k ↦ by
    have himg : (circleMapOfCoeff ceCoeff)^[n] '' (Φ k '' U) = U := by
      ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
      refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
      · have heq' : T^[n] (Φ k u) = y := heq
        rw [hΦ_ge k (Nat.lt_succ_iff.mp k.isLt) le_rfl u, Nat.sub_self,
          Function.iterate_zero_apply] at heq'; exact heq' ▸ hu
      · change T^[n] (Φ k y) = y
        rw [hΦ_ge k (Nat.lt_succ_iff.mp k.isLt) le_rfl y, Nat.sub_self,
          Function.iterate_zero_apply]
    have hjac := (isJacobian_iff.mp hJ_n).2.2 (Φ k '' U) (hΦ_meas k) (by
      rw [hΦ_eq_cyl k]
      exact (injOn_iterate_dynamicalCylinder hV n (c k)).mono
        (Set.inter_subset_right : _ ⊆ Dynamics.dynamicalCylinder
          (circleMapOfCoeff ceCoeff) (branchPartition ceCoeff) n (c k)))
    rw [himg] at hjac
    have hconst : ∫⁻ z in Φ k '' U, ENNReal.ofReal
        (χ ^ n * (h ((circleMapOfCoeff ceCoeff)^[n] z) / h z) *
          Real.exp (-birkhoffSum (circleMapOfCoeff ceCoeff) (0 : C(UnitAddCircle, ℝ)) n z)) ∂μ =
        ENNReal.ofReal ((21 : ℝ) ^ n) * μ (Φ k '' U) := by
      rw [← setLIntegral_const (Φ k '' U) (ENNReal.ofReal ((21 : ℝ) ^ n))]
      exact setLIntegral_congr_fun (hΦ_meas k) fun z _ ↦ by simp [hχ_eq, hh_eq, birkhoffSum]
    change μ U = ∫⁻ z in Φ k '' U, ENNReal.ofReal
        (χ ^ n * (h ((circleMapOfCoeff ceCoeff)^[n] z) / h z) *
          Real.exp (-birkhoffSum (circleMapOfCoeff ceCoeff) (0 : C(UnitAddCircle, ℝ)) n z))
        ∂μ at hjac
    rw [hconst] at hjac
    have hreal := congrArg ENNReal.toReal hjac
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    change μ.real U = (21 : ℝ) ^ n * μ.real (Φ k '' U) at hreal
    have h21n : (21 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h21n]; linarith
  have hsum_mass : ((n : ℝ) + 1) * (μ.real U / (21 : ℝ) ^ n) ≤
      μ.real (dynamicBall T 0 n (1 / 25)) := by
    have hbi := MeasureTheory.measureReal_biUnion_finset (μ := μ)
      (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun k ↦ Φ k '' U)
      (fun a _ b _ hab ↦ hΦ_disj (Finset.mem_univ a) (Finset.mem_univ b) hab)
      (fun k _ ↦ hΦ_meas k)
    have hsum_eq : ∑ k : Fin (n + 1), μ.real (Φ k '' U) =
        ((n : ℝ) + 1) * (μ.real U / (21 : ℝ) ^ n) := by
      simp_rw [hΦ_mass]; simp [Finset.card_univ, Fintype.card_fin]
    exact hsum_eq ▸ hbi ▸ MeasureTheory.measureReal_mono
      (Set.iUnion₂_subset fun k _ ↦ hΦ_sub_ball k)
  have hdenom_eq : Real.exp (birkhoffSum T (0 : C(UnitAddCircle, ℝ)) n 0 -
      (n : ℝ) * variationalPressure T (0 : C(UnitAddCircle, ℝ))) = ((21 : ℝ) ^ n)⁻¹ := by
    rw [show birkhoffSum T (0 : C(UnitAddCircle, ℝ)) n 0 = 0 by simp [birkhoffSum], hP_eq,
      zero_sub, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨n, Nat.le_add_left 1 _, ?_⟩
  rw [hdenom_eq, div_inv_eq_mul]
  exact hn_gt.trans_le (calc ((n : ℝ) + 1) * μ.real U
      = ((n : ℝ) + 1) * (μ.real U / (21 : ℝ) ^ n) * (21 : ℝ) ^ n := by field_simp
    _ ≤ μ.real (dynamicBall T 0 n (1 / 25)) * (21 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hsum_mass (by positivity))

/-- Disproof of the literal unrestricted-radius Gibbs proposition: the universal statement
asserting uniform two-sided Gibbs bounds for every `r ∈ (0, ϱ₁)` (without bounding `r < ϱ₀ / 2`
by half the preimage separation radius) is false under standard Lean axioms. -/
theorem counterexample_literal_prop1 :
    ¬ (∀ (T : UnitAddCircle → UnitAddCircle) (hT : InFamilyF T)
      (ω Ω : ℝ → ℝ) (f h : C(UnitAddCircle, ℝ))
      (ν : ProbabilityMeasure UnitAddCircle) (χ ϱ₁ C₁ : ℝ),
      IsConcaveModulus ω → IsConcaveModulus Ω →
      IsTCompatibleWith T ω Ω ϱ₁ C₁ → HasModulus ω f →
      0 < χ → (∀ x, 0 < h x) → HasModulus Ω h →
      ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1 →
      transferDualMeasure hT f (ν : Measure UnitAddCircle) =
        ENNReal.ofReal χ • (ν : Measure UnitAddCircle) →
      transferOp hT f h = χ • h →
      (∀ ψ : C(UnitAddCircle, ℝ), transferOp hT f ψ = χ • ψ → ∃ a : ℝ, ψ = a • h) →
      (∀ (c : ℂ) (ψ : C(UnitAddCircle, ℂ)), ψ ≠ 0 →
        transferOpComplex hT f ψ = c • ψ → χ ≤ ‖c‖ → c = (χ : ℂ)) →
      (∀ ψ : C(UnitAddCircle, ℝ),
        Tendsto (fun n : ℕ ↦ (χ⁻¹) ^ n • (transferOp hT f)^[n] ψ) atTop
          (𝓝 ((∫ x, ψ x ∂(ν : Measure UnitAddCircle)) • h))) →
      ∀ r ∈ Set.Ioo 0 ϱ₁, ∃ K_r : ℝ, 0 < K_r ∧
        ∀ (x : UnitAddCircle) (n : ℕ), 1 ≤ n →
          let μ := eigenEquilibriumMeasure ν h
          K_r⁻¹ ≤ μ.real (dynamicBall T x n r) /
            Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ∧
          μ.real (dynamicBall T x n r) /
            Real.exp (birkhoffSum T f n x - (n : ℝ) * variationalPressure T f) ≤ K_r) := by
  intro H
  obtain ⟨T, hT, ω, Ω, f, h, ν, χ, ϱ₁, C₁, r,
    hω, hΩ, hcompat, hf, hχ_pos, hh_pos, hh_mod, hh_int, hν_eig, hh_eig, hsimple, hmax, hconv,
    hr, hblow⟩ := exists_counterexample_literal_prop1
  obtain ⟨K_r, hKr_pos, hK⟩ :=
    H T hT ω Ω f h ν χ ϱ₁ C₁ hω hΩ hcompat hf hχ_pos hh_pos hh_mod hh_int hν_eig hh_eig
      hsimple hmax hconv r hr
  obtain ⟨n, hn, hlt⟩ := hblow K_r hKr_pos
  exact hlt.not_ge (hK 0 n hn).2

end Papers.arxiv_2111_12882
