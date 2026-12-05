module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.GameModelNPlayer
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 2.1: Strict Positivity of the $N$-Player State Law and Nash Equilibrium Uniqueness

This module completes the finite-population analysis of Section 2.1 of `arXiv:2107.06667v1` under
standard Lean axioms:
- strict positivity of `nPlayerStateLaw T m₀ u y t x` for all $m_0 \in (-1, 1)$, admissible
  controls `u`, and $t \in [0, T]$ via an exponential integrating factor along the forward
  Kolmogorov equation;
- almost-everywhere uniqueness on $[0, T]$ of the $N$-player pure Markov feedback Nash equilibrium
  (`isNPlayerNash_eq_ae_nPlayerFeedbackOfValue`, `existsUnique_ae_isNPlayerNash`) via
  single-player Carathéodory HJB backward equations, a priori bounds, integration by parts, and
  strict positivity of the state law.

## Main declarations

- `Papers.arxiv_2107_06667.nPlayerStateLaw_pos`: strict positivity of `nPlayerStateLaw` for
  $m_0 \in (-1, 1)$.
- `Papers.arxiv_2107_06667.isNPlayerNash_eq_ae_nPlayerFeedbackOfValue`: any $N$-player Nash
  equilibrium agrees a.e. on $[0, T]$ with the HJB feedback control `nPlayerFeedbackOfValue v`.
- `Papers.arxiv_2107_06667.existsUnique_ae_isNPlayerNash`: existence and a.e. uniqueness of the
  $N$-player Nash equilibrium.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 1 (lines 126, 169),
  Section 2.1 (lines 224–227), Section 4 (line 621), and Section 5 (line 759).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory GameTheory Set

/-! ### Private Finset, clamping, and forward Kolmogorov helpers -/

private lemma finset_sum_integrableOn {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ a ∈ s, IntegrableOn (f a) S volume) :
    IntegrableOn (fun t ↦ ∑ a ∈ s, f a t) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ b ∈ insert a s, f b t) = f a + fun t ↦ ∑ b ∈ s, f b t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_continuous {α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {s : Finset α} {f : α → ℝ → E} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ b ∈ insert a s, f b t) = f a + fun t ↦ ∑ b ∈ s, f b t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_intervalIntegral {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∑ i ∈ s, ∫ t in a..b, f i t = ∫ t in a..b, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum s h2
    simp only [Finset.sum_insert hi]
    rw [ih h2, ← intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum]

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    IntervalIntegrable f volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hf.mono_set (Icc_subset_Icc hu.1 hv.2))

private def clampReal (M r : ℝ) : ℝ := max (-M) (min M r)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clampReal M r| ≤ M := by
  dsimp [clampReal]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampReal_eq_self {M r : ℝ} (hr : |r| ≤ M) : clampReal M r = r := by
  dsimp [clampReal]; rw [abs_le] at hr; rw [min_eq_right hr.2, max_eq_right hr.1]

private lemma abs_clampReal_sub_le (M r₁ r₂ : ℝ) :
    |clampReal M r₁ - clampReal M r₂| ≤ |r₁ - r₂| :=
  le_trans
    (by simpa [clampReal, max_comm] using abs_max_sub_max_le_abs (min M r₁) (min M r₂) (-M))
    (by simpa using abs_min_sub_min_le_max M r₁ M r₂)

private lemma abs_negPart_sub_le (r₁ r₂ : ℝ) : |negPart r₁ - negPart r₂| ≤ |r₁ - r₂| := by
  simp only [negPart_apply]
  exact (abs_max_sub_max_le_abs (-r₁) (-r₂) 0).trans_eq
    (by rw [show -r₁ - -r₂ = -(r₁ - r₂) by ring, abs_neg])

private lemma glue_continuousOn_Icc {E : Type*} [TopologicalSpace E] {f g : ℝ → E}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (heq : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousOn.if ?_ (hf.mono fun t ht ↦ ?_) (hg.mono fun t ht ↦ ?_)
  · intro t ht
    have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2.1
    have hbt : b ≤ t := by
      by_contra hlt; push Not at hlt
      exact ht.2.2 (interior_maximal Iio_subset_Iic_self isOpen_Iio hlt)
    rw [le_antisymm htb hbt]; exact heq
  · have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2
    rcases ht.1 with h1 | h2; · exact h1
    · exact ⟨hab.trans h2.1, htb⟩
  · have hbt : b ≤ t := isClosed_Ici.closure_subset_iff.mpr (fun _ hx ↦ le_of_not_ge hx) ht.2
    rcases ht.1 with h1 | h2; · exact ⟨hbt, h1.2.trans hbc⟩
    · exact h2

private lemma abs_terminal_payoff_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin N) (x y : Fin N → Bool) :
    |-boolSpin (x i) * (empMean x + localField ε (y i))| ≤ 1 + ε := by
  have hemp : |empMean x| ≤ 1 := by
    simp only [empMean_apply]; rw [abs_div, Nat.abs_cast]
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr
      ((Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_boolSpin]))
  have hloc : |localField ε (y i)| ≤ ε := by
    simp only [localField_apply, abs_mul, abs_boolSpin, mul_one, abs_of_nonneg hε]
    exact le_refl ε
  rw [abs_mul, abs_neg, abs_boolSpin, one_mul]
  exact (abs_add_le _ _).trans (add_le_add hemp hloc)

private lemma isAdmissibleNControl_nPlayerFeedbackOfValue {N : ℕ} {T : ℝ}
    {v : Fin N → NPlayerControl N}
    (hv_cont : ∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc 0 T)) (i : Fin N) :
    IsAdmissibleNControl T (nPlayerFeedbackOfValue v i) := by
  rw [isAdmissibleNControl_iff]
  have hc : ∀ x y, ContinuousOn (fun t ↦ nPlayerFeedbackOfValue v i t x y) (Icc 0 T) := by
    intro x y; simp only [nPlayerFeedbackOfValue_apply, flipDiff_apply, negPart_apply]
    exact continuous_max.comp_continuousOn
      (((hv_cont i (flipState x i) y).sub (hv_cont i x y)).neg.prodMk continuousOn_const)
  exact ⟨fun _ _ _ _ ↦ by rw [nPlayerFeedbackOfValue_apply]; exact negPart_nonneg _,
    fun x y ↦ (hc x y).aestronglyMeasurable measurableSet_Icc,
    fun x y ↦ ((hc x y).pow 2).integrableOn_Icc⟩

private noncomputable def evalState {N : ℕ} (x : Fin N → Bool) :
    ((Fin N → Bool) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ p x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def elemForwardOp {N : ℕ} (i : Fin N) (z : Fin N → Bool) :
    ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p x ↦
        p z * ((if flipState x i = z then (1 : ℝ) else 0) - if x = z then 1 else 0)
      map_add' := fun _ _ ↦ by ext x; simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private noncomputable def nPlayerForwardOp {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) : ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
  ∑ i : Fin N, ∑ z : Fin N → Bool, (u i t z y) • elemForwardOp i z

private lemma nPlayerForwardOp_apply {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerForwardOp u t y p x = nPlayerForwardDrift u t y p x := by
  simp only [nPlayerForwardOp, nPlayerForwardDrift_apply, sum_apply, smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [elemForwardOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∑ z, u i t z y *
      (p z * ((if flipState x i = z then (1 : ℝ) else 0) - if x = z then 1 else 0)) =
      (∑ z, if flipState x i = z then u i t z y * p z else 0) -
        ∑ z, if x = z then u i t z y * p z else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [h1]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma isCaratheodoryLipschitzOn_nPlayerForward_Icc {N : ℕ} {T t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) {u : Fin N → NPlayerControl N}
    (hu : ∀ i, IsAdmissibleNControl T (u i)) (y : Fin N → Bool) :
    ODE.IsCaratheodoryLipschitzOn (fun t p ↦ nPlayerForwardDrift u t y p) t₀ T
      (fun t ↦ ‖nPlayerForwardOp u t y‖) := by
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  rw [show (fun t p ↦ nPlayerForwardDrift u t y p) =
      fun t p ↦ nPlayerForwardOp u t y p + (0 : (Fin N → Bool) → ℝ) by
    ext t p x; rw [Pi.add_apply, Pi.zero_apply, add_zero, nPlayerForwardOp_apply]]
  have hA_meas :
      AEStronglyMeasurable (fun t ↦ nPlayerForwardOp u t y) (volume.restrict (Icc t₀ T)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun z _ ↦
        (((isAdmissibleNControl_iff.mp (hu i)).2.1 z y).mono_measure
          (Measure.restrict_mono hsub le_rfl)).smul_const (elemForwardOp i z)
  have hbound : IntegrableOn
      (fun t ↦ ∑ i : Fin N, ∑ z : Fin N → Bool, ‖u i t z y‖ * ‖elemForwardOp i z‖)
      (Icc t₀ T) volume :=
    (finset_sum_integrableOn fun i _ ↦ finset_sum_integrableOn fun z _ ↦
      (integrableOn_of_isAdmissibleNControl (hu i) z y).norm.mul_const _).mono_set hsub
  refine ODE.isCaratheodoryLipschitzOn_linear ht₀T hA_meas ?_ integrableOn_zero
  refine hbound.mono' hA_meas.norm (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_norm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ (norm_smul _ _).le))

/-! ### Part 1: Strict positivity of `nPlayerStateLaw` for `m₀ ∈ (-1, 1)` -/

private lemma initProductLaw_pos {N : ℕ} {m₀ : ℝ} (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1)
    (x : Fin N → Bool) : 0 < initProductLaw m₀ x := by
  simp only [initProductLaw_apply]
  exact Finset.prod_pos fun i _ ↦ by cases x i <;> simp <;> linarith [hm₀.1, hm₀.2]

private lemma forwardLaw_mul_exp_ge_of_nonneg {N : ℕ} {T a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) {u : Fin N → NPlayerControl N}
    (hu : ∀ i, IsAdmissibleNControl T (u i)) {y : Fin N → Bool}
    {p : ℝ → (Fin N → Bool) → ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b, ∀ x,
      p t x = p a x + ∫ s in a..t, nPlayerForwardDrift u s y (p s) x)
    (hp_nn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ p t x) {t : ℝ} (ht : t ∈ Icc a b)
    (x : Fin N → Bool) :
    p a x ≤ p t x * Real.exp (∫ s in a..t, ∑ i : Fin N, u i s x y) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  let k : ℝ → ℝ := fun s ↦ ∑ i : Fin N, u i s x y
  have hk_int : IntegrableOn k (Icc a b) volume :=
    (finset_sum_integrableOn fun i _ ↦ integrableOn_of_isAdmissibleNControl (hu i) x y).mono_set
      hsub
  have hk_i : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk_int
  let A : ℝ → ℝ := fun r ↦ ∫ s in a..r, k s
  have hA_ac : AbsolutelyContinuousOnInterval A a b :=
    hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hA_deriv : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt A (k s) s :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hk_int).mpr fun r _ ↦ by simp [A]).2
  let E : ℝ → ℝ := fun r ↦ Real.exp (A r)
  have hE_eq : ∀ r ∈ Icc a b, E r = E a + ∫ s in a..r, k s * E s := by
    intro r hr
    have hA_r : AbsolutelyContinuousOnInterval A a r :=
      hA_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2)
    have hAd_r : ∀ᵐ s, s ∈ uIoc a r → HasDerivAt A (k s) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hA_deriv] with s hs hsr
      rw [uIoc_of_le hr.1] at hsr
      exact hs ⟨hsr.1.le, hsr.2.trans hr.2⟩
    have hftc := hA_r.integral_fderiv_apply_eq_sub hAd_r (Real.contDiff_exp.of_le le_top)
    have hcongr : ∫ s in a..r, fderiv ℝ Real.exp (A s) (k s) = ∫ s in a..r, k s * E s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(Real.hasDerivAt_exp (A s)).hasFDerivAt.fderiv]
      simp [E, smul_eq_mul, mul_comm]
    rw [hcongr] at hftc
    linarith
  have hA_cont : ContinuousOn A (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hk_int)
    rwa [uIcc_of_le hab] at h
  have hkE_int : IntegrableOn (fun s ↦ k s * E s) (Icc a b) volume :=
    hk_int.mul_continuousOn (Real.continuous_exp.comp_continuousOn hA_cont) isCompact_Icc
  have hE_pair :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hkE_int).mpr hE_eq
  have hp_int : IntegrableOn (fun s ↦ nPlayerForwardDrift u s y (p s) x) (Icc a b) volume := by
    simp only [nPlayerForwardDrift_apply]
    refine finset_sum_integrableOn fun i _ ↦ ?_
    have h1 := ((integrableOn_of_isAdmissibleNControl (hu i) (flipState x i) y).mono_set
      hsub).mul_continuousOn ((continuous_apply (flipState x i)).comp_continuousOn hp_cont)
      isCompact_Icc
    have h2 := ((integrableOn_of_isAdmissibleNControl (hu i) x y).mono_set
      hsub).mul_continuousOn ((continuous_apply x).comp_continuousOn hp_cont) isCompact_Icc
    exact h1.sub h2
  have hp_pair :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hp_int).mpr fun r hr ↦ hp_sol r hr x
  have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ p s x * E s) a t :=
    (hp_pair.1.mul hE_pair.1).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hd_nn : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ deriv (fun r ↦ p r x * E r) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp_pair.2,
      (ae_restrict_iff' measurableSet_Icc).mp hE_pair.2] with s hps hEs hst
    have hs_ab : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hd := (hps hs_ab).mul (hEs hs_ab)
    change HasDerivAt (fun r ↦ p r x * E r) _ s at hd
    rw [hd.deriv]
    have halg : nPlayerForwardDrift u s y (p s) x * E s + p s x * (k s * E s) =
        (∑ i : Fin N, u i s (flipState x i) y * p s (flipState x i)) * E s := by
      calc nPlayerForwardDrift u s y (p s) x * E s + p s x * (k s * E s)
          = (nPlayerForwardDrift u s y (p s) x + k s * p s x) * E s := by ring
        _ = (∑ i : Fin N, u i s (flipState x i) y * p s (flipState x i)) * E s := by
            congr 1; simp only [nPlayerForwardDrift_apply, k, Finset.sum_sub_distrib,
              Finset.sum_mul]; abel
    rw [halg]
    refine mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hp_nn s hs_ab _))
      (Real.exp_nonneg _)
    exact (isAdmissibleNControl_iff.mp (hu i)).1 s (hsub hs_ab) (flipState x i) y
  have hnn : 0 ≤ p t x * E t - p a x * E a := by
    rw [← hprod_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
      hprod_ac.intervalIntegrable_deriv hd_nn
  have hEa : E a = 1 := by simp [E, A]
  rw [hEa, mul_one] at hnn
  exact sub_nonneg.mp hnn

/-- Strict positivity of the $N$-player forward Kolmogorov state law
`nPlayerStateLaw T m₀ u y t x` for every $m_0 \in (-1, 1)$, admissible control profile `u`,
and $t \in [0, T]$. -/
theorem nPlayerStateLaw_pos {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {m₀ : ℝ} (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Fin N → Bool) :
    0 < nPlayerStateLaw T m₀ u y t x := by
  have hp := isNPlayerStateLaw_iff.mp
    (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ hu y).1)
  have h0 : nPlayerStateLaw T m₀ u y 0 x = initProductLaw m₀ x := by
    simpa using hp.2 0 (left_mem_Icc.mpr hT) x
  have hge := forwardLaw_mul_exp_ge_of_nonneg (le_refl 0) hT (le_refl T) hu hp.1
    (fun r hr z ↦ by
      have hz0 : nPlayerStateLaw T m₀ u y 0 z = initProductLaw m₀ z := by
        simpa using hp.2 0 (left_mem_Icc.mpr hT) z
      rw [hz0]; exact hp.2 r hr z)
    (fun r hr z ↦ nPlayerStateLaw_nonneg hT (Ioo_subset_Icc_self hm₀) hu y hr z) ht x
  rw [h0] at hge
  exact pos_of_mul_pos_left ((initProductLaw_pos hm₀ x).trans_le hge) (Real.exp_nonneg _)

/-! ### Part 2: Single-player HJB backward ODE, a priori bound, and Nash uniqueness -/

private lemma exists_forwardLaw_from_init {N : ℕ} {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) (p₀ : (Fin N → Bool) → ℝ) (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ p : ℝ → (Fin N → Bool) → ℝ, ContinuousOn p (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, ∀ x, p t x = p₀ x + ∫ s in t₀..t, nPlayerForwardDrift u s y (p s) x) ∧
      (∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ p t x) ∧
      (∀ t ∈ Icc t₀ T, ∑ x : Fin N → Bool, p t x = ∑ x : Fin N → Bool, p₀ x) := by
  have hf := isCaratheodoryLipschitzOn_nPlayerForward_Icc ht₀ ht₀T hu y
  have hsol_eval : ∀ (q₀ : (Fin N → Bool) → ℝ) (r : ℝ), r ∈ Icc t₀ T → ∀ x,
      hf.forwardSol q₀ r x =
        q₀ x + ∫ s in t₀..r, nPlayerForwardDrift u s y (hf.forwardSol q₀ s) x :=
    fun q₀ r hr x ↦ by
      have h0 := congrFun (hf.forwardSol_eq_add_intervalIntegral q₀ r hr) x
      simp only [Pi.add_apply] at h0
      have hint_r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hf.integrableOn_comp (hf.continuousOn_forwardSol q₀)).mono_set
          (Icc_subset_Icc_right hr.2))
      change hf.forwardSol q₀ r x =
        q₀ x + evalState x (∫ s in t₀..r, nPlayerForwardDrift u s y (hf.forwardSol q₀ s)) at h0
      rw [h0, ← (evalState x).intervalIntegral_comp_comm hint_r]; rfl
  have hpos_pert : ∀ {δ : ℝ}, 0 < δ → ∀ t ∈ Icc t₀ T, ∀ x,
      0 < hf.forwardSol (fun z ↦ p₀ z + δ) t x := by
    intro δ hδ t ht x
    by_contra hle; push Not at hle
    let p₀δ : (Fin N → Bool) → ℝ := fun z ↦ p₀ z + δ
    let qδ := hf.forwardSol p₀δ
    have hqδ_cont : ContinuousOn qδ (Icc t₀ T) := hf.continuousOn_forwardSol p₀δ
    let S : Set ℝ := { s ∈ Icc t₀ T | ∃ z, qδ s z ≤ 0 }
    have hS_ne : S.Nonempty := ⟨t, ht, x, hle⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S := by
      have hS_eq : S = ⋃ z ∈ (Finset.univ : Finset (Fin N → Bool)),
          { s ∈ Icc t₀ T | qδ s z ≤ 0 } := by ext s; simp [S]
      rw [hS_eq]
      exact isClosed_biUnion_finset fun z _ ↦
        ((continuous_apply z).comp_continuousOn hqδ_cont).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
    set t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    obtain ⟨ht₁, x₁, hx₁⟩ := ht₁_mem
    have hqδ_t₀ : ∀ z, qδ t₀ z = p₀δ z := fun z ↦ congrFun (hf.forwardSol_initial p₀δ) z
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁.1 fun hEq ↦ by
      have hp_pos : 0 < qδ t₀ x₁ := by rw [hqδ_t₀]; linarith [hp₀ x₁]
      linarith [hEq ▸ hp_pos]
    have hqδ_nn : ∀ s ∈ Icc t₀ t₁, ∀ z, 0 ≤ qδ s z := fun s hs z ↦ by
      rcases eq_or_lt_of_le hs.2 with hst₁ | hlt
      · subst hst₁
        have hlim := ((continuous_apply z).comp_continuousOn hqδ_cont t₁ ht₁).mono_left
          (nhdsWithin_mono _ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁.2)))
        have : (nhdsWithin t₁ (Ico t₀ t₁)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt]; exact nhdsLT_neBot t₁
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        by_contra hlt'; push Not at hlt'
        exact not_le_of_gt hw.2 (csInf_le hS_bdd ⟨⟨hw.1, hw.2.le.trans ht₁.2⟩, z, hlt'.le⟩)
      · by_contra hlt'; push Not at hlt'
        exact not_le_of_gt hlt (csInf_le hS_bdd ⟨⟨hs.1, hlt.le.trans ht₁.2⟩, z, hlt'.le⟩)
    have hge := forwardLaw_mul_exp_ge_of_nonneg ht₀ ht₁.1 ht₁.2 hu
      (hqδ_cont.mono (Icc_subset_Icc_right ht₁.2))
      (fun r hr z ↦ by rw [hqδ_t₀]; exact hsol_eval p₀δ r (Icc_subset_Icc_right ht₁.2 hr) z)
      hqδ_nn (right_mem_Icc.mpr ht₁.1) x₁
    have hp_pos : 0 < qδ t₀ x₁ := by rw [hqδ_t₀]; linarith [hp₀ x₁]
    have hle0 : qδ t₁ x₁ * Real.exp (∫ s in t₀..t₁, ∑ i : Fin N, u i s x₁ y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx₁ (Real.exp_nonneg _)
    linarith
  let q := hf.forwardSol p₀
  have hq_cont : ContinuousOn q (Icc t₀ T) := hf.continuousOn_forwardSol p₀
  have hq_sol : ∀ t ∈ Icc t₀ T, ∀ x,
      q t x = p₀ x + ∫ s in t₀..t, nPlayerForwardDrift u s y (q s) x := hsol_eval p₀
  have hq_init : q t₀ = p₀ := hf.forwardSol_initial p₀
  have hq_nn : ∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ q t x := fun t ht x ↦ by
    by_contra hlt; push Not at hlt
    let C : ℝ := Real.exp (∫ s in t₀..t, ‖nPlayerForwardOp u s y‖)
    have hC : 0 < C := Real.exp_pos _
    let δ : ℝ := (-q t x) / (2 * C)
    have hδ : 0 < δ := div_pos (neg_pos.mpr hlt) (by positivity)
    let p₀δ : (Fin N → Bool) → ℝ := fun z ↦ p₀ z + δ
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf
      (hf.continuousOn_forwardSol p₀δ) hq_cont (hf.integrableOn_comp hq_cont)
      (fun r hr ↦ by
        rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral _ r hr)
      (fun r hr ↦ by rw [hq_init]; exact hf.forwardSol_eq_add_intervalIntegral _ r hr)
      t ht
    have hp₀_diff : ‖hf.forwardSol p₀δ t₀ - q t₀‖ ≤ δ := by
      rw [hf.forwardSol_initial, hq_init, pi_norm_le_iff_of_nonneg hδ.le]
      intro z; simp [p₀δ, Real.norm_of_nonneg hδ.le]
    have hdiff_self : ∫ s in t₀..t, ‖nPlayerForwardDrift u s y (q s) -
        nPlayerForwardDrift u s y (q s)‖ = 0 := by simp
    rw [hdiff_self, add_zero] at hbound
    have hx_diff : |hf.forwardSol p₀δ t x - q t x| ≤ δ * C :=
      (norm_le_pi_norm (hf.forwardSol p₀δ t - q t) x).trans' (le_refl _) |>.trans
        (hbound.trans (mul_le_mul_of_nonneg_right hp₀_diff hC.le))
    have hδC : δ * C = (-q t x) / 2 := by dsimp [δ]; field_simp [hC.ne']
    have hpos := hpos_pert hδ t ht x
    linarith [(abs_le.mp hx_diff).2]
  refine ⟨q, hq_cont, hq_sol, hq_nn, fun t ht ↦ ?_⟩
  have hint : ∀ x, IntervalIntegrable (fun s ↦ nPlayerForwardDrift u s y (q s) x) volume t₀ t :=
    fun x ↦ intervalIntegrable_Icc ((evalState x).integrable_comp (hf.integrableOn_comp hq_cont))
      (left_mem_Icc.mpr ht₀T) ht ht.1
  have hsum0 : ∀ s, ∑ x, nPlayerForwardDrift u s y (q s) x = 0 := fun s ↦ by
    simpa [nPlayerGenerator_apply, flipDiff_apply] using
      sum_nPlayerForwardDrift_mul u s y (q s) (fun _ ↦ 1)
  rw [Finset.sum_congr rfl fun x _ ↦ hq_sol t ht x, Finset.sum_add_distrib,
    finset_sum_intervalIntegral fun x _ ↦ hint x]
  simp only [hsum0, intervalIntegral.integral_zero, add_zero]

private noncomputable def singleHJBDrift {N : ℕ} (u : Fin N → NPlayerControl N) (i : Fin N)
    (y : Fin N → Bool) (t : ℝ) (φ : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, u j t x y * flipDiff φ j x) +
    (1 / 2 : ℝ) * (negPart (flipDiff φ i x)) ^ 2

private noncomputable def singleClampedDrift {N : ℕ} (M : ℝ) (u : Fin N → NPlayerControl N)
    (i : Fin N) (y : Fin N → Bool) (t : ℝ) (φ : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, u j t x y * clampReal M (flipDiff φ j x)) +
    (1 / 2 : ℝ) * (negPart (clampReal M (flipDiff φ i x))) ^ 2

private lemma singleClampedDrift_eq_singleHJBDrift {N : ℕ} {M : ℝ} (u : Fin N → NPlayerControl N)
    (i : Fin N) (y : Fin N → Bool) (t : ℝ) {φ : (Fin N → Bool) → ℝ} (hφ : ‖φ‖ ≤ M / 2) :
    singleClampedDrift M u i y t φ = singleHJBDrift u i y t φ := by
  ext x
  have hle : ∀ k : Fin N, |flipDiff φ k x| ≤ M := fun k ↦ by
    simp only [flipDiff_apply]
    have h1 : |φ (flipState x k)| ≤ ‖φ‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm φ (flipState x k)
    have h2 : |φ x| ≤ ‖φ‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm φ x
    exact (abs_sub _ _).trans (by linarith)
  simp only [singleClampedDrift, singleHJBDrift]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [clampReal_eq_self (hle j)]
  · rw [clampReal_eq_self (hle i)]

private lemma isCaratheodoryLipschitzOn_singleClamped {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j)) (i : Fin N)
    (y : Fin N → Bool) {M : ℝ} (hM : 0 ≤ M) :
    ODE.IsCaratheodoryLipschitzOn (singleClampedDrift M u i y) 0 T
      (fun t ↦ 2 * (∑ j : Fin N, ∑ z : Fin N → Bool, |u j t z y|) + 2 * M) := by
  refine ⟨hT, ?_, Filter.Eventually.of_forall fun _ ↦ by positivity, fun φ ↦ ?_, ?_,
    Filter.Eventually.of_forall fun t φ₁ φ₂ ↦ ?_⟩
  · exact ((finset_sum_integrableOn fun j _ ↦ finset_sum_integrableOn fun z _ ↦
        (integrableOn_of_isAdmissibleNControl (hu j) z y).norm).const_mul 2).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  · rw [show (fun t ↦ singleClampedDrift M u i y t φ) =
        fun t ↦ ∑ x, (singleClampedDrift M u i y t φ x) • (Pi.single x (1 : ℝ)) by
      ext t x; simp [singleClampedDrift, Finset.sum_apply, Pi.single_apply]]
    refine Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      ((Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((isAdmissibleNControl_iff.mp (hu j)).2.1 x y).mul_const _).neg.add
        aestronglyMeasurable_const).smul_const _
  · rw [show (fun t ↦ singleClampedDrift M u i y t 0) = 0 by
      ext t x
      simp only [singleClampedDrift, Pi.zero_apply, flipDiff_apply, sub_self,
        clampReal_eq_self (by simpa using hM : |(0 : ℝ)| ≤ M), mul_zero, Finset.sum_const_zero,
        neg_zero, negPart_apply, sq, zero_add]
      norm_num]
    exact integrableOn_zero
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro x; rw [Real.norm_eq_abs, Pi.sub_apply]
    have hfd : ∀ k : Fin N,
        |flipDiff φ₁ k x - flipDiff φ₂ k x| ≤ 2 * ‖φ₁ - φ₂‖ := fun k ↦ by
      simp only [flipDiff_apply]
      have h1 : |φ₁ (flipState x k) - φ₂ (flipState x k)| ≤ ‖φ₁ - φ₂‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm (φ₁ - φ₂) (flipState x k)
      have h2 : |φ₁ x - φ₂ x| ≤ ‖φ₁ - φ₂‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm (φ₁ - φ₂) x
      rw [show (φ₁ (flipState x k) - φ₁ x) - (φ₂ (flipState x k) - φ₂ x) =
        (φ₁ (flipState x k) - φ₂ (flipState x k)) - (φ₁ x - φ₂ x) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hsum : |(∑ j ∈ Finset.univ.erase i, u j t x y * clampReal M (flipDiff φ₁ j x)) -
          (∑ j ∈ Finset.univ.erase i, u j t x y * clampReal M (flipDiff φ₂ j x))| ≤
        (2 * ∑ j : Fin N, ∑ z : Fin N → Bool, |u j t z y|) * ‖φ₁ - φ₂‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.univ.erase i,
              |u j t x y * clampReal M (flipDiff φ₁ j x) -
                u j t x y * clampReal M (flipDiff φ₂ j x)|
          ≤ ∑ j ∈ Finset.univ.erase i, |u j t x y| * (2 * ‖φ₁ - φ₂‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_clampReal_sub_le M _ _).trans (hfd j)) (abs_nonneg _)
        _ ≤ ∑ j : Fin N, (∑ z : Fin N → Bool, |u j t z y|) * (2 * ‖φ₁ - φ₂‖) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
              by positivity).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun z ↦ |u j t z y|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ _)) (by positivity)
        _ = (2 * ∑ j : Fin N, ∑ z : Fin N → Bool, |u j t z y|) * ‖φ₁ - φ₂‖ := by
            rw [← Finset.sum_mul]; ring
    have hnp_bdd : ∀ (φ : (Fin N → Bool) → ℝ),
        |negPart (clampReal M (flipDiff φ i x))| ≤ M := fun φ ↦ by
      rw [abs_of_nonneg (negPart_nonneg _)]; simp only [negPart_apply]
      exact max_le ((neg_le_abs _).trans (abs_clampReal_le hM _)) hM
    set c₁ := negPart (clampReal M (flipDiff φ₁ i x))
    set c₂ := negPart (clampReal M (flipDiff φ₂ i x))
    have hc_diff : |c₁ - c₂| ≤ 2 * ‖φ₁ - φ₂‖ :=
      (abs_negPart_sub_le _ _).trans ((abs_clampReal_sub_le M _ _).trans (hfd i))
    have hsq : |(1 / 2 : ℝ) * c₁ ^ 2 - (1 / 2 : ℝ) * c₂ ^ 2| ≤ 2 * M * ‖φ₁ - φ₂‖ := by
      calc |(1 / 2 : ℝ) * c₁ ^ 2 - (1 / 2 : ℝ) * c₂ ^ 2|
          = (1 / 2 : ℝ) * (|c₁ + c₂| * |c₁ - c₂|) := by
            rw [show (1 / 2 : ℝ) * c₁ ^ 2 - (1 / 2 : ℝ) * c₂ ^ 2 =
              (1 / 2 : ℝ) * ((c₁ + c₂) * (c₁ - c₂)) by ring,
              abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (1 / 2 : ℝ) * ((|c₁| + |c₂|) * (2 * ‖φ₁ - φ₂‖)) := by
            gcongr; exact abs_add_le c₁ c₂
        _ ≤ (1 / 2 : ℝ) * ((M + M) * (2 * ‖φ₁ - φ₂‖)) := by
            gcongr; · exact hnp_bdd φ₁
            · exact hnp_bdd φ₂
        _ = 2 * M * ‖φ₁ - φ₂‖ := by ring
    simp only [singleClampedDrift]
    rw [show ∀ a₁ a₂ b₁ b₂ : ℝ, (-a₁ + b₁) - (-a₂ + b₂) = -(a₁ - a₂) + (b₁ - b₂) from
      fun _ _ _ _ ↦ by ring]
    exact ((abs_add_le _ _).trans (by rw [abs_neg])).trans (by linarith)

private lemma singleHJBDrift_integrableOn {N : ℕ} {T a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j))
    (i : Fin N) (y : Fin N → Bool) {w : ℝ → (Fin N → Bool) → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (x : Fin N → Bool) :
    IntegrableOn (fun s ↦ singleHJBDrift u i y s (w s) x) (Icc a b) volume := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  simp only [singleHJBDrift]
  refine (finset_sum_integrableOn fun j _ ↦ ?_).neg.add ?_
  · have hfd_cont : ContinuousOn (fun s ↦ flipDiff (w s) j x) (Icc a b) := by
      simp only [flipDiff_apply]
      exact ((continuous_apply (flipState x j)).comp_continuousOn hw_cont).sub
        ((continuous_apply x).comp_continuousOn hw_cont)
    exact ((integrableOn_of_isAdmissibleNControl (hu j) x y).mono_set hsub).mul_continuousOn
      hfd_cont isCompact_Icc
  · have hsq_cont : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (negPart (flipDiff (w s) i x)) ^ 2)
        (Icc a b) := by
      simp only [negPart_apply, flipDiff_apply]
      exact continuousOn_const.mul ((continuous_max.comp_continuousOn
        ((((continuous_apply (flipState x i)).comp_continuousOn hw_cont).sub
          ((continuous_apply x).comp_continuousOn hw_cont)).neg.prodMk
          continuousOn_const)).pow 2)
    exact hsq_cont.integrableOn_Icc

private lemma single_hjb_kolmogorov_subinterval {N : ℕ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) {u u' : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j))
    (hu' : ∀ j, IsAdmissibleNControl T (u' j)) (i : Fin N) {y : Fin N → Bool}
    {p w : ℝ → (Fin N → Bool) → ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b, ∀ x, p t x = p a x + ∫ s in a..t, nPlayerForwardDrift u' s y (p s) x)
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_sol : ∀ t ∈ Icc a b, ∀ x,
      w t x = w b x - ∫ s in t..b, singleHJBDrift u i y s (w s) x) :
    (∑ x : Fin N → Bool, p b x * w b x) - (∑ x : Fin N → Bool, p a x * w a x) =
      ∫ t in a..b, ∑ x : Fin N → Bool, p t x *
        (nPlayerGenerator u' t y (w t) x + singleHJBDrift u i y t (w t) x) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hp_int : ∀ x, IntegrableOn (fun s ↦ nPlayerForwardDrift u' s y (p s) x) (Icc a b) volume :=
    fun x ↦ by
      simp only [nPlayerForwardDrift_apply]
      refine finset_sum_integrableOn fun j _ ↦ ?_
      have h1 := ((integrableOn_of_isAdmissibleNControl (hu' j) (flipState x j) y).mono_set
        hsub).mul_continuousOn ((continuous_apply (flipState x j)).comp_continuousOn hp_cont)
        isCompact_Icc
      have h2 := ((integrableOn_of_isAdmissibleNControl (hu' j) x y).mono_set
        hsub).mul_continuousOn ((continuous_apply x).comp_continuousOn hp_cont) isCompact_Icc
      exact h1.sub h2
  have hw_int : ∀ x, IntegrableOn (fun s ↦ singleHJBDrift u i y s (w s) x) (Icc a b) volume :=
    fun x ↦ singleHJBDrift_integrableOn ha hb hu i y hw_cont x
  have hterm : ∀ x, p b x * w b x - p a x * w a x =
      ∫ t in a..b, (nPlayerForwardDrift u' t y (p t) x * w t x +
        p t x * singleHJBDrift u i y t (w t) x) := fun x ↦ by
    have hpac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (hp_int x)).mpr fun t ht ↦ hp_sol t ht x
    have hwac :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hab (hw_int x)).mpr fun t ht ↦ hw_sol t ht x
    have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ p t x * w t x) a b :=
      hpac.1.mul hwac.1
    rw [← hprod_ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpac.2,
      (ae_restrict_iff' measurableSet_Icc).mp hwac.2] with t hpt hwt ht
    have htI : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)
    exact ((hpt htI).mul (hwt htI)).deriv
  rw [← Finset.sum_sub_distrib]; simp_rw [hterm]
  have hint_prod : ∀ x, IntervalIntegrable
      (fun t ↦ nPlayerForwardDrift u' t y (p t) x * w t x +
        p t x * singleHJBDrift u i y t (w t) x) volume a b := fun x ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((hp_int x).mul_continuousOn ((continuous_apply x).comp_continuousOn hw_cont)
        isCompact_Icc).add
        (((hw_int x).mul_continuousOn ((continuous_apply x).comp_continuousOn hp_cont)
          isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc))
  rw [finset_sum_intervalIntegral fun x _ ↦ hint_prod x]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Finset.sum_add_distrib, sum_nPlayerForwardDrift_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nPlayerGenerator_update_add_singleHJBDrift {N : ℕ} (u : Fin N → NPlayerControl N)
    (i : Fin N) (β : NPlayerControl N) (t : ℝ) (y : Fin N → Bool) (φ : (Fin N → Bool) → ℝ)
    (x : Fin N → Bool) :
    nPlayerGenerator (Function.update u i β) t y φ x + singleHJBDrift u i y t φ x =
      β t x y * flipDiff φ i x + (1 / 2 : ℝ) * (negPart (flipDiff φ i x)) ^ 2 := by
  simp only [nPlayerGenerator_apply, singleHJBDrift]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update u i β j t x y * flipDiff φ j x =
      ∑ j ∈ Finset.univ.erase i, u j t x y * flipDiff φ j x :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]; ring

private lemma single_hjb_bound_on_suffix {N : ℕ} (hN : 0 < N) {T ε τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτT : τ ≤ T) (hε : 0 ≤ ε) {u : Fin N → NPlayerControl N}
    (hu : ∀ j, IsAdmissibleNControl T (u j)) (i : Fin N) (y : Fin N → Bool)
    {w : ℝ → (Fin N → Bool) → ℝ} (hw_cont : ContinuousOn w (Icc τ T))
    (hw_sol : ∀ t ∈ Icc τ T, ∀ x,
      w t x = (-boolSpin (x i) * (empMean x + localField ε (y i))) -
        ∫ s in t..T, singleHJBDrift u i y s (w s) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc τ T) (x₀ : Fin N → Bool) : |w t₀ x₀| ≤ 1 + ε := by
  have hwT : ∀ x, w T x = -boolSpin (x i) * (empMean x + localField ε (y i)) := fun x ↦ by
    simpa using hw_sol T (right_mem_Icc.mpr hτT) x
  let wExt : ℝ → (Fin N → Bool) → ℝ := fun t ↦ if t ≤ τ then w τ else w t
  have hwExt_cont : ContinuousOn wExt (Icc 0 T) :=
    glue_continuousOn_Icc hτ0 hτT continuousOn_const hw_cont rfl
  have hwExt_eq : ∀ s ∈ Icc t₀ T, wExt s = w s := fun s hs ↦ by
    dsimp [wExt]; rcases eq_or_lt_of_le (ht₀.1.trans hs.1) with hEq | hLt
    · rw [← hEq]; simp
    · simp [not_le.mpr hLt]
  let β₁ : NPlayerControl N := fun t x _ ↦ negPart (flipDiff (wExt t) i x)
  have hβ₁ : IsAdmissibleNControl T β₁ := by
    rw [isAdmissibleNControl_iff]
    have hc : ∀ x y', ContinuousOn (fun t ↦ β₁ t x y') (Icc 0 T) := fun x _ ↦ by
      simp only [β₁, flipDiff_apply, negPart_apply]
      exact continuous_max.comp_continuousOn
        ((((continuous_apply (flipState x i)).comp_continuousOn hwExt_cont).sub
          ((continuous_apply x).comp_continuousOn hwExt_cont)).neg.prodMk continuousOn_const)
    exact ⟨fun _ _ _ _ ↦ negPart_nonneg _, fun x y' ↦ (hc x y').aestronglyMeasurable
      measurableSet_Icc, fun x y' ↦ ((hc x y').pow 2).integrableOn_Icc⟩
  let β₂ : NPlayerControl N := 0
  have hβ₂ : IsAdmissibleNControl T β₂ := by
    rw [isAdmissibleNControl_iff]
    exact ⟨fun _ _ _ _ ↦ le_refl 0, fun _ _ ↦ aestronglyMeasurable_const, fun _ _ ↦ by
      dsimp only [β₂]; simp⟩
  let dirac : (Fin N → Bool) → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hdirac_nn : ∀ x, 0 ≤ dirac x := fun x ↦ by dsimp [dirac]; split_ifs <;> norm_num
  have hterm_bdd : ∀ x, -(1 + ε) ≤ w T x ∧ w T x ≤ 1 + ε := fun x ↦ by
    rw [hwT x]; exact abs_le.mp (abs_terminal_payoff_le hN hε i x y)
  have hkol : ∀ (β : NPlayerControl N), IsAdmissibleNControl T β →
      ∃ q : ℝ → (Fin N → Bool) → ℝ, (∀ s ∈ Icc t₀ T, ∀ x, 0 ≤ q s x) ∧
        (∑ x, q T x * w T x) - w t₀ x₀ =
          ∫ t in t₀..T, ∑ x, q t x * (β t x y * flipDiff (w t) i x +
            (1 / 2 : ℝ) * (negPart (flipDiff (w t) i x)) ^ 2) ∧
        -(1 + ε) ≤ ∑ x, q T x * w T x ∧ ∑ x, q T x * w T x ≤ 1 + ε := by
    intro β hβ
    let u' := Function.update u i β
    have hu' : ∀ j, IsAdmissibleNControl T (u' j) := fun j ↦ by
      dsimp [u']; by_cases hji : j = i
      · subst hji; simpa using hβ
      · rw [Function.update_of_ne hji]; exact hu j
    obtain ⟨q, hq_cont, hq_sol, hq_nn, hq_sum⟩ :=
      exists_forwardLaw_from_init (hτ0.trans ht₀.1) ht₀.2 hu' y dirac hdirac_nn
    have hsub := single_hjb_kolmogorov_subinterval (hτ0.trans ht₀.1) ht₀.2 (le_refl T)
      hu hu' i hq_cont
      (fun t ht x ↦ by
        have h0 := hq_sol t₀ (left_mem_Icc.mpr ht₀.2) x
        simp only [intervalIntegral.integral_same, add_zero] at h0; rw [hq_sol t ht x, h0])
      (hw_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht x ↦ by rw [hwT x]; exact hw_sol t (Icc_subset_Icc_left ht₀.1 ht) x)
    have hq0 : ∑ x, q t₀ x * w t₀ x = w t₀ x₀ := by
      have h0 : ∀ x, q t₀ x = dirac x := fun x ↦ by
        simpa using hq_sol t₀ (left_mem_Icc.mpr ht₀.2) x
      simp [h0, dirac]
    have hs1 : ∑ x, q T x = 1 := by rw [hq_sum T (right_mem_Icc.mpr ht₀.2)]; simp [dirac]
    have hint_eq : ∫ t in t₀..T, ∑ x, q t x *
          (nPlayerGenerator u' t y (w t) x + singleHJBDrift u i y t (w t) x) =
        ∫ t in t₀..T, ∑ x, q t x *
          (β t x y * flipDiff (w t) i x + (1 / 2 : ℝ) * (negPart (flipDiff (w t) i x)) ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [nPlayerGenerator_update_add_singleHJBDrift]
    refine ⟨q, hq_nn, by rwa [← hq0, ← hint_eq], ?_, ?_⟩
    · calc -(1 + ε) = ∑ x, q T x * (-(1 + ε)) := by rw [← Finset.sum_mul, hs1, one_mul]
        _ ≤ ∑ x, q T x * w T x := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hterm_bdd x).1 (hq_nn T (right_mem_Icc.mpr ht₀.2) x)
    · calc ∑ x, q T x * w T x ≤ ∑ x, q T x * (1 + ε) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hterm_bdd x).2 (hq_nn T (right_mem_Icc.mpr ht₀.2) x)
        _ = 1 + ε := by rw [← Finset.sum_mul, hs1, one_mul]
  obtain ⟨p₁, hp₁_nn, hsub₁, hp₁T_low, _⟩ := hkol β₁ hβ₁
  have hint₁ : ∫ t in t₀..T, ∑ x, p₁ t x * (β₁ t x y * flipDiff (w t) i x +
      (1 / 2 : ℝ) * (negPart (flipDiff (w t) i x)) ^ 2) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ neg_nonneg.mpr <|
      Finset.sum_nonpos fun x _ ↦ ?_
    have hβeq : β₁ t x y = negPart (flipDiff (w t) i x) := by dsimp [β₁]; rw [hwExt_eq t ht]
    rw [hβeq, negPart_min_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (hp₁_nn t ht x)
      (by nlinarith [sq_nonneg (negPart (flipDiff (w t) i x))])
  obtain ⟨p₂, hp₂_nn, hsub₂, _, hp₂T_high⟩ := hkol β₂ hβ₂
  have hint₂ : 0 ≤ ∫ t in t₀..T, ∑ x, p₂ t x * (β₂ t x y * flipDiff (w t) i x +
      (1 / 2 : ℝ) * (negPart (flipDiff (w t) i x)) ^ 2) := by
    refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ Finset.sum_nonneg fun x _ ↦ ?_
    refine mul_nonneg (hp₂_nn t ht x) ?_
    dsimp only [β₂]; simp only [Pi.zero_apply, zero_mul, zero_add]; positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_singleHJB_sol {N : ℕ} (hN : 0 < N) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j)) (i : Fin N)
    (y : Fin N → Bool) :
    ∃ w : ℝ → (Fin N → Bool) → ℝ, ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ x,
        w t x = (-boolSpin (x i) * (empMean x + localField ε (y i))) -
          ∫ s in t..T, singleHJBDrift u i y s (w s) x) := by
  let M : ℝ := 4 * (1 + ε) + 2
  have hM : 0 ≤ M := by positivity
  have hMhalf : M / 2 = 2 * (1 + ε) + 1 := by dsimp [M]; ring
  have hf := isCaratheodoryLipschitzOn_singleClamped hT hu i y hM
  let vTi : (Fin N → Bool) → ℝ := fun x ↦ -boolSpin (x i) * (empMean x + localField ε (y i))
  have hvTi_norm : ‖vTi‖ ≤ 1 + ε := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun x ↦ Real.norm_eq_abs _ ▸ abs_terminal_payoff_le hN hε i x y
  let w := hf.backwardSol vTi
  have hw_cont : ContinuousOn w (Icc 0 T) := hf.continuousOn_backwardSol vTi
  have hw_term : w T = vTi := hf.backwardSol_terminal vTi
  have hw_eq : ∀ t ∈ Icc 0 T, ∀ x,
      w t x = vTi x - ∫ s in t..T, singleClampedDrift M u i y s (w s) x := fun t ht x ↦ by
    have h0 := congrFun (hf.backwardSol_eq_sub_intervalIntegral vTi t ht) x
    simp only [Pi.sub_apply] at h0
    have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      ((hf.integrableOn_comp hw_cont).mono_set (Icc_subset_Icc_left ht.1))
    change w t x = vTi x - evalState x (∫ s in t..T, singleClampedDrift M u i y s (w s)) at h0
    rw [h0, ← (evalState x).intervalIntegral_comp_comm hint_t]; rfl
  let S : Set ℝ := { t ∈ Icc 0 T | ∀ s ∈ Icc t T, ‖w s‖ ≤ 2 * (1 + ε) + 1 }
  have hTS : T ∈ S := ⟨right_mem_Icc.mpr hT, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hw_term]; exact hvTi_norm.trans (by linarith)⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  set τ := sInf S
  have hτ0 : 0 ≤ τ := le_csInf ⟨T, hTS⟩ fun _ hs ↦ hs.1.1
  have hτT : τ ≤ T := csInf_le hS_bdd hTS
  have hw_half : ∀ s ∈ Icc τ T, ‖w s‖ ≤ M / 2 := by
    rw [hMhalf]
    have hIoc : ∀ s ∈ Ioc τ T, ‖w s‖ ≤ 2 * (1 + ε) + 1 := fun s hs ↦ by
      obtain ⟨r, hrS, hrs⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩ hs.1
      exact hrS.2 s ⟨hrs.le, hs.2⟩
    intro s hs; rcases eq_or_lt_of_le hs.1 with rfl | hts
    · rcases eq_or_lt_of_le hτT with hτeqT | hlt'
      · rw [hτeqT, hw_term]; exact hvTi_norm.trans (by linarith)
      · have hlim : Filter.Tendsto (fun r ↦ ‖w r‖) (nhdsWithin τ (Ioc τ T)) (nhds ‖w τ‖) :=
          (hw_cont.norm τ ⟨hτ0, hτT⟩).mono_left
            (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hτ0)))
        have : (nhdsWithin τ (Ioc τ T)).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT hlt']; exact nhdsGT_neBot τ
        exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hIoc)
    · exact hIoc s ⟨hts, hs.2⟩
  have hw_suffix_sol : ∀ t ∈ Icc τ T, ∀ x,
      w t x = vTi x - ∫ s in t..T, singleHJBDrift u i y s (w s) x := fun t ht x ↦ by
    rw [hw_eq t (Icc_subset_Icc_left hτ0 ht) x]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_tau : s ∈ Icc τ T := uIcc_subset_Icc ht (right_mem_Icc.mpr hτT) hs
    rw [singleClampedDrift_eq_singleHJBDrift u i y s (hw_half s hs_tau)]
  have hw_suffix : ∀ s ∈ Icc τ T, ‖w s‖ ≤ 1 + ε := fun s hs ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun x ↦ Real.norm_eq_abs _ ▸
      single_hjb_bound_on_suffix hN hτ0 hτT hε hu i y (hw_cont.mono (Icc_subset_Icc_left hτ0))
        hw_suffix_sol hs x
  have hτ_eq_zero : τ = 0 := by
    by_contra hτ_ne
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
    have hnhds := (hw_cont.norm τ ⟨hτ0, hτT⟩)
      (Iio_mem_nhds (by linarith [hw_suffix τ (left_mem_Icc.mpr hτT)] : ‖w τ‖ < 2 * (1 + ε) + 1))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let δ' := min (τ / 2) (δ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hτ_pos) (half_pos hδ_pos)
    have hmem_S : τ - δ' ∈ S := by
      refine ⟨⟨by linarith [min_le_left (τ / 2) (δ / 2)], by linarith⟩, fun s hs ↦ ?_⟩
      by_cases hsτ : s ≤ τ
      · exact (hδ_ball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith [hs.1, min_le_right (τ / 2) (δ / 2)],
          ⟨by linarith [hs.1, min_le_left (τ / 2) (δ / 2)], hs.2⟩⟩).le
      · exact (hw_suffix s ⟨le_of_not_ge hsτ, hs.2⟩).trans (by linarith)
    linarith [csInf_le hS_bdd hmem_S]
  refine ⟨w, hw_cont, fun t ht x ↦ hw_suffix_sol t (by rwa [hτ_eq_zero]) x⟩

private lemma single_hjb_kolmogorov_from_law {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j)) (i : Fin N)
    {W : Fin N → NPlayerControl N}
    (hW_cont : ∀ x y, ContinuousOn (fun t ↦ W i t x y) (Icc 0 T))
    (hW_sol : ∀ t ∈ Icc 0 T, ∀ x y,
      W i t x y = (-boolSpin (x i) * (empMean x + localField ε (y i))) -
        ∫ s in t..T, singleHJBDrift u i y s (fun x' ↦ W i s x' y) x)
    {β : NPlayerControl N} (hβ : IsAdmissibleNControl T β) :
    nPlayerCost T ε m₀ i (Function.update u i β) -
      ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool, ∑ x : Fin N → Bool,
        initProductLaw m₀ x * W i 0 x y =
      ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
        ∫ t in (0 : ℝ)..T, ∑ x : Fin N → Bool,
          nPlayerStateLaw T m₀ (Function.update u i β) y t x *
            ((1 / 2 : ℝ) * (β t x y - nPlayerFeedbackOfValue W i t x y) ^ 2 +
              β t x y * max (flipDiff (fun x' ↦ W i t x' y) i x) 0) := by
  let uDev := Function.update u i β
  have huDev : ∀ j, IsAdmissibleNControl T (uDev j) := fun j ↦ by
    dsimp [uDev]; by_cases hji : j = i
    · subst hji; simpa using hβ
    · rw [Function.update_of_ne hji]; exact hu j
  rw [nPlayerCost_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp := isNPlayerStateLaw_iff.mp
    (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ huDev y).1)
  have h0x : ∀ x, nPlayerStateLaw T m₀ uDev y 0 x = initProductLaw m₀ x := fun x ↦ by
    simpa using hp.2 0 (left_mem_Icc.mpr hT) x
  have hW_cont_pi : ContinuousOn (fun t x ↦ W i t x y) (Icc 0 T) :=
    continuousOn_pi.mpr fun x ↦ hW_cont x y
  have hWT : ∀ x, W i T x y = -boolSpin (x i) * (empMean x + localField ε (y i)) := fun x ↦ by
    simpa using hW_sol T (right_mem_Icc.mpr hT) x y
  have hsub := single_hjb_kolmogorov_subinterval (le_refl 0) hT (le_refl T) hu huDev i hp.1
    (fun t ht x ↦ by rw [hp.2 t ht x, h0x x]) hW_cont_pi
    (fun t ht x ↦ by rw [hWT x]; exact hW_sol t ht x y)
  have hp0 : ∑ x, nPlayerStateLaw T m₀ uDev y 0 x * W i 0 x y =
      ∑ x, initProductLaw m₀ x * W i 0 x y := Finset.sum_congr rfl fun x _ ↦ by rw [h0x x]
  have hpT : ∑ x, nPlayerStateLaw T m₀ uDev y T x * W i T x y =
      -∑ x, nPlayerStateLaw T m₀ uDev y T x *
        (boolSpin (x i) * (empMean x + localField ε (y i))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hWT x]; ring
  have hint_run : IntervalIntegrable
      (fun t ↦ ∑ x, nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2))
      volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (finset_sum_integrableOn fun x _ ↦ ?_)
    have hβ2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (β t x y) ^ 2) (Icc 0 T) volume :=
      ((isAdmissibleNControl_iff.mp hβ).2.2 x y).const_mul (1 / 2 : ℝ)
    simpa [uDev] using
      (hβ2.mul_continuousOn ((continuous_apply x).comp_continuousOn hp.1) isCompact_Icc).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hint_dyn : IntervalIntegrable (fun t ↦ ∑ x, nPlayerStateLaw T m₀ uDev y t x *
      (nPlayerGenerator uDev t y (fun x' ↦ W i t x' y) x +
        singleHJBDrift u i y t (fun x' ↦ W i t x' y) x)) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (finset_sum_integrableOn fun x _ ↦ ?_)
    have hgen_int : IntegrableOn
        (fun t ↦ nPlayerGenerator uDev t y (fun x' ↦ W i t x' y) x) (Icc 0 T) volume := by
      simp only [nPlayerGenerator_apply]
      exact finset_sum_integrableOn fun j _ ↦
        (integrableOn_of_isAdmissibleNControl (huDev j) x y).mul_continuousOn
          (by simp only [flipDiff_apply]; exact (hW_cont (flipState x j) y).sub (hW_cont x y))
          isCompact_Icc
    exact ((hgen_int.add (singleHJBDrift_integrableOn (le_refl 0) (le_refl T) hu i y
      hW_cont_pi x)).mul_continuousOn ((continuous_apply x).comp_continuousOn hp.1)
      isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hcombine :
      ((∫ t in (0 : ℝ)..T, ∑ x,
          nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2)) -
        ∑ x, nPlayerStateLaw T m₀ uDev y T x *
          (boolSpin (x i) * (empMean x + localField ε (y i)))) -
      ∑ x, initProductLaw m₀ x * W i 0 x y =
      ∫ t in (0 : ℝ)..T,
        ((∑ x, nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2)) +
          ∑ x, nPlayerStateLaw T m₀ uDev y t x *
            (nPlayerGenerator uDev t y (fun x' ↦ W i t x' y) x +
              singleHJBDrift u i y t (fun x' ↦ W i t x' y) x)) := by
    rw [intervalIntegral.integral_add hint_run hint_dyn]; linarith
  rw [hcombine]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add]; congr 1
  have hself : uDev i t x y = β t x y :=
    congrFun (congrFun (congrFun (Function.update_self i β u) t) x) y
  rw [nPlayerGenerator_update_add_singleHJBDrift, hself]
  have hq := quadJumpCost_sub_opt (flipDiff (fun x' ↦ W i t x' y) i x) (β t x y)
  simp only [nPlayerFeedbackOfValue_apply]; linarith

private lemma nPlayerCost_sub_singleOpt {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j)) (i : Fin N)
    {W : Fin N → NPlayerControl N}
    (hW_cont : ∀ j x y, ContinuousOn (fun t ↦ W j t x y) (Icc 0 T))
    (hW_sol : ∀ t ∈ Icc 0 T, ∀ x y,
      W i t x y = (-boolSpin (x i) * (empMean x + localField ε (y i))) -
        ∫ s in t..T, singleHJBDrift u i y s (fun x' ↦ W i s x' y) x) :
    nPlayerCost T ε m₀ i u -
      nPlayerCost T ε m₀ i (Function.update u i (nPlayerFeedbackOfValue W i)) =
      ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
        ∫ t in (0 : ℝ)..T, ∑ x : Fin N → Bool,
          nPlayerStateLaw T m₀ u y t x *
            ((1 / 2 : ℝ) * (u i t x y - nPlayerFeedbackOfValue W i t x y) ^ 2 +
              u i t x y * max (flipDiff (fun x' ↦ W i t x' y) i x) 0) := by
  have hopt_adm := isAdmissibleNControl_nPlayerFeedbackOfValue hW_cont i
  have h1 := single_hjb_kolmogorov_from_law (m₀ := m₀) hT hu i (hW_cont i) hW_sol (hu i)
  have h2 := single_hjb_kolmogorov_from_law (m₀ := m₀) hT hu i (hW_cont i) hW_sol hopt_adm
  have hrhs0 : ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
      ∫ t in (0 : ℝ)..T, ∑ x : Fin N → Bool,
        nPlayerStateLaw T m₀ (Function.update u i (nPlayerFeedbackOfValue W i)) y t x *
          ((1 / 2 : ℝ) * (nPlayerFeedbackOfValue W i t x y -
            nPlayerFeedbackOfValue W i t x y) ^ 2 +
            nPlayerFeedbackOfValue W i t x y *
              max (flipDiff (fun x' ↦ W i t x' y) i x) 0) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ ?_)
    rw [show (fun t ↦ ∑ x : Fin N → Bool,
          nPlayerStateLaw T m₀ (Function.update u i (nPlayerFeedbackOfValue W i)) y t x *
            ((1 / 2 : ℝ) * (nPlayerFeedbackOfValue W i t x y -
              nPlayerFeedbackOfValue W i t x y) ^ 2 +
              nPlayerFeedbackOfValue W i t x y * max (flipDiff (fun x' ↦ W i t x' y) i x) 0)) =
        fun _ ↦ (0 : ℝ) by
      ext t; refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, nPlayerFeedbackOfValue_apply, negPart_apply]
      set p := flipDiff (fun x' ↦ W i t x' y) i x
      rcases le_total p 0 with hp | hp
      · rw [max_eq_right hp, mul_zero, mul_zero]
      · rw [max_eq_right (neg_nonpos.mpr hp), zero_mul, mul_zero]]
    exact intervalIntegral.integral_zero
  rw [hrhs0] at h2
  rw [Function.update_eq_self] at h1
  linarith

/-- Almost-everywhere uniqueness of Nash equilibria for the $N$-player binary strategic game
(``, ``): whenever $N > 0$, $T \ge 0$, $\epsilon \ge 0$, and
$m_0 \in (-1, 1)$, every $N$-player Nash equilibrium `u` agrees a.e. on $[0, T]$ with the
feedback control `nPlayerFeedbackOfValue v` induced by the unique $N$-player HJB solution `v`. -/
theorem isNPlayerNash_eq_ae_nPlayerFeedbackOfValue {N : ℕ} (hN : 0 < N) {T ε m₀ : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1)
    {v : Fin N → NPlayerControl N} (hv : IsNPlayerHJBSolution T ε v)
    {u : Fin N → NPlayerControl N} (hu : IsNPlayerNash T ε m₀ u)
    (i : Fin N) (x y : Fin N → Bool) :
    (fun t ↦ u i t x y) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t ↦ nPlayerFeedbackOfValue v i t x y) := by
  have hu_iff := isNPlayerNash_iff.mp hu
  have hu_adm : ∀ j, IsAdmissibleNControl T (u j) := hu_iff.1
  have hu_opt := hu_iff.2
  have hex : ∀ (j : Fin N) (y' : Fin N → Bool), ∃ w : ℝ → (Fin N → Bool) → ℝ,
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ x',
        w t x' = (-boolSpin (x' j) * (empMean x' + localField ε (y' j))) -
          ∫ s in t..T, singleHJBDrift u j y' s (w s) x') :=
    fun j y' ↦ exists_singleHJB_sol hN hT hε hu_adm j y'
  let W : Fin N → NPlayerControl N := fun j t x' y' ↦ Classical.choose (hex j y') t x'
  have hW_cont : ∀ j x' y', ContinuousOn (fun t ↦ W j t x' y') (Icc 0 T) := fun j x' y' ↦
    (continuous_apply x').comp_continuousOn (Classical.choose_spec (hex j y')).1
  have hW_sol : ∀ j, ∀ t ∈ Icc 0 T, ∀ x' y',
      W j t x' y' = (-boolSpin (x' j) * (empMean x' + localField ε (y' j))) -
        ∫ s in t..T, singleHJBDrift u j y' s (fun z ↦ W j s z y') x' :=
    fun j t ht x' y' ↦ (Classical.choose_spec (hex j y')).2 t ht x'
  have hu_eq_W : ∀ (j : Fin N) (x' y' : Fin N → Bool),
      (fun t ↦ u j t x' y') =ᵐ[volume.restrict (Icc 0 T)]
        (fun t ↦ nPlayerFeedbackOfValue W j t x' y') := by
    intro j x' y'
    let uStarj := nPlayerFeedbackOfValue W j
    have hopt_adm : IsAdmissibleNControl T uStarj :=
      isAdmissibleNControl_nPlayerFeedbackOfValue hW_cont j
    have hcost_le : nPlayerCost T ε m₀ j u ≤ nPlayerCost T ε m₀ j (Function.update u j uStarj) :=
      hu_opt j uStarj hopt_adm
    have hsub := nPlayerCost_sub_singleOpt (m₀ := m₀) hT hu_adm j hW_cont (hW_sol j)
    let g : (Fin N → Bool) → ℝ → (Fin N → Bool) → ℝ := fun y₀ t z ↦
      nPlayerStateLaw T m₀ u y₀ t z *
        ((1 / 2 : ℝ) * (u j t z y₀ - uStarj t z y₀) ^ 2 +
          u j t z y₀ * max (flipDiff (fun z' ↦ W j t z' y₀) j z) 0)
    have hg_nn : ∀ y₀, ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ g y₀ t z := fun y₀ t ht z ↦ by
      refine mul_nonneg (nPlayerStateLaw_nonneg hT (Ioo_subset_Icc_self hm₀) hu_adm y₀ ht z) ?_
      have h1 : 0 ≤ (1 / 2 : ℝ) * (u j t z y₀ - uStarj t z y₀) ^ 2 := by positivity
      have h2 := mul_nonneg ((isAdmissibleNControl_iff.mp (hu_adm j)).1 t ht z y₀)
        (le_max_right (flipDiff (fun z' ↦ W j t z' y₀) j z) 0)
      linarith
    have hsum_nonpos : ((1 / 2 : ℝ) ^ N) * ∑ y₀ : Fin N → Bool,
        ∫ t in (0 : ℝ)..T, ∑ z : Fin N → Bool, g y₀ t z ≤ 0 := by
      dsimp only [g, uStarj]; linarith
    have hsum_zero : ∑ y₀ : Fin N → Bool,
        ∫ t in (0 : ℝ)..T, ∑ z : Fin N → Bool, g y₀ t z = 0 := by
      have hle0 : ∑ y₀ : Fin N → Bool, ∫ t in (0 : ℝ)..T, ∑ z : Fin N → Bool, g y₀ t z ≤ 0 :=
        nonpos_of_mul_nonpos_right hsum_nonpos (by positivity)
      have hge0 : 0 ≤ ∑ y₀ : Fin N → Bool, ∫ t in (0 : ℝ)..T, ∑ z : Fin N → Bool, g y₀ t z :=
        Finset.sum_nonneg fun y₀ _ ↦ intervalIntegral.integral_nonneg hT fun t ht ↦
          Finset.sum_nonneg fun z _ ↦ hg_nn y₀ t ht z
      exact le_antisymm hle0 hge0
    have hy_zero : ∫ t in (0 : ℝ)..T, ∑ z : Fin N → Bool, g y' t z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y₀ _ ↦ intervalIntegral.integral_nonneg hT fun t ht ↦
        Finset.sum_nonneg fun z _ ↦ hg_nn y₀ t ht z).mp hsum_zero y' (Finset.mem_univ y')
    rw [intervalIntegral.integral_of_le hT] at hy_zero
    have hp := isNPlayerStateLaw_iff.mp
      (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ hu_adm y').1)
    have hG_int_Icc : IntegrableOn (fun t ↦ ∑ z : Fin N → Bool, g y' t z) (Icc 0 T) volume := by
      refine finset_sum_integrableOn fun z _ ↦ ?_
      have huStar_cont : ContinuousOn (fun t ↦ uStarj t z y') (Icc 0 T) := by
        simp only [uStarj, nPlayerFeedbackOfValue_apply, flipDiff_apply, negPart_apply]
        exact continuous_max.comp_continuousOn
          (((hW_cont j (flipState z j) y').sub (hW_cont j z y')).neg.prodMk continuousOn_const)
      have hmax_cont : ContinuousOn (fun t ↦ max (flipDiff (fun z' ↦ W j t z' y') j z) 0)
          (Icc 0 T) := by
        simp only [flipDiff_apply]
        exact continuous_max.comp_continuousOn
          (((hW_cont j (flipState z j) y').sub (hW_cont j z y')).prodMk continuousOn_const)
      have hquad_int : IntegrableOn (fun t ↦
          (1 / 2 : ℝ) * (u j t z y' - uStarj t z y') ^ 2 +
            u j t z y' * max (flipDiff (fun z' ↦ W j t z' y') j z) 0) (Icc 0 T) volume := by
        have h1 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (u j t z y') ^ 2 +
            (1 / 2 : ℝ) * (uStarj t z y') ^ 2) (Icc 0 T) volume :=
          (((isAdmissibleNControl_iff.mp (hu_adm j)).2.2 z y').const_mul (1 / 2 : ℝ)).add
            (continuousOn_const.mul (huStar_cont.pow 2)).integrableOn_Icc
        have h2 : IntegrableOn (fun t ↦ u j t z y' *
            (-uStarj t z y' + max (flipDiff (fun z' ↦ W j t z' y') j z) 0))
            (Icc 0 T) volume :=
          (integrableOn_of_isAdmissibleNControl (hu_adm j) z y').mul_continuousOn
            (huStar_cont.neg.add hmax_cont) isCompact_Icc
        exact (h1.add h2).congr_fun (fun t _ ↦ by dsimp only [Pi.add_apply]; ring)
          measurableSet_Icc
      exact (hquad_int.mul_continuousOn ((continuous_apply z).comp_continuousOn hp.1)
        isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
    have hG_nn_Ioc : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun t ↦ ∑ z : Fin N → Bool, g y' t z :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        Finset.sum_nonneg fun z _ ↦ hg_nn y' t (Ioc_subset_Icc_self ht) z
    have hG_ae_Ioc : (fun t ↦ ∑ z : Fin N → Bool, g y' t z) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hG_nn_Ioc
        (hG_int_Icc.mono_set Ioc_subset_Icc_self)).mp hy_zero
    have hG_ae_Icc : (fun t ↦ ∑ z : Fin N → Bool, g y' t z) =ᵐ[volume.restrict (Icc 0 T)] 0 := by
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hG_ae_Icc, ae_restrict_mem measurableSet_Icc] with t ht0 ht
    have hx_zero : g y' t x' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hg_nn y' t ht z).mp ht0 x' (Finset.mem_univ x')
    have hp_pos : 0 < nPlayerStateLaw T m₀ u y' t x' :=
      nPlayerStateLaw_pos hT hm₀ hu_adm y' ht x'
    have hfactor : (1 / 2 : ℝ) * (u j t x' y' - uStarj t x' y') ^ 2 +
        u j t x' y' * max (flipDiff (fun z' ↦ W j t z' y') j x') 0 = 0 :=
      (mul_eq_zero.mp hx_zero).resolve_left hp_pos.ne'
    have h1 : 0 ≤ (1 / 2 : ℝ) * (u j t x' y' - uStarj t x' y') ^ 2 := by positivity
    have h2 := mul_nonneg ((isAdmissibleNControl_iff.mp (hu_adm j)).1 t ht x' y')
      (le_max_right (flipDiff (fun z' ↦ W j t z' y') j x') 0)
    exact sub_eq_zero.mp
      (sq_eq_zero_iff.mp (by linarith : (u j t x' y' - uStarj t x' y') ^ 2 = 0))
  have hW_int_eq : ∀ j, ∀ t ∈ Icc 0 T, ∀ x' y',
      W j t x' y' = (-boolSpin (x' j) * (empMean x' + localField ε (y' j))) -
        ∫ s in t..T, nPlayerHJBDrift (fun k z₁ z₂ ↦ W k s z₁ z₂) j x' y' := by
    intro j t ht x' y'
    rw [hW_sol j t ht x' y']; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae_all : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        ∀ k : Fin N, u k s x' y' = nPlayerFeedbackOfValue W k s x' y' :=
      Filter.eventually_all.mpr fun k ↦ hu_eq_W k x' y'
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_all] with s hs hst
    have hs_Icc : s ∈ Icc 0 T := by
      rw [uIoc_of_le ht.2] at hst
      exact ⟨ht.1.trans hst.1.le, hst.2⟩
    have hsk := hs hs_Icc
    simp only [singleHJBDrift, nPlayerHJBDrift_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j,
          negPart (flipDiff (fun z₁ ↦ W k s z₁ y') k x') *
            flipDiff (fun z₁ ↦ W j s z₁ y') k x' =
        ∑ k ∈ Finset.univ.erase j, u k s x' y' * flipDiff (fun z ↦ W j s z y') k x' :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hsk k, nPlayerFeedbackOfValue_apply]
    have hmin := negPart_min_eq (flipDiff (fun z₁ ↦ W j s z₁ y') j x')
    rw [hrest]; linarith
  have hW_hjb : IsNPlayerHJBSolution T ε W := by
    refine isNPlayerHJBSolution_iff.mpr ⟨hW_cont, fun t ht j x' y' ↦ ?_, fun j x' y' ↦ by
      simpa using hW_int_eq j T (right_mem_Icc.mpr hT) x' y'⟩
    let G : ℝ → ℝ := fun s ↦ nPlayerHJBDrift (fun k z₁ z₂ ↦ W k (max 0 (min T s)) z₁ z₂) j x' y'
    have hW_clamp_cont : ∀ k z₁ z₂, Continuous (fun s ↦ W k (max 0 (min T s)) z₁ z₂) :=
      fun k z₁ z₂ ↦ (hW_cont k z₁ z₂).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hG_cont : Continuous G := by
      simp only [G, nPlayerHJBDrift_apply, flipDiff_apply, negPart_apply]
      refine (finset_sum_continuous fun k _ ↦ ?_).neg.sub ?_
      · exact (continuous_max.comp
          (((hW_clamp_cont k (flipState x' k) y').sub (hW_clamp_cont k x' y')).neg.prodMk
            continuous_const)).mul
          ((hW_clamp_cont j (flipState x' k) y').sub (hW_clamp_cont j x' y'))
      · exact continuous_const.mul ((continuous_max.comp
          (((hW_clamp_cont j (flipState x' j) y').sub (hW_clamp_cont j x' y')).neg.prodMk
            continuous_const)).pow 2)
    have hG_eq : ∀ s ∈ Icc 0 T, G s = nPlayerHJBDrift (fun k z₁ z₂ ↦ W k s z₁ z₂) j x' y' :=
      fun s hs ↦ by dsimp [G]; simp_rw [min_eq_right hs.2, max_eq_right hs.1]
    have hsub : HasDerivWithinAt
        (fun r ↦ (-boolSpin (x' j) * (empMean x' + localField ε (y' j))) - ∫ s in r..T, G s)
        (G t) (Icc 0 T) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_left (hG_cont.intervalIntegrable t T)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
      simpa using
        (h1.const_sub (-boolSpin (x' j) * (empMean x' + localField ε (y' j)))).hasDerivWithinAt
          (s := Icc 0 T)
    rw [hG_eq t ht] at hsub
    have hEqOn : ∀ r ∈ Icc 0 T, W j r x' y' =
        (-boolSpin (x' j) * (empMean x' + localField ε (y' j))) - ∫ s in r..T, G s :=
      fun r hr ↦ by
        rw [hW_int_eq j r hr x' y']; congr 1
        exact intervalIntegral.integral_congr fun s hs ↦
          (hG_eq s (uIcc_subset_Icc hr (right_mem_Icc.mpr hT) hs)).symm
    exact hsub.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin hEqOn) (hEqOn t ht)
  have hW_eq_v := (existsUnique_isNPlayerHJBSolution hN hT hε).2 W v hW_hjb hv
  refine (hu_eq_W i x y).trans (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)
  simp only [nPlayerFeedbackOfValue_apply, flipDiff_apply]
  rw [hW_eq_v t ht i (flipState x i) y, hW_eq_v t ht i x y]

/-- Existence and almost-everywhere uniqueness on $[0, T]$ of the $N$-player pure Markov
feedback Nash equilibrium (``, ``) for all $N > 0$, $T \ge 0$,
$\epsilon \ge 0$, and $m_0 \in (-1, 1)$. -/
theorem existsUnique_ae_isNPlayerNash {N : ℕ} (hN : 0 < N) {T ε m₀ : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ v : Fin N → NPlayerControl N,
      IsNPlayerHJBSolution T ε v ∧
      IsNPlayerNash T ε m₀ (nPlayerFeedbackOfValue v) ∧
      ∀ u, IsNPlayerNash T ε m₀ u → ∀ i x y,
        (fun t ↦ u i t x y) =ᵐ[volume.restrict (Icc 0 T)]
          (fun t ↦ nPlayerFeedbackOfValue v i t x y) := by
  obtain ⟨v, hv⟩ := (existsUnique_isNPlayerHJBSolution hN hT hε).1
  exact ⟨v, hv, isNPlayerNash_nPlayerFeedbackOfValue hT (Ioo_subset_Icc_self hm₀) hv,
    fun u hu i x y ↦ isNPlayerNash_eq_ae_nPlayerFeedbackOfValue hN hT hε hm₀ hv hu i x y⟩

end Papers.arxiv_2107_06667
