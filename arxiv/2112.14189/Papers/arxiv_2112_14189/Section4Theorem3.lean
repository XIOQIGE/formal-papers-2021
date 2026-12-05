module

public import Papers.arxiv_2112_14189.Section4Bridge

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.NullAugmentation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4, Theorem 3: Non-Anticipative Exponential Functional Equations in Class `𝒞`

Characterization of solutions `F ∈ 𝒞` to the multiplicative semimartingale functional equation
`F(t, X) F(t, Y) = F(t, X + Y + ⟨X, Y⟩)` (`SolvesNonAnticipativeEq`) on `[0, T]`, building on
`Papers.arxiv_2112_14189.Section4Bridge`:

1. **Forward direction (`theorem_3_forward`)**: polynomial bounded-variation density in
   `{ω ∈ C([0, T], ℝ) | ω(0) = 0}`, shift normalization `ω ↦ ω - ω(0)·1`, Riesz–Markov
   representation (`signedRieszMarkovEquiv`), and `cdfIcc` kernel extraction.
2. **Converse direction (`theorem_3_converse`)**: uniform continuity in `C([0, T], ℝ)` via
   Banach–Steinhaus (`banach_steinhaus`) and the multiplicative semimartingale identity.
3. **Theorem 3 equivalence (`theorem_3`)**: full `↔` characterization via `IsKernelSolutionRep`.

## Main declarations

* `Papers.arxiv_2112_14189.theorem_3_forward`,
  `Papers.arxiv_2112_14189.theorem_3_converse`,
  `Papers.arxiv_2112_14189.theorem_3`.

## Source correspondence

* `main.tex` (Section 4, lines 688–749): Theorem 3.

## Formalization notes

* `main.tex:711–715`: since every `X ∈ 𝒮` vanishes at `0`, the Theorem 3 functional equation
  determines `h(t, ·)` only on `{ω ∈ C([0, T], ℝ) | ω(0) = 0}`; `theorem_3_forward` shifts to
  `ω ↦ h(t, ω - ω(0)·1)` before invoking Riesz–Markov (see `non_additive_classC_solution_witness`
  in `Papers.arxiv_2112_14189.Section4`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2112_14189

section Theorem3

private lemma boundedVariationOn_polynomial_Icc (p : ℝ[X]) {T : ℝ} :
    BoundedVariationOn (fun x : ℝ ↦ p.eval x) (Set.Icc 0 T) := by
  have hpow (k : ℕ) : BoundedVariationOn (fun x : ℝ ↦ p.coeff k * x ^ k) (Set.Icc 0 T) :=
    (monotoneOn_const.boundedVariationOn (C := |p.coeff k|) fun _ _ ↦ le_rfl).fun_mul
      (MonotoneOn.boundedVariationOn (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy k)
        (C := T ^ k) fun x hx ↦ by
          rw [abs_of_nonneg (pow_nonneg hx.1 k)]; exact pow_le_pow_left₀ hx.1 hx.2 k)
  have hsum : ∀ s : Finset ℕ, BoundedVariationOn (fun x : ℝ ↦ ∑ k ∈ s, p.coeff k * x ^ k)
      (Set.Icc 0 T) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        monotoneOn_const.boundedVariationOn (C := 0) (fun _ _ ↦ by simp)
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hpow a).add ih
  refine (hsum p.support).congr fun x _ ↦ ?_
  rw [Polynomial.eval_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma locallyBoundedVariationOn_polynomial_min (p : ℝ[X]) {T : ℝ} (hT : 0 ≤ T) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ p.eval (min (t : ℝ) T)) univ := fun a b _ _ ↦ by
  rw [Set.univ_inter]
  let φ : ℝ≥0 → ℝ := fun t ↦ min (t : ℝ) T
  have himg : φ '' Set.Icc a b ⊆ Set.Icc 0 T := by
    rintro _ ⟨t, _, rfl⟩; exact ⟨le_min t.coe_nonneg hT, min_le_right _ _⟩
  change eVariationOn ((fun x : ℝ ↦ p.eval x) ∘ φ) (Set.Icc a b) ≠ ⊤
  rw [eVariationOn.comp_eq_of_monotoneOn (fun x : ℝ ↦ p.eval x) φ
    (fun _ _ _ _ hxy ↦ min_le_min_right T (NNReal.coe_le_coe.mpr hxy))]
  exact (boundedVariationOn_polynomial_Icc p).mono himg

private lemma exists_polynomial_bv_vanishing_zero_near {T : ℝ} (hT : 0 ≤ T)
    (ω : C(Set.Icc (0 : ℝ) T, ℝ)) (hω0 : ω ⟨0, left_mem_Icc.mpr hT⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ≥0 → ℝ, φ 0 = 0 ∧ Continuous φ ∧ LocallyBoundedVariationOn φ univ ∧
      ‖pathToIcc T φ - ω‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 T ω (ε / 2) (half_pos hε)
  let q : ℝ[X] := p - Polynomial.C (p.eval 0)
  let φ : ℝ≥0 → ℝ := fun t ↦ q.eval (min (t : ℝ) T)
  have hφ_cont : Continuous φ := q.continuous.comp (NNReal.continuous_coe.min continuous_const)
  refine ⟨φ, by simp [φ, q, min_eq_left hT], hφ_cont,
    locallyBoundedVariationOn_polynomial_min q hT, ?_⟩
  rw [ContinuousMap.norm_lt_iff _ hε]; intro x
  rw [ContinuousMap.sub_apply, pathToIcc_of_continuous hφ_cont]
  change |q.eval (min x.1 T) - ω x| < ε
  rw [min_eq_left x.2.2, Polynomial.eval_sub, Polynomial.eval_C]
  rw [ContinuousMap.norm_lt_iff _ (half_pos hε)] at hp
  have h1 : |p.eval x.1 - ω x| < ε / 2 := by simpa [Polynomial.toContinuousMapOn] using hp x
  have h2 : |p.eval 0| < ε / 2 := by
    simpa [Polynomial.toContinuousMapOn, hω0] using hp ⟨0, left_mem_Icc.mpr hT⟩
  linarith [abs_sub (p.eval x.1 - ω x) (p.eval 0),
    show |p.eval x.1 - p.eval 0 - ω x| = |(p.eval x.1 - ω x) - p.eval 0| by ring_nf]

private lemma clean_nullAugment_local_martingale_s4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∃ M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (ℱ.nullAugment P) M₁ ∧
      (∀ ω, Continuous (fun t ↦ M₁ t ω)) ∧
      Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
        (ℱ.nullAugment P) M₁ P.completion ∧
      (∀ᵐ ω ∂P, ∀ t, M₁ t ω = M t ω) := by
  have hM' := hM.martingale_nullAugment
  let τ := hM.localSeq
  let Z (n : ℕ) :=
    stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (M s)) (τ n)
  let G : Set Ω :=
    {ω | Continuous (fun t ↦ M t ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}
  let G' : Set (NullMeasurableSpace Ω P) := G
  have hGc_ae : ∀ᵐ ω ∂P, ω ∈ G := hM_cont.and hM.isLocalizingSequence_localSeq.tendsto_top
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G' :=
    compl_compl G' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hGc_ae)).compl
  have hZ_eval (n : ℕ) (t : ℝ≥0) (x : Ω) (hn : (t : WithTop ℝ≥0) < τ n x) :
      Z n t x = M t x := by
    dsimp only [Z]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn : x ∈ {y | (⊥ : WithTop ℝ≥0) < τ n y})]
  let M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G'.indicator (fun ω' ↦ M t ω') ω
  have hM₁_lim (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      M₁ t ω = limUnder atTop (fun n ↦ G'.indicator (fun ω' ↦ Z n t ω') ω) := by
    by_cases hω : ω ∈ G'
    · dsimp only [M₁]; rw [indicator_of_mem hω]
      refine ((tendsto_const_nhds (x := M t (ω : Ω))).congr' ?_).limUnder_eq.symm
      filter_upwards [hω.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
      rw [indicator_of_mem hω]; exact (hZ_eval n t (ω : Ω) hn).symm
    · dsimp only [M₁]; rw [indicator_of_notMem hω]; simp_rw [indicator_of_notMem hω]
      exact tendsto_const_nhds.limUnder_eq.symm
  have hM₁_sa : StronglyAdapted (ℱ.nullAugment P) M₁ := fun t ↦ by
    rw [funext (hM₁_lim t)]
    have hsm_lim : ∀ {m : MeasurableSpace (NullMeasurableSpace Ω P)}
        {g : ℕ → NullMeasurableSpace Ω P → ℝ},
        (∀ n, StronglyMeasurable[m] (g n)) →
          StronglyMeasurable[m] (fun a ↦ limUnder atTop (fun n ↦ g n a)) :=
      fun hg ↦ StronglyMeasurable.limUnder hg
    exact hsm_lim fun n ↦
      (((hM.stoppedProcess_localSeq n).stronglyAdapted t).mono
        (ℱ.le_nullAugment P t)).indicator (hG_meas t)
  have hM₁_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ M₁ t ω) := by
    by_cases hω : ω ∈ G'
    · exact hω.1.congr fun t ↦ (indicator_of_mem hω _).symm
    · exact continuous_const.congr fun t ↦ (indicator_of_notMem hω _).symm
  have hM₁_prog := (hM₁_sa.isStronglyPredictable_of_continuous hM₁_cont).isStronglyProgressive
  have hindist' : (fun t (ω : NullMeasurableSpace Ω P) ↦ M t ω) ≡ᵐ[P.completion] M₁ :=
    hGc_ae.mono fun ω hω t ↦ (indicator_of_mem hω _).symm
  exact ⟨M₁, hM₁_sa, hM₁_cont, hM₁_prog.locally_martingale_of_indist hM' hindist',
    hGc_ae.mono fun ω hω t ↦ indicator_of_mem hω _⟩

private lemma locallyBoundedVariationOn_of_monotone_s4 {f : ℝ≥0 → ℝ} (hf : Monotone f) :
    LocallyBoundedVariationOn f univ := fun a b _ _ ↦ by
  rw [Set.univ_inter]
  exact (hf.monotoneOn _).boundedVariationOn (C := max |f a| |f b|) fun _ hx ↦ abs_le.mpr
    ⟨by linarith [hf hx.1, neg_abs_le (f a), le_max_left |f a| |f b|],
     by linarith [hf hx.2, le_abs_self (f b), le_max_right |f a| |f b|]⟩

private lemma isContinuousSemimartingaleDecomp_add_covar_quadVar_indist {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X)
    (hY : IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y)
    (hC : IsLocalCovariation ℱ P M_X M_Y C)
    (hXY : IsContinuousSemimartingaleDecomp ℱ P (fun s ω ↦ X s ω + Y s ω + C s ω)
      M_XY A_XY Q_XY) :
    Q_XY ≡ᵐ[P] fun t ω ↦ Q_X t ω + 2 * C t ω + Q_Y t ω := by
  have hfin_comp : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  obtain ⟨MX', hMX'_sa, hMX'_cont, hMX'_loc, hMX'_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hX.locally_martingale hX.ae_continuous_martingale
  obtain ⟨MY', hMY'_sa, hMY'_cont, hMY'_loc, hMY'_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hY.locally_martingale hY.ae_continuous_martingale
  obtain ⟨MXY', hMXY'_sa, hMXY'_cont, hMXY'_loc, hMXY'_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hXY.locally_martingale hXY.ae_continuous_martingale
  have hD_loc : Locally (fun Z ↦ Martingale Z (ℱ.nullAugment P) P.completion)
      (ℱ.nullAugment P) (fun t ω ↦ MX' t ω + MY' t ω - MXY' t ω) P.completion :=
    @locally_martingale_sub_of_continuous (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
      (fun t ↦ (hMX'_sa t).add (hMY'_sa t)) hMXY'_sa (fun ω ↦ (hMX'_cont ω).add (hMY'_cont ω))
      hMXY'_cont (@locally_martingale_add_of_continuous (NullMeasurableSpace Ω P)
        (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
        hMX'_sa hMY'_sa hMX'_cont hMY'_cont hMX'_loc hMY'_loc) hMXY'_loc
  have hD0 : (fun t (ω : NullMeasurableSpace Ω P) ↦ MX' t ω + MY' t ω - MXY' t ω) 0 =ᵐ[P.completion]
      0 := by
    change ∀ᵐ ω ∂P, MX' 0 ω + MY' 0 ω - MXY' 0 ω = 0
    filter_upwards [hMX'_ae, hMY'_ae, hMXY'_ae, hX.martingale_zero_ae_eq, hY.martingale_zero_ae_eq,
      hXY.martingale_zero_ae_eq] with ω hx hy hxy h0x h0y h0xy
    have h0x' : M_X 0 ω = 0 := h0x; have h0y' : M_Y 0 ω = 0 := h0y
    have h0xy' : M_XY 0 ω = 0 := h0xy
    rw [hx 0, hy 0, hxy 0, h0x', h0y', h0xy']; ring
  have hD_path : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous (fun t ↦ MX' t ω + MY' t ω - MXY' t ω) ∧
        LocallyBoundedVariationOn (fun t ↦ MX' t ω + MY' t ω - MXY' t ω) univ := by
    change ∀ᵐ ω ∂P, Continuous (fun t ↦ MX' t ω + MY' t ω - MXY' t ω) ∧
      LocallyBoundedVariationOn (fun t ↦ MX' t ω + MY' t ω - MXY' t ω) univ
    filter_upwards [hMX'_ae, hMY'_ae, hMXY'_ae, hX.indist_add, hY.indist_add, hXY.indist_add,
      hX.ae_continuous_and_bv, hY.ae_continuous_and_bv, hC.ae_continuous_and_bv,
      hXY.ae_continuous_and_bv] with ω hmx hmy hmxy hax hay haxy ⟨_, hbx⟩ ⟨_, hby⟩
      ⟨_, hbc⟩ ⟨_, hbxy⟩
    refine ⟨((hMX'_cont ω).add (hMY'_cont ω)).sub (hMXY'_cont ω), fun a b ha hb ↦ ?_⟩
    exact ((hbxy a b ha hb).sub (((hbx a b ha hb).add (hby a b ha hb)).add (hbc a b ha hb))).congr
      fun t _ ↦ by
        have h1 : X t ω = M_X t ω + A_X t ω := hax t
        have h2 : Y t ω = M_Y t ω + A_Y t ω := hay t
        have h3 : X t ω + Y t ω + C t ω = M_XY t ω + A_XY t ω := haxy t
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [hmx t, hmy t, hmxy t]; linarith
  have hM_eq : M_XY ≡ᵐ[P] fun t ω ↦ M_X t ω + M_Y t ω := by
    have hD_zero : ∀ᵐ ω ∂P, ∀ t, MX' t ω + MY' t ω - MXY' t ω = 0 :=
      @indist_zero_of_locally_martingale_of_locallyBoundedVariationOn (NullMeasurableSpace Ω P)
        (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ hD_loc
        hD0 hD_path
    filter_upwards [hMX'_ae, hMY'_ae, hMXY'_ae, hD_zero] with ω hmx hmy hmxy hd t
    have hd' := hd t; rw [hmx t, hmy t, hmxy t] at hd'; linarith
  obtain ⟨UX, hUX_sa, hUX_cont, hUX_loc, hUX_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hX.isLocalPredictableQuadVar.locally_martingale_sq_sub
      (by filter_upwards [hX.ae_continuous_martingale, hX.isLocalPredictableQuadVar.ae_continuous]
          with ω hm hq; exact (hm.pow 2).sub hq)
  obtain ⟨UY, hUY_sa, hUY_cont, hUY_loc, hUY_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hY.isLocalPredictableQuadVar.locally_martingale_sq_sub
      (by filter_upwards [hY.ae_continuous_martingale, hY.isLocalPredictableQuadVar.ae_continuous]
          with ω hm hq; exact (hm.pow 2).sub hq)
  obtain ⟨UC, hUC_sa, hUC_cont, hUC_loc, hUC_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hC.locally_martingale_mul_sub
      (by filter_upwards [hX.ae_continuous_martingale, hY.ae_continuous_martingale,
            hC.ae_continuous] with ω h1 h2 hc; exact (h1.mul h2).sub hc)
  obtain ⟨UXY, hUXY_sa, hUXY_cont, hUXY_loc, hUXY_ae⟩ :=
    clean_nullAugment_local_martingale_s4 hXY.isLocalPredictableQuadVar.locally_martingale_sq_sub
      (by filter_upwards [hXY.ae_continuous_martingale, hXY.isLocalPredictableQuadVar.ae_continuous]
          with ω hm hq; exact (hm.pow 2).sub hq)
  let V : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    fun t ω ↦ UXY t ω - (UX t ω + (2 * UC t ω + UY t ω))
  have h2UC_sa : StronglyAdapted (ℱ.nullAugment P) (fun t ω ↦ 2 * UC t ω) :=
    fun t ↦ (hUC_sa t).const_mul 2
  have h2UC_cont : ∀ ω, Continuous (fun t ↦ 2 * UC t ω) := fun ω ↦ continuous_const.mul (hUC_cont ω)
  have hV_loc : Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
      (ℱ.nullAugment P) V P.completion :=
    @locally_martingale_sub_of_continuous (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
      hUXY_sa (fun t ↦ (hUX_sa t).add ((h2UC_sa t).add (hUY_sa t)))
      hUXY_cont (fun ω ↦ (hUX_cont ω).add ((h2UC_cont ω).add (hUY_cont ω))) hUXY_loc
      (@locally_martingale_add_of_continuous (NullMeasurableSpace Ω P)
        (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
        hUX_sa (fun t ↦ (h2UC_sa t).add (hUY_sa t)) hUX_cont
        (fun ω ↦ (h2UC_cont ω).add (hUY_cont ω))
        hUX_loc (@locally_martingale_add_of_continuous (NullMeasurableSpace Ω P)
          (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
          h2UC_sa hUY_sa h2UC_cont hUY_cont (locally_martingale_const_mul 2 hUC_loc) hUY_loc))
  have hV_eq : ∀ᵐ ω ∂P, ∀ t, V t ω = (Q_X t ω + 2 * C t ω + Q_Y t ω) - Q_XY t ω := by
    filter_upwards [hUX_ae, hUY_ae, hUC_ae, hUXY_ae, hM_eq] with ω hx hy hc hxy hm t
    dsimp only [V]; rw [hx t, hy t, hc t, hxy t, hm t]; ring
  have hV0 : V 0 =ᵐ[P.completion] 0 := by
    change ∀ᵐ ω ∂P, V 0 ω = 0
    filter_upwards [hV_eq, hX.isLocalPredictableQuadVar.zero_ae_eq,
      hY.isLocalPredictableQuadVar.zero_ae_eq, hC.zero_ae_eq,
      hXY.isLocalPredictableQuadVar.zero_ae_eq] with ω hv hqx hqy hc0 hqxy
    have hqx' : Q_X 0 ω = 0 := hqx; have hqy' : Q_Y 0 ω = 0 := hqy
    have hc0' : C 0 ω = 0 := hc0; have hqxy' : Q_XY 0 ω = 0 := hqxy
    rw [hv 0, hqx', hqy', hc0', hqxy']; ring
  have hV_path : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous (fun t ↦ V t ω) ∧ LocallyBoundedVariationOn (fun t ↦ V t ω) univ := by
    change ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) ∧ LocallyBoundedVariationOn (fun t ↦ V t ω) univ
    filter_upwards [hV_eq, hX.isLocalPredictableQuadVar.ae_continuous_and_monotone,
      hY.isLocalPredictableQuadVar.ae_continuous_and_monotone, hC.ae_continuous_and_bv,
      hXY.isLocalPredictableQuadVar.ae_continuous_and_monotone]
      with ω hv ⟨_, hmx⟩ ⟨_, hmy⟩ ⟨_, hbc⟩ ⟨_, hmxy⟩
    refine ⟨(hUXY_cont ω).sub ((hUX_cont ω).add ((h2UC_cont ω).add (hUY_cont ω))),
      fun a b ha hb ↦ ?_⟩
    have hbc2 : BoundedVariationOn (fun t ↦ 2 * C t ω) (Set.univ ∩ Set.Icc a b) :=
      (monotoneOn_const.boundedVariationOn (C := 2) fun _ _ ↦ by norm_num).fun_mul
        (hbc a b ha hb)
    exact (((locallyBoundedVariationOn_of_monotone_s4 hmx a b ha hb).add hbc2 |>.add
      (locallyBoundedVariationOn_of_monotone_s4 hmy a b ha hb)).sub
      (locallyBoundedVariationOn_of_monotone_s4 hmxy a b ha hb)).congr fun s _ ↦ (hv s).symm
  have hV_zero_P : ∀ᵐ ω ∂P, ∀ t, V t ω = 0 :=
    @indist_zero_of_locally_martingale_of_locallyBoundedVariationOn (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) V hV_loc
      hV0 hV_path
  filter_upwards [hV_eq, hV_zero_P] with ω hv h0 t; linarith [hv t, h0 t]

/-- Forward implication: every solution `F ∈ 𝒞` of `SolvesNonAnticipativeEq` admits a kernel
representation `IsKernelSolutionRep ℱ P T hT F 𝒦`. -/
theorem theorem_3_forward {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ} (hC : IsInClassC ℱ P T F)
    (hSol : SolvesNonAnticipativeEq ℱ P T F) :
    ∃ 𝒦 : ℝ → ℝ → ℝ, IsKernelSolutionRep ℱ P T hT F 𝒦 := by
  classical
  obtain ⟨h, hh, hF_eq⟩ := hC
  have hadd_det : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ⦃φ ψ : ℝ≥0 → ℝ⦄,
      φ 0 = 0 → Continuous φ → LocallyBoundedVariationOn φ univ →
      ψ 0 = 0 → Continuous ψ → LocallyBoundedVariationOn ψ univ →
      h t (pathToIcc T φ) + h t (pathToIcc T ψ) = h t (pathToIcc T (φ + ψ)) := by
    intro t ht φ ψ hφ0 hφc hφbv hψ0 hψc hψbv
    let X : ℝ≥0 → Ω → ℝ := fun s _ ↦ φ s
    let Y : ℝ≥0 → Ω → ℝ := fun s _ ↦ ψ s
    let Z : ℝ≥0 → Ω → ℝ := fun s _ ↦ φ s + ψ s
    have hX := isContinuousSemimartingaleDecomp_det_bv ℱ P hφ0 hφc hφbv
    have hY := isContinuousSemimartingaleDecomp_det_bv ℱ P hψ0 hψc hψbv
    have hZ := isContinuousSemimartingaleDecomp_det_bv ℱ P (by simp [hφ0, hψ0]) (hφc.add hψc)
      (fun a b ha hb ↦ by
        simpa only [Set.univ_inter] using (hφbv a b ha hb).add (hψbv a b ha hb))
    have hXY : IsContinuousSemimartingaleDecomp ℱ P
        (fun s ω ↦ X s ω + Y s ω + (0 : ℝ≥0 → Ω → ℝ) s ω) 0 Z 0 := by
      have hXZ : (fun s ω ↦ X s ω + Y s ω + (0 : ℝ≥0 → Ω → ℝ) s ω) = Z := by
        ext s ω; simp [X, Y, Z]
      rw [hXZ]; simpa only [Pi.add_apply] using hZ
    have hexp : ∀ᵐ ω ∂P, Real.exp (h t (pathToIcc T φ) + h t (pathToIcc T ψ)) =
        Real.exp (h t (pathToIcc T (φ + ψ))) := by
      filter_upwards [hSol hX hY (IsLocalCovariation.zero_left ℱ P 0) hXY t ht, hF_eq hX t ht,
        hF_eq hY t ht, hF_eq hZ t ht] with ω hω hx hy hz
      simp only [evalNonAnticipativeExp_apply, Pi.zero_apply, mul_zero, sub_zero] at hx hy hz
      have hxyz : (fun s ω ↦ X s ω + Y s ω + (0 : ℝ≥0 → Ω → ℝ) s ω) = Z := by
        ext s ω; simp [X, Y, Z]
      rw [hxyz] at hω
      have hx' : F t X ω = Real.exp (h t (pathToIcc T φ)) := hx
      have hy' : F t Y ω = Real.exp (h t (pathToIcc T ψ)) := hy
      have hz' : F t Z ω = Real.exp (h t (pathToIcc T (φ + ψ))) := hz
      rw [Real.exp_add, ← hx', ← hy', hω, hz']
    exact Real.exp_injective hexp.exists.choose_spec
  have hadd_C0 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω₁ ω₂ : C(Set.Icc (0 : ℝ) T, ℝ),
      ω₁ ⟨0, left_mem_Icc.mpr hT⟩ = 0 → ω₂ ⟨0, left_mem_Icc.mpr hT⟩ = 0 →
      h t (ω₁ + ω₂) = h t ω₁ + h t ω₂ := by
    intro t ht ω₁ ω₂ h10 h20
    have hcont : Continuous (h t) := hh.continuous_eval_left ht
    choose φ hφ0 hφc hφbv hφ_dist using fun n : ℕ ↦
      exists_polynomial_bv_vanishing_zero_near hT ω₁ h10
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    choose ψ hψ0 hψc hψbv hψ_dist using fun n : ℕ ↦
      exists_polynomial_bv_vanishing_zero_near hT ω₂ h20
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    have hlim₁ : Tendsto (fun n ↦ pathToIcc T (φ n)) atTop (𝓝 ω₁) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hφ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hlim₂ : Tendsto (fun n ↦ pathToIcc T (ψ n)) atTop (𝓝 ω₂) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hψ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hlhs : Tendsto (fun n ↦ h t (pathToIcc T (φ n + ψ n))) atTop (𝓝 (h t (ω₁ + ω₂))) :=
      ((hcont.tendsto _).comp (hlim₁.add hlim₂)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [pathToIcc_add_of_continuous (hφc n) (hψc n)]
    exact tendsto_nhds_unique (hlhs.congr fun n ↦ (hadd_det t ht (hφ0 n) (hφc n) (hφbv n)
      (hψ0 n) (hψc n) (hψbv n)).symm)
      (((hcont.tendsto _).comp hlim₁).add ((hcont.tendsto _).comp hlim₂))
  let htilde (t : ℝ) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) : ℝ :=
    h t (ω - ContinuousMap.const (Set.Icc (0 : ℝ) T) (ω ⟨0, left_mem_Icc.mpr hT⟩))
  have htilde_add (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (ω₁ ω₂ : C(Set.Icc (0 : ℝ) T, ℝ)) :
      htilde t (ω₁ + ω₂) = htilde t ω₁ + htilde t ω₂ := by
    dsimp only [htilde]
    rw [show (ω₁ + ω₂) - ContinuousMap.const _ ((ω₁ + ω₂) ⟨0, left_mem_Icc.mpr hT⟩) =
        (ω₁ - ContinuousMap.const _ (ω₁ ⟨0, left_mem_Icc.mpr hT⟩)) +
          (ω₂ - ContinuousMap.const _ (ω₂ ⟨0, left_mem_Icc.mpr hT⟩)) by ext s; dsimp; ring]
    exact hadd_C0 t ht _ _ (sub_self _) (sub_self _)
  have htilde_cont_joint :
      Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, ℝ) ↦ htilde p.1.1 p.2) :=
    hh.1.comp (continuous_fst.prodMk (continuous_snd.sub
      (ContinuousMap.continuous_const'.comp ((continuous_eval_const
        (⟨0, left_mem_Icc.mpr hT⟩ : Set.Icc (0 : ℝ) T)).comp continuous_snd))))
  let Λ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : StrongDual ℝ C(Set.Icc (0 : ℝ) T, ℝ) :=
    AddMonoidHom.toRealLinearMap
      { toFun := htilde t
        map_zero' := by have h0 := htilde_add t ht 0 0; rw [add_zero] at h0; linarith
        map_add' := htilde_add t ht }
      (htilde_cont_joint.comp (continuous_const.prodMk continuous_id :
        Continuous fun ω : C(Set.Icc (0 : ℝ) T, ℝ) ↦ ((⟨t, ht⟩ : Set.Icc (0 : ℝ) T), ω)))
  have hΛ_zero (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : htilde t 0 = 0 := by
    have h0 := htilde_add t ht 0 0; rw [add_zero] at h0; linarith
  have hΛ_one (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : Λ t ht 1 = 0 := by
    change htilde t 1 = 0; dsimp only [htilde]
    rw [show (1 : C(Set.Icc (0 : ℝ) T, ℝ)) -
        ContinuousMap.const _ ((1 : C(Set.Icc (0 : ℝ) T, ℝ)) ⟨0, left_mem_Icc.mpr hT⟩) = 0 by
      ext s; simp]
    simpa [htilde] using hΛ_zero t ht
  have hΛ_supp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (φ : C(Set.Icc (0 : ℝ) T, ℝ))
      (hφ : ∀ x : Set.Icc (0 : ℝ) T, x.1 ≤ t → φ x = 0) : Λ t ht φ = 0 := by
    change htilde t φ = 0; dsimp only [htilde]
    rw [hφ ⟨0, left_mem_Icc.mpr hT⟩ ht.1,
      show ContinuousMap.const (Set.Icc (0 : ℝ) T) (0 : ℝ) = 0 from rfl, sub_zero,
      hh.2 t ht φ 0 hφ]
    simpa [htilde] using hΛ_zero t ht
  let 𝒦 : ℝ → ℝ → ℝ := fun t s ↦
    if ht : t ∈ Set.Icc (0 : ℝ) T then
      -RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv (Λ t ht)) s
    else 0
  have hbv_neg {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 T)) :
      BoundedVariationOn (-f) (Set.Icc 0 T) :=
    ((monotoneOn_const (c := (0 : ℝ))).boundedVariationOn (C := 0)
      fun _ _ ↦ by norm_num).sub hf |>.congr fun _ _ ↦ by simp
  have hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T) := fun t ht ↦
    (hbv_neg (RadonSignedMeasure.boundedVariationOn_cdfIcc T
      (signedRieszMarkovEquiv (Λ t ht)) (Set.Icc 0 T))).congr fun s _ ↦ by
        dsimp only [𝒦]; rw [dite_eq_left ht]; rfl
  have hK_cad : ∀ t ∈ Set.Icc (0 : ℝ) T, IsCadlag (𝒦 t) := fun t ht ↦ by
    let G := RadonSignedMeasure.cdfIcc T (signedRieszMarkovEquiv (Λ t ht))
    rw [show 𝒦 t = -G from funext fun s ↦ by dsimp only [𝒦]; rw [dite_eq_left ht]; rfl]
    exact ⟨fun x ↦ ((RadonSignedMeasure.continuousWithinAt_cdfIcc T _ x).neg).mono
        Ioi_subset_Ici_self,
      fun x ↦ ⟨-(G.leftLim x),
        ((RadonSignedMeasure.boundedVariationOn_cdfIcc_univ T _).tendsto_leftLim x).neg⟩⟩
  have hK_pair (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
      stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) ω = -htilde t ω := by
    let μ := signedRieszMarkovEquiv (Λ t ht)
    let G := RadonSignedMeasure.cdfIcc T μ
    have hG_bv : BoundedVariationOn G (Set.Icc 0 T) :=
      RadonSignedMeasure.boundedVariationOn_cdfIcc T μ (Set.Icc 0 T)
    have hK_eq : 𝒦 t = -G := funext fun s ↦ by dsimp only [𝒦]; rw [dite_eq_left ht]; rfl
    have hbv_eq : stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) ω =
        stieltjesPairingIcc T hT (-G) (hbv_neg hG_bv) ω := by
      rw [stieltjesPairingIcc_def, stieltjesPairingIcc_def]
      congr 1
      · rw [hK_eq]
      · rw [(hK_bv t ht).vectorMeasureIcc_congr (hbv_neg hG_bv) hT fun s _ ↦ by rw [hK_eq]]
    rw [hbv_eq, stieltjesPairingIcc_neg_left hT (fun s _ ↦
        (RadonSignedMeasure.continuousWithinAt_cdfIcc T μ s).mono Icc_subset_Ici_self)
      hG_bv (hbv_neg hG_bv) ω]
    congr 1
    rw [stieltjesPairingIcc_def]
    exact (signedRieszMarkovEquiv_apply_eq_cdfIcc_zero_add_setIntegral_extend hT (Λ t ht) hG_bv
      ω).symm
  refine ⟨𝒦, ⟨fun t ht s hts ↦ by
    dsimp only [𝒦]; rw [dite_eq_left ht,
      RadonSignedMeasure.cdfIcc_eq_zero_of_support_Icc_of_apply_one (Λ t ht) (hΛ_supp t ht)
        (hΛ_one t ht) hts, neg_zero],
    hK_cad, hK_bv, fun ω ↦ by
      rw [show (fun t : Set.Icc (0 : ℝ) T ↦ stieltjesPairingIcc T hT (𝒦 t.1) (hK_bv t.1 t.2) ω) =
        fun t : Set.Icc (0 : ℝ) T ↦ -htilde t.1 ω from funext fun t ↦ hK_pair t.1 t.2 ω]
      exact (htilde_cont_joint.comp (continuous_id.prodMk continuous_const)).neg⟩,
    fun hK_bv' X M A Q hX t ht ↦ ?_⟩
  filter_upwards [hF_eq hX t ht, hX.zero_ae_eq, hX.isLocalPredictableQuadVar.zero_ae_eq,
    hX.ae_continuous_process, hX.isLocalPredictableQuadVar.ae_continuous]
    with ω hω hx0 hq0 hxc hqc
  have hx0' : X 0 ω = 0 := hx0; have hq0' : Q 0 ω = 0 := hq0
  have hcont_sub : Continuous (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) :=
    hxc.sub (continuous_const.mul hqc)
  have hp0 : pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
    rw [pathToIcc_of_continuous hcont_sub]
    change X 0 ω - (1 / 2 : ℝ) * Q 0 ω = 0; rw [hx0', hq0']; ring
  have hpair := hK_pair t ht (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))
  rw [hω, evalNonAnticipativeExp_apply,
    show stieltjesPairingIcc T hT (𝒦 t) (hK_bv' t ht)
        (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)) = -htilde t _ from hpair,
    neg_neg]
  dsimp only [htilde]
  rw [hp0, show ContinuousMap.const (Set.Icc (0 : ℝ) T) (0 : ℝ) = 0 from rfl, sub_zero]

/-- Converse implication: every kernel `𝒦` satisfying `IsKernelSolutionCondition` defines a
functional in `𝒞` solving `SolvesNonAnticipativeEq`, via Banach–Steinhaus joint continuity. -/
theorem theorem_3_converse {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T) {𝒦 : ℝ → ℝ → ℝ}
    (hK : IsKernelSolutionCondition T hT 𝒦) :
    let hK_bv := hK.2.2.choose
    let F := kernelFunctional ℱ P T hT 𝒦 hK_bv
    IsInClassC ℱ P T F ∧ SolvesNonAnticipativeEq ℱ P T F ∧ IsKernelSolutionRep ℱ P T hT F 𝒦 := by
  classical
  obtain ⟨hK_zero, hK_cad, hK_bv_ex⟩ := hK
  let hK_bv := hK_bv_ex.choose
  have hK_cont := hK_bv_ex.choose_spec
  let F := kernelFunctional ℱ P T hT 𝒦 hK_bv
  let h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ := fun t ω ↦
    if ht : t ∈ Set.Icc (0 : ℝ) T then -stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) ω else 0
  have h_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
      h t ω = -stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) ω := by
    dsimp only [h]; exact dite_eq_left ht
  have hh_nonant : IsNonAnticipativeIcc T h := fun t ht ω ω' heq ↦ by
    rw [h_eq t ht ω, h_eq t ht ω']
    congr 1
    exact stieltjesPairingIcc_nonanticipative ht (hK_bv t ht)
      (fun s _ ↦ (continuousWithinAt_Ioi_iff_Ici.mp ((hK_cad t ht).isRightContinuous s)).mono
        Icc_subset_Ici_self)
      (fun s hs ↦ by rw [hK_zero t ht s hs.1, hK_zero t ht t le_rfl]) heq
  have hh_joint :
      Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, ℝ) ↦ h p.1.1 p.2) := by
    let Λ : Set.Icc (0 : ℝ) T → StrongDual ℝ C(Set.Icc (0 : ℝ) T, ℝ) := fun t ↦
      -stieltjesPairingIccCLM T hT (𝒦 t.1) (hK_bv t.1 t.2)
    have hΛ_apply (t : Set.Icc (0 : ℝ) T) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) : Λ t ω = h t.1 ω := by
      change -(stieltjesPairingIccCLM T hT (𝒦 t.1) (hK_bv t.1 t.2) ω) = _
      rw [stieltjesPairingIccCLM_apply, h_eq t.1 t.2 ω]
    obtain ⟨M, hM⟩ := banach_steinhaus (g := Λ) fun ω ↦ by
      obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_norm.comp (hK_cont ω).neg)).bddAbove
      exact ⟨C, fun t ↦ hC ⟨t, mem_univ t, rfl⟩⟩
    rw [continuous_iff_continuousAt]; intro ⟨t₀, ω₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
    have hM0 : 0 ≤ M := (norm_nonneg (Λ ⟨0, left_mem_Icc.mpr hT⟩)).trans
      (hM ⟨0, left_mem_Icc.mpr hT⟩)
    let δ₁ : ℝ := ε / (2 * (M + 1))
    obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ := Metric.continuousAt_iff.mp
      ((hK_cont ω₀).neg.continuousAt) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min (by positivity) hδ₂, fun ⟨t, ω⟩ hp ↦ ?_⟩
    rw [← hΛ_apply t ω, ← hΛ_apply t₀ ω₀, Real.dist_eq]
    have hdω : ‖ω - ω₀‖ < δ₁ := by
      rw [← dist_eq_norm]; exact (lt_of_le_of_lt (le_max_right _ _) hp).trans_le (min_le_left _ _)
    calc |Λ t ω - Λ t₀ ω₀|
        = |Λ t (ω - ω₀) + (Λ t ω₀ - Λ t₀ ω₀)| := by rw [map_sub]; ring_nf
      _ ≤ |Λ t (ω - ω₀)| + |Λ t ω₀ - Λ t₀ ω₀| := abs_add_le _ _
      _ ≤ ‖Λ t‖ * ‖ω - ω₀‖ + dist (Λ t ω₀) (Λ t₀ ω₀) := by
          rw [← Real.norm_eq_abs, ← Real.dist_eq]
          exact add_le_add ((Λ t).le_opNorm _) le_rfl
      _ < (M + 1) * δ₁ + ε / 2 := add_lt_add (by
          rcases eq_or_lt_of_le (norm_nonneg (ω - ω₀)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)).trans_lt
              (mul_lt_mul' (by linarith) hdω (norm_nonneg _) (by positivity)))
          (hδ₂_bound ((lt_of_le_of_lt (le_max_left _ _) hp).trans_le (min_le_right _ _)))
      _ = ε := by dsimp only [δ₁]; field_simp; ring
  have hF_eval : ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
      ∀ t ∈ Set.Icc (0 : ℝ) T, F t X =ᵐ[P] evalNonAnticipativeExp T h X Q t := by
    intro X M A Q hX t ht
    filter_upwards [kernelFunctional_ae_eq_of_decomp hT hK_bv hX ht] with ω hω
    dsimp only [F]; rw [hω, evalNonAnticipativeExp_apply, h_eq t ht]
  have hSol : SolvesNonAnticipativeEq ℱ P T F := by
    intro X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY hX hY hC hXY t ht
    filter_upwards [hF_eval hX t ht, hF_eval hY t ht, hF_eval hXY t ht,
      isContinuousSemimartingaleDecomp_add_covar_quadVar_indist hX hY hC hXY,
      hX.ae_continuous_process, hY.ae_continuous_process, hC.ae_continuous,
      hX.isLocalPredictableQuadVar.ae_continuous, hY.isLocalPredictableQuadVar.ae_continuous,
      hXY.isLocalPredictableQuadVar.ae_continuous]
      with ω hfx hfy hfxy hq hcx hcy hcc hcqx hcqy hcqxy
    rw [hfx, hfy, hfxy, evalNonAnticipativeExp_apply, evalNonAnticipativeExp_apply,
      evalNonAnticipativeExp_apply, ← Real.exp_add, h_eq t ht, h_eq t ht, h_eq t ht, ← neg_add,
      ← stieltjesPairingIcc_add hT (hK_bv t ht)]
    refine congrArg (fun x ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) x)) ?_
    have h1 : Continuous (fun s ↦ X s ω - (1 / 2 : ℝ) * Q_X s ω) :=
      hcx.sub (continuous_const.mul hcqx)
    have h2 : Continuous (fun s ↦ Y s ω - (1 / 2 : ℝ) * Q_Y s ω) :=
      hcy.sub (continuous_const.mul hcqy)
    rw [← pathToIcc_add_of_continuous h1 h2]
    exact pathToIcc_congr_on (h1.add h2) (((hcx.add hcy).add hcc).sub (continuous_const.mul hcqxy))
      fun s ↦ by
        change (X ⟨s.1, s.2.1⟩ ω - (1 / 2 : ℝ) * Q_X ⟨s.1, s.2.1⟩ ω) +
            (Y ⟨s.1, s.2.1⟩ ω - (1 / 2 : ℝ) * Q_Y ⟨s.1, s.2.1⟩ ω) =
          X ⟨s.1, s.2.1⟩ ω + Y ⟨s.1, s.2.1⟩ ω + C ⟨s.1, s.2.1⟩ ω -
            (1 / 2 : ℝ) * Q_XY ⟨s.1, s.2.1⟩ ω
        rw [hq ⟨s.1, s.2.1⟩]; ring
  exact ⟨⟨h, ⟨hh_joint, hh_nonant⟩, hF_eval⟩, hSol,
    ⟨⟨hK_zero, hK_cad, hK_bv_ex⟩, fun _ _ _ _ _ hX t ht ↦ (hF_eval hX t ht).mono fun ω hω ↦ by
      dsimp only [F] at hω ⊢; rw [hω, evalNonAnticipativeExp_apply, h_eq t ht]⟩⟩

/-- **Theorem 3**: `F ∈ 𝒞` solves `SolvesNonAnticipativeEq` on `[0, T]` if and only if it admits
a deterministic kernel representation `IsKernelSolutionRep ℱ P T hT F 𝒦`. -/
theorem theorem_3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ} :
    (IsInClassC ℱ P T F ∧ SolvesNonAnticipativeEq ℱ P T F) ↔
      ∃ 𝒦 : ℝ → ℝ → ℝ, IsKernelSolutionRep ℱ P T hT F 𝒦 := by
  refine ⟨fun ⟨hC, hSol⟩ ↦ theorem_3_forward hT hC hSol, ?_⟩
  rintro ⟨𝒦, hK, hrep⟩
  obtain ⟨hC, hSol, _⟩ := theorem_3_converse (ℱ := ℱ) (P := P) hT hK
  let hK_bv := hK.2.2.choose
  have hagree : ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
      ∀ t ∈ Set.Icc (0 : ℝ) T, F t X =ᵐ[P] kernelFunctional ℱ P T hT 𝒦 hK_bv t X :=
    fun _ _ _ _ hX t ht ↦ (hrep hK_bv hX t ht).trans
      (kernelFunctional_ae_eq_of_decomp hT hK_bv hX ht).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh, hF0⟩ := hC
    exact ⟨h, hh, fun _ _ _ _ hX t ht ↦ (hagree hX t ht).trans (hF0 hX t ht)⟩
  · intro X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY hX hY hC_cov hXY t ht
    filter_upwards [hagree hX t ht, hagree hY t ht, hagree hXY t ht,
      hSol hX hY hC_cov hXY t ht] with ω hx hy hxy hsol
    rw [hx, hy, hxy, hsol]

end Theorem3

end Papers.arxiv_2112_14189
