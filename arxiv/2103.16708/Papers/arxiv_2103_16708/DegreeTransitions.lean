module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.Transitions

/-!
# Vertex-Count MGF Identity, Degree Recurrence, and Excess Increments

Provides vertex-count step indicators, the exact moment-generating function product identity and
expectation for `paVertexCount`, the exact one-step degree conditional expectation recurrence, and
the tail-window degree sum and excess bounds needed for the degree lower bound and bootstrap
percolation analysis of `G_t(f)`.

## Main declarations

- `Papers.arxiv_2103_16708.paVertexStepInd`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paVertexCount_eq_one_add_sum`,
  `Papers.arxiv_2103_16708.condExp_paVertexStepInd`,
  `Papers.arxiv_2103_16708.condExp_exp_mul_paVertexStepInd`,
  `Papers.arxiv_2103_16708.integral_exp_sum_Ico_paVertexStepInd`,
  `Papers.arxiv_2103_16708.integral_paVertexCount_eq`: vertex-count indicators and MGF.
- `Papers.arxiv_2103_16708.paStepMeasure_degFin_sub_eq`,
  `Papers.arxiv_2103_16708.condExp_paDegree_indicator_sub`,
  `Papers.arxiv_2103_16708.condExp_paDegree_indicator_mul_eq`: degree recurrence.
- `Papers.arxiv_2103_16708.paDegAboveSum`, `Papers.arxiv_2103_16708.paDegAboveExcess`,
  `Papers.arxiv_2103_16708.IsValidPATraj.one_le_paDegree`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paVertexCount_sub_le_paDegOneCard_add_paDegAboveExcess`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paDegAboveExcess_step_bound`,
  `Papers.arxiv_2103_16708.condExp_paDegAboveExcess_inc_le`: tail-window degree and excess bounds.

## Source correspondence

- `bound_on_the_degree.tex:28-40` (degree increment conditional expectation, Lemma 2.1):
  `paStepMeasure_degFin_sub_eq`, `condExp_paDegree_indicator_sub`,
  `condExp_paDegree_indicator_mul_eq`.
- `bootstrap.tex:19-23` (`𝔼[V_t(f)]` asymptotic): `paVertexStepInd`,
  `integral_exp_sum_Ico_paVertexStepInd`, `integral_paVertexCount_eq`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 0. Finite-sum integration helpers -/

private lemma integrable_finset_sum_finite {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_finite {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ :=
      integrable_finset_sum_finite s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [hsum, integral_add (hg a (Finset.mem_insert_self a s)) hs_int,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma condExp_finset_sum_paLaw {ι : Type*} (f : ℝ → ℝ) (n : ℕ)
    (s : Finset ι) (g : ι → PAOmega → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) (paLaw f)) :
    (paLaw f)[fun ω ↦ ∑ i ∈ s, g i ω | paFiltration n] =ᵐ[paLaw f]
      fun ω ↦ ∑ i ∈ s, (paLaw f)[g i | paFiltration n] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (paLaw f)[(0 : PAOmega → ℝ) | paFiltration n] =ᵐ[paLaw f] 0
    rw [condExp_zero]
  | insert a s ha ih =>
    have ha_int : Integrable (g a) (paLaw f) := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) (paLaw f) :=
      integrable_finset_sum_finite s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, g i ω) =
        g a + fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω; exact Finset.sum_insert ha
    have hadd := condExp_add ha_int hs_int (paFiltration n)
    have hih := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [hsum_eq]
    filter_upwards [hadd, hih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-! ### 1. Vertex-count step indicators, exact MGF product identity, and `𝔼[V_t]` -/

/-- Indicator of a vertex-step at transition `n → n + 1`. -/
def paVertexStepInd (n : ℕ) (ω : PAOmega) : ℝ :=
  if (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 then 1 else 0

/-- Definitional unfolding of `paVertexStepInd`. -/
lemma paVertexStepInd_def (n : ℕ) (ω : PAOmega) :
    paVertexStepInd n ω =
      if (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 then 1 else 0 := by
  unfold paVertexStepInd; rfl

lemma paVertexStepInd_mem_Icc (n : ℕ) (ω : PAOmega) :
    paVertexStepInd n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [paVertexStepInd_def]
  split_ifs <;> norm_num

lemma measurable_paVertexStepInd (n : ℕ) :
    Measurable[paFiltration (n + 1)] (paVertexStepInd n) := by
  have hfn : paVertexStepInd n = fun ω ↦
      if (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 then (1 : ℝ) else 0 := by
    ext ω; exact paVertexStepInd_def n ω
  rw [hfn]
  exact (Measurable.of_discrete (f := fun p : PAState n × PAState (n + 1) ↦
    if p.2.vertexCount = p.1.vertexCount + 1 then (1 : ℝ) else 0)).comp
      ((measurable_paEval (Nat.le_succ n)).prodMk (measurable_paEval le_rfl))

lemma stronglyMeasurable_paVertexStepInd (n : ℕ) :
    StronglyMeasurable[paFiltration (n + 1)] (paVertexStepInd n) :=
  (measurable_paVertexStepInd n).stronglyMeasurable

private lemma integrable_paVertexStepInd (f : ℝ → ℝ) (n : ℕ) :
    Integrable (paVertexStepInd n) (paLaw f) := by
  refine Integrable.of_bound
    ((stronglyMeasurable_paVertexStepInd n).mono (paFiltration.le (n + 1))).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  have hmem := paVertexStepInd_mem_Icc n ω
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

lemma IsValidPATraj.paVertexCount_eq_one_add_sum {ω : PAOmega} (hω : IsValidPATraj ω)
    {t : ℕ} (ht : 1 ≤ t) :
    (paVertexCount t ω : ℝ) = 1 + ∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [hω.paVertexCount_one]
    simp
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ m =>
      have hk_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hsucc_eq : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      rw [hsucc_eq, Finset.sum_range_succ, ← add_assoc]
      rw [hk_eq] at ih
      rw [← ih]
      have hvc1 : paVertexCount (m + 1) ω = (ω m).vertexCount := by
        rw [paVertexCount_def, hk_eq]
      have hvc2 : paVertexCount (m + 1 + 1) ω = (ω (m + 1)).vertexCount := by
        rw [paVertexCount_def, hsucc_eq]
      rcases hω.paVertexCount_step hk with heq | heq
      · have hind : paVertexStepInd m ω = 0 := by
          rw [paVertexStepInd_def, ite_eq_right_iff]
          intro heq'
          rw [← hvc1, ← hvc2] at heq'
          omega
        rw [heq, hind, add_zero]
      · have hind : paVertexStepInd m ω = 1 := by
          rw [paVertexStepInd_def, ite_eq_left_iff]
          intro hne
          exfalso
          apply hne
          rw [← hvc1, ← hvc2]
          exact heq
        rw [heq, hind]
        push_cast
        ring

lemma IsValidPATraj.paVertexCount_sub_eq_sum_Ico {ω : PAOmega} (hω : IsValidPATraj ω)
    {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    (paVertexCount t ω : ℝ) - (paVertexCount m ω : ℝ) =
      ∑ n ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd n ω := by
  rw [hω.paVertexCount_eq_one_add_sum (hm.trans hmt), hω.paVertexCount_eq_one_add_sum hm]
  rw [← Nat.Ico_zero_eq_range (t - 1), ← Nat.Ico_zero_eq_range (m - 1)]
  rw [← Finset.sum_Ico_consecutive (paVertexStepInd · ω) (Nat.zero_le (m - 1))
    (Nat.sub_le_sub_right hmt 1)]
  ring

/-- Exact conditional expectation of the vertex-step indicator at step `n`. -/
theorem condExp_paVertexStepInd (f : ℝ → ℝ) (n : ℕ) :
    (paLaw f)[paVertexStepInd n | paFiltration n] =ᵐ[paLaw f] fun _ ↦ paStepProb f n := by
  let Φ : PAState n → PAState (n + 1) → ℝ := fun s s' ↦
    if s'.vertexCount = s.vertexCount + 1 then 1 else 0
  have hfn : paVertexStepInd n = fun ω ↦ Φ (ω n) (ω (n + 1)) := by
    ext ω; exact paVertexStepInd_def n ω
  rw [hfn]
  filter_upwards [condExp_paLaw_step f n Φ] with ω hω
  rw [hω, integral_paStepMeasure]
  have hv : ∑ u : Fin (n + 1),
      (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ (ω n) ((ω n).vertexStep u) = 1 := by
    have hterm : ∀ u : Fin (n + 1),
        (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ (ω n) ((ω n).vertexStep u) =
          ((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1)) := by
      intro u
      have h1 : Φ (ω n) ((ω n).vertexStep u) = 1 := by
        dsimp only [Φ]
        rw [vertexCount_vertexStep, ite_eq_left_iff]
        intro hne
        exact absurd rfl hne
      rw [h1, mul_one]
    simp_rw [hterm, ← Finset.sum_div]
    have htot : (∑ u : Fin (n + 1), ((ω n).degFin u : ℝ)) = 2 * ((n : ℝ) + 1) := by
      exact_mod_cast (ω n).sum_degFin
    rw [htot, div_self (by positivity)]
  have he : ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
      (((ω n).degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
        (((ω n).degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) *
          Φ (ω n) ((ω n).edgeStep u₁ u₂) = 0 := by
    refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
    have h0 : Φ (ω n) ((ω n).edgeStep u₁ u₂) = 0 := by
      dsimp only [Φ]
      rw [vertexCount_edgeStep, ite_eq_right_iff]
      intro heq
      exact absurd heq (Nat.ne_of_lt (Nat.lt_succ_self _))
    rw [h0, mul_zero]
  rw [hv, he]
  ring

/-- Exact conditional MGF of the vertex-step indicator at step `n`. -/
theorem condExp_exp_mul_paVertexStepInd (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    (paLaw f)[fun ω ↦ Real.exp (θ * paVertexStepInd n ω) | paFiltration n] =ᵐ[paLaw f]
      fun _ ↦ 1 - paStepProb f n + paStepProb f n * Real.exp θ := by
  let Φ : PAState n → PAState (n + 1) → ℝ := fun s s' ↦
    Real.exp (θ * (if s'.vertexCount = s.vertexCount + 1 then 1 else 0))
  have hfn : (fun ω ↦ Real.exp (θ * paVertexStepInd n ω)) = fun ω ↦ Φ (ω n) (ω (n + 1)) := by
    ext ω; rw [paVertexStepInd_def]
  rw [hfn]
  filter_upwards [condExp_paLaw_step f n Φ] with ω hω
  rw [hω, integral_paStepMeasure]
  have htot : (∑ u : Fin (n + 1), ((ω n).degFin u : ℝ)) = 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (ω n).sum_degFin
  have hsum_w : ∑ u : Fin (n + 1), ((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1)) = 1 := by
    rw [← Finset.sum_div, htot, div_self (by positivity)]
  have hv : ∑ u : Fin (n + 1),
      (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ (ω n) ((ω n).vertexStep u) =
        Real.exp θ := by
    have hterm : ∀ u : Fin (n + 1),
        (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ (ω n) ((ω n).vertexStep u) =
          (((ω n).degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Real.exp θ := by
      intro u
      have h1 : Φ (ω n) ((ω n).vertexStep u) = Real.exp θ := by
        dsimp only [Φ]
        rw [vertexCount_vertexStep]
        split_ifs with h
        · rw [mul_one]
        · exact absurd rfl h
      rw [h1]
    simp_rw [hterm, ← Finset.sum_mul, hsum_w, one_mul]
  have he : ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
      (((ω n).degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
        (((ω n).degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) *
          Φ (ω n) ((ω n).edgeStep u₁ u₂) = 1 := by
    have hterm : ∀ u₁ u₂ : Fin (n + 1),
        (((ω n).degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          (((ω n).degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) *
            Φ (ω n) ((ω n).edgeStep u₁ u₂) =
          (((ω n).degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
            (((ω n).degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) := by
      intro u₁ u₂
      have h1 : Φ (ω n) ((ω n).edgeStep u₁ u₂) = 1 := by
        dsimp only [Φ]
        rw [vertexCount_edgeStep]
        split_ifs with h
        · exact absurd h (Nat.ne_of_lt (Nat.lt_succ_self _))
        · rw [mul_zero, Real.exp_zero]
      rw [h1, mul_one]
    simp_rw [hterm, ← Finset.mul_sum, hsum_w, mul_one, hsum_w]
  rw [hv, he]
  ring

private lemma measurable_sum_Ico_paVertexStepInd (a b : ℕ) :
    Measurable[paFiltration b] (fun ω ↦ ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω) := by
  refine Finset.measurable_sum (Finset.Ico a b) fun n hn ↦ ?_
  rw [Finset.mem_Ico] at hn
  exact (measurable_paVertexStepInd n).mono (paFiltration.mono (by omega)) le_rfl

private lemma integral_exp_sum_Ico_add (f : ℝ → ℝ) (θ : ℝ) (a k : ℕ) :
    ∫ ω, Real.exp (θ * ∑ n ∈ Finset.Ico a (a + k), paVertexStepInd n ω) ∂(paLaw f) =
      ∏ n ∈ Finset.Ico a (a + k), (1 - paStepProb f n + paStepProb f n * Real.exp θ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hak : a ≤ a + k := Nat.le_add_right a k
    let g : PAOmega → ℝ := fun ω ↦
      Real.exp (θ * ∑ n ∈ Finset.Ico a (a + k), paVertexStepInd n ω)
    let h : PAOmega → ℝ := fun ω ↦ Real.exp (θ * paVertexStepInd (a + k) ω)
    have hsplit : (fun ω ↦ Real.exp (θ * ∑ n ∈ Finset.Ico a (a + (k + 1)),
        paVertexStepInd n ω)) = g * h := by
      ext ω
      rw [← add_assoc, Finset.sum_Ico_succ_top hak, mul_add, Real.exp_add]
      rfl
    have hg_meas : Measurable[paFiltration (a + k)] g :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_sum_Ico_paVertexStepInd a (a + k))))
    have hg_sm : StronglyMeasurable[paFiltration (a + k)] g := hg_meas.stronglyMeasurable
    have hh_meas : Measurable h :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_paVertexStepInd (a + k)).mono
          (paFiltration.le (a + k + 1)) le_rfl))
    have hh_bd_fn : ∀ ω : PAOmega, h ω ≤ Real.exp |θ| := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hmem := paVertexStepInd_mem_Icc (a + k) ω
      calc θ * paVertexStepInd (a + k) ω
          ≤ |θ| * paVertexStepInd (a + k) ω :=
            mul_le_mul_of_nonneg_right (le_abs_self θ) hmem.1
        _ ≤ |θ| * 1 := mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg θ)
        _ = |θ| := mul_one _
    have hg_bd_fn : ∀ ω : PAOmega, g ω ≤ Real.exp (|θ| * (k : ℝ)) := fun ω ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hS0 : 0 ≤ ∑ n ∈ Finset.Ico a (a + k), paVertexStepInd n ω :=
        Finset.sum_nonneg fun n _ ↦ (paVertexStepInd_mem_Icc n ω).1
      have hSk : ∑ n ∈ Finset.Ico a (a + k), paVertexStepInd n ω ≤ (k : ℝ) := by
        calc ∑ n ∈ Finset.Ico a (a + k), paVertexStepInd n ω
            ≤ ∑ _n ∈ Finset.Ico a (a + k), (1 : ℝ) :=
              Finset.sum_le_sum fun n _ ↦ (paVertexStepInd_mem_Icc n ω).2
          _ = (k : ℝ) := by simp [Nat.card_Ico]
      exact (mul_le_mul_of_nonneg_right (le_abs_self θ) hS0).trans
        (mul_le_mul_of_nonneg_left hSk (abs_nonneg θ))
    have hh_int : Integrable h (paLaw f) := by
      refine Integrable.of_bound hh_meas.aestronglyMeasurable (Real.exp |θ|)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hh_bd_fn ω
    have hg_int : Integrable g (paLaw f) := by
      refine Integrable.of_bound
        ((hg_sm.mono (paFiltration.le (a + k))).aestronglyMeasurable)
        (Real.exp (|θ| * (k : ℝ))) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hg_bd_fn ω
    have hgh_meas : Measurable (g * h) :=
      (hg_meas.mono (paFiltration.le (a + k)) le_rfl).mul hh_meas
    have hgh_int : Integrable (g * h) (paLaw f) := by
      refine Integrable.of_bound hgh_meas.aestronglyMeasurable
        (Real.exp (|θ| * (k : ℝ)) * Real.exp |θ|) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hg_bd_fn ω) (hh_bd_fn ω) (Real.exp_pos _).le (Real.exp_pos _).le
    have hmul := condExp_mul_of_stronglyMeasurable_left hg_sm hgh_int hh_int
    have hstep := condExp_exp_mul_paVertexStepInd f (a + k) θ
    let c : ℝ := 1 - paStepProb f (a + k) + paStepProb f (a + k) * Real.exp θ
    have hae : (paLaw f)[g * h | paFiltration (a + k)] =ᵐ[paLaw f] fun ω ↦ g ω * c := by
      filter_upwards [hmul, hstep] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    rw [hsplit, ← add_assoc, Finset.prod_Ico_succ_top hak]
    calc ∫ ω, (g * h) ω ∂(paLaw f)
        = ∫ ω, (paLaw f)[g * h | paFiltration (a + k)] ω ∂(paLaw f) :=
          (integral_condExp (paFiltration.le (a + k))).symm
      _ = ∫ ω, g ω * c ∂(paLaw f) := integral_congr_ae hae
      _ = (∫ ω, g ω ∂(paLaw f)) * c := integral_mul_const c g
      _ = (∏ n ∈ Finset.Ico a (a + k), (1 - paStepProb f n + paStepProb f n * Real.exp θ)) * c :=
          by rw [ih]

/-- Exact moment-generating function product identity for vertex-count increments. -/
theorem integral_exp_sum_Ico_paVertexStepInd (f : ℝ → ℝ) (θ : ℝ) (a b : ℕ) :
    ∫ ω, Real.exp (θ * ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω) ∂(paLaw f) =
      ∏ n ∈ Finset.Ico a b, (1 - paStepProb f n + paStepProb f n * Real.exp θ) := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    exact integral_exp_sum_Ico_add f θ a k
  · have hlt : b < a := Nat.lt_of_not_ge hab
    rw [Finset.Ico_eq_empty_of_le hlt.le]
    simp

/-- Exact expectation of `paVertexCount t` under `paLaw f` for `t ≥ 1`. -/
theorem integral_paVertexCount_eq (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) =
      1 + ∑ n ∈ Finset.range (t - 1), paStepProb f n := by
  have hae : (fun ω ↦ (paVertexCount t ω : ℝ)) =ᵐ[paLaw f]
      fun ω ↦ 1 + ∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω := by
    filter_upwards [paLaw_validTraj f] with ω hω
    exact hω.paVertexCount_eq_one_add_sum ht
  have hsum_int : Integrable (fun ω ↦ ∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω)
      (paLaw f) :=
    integrable_finset_sum_finite _ _ fun n _ ↦ integrable_paVertexStepInd f n
  have hstep : ∀ n : ℕ, ∫ ω, paVertexStepInd n ω ∂(paLaw f) = paStepProb f n := by
    intro n
    calc ∫ ω, paVertexStepInd n ω ∂(paLaw f)
        = ∫ ω, (paLaw f)[paVertexStepInd n | paFiltration n] ω ∂(paLaw f) :=
          (integral_condExp (paFiltration.le n)).symm
      _ = ∫ _ω, paStepProb f n ∂(paLaw f) := integral_congr_ae (condExp_paVertexStepInd f n)
      _ = paStepProb f n := by simp
  calc ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)
      = ∫ ω, (1 + ∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω) ∂(paLaw f) :=
        integral_congr_ae hae
    _ = (∫ _ω, (1 : ℝ) ∂(paLaw f)) +
          ∫ ω, (∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω) ∂(paLaw f) :=
        integral_add (integrable_const 1) hsum_int
    _ = 1 + ∑ n ∈ Finset.range (t - 1), ∫ ω, paVertexStepInd n ω ∂(paLaw f) := by
        rw [integral_const, probReal_univ, one_smul,
          integral_finset_sum_finite _ _ fun n _ ↦ integrable_paVertexStepInd f n]
    _ = 1 + ∑ n ∈ Finset.range (t - 1), paStepProb f n := by
        simp_rw [hstep]

/-! ### 2. Exact degree conditional expectation -/

/-- Exact one-step expected degree increment in `PAState n` under `paStepMeasure`. -/
theorem paStepMeasure_degFin_sub_eq (f : ℝ → ℝ) (n : ℕ) (s : PAState n)
    {u : Fin (n + 1)} (hu : u ≤ s.lastVert) :
    ∫ s', ((s'.degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) ∂(paStepMeasure f n s) =
      (1 / ((n : ℝ) + 1) - paStepProb f n / (2 * ((n : ℝ) + 1))) * (s.degFin u : ℝ) := by
  rw [integral_paStepMeasure]
  let w : Fin (n + 1) → ℝ := fun v ↦ (s.degFin v : ℝ) / (2 * ((n : ℝ) + 1))
  let p : ℝ := paStepProb f n
  have htot : (∑ v : Fin (n + 1), (s.degFin v : ℝ)) = 2 * ((n : ℝ) + 1) := by
    exact_mod_cast s.sum_degFin
  have hsum_w : ∑ v : Fin (n + 1), w v = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, htot, div_self (by positivity)]
  have hmin : ∀ v : Fin (n + 1),
      w v * (if min v s.lastVert = u then (1 : ℝ) else 0) = if v = u then w u else 0 := by
    intro v
    rcases le_or_gt v s.lastVert with hv | hv
    · rw [min_eq_left hv]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    · rw [min_eq_right hv.le]
      have hne : v ≠ u := fun h ↦ not_le_of_gt hv (h ▸ hu)
      have hs0 : s.degFin v = 0 := PAState.degFin_eq_zero_of_gt s hv
      dsimp only [w]
      rw [hs0]
      simp [hne]
  have hv_sum : ∑ v : Fin (n + 1),
      w v * (((s.vertexStep v).degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) = w u := by
    have hterm : ∀ v : Fin (n + 1),
        w v * (((s.vertexStep v).degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) =
          if v = u then w u else 0 := by
      intro v
      rw [degFin_vertexStep_castSucc s v hu]
      have hsub : ((s.degFin u + if min v s.lastVert = u then 1 else 0 : ℕ) : ℝ) -
          (s.degFin u : ℝ) = if min v s.lastVert = u then (1 : ℝ) else 0 := by
        split_ifs <;> push_cast <;> ring
      rw [hsub]
      exact hmin v
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have he_sum : ∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1),
      w v₁ * w v₂ * (((s.edgeStep v₁ v₂).degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) =
        2 * w u * (1 - w u) + 2 * (w u) ^ 2 := by
    have hterm : ∀ v₁ v₂ : Fin (n + 1),
        w v₁ * w v₂ * (((s.edgeStep v₁ v₂).degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) =
          (w v₁ * (if min v₁ s.lastVert = u then (1 : ℝ) else 0)) * w v₂ +
            w v₁ * (w v₂ * (if min v₂ s.lastVert = u then (1 : ℝ) else 0)) := by
      intro v₁ v₂
      rw [degFin_edgeStep_castSucc s v₁ v₂ u]
      have hsub : ((s.degFin u + (if min v₁ s.lastVert = u then 1 else 0) +
          (if min v₂ s.lastVert = u then 1 else 0) : ℕ) : ℝ) - (s.degFin u : ℝ) =
            (if min v₁ s.lastVert = u then (1 : ℝ) else 0) +
              (if min v₂ s.lastVert = u then (1 : ℝ) else 0) := by
        split_ifs <;> push_cast <;> ring
      rw [hsub]
      ring
    simp_rw [hterm, hmin, Finset.sum_add_distrib]
    have h1 : ∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1),
        (if v₁ = u then w u else 0) * w v₂ = w u := by
      simp only [← Finset.mul_sum, hsum_w, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have h2 : ∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1),
        w v₁ * (if v₂ = u then w u else 0) = w u := by
      simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hsum_w, one_mul]
    rw [h1, h2]
    ring
  calc paStepProb f n * ∑ v : Fin (n + 1),
          w v * (((s.vertexStep v).degFin u.castSucc : ℝ) - (s.degFin u : ℝ)) +
        (1 - paStepProb f n) * ∑ v₁ : Fin (n + 1), ∑ v₂ : Fin (n + 1),
          w v₁ * w v₂ * (((s.edgeStep v₁ v₂).degFin u.castSucc : ℝ) - (s.degFin u : ℝ))
      = p * w u + (1 - p) * (2 * w u * (1 - w u) + 2 * (w u) ^ 2) := by rw [hv_sum, he_sum]
    _ = (1 / ((n : ℝ) + 1) - p / (2 * ((n : ℝ) + 1))) * (s.degFin u : ℝ) := by
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [w]
        field_simp
        ring

private lemma PAState.degFin_le {n : ℕ} (s : PAState n) (v : Fin (n + 1)) :
    s.degFin v ≤ 2 * (n + 1) := by
  calc s.degFin v
      ≤ ∑ u : Fin (n + 1), s.degFin u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    _ = 2 * (n + 1) := s.sum_degFin

private lemma paDegree_le (t i : ℕ) (ω : PAOmega) : paDegree t i ω ≤ 2 * ((t - 1) + 1) := by
  rw [paDegree_def]
  split_ifs
  · exact PAState.degFin_le _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Exact one-step conditional expectation of the degree increment on an `ℱ_t`-measurable event
where vertex `i` has already arrived by time `t`. -/
theorem condExp_paDegree_indicator_sub (f : ℝ → ℝ) {t i : ℕ} (ht : 1 ≤ t) (hi : 1 ≤ i)
    {A : Set PAOmega} (hA_meas : MeasurableSet[paFiltration (t - 1)] A)
    (hA_sub : A ⊆ {ω | i ≤ paVertexCount t ω}) :
    (paLaw f)[fun ω ↦ A.indicator
      (fun ω' ↦ (paDegree (t + 1) i ω' : ℝ) - (paDegree t i ω' : ℝ)) ω |
        paFiltration (t - 1)] =ᵐ[paLaw f]
      A.indicator (fun ω ↦
        (1 / (t : ℝ) - paStepProb f (t - 1) / (2 * (t : ℝ))) * (paDegree t i ω : ℝ)) := by
  cases t with
  | zero => omega
  | succ n =>
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub] at hA_meas ⊢
    let degNext : PAState (n + 1) → ℕ := fun s' ↦
      if hlt : i - 1 < (n + 1) + 1 then
        if 1 ≤ i ∧ i ≤ s'.vertexCount then s'.degFin ⟨i - 1, hlt⟩ else 0
      else 0
    let Φ : PAOmega → PAState (n + 1) → ℝ := fun ω s' ↦
      A.indicator (fun ω' ↦ (degNext s' : ℝ) - (paDegree (n + 1) i ω' : ℝ)) ω
    have hfn : (fun ω ↦ A.indicator
        (fun ω' ↦ (paDegree (n + 1 + 1) i ω' : ℝ) - (paDegree (n + 1) i ω' : ℝ)) ω) =
          fun ω ↦ Φ ω (ω (n + 1)) := by
      ext ω
      dsimp only [Φ]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, paDegree_def]
        rfl
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have hΦ_meas : ∀ s', Measurable[paFiltration n] (fun ω ↦ Φ ω s') := fun s' ↦
      (measurable_const.sub ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
        (measurable_paDegree hsub.le))).indicator hA_meas
    have hΦ_int : ∀ s', Integrable (fun ω ↦ Φ ω s') (paLaw f) := fun s' ↦ by
      refine Integrable.of_bound
        (((hΦ_meas s').mono (paFiltration.le n) le_rfl).stronglyMeasurable.aestronglyMeasurable)
        ((degNext s' : ℝ) + 2 * ((n : ℝ) + 1)) (ae_of_all _ fun ω ↦ ?_)
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs]
      have hdeg_le : (paDegree (n + 1) i ω : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        exact_mod_cast (paDegree_le (n + 1) i ω)
      have h0 : (0 : ℝ) ≤ paDegree (n + 1) i ω := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ degNext s' := Nat.cast_nonneg _
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h0]; linarith)
    rw [hfn]
    filter_upwards [condExp_paLaw_step_hist f n Φ hΦ_meas hΦ_int] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      have hiV : i ≤ paVertexCount (n + 1) ω := hA_sub hmem
      have hiV_state : i ≤ (ω n).vertexCount := by
        rwa [paVertexCount_def, hsub] at hiV
      have hle_n : (ω n).vertexCount ≤ n + 1 := (ω n).vertexCount_le
      have hlt1 : i - 1 < n + 1 := by omega
      have hlt2 : i - 1 < (n + 1) + 1 := by omega
      let u : Fin (n + 1) := ⟨i - 1, hlt1⟩
      have hu : u ≤ (ω n).lastVert := by
        rw [PAState.vertexCount_def] at hiV_state
        change i - 1 ≤ (ω n).lastVert.1
        omega
      have hdeg_eq : paDegree (n + 1) i ω = (ω n).degFin u := by
        obtain ⟨hlt', hd⟩ := paDegree_eq_degFin ω hi hiV
        rw [hd]
        cases hsub
        rfl
      have hΦ_eq : ∫ s', Φ ω s' ∂(paStepMeasure f n (ω n)) =
          ∫ s', ((s'.degFin u.castSucc : ℝ) - ((ω n).degFin u : ℝ))
            ∂(paStepMeasure f n (ω n)) := by
        rw [integral_paStepMeasure, integral_paStepMeasure]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          dsimp only [Φ, degNext]
          rw [Set.indicator_of_mem hmem, hdeg_eq, dite_eq_left_of_eq_true (eq_true hlt2),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, by rw [vertexCount_vertexStep]; omega⟩)]
          rfl
        · congr 1
          refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
          congr 1
          dsimp only [Φ, degNext]
          rw [Set.indicator_of_mem hmem, hdeg_eq, dite_eq_left_of_eq_true (eq_true hlt2),
            ite_eq_left_of_eq_true _ _
              (eq_true ⟨hi, by rw [vertexCount_edgeStep]; exact hiV_state⟩)]
          rfl
      rw [hΦ_eq, paStepMeasure_degFin_sub_eq f n (ω n) hu, ← hdeg_eq]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem hmem]
      have hzero : ∀ s', Φ ω s' = 0 := fun s' ↦ by
        dsimp only [Φ]
        exact Set.indicator_of_notMem hmem _
      rw [integral_congr_ae (ae_of_all _ hzero), integral_zero]

/-- Exact one-step conditional expectation of `paDegree (t + 1) i` on an `ℱ_t`-measurable event
where vertex `i` has already arrived by time `t`. -/
theorem condExp_paDegree_indicator_mul_eq (f : ℝ → ℝ) {t i : ℕ} (ht : 1 ≤ t) (hi : 1 ≤ i)
    {A : Set PAOmega} (hA_meas : MeasurableSet[paFiltration (t - 1)] A)
    (hA_sub : A ⊆ {ω | i ≤ paVertexCount t ω}) :
    (paLaw f)[fun ω ↦ A.indicator (fun ω' ↦ (paDegree (t + 1) i ω' : ℝ)) ω |
        paFiltration (t - 1)] =ᵐ[paLaw f]
      A.indicator (fun ω ↦
        (1 + 1 / (t : ℝ) - paStepProb f (t - 1) / (2 * (t : ℝ))) * (paDegree t i ω : ℝ)) := by
  let g₁ : PAOmega → ℝ :=
    A.indicator (fun ω ↦ (paDegree (t + 1) i ω : ℝ) - (paDegree t i ω : ℝ))
  let g₂ : PAOmega → ℝ := A.indicator (fun ω ↦ (paDegree t i ω : ℝ))
  have hg₁_meas : Measurable[paFiltration (t + 1 - 1)] g₁ := by
    have hsub1 : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    have ht0 : t - 1 ≤ t := Nat.sub_le t 1
    have hA' : MeasurableSet[paFiltration t] A := (paFiltration.mono ht0) _ hA_meas
    rw [hsub1]
    exact (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_paDegree hsub1.le)).sub
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
          (measurable_paDegree ht0))).indicator hA'
  have hg₁_int : Integrable g₁ (paLaw f) := by
    refine Integrable.of_bound
      ((hg₁_meas.mono (paFiltration.le (t + 1 - 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (2 * ((t : ℝ) + 1) + 2 * (t : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    have h1 : (paDegree (t + 1) i ω : ℝ) ≤ 2 * ((t : ℝ) + 1) := by
      have := paDegree_le (t + 1) i ω
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have h2 : (paDegree t i ω : ℝ) ≤ 2 * (t : ℝ) := by
      have := paDegree_le t i ω
      have htle : (t - 1) + 1 ≤ t := by omega
      exact_mod_cast (this.trans (Nat.mul_le_mul_left 2 htle))
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  have hg₂_sm : StronglyMeasurable[paFiltration (t - 1)] g₂ :=
    (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_paDegree le_rfl)).indicator hA_meas).stronglyMeasurable
  have hg₂_int : Integrable g₂ (paLaw f) := by
    refine Integrable.of_bound
      ((hg₂_sm.mono (paFiltration.le (t - 1))).aestronglyMeasurable)
      (2 * (t : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have := paDegree_le t i ω
    have htle : (t - 1) + 1 ≤ t := by omega
    exact_mod_cast (this.trans (Nat.mul_le_mul_left 2 htle))
  have hdecomp : (fun ω ↦ A.indicator (fun ω' ↦ (paDegree (t + 1) i ω' : ℝ)) ω) = g₁ + g₂ := by
    ext ω
    by_cases hω : ω ∈ A
    · simp only [Pi.add_apply, g₁, g₂, Set.indicator_of_mem hω]
      ring
    · simp only [Pi.add_apply, g₁, g₂, Set.indicator_of_notMem hω, add_zero]
  have hadd := condExp_add hg₁_int hg₂_int (paFiltration (t - 1))
  have hsub_ce := condExp_paDegree_indicator_sub f ht hi hA_meas hA_sub
  have hg₂_ce : (paLaw f)[g₂ | paFiltration (t - 1)] = g₂ :=
    condExp_of_stronglyMeasurable (paFiltration.le (t - 1)) hg₂_sm hg₂_int
  rw [hdecomp]
  filter_upwards [hadd, hsub_ce] with ω h1 h2
  rw [h1, Pi.add_apply, h2, hg₂_ce]
  by_cases hω : ω ∈ A
  · simp only [g₂, Set.indicator_of_mem hω]
    ring
  · simp only [g₂, Set.indicator_of_notMem hω, add_zero]

/-! ### 3. Tail-window degree sum and excess increments -/

/-- Sum of degrees at time `t` of vertices born strictly after time `m`. -/
def paDegAboveSum (m t : ℕ) (ω : PAOmega) : ℕ :=
  ∑ i ∈ Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω), paDegree t i ω

/-- Definitional unfolding of `paDegAboveSum`. -/
lemma paDegAboveSum_def (m t : ℕ) (ω : PAOmega) :
    paDegAboveSum m t ω =
      ∑ i ∈ Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω), paDegree t i ω := by
  unfold paDegAboveSum; rfl

lemma measurable_paDegAboveSum {m t n : ℕ} (hm : m - 1 ≤ n) (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paDegAboveSum m t ω) := by
  let evalFn : PAState (m - 1) × PAState (t - 1) → ℕ := fun p ↦
    ∑ i ∈ Finset.Icc (p.1.vertexCount + 1) p.2.vertexCount,
      if hlt : i - 1 < (t - 1) + 1 then
        if 1 ≤ i ∧ i ≤ p.2.vertexCount then p.2.degFin ⟨i - 1, hlt⟩ else 0
      else 0
  have hfn : (fun ω ↦ paDegAboveSum m t ω) = fun ω ↦ evalFn (ω (m - 1), ω (t - 1)) := by
    ext ω
    rw [paDegAboveSum_def]
    refine Finset.sum_congr (by rw [paVertexCount_def, paVertexCount_def]) fun i _ ↦ ?_
    rw [paDegree_def]
  rw [hfn]
  exact (Measurable.of_discrete (f := evalFn)).comp
    ((measurable_paEval hm).prodMk (measurable_paEval ht))

lemma stronglyMeasurable_paDegAboveSum_real {m t n : ℕ} (hm : m - 1 ≤ n) (ht : t - 1 ≤ n) :
    StronglyMeasurable[paFiltration n] (fun ω ↦ (paDegAboveSum m t ω : ℝ)) :=
  ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_paDegAboveSum hm ht)).stronglyMeasurable

/-- Total excess degree `(d_t(i) - 1)` at time `t` over vertices born strictly after time `m`. -/
def paDegAboveExcess (m t : ℕ) (ω : PAOmega) : ℕ :=
  ∑ i ∈ Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω), (paDegree t i ω - 1)

/-- Definitional unfolding of `paDegAboveExcess`. -/
lemma paDegAboveExcess_def (m t : ℕ) (ω : PAOmega) :
    paDegAboveExcess m t ω =
      ∑ i ∈ Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω), (paDegree t i ω - 1) := by
  unfold paDegAboveExcess; rfl

lemma measurable_paDegAboveExcess {m t n : ℕ} (hm : m - 1 ≤ n) (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paDegAboveExcess m t ω) := by
  let evalFn : PAState (m - 1) × PAState (t - 1) → ℕ := fun p ↦
    ∑ i ∈ Finset.Icc (p.1.vertexCount + 1) p.2.vertexCount,
      ((if hlt : i - 1 < (t - 1) + 1 then
          if 1 ≤ i ∧ i ≤ p.2.vertexCount then p.2.degFin ⟨i - 1, hlt⟩ else 0
        else 0) - 1)
  have hfn : (fun ω ↦ paDegAboveExcess m t ω) = fun ω ↦ evalFn (ω (m - 1), ω (t - 1)) := by
    ext ω
    rw [paDegAboveExcess_def]
    refine Finset.sum_congr (by rw [paVertexCount_def, paVertexCount_def]) fun i _ ↦ ?_
    rw [paDegree_def]
  rw [hfn]
  exact (Measurable.of_discrete (f := evalFn)).comp
    ((measurable_paEval hm).prodMk (measurable_paEval ht))

lemma stronglyMeasurable_paDegAboveExcess_real {m t n : ℕ} (hm : m - 1 ≤ n) (ht : t - 1 ≤ n) :
    StronglyMeasurable[paFiltration n] (fun ω ↦ (paDegAboveExcess m t ω : ℝ)) :=
  ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
    (measurable_paDegAboveExcess hm ht)).stronglyMeasurable

lemma IsValidPATraj.one_le_paDegree {ω : PAOmega} (hω : IsValidPATraj ω)
    {t i : ℕ} (ht : 1 ≤ t) (hi1 : 1 ≤ i) (hiV : i ≤ paVertexCount t ω) :
    1 ≤ paDegree t i ω := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [hω.paVertexCount_one] at hiV
    have hi_eq : i = 1 := by omega
    subst hi_eq
    have hsum := sum_paDegree_eq (le_rfl) ω
    rw [hω.paVertexCount_one, Finset.Icc_self, Finset.sum_singleton] at hsum
    omega
  | succ k hk ih =>
    by_cases hik : i ≤ paVertexCount k ω
    · exact (ih hik).trans (hω.paDegree_step_le hk i)
    · have hk_pos : 1 ≤ paVertexCount k ω := paVertexCount_pos k ω
      have hi2 : 2 ≤ i := by omega
      have hk2 : 2 ≤ k + 1 := by omega
      have hbt : paBirthTime i ω = ((k + 1 : ℕ) : ℕ∞) := by
        rw [hω.paBirthTime_eq_iff hk2, Nat.add_sub_cancel]
        exact ⟨hiV, Nat.lt_of_not_ge hik⟩
      rw [hω.paDegree_at_birth hi2 hk2 hbt]

theorem IsValidPATraj.two_mul_paVertexCount_sub_le_paDegOneCard_add_paDegAboveSum
    {ω : PAOmega} (hω : IsValidPATraj ω) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    2 * (paVertexCount t ω - paVertexCount m ω) ≤
      paDegOneCard t ω + paDegAboveSum m t ω := by
  have hV_mono : paVertexCount m ω ≤ paVertexCount t ω := hω.paVertexCount_mono hm hmt
  have ht1 : 1 ≤ t := hm.trans hmt
  let S := Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω)
  have hcard : #S = paVertexCount t ω - paVertexCount m ω := by
    dsimp only [S]
    rw [Nat.card_Icc]
    omega
  have hterm : ∀ i ∈ S, 2 ≤ (if paDegree t i ω = 1 then 1 else 0) + paDegree t i ω := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : 1 ≤ paDegree t i ω :=
      hω.one_le_paDegree ht1 (by omega) hi.2
    split_ifs with hd
    · omega
    · omega
  have hsum_le : 2 * #S ≤
      ∑ i ∈ S, (if paDegree t i ω = 1 then 1 else 0) + ∑ i ∈ S, paDegree t i ω := by
    calc 2 * #S
        = ∑ _i ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ S, ((if paDegree t i ω = 1 then 1 else 0) + paDegree t i ω) :=
          Finset.sum_le_sum hterm
      _ = ∑ i ∈ S, (if paDegree t i ω = 1 then 1 else 0) + ∑ i ∈ S, paDegree t i ω :=
          Finset.sum_add_distrib
  have hdeg1_le : ∑ i ∈ S, (if paDegree t i ω = 1 then 1 else 0) ≤ paDegOneCard t ω := by
    rw [← Finset.card_filter, paDegOneCard_def, paDegOneSet_def]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  rw [← hcard]
  exact hsum_le.trans (Nat.add_le_add hdeg1_le (by rw [paDegAboveSum_def]))

theorem IsValidPATraj.paDegAboveSum_eq_sub_add_paDegAboveExcess
    {ω : PAOmega} (hω : IsValidPATraj ω) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    paDegAboveSum m t ω =
      (paVertexCount t ω - paVertexCount m ω) + paDegAboveExcess m t ω := by
  have hV_mono : paVertexCount m ω ≤ paVertexCount t ω := hω.paVertexCount_mono hm hmt
  have ht1 : 1 ≤ t := hm.trans hmt
  let S := Finset.Icc (paVertexCount m ω + 1) (paVertexCount t ω)
  have hcard : #S = paVertexCount t ω - paVertexCount m ω := by
    dsimp only [S]
    rw [Nat.card_Icc]
    omega
  rw [paDegAboveSum_def, paDegAboveExcess_def, ← hcard]
  calc ∑ i ∈ S, paDegree t i ω
      = ∑ i ∈ S, (1 + (paDegree t i ω - 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have h1 := hω.one_le_paDegree ht1 (by omega) hi.2
        omega
    _ = ∑ _i ∈ S, 1 + ∑ i ∈ S, (paDegree t i ω - 1) := Finset.sum_add_distrib
    _ = #S + ∑ i ∈ S, (paDegree t i ω - 1) := by simp

theorem IsValidPATraj.paVertexCount_sub_le_paDegOneCard_add_paDegAboveExcess
    {ω : PAOmega} (hω : IsValidPATraj ω) {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t) :
    paVertexCount t ω - paVertexCount m ω ≤ paDegOneCard t ω + paDegAboveExcess m t ω := by
  have h1 := hω.two_mul_paVertexCount_sub_le_paDegOneCard_add_paDegAboveSum hm hmt
  have h2 := hω.paDegAboveSum_eq_sub_add_paDegAboveExcess hm hmt
  omega

private lemma IsValidPATraj.paDegAboveExcess_succ_eq {ω : PAOmega} (hω : IsValidPATraj ω)
    {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    paDegAboveExcess m (s + 1) ω =
      ∑ i ∈ Finset.Icc (paVertexCount m ω + 1) (paVertexCount s ω),
        (paDegree (s + 1) i ω - 1) := by
  have hV_mono : paVertexCount m ω ≤ paVertexCount s ω := hω.paVertexCount_mono hm hms
  rw [paDegAboveExcess_def]
  rcases hω.paVertexCount_step (hm.trans hms) with hvc | hvc
  · rw [hvc]
  · rw [hvc]
    have hins : Finset.Icc (paVertexCount m ω + 1) (paVertexCount s ω + 1) =
        insert (paVertexCount s ω + 1)
          (Finset.Icc (paVertexCount m ω + 1) (paVertexCount s ω)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : paVertexCount s ω + 1 ∉
        Finset.Icc (paVertexCount m ω + 1) (paVertexCount s ω) := by
      simp [Finset.mem_Icc]
    have hV_pos : 1 ≤ paVertexCount s ω := paVertexCount_pos s ω
    have hbt : paBirthTime (paVertexCount s ω + 1) ω = ((s + 1 : ℕ) : ℕ∞) := by
      rw [hω.paBirthTime_eq_iff (by omega : 2 ≤ s + 1), Nat.add_sub_cancel, hvc]
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    have hdeg1 : paDegree (s + 1) (paVertexCount s ω + 1) ω = 1 :=
      hω.paDegree_at_birth (by omega) (by omega) hbt
    rw [hins, Finset.sum_insert hnotmem, hdeg1, Nat.sub_self, zero_add]

lemma IsValidPATraj.paDegAboveExcess_step_bound {ω : PAOmega} (hω : IsValidPATraj ω)
    {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    paDegAboveExcess m s ω ≤ paDegAboveExcess m (s + 1) ω ∧
      paDegAboveExcess m (s + 1) ω - paDegAboveExcess m s ω ≤ 2 := by
  let S := Finset.Icc (paVertexCount m ω + 1) (paVertexCount s ω)
  have hs1 : 1 ≤ s := hm.trans hms
  have hsucc := hω.paDegAboveExcess_succ_eq hm hms
  have hmono : ∀ i ∈ S, paDegree s i ω - 1 ≤ paDegree (s + 1) i ω - 1 := fun i _ ↦
    Nat.sub_le_sub_right (hω.paDegree_step_le hs1 i) 1
  have hle : paDegAboveExcess m s ω ≤ paDegAboveExcess m (s + 1) ω := by
    rw [paDegAboveExcess_def, hsucc]
    exact Finset.sum_le_sum hmono
  refine ⟨hle, ?_⟩
  have hcard_sum : #S = ∑ _i ∈ S, 1 := by simp
  have hdiff_nat : paDegAboveExcess m (s + 1) ω - paDegAboveExcess m s ω =
      ∑ i ∈ S, paDegree (s + 1) i ω - ∑ i ∈ S, paDegree s i ω := by
    have h1 : paDegAboveExcess m (s + 1) ω + #S = ∑ i ∈ S, paDegree (s + 1) i ω := by
      rw [hsucc, hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have h1s := hω.one_le_paDegree hs1 (by omega) hi.2
      have hstep := hω.paDegree_step_le hs1 i
      omega
    have h2 : paDegAboveExcess m s ω + #S = ∑ i ∈ S, paDegree s i ω := by
      rw [paDegAboveExcess_def, hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have h1s := hω.one_le_paDegree hs1 (by omega) hi.2
      omega
    omega
  rw [hdiff_nat]
  exact hω.sum_paDegree_subset_step_le hs1 S

/-- Upper bound on the conditional expected increment of `paDegAboveExcess m s`. -/
theorem condExp_paDegAboveExcess_inc_le (f : ℝ → ℝ) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    (paLaw f)[fun ω ↦
        ((paDegAboveExcess m (s + 1) ω : ℝ) - (paDegAboveExcess m s ω : ℝ)) |
        paFiltration (s - 1)] ≤ᵐ[paLaw f]
      fun ω ↦ (1 / (s : ℝ)) * (paDegAboveSum m s ω : ℝ) := by
  cases s with
  | zero => omega
  | succ n =>
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [hsub]
    let A : ℕ → Set PAOmega := fun i ↦
      {ω : PAOmega | paVertexCount m ω + 1 ≤ i ∧ i ≤ paVertexCount (n + 1) ω}
    let g : ℕ → PAOmega → ℝ := fun i ↦
      (A i).indicator (fun ω ↦ (paDegree (n + 2) i ω : ℝ) - (paDegree (n + 1) i ω : ℝ))
    have hA_meas : ∀ i : ℕ, MeasurableSet[paFiltration n] (A i) := fun i ↦ by
      have hm_le : m - 1 ≤ n := by omega
      have h1 : MeasurableSet[paFiltration n] {ω : PAOmega | paVertexCount m ω + 1 ≤ i} :=
        (measurable_paVertexCount hm_le) (MeasurableSet.of_discrete (s := {k : ℕ | k + 1 ≤ i}))
      have h2 : MeasurableSet[paFiltration n] {ω : PAOmega | i ≤ paVertexCount (n + 1) ω} :=
        (measurable_paVertexCount hsub.le) (MeasurableSet.of_discrete (s := {k : ℕ | i ≤ k}))
      exact h1.inter h2
    have hA_sub : ∀ i : ℕ, A i ⊆ {ω | i ≤ paVertexCount (n + 1) ω} := fun i _ h ↦ h.2
    have hae_eq : (fun ω ↦ ((paDegAboveExcess m (n + 1 + 1) ω : ℝ) -
        (paDegAboveExcess m (n + 1) ω : ℝ))) =ᵐ[paLaw f]
          fun ω ↦ ∑ i ∈ Finset.Icc 1 (n + 1), g i ω := by
      filter_upwards [paLaw_validTraj f] with ω hω
      have hsucc := hω.paDegAboveExcess_succ_eq hm hms
      let S := Finset.Icc (paVertexCount m ω + 1) (paVertexCount (n + 1) ω)
      have hS_sub : S ⊆ Finset.Icc 1 (n + 1) := by
        intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        have hle := paVertexCount_le_of_pos hn1 ω
        omega
      have hdiff : (paDegAboveExcess m (n + 1 + 1) ω : ℝ) -
          (paDegAboveExcess m (n + 1) ω : ℝ) =
            ∑ i ∈ S, ((paDegree (n + 2) i ω : ℝ) - (paDegree (n + 1) i ω : ℝ)) := by
        rw [hsucc, paDegAboveExcess_def]
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have h1 : 1 ≤ paDegree (n + 1) i ω := hω.one_le_paDegree hn1 (by omega) hi.2
        have hstep := hω.paDegree_step_le hn1 i
        have hc1 : ((paDegree (n + 2) i ω - 1 : ℕ) : ℝ) =
            (paDegree (n + 2) i ω : ℝ) - 1 := by
          rw [Nat.cast_sub (h1.trans hstep), Nat.cast_one]
        have hc2 : ((paDegree (n + 1) i ω - 1 : ℕ) : ℝ) =
            (paDegree (n + 1) i ω : ℝ) - 1 := by
          rw [Nat.cast_sub h1, Nat.cast_one]
        rw [hc1, hc2]
        ring
      rw [hdiff]
      have hite : ∑ i ∈ Finset.Icc 1 (n + 1), g i ω =
          ∑ i ∈ Finset.Icc 1 (n + 1),
            if i ∈ S then ((paDegree (n + 2) i ω : ℝ) - (paDegree (n + 1) i ω : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [g]
        by_cases hi : i ∈ S
        · have hmem : ω ∈ A i := Finset.mem_Icc.mp hi
          rw [Set.indicator_of_mem hmem]
          exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot).symm
        · have hnot : ω ∉ A i := fun hmem ↦ hi (Finset.mem_Icc.mpr hmem)
          rw [Set.indicator_of_notMem hnot]
          exact (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi).symm
      rw [hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
    have hg_int : ∀ i ∈ Finset.Icc 1 (n + 1), Integrable (g i) (paLaw f) := fun i _ ↦ by
      have hm_g : Measurable[paFiltration (n + 1)] (g i) := by
        have hA' : MeasurableSet[paFiltration (n + 1)] (A i) :=
          (paFiltration.mono (Nat.le_succ n)) _ (hA_meas i)
        exact (((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
          (measurable_paDegree (by omega : n + 2 - 1 ≤ n + 1))).sub
            ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
              (measurable_paDegree (Nat.sub_le (n + 1) 1)))).indicator hA'
      refine Integrable.of_bound
        ((hm_g.mono (paFiltration.le (n + 1)) le_rfl).stronglyMeasurable.aestronglyMeasurable)
        (2 * ((n : ℝ) + 2) + 2 * ((n : ℝ) + 1)) (ae_of_all _ fun ω ↦ ?_)
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs]
      have h1 : (paDegree (n + 2) i ω : ℝ) ≤ 2 * ((n : ℝ) + 2) := by
        have := paDegree_le (n + 2) i ω
        exact_mod_cast this
      have h2 : (paDegree (n + 1) i ω : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        have := paDegree_le (n + 1) i ω
        exact_mod_cast this
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
    have hcongr := condExp_congr_ae (m := paFiltration n) hae_eq
    have hsum := condExp_finset_sum_paLaw f n (Finset.Icc 1 (n + 1)) g hg_int
    have hterm : ∀ i ∈ Finset.Icc 1 (n + 1),
        (paLaw f)[g i | paFiltration n] =ᵐ[paLaw f]
          (A i).indicator (fun ω ↦
            (1 / (((n + 1 : ℕ) : ℝ)) -
              paStepProb f n / (2 * (((n + 1 : ℕ) : ℝ)))) *
              (paDegree (n + 1) i ω : ℝ)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hce := condExp_paDegree_indicator_sub f hn1 hi.1 (hA_meas i) (hA_sub i)
      rw [hsub] at hce
      exact hce
    have hall := (Filter.eventually_all_finset (Finset.Icc 1 (n + 1))).mpr hterm
    filter_upwards [hcongr, hsum, hall] with ω h1 h2 h3
    rw [h1, h2]
    let c : ℝ := 1 / (((n + 1 : ℕ) : ℝ)) - paStepProb f n / (2 * (((n + 1 : ℕ) : ℝ)))
    let S := Finset.Icc (paVertexCount m ω + 1) (paVertexCount (n + 1) ω)
    have hS_sub : S ⊆ Finset.Icc 1 (n + 1) := by
      intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      have hle := paVertexCount_le_of_pos hn1 ω
      omega
    calc ∑ i ∈ Finset.Icc 1 (n + 1), (paLaw f)[g i | paFiltration n] ω
        = ∑ i ∈ Finset.Icc 1 (n + 1),
            (A i).indicator (fun ω' ↦ c * (paDegree (n + 1) i ω' : ℝ)) ω :=
          Finset.sum_congr rfl fun i hi ↦ h3 i hi
      _ = ∑ i ∈ Finset.Icc 1 (n + 1),
            if i ∈ S then c * (paDegree (n + 1) i ω : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S
          · have hmem : ω ∈ A i := Finset.mem_Icc.mp hi
            rw [Set.indicator_of_mem hmem]
            exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot).symm
          · have hnot : ω ∉ A i := fun hmem ↦ hi (Finset.mem_Icc.mpr hmem)
            rw [Set.indicator_of_notMem hnot]
            exact (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi).symm
      _ = ∑ i ∈ S, c * (paDegree (n + 1) i ω : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
      _ = c * (paDegAboveSum m (n + 1) ω : ℝ) := by
          rw [← Finset.mul_sum, paDegAboveSum_def]
          push_cast
          rfl
      _ ≤ (1 / (((n + 1 : ℕ) : ℝ))) * (paDegAboveSum m (n + 1) ω : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hprob : 0 ≤ paStepProb f n / (2 * (((n + 1 : ℕ) : ℝ))) :=
            div_nonneg (paStepProb_nonneg f n) (by positivity)
          dsimp only [c]
          linarith

end Papers.arxiv_2103_16708
