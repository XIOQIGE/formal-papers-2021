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

public import Papers.arxiv_2103_16708.Model

/-!
# Markov Transition Identities, Trajectory Invariants, and Deterministic Bootstrap Cascade

Provides exact degree-update formulas for vertex-steps and edge-steps, one-step conditional
expectation formulas (both Markov and history-dependent) for `paLaw`, almost-sure trajectory
invariants (monotonicity, total degree `2t`, birth times), filtration measurability, and the
deterministic 3-round infection cascade lemma for bootstrap percolation.

## Main declarations

- `Papers.arxiv_2103_16708.degFin_vertexStep_castSucc`,
  `Papers.arxiv_2103_16708.degFin_vertexStep_last`,
  `Papers.arxiv_2103_16708.degFin_edgeStep_castSucc`: exact degree transitions.
- `Papers.arxiv_2103_16708.integral_paStepMeasure`,
  `Papers.arxiv_2103_16708.condExp_paLaw_step`,
  `Papers.arxiv_2103_16708.condExp_paLaw_step_hist`,
  `Papers.arxiv_2103_16708.paLaw_init`: Markov and history-dependent transition expectations.
- `Papers.arxiv_2103_16708.subset_bpIter_three_of_star`,
  `Papers.arxiv_2103_16708.bpOutbreakTime_le_three_of_star`: deterministic 3-round outbreak
  cascade through `(v*, H, S)`.
- `Papers.arxiv_2103_16708.IsValidPATraj`, `Papers.arxiv_2103_16708.paLaw_validTraj`,
  `Papers.arxiv_2103_16708.sum_paDegree_eq`,
  `Papers.arxiv_2103_16708.IsValidPATraj.paDegree_at_birth`: valid-trajectory invariants.
- `Papers.arxiv_2103_16708.measurable_paEval`,
  `Papers.arxiv_2103_16708.measurable_paVertexCount`,
  `Papers.arxiv_2103_16708.measurable_paDegree`,
  `Papers.arxiv_2103_16708.measurableSet_paBirthTime_eq`: `paFiltration` measurability.

## Source correspondence

- `bound_on_the_degree.tex:28-40` (degree increment conditional expectation):
  `degFin_vertexStep_castSucc`, `degFin_edgeStep_castSucc`, `integral_paStepMeasure`,
  `condExp_paLaw_step`.
- `bootstrap.tex:66-72, 319`: `subset_bpIter_three_of_star`, `bpOutbreakTime_le_three_of_star`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Degree and vertex-count updates under vertex-steps and edge-steps -/

private lemma lastVert_succ_ne_castSucc {n : ℕ} (s : PAState n) {v : Fin (n + 1)}
    (hv : v ≤ s.lastVert) : s.lastVert.succ ≠ v.castSucc := by
  intro h
  have hval : (s.lastVert.succ : ℕ) = (v.castSucc : ℕ) := congrArg Fin.val h
  have hv_le : (v : ℕ) ≤ (s.lastVert : ℕ) := hv
  have h1 : (s.lastVert.succ : ℕ) = (s.lastVert : ℕ) + 1 := Fin.val_succ s.lastVert
  have h2 : (v.castSucc : ℕ) = (v : ℕ) := Fin.val_castSucc v
  omega

private lemma sum_fin_next {n : ℕ} (g : Fin (n + 1 + 1) → ℕ) :
    ∑ e : Fin (n + 1 + 1), g e = (∑ e : Fin (n + 1), g e.castSucc) + g (Fin.last (n + 1)) :=
  Fin.sum_univ_castSucc g

@[simp]
lemma vertexCount_vertexStep {n : ℕ} (s : PAState n) (u : Fin (n + 1)) :
    (s.vertexStep u).vertexCount = s.vertexCount + 1 := by
  rw [PAState.vertexCount_def, PAState.vertexCount_def, PAState.vertexStep_lastVert, Fin.val_succ]

@[simp]
lemma vertexCount_edgeStep {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).vertexCount = s.vertexCount := by
  rw [PAState.vertexCount_def, PAState.vertexCount_def, PAState.edgeStep_lastVert,
    Fin.val_castSucc]

lemma degFin_vertexStep_castSucc {n : ℕ} (s : PAState n) (u : Fin (n + 1))
    {v : Fin (n + 1)} (hv : v ≤ s.lastVert) :
    (s.vertexStep u).degFin v.castSucc =
      s.degFin v + (if min u s.lastVert = v then 1 else 0) := by
  have hne : s.lastVert.succ ≠ v.castSucc := lastVert_succ_ne_castSucc s hv
  rw [PAState.degFin_def, PAState.degFin_def]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [sum_fin_next, sum_fin_next]
  simp only [PAState.vertexStep_edges_castSucc, PAState.vertexStep_edges_last,
    Fin.castSucc_inj, hne, ↓reduceIte, add_zero]
  omega

lemma degFin_vertexStep_last {n : ℕ} (s : PAState n) (u : Fin (n + 1)) :
    (s.vertexStep u).degFin s.lastVert.succ = 1 := by
  have h1 : ∀ e : Fin (n + 1),
      (s.edges e).1.castSucc ≠ s.lastVert.succ ∧
      (s.edges e).2.castSucc ≠ s.lastVert.succ := fun e ↦
    ⟨(lastVert_succ_ne_castSucc s (s.edge_le_last e).1).symm,
      (lastVert_succ_ne_castSucc s (s.edge_le_last e).2).symm⟩
  have h2 : (min u s.lastVert).castSucc ≠ s.lastVert.succ :=
    (lastVert_succ_ne_castSucc s (min_le_right u s.lastVert)).symm
  rw [PAState.degFin_def, Finset.card_filter, Finset.card_filter, sum_fin_next, sum_fin_next]
  simp only [PAState.vertexStep_edges_castSucc, PAState.vertexStep_edges_last, ↓reduceIte, h2]
  have hsum1 : ∑ e : Fin (n + 1),
      (if (s.edges e).1.castSucc = s.lastVert.succ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [(h1 e).1]
  have hsum2 : ∑ e : Fin (n + 1),
      (if (s.edges e).2.castSucc = s.lastVert.succ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [(h1 e).2]
  rw [hsum1, hsum2]

lemma degFin_edgeStep_castSucc {n : ℕ} (s : PAState n) (u₁ u₂ v : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).degFin v.castSucc =
      s.degFin v + (if min u₁ s.lastVert = v then 1 else 0) +
        (if min u₂ s.lastVert = v then 1 else 0) := by
  rw [PAState.degFin_def, PAState.degFin_def]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [sum_fin_next, sum_fin_next]
  simp only [PAState.edgeStep_edges_castSucc, PAState.edgeStep_edges_last, Fin.castSucc_inj]
  omega

lemma degFin_edgeStep_last {n : ℕ} (s : PAState n) (u₁ u₂ : Fin (n + 1)) :
    (s.edgeStep u₁ u₂).degFin s.lastVert.succ = 0 := by
  have h1 : ∀ e : Fin (n + 1),
      (s.edges e).1.castSucc ≠ s.lastVert.succ ∧
      (s.edges e).2.castSucc ≠ s.lastVert.succ := fun e ↦
    ⟨(lastVert_succ_ne_castSucc s (s.edge_le_last e).1).symm,
      (lastVert_succ_ne_castSucc s (s.edge_le_last e).2).symm⟩
  have h21 : (min u₁ s.lastVert).castSucc ≠ s.lastVert.succ :=
    (lastVert_succ_ne_castSucc s (min_le_right u₁ s.lastVert)).symm
  have h22 : (min u₂ s.lastVert).castSucc ≠ s.lastVert.succ :=
    (lastVert_succ_ne_castSucc s (min_le_right u₂ s.lastVert)).symm
  rw [PAState.degFin_def, Finset.card_filter, Finset.card_filter, sum_fin_next, sum_fin_next]
  simp only [PAState.edgeStep_edges_castSucc, PAState.edgeStep_edges_last, ↓reduceIte, h21, h22]
  have hsum1 : ∑ e : Fin (n + 1),
      (if (s.edges e).1.castSucc = s.lastVert.succ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [(h1 e).1]
  have hsum2 : ∑ e : Fin (n + 1),
      (if (s.edges e).2.castSucc = s.lastVert.succ then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [(h1 e).2]
  rw [hsum1, hsum2]

/-! ### 2. One-step expectation and conditional expectation under `paLaw` -/

private lemma integral_finset_sum_dirac {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (S : Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (Ψ : α → ℝ) :
    ∫ a, Ψ a ∂(∑ a ∈ S, ENNReal.ofReal (w a) • Measure.dirac a) = ∑ a ∈ S, w a * Ψ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hfin1 : IsFiniteMeasure (ENNReal.ofReal (w x) • Measure.dirac x) := by
      refine ⟨?_⟩
      simp [ENNReal.ofReal_lt_top]
    have hfin2 : IsFiniteMeasure (∑ a ∈ S, ENNReal.ofReal (w a) • Measure.dirac a) := by
      refine ⟨?_⟩
      simp [ENNReal.sum_lt_top]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite), ih,
      integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw x)]

/-- Exact formula for integration against the one-step transition measure `paStepMeasure f n s`. -/
theorem integral_paStepMeasure (f : ℝ → ℝ) (n : ℕ) (s : PAState n)
    (Ψ : PAState (n + 1) → ℝ) :
    ∫ s', Ψ s' ∂(paStepMeasure f n s) =
      paStepProb f n *
        ∑ u : Fin (n + 1),
          ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.vertexStep u) +
      (1 - paStepProb f n) *
        ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
          ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
            ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Ψ (s.edgeStep u₁ u₂) := by
  rw [paStepMeasure_def, integral_finset_sum_dirac Finset.univ _ (paStepWeight_nonneg f n s)]
  simp_rw [paStepWeight_def, add_mul, mul_assoc, Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]

private def initTraj : Π i : Finset.Iic 0, PAState i.1 :=
  fun i ↦ Eq.rec (motive := fun k _ ↦ PAState k) PAState.init
    (Nat.le_zero.mp (Finset.mem_Iic.mp i.2)).symm

private lemma paLaw_eq_traj (f : ℝ → ℝ) :
    paLaw f = Kernel.traj (paKernel f) 0 initTraj := by
  rw [paLaw_def]
  dsimp only [Kernel.trajMeasure]
  let e₀ : PAState 0 ≃ᵐ Π i : Finset.Iic 0, PAState i.1 :=
    (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ PAState i.1).symm
  have heq : e₀ PAState.init = initTraj := by
    funext ⟨k, hk⟩
    have hk0 : k = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hk)
    subst hk0
    exact Subsingleton.elim _ _
  have hmap : (Measure.dirac PAState.init).map e₀ = Measure.dirac initTraj := by
    ext s hs
    rw [Measure.map_apply e₀.measurable hs,
      Measure.dirac_apply' _ (e₀.measurable hs), Measure.dirac_apply' _ hs]
    exact congrArg (s.indicator 1) heq
  rw [hmap, Measure.dirac_bind (Kernel.measurable _)]

/-- Almost surely under `paLaw f`, the initial state at `n = 0` (`t = 1`) is `PAState.init`. -/
theorem paLaw_init (f : ℝ → ℝ) : ∀ᵐ ω ∂(paLaw f), ω 0 = PAState.init := by
  have hm : MeasurableSet ((fun ω' : PAOmega ↦ ω' 0) ⁻¹' {PAState.init}ᶜ) :=
    (measurable_pi_apply 0) MeasurableSet.of_discrete
  rw [paLaw_eq_traj, ae_iff]
  change (Kernel.traj (paKernel f) 0 initTraj)
    ((fun ω' : PAOmega ↦ ω' 0) ⁻¹' {PAState.init}ᶜ) = 0
  rw [← lintegral_indicator_one hm]
  change ∫⁻ a : PAOmega,
      (((fun ω' : PAOmega ↦ ω' 0) ⁻¹' {PAState.init}ᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞))) a
        ∂(Kernel.traj (paKernel f) 0 initTraj) = 0
  rw [Kernel.lintegral_traj (κ := paKernel f) initTraj (measurable_const.indicator hm)]
  have hzero : ∀ ω : PAOmega,
      (((fun ω' : PAOmega ↦ ω' 0) ⁻¹' {PAState.init})ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (Function.updateFinset ω (Finset.Iic 0) initTraj) = 0 := by
    intro ω
    apply Set.indicator_of_notMem
    have h0mem : (0 : ℕ) ∈ Finset.Iic 0 := Finset.mem_Iic.mpr le_rfl
    have heq : Function.updateFinset ω (Finset.Iic 0) initTraj 0 = PAState.init := by
      simp only [Function.updateFinset, h0mem, ↓reduceDIte]
      exact Subsingleton.elim _ _
    simp [heq]
  exact (lintegral_congr hzero).trans (by simp)

/-- One-step conditional expectation formula for `paLaw f` given `paFiltration n`. -/
theorem condExp_paLaw_step (f : ℝ → ℝ) (n : ℕ) (Φ : PAState n → PAState (n + 1) → ℝ) :
    (paLaw f)[fun ω ↦ Φ (ω n) (ω (n + 1)) | paFiltration n] =ᵐ[paLaw f]
      fun ω ↦ ∫ s', Φ (ω n) s' ∂(paStepMeasure f n (ω n)) := by
  rw [paLaw_eq_traj, paFiltration_def]
  have hmeas : Measurable (fun ω : PAOmega ↦ Φ (ω n) (ω (n + 1))) :=
    (Measurable.of_discrete (f := fun p : PAState n × PAState (n + 1) ↦ Φ p.1 p.2)).comp
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  have hint : Integrable (fun ω : PAOmega ↦ Φ (ω n) (ω (n + 1)))
      (Kernel.traj (paKernel f) 0 initTraj) :=
    Integrable.of_bound hmeas.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun p : PAState n × PAState (n + 1) ↦ |Φ p.1 p.2|)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.le_sup' (fun p : PAState n × PAState (n + 1) ↦ |Φ p.1 p.2|)
          (Finset.mem_univ (ω n, ω (n + 1))))
  filter_upwards [Kernel.condExp_traj (Nat.zero_le n) hint] with ω hω
  rw [hω, Kernel.integral_traj (κ := paKernel f) (frestrictLe n ω) hmeas.aestronglyMeasurable]
  have hfn : (fun y : PAOmega ↦
      Φ ((Function.updateFinset y (Finset.Iic n) (frestrictLe n ω)) n)
        ((Function.updateFinset y (Finset.Iic n) (frestrictLe n ω)) (n + 1))) =
      fun y : PAOmega ↦ Φ (ω n) (y (n + 1)) := by
    ext y
    simp [Function.updateFinset, frestrictLe_apply]
  rw [hfn, ← integral_map (measurable_pi_apply (n + 1)).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  have hsucc : (Kernel.traj (paKernel f) n (frestrictLe n ω)).map (fun y : PAOmega ↦ y (n + 1)) =
      paStepMeasure f n (ω n) := by
    rw [← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self]
    simp [paKernel_apply, frestrictLe_apply]
  rw [hsucc]

/-! ### 3. Deterministic 3-round bootstrap percolation cascade -/

lemma subset_bpStep {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {J : Finset ℕ} :
    J ⊆ bpStep G V E r J := by
  rw [bpStep_def]
  exact Finset.subset_union_left

lemma bpEdgeCount_mono {G : Graph ℕ ℕ} {E J₁ J₂ : Finset ℕ} (hJ : J₁ ⊆ J₂) (v : ℕ) :
    bpEdgeCount G E J₁ v ≤ bpEdgeCount G E J₂ v := by
  classical
  rw [bpEdgeCount_eq_card_filter, bpEdgeCount_eq_card_filter]
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter] at he ⊢
  obtain ⟨heE, u, hu, hlink⟩ := he
  exact ⟨heE, u, hJ hu, hlink⟩

lemma bpStep_mono {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {J₁ J₂ : Finset ℕ}
    (hJ : J₁ ⊆ J₂) : bpStep G V E r J₁ ⊆ bpStep G V E r J₂ := by
  intro v hv
  rw [mem_bpStep] at hv ⊢
  rcases hv with hv | ⟨hvV, hr⟩
  · exact Or.inl (hJ hv)
  · exact Or.inr ⟨hvV, hr.trans (bpEdgeCount_mono hJ v)⟩

lemma bpIter_mono {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {I₀ : Finset ℕ}
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : bpIter G V E r I₀ s₁ ⊆ bpIter G V E r I₀ s₂ := by
  induction s₂, hs using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    rw [bpIter_succ]
    exact ih.trans subset_bpStep

lemma bpIter_mono_seed {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {I₀ I₀' : Finset ℕ}
    (hI : I₀ ⊆ I₀') (s : ℕ) : bpIter G V E r I₀ s ⊆ bpIter G V E r I₀' s := by
  induction s with
  | zero => simp [hI]
  | succ k ih =>
    rw [bpIter_succ, bpIter_succ]
    exact bpStep_mono ih

lemma bpFinal_mono_seed {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {I₀ I₀' : Finset ℕ}
    (hI : I₀ ⊆ I₀') : bpFinal G V E r I₀ ⊆ bpFinal G V E r I₀' := by
  rw [bpFinal_def, bpFinal_def]
  exact bpIter_mono_seed hI (#V)

/-- Deterministic 3-step outbreak cascade: if star `vStar ∈ V` has at least `r` edges to `I₀`,
every vertex in `H ⊆ V` has at least `r` edges to `vStar`, and every vertex in `S ⊆ V` has at
least `r` edges to `H`, then `S ⊆ bpIter G V E r I₀ 3`. -/
theorem subset_bpIter_three_of_star {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {I₀ : Finset ℕ}
    {vStar : ℕ} {H S : Finset ℕ} (hvStar : vStar ∈ V) (hH_sub : H ⊆ V) (hS_sub : S ⊆ V)
    (hI₀_star : r ≤ bpEdgeCount G E I₀ vStar)
    (hH_star : ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v)
    (hS_H : ∀ v ∈ S, r ≤ bpEdgeCount G E H v) :
    S ⊆ bpIter G V E r I₀ 3 := by
  have hv1 : vStar ∈ bpIter G V E r I₀ 1 := by
    rw [bpIter_succ, bpIter_zero, mem_bpStep]
    exact Or.inr ⟨hvStar, hI₀_star⟩
  have hH2 : H ⊆ bpIter G V E r I₀ 2 := by
    intro v hv
    rw [bpIter_succ, mem_bpStep]
    exact Or.inr ⟨hH_sub hv,
      (hH_star v hv).trans (bpEdgeCount_mono (Finset.singleton_subset_iff.mpr hv1) v)⟩
  intro v hv
  rw [bpIter_succ, mem_bpStep]
  exact Or.inr ⟨hS_sub hv, (hS_H v hv).trans (bpEdgeCount_mono hH2 v)⟩

/-- Under the hypotheses of `subset_bpIter_three_of_star`, if `c * |V| ≤ |S|` and `3 ≤ |V|`, then
`S ⊆ bpFinal G V E r I₀` and `bpOutbreakTime G V E r c I₀ ≤ 3`. -/
theorem bpOutbreakTime_le_three_of_star {G : Graph ℕ ℕ} {V E : Finset ℕ} {r : ℕ} {c : ℝ}
    {I₀ : Finset ℕ} {vStar : ℕ} {H S : Finset ℕ}
    (hvStar : vStar ∈ V) (hH_sub : H ⊆ V) (hS_sub : S ⊆ V) (hV3 : 3 ≤ #V)
    (hI₀_star : r ≤ bpEdgeCount G E I₀ vStar)
    (hH_star : ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v)
    (hS_H : ∀ v ∈ S, r ≤ bpEdgeCount G E H v)
    (hS_card : c * (#V : ℝ) ≤ (#S : ℝ)) :
    S ⊆ bpFinal G V E r I₀ ∧ bpOutbreakTime G V E r c I₀ ≤ 3 := by
  have h3 := subset_bpIter_three_of_star hvStar hH_sub hS_sub hI₀_star hH_star hS_H
  refine ⟨h3.trans ?_, ?_⟩
  · rw [bpFinal_def]
    exact bpIter_mono hV3
  · rw [bpOutbreakTime_def]
    apply sInf_le
    refine ⟨3, ?_, rfl⟩
    exact hS_card.trans (Nat.cast_le.mpr (Finset.card_le_card h3))

/-! ### 4. Valid trajectories, monotonicity, degree sums, and birth times -/

/-- Almost surely under `paLaw f`, step `n → n + 1` is either a vertex-step or an edge-step with
chosen endpoints in `{0, ..., (ω n).lastVert}`. -/
theorem paLaw_step_transition_ae (f : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ ω ∂(paLaw f),
      (∃ u ≤ (ω n).lastVert, ω (n + 1) = (ω n).vertexStep u) ∨
      (∃ u₁ ≤ (ω n).lastVert, ∃ u₂ ≤ (ω n).lastVert,
        ω (n + 1) = (ω n).edgeStep u₁ u₂) := by
  classical
  let Φ : PAState n → PAState (n + 1) → ℝ := fun s s' ↦
    if (∃ u ≤ s.lastVert, s' = s.vertexStep u) ∨
        (∃ u₁ ≤ s.lastVert, ∃ u₂ ≤ s.lastVert, s' = s.edgeStep u₁ u₂)
    then 0 else 1
  have hΦ_nn : ∀ s s', 0 ≤ Φ s s' := fun s s' ↦ by dsimp only [Φ]; split_ifs <;> positivity
  have hmeas : Measurable (fun ω : PAOmega ↦ Φ (ω n) (ω (n + 1))) :=
    (Measurable.of_discrete (f := fun p : PAState n × PAState (n + 1) ↦ Φ p.1 p.2)).comp
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  have hint : Integrable (fun ω : PAOmega ↦ Φ (ω n) (ω (n + 1))) (paLaw f) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ_nn _ _)]
    dsimp only [Φ]
    split_ifs <;> norm_num
  have hstep_zero : ∀ s : PAState n, ∫ s', Φ s s' ∂(paStepMeasure f n s) = 0 := by
    intro s
    rw [integral_paStepMeasure]
    have hv : ∑ u : Fin (n + 1),
        ((s.degFin u : ℝ) / (2 * ((n : ℝ) + 1))) * Φ s (s.vertexStep u) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rcases le_or_gt u s.lastVert with hu | hu
      · have hzero : Φ s (s.vertexStep u) = 0 := by
          dsimp only [Φ]
          split_ifs with h
          · rfl
          · exact absurd (Or.inl ⟨u, hu, rfl⟩) h
        rw [hzero, mul_zero]
      · rw [PAState.degFin_eq_zero_of_gt s hu]; simp
    have he : ∑ u₁ : Fin (n + 1), ∑ u₂ : Fin (n + 1),
        ((s.degFin u₁ : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((s.degFin u₂ : ℝ) / (2 * ((n : ℝ) + 1))) * Φ s (s.edgeStep u₁ u₂) = 0 := by
      refine Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ ?_
      rcases le_or_gt u₁ s.lastVert with hu₁ | hu₁
      · rcases le_or_gt u₂ s.lastVert with hu₂ | hu₂
        · have hzero : Φ s (s.edgeStep u₁ u₂) = 0 := by
            dsimp only [Φ]
            split_ifs with h
            · rfl
            · exact absurd (Or.inr ⟨u₁, hu₁, u₂, hu₂, rfl⟩) h
          rw [hzero, mul_zero]
        · rw [PAState.degFin_eq_zero_of_gt s hu₂]; simp
      · rw [PAState.degFin_eq_zero_of_gt s hu₁]; simp
    rw [hv, he, mul_zero, mul_zero, add_zero]
  have hint_zero : ∫ ω, Φ (ω n) (ω (n + 1)) ∂(paLaw f) = 0 := by
    calc ∫ ω, Φ (ω n) (ω (n + 1)) ∂(paLaw f)
        = ∫ ω, (paLaw f)[fun ω' ↦ Φ (ω' n) (ω' (n + 1)) | paFiltration n] ω ∂(paLaw f) :=
          (integral_condExp (paFiltration.le n)).symm
      _ = ∫ ω, (∫ s', Φ (ω n) s' ∂(paStepMeasure f n (ω n))) ∂(paLaw f) :=
          integral_congr_ae (condExp_paLaw_step f n Φ)
      _ = 0 := by simp [hstep_zero]
  have hae : ∀ᵐ ω ∂(paLaw f), Φ (ω n) (ω (n + 1)) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ hΦ_nn _ _) hint).mp hint_zero
  filter_upwards [hae] with ω hω
  by_contra hnot
  have h1 : Φ (ω n) (ω (n + 1)) = 1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  linarith

/-- A trajectory `ω : PAOmega` is valid if it begins at `PAState.init` and every step
`n → n + 1` is either a vertex-step or an edge-step with active endpoints `≤ (ω n).lastVert`. -/
def IsValidPATraj (ω : PAOmega) : Prop :=
  ω 0 = PAState.init ∧
    ∀ n : ℕ, (∃ u ≤ (ω n).lastVert, ω (n + 1) = (ω n).vertexStep u) ∨
      (∃ u₁ ≤ (ω n).lastVert, ∃ u₂ ≤ (ω n).lastVert, ω (n + 1) = (ω n).edgeStep u₁ u₂)

/-- Definitional unfolding of `IsValidPATraj`. -/
lemma isValidPATraj_def (ω : PAOmega) :
    IsValidPATraj ω =
      (ω 0 = PAState.init ∧
        ∀ n : ℕ, (∃ u ≤ (ω n).lastVert, ω (n + 1) = (ω n).vertexStep u) ∨
          (∃ u₁ ≤ (ω n).lastVert, ∃ u₂ ≤ (ω n).lastVert, ω (n + 1) = (ω n).edgeStep u₁ u₂)) := by
  unfold IsValidPATraj; rfl

/-- Characterization of `IsValidPATraj`. -/
lemma isValidPATraj_iff (ω : PAOmega) :
    IsValidPATraj ω ↔
      ω 0 = PAState.init ∧
        ∀ n : ℕ, (∃ u ≤ (ω n).lastVert, ω (n + 1) = (ω n).vertexStep u) ∨
          (∃ u₁ ≤ (ω n).lastVert, ∃ u₂ ≤ (ω n).lastVert, ω (n + 1) = (ω n).edgeStep u₁ u₂) :=
  Iff.rfl

/-- Almost every trajectory under `paLaw f` is valid. -/
theorem paLaw_validTraj (f : ℝ → ℝ) : ∀ᵐ ω ∂(paLaw f), IsValidPATraj ω := by
  have hall : ∀ᵐ ω ∂(paLaw f), ∀ n : ℕ,
      (∃ u ≤ (ω n).lastVert, ω (n + 1) = (ω n).vertexStep u) ∨
      (∃ u₁ ≤ (ω n).lastVert, ∃ u₂ ≤ (ω n).lastVert, ω (n + 1) = (ω n).edgeStep u₁ u₂) :=
    ae_all_iff.mpr (paLaw_step_transition_ae f)
  filter_upwards [paLaw_init f, hall] with ω h0 hn
  exact ⟨h0, hn⟩

lemma paVertexCount_pos (t : ℕ) (ω : PAOmega) : 1 ≤ paVertexCount t ω := by
  rw [paVertexCount_def]
  exact (ω (t - 1)).one_le_vertexCount

lemma paVertexCount_le_of_pos {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    paVertexCount t ω ≤ t := by
  rw [paVertexCount_def]
  exact ((ω (t - 1)).vertexCount_le).trans (by omega)

lemma IsValidPATraj.paVertexCount_one {ω : PAOmega} (hω : IsValidPATraj ω) :
    paVertexCount 1 ω = 1 := by
  rw [paVertexCount_def, Nat.sub_self, hω.1, PAState.vertexCount_def, PAState.init_lastVert]
  rfl

lemma IsValidPATraj.paVertexCount_step {ω : PAOmega} (hω : IsValidPATraj ω)
    {t : ℕ} (ht : 1 ≤ t) :
    paVertexCount (t + 1) ω = paVertexCount t ω ∨
      paVertexCount (t + 1) ω = paVertexCount t ω + 1 := by
  rw [paVertexCount_def, paVertexCount_def, Nat.add_sub_cancel]
  have hn : (t - 1) + 1 = t := by omega
  rcases hω.2 (t - 1) with ⟨u, _, hu⟩ | ⟨u₁, _, u₂, _, hu⟩
  · rw [← hn, hu, vertexCount_vertexStep]
    exact Or.inr rfl
  · rw [← hn, hu, vertexCount_edgeStep]
    exact Or.inl rfl

lemma IsValidPATraj.paVertexCount_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) :
    paVertexCount t₁ ω ≤ paVertexCount t₂ ω := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rcases hω.paVertexCount_step (ht₁.trans hk) with heq | heq
    · exact ih.trans heq.symm.le
    · exact ih.trans (by omega)

lemma paDegree_eq_zero_of_lt {t i : ℕ} (ω : PAOmega) (hi : i = 0 ∨ paVertexCount t ω < i) :
    paDegree t i ω = 0 := by
  rw [paVertexCount_def] at hi
  rw [paDegree_def]
  split_ifs with hlt hle
  · omega
  · rfl
  · rfl

lemma paDegree_eq_degFin {t i : ℕ} (ω : PAOmega) (hi1 : 1 ≤ i) (hiV : i ≤ paVertexCount t ω) :
    ∃ hlt : i - 1 < (t - 1) + 1, paDegree t i ω = (ω (t - 1)).degFin ⟨i - 1, hlt⟩ := by
  rw [paVertexCount_def] at hiV
  have hlt : i - 1 < (t - 1) + 1 := by
    have := (ω (t - 1)).vertexCount_le
    omega
  refine ⟨hlt, ?_⟩
  rw [paDegree_def]
  simp only [hlt, ↓reduceDIte, hi1, hiV, and_self, ↓reduceIte]

lemma IsValidPATraj.paDegree_step_le {ω : PAOmega} (hω : IsValidPATraj ω)
    {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    paDegree t i ω ≤ paDegree (t + 1) i ω := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  by_cases hi1 : i = 0
  · subst hi1; rw [paDegree_eq_zero_of_lt ω (Or.inl rfl)]; exact Nat.zero_le _
  by_cases hiV : paVertexCount (n + 1) ω < i
  · rw [paDegree_eq_zero_of_lt ω (Or.inr hiV)]; exact Nat.zero_le _
  push Not at hi1 hiV
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi1
  obtain ⟨hlt1, hd1⟩ := paDegree_eq_degFin ω hi_pos hiV
  have hiV2 : i ≤ paVertexCount (n + 2) ω :=
    hiV.trans (hω.paVertexCount_mono (Nat.succ_pos n) (Nat.le_succ (n + 1)))
  obtain ⟨hlt2, hd2⟩ := paDegree_eq_degFin ω hi_pos hiV2
  rw [hd1, hd2]
  have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hsub2 : n + 1 + 1 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
  have hlt1' : i - 1 < n + 1 := by omega
  have hlt2' : i - 1 < n + 2 := by omega
  have hd1' : (ω (n + 1 - 1)).degFin ⟨i - 1, hlt1⟩ = (ω n).degFin ⟨i - 1, hlt1'⟩ := by
    cases hsub1; rfl
  have hd2' : (ω (n + 1 + 1 - 1)).degFin ⟨i - 1, hlt2⟩ =
      (ω (n + 1)).degFin ⟨i - 1, hlt2'⟩ := by
    cases hsub2; rfl
  rw [hd1', hd2']
  have hv_le : (⟨i - 1, hlt1'⟩ : Fin (n + 1)) ≤ (ω n).lastVert := by
    rw [paVertexCount_def, hsub1, PAState.vertexCount_def] at hiV
    change i - 1 ≤ (ω n).lastVert.1
    omega
  have hfin : (⟨i - 1, hlt2'⟩ : Fin (n + 2)) = (⟨i - 1, hlt1'⟩ : Fin (n + 1)).castSucc := by
    ext; simp
  rw [hfin]
  rcases hω.2 n with ⟨u, _, hu⟩ | ⟨u₁, _, u₂, _, hu⟩
  · rw [hu, degFin_vertexStep_castSucc _ u hv_le]; exact Nat.le_add_right _ _
  · rw [hu, degFin_edgeStep_castSucc _ u₁ u₂]; omega

lemma IsValidPATraj.paDegree_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h : t₁ ≤ t₂) (i : ℕ) :
    paDegree t₁ i ω ≤ paDegree t₂ i ω := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hω.paDegree_step_le (ht₁.trans hk) i)

/-- Total degree of active vertices `{1, ..., V_t}` at time `t ≥ 1` equals `2 * t`. -/
theorem sum_paDegree_eq {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    ∑ i ∈ Finset.Icc 1 (paVertexCount t ω), paDegree t i ω = 2 * t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  let s := ω n
  have hvc_eq : paVertexCount (n + 1) ω = s.vertexCount := by
    rw [paVertexCount_def, Nat.add_sub_cancel]
  have hdeg : ∀ i ∈ Finset.Icc 1 s.vertexCount,
      paDegree (n + 1) i ω =
        if hlt : i - 1 < n + 1 then s.degFin ⟨i - 1, hlt⟩ else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨hlt, hd⟩ := paDegree_eq_degFin ω hi.1 (hvc_eq.symm ▸ hi.2)
    have hlt' : i - 1 < n + 1 := by omega
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hd' : paDegree (n + 1) i ω = s.degFin ⟨i - 1, hlt'⟩ := by
      rw [hd]
      cases hsub
      rfl
    rw [hd']
    simp only [hlt', ↓reduceDIte]
  have hsum_range : ∑ k ∈ Finset.range s.vertexCount,
      (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) =
      ∑ k ∈ Finset.range (n + 1), (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) := by
    refine Finset.sum_subset (Finset.range_mono s.vertexCount_le) fun k hk hkn ↦ ?_
    rw [Finset.mem_range] at hk hkn
    simp only [hk, ↓reduceDIte]
    apply PAState.degFin_eq_zero_of_gt
    rw [PAState.vertexCount_def] at hkn
    change s.lastVert.1 < k
    omega
  have hfin : ∑ v : Fin (n + 1), s.degFin v =
      ∑ k ∈ Finset.range (n + 1), (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) := by
    refine Finset.sum_nbij' (fun v : Fin (n + 1) ↦ v.1)
      (fun k ↦ if h : k < n + 1 then ⟨k, h⟩ else ⟨0, Nat.succ_pos n⟩) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_range.mpr v.2
    · intro k _; exact Finset.mem_univ _
    · intro v _; simp [v.2]
    · intro k hk; rw [Finset.mem_range] at hk; simp [hk]
    · intro v _; simp [v.2]
  have hbij : ∑ i ∈ Finset.Icc 1 s.vertexCount,
      (if h : i - 1 < n + 1 then s.degFin ⟨i - 1, h⟩ else 0) =
      ∑ k ∈ Finset.range s.vertexCount, (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) := by
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro k _; simp
    · intro i _; rfl
  rw [hvc_eq]
  calc ∑ i ∈ Finset.Icc 1 s.vertexCount, paDegree (n + 1) i ω
      = ∑ i ∈ Finset.Icc 1 s.vertexCount,
          (if h : i - 1 < n + 1 then s.degFin ⟨i - 1, h⟩ else 0) := Finset.sum_congr rfl hdeg
    _ = ∑ k ∈ Finset.range s.vertexCount, (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) := hbij
    _ = ∑ k ∈ Finset.range (n + 1), (if h : k < n + 1 then s.degFin ⟨k, h⟩ else 0) := hsum_range
    _ = ∑ v : Fin (n + 1), s.degFin v := hfin.symm
    _ = 2 * (n + 1) := s.sum_degFin

lemma IsValidPATraj.sum_paDegree_subset_step_le {ω : PAOmega} (hω : IsValidPATraj ω)
    {t : ℕ} (ht : 1 ≤ t) (S : Finset ℕ) :
    ∑ i ∈ S, paDegree (t + 1) i ω - ∑ i ∈ S, paDegree t i ω ≤ 2 := by
  let U := Finset.Icc 1 (paVertexCount (t + 1) ω)
  have hmono : ∀ i, paDegree t i ω ≤ paDegree (t + 1) i ω := hω.paDegree_step_le ht
  have hsub_le : ∑ i ∈ S, (paDegree (t + 1) i ω - paDegree t i ω) ≤
      ∑ i ∈ U, (paDegree (t + 1) i ω - paDegree t i ω) := by
    have hzero : ∀ i ∈ S, i ∉ U → paDegree (t + 1) i ω - paDegree t i ω = 0 := by
      intro i _ hiU
      rw [Finset.mem_Icc] at hiU
      have h0 : paDegree (t + 1) i ω = 0 := by
        apply paDegree_eq_zero_of_lt; omega
      have h1 : paDegree t i ω ≤ paDegree (t + 1) i ω := hmono i
      omega
    calc ∑ i ∈ S, (paDegree (t + 1) i ω - paDegree t i ω)
        = ∑ i ∈ S ∩ U, (paDegree (t + 1) i ω - paDegree t i ω) := by
          rw [← Finset.filter_mem_eq_inter]
          exact (Finset.sum_filter_of_ne fun i hi hne ↦ by
            by_contra hnot; exact hne (hzero i hi hnot)).symm
      _ ≤ ∑ i ∈ U, (paDegree (t + 1) i ω - paDegree t i ω) :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsum1 : ∑ i ∈ U, paDegree (t + 1) i ω = 2 * (t + 1) := sum_paDegree_eq (by omega) ω
  have hsum0 : ∑ i ∈ U, paDegree t i ω = 2 * t := by
    have hV : Finset.Icc 1 (paVertexCount t ω) ⊆ U :=
      Finset.Icc_subset_Icc_right (hω.paVertexCount_mono ht (Nat.le_succ t))
    rw [← sum_paDegree_eq ht ω]
    refine (Finset.sum_subset hV fun i hi hiV ↦ ?_).symm
    rw [Finset.mem_Icc] at hi hiV
    exact paDegree_eq_zero_of_lt ω (Or.inr (by omega))
  have hadd_s : ∑ i ∈ S, (paDegree (t + 1) i ω - paDegree t i ω) + ∑ i ∈ S, paDegree t i ω =
      ∑ i ∈ S, paDegree (t + 1) i ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmono i)
  have hadd_u : ∑ i ∈ U, (paDegree (t + 1) i ω - paDegree t i ω) + ∑ i ∈ U, paDegree t i ω =
      ∑ i ∈ U, paDegree (t + 1) i ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmono i)
  omega

lemma IsValidPATraj.paBirthTime_le_iff {ω : PAOmega} (hω : IsValidPATraj ω)
    {i t : ℕ} (ht : 1 ≤ t) :
    paBirthTime i ω ≤ (t : ℕ∞) ↔ i ≤ paVertexCount t ω := by
  rw [paBirthTime_def]
  constructor
  · intro hle
    by_contra hnot
    have hlt : paVertexCount t ω < i := lt_of_not_ge hnot
    have hbound : ((t + 1 : ℕ) : ℕ∞) ≤
        sInf ((↑) '' {s : ℕ | 1 ≤ s ∧ i ≤ paVertexCount s ω} : Set ℕ∞) := by
      refine le_sInf ?_
      rintro x ⟨s, ⟨hs1, hsi⟩, rfl⟩
      have hts : t + 1 ≤ s := by
        by_contra hs_le
        have hst : s ≤ t := by omega
        exact absurd (hsi.trans (hω.paVertexCount_mono hs1 hst)) (not_le_of_gt hlt)
      exact_mod_cast hts
    have hcontra : ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := hbound.trans hle
    have hnat : t + 1 ≤ t := Nat.cast_le.mp hcontra
    omega
  · intro hiV
    exact sInf_le ⟨t, ⟨ht, hiV⟩, rfl⟩

lemma IsValidPATraj.paBirthTime_one {ω : PAOmega} (hω : IsValidPATraj ω) :
    paBirthTime 1 ω = 1 := by
  refine le_antisymm ?_ ?_
  · exact (hω.paBirthTime_le_iff le_rfl).mpr (paVertexCount_pos 1 ω)
  · rw [paBirthTime_def]
    refine le_sInf ?_
    rintro x ⟨s, ⟨hs1, _⟩, rfl⟩
    exact_mod_cast hs1

lemma IsValidPATraj.paBirthTime_eq_iff {ω : PAOmega} (hω : IsValidPATraj ω)
    {i t : ℕ} (ht : 2 ≤ t) :
    paBirthTime i ω = (t : ℕ∞) ↔
      i ≤ paVertexCount t ω ∧ paVertexCount (t - 1) ω < i := by
  constructor
  · intro heq
    refine ⟨(hω.paBirthTime_le_iff (by omega)).mp heq.le, ?_⟩
    by_contra hnot
    have hle : paBirthTime i ω ≤ ((t - 1 : ℕ) : ℕ∞) :=
      (hω.paBirthTime_le_iff (by omega)).mpr (not_lt.mp hnot)
    rw [heq] at hle
    have hnat : t ≤ t - 1 := Nat.cast_le.mp hle
    omega
  · rintro ⟨hiV, hprev⟩
    refine le_antisymm ((hω.paBirthTime_le_iff (by omega)).mpr hiV) ?_
    by_contra hnot
    push Not at hnot
    have hle1 : paBirthTime i ω ≤ ((t - 1 : ℕ) : ℕ∞) := by
      cases hbt : paBirthTime i ω with
      | top => simp [hbt] at hnot
      | coe k =>
        rw [hbt] at hnot
        have hk : k < t := Nat.cast_lt.mp hnot
        exact_mod_cast (by omega : k ≤ t - 1)
    have hcontra := (hω.paBirthTime_le_iff (by omega)).mp hle1
    omega

lemma IsValidPATraj.paDegree_at_birth {ω : PAOmega} (hω : IsValidPATraj ω)
    {i t : ℕ} (_hi : 2 ≤ i) (ht : 2 ≤ t) (hbt : paBirthTime i ω = (t : ℕ∞)) :
    paDegree t i ω = 1 := by
  obtain ⟨hiV, hprev⟩ := (hω.paBirthTime_eq_iff ht).mp hbt
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hsub2 : n + 2 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
  have hvc1 : paVertexCount (n + 1) ω = (ω n).vertexCount := by
    rw [paVertexCount_def]; cases hsub1; rfl
  have hvc2 : paVertexCount (n + 2) ω = (ω (n + 1)).vertexCount := by
    rw [paVertexCount_def]; cases hsub2; rfl
  rw [hsub2, hvc1] at hprev
  have hstep : paVertexCount (n + 2) ω = paVertexCount (n + 1) ω ∨
      paVertexCount (n + 2) ω = paVertexCount (n + 1) ω + 1 :=
    hω.paVertexCount_step (Nat.le_add_left 1 n)
  rw [hvc1, hvc2] at hstep
  rw [hvc2] at hiV
  have hi_eq : (ω (n + 1)).vertexCount = (ω n).vertexCount + 1 ∧
      i = (ω n).vertexCount + 1 := by omega
  obtain ⟨hlt, hd⟩ := paDegree_eq_degFin (t := n + 2) ω (by omega) (hvc2.symm ▸ hiV)
  rw [hd]
  have hlt' : i - 1 < n + 2 := by omega
  have hd' : (ω (n + 2 - 1)).degFin ⟨i - 1, hlt⟩ = (ω (n + 1)).degFin ⟨i - 1, hlt'⟩ := by
    cases hsub2; rfl
  rw [hd']
  rcases hω.2 n with ⟨u, _, hu⟩ | ⟨u₁, _, u₂, _, hu⟩
  · have hlast : (⟨i - 1, hlt'⟩ : Fin (n + 2)) = (ω n).lastVert.succ := by
      ext
      have hvc : (ω n).vertexCount = (ω n).lastVert.1 + 1 := PAState.vertexCount_def _
      change i - 1 = (ω n).lastVert.1 + 1
      omega
    rw [hu, hlast, degFin_vertexStep_last]
  · exfalso
    have hvc : (ω (n + 1)).vertexCount = (ω n).vertexCount := by
      rw [hu, vertexCount_edgeStep]
    omega

/-! ### 5. Filtration measurability, step conditional expectations, and graph transitions -/

lemma measurable_paEval {k n : ℕ} (hkn : k ≤ n) :
    Measurable[paFiltration n] (fun ω : PAOmega ↦ ω k) := by
  rw [paFiltration_apply, Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (a := (⟨k, Finset.mem_Iic.mpr hkn⟩ : Finset.Iic n))).comp
    (comap_measurable (frestrictLe n))

lemma measurable_paVertexCount {t n : ℕ} (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paVertexCount t ω) := by
  have hfn : (fun ω : PAOmega ↦ paVertexCount t ω) = fun ω ↦ (ω (t - 1)).vertexCount := by
    ext ω; exact paVertexCount_def t ω
  rw [hfn]
  exact (Measurable.of_discrete (f := fun s : PAState (t - 1) ↦ s.vertexCount)).comp
    (measurable_paEval ht)

lemma stronglyMeasurable_paVertexCount_real {t n : ℕ} (ht : t - 1 ≤ n) :
    StronglyMeasurable[paFiltration n] (fun ω ↦ (paVertexCount t ω : ℝ)) :=
  ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
    (measurable_paVertexCount ht)).stronglyMeasurable

lemma measurable_paDegree {t i n : ℕ} (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paDegree t i ω) := by
  have hfn : (fun ω : PAOmega ↦ paDegree t i ω) =
      fun ω ↦ if hlt : i - 1 < (t - 1) + 1 then
        if 1 ≤ i ∧ i ≤ (ω (t - 1)).vertexCount then (ω (t - 1)).degFin ⟨i - 1, hlt⟩ else 0
      else 0 := by
    ext ω; exact paDegree_def t i ω
  rw [hfn]
  exact (Measurable.of_discrete (f := fun s : PAState (t - 1) ↦
    if hlt : i - 1 < (t - 1) + 1 then
      if 1 ≤ i ∧ i ≤ s.vertexCount then s.degFin ⟨i - 1, hlt⟩ else 0
    else 0)).comp (measurable_paEval ht)

lemma stronglyMeasurable_paDegree_real {t i n : ℕ} (ht : t - 1 ≤ n) :
    StronglyMeasurable[paFiltration n] (fun ω ↦ (paDegree t i ω : ℝ)) :=
  ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
    (measurable_paDegree ht)).stronglyMeasurable

lemma measurableSet_paGraph_isLink {t e x y n : ℕ} (ht : t - 1 ≤ n) :
    MeasurableSet[paFiltration n] {ω : PAOmega | (paGraph t ω).IsLink e x y} := by
  have hfn : {ω : PAOmega | (paGraph t ω).IsLink e x y} =
      (fun ω ↦ ω (t - 1)) ⁻¹' {s : PAState (t - 1) | s.toGraph.IsLink e x y} := by
    ext ω; simp [paGraph_def]
  rw [hfn]
  exact (measurable_paEval ht) MeasurableSet.of_discrete

lemma measurable_paNeighborCard {t v n : ℕ} (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paNeighborCard t v ω) := by
  have hfn : (fun ω : PAOmega ↦ paNeighborCard t v ω) =
      fun ω ↦ @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ (ω (t - 1)).toGraph.Adj v u)
        (Classical.decPred _) (Finset.Icc 1 (ω (t - 1)).vertexCount)) := by
    ext ω
    rw [paNeighborCard_def]
    congr 1
    ext u
    simp only [Finset.mem_filter, paGraph_def]
  rw [hfn]
  exact (Measurable.of_discrete (f := fun s : PAState (t - 1) ↦
    @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ s.toGraph.Adj v u)
      (Classical.decPred _) (Finset.Icc 1 s.vertexCount)))).comp (measurable_paEval ht)

lemma stronglyMeasurable_paNeighborCard_real {t v n : ℕ} (ht : t - 1 ≤ n) :
    StronglyMeasurable[paFiltration n] (fun ω ↦ (paNeighborCard t v ω : ℝ)) :=
  ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
    (measurable_paNeighborCard ht)).stronglyMeasurable

lemma measurableSet_mem_paDegOneSet {t i n : ℕ} (ht : t - 1 ≤ n) :
    MeasurableSet[paFiltration n] {ω : PAOmega | i ∈ paDegOneSet t ω} := by
  have hset : {ω : PAOmega | i ∈ paDegOneSet t ω} =
      {ω : PAOmega | 1 ≤ i ∧ i ≤ paVertexCount t ω ∧ paDegree t i ω = 1} := by
    ext ω; exact mem_paDegOneSet t i ω
  rw [hset]
  by_cases hi : 1 ≤ i
  · have h1 : MeasurableSet[paFiltration n] {ω : PAOmega | i ≤ paVertexCount t ω} :=
      (measurable_paVertexCount ht) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m}))
    have h2 : MeasurableSet[paFiltration n] {ω : PAOmega | paDegree t i ω = 1} :=
      (measurable_paDegree ht) (MeasurableSet.of_discrete (s := {m : ℕ | m = 1}))
    have heq : {ω : PAOmega | 1 ≤ i ∧ i ≤ paVertexCount t ω ∧ paDegree t i ω = 1} =
        {ω : PAOmega | i ≤ paVertexCount t ω} ∩ {ω : PAOmega | paDegree t i ω = 1} := by
      ext ω; simp [hi]
    rw [heq]
    exact h1.inter h2
  · have heq : {ω : PAOmega | 1 ≤ i ∧ i ≤ paVertexCount t ω ∧ paDegree t i ω = 1} = ∅ := by
      ext ω; simp [hi]
    rw [heq]
    exact @MeasurableSet.empty _ (paFiltration n)

lemma measurable_paDegOneCard {t n : ℕ} (ht : t - 1 ≤ n) :
    Measurable[paFiltration n] (fun ω ↦ paDegOneCard t ω) := by
  have hfn : (fun ω : PAOmega ↦ paDegOneCard t ω) =
      fun ω ↦ #{i ∈ Finset.Icc 1 (ω (t - 1)).vertexCount |
        (if hlt : i - 1 < (t - 1) + 1 then
          if 1 ≤ i ∧ i ≤ (ω (t - 1)).vertexCount then (ω (t - 1)).degFin ⟨i - 1, hlt⟩ else 0
        else 0) = 1} := by
    ext ω
    rw [paDegOneCard_def, paDegOneSet_def, paVertexCount_def]
    congr 1
    ext i
    simp [paDegree_def]
  rw [hfn]
  exact (Measurable.of_discrete (f := fun s : PAState (t - 1) ↦
    #{i ∈ Finset.Icc 1 s.vertexCount |
      (if hlt : i - 1 < (t - 1) + 1 then
        if 1 ≤ i ∧ i ≤ s.vertexCount then s.degFin ⟨i - 1, hlt⟩ else 0
      else 0) = 1})).comp (measurable_paEval ht)

lemma measurableSet_paBirthTime_le {i t n : ℕ} (ht : t - 1 ≤ n) (ht1 : 1 ≤ t) :
    MeasurableSet[paFiltration n] {ω : PAOmega | paBirthTime i ω ≤ (t : ℕ∞)} := by
  have hset : {ω : PAOmega | paBirthTime i ω ≤ (t : ℕ∞)} =
      ⋃ s ∈ Finset.Icc 1 t, {ω : PAOmega | i ≤ paVertexCount s ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · intro hle
      rw [paBirthTime_def] at hle
      let S : Set ℕ := {s : ℕ | 1 ≤ s ∧ i ≤ paVertexCount s ω}
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have himg : ((↑) '' S : Set ℕ∞) = ∅ := by simp [hemp]
        rw [himg, sInf_empty, top_le_iff] at hle
        exact absurd hle (ENat.natCast_ne_top t)
      let s₀ : ℕ := sInf S
      have hs₀_mem : s₀ ∈ S := Nat.sInf_mem hSne
      have hs₀_le : (s₀ : ℕ∞) ≤ sInf ((↑) '' S : Set ℕ∞) := by
        refine le_sInf ?_
        rintro x ⟨s, hs, rfl⟩
        exact_mod_cast Nat.sInf_le hs
      have hs₀_t : s₀ ≤ t := Nat.cast_le.mp (hs₀_le.trans hle)
      exact ⟨s₀, ⟨hs₀_mem.1, hs₀_t⟩, hs₀_mem.2⟩
    · rintro ⟨s, ⟨hs1, hst⟩, hsi⟩
      rw [paBirthTime_def]
      have hmem : (s : ℕ∞) ∈ ((↑) '' {s : ℕ | 1 ≤ s ∧ i ≤ paVertexCount s ω} : Set ℕ∞) :=
        ⟨s, ⟨hs1, hsi⟩, rfl⟩
      exact (sInf_le hmem).trans (by exact_mod_cast hst)
  rw [hset]
  refine Finset.measurableSet_biUnion (Finset.Icc 1 t) fun s hs ↦ ?_
  have hsn : s - 1 ≤ n := by rw [Finset.mem_Icc] at hs; omega
  exact (measurable_paVertexCount hsn) (MeasurableSet.of_discrete (s := {m : ℕ | i ≤ m}))

lemma measurableSet_paBirthTime_eq {i t n : ℕ} (ht : t - 1 ≤ n) (ht1 : 1 ≤ t) :
    MeasurableSet[paFiltration n] {ω : PAOmega | paBirthTime i ω = (t : ℕ∞)} := by
  by_cases h1 : t = 1
  · subst h1
    have hset : {ω : PAOmega | paBirthTime i ω = ((1 : ℕ) : ℕ∞)} =
        {ω : PAOmega | paBirthTime i ω ≤ ((1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h.le, fun h ↦ le_antisymm h ?_⟩
      rw [paBirthTime_def]
      refine le_sInf ?_
      rintro x ⟨s, ⟨hs1, _⟩, rfl⟩
      exact_mod_cast hs1
    rw [hset]
    exact measurableSet_paBirthTime_le ht ht1
  · have ht2 : 2 ≤ t := by omega
    have hset : {ω : PAOmega | paBirthTime i ω = (t : ℕ∞)} =
        {ω : PAOmega | paBirthTime i ω ≤ (t : ℕ∞)} \
          {ω : PAOmega | paBirthTime i ω ≤ ((t - 1 : ℕ) : ℕ∞)} := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨h.le, fun hle ↦ ?_⟩
        rw [h] at hle
        have hnat : t ≤ t - 1 := Nat.cast_le.mp hle
        omega
      · rintro ⟨hle, hnot⟩
        refine le_antisymm hle ?_
        by_contra hlt
        push Not at hlt
        cases hbt : paBirthTime i ω with
        | top => simp [hbt] at hlt
        | coe k =>
          rw [hbt] at hlt
          have hk : k < t := Nat.cast_lt.mp hlt
          exact hnot (by rw [hbt]; exact_mod_cast (by omega : k ≤ t - 1))
    rw [hset]
    exact (measurableSet_paBirthTime_le ht ht1).diff
      (measurableSet_paBirthTime_le (by omega) (by omega))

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

/-- History-dependent one-step conditional expectation formula for `paLaw f` given
`paFiltration n`. -/
theorem condExp_paLaw_step_hist (f : ℝ → ℝ) (n : ℕ)
    (Φ : PAOmega → PAState (n + 1) → ℝ)
    (hΦ_meas : ∀ s', Measurable[paFiltration n] (fun ω ↦ Φ ω s'))
    (hΦ_int : ∀ s', Integrable (fun ω ↦ Φ ω s') (paLaw f)) :
    (paLaw f)[fun ω ↦ Φ ω (ω (n + 1)) | paFiltration n] =ᵐ[paLaw f]
      fun ω ↦ ∫ s', Φ ω s' ∂(paStepMeasure f n (ω n)) := by
  let ind : PAState (n + 1) → PAOmega → ℝ := fun s' ω ↦ if ω (n + 1) = s' then 1 else 0
  have hind_meas : ∀ s', Measurable (ind s') := fun s' ↦
    (Measurable.of_discrete (f := fun x : PAState (n + 1) ↦ if x = s' then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (n + 1))
  have hind_int : ∀ s', Integrable (ind s') (paLaw f) := fun s' ↦
    Integrable.of_bound (hind_meas s').aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [ind]; split_ifs <;> norm_num)
  have hprod_int : ∀ s', Integrable (fun ω ↦ Φ ω s' * ind s' ω) (paLaw f) := fun s' ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ Φ ω s' * ind s' ω) (paLaw f) :=
      (((hΦ_meas s').mono (paFiltration.le n) le_rfl).stronglyMeasurable.mul
        (hind_meas s').stronglyMeasurable).aestronglyMeasurable
    refine (hΦ_int s').mono hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 : |ind s' ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hdecomp : (fun ω ↦ Φ ω (ω (n + 1))) =
      fun ω ↦ ∑ s' : PAState (n + 1), Φ ω s' * ind s' ω := by
    ext ω
    simp [ind]
  have hsum := condExp_finset_sum_paLaw f n Finset.univ
    (fun s' ω ↦ Φ ω s' * ind s' ω) (fun s' _ ↦ hprod_int s')
  have hterm : ∀ s' : PAState (n + 1),
      (paLaw f)[fun ω ↦ Φ ω s' * ind s' ω | paFiltration n] =ᵐ[paLaw f]
        fun ω ↦ Φ ω s' * ∫ s'', (if s'' = s' then (1 : ℝ) else 0) ∂(paStepMeasure f n (ω n)) := by
    intro s'
    have hmul := condExp_mul_of_stronglyMeasurable_left (m := paFiltration n)
      (hΦ_meas s').stronglyMeasurable (hprod_int s') (hind_int s')
    have hstep := condExp_paLaw_step f n (fun _ s'' ↦ if s'' = s' then (1 : ℝ) else 0)
    filter_upwards [hmul, hstep] with ω h1 h2
    change (paLaw f)[(fun ω' ↦ Φ ω' s') * ind s' | paFiltration n] ω = _
    rw [h1, Pi.mul_apply]
    exact congrArg (Φ ω s' * ·) h2
  have hall : ∀ᵐ ω ∂(paLaw f), ∀ s' ∈ (Finset.univ : Finset (PAState (n + 1))),
      (paLaw f)[fun ω' ↦ Φ ω' s' * ind s' ω' | paFiltration n] ω =
        Φ ω s' * ∫ s'', (if s'' = s' then (1 : ℝ) else 0) ∂(paStepMeasure f n (ω n)) :=
    (Filter.eventually_all_finset Finset.univ).mpr fun s' _ ↦ hterm s'
  filter_upwards [hsum, hall] with ω h1 h2
  rw [hdecomp, h1]
  calc ∑ s' : PAState (n + 1),
        (paLaw f)[fun ω' ↦ Φ ω' s' * ind s' ω' | paFiltration n] ω
      = ∑ s' : PAState (n + 1),
          Φ ω s' * ∫ s'', (if s'' = s' then (1 : ℝ) else 0) ∂(paStepMeasure f n (ω n)) :=
        Finset.sum_congr rfl fun s' hs' ↦ h2 s' hs'
    _ = ∑ s' : PAState (n + 1),
          ∫ s'', Φ ω s' * (if s'' = s' then (1 : ℝ) else 0) ∂(paStepMeasure f n (ω n)) := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [integral_const_mul]
    _ = ∫ s'', (∑ s' : PAState (n + 1),
          Φ ω s' * (if s'' = s' then (1 : ℝ) else 0)) ∂(paStepMeasure f n (ω n)) :=
        (integral_finset_sum_finite Finset.univ _ fun _ _ ↦ Integrable.of_finite).symm
    _ = ∫ s'', Φ ω s'' ∂(paStepMeasure f n (ω n)) := by
        refine integral_congr_ae (ae_of_all _ fun s'' ↦ ?_)
        simp

end Papers.arxiv_2103_16708
