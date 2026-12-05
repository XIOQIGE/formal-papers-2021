module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.IterationCounting
public import Papers.arxiv_2102_12016.RSDFOGNTrajectories

/-!
# Certified RSDFO Iteration Sets, Invariants, and Counting Lemmas

Lifts the iteration classification sets (`eq_35`), trajectory invariants, and Section 2.3 counting
lemmas (``–``) from `IsRSDFOTrajectory` to
arbitrary certified trajectories `IsCertifiedRSDFOTrajectory P f cert x₀ traj` assuming only
one-way soundness `cert k → IsQFullyLinear`, of Cartis and Roberts (`arXiv:2102.12016`).

## Main declarations

- **Certified sets & partition API**: `certCritSet`, `certSafetySet`, `certVerySuccSet`,
  `certSuccSet`, `certUnsuccSet`, `certLinearSet`, `certNonLinearSet`, `mem_cert*Set_iff`,
  `certVerySuccSet_subset_certSuccSet`, `cert*Set_subset_range`,
  `certCrit_union_certSafety_union_certSucc_union_certUnsucc`,
  `card_certCritSet_add_certSafetySet_add_certSuccSet_add_certUnsuccSet`,
  `disjoint_certLinearSet_certNonLinearSet`, `certLinearSet_union_certNonLinearSet`,
  `card_certLinearSet_add_certNonLinearSet`.
- **Certified trajectory invariants**: `IsCertifiedRSDFOTrajectory.checkModel_zero`,
  `checkModel_succ_false_of_checkModel`, `x_eq_Q_eq_delta_le_of_checkModel_succ`,
  `isWellAligned_succ_iff_of_checkModel_succ`, `mem_reuseSet_imp_pos`,
  `mem_reuseSet_imp_mem_certLinearSet`, `mem_reuseSet_succ_mem_resampleSet`,
  `checkModel_succ_eq_false_iff`, `mem_certNonLinearSet_sdiff_certVerySuccSet_succ_mem_reuseSet`.
- **Certified counting lemmas**: `cert_card_aligned_inter_largeDelta_inter_succ_le`,
  `cert_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero`,
  `cert_card_largeDelta_sdiff_succ_le`, `cert_card_smallDelta_inter_verySucc_le`,
  `cert_card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le`.
-/

open scoped Matrix.Norms.L2Operator
namespace Papers.arxiv_2102_12016

/-! ### Certified Iteration Sets and Invariants -/
section CertifiedSets
private noncomputable def cR (p : ℕ → Prop) (K : ℕ) : Finset ℕ :=
  @Finset.filter ℕ p (Classical.decPred p) (Finset.range (K + 1))
private lemma mem_cR (p : ℕ → Prop) (K k : ℕ) : k ∈ cR p K ↔ k ≤ K ∧ p k := by simp [cR]
private lemma cR_sub (p : ℕ → Prop) (K : ℕ) : cR p K ⊆ Finset.range (K + 1) :=
  @Finset.filter_subset ℕ p (Classical.decPred p) (Finset.range (K + 1))
private lemma cR_disj {p q : ℕ → Prop} (K : ℕ) (h : ∀ k ≤ K, p k → ¬ q k) :
    Disjoint (cR p K) (cR q K) := Finset.disjoint_left.mpr fun k hp hq ↦
  let h1 := (mem_cR p K k).mp hp; h k h1.1 h1.2 ((mem_cR q K k).mp hq).2

public section
section SetDefs
variable {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ) (cert : ℕ → Prop)
  (traj : ℕ → RSDFOState n p) (K k : ℕ)
/-- Certified criticality iterations `C_cert ⊆ {0, ..., K}`. -/
noncomputable def certCritSet : Finset ℕ :=
  cR (fun j ↦ IsCriticalityCondition P (traj j).mHat (traj j).Δ (cert j)) K
/-- Certified safety-step iterations `F_cert ⊆ {0, ..., K}`. -/
noncomputable def certSafetySet : Finset ℕ := cR (fun j ↦ ¬ IsCriticalityCondition P
  (traj j).mHat (traj j).Δ (cert j) ∧ ‖(traj j).sHat‖ < P.βF * (traj j).Δ) K
/-- Certified very successful iterations `VS_cert ⊆ {0, ..., K}` (`ρ_j ≥ η₂`). -/
noncomputable def certVerySuccSet : Finset ℕ := cR (fun j ↦ ¬ IsCriticalityCondition P
  (traj j).mHat (traj j).Δ (cert j) ∧ P.βF * (traj j).Δ ≤ ‖(traj j).sHat‖ ∧
  P.η₂ ≤ rsdfoRatio f (traj j).Q (traj j).x (traj j).mHat (traj j).sHat) K
/-- Certified successful iterations `S_cert ⊆ {0, ..., K}` (ratio step accepted). -/
noncomputable def certSuccSet : Finset ℕ := cR (fun j ↦ ¬ IsCriticalityCondition P (traj j).mHat
  (traj j).Δ (cert j) ∧ P.βF * (traj j).Δ ≤ ‖(traj j).sHat‖ ∧
  (P.η₂ ≤ rsdfoRatio f (traj j).Q (traj j).x (traj j).mHat (traj j).sHat ∨
    (P.η₁ ≤ rsdfoRatio f (traj j).Q (traj j).x (traj j).mHat (traj j).sHat ∧ cert j))) K
/-- Certified unsuccessful iterations `U_cert ⊆ {0, ..., K}` (ratio step rejected). -/
noncomputable def certUnsuccSet : Finset ℕ := cR (fun j ↦ ¬ IsCriticalityCondition P (traj j).mHat
  (traj j).Δ (cert j) ∧ P.βF * (traj j).Δ ≤ ‖(traj j).sHat‖ ∧
  ¬ (P.η₂ ≤ rsdfoRatio f (traj j).Q (traj j).x (traj j).mHat (traj j).sHat ∨
    (P.η₁ ≤ rsdfoRatio f (traj j).Q (traj j).x (traj j).mHat (traj j).sHat ∧ cert j))) K
/-- Certified model iterations `L_cert ⊆ {0, ..., K}` (`cert j`). -/
noncomputable def certLinearSet : Finset ℕ := cR cert K
/-- Uncertified model iterations `L_certᶜ ⊆ {0, ..., K}` (`¬ cert j`). -/
noncomputable def certNonLinearSet : Finset ℕ := cR (fun j ↦ ¬ cert j) K

@[simp, grind =] theorem mem_certCritSet_iff : k ∈ certCritSet P cert traj K ↔
    k ≤ K ∧ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) := mem_cR _ K k
@[simp, grind =] theorem mem_certSafetySet_iff : k ∈ certSafetySet P cert traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) ∧
      ‖(traj k).sHat‖ < P.βF * (traj k).Δ := mem_cR _ K k
@[simp, grind =] theorem mem_certVerySuccSet_iff : k ∈ certVerySuccSet P f cert traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat := mem_cR _ K k
@[simp, grind =] theorem mem_certSuccSet_iff : k ∈ certSuccSet P f cert traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
        (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧ cert k)) :=
  mem_cR _ K k
@[simp, grind =] theorem mem_certUnsuccSet_iff : k ∈ certUnsuccSet P f cert traj K ↔ k ≤ K ∧
    ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) ∧
      P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
      ¬ (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
        (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧ cert k)) :=
  mem_cR _ K k
@[simp, grind =] theorem mem_certLinearSet_iff :
    k ∈ certLinearSet cert K ↔ k ≤ K ∧ cert k := mem_cR _ K k
@[simp, grind =] theorem mem_certNonLinearSet_iff :
    k ∈ certNonLinearSet cert K ↔ k ≤ K ∧ ¬ cert k := mem_cR _ K k

theorem certVerySuccSet_subset_certSuccSet :
    certVerySuccSet P f cert traj K ⊆ certSuccSet P f cert traj K := fun _ h ↦
  let h := (mem_certVerySuccSet_iff P f cert traj K _).mp h
  (mem_certSuccSet_iff P f cert traj K _).mpr ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩
theorem certCritSet_subset_range : certCritSet P cert traj K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certSafetySet_subset_range :
    certSafetySet P cert traj K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certVerySuccSet_subset_range :
    certVerySuccSet P f cert traj K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certSuccSet_subset_range : certSuccSet P f cert traj K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certUnsuccSet_subset_range :
    certUnsuccSet P f cert traj K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certLinearSet_subset_range : certLinearSet cert K ⊆ Finset.range (K + 1) := cR_sub _ K
theorem certNonLinearSet_subset_range :
    certNonLinearSet cert K ⊆ Finset.range (K + 1) := cR_sub _ K

theorem certCrit_union_certSafety_union_certSucc_union_certUnsucc :
    certCritSet P cert traj K ∪ certSafetySet P cert traj K ∪
      certSuccSet P f cert traj K ∪ certUnsuccSet P f cert traj K = Finset.range (K + 1) := by
  classical
  ext j; simp only [Finset.mem_union, mem_certCritSet_iff, mem_certSafetySet_iff,
    mem_certSuccSet_iff, mem_certUnsuccSet_iff, Finset.mem_range, Nat.lt_succ_iff]
  have := lt_or_ge ‖(traj j).sHat‖ (P.βF * (traj j).Δ); tauto
theorem card_certCritSet_add_certSafetySet_add_certSuccSet_add_certUnsuccSet :
    (certCritSet P cert traj K).card + (certSafetySet P cert traj K).card +
      (certSuccSet P f cert traj K).card + (certUnsuccSet P f cert traj K).card = K + 1 := by
  have hc := congrArg Finset.card
    (certCrit_union_certSafety_union_certSucc_union_certUnsucc P f cert traj K)
  dsimp only [certCritSet, certSafetySet, certSuccSet, certUnsuccSet] at hc ⊢
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨cR_disj K fun _ _ hc hu ↦ hu.1 hc,
        cR_disj K fun _ _ hs hu ↦ not_lt_of_ge hu.2.1 hs.2⟩,
      cR_disj K fun _ _ hsu hu ↦ hu.2.2 hsu.2.2⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨cR_disj K fun _ _ hc hs ↦ hs.1 hc, cR_disj K fun _ _ hs hsu ↦ not_lt_of_ge hsu.2.1 hs.2⟩),
    Finset.card_union_of_disjoint (cR_disj K fun _ _ hc hs ↦ hs.1 hc), Finset.card_range] at hc
theorem disjoint_certLinearSet_certNonLinearSet :
    Disjoint (certLinearSet cert K) (certNonLinearSet cert K) := cR_disj K fun _ _ h hn ↦ hn h
theorem certLinearSet_union_certNonLinearSet :
    certLinearSet cert K ∪ certNonLinearSet cert K = Finset.range (K + 1) := by
  ext j; simp only [Finset.mem_union, mem_certLinearSet_iff, mem_certNonLinearSet_iff,
    Finset.mem_range, Nat.lt_succ_iff]; tauto
theorem card_certLinearSet_add_certNonLinearSet :
    (certLinearSet cert K).card + (certNonLinearSet cert K).card = K + 1 := by
  have hc := congrArg Finset.card (certLinearSet_union_certNonLinearSet cert K)
  rwa [Finset.card_union_of_disjoint (disjoint_certLinearSet_certNonLinearSet cert K),
    Finset.card_range] at hc
end SetDefs
end

private lemma certStep_cm {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : Prop} {st stNext : RSDFOState n p} (h : IsCertifiedRSDFOStep P f cert st stNext)
    (hc : stNext.checkModel = true) : stNext.x = st.x ∧ ¬ cert ∧ (stNext.Δ = P.γC * st.Δ ∨
      stNext.Δ = P.γF * st.Δ ∨ stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) := by
  classical
  rcases (isCertifiedRSDFOStep_def P f cert st stNext).mp h with ⟨_, _, _, _, _, _, hC, hF, hr⟩
  by_cases hc1 : IsCriticalityCondition P st.mHat st.Δ cert
  · rcases hC hc1 with ⟨hx, hΔ, hcm⟩; exact ⟨hx, hcm.mp hc, Or.inl hΔ⟩
  · by_cases hf1 : ‖st.sHat‖ < P.βF * st.Δ
    · rcases hF hc1 hf1 with ⟨hx, hΔ, hcm⟩; exact ⟨hx, hcm.mp hc, Or.inr (Or.inl hΔ)⟩
    · have r := hr hc1 (not_lt.mp hf1); have c := r.2.2.2.2.2.mp hc
      exact ⟨r.2.1 fun ha ↦ ha.elim (not_le_of_gt c.1) fun ⟨_, hl⟩ ↦ c.2 hl, c.2, Or.inr (Or.inr
        (r.2.2.2.2.1 fun ha ↦ ha.elim (not_le_of_gt c.1) fun ⟨_, hl⟩ ↦ c.2 hl))⟩

public section
section Invariants
variable {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop}
  {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}

theorem IsCertifiedRSDFOTrajectory.checkModel_zero
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) : (traj 0).checkModel = false := ht.2.2.1
theorem IsCertifiedRSDFOTrajectory.checkModel_succ_false_of_checkModel
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {k : ℕ} (hc : (traj k).checkModel = true) :
    (traj (k + 1)).checkModel = false := by
  by_contra h; exact (certStep_cm (ht.2.2.2 k) (Bool.eq_true_of_not_eq_false h)).2.1
    ((ht.2.2.2 k).2.2.2.2.1 hc)
theorem IsCertifiedRSDFOTrajectory.x_eq_Q_eq_delta_le_of_checkModel_succ (hP : P.IsAdmissible)
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {k : ℕ}
    (hc : (traj (k + 1)).checkModel = true) : (traj (k + 1)).x = (traj k).x ∧
      (traj (k + 1)).Q = (traj k).Q ∧ (traj (k + 1)).Δ ≤ (traj k).Δ := by
  have c := certStep_cm (ht.2.2.2 k) hc; have hΔ := (ht.delta_bounds hP k).1.le
  refine ⟨c.1, (ht.2.2.2 k).2.2.2.2.2.1 hc, ?_⟩
  rcases c.2.2 with h1 | h1 | h1 <;> rw [h1]
  · exact mul_le_of_le_one_left hΔ hP.γC_lt_one.le
  · exact mul_le_of_le_one_left hΔ hP.γF_lt_one.le
  · exact (min_le_left _ _).trans (mul_le_of_le_one_left hΔ hP.γdec_lt_one.le)
theorem IsCertifiedRSDFOTrajectory.isWellAligned_succ_iff_of_checkModel_succ
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {k : ℕ}
    (hc : (traj (k + 1)).checkModel = true) : IsWellAligned P.αQ f (traj (k + 1)).Q
      (traj (k + 1)).x ↔ IsWellAligned P.αQ f (traj k).Q (traj k).x := by
  rw [(ht.2.2.2 k).2.2.2.2.2.1 hc, (certStep_cm (ht.2.2.2 k) hc).1]
theorem IsCertifiedRSDFOTrajectory.mem_reuseSet_imp_pos
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd ((mem_reuseSet_iff traj K 0).mp hk).2 (by rw [ht.checkModel_zero]; decide)
  · exact h
theorem IsCertifiedRSDFOTrajectory.mem_reuseSet_imp_mem_certLinearSet
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K) :
    k ∈ certLinearSet cert K :=
  let h := (mem_reuseSet_iff traj K k).mp hk
  (mem_certLinearSet_iff cert K k).mpr ⟨h.1, (ht.2.2.2 k).2.2.2.2.1 h.2⟩
theorem IsCertifiedRSDFOTrajectory.mem_reuseSet_succ_mem_resampleSet
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {K k : ℕ} (hk : k ∈ reuseSet traj K)
    (hk1 : k + 1 ≤ K) : k + 1 ∈ resampleSet traj K :=
  (mem_resampleSet_iff traj K (k + 1)).mpr
    ⟨hk1, ht.checkModel_succ_false_of_checkModel ((mem_reuseSet_iff traj K k).mp hk).2⟩
/-- Deterministic characterization of `(traj (k + 1)).checkModel = false`. -/
theorem IsCertifiedRSDFOTrajectory.checkModel_succ_eq_false_iff
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (k : ℕ) :
    (traj (k + 1)).checkModel = false ↔ cert k ∨
      (¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k) ∧
        P.βF * (traj k).Δ ≤ ‖(traj k).sHat‖ ∧
        P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat) := by
  classical
  rcases (isCertifiedRSDFOStep_def P f (cert k) (traj k) (traj (k + 1))).mp (ht.2.2.2 k) with
    ⟨_, _, _, _, _, _, hC, hF, hr⟩
  rw [← Bool.not_eq_true]
  by_cases hc : IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k)
  · rw [(hC hc).2.2, not_not]; exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd hc h'.1⟩
  · by_cases hf : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · rw [(hF hc hf).2.2, not_not]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.2.1 (not_le_of_gt hf)⟩
    · have hs := not_lt.mp hf; rw [(hr hc hs).2.2.2.2.2, not_and_or, not_lt, not_not, or_comm]
      exact ⟨fun h ↦ h.imp id fun h2 ↦ ⟨hc, hs, h2⟩, fun h ↦ h.imp id fun h2 ↦ h2.2.2⟩
theorem IsCertifiedRSDFOTrajectory.mem_certNonLinearSet_sdiff_certVerySuccSet_succ_mem_reuseSet
    (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {K k : ℕ}
    (hk : k ∈ certNonLinearSet cert K \ certVerySuccSet P f cert traj K) (hk1 : k + 1 ≤ K) :
    k + 1 ∈ reuseSet traj K := by
  rw [Finset.mem_sdiff, mem_certNonLinearSet_iff] at hk
  refine (mem_reuseSet_iff traj K (k + 1)).mpr ⟨hk1, Bool.eq_true_of_not_eq_false fun hf ↦ ?_⟩
  exact ((ht.checkModel_succ_eq_false_iff k).mp hf).elim hk.1.2 fun hv ↦
    hk.2 ((mem_certVerySuccSet_iff P f cert traj K k).mpr ⟨hk.1.1, hv⟩)
end Invariants
end
end CertifiedSets

/-! ### Certified Counting Lemmas (``–``) -/
section CertifiedCountingLemmas
private lemma not_crit_fl {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {mHat : ReducedQuadModel p} {cert : Prop} (hs : cert → IsQFullyLinear f Q x Δ P.κef P.κeg mHat)
    (hnc : ¬ IsCriticalityCondition P mHat Δ cert) :
    ¬ IsCriticalityCondition P mHat Δ (IsQFullyLinear f Q x Δ P.κef P.κeg mHat) :=
  (not_isCriticalityCondition_iff ..).mpr
    (((not_isCriticalityCondition_iff ..).mp hnc).imp id fun ⟨hμ, hc⟩ ↦ ⟨hμ, hs hc⟩)
private lemma log_le_add_log {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (h : x ≤ c * y) :
    Real.log x ≤ Real.log y + Real.log c := by
  rw [add_comm, ← Real.log_mul hc.ne' hy.ne']; exact Real.log_le_log hx h
private lemma neg_log_le {x y c : ℝ} (hy : 0 < y) (hc : 0 < c) (h : c * y ≤ x) :
    -Real.log x ≤ -Real.log y - Real.log c := by
  have := Real.log_le_log (mul_pos hc hy) h; rw [Real.log_mul hc.ne' hy.ne'] at this; linarith
private lemma max_pot_le {A₁ A₂ : Finset ℕ} {K : ℕ} {a b t : ℝ} {u : ℕ → ℝ}
    (hA₁ : A₁ ⊆ Finset.range (K + 1)) (hA₂ : A₂ ⊆ Finset.range (K + 1)) (hdisj : Disjoint A₁ A₂)
    (ha : 0 ≤ a) (h1 : ∀ k ∈ A₁, u (k + 1) ≤ u k + a)
    (h2 : ∀ k ∈ A₂, u (k + 1) ≤ u k - b ∧ t ≤ u k - b)
    (h3 : ∀ k ≤ K, k ∉ A₁ → k ∉ A₂ → u (k + 1) ≤ t) :
    (A₂.card : ℝ) * b ≤ (A₁.card : ℝ) * a + (max (u 0) t - t) := by
  classical
  let Φ : ℕ → ℝ := fun k ↦ max (u k) t
  have hst : ∀ k ∈ Finset.range (K + 1),
      Φ (k + 1) - Φ k ≤ (if k ∈ A₁ then a else 0) - (if k ∈ A₂ then b else 0) := fun k hk ↦ by
    have hkK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk1 : k ∈ A₁
    · have hk2 := Finset.disjoint_left.mp hdisj hk1; simp only [hk1, hk2, ↓reduceIte, sub_zero, Φ]
      linarith [max_le ((h1 k hk1).trans (add_le_add_left (le_max_left (u k) t) a))
        (le_add_of_le_of_nonneg (le_max_right (u k) t) ha)]
    · by_cases hk2 : k ∈ A₂
      · simp only [hk1, hk2, ↓reduceIte, zero_sub, Φ]; rcases h2 k hk2 with ⟨hu, ht⟩
        linarith [max_le (hu.trans (sub_le_sub_right (le_max_left (u k) t) b))
          (ht.trans (sub_le_sub_right (le_max_left (u k) t) b))]
      · simp only [hk1, hk2, ↓reduceIte, sub_zero, Φ, max_eq_right (h3 k hkK hk1 hk2)]
        linarith [le_max_right (u k) t]
  have hsum : Φ (K + 1) - Φ 0 ≤ (A₁.card : ℝ) * a - (A₂.card : ℝ) * b :=
    ((Finset.sum_range_sub Φ (K + 1)).symm.trans_le (Finset.sum_le_sum hst)).trans_eq (by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hA₁, Finset.inter_eq_right.mpr hA₂]; simp [nsmul_eq_mul])
  linarith [le_max_right (u (K + 1)) t]
private lemma cert_delta_bounds {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (ht : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {K k : ℕ}
    (hk : k ≤ K) :
    (k ∈ certSuccSet P f cert traj K → (traj (k + 1)).Δ ≤ P.γincBar * (traj k).Δ) ∧
    (k ∉ certSuccSet P f cert traj K →
      (traj (k + 1)).Δ ≤ P.γmax * (traj k).Δ ∧ P.γmin * (traj k).Δ ≤ (traj (k + 1)).Δ) ∧
    (k ∈ certVerySuccSet P f cert traj K → min (P.γinc * (traj k).Δ) P.Δmax ≤ (traj (k + 1)).Δ) ∧
    (k ∉ certVerySuccSet P f cert traj K → P.γmin * (traj k).Δ ≤ (traj (k + 1)).Δ) := by
  classical
  have hst := ht.2.2.2 k; have hΔ := (ht.delta_bounds hP k).1
  have hsu := (isCertifiedRSDFOStep_def P f (cert k) (traj k) (traj (k + 1))).mp hst
  have hnotS : k ∉ certSuccSet P f cert traj K →
      (traj (k + 1)).Δ ≤ P.γmax * (traj k).Δ ∧ P.γmin * (traj k).Δ ≤ (traj (k + 1)).Δ := by
    intro hnS; by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k)
    · rw [(hsu.2.2.2.2.2.2.1 hC).2.1]
      exact ⟨mul_le_mul_of_nonneg_right P.γC_le_γmax hΔ.le,
        mul_le_mul_of_nonneg_right P.γmin_le_γC hΔ.le⟩
    · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
      · rw [(hsu.2.2.2.2.2.2.2.1 hC hF).2.1]
        exact ⟨mul_le_mul_of_nonneg_right P.γF_le_γmax hΔ.le,
          mul_le_mul_of_nonneg_right P.γmin_le_γF hΔ.le⟩
      · have hβ := not_lt.mp hF
        rw [(hsu.2.2.2.2.2.2.2.2 hC hβ).2.2.2.2.1 fun ha ↦
          hnS ((mem_certSuccSet_iff P f cert traj K k).mpr ⟨hk, hC, hβ, ha⟩)]
        exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right P.γdec_le_γmax hΔ.le),
          le_min (mul_le_mul_of_nonneg_right P.γmin_le_γdec hΔ.le)
            ((mul_le_mul_of_nonneg_right P.γmin_le_βF hΔ.le).trans hβ)⟩
  refine ⟨fun hkS ↦ ?_, hnotS, fun hkVS ↦ ?_, fun hnVS ↦ ?_⟩
  · rcases (mem_certSuccSet_iff P f cert traj K k).mp hkS with ⟨_, hnc, hβ, hacc⟩
    have hr := hsu.2.2.2.2.2.2.2.2 hnc hβ
    by_cases h2 : P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
    · rw [hr.2.2.1 h2]; exact (min_le_left _ _).trans (max_le
        (mul_le_mul_of_nonneg_right hP.γinc_le_γincBar hΔ.le)
        (mul_le_mul_of_nonneg_left hst.2.2.2.1.norm_le hP.γincBar_pos.le))
    · rcases hacc with h2' | ⟨h1, hc⟩
      · exact absurd h2' h2
      · rw [hr.2.2.2.1 h1 (lt_of_not_ge h2) hc]; exact (max_le
          (mul_le_of_le_one_left hΔ.le hP.γdec_lt_one.le) hst.2.2.2.1.norm_le).trans
          (le_mul_of_one_le_left hΔ.le hP.one_lt_γincBar.le)
  · rcases (mem_certVerySuccSet_iff P f cert traj K k).mp hkVS with ⟨_, hnc, hβ, hρ₂⟩
    rw [(hsu.2.2.2.2.2.2.2.2 hnc hβ).2.2.1 hρ₂]; exact min_le_min (le_max_left _ _) le_rfl
  · by_cases hkS : k ∈ certSuccSet P f cert traj K
    · rcases (mem_certSuccSet_iff P f cert traj K k).mp hkS with ⟨_, hnc, hβ, h2 | ⟨h1, hc⟩⟩
      · exact absurd ((mem_certVerySuccSet_iff P f cert traj K k).mpr ⟨hk, hnc, hβ, h2⟩) hnVS
      · rw [(hsu.2.2.2.2.2.2.2.2 hnc hβ).2.2.2.1 h1 (not_le.mp fun h2 ↦
          hnVS ((mem_certVerySuccSet_iff P f cert traj K k).mpr ⟨hk, hnc, hβ, h2⟩)) hc]
        exact (mul_le_mul_of_nonneg_right P.γmin_le_γdec hΔ.le).trans (le_max_left _ _)
    · exact (hnotS hkS).2

public section
/-- **Certified successful step bound (``)**: under one-way soundness
`cert k → IsQFullyLinear`, if `ε ≤ ‖∇ f(x_k)‖` for `k ≤ K`, then `#(A ∩ D(Δ) ∩ S) ≤ φ(Δ, ε)`. -/
theorem cert_card_aligned_inter_largeDelta_inter_succ_le {n p : ℕ} {P : RSDFOParams}
    (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
    {cert : ℕ → Prop} {traj : ℕ → RSDFOState n p}
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    {K : ℕ} (hsound : ∀ k ≤ K, cert k →
      IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ certSuccSet P f cert traj K).card : ℝ) ≤
      phiConst P (f x₀) flow Δ ε := by
  set I := alignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ certSuccSet P f cert traj K
  have heG := epsG_pos hP hε; have hmn := lt_min (div_pos heG hP.κH_pos) hΔ
  set c := P.η₁ * P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ
  have hdec : ∀ k ∈ I, c ≤ f (traj k).x - f (traj (k + 1)).x := fun k hk ↦ by
    simp only [I, Finset.mem_inter, mem_alignedSet_iff, mem_largeDeltaSet_iff,
      mem_certSuccSet_iff] at hk
    rcases hk with ⟨⟨⟨hkK, ha⟩, ⟨_, hΔk⟩⟩, ⟨_, hnc, hβ, hacc⟩⟩; have hst := htraj.2.2.2 k
    have hg := norm_gradHat_ge_epsG hP (htraj.delta_bounds hP k).1.le
      (not_crit_fl (hsound k hkK) hnc) ha (hgrad k hkK)
    have hpr : P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ ≤
        (traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hP.c₁_pos.le) hmn.le).trans
        ((mul_le_mul_of_nonneg_left (le_min ((min_le_right _ _).trans hΔk)
          ((min_le_left _ _).trans ((div_le_div_of_nonneg_right hg hP.κH_pos.le).trans
            (div_le_div_of_nonneg_left (heG.le.trans hg) (zero_lt_one.trans_le (le_max_right _ _))
              (max_le hst.2.2.1 hP.one_le_κH)))))
          (mul_nonneg hP.c₁_pos.le (norm_nonneg _))).trans hst.2.2.2.1.reduction_ge)
    have hfr : P.η₁ * ((traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat) ≤
        f (traj k).x - f (traj (k + 1)).x := by
      rw [(((isCertifiedRSDFOStep_def P f (cert k) (traj k) (traj (k + 1))).mp
        hst).2.2.2.2.2.2.2.2 hnc hβ).1 hacc]
      exact mul_le_sub_of_le_rsdfoRatio ((mul_pos (mul_pos hP.c₁_pos heG) hmn).trans_le hpr)
        (hacc.elim (le_trans hP.η₁_le_η₂) And.left)
    exact (le_of_eq (by ring : c = P.η₁ * (P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ))).trans
      ((mul_le_mul_of_nonneg_left hpr hP.η₁_pos.le).trans hfr)
  have hsum : (I.card : ℝ) * c ≤ f x₀ - flow :=
    ((by simp [nsmul_eq_mul] : (I.card : ℝ) * c = ∑ _ ∈ I, c).trans_le
      (Finset.sum_le_sum hdec)).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans
      Finset.inter_subset_right (certSuccSet_subset_range P f cert traj K)) fun k _ _ ↦
      sub_nonneg.mpr (htraj.f_succ_le hP k)).trans ((Finset.sum_range_sub' (fun k ↦ f (traj k).x)
      (K + 1)).trans_le (by rw [htraj.1]; exact sub_le_sub_left (hf.flow_le (traj (K + 1)).x) _)))
  rw [phiConst_def]
  exact (le_div_iff₀ (mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) heG) hmn)).mpr hsum

/-- **Certified small-radius linear steps (``)**: under soundness
`cert k → IsQFullyLinear`, `β_F ≤ c₂`, `Δ ≤ Δ*(ε)`, and `ε ≤ ‖∇ f(x_k)‖`, every well-aligned
certified iteration with `Δ_k < Δ` is very successful. -/
theorem cert_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero {n p : ℕ}
    {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (hβ : P.βF ≤ c2Const P)
    {Δ ε : ℝ} (hΔ_le : Δ ≤ deltaStar P ε) {K : ℕ}
    (hsound : ∀ k ≤ K, cert k →
      IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certLinearSet cert K) \
      certVerySuccSet P f cert traj K).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro k hk
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
    mem_certLinearSet_iff, mem_certVerySuccSet_iff] at hk
  rcases hk with ⟨⟨⟨⟨hkK, ha⟩, ⟨_, hΔk⟩⟩, ⟨_, hcert⟩⟩, hnotVS⟩
  have hΔp := (htraj.delta_bounds hP k).1; have hlin := hsound k hkK hcert
  have hΔs : (traj k).Δ < deltaStar P ε := lt_of_lt_of_le hΔk hΔ_le
  by_cases hcrit : IsCriticalityCondition P (traj k).mHat (traj k).Δ (cert k)
  · have hμ := ((isCriticalityCondition_iff ..).mp hcrit).2.resolve_right (not_not.mpr hcert)
    have hlow : P.αQ * ε ≤ P.κeg * (traj k).Δ + ‖(traj k).mHat.gradHat‖ :=
      (mul_le_mul_of_nonneg_left (hgrad k hkK) hP.αQ_pos.le).trans (ha.le.trans
        ((norm_le_norm_sub_add _ _).trans
          (add_le_add (hlin.norm_transpose_grad_sub_gradHat_le hΔp.le) le_rfl)))
    have hden : 0 < P.κeg + P.μ⁻¹ := add_pos_of_nonneg_of_pos hP.κeg_nonneg (inv_pos.mpr hP.μ_pos)
    have hup : (P.κeg + P.μ⁻¹) * (traj k).Δ < P.αQ * ε :=
      (mul_lt_mul_of_pos_left hΔs hden).trans_le ((mul_le_mul_of_nonneg_left
        (deltaStar_le_aligned P ε) hden.le).trans_eq (mul_div_cancel₀ _ hden.ne'))
    linarith
  · have hg := norm_gradHat_ge_epsG hP hΔp.le (not_crit_fl (hsound k hkK) hcrit) ha (hgrad k hkK)
    have hres := eventually_successful hP hβ (htraj.2.2.2 k).2.2.1 (htraj.2.2.2 k).2.2.2.1 hΔp hlin
      (hΔs.le.trans ((deltaStar_le_c0_mul_epsG P ε).trans
        (mul_le_mul_of_nonneg_left hg (c0Const_pos hP).le)))
    exact hnotVS ⟨hkK, hcrit, hres.2.1, hres.2.2⟩

/-- **Certified large-radius unsuccessful bound (``)**: for
`0 < Δ ≤ Δ₀`, `#(D(γ_max⁻¹ Δ) \ S) ≤ C₁ #(D(γ̄_inc⁻¹ Δ) ∩ S) + C₂(Δ)`. -/
theorem cert_card_largeDelta_sdiff_succ_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ P.Δ₀) (K : ℕ) :
    ((largeDeltaSet traj (P.γmax⁻¹ * Δ) K \ certSuccSet P f cert traj K).card : ℝ) ≤
      C1Const P *
          ((largeDeltaSet traj (P.γincBar⁻¹ * Δ) K ∩ certSuccSet P f cert traj K).card : ℝ) +
        C2Const P Δ := by
  classical
  have hlog : -Real.log (1 / P.γmax) = Real.log P.γmax := by rw [one_div, Real.log_inv, neg_neg]
  have hpot := max_pot_le (A₁ := largeDeltaSet traj (P.γincBar⁻¹ * Δ) K ∩ certSuccSet P f cert
      traj K) (A₂ := largeDeltaSet traj (P.γmax⁻¹ * Δ) K \ certSuccSet P f cert traj K) (K := K)
    (a := Real.log P.γincBar) (b := Real.log (1 / P.γmax)) (t := Real.log Δ)
    (u := fun k ↦ Real.log (traj k).Δ)
    (Finset.Subset.trans Finset.inter_subset_right (certSuccSet_subset_range P f cert traj K))
    (Finset.Subset.trans Finset.sdiff_subset (largeDeltaSet_subset_range traj _ K))
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    (Real.log_pos hP.one_lt_γincBar).le
    (fun k hk ↦ log_le_add_log (htraj.delta_bounds hP (k + 1)).1 (htraj.delta_bounds hP k).1
      hP.γincBar_pos ((cert_delta_bounds hP htraj
        ((mem_largeDeltaSet_iff traj _ K k).mp (Finset.mem_inter.mp hk).1).1).1
        (Finset.mem_inter.mp hk).2))
    (fun k hk ↦ by
      have h1 := Finset.mem_sdiff.mp hk; have hge := (mem_largeDeltaSet_iff traj _ K k).mp h1.1
      rw [sub_eq_add_neg, hlog]
      exact ⟨log_le_add_log (htraj.delta_bounds hP (k + 1)).1 (htraj.delta_bounds hP k).1
        hP.γmax_pos ((cert_delta_bounds hP htraj hge.1).2.1 h1.2).1,
        log_le_add_log hΔ_pos (htraj.delta_bounds hP k).1 hP.γmax_pos
          ((mul_inv_cancel_left₀ hP.γmax_pos.ne' Δ).symm.trans_le
            (mul_le_mul_of_nonneg_left hge.2 hP.γmax_pos.le))⟩)
    (fun k hkK hk1 hk2 ↦ by
      by_cases hkS : k ∈ certSuccSet P f cert traj K
      · exact Real.log_le_log (htraj.delta_bounds hP (k + 1)).1
          (((cert_delta_bounds hP htraj hkK).1 hkS).trans ((mul_lt_mul_of_pos_left (not_le.mp
            fun hge ↦ hk1 (Finset.mem_inter.mpr ⟨(mem_largeDeltaSet_iff traj _ K k).mpr
              ⟨hkK, hge⟩, hkS⟩)) hP.γincBar_pos).trans_eq
            (mul_inv_cancel_left₀ hP.γincBar_pos.ne' Δ)).le)
      · exact Real.log_le_log (htraj.delta_bounds hP (k + 1)).1
          (((cert_delta_bounds hP htraj hkK).2.1 hkS).1.trans ((mul_lt_mul_of_pos_left (not_le.mp
            fun hge ↦ hk2 (Finset.mem_sdiff.mpr ⟨(mem_largeDeltaSet_iff traj _ K k).mpr
              ⟨hkK, hge⟩, hkS⟩)) hP.γmax_pos).trans_eq
            (mul_inv_cancel_left₀ hP.γmax_pos.ne' Δ)).le))
  rw [htraj.2.1, max_eq_left (Real.log_le_log hΔ_pos hΔ_le),
    ← Real.log_div hP.Δ₀_pos.ne' hΔ_pos.ne'] at hpot; rw [C1Const_def, C2Const_def]
  exact ((le_div_iff₀ (Real.log_pos ((one_lt_div hP.γmax_pos).mpr hP.γmax_lt_one))).mpr
    hpot).trans_eq (by ring)

/-- **Certified small-radius very-successful bound (``)**:
for `0 < Δ ≤ min Δ₀ (γ_inc⁻¹ Δ_max)`, `#(Dᶜ(γ_inc⁻¹ Δ) ∩ VS) ≤ C₃ #(Dᶜ(γ_min⁻¹ Δ) \ VS)`. -/
theorem cert_card_smallDelta_inter_verySucc_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ min P.Δ₀ (P.γinc⁻¹ * P.Δmax)) (K : ℕ) :
    ((smallDeltaSet traj (P.γinc⁻¹ * Δ) K ∩ certVerySuccSet P f cert traj K).card : ℝ) ≤
      C3Const P *
        ((smallDeltaSet traj (P.γmin⁻¹ * Δ) K \ certVerySuccSet P f cert traj K).card : ℝ) := by
  classical
  have hΔm : Δ ≤ P.Δmax := (hΔ_le.trans (min_le_right _ _)).trans
    (mul_le_of_le_one_left hP.Δmax_pos.le ((inv_le_one₀ hP.γinc_pos).mpr hP.one_lt_γinc.le))
  have hpot := max_pot_le (A₁ := smallDeltaSet traj (P.γmin⁻¹ * Δ) K \ certVerySuccSet P f cert
      traj K) (A₂ := smallDeltaSet traj (P.γinc⁻¹ * Δ) K ∩ certVerySuccSet P f cert traj K) (K := K)
    (a := Real.log (1 / P.γmin)) (b := Real.log P.γinc) (t := -Real.log Δ)
    (u := fun k ↦ -Real.log (traj k).Δ)
    (Finset.Subset.trans Finset.sdiff_subset (smallDeltaSet_subset_range traj _ K))
    (Finset.Subset.trans Finset.inter_subset_right (certVerySuccSet_subset_range P f cert traj K))
    (Finset.disjoint_left.mpr fun _ h2 h1 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
    (Real.log_pos ((one_lt_div hP.γmin_pos).mpr hP.γmin_lt_one)).le
    (fun k hk ↦ by
      have h1 := Finset.mem_sdiff.mp hk; rw [one_div, Real.log_inv, ← sub_eq_add_neg]
      exact neg_log_le (htraj.delta_bounds hP k).1 hP.γmin_pos ((cert_delta_bounds hP htraj
        ((mem_smallDeltaSet_iff traj _ K k).mp h1.1).1).2.2.2 h1.2))
    (fun k hk ↦ by
      have hk1 := Finset.mem_inter.mp hk; have hsm := (mem_smallDeltaSet_iff traj _ K k).mp hk1.1
      have hinc : P.γinc * (traj k).Δ < Δ := (mul_lt_mul_of_pos_left hsm.2 hP.γinc_pos).trans_eq
        (mul_inv_cancel_left₀ hP.γinc_pos.ne' Δ)
      exact ⟨neg_log_le (htraj.delta_bounds hP k).1 hP.γinc_pos
        ((min_eq_left (hinc.le.trans hΔm)) ▸ (cert_delta_bounds hP htraj hsm.1).2.2.1 hk1.2),
        neg_log_le (htraj.delta_bounds hP k).1 hP.γinc_pos hinc.le⟩)
    (fun k hkK hk2 hk1 ↦ by
      by_cases hkVS : k ∈ certVerySuccSet P f cert traj K
      · exact neg_le_neg (Real.log_le_log hΔ_pos ((le_min ((mul_inv_cancel_left₀
          hP.γinc_pos.ne' Δ).symm.trans_le (mul_le_mul_of_nonneg_left (not_lt.mp fun hlt ↦ hk1
            (Finset.mem_inter.mpr ⟨(mem_smallDeltaSet_iff traj _ K k).mpr ⟨hkK, hlt⟩, hkVS⟩))
          hP.γinc_pos.le)) hΔm).trans ((cert_delta_bounds hP htraj hkK).2.2.1 hkVS)))
      · exact neg_le_neg (Real.log_le_log hΔ_pos (((mul_inv_cancel_left₀ hP.γmin_pos.ne'
          Δ).symm.trans_le (mul_le_mul_of_nonneg_left (not_lt.mp fun hlt ↦ hk2
            (Finset.mem_sdiff.mpr ⟨(mem_smallDeltaSet_iff traj _ K k).mpr ⟨hkK, hlt⟩, hkVS⟩))
          hP.γmin_pos.le)).trans ((cert_delta_bounds hP htraj hkK).2.2.2 hkVS))))
  rw [htraj.2.1, max_eq_right (neg_le_neg (Real.log_le_log hΔ_pos (hΔ_le.trans (min_le_left _ _)))),
    sub_self, add_zero] at hpot; rw [C3Const_def]
  exact ((le_div_iff₀ (Real.log_pos hP.one_lt_γinc)).mpr
    (hpot.trans_eq (mul_comm _ _))).trans_eq (by ring)

/-- **Certified model-check bound (``)**:
`#((A ∩ Dᶜ(Δ) ∩ L_certᶜ) \ VS_cert) ≤ #(A ∩ Dᶜ(Δ) ∩ L_cert) + 1`. -/
theorem cert_card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le {n p : ℕ}
    {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {cert : ℕ → Prop} {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsCertifiedRSDFOTrajectory P f cert x₀ traj) (Δ : ℝ) (K : ℕ) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certNonLinearSet cert K) \
        certVerySuccSet P f cert traj K).card ≤
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certLinearSet cert K).card + 1 := by
  classical
  set S := (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certNonLinearSet cert K) \
    certVerySuccSet P f cert traj K
  have hinj : (S.erase K).card ≤
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ certLinearSet cert K).card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ k + 1) (fun k hk ↦ ?_)
      fun _ _ _ _ h ↦ Nat.succ.inj h
    rcases Finset.mem_erase.mp (Finset.mem_coe.mp hk) with ⟨hne, hkS⟩
    rcases Finset.mem_sdiff.mp hkS with ⟨hkL, hnotVS⟩
    simp only [Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
      mem_certNonLinearSet_iff] at hkL
    rcases hkL with ⟨⟨⟨hkK, ha⟩, ⟨_, hΔk⟩⟩, ⟨_, hnl⟩⟩
    have hk1 : k + 1 ≤ K := Nat.succ_le_of_lt (lt_of_le_of_ne hkK hne)
    have hre := htraj.mem_certNonLinearSet_sdiff_certVerySuccSet_succ_mem_reuseSet
      (Finset.mem_sdiff.mpr ⟨(mem_certNonLinearSet_iff cert K k).mpr ⟨hkK, hnl⟩, hnotVS⟩) hk1
    have hc := ((mem_reuseSet_iff traj K (k + 1)).mp hre).2
    simp only [Finset.mem_coe, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
      mem_certLinearSet_iff]
    exact ⟨⟨⟨hk1, (htraj.isWellAligned_succ_iff_of_checkModel_succ hc).mpr ha⟩,
      ⟨hk1, lt_of_le_of_lt (htraj.x_eq_Q_eq_delta_le_of_checkModel_succ hP hc).2.2 hΔk⟩⟩,
      (mem_certLinearSet_iff cert K (k + 1)).mp (htraj.mem_reuseSet_imp_mem_certLinearSet hre)⟩
  by_cases hK : K ∈ S
  · rw [← Finset.card_erase_add_one hK]; exact Nat.add_le_add_right hinj 1
  · rw [Finset.erase_eq_of_notMem hK] at hinj; exact hinj.trans (Nat.le_succ _)
end
end CertifiedCountingLemmas

end Papers.arxiv_2102_12016
