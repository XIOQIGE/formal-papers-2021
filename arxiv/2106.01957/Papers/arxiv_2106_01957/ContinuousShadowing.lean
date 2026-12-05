module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, "Shadowing as a
   Structural Property of the Space of Dynamical Systems", arXiv:2106.01957,
   https://arxiv.org/abs/2106.01957, DOI: https://doi.org/10.3934/dcds.2021197. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01957.ContinuousPerturbability
public import Papers.arxiv_2106_01957.FunctionSpace

/-!
# Shadowing as a Structural Property in `C(X, X)` and Orbit Semicontinuity

Characterization of the shadowing property for continuous self-maps on perturbable compact
metric spaces (and perturbable maps) via neighborhood shadowing in `C(X, X)`, equivalence with
`FGPOTP` and `CGPOTP`, and equivalence with upper Hausdorff semicontinuity of the orbit map
`𝒪 : C(X, X) → Set (ℕ →ᵤ X)`.

## Main declarations

- `Papers.arxiv_2106_01957.isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap`,
  `Papers.arxiv_2106_01957.isolated_periodic_or_at_most_once_continuous`,
  `Papers.arxiv_2106_01957.isolated_periodic_or_at_most_once_continuous_iSup_of_isPerturbableMap`,
  `Papers.arxiv_2106_01957.isolated_periodic_or_at_most_once_continuous_iSup`: dichotomy for an
  isolated point under neighborhood shadowing in `C(X, X)`.
- `Papers.arxiv_2106_01957.hasShadowing_iff_continuousMap_of_isPerturbableMap`,
  `Papers.arxiv_2106_01957.hasShadowing_iff_continuousMap`: shadowing is equivalent to
  neighborhood shadowing in `C(X, X)` for perturbable maps and perturbable compact metric spaces.
- `Papers.arxiv_2106_01957.hasShadowing_iff_continuousMap_of_totallyDisconnected_or_isMCSpace`:
  specialization to compact totally disconnected spaces and compact metric $mc$-spaces.
- `Papers.arxiv_2106_01957.hasShadowing_iff_hasFGPOTP`,
  `Papers.arxiv_2106_01957.HasFGPOTP.hasCGPOTP`,
  `Papers.arxiv_2106_01957.hasShadowing_of_isPerturbableMap_of_hasCGPOTP`,
  `Papers.arxiv_2106_01957.hasShadowing_of_isPerturbableSpace_of_hasCGPOTP`,
  `Papers.arxiv_2106_01957.hasFGPOTP_of_isPerturbableSpace_of_hasCGPOTP`: relations among
  shadowing, `FGPOTP`, and `CGPOTP`.
- Upper Hausdorff semicontinuity of the orbit map `𝒪`:
  `Papers.arxiv_2106_01957.hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet` and its
  map-level variant `..._of_isPerturbableMap`.

## Source correspondence

Corresponds to `CGPOTP.tex`:
- Section 1 & Section 4:
  `hasShadowing_iff_continuousMap`.
- Section 4:
  - `\label{periodic or nonrepeating}`:
    `isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap`,
    `isolated_periodic_or_at_most_once_continuous`,
    `isolated_periodic_or_at_most_once_continuous_iSup_of_isPerturbableMap`,
    `isolated_periodic_or_at_most_once_continuous_iSup`.
  - Corollary for totally disconnected and $mc$-spaces:
    `hasShadowing_iff_continuousMap_of_totallyDisconnected_or_isMCSpace`.
  - Map-level perturbability theorem:
    `hasShadowing_iff_continuousMap_of_isPerturbableMap`.
- Section 5:
  - Corollary comparing shadowing, `FGPOTP`, and `CGPOTP`:
    `hasShadowing_iff_hasFGPOTP`, `HasFGPOTP.hasCGPOTP`,
    `hasShadowing_of_isPerturbableMap_of_hasCGPOTP`,
    `hasShadowing_of_isPerturbableSpace_of_hasCGPOTP`,
    `hasFGPOTP_of_isPerturbableSpace_of_hasCGPOTP`.
  - `\label{usc}`:
    `hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet_of_isPerturbableMap`,
    `hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01957

open Filter Topology
open scoped UniformConvergence

/-! ### Private cycle, uniform-modulus, and pseudo-orbit approximation helpers -/

section PseudoMetricHelpers

variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_injective_cycle (f : X → X) (p : X) {γ : ℝ} :
    ∀ N : ℕ, 1 ≤ N → ∀ y : ℕ → X,
      y 0 = p →
      (∀ i : ℕ, i + 1 < N → dist (f (y i)) (y (i + 1)) < γ) →
      dist (f (y (N - 1))) (y 0) < γ →
      ∃ P : ℕ, 1 ≤ P ∧ ∃ z : ℕ → X,
        z 0 = p ∧
        (∀ i : ℕ, i + 1 < P → dist (f (z i)) (z (i + 1)) < γ) ∧
        dist (f (z (P - 1))) (z 0) < γ ∧
        ∀ i < P, ∀ j < P, z i = z j → i = j := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN y hy0 hystep hyclose
    by_cases hinj : ∀ i < N, ∀ j < N, y i = y j → i = j
    · exact ⟨N, hN, y, hy0, hystep, hyclose, hinj⟩
    · push Not at hinj
      obtain ⟨i, hiN, j, hjN, hyij, hij_ne⟩ := hinj
      wlog hij : i < j generalizing i j
      · exact this j hjN i hiN hyij.symm hij_ne.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      have ht_pos : 0 < j - i := Nat.sub_pos_of_lt hij
      have hN'_lt : N - (j - i) < N := Nat.sub_lt (by omega) ht_pos
      have hN'_pos : 1 ≤ N - (j - i) := by omega
      let y' : ℕ → X := fun k ↦ if k ≤ i then y k else y (k + (j - i))
      have hy'0 : y' 0 = p := by
        simp only [y', Nat.zero_le, ↓reduceIte, hy0]
      have hy'step : ∀ k : ℕ, k + 1 < N - (j - i) → dist (f (y' k)) (y' (k + 1)) < γ := by
        intro k hk
        by_cases hk1 : k + 1 ≤ i
        · have hk0 : k ≤ i := by omega
          simp only [y', hk0, hk1, ↓reduceIte]
          exact hystep k (by omega)
        · by_cases hk0 : k ≤ i
          · have hki : k = i := by omega
            simp only [y', hki]
            split_ifs <;> try omega
            rw [hyij]
            have hj1 : j + 1 < N := by omega
            have hsub : i + 1 + (j - i) = j + 1 := by omega
            rw [hsub]
            exact hystep j hj1
          · simp only [y', hk0, hk1, ↓reduceIte]
            have hkt1 : (k + (j - i)) + 1 < N := by omega
            have hsub : k + (j - i) + 1 = k + 1 + (j - i) := by omega
            rw [← hsub]
            exact hystep (k + (j - i)) hkt1
      have hy'last : y' (N - (j - i) - 1) = y (N - 1) := by
        by_cases hlast : N - (j - i) - 1 ≤ i
        · have hbi : j = N - 1 := by omega
          have hli : N - (j - i) - 1 = i := by omega
          simp only [y', hlast, ↓reduceIte]
          rw [hli, hyij, hbi]
        · simp only [y', hlast, ↓reduceIte]
          congr 1
          omega
      have hy'close : dist (f (y' (N - (j - i) - 1))) (y' 0) < γ := by
        rw [hy'last, hy'0, ← hy0]
        exact hyclose
      exact ih (N - (j - i)) hN'_lt hN'_pos y' hy'0 hy'step hy'close

private lemma dist_iterate_le_of_uniform_modulus (f : X → X) {P : ℕ} {γ_p c : ℝ}
    (hmod : ∀ m < P, ∀ a b : X, dist a b < γ_p → dist (f^[m] a) (f^[m] b) < c / P) :
    ∀ i ≤ P, ∀ y : ℕ → X, IsDeltaPseudoOrbit f γ_p y →
      dist (y i) (f^[i] (y 0)) ≤ (i : ℝ) * (c / P) ∧
        (1 ≤ i → dist (y i) (f^[i] (y 0)) < (i : ℝ) * (c / P)) := by
  intro i
  induction i with
  | zero =>
    intro _ y _
    simp
  | succ m ih =>
    intro hmP y hy
    have hm_lt : m < P := Nat.lt_of_succ_le hmP
    let y' : ℕ → X := fun n ↦ y (n + 1)
    have hy' : IsDeltaPseudoOrbit f γ_p y' := by
      rw [isDeltaPseudoOrbit_iff] at hy ⊢
      intro n
      exact hy (n + 1)
    obtain ⟨ih_le, _⟩ := ih hm_lt.le y' hy'
    have hstep0 : dist (f (y 0)) (y 1) < γ_p := (isDeltaPseudoOrbit_iff.mp hy) 0
    have hterm2 : dist (f^[m] (y 1)) (f^[m] (f (y 0))) < c / P := by
      rw [dist_comm]
      exact hmod m hm_lt (f (y 0)) (y 1) hstep0
    have htri : dist (y (m + 1)) (f^[m + 1] (y 0)) ≤
        dist (y (m + 1)) (f^[m] (y 1)) + dist (f^[m] (y 1)) (f^[m] (f (y 0))) := by
      rw [Function.iterate_succ_apply]
      exact dist_triangle _ _ _
    have hstrict : dist (y (m + 1)) (f^[m + 1] (y 0)) < ((m + 1 : ℕ) : ℝ) * (c / P) := by
      push_cast
      linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

end PseudoMetricHelpers

section MetricHelpers

variable {X : Type*} [MetricSpace X]

private lemma isolated_of_ball_finite {p : X} {β : ℝ} (hβ : 0 < β)
    (hfin : (Metric.ball p β).Finite) :
    ∃ r > 0, Metric.ball p r = {p} := by
  let D : Set X := Metric.ball p β \ {p}
  have hDfin : D.Finite := hfin.sdiff
  by_cases hD : D.Nonempty
  · let F := hDfin.toFinset
    have hF : F.Nonempty := hDfin.toFinset_nonempty.mpr hD
    let r : ℝ := min β (F.inf' hF fun z ↦ dist p z)
    have hr : 0 < r := by
      refine lt_min hβ ?_
      rw [Finset.lt_inf'_iff]
      intro z hz
      rw [Set.Finite.mem_toFinset] at hz
      exact dist_pos.mpr (Ne.symm hz.2)
    refine ⟨r, hr, ?_⟩
    ext w
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro hw
      by_contra hwp
      have hwD : w ∈ F := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨?_, hwp⟩
        rw [Metric.mem_ball]
        exact lt_of_lt_of_le hw (min_le_left _ _)
      have hle : r ≤ dist p w := (min_le_right _ _).trans (Finset.inf'_le _ hwD)
      rw [dist_comm] at hw
      linarith
    · rintro rfl
      simpa only [dist_self] using hr
  · rw [Set.not_nonempty_iff_eq_empty] at hD
    refine ⟨β, hβ, ?_⟩
    ext w
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro hw
      by_contra hwp
      have : w ∈ D := ⟨by rwa [Metric.mem_ball], hwp⟩
      rw [hD] at this
      exact this
    · rintro rfl
      simpa only [dist_self] using hβ

private lemma finite_setOf_ball_finite [CompactSpace X] {β : ℝ} (hβ : 0 < β) :
    {x : X | ¬ (Metric.ball x β).Infinite}.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (β / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hβ)⟩)
  let S : Set X := {x : X | (Metric.ball x β).Infinite}
  have hSc_eq : {x : X | ¬ (Metric.ball x β).Infinite} = Sᶜ := rfl
  rw [hSc_eq]
  have hsub : Sᶜ ⊆ ⋃ x ∈ t, (Sᶜ ∩ Metric.ball x (β / 2)) := by
    intro z hz
    have hzt : z ∈ ⋃ x ∈ t, Metric.ball x (β / 2) := ht (Set.mem_univ z)
    rw [Set.mem_iUnion₂] at hzt ⊢
    obtain ⟨x, hxt, hzx⟩ := hzt
    exact ⟨x, hxt, hz, hzx⟩
  refine Set.Finite.subset (t.finite_toSet.biUnion fun x _ ↦ ?_) hsub
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨q, hqSc, hqx⟩ := hinf.nonempty
  have hball_sub : Sᶜ ∩ Metric.ball x (β / 2) ⊆ Metric.ball q β := by
    intro z ⟨_, hzx⟩
    rw [Metric.mem_ball] at hzx hqx ⊢
    calc dist z q ≤ dist z x + dist x q := dist_triangle z x q
      _ < β / 2 + β / 2 := add_lt_add hzx (by rwa [dist_comm])
      _ = β := add_halves β
  exact hqSc (hinf.mono hball_sub)

private lemma exists_injective_approx_of_nonisolated (f : C(X, X))
    {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ / 3)
    (huc : ∀ a b : X, dist a b < β → dist (f a) (f b) < γ / 3)
    {S : Set X} (hS_def : ∀ z : X, z ∈ S ↔ (Metric.ball z β).Infinite)
    (hSc_fin : Sᶜ.Finite)
    {x : ℕ → X} (hx : IsDeltaPseudoOrbit (⇑f) β x)
    (hcase1 : ∀ i j : ℕ, i < j → x i = x j → x i ∈ S) :
    ∃ y : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ y ∧
      (∀ i j : ℕ, y i = y j → y (i + 1) = y (j + 1)) ∧
      ∀ i : ℕ, dist (y i) (x i) ≤ γ / 3 := by
  classical
  have hstep : ∀ (n : ℕ) (prev : ∀ i < n, X),
      ∃ w : X, dist w (x n) < β ∧
        (x n ∈ S → w ∈ S ∧ ∀ i (hi : i < n), w ≠ prev i hi) ∧
        (x n ∉ S → w = x n) := by
    intro n prev
    by_cases hxn : x n ∈ S
    · have hball_inf : (Metric.ball (x n) β).Infinite := (hS_def (x n)).mp hxn
      let avoided : Set X := Sᶜ ∪ Set.range (fun i : Fin n ↦ prev i.1 i.2)
      have havoided_fin : avoided.Finite :=
        hSc_fin.union (Set.finite_range _)
      obtain ⟨w, hw_ball, hw_not⟩ := (hball_inf.sdiff havoided_fin).nonempty
      rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hw_not
      refine ⟨w, Metric.mem_ball.mp hw_ball, fun _ ↦ ⟨hw_not.1, fun i hi hwi ↦ ?_⟩,
        fun hnot ↦ absurd hxn hnot⟩
      exact hw_not.2 ⟨⟨i, hi⟩, hwi.symm⟩
    · exact ⟨x n, by simpa only [dist_self] using hβ,
        fun hmem ↦ absurd hmem hxn, fun _ ↦ rfl⟩
  let y : ℕ → X := WellFounded.fix Nat.lt_wfRel.wf fun n prev ↦
    Classical.choose (hstep n prev)
  have hy_spec : ∀ n : ℕ,
      dist (y n) (x n) < β ∧
      (x n ∈ S → y n ∈ S ∧ ∀ i < n, y n ≠ y i) ∧
      (x n ∉ S → y n = x n) := by
    intro n
    have hy_eq : y n = Classical.choose (hstep n fun i _ ↦ y i) := by
      simp only [y]
      rw [WellFounded.fix_eq]
    rw [hy_eq]
    exact Classical.choose_spec (hstep n fun i _ ↦ y i)
  have hy_inj : ∀ i j : ℕ, i < j → y i ≠ y j := by
    intro i j hij hyij
    by_cases hxj : x j ∈ S
    · exact ((hy_spec j).2.1 hxj).2 i hij hyij.symm
    · have hyj_eq : y j = x j := (hy_spec j).2.2 hxj
      by_cases hxi : x i ∈ S
      · have hyi_S : y i ∈ S := ((hy_spec i).2.1 hxi).1
        rw [hyij, hyj_eq] at hyi_S
        exact hxj hyi_S
      · have hyi_eq : y i = x i := (hy_spec i).2.2 hxi
        have hxi_eq : x i = x j := by rw [← hyi_eq, ← hyj_eq, hyij]
        exact hxi (hcase1 i j hij hxi_eq)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [isDeltaPseudoOrbit_iff]
    intro i
    have h1 : dist (f (y i)) (f (x i)) < γ / 3 := huc (y i) (x i) (hy_spec i).1
    have h2 : dist (f (x i)) (x (i + 1)) < γ / 3 :=
      lt_of_lt_of_le ((isDeltaPseudoOrbit_iff.mp hx) i) hβγ
    have h3 : dist (x (i + 1)) (y (i + 1)) < γ / 3 := by
      rw [dist_comm]
      exact lt_of_lt_of_le (hy_spec (i + 1)).1 hβγ
    have htri := dist_triangle (f (y i)) (f (x i)) (x (i + 1))
    have htri2 := dist_triangle (f (y i)) (x (i + 1)) (y (i + 1))
    linarith
  · intro i j hyij
    by_cases hij : i = j
    · rw [hij]
    · exfalso
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hy_inj i j hlt hyij
      · exact hy_inj j i hgt hyij.symm
  · intro i
    exact (hy_spec i).1.le.trans hβγ

private lemma exists_consistent_approx_of_isolated (f : C(X, X))
    {β γ : ℝ} (hβ : 0 < β) (hβγ : β ≤ γ / 3)
    (huc : ∀ a b : X, dist a b < β → dist (f a) (f b) < γ / 3)
    {S : Set X} (hS_def : ∀ z : X, z ∈ S ↔ (Metric.ball z β).Infinite)
    (hSc_fin : Sᶜ.Finite)
    {x : ℕ → X} (hx : IsDeltaPseudoOrbit (⇑f) β x)
    {p : X} (hpSc : p ∈ Sᶜ) (hp_not_sub : ¬ Set.Subsingleton {i : ℕ | x i = p})
    {M P : ℕ} (hP : 0 < P) (hM_orb : x M ∈ Set.range (fun k ↦ f^[k] p))
    (hfPM : f^[P] (x M) = x M)
    (hmin : ∀ m < M, ∀ q ∈ Sᶜ,
      x m ∈ Set.range (fun k ↦ f^[k] q) → Set.Subsingleton {i : ℕ | x i = q})
    (htail : ∀ i : ℕ, dist (x (M + i)) (f^[i] (x M)) ≤ (γ / 3) / 2) :
    ∃ y : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ y ∧
      (∀ i j : ℕ, y i = y j → y (i + 1) = y (j + 1)) ∧
      ∀ i : ℕ, dist (y i) (x i) ≤ γ / 3 := by
  classical
  let orbM : Set X := Set.range (fun k ↦ f^[k] (x M))
  have horbM_fin : orbM.Finite := by
    have hsub : orbM ⊆ ↑((Finset.range P).image (fun k ↦ f^[k] (x M))) := by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨k % P, Finset.mem_range.mpr (Nat.mod_lt k hP), ?_⟩
      have hperiod_mul : ∀ q : ℕ, f^[q * P] (x M) = x M := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfPM, ih]
      conv_rhs =>
        rw [← Nat.div_add_mod k P, Nat.mul_comm, Nat.add_comm, Function.iterate_add_apply,
          hperiod_mul]
    exact Finset.finite_toSet _ |>.subset hsub
  have hstep : ∀ (n : ℕ) (prev : ∀ i < n, X),
      ∃ w : X, dist w (x n) < β ∧
        (x n ∈ S → w ∈ S ∧ w ∉ orbM ∧ ∀ i (hi : i < n), w ≠ prev i hi) ∧
        (x n ∉ S → w = x n) := by
    intro n prev
    by_cases hxn : x n ∈ S
    · have hball_inf : (Metric.ball (x n) β).Infinite := (hS_def (x n)).mp hxn
      let avoided : Set X := Sᶜ ∪ orbM ∪ Set.range (fun i : Fin n ↦ prev i.1 i.2)
      have havoided_fin : avoided.Finite :=
        (hSc_fin.union horbM_fin).union (Set.finite_range _)
      obtain ⟨w, hw_ball, hw_not⟩ := (hball_inf.sdiff havoided_fin).nonempty
      simp only [avoided, Set.mem_union, not_or, Set.notMem_compl_iff] at hw_not
      refine ⟨w, Metric.mem_ball.mp hw_ball,
        fun _ ↦ ⟨hw_not.1.1, hw_not.1.2, fun i hi hwi ↦ hw_not.2 ⟨⟨i, hi⟩, hwi.symm⟩⟩,
        fun hnot ↦ absurd hxn hnot⟩
    · exact ⟨x n, by simpa only [dist_self] using hβ,
        fun hmem ↦ absurd hmem hxn, fun _ ↦ rfl⟩
  let y_pre : ℕ → X := WellFounded.fix Nat.lt_wfRel.wf fun n prev ↦
    Classical.choose (hstep n prev)
  have hy_pre_spec : ∀ n : ℕ,
      dist (y_pre n) (x n) < β ∧
      (x n ∈ S → y_pre n ∈ S ∧ y_pre n ∉ orbM ∧ ∀ i < n, y_pre n ≠ y_pre i) ∧
      (x n ∉ S → y_pre n = x n) := by
    intro n
    have hy_eq : y_pre n = Classical.choose (hstep n fun i _ ↦ y_pre i) := by
      simp only [y_pre]
      rw [WellFounded.fix_eq]
    rw [hy_eq]
    exact Classical.choose_spec (hstep n fun i _ ↦ y_pre i)
  let y : ℕ → X := fun n ↦ if n < M then y_pre n else f^[n - M] (x M)
  have hy_pre_inj : ∀ i j : ℕ, i < j → j < M → y i ≠ y j := by
    intro i j hij hjM hyij
    simp only [y, hij.trans hjM, hjM, ↓reduceIte] at hyij
    by_cases hxj : x j ∈ S
    · exact ((hy_pre_spec j).2.1 hxj).2.2 i hij hyij.symm
    · have hyj_eq : y_pre j = x j := (hy_pre_spec j).2.2 hxj
      by_cases hxi : x i ∈ S
      · have hyi_S : y_pre i ∈ S := ((hy_pre_spec i).2.1 hxi).1
        rw [hyij, hyj_eq] at hyi_S
        exact hxj hyi_S
      · have hyi_eq : y_pre i = x i := (hy_pre_spec i).2.2 hxi
        have hxi_eq : x i = x j := by rw [← hyi_eq, ← hyj_eq, hyij]
        have hsub := hmin i (hij.trans hjM) (x i) hxi ⟨0, rfl⟩
        have hij_eq : i = j := hsub rfl hxi_eq.symm
        omega
  have hy_pre_not_orb : ∀ i < M, y i ∉ orbM := by
    intro i hiM hyi_orb
    simp only [y, hiM, ↓reduceIte] at hyi_orb
    by_cases hxi : x i ∈ S
    · exact ((hy_pre_spec i).2.1 hxi).2.1 hyi_orb
    · have hyi_eq : y_pre i = x i := (hy_pre_spec i).2.2 hxi
      rw [hyi_eq] at hyi_orb
      obtain ⟨k, hk⟩ := hyi_orb
      obtain ⟨r, hr⟩ := hM_orb
      dsimp only at hk hr
      have hxi_orb_p : x i ∈ Set.range (fun t ↦ f^[t] p) :=
        ⟨k + r, by dsimp only; rw [Function.iterate_add_apply, hr, hk]⟩
      exact hp_not_sub (hmin i hiM p hpSc hxi_orb_p)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [isDeltaPseudoOrbit_iff]
    intro i
    by_cases hi1M : i + 1 < M
    · have hiM : i < M := by omega
      simp only [y, hiM, hi1M, ↓reduceIte]
      have h1 : dist (f (y_pre i)) (f (x i)) < γ / 3 := huc (y_pre i) (x i) (hy_pre_spec i).1
      have h2 : dist (f (x i)) (x (i + 1)) < γ / 3 :=
        lt_of_lt_of_le ((isDeltaPseudoOrbit_iff.mp hx) i) hβγ
      have h3 : dist (x (i + 1)) (y_pre (i + 1)) < γ / 3 := by
        rw [dist_comm]
        exact lt_of_lt_of_le (hy_pre_spec (i + 1)).1 hβγ
      have htri := dist_triangle (f (y_pre i)) (f (x i)) (x (i + 1))
      have htri2 := dist_triangle (f (y_pre i)) (x (i + 1)) (y_pre (i + 1))
      linarith
    · by_cases hiM : i < M
      · have hi1_eq : i + 1 = M := by omega
        simp only [y, hiM, hi1_eq, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
          Function.iterate_zero, id_eq]
        have h1 : dist (f (y_pre i)) (f (x i)) < γ / 3 := huc (y_pre i) (x i) (hy_pre_spec i).1
        have h2 : dist (f (x i)) (x M) < γ / 3 := by
          rw [← hi1_eq]
          exact lt_of_lt_of_le ((isDeltaPseudoOrbit_iff.mp hx) i) hβγ
        have htri := dist_triangle (f (y_pre i)) (f (x i)) (x M)
        linarith
      · simp only [y, hiM, hi1M, ↓reduceIte]
        have hsub : i + 1 - M = (i - M) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply', dist_self]
        linarith
  · intro i j hyij
    by_cases hiM : i < M
    · by_cases hjM : j < M
      · by_cases hij : i = j
        · rw [hij]
        · exfalso
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hy_pre_inj i j hlt hjM hyij
          · exact hy_pre_inj j i hgt hiM hyij.symm
      · exfalso
        apply hy_pre_not_orb i hiM
        rw [hyij]
        simp only [y, hjM, ↓reduceIte]
        exact ⟨j - M, rfl⟩
    · by_cases hjM : j < M
      · exfalso
        apply hy_pre_not_orb j hjM
        rw [← hyij]
        simp only [y, hiM, ↓reduceIte]
        exact ⟨i - M, rfl⟩
      · have hsub_i : i + 1 - M = (i - M) + 1 := by omega
        have hsub_j : j + 1 - M = (j - M) + 1 := by omega
        have hyi_eq : y i = f^[i - M] (x M) := by simp only [y, hiM, ↓reduceIte]
        have hyj_eq : y j = f^[j - M] (x M) := by simp only [y, hjM, ↓reduceIte]
        have hi1M : ¬ i + 1 < M := by omega
        have hj1M : ¬ j + 1 < M := by omega
        simp only [y, hi1M, hj1M, ↓reduceIte, hsub_i, hsub_j, Function.iterate_succ_apply']
        rw [← hyi_eq, ← hyj_eq, hyij]
  · intro i
    by_cases hiM : i < M
    · simp only [y, hiM, ↓reduceIte]
      exact (hy_pre_spec i).1.le.trans hβγ
    · simp only [y, hiM, ↓reduceIte]
      have hi_eq : M + (i - M) = i := Nat.add_sub_of_le (not_lt.mp hiM)
      rw [dist_comm]
      have h := htail (i - M)
      rw [hi_eq] at h
      linarith

end MetricHelpers

/-! ### Lemma 19: Isolated points under neighborhood shadowing in `C(X, X)` -/

section IsolatedPoints

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma isolated_periodic_of_two_visits_continuous {f : C(X, X)} (hf : IsPerturbableMap f)
    (hpert : ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
      dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x))
    {p : X} {ε : ℝ} (hε : 0 < ε) (hball : Metric.ball p ε = {p})
    (hvisit : ∀ γ > 0, ∃ x : ℕ → X,
      IsDeltaPseudoOrbit (⇑f) γ x ∧ ¬ Set.Subsingleton {i : ℕ | x i = p}) :
    ∃ P > 0, f^[P] p = p := by
  obtain ⟨δ, hδ, hpert_ε⟩ := hpert ε hε
  obtain ⟨γ, hγ, happrox⟩ := exists_continuousMap_approx_orbit_of_isPerturbableMap hf hδ
  obtain ⟨x, hx, hnot_sub⟩ := hvisit γ hγ
  rw [Set.not_subsingleton_iff] at hnot_sub
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := hnot_sub
  simp only [Set.mem_ofPred_eq] at hi₁ hi₂
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ hi₂ i₁ hi₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let M := i₁
  let N := i₂ - i₁
  have hN : 1 ≤ N := by dsimp only [N]; omega
  have hxM : x M = p := hi₁
  have hxMN : x (M + N) = p := by
    have : M + N = i₂ := Nat.add_sub_of_le hlt.le
    rw [this, hi₂]
  have hy_step : ∀ i : ℕ, i + 1 < N → dist (f (x (M + i))) (x (M + (i + 1))) < γ := by
    intro i _
    have := hx (M + i)
    rwa [← Nat.add_assoc]
  have hy_close : dist (f (x (M + (N - 1)))) (x (M + 0)) < γ := by
    have hidx : M + (N - 1) + 1 = M + N := by dsimp only [N]; omega
    have := hx (M + (N - 1))
    rw [hidx, hxMN, ← hxM] at this
    simpa only [Nat.add_zero] using this
  obtain ⟨P, hP, z, hz0, hzstep, hzclose, hzinj⟩ :=
    exists_injective_cycle (⇑f) p N hN (fun i ↦ x (M + i)) hxM hy_step hy_close
  let w : ℕ → X := fun i ↦ z (i % P)
  have hw_po : IsDeltaPseudoOrbit (⇑f) γ w := by
    rw [isDeltaPseudoOrbit_iff]
    intro i
    have hmod_lt : i % P < P := Nat.mod_lt i (by omega)
    by_cases hlast : i % P + 1 < P
    · have hsucc_mod : (i + 1) % P = i % P + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < P by omega)]
        exact Nat.mod_eq_of_lt hlast
      simp only [w, hsucc_mod]
      exact hzstep (i % P) hlast
    · have hlast_eq : i % P = P - 1 := by omega
      have hsucc_mod : (i + 1) % P = 0 := by
        have hdiv := Nat.div_add_mod i P
        have hmul : i + 1 = (i / P + 1) * P := by
          rw [Nat.succ_mul, Nat.mul_comm (i / P) P]
          omega
        rw [hmul, Nat.mul_mod_left]
      simp only [w, hlast_eq, hsucc_mod]
      exact hzclose
  have hw_cons : ∀ i j : ℕ, w i = w j → w (i + 1) = w (j + 1) := by
    intro i j hij
    have hmod_eq : i % P = j % P :=
      hzinj (i % P) (Nat.mod_lt i (by omega)) (j % P) (Nat.mod_lt j (by omega)) hij
    simp only [w]
    congr 1
    rw [Nat.add_mod, hmod_eq, ← Nat.add_mod]
  obtain ⟨g, u, hgdist, hgorb⟩ := happrox w hw_po hw_cons P
  rw [dist_comm] at hgdist
  obtain ⟨q, hq⟩ := hpert_ε g hgdist u
  have hw0 : w 0 = p := by
    simp only [w, Nat.zero_mod, hz0]
  have hq0 : dist q p < ε := by
    have h0 := hq 0
    have hgu0 : g^[0] u = p := (hgorb 0 (Nat.zero_le P)).trans hw0
    simpa only [Function.iterate_zero, id_eq, hgu0] using h0
  have hqp : q = p := by
    have hmem : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball]
      exact hq0
    rwa [hball, Set.mem_singleton_iff] at hmem
  have hwP : w P = p := by
    simp only [w, Nat.mod_self, hz0]
  have hqP : dist (f^[P] p) p < ε := by
    have hP_shad := hq P
    dsimp only at hP_shad
    rwa [hgorb P le_rfl, hwP, hqp] at hP_shad
  have hfPp : f^[P] p = p := by
    have hmem : f^[P] p ∈ Metric.ball p ε := by
      rw [Metric.mem_ball]
      exact hqP
    rwa [hball, Set.mem_singleton_iff] at hmem
  exact ⟨P, hP, hfPp⟩

/-- If `f : C(X, X)` is a perturbable continuous self-map on a compact metric space `X` satisfying
neighborhood shadowing in `C(X, X)` and `p : X` is an isolated point, then for every `δ' > 0` there
exists `γ_p > 0` such that every `γ_p`-pseudo-orbit `x` for `f` either visits `p` at most once or
else `p` is periodic, `x` enters the forward orbit of `p`, and from any entry index `M` we have
`dist (x (M + i)) (f^[i] (x M)) ≤ δ' / 2` for all `i : ℕ`. -/
theorem isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap
    {f : C(X, X)} (hf : IsPerturbableMap f)
    (hpert : ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
      dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x))
    {p : X} (hp : ∃ r > 0, Metric.ball p r = {p}) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ γ_p > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ_p x →
      (Set.Subsingleton {i : ℕ | x i = p}) ∨
      ((∃ P > 0, f^[P] p = p) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p)) ∧
        ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p) →
          ∀ i : ℕ, dist (x (M + i)) (f^[i] (x M)) ≤ δ' / 2) := by
  by_cases hvisit : ∀ γ > 0, ∃ x : ℕ → X,
      IsDeltaPseudoOrbit (⇑f) γ x ∧ ¬ Set.Subsingleton {i : ℕ | x i = p}
  · obtain ⟨ε, hε, hball⟩ := hp
    obtain ⟨P, hP, hfPp⟩ := isolated_periodic_of_two_visits_continuous hf hpert hε hball hvisit
    let c : ℝ := min ε (δ' / 2)
    have hc_pos : 0 < c := lt_min hε (half_pos hδ')
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hcp_pos : 0 < c / (P : ℝ) := div_pos hc_pos hP_pos
    have hex_mod : ∀ m : ℕ, ∃ δ_m > 0, ∀ a b : X,
        dist a b < δ_m → dist (f^[m] a) (f^[m] b) < c / (P : ℝ) := by
      intro m
      have huc : UniformContinuous (f^[m]) :=
        CompactSpace.uniformContinuous_of_continuous (f.continuous.iterate m)
      exact Metric.uniformContinuous_iff.mp huc (c / (P : ℝ)) hcp_pos
    let δ_ : ℕ → ℝ := fun m ↦ Classical.choose (hex_mod m)
    have hδ_pos : ∀ m : ℕ, 0 < δ_ m := fun m ↦ (Classical.choose_spec (hex_mod m)).1
    have hδ_spec : ∀ m : ℕ, ∀ a b : X,
        dist a b < δ_ m → dist (f^[m] a) (f^[m] b) < c / (P : ℝ) :=
      fun m ↦ (Classical.choose_spec (hex_mod m)).2
    have hrange_ne : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP⟩
    let γ_p : ℝ := min (c / (P : ℝ)) ((Finset.range P).inf' hrange_ne δ_)
    have hγ_p_pos : 0 < γ_p := by
      refine lt_min hcp_pos ?_
      rw [Finset.lt_inf'_iff]
      intro m _
      exact hδ_pos m
    have hmod : ∀ m < P, ∀ a b : X, dist a b < γ_p → dist (f^[m] a) (f^[m] b) < c / (P : ℝ) := by
      intro m hm a b hab
      apply hδ_spec m a b
      refine lt_of_lt_of_le hab ((min_le_right _ _).trans ?_)
      exact Finset.inf'_le δ_ (Finset.mem_range.mpr hm)
    have hbound := dist_iterate_le_of_uniform_modulus (⇑f) hmod
    have hperiod_mul : ∀ q : ℕ, f^[q * P] p = p := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hfPp, ih]
    refine ⟨γ_p, hγ_p_pos, fun x hx ↦ ?_⟩
    by_cases hsub : Set.Subsingleton {i : ℕ | x i = p}
    · exact Or.inl hsub
    · right
      refine ⟨⟨P, hP, hfPp⟩, ?_, ?_⟩
      · obtain ⟨M₀, hM₀⟩ := Set.not_subsingleton_iff.mp hsub
        exact ⟨M₀, ⟨0, hM₀.1.symm⟩⟩
      · intro M hM
        obtain ⟨r, hr⟩ := hM
        dsimp only at hr
        have hex_k : ∃ k < P, f^[k] (x M) = p := by
          have hr_mod : f^[r] p = f^[r % P] p := by
            conv_lhs =>
              rw [← Nat.div_add_mod r P, Nat.mul_comm, Nat.add_comm, Function.iterate_add_apply,
                hperiod_mul]
          by_cases hrem : r % P = 0
          · refine ⟨0, hP, ?_⟩
            rw [Function.iterate_zero, id_eq, ← hr, hr_mod, hrem, Function.iterate_zero, id_eq]
          · refine ⟨P - r % P, Nat.sub_lt hP (Nat.pos_of_ne_zero hrem), ?_⟩
            rw [← hr, hr_mod, ← Function.iterate_add_apply,
              Nat.sub_add_cancel (Nat.mod_lt r hP).le, hfPp]
        obtain ⟨k, hkP, hfk⟩ := hex_k
        have hx_shift : ∀ s : ℕ, IsDeltaPseudoOrbit (⇑f) γ_p (fun n ↦ x (s + n)) := by
          intro s
          rw [isDeltaPseudoOrbit_iff] at hx ⊢
          intro n
          have := hx (s + n)
          rwa [← Nat.add_assoc]
        have hxMk : x (M + k) = p := by
          by_cases hk0 : k = 0
          · subst hk0
            simpa only [Nat.add_zero, Function.iterate_zero, id_eq] using hfk
          · obtain ⟨_, hstrict⟩ := hbound k hkP.le (fun n ↦ x (M + n)) (hx_shift M)
            have hlt_c : dist (x (M + k)) p < c := by
              rw [← hfk]
              refine lt_of_lt_of_le (hstrict (Nat.pos_of_ne_zero hk0)) ?_
              have hcast_le : (k : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hkP.le
              calc (k : ℝ) * (c / (P : ℝ)) ≤ (P : ℝ) * (c / (P : ℝ)) :=
                    mul_le_mul_of_nonneg_right hcast_le hcp_pos.le
                _ = c := mul_div_cancel₀ c hP_pos.ne'
            have hmem : x (M + k) ∈ Metric.ball p ε := by
              rw [Metric.mem_ball]
              exact lt_of_lt_of_le hlt_c (min_le_left _ _)
            rwa [hball, Set.mem_singleton_iff] at hmem
        have hxMk_qP : ∀ q : ℕ, x (M + k + q * P) = p := by
          intro q
          induction q with
          | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hxMk
          | succ q ih =>
            obtain ⟨_, hstrict⟩ := hbound P le_rfl (fun n ↦ x (M + k + q * P + n))
              (hx_shift (M + k + q * P))
            have hlt_c : dist (x (M + k + (q + 1) * P)) p < c := by
              have hidx : M + k + (q + 1) * P = M + k + q * P + P := by
                rw [Nat.succ_mul]
                omega
              rw [hidx]
              have hstep := hstrict hP
              rw [Nat.add_zero, ih, hfPp, mul_div_cancel₀ c hP_pos.ne'] at hstep
              exact hstep
            have hmem : x (M + k + (q + 1) * P) ∈ Metric.ball p ε := by
              rw [Metric.mem_ball]
              exact lt_of_lt_of_le hlt_c (min_le_left _ _)
            rwa [hball, Set.mem_singleton_iff] at hmem
        intro i
        by_cases hik : i ≤ k
        · obtain ⟨hle, _⟩ := hbound i (hik.trans hkP.le) (fun n ↦ x (M + n)) (hx_shift M)
          have hcast_le : (i : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (hik.trans hkP.le)
          calc dist (x (M + i)) (f^[i] (x M))
              ≤ (i : ℝ) * (c / (P : ℝ)) := hle
            _ ≤ (P : ℝ) * (c / (P : ℝ)) := mul_le_mul_of_nonneg_right hcast_le hcp_pos.le
            _ = c := mul_div_cancel₀ c hP_pos.ne'
            _ ≤ δ' / 2 := min_le_right _ _
        · have hik_gt : k < i := Nat.lt_of_not_ge hik
          let d := i - k
          let q := d / P
          let rem := d % P
          have hrem_lt : rem < P := Nat.mod_lt d hP
          have hi_decomp : M + i = M + k + q * P + rem := by
            have : i = k + (q * P + rem) := by
              rw [Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le hik_gt.le]
            omega
          have hfi_eq : f^[i] (x M) = f^[rem] p := by
            have : i = rem + (q * P + k) := by
              have : i = k + (q * P + rem) := by
                rw [Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le hik_gt.le]
              omega
            rw [this, Function.iterate_add_apply, Function.iterate_add_apply, hfk, hperiod_mul]
          obtain ⟨hle, _⟩ := hbound rem hrem_lt.le (fun n ↦ x (M + k + q * P + n))
            (hx_shift (M + k + q * P))
          rw [Nat.add_zero, hxMk_qP q] at hle
          have hcast_le : (rem : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hrem_lt.le
          calc dist (x (M + i)) (f^[i] (x M))
              = dist (x (M + k + q * P + rem)) (f^[rem] p) := by rw [hi_decomp, hfi_eq]
            _ ≤ (rem : ℝ) * (c / (P : ℝ)) := hle
            _ ≤ (P : ℝ) * (c / (P : ℝ)) := mul_le_mul_of_nonneg_right hcast_le hcp_pos.le
            _ = c := mul_div_cancel₀ c hP_pos.ne'
            _ ≤ δ' / 2 := min_le_right _ _
  · push Not at hvisit
    obtain ⟨γ_p, hγ_p, honly⟩ := hvisit
    exact ⟨γ_p, hγ_p, fun x hx ↦ Or.inl (honly x hx)⟩

/-- Dichotomy for an isolated point `p` under neighborhood shadowing in `C(X, X)` on a perturbable
compact metric space `X`. -/
theorem isolated_periodic_or_at_most_once_continuous (hX : IsPerturbableSpace X) (f : C(X, X))
    (hpert : ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
      dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x))
    {p : X} (hp : ∃ r > 0, Metric.ball p r = {p}) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ γ_p > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ_p x →
      (Set.Subsingleton {i : ℕ | x i = p}) ∨
      ((∃ P > 0, f^[P] p = p) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p)) ∧
        ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p) →
          ∀ i : ℕ, dist (x (M + i)) (f^[i] (x M)) ≤ δ' / 2) :=
  isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap
    (hX.isPerturbableMap f) hpert hp hδ'

/-- Supremum bound variant of `isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap`,
yielding `⨆ i : ℕ, dist (x (M + i)) (f^[i] (x M)) < δ'` in the periodic-orbit case. -/
theorem isolated_periodic_or_at_most_once_continuous_iSup_of_isPerturbableMap
    {f : C(X, X)} (hf : IsPerturbableMap f)
    (hpert : ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
      dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x))
    {p : X} (hp : ∃ r > 0, Metric.ball p r = {p}) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ γ_p > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ_p x →
      (Set.Subsingleton {i : ℕ | x i = p}) ∨
      ((∃ P > 0, f^[P] p = p) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p)) ∧
        ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p) →
          (⨆ i : ℕ, dist (x (M + i)) (f^[i] (x M))) < δ') := by
  obtain ⟨γ_p, hγ_p, hmain⟩ :=
    isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap hf hpert hp hδ'
  refine ⟨γ_p, hγ_p, fun x hx ↦ ?_⟩
  rcases hmain x hx with h1 | ⟨hper, hex, hall⟩
  · exact Or.inl h1
  · refine Or.inr ⟨hper, hex, fun M hM ↦ ?_⟩
    exact lt_of_le_of_lt (ciSup_le (hall M hM)) (half_lt_self hδ')

/-- Supremum bound variant of `isolated_periodic_or_at_most_once_continuous` on a perturbable
compact metric space `X`. -/
theorem isolated_periodic_or_at_most_once_continuous_iSup (hX : IsPerturbableSpace X) (f : C(X, X))
    (hpert : ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
      dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x))
    {p : X} (hp : ∃ r > 0, Metric.ball p r = {p}) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ γ_p > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ_p x →
      (Set.Subsingleton {i : ℕ | x i = p}) ∨
      ((∃ P > 0, f^[P] p = p) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p)) ∧
        ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p) →
          (⨆ i : ℕ, dist (x (M + i)) (f^[i] (x M))) < δ') :=
  isolated_periodic_or_at_most_once_continuous_iSup_of_isPerturbableMap
    (hX.isPerturbableMap f) hpert hp hδ'

end IsolatedPoints

/-! ### Theorems 20 & 23 and Corollary 21: Shadowing in `C(X, X)` -/

section ContinuousShadowing

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A perturbable continuous self-map `f : C(X, X)` on a compact metric space `X` has shadowing if
and only if for every `ε > 0` there exists `δ > 0` such that every orbit of every continuous map
`g : C(X, X)` within uniform distance `< δ` of `f` is `ε`-shadowed by an `f`-orbit. -/
theorem hasShadowing_iff_continuousMap_of_isPerturbableMap
    {f : C(X, X)} (hf : IsPerturbableMap f) :
    HasShadowing (⇑f) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
        dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
          ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x) := by
  classical
  constructor
  · intro hf_shad ε hε
    obtain ⟨δ, hδ, hshad⟩ := (hasShadowing_iff.mp hf_shad) ε hε
    refine ⟨δ, hδ, fun g hg x ↦ ?_⟩
    rw [dist_comm] at hg
    exact hshad _ (isDeltaPseudoOrbit_of_dist_lt hg x)
  · intro hpert
    rw [hasShadowing_iff]
    intro ε hε
    rcases isEmpty_or_nonempty X with hemp | hne
    · refine ⟨1, zero_lt_one, fun x _ ↦ IsEmpty.elim hemp (x 0)⟩
    obtain ⟨δ, hδ, hpert_quarter⟩ := hpert (ε / 4) (by positivity)
    obtain ⟨γ₀, hγ₀, happrox⟩ := exists_continuousMap_approx_orbit_of_isPerturbableMap hf hδ
    let γ : ℝ := min (ε / 2) γ₀
    have hγ_pos : 0 < γ := lt_min (half_pos hε) hγ₀
    have hγ_le_γ₀ : γ ≤ γ₀ := min_le_right _ _
    have hγ_le_half : γ ≤ ε / 2 := min_le_left _ _
    have huc_ex : ∃ δ_uc > 0, ∀ a b : X, dist a b < δ_uc → dist (f a) (f b) < γ / 3 :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
        (γ / 3) (by positivity)
    obtain ⟨δ_uc, hδ_uc_pos, huc_spec⟩ := huc_ex
    let β : ℝ := min (γ / 3) δ_uc
    have hβ_pos : 0 < β := lt_min (by positivity) hδ_uc_pos
    have hβγ : β ≤ γ / 3 := min_le_left _ _
    have huc : ∀ a b : X, dist a b < β → dist (f a) (f b) < γ / 3 :=
      fun a b hab ↦ huc_spec a b (lt_of_lt_of_le hab (min_le_right _ _))
    let S : Set X := {z : X | (Metric.ball z β).Infinite}
    have hS_def : ∀ z : X, z ∈ S ↔ (Metric.ball z β).Infinite := fun _ ↦ Iff.rfl
    have hSc_fin : Sᶜ.Finite := finite_setOf_ball_finite hβ_pos
    let F : Finset X := hSc_fin.toFinset
    have hex_γp : ∀ p : F, ∃ γ_p > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ_p x →
        (Set.Subsingleton {i : ℕ | x i = p.1}) ∨
        ((∃ P > 0, f^[P] p.1 = p.1) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p.1)) ∧
          ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p.1) →
            ∀ i : ℕ, dist (x (M + i)) (f^[i] (x M)) ≤ (γ / 3) / 2) := by
      intro p
      have hp_fin : (Metric.ball p.1 β).Finite := by
        have hpSc : p.1 ∈ Sᶜ := hSc_fin.mem_toFinset.mp p.2
        simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_infinite] using hpSc
      exact isolated_periodic_or_at_most_once_continuous_of_isPerturbableMap hf hpert
        (isolated_of_ball_finite hβ_pos hp_fin) (by positivity)
    let γp : F → ℝ := fun p ↦ Classical.choose (hex_γp p)
    have hγp_pos : ∀ p : F, 0 < γp p := fun p ↦ (Classical.choose_spec (hex_γp p)).1
    have hγp_spec : ∀ p : F, ∀ x : ℕ → X, IsDeltaPseudoOrbit (⇑f) (γp p) x →
        (Set.Subsingleton {i : ℕ | x i = p.1}) ∨
        ((∃ P > 0, f^[P] p.1 = p.1) ∧ (∃ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p.1)) ∧
          ∀ M : ℕ, x M ∈ Set.range (fun k ↦ f^[k] p.1) →
            ∀ i : ℕ, dist (x (M + i)) (f^[i] (x M)) ≤ (γ / 3) / 2) :=
      fun p ↦ (Classical.choose_spec (hex_γp p)).2
    let δ₀ : ℝ :=
      if hF : F.Nonempty then min β (F.attach.inf' (Finset.attach_nonempty_iff.mpr hF) γp) else β
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      split_ifs with hF
      · refine lt_min hβ_pos ?_
        rw [Finset.lt_inf'_iff]
        intro p _
        exact hγp_pos p
      · exact hβ_pos
    have hδ₀_le_β : δ₀ ≤ β := by
      dsimp only [δ₀]
      split_ifs with hF
      · exact min_le_left _ _
      · exact le_rfl
    have hδ₀_le_γp : ∀ p : F, δ₀ ≤ γp p := by
      intro p
      have hF : F.Nonempty := ⟨p.1, p.2⟩
      dsimp only [δ₀]
      split_ifs
      exact (min_le_right _ _).trans (Finset.inf'_le γp (Finset.mem_attach F p))
    refine ⟨δ₀, hδ₀_pos, fun x hx ↦ ?_⟩
    have hx_β : IsDeltaPseudoOrbit (⇑f) β x := by
      rw [isDeltaPseudoOrbit_iff] at hx ⊢
      exact fun i ↦ lt_of_lt_of_le (hx i) hδ₀_le_β
    have hex_y : ∃ y : ℕ → X, IsDeltaPseudoOrbit (⇑f) γ y ∧
        (∀ i j : ℕ, y i = y j → y (i + 1) = y (j + 1)) ∧
        ∀ i : ℕ, dist (y i) (x i) ≤ γ / 3 := by
      by_cases hcase1 : ∀ i j : ℕ, i < j → x i = x j → x i ∈ S
      · exact exists_injective_approx_of_nonisolated f hβ_pos hβγ huc hS_def hSc_fin hx_β hcase1
      · push Not at hcase1
        obtain ⟨i₀, j₀, hij₀, hxi₀j₀, hxi₀_Sc⟩ := hcase1
        let P_pred : ℕ → Prop := fun m ↦ ∃ q ∈ Sᶜ,
          x m ∈ Set.range (fun k ↦ f^[k] q) ∧ ¬ Set.Subsingleton {i : ℕ | x i = q}
        have hex_P : ∃ m : ℕ, P_pred m := by
          refine ⟨i₀, x i₀, hxi₀_Sc, ⟨0, rfl⟩, ?_⟩
          rw [Set.not_subsingleton_iff]
          exact ⟨i₀, rfl, j₀, hxi₀j₀.symm, hij₀.ne⟩
        let M : ℕ := Nat.find hex_P
        obtain ⟨p, hpSc, hM_orb, hp_not_sub⟩ := Nat.find_spec hex_P
        have hmin : ∀ m < M, ∀ q ∈ Sᶜ,
            x m ∈ Set.range (fun k ↦ f^[k] q) → Set.Subsingleton {i : ℕ | x i = q} := by
          intro m hm q hqSc hm_orb
          by_contra hnot
          exact Nat.find_min hex_P hm ⟨q, hqSc, hm_orb, hnot⟩
        let pF : F := ⟨p, hSc_fin.mem_toFinset.mpr hpSc⟩
        have hx_γp : IsDeltaPseudoOrbit (⇑f) (γp pF) x := by
          rw [isDeltaPseudoOrbit_iff] at hx ⊢
          exact fun i ↦ lt_of_lt_of_le (hx i) (hδ₀_le_γp pF)
        rcases hγp_spec pF x hx_γp with hsub_p | ⟨⟨P, hP, hfPp⟩, _, hall_p⟩
        · exact absurd hsub_p hp_not_sub
        · obtain ⟨r, hr⟩ := hM_orb
          dsimp only at hr
          have hfPM : f^[P] (x M) = x M := by
            rw [← hr, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfPp]
          exact exists_consistent_approx_of_isolated f hβ_pos hβγ huc hS_def hSc_fin hx_β
            hpSc hp_not_sub hP ⟨r, hr⟩ hfPM hmin (hall_p M ⟨r, hr⟩)
    obtain ⟨y, hy, hcons, hyx⟩ := hex_y
    have hy_γ₀ : IsDeltaPseudoOrbit (⇑f) γ₀ y := by
      rw [isDeltaPseudoOrbit_iff] at hy ⊢
      exact fun i ↦ lt_of_lt_of_le (hy i) hγ_le_γ₀
    have hex_approx : ∀ N : ℕ, ∃ q : X, ∀ i ≤ N, dist (f^[i] q) (x i) ≤ ε / 2 := by
      intro N
      obtain ⟨gN, zN, hgN_dist, hgN_orb⟩ := happrox y hy_γ₀ hcons N
      rw [dist_comm] at hgN_dist
      obtain ⟨qN, hqN⟩ := hpert_quarter gN hgN_dist zN
      refine ⟨qN, fun i hiN ↦ ?_⟩
      have h1 : dist (f^[i] qN) (y i) < ε / 4 := by
        have hi_shad := hqN i
        dsimp only at hi_shad
        rwa [hgN_orb i hiN] at hi_shad
      have h2 : dist (y i) (x i) ≤ γ / 3 := hyx i
      have htri := dist_triangle (f^[i] qN) (y i) (x i)
      linarith
    choose q hq using hex_approx
    obtain ⟨q_lim, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set X)).tendsto_subseq (fun _ ↦ Set.mem_univ _)
    refine ⟨q_lim, fun i ↦ ?_⟩
    have hcont_i : Continuous (f^[i]) := f.continuous.iterate i
    have htend_fi : Tendsto (fun k ↦ f^[i] (q (φ k))) atTop (nhds (f^[i] q_lim)) :=
      (hcont_i.continuousAt.tendsto).comp hφ_tendsto
    have htend_dist : Tendsto (fun k ↦ dist (f^[i] (q (φ k))) (x i)) atTop
        (nhds (dist (f^[i] q_lim) (x i))) :=
      htend_fi.dist tendsto_const_nhds
    have hev_le : ∀ᶠ k in atTop, dist (f^[i] (q (φ k))) (x i) ≤ ε / 2 := by
      rw [eventually_atTop]
      refine ⟨i, fun k hk ↦ ?_⟩
      exact hq (φ k) i (hk.trans (hφ_mono.id_le k))
    have hlim_le : dist (f^[i] q_lim) (x i) ≤ ε / 2 :=
      le_of_tendsto htend_dist hev_le
    linarith

/-- On a perturbable compact metric space `X`, a continuous self-map `f : C(X, X)` has shadowing
if and only if for every `ε > 0` there exists `δ > 0` such that every orbit of every continuous map
`g : C(X, X)` within uniform distance `< δ` of `f` is `ε`-shadowed by an `f`-orbit. -/
theorem hasShadowing_iff_continuousMap (hX : IsPerturbableSpace X) (f : C(X, X)) :
    HasShadowing (⇑f) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
        dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
          ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x) :=
  hasShadowing_iff_continuousMap_of_isPerturbableMap (hX.isPerturbableMap f)

/-- On a compact metric space `X` that is either totally disconnected or admits an $mc$-space
$c$-structure, a continuous self-map `f : C(X, X)` has shadowing if and only if for every `ε > 0`
there exists `δ > 0` such that every orbit of every `g : C(X, X)` within uniform distance `< δ` of
`f` is `ε`-shadowed by an `f`-orbit. -/
theorem hasShadowing_iff_continuousMap_of_totallyDisconnected_or_isMCSpace
    (hX : TotallyDisconnectedSpace X ∨ ∃ F : Topology.CStructure X, F.IsMCSpace) (f : C(X, X)) :
    HasShadowing (⇑f) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X),
        dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) < δ → ∀ x : X,
          ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) (fun i ↦ g^[i] x) :=
  hasShadowing_iff_continuousMap
    (isPerturbableSpace_of_totallyDisconnected_or_isMCSpace hX) f

end ContinuousShadowing

/-! ### Corollary 28: Shadowing, `FGPOTP`, and `CGPOTP` -/

section GeneratedShadowingEquiv

/-- A continuous self-map `f : C(X, X)` on a compact metric space `X` has shadowing if and only if
it has `FGPOTP`. -/
theorem hasShadowing_iff_hasFGPOTP {X : Type*} [MetricSpace X] [CompactSpace X] (f : C(X, X)) :
    HasShadowing (⇑f) ↔ HasFGPOTP (⇑f) := by
  rw [hasShadowing_iff_uniformFun f, hasFGPOTP_iff]
  constructor
  · intro hpert ε hε
    obtain ⟨δ, hδ, h⟩ := hpert ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [isFunctionallyGeneratedPseudoOrbit_iff] at hx
    obtain ⟨g, z₀, hfg, hxz⟩ := hx
    rw [dist_comm] at hfg
    obtain ⟨z, hz⟩ := h g hfg z₀
    have horb : (fun i ↦ (UniformFun.toFun g)^[i] z₀) = x := funext fun i ↦ (hxz i).symm
    rw [horb] at hz
    exact ⟨z, hz⟩
  · intro hfg ε hε
    obtain ⟨δ, hδ, h⟩ := hfg ε hε
    refine ⟨δ, hδ, fun g hgf x ↦ ?_⟩
    rw [dist_comm] at hgf
    exact h (fun i ↦ (UniformFun.toFun g)^[i] x) ⟨g, x, hgf, fun _ ↦ rfl⟩

/-- Every dynamical system with `FGPOTP` has `CGPOTP`. -/
theorem HasFGPOTP.hasCGPOTP {X : Type*} [MetricSpace X] [BoundedSpace X] {f : X → X}
    (hf : HasFGPOTP f) : HasCGPOTP f := by
  rw [hasCGPOTP_iff]
  intro ε hε
  obtain ⟨δ, hδ, hfg⟩ := (hasFGPOTP_iff.mp hf) ε hε
  exact ⟨δ, hδ, fun x hx ↦ hfg x hx.isFunctionallyGeneratedPseudoOrbit⟩

/-- On a compact metric space `X`, every perturbable continuous map `f : C(X, X)` with `CGPOTP`
has shadowing. -/
theorem hasShadowing_of_isPerturbableMap_of_hasCGPOTP {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : C(X, X)} (hf_pert : IsPerturbableMap f) (hf : HasCGPOTP (⇑f)) : HasShadowing (⇑f) := by
  rw [hasShadowing_iff_continuousMap_of_isPerturbableMap hf_pert]
  intro ε hε
  obtain ⟨δ, hδ, hcg⟩ := (hasCGPOTP_iff.mp hf) ε hε
  refine ⟨δ, hδ, fun g hgf x ↦ ?_⟩
  rw [dist_comm] at hgf
  exact hcg (fun i ↦ g^[i] x) ⟨g, x, hgf, fun _ ↦ rfl⟩

/-- On a perturbable compact metric space `X`, every continuous self-map `f : C(X, X)` with
`CGPOTP` has shadowing. -/
theorem hasShadowing_of_isPerturbableSpace_of_hasCGPOTP {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : IsPerturbableSpace X) {f : C(X, X)} (hf : HasCGPOTP (⇑f)) : HasShadowing (⇑f) :=
  hasShadowing_of_isPerturbableMap_of_hasCGPOTP (hX.isPerturbableMap f) hf

/-- On a perturbable compact metric space `X`, every continuous self-map `f : C(X, X)` with
`CGPOTP` has `FGPOTP`. -/
theorem hasFGPOTP_of_isPerturbableSpace_of_hasCGPOTP {X : Type*} [MetricSpace X] [CompactSpace X]
    (hX : IsPerturbableSpace X) {f : C(X, X)} (hf : HasCGPOTP (⇑f)) : HasFGPOTP (⇑f) :=
  (hasShadowing_iff_hasFGPOTP f).mp (hasShadowing_of_isPerturbableSpace_of_hasCGPOTP hX hf)

end GeneratedShadowingEquiv

/-! ### Theorem 31: Upper Hausdorff semicontinuity of the orbit map -/

section OrbitUpperHausdorffSemicontinuity

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A perturbable continuous self-map `f : C(X, X)` on a compact metric space `X` has shadowing if
and only if the orbit-set map `g ↦ orbitSet (⇑g)` from `C(X, X)` to `Set (ℕ →ᵤ X)` is upper
Hausdorff semicontinuous at `f`. -/
theorem hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet_of_isPerturbableMap
    {f : C(X, X)} (hf : IsPerturbableMap f) :
    HasShadowing (⇑f) ↔
      IsUpperHausdorffSemicontinuousAt (fun g : C(X, X) ↦ orbitSet (⇑g)) f := by
  rw [isUpperHausdorffSemicontinuousAt_iff]
  constructor
  · intro hf_shad ε hε
    obtain ⟨δ, hδ, hshad⟩ := (hasShadowing_iff.mp hf_shad) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun g hfg y hy ↦ ?_⟩
    rw [mem_orbitSet_iff] at hy
    obtain ⟨x, rfl⟩ := hy
    have hdist_eq : dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) = dist f g :=
      UniformFun.isometry_ofFun_continuousMap.dist_eq f g
    have hfg_unif : dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < δ := by
      rwa [hdist_eq]
    obtain ⟨z, hz⟩ := hshad _ (isDeltaPseudoOrbit_of_dist_lt hfg_unif x)
    refine ⟨orbitSeq (⇑f) z, ⟨z, rfl⟩, ?_⟩
    have hdist_le : dist (orbitSeq (⇑g) x) (orbitSeq (⇑f) z) ≤ ε / 2 := by
      refine (UniformFun.dist_le (half_pos hε).le).mpr fun i ↦ ?_
      simp only [orbitSeq_apply]
      rw [dist_comm]
      exact (hz i).le
    linarith
  · intro husc
    rw [hasShadowing_iff_continuousMap_of_isPerturbableMap hf]
    intro ε hε
    obtain ⟨δ, hδ, h_uhsc⟩ := husc ε hε
    refine ⟨δ, hδ, fun g hgf x ↦ ?_⟩
    have hdist_eq : dist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f)) = dist g f :=
      UniformFun.isometry_ofFun_continuousMap.dist_eq g f
    have hfg : dist f g < δ := by
      rw [dist_comm, ← hdist_eq]
      exact hgf
    obtain ⟨w, hw_mem, hw_dist⟩ := h_uhsc g hfg (orbitSeq (⇑g) x) ⟨x, rfl⟩
    rw [mem_orbitSet_iff] at hw_mem
    obtain ⟨z, rfl⟩ := hw_mem
    refine ⟨z, fun i ↦ ?_⟩
    have hle : dist (UniformFun.toFun (orbitSeq (⇑f) z) i)
        (UniformFun.toFun (orbitSeq (⇑g) x) i) ≤
        dist (orbitSeq (⇑f) z) (orbitSeq (⇑g) x) :=
      (UniformFun.dist_le dist_nonneg).mp le_rfl i
    simp only [orbitSeq_apply] at hle
    rw [dist_comm] at hw_dist
    exact lt_of_le_of_lt hle hw_dist

/-- On a perturbable compact metric space `X`, a continuous self-map `f : C(X, X)` has shadowing
if and only if the orbit-set map `g ↦ orbitSet (⇑g)` from `C(X, X)` to `Set (ℕ →ᵤ X)` is upper
Hausdorff semicontinuous at `f`. -/
theorem hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet
    (hX : IsPerturbableSpace X) (f : C(X, X)) :
    HasShadowing (⇑f) ↔
      IsUpperHausdorffSemicontinuousAt (fun g : C(X, X) ↦ orbitSet (⇑g)) f :=
  hasShadowing_iff_isUpperHausdorffSemicontinuousAt_orbitSet_of_isPerturbableMap
    (hX.isPerturbableMap f)

end OrbitUpperHausdorffSemicontinuity

end Papers.arxiv_2106_01957
