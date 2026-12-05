module
/- Source paper attribution (adapted work):
   Adapted from: Hsin-Lun Li, "Mixed Deffuant Dynamics", arXiv:2112.02956v1,
   https://arxiv.org/abs/2112.02956v1. Copyright (c) 2021 Hsin-Lun Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original author is implied.
-/
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2112_02956.Model

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Probability.ConditionalExpectation
import Papers.arxiv_2112_02956.Geometry

/-!
# Mixed Deffuant Dynamics: Finite-Time Profile Bounds and Asymptotic Stability

Almost-sure finite-time `δ`-bounds on profile edges and coordinatewise asymptotic stability for
mixed Deffuant opinion dynamics on finite agent sets in finite-dimensional real normed spaces.

## Main declarations

- **Profile hitting time**: `Papers.arxiv_2112_02956.profileHittingTime`,
  `Papers.arxiv_2112_02956.profileHittingTime_def`,
  `Papers.arxiv_2112_02956.profileHittingTime_lt_top_iff`,
  `Papers.arxiv_2112_02956.profileHittingTime_eq_top_iff`,
  `Papers.arxiv_2112_02956.profileHittingTime_le_of_forall`,
  `Papers.arxiv_2112_02956.profileHittingTime_spec`,
  `Papers.arxiv_2112_02956.measurable_profileHittingTime`.
- **Conditional Borel–Cantelli and compact convex-hull engine**:
  `Papers.arxiv_2112_02956.ae_not_frequently_profileGraph_norm_sub_gt`.
- **Almost-sure finite hitting time**:
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_of_frequently_le`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_of_limsup_pos`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_euclidean`.
- **Uniform eventual profile bounds and asymptotic stability**:
  `Papers.arxiv_2112_02956.ae_eventually_profileGraph_norm_sub_le`,
  `Papers.arxiv_2112_02956.ae_eventually_profileGraph_norm_sub_le_euclidean`,
  `Papers.arxiv_2112_02956.ae_exists_tendsto_mixedDeffuantTrajectory`,
  `Papers.arxiv_2112_02956.ae_exists_tendsto_mixedDeffuantTrajectory_euclidean`,
  `Papers.arxiv_2112_02956.ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le`,
  `Papers.arxiv_2112_02956.ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le_euclidean`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02956v1`), lines 141–170.

- Profile hitting time `τ_δ` (`main.tex`, line 144): `Papers.arxiv_2112_02956.profileHittingTime`,
  `Papers.arxiv_2112_02956.profileHittingTime_def`,
  `Papers.arxiv_2112_02956.profileHittingTime_lt_top_iff`,
  `Papers.arxiv_2112_02956.profileHittingTime_eq_top_iff`,
  `Papers.arxiv_2112_02956.profileHittingTime_le_of_forall`,
  `Papers.arxiv_2112_02956.profileHittingTime_spec`,
  `Papers.arxiv_2112_02956.measurable_profileHittingTime`.
- Conditional Borel–Cantelli and compact convex-hull Lyapunov contradiction (`main.tex`,
  lines 148–154 and 165–166): `Papers.arxiv_2112_02956.ae_not_frequently_profileGraph_norm_sub_gt`.
- Theorem 2 and post-proof remark (`main.tex`, lines 142–156):
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_of_frequently_le`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_of_limsup_pos`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top`,
  `Papers.arxiv_2112_02956.ae_profileHittingTime_lt_top_euclidean`.
- Corollary 3 (`main.tex`, lines 158–169):
  `Papers.arxiv_2112_02956.ae_eventually_profileGraph_norm_sub_le`,
  `Papers.arxiv_2112_02956.ae_eventually_profileGraph_norm_sub_le_euclidean`,
  `Papers.arxiv_2112_02956.ae_exists_tendsto_mixedDeffuantTrajectory`,
  `Papers.arxiv_2112_02956.ae_exists_tendsto_mixedDeffuantTrajectory_euclidean`,
  `Papers.arxiv_2112_02956.ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le`,
  `Papers.arxiv_2112_02956.ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le_euclidean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Sym2 Topology

namespace Papers.arxiv_2112_02956

universe u v

/-! ### 1. Profile hitting time `τ_δ` -/

section ProfileHittingTime

section Deterministic

variable {Ω V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- First time `t : WithTop ℕ` at which every edge `(i, j)` of the profile graph
`profileGraph (G t) ε (mixedDeffuantTrajectory ε μ x₀ sel t ω)` has opinion distance at most `δ`
(`⊤` if no such finite time exists). -/
noncomputable def profileHittingTime (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧
    ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
      ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
        mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ}

/-- Explicit definition of `profileHittingTime`. -/
theorem profileHittingTime_def (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) (δ : ℝ) (ω : Ω) :
    profileHittingTime G ε μ x₀ sel δ ω =
      sInf {t : WithTop ℕ | ∃ n : ℕ, t = n ∧
        ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ} := by rfl

/-- If every profile edge at time `n : ℕ` has opinion distance at most `δ`, then
`profileHittingTime G ε μ x₀ sel δ ω ≤ n`. -/
theorem profileHittingTime_le_of_forall {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ}
    (hn : ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
      ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
        mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ) :
    profileHittingTime G ε μ x₀ sel δ ω ≤ n :=
  sInf_le ⟨n, rfl, hn⟩

@[simp, grind =]
theorem profileHittingTime_lt_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    profileHittingTime G ε μ x₀ sel δ ω < ⊤ ↔
      ∃ n : ℕ, ∀ i j : V,
        (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦
    (profileHittingTime_le_of_forall hn).trans_lt (WithTop.coe_lt_top n)⟩
  by_contra hne
  push Not at hne
  have hempty :
      {t : WithTop ℕ | ∃ n : ℕ, t = n ∧
        ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, -, hn⟩
    obtain ⟨i, j, hadj, hgt⟩ := hne n
    exact not_lt_of_ge (hn i j hadj) hgt
  rw [profileHittingTime_def, hempty, sInf_empty] at hlt
  exact lt_irrefl ⊤ hlt

/-- Characterization of `profileHittingTime G ε μ x₀ sel δ ω = ⊤`. -/
theorem profileHittingTime_eq_top_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} :
    profileHittingTime G ε μ x₀ sel δ ω = ⊤ ↔
      ∀ n : ℕ, ∃ i j : V,
        (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j ∧
          δ < ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ := by
  rw [← not_lt_top_iff, profileHittingTime_lt_top_iff]
  push Not
  rfl

private lemma profileHittingTime_eq_coe_iff {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ} :
    profileHittingTime G ε μ x₀ sel δ ω = (n : WithTop ℕ) ↔
      (∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
          mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ) ∧
      ∀ m < n, ¬ ∀ i j : V,
        (profileGraph (G m) ε (mixedDeffuantTrajectory ε μ x₀ sel m ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel m ω i -
            mixedDeffuantTrajectory ε μ x₀ sel m ω j‖ ≤ δ := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∀ i j : V, (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j →
      ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
        mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ≤ δ
  refine ⟨fun heq ↦ ?_, fun ⟨hn, hmin⟩ ↦ ?_⟩
  · have hex : ∃ k : ℕ, P k :=
      profileHittingTime_lt_top_iff.mp (heq ▸ WithTop.coe_lt_top n)
    let k₀ := Nat.find hex
    have hk₀ : P k₀ := Nat.find_spec hex
    have hle1 : (n : WithTop ℕ) ≤ (k₀ : WithTop ℕ) :=
      heq ▸ profileHittingTime_le_of_forall hk₀
    have hle2 : (k₀ : WithTop ℕ) ≤ (n : WithTop ℕ) := by
      rw [← heq, profileHittingTime_def]
      refine le_sInf ?_
      rintro _ ⟨m, rfl, hm⟩
      exact WithTop.coe_le_coe.mpr (Nat.find_min' hex hm)
    have hnk₀ : n = k₀ := WithTop.coe_inj.mp (le_antisymm hle1 hle2)
    subst hnk₀
    exact ⟨hk₀, fun m hm ↦ Nat.find_min hex hm⟩
  · refine le_antisymm (profileHittingTime_le_of_forall hn) ?_
    rw [profileHittingTime_def]
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hmn ↦ hmin m hmn hm)

/-- When `profileHittingTime G ε μ x₀ sel δ ω = n` for a finite time `n : ℕ`, every profile edge
at time `n` has opinion distance at most `δ`. -/
theorem profileHittingTime_spec {G : ℕ → SimpleGraph V} {ε : ℝ} {μ : ℕ → ℝ}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V} {δ : ℝ} {ω : Ω} {n : ℕ}
    (h : profileHittingTime G ε μ x₀ sel δ ω = n) :
    ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
      ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
        mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ :=
  (profileHittingTime_eq_coe_iff.mp h).1

end Deterministic

private lemma measurable_norm_sub_pi {V E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (i j : V) :
    Measurable (fun x : V → E ↦ ‖x i - x j‖) :=
  measurable_norm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

section Measurable

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `profileHittingTime` when `V` is finite, `E` is second-countable Borel,
and `x₀` and all `sel t` are measurable. -/
theorem measurable_profileHittingTime (G : ℕ → SimpleGraph V) (ε : ℝ) (μ : ℕ → ℝ)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (δ : ℝ) :
    Measurable (profileHittingTime G ε μ x₀ sel δ) := by
  classical
  let _ : Countable V := Finite.to_countable
  let A : ℕ → Set Ω := fun n ↦
    {ω | ∀ i j : V, (profileGraph (G n) ε (mixedDeffuantTrajectory ε μ x₀ sel n ω)).Adj i j →
      ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
        mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    have hXn : Measurable (mixedDeffuantTrajectory ε μ x₀ sel n) :=
      (measurable_mixedDeffuantTrajectory ε μ hx₀ hsel n).mono
        ((mixedDeffuantFiltration hx₀ hsel).le n) le_rfl
    have hA_eq : A n = ⋂ (i : V) (j : V),
        {ω | (G n).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ ε →
          ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
            mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, profileGraph_adj, and_imp]
    rw [hA_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hadj : (G n).Adj i j
    · let fn : Ω → ℝ := fun ω ↦
        ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
          mixedDeffuantTrajectory ε μ x₀ sel n ω j‖
      have hnorm : Measurable fn := (measurable_norm_sub_pi i j).comp hXn
      have himp :
          {ω | (G n).Adj i j →
            ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
              mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ ε →
            ‖mixedDeffuantTrajectory ε μ x₀ sel n ω i -
              mixedDeffuantTrajectory ε μ x₀ sel n ω j‖ ≤ δ} =
          (fn ⁻¹' Set.Iic ε)ᶜ ∪ (fn ⁻¹' Set.Iic δ) := by
        ext ω
        simp only [fn, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
          Set.mem_Iic, hadj, forall_true_left]
        exact imp_iff_not_or
      rw [himp]
      exact (hnorm measurableSet_Iic).compl.union (hnorm measurableSet_Iic)
    · convert MeasurableSet.univ (α := Ω) using 1
      ext ω
      simp [hadj]
  have htop_meas : MeasurableSet (profileHittingTime G ε μ x₀ sel δ ⁻¹' {(⊤ : WithTop ℕ)}) := by
    have heq : profileHittingTime G ε μ x₀ sel δ ⁻¹' {(⊤ : WithTop ℕ)} = ⋂ n : ℕ, (A n)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, profileHittingTime_eq_top_iff,
        Set.mem_iInter, Set.mem_compl_iff, A, Set.mem_ofPred_eq]
      push Not
      rfl
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ (hA_meas n).compl
  have hcoe_meas : ∀ n : ℕ,
      MeasurableSet (profileHittingTime G ε μ x₀ sel δ ⁻¹' {(n : WithTop ℕ)}) := fun n ↦ by
    have heq : profileHittingTime G ε μ x₀ sel δ ⁻¹' {(n : WithTop ℕ)} =
        A n ∩ ⋂ m : Fin n, (A m)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, profileHittingTime_eq_coe_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, A, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m ↦ h2 m m.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm ↦ h2 ⟨m, hm⟩⟩⟩
    rw [heq]
    exact (hA_meas n).inter (MeasurableSet.iInter fun m ↦ (hA_meas m).compl)
  intro U _
  have hpre : profileHittingTime G ε μ x₀ sel δ ⁻¹' U =
      (if (⊤ : WithTop ℕ) ∈ U then profileHittingTime G ε μ x₀ sel δ ⁻¹' {⊤} else ∅) ∪
        ⋃ n : ℕ, if (n : WithTop ℕ) ∈ U then
          profileHittingTime G ε μ x₀ sel δ ⁻¹' {(n : WithTop ℕ)} else ∅ := by
    ext ω
    rcases eq_top_or_lt_top (profileHittingTime G ε μ x₀ sel δ ω) with htop | hlt
    · simp [htop]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
      simp [← hn]
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun n ↦ ?_)
  · split_ifs
    · exact htop_meas
    · exact MeasurableSet.empty
  · split_ifs
    · exact hcoe_meas n
    · exact MeasurableSet.empty

end Measurable

end ProfileHittingTime

/-! ### 2. Conditional Borel–Cantelli and compact convex-hull contradiction engine -/

section BorelCantelliEngine

private lemma not_frequently_profileEdge_and_selected {Ω V E : Type*} [Finite V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → SimpleGraph V} (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) {i j : V} (hne : i ≠ j)
    {μ_min δ : ℝ} (hμ_min : 0 < μ_min) (hδ : 0 < δ) (ω : Ω) :
    ¬ ∃ᶠ k in atTop,
      ((profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j ∧
        δ < ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
          mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ∧
        μ_min ≤ μ k) ∧
      sel k ω = SocialSelection.some s(i, j) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro hfreq
  let x : ℕ → V → E := fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω
  obtain ⟨t_seq, ht_mono, ht_mem⟩ := extraction_of_frequently_atTop hfreq
  have hμ1 : ∀ t, μ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨(hμ t).1, (hμ t).2.trans (by norm_num)⟩
  let m_seq : ℕ → E := fun m ↦ midpoint ℝ (x (t_seq m) i) (x (t_seq m) j)
  have hm_mem : ∀ m, m_seq m ∈ convexHull ℝ (Set.range (x₀ ω)) := fun m ↦
    (convex_convexHull ℝ (Set.range (x₀ ω))).midpoint_mem
      (mixedDeffuantTrajectory_apply_mem_convexHull ε hμ1 x₀ sel (t_seq m) ω i)
      (mixedDeffuantTrajectory_apply_mem_convexHull ε hμ1 x₀ sel (t_seq m) ω j)
  have hK_compact : IsCompact (convexHull ℝ (Set.range (x₀ ω))) :=
    (Set.finite_range (x₀ ω)).isCompact_convexHull ℝ
  obtain ⟨c₀, -, φ, hφ_mono, hc₀_lim⟩ := hK_compact.tendsto_subseq hm_mem
  have hrad_pos : 0 < μ_min * δ / 2 := by positivity
  have hev_ball : ∀ᶠ k in atTop, m_seq (φ k) ∈ Metric.closedBall c₀ (μ_min * δ / 2) :=
    hc₀_lim (Metric.closedBall_mem_nhds c₀ hrad_pos)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_ball
  let ψ : ℕ → ℕ := fun r ↦ t_seq (φ (K + r))
  have hψ_mono : StrictMono ψ :=
    ht_mono.comp (hφ_mono.comp fun a b hab ↦ Nat.add_lt_add_left hab K)
  let Z : ℕ → ℝ := fun t ↦ lyapunovZ c₀ (x t)
  have hZ_anti : Antitone Z :=
    antitone_lyapunovZ_mixedDeffuantTrajectory ε hμ c₀ x₀ sel ω
  have hstep_drop : ∀ r : ℕ, μ_min * δ ≤ Z (ψ r) - Z (ψ (r + 1)) := fun r ↦ by
    obtain ⟨⟨hadj, hgt, hμ_le⟩, hsel_eq⟩ := ht_mem (φ (K + r))
    have hle_ε : ‖x (ψ r) i - x (ψ r) j‖ ≤ ε := (profileGraph_adj.mp hadj).2
    have hc₀_ball : c₀ ∈ Metric.closedBall (midpoint ℝ (x (ψ r) i) (x (ψ r) j))
        (μ_min * δ / 2) := by
      have hm_in := hK (K + r) (Nat.le_add_right K r)
      rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall] at hm_in
    have hZ_succ : Z (ψ r + 1) =
        lyapunovZ c₀ (mixedDeffuantStep ε (μ (ψ r)) (x (ψ r)) (Option.some s(i, j))) := by
      dsimp only [Z, x]
      rw [mixedDeffuantTrajectory_succ, hsel_eq, SocialSelection.edge_some]
    have hdrop1 : μ_min * δ ≤ Z (ψ r) - Z (ψ r + 1) := by
      rw [hZ_succ]
      exact mul_le_lyapunovZ_sub_of_mem_closedBall hne (hμ (ψ r)) hμ_min hμ_le hgt hle_ε hc₀_ball
    have hZ_le : Z (ψ (r + 1)) ≤ Z (ψ r + 1) := hZ_anti (hψ_mono (Nat.lt_succ_self r))
    linarith
  have hsum_drop : ∀ N : ℕ, (N : ℝ) * (μ_min * δ) ≤ Z (ψ 0) - Z (ψ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      push_cast
      linarith [hstep_drop N]
  have hprod_pos : 0 < μ_min * δ := mul_pos hμ_min hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (Z 0 / (μ_min * δ))
  have hN_gt : Z 0 < (N : ℝ) * (μ_min * δ) := (div_lt_iff₀ hprod_pos).mp hN
  have hZ0_le : Z (ψ 0) ≤ Z 0 := hZ_anti (Nat.zero_le _)
  have hZN_nn : 0 ≤ Z (ψ N) := lyapunovZ_nonneg c₀ _
  linarith [hsum_drop N]

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any distinct agents `i ≠ j` and positive parameters `0 < μ_min` and `0 < δ`, almost surely
there are only finitely many times `k` at which `(i, j)` is a profile edge with
`δ < ‖x_i(k) - x_j(k)‖` and `μ_min ≤ μ k`. -/
theorem ae_not_frequently_profileGraph_norm_sub_gt {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) {i j : V} (hne : i ≠ j)
    {μ_min δ : ℝ} (hμ_min : 0 < μ_min) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ¬ ∃ᶠ k in atTop,
      (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j ∧
        δ < ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
          mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ∧
        μ_min ≤ μ k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : IsProbabilityMeasure P := hproc.isProbabilityMeasure
  let ℱ := mixedDeffuantFiltration hproc.measurable_x₀ hproc.measurable_sel
  let B : ℕ → Set Ω := fun k ↦
    {ω | (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j ∧
      δ < ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
        mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ∧
      μ_min ≤ μ k}
  let E_sel : ℕ → Set Ω := fun k ↦ sel k ⁻¹' {SocialSelection.some s(i, j)}
  let s : ℕ → Set Ω
    | 0 => ∅
    | k + 1 => B k ∩ E_sel k
  have hB_meas : ∀ k, MeasurableSet[ℱ k] (B k) := fun k ↦ by
    have hXk : Measurable[ℱ k] (mixedDeffuantTrajectory ε μ x₀ sel k) :=
      measurable_mixedDeffuantTrajectory ε μ hproc.measurable_x₀ hproc.measurable_sel k
    let fn : Ω → ℝ := fun ω ↦
      ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
        mixedDeffuantTrajectory ε μ x₀ sel k ω j‖
    have hnorm : Measurable[ℱ k] fn := (measurable_norm_sub_pi i j).comp hXk
    have hB_eq : B k =
        ({ω | (G k).Adj i j} ∩ (fn ⁻¹' Set.Iic ε)) ∩
          ((fn ⁻¹' Set.Ioi δ) ∩ {ω | μ_min ≤ μ k}) := by
      ext ω
      simp only [B, fn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_Ioi, profileGraph_adj]
    rw [hB_eq]
    exact ((@MeasurableSet.const Ω (ℱ k) _).inter (hnorm measurableSet_Iic)).inter
      ((hnorm measurableSet_Ioi).inter (@MeasurableSet.const Ω (ℱ k) _))
  have hs_meas : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ k =>
      have hBk : MeasurableSet[ℱ (k + 1)] (B k) := ℱ.mono (Nat.le_succ k) _ (hB_meas k)
      have hEk : MeasurableSet[ℱ (k + 1)] (E_sel k) :=
        measurable_sel_mixedDeffuantFiltration hproc.measurable_x₀ hproc.measurable_sel
          (Nat.lt_succ_self k) MeasurableSet.of_discrete
      exact hBk.inter hEk
  have hcond_eq : ∀ k, condEventProb ℱ P s k =ᵐ[P]
      fun ω ↦ (B k).indicator
        (fun _ ↦ (socialEdgeStepMeasure (G k)).real {SocialSelection.some s(i, j)}) ω := by
    intro k
    have hind_prod : (s (k + 1)).indicator (1 : Ω → ℝ) =
        (B k).indicator (1 : Ω → ℝ) * (E_sel k).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h1 : ω ∈ B k <;> by_cases h2 : ω ∈ E_sel k <;> simp [s, h1, h2]
    have hf_sm : StronglyMeasurable[ℱ k] ((B k).indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_one.indicator (hB_meas k)
    have hfg_int : Integrable ((B k).indicator (1 : Ω → ℝ) * (E_sel k).indicator (1 : Ω → ℝ)) P :=
      hind_prod ▸ (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs_meas (k + 1)))
    have hEk_m : MeasurableSet (E_sel k) := hproc.measurable_sel k MeasurableSet.of_discrete
    have hg_int : Integrable ((E_sel k).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hEk_m
    have hg_comap : StronglyMeasurable[MeasurableSpace.comap (sel k) inferInstance]
        ((E_sel k).indicator (1 : Ω → ℝ)) := by
      let indS : SocialSelection V → ℝ :=
        ({SocialSelection.some s(i, j)} : Set (SocialSelection V)).indicator 1
      have hm_indS : Measurable indS := measurable_one.indicator MeasurableSet.of_discrete
      have heq_g : (E_sel k).indicator (1 : Ω → ℝ) = indS ∘ sel k := by
        ext ω
        by_cases h : sel k ω = SocialSelection.some s(i, j) <;> simp [E_sel, indS, h]
      rw [heq_g]
      exact (hm_indS.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce_g : P[(E_sel k).indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[P]
        fun _ ↦ P[(E_sel k).indicator (1 : Ω → ℝ)] :=
      condExp_indep_eq (hproc.measurable_sel k).comap_le (ℱ.le k) hg_comap
        (indep_mixedDeffuantFiltration_sel hproc k).symm
    have hint_g : P[(E_sel k).indicator (1 : Ω → ℝ)] =
        (socialEdgeStepMeasure (G k)).real {SocialSelection.some s(i, j)} := by
      rw [integral_indicator hEk_m]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hmap : P (E_sel k) =
          socialEdgeStepMeasure (G k) {SocialSelection.some s(i, j)} := by
        rw [← (hproc.hasLaw_sel k).map_eq,
          Measure.map_apply (hproc.measurable_sel k) MeasurableSet.of_discrete]
      rw [hmap]
    rw [condEventProb_def, hind_prod]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int, hce_g]
      with ω hmul hgω
    rw [hmul, Pi.mul_apply, hgω, hint_g]
    by_cases hBω : ω ∈ B k <;> simp [hBω]
  let p_min : ℝ := ((Fintype.card V).choose 2 : ℝ)⁻¹
  have hcard_ge_two : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩
  have hchoose_pos : 0 < (Fintype.card V).choose 2 := Nat.choose_pos hcard_ge_two
  have hp_min_pos : 0 < p_min := inv_pos.mpr (Nat.cast_pos.mpr hchoose_pos)
  let r : ℕ → Ω → ℝ := fun k ω ↦ (B k).indicator (fun _ ↦ p_min) ω
  let G_ev : Set Ω := {ω | ∃ᶠ k in atTop, ω ∈ B k}
  have hr_ae : ∀ᵐ ω ∂P, ω ∈ G_ev →
      (∀ k, 0 ≤ r k ω ∧ r k ω ≤ condEventProb ℱ P s k ω) ∧ ¬ Summable (fun k ↦ r k ω) := by
    filter_upwards [ae_all_iff.mpr hcond_eq] with ω hω hGω
    refine ⟨fun k ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ hp_min_pos.le, ?_⟩, ?_⟩
    · rw [hω k]
      by_cases hBk : ω ∈ B k
      · simp only [r, Set.indicator_of_mem hBk]
        exact inv_choose_two_le_socialEdgeStepMeasure_real_of_adj (profileGraph_adj.mp hBk.1).1
      · simp [r, hBk]
    · intro hsum
      have hev_lt : ∀ᶠ k in atTop, r k ω < p_min :=
        hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hp_min_pos)
      obtain ⟨k, hkB, hklt⟩ := (hGω.and_eventually hev_lt).exists
      simp only [r, Set.indicator_of_mem hkB, lt_self_iff_false] at hklt
  have hdiff_zero : P (G_ev \ limsup s atTop) = 0 :=
    measure_diff_limsup_eq_zero_of_le_condEventProb hs_meas hr_ae
  have hae_not_diff : ∀ᵐ ω ∂P, ω ∉ G_ev \ limsup s atTop := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hdiff_zero
  filter_upwards [hae_not_diff] with ω hω hfreqB
  have hmem_limsup : ω ∈ limsup s atTop := by
    by_contra hnmem
    exact hω ⟨hfreqB, hnmem⟩
  rw [mem_limsup_iff_frequently_mem] at hmem_limsup
  have hfreq_both : ∃ᶠ k in atTop, ω ∈ B k ∧ sel k ω = SocialSelection.some s(i, j) := by
    rw [frequently_atTop] at hmem_limsup ⊢
    intro N
    obtain ⟨n, hn, hsn⟩ := hmem_limsup (N + 1)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    exact ⟨k, by omega, hsn⟩
  exact not_frequently_profileEdge_and_selected ε hμ x₀ sel hne hμ_min hδ ω hfreq_both

end BorelCantelliEngine

/-! ### 3. Almost-sure finiteness of `profileHittingTime` -/

section FiniteHittingTime

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost-sure finiteness of `profileHittingTime` whenever there exists `μ_min > 0` such that
`μ_min ≤ μ t` infinitely often (`∃ᶠ t in Filter.atTop, μ_min ≤ μ t`). -/
theorem ae_profileHittingTime_lt_top_of_frequently_le {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hfreq : ∃ μ_min > 0, ∃ᶠ t in atTop, μ_min ≤ μ t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, profileHittingTime G ε μ x₀ sel δ ω < ⊤ := by
  let _ : Countable V := Finite.to_countable
  obtain ⟨μ_min, hμ_min, hfreq_μ⟩ := hfreq
  have hae_pair : ∀ i j : V,
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, μ_min ≤ μ k →
        (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
            mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ≤ δ := by
    intro i j
    by_cases hne : i = j
    · subst hne
      exact ae_of_all P fun ω ↦ Eventually.of_forall fun k _ hadj ↦
        False.elim ((profileGraph (G k) ε _).loopless.irrefl i hadj)
    · filter_upwards [ae_not_frequently_profileGraph_norm_sub_gt hproc ε hμ hne hμ_min hδ]
        with ω hnot
      rw [Filter.not_frequently] at hnot
      refine hnot.mono fun k hk hμk hadj ↦ not_lt.mp fun hgt ↦ hk ⟨hadj, hgt, hμk⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ i j : V, ∀ᶠ k in atTop, μ_min ≤ μ k →
      (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
          mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ≤ δ :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hae_pair i j
  filter_upwards [hae_all] with ω hω
  have hev : ∀ᶠ k in atTop, μ_min ≤ μ k → ∀ i j : V,
      (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
          mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ≤ δ := by
    have hev1 : ∀ᶠ k in atTop, ∀ i j : V, μ_min ≤ μ k →
        (profileGraph (G k) ε (mixedDeffuantTrajectory ε μ x₀ sel k ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel k ω i -
            mixedDeffuantTrajectory ε μ x₀ sel k ω j‖ ≤ δ :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hω i j
    exact hev1.mono fun k hk hμk i j hadj ↦ hk i j hμk hadj
  obtain ⟨n, hμn, hn⟩ := (hfreq_μ.and_eventually hev).exists
  exact profileHittingTime_lt_top_iff.mpr ⟨n, hn hμn⟩

/-- Almost-sure finiteness of `profileHittingTime` under `0 < Filter.limsup μ Filter.atTop`. -/
theorem ae_profileHittingTime_lt_top_of_limsup_pos {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hlimsup : 0 < limsup μ atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, profileHittingTime G ε μ x₀ sel δ ω < ⊤ := by
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop μ :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ (hμ t).1)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop μ := hbdd_below.isCobounded_flip
  have hfreq : ∃ᶠ t in atTop, limsup μ atTop / 2 ≤ μ t :=
    (frequently_lt_of_lt_limsup hcobdd (half_lt_self hlimsup)).mono fun _ h ↦ h.le
  exact ae_profileHittingTime_lt_top_of_frequently_le hproc ε hμ
    ⟨limsup μ atTop / 2, half_pos hlimsup, hfreq⟩ hδ

/-- When `0 < Filter.liminf μ Filter.atTop` and `∀ t, μ t ∈ [0, 1 / 2]`, for every `δ > 0` the
profile hitting time `profileHittingTime G ε μ x₀ sel δ` is almost surely finite. -/
theorem ae_profileHittingTime_lt_top {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hliminf : 0 < liminf μ atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, profileHittingTime G ε μ x₀ sel δ ω < ⊤ := by
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop μ :=
    ⟨1 / 2, eventually_map.mpr (Eventually.of_forall fun t ↦ (hμ t).2)⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop μ :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ (hμ t).1)⟩
  exact ae_profileHittingTime_lt_top_of_limsup_pos hproc ε hμ
    (hliminf.trans_le (liminf_le_limsup hbdd_above hbdd_below)) hδ

end FiniteHittingTime

section FiniteHittingTimeEuclidean

/-- Specialization of `ae_profileHittingTime_lt_top` to Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem ae_profileHittingTime_lt_top_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Finite V] {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hliminf : 0 < liminf μ atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, profileHittingTime G ε μ x₀ sel δ ω < ⊤ :=
  ae_profileHittingTime_lt_top hproc ε hμ hliminf hδ

end FiniteHittingTimeEuclidean

/-! ### 4. Uniform eventual profile bounds and asymptotic stability -/

section AsymptoticStability

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [Finite V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `0 < ⨅ t, μ t` and `∀ t, μ t ∈ [0, 1 / 2]`, for every `δ > 0` almost surely there exists a
finite time `t` after which every profile edge at every time `s ≥ t` has length at most `δ`. -/
theorem ae_eventually_profileGraph_norm_sub_le {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ t : ℕ, ∀ s ≥ t, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
  let _ : Countable V := Finite.to_countable
  have hbdd : BddBelow (Set.range μ) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hμ t).1⟩
  have hinf_le : ∀ s : ℕ, (⨅ t, μ t) ≤ μ s := fun s ↦ ciInf_le hbdd s
  have hae_pair : ∀ i j : V,
      ∀ᵐ ω ∂P, ∀ᶠ s in atTop,
        (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
          ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
            mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ := by
    intro i j
    by_cases hne : i = j
    · subst hne
      exact ae_of_all P fun ω ↦ Eventually.of_forall fun s hadj ↦
        False.elim ((profileGraph (G s) ε _).loopless.irrefl i hadj)
    · filter_upwards [ae_not_frequently_profileGraph_norm_sub_gt hproc ε hμ hne hinf hδ]
        with ω hnot
      rw [Filter.not_frequently] at hnot
      exact hnot.mono fun s hs hadj ↦ not_lt.mp fun hgt ↦ hs ⟨hadj, hgt, hinf_le s⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ i j : V, ∀ᶠ s in atTop,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hae_pair i j
  filter_upwards [hae_all] with ω hω
  have hev : ∀ᶠ s in atTop, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hω i j
  exact eventually_atTop.mp hev

/-- Asymptotic stability of mixed Deffuant dynamics: when `0 < ⨅ t, μ t` and
`∀ t, μ t ∈ [0, 1 / 2]`, almost surely every agent's opinion trajectory converges as `t → ∞`. -/
theorem ae_exists_tendsto_mixedDeffuantTrajectory {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t) :
    ∀ᵐ ω ∂P, ∃ x_lim : V → E, ∀ i : V,
      Tendsto (fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω i) atTop (𝓝 (x_lim i)) := by
  have hae_edges : ∀ᵐ ω ∂P, ∀ s : ℕ, ∀ e, (sel s ω).edge = Option.some e → e ∈ (G s).edgeSet :=
    ae_all_iff.mpr fun s ↦ hproc.ae_edge_mem_edgeSet s
  have hae_prof : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ t : ℕ, ∀ s ≥ t, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ ((m : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun m ↦
      ae_eventually_profileGraph_norm_sub_le hproc ε hμ hinf (by positivity)
  filter_upwards [hae_edges, hae_prof] with ω hedges hprof
  let x : ℕ → V → E := fun s ↦ mixedDeffuantTrajectory ε μ x₀ sel s ω
  have hstep_ex : ∀ s : ℕ, ∃ L : ℝ,
      IsPairwiseSegmentStep (x s) (x (s + 1)) L ∧
        (L = 0 ∨ ∃ i j : V, (profileGraph (G s) ε (x s)).Adj i j ∧ L = ‖x s i - x s j‖) := by
    intro s
    have hsucc : x (s + 1) = mixedDeffuantStep ε (μ s) (x s) (sel s ω).edge :=
      mixedDeffuantTrajectory_succ ε μ x₀ sel s ω
    cases hedge : (sel s ω).edge with
    | none =>
      refine ⟨0, ?_, Or.inl rfl⟩
      rw [hsucc, hedge, mixedDeffuantStep_none]
      exact isPairwiseSegmentStep_self_zero (x s)
    | some e =>
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hne : i = j
        · subst hne
          refine ⟨0, ?_, Or.inl rfl⟩
          rw [hsucc, hedge, mixedDeffuantStep_some_diag]
          exact isPairwiseSegmentStep_self_zero (x s)
        · by_cases hle : ‖x s i - x s j‖ ≤ ε
          · have hmem : s(i, j) ∈ (G s).edgeSet := hedges s s(i, j) hedge
            have hadj : (profileGraph (G s) ε (x s)).Adj i j :=
              profileGraph_adj.mpr ⟨(G s).mem_edgeSet.mp hmem, hle⟩
            refine ⟨‖x s i - x s j‖, isPairwiseSegmentStep_iff.mpr (Or.inr ?_),
              Or.inr ⟨i, j, hadj, rfl⟩⟩
            refine ⟨i, j, μ s, ⟨(hμ s).1, (hμ s).2.trans (by norm_num)⟩, hne, rfl, ?_, ?_, ?_⟩
            · rw [hsucc, hedge, mixedDeffuantStep_some_left_of_le (μ s) hne hle]
              simp only [sub_smul, one_smul, smul_sub]
              abel
            · rw [hsucc, hedge, mixedDeffuantStep_some_right_of_le (μ s) hne hle]
              simp only [sub_smul, one_smul, smul_sub]
              abel
            · intro k hki hkj
              rw [hsucc, hedge, mixedDeffuantStep_some_other ε (μ s) (x s) hki hkj]
          · push Not at hle
            refine ⟨0, ?_, Or.inl rfl⟩
            rw [hsucc, hedge, mixedDeffuantStep_some_of_gt (μ s) hle]
            exact isPairwiseSegmentStep_self_zero (x s)
  choose stepLen hstep hbound using hstep_ex
  have htend : ∀ δ > 0, ∃ t : ℕ, ∀ s ≥ t, stepLen s ≤ δ := by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨t, ht⟩ := hprof m
    refine ⟨t, fun s hs ↦ ?_⟩
    rcases hbound s with h0 | ⟨i, j, hadj, hlen⟩
    · rw [h0]; exact hδ.le
    · rw [hlen]
      exact (ht s hs i j hadj).trans (by simpa only [one_div] using hm.le)
  exact exists_tendsto_of_isPairwiseSegmentStep hstep htend

/-- Under `0 < ⨅ t, μ t` and `∀ t, μ t ∈ [0, 1 / 2]`, for every `δ > 0` almost surely there exists
`t : ℕ` such that `‖x_i(t) - x_j(t)‖ ≤ δ` for every `s ≥ t` and every profile edge `(i, j)` at
time `s`. -/
theorem ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ t : ℕ, ∀ s ≥ t, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel t ω i -
          mixedDeffuantTrajectory ε μ x₀ sel t ω j‖ ≤ δ := by
  filter_upwards [
    ae_eventually_profileGraph_norm_sub_le hproc ε hμ hinf (by positivity : 0 < δ / 3),
    ae_exists_tendsto_mixedDeffuantTrajectory hproc ε hμ hinf] with ω ⟨t₁, ht₁⟩ ⟨x_lim, hx_lim⟩
  let x : ℕ → V → E := fun s ↦ mixedDeffuantTrajectory ε μ x₀ sel s ω
  have hev_close : ∀ᶠ s in atTop, ∀ k : V, ‖x s k - x_lim k‖ < δ / 6 :=
    eventually_all.mpr fun k ↦ by
      simpa only [dist_eq_norm] using
        (hx_lim k).eventually (Metric.ball_mem_nhds (x_lim k) (by positivity))
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp hev_close
  refine ⟨max t₁ t₂, fun s hs i j hadj ↦ ?_⟩
  let t := max t₁ t₂
  have hs1 : t₁ ≤ s := (le_max_left t₁ t₂).trans hs
  have ht2 : t₂ ≤ t := le_max_right t₁ t₂
  have hs2 : t₂ ≤ s := ht2.trans hs
  have h_ij : ‖x s i - x s j‖ ≤ δ / 3 := ht₁ s hs1 i j hadj
  have h_ti : ‖x t i - x s i‖ ≤ δ / 3 := by
    calc
      ‖x t i - x s i‖ = ‖(x t i - x_lim i) - (x s i - x_lim i)‖ := by abel_nf
      _ ≤ ‖x t i - x_lim i‖ + ‖x s i - x_lim i‖ := norm_sub_le _ _
      _ ≤ δ / 6 + δ / 6 := add_le_add (ht₂ t ht2 i).le (ht₂ s hs2 i).le
      _ = δ / 3 := by ring
  have h_sj : ‖x s j - x t j‖ ≤ δ / 3 := by
    calc
      ‖x s j - x t j‖ = ‖(x s j - x_lim j) - (x t j - x_lim j)‖ := by abel_nf
      _ ≤ ‖x s j - x_lim j‖ + ‖x t j - x_lim j‖ := norm_sub_le _ _
      _ ≤ δ / 6 + δ / 6 := add_le_add (ht₂ s hs2 j).le (ht₂ t ht2 j).le
      _ = δ / 3 := by ring
  calc
    ‖x t i - x t j‖ = ‖(x t i - x s i) + (x s i - x s j) + (x s j - x t j)‖ := by abel_nf
    _ ≤ ‖(x t i - x s i) + (x s i - x s j)‖ + ‖x s j - x t j‖ := norm_add_le _ _
    _ ≤ ‖x t i - x s i‖ + ‖x s i - x s j‖ + ‖x s j - x t j‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add h_ti h_ij) h_sj
    _ = δ := by ring

end AsymptoticStability

section AsymptoticStabilityEuclidean

/-- Specialization of `ae_eventually_profileGraph_norm_sub_le` to Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem ae_eventually_profileGraph_norm_sub_le_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Finite V] {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ t : ℕ, ∀ s ≥ t, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel s ω i -
          mixedDeffuantTrajectory ε μ x₀ sel s ω j‖ ≤ δ :=
  ae_eventually_profileGraph_norm_sub_le hproc ε hμ hinf hδ

/-- Specialization of `ae_exists_tendsto_mixedDeffuantTrajectory` to Euclidean space
`EuclideanSpace ℝ (Fin d)`. -/
theorem ae_exists_tendsto_mixedDeffuantTrajectory_euclidean {Ω : Type*} {V : Type} {d : ℕ}
    [MeasurableSpace Ω] [Finite V] {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t) :
    ∀ᵐ ω ∂P, ∃ x_lim : V → EuclideanSpace ℝ (Fin d), ∀ i : V,
      Tendsto (fun t ↦ mixedDeffuantTrajectory ε μ x₀ sel t ω i) atTop (𝓝 (x_lim i)) :=
  ae_exists_tendsto_mixedDeffuantTrajectory hproc ε hμ hinf

/-- Specialization of `ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le` to Euclidean
space `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le_euclidean
    {Ω : Type*} {V : Type} {d : ℕ} [MeasurableSpace Ω] [Finite V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → EuclideanSpace ℝ (Fin d)}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel) (ε : ℝ)
    {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hinf : 0 < ⨅ t, μ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ t : ℕ, ∀ s ≥ t, ∀ i j : V,
      (profileGraph (G s) ε (mixedDeffuantTrajectory ε μ x₀ sel s ω)).Adj i j →
        ‖mixedDeffuantTrajectory ε μ x₀ sel t ω i -
          mixedDeffuantTrajectory ε μ x₀ sel t ω j‖ ≤ δ :=
  ae_exists_time_forall_ge_profileGraph_norm_sub_at_time_le hproc ε hμ hinf hδ

end AsymptoticStabilityEuclidean

end Papers.arxiv_2112_02956
