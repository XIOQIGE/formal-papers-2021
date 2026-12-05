module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachSaks
public import Papers.arxiv_2102_00857.BanachSaksSets
public import Papers.arxiv_2102_00857.PropertyK

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Quantifying Property `(μ^s)` and the Banach–Saks Property

Formalizes Section 5 of Chen, Kania, and Ruan:
1. Definition 1.2 (`HasPropertyMuS`), Definition 5.1 (`muSQuant`), tail-shift invariance
   `cAlpha_tail_shift` (`main.tex:569`), and Mackey characterization
   `hasPropertyMuS_iff_tendsto_mackey`.
2. Theorem 5.2 (`hasPropertyMuS_iff_muSQuant_eq_zero`, `main.tex:577-594`).
3. Definition 5.3 (`bsQuant`) and characterizations of the Banach–Saks property (`main.tex:600`):
   `bsQuant_eq_zero_iff_isBanachSaksSet` and `bsQuant_eq_zero_iff_hasBanachSaksProperty`.
4. Theorem 5.4 (`K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual`,
   `1/3 K₁(X) ≤ μ^s(X) ≤ bs(X*)`, `main.tex:603-621`).
5. Theorem 5.5 (`muSQuant_le_bsQuant_strongDual_and_le_four_mul_of_reflexive`,
   `μ^s(X) ≤ bs(X*) ≤ 4 μ^s(X)`, `main.tex:626-640`).

## Source correspondence
- `main.tex:141, 569` (Definition 1.2): `cAlpha_tail_shift`, `hasPropertyMuS_iff_tendsto_mackey`.
- `main.tex:571-594` (Definition 5.1 & Theorem 5.2): `hasPropertyMuS_iff_muSQuant_eq_zero`.
- `main.tex:595-600` (Definition 5.3): `bsQuant_eq_zero_iff_isBanachSaksSet`,
  `bsQuant_eq_zero_iff_hasBanachSaksProperty`.
- `main.tex:603-621` (Theorem 5.4): `K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual`.
- `main.tex:626-640` (Theorem 5.5): `muSQuant_le_bsQuant_strongDual_and_le_four_mul_of_reflexive`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section CAlphaAndTheorem52

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_cesaroMean_shift_sub_le_dual {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (N n : ℕ) :
    ‖cesaroMean 𝕜 f (n + N) - cesaroMean 𝕜 (fun i ↦ f (i + N)) n‖ ≤
      (2 * N * M) / ((n : ℝ) + N + 1) := by
  have hsplit : ∑ i ∈ Finset.range (n + N + 1), f i =
      (∑ i ∈ Finset.range N, f i) + ∑ i ∈ Finset.range (n + 1), f (i + N) := by
    rw [show n + N + 1 = N + (n + 1) by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
  let a : ℝ := ((n : ℝ) + N + 1)⁻¹
  let b : ℝ := ((n : ℝ) + 1)⁻¹
  let S₁ : StrongDual 𝕜 X := ∑ i ∈ Finset.range N, f i
  let S₂ : StrongDual 𝕜 X := ∑ i ∈ Finset.range (n + 1), f (i + N)
  have heq : cesaroMean 𝕜 f (n + N) - cesaroMean 𝕜 (fun i ↦ f (i + N)) n =
      (a : 𝕜) • S₁ + ((a - b : ℝ) : 𝕜) • S₂ := by
    simp only [cesaroMean_apply, hsplit, smul_add, a, b, S₁, S₂, Nat.cast_add, map_sub]
    rw [sub_smul]
    abel
  have hS₁ : ‖S₁‖ ≤ (N : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.range N, ‖f i‖ ≤ ∑ _i ∈ Finset.range N, M :=
        Finset.sum_le_sum fun i _ ↦ hf i
      _ = (N : ℝ) * M := by simp
  have hS₂ : ‖S₂‖ ≤ ((n : ℝ) + 1) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.range (n + 1), ‖f (i + N)‖ ≤ ∑ _i ∈ Finset.range (n + 1), M :=
        Finset.sum_le_sum fun i _ ↦ hf (i + N)
      _ = ((n : ℝ) + 1) * M := by simp [Nat.cast_add, Nat.cast_one]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnN1 : (0 : ℝ) < (n : ℝ) + N + 1 := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hba : |a - b| = (N : ℝ) / (((n : ℝ) + N + 1) * ((n : ℝ) + 1)) := by
    have hdiff : b - a = (N : ℝ) / (((n : ℝ) + N + 1) * ((n : ℝ) + 1)) := by
      simp only [a, b]
      field_simp [hn1.ne', hnN1.ne']
      ring
    rw [abs_sub_comm, abs_of_nonneg (hdiff ▸ by positivity), hdiff]
  calc
    ‖cesaroMean 𝕜 f (n + N) - cesaroMean 𝕜 (fun i ↦ f (i + N)) n‖
      = ‖(a : 𝕜) • S₁ + ((a - b : ℝ) : 𝕜) • S₂‖ := by rw [heq]
    _ ≤ ‖(a : 𝕜) • S₁‖ + ‖((a - b : ℝ) : 𝕜) • S₂‖ := norm_add_le _ _
    _ = a * ‖S₁‖ + |a - b| * ‖S₂‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha0, norm_smul, RCLike.norm_ofReal]
    _ ≤ a * ((N : ℝ) * M) +
          ((N : ℝ) / (((n : ℝ) + N + 1) * ((n : ℝ) + 1))) * (((n : ℝ) + 1) * M) := by
      rw [hba]
      exact add_le_add (mul_le_mul_of_nonneg_left hS₁ ha0)
        (mul_le_mul_of_nonneg_left hS₂ (by positivity))
    _ = (2 * N * M) / ((n : ℝ) + N + 1) := by
      simp only [a]
      field_simp [hn1.ne', hnN1.ne']
      ring

private lemma limsup_le_of_sub_tendsto_zero {a b : ℕ → ℝ} {Ma Mb : ℝ}
    (ha0 : ∀ n, 0 ≤ a n)
    (ha_bd : ∀ n, a n ≤ Ma) (hb_bd : ∀ n, b n ≤ Mb)
    (hdiff : Tendsto (fun n ↦ |a n - b n|) atTop (𝓝 0)) :
    Filter.limsup a atTop ≤ Filter.limsup b atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hba_le : Filter.limsup a atTop ≤ Filter.limsup b atTop + ε := by
    have h1 : ∀ᶠ n in atTop, |a n - b n| < ε := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff ε hε
      filter_upwards [eventually_ge_atTop N] with n hn
      simpa [Real.dist_eq, abs_abs] using hN n hn
    have hbdd_a : IsBoundedUnder (· ≤ ·) atTop a :=
      ⟨Ma, eventually_atTop.mpr ⟨0, fun n _ ↦ ha_bd n⟩⟩
    have hbdd_b : IsBoundedUnder (· ≤ ·) atTop b :=
      ⟨Mb, eventually_atTop.mpr ⟨0, fun n _ ↦ hb_bd n⟩⟩
    have hlim_b_le : Filter.limsup a atTop - ε ≤ Filter.limsup b atTop := by
      rw [Filter.limsup_eq (u := b)]
      refine le_csInf ⟨Mb, Eventually.of_forall hb_bd⟩ fun c hc ↦ ?_
      have hc' : ∀ᶠ n in atTop, a n ≤ c + ε := by
        filter_upwards [hc, h1] with n hbn hdn
        change b n ≤ c at hbn
        linarith [(abs_le.mp hdn.le).2]
      have hle_a : Filter.limsup a atTop ≤ c + ε :=
        Filter.limsup_le_of_le
          (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall ha0))
          hc'
      linarith
    linarith
  linarith

/-- Tail-shift invariance of `cα`: for any bounded sequence `(f_n)` in `X*` and `N : ℕ`,
`cα((f_{n+N})) = cα((f_n))`. -/
theorem cAlpha_tail_shift {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (N : ℕ) :
    cAlpha 𝕜 (fun n ↦ f (n + N)) = cAlpha 𝕜 f := by
  let u : ℕ → StrongDual 𝕜 X := fun n ↦ cesaroMean 𝕜 f (n + N)
  let v : ℕ → StrongDual 𝕜 X := cesaroMean 𝕜 (fun i ↦ f (i + N))
  have hu_bd (n : ℕ) : ‖u n‖ ≤ M := norm_cesaroMean_le f hf (n + N)
  have hv_bd (n : ℕ) : ‖v n‖ ≤ M := norm_cesaroMean_le (fun i ↦ f (i + N)) (fun i ↦ hf _) n
  have hdiff_tendsto : Tendsto (fun n ↦ ‖u n - v n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (norm_cesaroMean_shift_sub_le_dual hf N)
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + N + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (2 * (N : ℝ) * M))).div_atTop ht
  have huv_alpha : alpha 𝕜 v = alpha 𝕜 u := by
    have hlim (K : Set X) (hK : K ∈ WeaklyCompactUnitBallFamily 𝕜 X) :
        Filter.limsup (fun n ↦ supEvalOn 𝕜 (v n) K) atTop =
          Filter.limsup (fun n ↦ supEvalOn 𝕜 (u n) K) atTop := by
      have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
      have habs : ∀ n, |supEvalOn 𝕜 (u n) K - supEvalOn 𝕜 (v n) K| ≤ ‖u n - v n‖ := fun n ↦ by
        rw [abs_sub_le_iff]
        constructor
        · rw [sub_le_iff_le_add,
            supEvalOn_le_iff _ hK'.1 (add_nonneg (norm_nonneg _) (supEvalOn_nonneg _ _))]
          intro x hx
          calc
            ‖u n x‖ = ‖(u n - v n) x + v n x‖ := by simp
            _ ≤ ‖(u n - v n) x‖ + ‖v n x‖ := norm_add_le _ _
            _ ≤ ‖u n - v n‖ * ‖x‖ + supEvalOn 𝕜 (v n) K :=
              add_le_add ((u n - v n).le_opNorm x) (norm_apply_le_supEvalOn _ hK'.1 hx)
            _ ≤ ‖u n - v n‖ + supEvalOn 𝕜 (v n) K := by
              gcongr
              exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hK'.1 hx))
        · rw [sub_le_iff_le_add,
            supEvalOn_le_iff _ hK'.1 (add_nonneg (norm_nonneg _) (supEvalOn_nonneg _ _))]
          intro x hx
          calc
            ‖v n x‖ = ‖(v n - u n) x + u n x‖ := by simp
            _ ≤ ‖(v n - u n) x‖ + ‖u n x‖ := norm_add_le _ _
            _ ≤ ‖v n - u n‖ * ‖x‖ + supEvalOn 𝕜 (u n) K :=
              add_le_add ((v n - u n).le_opNorm x) (norm_apply_le_supEvalOn _ hK'.1 hx)
            _ ≤ ‖u n - v n‖ + supEvalOn 𝕜 (u n) K := by
              rw [norm_sub_rev]
              gcongr
              exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hK'.1 hx))
      have hdiff_K : Tendsto (fun n ↦ |supEvalOn 𝕜 (u n) K - supEvalOn 𝕜 (v n) K|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) habs hdiff_tendsto
      have hdiff_K' : Tendsto (fun n ↦ |supEvalOn 𝕜 (v n) K - supEvalOn 𝕜 (u n) K|) atTop (𝓝 0) :=
        by simpa only [abs_sub_comm] using hdiff_K
      have h_uv : Filter.limsup (fun n ↦ supEvalOn 𝕜 (u n) K) atTop ≤
          Filter.limsup (fun n ↦ supEvalOn 𝕜 (v n) K) atTop :=
        limsup_le_of_sub_tendsto_zero (fun _ ↦ supEvalOn_nonneg _ _)
          (fun n ↦ (supEvalOn_le_norm _ hK'.1).trans (hu_bd n))
          (fun n ↦ (supEvalOn_le_norm _ hK'.1).trans (hv_bd n)) hdiff_K
      have h_vu : Filter.limsup (fun n ↦ supEvalOn 𝕜 (v n) K) atTop ≤
          Filter.limsup (fun n ↦ supEvalOn 𝕜 (u n) K) atTop :=
        limsup_le_of_sub_tendsto_zero (fun _ ↦ supEvalOn_nonneg _ _)
          (fun n ↦ (supEvalOn_le_norm _ hK'.1).trans (hv_bd n))
          (fun n ↦ (supEvalOn_le_norm _ hK'.1).trans (hu_bd n)) hdiff_K'
      exact le_antisymm h_vu h_uv
    refine le_antisymm ?_ ?_
    · refine alpha_le_of_forall fun K hK ↦ ?_
      rw [hlim K hK, alpha_def]
      exact le_csSup ⟨M, fun _ ⟨K', hK'', hr⟩ ↦ hr ▸ Filter.limsup_le_of_le
        (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
        (Eventually.of_forall fun n ↦ (supEvalOn_le_norm (u n)
          ((mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK'').1).trans (hu_bd n))⟩
        ⟨K, hK, rfl⟩
    · refine alpha_le_of_forall fun K hK ↦ ?_
      rw [← hlim K hK, alpha_def]
      exact le_csSup ⟨M, fun _ ⟨K', hK'', hr⟩ ↦ hr ▸ Filter.limsup_le_of_le
        (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
        (Eventually.of_forall fun n ↦ (supEvalOn_le_norm (v n)
          ((mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK'').1).trans (hv_bd n))⟩
        ⟨K, hK, rfl⟩
  rw [cAlpha_def, cAlpha_def]
  change alpha 𝕜 v = alpha 𝕜 (cesaroMean 𝕜 f)
  rw [huv_alpha]
  exact alpha_tail_shift (cesaroMean 𝕜 f) N

/-- Mackey-topology formulation of property `(μ^s)`. -/
theorem hasPropertyMuS_iff_tendsto_mackey [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] :
    HasPropertyMuS 𝕜 X ↔
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
          ∀ h : ℕ → StrongDual 𝕜 X, Subseq g h →
            Tendsto (fun n ↦ toMackeySpace (topDualPairing 𝕜 X) (cesaroMean 𝕜 h n))
              atTop (𝓝 0) := by
  rw [hasPropertyMuS_iff]
  constructor
  · intro hμ f hfw
    obtain ⟨g, hfg, hg⟩ := hμ f hfw
    refine ⟨g, hfg, fun h hgh ↦ ?_⟩
    obtain ⟨_, _, hh_bd⟩ := bounded_of_isWeakStarNull ((hfw.subseq hfg).subseq hgh)
    have hc0 : alpha 𝕜 (cesaroMean 𝕜 h) = 0 := by rw [← cAlpha_def]; exact hg h hgh
    exact (alpha_eq_zero_iff_tendsto_mackey (norm_cesaroMean_le h hh_bd)).mp hc0
  · intro hμ f hfw
    obtain ⟨g, hfg, hg⟩ := hμ f hfw
    refine ⟨g, hfg, fun h hgh ↦ ?_⟩
    obtain ⟨_, _, hh_bd⟩ := bounded_of_isWeakStarNull ((hfw.subseq hfg).subseq hgh)
    rw [cAlpha_def]
    exact (alpha_eq_zero_iff_tendsto_mackey (norm_cesaroMean_le h hh_bd)).mpr (hg h hgh)

/-- A Banach space `X` has property `(μ^s)` if and only if `μ^s(X) = 0`. -/
theorem hasPropertyMuS_iff_muSQuant_eq_zero [CompleteSpace X] :
    HasPropertyMuS 𝕜 X ↔ muSQuant 𝕜 X = 0 := by
  constructor
  · intro hμ
    rw [hasPropertyMuS_iff] at hμ
    refine le_antisymm ?_ muSQuant_nonneg
    refine muSQuant_le_of_forall fun f _ hfw ↦ ?_
    obtain ⟨g, hfg, hg⟩ := hμ f hfw
    exact ⟨g, hfg, fun h hgh ↦ (hg h hgh).le⟩
  · intro hμ
    rw [hasPropertyMuS_iff]
    intro f hfw
    obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let f₀ : ℕ → StrongDual 𝕜 X := fun n ↦ ((R⁻¹ : ℝ) : 𝕜) • f n
    have hf₀_bd (n : ℕ) : ‖f₀ n‖ ≤ 1 := by
      dsimp [f₀]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((hf_bd n).trans (le_max_left M 1))
        (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
    have hf₀_w : IsWeakStarNull 𝕜 f₀ := hfw.smul ((R⁻¹ : ℝ) : 𝕜)
    have hstep : ∀ (u : ℕ → StrongDual 𝕜 X) (hu_bd : ∀ n, ‖u n‖ ≤ 1)
        (hu_w : IsWeakStarNull 𝕜 u) (k : ℕ),
        ∃ v : ℕ → StrongDual 𝕜 X, Subseq u v ∧
          ∀ h : ℕ → StrongDual 𝕜 X, Subseq v h → cAlpha 𝕜 h < 1 / ((k : ℝ) + 1) := by
      intro u hu_bd hu_w k
      have hbdd_outer : BddAbove { r : ℝ | ∃ f' : ℕ → StrongDual 𝕜 X, (∀ n, ‖f' n‖ ≤ 1) ∧
          IsWeakStarNull 𝕜 f' ∧ r = sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, Subseq f' v ∧
            s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } } } := by
        refine ⟨1, ?_⟩
        rintro _ ⟨f', hf', _, rfl⟩
        have hbd1 : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, Subseq f' v ∧
            s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } } :=
          ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _⟩
        refine (csInf_le hbd1 ⟨f', Subseq.refl f', rfl⟩).trans ?_
        exact csSup_le ⟨_, f', Subseq.refl f', rfl⟩ fun _ ⟨h, hfh, ht⟩ ↦
          ht ▸ cAlpha_le fun n ↦ hfh.norm_le hf' n
      have hbd_in : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, Subseq u v ∧
          s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } } :=
        ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _⟩
      have hinf_le : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, Subseq u v ∧
          s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } } ≤
          muSQuant 𝕜 X := by
        rw [muSQuant_def]
        exact le_csSup hbdd_outer ⟨u, hu_bd, hu_w, rfl⟩
      have hlt : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, Subseq u v ∧
          s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } } <
          1 / ((k : ℝ) + 1) := by
        rw [hμ] at hinf_le
        exact hinf_le.trans_lt (by positivity)
      obtain ⟨_, ⟨v, huv, rfl⟩, hv_lt⟩ :=
        (csInf_lt_iff hbd_in ⟨_, u, Subseq.refl u, rfl⟩).mp hlt
      refine ⟨v, huv, fun h hvh ↦ ?_⟩
      have hbdd_sup : BddAbove { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq v h ∧ t = cAlpha 𝕜 h } :=
        ⟨1, fun _ ⟨h', hvh', ht⟩ ↦
          ht ▸ cAlpha_le fun n ↦ (huv.trans hvh').norm_le hu_bd n⟩
      exact (le_csSup hbdd_sup ⟨h, hvh, rfl⟩).trans_lt hv_lt
    let SsState := Σ' (u : ℕ → StrongDual 𝕜 X), (∀ n, ‖u n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 u
    let stepFn (k : ℕ) (st : SsState) : SsState :=
      let h := hstep st.1 st.2.1 st.2.2 k
      let v := Classical.choose h
      ⟨v, (Classical.choose_spec h).1.norm_le st.2.1,
        st.2.2.subseq (Classical.choose_spec h).1⟩
    let chain : ℕ → SsState := Nat.rec ⟨f₀, hf₀_bd, hf₀_w⟩ stepFn
    have hchain_sub (k : ℕ) : Subseq (chain k).1 (chain (k + 1)).1 :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).1
    have hchain_lt (k : ℕ) : ∀ h : ℕ → StrongDual 𝕜 X, Subseq (chain (k + 1)).1 h →
        cAlpha 𝕜 h < 1 / ((k : ℝ) + 1) :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).2
    obtain ⟨g₀, hfg₀, hg₀_tail⟩ := exists_diag_subseq (fun k ↦ hchain_sub k)
    let g : ℕ → StrongDual 𝕜 X := fun n ↦ ((R : ℝ) : 𝕜) • g₀ n
    have hfg : Subseq f g := by
      rw [subseq_iff] at hfg₀ ⊢
      rcases hfg₀ with ⟨φ, hφ, hg₀_eq⟩
      refine ⟨φ, hφ, funext fun n ↦ ?_⟩
      have h1 : g₀ n = ((R⁻¹ : ℝ) : 𝕜) • f (φ n) := congrFun hg₀_eq n
      simp only [g, Function.comp_apply, h1, smul_smul, ← RCLike.ofReal_mul]
      rw [mul_inv_cancel₀ hR_pos.ne', RCLike.ofReal_one, one_smul]
    refine ⟨g, hfg, fun h hgh ↦ ?_⟩
    rw [subseq_iff] at hgh
    rcases hgh with ⟨ψ, hψ, rfl⟩
    let h₀ : ℕ → StrongDual 𝕜 X := g₀ ∘ ψ
    have hh₀_bd (n : ℕ) : ‖h₀ n‖ ≤ 1 := by
      change ‖g₀ (ψ n)‖ ≤ 1
      exact hfg₀.norm_le hf₀_bd (ψ n)
    have hcα_h₀ : cAlpha 𝕜 h₀ = 0 := by
      refine le_antisymm ?_ (cAlpha_nonneg h₀)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hshift : cAlpha 𝕜 h₀ = cAlpha 𝕜 (fun n ↦ h₀ (n + (k + 1))) :=
        (cAlpha_tail_shift hh₀_bd (k + 1)).symm
      have hsub_tail : Subseq (fun n ↦ g₀ (n + (k + 1))) (fun n ↦ h₀ (n + (k + 1))) := by
        let ρ : ℕ → ℕ := fun n ↦ ψ (n + (k + 1)) - (k + 1)
        have hψ_ge (n : ℕ) : k + 1 ≤ ψ (n + (k + 1)) :=
          (Nat.le_add_left (k + 1) n).trans (hψ.id_le (n + (k + 1)))
        have hρ_strict : StrictMono ρ := strictMono_nat_of_lt_succ fun n ↦ by
          dsimp [ρ]
          have h1 := hψ (by omega : n + (k + 1) < n + 1 + (k + 1))
          have h2 := hψ_ge n
          omega
        rw [subseq_iff]
        refine ⟨ρ, hρ_strict, funext fun n ↦ ?_⟩
        simp only [Function.comp_apply, ρ, h₀]
        rw [Nat.sub_add_cancel (hψ_ge n)]
      have hlt_k : cAlpha 𝕜 (fun n ↦ h₀ (n + (k + 1))) < 1 / ((k : ℝ) + 1) :=
        hchain_lt k _ ((hg₀_tail (k + 1)).trans hsub_tail)
      exact (hshift ▸ hlt_k.le).trans hk.le
    have hsmul_h : (fun n ↦ g (ψ n)) = fun n ↦ ((R : ℝ) : 𝕜) • h₀ n := by
      ext n; rfl
    change cAlpha 𝕜 (fun n ↦ g (ψ n)) = 0
    rw [hsmul_h, cAlpha_smul _ hh₀_bd, hcα_h₀, mul_zero]

end CAlphaAndTheorem52

section BanachSaksCharacterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `bsQuant 𝕜 X = 0` iff the closed unit ball `B_X` is a Banach–Saks set. -/
theorem bsQuant_eq_zero_iff_isBanachSaksSet [CompleteSpace X] :
    bsQuant 𝕜 X = 0 ↔ IsBanachSaksSet 𝕜 (Metric.closedBall (0 : X) 1) := by
  constructor
  · intro hbs
    have hset0 : bsSetQuant 𝕜 (Metric.closedBall (0 : X) 1) = 0 :=
      le_antisymm (bsSetQuant_closedBall_le_bsQuant.trans_eq hbs) bsSetQuant_nonneg
    exact (bsSetQuant_eq_zero_iff_isBanachSaksSet isBounded_closedBall).mp hset0
  · intro hBS
    refine le_antisymm ?_ bsQuant_nonneg
    refine bsQuant_le_of_forall fun x hx ↦ ?_
    have hx_bd : Bornology.IsBounded (Set.range x) :=
      isBounded_closedBall.subset (range_subset_iff.mpr fun n ↦ mem_closedBall_zero_iff.mpr (hx n))
    obtain ⟨y, hxy, hEM⟩ := erdos_magidor (𝕜 := 𝕜) hx_bd
    rcases hEM with hall | hnone
    · refine ⟨y, hxy, fun z hyz ↦ ?_⟩
      obtain ⟨l, hl⟩ := hall z hyz
      have hz_bd : ∃ M', ∀ n, ‖cesaroMean 𝕜 z n‖ ≤ M' :=
        ⟨1, norm_cesaroMean_le z fun n ↦ (hxy.trans hyz).norm_le hx n⟩
      rw [cca_def]
      exact ((ca_eq_zero_iff_cauchySeq hz_bd).mpr hl.cauchySeq).le
    · exfalso
      obtain ⟨z, hyz, l, hl⟩ := hBS.2 y (fun n ↦ mem_closedBall_zero_iff.mpr (hxy.norm_le hx n))
      exact hnone z hyz ⟨l, hl⟩

private lemma cesaroMean_eq_real_avg [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (x : ℕ → X) (n : ℕ) :
    cesaroMean 𝕜 x n = ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), x i := by
  rw [cesaroMean_apply]
  exact (RCLike.real_smul_eq_coe_smul _ _).symm

/-- Characterization of the Banach–Saks property via `bsQuant`:
`bsQuant 𝕜 X = 0` iff `X` has the Banach–Saks property. -/
theorem bsQuant_eq_zero_iff_hasBanachSaksProperty [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] :
    bsQuant 𝕜 X = 0 ↔ NormedSpace.HasBanachSaksProperty X := by
  let : NormedSpace ℝ X :=
    { norm_smul_le r x := le_of_eq (by rw [← algebraMap_smul 𝕜 r x, norm_smul, norm_algebraMap']) }
  rw [bsQuant_eq_zero_iff_isBanachSaksSet, isBanachSaksSet_def,
    NormedSpace.hasBanachSaksProperty_iff]
  have hconv_iff (y : ℕ → X) (l : X) :
      Tendsto (fun n ↦ cesaroMean 𝕜 y n) atTop (𝓝 l) ↔
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i) atTop (𝓝 l) := by
    simp_rw [cesaroMean_eq_real_avg]
    constructor
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simpa [Nat.cast_add, Nat.cast_one] using hN m (by omega)
    · intro h
      rw [Metric.tendsto_atTop] at h ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using hN (n + 1) (by omega)
  constructor
  · rintro ⟨_, hBS⟩ x hx_bd
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hx_bd
    let R : ℝ := max M₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    let u : ℕ → X := fun n ↦ R⁻¹ • x n
    have hu_ball (n : ℕ) : u n ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((hM₀ _ (mem_range_self n)).trans (le_max_left _ _))
        (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
    obtain ⟨y, hy_sub, l, hl⟩ := hBS u hu_ball
    rw [subseq_iff] at hy_sub
    rcases hy_sub with ⟨φ, hφ, hy_eq⟩
    refine ⟨φ, R • l, hφ, ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ R • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i))
        atTop (𝓝 (R • l)) :=
      ((hconv_iff y l).mp hl).const_smul R
    refine hlim.congr fun n ↦ ?_
    simp only [hy_eq, Function.comp_apply, u, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [mul_left_comm, mul_inv_cancel₀ hR_pos.ne', mul_one]
  · intro hBS
    refine ⟨isBounded_closedBall, fun x hx ↦ ?_⟩
    have hx_bd : Bornology.IsBounded (Set.range x) :=
      isBounded_closedBall.subset (range_subset_iff.mpr hx)
    obtain ⟨φ, l, hφ, hl⟩ := hBS x hx_bd
    exact ⟨x ∘ φ, Subseq.of_strictMono x hφ, l, (hconv_iff (x ∘ φ) l).mpr hl⟩

end BanachSaksCharacterizations

section MuSQuantInequalities

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For any normed space `X`, `(1 / 3 : ℝ) * K₁(X) ≤ μ^s(X) ≤ bs(X*)`. -/
theorem K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual :
    (1 / 3 : ℝ) * K1 𝕜 X ≤ muSQuant 𝕜 X ∧ muSQuant 𝕜 X ≤ bsQuant 𝕜 (StrongDual 𝕜 X) := by
  constructor
  · rcases (K1_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact muSQuant_nonneg
    suffices h : ∀ c : ℝ, 0 < c → c < K1 𝕜 X → c / 3 ≤ muSQuant 𝕜 X by
      by_contra hlt
      push Not at hlt
      let c : ℝ := (3 * muSQuant 𝕜 X + K1 𝕜 X) / 2
      have h1 := h c (by dsimp [c]; linarith [muSQuant_nonneg (𝕜 := 𝕜) (X := X)])
        (by dsimp [c]; linarith)
      dsimp [c] at h1
      linarith
    intro c _ hc_lt
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f, hf_bd, hfw, hfc⟩ := exists_seq_of_lt_K1 hc_lt
    have hinf_le : sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
        s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } ≤
        muSQuant 𝕜 X := by
      rw [muSQuant_def]
      refine le_csSup ?_ ⟨f, hf_bd, hfw, rfl⟩
      refine ⟨1, ?_⟩
      rintro _ ⟨f', hf', _, rfl⟩
      have hbd : BddBelow { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f' g ∧
          s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } :=
        ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _⟩
      refine (csInf_le hbd ⟨f', Subseq.refl f', rfl⟩).trans ?_
      exact csSup_le ⟨_, f', Subseq.refl f', rfl⟩ fun _ ⟨h, hfh, ht⟩ ↦
        ht ▸ cAlpha_le fun n ↦ hfh.norm_le hf' n
    have hbd_in : BddBelow { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
        s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } :=
      ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _⟩
    obtain ⟨_, ⟨g, hfg, rfl⟩, hg_lt⟩ :=
      (csInf_lt_iff hbd_in ⟨_, f, Subseq.refl f, rfl⟩).mp
        (hinf_le.trans_lt (lt_add_of_pos_right _ hε))
    have hcα_lt : cAlpha 𝕜 g < muSQuant 𝕜 X + ε := by
      have hbd_g : BddAbove { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } :=
        ⟨1, fun _ ⟨h, hgh, ht⟩ ↦ ht ▸ cAlpha_le fun n ↦ (hfg.trans hgh).norm_le hf_bd n⟩
      exact (le_csSup hbd_g ⟨g, Subseq.refl g, rfl⟩).trans_lt hg_lt
    let h : ℕ → StrongDual 𝕜 X := fun n ↦
      if n = 0 then cesaroMean 𝕜 g 1
      else (2 : 𝕜) • cesaroMean 𝕜 g (2 ^ (n + 1) - 1) - cesaroMean 𝕜 g (2 ^ n - 1)
    have hgh : ConvexBlockSubseq 𝕜 g h := cesaroMean_convexBlockSubseq_dyadic g
    have hfh : ConvexBlockSubseq 𝕜 f h := hfg.convexBlockSubseq.trans hgh
    have hc_lt_h : c < alpha 𝕜 h := hfc h hfh
    have hshift : alpha 𝕜 h = alpha 𝕜 (fun n ↦ h (n + 1)) := (alpha_tail_shift h 1).symm
    let p₁ : ℕ → ℕ := fun n ↦ 2 ^ (n + 2) - 1
    let p₂ : ℕ → ℕ := fun n ↦ 2 ^ (n + 1) - 1
    have hp₁_strict : StrictMono p₁ := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp [p₁]
      have h1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (n + 2) < 2 ^ (n + 1 + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hp₂_strict : StrictMono p₂ := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp [p₂]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (n + 1) < 2 ^ (n + 1 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hg_bd (n : ℕ) : ‖g n‖ ≤ 1 := hfg.norm_le hf_bd n
    have hcm_bd (n : ℕ) : ‖cesaroMean 𝕜 g n‖ ≤ 1 := norm_cesaroMean_le g hg_bd n
    have hsub₁ : alpha 𝕜 (fun n ↦ (2 : 𝕜) • cesaroMean 𝕜 g (p₁ n)) ≤ 2 * cAlpha 𝕜 g := by
      rw [alpha_smul _ fun n ↦ hcm_bd (p₁ n), RCLike.norm_two]
      have hs := alpha_subseq_le
        (Subseq.of_strictMono (cesaroMean 𝕜 g) hp₁_strict) hcm_bd
      change alpha 𝕜 (fun n ↦ cesaroMean 𝕜 g (p₁ n)) ≤ alpha 𝕜 (cesaroMean 𝕜 g) at hs
      rw [cAlpha_def]
      linarith
    have hsub₂ : alpha 𝕜 (fun n ↦ -cesaroMean 𝕜 g (p₂ n)) ≤ cAlpha 𝕜 g := by
      have hneg : (fun n ↦ -cesaroMean 𝕜 g (p₂ n)) = fun n ↦ (-1 : 𝕜) • cesaroMean 𝕜 g (p₂ n) := by
        ext n x; simp
      rw [hneg, alpha_smul _ fun n ↦ hcm_bd (p₂ n), norm_neg, norm_one, one_mul,
        cAlpha_def]
      exact alpha_subseq_le (Subseq.of_strictMono (cesaroMean 𝕜 g) hp₂_strict) hcm_bd
    have htail_eq : (fun n ↦ h (n + 1)) =
        fun n ↦ (2 : 𝕜) • cesaroMean 𝕜 g (p₁ n) + -cesaroMean 𝕜 g (p₂ n) := by
      ext n x
      dsimp [h, p₁, p₂]
      simp [sub_eq_add_neg]
    have hbd₁ (n : ℕ) : ‖(2 : 𝕜) • cesaroMean 𝕜 g (p₁ n)‖ ≤ 2 := by
      rw [norm_smul, RCLike.norm_two]
      linarith [hcm_bd (p₁ n)]
    have hbd₂ (n : ℕ) : ‖-cesaroMean 𝕜 g (p₂ n)‖ ≤ 1 := by
      rw [norm_neg]; exact hcm_bd (p₂ n)
    have hα_le : alpha 𝕜 (fun n ↦ h (n + 1)) ≤ 3 * cAlpha 𝕜 g := by
      rw [htail_eq]
      exact (alpha_add_le hbd₁ hbd₂).trans (by linarith)
    rw [hshift] at hc_lt_h
    linarith
  · rcases (muSQuant_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact bsQuant_nonneg
    suffices h : ∀ c : ℝ, 0 < c → c < muSQuant 𝕜 X → c ≤ bsQuant 𝕜 (StrongDual 𝕜 X) by
      by_contra hlt
      push Not at hlt
      let c : ℝ := (bsQuant 𝕜 (StrongDual 𝕜 X) + muSQuant 𝕜 X) / 2
      have h1 := h c (by dsimp [c]; linarith [bsQuant_nonneg (𝕜 := 𝕜) (X := StrongDual 𝕜 X)])
        (by dsimp [c]; linarith)
      dsimp [c] at h1
      linarith
    intro c _ hc_lt
    obtain ⟨f, hf_bd, hfw, hfc⟩ := exists_seq_of_lt_muSQuant hc_lt
    refine le_bsQuant_of_witness hf_bd fun g hfg ↦ ?_
    obtain ⟨h, hgh, hch⟩ := hfc g hfg
    refine ⟨h, hgh, ?_⟩
    have hhw : IsWeakStarNull 𝕜 h := (hfw.subseq hfg).subseq hgh
    have hh_bd (n : ℕ) : ‖h n‖ ≤ 1 := (hfg.trans hgh).norm_le hf_bd n
    have hcm_w : IsWeakStarTendsto 𝕜 (cesaroMean 𝕜 h) 0 := by
      simpa [isWeakStarNull_def] using hhw.cesaroMean
    have hlem := alpha_sub_le_caRhoStar hcm_w (norm_cesaroMean_le h hh_bd)
    simp only [sub_zero] at hlem
    have hca := caRhoStar_le_ca (norm_cesaroMean_le (𝕜 := 𝕜) h hh_bd)
    rw [cAlpha_def] at hch
    rw [cca_def]
    exact hch.le.trans (hlem.trans hca)

private lemma ca_le_two_mul_limsup_norm {E : Type*} [SeminormedAddCommGroup E] {v : ℕ → E}
    {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M) :
    ca v ≤ 2 * Filter.limsup (fun n ↦ ‖v n‖) atTop := by
  suffices h : ∀ c : ℝ, Filter.limsup (fun n ↦ ‖v n‖) atTop < c → ca v ≤ 2 * c by
    by_contra hlt
    push Not at hlt
    let c : ℝ := (ca v / 2 + Filter.limsup (fun n ↦ ‖v n‖) atTop) / 2
    have h1 := h c (by dsimp [c]; linarith)
    dsimp [c] at h1
    linarith
  intro c hc
  have hbdd_b : BddBelow { a : ℝ | ∀ᶠ n in atTop, ‖v n‖ ≤ a } :=
    ⟨0, fun a ha ↦ by obtain ⟨n, hn⟩ := ha.exists; exact (norm_nonneg _).trans hn⟩
  have hne_b : { a : ℝ | ∀ᶠ n in atTop, ‖v n‖ ≤ a }.Nonempty := ⟨M, Eventually.of_forall hv⟩
  rw [Filter.limsup_eq] at hc
  obtain ⟨a, ha, hac⟩ := (csInf_lt_iff hbdd_b hne_b).mp hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine (ca_le_of_forall_ge (c := 2 * a) ⟨N, fun k l hk hl ↦ ?_⟩).trans (by linarith)
  exact (norm_sub_le _ _).trans ((add_le_add (hN k hk) (hN l hl)).trans_eq (two_mul a).symm)

private lemma cca_le_two_mul_cAlpha_of_reflexive
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {u : ℕ → StrongDual 𝕜 X} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) :
    cca 𝕜 u ≤ 2 * cAlpha 𝕜 u := by
  have hK_cpt : IsCompact (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 1
  have hK_mem : Metric.closedBall (0 : X) 1 ∈ WeaklyCompactUnitBallFamily 𝕜 X :=
    (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mpr ⟨Subset.rfl, hK_cpt⟩
  let v : ℕ → StrongDual 𝕜 X := cesaroMean 𝕜 u
  have hv_bd (n : ℕ) : ‖v n‖ ≤ M := norm_cesaroMean_le u hu n
  have hsup_eq (n : ℕ) : supEvalOn 𝕜 (v n) (Metric.closedBall (0 : X) 1) = ‖v n‖ := by
    refine le_antisymm (supEvalOn_le_norm (v n) Subset.rfl) ?_
    refine ContinuousLinearMap.opNorm_le_bound (v n) (supEvalOn_nonneg _ _) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hy_ball : y ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          inv_mul_cancel₀ hx_pos.ne']
      have hy_le : ‖v n y‖ ≤ supEvalOn 𝕜 (v n) (Metric.closedBall (0 : X) 1) :=
        norm_apply_le_supEvalOn (v n) Subset.rfl hy_ball
      have hvy : ‖v n y‖ = ‖x‖⁻¹ * ‖v n x‖ := by
        dsimp [y]
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      rw [hvy] at hy_le
      calc
        ‖v n x‖ = ‖x‖ * (‖x‖⁻¹ * ‖v n x‖) := by field_simp [hx_pos.ne']
        _ ≤ ‖x‖ * supEvalOn 𝕜 (v n) (Metric.closedBall (0 : X) 1) :=
          mul_le_mul_of_nonneg_left hy_le hx_pos.le
        _ = supEvalOn 𝕜 (v n) (Metric.closedBall (0 : X) 1) * ‖x‖ := mul_comm _ _
  have hlim_le : Filter.limsup (fun n ↦ ‖v n‖) atTop ≤ cAlpha 𝕜 u := by
    rw [cAlpha_def, alpha_def]
    simp_rw [← hsup_eq]
    refine le_csSup ⟨M, fun _ ⟨K', hK'', hr⟩ ↦ hr ▸ Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
      (Eventually.of_forall fun n ↦ (supEvalOn_le_norm (v n)
        ((mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK'').1).trans (hv_bd n))⟩
      ⟨Metric.closedBall (0 : X) 1, hK_mem, rfl⟩
  rw [cca_def]
  exact (ca_le_two_mul_limsup_norm hv_bd).trans (mul_le_mul_of_nonneg_left hlim_le (by norm_num))

/-- For any reflexive Banach space `X`, `μ^s(X) ≤ bs(X*) ≤ 4 μ^s(X)`. -/
theorem muSQuant_le_bsQuant_strongDual_and_le_four_mul_of_reflexive
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    muSQuant 𝕜 X ≤ bsQuant 𝕜 (StrongDual 𝕜 X) ∧
      bsQuant 𝕜 (StrongDual 𝕜 X) ≤ 4 * muSQuant 𝕜 X := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  refine ⟨K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual.2, ?_⟩
  rcases (bsQuant_nonneg (𝕜 := 𝕜) (X := StrongDual 𝕜 X)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by norm_num) muSQuant_nonneg
  suffices h : ∀ c : ℝ, 0 < c → c < bsQuant 𝕜 (StrongDual 𝕜 X) → c / 4 ≤ muSQuant 𝕜 X by
    by_contra hlt
    push Not at hlt
    let c : ℝ := (4 * muSQuant 𝕜 X + bsQuant 𝕜 (StrongDual 𝕜 X)) / 2
    have h1 := h c (by dsimp [c]; linarith [muSQuant_nonneg (𝕜 := 𝕜) (X := X)])
      (by dsimp [c]; linarith)
    dsimp [c] at h1
    linarith
  intro c _ hc_lt
  obtain ⟨f, hf_bd, hfc⟩ := exists_seq_of_lt_bsQuant hc_lt
  have hrefl_dual : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  have hball_cpt : IsCompact (toWeakSpace 𝕜 (StrongDual 𝕜 X) ''
      Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 1
  have hball_seq : IsSeqCompact
      (toWeakSpace 𝕜 (StrongDual 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hball_cpt
  obtain ⟨_, ⟨f₀, hf₀_ball, rfl⟩, φ, hφ_strict, hφ_weak⟩ :=
    hball_seq (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hf_bd n)))
  have hf₀_norm : ‖f₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hf₀_ball
  let f' : ℕ → StrongDual 𝕜 X := f ∘ φ
  have hf'_wstar : IsWeakStarTendsto 𝕜 f' f₀ := by
    rw [isWeakStarTendsto_iff_forall_eval]
    intro x
    let Jx : StrongDual 𝕜 (StrongDual 𝕜 X) := NormedSpace.inclusionInDoubleDual 𝕜 X x
    simpa [f', Jx, NormedSpace.dual_def] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_weak) Jx
  let u : ℕ → StrongDual 𝕜 X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (f' n - f₀)
  have hu_bd (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp [u, f']
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    calc
      (2 : ℝ)⁻¹ * ‖f (φ n) - f₀‖ ≤ (2 : ℝ)⁻¹ * (‖f (φ n)‖ + ‖f₀‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by linarith [hf_bd (φ n), hf₀_norm]
      _ = 1 := by norm_num
  have hu_w : IsWeakStarNull 𝕜 u := hf'_wstar.sub_const.smul ((2⁻¹ : ℝ) : 𝕜)
  refine le_muSQuant_of_witness hu_bd hu_w fun g hug ↦ ?_
  let g' : ℕ → StrongDual 𝕜 X := fun n ↦ (2 : 𝕜) • g n + f₀
  have hfg' : Subseq f g' := by
    rw [subseq_iff] at hug ⊢
    rcases hug with ⟨ψ, hψ, rfl⟩
    refine ⟨φ ∘ ψ, hφ_strict.comp hψ, funext fun n ↦ ?_⟩
    simp only [g', Function.comp_apply, u, f']
    rw [smul_smul]
    have h2 : (2 : 𝕜) * ((2⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_ofNat, ← map_mul]
      norm_num
    rw [h2, one_smul, sub_add_cancel]
  obtain ⟨h', hg'h', hh'_cca⟩ := hfc g' hfg'
  rw [subseq_iff] at hg'h'
  rcases hg'h' with ⟨ρ, hρ, hh'_eq⟩
  let h : ℕ → StrongDual 𝕜 X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (h' n - f₀)
  have hgh : Subseq g h := by
    rw [subseq_iff]
    refine ⟨ρ, hρ, funext fun n ↦ ?_⟩
    have h1 : h' n = (2 : 𝕜) • g (ρ n) + f₀ := congrFun hh'_eq n
    simp only [h, h1, Function.comp_apply, add_sub_cancel_right, smul_smul]
    have h2 : ((2⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
      rw [show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, ← RCLike.ofReal_mul]
      norm_num
    rw [h2, one_smul]
  refine ⟨h, hgh, ?_⟩
  have hh'_sub : (fun n ↦ h' n - f₀) = fun n ↦ (2 : 𝕜) • h n := by
    ext n x
    dsimp [h]
    rw [smul_smul]
    have h2 : (2 : 𝕜) * ((2⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, ← RCLike.ofReal_mul]
      norm_num
    rw [h2, one_smul]
  have hh_bd (n : ℕ) : ‖h n‖ ≤ 1 := hgh.norm_le (hug.norm_le hu_bd) n
  have hcca_eq : cca 𝕜 h' = 2 * cca 𝕜 h := by
    rw [← cca_sub_const h' f₀, hh'_sub, cca_smul, RCLike.norm_two]
  have hcca_le := cca_le_two_mul_cAlpha_of_reflexive hrefl hh_bd
  linarith

end MuSQuantInequalities

end Papers.arxiv_2102_00857
