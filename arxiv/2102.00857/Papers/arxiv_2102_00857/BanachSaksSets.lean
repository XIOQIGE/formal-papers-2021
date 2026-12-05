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

public import Papers.arxiv_2102_00857.InvariantAPIs

import PaperLib.SetTheory.Descriptive.GalvinPrikry

/-!
# Tail-Shift Invariance of `cca`, Erdős–Magidor, and Banach–Saks Sets

Provides:
1. Tail-shift invariance `cca_tail_shift` for `cca`.
2. The Banach–Saks set predicate `IsBanachSaksSet`.
3. Theorem 2.3 (`erdos_magidor`), the Erdős–Magidor `0`-`1` law proved via Galvin–Prikry.
4. The quantitative equivalence `bsSetQuant_eq_zero_iff_isBanachSaksSet`.

## Source correspondence

- `main.tex:135, 195`: `IsBanachSaksSet`.
- `main.tex:190-205` (Theorem 2.3): `cca_tail_shift`, `erdos_magidor`,
  `bsSetQuant_eq_zero_iff_isBanachSaksSet`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section BanachSaksSets

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_cesaroMean_shift_sub_le {x : ℕ → X} {M : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ M) (N n : ℕ) :
    ‖cesaroMean 𝕜 x (n + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) n‖ ≤
      (2 * N * M) / ((n : ℝ) + N + 1) := by
  have hsplit : ∑ i ∈ Finset.range (n + N + 1), x i =
      (∑ i ∈ Finset.range N, x i) + ∑ i ∈ Finset.range (n + 1), x (i + N) := by
    rw [show n + N + 1 = N + (n + 1) by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
  let a : ℝ := ((n : ℝ) + N + 1)⁻¹
  let b : ℝ := ((n : ℝ) + 1)⁻¹
  let S₁ : X := ∑ i ∈ Finset.range N, x i
  let S₂ : X := ∑ i ∈ Finset.range (n + 1), x (i + N)
  have heq : cesaroMean 𝕜 x (n + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) n =
      (a : 𝕜) • S₁ + ((a - b : ℝ) : 𝕜) • S₂ := by
    simp only [cesaroMean_apply, hsplit, smul_add, a, b, S₁, S₂, Nat.cast_add, map_sub]
    rw [sub_smul]
    abel
  have hS₁ : ‖S₁‖ ≤ (N : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.range N, ‖x i‖ ≤ ∑ _i ∈ Finset.range N, M :=
        Finset.sum_le_sum fun i _ ↦ hx i
      _ = (N : ℝ) * M := by simp
  have hS₂ : ‖S₂‖ ≤ ((n : ℝ) + 1) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.range (n + 1), ‖x (i + N)‖ ≤ ∑ _i ∈ Finset.range (n + 1), M :=
        Finset.sum_le_sum fun i _ ↦ hx (i + N)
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
    ‖cesaroMean 𝕜 x (n + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) n‖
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

/-- Tail-shift invariance of `cca`: shifting a bounded sequence by `N` preserves `cca`. -/
theorem cca_tail_shift {x : ℕ → X} (hx : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) (N : ℕ) :
    cca 𝕜 (fun n ↦ x (n + N)) = cca 𝕜 x := by
  obtain ⟨M₀, hM₀⟩ := hx
  let M : ℝ := max M₀ 0
  have hM : ∀ n, ‖x n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left _ _)
  have hdiff_tendsto :
      Tendsto (fun n ↦ ‖cesaroMean 𝕜 x (n + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) n‖)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (norm_cesaroMean_shift_sub_le hM N)
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + N + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (2 * (N : ℝ) * M))).div_atTop ht
  have hle_right : cca 𝕜 (fun n ↦ x (n + N)) ≤ cca 𝕜 x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hdiff_tendsto (ε / 3) (by positivity)
    have hca_lt : ca (cesaroMean 𝕜 x) < cca 𝕜 x + ε / 3 := by
      rw [← cca_def]; linarith
    obtain ⟨K₂, hK₂⟩ := exists_norm_sub_lt_of_ca_lt
      (norm_cesaroMean_le x hM) hca_lt
    let K := max K₁ K₂
    rw [cca_def]
    refine ca_le_of_forall_ge ⟨K, fun k l hk hl ↦ ?_⟩
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hl₁ : K₁ ≤ l := (le_max_left _ _).trans hl
    have hk₂ : K₂ ≤ k + N := (le_max_right _ _).trans (hk.trans (Nat.le_add_right k N))
    have hl₂ : K₂ ≤ l + N := (le_max_right _ _).trans (hl.trans (Nat.le_add_right l N))
    have hd_k : ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k - cesaroMean 𝕜 x (k + N)‖ < ε / 3 := by
      rw [norm_sub_rev]
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₁ k hk₁
    have hd_l : ‖cesaroMean 𝕜 x (l + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) l‖ < ε / 3 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₁ l hl₁
    have hkl : ‖cesaroMean 𝕜 x (k + N) - cesaroMean 𝕜 x (l + N)‖ < cca 𝕜 x + ε / 3 :=
      hK₂ (k + N) (l + N) hk₂ hl₂
    calc
      ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k - cesaroMean 𝕜 (fun i ↦ x (i + N)) l‖
        ≤ ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k - cesaroMean 𝕜 x (k + N)‖ +
            ‖cesaroMean 𝕜 x (k + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) l‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k - cesaroMean 𝕜 x (k + N)‖ +
            (‖cesaroMean 𝕜 x (k + N) - cesaroMean 𝕜 x (l + N)‖ +
              ‖cesaroMean 𝕜 x (l + N) - cesaroMean 𝕜 (fun i ↦ x (i + N)) l‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ cca 𝕜 x + ε := by linarith
  have hle_left : cca 𝕜 x ≤ cca 𝕜 (fun n ↦ x (n + N)) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hdiff_tendsto (ε / 3) (by positivity)
    have hca_lt : ca (cesaroMean 𝕜 (fun i ↦ x (i + N))) < cca 𝕜 (fun i ↦ x (i + N)) + ε / 3 := by
      rw [← cca_def]; linarith
    obtain ⟨K₂, hK₂⟩ := exists_norm_sub_lt_of_ca_lt
      (norm_cesaroMean_le (fun i ↦ x (i + N)) fun i ↦ hM (i + N)) hca_lt
    let K := max K₁ K₂ + N
    rw [cca_def]
    refine ca_le_of_forall_ge ⟨K, fun k l hk hl ↦ ?_⟩
    have hkN : N ≤ k := (Nat.le_add_left N _).trans hk
    have hlN : N ≤ l := (Nat.le_add_left N _).trans hl
    let k' := k - N
    let l' := l - N
    have hk'_eq : k' + N = k := Nat.sub_add_cancel hkN
    have hl'_eq : l' + N = l := Nat.sub_add_cancel hlN
    have hk₁ : K₁ ≤ k' := (le_max_left K₁ K₂).trans (Nat.le_sub_of_add_le hk)
    have hl₁ : K₁ ≤ l' := (le_max_left K₁ K₂).trans (Nat.le_sub_of_add_le hl)
    have hk₂ : K₂ ≤ k' := (le_max_right K₁ K₂).trans (Nat.le_sub_of_add_le hk)
    have hl₂ : K₂ ≤ l' := (le_max_right K₁ K₂).trans (Nat.le_sub_of_add_le hl)
    have hd_k : ‖cesaroMean 𝕜 x k - cesaroMean 𝕜 (fun i ↦ x (i + N)) k'‖ < ε / 3 := by
      rw [← hk'_eq]
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₁ k' hk₁
    have hd_l : ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) l' - cesaroMean 𝕜 x l‖ < ε / 3 := by
      rw [norm_sub_rev, ← hl'_eq]
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₁ l' hl₁
    have hkl : ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k' -
        cesaroMean 𝕜 (fun i ↦ x (i + N)) l'‖ < cca 𝕜 (fun i ↦ x (i + N)) + ε / 3 :=
      hK₂ k' l' hk₂ hl₂
    calc
      ‖cesaroMean 𝕜 x k - cesaroMean 𝕜 x l‖
        ≤ ‖cesaroMean 𝕜 x k - cesaroMean 𝕜 (fun i ↦ x (i + N)) k'‖ +
            ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k' - cesaroMean 𝕜 x l‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖cesaroMean 𝕜 x k - cesaroMean 𝕜 (fun i ↦ x (i + N)) k'‖ +
            (‖cesaroMean 𝕜 (fun i ↦ x (i + N)) k' - cesaroMean 𝕜 (fun i ↦ x (i + N)) l'‖ +
              ‖cesaroMean 𝕜 (fun i ↦ x (i + N)) l' - cesaroMean 𝕜 x l‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ cca 𝕜 (fun i ↦ x (i + N)) + ε := by linarith
  exact le_antisymm hle_right hle_left

variable (𝕜) in
/-- A subset `A ⊆ X` is a Banach–Saks set if `A` is norm-bounded and every sequence in `A`
admits a Cesàro convergent subsequence. -/
@[expose] def IsBanachSaksSet (A : Set X) : Prop :=
  Bornology.IsBounded A ∧
    ∀ x : ℕ → X, (∀ n, x n ∈ A) →
      ∃ y : ℕ → X, Subseq x y ∧ ∃ l : X, Tendsto (cesaroMean 𝕜 y) atTop (𝓝 l)

/-- Definitional unfolding of `IsBanachSaksSet`. -/
theorem isBanachSaksSet_def (A : Set X) :
    IsBanachSaksSet 𝕜 A =
      (Bornology.IsBounded A ∧
        ∀ x : ℕ → X, (∀ n, x n ∈ A) →
          ∃ y : ℕ → X, Subseq x y ∧ ∃ l : X, Tendsto (cesaroMean 𝕜 y) atTop (𝓝 l)) := by rfl

private lemma measurable_cca_comp_enum (x : ℕ → X) :
    Measurable (fun S : Descriptive.InfSubNat ↦ cca 𝕜 (x ∘ S.enum)) := by
  have hmeas_dist (a b : ℕ) : Measurable (fun S : Descriptive.InfSubNat ↦
      ‖cesaroMean 𝕜 (x ∘ S.enum) a - cesaroMean 𝕜 (x ∘ S.enum) b‖) := by
    let idx : Descriptive.InfSubNat → Fin (max a b + 1) → ℕ := fun S j ↦ S.enum j
    have hidx : Measurable idx :=
      Measurable.of_eval fun j ↦ Descriptive.InfSubNat.measurable_enum j
    let g : (Fin (max a b + 1) → ℕ) → ℝ := fun f ↦
      ‖((((a : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
          (∑ i : Fin (a + 1), x (f ⟨i.1, Nat.lt_of_lt_of_le i.2
            (Nat.add_le_add_right (le_max_left a b) 1)⟩)) -
        ((((b : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
          (∑ i : Fin (b + 1), x (f ⟨i.1, Nat.lt_of_lt_of_le i.2
            (Nat.add_le_add_right (le_max_right a b) 1)⟩))‖
    have hg : Measurable g := measurable_of_countable g
    have hEq : (fun S : Descriptive.InfSubNat ↦
        ‖cesaroMean 𝕜 (x ∘ S.enum) a - cesaroMean 𝕜 (x ∘ S.enum) b‖) = g ∘ idx := by
      ext S
      simp only [g, idx, Function.comp_apply, cesaroMean_apply, Finset.sum_range]
    rw [hEq]
    exact hg.comp hidx
  simp_rw [cca_def, ca_def]
  exact Measurable.iInf fun n ↦ Measurable.iSup fun p ↦ hmeas_dist p.1.1 p.2.1

/-- **Erdős–Magidor `0`-`1` law**: every bounded sequence in a Banach space has a subsequence
such that either all of its further subsequences are Cesàro convergent, or none of them are. -/
theorem erdos_magidor [CompleteSpace X] {x : ℕ → X} (hx : Bornology.IsBounded (Set.range x)) :
    ∃ y : ℕ → X, Subseq x y ∧
      ((∀ z : ℕ → X, Subseq y z → ∃ l : X, Tendsto (cesaroMean 𝕜 z) atTop (𝓝 l)) ∨
        (∀ z : ℕ → X, Subseq y z → ¬ ∃ l : X, Tendsto (cesaroMean 𝕜 z) atTop (𝓝 l))) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx
  let C₀ : Set Descriptive.InfSubNat := { S | cca 𝕜 (x ∘ S.enum) = 0 }
  have hC₀_meas : MeasurableSet C₀ :=
    (measurable_cca_comp_enum (𝕜 := 𝕜) x) (measurableSet_singleton 0)
  obtain ⟨Z, _, hZ⟩ := hC₀_meas.exists_infSubCube_subset_or_subset_compl Descriptive.InfSubNat.univ
  refine ⟨x ∘ Z.enum, Subseq.of_strictMono x Z.strictMono_enum, ?_⟩
  have hcca_eq_zero_iff (z : ℕ → X) (hz : Subseq (x ∘ Z.enum) z) :
      cca 𝕜 z = 0 ↔ ∃ l : X, Tendsto (cesaroMean 𝕜 z) atTop (𝓝 l) := by
    have hz_bd : ∃ M', ∀ n, ‖cesaroMean 𝕜 z n‖ ≤ M' :=
      ⟨max M 0, norm_cesaroMean_le z fun n ↦
        (hz.norm_le (fun m ↦ hM _ (mem_range_self _)) n).trans (le_max_left _ _)⟩
    rw [cca_def, ca_eq_zero_iff_cauchySeq hz_bd]
    exact ⟨fun hc ↦ cauchySeq_tendsto_of_complete hc, fun ⟨l, hl⟩ ↦ hl.cauchySeq⟩
  rcases hZ with hsub | hcompl
  · left
    intro z hz
    rw [subseq_iff] at hz
    rcases hz with ⟨ψ, hψ, rfl⟩
    let W := Descriptive.infSubCubeMap Z (Descriptive.InfSubNat.ofStrictMono ψ hψ)
    have hW_mem : W ∈ Descriptive.infSubCube Z := Descriptive.infSubCubeMap_mem_infSubCube Z _
    have hcca0 : cca 𝕜 (fun n ↦ (x ∘ Z.enum) (ψ n)) = 0 := by
      have hW_eq : (fun n ↦ (x ∘ Z.enum) (ψ n)) = x ∘ W.enum := by
        ext n
        simp [W]
      rw [hW_eq]
      exact hsub hW_mem
    exact (hcca_eq_zero_iff _ (Subseq.of_strictMono _ hψ)).mp hcca0
  · right
    intro z hz hconv
    have hcca0 := (hcca_eq_zero_iff z hz).mpr hconv
    rw [subseq_iff] at hz
    rcases hz with ⟨ψ, hψ, rfl⟩
    let W := Descriptive.infSubCubeMap Z (Descriptive.InfSubNat.ofStrictMono ψ hψ)
    have hW_mem : W ∈ Descriptive.infSubCube Z := Descriptive.infSubCubeMap_mem_infSubCube Z _
    have hW_eq : (fun n ↦ (x ∘ Z.enum) (ψ n)) = x ∘ W.enum := by
      ext n
      simp [W]
    have hnot : cca 𝕜 (x ∘ W.enum) ≠ 0 := hcompl hW_mem
    exact hnot (hW_eq ▸ hcca0)

private lemma bddBelow_cca_subseq (x : ℕ → X) :
    BddBelow { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧ s = cca 𝕜 y } :=
  ⟨0, fun _ hs ↦ by rcases hs with ⟨y, _, rfl⟩; exact cca_nonneg y⟩

/-- Characterization of Banach–Saks sets via `bsSetQuant`: for a bounded subset `A` of a
Banach space, `bsSetQuant 𝕜 A = 0 ↔ IsBanachSaksSet 𝕜 A`. -/
theorem bsSetQuant_eq_zero_iff_isBanachSaksSet [CompleteSpace X] {A : Set X}
    (hA : Bornology.IsBounded A) :
    bsSetQuant 𝕜 A = 0 ↔ IsBanachSaksSet 𝕜 A := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hA
  let M : ℝ := max M₀ 0
  have hM : ∀ x ∈ A, ‖x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  constructor
  · intro hbs
    refine ⟨hA, fun x hxA ↦ ?_⟩
    have hB_meas (k : ℕ) :
        MeasurableSet { S : Descriptive.InfSubNat | cca 𝕜 (x ∘ S.enum) ≤ ((k : ℝ) + 1)⁻¹ } :=
      (measurable_cca_comp_enum (𝕜 := 𝕜) x) measurableSet_Iic
    have hstep (k : ℕ) (Y : Descriptive.InfSubNat) :
        ∃ Z : Descriptive.InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
          Descriptive.infSubCube Z ⊆
            { S : Descriptive.InfSubNat | cca 𝕜 (x ∘ S.enum) ≤ ((k : ℝ) + 1)⁻¹ } := by
      obtain ⟨Z, hZY, hZ⟩ := (hB_meas k).exists_infSubCube_subset_or_subset_compl Y
      rcases hZ with hsub | hcompl
      · exact ⟨Z, hZY, hsub⟩
      · exfalso
        have hbdd_outer : BddAbove { r : ℝ | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧
            r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq u y ∧ s = cca 𝕜 y } } := by
          refine ⟨2 * M, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          exact (csInf_le (bddBelow_cca_subseq u) ⟨u, Subseq.refl u, rfl⟩).trans
            (cca_le_two_mul fun n ↦ hM (u n) (hu n))
        have hinf0 : sInf { s : ℝ | ∃ y : ℕ → X, Subseq (x ∘ Z.enum) y ∧ s = cca 𝕜 y } = 0 := by
          refine le_antisymm ?_ (Real.sInf_nonneg fun _ hs ↦ by
            rcases hs with ⟨_, _, rfl⟩; exact cca_nonneg _)
          have hle := le_csSup hbdd_outer ⟨x ∘ Z.enum, fun n ↦ hxA (Z.enum n), rfl⟩
          rw [bsSetQuant_def] at hbs
          exact hle.trans_eq hbs
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        have hne_Z : { s : ℝ | ∃ y : ℕ → X, Subseq (x ∘ Z.enum) y ∧ s = cca 𝕜 y }.Nonempty :=
          ⟨cca 𝕜 (x ∘ Z.enum), x ∘ Z.enum, Subseq.refl _, rfl⟩
        obtain ⟨_, ⟨y, hy_sub, rfl⟩, hy_lt⟩ :=
          (csInf_lt_iff (bddBelow_cca_subseq (x ∘ Z.enum)) hne_Z).mp (hinf0.symm ▸ hpos)
        rw [subseq_iff] at hy_sub
        rcases hy_sub with ⟨ψ, hψ, rfl⟩
        let W := Descriptive.infSubCubeMap Z (Descriptive.InfSubNat.ofStrictMono ψ hψ)
        have hW_mem_Z : W ∈ Descriptive.infSubCube Z := Descriptive.infSubCubeMap_mem_infSubCube Z _
        have heq : x ∘ W.enum = fun n ↦ (x ∘ Z.enum) (ψ n) := by
          ext n; simp [W]
        have hnot := hcompl hW_mem_Z
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, heq] at hnot
        change cca 𝕜 (fun n ↦ (x ∘ Z.enum) (ψ n)) < _ at hy_lt
        linarith
    choose next hnext_sub hnext_cube using hstep
    let Zseq : ℕ → Descriptive.InfSubNat :=
      Nat.rec Descriptive.InfSubNat.univ fun k prev ↦ next k prev
    have hZseq_succ (k : ℕ) : Zseq (k + 1) = next k (Zseq k) := rfl
    have hZ_sub (k : ℕ) : (Zseq (k + 1)).carrier ⊆ (Zseq k).carrier := by
      rw [hZseq_succ]
      exact hnext_sub k (Zseq k)
    have hZ_cube (k : ℕ) : Descriptive.infSubCube (Zseq (k + 1)) ⊆
        { S : Descriptive.InfSubNat | cca 𝕜 (x ∘ S.enum) ≤ ((k : ℝ) + 1)⁻¹ } := by
      rw [hZseq_succ]
      exact hnext_cube k (Zseq k)
    have hZ_mono_sub {i j : ℕ} (hij : i ≤ j) : (Zseq j).carrier ⊆ (Zseq i).carrier := by
      induction hij with
      | refl => exact Subset.rfl
      | @step j _ ih => exact (hZ_sub j).trans ih
    have hex_gt (k p : ℕ) : ∃ m : ℕ, m ∈ (Zseq (k + 1)).carrier ∧ p < m :=
      (Zseq (k + 1)).infinite.exists_gt p
    let φ : ℕ → ℕ :=
      Nat.rec (Zseq 0).min fun k prev ↦ Classical.choose (hex_gt k prev)
    have hφ_mem (k : ℕ) : φ k ∈ (Zseq k).carrier := by
      cases k with
      | zero => exact (Zseq 0).min_mem
      | succ m => exact (Classical.choose_spec (hex_gt m (φ m))).1
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      exact (Classical.choose_spec (hex_gt k (φ k))).2
    have hcca_tail (k : ℕ) : cca 𝕜 (x ∘ φ) ≤ ((k : ℝ) + 1)⁻¹ := by
      have hshift : cca 𝕜 (x ∘ φ) = cca 𝕜 (fun n ↦ (x ∘ φ) (n + (k + 1))) :=
        (cca_tail_shift ⟨M, fun n ↦ hM (x (φ n)) (hxA (φ n))⟩ (k + 1)).symm
      rw [hshift]
      let ψ : ℕ → ℕ := fun n ↦ φ (n + (k + 1))
      have hψ_strict : StrictMono ψ := hφ_strict.comp (strictMono_id.add_const (k + 1))
      let S := Descriptive.InfSubNat.ofStrictMono ψ hψ_strict
      have hS_cube : S ∈ Descriptive.infSubCube (Zseq (k + 1)) := by
        rw [Descriptive.mem_infSubCube_iff, Descriptive.InfSubNat.coe_ofStrictMono]
        rintro _ ⟨n, rfl⟩
        exact hZ_mono_sub (Nat.le_add_left (k + 1) n) (hφ_mem (n + (k + 1)))
      have hS_eq : x ∘ S.enum = fun n ↦ (x ∘ φ) (n + (k + 1)) := by
        ext n
        simp [S, ψ]
      rw [← hS_eq]
      exact hZ_cube k hS_cube
    have hcca0 : cca 𝕜 (x ∘ φ) = 0 := by
      refine le_antisymm ?_ (cca_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have h1 : cca 𝕜 (x ∘ φ) ≤ ((k : ℝ) + 1)⁻¹ := hcca_tail k
      have h2 : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
      linarith
    have hy_bd : ∃ M', ∀ n, ‖cesaroMean 𝕜 (x ∘ φ) n‖ ≤ M' :=
      ⟨M, norm_cesaroMean_le (x ∘ φ) fun n ↦ hM (x (φ n)) (hxA (φ n))⟩
    rw [cca_def, ca_eq_zero_iff_cauchySeq hy_bd] at hcca0
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcca0
    exact ⟨x ∘ φ, Subseq.of_strictMono x hφ_strict, l, hl⟩
  · rintro ⟨_, hBS⟩
    rw [bsSetQuant_def]
    refine le_antisymm ?_ (by rw [← bsSetQuant_def]; exact bsSetQuant_nonneg)
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · refine csSup_le ⟨0, fun _ ↦ x₀, fun _ ↦ hx₀, ?_⟩ ?_
      · refine le_antisymm
          (Real.sInf_nonneg fun _ hs ↦ by rcases hs with ⟨_, _, rfl⟩; exact cca_nonneg _) ?_
        obtain ⟨y, hy_sub, l, hl⟩ := hBS (fun _ ↦ x₀) (fun _ ↦ hx₀)
        have hcca0 : cca 𝕜 y = 0 := by
          have hy_bd : ∃ M', ∀ n, ‖cesaroMean 𝕜 y n‖ ≤ M' :=
            ⟨M, norm_cesaroMean_le y fun n ↦ hM (y n) (hy_sub.forall_mem (fun _ ↦ hx₀) n)⟩
          rw [cca_def, ca_eq_zero_iff_cauchySeq hy_bd]
          exact hl.cauchySeq
        exact (csInf_le (bddBelow_cca_subseq (fun _ ↦ x₀)) ⟨y, hy_sub, rfl⟩).trans_eq hcca0
      · rintro _ ⟨x, hxA, rfl⟩
        obtain ⟨y, hy_sub, l, hl⟩ := hBS x hxA
        have hcca0 : cca 𝕜 y = 0 := by
          have hy_bd : ∃ M', ∀ n, ‖cesaroMean 𝕜 y n‖ ≤ M' :=
            ⟨M, norm_cesaroMean_le y fun n ↦ hM (y n) (hy_sub.forall_mem hxA n)⟩
          rw [cca_def, ca_eq_zero_iff_cauchySeq hy_bd]
          exact hl.cauchySeq
        exact (csInf_le (bddBelow_cca_subseq x) ⟨y, hy_sub, rfl⟩).trans_eq hcca0

end BanachSaksSets

end Papers.arxiv_2102_00857
