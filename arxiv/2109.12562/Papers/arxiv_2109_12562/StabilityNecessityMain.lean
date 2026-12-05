module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilityNecessity
public import Papers.arxiv_2109_12562.StabilityNecessityDown
public import Papers.arxiv_2109_12562.StabilityNecessityUp
public import Papers.arxiv_2109_12562.StabilitySufficiencyMain

import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Stability Necessity Main Theorems, Error-Probability Check, and Example 1

Proves Theorem 1(b), the equivalence under no spatial diversity, the verification lemma showing
that the general necessary stability bottleneck requires packet error probabilities
`\bar{\xi}^s, \bar{\xi}^c` rather than success probabilities `\xi^s, \xi^c`, and Example 1 of
`arXiv:2109.12562v5` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2109.12562».necessary_literal_xi_false`
- `Papers.«arxiv-2109.12562».stabilizability_necessity_of_noSpatialDiversity`
- `Papers.«arxiv-2109.12562».stabilizability_necessary_only_of_noSpatialDiversity`
- `Papers.«arxiv-2109.12562».stabilizability_iff_of_noSpatialDiversity`
- `Papers.«arxiv-2109.12562».exampleOneNet₁`, `Papers.«arxiv-2109.12562».exampleOneNet₂`,
  `Papers.«arxiv-2109.12562».example_one_kappa_lt_one`,
  `Papers.«arxiv-2109.12562».example_one_kappa_gt_one`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section III (Theorem 1(b), Eq. (13), lines 392–406; Example 1, lines 424–429).
  - Self-contained proof of Theorem 1(b) (deferred to [28] in `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Theorem 1(b), equivalence without spatial diversity, error-probability check,
    and Example 1 -/

section MainTheoremsAndExamples

private lemma matSpectralRadius_scalar (c : ℝ) :
    matSpectralRadius (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = |c| := by
  have hone : matSpectralRadius (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    let O : Matrix (Fin 1) (Fin 1) ℝ := 1
    have hO : (O.map Complex.ofRealHom)ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [O]
    obtain ⟨μ, v, hv, hμ, heig⟩ := exists_left_eigenvector_norm_eq_matSpectralRadius O
    rw [hO, one_mulVec] at heig
    obtain ⟨j, hj⟩ : ∃ j : Fin 1, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have hμ1 : μ = 1 := by
      have := congrFun heig j; rw [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_right₀ hj).mp this.symm
    rw [← hμ, hμ1, norm_one]
  rw [matSpectralRadius_smul, hone, mul_one]

private noncomputable def scalarPlantOf (c : ℝ) : LinearPlant where
  n := 1
  m := 1
  p := 1
  hn := one_pos
  hm := one_pos
  hp := one_pos
  A := c • 1
  B := 1
  C := 1
  Qw := 1
  Qv := 1
  v := 1
  hv := one_pos
  Ktilde := (-c) • 1
  hQw := Matrix.PosDef.one.posSemidef
  hQv := Matrix.PosDef.one
  hDeadbeat := by simp
  hObs := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  hCtrlW := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro x _
    simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 x

private lemma matSpectralRadius_one_of_eq {n : ℕ} (inst : Fintype (Fin n)) (hn : n = 1) :
    @matSpectralRadius (Fin n) inst 1 = 1 := by
  subst hn; rw [Subsingleton.elim inst (Fin.fintype 1)]
  have h1 := matSpectralRadius_scalar 1
  rwa [one_smul, abs_one] at h1

private lemma plantSpectralRadius_scalarPlantOf {c : ℝ} (hc : 0 ≤ c) :
    plantSpectralRadius (scalarPlantOf c) = c := by
  rw [plantSpectralRadius_apply]
  have hA : (scalarPlantOf c).A =
      c • (1 : Matrix (Fin (scalarPlantOf c).n) (Fin (scalarPlantOf c).n) ℝ) := rfl
  rw [hA, matSpectralRadius_smul,
    matSpectralRadius_one_of_eq _ (rfl : (scalarPlantOf c).n = 1), mul_one, abs_of_nonneg hc]

/-- **Success-vs-error probability check**: constructs a stabilizable
1-plant, 1-frequency WNCS (`ρ^2 = 9/4`, `ξ^s = ξ^c = 9/10`, `κ = 9/40 < 1`) with a genuine
realization and stabilizing finite-state stationary policy where `ρ^2 * ξ^s = 81/40 > 1`, showing
the necessary bottleneck must use `ξ̄^s, ξ̄^c` (as in Eq. (13)) rather than `ξ^s, ξ^c`. -/
theorem necessary_literal_xi_false :
    ∃ (net : WncsNetwork) (S : Type) (_ : Fintype S) (π : StationaryDetPolicy net S)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (R : WncsRealization net Ω P)
      (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
      (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
      (i : Fin net.N),
      net.N = 1 ∧ net.M = 1 ∧ i ∈ unstablePlants net ∧
      HasBoundedInitEnergy R ∧
      IsMeanSquareStable (fun j ↦ (net.plants j).n) P
        (fun j k ω ↦ clPlant π.toCausalPolicy R xhat0 buf0 j k ω) ∧
      stabilityIndex net < 1 ∧
      ¬ (plantSpectralRadius (net.plants i) ^ 2 *
          Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiS m i) < 1) ∧
      ¬ (plantSpectralRadius (net.plants i) ^ 2 *
          Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiC m i) < 1) := by
  let net : WncsNetwork :=
    { N := 1
      M := 1
      hN := one_pos
      hM := one_pos
      hMN := by omega
      plants := fun _ ↦ scalarPlantOf (3 / 2)
      xiS := fun _ _ ↦ 9 / 10
      xiC := fun _ _ ↦ 9 / 10
      hxiS := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
      hxiC := fun _ _ ↦ ⟨by norm_num, by norm_num⟩ }
  let i₀ : Fin net.N := ⟨0, net.hN⟩
  let m₀ : Fin net.M := ⟨0, net.hM⟩
  have hρ : plantSpectralRadius (net.plants i₀) = 3 / 2 :=
    plantSpectralRadius_scalarPlantOf (by norm_num)
  have hi₀ : i₀ ∈ unstablePlants net := by
    rw [mem_unstablePlants, hρ]; norm_num
  have hκ : stabilityIndex net < 1 := by
    let F : Fin net.M → Finset (Fin net.N) := fun _ ↦ {i₀}
    have hF : IsUnstablePartition net F := by
      rw [isUnstablePartition_iff]
      refine ⟨fun m₁ m₂ hne ↦ (hne (Subsingleton.elim m₁ m₂)).elim, ?_⟩
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and, F]
      exact ⟨fun ⟨_, hi⟩ ↦ by subst hi; exact hi₀, fun _ ↦ ⟨m₀, Subsingleton.elim i i₀⟩⟩
    refine (stabilityIndex_le_partitionKappa hF).trans_lt ?_
    rw [partitionKappa_lt_iff zero_lt_one]
    intro m _
    have hrho : blockRhoMax net (F m) = 9 / 4 := by
      rw [blockRhoMax_apply, dite_eq_left ⟨i₀, Finset.mem_singleton_self i₀⟩]
      dsimp only [F]; rw [Finset.sup'_singleton, hρ]; norm_num
    have hxi : blockXiBarMax net m (F m) = 1 / 10 := by
      rw [blockXiBarMax_apply, dite_eq_left ⟨i₀, Finset.mem_singleton_self i₀⟩]
      dsimp only [F]; rw [Finset.sup'_singleton]
      simp [net]; norm_num
    rw [hrho, hxi]; norm_num
  obtain ⟨S, hSfin, π, hstab⟩ := stabilizability_sufficient hκ
  obtain ⟨Ω, mΩ, P, R, hInit⟩ := exists_wncsRealization net
  refine ⟨net, S, hSfin, π, Ω, mΩ, P, R, fun _ _ ↦ 0, fun _ _ _ ↦ 0, i₀,
    rfl, rfl, hi₀, hInit, hstab R hInit _ _, hκ, ?_, ?_⟩
  · have hinf : Finset.univ.inf' ⟨m₀, Finset.mem_univ _⟩ (fun m ↦ net.xiS m i₀) = 9 / 10 := by
      simp [net, Finset.inf'_const]
    rw [hinf, hρ]; norm_num
  · have hinf : Finset.univ.inf' ⟨m₀, Finset.mem_univ _⟩ (fun m ↦ net.xiC m i₀) = 9 / 10 := by
      simp [net, Finset.inf'_const]
    rw [hinf, hρ]; norm_num

/-- **Theorem 1(b) (Section III, necessity)**: under `HasNoSpatialDiversity`,
mean-square stabilization of `net` by ANY causal policy on ANY `WncsRealization` implies
`stabilityIndex net < 1`. -/
theorem stabilizability_necessity_of_noSpatialDiversity {net : WncsNetwork}
    (hNoDiv : HasNoSpatialDiversity net) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (hMSS : IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant π R xhat0 buf0 i k ω)) :
    stabilityIndex net < 1 :=
  (stabilityIndex_lt_one_iff_of_noSpatialDiversity hNoDiv).mpr fun i _ ↦
    necessary_uplink_of_isMeanSquareStable π R xhat0 buf0 hMSS i

/-- Existential necessity formulation of Theorem 1(b): if any stationary deterministic policy
mean-square stabilizes `net` over all `HasBoundedInitEnergy` realizations, then
`stabilityIndex net < 1`. -/
theorem stabilizability_necessary_only_of_noSpatialDiversity {net : WncsNetwork}
    (hNoDiv : HasNoSpatialDiversity net)
    (hStab : ∃ (S : Type) (π : StationaryDetPolicy net S),
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P),
        HasBoundedInitEnergy R →
        ∀ (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
          (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ),
          IsMeanSquareStable (fun i ↦ (net.plants i).n) P
            (fun i k ω ↦ clPlant π.toCausalPolicy R xhat0 buf0 i k ω)) :
    stabilityIndex net < 1 := by
  obtain ⟨_, π, hπ⟩ := hStab
  obtain ⟨_, _, _, R, hInit⟩ := exists_wncsRealization net
  exact stabilizability_necessity_of_noSpatialDiversity hNoDiv π.toCausalPolicy R
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (hπ R hInit _ _)

/-- **Full Theorem 1 equivalence (Section III, Eq. (13)) under no spatial diversity**:
a `WncsNetwork` satisfying `HasNoSpatialDiversity` is mean-square stabilizable by a stationary
deterministic policy if and only if `stabilityIndex net < 1`. -/
theorem stabilizability_iff_of_noSpatialDiversity {net : WncsNetwork}
    (hNoDiv : HasNoSpatialDiversity net) :
    (∃ (S : Type) (π : StationaryDetPolicy net S),
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P),
        HasBoundedInitEnergy R →
        ∀ (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
          (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ),
          IsMeanSquareStable (fun i ↦ (net.plants i).n) P
            (fun i k ω ↦ clPlant π.toCausalPolicy R xhat0 buf0 i k ω)) ↔
      stabilityIndex net < 1 :=
  ⟨stabilizability_necessary_only_of_noSpatialDiversity hNoDiv, fun hκ ↦ by
    obtain ⟨S, π, hπ⟩ := stabilizability_sufficient_exists hκ
    exact ⟨S, π, fun R hInit xhat0 buf0 ↦ hπ R hInit xhat0 buf0⟩⟩

private noncomputable def exampleOneXiS (_ : Fin 2) (i : Fin 3) : ℝ :=
  match i.1 with | 0 => 9 / 10 | 1 => 4 / 5 | _ => 4 / 5

private noncomputable def exampleOneXiC (_ : Fin 2) (i : Fin 3) : ℝ :=
  match i.1 with | 0 => 7 / 10 | 1 => 9 / 10 | _ => 3 / 5

/-- Stabilizable WNCS from Example 1 (`Manuscript.tex:424–428`): $N = 3$, $M = 2$,
$\rho^2 = (3, 2, 1)$ with $\kappa = 0.9 < 1$. -/
noncomputable def exampleOneNet₁ : WncsNetwork where
  N := 3
  M := 2
  hN := by omega
  hM := by omega
  hMN := by omega
  plants i := match i.1 with
    | 0 => scalarPlantOf (Real.sqrt 3)
    | 1 => scalarPlantOf (Real.sqrt 2)
    | _ => scalarPlantOf 1
  xiS := exampleOneXiS
  xiC := exampleOneXiC
  hxiS _ i := by fin_cases i <;> simp [exampleOneXiS] <;> norm_num
  hxiC _ i := by fin_cases i <;> simp [exampleOneXiC] <;> norm_num

/-- Unstabilizable WNCS from Example 1 (`Manuscript.tex:424–428`): $N = 3$, $M = 2$,
$\rho^2 = (1, 2, 3)$ with $\kappa = 1.2 > 1$. -/
noncomputable def exampleOneNet₂ : WncsNetwork where
  N := 3
  M := 2
  hN := by omega
  hM := by omega
  hMN := by omega
  plants i := match i.1 with
    | 0 => scalarPlantOf 1
    | 1 => scalarPlantOf (Real.sqrt 2)
    | _ => scalarPlantOf (Real.sqrt 3)
  xiS := exampleOneXiS
  xiC := exampleOneXiC
  hxiS _ i := by fin_cases i <;> simp [exampleOneXiS] <;> norm_num
  hxiC _ i := by fin_cases i <;> simp [exampleOneXiC] <;> norm_num

private lemma fin2_cases {M : ℕ} (hM : M = 2) (m : Fin M) :
    m = ⟨0, by omega⟩ ∨ m = ⟨1, by omega⟩ := by
  rcases m with ⟨k, hk⟩; have : k < 2 := hM ▸ hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin3_cases {N : ℕ} (hN : N = 3) (i : Fin N) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  rcases i with ⟨k, hk⟩; have : k < 3 := hN ▸ hk
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Example 1 (`Manuscript.tex:428`): `stabilityIndex exampleOneNet₁ = 9 / 10 < 1`. -/
theorem example_one_kappa_lt_one :
    stabilityIndex exampleOneNet₁ = 9 / 10 ∧ stabilityIndex exampleOneNet₁ < 1 := by
  have hN : exampleOneNet₁.N = 3 := rfl
  have hM : exampleOneNet₁.M = 2 := rfl
  let i0 : Fin exampleOneNet₁.N := ⟨0, by omega⟩
  let i1 : Fin exampleOneNet₁.N := ⟨1, by omega⟩
  let i2 : Fin exampleOneNet₁.N := ⟨2, by omega⟩
  let m0 : Fin exampleOneNet₁.M := ⟨0, by omega⟩
  let m1 : Fin exampleOneNet₁.M := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := by simp [m0, m1, Fin.ext_iff]
  have hρ0 : plantSpectralRadius (exampleOneNet₁.plants i0) ^ 2 = 3 := by
    change plantSpectralRadius (scalarPlantOf (Real.sqrt 3)) ^ 2 = 3
    rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hρ1 : plantSpectralRadius (exampleOneNet₁.plants i1) ^ 2 = 2 := by
    change plantSpectralRadius (scalarPlantOf (Real.sqrt 2)) ^ 2 = 2
    rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hρ2 : plantSpectralRadius (exampleOneNet₁.plants i2) ^ 2 = 1 := by
    change plantSpectralRadius (scalarPlantOf 1) ^ 2 = 1
    rw [plantSpectralRadius_scalarPlantOf zero_le_one, one_pow]
  have hunst : unstablePlants exampleOneNet₁ = Finset.univ := by
    ext i; simp only [mem_unstablePlants, Finset.mem_univ, iff_true]
    rcases fin3_cases hN i with rfl | rfl | rfl
    · change 1 ≤ plantSpectralRadius (scalarPlantOf (Real.sqrt 3))
      rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    · change 1 ≤ plantSpectralRadius (scalarPlantOf (Real.sqrt 2))
      rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    · change 1 ≤ plantSpectralRadius (scalarPlantOf 1)
      rw [plantSpectralRadius_scalarPlantOf zero_le_one]
  let F : Fin exampleOneNet₁.M → Finset (Fin exampleOneNet₁.N) :=
    fun m ↦ if (m : ℕ) = 0 then {i0, i1} else {i2}
  have hF0 : F m0 = {i0, i1} := by simp [F, m0]
  have hF1 : F m1 = {i2} := by simp [F, m1]
  have hF : IsUnstablePartition exampleOneNet₁ F := by
    rw [isUnstablePartition_iff]
    refine ⟨fun m₁ m₂ hne ↦ ?_, ?_⟩
    · rcases fin2_cases hM m₁ with rfl | rfl <;> rcases fin2_cases hM m₂ with rfl | rfl
      · exact (hne rfl).elim
      · simp [F, i0, i1, i2, Fin.ext_iff]
      · simp [F, i0, i1, i2, Fin.ext_iff]
      · exact (hne rfl).elim
    · rw [hunst]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases fin3_cases hN i with rfl | rfl | rfl
      · exact ⟨m0, by simp [F, m0, i0]⟩
      · exact ⟨m0, by simp [F, m0, i1]⟩
      · exact ⟨m1, by simp [F, m1, i2]⟩
  have hupper : stabilityIndex exampleOneNet₁ ≤ 9 / 10 := by
    refine (stabilityIndex_le_partitionKappa hF).trans ?_
    rw [partitionKappa_apply]
    split_ifs with h
    · refine Finset.sup'_le h _ fun m _ ↦ ?_
      rcases fin2_cases hM m with rfl | rfl
      · change blockRhoMax exampleOneNet₁ (F m0) * blockXiBarMax exampleOneNet₁ m0 (F m0) ≤ 9 / 10
        have hr : blockRhoMax exampleOneNet₁ (F m0) ≤ 3 := by
          rw [blockRhoMax_apply, dite_eq_left ⟨i0, by simp [hF0]⟩]
          refine Finset.sup'_le _ _ fun j hj ↦ ?_
          rw [hF0] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> [linarith [hρ0]; linarith [hρ1]]
        have hx : blockXiBarMax exampleOneNet₁ m0 (F m0) ≤ 3 / 10 := by
          rw [blockXiBarMax_apply, dite_eq_left ⟨i0, by simp [hF0]⟩]
          refine Finset.sup'_le _ _ fun j hj ↦ ?_
          rw [hF0] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;>
            · rw [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply]
              dsimp [exampleOneNet₁, exampleOneXiS, exampleOneXiC, i0, i1]; norm_num
        nlinarith [blockRhoMax_nonneg exampleOneNet₁ (F m0),
          blockXiBarMax_nonneg exampleOneNet₁ m0 (F m0)]
      · change blockRhoMax exampleOneNet₁ (F m1) * blockXiBarMax exampleOneNet₁ m1 (F m1) ≤ 9 / 10
        have hr : blockRhoMax exampleOneNet₁ (F m1) ≤ 1 := by
          rw [blockRhoMax_apply, dite_eq_left ⟨i2, by simp [hF1]⟩]
          refine Finset.sup'_le _ _ fun j hj ↦ ?_
          rw [hF1, Finset.mem_singleton] at hj; subst hj; exact hρ2.le
        have hx : blockXiBarMax exampleOneNet₁ m1 (F m1) ≤ 2 / 5 := by
          rw [blockXiBarMax_apply, dite_eq_left ⟨i2, by simp [hF1]⟩]
          refine Finset.sup'_le _ _ fun j hj ↦ ?_
          rw [hF1, Finset.mem_singleton] at hj; subst hj
          rw [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply]
          dsimp [exampleOneNet₁, exampleOneXiS, exampleOneXiC, i2]; norm_num
        nlinarith [blockRhoMax_nonneg exampleOneNet₁ (F m1),
          blockXiBarMax_nonneg exampleOneNet₁ m1 (F m1)]
    · norm_num
  have hlower : 9 / 10 ≤ stabilityIndex exampleOneNet₁ := by
    rw [stabilityIndex_apply]
    refine Finset.le_inf' _ _ fun G hG ↦ ?_
    rw [mem_unstablePartitions, isUnstablePartition_iff] at hG
    have h0 : i0 ∈ Finset.univ.biUnion G := by
      rw [hG.2, hunst]; exact Finset.mem_univ _
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h0
    have hm_ne : (G m).Nonempty := ⟨i0, hm⟩
    have hm_flt : m ∈ Finset.univ.filter fun m' ↦ (G m').Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩
    have hle := Finset.le_sup' (fun m' ↦ blockRhoMax exampleOneNet₁ (G m') *
      blockXiBarMax exampleOneNet₁ m' (G m')) hm_flt
    have hle_par : blockRhoMax exampleOneNet₁ (G m) * blockXiBarMax exampleOneNet₁ m (G m) ≤
        partitionKappa exampleOneNet₁ G := by
      rw [partitionKappa_apply, dite_eq_left ⟨m, hm_flt⟩]; exact hle
    have hx_c : exampleOneNet₁.xiCBar m i0 = 3 / 10 := by
      rw [WncsNetwork.xiCBar_apply]; dsimp [exampleOneNet₁, exampleOneXiC, i0]; norm_num
    have h3 : 3 ≤ blockRhoMax exampleOneNet₁ (G m) := hρ0 ▸ le_blockRhoMax hm
    have h310 : 3 / 10 ≤ blockXiBarMax exampleOneNet₁ m (G m) :=
      hx_c ▸ le_blockXiBarMax_right hm
    nlinarith
  have heq : stabilityIndex exampleOneNet₁ = 9 / 10 := le_antisymm hupper hlower
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Example 1 (`Manuscript.tex:428`): `stabilityIndex exampleOneNet₂ = 6 / 5 > 1`. -/
theorem example_one_kappa_gt_one :
    stabilityIndex exampleOneNet₂ = 6 / 5 ∧ 1 < stabilityIndex exampleOneNet₂ := by
  have hN : exampleOneNet₂.N = 3 := rfl
  have hM : exampleOneNet₂.M = 2 := rfl
  let i0 : Fin exampleOneNet₂.N := ⟨0, by omega⟩
  let i1 : Fin exampleOneNet₂.N := ⟨1, by omega⟩
  let i2 : Fin exampleOneNet₂.N := ⟨2, by omega⟩
  let m0 : Fin exampleOneNet₂.M := ⟨0, by omega⟩
  have hρ0 : plantSpectralRadius (exampleOneNet₂.plants i0) ^ 2 = 1 := by
    change plantSpectralRadius (scalarPlantOf 1) ^ 2 = 1
    rw [plantSpectralRadius_scalarPlantOf zero_le_one, one_pow]
  have hρ1 : plantSpectralRadius (exampleOneNet₂.plants i1) ^ 2 = 2 := by
    change plantSpectralRadius (scalarPlantOf (Real.sqrt 2)) ^ 2 = 2
    rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hρ2 : plantSpectralRadius (exampleOneNet₂.plants i2) ^ 2 = 3 := by
    change plantSpectralRadius (scalarPlantOf (Real.sqrt 3)) ^ 2 = 3
    rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  have hunst : unstablePlants exampleOneNet₂ = Finset.univ := by
    ext i; simp only [mem_unstablePlants, Finset.mem_univ, iff_true]
    rcases fin3_cases hN i with rfl | rfl | rfl
    · change 1 ≤ plantSpectralRadius (scalarPlantOf 1)
      rw [plantSpectralRadius_scalarPlantOf zero_le_one]
    · change 1 ≤ plantSpectralRadius (scalarPlantOf (Real.sqrt 2))
      rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    · change 1 ≤ plantSpectralRadius (scalarPlantOf (Real.sqrt 3))
      rw [plantSpectralRadius_scalarPlantOf (Real.sqrt_nonneg _)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
  let F : Fin exampleOneNet₂.M → Finset (Fin exampleOneNet₂.N) :=
    fun m ↦ if (m : ℕ) = 0 then Finset.univ else ∅
  have hF0 : F m0 = Finset.univ := by simp [F, m0]
  have hF : IsUnstablePartition exampleOneNet₂ F := by
    rw [isUnstablePartition_iff]
    refine ⟨fun m₁ m₂ hne ↦ ?_, ?_⟩
    · rcases fin2_cases hM m₁ with rfl | rfl <;> rcases fin2_cases hM m₂ with rfl | rfl
      · exact (hne rfl).elim
      · simp [F]
      · simp [F]
      · exact (hne rfl).elim
    · rw [hunst]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨m0, by simp [hF0]⟩
  have hupper : stabilityIndex exampleOneNet₂ ≤ 6 / 5 := by
    refine (stabilityIndex_le_partitionKappa hF).trans ?_
    rw [partitionKappa_apply]
    split_ifs with h
    · refine Finset.sup'_le h _ fun m hm ↦ ?_
      rcases fin2_cases hM m with rfl | rfl
      · change blockRhoMax exampleOneNet₂ (F m0) * blockXiBarMax exampleOneNet₂ m0 (F m0) ≤ 6 / 5
        have hr : blockRhoMax exampleOneNet₂ (F m0) ≤ 3 := by
          rw [blockRhoMax_apply, dite_eq_left ⟨i0, by simp [hF0]⟩]
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          rcases fin3_cases hN j with rfl | rfl | rfl <;>
            [linarith [hρ0]; linarith [hρ1]; linarith [hρ2]]
        have hx : blockXiBarMax exampleOneNet₂ m0 (F m0) ≤ 2 / 5 := by
          rw [blockXiBarMax_apply, dite_eq_left ⟨i0, by simp [hF0]⟩]
          refine Finset.sup'_le _ _ fun j _ ↦ ?_
          rcases fin3_cases hN j with rfl | rfl | rfl <;>
            · rw [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply]
              dsimp [exampleOneNet₂, exampleOneXiS, exampleOneXiC]; norm_num
        nlinarith [blockRhoMax_nonneg exampleOneNet₂ (F m0),
          blockXiBarMax_nonneg exampleOneNet₂ m0 (F m0)]
      · simp [F] at hm
    · norm_num
  have hlower : 6 / 5 ≤ stabilityIndex exampleOneNet₂ := by
    rw [stabilityIndex_apply]
    refine Finset.le_inf' _ _ fun G hG ↦ ?_
    rw [mem_unstablePartitions, isUnstablePartition_iff] at hG
    have h2 : i2 ∈ Finset.univ.biUnion G := by
      rw [hG.2, hunst]; exact Finset.mem_univ _
    obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h2
    have hm_ne : (G m).Nonempty := ⟨i2, hm⟩
    have hm_flt : m ∈ Finset.univ.filter fun m' ↦ (G m').Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_ne⟩
    have hle := Finset.le_sup' (fun m' ↦ blockRhoMax exampleOneNet₂ (G m') *
      blockXiBarMax exampleOneNet₂ m' (G m')) hm_flt
    have hle_par : blockRhoMax exampleOneNet₂ (G m) * blockXiBarMax exampleOneNet₂ m (G m) ≤
        partitionKappa exampleOneNet₂ G := by
      rw [partitionKappa_apply, dite_eq_left ⟨m, hm_flt⟩]; exact hle
    have hx_c : exampleOneNet₂.xiCBar m i2 = 2 / 5 := by
      rw [WncsNetwork.xiCBar_apply]; dsimp [exampleOneNet₂, exampleOneXiC, i2]; norm_num
    have h3 : 3 ≤ blockRhoMax exampleOneNet₂ (G m) := hρ2 ▸ le_blockRhoMax hm
    have h25 : 2 / 5 ≤ blockXiBarMax exampleOneNet₂ m (G m) :=
      hx_c ▸ le_blockXiBarMax_right hm
    nlinarith
  have heq : stabilityIndex exampleOneNet₂ = 6 / 5 := le_antisymm hupper hlower
  exact ⟨heq, by rw [heq]; norm_num⟩

end MainTheoremsAndExamples

end Papers.arxiv_2109_12562
