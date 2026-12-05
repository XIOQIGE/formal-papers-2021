module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntDefs

/-!
# Ant Random Walk: Path Lifting and Exact Radon--Nikodym Factorization

This module formalizes finite-horizon path lifting along monotone trajectories in the stopping
digraph $D_\tau = D(x_0, c_0)$, vertex-wise step transition formulas, the exact Radon--Nikodym
factorization, and the universal upper bound
$\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m) \le 1$ from Dirk Erhard and Guilherme Reis, *Stochastic
processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI
`10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.antStepMover`, `antLiftPrefix_cross_properties`,
  `antLiftPrefix_totalFlow_eq`, `antLiftPrefix_totalFlow_mem_Icc`: unique stepping particle,
  sign/monotonicity invariants, and total-flow balance along monotone prefixes $\pi_0^m$.
- `Papers.arxiv_2105_00880.neighborSignVec`: degree-indexed crossing vector $(c(v, w))_{w \sim v}$
  bridging vertex neighborhoods and $\Upsilon^\pm$.
- `Papers.arxiv_2105_00880.antRnRatio_eq_prod`: exact finite-horizon product formula
  `\label{eq:exprdXdY}` along $\pi_0^m \in \mathcal{A}^\uparrow(D)$.
- `Papers.arxiv_2105_00880.antAuxLaw_prefix_real_pos`, `antRnRatio_le_one`: strict positivity of
  auxiliary prefix probabilities and the universal upper bound $\frac{d\vec{X}}{d\vec{Y}} \le 1$.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5.2 (`\label{sec:lem:AntRW}`, lines 1343--1349).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Prefix Path Lifting and Cross-Comparison Along $\mathcal{A}^\uparrow(D)$ -/

section PrefixLifting

variable {V : Type*}

/-- Along a monotone path prefix `π : Fin (m + 1) → Fin N → V` in a loopless digraph `D`, at
each step `k : Fin m` there is a unique jumping walker `j` stepping along an arc of `D`. -/
theorem existsUnique_step_of_antAuxGoodPrefix {D : Digraph V} (hloop : D.IsLoopless) {N : ℕ}
    {x₀ : Fin N → V} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix D x₀ m π) (k : Fin m) :
    ∃! j : Fin N,
      (∀ i : Fin N, i ≠ j → π k.castSucc i = π k.succ i) ∧
        D.Adj (π k.castSucc j) (π k.succ j) := by
  rw [antAuxGoodPrefix_def] at hπ
  have hstep := hπ.2 k
  rw [latticeDigraph_adj] at hstep
  rcases hstep with ⟨j, hfix, hadj⟩
  refine ⟨j, ⟨hfix, hadj⟩, fun j' h' ↦ ?_⟩
  exact latticeDigraph_unique_coord hloop h' ⟨hfix, hadj⟩

/-- Chosen moving walker index at step `k : Fin m` along a monotone prefix `π` in digraph `D`. -/
noncomputable def antStepMover (D : Digraph V) {N : ℕ} [NeZero N] {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin m) : Fin N := by
  classical
  exact if h : ∃ j : Fin N,
      (∀ i : Fin N, i ≠ j → π k.castSucc i = π k.succ i) ∧
        D.Adj (π k.castSucc j) (π k.succ j)
    then Classical.choose h else 0

theorem antStepMover_spec {D : Digraph V} {N : ℕ} [NeZero N] {x₀ : Fin N → V} {m : ℕ}
    {π : Fin (m + 1) → Fin N → V} (hπ : antAuxGoodPrefix D x₀ m π) (k : Fin m) :
    let j := antStepMover D π k
    (∀ i : Fin N, i ≠ j → π k.castSucc i = π k.succ i) ∧
      D.Adj (π k.castSucc j) (π k.succ j) := by
  classical
  rw [antAuxGoodPrefix_def] at hπ
  have hstep := hπ.2 k
  rw [latticeDigraph_adj] at hstep
  simp only [antStepMover, hstep, ↓reduceDIte]
  exact Classical.choose_spec hstep

theorem antStepMover_eq_of_adj {D : Digraph V} (hloop : D.IsLoopless) {N : ℕ} [NeZero N]
    {x₀ : Fin N → V} {m : ℕ} {π : Fin (m + 1) → Fin N → V} (hπ : antAuxGoodPrefix D x₀ m π)
    {k : Fin m} {j : Fin N} (hfix : ∀ i : Fin N, i ≠ j → π k.castSucc i = π k.succ i)
    (hadj : D.Adj (π k.castSucc j) (π k.succ j)) :
    j = antStepMover D π k :=
  (existsUnique_step_of_antAuxGoodPrefix hloop hπ k).unique ⟨hfix, hadj⟩
    (antStepMover_spec hπ k)

theorem antAuxGoodPrefix_succ_eq_update {D : Digraph V} {N : ℕ} [NeZero N] {x₀ : Fin N → V}
    {m : ℕ} {π : Fin (m + 1) → Fin N → V} (hπ : antAuxGoodPrefix D x₀ m π) (k : Fin m) :
    π k.succ = Function.update (π k.castSucc) (antStepMover D π k)
      (π k.succ (antStepMover D π k)) := by
  ext i
  by_cases hi : i = antStepMover D π k
  · subst hi; simp
  · rw [Function.update_of_ne hi]
    exact ((antStepMover_spec hπ k).1 i hi).symm

/-- Every walker position along `π ∈ antAuxGoodPrefix (antStopDigraph G x₀ c₀)` remains inside
`antStopVerts G x₀ c₀`. -/
theorem antAuxGoodPrefix_mem_antStopVerts {G : SimpleGraph V} {N : ℕ} [NeZero N]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin (m + 1)) (i : Fin N) :
    π k i ∈ antStopVerts G x₀ c₀ := by
  obtain ⟨r, hr⟩ := k
  induction r with
  | zero =>
    change π 0 i ∈ antStopVerts G x₀ c₀
    rw [antAuxGoodPrefix_def] at hπ
    rw [hπ.1, antStopVerts_def]
    exact Or.inl (mem_antEndSet_iff.mpr ⟨i, rfl⟩)
  | succ r ih =>
    have hr' : r < m := Nat.succ_lt_succ_iff.mp hr
    have hspec := antStepMover_spec hπ ⟨r, hr'⟩
    have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = (⟨r, hr'⟩ : Fin m).succ := rfl
    have hcast : (⟨r, hr'⟩ : Fin m).castSucc =
        (⟨r, Nat.lt_trans r.lt_succ_self hr⟩ : Fin (m + 1)) := rfl
    rw [hsucc]
    by_cases hi : i = antStepMover (antStopDigraph G x₀ c₀) π ⟨r, hr'⟩
    · subst hi
      exact ((antStopDigraph_adj G x₀ c₀ _ _).mp hspec.2).2.1
    · rw [← hspec.1 i hi, hcast]
      exact ih (Nat.lt_trans r.lt_succ_self hr)

/-- Monotonicity and sign comparison between `antLiftPrefix` and `antAuxLiftPrefix` along a
monotone path prefix `π` in `antStopDigraph G x₀ c₀`. -/
theorem antLiftPrefix_cross_properties {G : SimpleGraph V} {N : ℕ} [NeZero N]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin (m + 1)) :
    IsAntisymmCross (antLiftPrefix c₀ π k).2 ∧
      IsSupportedOnGraph G (antLiftPrefix c₀ π k).2 ∧
      (∀ u v : V, 0 < c₀ u v →
        (antLiftPrefix c₀ π k).2 u v = (antAuxLiftPrefix c₀ π k).2 u v ∧
          c₀ u v ≤ (antLiftPrefix c₀ π k).2 u v) ∧
      (∀ u v : V, c₀ u v ≤ 0 →
        (antLiftPrefix c₀ π k).2 u v ≤ c₀ u v ∧
          (antAuxLiftPrefix c₀ π k).2 u v = c₀ u v) := by
  obtain ⟨r, hr⟩ := k
  induction r with
  | zero =>
    have h0 : (⟨0, hr⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, antLiftPrefix_zero, antAuxLiftPrefix_zero]
    exact ⟨hc_anti, hc_supp, fun u v _ ↦ ⟨rfl, le_rfl⟩, fun u v _ ↦ ⟨le_rfl, rfl⟩⟩
  | succ r ih =>
    have hr' : r < m := Nat.succ_lt_succ_iff.mp hr
    obtain ⟨ih_anti, ih_supp, ih_pos, ih_nonpos⟩ := ih (Nat.lt_trans r.lt_succ_self hr)
    let rk : Fin m := ⟨r, hr'⟩
    have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = rk.succ := rfl
    have hcast : rk.castSucc = (⟨r, Nat.lt_trans r.lt_succ_self hr⟩ : Fin (m + 1)) := rfl
    have hspec := antStepMover_spec hπ rk
    set j := antStepMover (antStopDigraph G x₀ c₀) π rk
    set u₀ := π rk.castSucc j
    set v₀ := π rk.succ j
    have hadjD : (antStopDigraph G x₀ c₀).Adj u₀ v₀ := hspec.2
    have hadjD' := (antStopDigraph_adj G x₀ c₀ u₀ v₀).mp hadjD
    have hadjG : G.Adj u₀ v₀ := hadjD'.2.2.1
    have hne : u₀ ≠ v₀ := G.ne_of_adj hadjG
    have hc₀_pos : 0 < c₀ u₀ v₀ := hadjD'.2.2.2
    have hc₀_neg : c₀ v₀ u₀ < 0 := by
      have := (isAntisymmCross_def c₀).mp hc_anti u₀ v₀
      omega
    have hstepX : (antLiftPrefix c₀ π rk.succ).2 =
        antCrossUpdate (antLiftPrefix c₀ π rk.castSucc).2 u₀ v₀ := by
      rw [antLiftPrefix_succ]
      exact antStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hadjD
    have hstepY : (antAuxLiftPrefix c₀ π rk.succ).2 =
        antAuxCrossUpdate (antAuxLiftPrefix c₀ π rk.castSucc).2 u₀ v₀ := by
      rw [antAuxLiftPrefix_succ]
      exact antAuxStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hadjD
    rw [hsucc, hstepX, hstepY]
    rw [← hcast] at ih_anti ih_supp ih_pos ih_nonpos
    refine ⟨ih_anti.antCrossUpdate u₀ v₀, ih_supp.antCrossUpdate hadjG, ?_, ?_⟩
    · intro u v huv
      by_cases huv₀ : u = u₀ ∧ v = v₀
      · obtain ⟨hu, hv⟩ := huv₀
        rw [hu, hv, antCrossUpdate_self _ hne, antAuxCrossUpdate_self]
        obtain ⟨heq, hle⟩ := ih_pos u₀ v₀ hc₀_pos
        exact ⟨by omega, by omega⟩
      · by_cases hvu₀ : u = v₀ ∧ v = u₀
        · obtain ⟨hu, hv⟩ := hvu₀
          rw [hu, hv] at huv
          omega
        · rw [antCrossUpdate_other _ huv₀ hvu₀,
            antAuxCrossUpdate_of_ne _ fun hp ↦
              huv₀ ⟨(Prod.ext_iff.mp hp).1, (Prod.ext_iff.mp hp).2⟩]
          exact ih_pos u v huv
    · intro u v huv
      by_cases huv₀ : u = u₀ ∧ v = v₀
      · obtain ⟨hu, hv⟩ := huv₀
        rw [hu, hv] at huv
        omega
      · by_cases hvu₀ : u = v₀ ∧ v = u₀
        · obtain ⟨hu, hv⟩ := hvu₀
          rw [hu, hv, antCrossUpdate_symm _ hne,
            antAuxCrossUpdate_of_ne _ fun hp ↦ hne (Prod.ext_iff.mp hp).1.symm]
          obtain ⟨hle, heq⟩ := ih_nonpos v₀ u₀ (le_of_lt hc₀_neg)
          exact ⟨by omega, heq⟩
        · rw [antCrossUpdate_other _ huv₀ hvu₀,
            antAuxCrossUpdate_of_ne _ fun hp ↦
              huv₀ ⟨(Prod.ext_iff.mp hp).1, (Prod.ext_iff.mp hp).2⟩]
          exact ih_nonpos u v huv

/-- Stepwise row change of `antLiftPrefix` at vertex `v` across step `k : Fin m`. -/
theorem antLiftPrefix_step_at_vertex [DecidableEq V] {G : SimpleGraph V} {N : ℕ} [NeZero N]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (v : V) (k : Fin m) :
    let D := antStopDigraph G x₀ c₀
    let j := antStepMover D π k
    let mv := π k.castSucc j
    let ar := π k.succ j
    (mv = v → ∀ w : V, (antLiftPrefix c₀ π k.succ).2 v w =
      (antLiftPrefix c₀ π k.castSucc).2 v w + if ar = w then (1 : ℤ) else 0) ∧
    (ar = v → ∀ w : V, (antLiftPrefix c₀ π k.succ).2 v w =
      (antLiftPrefix c₀ π k.castSucc).2 v w - if mv = w then (1 : ℤ) else 0) ∧
    (mv ≠ v → ar ≠ v → ∀ w : V, (antLiftPrefix c₀ π k.succ).2 v w =
      (antLiftPrefix c₀ π k.castSucc).2 v w) := by
  classical
  intro D j mv ar
  have hspec := antStepMover_spec hπ k
  have hne : mv ≠ ar := (antStopDigraph_isLoopless G x₀ c₀).ne_of_adj hspec.2
  have hstep : (antLiftPrefix c₀ π k.succ).2 =
      antCrossUpdate (antLiftPrefix c₀ π k.castSucc).2 mv ar := by
    rw [antLiftPrefix_succ]
    exact antStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hspec.2
  rw [hstep]
  refine ⟨fun hmv w ↦ ?_, fun har w ↦ ?_, fun hmv har w ↦ ?_⟩
  · subst hmv
    by_cases hw : ar = w
    · subst hw; rw [antCrossUpdate_self _ hne, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · have h1 : ¬ (mv = mv ∧ w = ar) := fun h ↦ hw h.2.symm
      have h2 : ¬ (mv = ar ∧ w = mv) := fun h ↦ hne h.1
      rw [antCrossUpdate_other _ h1 h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), add_zero]
  · subst har
    by_cases hw : mv = w
    · subst hw; rw [antCrossUpdate_symm _ hne, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · have h1 : ¬ (ar = mv ∧ w = ar) := fun h ↦ hne h.1.symm
      have h2 : ¬ (ar = ar ∧ w = mv) := fun h ↦ hw h.2.symm
      rw [antCrossUpdate_other _ h1 h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), sub_zero]
  · have h1 : ¬ (v = mv ∧ w = ar) := fun h ↦ hmv h.1.symm
    have h2 : ¬ (v = ar ∧ w = mv) := fun h ↦ har h.1.symm
    exact antCrossUpdate_other _ h1 h2

/-- Total flow along a lifted prefix `π` in `antStopDigraph G x₀ c₀` equals the initial total
flow adjusted by the net change in walker counts at each vertex. -/
theorem antLiftPrefix_totalFlow_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) {N : ℕ}
    [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin (m + 1)) (v : V) :
    antTotalFlow G (antLiftPrefix c₀ π k).2 v =
      antTotalFlow G c₀ v +
        (∑ i : Fin N, if π 0 i = v then (1 : ℤ) else 0) -
        (∑ i : Fin N, if π k i = v then (1 : ℤ) else 0) := by
  obtain ⟨r, hr⟩ := k
  induction r with
  | zero =>
    have h0 : (⟨0, hr⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, antLiftPrefix_zero]
    ring
  | succ r ih =>
    have hr' : r < m := Nat.succ_lt_succ_iff.mp hr
    let rk : Fin m := ⟨r, hr'⟩
    have hsucc : (⟨r + 1, hr⟩ : Fin (m + 1)) = rk.succ := rfl
    have hcast : rk.castSucc = (⟨r, Nat.lt_trans r.lt_succ_self hr⟩ : Fin (m + 1)) := rfl
    have hspec := antStepMover_spec hπ rk
    set j := antStepMover (antStopDigraph G x₀ c₀) π rk
    set u₀ := π rk.castSucc j
    set w₀ := π rk.succ j
    have hadjG : G.Adj u₀ w₀ := ((antStopDigraph_adj G x₀ c₀ u₀ w₀).mp hspec.2).2.2.1
    have hstep : (antLiftPrefix c₀ π rk.succ).2 =
        antCrossUpdate (antLiftPrefix c₀ π rk.castSucc).2 u₀ w₀ := by
      rw [antLiftPrefix_succ]
      exact antStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hspec.2
    have hih : antTotalFlow G (antLiftPrefix c₀ π rk.castSucc).2 v =
        antTotalFlow G c₀ v + (∑ i : Fin N, if π 0 i = v then (1 : ℤ) else 0) -
          (∑ i : Fin N, if π rk.castSucc i = v then (1 : ℤ) else 0) := by
      simpa only [hcast] using ih (Nat.lt_trans r.lt_succ_self hr)
    rw [hsucc, hstep, antTotalFlow_antCrossUpdate G _ hadjG v, hih]
    have hupd := antAuxGoodPrefix_succ_eq_update hπ rk
    have hdiff : (∑ i : Fin N, if π rk.succ i = v then (1 : ℤ) else 0) =
        (∑ i : Fin N, if π rk.castSucc i = v then (1 : ℤ) else 0) -
          (if v = u₀ then 1 else 0) + (if v = w₀ then 1 else 0) := by
      have hterm : ∀ i : Fin N,
          (if π rk.succ i = v then (1 : ℤ) else 0) =
            (if π rk.castSucc i = v then (1 : ℤ) else 0) +
              if i = j then
                (if v = w₀ then (1 : ℤ) else 0) - (if v = u₀ then 1 else 0)
              else 0 := fun i ↦ by
        by_cases hij : i = j
        · have heq_succ : π rk.succ i = w₀ := by rw [hij]
          have heq_cast : π rk.castSucc i = u₀ := by rw [hij]
          rw [heq_succ, heq_cast, ite_eq_left_iff.mpr (fun h ↦ (h hij).elim)]
          by_cases h1 : v = w₀ <;> by_cases h2 : v = u₀ <;> simp [h1, h2, eq_comm]
        · have heq_i : π rk.succ i = π rk.castSucc i := by
            rw [hupd, Function.update_of_ne hij]
          rw [heq_i, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    linarith

/-- Flow invariant on `(x₀, c₀)` ensuring `-(N : ℤ) ≤ antTotalFlow G c_k v ≤ N` along every
monotone continuation from `(x₀, c₀)`. -/
theorem antLiftPrefix_totalFlow_mem_Icc [Fintype V] [DecidableEq V] (G : SimpleGraph V) {N : ℕ}
    [NeZero N] {x₀ x_init : Fin N → V} {c₀ : V → V → ℤ}
    (hflow : ∀ v : V, antTotalFlow G c₀ v =
      (∑ i : Fin N, if x_init i = v then (1 : ℤ) else 0) -
        ∑ i : Fin N, if x₀ i = v then (1 : ℤ) else 0)
    {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin (m + 1)) (v : V) :
    -(N : ℤ) ≤ antTotalFlow G (antLiftPrefix c₀ π k).2 v ∧
      antTotalFlow G (antLiftPrefix c₀ π k).2 v ≤ N := by
  rw [antLiftPrefix_totalFlow_eq G hπ k v, hflow v]
  have hpi0 : π 0 = x₀ := ((antAuxGoodPrefix_def _ _ _ _).mp hπ).1
  rw [hpi0]
  have h1_nonneg : 0 ≤ ∑ i : Fin N, if x_init i = v then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> omega
  have h1_le : ∑ i : Fin N, (if x_init i = v then (1 : ℤ) else 0) ≤ N := by
    calc ∑ i : Fin N, (if x_init i = v then (1 : ℤ) else 0)
        ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ = N := by simp
  have h2_nonneg : 0 ≤ ∑ i : Fin N, if π k i = v then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> omega
  have h2_le : ∑ i : Fin N, (if π k i = v then (1 : ℤ) else 0) ≤ N := by
    calc ∑ i : Fin N, (if π k i = v then (1 : ℤ) else 0)
        ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      _ = N := by simp
  omega

/-- Every vertex in `antStopVerts G x₀ c₀` has an outgoing arc in `antStopDigraph G x₀ c₀`
whenever `antEndSet x₀ ⊆ antStrongSet N c₀` and total flow satisfies the standard bounds. -/
theorem antStopDigraph_exists_adj_of_flow [Fintype V] (G : SimpleGraph V) {N : ℕ}
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) (htau : antEndSet x₀ ⊆ antStrongSet N c₀)
    (hbound : ∀ v : V, -(N : ℤ) ≤ antTotalFlow G c₀ v)
    (hnonneg : ∀ v : V, v ∉ antEndSet x₀ → 0 ≤ antTotalFlow G c₀ v)
    {v : V} (hv : v ∈ antStopVerts G x₀ c₀) :
    ∃ w : V, (antStopDigraph G x₀ c₀).Adj v w := by
  classical
  have hex_pos : ∃ w : V, G.Adj v w ∧ 0 < c₀ v w := by
    by_cases hve : v ∈ antEndSet x₀
    · obtain ⟨u, hu⟩ := (mem_antStrongSet_iff N).mp (htau hve)
      have hadju : G.Adj v u := by
        by_contra hnot
        have hc0 : c₀ v u = 0 := (isSupportedOnGraph_def G c₀).mp hc_supp v u hnot
        rw [hc0] at hu
        norm_num at hu
        omega
      by_contra hnone
      push Not at hnone
      have hall_nonpos : ∀ w ∈ G.neighborFinset v, c₀ v w ≤ 0 := fun w hw ↦
        hnone w ((G.mem_neighborFinset v w).mp hw)
      have hu_nonpos : c₀ v u ≤ 0 := hall_nonpos u ((G.mem_neighborFinset v u).mpr hadju)
      rw [abs_of_nonpos hu_nonpos] at hu
      have hcu : c₀ v u ≤ -(N + 1 : ℤ) := by omega
      have hsum_le : antTotalFlow G c₀ v ≤ c₀ v u := by
        rw [antTotalFlow_def]
        have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadju
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hrest : ∑ w ∈ (G.neighborFinset v).erase u, c₀ v w ≤ 0 :=
          Finset.sum_nonpos fun w hw ↦ hall_nonpos w (Finset.mem_of_mem_erase hw)
        omega
      have := hbound v
      omega
    · rw [antStopVerts_def] at hv
      rcases hv with hmem | ⟨_, u, hadju, hcne⟩
      · exact (hve hmem).elim
      · by_contra hnone
        push Not at hnone
        have hall_nonpos : ∀ w ∈ G.neighborFinset v, c₀ v w ≤ 0 := fun w hw ↦
          hnone w ((G.mem_neighborFinset v w).mp hw)
        have hu_nonpos : c₀ v u ≤ 0 := hall_nonpos u ((G.mem_neighborFinset v u).mpr hadju)
        have hcu : c₀ v u < 0 := by omega
        have hsum_neg : antTotalFlow G c₀ v < 0 := by
          rw [antTotalFlow_def]
          have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadju
          rw [← Finset.add_sum_erase _ _ hu_mem]
          have hrest : ∑ w ∈ (G.neighborFinset v).erase u, c₀ v w ≤ 0 :=
            Finset.sum_nonpos fun w hw ↦ hall_nonpos w (Finset.mem_of_mem_erase hw)
          omega
        have := hnonneg v hve
        omega
  obtain ⟨w, hadjvw, hpos⟩ := hex_pos
  have hw_mem : w ∈ antStopVerts G x₀ c₀ := by
    rw [antStopVerts_eq_union]
    exact Or.inr ⟨v, hadjvw.symm, by rw [(isAntisymmCross_def c₀).mp hc_anti w v]; omega⟩
  exact ⟨w, (antStopDigraph_adj G x₀ c₀ v w).mpr ⟨hv, hw_mem, hadjvw, hpos⟩⟩

end PrefixLifting

/-! ### Exact Factorization and Universal Bound $\le 1$ -/

section RadonNikodymFormula

variable {V : Type*}

/-- Degree-indexed vector $(c(v, w))_{w \sim_G v}$ used to evaluate $\Upsilon^\pm$ at vertex `v`.
-/
noncomputable def neighborSignVec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → ℤ) (v : V) : Fin (G.degree v) → ℤ :=
  fun i ↦ c v ((G.neighborFinset v).equivFin.symm i).1

theorem neighborSignVec_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → ℤ) (v : V) (i : Fin (G.degree v)) :
    neighborSignVec G c v i = c v ((G.neighborFinset v).equivFin.symm i).1 := by rfl

theorem upsilonPlus_neighborSignVec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W₁ : ℕ → ℝ) (c : V → V → ℤ) (v : V) :
    upsilonPlus W₁ (neighborSignVec G c v) =
      ∑ w ∈ G.neighborFinset v, if 0 < c v w then W₁ (c v w).toNat else 0 := by
  let e := (G.neighborFinset v).equivFin
  rw [upsilonPlus_def]
  have hdeg_card : (G.neighborFinset v).card = G.degree v :=
    G.card_neighborFinset_eq_degree v
  have h1 : (∑ i : Fin (G.degree v), if 0 < neighborSignVec G c v i then
        W₁ (neighborSignVec G c v i).toNat else 0) =
      ∑ i : Fin (G.neighborFinset v).card,
        if 0 < c v (e.symm i).1 then W₁ (c v (e.symm i).1).toNat else 0 := by
    refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg_card.symm i)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.cast hdeg_card j, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by rfl)
  rw [h1]
  calc ∑ i : Fin (G.neighborFinset v).card,
        (if 0 < c v (e.symm i).1 then W₁ (c v (e.symm i).1).toNat else 0)
      = ∑ x : G.neighborFinset v, (if 0 < c v x.1 then W₁ (c v x.1).toNat else 0) :=
        Equiv.sum_comp e.symm (fun x : G.neighborFinset v ↦
          if 0 < c v x.1 then W₁ (c v x.1).toNat else 0)
    _ = ∑ w ∈ G.neighborFinset v, if 0 < c v w then W₁ (c v w).toNat else 0 :=
        Finset.sum_coe_sort (G.neighborFinset v) (fun w ↦
          if 0 < c v w then W₁ (c v w).toNat else 0)

theorem upsilonMinus_neighborSignVec [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W₂ : ℕ → ℝ) (c : V → V → ℤ) (v : V) :
    upsilonMinus W₂ (neighborSignVec G c v) =
      ∑ w ∈ G.neighborFinset v, if c v w ≤ 0 then W₂ (-c v w).toNat else 0 := by
  let e := (G.neighborFinset v).equivFin
  rw [upsilonMinus_def]
  have hdeg_card : (G.neighborFinset v).card = G.degree v :=
    G.card_neighborFinset_eq_degree v
  have h1 : (∑ i : Fin (G.degree v), if neighborSignVec G c v i ≤ 0 then
        W₂ (-neighborSignVec G c v i).toNat else 0) =
      ∑ i : Fin (G.neighborFinset v).card,
        if c v (e.symm i).1 ≤ 0 then W₂ (-c v (e.symm i).1).toNat else 0 := by
    refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg_card.symm i)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.cast hdeg_card j, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by rfl)
  rw [h1]
  calc ∑ i : Fin (G.neighborFinset v).card,
        (if c v (e.symm i).1 ≤ 0 then W₂ (-c v (e.symm i).1).toNat else 0)
      = ∑ x : G.neighborFinset v, (if c v x.1 ≤ 0 then W₂ (-c v x.1).toNat else 0) :=
        Equiv.sum_comp e.symm (fun x : G.neighborFinset v ↦
          if c v x.1 ≤ 0 then W₂ (-c v x.1).toNat else 0)
    _ = ∑ w ∈ G.neighborFinset v, if c v w ≤ 0 then W₂ (-c v w).toNat else 0 :=
        Finset.sum_coe_sort (G.neighborFinset v) (fun w ↦
          if c v w ≤ 0 then W₂ (-c v w).toNat else 0)

theorem upsilonPlus_add_upsilonMinus_eq_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W₁ W₂ : ℕ → ℝ) (c : V → V → ℤ) (v : V) :
    upsilonPlus W₁ (neighborSignVec G c v) + upsilonMinus W₂ (neighborSignVec G c v) =
      ∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (c v w) := by
  rw [upsilonPlus_neighborSignVec, upsilonMinus_neighborSignVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : 0 < c v w
  · simp [hw, not_le.mpr hw, antSignedWeight_of_pos]
  · have hle : c v w ≤ 0 := not_lt.mp hw
    simp [hw, hle, antSignedWeight_of_nonpos]

private lemma map_first_coord_prefix_singleton [Finite V] {N : ℕ} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (μ : Measure (ℕ → (Fin N → V) × (V → V → ℤ)))
    (m : ℕ) (π : Fin (m + 1) → Fin N → V)
    (w₀ : Fin (m + 1) → (Fin N → V) × (V → V → ℤ))
    (hw₀ : (fun k ↦ (w₀ k).1) = π)
    (hzero : ∀ w : Fin (m + 1) → (Fin N → V) × (V → V → ℤ),
      (fun k ↦ (w k).1) = π → w ≠ w₀ →
      (μ.map fun ω (k : Fin (m + 1)) ↦ ω k.1) {w} = 0) :
    (μ.map fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} =
      (μ.map fun ω (k : Fin (m + 1)) ↦ ω k.1) {w₀} := by
  let S := Fin (m + 1) → (Fin N → V) × (V → V → ℤ)
  let T := Fin (m + 1) → Fin N → V
  let proj : S → T := fun w k ↦ (w k).1
  let ν := μ.map fun ω (k : Fin (m + 1)) ↦ ω k.1
  have hproj_meas : Measurable proj := measurable_of_countable proj
  have hpref_meas : Measurable (fun (ω : ℕ → (Fin N → V) × (V → V → ℤ)) (k : Fin (m + 1)) ↦
      ω k.1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hcomp : (fun (ω : ℕ → (Fin N → V) × (V → V → ℤ)) (k : Fin (m + 1)) ↦ (ω k.1).1) =
      proj ∘ (fun ω (k : Fin (m + 1)) ↦ ω k.1) := rfl
  rw [hcomp, ← Measure.map_map hproj_meas hpref_meas,
    Measure.map_apply hproj_meas (measurableSet_singleton π)]
  have hw₀_mem : w₀ ∈ proj ⁻¹' {π} := hw₀
  have hsplit : proj ⁻¹' {π} = {w₀} ∪ (proj ⁻¹' {π} \ {w₀}) := by
    rw [← Set.insert_eq, Set.insert_sdiff_self_of_mem hw₀_mem]
  have hdisj : Disjoint {w₀} (proj ⁻¹' {π} \ {w₀}) :=
    Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
  have hdiff : ν (proj ⁻¹' {π} \ {w₀}) = 0 := by
    rw [← Set.biUnion_of_singleton (proj ⁻¹' {π} \ {w₀}),
      measure_biUnion_null_iff (Set.to_countable _)]
    intro w hw
    exact hzero w hw.1 hw.2
  rw [hsplit, measure_union hdisj MeasurableSet.of_discrete, hdiff, add_zero]

private lemma antLiftPrefix_fst {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin (m + 1)) :
    (antLiftPrefix c₀ π k).1 = π k := by
  induction k using Fin.inductionOn with
  | zero => rw [antLiftPrefix_zero]
  | succ k _ => rw [antLiftPrefix_succ]

private lemma antAuxLiftPrefix_fst {N : ℕ} (c₀ : V → V → ℤ) {m : ℕ}
    (π : Fin (m + 1) → Fin N → V) (k : Fin (m + 1)) :
    (antAuxLiftPrefix c₀ π k).1 = π k := by
  induction k using Fin.inductionOn with
  | zero => rw [antAuxLiftPrefix_zero]
  | succ k _ => rw [antAuxLiftPrefix_succ]

private lemma antLaw_prefix_eq_lift [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) :
    ((antLaw G hdeg N W₁ W₂ hW₁ hW₂ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} =
      ∏ k : Fin m, antKernel G hdeg N W₁ W₂ hW₁ hW₂ (antLiftPrefix c₀ π k.castSucc)
        {antLiftPrefix c₀ π k.succ} := by
  let _ := Fintype.ofFinite V
  let D := antStopDigraph G x₀ c₀
  have hw₀ : (fun k ↦ (antLiftPrefix c₀ π k).1) = π := funext (antLiftPrefix_fst c₀ π)
  rw [map_first_coord_prefix_singleton _ m π (antLiftPrefix c₀ π) hw₀]
  · rw [antLaw_def, markovChainLaw_map_prefix_apply_singleton]
    have h0 : antLiftPrefix c₀ π 0 = (x₀, c₀) := by
      rw [antLiftPrefix_zero, ((antAuxGoodPrefix_def D x₀ m π).mp hπ).1]
    rw [h0, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul]
  · intro w hw_proj hne
    rw [antLaw_def, markovChainLaw_map_prefix_apply_singleton]
    by_cases hw0 : w 0 = (x₀, c₀)
    · have hdiff : ∃ r : ℕ, ∃ hr : r < m + 1, w ⟨r, hr⟩ ≠ antLiftPrefix c₀ π ⟨r, hr⟩ := by
        by_contra hall
        push Not at hall
        apply hne
        funext k
        exact hall k.1 k.2
      have hbad : ∃ k : Fin m,
          antKernel G hdeg N W₁ W₂ hW₁ hW₂ (w k.castSucc) {w k.succ} = 0 := by
        classical
        let rmin := Nat.find hdiff
        obtain ⟨hrmin, hne_rmin⟩ := Nat.find_spec hdiff
        have hr0 : 0 < rmin := by
          by_contra hr0'
          have hr_eq : rmin = 0 := Nat.eq_zero_of_not_pos hr0'
          apply hne_rmin
          have heq0 : (⟨rmin, hrmin⟩ : Fin (m + 1)) = 0 := Fin.ext hr_eq
          rw [heq0, hw0, antLiftPrefix_zero, ((antAuxGoodPrefix_def D x₀ m π).mp hπ).1]
        have hm1 : rmin - 1 < m := by omega
        let k0 : Fin m := ⟨rmin - 1, hm1⟩
        have hm1_cast : k0.castSucc = ⟨rmin - 1, Nat.lt_trans hm1 (Nat.lt_succ_self m)⟩ := rfl
        have hm1_succ : k0.succ = ⟨rmin, hrmin⟩ := by ext; simp [k0]; omega
        have hprev : w k0.castSucc = antLiftPrefix c₀ π k0.castSucc := by
          by_contra hcontra
          exact Nat.find_min hdiff (by omega : rmin - 1 < rmin)
            ⟨Nat.lt_trans hm1 (Nat.lt_succ_self m), by simpa [hm1_cast] using hcontra⟩
        refine ⟨k0, antKernel_apply_eq_zero G hdeg N W₁ W₂ hW₁ hW₂ fun j u hadj heq ↦ ?_⟩
        have hspec := antStepMover_spec hπ k0
        set j₀ := antStepMover D π k0
        have hadjG : G.Adj (π k0.castSucc j₀) (π k0.succ j₀) :=
          ((antStopDigraph_adj G x₀ c₀ _ _).mp hspec.2).2.2.1
        have hne₀ : π k0.castSucc j₀ ≠ π k0.succ j₀ := G.ne_of_adj hadjG
        have hj_eq : j = j₀ := by
          by_contra hj_ne
          have hf1 := congrFun (congrFun hw_proj k0.succ) j₀
          have hf2 := congrFun (Prod.ext_iff.mp heq).1 j₀
          rw [hf2, hprev] at hf1
          change Function.update (antLiftPrefix c₀ π k0.castSucc).1 j u j₀ =
            π k0.succ j₀ at hf1
          rw [Function.update_of_ne (Ne.symm hj_ne), antLiftPrefix_fst] at hf1
          exact hne₀ hf1
        have hu_eq : u = π k0.succ j₀ := by
          have hf1 := congrFun (congrFun hw_proj k0.succ) j₀
          have hf2 := congrFun (Prod.ext_iff.mp heq).1 j₀
          rw [hf2, hj_eq] at hf1
          simpa only [Function.update_self] using hf1
        apply hne_rmin
        rw [← hm1_succ, heq, hj_eq, hu_eq, hprev, antLiftPrefix_succ]
        refine Prod.ext ?_ ?_
        · rw [antLiftPrefix_fst]
          exact (antAuxGoodPrefix_succ_eq_update hπ k0).symm
        · rw [antLiftPrefix_fst]
          exact (antStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _
            hspec.1 hspec.2).symm
      obtain ⟨k, hk⟩ := hbad
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
    · simp [Measure.dirac_apply', Ne.symm hw0]

private lemma antAuxLaw_prefix_eq_lift [Finite V] (G : SimpleGraph V) {N : ℕ} [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (h_out : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) :
    ((antAuxLaw (antStopDigraph G x₀ c₀) N W₁ hW₁ (x₀, c₀)).map
        fun ω (k : Fin (m + 1)) ↦ (ω k.1).1) {π} =
      ∏ k : Fin m, antAuxKernel (antStopDigraph G x₀ c₀) N W₁ hW₁
        (antAuxLiftPrefix c₀ π k.castSucc) {antAuxLiftPrefix c₀ π k.succ} := by
  let _ := Fintype.ofFinite V
  let D := antStopDigraph G x₀ c₀
  have hw₀ : (fun k ↦ (antAuxLiftPrefix c₀ π k).1) = π := funext (antAuxLiftPrefix_fst c₀ π)
  rw [map_first_coord_prefix_singleton _ m π (antAuxLiftPrefix c₀ π) hw₀]
  · rw [antAuxLaw_def, markovChainLaw_map_prefix_apply_singleton]
    have h0 : antAuxLiftPrefix c₀ π 0 = (x₀, c₀) := by
      rw [antAuxLiftPrefix_zero, ((antAuxGoodPrefix_def D x₀ m π).mp hπ).1]
    rw [h0, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul]
  · intro w hw_proj hne
    rw [antAuxLaw_def, markovChainLaw_map_prefix_apply_singleton]
    by_cases hw0 : w 0 = (x₀, c₀)
    · have hdiff : ∃ r : ℕ, ∃ hr : r < m + 1, w ⟨r, hr⟩ ≠ antAuxLiftPrefix c₀ π ⟨r, hr⟩ := by
        by_contra hall
        push Not at hall
        apply hne
        funext k
        exact hall k.1 k.2
      have hbad : ∃ k : Fin m,
          antAuxKernel D N W₁ hW₁ (w k.castSucc) {w k.succ} = 0 := by
        classical
        let rmin := Nat.find hdiff
        obtain ⟨hrmin, hne_rmin⟩ := Nat.find_spec hdiff
        have hr0 : 0 < rmin := by
          by_contra hr0'
          have hr_eq : rmin = 0 := Nat.eq_zero_of_not_pos hr0'
          apply hne_rmin
          have heq0 : (⟨rmin, hrmin⟩ : Fin (m + 1)) = 0 := Fin.ext hr_eq
          rw [heq0, hw0, antAuxLiftPrefix_zero, ((antAuxGoodPrefix_def D x₀ m π).mp hπ).1]
        have hm1 : rmin - 1 < m := by omega
        let k0 : Fin m := ⟨rmin - 1, hm1⟩
        have hm1_cast : k0.castSucc = ⟨rmin - 1, Nat.lt_trans hm1 (Nat.lt_succ_self m)⟩ := rfl
        have hm1_succ : k0.succ = ⟨rmin, hrmin⟩ := by ext; simp [k0]; omega
        have hprev : w k0.castSucc = antAuxLiftPrefix c₀ π k0.castSucc := by
          by_contra hcontra
          exact Nat.find_min hdiff (by omega : rmin - 1 < rmin)
            ⟨Nat.lt_trans hm1 (Nat.lt_succ_self m), by simpa [hm1_cast] using hcontra⟩
        have hout : ∀ j : Fin N, ∃ u : V, D.Adj ((w k0.castSucc).1 j) u := fun j ↦ by
          rw [hprev, antAuxLiftPrefix_fst]
          exact h_out _ (antAuxGoodPrefix_mem_antStopVerts hπ _ j)
        refine ⟨k0, antAuxKernel_apply_eq_zero D N W₁ hW₁ hout fun j u hadj heq ↦ ?_⟩
        have hspec := antStepMover_spec hπ k0
        set j₀ := antStepMover D π k0
        have hne₀ : π k0.castSucc j₀ ≠ π k0.succ j₀ :=
          (antStopDigraph_isLoopless G x₀ c₀).ne_of_adj hspec.2
        have hj_eq : j = j₀ := by
          by_contra hj_ne
          have hf1 := congrFun (congrFun hw_proj k0.succ) j₀
          have hf2 := congrFun (Prod.ext_iff.mp heq).1 j₀
          rw [hf2, hprev] at hf1
          change Function.update (antAuxLiftPrefix c₀ π k0.castSucc).1 j u j₀ =
            π k0.succ j₀ at hf1
          rw [Function.update_of_ne (Ne.symm hj_ne), antAuxLiftPrefix_fst] at hf1
          exact hne₀ hf1
        have hu_eq : u = π k0.succ j₀ := by
          have hf1 := congrFun (congrFun hw_proj k0.succ) j₀
          have hf2 := congrFun (Prod.ext_iff.mp heq).1 j₀
          rw [hf2, hj_eq] at hf1
          simpa only [Function.update_self] using hf1
        apply hne_rmin
        rw [← hm1_succ, heq, hj_eq, hu_eq, hprev, antAuxLiftPrefix_succ]
        refine Prod.ext ?_ ?_
        · rw [antAuxLiftPrefix_fst]
          exact (antAuxGoodPrefix_succ_eq_update hπ k0).symm
        · rw [antAuxLiftPrefix_fst]
          exact (antAuxStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _
            hspec.1 hspec.2).symm
      obtain ⟨k, hk⟩ := hbad
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
    · simp [Measure.dirac_apply', Ne.symm hw0]

/-- Stepwise ratio identity between `antKernel` and `antAuxKernel` along `π` in
`antStopDigraph G x₀ c₀`. -/
private lemma step_prob_ratio_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin m) :
    let D := antStopDigraph G x₀ c₀
    let j := antStepMover D π k
    let v := π k.castSucc j
    let cX := (antLiftPrefix c₀ π k.castSucc).2
    0 < (antAuxKernel D N W₁ hW₁ (antAuxLiftPrefix c₀ π k.castSucc)
        {antAuxLiftPrefix c₀ π k.succ}).toReal ∧
      (antKernel G hdeg N W₁ W₂ hW₁ hW₂ (antLiftPrefix c₀ π k.castSucc)
          {antLiftPrefix c₀ π k.succ}).toReal /
        (antAuxKernel D N W₁ hW₁ (antAuxLiftPrefix c₀ π k.castSucc)
          {antAuxLiftPrefix c₀ π k.succ}).toReal =
        upsilonPlus W₁ (neighborSignVec G cX v) /
          (upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v)) := by
  classical
  intro D j v cX
  set cY := (antAuxLiftPrefix c₀ π k.castSucc).2
  have hspec := antStepMover_spec hπ k
  have hadjD : D.Adj v (π k.succ j) := hspec.2
  have hadjD' := (antStopDigraph_adj G x₀ c₀ v (π k.succ j)).mp hadjD
  have hadjG : G.Adj v (π k.succ j) := hadjD'.2.2.1
  have hc₀_pos : 0 < c₀ v (π k.succ j) := hadjD'.2.2.2
  have hprop := antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc
  obtain ⟨_, _, hpos, hnonpos⟩ := hprop
  have hvX : (antLiftPrefix c₀ π k.castSucc).1 j = v := by rw [antLiftPrefix_fst]
  have hvY : (antAuxLiftPrefix c₀ π k.castSucc).1 j = v := by rw [antAuxLiftPrefix_fst]
  have hsuccX : antLiftPrefix c₀ π k.succ =
      (Function.update (antLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antCrossUpdate cX ((antLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)) := by
    rw [antLiftPrefix_succ, hvX]
    exact Prod.ext (by rw [antLiftPrefix_fst]; exact antAuxGoodPrefix_succ_eq_update hπ k)
      (antStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hspec.2)
  have hsuccY : antAuxLiftPrefix c₀ π k.succ =
      (Function.update (antAuxLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antAuxCrossUpdate cY ((antAuxLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)) := by
    rw [antAuxLiftPrefix_succ, hvY]
    exact Prod.ext (by rw [antAuxLiftPrefix_fst]; exact antAuxGoodPrefix_succ_eq_update hπ k)
      (antAuxStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hspec.2)
  rw [hsuccX, hsuccY]
  have hkX := antKernel_apply_step G hdeg N W₁ W₂ hW₁ hW₂ (antLiftPrefix c₀ π k.castSucc)
    (j := j) (u := π k.succ j) (by simpa [hvX] using hadjG)
  have hkY := antAuxKernel_apply_step D (antStopDigraph_isLoopless G x₀ c₀) N W₁ hW₁
    (antAuxLiftPrefix c₀ π k.castSucc) (j := j) (u := π k.succ j) (by simpa [hvY] using hadjD)
  have hfilt_eq : Finset.univ.filter (fun w : V ↦ D.Adj v w) =
      (G.neighborFinset v).filter (fun w ↦ 0 < cX v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
    constructor
    · intro hwD
      have hwD' := (antStopDigraph_adj G x₀ c₀ v w).mp hwD
      refine ⟨hwD'.2.2.1, ?_⟩
      have hle := (hpos v w hwD'.2.2.2).2
      change c₀ v w ≤ cX v w at hle
      omega
    · rintro ⟨hwG, hwpos⟩
      have hc₀_w : 0 < c₀ v w := by
        by_contra hle
        have hle' := (hnonpos v w (not_lt.mp hle)).1
        change cX v w ≤ c₀ v w at hle'
        omega
      have hw_mem : w ∈ antStopVerts G x₀ c₀ := by
        rw [antStopVerts_eq_union]
        exact Or.inr ⟨v, hwG.symm, by rw [(isAntisymmCross_def c₀).mp hc_anti w v]; omega⟩
      exact (antStopDigraph_adj G x₀ c₀ v w).mpr ⟨hadjD'.1, hw_mem, hwG, hc₀_w⟩
  have hdenY_eq : (∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj v w), W₁ (cY v w).toNat) =
      upsilonPlus W₁ (neighborSignVec G cX v) := by
    rw [hfilt_eq, upsilonPlus_neighborSignVec, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwpos := (Finset.mem_filter.mp hw).2
    have hc₀_w : 0 < c₀ v w := by
      by_contra hle
      have hle' := (hnonpos v w (not_lt.mp hle)).1
      change cX v w ≤ c₀ v w at hle'
      omega
    have heq := (hpos v w hc₀_w).1
    change cX v w = cY v w at heq
    rw [heq]
  have hw_posX : 0 < cX v (π k.succ j) := by
    have hle := (hpos v (π k.succ j) hc₀_pos).2
    change c₀ v (π k.succ j) ≤ cX v (π k.succ j) at hle
    omega
  have hnum_eq : antSignedWeight W₁ W₂ (cX v (π k.succ j)) = W₁ (cY v (π k.succ j)).toNat := by
    rw [antSignedWeight_of_pos _ _ hw_posX]
    have heq := (hpos v (π k.succ j) hc₀_pos).1
    change cX v (π k.succ j) = cY v (π k.succ j) at heq
    rw [heq]
  have hup_pos : 0 < upsilonPlus W₁ (neighborSignVec G cX v) := by
    rw [← hdenY_eq]
    exact Finset.sum_pos (fun w _ ↦ hW₁ _)
      ⟨π k.succ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjD⟩⟩
  have hdenX_eq : (∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w)) =
      upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v) :=
    (upsilonPlus_add_upsilonMinus_eq_sum G W₁ W₂ cX v).symm
  have hdenX_pos : 0 < upsilonPlus W₁ (neighborSignVec G cX v) +
      upsilonMinus W₂ (neighborSignVec G cX v) := by
    rw [← hdenX_eq]
    exact Finset.sum_pos (fun w _ ↦ antSignedWeight_pos hW₁ hW₂ _)
      ⟨π k.succ j, (G.mem_neighborFinset v _).mpr hadjG⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hW_pos : 0 < W₁ (cY v (π k.succ j)).toNat := hW₁ _
  have hY_real : (antAuxKernel D N W₁ hW₁ (antAuxLiftPrefix c₀ π k.castSucc)
      {(Function.update (antAuxLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antAuxCrossUpdate cY ((antAuxLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j))}).toReal =
      (1 / (N : ℝ)) * (W₁ (cY v (π k.succ j)).toNat /
        upsilonPlus W₁ (neighborSignVec G cX v)) := by
    rw [hkY]
    have hnumY : (antAuxLiftPrefix c₀ π k.castSucc).2 ((antAuxLiftPrefix c₀ π k.castSucc).1 j)
        (π k.succ j) = cY v (π k.succ j) := by rw [hvY]
    have hdenY : (∑ w ∈ Finset.univ.filter
        (fun w : V ↦ D.Adj ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w),
        W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
          ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w).toNat) =
        upsilonPlus W₁ (neighborSignVec G cX v) := by
      rw [hvY]; exact hdenY_eq
    have hcongr_val : (1 / (N : ℝ)) * (W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
        ((antAuxLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)).toNat /
        ∑ w ∈ Finset.univ.filter (fun w : V ↦ D.Adj ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w),
          W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
            ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w).toNat) =
        (1 / (N : ℝ)) * (W₁ (cY v (π k.succ j)).toNat /
          upsilonPlus W₁ (neighborSignVec G cX v)) := by
      rw [hnumY, hdenY]
    rw [hcongr_val]
    exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (div_nonneg hW_pos.le hup_pos.le))
  have hX_real : (antKernel G hdeg N W₁ W₂ hW₁ hW₂ (antLiftPrefix c₀ π k.castSucc)
      {(Function.update (antLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antCrossUpdate cX ((antLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j))}).toReal =
      (1 / (N : ℝ)) * (W₁ (cY v (π k.succ j)).toNat /
        (upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v))) := by
    have h1 : antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
        ((antLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)) =
        W₁ (cY v (π k.succ j)).toNat := by
      rw [hvX]; exact hnum_eq
    have hden_eq_real : ∀ [inst : Fintype ↑(G.neighborSet ((antLiftPrefix c₀ π k.castSucc).1 j))],
        (@Finset.sum V ℝ _ (G.neighborFinset ((antLiftPrefix c₀ π k.castSucc).1 j))
          fun w ↦ antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
            ((antLiftPrefix c₀ π k.castSucc).1 j) w)) =
        upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v) := by
      intro _
      calc _ = ∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w) := by
              refine Finset.sum_congr ?_ (fun w _ ↦ ?_)
              · ext w; simp [hvX, SimpleGraph.mem_neighborFinset]
              · exact congrArg (antSignedWeight W₁ W₂) (congrFun (congrArg _ hvX) w)
        _ = _ := hdenX_eq
    change (((antKernel G hdeg N W₁ W₂ hW₁ hW₂) (antLiftPrefix c₀ π k.castSucc))
      {(Function.update (antLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antCrossUpdate (antLiftPrefix c₀ π k.castSucc).2
          ((antLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j))}).toReal = _
    rw [hkX, h1]
    refine (congrArg ENNReal.toReal (congrArg (fun d ↦ ENNReal.ofReal ((1 / (N : ℝ)) *
        (W₁ (cY v (π k.succ j)).toNat / d))) ?_)).trans
      (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (div_nonneg hW_pos.le hdenX_pos.le)))
    exact (Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset])
      fun _ _ ↦ rfl).trans hden_eq_real
  rw [hY_real, hX_real]
  refine ⟨mul_pos (by positivity) (div_pos hW_pos hup_pos), ?_⟩
  field_simp [hNpos.ne', hW_pos.ne', hup_pos.ne', hdenX_pos.ne']

/-- Exact finite-horizon Radon--Nikodym factorization (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1346--1348) along any monotone path prefix `π ∈ A^↑(D(x₀, c₀))`. -/
theorem antRnRatio_eq_prod [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀)
    (h_out : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (m : ℕ) {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) :
    let D := antStopDigraph G x₀ c₀
    antRnRatio G hdeg D N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π =
      ∏ k : Fin m,
        let v := π k.castSucc (antStepMover D π k)
        let cX := (antLiftPrefix c₀ π k.castSucc).2
        (∑ w ∈ G.neighborFinset v, if 0 < cX v w then W₁ (cX v w).toNat else 0) /
          (∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w)) := by
  intro D
  rw [antRnRatio_def, Measure.real_def, Measure.real_def,
    antLaw_prefix_eq_lift G hdeg N W₁ W₂ hW₁ hW₂ hπ,
    antAuxLaw_prefix_eq_lift G W₁ hW₁ h_out hπ,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hr := (step_prob_ratio_eq G hdeg N W₁ W₂ hW₁ hW₂ hc_anti hc_supp hπ k).2
  rw [hr, upsilonPlus_add_upsilonMinus_eq_sum, upsilonPlus_neighborSignVec]

/-- Along any monotone prefix `π`, the auxiliary path law assigns strictly positive probability to
`{π}` (`0 < ℙ(Y_0^m = π_0^m)`). -/
theorem antAuxLaw_prefix_real_pos [Finite V] (G : SimpleGraph V) (N : ℕ) [NeZero N]
    (W₁ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (h_out : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (m : ℕ) {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) :
    0 < ((antAuxLaw (antStopDigraph G x₀ c₀) N W₁ hW₁ (x₀, c₀)).map
      fun ω (k : Fin (m + 1)) ↦ (ω k.1).1).real {π} := by
  classical
  let _ := Fintype.ofFinite V
  let D := antStopDigraph G x₀ c₀
  rw [Measure.real_def, antAuxLaw_prefix_eq_lift G W₁ hW₁ h_out hπ, ENNReal.toReal_prod]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hspec := antStepMover_spec hπ k
  set j := antStepMover D π k
  set v := π k.castSucc j
  set cY := (antAuxLiftPrefix c₀ π k.castSucc).2
  have hadjD : D.Adj v (π k.succ j) := hspec.2
  have hvY : (antAuxLiftPrefix c₀ π k.castSucc).1 j = v := by rw [antAuxLiftPrefix_fst]
  have hsuccY : antAuxLiftPrefix c₀ π k.succ =
      (Function.update (antAuxLiftPrefix c₀ π k.castSucc).1 j (π k.succ j),
        antAuxCrossUpdate cY ((antAuxLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)) := by
    rw [antAuxLiftPrefix_succ, hvY]
    exact Prod.ext (by rw [antAuxLiftPrefix_fst]; exact antAuxGoodPrefix_succ_eq_update hπ k)
      (antAuxStepCrossUpdate_eq_of_adj (antStopDigraph_isLoopless G x₀ c₀) _ hspec.1 hspec.2)
  rw [hsuccY, antAuxKernel_apply_step D (antStopDigraph_isLoopless G x₀ c₀) N W₁ hW₁
    (antAuxLiftPrefix c₀ π k.castSucc) (j := j) (u := π k.succ j) (by simpa [hvY] using hadjD)]
  have hden_pos : 0 < ∑ w ∈ Finset.univ.filter
      (fun w : V ↦ D.Adj ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w),
      W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
        ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w).toNat :=
    Finset.sum_pos (fun w _ ↦ hW₁ _)
      ⟨π k.succ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hvY] using hadjD⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpos_term : 0 < (1 / (N : ℝ)) *
      (W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
          ((antAuxLiftPrefix c₀ π k.castSucc).1 j) (π k.succ j)).toNat /
        ∑ w ∈ Finset.univ.filter
          (fun w : V ↦ D.Adj ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w),
          W₁ ((antAuxLiftPrefix c₀ π k.castSucc).2
            ((antAuxLiftPrefix c₀ π k.castSucc).1 j) w).toNat) :=
    mul_pos (by positivity) (div_pos (hW₁ _) hden_pos)
  rw [ENNReal.toReal_ofReal hpos_term.le]
  exact hpos_term

/-- Universal upper bound $\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m) \le 1$ along any monotone path prefix
$\pi_0^m \in \mathcal{A}^\uparrow(D(x_0, c_0))$. -/
theorem antRnRatio_le_one [Finite V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀)
    (h_out : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    (m : ℕ) {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) :
    antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π ≤ 1 := by
  classical
  let _ := Fintype.ofFinite V
  rw [antRnRatio_eq_prod G hdeg N W₁ W₂ hW₁ hW₂ hc_anti hc_supp h_out m hπ]
  have hterm_le : ∀ k : Fin m,
      (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)),
          if 0 < (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w
          then W₁ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w).toNat
          else 0) /
        (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)),
          antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w)) ≤ 1 := by
    intro k
    let v := π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)
    let cX := (antLiftPrefix c₀ π k.castSucc).2
    have hspec := antStepMover_spec hπ k
    have hadjG : G.Adj v (π k.succ (antStepMover (antStopDigraph G x₀ c₀) π k)) :=
      ((antStopDigraph_adj G x₀ c₀ _ _).mp hspec.2).2.2.1
    have hden_pos : 0 < ∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w) :=
      Finset.sum_pos (fun w _ ↦ antSignedWeight_pos hW₁ hW₂ _)
        ⟨_, (G.mem_neighborFinset v _).mpr hadjG⟩
    refine div_le_one_of_le₀ (Finset.sum_le_sum fun w _ ↦ ?_) hden_pos.le
    by_cases hw : 0 < cX v w
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), antSignedWeight_of_pos _ _ hw]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
      exact (antSignedWeight_pos hW₁ hW₂ _).le
  have hterm_nn : ∀ k : Fin m,
      0 ≤ (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)),
          if 0 < (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w
          then W₁ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w).toNat
          else 0) /
        (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)),
          antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)) w)) := by
    intro k
    refine div_nonneg (Finset.sum_nonneg fun w _ ↦ ?_) (Finset.sum_nonneg fun w _ ↦ ?_)
    · split_ifs
      · exact (hW₁ _).le
      · exact le_rfl
    · exact (antSignedWeight_pos hW₁ hW₂ _).le
  exact Finset.prod_le_one₀ (fun k _ ↦ hterm_nn k) (fun k _ ↦ hterm_le k)

end RadonNikodymFormula

end Papers.arxiv_2105_00880
