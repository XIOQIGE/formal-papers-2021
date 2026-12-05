module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Nader Meskin, Usman A. Khan, "Simultaneous Distributed
   Estimation and Attack Detection/Isolation in Social Networks: Structural Observability,
   Kronecker-Product Network, and Chi-Square Detector", arXiv:2105.10639 (v1),
   https://arxiv.org/abs/2105.10639. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.StructuralObservability
public import PaperLib.Optimization.Control.Controllability.LinObservability
public import PaperLib.Optimization.Control.Controllability.KroneckerObservability
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Social-Network Dynamics, Structural Observability, and Kronecker-Product Sensor Networks

Formalizes Section 2 (`\label{sec_prob}`), Lemma 1 (`\label{lem_scc}`), Lemma 2
(`\label{lem_kron}`), and the Section 4 (`\label{sec_sim}`, Figure 1 `fig_net.pdf`) $10$-vertex
social network / $4$-sensor cycle benchmark of Doostmohammadian, Charalambous, Shafie-khah,
Meskin, and Khan (`arXiv:2105.10639v1`) under standard Lean axioms, reusing
`Matrix.IsSupportedOnDigraph`, `Digraph.IsStructurallyFullRank`, `Matrix.sensedVertices`,
`Matrix.IsStructurallyObservable`, `Digraph.kroneckerProd`, and `Matrix.rowStochastic`.

## Source correspondence (`social_attack_1.tex`, v1)

- Sec. 2, Eq. (1)–(2) (`\label{eq_sys1}`, `\label{eq_H_i}`): `socialStateTrajectory`,
  `sensorMeasurement`, `stackedMeasurement`.
- Sec. 2, Lemma 1 (`\label{lem_scc}`): `isStructurallyFullRank_iff_exists_det_ne_zero`,
  `exists_det_ne_zero_isObservable_of_scc_sensed`, `isStructurallyObservable_of_scc_sensed`,
  `isStructurallyObservable_of_sink_scc_sensed`,
  `isStructurallyObservable_of_isReflexive_of_scc_sensed`, `not_isObservable_of_sink_scc_unsensed`,
  `not_isStructurallyObservable_of_sink_scc_unsensed`.
- Sec. 3, Eq. (5)–(7) (`\label{eq_err1}`, `\label{eq_q2}`): `distributedMeasMatrix`,
  `distributedNoiseMatrix`, `distributedMeasMatrix_eq_mul_transpose`.
- Sec. 3, Lemma 2 (`\label{lem_kron}`): `IsKroneckerStructurallyObservable`,
  `exists_kronecker_det_ne_zero_isObservable_of_isStronglyConnected`,
  `isKroneckerStructurallyObservable_of_isStronglyConnected`,
  `isKroneckerStructurallyObservable_of_isReflexive_of_isStronglyConnected`,
  `not_isObservable_kronecker_of_unreach_sink_scc`,
  `not_isKroneckerStructurallyObservable_of_unreach_sink_scc`,
  `exists_not_isKroneckerStructurallyObservable_of_not_isStronglyConnected`.
- Sec. 4, Fig. 1 (`\label{fig_net}`): `fig1SocialDigraph`, `fig1SensorMatrix`,
  `fig1SensorCycleDigraph`, `fig1FusionMatrix`, `isStructurallyObservable_fig1SocialDigraph`,
  `isKroneckerStructurallyObservable_fig1`, `exists_fig1_rowStochastic_kronecker_observable`.

## Formalization notes
- **Lemma 2 (`\label{lem_kron}`) hypotheses**: Adds the structural full-rank hypothesis
  `G_N.IsStructurallyFullRank` (necessary because a strongly connected loopless digraph such as
  $K_{1,2}$ can lack a spanning directed $1$-factor, preventing nonsingular $W$ and causing
  Kronecker observability to fail) and makes explicit the standing `G.IsReflexive` self-loop
  assumption from Section 2 (line 109; necessary on loopless $C_2 \times C_2$).
-/

public section

namespace Papers.arxiv_2105_10639

open Matrix Relation
open scoped Kronecker

/-! ### 1. Autonomous LSI social-network dynamics and sensor measurement model -/

section SocialSystemModel

variable {V S : Type*} [Fintype V]

/-- Discrete-time autonomous social state trajectory $\mathbf{x}_{k+1} = A \mathbf{x}_k + \nu_k$. -/
def socialStateTrajectory (A : Matrix V V ℝ) (x₀ : V → ℝ) (ν : ℕ → V → ℝ) : ℕ → V → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ socialStateTrajectory A x₀ ν k + ν k
/-- Definitional recursion for `socialStateTrajectory`. -/
theorem socialStateTrajectory_def (A : Matrix V V ℝ) (x₀ : V → ℝ) (ν : ℕ → V → ℝ) :
    socialStateTrajectory A x₀ ν = Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + ν k) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp [socialStateTrajectory, ih]
/-- Initial value of `socialStateTrajectory` at step `0`. -/
@[simp, grind =]
theorem socialStateTrajectory_zero (A : Matrix V V ℝ) (x₀ : V → ℝ) (ν : ℕ → V → ℝ) :
    socialStateTrajectory A x₀ ν 0 = x₀ := by rfl
/-- One-step recursion of `socialStateTrajectory`. -/
@[simp, grind =]
theorem socialStateTrajectory_succ (A : Matrix V V ℝ) (x₀ : V → ℝ) (ν : ℕ → V → ℝ) (k : ℕ) :
    socialStateTrajectory A x₀ ν (k + 1) = A *ᵥ socialStateTrajectory A x₀ ν k + ν k := by rfl
/-- Bridge from `socialStateTrajectory` to `Matrix.controlTrajectory A 1 x₀ ν`. -/
theorem socialStateTrajectory_eq_controlTrajectory [DecidableEq V] (A : Matrix V V ℝ)
    (x₀ : V → ℝ) (ν : ℕ → V → ℝ) (k : ℕ) :
    socialStateTrajectory A x₀ ν k = Matrix.controlTrajectory A 1 x₀ ν k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [socialStateTrajectory_succ, Matrix.controlTrajectory_succ, ih]

/-- Local scalar measurement $y_k^i = H_i \mathbf{x}_k + \tau_k^i + \eta_k^i$ at sensor `i`. -/
def sensorMeasurement (H : Matrix S V ℝ) (x : V → ℝ) (τ η : S → ℝ) (i : S) : ℝ :=
  (H i ⬝ᵥ x) + τ i + η i
/-- Definitional unfolding of `sensorMeasurement`. -/
theorem sensorMeasurement_def (H : Matrix S V ℝ) (x : V → ℝ) (τ η : S → ℝ) (i : S) :
    sensorMeasurement H x τ η i = (H i ⬝ᵥ x) + τ i + η i := by rfl

/-- Collective measurement vector $\mathbf{y}_k = H \mathbf{x}_k + \tau_k + \eta_k$. -/
def stackedMeasurement (H : Matrix S V ℝ) (x : V → ℝ) (τ η : S → ℝ) : S → ℝ :=
  H *ᵥ x + τ + η
/-- Definitional unfolding of `stackedMeasurement`. -/
theorem stackedMeasurement_def (H : Matrix S V ℝ) (x : V → ℝ) (τ η : S → ℝ) :
    stackedMeasurement H x τ η = H *ᵥ x + τ + η := by rfl
/-- Coordinatewise evaluation of `stackedMeasurement`. -/
@[simp, grind =]
theorem stackedMeasurement_apply (H : Matrix S V ℝ) (x : V → ℝ) (τ η : S → ℝ) (i : S) :
    stackedMeasurement H x τ η i = sensorMeasurement H x τ η i := by rfl

end SocialSystemModel

/-! ### 2. Structural observability of the social network -/

section StructuralObservability

variable {V S : Type*}

private lemma reachable_sensed_of_scc_sensed {G : Digraph V} {H : Matrix S V ℝ}
    (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H) :
    ∀ v : V, ∃ u ∈ Matrix.sensedVertices H, ReflTransGen G.Adj v u := fun v ↦ by
  obtain ⟨u, huC, huS⟩ := hscc (G.toSCC v)
  exact ⟨u, huS, Digraph.SCC.reflTransGen_of_mem_carrier (Digraph.SCC.mem_carrier_self G v) huC⟩

/-- Algebraic determinant characterization of `Digraph.IsStructurallyFullRank`. -/
theorem isStructurallyFullRank_iff_exists_det_ne_zero [Fintype V] [DecidableEq V] (G : Digraph V) :
    G.IsStructurallyFullRank ↔ ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.det ≠ 0 :=
  Digraph.isStructurallyFullRank_iff_exists_det_ne_zero G
/-- Nonsingular observable realization when every SCC of a structurally full-rank digraph is
sensed by `H`. -/
theorem exists_det_ne_zero_isObservable_of_scc_sensed [Fintype V] [DecidableEq V] [Finite S]
    {G : Digraph V} {H : Matrix S V ℝ} (hrank : G.IsStructurallyFullRank)
    (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H) :
    ∃ A : Matrix V V ℝ, A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧ A.IsObservable H :=
  Matrix.exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable
    hrank (reachable_sensed_of_scc_sensed hscc)
/-- Structural observability of a structurally full-rank digraph when every SCC is sensed. -/
theorem isStructurallyObservable_of_scc_sensed [Fintype V] [DecidableEq V] [Finite S]
    {G : Digraph V} {H : Matrix S V ℝ} (hrank : G.IsStructurallyFullRank)
    (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H) :
    Matrix.IsStructurallyObservable G H :=
  Matrix.isStructurallyObservable_of_scc_sensed hrank fun C _ ↦
    let ⟨u, huC, huS⟩ := hscc C; ⟨u, huC, huS⟩
/-- Sharper sink-SCC form of structural observability: if every sink SCC of a structurally
full-rank digraph contains a sensed vertex, then `(G, H)` is structurally observable. -/
theorem isStructurallyObservable_of_sink_scc_sensed [Fintype V] [DecidableEq V] [Finite S]
    {G : Digraph V} {H : Matrix S V ℝ} (hrank : G.IsStructurallyFullRank)
    (hsink : ∀ C : G.SCC, C.IsSink → (C.carrier ∩ Matrix.sensedVertices H).Nonempty) :
    Matrix.IsStructurallyObservable G H :=
  Matrix.isStructurallyObservable_of_scc_sensed hrank hsink
/-- Specialization of structural observability to reflexive social networks. -/
theorem isStructurallyObservable_of_isReflexive_of_scc_sensed [Fintype V] [DecidableEq V]
    [Finite S] {G : Digraph V} {H : Matrix S V ℝ} (hrefl : G.IsReflexive)
    (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H) :
    Matrix.IsStructurallyObservable G H :=
  isStructurallyObservable_of_scc_sensed (.of_isReflexive hrefl) hscc
/-- Algebraic Kalman obstruction: an unsensed sink SCC prevents observability for all supported
matrices `A`. -/
theorem not_isObservable_of_sink_scc_unsensed [Fintype V] [DecidableEq V]
    {G : Digraph V} {H : Matrix S V ℝ} {C : G.SCC} (hsink : C.IsSink)
    (hunsensed : Disjoint C.carrier (Matrix.sensedVertices H))
    {A : Matrix V V ℝ} (hA : A.IsSupportedOnDigraph G) : ¬ A.IsObservable H :=
  Matrix.not_isObservable_of_sink_scc_unsensed hA hsink hunsensed
/-- Structural observability obstruction when a sink SCC of `G` contains no sensed vertex. -/
theorem not_isStructurallyObservable_of_sink_scc_unsensed [Fintype V] [DecidableEq V]
    {G : Digraph V} {H : Matrix S V ℝ} {C : G.SCC} (hsink : C.IsSink)
    (hunsensed : Disjoint C.carrier (Matrix.sensedVertices H)) :
    ¬ Matrix.IsStructurallyObservable G H :=
  Matrix.not_isStructurallyObservable_of_sink_scc_unsensed hsink hunsensed

end StructuralObservability

/-! ### 3. Kronecker-product composite networks and distributed observability -/

section KroneckerProductNetwork

variable {S V : Type*}

/-- Block-diagonal distributed measurement matrix $D_H = \mathrm{diag}[H_i^\top H_i]$ on `S × V`. -/
def distributedMeasMatrix [DecidableEq S] (H : Matrix S V ℝ) : Matrix (S × V) (S × V) ℝ :=
  Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0
/-- Definitional unfolding of `distributedMeasMatrix`. -/
theorem distributedMeasMatrix_def [DecidableEq S] (H : Matrix S V ℝ) :
    distributedMeasMatrix H =
      Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0 := by rfl
/-- Entrywise evaluation of `distributedMeasMatrix`. -/
@[simp, grind =]
theorem distributedMeasMatrix_apply [DecidableEq S] (H : Matrix S V ℝ) (p q : S × V) :
    distributedMeasMatrix H p q = if p.1 = q.1 then H p.1 p.2 * H p.1 q.2 else 0 := by rfl
/-- Block-diagonal measurement transpose matrix $\overline{D}_H = \mathrm{diag}[H_i^\top]$. -/
def distributedNoiseMatrix [DecidableEq S] (H : Matrix S V ℝ) : Matrix (S × V) S ℝ :=
  Matrix.of fun (i, u) j ↦ if i = j then H i u else 0
/-- Definitional unfolding of `distributedNoiseMatrix`. -/
theorem distributedNoiseMatrix_def [DecidableEq S] (H : Matrix S V ℝ) :
    distributedNoiseMatrix H = Matrix.of fun (i, u) j ↦ if i = j then H i u else 0 := by rfl
/-- Entrywise evaluation of `distributedNoiseMatrix`. -/
@[simp, grind =]
theorem distributedNoiseMatrix_apply [DecidableEq S] (H : Matrix S V ℝ) (p : S × V) (j : S) :
    distributedNoiseMatrix H p j = if p.1 = j then H p.1 p.2 else 0 := by rfl
/-- Factorization $D_H = \overline{D}_H \overline{D}_H^\top$. -/
theorem distributedMeasMatrix_eq_mul_transpose [Fintype S] [DecidableEq S] (H : Matrix S V ℝ) :
    distributedMeasMatrix H = distributedNoiseMatrix H * (distributedNoiseMatrix H)ᵀ := by
  ext ⟨i₁, u⟩ ⟨i₂, v⟩
  simp only [distributedMeasMatrix_apply, Matrix.mul_apply, transpose_apply,
    distributedNoiseMatrix_apply]
  by_cases h : i₁ = i₂
  · subst h; simp only [↓reduceIte]; rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact (hi (Finset.mem_univ i₁)).elim
  · simp only [h, ↓reduceIte]; refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    by_cases hj1 : i₁ = j
    · subst hj1; simp [Ne.symm h]
    · simp [hj1]
/-- A composite node `(i, v) : S × V` is sensed by `distributedMeasMatrix H` iff `H i v ≠ 0`. -/
theorem mem_sensedVertices_distributedMeasMatrix_iff [DecidableEq S]
    {H : Matrix S V ℝ} {p : S × V} :
    p ∈ Matrix.sensedVertices (distributedMeasMatrix H) ↔ H p.1 p.2 ≠ 0 := by
  rcases p with ⟨i, v⟩
  simp only [Matrix.mem_sensedVertices_iff, Prod.exists, distributedMeasMatrix_apply]
  constructor
  · rintro ⟨i', u, hne⟩; by_cases h : i' = i
    · subst h; simp only [↓reduceIte] at hne; exact right_ne_zero_of_mul hne
    · simp [h] at hne
  · intro hne; exact ⟨i, v, by simp [mul_self_ne_zero.mpr hne]⟩

/-- Genuine algebraic Kronecker-product structural observability: there exist real matrices `W`
supported on `G_N` and `A` supported on `G` making `(W ⊗ₖ A, D_H)` Kalman observable. -/
def IsKroneckerStructurallyObservable [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    (G_N : Digraph S) (G : Digraph V) (H : Matrix S V ℝ) : Prop :=
  ∃ (W : Matrix S S ℝ) (A : Matrix V V ℝ),
    W.IsSupportedOnDigraph G_N ∧ A.IsSupportedOnDigraph G ∧
      Matrix.IsObservable (W ⊗ₖ A) (distributedMeasMatrix H)
/-- Definitional unfolding of `IsKroneckerStructurallyObservable`. -/
theorem isKroneckerStructurallyObservable_def [Fintype S] [DecidableEq S] [Fintype V]
    [DecidableEq V] (G_N : Digraph S) (G : Digraph V) (H : Matrix S V ℝ) :
    IsKroneckerStructurallyObservable G_N G H =
      ∃ (W : Matrix S S ℝ) (A : Matrix V V ℝ), W.IsSupportedOnDigraph G_N ∧
        A.IsSupportedOnDigraph G ∧ Matrix.IsObservable (W ⊗ₖ A) (distributedMeasMatrix H) := by rfl
/-- Characterization of `IsKroneckerStructurallyObservable`. -/
@[simp, grind =]
theorem isKroneckerStructurallyObservable_iff [Fintype S] [DecidableEq S] [Fintype V]
    [DecidableEq V] {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ} :
    IsKroneckerStructurallyObservable G_N G H ↔
      ∃ (W : Matrix S S ℝ) (A : Matrix V V ℝ), W.IsSupportedOnDigraph G_N ∧
        A.IsSupportedOnDigraph G ∧ Matrix.IsObservable (W ⊗ₖ A) (distributedMeasMatrix H) := .rfl
/-- Nonsingular Kronecker-product observable realization under strong connectivity of `G_N`. -/
theorem exists_kronecker_det_ne_zero_isObservable_of_isStronglyConnected
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ}
    (hrefl : G.IsReflexive) (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H)
    (hrankN : G_N.IsStructurallyFullRank) (hscN : G_N.IsStronglyConnected) :
    ∃ (W : Matrix S S ℝ) (A : Matrix V V ℝ),
      W.IsSupportedOnDigraph G_N ∧ W.det ≠ 0 ∧ A.IsSupportedOnDigraph G ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (W ⊗ₖ A) (distributedMeasMatrix H) := by
  rw [distributedMeasMatrix_def]
  exact Matrix.exists_kronecker_isObservable_of_isStronglyConnected
    hrefl (reachable_sensed_of_scc_sensed hscc) hrankN hscN
/-- Sufficiency of strong connectivity of `G_N` for Kronecker-product structural observability. -/
theorem isKroneckerStructurallyObservable_of_isStronglyConnected
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ}
    (hrefl : G.IsReflexive) (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H)
    (hrankN : G_N.IsStructurallyFullRank) (hscN : G_N.IsStronglyConnected) :
    IsKroneckerStructurallyObservable G_N G H :=
  let ⟨W, A, hW, _, hA, _, hobs⟩ :=
    exists_kronecker_det_ne_zero_isObservable_of_isStronglyConnected hrefl hscc hrankN hscN
  ⟨W, A, hW, hA, hobs⟩
/-- Reflexive sensor-network specialization of Kronecker-product structural observability: when
both `G_N` and `G` are reflexive, strong connectivity of `G_N` and SCC sensing of `(G, H)` suffice
for `IsKroneckerStructurallyObservable G_N G H`. -/
theorem isKroneckerStructurallyObservable_of_isReflexive_of_isStronglyConnected
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ}
    (hreflN : G_N.IsReflexive) (hrefl : G.IsReflexive)
    (hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H)
    (hscN : G_N.IsStronglyConnected) :
    IsKroneckerStructurallyObservable G_N G H :=
  isKroneckerStructurallyObservable_of_isStronglyConnected
    hrefl hscc (Digraph.IsStructurallyFullRank.of_isReflexive hreflN) hscN
/-- Pointwise algebraic necessity: if a sink SCC `C` of `G` is only sensed by sensors unreachable
from `j₀` in `G_N`, then `(W ⊗ₖ A, D_H)` is not Kalman observable for any supported `(W, A)`. -/
theorem not_isObservable_kronecker_of_unreach_sink_scc
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ} {j₀ : S} {C : G.SCC} (hsink : C.IsSink)
    (hunreach : ∀ i : S, ∀ u ∈ C.carrier, H i u ≠ 0 → ¬ ReflTransGen G_N.Adj j₀ i)
    {W : Matrix S S ℝ} (hW : W.IsSupportedOnDigraph G_N)
    {A : Matrix V V ℝ} (hA : A.IsSupportedOnDigraph G) :
    ¬ Matrix.IsObservable (W ⊗ₖ A) (distributedMeasMatrix H) := by
  rw [distributedMeasMatrix_def]
  exact Matrix.not_isObservable_kronecker_of_unreach_sink_scc hW hA hsink j₀ hunreach
/-- Structural necessity: if a sink SCC `C` of `G` is only sensed by sensors unreachable from `j₀`
in `G_N`, then `(G_N, G, H)` is not Kronecker structurally observable. -/
theorem not_isKroneckerStructurallyObservable_of_unreach_sink_scc
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    {G_N : Digraph S} {G : Digraph V} {H : Matrix S V ℝ} {j₀ : S} {C : G.SCC} (hsink : C.IsSink)
    (hunreach : ∀ i : S, ∀ u ∈ C.carrier, H i u ≠ 0 → ¬ ReflTransGen G_N.Adj j₀ i) :
    ¬ IsKroneckerStructurallyObservable G_N G H :=
  fun ⟨_, _, hW, hA, hobs⟩ ↦
    not_isObservable_kronecker_of_unreach_sink_scc hsink hunreach hW hA hobs
/-- Existential minimality of strong connectivity: if `G_N` is not strongly connected, then for
any nonempty finite `V` there exist a reflexive `G : Digraph V` and `H : Matrix S V ℝ` with every
SCC sensed (hence `(G, H)` is structurally observable) that is not Kronecker observable. -/
theorem exists_not_isKroneckerStructurallyObservable_of_not_isStronglyConnected
    [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] [Nonempty V]
    {G_N : Digraph S} (hnotsc : ¬ G_N.IsStronglyConnected) :
    ∃ (G : Digraph V) (H : Matrix S V ℝ),
      G.IsReflexive ∧ (∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H) ∧
      Matrix.IsStructurallyObservable G H ∧ ¬ IsKroneckerStructurallyObservable G_N G H := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hnotsc
  push Not at hnotsc; obtain ⟨j₀, i₀, hunreach⟩ := hnotsc
  let G : Digraph V := ⟨fun _ _ ↦ True⟩
  let H : Matrix S V ℝ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
  have hrefl : G.IsReflexive := fun _ ↦ trivial
  have hscc : ∀ C : G.SCC, ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices H := fun C ↦
    let ⟨u, huC⟩ := C.carrier_nonempty
    ⟨u, huC, Matrix.mem_sensedVertices_iff.mpr ⟨i₀, by simp [H]⟩⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsink : (G.toSCC v₀).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro _ _ w _; rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]
    exact ⟨.single trivial, .single trivial⟩
  refine ⟨G, H, hrefl, hscc, isStructurallyObservable_of_isReflexive_of_scc_sensed hrefl hscc,
    not_isKroneckerStructurallyObservable_of_unreach_sink_scc (j₀ := j₀) hsink fun i _ _ hH ↦ ?_⟩
  have hi : i = i₀ := by by_contra hne; simp [H, hne] at hH
  exact hi ▸ hunreach

end KroneckerProductNetwork

/-! ### 4. Simulation network benchmark -/

section SimulationBenchmark

/-- The $10$-vertex reflexive social network digraph $\mathcal{G}$ of the simulation benchmark,
with three SCCs $\{0, 1, 2, 3, 4\}$, $\{5, 6, 7\}$, and $\{8, 9\}$. -/
def fig1SocialDigraph : Digraph (Fin 10) where
  Adj u v :=
    u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
    (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 8 ∧ v = 6) ∨ (u = 8 ∧ v = 9) ∨
    (u = 9 ∧ v = 8)
/-- Definitional unfolding of `fig1SocialDigraph.Adj`. -/
theorem fig1SocialDigraph_adj_def (u v : Fin 10) :
    fig1SocialDigraph.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
      (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨ (u = 7 ∧ v = 5) ∨
      (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 8 ∧ v = 6) ∨ (u = 8 ∧ v = 9) ∨
      (u = 9 ∧ v = 8) := .rfl
/-- Decidability of adjacency in `fig1SocialDigraph`. -/
instance instDecidableRelFig1SocialDigraphAdj : DecidableRel fig1SocialDigraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (fig1SocialDigraph_adj_def u v)
/-- Every state node in `fig1SocialDigraph` has a self-loop (`IsReflexive`). -/
theorem isReflexive_fig1SocialDigraph : fig1SocialDigraph.IsReflexive :=
  fun _ ↦ (fig1SocialDigraph_adj_def _ _).mpr (.inl rfl)

/-- The $4$ sensed state nodes `{3, 4, 6, 9}` in `fig1SocialDigraph`. -/
@[expose] def fig1SensedNode : Fin 4 → Fin 10
  | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 9
/-- The $4 \times 10$ unit-entry measurement matrix $H$ sensing `fig1SensedNode`. -/
def fig1SensorMatrix : Matrix (Fin 4) (Fin 10) ℝ :=
  Matrix.of fun i v ↦ if v = fig1SensedNode i then 1 else 0
/-- Definitional unfolding of `fig1SensorMatrix`. -/
theorem fig1SensorMatrix_def :
    fig1SensorMatrix = Matrix.of fun i v ↦ if v = fig1SensedNode i then 1 else 0 := by rfl
/-- Entrywise evaluation of `fig1SensorMatrix`. -/
@[simp, grind =]
theorem fig1SensorMatrix_apply (i : Fin 4) (v : Fin 10) :
    fig1SensorMatrix i v = if v = fig1SensedNode i then 1 else 0 := by rfl
/-- Each sensed node `fig1SensedNode i` belongs to `Matrix.sensedVertices fig1SensorMatrix`. -/
theorem fig1SensedNode_mem_sensedVertices (i : Fin 4) :
    fig1SensedNode i ∈ Matrix.sensedVertices fig1SensorMatrix :=
  Matrix.mem_sensedVertices_iff.mpr ⟨i, by simp [fig1SensorMatrix_apply]⟩

private lemma fig1_r1 {a b : Fin 10}
    (h : fig1SocialDigraph.Adj a b := by rw [fig1SocialDigraph_adj_def]; decide) :
    ReflTransGen fig1SocialDigraph.Adj a b := ReflTransGen.single h
private lemma fig1_r2 {a b c : Fin 10}
    (h₁ : fig1SocialDigraph.Adj a b := by rw [fig1SocialDigraph_adj_def]; decide)
    (h₂ : fig1SocialDigraph.Adj b c := by rw [fig1SocialDigraph_adj_def]; decide) :
    ReflTransGen fig1SocialDigraph.Adj a c := (ReflTransGen.single h₁).tail h₂

/-- Every vertex of `fig1SocialDigraph` lies in the same SCC as one of the $4$ sensed vertices. -/
theorem exists_same_scc_fig1SensedNode (v : Fin 10) :
    ∃ i : Fin 4, fig1SocialDigraph.toSCC v = fig1SocialDigraph.toSCC (fig1SensedNode i) := by
  fin_cases v
  · exact ⟨0, Digraph.toSCC_eq_iff.mpr ⟨fig1_r2 (b := 1), fig1_r2 (b := 1)⟩⟩
  · exact ⟨0, Digraph.toSCC_eq_iff.mpr ⟨fig1_r1, fig1_r1⟩⟩
  · exact ⟨0, Digraph.toSCC_eq_iff.mpr ⟨fig1_r1, fig1_r2 (b := 1)⟩⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, Digraph.toSCC_eq_iff.mpr ⟨fig1_r1, fig1_r2 (b := 7)⟩⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, Digraph.toSCC_eq_iff.mpr ⟨fig1_r2 (b := 5), fig1_r1⟩⟩
  · exact ⟨3, Digraph.toSCC_eq_iff.mpr ⟨fig1_r1, fig1_r1⟩⟩
  · exact ⟨3, rfl⟩

/-- Every SCC of `fig1SocialDigraph` contains a state node sensed by `fig1SensorMatrix`. -/
theorem fig1SocialDigraph_scc_sensed (C : fig1SocialDigraph.SCC) :
    ∃ u ∈ C.carrier, u ∈ Matrix.sensedVertices fig1SensorMatrix := by
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  obtain ⟨i, hi⟩ := exists_same_scc_fig1SensedNode v
  exact ⟨fig1SensedNode i, by rw [Digraph.SCC.mem_carrier, ← hi, hv],
    fig1SensedNode_mem_sensedVertices i⟩

/-- The $10$-node benchmark social network and $4$-sensor matrix are structurally observable. -/
theorem isStructurallyObservable_fig1SocialDigraph :
    Matrix.IsStructurallyObservable fig1SocialDigraph fig1SensorMatrix :=
  isStructurallyObservable_of_isReflexive_of_scc_sensed
    isReflexive_fig1SocialDigraph fig1SocialDigraph_scc_sensed

/-- The $4$-sensor directed cycle network $\mathcal{G}_N$ with arcs `i → i + 1 (mod 4)`. -/
def fig1SensorCycleDigraph : Digraph (Fin 4) where Adj i j := j = i + 1
/-- Definitional unfolding of `fig1SensorCycleDigraph.Adj`. -/
theorem fig1SensorCycleDigraph_adj_def (i j : Fin 4) :
    fig1SensorCycleDigraph.Adj i j ↔ j = i + 1 := .rfl
/-- The $4$-sensor cycle `fig1SensorCycleDigraph` is structurally full-rank. -/
theorem isStructurallyFullRank_fig1SensorCycleDigraph :
    fig1SensorCycleDigraph.IsStructurallyFullRank :=
  Digraph.isStructurallyFullRank_iff.mpr
    ⟨Equiv.addRight 1, fun _ ↦ (fig1SensorCycleDigraph_adj_def _ _).mpr rfl⟩
/-- The $4$-sensor cycle `fig1SensorCycleDigraph` is strongly connected. -/
theorem isStronglyConnected_fig1SensorCycleDigraph :
    fig1SensorCycleDigraph.IsStronglyConnected := by
  have hstep : ∀ (k : ℕ) (i : Fin 4),
      ReflTransGen fig1SensorCycleDigraph.Adj i ((fun a : Fin 4 ↦ a + 1)^[k] i) := fun k ↦ by
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro i; rw [Function.iterate_succ_apply']
      exact (ih i).tail ((fig1SensorCycleDigraph_adj_def _ _).mpr rfl)
  intro i j
  have hreach : ∀ a b : Fin 4, ∃ k < 4, (fun c : Fin 4 ↦ c + 1)^[k] a = b := by decide
  obtain ⟨k, _, hkj⟩ := hreach i j; exact hkj ▸ hstep k i

/-- The composite $40$-state Kronecker-product benchmark network is structurally observable. -/
theorem isKroneckerStructurallyObservable_fig1 :
    IsKroneckerStructurallyObservable fig1SensorCycleDigraph fig1SocialDigraph fig1SensorMatrix :=
  isKroneckerStructurallyObservable_of_isStronglyConnected
    isReflexive_fig1SocialDigraph fig1SocialDigraph_scc_sensed
    isStructurallyFullRank_fig1SensorCycleDigraph isStronglyConnected_fig1SensorCycleDigraph

/-- Concrete cyclic-shift permutation fusion matrix $W$ on the $4$-sensor cycle. -/
def fig1FusionMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j + 1 then 1 else 0
/-- Definitional unfolding of `fig1FusionMatrix`. -/
theorem fig1FusionMatrix_def :
    fig1FusionMatrix = Matrix.of fun i j ↦ if i = j + 1 then 1 else 0 := by rfl
/-- Entrywise evaluation of `fig1FusionMatrix`. -/
@[simp, grind =]
theorem fig1FusionMatrix_apply (i j : Fin 4) :
    fig1FusionMatrix i j = if i = j + 1 then 1 else 0 := by rfl

private lemma fig1FusionMatrix_mulVec_apply (x : Fin 4 → ℝ) (i : Fin 4) :
    (fig1FusionMatrix *ᵥ x) i = x (i - 1) := by
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single (i - 1)]
  · simp [fig1FusionMatrix_apply]
  · intro j _ hj
    have hne : i ≠ j + 1 := fun h ↦ hj (by rw [h, add_sub_cancel_right])
    simp [fig1FusionMatrix_apply, hne]
  · intro h; exact (h (Finset.mem_univ (i - 1))).elim

private lemma fig1FusionMatrix_pow_mulVec_apply (k : ℕ) (x : Fin 4 → ℝ) (i : Fin 4) :
    ((fig1FusionMatrix ^ k) *ᵥ x) i = x ((fun a : Fin 4 ↦ a - 1)^[k] i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, fig1FusionMatrix_mulVec_apply, ih,
      ← Function.iterate_succ_apply]

/-- The cyclic fusion matrix `fig1FusionMatrix` is row-stochastic. -/
theorem fig1FusionMatrix_mem_rowStochastic :
    fig1FusionMatrix ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ by simp only [fig1FusionMatrix_apply]; split_ifs <;> norm_num,
    funext fun i ↦ fig1FusionMatrix_mulVec_apply 1 i⟩

/-- The cyclic fusion matrix `fig1FusionMatrix` is supported on `fig1SensorCycleDigraph`. -/
theorem fig1FusionMatrix_isSupportedOnDigraph :
    fig1FusionMatrix.IsSupportedOnDigraph fig1SensorCycleDigraph :=
  Matrix.isSupportedOnDigraph_iff.mpr fun i j hij ↦ by
    simp only [fig1FusionMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hij
    exact (fig1SensorCycleDigraph_adj_def j i).mpr hij

/-- The cyclic fusion matrix `fig1FusionMatrix` is nonsingular. -/
theorem fig1FusionMatrix_det_ne_zero : fig1FusionMatrix.det ≠ 0 := by
  intro hdet; obtain ⟨x, hx, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx; funext j; have h := congr_fun hAx (j + 1)
  rwa [fig1FusionMatrix_mulVec_apply, add_sub_cancel_right] at h

/-- The cyclic fusion matrix `fig1FusionMatrix` is observable from every single sensor `i`. -/
theorem fig1FusionMatrix_isObservable_single (i : Fin 4) :
    fig1FusionMatrix.IsObservable (Matrix.of fun (_ : Unit) j ↦ if j = i then (1 : ℝ) else 0) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hzero; funext j
  have hreach : ∀ a b : Fin 4, ∃ k < 4, (fun c : Fin 4 ↦ c - 1)^[k] a = b := by decide
  obtain ⟨k, _, hkj⟩ := hreach i j; have hk := congr_fun (hzero k) ()
  rw [← Matrix.mulVec_mulVec, Pi.zero_apply] at hk
  change ∑ m : Fin 4, (if m = i then (1 : ℝ) else 0) * ((fig1FusionMatrix ^ k) *ᵥ x) m = 0 at hk
  rw [Finset.sum_eq_single i] at hk
  · simp only [↓reduceIte, one_mul] at hk; rwa [fig1FusionMatrix_pow_mulVec_apply, hkj] at hk
  · intro m _ hm; simp [hm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Concrete row-stochastic Kronecker-product observability witness on the simulation benchmark:
there exists a nonsingular matrix `A` supported on `fig1SocialDigraph` such that
`(fig1FusionMatrix ⊗ₖ A, distributedMeasMatrix fig1SensorMatrix)` is Kalman observable. -/
theorem exists_fig1_rowStochastic_kronecker_observable :
    ∃ A : Matrix (Fin 10) (Fin 10) ℝ,
      A.IsSupportedOnDigraph fig1SocialDigraph ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (fig1FusionMatrix ⊗ₖ A) (distributedMeasMatrix fig1SensorMatrix) := by
  rw [distributedMeasMatrix_def]
  exact Matrix.isObservable_kronecker_of_forall_isObservable_single
    isReflexive_fig1SocialDigraph (reachable_sensed_of_scc_sensed fig1SocialDigraph_scc_sensed)
    fig1FusionMatrix_det_ne_zero fig1FusionMatrix_isObservable_single

end SimulationBenchmark

end Papers.arxiv_2105_10639
