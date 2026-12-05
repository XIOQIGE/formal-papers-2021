module

/- Source paper attribution (adapted work):
   Adapted from: Lyle Muller, Ján Mináč, Tung T. Nguyen, "An algebraic approach to the Kuramoto
   model", arXiv:2105.04923 (2021-05-11; Phys. Rev. E 104, L022201, Aug. 2021),
   https://arxiv.org/abs/2105.04923, DOI: 10.1103/PhysRevE.104.L022201. Copyright © 2021
   Lyle Muller, Ján Mináč, Tung T. Nguyen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/;
   https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or publisher is implied.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2105_04923.ComplexReformulation
public import Papers.arxiv_2105_04923.RingGraph

public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Erdős–Rényi and Watts–Strogatz Random Graphs for the Complex Kuramoto Model

This module formalizes the undirected Erdős–Rényi ($\mathfrak{G}_{ER}$) and Watts–Strogatz
($\mathfrak{G}_{WS}$) random graph ensembles considered for the complex-valued Kuramoto model,
together with their spectral diagonalization guarantees and concrete parameter instantiations:

1. **Spectral Kuramoto evaluation on arbitrary finite undirected graphs**:
   - `Papers.arxiv_2105_04923.simpleGraph_spectral_complexKuramoto`: bundles Hermitian unitary
     spectral diagonalization of `G.adjMatrix ℂ` with local complex Kuramoto ODE existence and
     exact matrix-exponential propagation.
2. **Erdős–Rényi random graph ensemble $\mathfrak{G}_{ER}(N, p)$**:
   - `Papers.arxiv_2105_04923.erdosRenyiMeasure`,
     `Papers.arxiv_2105_04923.erdosRenyiMeasure_def`,
     `Papers.arxiv_2105_04923.erdosRenyiMeasure_eq_binomialRandomMeasure`,
     `Papers.arxiv_2105_04923.instIsProbabilityMeasureErdosRenyiMeasure`,
     `Papers.arxiv_2105_04923.erdosRenyiMeasure_singleton`,
     `Papers.arxiv_2105_04923.erdosRenyiMeasure_singleton_pos`,
     `Papers.arxiv_2105_04923.erdosRenyiMeasure_ae_spectral_kuramoto`,
     `Papers.arxiv_2105_04923.erdosRenyi_fig4_witness`.
3. **Watts–Strogatz small-world random graph ensemble $\mathfrak{G}_{WS}(N, k, q)$**:
   - `Papers.arxiv_2105_04923.wsEdgePairs`, `Papers.arxiv_2105_04923.wsRewireEdge`,
     `Papers.arxiv_2105_04923.wsRewireStep`, `Papers.arxiv_2105_04923.wattsStrogatzPMF`,
     `Papers.arxiv_2105_04923.wattsStrogatzMeasure`: exact Markov rewiring construction
     starting from the ring graph `ringGraph N k` ($\mathfrak{G}_{RG}$), avoiding self-loops and
     duplicate edges.
   - `Papers.arxiv_2105_04923.wattsStrogatzPMF_zero`,
     `Papers.arxiv_2105_04923.wattsStrogatzMeasure_zero`,
     `Papers.arxiv_2105_04923.ncard_edgeSet_ringGraph_of_two_mul_lt`,
     `Papers.arxiv_2105_04923.ncard_edgeSet_eq_of_mem_support_wattsStrogatzPMF`,
     `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_edgeSet_ncard`,
     `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_spectral_kuramoto`.
   - `Papers.arxiv_2105_04923.wattsStrogatz_smallWorld_nontrivial_witness`,
     `Papers.arxiv_2105_04923.wattsStrogatzMeasure_smallWorld_pos`,
     `Papers.arxiv_2105_04923.wattsStrogatz_fig4_witness`.

## Source correspondence

Corresponds to `ko1.tex` (lines 111, 233--244):
- Undirected spectral diagonalization on arbitrary realizations (`lines 183, 233`):
  `Papers.arxiv_2105_04923.simpleGraph_spectral_complexKuramoto`.
- Erdős–Rényi random graph $\mathfrak{G}_{ER}$ (`lines 233, 242`, parameters $N = 200, p = 0.2$):
  `Papers.arxiv_2105_04923.erdosRenyiMeasure`,
  `Papers.arxiv_2105_04923.erdosRenyiMeasure_ae_spectral_kuramoto`,
  `Papers.arxiv_2105_04923.erdosRenyi_fig4_witness`.
- Watts–Strogatz random graph $\mathfrak{G}_{WS}$ (`lines 233, 242`, parameters
  $N = 200, k = 10, q = 0.1$): `Papers.arxiv_2105_04923.wattsStrogatzPMF`,
  `Papers.arxiv_2105_04923.wattsStrogatzMeasure`,
  `Papers.arxiv_2105_04923.wattsStrogatzMeasure_zero`,
  `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_edgeSet_ncard`,
  `Papers.arxiv_2105_04923.wattsStrogatzMeasure_ae_spectral_kuramoto`,
  `Papers.arxiv_2105_04923.wattsStrogatz_smallWorld_nontrivial_witness`,
  `Papers.arxiv_2105_04923.wattsStrogatzMeasure_smallWorld_pos`,
  `Papers.arxiv_2105_04923.wattsStrogatz_fig4_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_04923

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

/-! ### Spectral Kuramoto evaluation on finite undirected graphs -/

section SpectralSimpleGraph

/-- On every finite undirected graph `G : SimpleGraph (Fin N)`, `G.adjMatrix ℂ` admits a unitary
diagonalization `U * D * Uᴴ` reducing `complexKuramotoState (G.adjMatrix ℂ) γ x₀ t` to scalar
exponentials of eigenvalues, and every initial phase `θ₀ : Fin N → ℂ` lifts locally to a solution
of the complex Kuramoto ODE matching that spectral formula. -/
theorem simpleGraph_spectral_complexKuramoto {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (γ : ℂ) (θ₀ : Fin N → ℂ) :
    (let hH := G.isHermitian_adjMatrix ℂ
    let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
    let x₀ : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
    (U * Uᴴ = 1 ∧
      G.adjMatrix ℂ = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ ∧
      ∀ t : ℝ, complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
        U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
          (Uᴴ *ᵥ x₀))) ∧
    ∃ δ > (0 : ℝ),
      let θ : ℝ → Fin N → ℂ := fun t i ↦
        θ₀ i - Complex.I * Complex.log
          (complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i / Complex.exp (Complex.I * θ₀ i))
      θ 0 = θ₀ ∧
      IsComplexKuramotoSolOn (G.adjMatrix ℂ) γ (Metric.ball 0 δ) θ ∧
      ∀ t ∈ Metric.ball 0 δ, ∀ i : Fin N,
        Complex.exp (Complex.I * θ t i) = complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i) := by
  intro hH U x₀
  refine ⟨⟨?_, ?_, fun t ↦ ?_⟩, exists_open_ball_isComplexKuramotoSolOn (G.adjMatrix ℂ) γ θ₀⟩
  · exact (undirectedGraph_adjMatrix_diagonalization G γ x₀ 0).1
  · exact (undirectedGraph_adjMatrix_diagonalization G γ x₀ 0).2.1
  · exact (undirectedGraph_adjMatrix_diagonalization G γ x₀ t).2.2

end SpectralSimpleGraph

/-! ### Erdős–Rényi random graph ensemble $\mathfrak{G}_{ER}(N, p)$ -/

section ErdosRenyi

/-- The Erdős–Rényi random graph probability measure $\mathfrak{G}_{ER}(N, p)$ on
`SimpleGraph (Fin N)` with independent edge probability `p : unitInterval`, defined as Mathlib's
binomial random graph `SimpleGraph.binomialRandom (Fin N) p`. -/
noncomputable def erdosRenyiMeasure (N : ℕ) (p : unitInterval) : Measure (SimpleGraph (Fin N)) :=
  SimpleGraph.binomialRandom (Fin N) p

theorem erdosRenyiMeasure_def (N : ℕ) (p : unitInterval) :
    erdosRenyiMeasure N p = SimpleGraph.binomialRandom (Fin N) p := rfl

/-- Agreement between `erdosRenyiMeasure N p` and `SimpleGraph.binomialRandomMeasure (Fin N) p`. -/
theorem erdosRenyiMeasure_eq_binomialRandomMeasure (N : ℕ) (p : unitInterval) :
    erdosRenyiMeasure N p = SimpleGraph.binomialRandomMeasure (Fin N) p :=
  (SimpleGraph.binomialRandomMeasure_eq_binomialRandom (Fin N) p).symm

/-- `erdosRenyiMeasure N p` is a probability measure for every `N : ℕ` and `p : unitInterval`. -/
instance instIsProbabilityMeasureErdosRenyiMeasure (N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (erdosRenyiMeasure N p) := by
  rw [erdosRenyiMeasure_def]
  infer_instance

/-- At `p = 0`, `erdosRenyiMeasure N 0` is the Dirac mass at the edgeless graph `⊥`. -/
@[simp, grind =]
theorem erdosRenyiMeasure_zero (N : ℕ) :
    erdosRenyiMeasure N 0 = Measure.dirac ⊥ := by
  rw [erdosRenyiMeasure_def, SimpleGraph.binomialRandom_zero]

/-- At `p = 1`, `erdosRenyiMeasure N 1` is the Dirac mass at the complete graph `⊤`. -/
@[simp, grind =]
theorem erdosRenyiMeasure_one (N : ℕ) :
    erdosRenyiMeasure N 1 = Measure.dirac ⊤ := by
  rw [erdosRenyiMeasure_def, SimpleGraph.binomialRandom_one]

/-- Exact singleton mass formula for `erdosRenyiMeasure N p` on `SimpleGraph (Fin N)`. -/
@[simp]
theorem erdosRenyiMeasure_singleton (N : ℕ) (p : unitInterval) (G : SimpleGraph (Fin N)) :
    erdosRenyiMeasure N p {G} =
      unitInterval.toNNReal p ^ G.edgeSet.ncard *
        unitInterval.toNNReal (unitInterval.symm p) ^ (N.choose 2 - G.edgeSet.ncard) := by
  classical
  rw [erdosRenyiMeasure_def, SimpleGraph.binomialRandom_singleton, Nat.card_fin]

/-- For interior edge probability `0 < (p : ℝ) < 1`, every graph `G : SimpleGraph (Fin N)` has
strictly positive probability under `erdosRenyiMeasure N p`. -/
theorem erdosRenyiMeasure_singleton_pos {N : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (G : SimpleGraph (Fin N)) :
    0 < erdosRenyiMeasure N p {G} := by
  rw [erdosRenyiMeasure_singleton]
  have hp_pos : (unitInterval.toNNReal p : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, ENNReal.coe_eq_zero]
    intro h
    have hreal : (p : ℝ) = 0 := by simpa using congrArg NNReal.toReal h
    exact hp0.ne' hreal
  have hsp_pos : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, ENNReal.coe_eq_zero]
    intro h
    have hreal : ((unitInterval.symm p : unitInterval) : ℝ) = 0 := by
      simpa using congrArg NNReal.toReal h
    rw [unitInterval.coe_symm_eq] at hreal
    linarith
  exact ENNReal.mul_pos (pow_ne_zero _ hp_pos) (pow_ne_zero _ hsp_pos)

/-- Almost-every realization `G` under `erdosRenyiMeasure N p` admits unitary spectral
diagonalization of `G.adjMatrix ℂ` and the exact spectral complex Kuramoto solution. -/
theorem erdosRenyiMeasure_ae_spectral_kuramoto (N : ℕ) (p : unitInterval) (γ : ℂ)
    (θ₀ : Fin N → ℂ) :
    ∀ᵐ G ∂(erdosRenyiMeasure N p), (∀ [DecidableRel G.Adj],
      let hH := G.isHermitian_adjMatrix ℂ
      let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
      let x₀ : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
      (U * Uᴴ = 1 ∧
        G.adjMatrix ℂ = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ ∧
        ∀ t : ℝ, complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
          U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
            (Uᴴ *ᵥ x₀))) ∧
      ∃ δ > (0 : ℝ),
        let θ : ℝ → Fin N → ℂ := fun t i ↦
          θ₀ i - Complex.I * Complex.log
            (complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i / Complex.exp (Complex.I * θ₀ i))
        θ 0 = θ₀ ∧
        IsComplexKuramotoSolOn (G.adjMatrix ℂ) γ (Metric.ball 0 δ) θ ∧
        ∀ t ∈ Metric.ball 0 δ, ∀ i : Fin N,
          Complex.exp (Complex.I * θ t i) = complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i) := by
  exact Filter.Eventually.of_forall fun G _ ↦ simpleGraph_spectral_complexKuramoto G γ θ₀

/-- **Concrete Erdős–Rényi parameter witness** ($N = 200, p = 0.2$): `erdosRenyiMeasure 200 p`
defines a probability measure on `SimpleGraph (Fin 200)` assigning strictly positive probability to
`ringGraph 200 10` and almost surely admitting the spectral complex Kuramoto evaluation. -/
theorem erdosRenyi_fig4_witness (γ : ℂ) (θ₀ : Fin 200 → ℂ) :
    (let p : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    IsProbabilityMeasure (erdosRenyiMeasure 200 p) ∧
      0 < erdosRenyiMeasure 200 p {ringGraph 200 10} ∧
      ∀ᵐ G ∂(erdosRenyiMeasure 200 p), ∀ [DecidableRel G.Adj],
        let hH := G.isHermitian_adjMatrix ℂ
        let U : Matrix (Fin 200) (Fin 200) ℂ := hH.eigenvectorUnitary
        let x₀ : Fin 200 → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
        ∀ t : ℝ, complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
          U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
            (Uᴴ *ᵥ x₀))) := by
  intro p
  refine ⟨instIsProbabilityMeasureErdosRenyiMeasure 200 p,
    erdosRenyiMeasure_singleton_pos (by norm_num) (by norm_num) (ringGraph 200 10), ?_⟩
  filter_upwards [erdosRenyiMeasure_ae_spectral_kuramoto 200 p γ θ₀] with G hG _
  exact (hG).1.2.2

end ErdosRenyi

/-! ### Watts–Strogatz small-world random graph ensemble $\mathfrak{G}_{WS}(N, k, q)$ -/

section WattsStrogatz

/-- Ordered list of directed anchor-target edge representatives of `ringGraph N k`, visiting each
undirected edge of `ringGraph N k` exactly once in clockwise lattice order `(m, u)`. -/
def wsEdgePairs (N k : ℕ) [NeZero N] : List (Fin N × Fin N) :=
  ((List.finRange (min k (N / 2))).map fun i ↦ i.val + 1).flatMap fun m ↦
    ((List.finRange N).filter (fun u : Fin N ↦ decide (2 * m < N ∨ u.val < N / 2))).map
      fun u ↦ (u, u + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩)

theorem wsEdgePairs_def (N k : ℕ) [NeZero N] :
    wsEdgePairs N k =
      ((List.finRange (min k (N / 2))).map fun i ↦ i.val + 1).flatMap fun m ↦
        ((List.finRange N).filter (fun u : Fin N ↦ decide (2 * m < N ∨ u.val < N / 2))).map
          fun u ↦ (u, u + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩) := rfl

private lemma nodup_flatMap_of {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun x hx ↦ hf x (by simp [hx]))
      (fun x hx y hy hxy ↦ hdisj x (by simp [hx]) y (by simp [hy]) hxy), ?_⟩
    intro x hx y hy hne
    subst hne
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hxb⟩
    exact hdisj a (by simp) b (by simp [hb]) (fun h ↦ hl.1 (h ▸ hb)) x hx hxb

private lemma shift_sub_val {N m : ℕ} [NeZero N] (hmN : m < N) (u : Fin N) :
    (u + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩ - u).val = m := by
  simp [Nat.mod_eq_of_lt hmN]

private lemma mem_wsEdgePairs_iff {N k : ℕ} [NeZero N] (e : Fin N × Fin N) :
    e ∈ wsEdgePairs N k ↔
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ min k (N / 2) ∧ (2 * m < N ∨ e.1.val < N / 2) ∧
        e = (e.1, e.1 + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩) := by
  simp only [wsEdgePairs_def, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨m, ⟨i, rfl⟩, u, hu, rfl⟩
    exact ⟨i.val + 1, Nat.succ_le_succ (Nat.zero_le _), i.isLt, hu, rfl⟩
  · rintro ⟨m, hm1, hmle, hu, he⟩
    refine ⟨m, ⟨⟨m - 1, by omega⟩, ?_⟩, e.1, hu, he.symm⟩
    dsimp only
    omega

/-- Every pair `(u, v) ∈ wsEdgePairs N k` forms an edge of `ringGraph N k`. -/
theorem ringGraph_adj_of_mem_wsEdgePairs {N k : ℕ} [NeZero N] {e : Fin N × Fin N}
    (he : e ∈ wsEdgePairs N k) : (ringGraph N k).Adj e.1 e.2 := by
  obtain ⟨m, hm1, hmle, _, heq⟩ := (mem_wsEdgePairs_iff e).mp he
  have hNpos : 0 < N := NeZero.pos N
  have hmN : m < N := by omega
  have hmk : m ≤ k := le_trans hmle (Nat.min_le_left _ _)
  rw [heq, ringGraph_adj_iff_or]
  refine Or.inr ?_
  dsimp only
  rw [shift_sub_val hmN]
  exact ⟨hm1, hmk⟩

private lemma shift_val_ge_half_of_lt {N : ℕ} [NeZero N] (hN : 2 * (N / 2) = N) {u : Fin N}
    (hu : u.val < N / 2) :
    N / 2 ≤ (u + ⟨(N / 2) % N, Nat.mod_lt (N / 2) (NeZero.pos N)⟩).val := by
  have hmN : N / 2 < N := by omega
  have hsum : u.val + N / 2 < N := by omega
  simp only [Fin.val_add, Nat.mod_eq_of_lt hmN, Nat.mod_eq_of_lt hsum]
  omega

/-- The ordered list `wsEdgePairs N k` has no duplicate pairs. -/
theorem nodup_wsEdgePairs (N k : ℕ) [NeZero N] : (wsEdgePairs N k).Nodup := by
  rw [wsEdgePairs_def]
  have hnodup_ms : ((List.finRange (min k (N / 2))).map fun i ↦ i.val + 1).Nodup :=
    (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by omega)
  refine nodup_flatMap_of hnodup_ms ?_ ?_
  · intro m _
    refine List.Nodup.map (fun u₁ u₂ h ↦ (Prod.ext_iff.mp h).1) ?_
    exact (List.nodup_finRange N).filter _
  · intro m₁ hm₁ m₂ hm₂ hne e he₁ he₂
    rw [List.mem_map] at hm₁ hm₂ he₁ he₂
    rcases hm₁ with ⟨i₁, _, rfl⟩
    rcases hm₂ with ⟨i₂, _, rfl⟩
    rcases he₁ with ⟨u₁, _, rfl⟩
    rcases he₂ with ⟨u₂, _, heq⟩
    have hu : u₂ = u₁ := (Prod.ext_iff.mp heq).1
    have hshift :
        u₂ + ⟨(i₂.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ =
          u₁ + ⟨(i₁.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := (Prod.ext_iff.mp heq).2
    rw [hu] at hshift
    have hNpos : 0 < N := NeZero.pos N
    have h1 := shift_sub_val (N := N) (m := i₁.val + 1) (by omega) u₁
    have h2 := shift_sub_val (N := N) (m := i₂.val + 1) (by omega) u₁
    rw [← hshift, h2] at h1
    exact hne h1.symm

/-- No undirected edge of `ringGraph N k` appears twice in `wsEdgePairs N k`. -/
theorem nodup_sym2_wsEdgePairs (N k : ℕ) [NeZero N] :
    ((wsEdgePairs N k).map (fun e ↦ s(e.1, e.2))).Nodup := by
  refine (nodup_wsEdgePairs N k).map_on ?_
  intro e₁ he₁ e₂ he₂ hsym
  obtain ⟨m₁, hm1, hm1le, hflt1, heq1⟩ := (mem_wsEdgePairs_iff e₁).mp he₁
  obtain ⟨m₂, hm2, hm2le, hflt2, heq2⟩ := (mem_wsEdgePairs_iff e₂).mp he₂
  have hNpos : 0 < N := NeZero.pos N
  have hm1N : m₁ < N := by omega
  have hm2N : m₂ < N := by omega
  have hd1 : (e₁.2 - e₁.1).val = m₁ := by rw [heq1]; exact shift_sub_val hm1N e₁.1
  have hd2 : (e₂.2 - e₂.1).val = m₂ := by rw [heq2]; exact shift_sub_val hm2N e₂.1
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have hneg : e₂.2 - e₂.1 = -(e₁.2 - e₁.1) := by rw [← h1, ← h2, neg_sub]
    have hne0 : (e₁.2 - e₁.1).val ≠ 0 := by rw [hd1]; omega
    have hval_neg : (-(e₁.2 - e₁.1) : Fin N).val = N - m₁ := by
      rw [Fin.val_neg', hd1, Nat.mod_eq_of_lt (by omega)]
    have hm_sum : m₂ = N - m₁ := by
      calc
        m₂ = (e₂.2 - e₂.1).val := hd2.symm
        _ = (-(e₁.2 - e₁.1) : Fin N).val := congrArg Fin.val hneg
        _ = N - m₁ := hval_neg
    have h2m1 : 2 * m₁ = N := by omega
    have hm1_half : m₁ = N / 2 := by omega
    have hu1_lt : e₁.1.val < N / 2 := by
      rcases hflt1 with h | h
      · omega
      · exact h
    have hu2_lt : e₂.1.val < N / 2 := by
      rcases hflt2 with h | h
      · omega
      · exact h
    have hge : N / 2 ≤ e₂.1.val := by
      have he2_eq :
          e₂.1 = e₁.1 + ⟨(N / 2) % N, Nat.mod_lt (N / 2) (NeZero.pos N)⟩ := by
        rw [← h2, heq1, hm1_half]
      rw [he2_eq]
      exact shift_val_ge_half_of_lt (by omega) hu1_lt
    omega

private lemma sym2_mem_wsEdgePairs_of_sub {N k : ℕ} [NeZero N] {a b : Fin N}
    (h1 : 1 ≤ (b - a).val) (hk : (b - a).val ≤ k) :
    s(a, b) ∈ (wsEdgePairs N k).map (fun e ↦ s(e.1, e.2)) := by
  have hNpos : 0 < N := NeZero.pos N
  set d : ℕ := (b - a).val
  have hd_lt : d < N := (b - a).isLt
  have hba_eq : b = a + ⟨d % N, Nat.mod_lt d hNpos⟩ := by
    have hfin : (⟨d % N, Nat.mod_lt d hNpos⟩ : Fin N) = b - a := Fin.ext (Nat.mod_eq_of_lt hd_lt)
    rw [hfin, add_sub_cancel]
  have hab_sub : (a - b).val = N - d := by
    rw [← neg_sub b a, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  have hab_eq : a = b + ⟨(N - d) % N, Nat.mod_lt (N - d) hNpos⟩ := by
    have hfin : (⟨(N - d) % N, Nat.mod_lt (N - d) hNpos⟩ : Fin N) = a - b :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : N - d < N), hab_sub])
    rw [hfin, add_sub_cancel]
  rw [List.mem_map]
  rcases lt_trichotomy (2 * d) N with hlt | heq | hgt
  · refine ⟨(a, b), (mem_wsEdgePairs_iff (a, b)).mpr ?_, rfl⟩
    exact ⟨d, h1, Nat.le_min.mpr ⟨hk, by omega⟩, Or.inl hlt, Prod.ext rfl hba_eq⟩
  · by_cases ha : a.val < N / 2
    · refine ⟨(a, b), (mem_wsEdgePairs_iff (a, b)).mpr ?_, rfl⟩
      exact ⟨d, h1, Nat.le_min.mpr ⟨hk, by omega⟩, Or.inr ha, Prod.ext rfl hba_eq⟩
    · have hb : b.val < N / 2 := by
        have had : a.val + d = a.val + N / 2 := by omega
        have hval : b.val = (a.val + d) % N := by
          rw [hba_eq, Fin.val_add]
          simp [Nat.mod_eq_of_lt hd_lt]
        have hsub_lt : a.val + d - N < N / 2 := by omega
        rw [hval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hsub_lt
      refine ⟨(b, a), (mem_wsEdgePairs_iff (b, a)).mpr ?_, Sym2.eq_swap⟩
      exact ⟨N - d, by omega, Nat.le_min.mpr ⟨by omega, by omega⟩, Or.inr hb,
        Prod.ext rfl hab_eq⟩
  · refine ⟨(b, a), (mem_wsEdgePairs_iff (b, a)).mpr ?_, Sym2.eq_swap⟩
    exact ⟨N - d, by omega, Nat.le_min.mpr ⟨by omega, by omega⟩, Or.inl (by omega),
      Prod.ext rfl hab_eq⟩

/-- The clockwise list `wsEdgePairs N k` covers the exact undirected edge set of `ringGraph N k`:
`s(u, v)` appears in `(wsEdgePairs N k).map (fun e ↦ s(e.1, e.2))` if and only if
`(ringGraph N k).Adj u v`. -/
theorem mem_map_sym2_wsEdgePairs_iff {N k : ℕ} [NeZero N] (u v : Fin N) :
    s(u, v) ∈ (wsEdgePairs N k).map (fun e ↦ s(e.1, e.2)) ↔ (ringGraph N k).Adj u v := by
  constructor
  · intro h
    rw [List.mem_map] at h
    rcases h with ⟨e, he, hsym⟩
    have hadj := ringGraph_adj_of_mem_wsEdgePairs he
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← h1, ← h2]
    · rw [← h1, ← h2]; exact hadj.symm
  · intro hadj
    rw [ringGraph_adj_iff_or] at hadj
    rcases hadj with ⟨h1, hk⟩ | ⟨h1, hk⟩
    · rw [Sym2.eq_swap]
      exact sym2_mem_wsEdgePairs_of_sub h1 hk
    · exact sym2_mem_wsEdgePairs_of_sub h1 hk

/-- When `2 * k < N`, the clockwise edge list `wsEdgePairs N k` has exact length `N * k`. -/
theorem length_wsEdgePairs_of_two_mul_lt {N k : ℕ} [NeZero N] (hk : 2 * k < N) :
    (wsEdgePairs N k).length = N * k := by
  have hmin : min k (N / 2) = k := Nat.min_eq_left (by omega)
  rw [wsEdgePairs_def, hmin, List.length_flatMap]
  have hitem : ∀ m ∈ (List.finRange k).map (fun i ↦ i.val + 1),
      (((List.finRange N).filter (fun u : Fin N ↦ decide (2 * m < N ∨ u.val < N / 2))).map
        (fun u ↦ (u, u + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩))).length = N := by
    intro m hm
    rw [List.mem_map] at hm
    rcases hm with ⟨i, _, rfl⟩
    have h2m : 2 * (i.val + 1) < N := by omega
    have hflt :
        (List.finRange N).filter (fun u : Fin N ↦ decide (2 * (i.val + 1) < N ∨ u.val < N / 2)) =
          List.finRange N :=
      List.filter_eq_self.mpr fun u _ ↦ decide_eq_true (Or.inl h2m)
    rw [List.length_map, hflt, List.length_finRange]
  have hmap_const :
      ((List.finRange k).map (fun i ↦ i.val + 1)).map
          (fun m ↦ (((List.finRange N).filter
            (fun u : Fin N ↦ decide (2 * m < N ∨ u.val < N / 2))).map
            (fun u ↦ (u, u + ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩))).length) =
        List.replicate k N := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · simp
    · simp only [List.getElem_map, List.getElem_replicate]
      exact hitem _ (List.mem_map.mpr ⟨(List.finRange k)[i]'(by simpa using hi2),
        List.getElem_mem _, rfl⟩)
  rw [hmap_const, List.sum_replicate, smul_eq_mul, mul_comm]

/-- When `2 * k < N`, the ring graph `ringGraph N k` has exact edge count `N * k`. -/
theorem ncard_edgeSet_ringGraph_of_two_mul_lt {N k : ℕ} [NeZero N] (hk : 2 * k < N) :
    (ringGraph N k).edgeSet.ncard = N * k := by
  have hreg := isRegularOfDegree_ringGraph (N := N) (k := k) hk
  have hhand := (ringGraph N k).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin N, (ringGraph N k).degree v = 2 * (N * k) := by
    calc
      ∑ v : Fin N, (ringGraph N k).degree v = ∑ _v : Fin N, 2 * k :=
        Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = N * (2 * k) := by simp
      _ = 2 * (N * k) := by ring
  rw [← SimpleGraph.coe_edgeFinset (ringGraph N k), Set.ncard_coe_finset]
  omega

/-- Rewiring the edge `{u, v}` of `G` at anchor `u` to a new neighbor `w`. -/
def wsRewireEdge {N : ℕ} (G : SimpleGraph (Fin N)) (u v w : Fin N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet (insert s(u, w) (G.edgeSet \ {s(u, v)}))

theorem wsRewireEdge_def {N : ℕ} (G : SimpleGraph (Fin N)) (u v w : Fin N) :
    wsRewireEdge G u v w = SimpleGraph.fromEdgeSet (insert s(u, w) (G.edgeSet \ {s(u, v)})) :=
  rfl

/-- Under `G.Adj u v`, `w ≠ u`, and `¬ G.Adj u w`, `wsRewireEdge G u v w` replaces `{u, v}` by
`{u, w}` in `G.edgeSet` and strictly preserves `G.edgeSet.ncard`. -/
theorem ncard_edgeSet_wsRewireEdge {N : ℕ} (G : SimpleGraph (Fin N))
    {u v w : Fin N} (huv : G.Adj u v) (hwu : w ≠ u) (hnuw : ¬ G.Adj u w) :
    (wsRewireEdge G u v w).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have hdisj : Disjoint (insert s(u, w) (G.edgeSet \ {s(u, v)})) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he
    rcases he with rfl | ⟨heG, _⟩
    · simp [hwu.symm]
    · exact G.not_isDiag_of_mem_edgeSet heG
  have hedges : (wsRewireEdge G u v w).edgeSet = insert s(u, w) (G.edgeSet \ {s(u, v)}) := by
    rw [wsRewireEdge_def, SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
  have hfin : (wsRewireEdge G u v w).edgeFinset =
      insert s(u, w) (G.edgeFinset.erase s(u, v)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, hedges, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_erase, and_comm]
  have huv_mem : s(u, v) ∈ G.edgeFinset := by
    simpa [SimpleGraph.mem_edgeFinset] using huv
  have huw_not_mem : s(u, w) ∉ G.edgeFinset.erase s(u, v) := by
    intro h
    have hmem := (Finset.mem_erase.mp h).2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact hnuw hmem
  rw [← SimpleGraph.coe_edgeFinset (wsRewireEdge G u v w), Set.ncard_coe_finset,
    ← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset, hfin,
    Finset.card_insert_of_notMem huw_not_mem, Finset.card_erase_add_one huv_mem]

/-- Bernoulli `Bool` probability mass function with parameter `q : unitInterval`, defined via
Mathlib's canonical `ProbabilityTheory.bernoulliMeasure`. -/
noncomputable def wsBoolPMF (q : unitInterval) : PMF Bool :=
  (bernoulliMeasure true false q).toPMF

theorem wsBoolPMF_def (q : unitInterval) :
    wsBoolPMF q = (bernoulliMeasure true false q).toPMF :=
  rfl

@[simp]
theorem wsBoolPMF_apply_true (q : unitInterval) :
    wsBoolPMF q true = ENNReal.ofReal (q : ℝ) := by
  rw [wsBoolPMF_def, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by decide),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

@[simp]
theorem wsBoolPMF_apply_false (q : unitInterval) :
    wsBoolPMF q false = ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [wsBoolPMF_def, Measure.toPMF_apply,
    bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by decide) rfl,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

@[simp]
lemma wsBoolPMF_zero : wsBoolPMF 0 = PMF.pure false := by
  ext b
  cases b <;> simp

private lemma mem_support_wsBoolPMF_true {q : unitInterval} (hq : 0 < (q : ℝ)) :
    true ∈ (wsBoolPMF q).support := by
  simp [PMF.mem_support_iff, hq]

private lemma mem_support_wsBoolPMF_false {q : unitInterval} (hq : (q : ℝ) < 1) :
    false ∈ (wsBoolPMF q).support := by
  simp [PMF.mem_support_iff, hq]

/-- Uniform probability mass function on a nonempty finite set `s : Finset α`, defined via
Mathlib's canonical `MeasureTheory.Measure.uniformOfFinset`. -/
noncomputable def wsUniformPMF {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (s : Finset α) (hs : s.Nonempty) : PMF α :=
  @Measure.toPMF α _ _ _ (Measure.uniformOfFinset s) ⟨by
    classical
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (ENNReal.natCast_ne_top s.card)⟩

theorem wsUniformPMF_def {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (s : Finset α) (hs : s.Nonempty) :
    wsUniformPMF s hs =
      @Measure.toPMF α _ _ _ (Measure.uniformOfFinset s) ⟨by
        classical
        rw [Measure.uniformOfFinset_apply]
        simp only [Set.mem_univ, Finset.filter_true]
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr hs.card_pos.ne')
          (ENNReal.natCast_ne_top s.card)⟩ :=
  rfl

@[simp]
theorem wsUniformPMF_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    wsUniformPMF s hs a =
      let _ := Classical.propDecidable
      if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [wsUniformPMF_def, Measure.toPMF_apply, Measure.uniformOfFinset_apply_singleton]
  congr 1

private lemma mem_support_wsUniformPMF_iff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {s : Finset α} (hs : s.Nonempty) (a : α) :
    a ∈ (wsUniformPMF s hs).support ↔ a ∈ s := by
  classical
  have hcard_top : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top s.card
  simp [PMF.mem_support_iff, hcard_top]

/-- Valid Watts–Strogatz rewiring target vertices from anchor `u` in `G`: non-self vertices
currently not adjacent to `u`. -/
noncomputable def wsCandidates {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N) :
    Finset (Fin N) :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun w : Fin N ↦ w ≠ u ∧ ¬ G.Adj u w

theorem wsCandidates_def {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N) :
    wsCandidates G u =
      let _ := Classical.decRel G.Adj
      Finset.univ.filter fun w : Fin N ↦ w ≠ u ∧ ¬ G.Adj u w := rfl

@[simp, grind =]
theorem mem_wsCandidates_iff {N : ℕ} {G : SimpleGraph (Fin N)}
    {u w : Fin N} : w ∈ wsCandidates G u ↔ w ≠ u ∧ ¬ G.Adj u w := by
  classical
  simp [wsCandidates_def]

/-- Single Watts–Strogatz Markov transition step on edge representative `e = (u, v)`: with
probability `q`, rewires `{u, v}` to `{u, w}` with `w` chosen uniformly among valid non-neighbors
of `u` (if any exist and `G.Adj u v` holds); otherwise leaves `G` unchanged. -/
noncomputable def wsRewireStep {N : ℕ} (q : unitInterval) (e : Fin N × Fin N)
    (G : SimpleGraph (Fin N)) : PMF (SimpleGraph (Fin N)) :=
  @dite _ (G.Adj e.1 e.2 ∧ (wsCandidates G e.1).Nonempty) (Classical.propDecidable _)
    (fun h ↦ (wsBoolPMF q).bind fun doRewire ↦
      if doRewire then
        (wsUniformPMF (wsCandidates G e.1) h.2).map fun w ↦ wsRewireEdge G e.1 e.2 w
      else
        PMF.pure G)
    (fun _ ↦ PMF.pure G)

theorem wsRewireStep_def {N : ℕ} (q : unitInterval) (e : Fin N × Fin N)
    (G : SimpleGraph (Fin N)) :
    wsRewireStep q e G =
      @dite _ (G.Adj e.1 e.2 ∧ (wsCandidates G e.1).Nonempty) (Classical.propDecidable _)
        (fun h ↦ (wsBoolPMF q).bind fun doRewire ↦
          if doRewire then
            (wsUniformPMF (wsCandidates G e.1) h.2).map fun w ↦ wsRewireEdge G e.1 e.2 w
          else
            PMF.pure G)
        (fun _ ↦ PMF.pure G) :=
  rfl

@[simp]
lemma wsRewireStep_zero {N : ℕ} (e : Fin N × Fin N) (G : SimpleGraph (Fin N)) :
    wsRewireStep 0 e G = PMF.pure G := by
  classical
  rw [wsRewireStep_def]
  split_ifs with h
  · simp [wsBoolPMF_zero]
  · rfl

private lemma ncard_edgeSet_eq_of_mem_support_wsRewireStep {N : ℕ} {q : unitInterval}
    {e : Fin N × Fin N} {G G' : SimpleGraph (Fin N)}
    (hG' : G' ∈ (wsRewireStep q e G).support) :
    G'.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  rw [wsRewireStep_def] at hG'
  split_ifs at hG' with h
  · rw [PMF.mem_support_bind_iff] at hG'
    rcases hG' with ⟨doRewire, _, hstep⟩
    cases doRewire
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
      rw [hstep]
    · simp only [↓reduceIte, PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨w, hw, rfl⟩
      rw [mem_support_wsUniformPMF_iff h.2] at hw
      rw [mem_wsCandidates_iff] at hw
      exact ncard_edgeSet_wsRewireEdge G h.1 hw.1 hw.2
  · rw [PMF.mem_support_pure_iff] at hG'
    rw [hG']

/-- Sequential Markov composition of `wsRewireStep q` across a list of edge representatives. -/
noncomputable def wsFoldPMF {N : ℕ} (q : unitInterval)
    (es : List (Fin N × Fin N)) (μ : PMF (SimpleGraph (Fin N))) : PMF (SimpleGraph (Fin N)) :=
  es.foldl (fun acc e ↦ acc.bind (wsRewireStep q e)) μ

theorem wsFoldPMF_def {N : ℕ} (q : unitInterval)
    (es : List (Fin N × Fin N)) (μ : PMF (SimpleGraph (Fin N))) :
    wsFoldPMF q es μ = es.foldl (fun acc e ↦ acc.bind (wsRewireStep q e)) μ := rfl

@[simp, grind =]
theorem wsFoldPMF_nil {N : ℕ} (q : unitInterval) (μ : PMF (SimpleGraph (Fin N))) :
    wsFoldPMF q [] μ = μ := rfl

@[simp, grind =]
theorem wsFoldPMF_cons {N : ℕ} (q : unitInterval) (e : Fin N × Fin N)
    (es : List (Fin N × Fin N)) (μ : PMF (SimpleGraph (Fin N))) :
    wsFoldPMF q (e :: es) μ = wsFoldPMF q es (μ.bind (wsRewireStep q e)) := rfl

private lemma wsFoldPMF_zero {N : ℕ} :
    ∀ (es : List (Fin N × Fin N)) (G : SimpleGraph (Fin N)),
      wsFoldPMF 0 es (PMF.pure G) = PMF.pure G
  | [], _ => rfl
  | e :: es, G => by
    simp only [wsFoldPMF_cons, PMF.pure_bind, wsRewireStep_zero]
    exact wsFoldPMF_zero es G

private lemma ncard_edgeSet_eq_of_mem_support_wsFoldPMF {N : ℕ} {q : unitInterval} (m : ℕ) :
    ∀ (es : List (Fin N × Fin N)) (μ : PMF (SimpleGraph (Fin N)))
      (_hμ : ∀ G ∈ μ.support, G.edgeSet.ncard = m) {G' : SimpleGraph (Fin N)}
      (_hG' : G' ∈ (wsFoldPMF q es μ).support), G'.edgeSet.ncard = m
  | [], μ, hμ, G', hG' => by
    rw [wsFoldPMF_nil] at hG'
    exact hμ G' hG'
  | e :: es, μ, hμ, G', hG' => by
    rw [wsFoldPMF_cons] at hG'
    refine ncard_edgeSet_eq_of_mem_support_wsFoldPMF m es (μ.bind (wsRewireStep q e)) ?_ hG'
    intro G'' hG''
    rw [PMF.mem_support_bind_iff] at hG''
    rcases hG'' with ⟨G, hG, hstep⟩
    rw [ncard_edgeSet_eq_of_mem_support_wsRewireStep hstep, hμ G hG]

/-- The **Watts–Strogatz small-world random graph PMF** $\mathfrak{G}_{WS}(N, k, q)$ on
`SimpleGraph (Fin N)`, obtained by starting from the ring graph `ringGraph N k` and sequentially
applying `wsRewireStep q` across every edge representative in `wsEdgePairs N k`. -/
noncomputable def wattsStrogatzPMF (N k : ℕ) [NeZero N] (q : unitInterval) :
    PMF (SimpleGraph (Fin N)) :=
  wsFoldPMF q (wsEdgePairs N k) (PMF.pure (ringGraph N k))

theorem wattsStrogatzPMF_def (N k : ℕ) [NeZero N] (q : unitInterval) :
    wattsStrogatzPMF N k q = wsFoldPMF q (wsEdgePairs N k) (PMF.pure (ringGraph N k)) := rfl

/-- The **Watts–Strogatz small-world random graph probability measure** $\mathfrak{G}_{WS}(N, k, q)$
on `SimpleGraph (Fin N)`. -/
noncomputable def wattsStrogatzMeasure (N k : ℕ) [NeZero N] (q : unitInterval) :
    Measure (SimpleGraph (Fin N)) :=
  (wattsStrogatzPMF N k q).toMeasure

theorem wattsStrogatzMeasure_def (N k : ℕ) [NeZero N] (q : unitInterval) :
    wattsStrogatzMeasure N k q = (wattsStrogatzPMF N k q).toMeasure := rfl

/-- `wattsStrogatzMeasure N k q` is a probability measure for all `N ≥ 1`, `k : ℕ`, and
`q : unitInterval`. -/
instance instIsProbabilityMeasureWattsStrogatzMeasure (N k : ℕ) [NeZero N] (q : unitInterval) :
    IsProbabilityMeasure (wattsStrogatzMeasure N k q) := by
  rw [wattsStrogatzMeasure_def]
  infer_instance

/-- At rewiring probability `q = 0`, `wattsStrogatzPMF N k 0` concentrates on the ring graph
`ringGraph N k`. -/
@[simp, grind =]
theorem wattsStrogatzPMF_zero (N k : ℕ) [NeZero N] :
    wattsStrogatzPMF N k 0 = PMF.pure (ringGraph N k) :=
  wsFoldPMF_zero (wsEdgePairs N k) (ringGraph N k)

/-- At rewiring probability `q = 0`, `wattsStrogatzMeasure N k 0` is the Dirac mass at
`ringGraph N k`. -/
@[simp, grind =]
theorem wattsStrogatzMeasure_zero (N k : ℕ) [NeZero N] :
    wattsStrogatzMeasure N k 0 = Measure.dirac (ringGraph N k) := by
  rw [wattsStrogatzMeasure_def, wattsStrogatzPMF_zero, PMF.toMeasure_pure]

/-- Every graph `G` in the support of `wattsStrogatzPMF N k q` has the exact same edge cardinality
as `ringGraph N k` (in particular `N * k` when `2 * k < N`). -/
theorem ncard_edgeSet_eq_of_mem_support_wattsStrogatzPMF {N k : ℕ} [NeZero N] {q : unitInterval}
    {G : SimpleGraph (Fin N)} (hG : G ∈ (wattsStrogatzPMF N k q).support) :
    G.edgeSet.ncard = (ringGraph N k).edgeSet.ncard := by
  refine ncard_edgeSet_eq_of_mem_support_wsFoldPMF (ringGraph N k).edgeSet.ncard
    (wsEdgePairs N k) (PMF.pure (ringGraph N k)) ?_ hG
  intro G₀ hG₀
  rw [PMF.mem_support_pure_iff] at hG₀
  rw [hG₀]

/-- Almost every realization under `wattsStrogatzMeasure N k q` preserves the ring graph edge count
(and has exactly `N * k` edges when `2 * k < N`). -/
theorem wattsStrogatzMeasure_ae_edgeSet_ncard (N k : ℕ) [NeZero N] (q : unitInterval) :
    ∀ᵐ G ∂(wattsStrogatzMeasure N k q),
      G.edgeSet.ncard = (ringGraph N k).edgeSet.ncard := by
  rw [wattsStrogatzMeasure_def, MeasureTheory.ae_iff]
  change (wattsStrogatzPMF N k q).toMeasure
      {G : SimpleGraph (Fin N) | G.edgeSet.ncard = (ringGraph N k).edgeSet.ncard}ᶜ = 0
  rw [(wattsStrogatzPMF N k q).toMeasure_apply_eq_zero_iff
    (MeasurableSet.compl (MeasurableSet.of_discrete)), Set.disjoint_iff_inter_eq_empty]
  ext G
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  exact fun hG ↦ ncard_edgeSet_eq_of_mem_support_wattsStrogatzPMF hG

/-- Almost-every realization `G` under `wattsStrogatzMeasure N k q` admits unitary spectral
diagonalization of `G.adjMatrix ℂ` and the exact spectral complex Kuramoto solution. -/
theorem wattsStrogatzMeasure_ae_spectral_kuramoto (N k : ℕ) [NeZero N] (q : unitInterval) (γ : ℂ)
    (θ₀ : Fin N → ℂ) :
    ∀ᵐ G ∂(wattsStrogatzMeasure N k q), (∀ [DecidableRel G.Adj],
      let hH := G.isHermitian_adjMatrix ℂ
      let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
      let x₀ : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
      (U * Uᴴ = 1 ∧
        G.adjMatrix ℂ = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ ∧
        ∀ t : ℝ, complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
          U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
            (Uᴴ *ᵥ x₀))) ∧
      ∃ δ > (0 : ℝ),
        let θ : ℝ → Fin N → ℂ := fun t i ↦
          θ₀ i - Complex.I * Complex.log
            (complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i / Complex.exp (Complex.I * θ₀ i))
        θ 0 = θ₀ ∧
        IsComplexKuramotoSolOn (G.adjMatrix ℂ) γ (Metric.ball 0 δ) θ ∧
        ∀ t ∈ Metric.ball 0 δ, ∀ i : Fin N,
          Complex.exp (Complex.I * θ t i) = complexKuramotoState (G.adjMatrix ℂ) γ x₀ t i) := by
  exact Filter.Eventually.of_forall fun G _ ↦ simpleGraph_spectral_complexKuramoto G γ θ₀

private lemma mem_support_wsFoldPMF_stay {N : ℕ} {q : unitInterval} (hq : (q : ℝ) < 1) :
    ∀ (es : List (Fin N × Fin N)) {μ : PMF (SimpleGraph (Fin N))} {G : SimpleGraph (Fin N)},
      G ∈ μ.support → G ∈ (wsFoldPMF q es μ).support
  | [], _, _, hG => hG
  | e :: es, μ, G, hG => by
    rw [wsFoldPMF_cons]
    refine mem_support_wsFoldPMF_stay hq es ?_
    rw [PMF.mem_support_bind_iff]
    refine ⟨G, hG, ?_⟩
    classical
    rw [wsRewireStep_def]
    split_ifs with h
    · rw [PMF.mem_support_bind_iff]
      refine ⟨false, mem_support_wsBoolPMF_false hq, ?_⟩
      simp
    · simp

/-- **Non-trivial small-world support witness**: on `N = 4, k = 1` with interior rewiring
probability `0 < (q : ℝ) < 1`, `wattsStrogatzPMF 4 1 q` puts strictly positive probability on
both the original ring graph `ringGraph 4 1` (the 4-cycle) and the strictly rewired graph
`G₁ = wsRewireEdge (ringGraph 4 1) 0 1 2 ≠ ringGraph 4 1`, preserving `G₁.edgeSet.ncard = 4`. -/
theorem wattsStrogatz_smallWorld_nontrivial_witness {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    (let G₁ : SimpleGraph (Fin 4) := wsRewireEdge (ringGraph 4 1) 0 1 2
    ringGraph 4 1 ∈ (wattsStrogatzPMF 4 1 q).support ∧
      G₁ ∈ (wattsStrogatzPMF 4 1 q).support ∧
      G₁ ≠ ringGraph 4 1 ∧
      G₁.edgeSet.ncard = 4) := by
  intro G₁
  have hstay0 : ringGraph 4 1 ∈ (wattsStrogatzPMF 4 1 q).support :=
    mem_support_wsFoldPMF_stay hq1 (wsEdgePairs 4 1)
      ((PMF.mem_support_pure_iff _ _).mpr rfl)
  have hhead : wsEdgePairs 4 1 =
      (0, 1) :: [(1, 2), (2, 3), (3, 0)] := by decide
  have hadj01 : (ringGraph 4 1).Adj 0 1 := by decide
  have hcand2 : (2 : Fin 4) ∈ wsCandidates (ringGraph 4 1) 0 := by
    rw [mem_wsCandidates_iff]
    refine ⟨by decide, ?_⟩
    decide
  have hstep1 : G₁ ∈ (wsRewireStep q (0, 1) (ringGraph 4 1)).support := by
    classical
    rw [wsRewireStep_def]
    split_ifs with hcond
    · rw [PMF.mem_support_bind_iff]
      refine ⟨true, mem_support_wsBoolPMF_true hq0, ?_⟩
      simp only [↓reduceIte, PMF.mem_support_map_iff]
      exact ⟨2, (mem_support_wsUniformPMF_iff hcond.2 2).mpr hcand2, rfl⟩
    · exfalso
      exact hcond ⟨hadj01, ⟨2, hcand2⟩⟩
  have hmem_G1 : G₁ ∈ (wattsStrogatzPMF 4 1 q).support := by
    rw [wattsStrogatzPMF_def, hhead, wsFoldPMF_cons, PMF.pure_bind]
    exact mem_support_wsFoldPMF_stay hq1 [(1, 2), (2, 3), (3, 0)] hstep1
  have hne : G₁ ≠ ringGraph 4 1 := by
    intro h
    have h02_G1 : G₁.Adj 0 2 := by
      simp only [G₁, wsRewireEdge_def, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, ne_eq]
      exact ⟨Or.inl trivial, by decide⟩
    have h02_ring : ¬ (ringGraph 4 1).Adj 0 2 := by decide
    exact h02_ring (h ▸ h02_G1)
  have hcard : G₁.edgeSet.ncard = 4 := by
    rw [ncard_edgeSet_eq_of_mem_support_wattsStrogatzPMF hmem_G1,
      ncard_edgeSet_ringGraph_of_two_mul_lt (N := 4) (k := 1) (by omega)]
  exact ⟨hstay0, hmem_G1, hne, hcard⟩

/-- For `N = 4, k = 1` and interior rewiring probability `0 < (q : ℝ) < 1`,
`wattsStrogatzMeasure 4 1 q` assigns strictly positive probability to both `ringGraph 4 1` and
the strictly rewired graph `wsRewireEdge (ringGraph 4 1) 0 1 2`. -/
theorem wattsStrogatzMeasure_smallWorld_pos {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    (let G₁ : SimpleGraph (Fin 4) := wsRewireEdge (ringGraph 4 1) 0 1 2
    0 < wattsStrogatzMeasure 4 1 q {ringGraph 4 1} ∧
      0 < wattsStrogatzMeasure 4 1 q {G₁}) := by
  intro G₁
  rcases wattsStrogatz_smallWorld_nontrivial_witness hq0 hq1 with ⟨h0, h1, _, _⟩
  rw [wattsStrogatzMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  exact ⟨pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp h0),
    pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp h1)⟩

/-- **Concrete Watts–Strogatz parameter witness** ($N = 200, k = 10, q = 0.1$):
`wattsStrogatzMeasure 200 10 q` defines a probability measure on `SimpleGraph (Fin 200)` supported
almost surely on `2000`-edge small-world graphs admitting unitary spectral diagonalization and the
exact spectral complex Kuramoto evaluation. -/
theorem wattsStrogatz_fig4_witness (γ : ℂ) (θ₀ : Fin 200 → ℂ) :
    (let q : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    IsProbabilityMeasure (wattsStrogatzMeasure 200 10 q) ∧
      (∀ᵐ G ∂(wattsStrogatzMeasure 200 10 q), G.edgeSet.ncard = 2000) ∧
      ∀ᵐ G ∂(wattsStrogatzMeasure 200 10 q), ∀ [DecidableRel G.Adj],
        let hH := G.isHermitian_adjMatrix ℂ
        let U : Matrix (Fin 200) (Fin 200) ℂ := hH.eigenvectorUnitary
        let x₀ : Fin 200 → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
        ∀ t : ℝ, complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
          U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
            (Uᴴ *ᵥ x₀))) := by
  intro q
  refine ⟨instIsProbabilityMeasureWattsStrogatzMeasure 200 10 q, ?_, ?_⟩
  · filter_upwards [wattsStrogatzMeasure_ae_edgeSet_ncard 200 10 q] with G hG
    rwa [ncard_edgeSet_ringGraph_of_two_mul_lt (N := 200) (k := 10) (by omega)] at hG
  · filter_upwards [wattsStrogatzMeasure_ae_spectral_kuramoto 200 10 q γ θ₀] with G hG _
    exact (hG).1.2.2

end WattsStrogatz

end Papers.arxiv_2105_04923
