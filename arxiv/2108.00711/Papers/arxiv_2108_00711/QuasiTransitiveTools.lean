module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "Existence of ground
   state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs",
   arXiv:2108.00711, https://arxiv.org/abs/2108.00711. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.Grid.Periodic
public import Papers.arxiv_2108_00711.Sobolev

/-!
# Quasi-Transitive Graph Actions, Lattice Periodicity, and Component Cutoffs

Discrete geometric and functional-analytic tools for semilinear Schrödinger equations on integer
lattices $\mathbb{Z}^d$ and general locally finite quasi-transitive graphs:

1. **Orbit transversals, bounded degree, and $\Gamma$-invariant bounds**:
   subgroup characterization of `SimpleGraph.IsQuasiTransitiveAction`, finite orbit transversal
   finsets, automatic `SimpleGraph.HasBoundedDegree` for locally finite graphs under
   quasi-transitive group actions, uniform positive lower and upper bounds for strictly positive
   $\Gamma$-invariant potentials, and orbit-aligned constant-target subsequence extraction.
2. **Integer lattice periodicity subgroup (`GraphSchrodinger.intLatticePeriodSubgroup`)**:
   the $T\mathbb{Z}^d$ translation subgroup inside `SimpleGraph.intLatticeGraph d ≃g
   SimpleGraph.intLatticeGraph d`, its quasi-transitive action for $T > 0$ via the fundamental cube
   $\Omega_{d,T} = [0, T)^d \cap \mathbb{Z}^d$, unconditional vertex-transitivity and
   quasi-transitivity of `SimpleGraph.intLatticeGraph d` for all $d \in \mathbb{N}$, and
   invariance of $T$-periodic functions under `intLatticePeriodSubgroup d T`.
3. **Cofinite filter, graph distance, and connected-component Sobolev cutoffs**:
   identity between `Filter.cofinite` and `Filter.atTop.comap (fun x ↦ G.dist x x₀)` on connected
   locally finite graphs via `SimpleGraph.finsetRootedWalkLength`, propagation of escape to
   `Filter.cofinite` along automorphism sequences across reachable vertices, the
   constant-subsequence versus `Filter.cofinite`-escape dichotomy on arbitrary vertex types, and the
   connected-component cutoff `GraphSchrodinger.sobolevRestrictComp` on `SobolevH1 G` preserving
   pointwise solutions of autonomous limit equations $-\Delta u + P_0 u = g(u)$ with $g(0) = 0$.
4. **Non-vertex-transitive quasi-transitive infinite witness
   (`GraphSchrodinger.biInfiniteCombGraph`)**:
   the bi-infinite comb graph on $\mathbb{Z} \times \mathrm{Bool}$ (spine vertices of degree $3$ and
   pendant teeth of degree $1$), proved locally finite, connected, quasi-transitive via horizontal
   integer shifts, and strictly non-vertex-transitive.

## Main declarations

* `GraphSchrodinger.instIsIsometricActionSubgroup`,
  `GraphSchrodinger.isQuasiTransitiveAction_subgroup_iff`,
  `GraphSchrodinger.exists_finset_orbit_reps`,
  `GraphSchrodinger.exists_nonempty_finset_orbit_reps`,
  `GraphSchrodinger.degree_smul`,
  `GraphSchrodinger.exists_hasBoundedDegree_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_hasBoundedDegree_of_isQuasiTransitive`,
  `GraphSchrodinger.exists_pos_bounds_of_invariant_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_subseq_orbit_eq`.
* `GraphSchrodinger.intLatticePeriodSubgroup`,
  `GraphSchrodinger.mem_intLatticePeriodSubgroup_iff`,
  `GraphSchrodinger.finite_orbitRel_quotient_intLatticePeriodSubgroup`,
  `GraphSchrodinger.isQuasiTransitiveAction_intLatticePeriodSubgroup`,
  `GraphSchrodinger.isVertexTransitive_intLatticeGraph`,
  `GraphSchrodinger.isQuasiTransitive_intLatticeGraph`,
  `GraphSchrodinger.invariant_intLatticePeriodSubgroup_of_isLatticePeriodic`,
  `GraphSchrodinger.translate_two_mem_intLatticePeriodSubgroup`,
  `GraphSchrodinger.translate_one_notMem_intLatticePeriodSubgroup`.
* `GraphSchrodinger.finite_setOf_dist_le_of_connected`,
  `GraphSchrodinger.cofinite_eq_comap_dist_of_connected`,
  `GraphSchrodinger.tendsto_cofinite_apply_of_reachable`,
  `GraphSchrodinger.tendsto_cofinite_smul_of_reachable`,
  `GraphSchrodinger.exists_const_subseq_or_tendsto_cofinite`,
  `GraphSchrodinger.memℓp_indicator_reachable`,
  `GraphSchrodinger.sobolevRestrictComp`,
  `GraphSchrodinger.sobolevRestrictComp_apply_of_reachable`,
  `GraphSchrodinger.sobolevRestrictComp_apply_of_not_reachable`,
  `GraphSchrodinger.abs_sobolevRestrictComp_le`,
  `GraphSchrodinger.combLaplacian_sobolevRestrictComp`,
  `GraphSchrodinger.isPointwiseSolution_sobolevRestrictComp`,
  `GraphSchrodinger.isWeakCcSolution_sobolevRestrictComp`,
  `GraphSchrodinger.sobolevRestrictComp_ne_zero_of_apply_ne_zero`.
* `GraphSchrodinger.biInfiniteCombGraph`,
  `GraphSchrodinger.biInfiniteCombNeighbors`,
  `GraphSchrodinger.instLocallyFiniteBiInfiniteCombGraph`,
  `GraphSchrodinger.connected_biInfiniteCombGraph`,
  `GraphSchrodinger.degree_biInfiniteCombGraph_false`,
  `GraphSchrodinger.degree_biInfiniteCombGraph_true`,
  `GraphSchrodinger.biInfiniteCombShift`,
  `GraphSchrodinger.isQuasiTransitive_biInfiniteCombGraph`,
  `GraphSchrodinger.not_isVertexTransitive_biInfiniteCombGraph`.

## Source correspondence

Read against `NLS.tex` (B. Hua and W. Xu):
* Section 1 (`\label{thm1}`, `\label{thm2}`, `\label{rmk1}`, `\label{thm3}`, lines 95–97, 111–160)
  and Section 2 (`\label{bdd geo}`, `\label{bdd ptt}`, lines 165–168, 220–223):
  `GraphSchrodinger.isQuasiTransitiveAction_subgroup_iff`,
  `GraphSchrodinger.exists_hasBoundedDegree_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_hasBoundedDegree_of_isQuasiTransitive`,
  `GraphSchrodinger.exists_pos_bounds_of_invariant_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.intLatticePeriodSubgroup`,
  `GraphSchrodinger.isQuasiTransitiveAction_intLatticePeriodSubgroup`,
  `GraphSchrodinger.isVertexTransitive_intLatticeGraph`,
  `GraphSchrodinger.isQuasiTransitive_intLatticeGraph`,
  `GraphSchrodinger.invariant_intLatticePeriodSubgroup_of_isLatticePeriodic`,
  `GraphSchrodinger.cofinite_eq_comap_dist_of_connected`,
  `GraphSchrodinger.biInfiniteCombGraph`,
  `GraphSchrodinger.isQuasiTransitive_biInfiniteCombGraph`,
  `GraphSchrodinger.not_isVertexTransitive_biInfiniteCombGraph`.
* Section 4 (lines 361–367, 404–418) and Section 5 (lines 457–503):
  `GraphSchrodinger.exists_finset_orbit_reps`,
  `GraphSchrodinger.exists_subseq_orbit_eq`,
  `GraphSchrodinger.tendsto_cofinite_apply_of_reachable`,
  `GraphSchrodinger.exists_const_subseq_or_tendsto_cofinite`,
  `GraphSchrodinger.sobolevRestrictComp`,
  `GraphSchrodinger.combLaplacian_sobolevRestrictComp`,
  `GraphSchrodinger.isPointwiseSolution_sobolevRestrictComp`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2108_00711

/-! ### 1. Cofinite Dichotomy Helper and Quasi-Transitive Action Tools -/

section CofiniteDichotomy

/-- Any sequence `z : ℕ → V` either admits a constant subsequence along a strictly increasing index
map or tends to `Filter.cofinite`. -/
theorem exists_const_subseq_or_tendsto_cofinite {V : Type*} (z : ℕ → V) :
    (∃ (z₀ : V) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ k : ℕ, z (σ k) = z₀) ∨
      Tendsto z atTop Filter.cofinite := by
  by_cases h : Tendsto z atTop Filter.cofinite
  · exact Or.inr h
  · refine Or.inl ?_
    have hex_fin : ∃ F : Set V, F.Finite ∧ ∀ N : ℕ, ∃ n ≥ N, z n ∈ F := by
      by_contra! hall
      refine h fun s hs ↦ ?_
      rw [Filter.mem_map, Filter.mem_atTop_sets]
      obtain ⟨N, hN⟩ := hall sᶜ (Filter.mem_cofinite.mp hs)
      exact ⟨N, fun n hn ↦ Set.notMem_compl_iff.mp (hN n hn)⟩
    obtain ⟨F, hF, hfreq⟩ := hex_fin
    have hex_pt : ∃ z₀ : V, ∀ M : ℕ, ∃ n > M, z n = z₀ := by
      by_contra! hfin
      choose B hB using hfin
      let K : ℕ := hF.toFinset.sup B + 1
      obtain ⟨n, hnK, hnF⟩ := hfreq K
      have hle : B (z n) ≤ hF.toFinset.sup B := Finset.le_sup (hF.mem_toFinset.mpr hnF)
      exact hB (z n) n (by omega) rfl
    obtain ⟨z₀, hz₀⟩ := hex_pt
    let next (M : ℕ) : ℕ := Classical.choose (hz₀ M)
    have hgt (M : ℕ) : M < next M := (Classical.choose_spec (hz₀ M)).1
    have heq (M : ℕ) : z (next M) = z₀ := (Classical.choose_spec (hz₀ M)).2
    let σ : ℕ → ℕ := fun k ↦ Nat.rec (next 0) (fun _ m ↦ next m) k
    refine ⟨z₀, σ, strictMono_nat_of_lt_succ fun k ↦ hgt (σ k), fun k ↦ ?_⟩
    cases k <;> exact heq _

end CofiniteDichotomy

section QuasiTransitiveTools

variable {V : Type*}

/-- Any subgroup of a group acting isometrically on `G` also acts isometrically on `G`. -/
instance instIsIsometricActionSubgroup (G : SimpleGraph V) {H : Type*} [Group H] [MulAction H V]
    [G.IsIsometricAction H] (Γ : Subgroup H) : G.IsIsometricAction Γ where
  adj_smul_iff g {u v} := G.adj_smul (g : H) u v

/-- A subgroup `Γ : Subgroup (G ≃g G)` acts quasi-transitively on `G` if and only if its vertex
orbit quotient `MulAction.orbitRel.Quotient Γ V` is finite. -/
theorem isQuasiTransitiveAction_subgroup_iff (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)) :
    G.IsQuasiTransitiveAction Γ ↔ Finite (MulAction.orbitRel.Quotient Γ V) := by
  rw [SimpleGraph.isQuasiTransitiveAction_iff]
  exact and_iff_left inferInstance

/-- Any quasi-transitive group action on `G` admits a finite set `Ω : Finset V` intersecting every
`Γ`-orbit. -/
theorem exists_finset_orbit_reps {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) :
    ∃ Ω : Finset V, ∀ y : V, ∃ g : Γ, g • y ∈ Ω := by
  classical
  have hfin : Finite (MulAction.orbitRel.Quotient Γ V) :=
    (SimpleGraph.isQuasiTransitiveAction_iff.mp hqt).1
  cases nonempty_fintype (MulAction.orbitRel.Quotient Γ V)
  refine ⟨(Finset.univ : Finset (MulAction.orbitRel.Quotient Γ V)).image Quotient.out, fun y ↦ ?_⟩
  let q : MulAction.orbitRel.Quotient Γ V := ⟦y⟧
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • y = q.out := Quotient.exact (Quotient.out_eq q)
  exact ⟨g, hg ▸ Finset.mem_image_of_mem Quotient.out (Finset.mem_univ q)⟩

/-- On a nonempty vertex type, any quasi-transitive group action on `G` admits a nonempty finite
orbit transversal `Ω : Finset V`. -/
theorem exists_nonempty_finset_orbit_reps [Nonempty V] {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) :
    ∃ Ω : Finset V, Ω.Nonempty ∧ ∀ y : V, ∃ g : Γ, g • y ∈ Ω := by
  obtain ⟨Ω, hΩ⟩ := exists_finset_orbit_reps hqt
  obtain ⟨y₀⟩ := ‹Nonempty V›
  obtain ⟨g₀, hg₀⟩ := hΩ y₀
  exact ⟨Ω, ⟨g₀ • y₀, hg₀⟩, hΩ⟩

/-- Vertex degree is invariant under any isometric group action on a locally finite simple graph. -/
@[simp, grind =]
theorem degree_smul (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    [G.IsIsometricAction Γ] (g : Γ) (x : V) :
    G.degree (g • x) = G.degree x := by
  rw [← SimpleGraph.mulActionIso_apply G g x]
  convert (G.mulActionIso g).degree_eq x

/-- Every locally finite graph admitting a quasi-transitive group action has uniformly bounded
vertex degree. -/
theorem exists_hasBoundedDegree_of_isQuasiTransitiveAction {G : SimpleGraph V} [G.LocallyFinite]
    {Γ : Type*} [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) :
    ∃ d : ℕ, G.HasBoundedDegree d := by
  have : G.IsIsometricAction Γ := (SimpleGraph.isQuasiTransitiveAction_iff.mp hqt).2
  obtain ⟨Ω, hΩ⟩ := exists_finset_orbit_reps hqt
  refine ⟨Ω.sup fun z ↦ G.degree z, SimpleGraph.hasBoundedDegree_iff.mpr fun y ↦ ?_⟩
  obtain ⟨g, hg⟩ := hΩ y
  rw [G.encard_neighborSet, Nat.cast_le, ← degree_smul G g y]
  exact Finset.le_sup (f := fun z ↦ G.degree z) hg

/-- Every locally finite quasi-transitive simple graph has uniformly bounded vertex degree. -/
theorem exists_hasBoundedDegree_of_isQuasiTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (hqt : G.IsQuasiTransitive) :
    ∃ d : ℕ, G.HasBoundedDegree d :=
  exists_hasBoundedDegree_of_isQuasiTransitiveAction (Γ := G ≃g G)
    (SimpleGraph.isQuasiTransitiveAction_iff.mpr
      ⟨SimpleGraph.isQuasiTransitive_iff.mp hqt, inferInstance⟩)

/-- Every strictly positive `Γ`-invariant real potential on a nonempty graph admitting a
quasi-transitive `Γ`-action is uniformly bounded below by a positive constant and uniformly bounded
above. -/
theorem exists_pos_bounds_of_invariant_of_isQuasiTransitiveAction [Nonempty V] {G : SimpleGraph V}
    {Γ : Type*} [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) {P : V → ℝ}
    (hinv : ∀ (g : Γ) (x : V), P (g • x) = P x) (hpos : ∀ x : V, 0 < P x) :
    (∃ c₁ > (0 : ℝ), ∀ x : V, c₁ ≤ P x) ∧ (∃ c₂ > (0 : ℝ), ∀ x : V, P x ≤ c₂) := by
  obtain ⟨Ω, hΩne, hΩ⟩ := exists_nonempty_finset_orbit_reps hqt
  obtain ⟨x₁, _, hmin⟩ := Ω.exists_min_image P hΩne
  obtain ⟨x₂, _, hmax⟩ := Ω.exists_max_image P hΩne
  refine ⟨⟨P x₁, hpos x₁, fun x ↦ ?_⟩, ⟨P x₂, hpos x₂, fun x ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := hΩ x
    rw [← hinv g x]
    exact hmin (g • x) hg
  · obtain ⟨g, hg⟩ := hΩ x
    rw [← hinv g x]
    exact hmax (g • x) hg

/-- Given a quasi-transitive action of `Γ` on `G` and any vertex sequence `y : ℕ → V`, there exist
a target vertex `x₀ : V`, group elements `g : ℕ → Γ`, and a strictly increasing subsequence
`σ : ℕ → ℕ` such that `g k • y (σ k) = x₀` for all `k`. -/
theorem exists_subseq_orbit_eq {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) (y : ℕ → V) :
    ∃ (x₀ : V) (g : ℕ → Γ) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ k : ℕ, g k • y (σ k) = x₀ := by
  obtain ⟨Ω, hΩ⟩ := exists_finset_orbit_reps hqt
  choose γ hγ using fun n ↦ hΩ (y n)
  rcases exists_const_subseq_or_tendsto_cofinite (fun n ↦ γ n • y n) with
    ⟨x₀, σ, hσ, heq⟩ | hcof
  · exact ⟨x₀, fun k ↦ γ (σ k), σ, hσ, heq⟩
  · exfalso
    have hmem : (Ω : Set V)ᶜ ∈ (Filter.cofinite : Filter V) := by
      rw [Filter.mem_cofinite, compl_compl]
      exact Ω.finite_toSet
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcof hmem)
    exact hN N le_rfl (hγ N)

end QuasiTransitiveTools

/-! ### 2. Integer Lattice Automorphisms and $T$-Periodic Translation Subgroup -/

section IntLatticePeriodSubgroup

/-- Subgroup of `SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d` consisting of
translations by period-lattice vectors `(T : ℤ) • k` ($k \in \mathbb{Z}^d$). -/
def intLatticePeriodSubgroup (d T : ℕ) :
    Subgroup (SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d) where
  carrier := {φ | ∃ k : Fin d → ℤ, φ = SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)}
  one_mem' := ⟨0, by ext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₂ + k₁, ?_⟩
    ext x
    simp [RelIso.mul_apply, smul_add, add_assoc]
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    ext x i
    change (SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)).symm x i =
      SimpleGraph.intLatticeTranslateIso ((T : ℤ) • (-k)) x i
    simp [sub_eq_add_neg]

lemma intLatticePeriodSubgroup_def (d T : ℕ) :
    (intLatticePeriodSubgroup d T :
        Set (SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d)) =
      {φ | ∃ k : Fin d → ℤ, φ = SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k)} := rfl

@[simp, grind =]
lemma mem_intLatticePeriodSubgroup_iff {d T : ℕ}
    {φ : SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d} :
    φ ∈ intLatticePeriodSubgroup d T ↔
      ∃ k : Fin d → ℤ, φ = SimpleGraph.intLatticeTranslateIso ((T : ℤ) • k) := Iff.rfl

/-- For any positive period $T > 0$, the orbit quotient of $\mathbb{Z}^d$ modulo
`intLatticePeriodSubgroup d T` is finite. -/
theorem finite_orbitRel_quotient_intLatticePeriodSubgroup {d T : ℕ} (hT : 0 < T) :
    Finite (MulAction.orbitRel.Quotient (intLatticePeriodSubgroup d T) (Fin d → ℤ)) := by
  let q : ↥(Combinatorics.Grid.latticeFundamentalCube d T) →
      MulAction.orbitRel.Quotient (intLatticePeriodSubgroup d T) (Fin d → ℤ) :=
    fun r ↦ ⟦r.1⟧
  refine Finite.of_surjective q (Quotient.ind fun x ↦ ?_)
  refine ⟨⟨Combinatorics.Grid.latticePeriodMod T x,
    Combinatorics.Grid.latticePeriodMod_mem_latticeFundamentalCube hT x⟩, Quotient.sound ?_⟩
  change ∃ g : intLatticePeriodSubgroup d T, g • x = Combinatorics.Grid.latticePeriodMod T x
  refine ⟨⟨SimpleGraph.intLatticeTranslateIso
      ((T : ℤ) • (-Combinatorics.Grid.latticePeriodQuot T x)),
    ⟨-Combinatorics.Grid.latticePeriodQuot T x, rfl⟩⟩, ?_⟩
  change SimpleGraph.intLatticeTranslateIso
      ((T : ℤ) • (-Combinatorics.Grid.latticePeriodQuot T x)) x =
    Combinatorics.Grid.latticePeriodMod T x
  rw [SimpleGraph.intLatticeTranslateIso_apply, smul_neg, ← sub_eq_add_neg,
    Combinatorics.Grid.sub_smul_latticePeriodQuot_eq_latticePeriodMod]

/-- For any positive period $T > 0$, `intLatticePeriodSubgroup d T` acts quasi-transitively on
`SimpleGraph.intLatticeGraph d`. -/
theorem isQuasiTransitiveAction_intLatticePeriodSubgroup {d T : ℕ} (hT : 0 < T) :
    (SimpleGraph.intLatticeGraph d).IsQuasiTransitiveAction (intLatticePeriodSubgroup d T) :=
  (isQuasiTransitiveAction_subgroup_iff (SimpleGraph.intLatticeGraph d)
    (intLatticePeriodSubgroup d T)).mpr (finite_orbitRel_quotient_intLatticePeriodSubgroup hT)

/-- The integer lattice graph `SimpleGraph.intLatticeGraph d` is vertex-transitive for every
dimension $d \in \mathbb{N}$ (including $d = 0$). -/
theorem isVertexTransitive_intLatticeGraph (d : ℕ) :
    (SimpleGraph.intLatticeGraph d).IsVertexTransitive :=
  SimpleGraph.isVertexTransitive_iff.mpr fun u v ↦
    ⟨SimpleGraph.intLatticeTranslateIso (v - u), by simp⟩

/-- The integer lattice graph `SimpleGraph.intLatticeGraph d` is quasi-transitive for every
dimension $d \in \mathbb{N}$ (including $d = 0$). -/
theorem isQuasiTransitive_intLatticeGraph (d : ℕ) :
    (SimpleGraph.intLatticeGraph d).IsQuasiTransitive :=
  (isVertexTransitive_intLatticeGraph d).isQuasiTransitive

/-- Every $T$-periodic function on $\mathbb{Z}^d$ is invariant under the action of
`intLatticePeriodSubgroup d T`. -/
theorem invariant_intLatticePeriodSubgroup_of_isLatticePeriodic {α : Type*} {d T : ℕ}
    {h : (Fin d → ℤ) → α} (hper : Combinatorics.Grid.IsLatticePeriodic T h)
    (g : intLatticePeriodSubgroup d T) (x : Fin d → ℤ) :
    h (g • x) = h x := by
  obtain ⟨k, hk⟩ := mem_intLatticePeriodSubgroup_iff.mp g.2
  change h ((g : SimpleGraph.intLatticeGraph d ≃g SimpleGraph.intLatticeGraph d) x) = h x
  rw [hk]
  exact hper.intLatticeTranslateIso_smul k x

/-- Positive `[Nontrivial]` witness: translation by $2$ on $\mathbb{Z}^1$ belongs to
`intLatticePeriodSubgroup 1 2`. -/
theorem translate_two_mem_intLatticePeriodSubgroup :
    SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (2 : ℤ)) ∈
      intLatticePeriodSubgroup 1 2 :=
  mem_intLatticePeriodSubgroup_iff.mpr ⟨fun _ ↦ 1, by congr⟩

/-- Negative `[Nontrivial]` witness: unit translation by $1$ on $\mathbb{Z}^1$ does not belong to
`intLatticePeriodSubgroup 1 2`. -/
theorem translate_one_notMem_intLatticePeriodSubgroup :
    SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (1 : ℤ)) ∉
      intLatticePeriodSubgroup 1 2 := by
  rw [mem_intLatticePeriodSubgroup_iff]
  rintro ⟨k, hk⟩
  have h0 := congr_fun (DFunLike.congr_fun hk 0) 0
  simp only [SimpleGraph.intLatticeTranslateIso_apply, Pi.add_apply, Pi.zero_apply, zero_add,
    Pi.smul_apply, Nat.cast_ofNat, smul_eq_mul] at h0
  omega

end IntLatticePeriodSubgroup

/-! ### 3. Cofinite Filter, Graph Distance, and Connected-Component Cutoffs -/

section CofiniteAndDist

variable {V : Type*}

/-- In any connected locally finite simple graph `G`, every metric ball `{x : V | G.dist x x₀ ≤ R}`
is finite. -/
theorem finite_setOf_dist_le_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) (R : ℕ) :
    {x : V | G.dist x x₀ ≤ R}.Finite := by
  classical
  let B : Finset V :=
    (Finset.range (R + 1)).biUnion fun k ↦ (G.finsetRootedWalkLength k x₀).image Sigma.fst
  refine B.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ x
  have hk : G.dist x₀ x < R + 1 := by
    rw [G.dist_comm]
    exact Nat.lt_succ_of_le hx
  refine Finset.mem_biUnion.mpr ⟨G.dist x₀ x, Finset.mem_range.mpr hk, ?_⟩
  exact Finset.mem_image.mpr ⟨⟨x, p⟩, SimpleGraph.mem_finsetRootedWalkLength.mpr hp, rfl⟩

/-- On any connected locally finite simple graph `G`, `Filter.cofinite` coincides with the pullback
of `Filter.atTop` along graph distance `fun x ↦ G.dist x x₀` to any basepoint `x₀ : V`. -/
theorem cofinite_eq_comap_dist_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x₀ : V) :
    (Filter.cofinite : Filter V) = Filter.atTop.comap (fun x ↦ G.dist x x₀) := by
  ext s
  rw [Filter.mem_cofinite, Filter.mem_comap]
  constructor
  · intro hs
    refine ⟨Set.Ici (hs.toFinset.sup (fun x ↦ G.dist x x₀) + 1), Filter.Ici_mem_atTop _,
      fun x hx ↦ ?_⟩
    by_contra hxs
    have hle := Finset.le_sup (f := fun y ↦ G.dist y x₀) (hs.mem_toFinset.mpr hxs)
    have hge : hs.toFinset.sup (fun y ↦ G.dist y x₀) + 1 ≤ G.dist x x₀ := hx
    omega
  · rintro ⟨t, ht, hts⟩
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp ht
    refine (finite_setOf_dist_le_of_connected hconn x₀ R).subset fun x hxs ↦ ?_
    change G.dist x x₀ ≤ R
    by_contra hgt
    exact hxs (hts (hR (G.dist x x₀) (by omega)))

private lemma tendsto_cofinite_apply_of_adj {G : SimpleGraph V} [G.LocallyFinite] {x y : V}
    (hadj : G.Adj x y) {g : ℕ → (G ≃g G)} (hy : Tendsto (fun n ↦ g n y) atTop Filter.cofinite) :
    Tendsto (fun n ↦ g n x) atTop Filter.cofinite := by
  intro s hs
  have hsfin : sᶜ.Finite := Filter.mem_cofinite.mp hs
  let K : Set V := ⋃ z ∈ sᶜ, G.neighborSet z
  have hK : K.Finite := hsfin.biUnion fun z _ ↦ Set.toFinite (G.neighborSet z)
  have hKmem : Kᶜ ∈ (Filter.cofinite : Filter V) := by
    rw [Filter.mem_cofinite, compl_compl]
    exact hK
  exact (hy.eventually hKmem).mono fun n hn ↦ by
    by_contra hnx
    exact hn (Set.mem_iUnion₂.mpr ⟨g n x, hnx, (g n).map_rel_iff.mpr hadj⟩)

/-- Along any sequence of graph automorphisms `g : ℕ → (G ≃g G)` of a locally finite graph `G`, if
`g n y` tends to `Filter.cofinite` and `G.Reachable x y`, then `g n x` also tends to
`Filter.cofinite`. -/
theorem tendsto_cofinite_apply_of_reachable {G : SimpleGraph V} [G.LocallyFinite] {x y : V}
    (hxy : G.Reachable x y) {g : ℕ → (G ≃g G)}
    (hy : Tendsto (fun n ↦ g n y) atTop Filter.cofinite) :
    Tendsto (fun n ↦ g n x) atTop Filter.cofinite := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hy
  | cons hadj _ ih => exact tendsto_cofinite_apply_of_adj hadj (ih hy)

/-- Isometric group action specialization of `tendsto_cofinite_apply_of_reachable`. -/
theorem tendsto_cofinite_smul_of_reachable {G : SimpleGraph V} [G.LocallyFinite] {Γ : Type*}
    [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ] {x y : V} (hxy : G.Reachable x y)
    {g : ℕ → Γ} (hy : Tendsto (fun n ↦ g n • y) atTop Filter.cofinite) :
    Tendsto (fun n ↦ g n • x) atTop Filter.cofinite :=
  tendsto_cofinite_apply_of_reachable hxy (g := fun n ↦ G.mulActionIso (g n)) hy

end CofiniteAndDist

section SobolevComponentCutoff

variable {V : Type*}

/-- Restricting any `u : SobolevH1 G` to the reachable component `{x : V | G.Reachable x z₀}` via
`Set.indicator` preserves membership in $\ell^2(V)$. -/
theorem memℓp_indicator_reachable (G : SimpleGraph V) [G.LocallyFinite] (z₀ : V)
    (u : SobolevH1 G) :
    Memℓp ({x : V | G.Reachable x z₀}.indicator u) 2 := by
  refine memℓp_gen ?_
  have hsum : Summable fun x : V ↦ ‖toLp2CLM G u x‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp (toLp2CLM G u)).summable (by simp)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
  rw [toLp2CLM_apply]
  by_cases hx : G.Reachable x z₀
  · have hmem : x ∈ {y : V | G.Reachable y z₀} := hx
    rw [Set.indicator_of_mem hmem]
  · have hmem : x ∉ {y : V | G.Reachable y z₀} := hx
    rw [Set.indicator_of_notMem hmem, norm_zero, Real.zero_rpow (by simp)]
    positivity

/-- Cutoff of `u : SobolevH1 G` to the connected component of `z₀ : V` (and $0$ outside), lifted
back to `SobolevH1 G` via `(sobolevEquivLp2 G hd).symm` under bounded degree `d`. -/
noncomputable def sobolevRestrictComp (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) : SobolevH1 G :=
  (sobolevEquivLp2 G hd).symm
    ⟨{x : V | G.Reachable x z₀}.indicator u, memℓp_indicator_reachable G z₀ u⟩

lemma sobolevRestrictComp_def (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) :
    sobolevRestrictComp G hd z₀ u =
      (sobolevEquivLp2 G hd).symm
        ⟨{x : V | G.Reachable x z₀}.indicator u, memℓp_indicator_reachable G z₀ u⟩ := rfl

@[simp, grind =]
lemma sobolevRestrictComp_apply_of_reachable {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) {x : V} (hx : G.Reachable x z₀) :
    sobolevRestrictComp G hd z₀ u x = u x := by
  rw [sobolevRestrictComp_def, sobolevEquivLp2_symm_apply]
  have hmem : x ∈ {y : V | G.Reachable y z₀} := hx
  exact Set.indicator_of_mem hmem (u : V → ℝ)

@[simp, grind =]
lemma sobolevRestrictComp_apply_of_not_reachable {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) {x : V} (hx : ¬ G.Reachable x z₀) :
    sobolevRestrictComp G hd z₀ u x = 0 := by
  rw [sobolevRestrictComp_def, sobolevEquivLp2_symm_apply]
  have hmem : x ∉ {y : V | G.Reachable y z₀} := hx
  exact Set.indicator_of_notMem hmem (u : V → ℝ)

/-- Pointwise modulus bound `|sobolevRestrictComp G hd z₀ u x| ≤ |u x|`. -/
theorem abs_sobolevRestrictComp_le {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) (x : V) :
    |sobolevRestrictComp G hd z₀ u x| ≤ |u x| := by
  by_cases hx : G.Reachable x z₀
  · rw [sobolevRestrictComp_apply_of_reachable hd z₀ u hx]
  · rw [sobolevRestrictComp_apply_of_not_reachable hd z₀ u hx, abs_zero]
    exact abs_nonneg (u x)

/-- If `u z₀ ≠ 0`, then the component cutoff `sobolevRestrictComp G hd z₀ u` is nonzero in
`SobolevH1 G`. -/
theorem sobolevRestrictComp_ne_zero_of_apply_ne_zero {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) {z₀ : V} {u : SobolevH1 G} (hu : u z₀ ≠ 0) :
    sobolevRestrictComp G hd z₀ u ≠ 0 := by
  intro h0
  have hz : sobolevRestrictComp G hd z₀ u z₀ = (0 : SobolevH1 G) z₀ := DFunLike.congr_fun h0 z₀
  rw [sobolevRestrictComp_apply_of_reachable hd z₀ u (SimpleGraph.Reachable.refl z₀)] at hz
  exact hu hz

@[simp, grind =]
lemma combLaplacian_sobolevRestrictComp_of_reachable {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) {x : V} (hx : G.Reachable x z₀) :
    combLaplacian G (sobolevRestrictComp G hd z₀ u) x = combLaplacian G u x := by
  rw [combLaplacian_def, combLaplacian_def]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyz : G.Reachable y z₀ := ((G.mem_neighborFinset x y).mp hy).symm.reachable.trans hx
  rw [sobolevRestrictComp_apply_of_reachable hd z₀ u hyz,
    sobolevRestrictComp_apply_of_reachable hd z₀ u hx]

@[simp, grind =]
lemma combLaplacian_sobolevRestrictComp_of_not_reachable {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) {x : V}
    (hx : ¬ G.Reachable x z₀) :
    combLaplacian G (sobolevRestrictComp G hd z₀ u) x = 0 := by
  rw [combLaplacian_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hyz : ¬ G.Reachable y z₀ :=
    fun hyr ↦ hx (((G.mem_neighborFinset x y).mp hy).reachable.trans hyr)
  rw [sobolevRestrictComp_apply_of_not_reachable hd z₀ u hyz,
    sobolevRestrictComp_apply_of_not_reachable hd z₀ u hx, sub_self]

/-- The combinatorial Laplacian commutes with restriction to the connected component of `z₀`. -/
theorem combLaplacian_sobolevRestrictComp {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) (z₀ : V) (u : SobolevH1 G) (x : V) :
    combLaplacian G (sobolevRestrictComp G hd z₀ u) x =
      {y : V | G.Reachable y z₀}.indicator (combLaplacian G u) x := by
  by_cases hx : G.Reachable x z₀
  · have hmem : x ∈ {y : V | G.Reachable y z₀} := hx
    rw [combLaplacian_sobolevRestrictComp_of_reachable hd z₀ u hx, Set.indicator_of_mem hmem]
  · have hmem : x ∉ {y : V | G.Reachable y z₀} := hx
    rw [combLaplacian_sobolevRestrictComp_of_not_reachable hd z₀ u hx,
      Set.indicator_of_notMem hmem]

/-- If `g 0 = 0` and `u : SobolevH1 G` satisfies the autonomous equation
`-combLaplacian G u x + P₀ * u x = g (u x)` on the reachable component of `z₀`, then
`sobolevRestrictComp G hd z₀ u` is a global pointwise solution on `G`. -/
theorem isPointwiseSolution_sobolevRestrictComp {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) {z₀ : V} {u : SobolevH1 G} {P₀ : ℝ} {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hsol : ∀ x : V, G.Reachable x z₀ → -combLaplacian G u x + P₀ * u x = g (u x)) :
    IsPointwiseSolution G (fun _ ↦ P₀) (fun _ ↦ g) (sobolevRestrictComp G hd z₀ u) := by
  rw [isPointwiseSolution_iff]
  intro x
  by_cases hx : G.Reachable x z₀
  · rw [combLaplacian_sobolevRestrictComp_of_reachable hd z₀ u hx,
      sobolevRestrictComp_apply_of_reachable hd z₀ u hx]
    exact hsol x hx
  · rw [combLaplacian_sobolevRestrictComp_of_not_reachable hd z₀ u hx,
      sobolevRestrictComp_apply_of_not_reachable hd z₀ u hx, neg_zero, mul_zero, add_zero, hg0]

/-- Weak $C_c(V)$-solution form of `isPointwiseSolution_sobolevRestrictComp`. -/
theorem isWeakCcSolution_sobolevRestrictComp {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : G.HasBoundedDegree d) {z₀ : V} {u : SobolevH1 G} {P₀ : ℝ} {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hsol : ∀ x : V, G.Reachable x z₀ → -combLaplacian G u x + P₀ * u x = g (u x)) :
    IsWeakCcSolution G (fun _ ↦ P₀) (fun _ ↦ g) (sobolevRestrictComp G hd z₀ u) :=
  isWeakCcSolution_iff_isPointwiseSolution.mpr (isPointwiseSolution_sobolevRestrictComp hd hg0 hsol)

end SobolevComponentCutoff

/-! ### 4. Bi-Infinite Comb Graph: Quasi-Transitive but Not Vertex-Transitive -/

section BiInfiniteCombGraph

/-- The bi-infinite comb graph on $\mathbb{Z} \times \mathrm{Bool}$, consisting of a bi-infinite
spine $\mathbb{Z} \times \{\mathrm{false}\}$ together with a degree-$1$ pendant tooth
$(n, \mathrm{true})$ attached to each spine vertex $(n, \mathrm{false})$. -/
def biInfiniteCombGraph : SimpleGraph (ℤ × Bool) where
  Adj p q := (p.2 = false ∧ q.2 = false ∧ |p.1 - q.1| = 1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm.symm p q h := by
    rcases h with ⟨hp, hq, hd⟩ | ⟨heq, hne⟩
    · exact Or.inl ⟨hq, hp, by rw [abs_sub_comm]; exact hd⟩
    · exact Or.inr ⟨heq.symm, hne.symm⟩
  loopless.irrefl p h := by
    rcases h with ⟨_, _, hd⟩ | ⟨_, hne⟩
    · simp at hd
    · exact hne rfl

lemma biInfiniteCombGraph_def :
    biInfiniteCombGraph =
      { Adj := fun p q ↦ (p.2 = false ∧ q.2 = false ∧ |p.1 - q.1| = 1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
        symm.symm := fun p q h ↦ by
          rcases h with ⟨hp, hq, hd⟩ | ⟨heq, hne⟩
          · exact Or.inl ⟨hq, hp, by rw [abs_sub_comm]; exact hd⟩
          · exact Or.inr ⟨heq.symm, hne.symm⟩
        loopless.irrefl := fun p h ↦ by
          rcases h with ⟨_, _, hd⟩ | ⟨_, hne⟩
          · simp at hd
          · exact hne rfl } := rfl

@[simp, grind =]
lemma biInfiniteCombGraph_adj {p q : ℤ × Bool} :
    biInfiniteCombGraph.Adj p q ↔
      (p.2 = false ∧ q.2 = false ∧ |p.1 - q.1| = 1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := Iff.rfl

/-- Decidable adjacency relation on `biInfiniteCombGraph`. -/
instance instDecidableRelBiInfiniteCombGraphAdj : DecidableRel biInfiniteCombGraph.Adj :=
  fun p q ↦ inferInstanceAs
    (Decidable ((p.2 = false ∧ q.2 = false ∧ |p.1 - q.1| = 1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)))

/-- Explicit neighbor `Finset` of a vertex in `biInfiniteCombGraph`: spine vertex `(n, false)` has
neighbors `{(n - 1, false), (n + 1, false), (n, true)}`, and tooth `(n, true)` has neighbor
`{(n, false)}`. -/
def biInfiniteCombNeighbors : ℤ × Bool → Finset (ℤ × Bool)
  | (n, false) => {(n - 1, false), (n + 1, false), (n, true)}
  | (n, true) => {(n, false)}

lemma biInfiniteCombNeighbors_def (p : ℤ × Bool) :
    biInfiniteCombNeighbors p =
      match p with
      | (n, false) => {(n - 1, false), (n + 1, false), (n, true)}
      | (n, true) => {(n, false)} := by
  cases p; rfl

@[simp, grind =]
lemma mem_biInfiniteCombNeighbors {p q : ℤ × Bool} :
    q ∈ biInfiniteCombNeighbors p ↔ biInfiniteCombGraph.Adj p q := by
  rcases p with ⟨n, _ | _⟩ <;> rcases q with ⟨m, _ | _⟩
  · simp only [biInfiniteCombNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      and_true, reduceCtorEq, and_false, or_false, biInfiniteCombGraph_adj, ne_eq,
      not_true_eq_false]
    constructor
    · rintro (rfl | rfl)
      · have hsub : n - (n - 1) = 1 := by ring
        exact ⟨trivial, trivial, by rw [hsub, abs_one]⟩
      · have hsub : n - (n + 1) = -1 := by ring
        exact ⟨trivial, trivial, by rw [hsub, abs_neg, abs_one]⟩
    · rintro ⟨_, _, habs⟩
      rcases lt_or_ge (n - m) 0 with hlt | hge
      · rw [abs_of_neg hlt] at habs
        omega
      · rw [abs_of_nonneg hge] at habs
        omega
  · simp [biInfiniteCombNeighbors, eq_comm]
  · simp [biInfiniteCombNeighbors, eq_comm]
  · simp [biInfiniteCombNeighbors]

/-- Every vertex of `biInfiniteCombGraph` has finitely many neighbors. -/
instance instLocallyFiniteBiInfiniteCombGraph : biInfiniteCombGraph.LocallyFinite :=
  fun p ↦ Fintype.ofFinset (biInfiniteCombNeighbors p) fun _ ↦ mem_biInfiniteCombNeighbors

private lemma neighborFinset_biInfiniteCombGraph (p : ℤ × Bool) :
    biInfiniteCombGraph.neighborFinset p = biInfiniteCombNeighbors p := by
  ext q
  rw [SimpleGraph.mem_neighborFinset, mem_biInfiniteCombNeighbors]

/-- Every spine vertex `(n, false)` of `biInfiniteCombGraph` has degree $3$. -/
@[simp, grind =]
theorem degree_biInfiniteCombGraph_false (n : ℤ) :
    biInfiniteCombGraph.degree (n, false) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biInfiniteCombGraph]
  change ({(n - 1, false), (n + 1, false), (n, true)} : Finset (ℤ × Bool)).card = 3
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true, reduceCtorEq,
      and_false, or_false]
    omega

/-- Every tooth vertex `(n, true)` of `biInfiniteCombGraph` has degree $1$. -/
@[simp, grind =]
theorem degree_biInfiniteCombGraph_true (n : ℤ) :
    biInfiniteCombGraph.degree (n, true) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_biInfiniteCombGraph]
  exact Finset.card_singleton (n, false)

/-- The bi-infinite comb graph `biInfiniteCombGraph` is connected. -/
theorem connected_biInfiniteCombGraph : biInfiniteCombGraph.Connected := by
  have hspine : ∀ n : ℤ, biInfiniteCombGraph.Reachable (0, false) (n, false) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact SimpleGraph.Reachable.refl (0, false)
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [biInfiniteCombGraph_adj]
      exact Or.inl ⟨rfl, rfl, by simp⟩
    | pred k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [biInfiniteCombGraph_adj]
      refine Or.inl ⟨rfl, rfl, ?_⟩
      have hsub : -(k : ℤ) - (-(k : ℤ) - 1) = 1 := by ring
      rw [hsub, abs_one]
  have hall : ∀ p : ℤ × Bool, biInfiniteCombGraph.Reachable (0, false) p := by
    rintro ⟨n, _ | _⟩
    · exact hspine n
    · refine (hspine n).trans (SimpleGraph.Adj.reachable ?_)
      rw [biInfiniteCombGraph_adj]
      exact Or.inr ⟨rfl, Bool.false_ne_true⟩
  exact ⟨fun p q ↦ (hall p).symm.trans (hall q)⟩

/-- Horizontal integer shift `(n, b) ↦ (n + k, b)` as a graph automorphism of
`biInfiniteCombGraph`. -/
def biInfiniteCombShift (k : ℤ) : biInfiniteCombGraph ≃g biInfiniteCombGraph where
  toFun p := (p.1 + k, p.2)
  invFun p := (p.1 - k, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, biInfiniteCombGraph_adj, add_sub_add_right_eq_sub, add_left_inj]

lemma biInfiniteCombShift_def (k : ℤ) :
    (biInfiniteCombShift k : ℤ × Bool → ℤ × Bool) = fun p ↦ (p.1 + k, p.2) := rfl

@[simp, grind =]
lemma biInfiniteCombShift_apply (k : ℤ) (p : ℤ × Bool) :
    biInfiniteCombShift k p = (p.1 + k, p.2) := rfl

@[simp, grind =]
lemma biInfiniteCombShift_symm_apply (k : ℤ) (p : ℤ × Bool) :
    (biInfiniteCombShift k).symm p = (p.1 - k, p.2) := rfl

/-- The bi-infinite comb graph `biInfiniteCombGraph` is quasi-transitive (with two automorphism
orbits: spine vertices and tooth vertices). -/
theorem isQuasiTransitive_biInfiniteCombGraph : biInfiniteCombGraph.IsQuasiTransitive := by
  rw [SimpleGraph.isQuasiTransitive_iff]
  let f : Bool →
      MulAction.orbitRel.Quotient (biInfiniteCombGraph ≃g biInfiniteCombGraph) (ℤ × Bool) :=
    fun b ↦ ⟦(0, b)⟧
  refine Finite.of_surjective f (Quotient.ind fun ⟨n, b⟩ ↦ ⟨b, Quotient.sound ?_⟩)
  change ∃ g : biInfiniteCombGraph ≃g biInfiniteCombGraph, g • (n, b) = (0, b)
  refine ⟨biInfiniteCombShift (-n), ?_⟩
  change biInfiniteCombShift (-n) (n, b) = (0, b)
  simp

/-- The bi-infinite comb graph `biInfiniteCombGraph` is not vertex-transitive, since spine vertices
have degree $3$ whereas tooth vertices have degree $1$. -/
theorem not_isVertexTransitive_biInfiniteCombGraph : ¬ biInfiniteCombGraph.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro hvt
  obtain ⟨φ, hφ⟩ := hvt (0, false) (0, true)
  have hdeg := φ.degree_eq (0, false)
  rw [hφ, degree_biInfiniteCombGraph_true, degree_biInfiniteCombGraph_false] at hdeg
  omega

end BiInfiniteCombGraph

end Papers.arxiv_2108_00711
