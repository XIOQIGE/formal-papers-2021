module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.RingPolicy

/-!
# Vertex-Balanced Stability, Arbitrary-Size Rings, and Homogeneous Torus Grids

This module formalizes the general vertex double-counting stability criterion, exact subset
stability characterizations for arbitrary-$N$ heterogeneous and homogeneous ring policies, and the
homogeneous torus grid graph `homGridPolicy` on $N = m^2$ servers (`arXiv:2111.05777v2`, Appendix
C), verified under standard Lean axioms.

## Main declarations

* `isCocStable_of_incident_sum_le`, `isCocStable_hetRingPolicy_iff`,
  `isCocStable_homRingPolicy_iff`: vertex double-counting stability theorem and arbitrary-$N$
  stability characterizations for heterogeneous and homogeneous ring policies.
* `gridHorizEdge`, `gridVertEdge`, `homGridPolicy`, `card_edgeSupport_homGridPolicy`,
  `isProbDist_homGridPolicy`, `isCocStable_homGridPolicy_iff`, `homGridPolicy_simulation_sizes`:
  homogeneous torus grid edges and edge selection policy on $m^2$ servers, support size $2m^2$,
  vertex degree $4$, and stability iff $0 < \lambda < \mu$ (including $m \in \{3, 7, 14\}$).

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Appendix C (`\label{app:simulation}`, lines 706–720): `isCocStable_of_incident_sum_le`,
  `isCocStable_hetRingPolicy_iff`, `isCocStable_homRingPolicy_iff`, `gridHorizEdge`,
  `gridVertEdge`, `gridHorizEdge_injective`, `gridVertEdge_injective`,
  `gridHorizEdge_ne_gridVertEdge`, `homGridPolicy`, `card_edgeSupport_homGridPolicy`,
  `isProbDist_homGridPolicy`, `card_incident_edgeSupport_homGridPolicy`,
  `sum_incident_homGridPolicy`, `isCocStable_homGridPolicy_iff`,
  `homGridPolicy_simulation_sizes`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_05777

/-! ### 3. Vertex-Balanced Stability, Arbitrary-$N$ Rings, and Homogeneous Torus Grids -/

section VertexBalancedAndTorusGrid

/-- **Vertex double-counting stability criterion.**
If $P$ is a probability distribution on `ServerPair N`, $0 < \lambda < \mu$, and every server
$v \in \mathrm{Fin}\,N$ has incident edge probability at most $2 / N$, then `IsCocStable N lam mu P`
holds. -/
theorem isCocStable_of_incident_sum_le {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hlam : 0 < lam) (hlt : lam < mu)
    (hinc : ∀ v : Fin N,
      ∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e), P e ≤ 2 / (N : ℝ)) :
    IsCocStable N lam mu P := by
  have hmu : 0 < mu := hlam.trans hlt
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  rw [isCocStable_iff]
  refine ⟨hlam, hmu, fun S hS _ ↦ ?_⟩
  classical
  let U := coveredEdgeSet S
  have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two (two_le_card_coveredEdgeSet hS))
  have hdouble : 2 * (∑ e ∈ S, P e) =
      ∑ v ∈ U, ∑ e ∈ S.filter (fun e ↦ v ∈ pairServers e), P e := by
    have heach : ∀ e ∈ S, 2 * P e = ∑ v ∈ U, if v ∈ pairServers e then P e else 0 := fun e he ↦ by
      have hsub : pairServers e ⊆ U := fun v hv ↦ mem_coveredEdgeSet_iff.mpr ⟨e, he, hv⟩
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub),
        Finset.sum_const, card_pairServers, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum, Finset.sum_congr rfl heach, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_filter _ _).symm
  have hv_le : ∀ v ∈ U,
      (∑ e ∈ S.filter (fun e ↦ v ∈ pairServers e), P e) ≤ 2 / (N : ℝ) := fun v _ ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩)
      fun e _ _ ↦ hP.nonneg e).trans (hinc v)
  have hsum_bound : 2 * (∑ e ∈ S, P e) ≤ (U.card : ℝ) * (2 / (N : ℝ)) :=
    hdouble ▸ (Finset.sum_le_sum hv_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hN_sum : (N : ℝ) * (∑ e ∈ S, P e) ≤ (U.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_bound hN_pos.le
    have hrhs : (N : ℝ) * ((U.card : ℝ) * (2 / (N : ℝ))) = 2 * (U.card : ℝ) := by
      field_simp [hN_pos.ne']
    linarith
  calc (N : ℝ) * lam * (∑ e ∈ S, P e) = lam * ((N : ℝ) * (∑ e ∈ S, P e)) := by ring
    _ ≤ lam * (U.card : ℝ) := mul_le_mul_of_nonneg_left hN_sum hlam.le
    _ < mu * (U.card : ℝ) := mul_lt_mul_of_pos_right hlt hU_pos

private lemma sum_incident_hetRingPolicy_aux {N : ℕ} (hN : 3 ≤ N) (eps : ℝ) (v : Fin N) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e),
      hetRingPolicy N eps e) =
      (if Even v.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))) +
        (if Even ((cycleShiftPerm N).symm v).val then (1 - eps) * (2 / (N : ℝ))
          else eps * (2 / (N : ℝ))) := by
  simp_rw [hetRingPolicy_def]; simp only [hN, ↓reduceDIte]; rw [Finset.sum_comm]
  let w : Fin N → ℝ := fun k ↦
    if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))
  have hinner : ∀ k : Fin N,
      (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e),
        if ringEdge (by omega) k = e then w k else 0) =
      if k = v ∨ k = (cycleShiftPerm N).symm v then w k else 0 := fun k ↦ by
    rw [Finset.sum_ite_eq]
    have hiff : ringEdge (by omega) k ∈
        Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e) ↔
        k = v ∨ k = (cycleShiftPerm N).symm v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairServers_ringEdge,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (h1 | h2)
        · exact Or.inl h1.symm
        · exact Or.inr ((cycleShiftPerm N).injective (by simpa using h2.symm))
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (ringSucc_symm_cycleShiftPerm v).symm
    by_cases hcond : k = v ∨ k = (cycleShiftPerm N).symm v
    · have hm : ringEdge (by omega) k ∈
          Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e) := hiff.mpr hcond
      simp only [hm, hcond, ↓reduceIte]
    · have hm : ringEdge (by omega) k ∉
          Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e) := mt hiff.mp hcond
      simp only [hm, hcond, ↓reduceIte]
  change (∑ k : Fin N, ∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e),
    if ringEdge (by omega) k = e then w k else 0) = _
  simp_rw [hinner, ← Finset.sum_filter]
  let v' : Fin N := (cycleShiftPerm N).symm v
  have hne : v ≠ v' := fun h ↦ ringSucc_ne_self (by omega) v
    (by conv_lhs => rw [h]; exact ringSucc_symm_cycleShiftPerm v)
  rw [show (Finset.univ.filter fun k : Fin N ↦ k = v ∨ k = v') = {v, v'} by ext k; simp,
    Finset.sum_pair hne]

/-- On even $N \ge 4$ servers, every server has incident edge weight $2 / N$ under
`hetRingPolicy N eps`. -/
theorem sum_incident_hetRingPolicy {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (eps : ℝ) (v : Fin N) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e),
      hetRingPolicy N eps e) = 2 / (N : ℝ) := by
  rw [sum_incident_hetRingPolicy_aux (by omega) eps v]
  let v' : Fin N := (cycleShiftPerm N).symm v
  have hev : Even v.val ↔ ¬ Even v'.val := by
    rw [show v = ringSucc v' from (ringSucc_symm_cycleShiftPerm v).symm]
    exact even_val_ringSucc_iff hEven v'
  by_cases hk : Even v'.val
  · have hv_not : ¬ Even v.val := fun hv ↦ hev.mp hv hk
    simp only [v', hv_not, hk, ↓reduceIte]; ring
  · have hv_ev : Even v.val := hev.mpr hk
    simp only [v', hv_ev, hk, ↓reduceIte]; ring

/-- For even $N \ge 4$, $\varepsilon \in [0, 1]$, and $0 < \lambda < \mu$, `hetRingPolicy N eps`
satisfies `IsCocStable N lam mu (hetRingPolicy N eps)`. -/
theorem isCocStable_hetRingPolicy {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    IsCocStable N lam mu (hetRingPolicy N eps) :=
  isCocStable_of_incident_sum_le (isProbDist_hetRingPolicy hN hEven heps) hlam hlt fun v ↦
    (sum_incident_hetRingPolicy hN hEven eps v).le

/-- Stability characterization for the $N$-server heterogeneous ring policy (even $N \ge 4$,
$\varepsilon \in [0, 1]$): `IsCocStable N lam mu (hetRingPolicy N eps)` holds iff
$0 < \lambda < \mu$. -/
theorem isCocStable_hetRingPolicy_iff {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) :
    IsCocStable N lam mu (hetRingPolicy N eps) ↔ 0 < lam ∧ lam < mu :=
  ⟨fun h ↦ ⟨h.lam_pos, h.lam_lt_mu (isProbDist_hetRingPolicy hN hEven heps)⟩,
    fun ⟨hlam, hlt⟩ ↦ isCocStable_hetRingPolicy hN hEven heps hlam hlt⟩

/-- On $N \ge 3$ servers, every server has incident edge weight $2 / N$ under `homRingPolicy N`. -/
theorem sum_incident_homRingPolicy {N : ℕ} (hN : 3 ≤ N) (v : Fin N) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ v ∈ pairServers e),
      homRingPolicy N e) = 2 / (N : ℝ) := by
  simp_rw [homRingPolicy_apply]; rw [sum_incident_hetRingPolicy_aux hN (1 / 2) v]
  split_ifs <;> ring

/-- For $N \ge 3$ and $0 < \lambda < \mu$, `homRingPolicy N` satisfies `IsCocStable N lam mu`. -/
theorem isCocStable_homRingPolicy {N : ℕ} (hN : 3 ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) : IsCocStable N lam mu (homRingPolicy N) :=
  isCocStable_of_incident_sum_le (isProbDist_homRingPolicy hN) hlam hlt fun v ↦
    (sum_incident_homRingPolicy hN v).le

/-- Stability characterization for the $N$-server homogeneous ring policy ($N \ge 3$):
`IsCocStable N lam mu (homRingPolicy N)` holds iff $0 < \lambda < \mu$. -/
theorem isCocStable_homRingPolicy_iff {N : ℕ} (hN : 3 ≤ N) {lam mu : ℝ} :
    IsCocStable N lam mu (homRingPolicy N) ↔ 0 < lam ∧ lam < mu :=
  ⟨fun h ↦ ⟨h.lam_pos, h.lam_lt_mu (isProbDist_homRingPolicy hN)⟩,
    fun ⟨hlam, hlt⟩ ↦ isCocStable_homRingPolicy hN hlam hlt⟩

/-- Horizontal torus grid edge connecting `(i, j)` to `((i + 1) mod m, j)` on $m^2$ servers
($m \ge 2$) via `finProdFinEquiv`. -/
def gridHorizEdge {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) : ServerPair (m * m) :=
  mkServerPair (finProdFinEquiv p) (finProdFinEquiv (ringSucc p.1, p.2))
    (finProdFinEquiv.injective.ne fun h ↦ ringSucc_ne_self hm p.1 (Prod.mk.inj h).1.symm)

/-- Definitional unfolding of `gridHorizEdge`. -/
theorem gridHorizEdge_def {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    gridHorizEdge hm p =
      mkServerPair (finProdFinEquiv p) (finProdFinEquiv (ringSucc p.1, p.2))
        (finProdFinEquiv.injective.ne fun h ↦ ringSucc_ne_self hm p.1 (Prod.mk.inj h).1.symm) := by
  rfl

@[simp, grind =]
theorem pairServers_gridHorizEdge {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    pairServers (gridHorizEdge hm p) =
      {finProdFinEquiv p, finProdFinEquiv (ringSucc p.1, p.2)} := by
  rw [gridHorizEdge_def, pairServers_mkServerPair]

/-- Vertical torus grid edge connecting `(i, j)` to `(i, (j + 1) mod m)` on $m^2$ servers
($m \ge 2$) via `finProdFinEquiv`. -/
def gridVertEdge {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) : ServerPair (m * m) :=
  mkServerPair (finProdFinEquiv p) (finProdFinEquiv (p.1, ringSucc p.2))
    (finProdFinEquiv.injective.ne fun h ↦ ringSucc_ne_self hm p.2 (Prod.mk.inj h).2.symm)

/-- Definitional unfolding of `gridVertEdge`. -/
theorem gridVertEdge_def {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    gridVertEdge hm p =
      mkServerPair (finProdFinEquiv p) (finProdFinEquiv (p.1, ringSucc p.2))
        (finProdFinEquiv.injective.ne fun h ↦ ringSucc_ne_self hm p.2 (Prod.mk.inj h).2.symm) := by
  rfl

@[simp, grind =]
theorem pairServers_gridVertEdge {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    pairServers (gridVertEdge hm p) =
      {finProdFinEquiv p, finProdFinEquiv (p.1, ringSucc p.2)} := by
  rw [gridVertEdge_def, pairServers_mkServerPair]

private def gridTransposePerm (m : ℕ) : Equiv.Perm (Fin (m * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin m)).trans finProdFinEquiv)

private lemma permServerPair_gridTransposePerm_horiz {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin m) :
    permServerPair (gridTransposePerm m) (gridHorizEdge hm p) = gridVertEdge hm p.swap := by
  apply pairServers_injective
  simp [gridTransposePerm, Finset.image_insert, Finset.image_singleton]

/-- For $m \ge 3$, the $m^2$ horizontal torus grid edges `gridHorizEdge _ p` are injective. -/
theorem gridHorizEdge_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (gridHorizEdge (by omega : 2 ≤ m)) := by
  intro p q h
  have hpair : ({finProdFinEquiv p, finProdFinEquiv (ringSucc p.1, p.2)} : Finset (Fin (m * m))) =
      {finProdFinEquiv q, finProdFinEquiv (ringSucc q.1, q.2)} := by
    simpa only [pairServers_gridHorizEdge] using congrArg pairServers h
  have hp_mem : finProdFinEquiv p ∈
      ({finProdFinEquiv q, finProdFinEquiv (ringSucc q.1, q.2)} : Finset (Fin (m * m))) :=
    hpair ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, finProdFinEquiv.injective.eq_iff] at hp_mem
  have hp2 : p.2 = q.2 := by rcases hp_mem with hpq | hpq <;> simpa using congrArg Prod.snd hpq
  have himg := congrArg (Finset.image fun v : Fin (m * m) ↦ (finProdFinEquiv.symm v).1) hpair
  simp only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply] at himg
  refine Prod.ext (ringEdge_injective hm (pairServers_injective ?_)) hp2
  simpa only [pairServers_ringEdge] using himg

/-- For $m \ge 3$, the $m^2$ vertical torus grid edges `gridVertEdge _ p` are injective. -/
theorem gridVertEdge_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (gridVertEdge (by omega : 2 ≤ m)) := by
  intro p q h
  have hsw : gridHorizEdge (by omega : 2 ≤ m) p.swap = gridHorizEdge (by omega : 2 ≤ m) q.swap :=
    (permServerPair (gridTransposePerm m)).injective
      (by simpa [permServerPair_gridTransposePerm_horiz] using h)
  exact Prod.swap_injective (gridHorizEdge_injective hm hsw)

/-- For $m \ge 2$, no horizontal torus grid edge coincides with any vertical torus grid edge. -/
theorem gridHorizEdge_ne_gridVertEdge {m : ℕ} (hm : 2 ≤ m) (p q : Fin m × Fin m) :
    gridHorizEdge hm p ≠ gridVertEdge hm q := by
  intro h
  have hpair : ({finProdFinEquiv p, finProdFinEquiv (ringSucc p.1, p.2)} : Finset (Fin (m * m))) =
      {finProdFinEquiv q, finProdFinEquiv (q.1, ringSucc q.2)} := by
    simpa only [pairServers_gridHorizEdge, pairServers_gridVertEdge] using congrArg pairServers h
  have hm1 : finProdFinEquiv p ∈
      ({finProdFinEquiv q, finProdFinEquiv (q.1, ringSucc q.2)} : Finset (Fin (m * m))) :=
    hpair ▸ by simp
  have hm2 : finProdFinEquiv (ringSucc p.1, p.2) ∈
      ({finProdFinEquiv q, finProdFinEquiv (q.1, ringSucc q.2)} : Finset (Fin (m * m))) :=
    hpair ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, finProdFinEquiv.injective.eq_iff] at hm1 hm2
  have h1 : p.1 = q.1 := by rcases hm1 with hpq | hpq <;> simpa using congrArg Prod.fst hpq
  have h2 : ringSucc p.1 = q.1 := by rcases hm2 with hpq | hpq <;> simpa using congrArg Prod.fst hpq
  exact ringSucc_ne_self hm p.1 (h2.trans h1.symm)

/-- Homogeneous torus grid edge-selection policy on $N = m^2$ servers: assigns probability
$(2 m^2)^{-1}$ to each of the $2 m^2$ torus grid edges for $m \ge 3$ and $0$ otherwise. -/
noncomputable def homGridPolicy (m : ℕ) (e : ServerPair (m * m)) : ℝ :=
  if hm : 3 ≤ m then
    ∑ p : Fin m × Fin m,
      ((if gridHorizEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0) +
        (if gridVertEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0))
  else 0

/-- Definitional unfolding of `homGridPolicy`. -/
theorem homGridPolicy_def (m : ℕ) (e : ServerPair (m * m)) :
    homGridPolicy m e =
      if hm : 3 ≤ m then
        ∑ p : Fin m × Fin m,
          ((if gridHorizEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0) +
            (if gridVertEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0))
      else 0 := by rfl

/-- For $m \ge 3$, `homGridPolicy m` assigns $(2 m^2)^{-1}$ to every horizontal torus grid edge. -/
theorem homGridPolicy_gridHorizEdge {m : ℕ} (hm : 3 ≤ m) (p : Fin m × Fin m) :
    homGridPolicy m (gridHorizEdge (by omega) p) = (2 * ((m * m : ℕ) : ℝ))⁻¹ := by
  rw [homGridPolicy_def]; simp only [hm, ↓reduceDIte, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [(gridHorizEdge_injective hm).ne hqp])
      (by simp),
    Finset.sum_eq_zero fun q _ ↦ by simp [(gridHorizEdge_ne_gridVertEdge (by omega) p q).symm]]
  simp

/-- For $m \ge 3$, `homGridPolicy m` assigns $(2 m^2)^{-1}$ to every vertical torus grid edge. -/
theorem homGridPolicy_gridVertEdge {m : ℕ} (hm : 3 ≤ m) (p : Fin m × Fin m) :
    homGridPolicy m (gridVertEdge (by omega) p) = (2 * ((m * m : ℕ) : ℝ))⁻¹ := by
  rw [homGridPolicy_def]; simp only [hm, ↓reduceDIte, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun q _ ↦ by simp [gridHorizEdge_ne_gridVertEdge (by omega) q p],
    Finset.sum_eq_single p (fun q _ hqp ↦ by simp [(gridVertEdge_injective hm).ne hqp]) (by simp)]
  simp

/-- `homGridPolicy m e` vanishes on every non-grid server pair $e$. -/
theorem homGridPolicy_eq_zero_of_forall_ne {m : ℕ} {hm : 2 ≤ m} {e : ServerPair (m * m)}
    (hh : ∀ p : Fin m × Fin m, gridHorizEdge hm p ≠ e)
    (hv : ∀ p : Fin m × Fin m, gridVertEdge hm p ≠ e) : homGridPolicy m e = 0 := by
  rw [homGridPolicy_def]; split_ifs with h3
  · exact Finset.sum_eq_zero fun p _ ↦ by
      simp [show gridHorizEdge (by omega) p ≠ e from hh p,
        show gridVertEdge (by omega) p ≠ e from hv p]
  · rfl

/-- `homGridPolicy m` is pointwise nonnegative for every $m$. -/
theorem homGridPolicy_nonneg (m : ℕ) (e : ServerPair (m * m)) : 0 ≤ homGridPolicy m e := by
  rw [homGridPolicy_def]; split_ifs with hm
  · exact Finset.sum_nonneg fun p _ ↦ add_nonneg (by split_ifs <;> positivity)
      (by split_ifs <;> positivity)
  · exact le_rfl

/-- For $m \ge 3$, `homGridPolicy m` is a probability distribution on `ServerPair (m * m)`. -/
theorem isProbDist_homGridPolicy {m : ℕ} (hm : 3 ≤ m) : IsProbDist (homGridPolicy m) := by
  rw [isProbDist_iff]; refine ⟨homGridPolicy_nonneg m, ?_⟩
  simp_rw [homGridPolicy_def]; simp only [hm, ↓reduceDIte]; rw [Finset.sum_comm]
  have hm_ne : ((m * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by nlinarith : m * m ≠ 0)
  have hterm : ∀ p : Fin m × Fin m,
      (∑ e : ServerPair (m * m),
        ((if gridHorizEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0) +
          (if gridVertEdge (by omega) p = e then (2 * ((m * m : ℕ) : ℝ))⁻¹ else 0))) =
      ((m * m : ℕ) : ℝ)⁻¹ := fun p ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]; field_simp [hm_ne]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hm_ne]

/-- For $m \ge 3$, `edgeSupport (homGridPolicy m)` is the union of the horizontal and vertical
torus grid edges. -/
theorem edgeSupport_homGridPolicy {m : ℕ} (hm : 3 ≤ m) :
    edgeSupport (homGridPolicy m) =
      Finset.univ.image (gridHorizEdge (by omega)) ∪
        Finset.univ.image (gridVertEdge (by omega)) := by
  ext e; rw [mem_edgeSupport_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  have hw_pos : (0 : ℝ) < (2 * ((m * m : ℕ) : ℝ))⁻¹ := by
    have hm_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * m)
    positivity
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_contra! hnot
    linarith [homGridPolicy_eq_zero_of_forall_ne
      (fun p ↦ hnot.1 p (Finset.mem_univ p)) (fun p ↦ hnot.2 p (Finset.mem_univ p))]
  · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩)
    · rwa [homGridPolicy_gridHorizEdge hm]
    · rwa [homGridPolicy_gridVertEdge hm]

/-- For $m \ge 3$, `homGridPolicy m` has exactly $2 m^2$ supported edges. -/
theorem card_edgeSupport_homGridPolicy {m : ℕ} (hm : 3 ≤ m) :
    (edgeSupport (homGridPolicy m)).card = 2 * (m * m) := by
  rw [edgeSupport_homGridPolicy hm]
  have hdisj : Disjoint (Finset.univ.image (gridHorizEdge (by omega : 2 ≤ m)))
      (Finset.univ.image (gridVertEdge (by omega : 2 ≤ m))) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨q, _, hqp⟩
    exact gridHorizEdge_ne_gridVertEdge (by omega) p q hqp.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (gridHorizEdge_injective hm),
    Finset.card_image_of_injective _ (gridVertEdge_injective hm),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, two_mul]

private lemma mem_pairServers_gridHorizEdge_iff {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m × Fin m) (v : Fin (m * m)) :
    v ∈ pairServers (gridHorizEdge hm p) ↔
      p = finProdFinEquiv.symm v ∨
        p = ((cycleShiftPerm m).symm (finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2) := by
  obtain ⟨u, rfl⟩ := finProdFinEquiv.surjective v
  simp only [pairServers_gridHorizEdge, Finset.mem_insert, Finset.mem_singleton,
    finProdFinEquiv.injective.eq_iff, Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rintro (h1 | h2)
    · exact Or.inl h1.symm
    · refine Or.inr (Prod.ext ?_ (congrArg Prod.snd h2).symm)
      exact ((cycleShiftPerm m).injective (by simpa using congrArg Prod.fst h2)).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Prod.ext (ringSucc_symm_cycleShiftPerm u.1).symm rfl)

private lemma mem_pairServers_gridVertEdge_iff {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m × Fin m) (v : Fin (m * m)) :
    v ∈ pairServers (gridVertEdge hm p) ↔
      p = finProdFinEquiv.symm v ∨
        p = ((finProdFinEquiv.symm v).1, (cycleShiftPerm m).symm (finProdFinEquiv.symm v).2) := by
  obtain ⟨u, rfl⟩ := finProdFinEquiv.surjective v
  simp only [pairServers_gridVertEdge, Finset.mem_insert, Finset.mem_singleton,
    finProdFinEquiv.injective.eq_iff, Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rintro (h1 | h2)
    · exact Or.inl h1.symm
    · refine Or.inr (Prod.ext (congrArg Prod.fst h2).symm ?_)
      exact ((cycleShiftPerm m).injective (by simpa using congrArg Prod.snd h2)).symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Prod.ext rfl (ringSucc_symm_cycleShiftPerm u.2).symm)

/-- For $m \ge 3$, every server $v$ in the homogeneous torus grid graph is incident to exactly $4$
supported edges of `homGridPolicy m`. -/
theorem card_incident_edgeSupport_homGridPolicy {m : ℕ} (hm : 3 ≤ m) (v : Fin (m * m)) :
    ((edgeSupport (homGridPolicy m)).filter (fun e ↦ v ∈ pairServers e)).card = 4 := by
  let u := finProdFinEquiv.symm v
  let p₂ : Fin m × Fin m := ((cycleShiftPerm m).symm u.1, u.2)
  let q₂ : Fin m × Fin m := (u.1, (cycleShiftPerm m).symm u.2)
  have hp_ne : u ≠ p₂ := fun h ↦ ringSucc_ne_self (by omega) u.1
    (by conv_lhs => rw [congrArg Prod.fst h]; exact ringSucc_symm_cycleShiftPerm u.1)
  have hq_ne : u ≠ q₂ := fun h ↦ ringSucc_ne_self (by omega) u.2
    (by conv_lhs => rw [congrArg Prod.snd h]; exact ringSucc_symm_cycleShiftPerm u.2)
  let H : Finset (ServerPair (m * m)) := {gridHorizEdge (by omega) u, gridHorizEdge (by omega) p₂}
  let V : Finset (ServerPair (m * m)) := {gridVertEdge (by omega) u, gridVertEdge (by omega) q₂}
  have hinc : (edgeSupport (homGridPolicy m)).filter (fun e ↦ v ∈ pairServers e) = H ∪ V := by
    ext e
    simp only [Finset.mem_filter, edgeSupport_homGridPolicy hm, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, H, V, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, rfl⟩ | ⟨p, rfl⟩, hv_mem⟩
      · rw [mem_pairServers_gridHorizEdge_iff (by omega) p v] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
      · rw [mem_pairServers_gridVertEdge_iff (by omega) p v] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨Or.inl ⟨u, rfl⟩,
          (mem_pairServers_gridHorizEdge_iff (by omega) u v).mpr (Or.inl rfl)⟩
      · exact ⟨Or.inl ⟨p₂, rfl⟩,
          (mem_pairServers_gridHorizEdge_iff (by omega) p₂ v).mpr (Or.inr rfl)⟩
      · exact ⟨Or.inr ⟨u, rfl⟩,
          (mem_pairServers_gridVertEdge_iff (by omega) u v).mpr (Or.inl rfl)⟩
      · exact ⟨Or.inr ⟨q₂, rfl⟩,
          (mem_pairServers_gridVertEdge_iff (by omega) q₂ v).mpr (Or.inr rfl)⟩
  have hdisj : Disjoint H V := by
    rw [Finset.disjoint_left]; intro e heH heV
    simp only [H, V, Finset.mem_insert, Finset.mem_singleton] at heH heV
    rcases heH with rfl | rfl <;> rcases heV with h | h <;>
      exact gridHorizEdge_ne_gridVertEdge (by omega) _ _ h
  rw [hinc, Finset.card_union_of_disjoint hdisj,
    Finset.card_pair ((gridHorizEdge_injective hm).ne hp_ne),
    Finset.card_pair ((gridVertEdge_injective hm).ne hq_ne)]

/-- For $m \ge 3$, every server $v$ in the homogeneous torus grid graph has total incident edge
selection probability $4 / (2 m^2) = 2 / m^2$. -/
theorem sum_incident_homGridPolicy {m : ℕ} (hm : 3 ≤ m) (v : Fin (m * m)) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair (m * m) ↦ v ∈ pairServers e),
      homGridPolicy m e) = 2 / ((m * m : ℕ) : ℝ) := by
  let S := (edgeSupport (homGridPolicy m)).filter (fun e ↦ v ∈ pairServers e)
  have hsub : S ⊆ Finset.univ.filter (fun e : ServerPair (m * m) ↦ v ∈ pairServers e) :=
    fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
  rw [← Finset.sum_subset hsub]
  · have hconst : ∀ e ∈ S, homGridPolicy m e = (2 * ((m * m : ℕ) : ℝ))⁻¹ := fun e he ↦ by
      have hsupp := (Finset.mem_filter.mp he).1
      rw [edgeSupport_homGridPolicy hm, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hsupp
      rcases hsupp with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
      · exact homGridPolicy_gridHorizEdge hm p
      · exact homGridPolicy_gridVertEdge hm p
    have hm_ne : ((m * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by nlinarith : m * m ≠ 0)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_incident_edgeSupport_homGridPolicy hm v, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hm_ne]; ring
  · intro e he hnot
    exact apply_eq_zero_of_notMem_edgeSupport (homGridPolicy_nonneg m) fun hsupp ↦
      hnot (Finset.mem_filter.mpr ⟨hsupp, (Finset.mem_filter.mp he).2⟩)

/-- For $m \ge 3$ and $0 < \lambda < \mu$, `homGridPolicy m` satisfies `IsCocStable (m * m) lam mu`.
-/
theorem isCocStable_homGridPolicy {m : ℕ} (hm : 3 ≤ m) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) : IsCocStable (m * m) lam mu (homGridPolicy m) :=
  isCocStable_of_incident_sum_le (isProbDist_homGridPolicy hm) hlam hlt fun v ↦
    (sum_incident_homGridPolicy hm v).le

/-- Exact stability characterization for the homogeneous torus grid policy ($m \ge 3$, $N = m^2$):
`IsCocStable (m * m) lam mu (homGridPolicy m)` holds iff $0 < \lambda < \mu$. -/
theorem isCocStable_homGridPolicy_iff {m : ℕ} (hm : 3 ≤ m) {lam mu : ℝ} :
    IsCocStable (m * m) lam mu (homGridPolicy m) ↔ 0 < lam ∧ lam < mu :=
  ⟨fun h ↦ ⟨h.lam_pos, h.lam_lt_mu (isProbDist_homGridPolicy hm)⟩,
    fun ⟨hlam, hlt⟩ ↦ isCocStable_homGridPolicy hm hlam hlt⟩

/-- Concrete torus grid benchmark for grid widths $m \in \{3, 7, 14\}$ corresponding to server
counts $N = m^2 \in \{9, 49, 196\}$: `homGridPolicy m` is a probability distribution supported on
$2 m^2$ edges and is c.o.c.-stable iff $0 < \lambda < \mu$. -/
theorem homGridPolicy_simulation_sizes {m : ℕ} (hm : m = 3 ∨ m = 7 ∨ m = 14) (lam mu : ℝ) :
    (m * m = 9 ∨ m * m = 49 ∨ m * m = 196) ∧
      IsProbDist (homGridPolicy m) ∧
      (edgeSupport (homGridPolicy m)).card = 2 * (m * m) ∧
      (IsCocStable (m * m) lam mu (homGridPolicy m) ↔ 0 < lam ∧ lam < mu) := by
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> decide
  refine ⟨?_, isProbDist_homGridPolicy hm3, card_edgeSupport_homGridPolicy hm3,
    isCocStable_homGridPolicy_iff hm3⟩
  rcases hm with rfl | rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr (Or.inl (by norm_num))
  · exact Or.inr (Or.inr (by norm_num))

end VertexBalancedAndTorusGrid


end Papers.arxiv_2111_05777
