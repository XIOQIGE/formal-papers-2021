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

public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Sym.Card

/-!
# Weighted Power-of-Two Redundancy Systems, Stability, and Occupancy Polynomials

This module formalizes the server-pair and hyperedge carriers, edge selection policies, subset
expansion stability condition, and degree-$q$ multivariate occupancy polynomial $\alpha_q(P)$ for
parallel-server redundancy cancel-on-completion (c.o.c.) systems (`arXiv:2111.05777v2`), verified
under standard Lean axioms.

## Main declarations

* `ServerPair`, `pairServers`, `mkServerPair`, `permServerPair`, `ServerHyperedge`: unordered
  distinct server pairs ($\binom{N}{2}$ types), server-permutation action, and $d$-server
  hyperedges.
* `edgeSupport`, `uniformPolicy`, `uniformHyperPolicy`, `isProbDist_uniformPolicy`: support of an
  edge selection policy and classical uniform power-of-two and power-of-$d$ policies.
* `coveredServers`, `coveredEdgeSet`, `cocServiceRate`, `IsCocStable`: covered server sets, state
  service rates, and subset-expansion stability condition, together with necessary condition
  `IsCocStable.lam_lt_mu`, uniform-policy equivalence `isCocStable_uniformPolicy_iff`, and
  universal light-load sufficiency `isCocStable_of_mul_lam_lt_two_mu`.
* `alphaCoeff`: degree-$q$ multivariate occupancy polynomial $\alpha_q(P)$, with positivity,
  $(1/2)^q$ upper bound, server-permutation invariance, continuity, and support sum reduction.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Section 2.1: `ServerPair`, `card_serverPair`, `pairServers`,
  `mkServerPair`, `permServerPair`, `edgeSupport`, `uniformPolicy`, `isProbDist_uniformPolicy`,
  `ServerHyperedge`, `card_serverHyperedge`, `uniformHyperPolicy`.
* Remark 2: `IsCocStable`, `isCocStable_iff_forall_nonempty`,
  `IsCocStable.lam_lt_mu`, `isCocStable_uniformPolicy_iff`, `isCocStable_of_mul_lam_lt_two_mu`.
* Section 2.2: `coveredServers`, `coveredEdgeSet`, `cocServiceRate`.
* Section 3: `alphaCoeff`, `alphaCoeff_one`, `alphaCoeff_pos`,
  `alphaCoeff_le_half_pow`, `alphaCoeff_perm`, `continuous_alphaCoeff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2111_05777

/-! ### Unordered Server Pairs, Hyperedges, and Edge Selection Policies -/

section ServerPairs

/-- An unordered pair of distinct servers in an $N$-server system. -/
abbrev ServerPair (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬ e.IsDiag}

/-- The number of distinct unordered server pairs on $N$ servers is $\binom{N}{2}$. -/
theorem card_serverPair (N : ℕ) : Fintype.card (ServerPair N) = N.choose 2 := by
  simpa using Sym2.card_subtype_not_diag (α := Fin N)

/-- The `Finset` of two servers belonging to an unordered server pair $e$. -/
def pairServers {N : ℕ} (e : ServerPair N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun v ↦ v ∈ e.1)

/-- Definitional unfolding of `pairServers`. -/
theorem pairServers_def {N : ℕ} (e : ServerPair N) :
    pairServers e = (Finset.univ : Finset (Fin N)).filter (fun v ↦ v ∈ e.1) := by rfl

@[simp, grind =]
theorem mem_pairServers_iff {N : ℕ} {e : ServerPair N} {v : Fin N} :
    v ∈ pairServers e ↔ v ∈ e.1 := by simp [pairServers]

/-- Constructs the unordered server pair $\{i, j\}$ from two distinct servers $i \ne j$. -/
def mkServerPair {N : ℕ} (i j : Fin N) (h : i ≠ j) : ServerPair N :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Definitional unfolding of `mkServerPair`. -/
theorem mkServerPair_def {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    mkServerPair i j h = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ := by rfl

/-- Unordered server pair construction is symmetric in its two endpoints. -/
theorem mkServerPair_comm {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    mkServerPair i j h = mkServerPair j i h.symm := Subtype.ext Sym2.eq_swap

@[simp, grind =]
theorem pairServers_mkServerPair {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    pairServers (mkServerPair i j h) = {i, j} := by ext v; simp [mkServerPair]

/-- Every `ServerPair N` arises as `mkServerPair i j h` for two distinct servers $i \ne j$. -/
theorem exists_eq_mkServerPair {N : ℕ} (e : ServerPair N) :
    ∃ (i j : Fin N) (h : i ≠ j), e = mkServerPair i j h := by
  rcases e with ⟨e, he⟩
  exact Sym2.ind (fun i j he ↦ ⟨i, j, Sym2.mk_isDiag_iff.not.mp he, rfl⟩) e he

@[simp]
theorem card_pairServers {N : ℕ} (e : ServerPair N) : (pairServers e).card = 2 := by
  obtain ⟨i, j, hij, rfl⟩ := exists_eq_mkServerPair e; simp [Finset.card_pair hij]

/-- Every unordered server pair covers a nonempty set of servers. -/
theorem pairServers_nonempty {N : ℕ} (e : ServerPair N) : (pairServers e).Nonempty :=
  Finset.card_pos.mp (by simp)

/-- An unordered server pair is uniquely determined by its `Finset` of two servers. -/
theorem pairServers_injective {N : ℕ} : Function.Injective (@pairServers N) := fun _ _ h ↦
  Subtype.ext (Sym2.ext fun v ↦ by simpa using Finset.ext_iff.mp h v)

/-- Any server pair witnesses $2 \le N$. -/
theorem two_le_of_serverPair {N : ℕ} (e : ServerPair N) : 2 ≤ N :=
  (card_pairServers e).symm.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))

private lemma not_isDiag_map_of_injective {N : ℕ} (σ : Equiv.Perm (Fin N)) (e : ServerPair N) :
    ¬ (e.1.map σ).IsDiag := by
  obtain ⟨i, j, hij, rfl⟩ := exists_eq_mkServerPair e
  exact Sym2.mk_isDiag_iff.not.mpr (σ.injective.ne hij)

/-- Equivalence on `ServerPair N` induced by a permutation $\sigma$ of the $N$ servers. -/
def permServerPair {N : ℕ} (σ : Equiv.Perm (Fin N)) : ServerPair N ≃ ServerPair N where
  toFun e := ⟨e.1.map σ, not_isDiag_map_of_injective σ e⟩
  invFun e := ⟨e.1.map σ.symm, not_isDiag_map_of_injective σ.symm e⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

/-- Definitional characterization of `permServerPair` on underlying `Sym2` values. -/
theorem permServerPair_def {N : ℕ} (σ : Equiv.Perm (Fin N)) (e : ServerPair N) :
    (permServerPair σ e).1 = e.1.map σ := by rfl

@[simp]
theorem permServerPair_refl {N : ℕ} :
    permServerPair (Equiv.refl (Fin N)) = Equiv.refl (ServerPair N) := by
  ext e : 1; exact Subtype.ext (by simp [permServerPair_def])

@[simp]
theorem permServerPair_symm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permServerPair σ).symm = permServerPair σ.symm := by rfl

@[simp, grind =]
theorem pairServers_permServerPair {N : ℕ} (σ : Equiv.Perm (Fin N)) (e : ServerPair N) :
    pairServers (permServerPair σ e) = (pairServers e).image σ := by
  obtain ⟨i, j, hij, rfl⟩ := exists_eq_mkServerPair e
  ext v; simp [permServerPair, mkServerPair, eq_comm]

/-- The support $\mathcal{E} = \{e \mid P(e) > 0\}$ of an edge selection policy $P$. -/
noncomputable def edgeSupport {N : ℕ} (P : ServerPair N → ℝ) : Finset (ServerPair N) :=
  {e : ServerPair N | 0 < P e}.toFinite.toFinset

/-- Definitional unfolding of `edgeSupport`. -/
theorem edgeSupport_def {N : ℕ} (P : ServerPair N → ℝ) :
    edgeSupport P = {e : ServerPair N | 0 < P e}.toFinite.toFinset := by rfl

@[simp, grind =]
theorem mem_edgeSupport_iff {N : ℕ} {P : ServerPair N → ℝ} {e : ServerPair N} :
    e ∈ edgeSupport P ↔ 0 < P e := by simp [edgeSupport]

/-- Off `edgeSupport P`, a nonnegative edge weight function vanishes. -/
theorem apply_eq_zero_of_notMem_edgeSupport {N : ℕ} {P : ServerPair N → ℝ}
    (hP : ∀ e, 0 ≤ P e) {e : ServerPair N} (he : e ∉ edgeSupport P) : P e = 0 :=
  le_antisymm (not_lt.mp ( mt mem_edgeSupport_iff.mpr he )) (hP e)

/-- Summing a nonnegative weight function over `edgeSupport P` agrees with the full sum. -/
theorem sum_edgeSupport_eq_sum {N : ℕ} {P : ServerPair N → ℝ} (hP : ∀ e, 0 ≤ P e) :
    ∑ e ∈ edgeSupport P, P e = ∑ e, P e :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ he ↦ apply_eq_zero_of_notMem_edgeSupport hP he

/-- Every probability distribution on `ServerPair N` has nonempty `edgeSupport`. -/
theorem edgeSupport_nonempty_of_isProbDist {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    (edgeSupport P).Nonempty :=
  let ⟨e, he⟩ := hP.exists_pos; ⟨e, mem_edgeSupport_iff.mpr he⟩

/-- Existence of a probability distribution on `ServerPair N` implies $2 \le N$. -/
theorem two_le_server_of_isProbDist {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) : 2 ≤ N :=
  let ⟨e, _⟩ := hP.exists_pos; two_le_of_serverPair e

/-- The classical uniform power-of-two edge selection policy assigning probability
$1 / \binom{N}{2}$ to every unordered server pair. -/
noncomputable def uniformPolicy (N : ℕ) : ServerPair N → ℝ :=
  fun _ ↦ ((N.choose 2 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `uniformPolicy`. -/
theorem uniformPolicy_def (N : ℕ) :
    uniformPolicy N = fun _ ↦ ((N.choose 2 : ℕ) : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem uniformPolicy_apply (N : ℕ) (e : ServerPair N) :
    uniformPolicy N e = ((N.choose 2 : ℕ) : ℝ)⁻¹ := by rfl

/-- For $N \ge 2$ servers, `uniformPolicy N` is a probability distribution on `ServerPair N`. -/
theorem isProbDist_uniformPolicy {N : ℕ} (hN : 2 ≤ N) : IsProbDist (uniformPolicy N) := by
  rw [isProbDist_iff]
  refine ⟨fun e ↦ by rw [uniformPolicy_apply]; positivity, ?_⟩
  have hpos : (0 : ℝ) < (N.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hN
  simp_rw [uniformPolicy_apply]
  rw [Finset.sum_const, Finset.card_univ, card_serverPair, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

@[simp]
theorem edgeSupport_uniformPolicy {N : ℕ} (hN : 2 ≤ N) :
    edgeSupport (uniformPolicy N) = Finset.univ := by
  ext e; simp [Nat.choose_pos hN]

/-- A $d$-server hyperedge in an $N$-server power-of-$d$ redundancy system, represented as a
subset of `Fin N` of cardinality $d$. -/
abbrev ServerHyperedge (N d : ℕ) : Type := {e : Finset (Fin N) // e.card = d}

/-- There are $\binom{N}{d}$ distinct $d$-server hyperedges in an $N$-server system. -/
theorem card_serverHyperedge (N d : ℕ) : Fintype.card (ServerHyperedge N d) = N.choose d := by
  let heq : ServerHyperedge N d ≃
      {e : Finset (Fin N) // e ∈ (Finset.univ : Finset (Fin N)).powersetCard d} :=
    { toFun := fun e ↦ ⟨e.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩⟩
      invFun := fun e ↦ ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The classical uniform power-of-$d$ hyperedge selection policy assigning probability
$1 / \binom{N}{d}$ to every $d$-server subset. -/
noncomputable def uniformHyperPolicy (N d : ℕ) : ServerHyperedge N d → ℝ :=
  fun _ ↦ ((N.choose d : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `uniformHyperPolicy`. -/
theorem uniformHyperPolicy_def (N d : ℕ) :
    uniformHyperPolicy N d = fun _ ↦ ((N.choose d : ℕ) : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem uniformHyperPolicy_apply (N d : ℕ) (e : ServerHyperedge N d) :
    uniformHyperPolicy N d e = ((N.choose d : ℕ) : ℝ)⁻¹ := by rfl

/-- When $d \le N$, `uniformHyperPolicy N d` is a probability distribution on
`ServerHyperedge N d`. -/
theorem isProbDist_uniformHyperPolicy {N d : ℕ} (hd : d ≤ N) :
    IsProbDist (uniformHyperPolicy N d) := by
  rw [isProbDist_iff]
  refine ⟨fun e ↦ by rw [uniformHyperPolicy_apply]; positivity, ?_⟩
  have hpos : (0 : ℝ) < (N.choose d : ℕ) := by exact_mod_cast Nat.choose_pos hd
  simp_rw [uniformHyperPolicy_apply]
  rw [Finset.sum_const, Finset.card_univ, card_serverHyperedge, nsmul_eq_mul,
    mul_inv_cancel₀ hpos.ne']

end ServerPairs

/-! ### Covered Servers, Service Rates, and Redundancy Stability -/

section Stability

/-- The set of busy servers $\bigcup_{j=1}^{|c|} c_j$ covered by central-queue state `c`. -/
def coveredServers {N : ℕ} (c : List (ServerPair N)) : Finset (Fin N) :=
  c.foldr (fun e acc ↦ pairServers e ∪ acc) ∅

/-- Definitional unfolding of `coveredServers`. -/
theorem coveredServers_def {N : ℕ} (c : List (ServerPair N)) :
    coveredServers c = c.foldr (fun e acc ↦ pairServers e ∪ acc) ∅ := by rfl

@[simp, grind =]
theorem coveredServers_nil {N : ℕ} : coveredServers ([] : List (ServerPair N)) = ∅ := by rfl

@[simp, grind =]
theorem coveredServers_cons {N : ℕ} (e : ServerPair N) (c : List (ServerPair N)) :
    coveredServers (e :: c) = pairServers e ∪ coveredServers c := by rfl

/-- A singleton central queue `[e]` covers precisely the two endpoint servers `pairServers e`. -/
theorem coveredServers_singleton {N : ℕ} (e : ServerPair N) :
    coveredServers [e] = pairServers e := by simp

@[simp, grind =]
theorem coveredServers_append {N : ℕ} (c₁ c₂ : List (ServerPair N)) :
    coveredServers (c₁ ++ c₂) = coveredServers c₁ ∪ coveredServers c₂ := by
  induction c₁ with
  | nil => simp
  | cons e tl ih => simp [ih, Finset.union_assoc]

@[simp, grind =]
theorem mem_coveredServers_iff {N : ℕ} {c : List (ServerPair N)} {v : Fin N} :
    v ∈ coveredServers c ↔ ∃ e ∈ c, v ∈ pairServers e := by
  induction c with
  | nil => simp
  | cons e tl ih => simp [ih]

/-- Taking a longer prefix of an occupancy list covers a larger subset of servers. -/
theorem coveredServers_take_mono {N : ℕ} (c : List (ServerPair N)) {i j : ℕ} (hij : i ≤ j) :
    coveredServers (c.take i) ⊆ coveredServers (c.take j) := by
  intro v hv
  rw [mem_coveredServers_iff] at hv ⊢
  obtain ⟨e, he, hv⟩ := hv
  have htake : c.take i = (c.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
  exact ⟨e, List.mem_of_mem_take (htake ▸ he), hv⟩

/-- Every nonempty occupancy list covers at least $2$ distinct servers. -/
theorem two_le_card_coveredServers {N : ℕ} {c : List (ServerPair N)} (hc : c ≠ []) :
    2 ≤ (coveredServers c).card := by
  rcases c with _ | ⟨e, tl⟩
  · contradiction
  · exact (card_pairServers e).symm.trans_le (Finset.card_le_card Finset.subset_union_left)

/-- The set of servers $\bigcup_{e \in S} e$ incident to a finite subset $S$ of server pairs. -/
def coveredEdgeSet {N : ℕ} (S : Finset (ServerPair N)) : Finset (Fin N) :=
  S.biUnion pairServers

/-- Definitional unfolding of `coveredEdgeSet`. -/
theorem coveredEdgeSet_def {N : ℕ} (S : Finset (ServerPair N)) :
    coveredEdgeSet S = S.biUnion pairServers := by rfl

@[simp]
theorem coveredEdgeSet_empty {N : ℕ} : coveredEdgeSet (∅ : Finset (ServerPair N)) = ∅ := by rfl

@[simp, grind =]
theorem mem_coveredEdgeSet_iff {N : ℕ} {S : Finset (ServerPair N)} {v : Fin N} :
    v ∈ coveredEdgeSet S ↔ ∃ e ∈ S, v ∈ pairServers e := by simp [coveredEdgeSet]

/-- Monotonicity of `coveredEdgeSet` with respect to edge-set inclusion. -/
theorem coveredEdgeSet_mono {N : ℕ} {S T : Finset (ServerPair N)} (h : S ⊆ T) :
    coveredEdgeSet S ⊆ coveredEdgeSet T := fun _ hv ↦
  let ⟨e, he, hv⟩ := mem_coveredEdgeSet_iff.mp hv
  mem_coveredEdgeSet_iff.mpr ⟨e, h he, hv⟩

/-- Every nonempty set of server pairs covers at least $2$ servers. -/
theorem two_le_card_coveredEdgeSet {N : ℕ} {S : Finset (ServerPair N)} (hS : S.Nonempty) :
    2 ≤ (coveredEdgeSet S).card :=
  let ⟨e, he⟩ := hS
  (card_pairServers e).symm.trans_le
    (Finset.card_le_card (Finset.subset_biUnion_of_mem pairServers he))

/-- Any finite set $S$ of server pairs has cardinality at most
$\binom{|\mathrm{coveredEdgeSet}(S)|}{2}$. -/
theorem card_le_choose_two_coveredEdgeSet {N : ℕ} (S : Finset (ServerPair N)) :
    S.card ≤ (coveredEdgeSet S).card.choose 2 := by
  have hsub : S.image pairServers ⊆ (coveredEdgeSet S).powersetCard 2 := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨e, he, rfl⟩
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_biUnion_of_mem pairServers he, card_pairServers e⟩
  calc S.card = (S.image pairServers).card :=
        (Finset.card_image_of_injective S pairServers_injective).symm
    _ ≤ ((coveredEdgeSet S).powersetCard 2).card := Finset.card_le_card hsub
    _ = (coveredEdgeSet S).card.choose 2 := Finset.card_powersetCard 2 (coveredEdgeSet S)

/-- Aggregate service rate $\mu(c_1, \dots, c_q) = \mu |\bigcup_{j=1}^q c_j|$ of state `c`. -/
def cocServiceRate {N : ℕ} (mu : ℝ) (c : List (ServerPair N)) : ℝ :=
  mu * ((coveredServers c).card : ℝ)

/-- Definitional unfolding of `cocServiceRate`. -/
theorem cocServiceRate_def {N : ℕ} (mu : ℝ) (c : List (ServerPair N)) :
    cocServiceRate mu c = mu * ((coveredServers c).card : ℝ) := by rfl

@[simp, grind =]
theorem cocServiceRate_nil {N : ℕ} (mu : ℝ) :
    cocServiceRate mu ([] : List (ServerPair N)) = 0 := by simp [cocServiceRate]

/-- In any nonempty occupancy state, `cocServiceRate mu c > 0` whenever $\mu > 0$. -/
theorem cocServiceRate_pos {N : ℕ} {mu : ℝ} (hmu : 0 < mu) {c : List (ServerPair N)}
    (hc : c ≠ []) : 0 < cocServiceRate mu c := by
  rw [cocServiceRate]
  exact mul_pos hmu
    (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_card_coveredServers hc))

/-- Stability condition for an $N$-server redundancy c.o.c. system: $\lambda > 0$, $\mu > 0$, and
every nonempty subset $S \subseteq \mathcal{E}$ satisfies
$N\lambda \sum_{e \in S} P(e) < \mu |\bigcup_{e \in S} e|$. -/
def IsCocStable (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) : Prop :=
  0 < lam ∧ 0 < mu ∧ ∀ S : Finset (ServerPair N), S.Nonempty → S ⊆ edgeSupport P →
    (N : ℝ) * lam * (∑ e ∈ S, P e) < mu * ((coveredEdgeSet S).card : ℝ)

/-- Definitional unfolding of `IsCocStable`. -/
theorem isCocStable_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    IsCocStable N lam mu P = (0 < lam ∧ 0 < mu ∧ ∀ S : Finset (ServerPair N),
      S.Nonempty → S ⊆ edgeSupport P →
        (N : ℝ) * lam * (∑ e ∈ S, P e) < mu * ((coveredEdgeSet S).card : ℝ)) := by rfl

@[simp, grind =]
theorem isCocStable_iff {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ} :
    IsCocStable N lam mu P ↔ 0 < lam ∧ 0 < mu ∧ ∀ S : Finset (ServerPair N),
      S.Nonempty → S ⊆ edgeSupport P →
        (N : ℝ) * lam * (∑ e ∈ S, P e) < mu * ((coveredEdgeSet S).card : ℝ) := by rfl

/-- Arrival rate positivity component of `IsCocStable`. -/
theorem IsCocStable.lam_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (h : IsCocStable N lam mu P) : 0 < lam := h.1

/-- Server speed positivity component of `IsCocStable`. -/
theorem IsCocStable.mu_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (h : IsCocStable N lam mu P) : 0 < mu := h.2.1

/-- Subset-expansion inequality component of `IsCocStable`. -/
theorem IsCocStable.subset_bound {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (h : IsCocStable N lam mu P) {S : Finset (ServerPair N)} (hS : S.Nonempty)
    (hSub : S ⊆ edgeSupport P) :
    (N : ℝ) * lam * (∑ e ∈ S, P e) < mu * ((coveredEdgeSet S).card : ℝ) := h.2.2 S hS hSub

/-- For a probability distribution $P$, `IsCocStable N lam mu P` is equivalent to requiring the
drift bound over **all** nonempty subsets $S$ of server pairs. -/
theorem isCocStable_iff_forall_nonempty {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) :
    IsCocStable N lam mu P ↔
      0 < lam ∧ 0 < mu ∧
        ∀ S : Finset (ServerPair N), S.Nonempty →
          (N : ℝ) * lam * (∑ e ∈ S, P e) < mu * ((coveredEdgeSet S).card : ℝ) := by
  refine ⟨fun h ↦ ⟨h.lam_pos, h.mu_pos, fun S hS ↦ ?_⟩,
    fun ⟨hlam, hmu, hall⟩ ↦ ⟨hlam, hmu, fun S hS _ ↦ hall S hS⟩⟩
  classical
  let S' : Finset (ServerPair N) := S ∩ edgeSupport P
  have hsum_eq : ∑ e ∈ S, P e = ∑ e ∈ S', P e :=
    (Finset.sum_subset Finset.inter_subset_left fun e he hnot ↦
      apply_eq_zero_of_notMem_edgeSupport hP.nonneg
        (fun hmem ↦ hnot (Finset.mem_inter.mpr ⟨he, hmem⟩))).symm
  rw [hsum_eq]
  rcases S'.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, Finset.sum_empty, mul_zero]
    exact mul_pos h.mu_pos
      (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_card_coveredEdgeSet hS))
  · calc (N : ℝ) * lam * (∑ e ∈ S', P e)
        < mu * ((coveredEdgeSet S').card : ℝ) := h.subset_bound hNe Finset.inter_subset_right
      _ ≤ mu * ((coveredEdgeSet S).card : ℝ) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast Finset.card_le_card (coveredEdgeSet_mono Finset.inter_subset_left))
          h.mu_pos.le

/-- Necessary stability condition: any stable weighted power-of-two policy $P$ satisfies
$\lambda < \mu$. -/
theorem IsCocStable.lam_lt_mu {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hStab : IsCocStable N lam mu P) (hP : IsProbDist P) : lam < mu := by
  have hN_pos : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_server_of_isProbDist hP)
  have hfull := hStab.subset_bound (edgeSupport_nonempty_of_isProbDist hP) Subset.rfl
  rw [sum_edgeSupport_eq_sum hP.nonneg, hP.sum_eq_one, mul_one] at hfull
  have hcov_le : ((coveredEdgeSet (edgeSupport P)).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ (coveredEdgeSet (edgeSupport P))).trans_eq
      (Fintype.card_fin N)
  have hlt : (N : ℝ) * lam < (N : ℝ) * mu := by
    calc (N : ℝ) * lam < mu * ((coveredEdgeSet (edgeSupport P)).card : ℝ) := hfull
      _ ≤ mu * (N : ℝ) := mul_le_mul_of_nonneg_left hcov_le hStab.mu_pos.le
      _ = (N : ℝ) * mu := mul_comm _ _
  exact lt_of_mul_lt_mul_left hlt hN_pos.le

/-- Under the classical uniform power-of-two policy on $N \ge 2$ servers with $\mu > 0$,
`IsCocStable N lam mu (uniformPolicy N)` holds if and only if $0 < \lambda < \mu$. -/
theorem isCocStable_uniformPolicy_iff {N : ℕ} {lam mu : ℝ} (hN : 2 ≤ N) (hmu : 0 < mu) :
    IsCocStable N lam mu (uniformPolicy N) ↔ 0 < lam ∧ lam < mu := by
  refine ⟨fun h ↦ ⟨h.lam_pos, h.lam_lt_mu (isProbDist_uniformPolicy hN)⟩, ?_⟩
  rintro ⟨hlam, hlt⟩
  refine ⟨hlam, hmu, fun S hS _ ↦ ?_⟩
  set k := (coveredEdgeSet S).card
  have hk2 : 2 ≤ k := two_le_card_coveredEdgeSet hS
  have hkN : k ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hchoose_k : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hchoose_N : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
  have hnat_ineq : N * S.card ≤ k * N.choose 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ Nat.zero_lt_two
    calc 2 * (N * S.card) = N * (2 * S.card) := by ring
      _ ≤ N * (2 * k.choose 2) :=
        Nat.mul_le_mul_left N (Nat.mul_le_mul_left 2 (card_le_choose_two_coveredEdgeSet S))
      _ = k * (N * (k - 1)) := by rw [hchoose_k]; ring
      _ ≤ k * (N * (N - 1)) :=
        Nat.mul_le_mul_left k (Nat.mul_le_mul_left N (Nat.sub_le_sub_right hkN 1))
      _ = 2 * (k * N.choose 2) := by rw [← hchoose_N]; ring
  have hchoose_pos : (0 : ℝ) < (N.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hN
  have hreal_ineq : (N : ℝ) * (∑ e ∈ S, uniformPolicy N e) ≤ (k : ℝ) := by
    simp_rw [uniformPolicy_apply]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hchoose_pos]
    exact_mod_cast hnat_ineq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hk2
  calc (N : ℝ) * lam * (∑ e ∈ S, uniformPolicy N e)
      = lam * ((N : ℝ) * (∑ e ∈ S, uniformPolicy N e)) := by ring
    _ ≤ lam * (k : ℝ) := mul_le_mul_of_nonneg_left hreal_ineq hlam.le
    _ < mu * (k : ℝ) := mul_lt_mul_of_pos_right hlt hk_pos

/-- Universal light-traffic stability: whenever $0 < \lambda$, $0 < \mu$, and $N\lambda < 2\mu$,
**every** edge selection probability distribution $P$ satisfies `IsCocStable N lam mu P`. -/
theorem isCocStable_of_mul_lam_lt_two_mu {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hload : (N : ℝ) * lam < 2 * mu) (hP : IsProbDist P) :
    IsCocStable N lam mu P := by
  refine ⟨hlam, hmu, fun S hS _ ↦ ?_⟩
  have hsum_le : ∑ e ∈ S, P e ≤ 1 :=
    hP.sum_eq_one ▸ Finset.sum_le_univ_sum_of_nonneg hP.nonneg
  have hk2 : (2 : ℝ) ≤ ((coveredEdgeSet S).card : ℝ) := by
    exact_mod_cast two_le_card_coveredEdgeSet hS
  calc (N : ℝ) * lam * (∑ e ∈ S, P e)
      ≤ (N : ℝ) * lam * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ < mu * 2 := by linarith
    _ ≤ mu * ((coveredEdgeSet S).card : ℝ) := mul_le_mul_of_nonneg_left hk2 hmu.le

end Stability

/-! ### The Multivariate Occupancy Polynomial $\alpha_q(P)$ -/

section AlphaCoeff

/-- The degree-$q$ occupancy polynomial
$\alpha_q(P) = \sum_{c \in \mathcal{E}^q} \prod_{i=1}^q \frac{P(c_i)}{|\bigcup_{j \le i} c_j|}$
governing the stationary queue-length coefficients of an $N$-server weighted power-of-two
redundancy system. -/
noncomputable def alphaCoeff (N : ℕ) (P : ServerPair N → ℝ) (q : ℕ) : ℝ :=
  ∑ c : Fin q → ServerPair N,
    ∏ i : Fin q, P (c i) /
      (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j))).card : ℝ)

/-- Definitional unfolding of `alphaCoeff`. -/
theorem alphaCoeff_def (N : ℕ) (P : ServerPair N → ℝ) (q : ℕ) :
    alphaCoeff N P q =
      ∑ c : Fin q → ServerPair N,
        ∏ i : Fin q, P (c i) /
          (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
            (fun j ↦ pairServers (c j))).card : ℝ) := by rfl

/-- Prefix covered servers of `List.ofFn c` coincide with the indexed `Finset.biUnion` appearing in
`alphaCoeff`. -/
theorem coveredServers_take_ofFn {N q : ℕ} (c : Fin q → ServerPair N) (i : Fin q) :
    coveredServers ((List.ofFn c).take (i.val + 1)) =
      (Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion (fun j ↦ pairServers (c j)) := by
  ext v
  simp only [mem_coveredServers_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨e, he, hv⟩
    rw [List.mem_iff_getElem] at he
    obtain ⟨k, hk, rfl⟩ := he
    have hk_lt : k < i.val + 1 := by simp only [List.length_take, List.length_ofFn] at hk; omega
    let j : Fin q := ⟨k, lt_of_lt_of_le hk_lt i.isLt⟩
    exact ⟨j, Nat.lt_succ_iff.mp hk_lt, by simpa [j] using hv⟩
  · rintro ⟨j, hji, hv⟩
    refine ⟨c j, List.mem_iff_getElem.mpr ⟨j.val, ?_, ?_⟩, hv⟩
    · simp only [List.length_take, List.length_ofFn]; omega
    · rw [List.getElem_take, List.getElem_ofFn]

/-- Each prefix server union in `alphaCoeff` contains at least $2$ servers. -/
theorem two_le_card_biUnion_pairServers {N q : ℕ} (c : Fin q → ServerPair N) (i : Fin q) :
    2 ≤ (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
      (fun j ↦ pairServers (c j))).card) := by
  have hi : i ∈ Finset.univ.filter (fun j : Fin q ↦ j ≤ i) := by simp
  exact (card_pairServers (c i)).symm.trans_le
    (Finset.card_le_card (Finset.subset_biUnion_of_mem (fun j ↦ pairServers (c j)) hi))

@[simp, grind =]
theorem alphaCoeff_zero (N : ℕ) (P : ServerPair N → ℝ) : alphaCoeff N P 0 = 1 := by
  simp [alphaCoeff]

/-- For every edge selection probability distribution $P$, $\alpha_1(P) = 1 / 2$. -/
theorem alphaCoeff_one {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    alphaCoeff N P 1 = 1 / 2 := by
  rw [alphaCoeff_def, ← (Equiv.funUnique (Fin 1) (ServerPair N)).symm.sum_comp
    (fun c : Fin 1 → ServerPair N ↦ ∏ i : Fin 1, P (c i) /
      (((Finset.univ.filter (fun j : Fin 1 ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j))).card : ℝ))]
  have hterm : ∀ e : ServerPair N,
      (∏ i : Fin 1, P (((Equiv.funUnique (Fin 1) (ServerPair N)).symm e) i) /
        (((Finset.univ.filter (fun j : Fin 1 ↦ j ≤ i)).biUnion
          (fun j ↦ pairServers (((Equiv.funUnique (Fin 1) (ServerPair N)).symm e) j))).card : ℝ)) =
        P e / 2 := fun e ↦ by rw [Fin.prod_univ_one]; simp
  simp_rw [hterm, ← Finset.sum_div, hP.sum_eq_one]

/-- Restricting `alphaCoeff N P q` to tuples in `edgeSupport P` preserves its value. -/
theorem alphaCoeff_eq_sum_edgeSupport (N : ℕ) {P : ServerPair N → ℝ} (hP : ∀ e, 0 ≤ P e) (q : ℕ) :
    alphaCoeff N P q =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin q ↦ edgeSupport P),
        ∏ i : Fin q, P (c i) /
          (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
            (fun j ↦ pairServers (c j))).card : ℝ) := by
  rw [alphaCoeff_def]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  rw [Fintype.mem_piFinset, not_forall] at hc
  obtain ⟨i, hi⟩ := hc
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [apply_eq_zero_of_notMem_edgeSupport hP hi, zero_div])

/-- `alphaCoeff N P q` is nonnegative whenever all edge weights $P(e)$ are nonnegative. -/
theorem alphaCoeff_nonneg {N : ℕ} {P : ServerPair N → ℝ} (hP : ∀ e, 0 ≤ P e) (q : ℕ) :
    0 ≤ alphaCoeff N P q :=
  Finset.sum_nonneg fun c _ ↦ Finset.prod_nonneg fun i _ ↦
    div_nonneg (hP (c i)) (Nat.cast_nonneg _)

/-- For any edge selection probability distribution $P$, $\alpha_q(P) > 0$ for all $q \ge 0$. -/
theorem alphaCoeff_pos {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    0 < alphaCoeff N P q := by
  rw [alphaCoeff_def]
  obtain ⟨e₀, he₀⟩ := hP.exists_pos
  let f : (Fin q → ServerPair N) → ℝ := fun c ↦
    ∏ i : Fin q, P (c i) /
      (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j))).card : ℝ)
  let c₀ : Fin q → ServerPair N := fun _ ↦ e₀
  have hc₀_pos : 0 < f c₀ := Finset.prod_pos fun i _ ↦ div_pos he₀
    (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_card_biUnion_pairServers c₀ i))
  have hle : f c₀ ≤ ∑ c : Fin q → ServerPair N, f c :=
    Finset.single_le_sum (fun c _ ↦ Finset.prod_nonneg fun i _ ↦
      div_nonneg (hP.nonneg (c i)) (Nat.cast_nonneg _)) (Finset.mem_univ c₀)
  exact lt_of_lt_of_le hc₀_pos hle

private lemma sum_prod_const_fun {α : Type*} [Fintype α] (g : α → ℝ) (q : ℕ) :
    (∑ c : Fin q → α, ∏ i : Fin q, g (c i)) = (∑ a : α, g a) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← (Fin.consEquiv fun _ : Fin (q + 1) ↦ α).sum_comp
      (fun c : Fin (q + 1) → α ↦ ∏ i : Fin (q + 1), g (c i))]
    simp only [Fintype.sum_prod_type]
    have hstep : ∀ x : α × (Fin q → α),
        (∏ i : Fin (q + 1), g ((Fin.consEquiv fun _ : Fin (q + 1) ↦ α) x i)) =
          g x.1 * ∏ j : Fin q, g (x.2 j) := fun x ↦ by rw [Fin.prod_univ_succ]; rfl
    simp_rw [hstep, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

/-- Universal upper bound $\alpha_q(P) \le (1 / 2)^q$ for every probability distribution $P$. -/
theorem alphaCoeff_le_half_pow {N : ℕ} {P : ServerPair N → ℝ} (hP : IsProbDist P) (q : ℕ) :
    alphaCoeff N P q ≤ (1 / 2 : ℝ) ^ q := by
  rw [alphaCoeff_def, ← hP.sum_eq_one, Finset.sum_div, ← sum_prod_const_fun (fun e ↦ P e / 2) q]
  refine Finset.sum_le_sum fun c _ ↦ Finset.prod_le_prod₀
    (fun i _ ↦ div_nonneg (hP.nonneg (c i)) (Nat.cast_nonneg _)) fun i _ ↦ ?_
  exact div_le_div_of_nonneg_left (hP.nonneg (c i)) (by norm_num)
    (by exact_mod_cast two_le_card_biUnion_pairServers c i)

/-- Invariance of `alphaCoeff` under permutations of the $N$ servers. -/
theorem alphaCoeff_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (P : ServerPair N → ℝ) (q : ℕ) :
    alphaCoeff N (P ∘ permServerPair σ) q = alphaCoeff N P q := by
  rw [alphaCoeff_def, alphaCoeff_def]
  let ev : (Fin q → ServerPair N) ≃ (Fin q → ServerPair N) :=
    Equiv.piCongrRight fun _ ↦ permServerPair σ
  rw [← ev.symm.sum_comp (fun c : Fin q → ServerPair N ↦ ∏ i : Fin q, (P ∘ permServerPair σ) (c i) /
    (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
      (fun j ↦ pairServers (c j))).card : ℝ))]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hval : ∀ j : Fin q, permServerPair σ (ev.symm c j) = c j :=
    fun j ↦ (permServerPair σ).apply_symm_apply (c j)
  have hbi : ((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
      (fun j ↦ pairServers (ev.symm c j))) =
      (((Finset.univ.filter (fun j : Fin q ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j)))).image σ.symm := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hji, hv⟩
      refine ⟨σ v, ⟨j, hji, ?_⟩, σ.symm_apply_apply v⟩
      rw [← hval j, pairServers_permServerPair]; exact Finset.mem_image_of_mem σ hv
    · rintro ⟨w, ⟨j, hji, hw⟩, rfl⟩
      refine ⟨j, hji, ?_⟩
      change σ.symm w ∈ pairServers (permServerPair σ.symm (c j))
      rw [pairServers_permServerPair]; exact Finset.mem_image_of_mem σ.symm hw
  simp only [Function.comp_apply, hval, hbi, Finset.card_image_of_injective _ σ.symm.injective]

/-- Continuity of the polynomial map $P \mapsto \alpha_q(P)$. -/
theorem continuous_alphaCoeff (N q : ℕ) :
    Continuous (fun P : ServerPair N → ℝ ↦ alphaCoeff N P q) := by
  unfold alphaCoeff; fun_prop

end AlphaCoeff

end Papers.arxiv_2111_05777
