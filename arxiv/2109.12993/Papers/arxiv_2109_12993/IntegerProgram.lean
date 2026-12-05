module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations
public import Papers.arxiv_2109_12993.MaxSumDP

/-!
# Multigraph Integer Programming Feasibility and Shared IP Helpers

Formalization of the multigraph `(D, F)` integer programming characterization
(`theo:mg-realization`, `main.tex:490-525`) from Section 4 of Uroš Čibej, Aaron Li, István
Miklós, Sohaib Nasir, and Varun Srikanth, *Constructing bounded degree graphs with prescribed
degree and neighbor degree sequences* (`arXiv:2109.12993`, `main.tex`), together with shared
linear-constraint, max-gate-chain, and vertex-type transfer helpers used by the loopless-multigraph
and simple-graph IP modules.

## Main declarations

- **Shared IP and finite-transfer helpers**: `eqPair`, `affineScale`, `affineAdd`, `affineEq`,
  `chainPrefixExpr`, `maxChainConstraints`, `strictPairs`, `multigraph_transfer`,
  `isMultigraphDFRealizable_iff_fin`, `isLooplessDFRealizable_iff_fin`,
  `isSimpleDFRealizable_iff_fin`.
- **Multigraph `(D, F)` IP feasibility**: `MultigraphIPVar`, `multigraphIPVarEquiv`,
  `card_multigraphIPVar`, `multigraphIP`, `length_multigraphIP_constraints`,
  `multigraphIP_constraints_length`, `multigraphIP_satisfiedBy_iff`,
  `isMultigraphDFRealizable_iff_multigraphIP`,
  `isMultigraphDFRealizable_iff_multigraphIP_of_fintype`,
  `isMultigraphDFRealizable_iff_multigraphIP_sup`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 4):
- Theorem 17 (`\label{theo:mg-realization}`, eqs. `eq:mg-forced-bipartite`, `eq:mg-parity`,
  `main.tex:492-524`): `MultigraphIPVar`, `multigraphIP`,
  `isMultigraphDFRealizable_iff_multigraphIP`,
  `isMultigraphDFRealizable_iff_multigraphIP_of_fintype`,
  `isMultigraphDFRealizable_iff_multigraphIP_sup`.

## Formalization Notes

- Since `BoundedPartition Δ` restricts to positive-degree partitions (`h(λ) ≥ 1`,
  `main.tex:207`), `isMultigraphDFRealizable_iff_multigraphIP` makes `∀ v, 1 ≤ D v` and
  `∀ v, D v ≤ Δ` explicit.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2 Matrix

universe u v

/-! ### 1. Shared Linear-Constraint, Max-Gate-Chain, and Transfer Helpers -/

section Helpers

/-- Pair of linear inequalities encoding `∑ v, coeff v * x v = rhs`. -/
def eqPair {Var : Type*} (coeff : Var → ℤ) (rhs : ℤ) : List (LinearInequality Var) :=
  [⟨coeff, rhs⟩, ⟨fun v ↦ -coeff v, -rhs⟩]

theorem length_eqPair {Var : Type*} (coeff : Var → ℤ) (rhs : ℤ) :
    (eqPair coeff rhs).length = 2 := (rfl)

theorem forall_mem_eqPair_iff {Var : Type*} [Fintype Var] (coeff : Var → ℤ) (rhs : ℤ)
    (x : Var → ℤ) :
    (∀ c ∈ eqPair coeff rhs, c.SatisfiedBy x) ↔ ∑ v : Var, coeff v * x v = rhs := by
  simp only [eqPair, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    LinearInequality.mk_satisfiedBy_iff, neg_mul, Finset.sum_neg_distrib]
  omega

/-- Scalar multiple `c * e` of an `AffineExpr Var`. -/
def affineScale {Var : Type*} (c : ℤ) (e : AffineExpr Var) : AffineExpr Var :=
  ⟨fun v ↦ c * e.coeff v, c * e.const⟩

@[simp] theorem eval_affineScale {Var : Type*} [Fintype Var] (c : ℤ) (e : AffineExpr Var)
    (x : Var → ℤ) : (affineScale c e).eval x = c * e.eval x := by
  rcases e with ⟨coeff, const⟩
  simp only [affineScale, AffineExpr.eval_mk, mul_assoc, ← Finset.mul_sum]
  ring

/-- Sum `e₁ + e₂` of two `AffineExpr Var` expressions. -/
def affineAdd {Var : Type*} (e₁ e₂ : AffineExpr Var) : AffineExpr Var :=
  ⟨fun v ↦ e₁.coeff v + e₂.coeff v, e₁.const + e₂.const⟩

@[simp] theorem eval_affineAdd {Var : Type*} [Fintype Var] (e₁ e₂ : AffineExpr Var)
    (x : Var → ℤ) : (affineAdd e₁ e₂).eval x = e₁.eval x + e₂.eval x := by
  rcases e₁ with ⟨c₁, k₁⟩
  rcases e₂ with ⟨c₂, k₂⟩
  simp only [affineAdd, AffineExpr.eval_mk, add_mul, Finset.sum_add_distrib]
  ring

/-- Two-inequality encoding of `e₁.eval x = e₂.eval x`. -/
def affineEq {Var : Type*} (e₁ e₂ : AffineExpr Var) : List (LinearInequality Var) :=
  [e₁.leConstraint e₂, e₂.leConstraint e₁]

theorem length_affineEq {Var : Type*} (e₁ e₂ : AffineExpr Var) :
    (affineEq e₁ e₂).length = 2 := (rfl)

theorem forall_mem_affineEq_iff {Var : Type*} [Fintype Var] (e₁ e₂ : AffineExpr Var)
    (x : Var → ℤ) : (∀ c ∈ affineEq e₁ e₂, c.SatisfiedBy x) ↔ e₁.eval x = e₂.eval x := by
  simp only [affineEq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    AffineExpr.satisfiedBy_leConstraint]
  omega

/-- Running prefix expression along a max-gate chain (`Fin.cases (candExpr 0) ...`). -/
def chainPrefixExpr {Var : Type*} [DecidableEq Var] {m : ℕ}
    (candExpr : Fin (m + 1) → AffineExpr Var) (zMaxVar : Fin m → Var) :
    Fin (m + 1) → AffineExpr Var :=
  Fin.cases (candExpr 0) (fun r ↦ AffineExpr.ofVar (zMaxVar r))

/-- Linear inequalities encoding a max-gate chain computing `max_k candExpr k` into `outVar`. -/
def maxChainConstraints {Var : Type*} [DecidableEq Var] {m : ℕ}
    (candExpr : Fin (m + 1) → AffineExpr Var) (zMaxVar bMaxVar : Fin m → Var)
    (outVar : Var) (M : ℤ) : List (LinearInequality Var) :=
  ((List.finRange m).flatMap fun r ↦
    maxGateConstraints (chainPrefixExpr candExpr zMaxVar r.castSucc) (candExpr r.succ)
      M (zMaxVar r) (bMaxVar r)) ++
  affineEq (AffineExpr.ofVar outVar) (chainPrefixExpr candExpr zMaxVar (Fin.last m))

theorem length_maxChainConstraints {Var : Type*} [DecidableEq Var] {m : ℕ}
    (candExpr : Fin (m + 1) → AffineExpr Var) (zMaxVar bMaxVar : Fin m → Var)
    (outVar : Var) (M : ℤ) :
    (maxChainConstraints candExpr zMaxVar bMaxVar outVar M).length = 6 * m + 2 := by
  simp [maxChainConstraints, length_affineEq, mul_comm]

theorem forall_mem_maxChainConstraints_imp {Var : Type*} [Fintype Var] [DecidableEq Var]
    {m : ℕ} {candExpr : Fin (m + 1) → AffineExpr Var} {zMaxVar bMaxVar : Fin m → Var}
    {outVar : Var} {M : ℤ} {x : Var → ℤ}
    (h : ∀ c ∈ maxChainConstraints candExpr zMaxVar bMaxVar outVar M, c.SatisfiedBy x)
    (hv : ∀ k' : Fin (m + 1), 0 ≤ (candExpr k').eval x ∧ (candExpr k').eval x ≤ M) :
    x outVar = Finset.univ.sup' Finset.univ_nonempty (fun k' ↦ (candExpr k').eval x) := by
  have hgates : ∀ r : Fin m,
      IsMaxGateSolution ((chainPrefixExpr candExpr zMaxVar r.castSucc).eval x)
        ((candExpr r.succ).eval x) M (x (zMaxVar r)) (x (bMaxVar r)) := fun r ↦
    (forall_mem_maxGateConstraints_iff _ _ M _ _ x).mp fun c hc ↦
      h c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hc⟩))
  have hout : x outVar = (chainPrefixExpr candExpr zMaxVar (Fin.last m)).eval x := by
    have h1 := (forall_mem_affineEq_iff (AffineExpr.ofVar outVar)
      (chainPrefixExpr candExpr zMaxVar (Fin.last m)) x).mp fun c hc ↦
      h c (List.mem_append_right _ hc)
    simpa only [AffineExpr.eval_ofVar] using h1
  let z : Fin (m + 1) → ℤ := fun s ↦ (chainPrefixExpr candExpr zMaxVar s).eval x
  let b : Fin m → ℤ := fun r ↦ x (bMaxVar r)
  have hz0 : z 0 = (candExpr 0).eval x := by simp [z, chainPrefixExpr]
  have hzsucc : ∀ r : Fin m, z r.succ = x (zMaxVar r) := by simp [z, chainPrefixExpr]
  have hchain : IsMaxGateChain M (fun k' ↦ (candExpr k').eval x) z b := by
    rw [isMaxGateChain_iff]
    refine ⟨hz0, fun r ↦ ?_⟩
    rw [hzsucc r]
    exact hgates r
  exact (exists_isMaxGateChain_eq_iff M (fun k' ↦ (candExpr k').eval x) hv (x outVar)).mp
    ⟨z, b, hchain, hout.symm⟩

theorem satisfies_maxChainConstraints_of_chain {Var : Type*} [Fintype Var] [DecidableEq Var]
    {m : ℕ} {candExpr : Fin (m + 1) → AffineExpr Var} {zMaxVar bMaxVar : Fin m → Var}
    {outVar : Var} {M : ℤ} {x : Var → ℤ} {v z : Fin (m + 1) → ℤ} {b : Fin m → ℤ}
    (hchain : IsMaxGateChain M v z b)
    (hcand : ∀ k', (candExpr k').eval x = v k')
    (hzVar : ∀ r, x (zMaxVar r) = z r.succ)
    (hbVar : ∀ r, x (bMaxVar r) = b r)
    (hout : x outVar = z (Fin.last m)) :
    ∀ c ∈ maxChainConstraints candExpr zMaxVar bMaxVar outVar M, c.SatisfiedBy x := by
  obtain ⟨hz0, hstep⟩ := isMaxGateChain_iff.mp hchain
  have hpref : ∀ s : Fin (m + 1), (chainPrefixExpr candExpr zMaxVar s).eval x = z s := by
    intro s
    refine Fin.cases ?_ (fun r ↦ ?_) s
    · simpa [chainPrefixExpr] using (hcand 0).trans hz0.symm
    · simpa [chainPrefixExpr] using hzVar r
  intro c hc
  rw [maxChainConstraints, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨r, _, hcr⟩ := List.mem_flatMap.mp hc
    refine (forall_mem_maxGateConstraints_iff _ _ M _ _ x).mpr ?_ c hcr
    rw [hpref r.castSucc, hcand r.succ, hzVar r, hbVar r]
    exact hstep r
  · refine (forall_mem_affineEq_iff _ _ x).mpr ?_ c hc
    simpa only [AffineExpr.eval_ofVar] using hout.trans (hpref (Fin.last m)).symm

theorem even_nat_iff_exists_int_double (n : ℕ) :
    Even n ↔ ∃ z : ℤ, (n : ℤ) = 2 * z := by
  rw [even_iff_two_dvd]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by omega⟩, fun ⟨z, hz⟩ ↦ ⟨z.toNat, by omega⟩⟩

theorem sum_subtype_boundedPartition_eq {Δ : ℕ} {α : Type*} [AddCommMonoid α]
    (P : StubStar → Prop) [DecidablePred P] (f : StubStar → α) :
    (∑ p : BoundedPartition Δ with P p.1, f p.1) =
      ∑ s ∈ (boundedPartitionFinset Δ).filter P, f s := by
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  exact Finset.sum_subtype (boundedPartitionFinset Δ)
    (fun _ ↦ mem_boundedPartitionFinset_iff) (fun s ↦ if P s then f s else 0)

theorem sum_filter_le_total {Δ : ℕ} (x : BoundedPartition Δ → ℤ)
    (hx : ∀ p, 0 ≤ x p) (P : StubStar → Prop) [DecidablePred P] :
    0 ≤ (∑ p : BoundedPartition Δ with P p.1, x p) ∧
      (∑ p : BoundedPartition Δ with P p.1, x p) ≤ ∑ p : BoundedPartition Δ, x p :=
  ⟨Finset.sum_nonneg fun p _ ↦ hx p,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦ hx p⟩

theorem forall_mem_Icc_one_iff_fin {Δ : ℕ} (P : ℕ → Prop) :
    (∀ i ∈ Finset.Icc 1 Δ, P i) ↔ ∀ i : Fin Δ, P (i.1 + 1) := by
  refine ⟨fun h i ↦ h (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), fun h i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  simpa [Nat.sub_add_cancel hi.1] using h ⟨i - 1, by omega⟩

/-- Strict ordered color pairs `{(i, j) | 1 ≤ i < j ≤ Δ}`. -/
def strictPairs (Δ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Δ ×ˢ Finset.Icc 1 Δ).filter fun p ↦ p.1 < p.2

theorem mem_strictPairs_iff {Δ : ℕ} {p : ℕ × ℕ} :
    p ∈ strictPairs Δ ↔ 1 ≤ p.1 ∧ p.1 ≤ Δ ∧ 1 ≤ p.2 ∧ p.2 ≤ Δ ∧ p.1 < p.2 := by
  simp only [strictPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Transport a multigraph ensemble realization along an equivalence `e : A ≃ B` into the
canonical matrix multigraph `multigraphOfSymmMatrix`, preserving looplessness. -/
theorem multigraph_transfer {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (e : A ≃ B) {β : Type*} {G : Graph B β} {S : B → StubStar}
    (hG : IsMultigraphEnsembleRealization G S) :
    ∃ (M : Matrix A A ℕ) (hM : M.IsSymm),
      IsMultigraphEnsembleRealization (multigraphOfSymmMatrix M hM) (S ∘ e) ∧
      (G.Loopless → (multigraphOfSymmMatrix M hM).Loopless) := by
  classical
  rw [isMultigraphEnsembleRealization_iff] at hG
  rcases hG with ⟨_, hE, hStub⟩
  let M : Matrix A A ℕ := Matrix.of fun u w ↦ G.edgeMultiplicity (e u) (e w)
  have hM : M.IsSymm := by
    ext u w
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, G.edgeMultiplicity_symm]
  let H := multigraphOfSymmMatrix M hM
  have hmult : ∀ u w : A, H.edgeMultiplicity u w = G.edgeMultiplicity (e u) (e w) := fun u w ↦ by
    simp [H, M]
  have hdeg : ∀ u : A, H.degree u = G.degree (e u) := fun u ↦ by
    rw [degree_multigraphOfSymmMatrix M hM u,
      degree_eq_two_mul_edgeMultiplicity_add_sum hE (e u)]
    simp only [M, Matrix.of_apply]
    congr 1
    refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun z hz ↦ ⟨e.symm z, ?_, by simp⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact e.injective.ne hw
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
      exact fun h ↦ hz (by simp [← h])
  refine ⟨M, hM, isMultigraphEnsembleRealization_iff.mpr ⟨vertexSet_multigraphOfSymmMatrix M hM,
    finite_edgeSet_multigraphOfSymmMatrix M hM, fun u ↦ ?_⟩, fun hL ↦ ?_⟩
  · refine Multiset.ext.mpr fun k ↦ ?_
    rw [Function.comp_apply, ← hStub (e u),
      count_multigraphStubLabels H u k, count_multigraphStubLabels G (e u) k]
    refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun z hz ↦ ⟨e.symm z, ?_, by simp⟩) (fun w _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [← hdeg w]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simpa [hdeg] using hz
    · by_cases hwu : w = u
      · subst hwu; simp [hmult w w]
      · have hewu : e w ≠ e u := e.injective.ne hwu
        simp [hwu, hewu, hmult u w]
  · rw [loopless_multigraphOfSymmMatrix_iff]
    intro u
    have hlink0 : G.linkEdgeSet (e u) (e u) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦
      hL.not_isLoopAt f (e u)
        (Graph.isLink_self_iff.mp ((Graph.mem_linkEdgeSet_iff G (e u) (e u) f).mp hf))
    simp [M, Graph.edgeMultiplicity_def, hlink0]

theorem isMultigraphDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsMultigraphDFRealizable D F ↔
      IsMultigraphDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [isMultigraphDFRealizable_iff_exists_aligned_ensemble,
    isMultigraphDFRealizable_iff_exists_aligned_ensemble]
  constructor
  · rintro ⟨S, halign, hreal⟩
    obtain ⟨β, G, hG⟩ := isMultigraphEnsembleRealizable_iff.mp hreal
    obtain ⟨M, hM, hH, _⟩ := multigraph_transfer e hG
    exact ⟨S ∘ e, fun i ↦ halign (e i),
      isMultigraphEnsembleRealizable_iff.mpr ⟨_, multigraphOfSymmMatrix M hM, hH⟩⟩
  · rintro ⟨S, halign, hreal⟩
    obtain ⟨β₀, G₀, hG₀⟩ := isMultigraphEnsembleRealizable_iff.mp hreal
    obtain ⟨M, hM, hH, _⟩ := multigraph_transfer e.symm hG₀
    refine ⟨S ∘ e.symm, fun v ↦ ?_,
      isMultigraphEnsembleRealizable_iff.mpr ⟨_, multigraphOfSymmMatrix M hM, hH⟩⟩
    simpa [e] using halign (e.symm v)

theorem isLooplessDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsLooplessDFRealizable D F ↔
      IsLooplessDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [isLooplessDFRealizable_iff_exists_aligned_ensemble,
    isLooplessDFRealizable_iff_exists_aligned_ensemble]
  constructor
  · rintro ⟨S, halign, hreal⟩
    obtain ⟨β, G, hL, hG⟩ := isLooplessEnsembleRealizable_iff.mp hreal
    obtain ⟨M, hM, hH, hLH⟩ := multigraph_transfer e hG
    exact ⟨S ∘ e, fun i ↦ halign (e i),
      isLooplessEnsembleRealizable_iff.mpr ⟨_, multigraphOfSymmMatrix M hM, hLH hL, hH⟩⟩
  · rintro ⟨S, halign, hreal⟩
    obtain ⟨β₀, G₀, hL₀, hG₀⟩ := isLooplessEnsembleRealizable_iff.mp hreal
    obtain ⟨M, hM, hH, hLH⟩ := multigraph_transfer e.symm hG₀
    refine ⟨S ∘ e.symm, fun v ↦ ?_,
      isLooplessEnsembleRealizable_iff.mpr ⟨_, multigraphOfSymmMatrix M hM, hLH hL₀, hH⟩⟩
    simpa [e] using halign (e.symm v)

private lemma ncard_neighborSet_comap {A : Type u} {B : Type v} (φ : A ≃ B)
    (G : SimpleGraph B) (a : A) :
    ((G.comap φ).neighborSet a).ncard = (G.neighborSet (φ a)).ncard := by
  have hset : (G.comap φ).neighborSet a = φ.symm '' G.neighborSet (φ a) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hset, Set.ncard_image_of_injective _ φ.symm.injective]

private lemma simpleStubLabels_comap {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (φ : A ≃ B) (G : SimpleGraph B) (a : A) :
    simpleStubLabels (G.comap φ) a = simpleStubLabels G (φ a) := by
  classical
  have hfin : (Set.toFinite ((G.comap φ).neighborSet a)).toFinset =
      (Set.toFinite (G.neighborSet (φ a))).toFinset.map φ.symm.toEmbedding := by
    ext x
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [simpleStubLabels_def, simpleStubLabels_def, hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ ↦ by
    simpa [Function.comp_def] using ncard_neighborSet_comap φ G (φ.symm w)

theorem isSimpleDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsSimpleDFRealizable D F ↔
      IsSimpleDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [isSimpleDFRealizable_iff, isSimpleDFRealizable_iff]
  constructor
  · rintro ⟨G, hG⟩
    rw [isSimpleDFRealization_iff] at hG
    refine ⟨G.comap e, isSimpleDFRealization_iff.mpr
      ⟨fun i ↦ (ncard_neighborSet_comap e G i).trans (hG.1 (e i)), fun i ↦ ?_⟩⟩
    rw [← sum_simpleStubLabels, simpleStubLabels_comap e G i, sum_simpleStubLabels,
      Function.comp_apply, hG.2 (e i)]
  · rintro ⟨G₀, hG₀⟩
    rw [isSimpleDFRealization_iff] at hG₀
    refine ⟨G₀.comap e.symm, isSimpleDFRealization_iff.mpr
      ⟨fun v ↦ (ncard_neighborSet_comap e.symm G₀ v).trans
        (by simpa [e] using hG₀.1 (e.symm v)), fun v ↦ ?_⟩⟩
    rw [← sum_simpleStubLabels, simpleStubLabels_comap e.symm G₀ v, sum_simpleStubLabels]
    simpa [e] using hG₀.2 (e.symm v)

end Helpers

/-! ### 2. Multigraph `(D, F)` Integer Programming Feasibility (`theo:mg-realization`) -/

section MultigraphIP

/-- Variable index type for the multigraph `(D, F)` integer program (`theo:mg-realization`,
`main.tex:493`): partition variables `x_λ` (`λ : BoundedPartition Δ`) and parity variables
`p_1, ..., p_Δ`. -/
@[expose] def MultigraphIPVar (Δ : ℕ) : Type := BoundedPartition Δ ⊕ Fin Δ

instance instDecidableEqMultigraphIPVar (Δ : ℕ) : DecidableEq (MultigraphIPVar Δ) :=
  inferInstanceAs (DecidableEq (BoundedPartition Δ ⊕ Fin Δ))

instance instFintypeMultigraphIPVar (Δ : ℕ) : Fintype (MultigraphIPVar Δ) :=
  inferInstanceAs (Fintype (BoundedPartition Δ ⊕ Fin Δ))

/-- Canonical equivalence decomposing `MultigraphIPVar Δ` into partition and parity variables. -/
def multigraphIPVarEquiv (Δ : ℕ) : MultigraphIPVar Δ ≃ BoundedPartition Δ ⊕ Fin Δ :=
  Equiv.refl _

@[simp] theorem card_multigraphIPVar (Δ : ℕ) :
    Fintype.card (MultigraphIPVar Δ) = Fintype.card (BoundedPartition Δ) + Δ := by
  rw [Fintype.card_congr (multigraphIPVarEquiv Δ), Fintype.card_sum, Fintype.card_fin]

private lemma sum_multigraphIPVar {Δ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : MultigraphIPVar Δ → M) :
    (∑ v : MultigraphIPVar Δ, f v) =
      (∑ p : BoundedPartition Δ, f (Sum.inl p)) + ∑ i : Fin Δ, f (Sum.inr i) := by
  rw [← Equiv.sum_comp (multigraphIPVarEquiv Δ).symm f, Fintype.sum_sum_type]
  rfl

/-- Integer programming feasibility problem for multigraph `(D, F)` realizations with degree
bound `Δ` (`theo:mg-realization`, `main.tex:493-505`). -/
noncomputable def multigraphIP {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (MultigraphIPVar Δ) where
  constraints :=
    ((Finset.univ : Finset (BoundedPartition Δ)).toList.map fun p ↦
      (AffineExpr.ofConst (MultigraphIPVar Δ) 0).leConstraint (AffineExpr.ofVar (Sum.inl p))) ++
    eqPair (fun v ↦ match v with | Sum.inl _ => 1 | Sum.inr _ => 0) (Fintype.card V) ++
    ((Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ)).toList.flatMap fun df ↦
      eqPair (fun v ↦ match v with
        | Sum.inl p => if p.1.degree = df.1 ∧ p.1.labelSum = df.2 then 1 else 0
        | Sum.inr _ => 0) (dfPairCount D F df.1 df.2)) ++
    ((strictPairs Δ).toList.flatMap fun ij ↦
      eqPair (fun v ↦ match v with
        | Sum.inl p =>
            (if p.1.degree = ij.1 then (p.1.count ij.2 : ℤ) else 0) -
              (if p.1.degree = ij.2 then (p.1.count ij.1 : ℤ) else 0)
        | Sum.inr _ => 0) 0) ++
    ((List.finRange Δ).flatMap fun i ↦
      eqPair (fun v ↦ match v with
        | Sum.inl p => if p.1.degree = i.1 + 1 then (p.1.count (i.1 + 1) : ℤ) else 0
        | Sum.inr j => if j = i then -2 else 0) 0)

/-- Exact constraint count of `multigraphIP D F Δ`, depending solely on `Δ`. -/
theorem length_multigraphIP_constraints {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ) :
    (multigraphIP D F Δ).constraints.length =
      Fintype.card (BoundedPartition Δ) + 2 + 2 * (Δ * (Δ * Δ)) +
        2 * (strictPairs Δ).card + 2 * Δ := by
  simp only [multigraphIP, List.length_append, List.length_map, List.length_flatMap,
    Finset.length_toList, Finset.card_univ, length_eqPair, List.map_const',
    List.sum_replicate, smul_eq_mul, Finset.card_product, Nat.card_Icc,
    Nat.add_sub_cancel, List.length_finRange]
  omega

/-- The constraint count of `multigraphIP D F Δ` is independent of the vertex set and sequences
`(D, F)`. -/
theorem multigraphIP_constraints_length {V V' : Type*} [Fintype V] [Fintype V']
    (D F : V → ℕ) (D' F' : V' → ℕ) (Δ : ℕ) :
    (multigraphIP D F Δ).constraints.length = (multigraphIP D' F' Δ).constraints.length := by
  rw [length_multigraphIP_constraints, length_multigraphIP_constraints]

/-- Explicit characterization of integer assignments satisfying `multigraphIP D F Δ`. -/
theorem multigraphIP_satisfiedBy_iff {V : Type*} [Fintype V] (D F : V → ℕ) (Δ : ℕ)
    (x : MultigraphIPVar Δ → ℤ) :
    (multigraphIP D F Δ).SatisfiedBy x ↔
      (∀ p : BoundedPartition Δ, 0 ≤ x (Sum.inl p)) ∧
      (∑ p : BoundedPartition Δ, x (Sum.inl p)) = Fintype.card V ∧
      (∀ d ∈ Finset.Icc 1 Δ, ∀ f ∈ Finset.Icc 1 (Δ * Δ),
        (∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x (Sum.inl p)) =
          dfPairCount D F d f) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
        (∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (Sum.inl p)) =
          ∑ p : BoundedPartition Δ with p.1.degree = j, (p.1.count i : ℤ) * x (Sum.inl p)) ∧
      (∀ i : Fin Δ,
        (∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1,
          (p.1.count (i.1 + 1) : ℤ) * x (Sum.inl p)) = 2 * x (Sum.inr i)) := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, multigraphIP, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, List.mem_flatMap, List.mem_finRange]
  constructor
  · intro h
    refine ⟨fun p ↦ ?_, ?_, fun d hd f hf ↦ ?_, fun i hi j hj hij ↦ ?_, fun i ↦ ?_⟩
    · have hp := h _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))))
      simp only [AffineExpr.satisfiedBy_leConstraint, AffineExpr.eval_ofConst] at hp
      erw [AffineExpr.eval_ofVar] at hp
      exact hp
    · have htot := (forall_mem_eqPair_iff _ _ x).mp fun c hc ↦
        h c (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      rw [sum_multigraphIPVar] at htot
      simpa using htot
    · have hdf := (forall_mem_eqPair_iff _ _ x).mp fun c hc ↦
        h c (Or.inl (Or.inl (Or.inr ⟨(d, f), Finset.mem_product.mpr ⟨hd, hf⟩, hc⟩)))
      rw [sum_multigraphIPVar] at hdf
      simpa [Finset.sum_filter, ite_mul] using hdf
    · have hbij := (forall_mem_eqPair_iff _ _ x).mp fun c hc ↦
        h c (Or.inl (Or.inr ⟨(i, j), mem_strictPairs_iff.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
           (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hij⟩, hc⟩))
      rw [sum_multigraphIPVar] at hbij
      simp only [zero_mul, Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib,
        ite_mul] at hbij
      simp only [Finset.sum_filter]
      omega
    · have hpar := (forall_mem_eqPair_iff _ _ x).mp fun c hc ↦
        h c (Or.inr ⟨i, hc⟩)
      rw [sum_multigraphIPVar] at hpar
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpar
      simp only [Finset.sum_filter]
      omega
  · rintro ⟨hnonneg, htot, hdf, hbij, hpar⟩ c hc
    rcases hc with (((⟨p, rfl⟩ | hc) | ⟨⟨d, f⟩, hdf', hc⟩) | ⟨⟨i, j⟩, hij, hc⟩) | ⟨i, hc⟩
    · simp only [AffineExpr.satisfiedBy_leConstraint, AffineExpr.eval_ofConst]
      erw [AffineExpr.eval_ofVar]
      exact hnonneg p
    · refine (forall_mem_eqPair_iff _ _ x).mpr ?_ c hc
      rw [sum_multigraphIPVar]
      simpa using htot
    · obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf'
      refine (forall_mem_eqPair_iff _ _ x).mpr ?_ c hc
      rw [sum_multigraphIPVar]
      simpa [Finset.sum_filter, ite_mul] using hdf d hd f hf
    · obtain ⟨hi1, hi2, hj1, hj2, hij'⟩ := mem_strictPairs_iff.mp hij
      refine (forall_mem_eqPair_iff _ _ x).mpr ?_ c hc
      have h1 := hbij i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩) j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hij'
      rw [sum_multigraphIPVar]
      simp only [zero_mul, Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib,
        ite_mul]
      simp only [Finset.sum_filter] at h1
      omega
    · refine (forall_mem_eqPair_iff _ _ x).mpr ?_ c hc
      have h1 := hpar i
      rw [sum_multigraphIPVar]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Finset.sum_filter] at h1
      omega

/-- Multigraph `(D, F)` IP feasibility equivalence (`theo:mg-realization`, `main.tex:492-524`):
for `D F : Fin n → ℕ` with `1 ≤ D v ≤ Δ`, `(D, F)` is multigraph realizable if and only if
`multigraphIP D F Δ` is feasible. -/
theorem isMultigraphDFRealizable_iff_multigraphIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsMultigraphDFRealizable D F ↔ (multigraphIP D F Δ).IsFeasible := by
  classical
  rw [IPFeasibilityProblem.isFeasible_iff]
  constructor
  · intro hreal
    obtain ⟨S, halign, hens⟩ := (isMultigraphDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦ (halign v).1.le.trans (hD_le v)
    obtain ⟨hlab, _, hcond⟩ := ensembleMultigraphCondUnbounded_bounds hdeg_le
      ((isMultigraphEnsembleRealizable_iff_unbounded S).mp hens)
    have hS : ∀ v, S v ∈ boundedPartitionFinset Δ := fun v ↦
      mem_boundedPartitionFinset_iff.mpr
        ⟨(halign v).1 ▸ hD_pos v, hdeg_le v, fun x hx ↦ (hlab v x hx).2⟩
    have hx_eq := (exists_aligned_ensemble_iff_dfEquations D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr ⟨S, hS, halign, fun _ ↦ rfl⟩
    have hbox := (dfBoundedEquations_iff_forall D F Δ
      (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr hx_eq.2
    obtain ⟨heven, hcross⟩ := ensembleMultigraphCond_iff.mp hcond
    have hex_p : ∀ i : Fin Δ, ∃ z : ℤ,
        (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
          (ensembleCount S s : ℤ) * (s.count (i.1 + 1) : ℤ)) = 2 * z := fun i ↦ by
      obtain ⟨z, hz⟩ := (even_nat_iff_exists_int_double _).mp
        (heven (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      push_cast at hz
      exact ⟨z, hz⟩
    let x : MultigraphIPVar Δ → ℤ := fun v ↦ match v with
      | Sum.inl p => (ensembleCount S p.1 : ℤ)
      | Sum.inr i => Classical.choose (hex_p i)
    refine ⟨x, ?_⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff]
    refine (multigraphIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_eq.1, hbox.1,
      fun d hd f hf ↦ hbox.2 (d, f) (Finset.mem_product.mpr ⟨hd, hf⟩),
      fun i hi j hj hij ↦ ?_, fun i ↦ ?_⟩
    · have hc := hcross i hi j hj (ne_of_lt hij)
      have hcast : (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i),
          (s.count j : ℤ) * (ensembleCount S s : ℤ)) =
          ∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = j),
            (s.count i : ℤ) * (ensembleCount S s : ℤ) := by
        have h1 := congrArg (Nat.cast : ℕ → ℤ) hc
        push_cast at h1
        simpa only [mul_comm] using h1
      rw [← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
        (fun s ↦ (s.count j : ℤ) * (ensembleCount S s : ℤ)),
        ← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
        (fun s ↦ (s.count i : ℤ) * (ensembleCount S s : ℤ))] at hcast
      exact hcast
    · have hp : (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
          (s.count (i.1 + 1) : ℤ) * (ensembleCount S s : ℤ)) = 2 * Classical.choose (hex_p i) := by
        rw [Finset.sum_congr rfl fun s _ ↦ mul_comm _ _]
        exact Classical.choose_spec (hex_p i)
      rw [← sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i.1 + 1)
        (fun s ↦ (s.count (i.1 + 1) : ℤ) * (ensembleCount S s : ℤ))] at hp
      exact hp
  · rintro ⟨x, hx⟩
    rw [← IPFeasibilityProblem.satisfiedBy_iff] at hx
    obtain ⟨hnonneg, htot, hdf, hbij, hpar⟩ := (multigraphIP_satisfiedBy_iff D F Δ x).mp hx
    have hall := (dfBoundedEquations_iff_forall D F Δ (fun p ↦ x (Sum.inl p))).mp
      ⟨htot, fun df hdf' ↦ hdf df.1 (Finset.mem_product.mp hdf').1 df.2
        (Finset.mem_product.mp hdf').2⟩
    obtain ⟨S, hS, halign, hxS⟩ :=
      (exists_aligned_ensemble_iff_dfEquations D F Δ (fun p ↦ x (Sum.inl p))).mp ⟨hnonneg, hall⟩
    have hcond : EnsembleMultigraphCond Δ S := by
      rw [ensembleMultigraphCond_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
      · rw [Finset.mem_Icc] at hi
        let i' : Fin Δ := ⟨i - 1, by omega⟩
        have hi_eq : i'.1 + 1 = i := Nat.sub_add_cancel hi.1
        rw [even_nat_iff_exists_int_double]
        refine ⟨x (Sum.inr i'), ?_⟩
        have hp := hpar i'
        rw [hi_eq] at hp
        have hp' : (∑ p : BoundedPartition Δ with p.1.degree = i,
            (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ)) = 2 * x (Sum.inr i') := by
          simpa only [hxS, mul_comm] using hp
        rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
          (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ))] at hp'
        push_cast
        exact hp'
      · rcases lt_trichotomy i j with hlt | heq | hgt
        · have hb := hbij i hi j hj hlt
          have hb' : (∑ p : BoundedPartition Δ with p.1.degree = i,
              (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ)) =
              ∑ p : BoundedPartition Δ with p.1.degree = j,
                (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ) := by
            simpa only [hxS, mul_comm] using hb
          rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count j : ℤ)),
            sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ))] at hb'
          refine Int.ofNat_inj.mp ?_
          push_cast
          exact hb'
        · exact absurd heq hij
        · have hb := hbij j hj i hi hgt
          have hb' : (∑ p : BoundedPartition Δ with p.1.degree = j,
              (ensembleCount S p.1 : ℤ) * (p.1.count i : ℤ)) =
              ∑ p : BoundedPartition Δ with p.1.degree = i,
                (ensembleCount S p.1 : ℤ) * (p.1.count j : ℤ) := by
            simpa only [hxS, mul_comm] using hb
          rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count i : ℤ)),
            sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
            (fun s ↦ (ensembleCount S s : ℤ) * (s.count j : ℤ))] at hb'
          refine (Int.ofNat_inj.mp ?_).symm
          push_cast
          exact hb'
    have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
    have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
    exact (isMultigraphDFRealizable_iff_exists_aligned_ensemble D F).mpr
      ⟨S, halign, (isMultigraphEnsembleRealizable_iff_cond hdeg_le hlab_le).mpr hcond⟩

/-- Multigraph `(D, F)` IP feasibility equivalence on an arbitrary finite vertex type `V`. -/
theorem isMultigraphDFRealizable_iff_multigraphIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsMultigraphDFRealizable D F ↔ (multigraphIP D F Δ).IsFeasible := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hip : multigraphIP (D ∘ e) (F ∘ e) Δ = multigraphIP D F Δ := by
    simp only [multigraphIP, Fintype.card_fin, dfPairCount_comp_equiv]
  rw [isMultigraphDFRealizable_iff_fin D F,
    isMultigraphDFRealizable_iff_multigraphIP (D ∘ e) (F ∘ e) Δ
      (fun i ↦ hD_pos (e i)) (fun i ↦ hD_le (e i)), hip]

/-- Multigraph `(D, F)` IP feasibility equivalence specialized to `Δ = Finset.univ.sup D`. -/
theorem isMultigraphDFRealizable_iff_multigraphIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hD_pos : ∀ v, 1 ≤ D v) :
    IsMultigraphDFRealizable D F ↔ (multigraphIP D F (Finset.univ.sup D)).IsFeasible :=
  isMultigraphDFRealizable_iff_multigraphIP_of_fintype D F (Finset.univ.sup D) hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

end MultigraphIP

end Papers.arxiv_2109_12993
