module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.CombinatorialHomotopy
public import Papers.arxiv_2104_03038.SimplicialContiguity

/-!
# Combinatorial Complexity and Symmetric Combinatorial Complexity

This module formalizes Subsections 4.9 and 4.12 (through Lemma 4.18(ii)) of Amit Kumar Paul and
Debasis Sen, *Simplicial and combinatorial versions of higher symmetric topological complexity*
(`arXiv:2104.03038v1`), together with the non-symmetric Proposition 4.7 and Lemma 4.8 bridges,
under standard Lean axioms:

- **Combinatorial complexity (Subsection 4.9)**: `combPathEvalMap` ($q_{n,m}$), `fencePathEvalMap`
  ($q_m$), `tauPowerMap` ($\tau_{P^n}^r$), `combProj` ($\rho_j$), `alexandrovSubtypeHomeomorph`,
  `combinatorialComplexityStage` ($\mathsf{CC}_n^r(P)$), `combinatorialComplexityStage_succ_le`,
  `combinatorialComplexity` ($\mathsf{CC}_n(P)$), and the exponential-law characterization
  `combinatorialComplexityStage_eq_sInf_combinatoriallyHomotopic`.
- **Symmetric combinatorial complexity (Subsection 4.12)**: `permActPoset`,
  `isOrderedSimplicialComplexAction_orderComplexPower`, `iterSubdivPosetPermAct`,
  `starFenceFunPermAct`, `symmetricCCLevelStage` ($\mathsf{CC}_{n,m}^{\Sigma,r}(P)$),
  `starFenceRetract` and `symmetricCCLevelStage_antitone_m` (Lemma 4.14),
  `symmetricCCStage` ($\mathsf{CC}_n^{\Sigma,r}(P)$) and `symmetricCCStage_pos_of_nonempty`
  (Remark 4.15), `symmetricCCStage_eq_sInf_symmetricallyHomotopic` (Lemma 4.16),
  `symmetricCCStage_zero_eq_symmetricTC` (Proposition 4.17), and
  `symmetricCCStage_succ_le` (Lemma 4.18(ii)).
- **Non-symmetric poset/contiguity bridges**:
  `sameContiguityClass_orderComplexMap_of_combinatoriallyHomotopic` and
  `combinatoriallyHomotopic_faceOrderHom_of_sameContiguityClass`.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`), lines 695–830.
-/

public section

open Set Finset Topology Filter
open TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
  (orderComplex mem_orderComplex_iff orderComplexMap orderComplexMap_apply)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (faceOrderHom coe_faceOrderHom_apply)

namespace Papers.arxiv_2104_03038

open AlexandrovSpace

/-! ### 1. Alexandrov Subposet Restrictions and Exponential Helpers -/

section SubposetHelpers

/-- Restriction of a monotone map `f : R →o S` to the subposet `{v : R // ofPoset v ∈ Q}`. -/
def restrictOrderHom {R S : Type*} [Preorder R] [Preorder S]
    (Q : Set (AlexandrovSpace R)) (f : R →o S) :
    {v : R // ofPoset v ∈ Q} →o S :=
  f.comp (OrderHom.Subtype.val _)

theorem restrictOrderHom_def {R S : Type*} [Preorder R] [Preorder S]
    (Q : Set (AlexandrovSpace R)) (f : R →o S) :
    restrictOrderHom Q f = f.comp (OrderHom.Subtype.val _) := by rfl

@[simp] theorem restrictOrderHom_apply {R S : Type*} [Preorder R] [Preorder S]
    (Q : Set (AlexandrovSpace R)) (f : R →o S) (v : {v : R // ofPoset v ∈ Q}) :
    restrictOrderHom Q f v = f v.1 := by rfl

/-- Lift of a monotone map `φ : R' →o R` to subposets `{v // ofPoset v ∈ U}` and
`{w // ofPoset w ∈ Q}` whenever `U` maps into `Q`. -/
def subposetMap {R' R : Type*} [Preorder R'] [Preorder R]
    (U : Set (AlexandrovSpace R')) (Q : Set (AlexandrovSpace R)) (φ : R' →o R)
    (hφ : ∀ v : R', ofPoset v ∈ U → ofPoset (φ v) ∈ Q) :
    {v : R' // ofPoset v ∈ U} →o {w : R // ofPoset w ∈ Q} where
  toFun v := ⟨φ v.1, hφ v.1 v.2⟩
  monotone' _ _ h := φ.monotone h

theorem subposetMap_def {R' R : Type*} [Preorder R'] [Preorder R]
    (U : Set (AlexandrovSpace R')) (Q : Set (AlexandrovSpace R)) (φ : R' →o R)
    (hφ : ∀ v : R', ofPoset v ∈ U → ofPoset (φ v) ∈ Q) :
    subposetMap U Q φ hφ =
      ⟨fun v ↦ ⟨φ v.1, hφ v.1 v.2⟩, fun _ _ h ↦ φ.monotone h⟩ := by rfl

@[simp] theorem subposetMap_coe {R' R : Type*} [Preorder R'] [Preorder R]
    (U : Set (AlexandrovSpace R')) (Q : Set (AlexandrovSpace R)) (φ : R' →o R)
    (hφ : ∀ v : R', ofPoset v ∈ U → ofPoset (φ v) ∈ Q)
    (v : {v : R' // ofPoset v ∈ U}) :
    (subposetMap U Q φ hφ v : R) = φ v.1 := by rfl

/-- The induced subspace topology on any subset `Q : Set (AlexandrovSpace R)` coincides with the
Alexandrov lower-set topology on the subposet `{v : R // ofPoset v ∈ Q}`. -/
def alexandrovSubtypeHomeomorph {R : Type*} [Preorder R] (Q : Set (AlexandrovSpace R)) :
    Q ≃ₜ AlexandrovSpace {v : R // ofPoset v ∈ Q} where
  toFun x := ofPoset ⟨x.1.toPoset, x.2⟩
  invFun y := ⟨ofPoset y.toPoset.1, y.toPoset.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]; intro V hV; rw [isOpen_induced_iff]
    refine ⟨{z : AlexandrovSpace R | ∃ y ∈ V, z ≤ ofPoset y.toPoset.1}, ?_, ?_⟩
    · rw [isOpen_alexandrovSpace_iff_forall]
      exact fun _ _ ⟨y, hyV, hzy⟩ hle ↦ ⟨y, hyV, hle.trans hzy⟩
    · ext x
      refine ⟨fun ⟨y, hyV, hxy⟩ ↦ ?_, fun hxV ↦ ⟨ofPoset ⟨x.1.toPoset, x.2⟩, hxV, le_rfl⟩⟩
      exact (isOpen_alexandrovSpace_iff_forall.mp hV) y _ hyV hxy
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_iff_monotone_alexandrov.mpr fun _ _ h ↦ h)

@[simp] theorem alexandrovSubtypeHomeomorph_apply {R : Type*} [Preorder R]
    (Q : Set (AlexandrovSpace R)) (x : Q) :
    alexandrovSubtypeHomeomorph Q x = ofPoset ⟨x.1.toPoset, x.2⟩ := by rfl

@[simp] theorem alexandrovSubtypeHomeomorph_symm_apply {R : Type*} [Preorder R]
    (Q : Set (AlexandrovSpace R)) (y : AlexandrovSpace {v : R // ofPoset v ∈ Q}) :
    (alexandrovSubtypeHomeomorph Q).symm y = ⟨ofPoset y.toPoset.1, y.toPoset.2⟩ := by rfl

end SubposetHelpers

/-! ### 2. Combinatorial Complexity Definitions and Monotonicity (Section 4.2) -/

section CombinatorialComplexity

/-- Endpoint evaluation map $q_{n,m} : P^{J_{n,m}} \to P^n$ sending
$\gamma \mapsto (\gamma(m_1), \dots, \gamma(m_n))$. -/
def combPathEvalMap (P : Type*) [PartialOrder P] (n m : ℕ) :
    (StarFencePoset n m →o P) →o (Fin n → P) where
  toFun γ j := γ (starFenceEndpoint n m j)
  monotone' _ _ h j := h (starFenceEndpoint n m j)

theorem combPathEvalMap_def (P : Type*) [PartialOrder P] (n m : ℕ) :
    combPathEvalMap P n m =
      ⟨fun γ j ↦ γ (starFenceEndpoint n m j), fun _ _ h j ↦ h (starFenceEndpoint n m j)⟩ := by
  rfl

@[simp] theorem combPathEvalMap_apply (P : Type*) [PartialOrder P] (n m : ℕ)
    (γ : StarFencePoset n m →o P) (j : Fin n) :
    combPathEvalMap P n m γ j = γ (starFenceEndpoint n m j) := by rfl

/-- Tanaka's $n = 2$ endpoint evaluation map $q_m : P^{J_m} \to P \times P$ sending
$\gamma \mapsto (\gamma(0), \gamma(m))$. -/
def fencePathEvalMap (P : Type*) [PartialOrder P] (m : ℕ) :
    (FencePoset m →o P) →o P × P where
  toFun γ := (γ ⟨0⟩, γ ⟨Fin.last m⟩)
  monotone' _ _ h := ⟨h ⟨0⟩, h ⟨Fin.last m⟩⟩

theorem fencePathEvalMap_def (P : Type*) [PartialOrder P] (m : ℕ) :
    fencePathEvalMap P m =
      ⟨fun γ ↦ (γ ⟨0⟩, γ ⟨Fin.last m⟩), fun _ _ h ↦ ⟨h ⟨0⟩, h ⟨Fin.last m⟩⟩⟩ := by rfl

@[simp] theorem fencePathEvalMap_apply (P : Type*) [PartialOrder P] (m : ℕ)
    (γ : FencePoset m →o P) :
    fencePathEvalMap P m γ = (γ ⟨0⟩, γ ⟨Fin.last m⟩) := by rfl

/-- Iterated monotone approximation $\tau_{P^n}^r : \mathrm{sd}^r(P^n) \to P^n$. -/
noncomputable def tauPowerMap (P : Type*) [PartialOrder P] (n r : ℕ) :
    IterSubdivVertex (orderComplex (Fin n → P)) r →o (Fin n → P) :=
  iterPosetApproxId (Fin n → P) r

theorem tauPowerMap_def (P : Type*) [PartialOrder P] (n r : ℕ) :
    tauPowerMap P n r = iterPosetApproxId (Fin n → P) r := by rfl

theorem tauPowerMap_apply (P : Type*) [PartialOrder P] (n r : ℕ)
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    tauPowerMap P n r v = iterPosetApproxId (Fin n → P) r v := by rfl

@[simp] theorem tauPowerMap_zero (P : Type*) [PartialOrder P] (n : ℕ) :
    tauPowerMap P n 0 = OrderHom.id := by
  rw [tauPowerMap_def, iterPosetApproxId_zero]

@[simp] theorem tauPowerMap_succ (P : Type*) [PartialOrder P] (n r : ℕ) :
    tauPowerMap P n (r + 1) = (tauPowerMap P n r).comp
      (orderedMaxVertexOrderHom
        (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r)) := by
  rw [tauPowerMap_def, tauPowerMap_def, iterPosetApproxId_succ]

/-- The $j$-th combinatorial projection $\rho_j := p_j \circ \tau_{P^n}^r :
\mathrm{sd}^r(P^n) \to P$. -/
noncomputable def combProj (P : Type*) [PartialOrder P] (n r : ℕ) (j : Fin n) :
    IterSubdivVertex (orderComplex (Fin n → P)) r →o P :=
  (Pi.evalOrderHom j).comp (tauPowerMap P n r)

theorem combProj_def (P : Type*) [PartialOrder P] (n r : ℕ) (j : Fin n) :
    combProj P n r j = (Pi.evalOrderHom j).comp (tauPowerMap P n r) := by rfl

@[simp] theorem combProj_apply (P : Type*) [PartialOrder P] (n r : ℕ) (j : Fin n)
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    combProj P n r j v = tauPowerMap P n r v j := by rfl

/-- The $r$-th stage combinatorial complexity $\mathsf{CC}_n^r(P)$: the least $k \in \mathbb{N}$
such that $\mathrm{sd}^r(P^n)$ admits an open cover $\{Q_i\}_{i < k}$ and $m > 0$ with order
homomorphisms $s_i : Q_i \to P^{J_{n,m}}$ satisfying $q_{n,m} \circ s_i = \tau_{P^n}^r|_{Q_i}$.
-/
noncomputable def combinatorialComplexityStage (P : Type*) [PartialOrder P] (n r : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (k_nat m : ℕ)
    (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
    (s : ∀ i : Fin k_nat,
      {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
        (StarFencePoset n m →o P)),
    (k : ℕ∞) = k_nat ∧ 0 < m ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
    ∀ (i : Fin k_nat) (v), combPathEvalMap P n m (s i v) = tauPowerMap P n r v.1}

theorem combinatorialComplexityStage_def (P : Type*) [PartialOrder P] (n r : ℕ) :
    combinatorialComplexityStage P n r =
      sInf {k : ℕ∞ | ∃ (k_nat m : ℕ)
        (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
        (s : ∀ i : Fin k_nat,
          {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
            (StarFencePoset n m →o P)),
        (k : ℕ∞) = k_nat ∧ 0 < m ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
        ∀ (i : Fin k_nat) (v), combPathEvalMap P n m (s i v) = tauPowerMap P n r v.1} := by
  rfl

/-- Monotonicity of $\mathsf{CC}_n^r(P)$ in $r$:
$\mathsf{CC}_n^{r+1}(P) \le \mathsf{CC}_n^r(P)$. -/
theorem combinatorialComplexityStage_succ_le (P : Type*) [PartialOrder P] (n r : ℕ) :
    combinatorialComplexityStage P n (r + 1) ≤ combinatorialComplexityStage P n r := by
  rw [combinatorialComplexityStage_def, combinatorialComplexityStage_def]
  refine sInf_le_sInf ?_
  rintro k ⟨k_nat, m, Q, s, rfl, hm, hopen, hcov, hsec⟩
  let τ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) →o
      IterSubdivVertex (orderComplex (Fin n → P)) r :=
    orderedMaxVertexOrderHom
      (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r)
  let τC := orderHomToContinuousMap τ
  let U : Fin k_nat →
      Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))) :=
    fun i ↦ τC ⁻¹' Q i
  have hU_sub : ∀ (i : Fin k_nat) (v), ofPoset v ∈ U i → ofPoset (τ v) ∈ Q i := fun i v hv ↦ by
    change τC (ofPoset v) ∈ Q i at hv; rwa [orderHomToContinuousMap_apply, toPoset_ofPoset] at hv
  refine ⟨k_nat, m, U, fun i ↦ (s i).comp (subposetMap (U i) (Q i) τ (hU_sub i)), rfl, hm,
    fun i ↦ (hopen i).preimage τC.continuous, Set.eq_univ_of_forall fun x ↦ ?_, fun i v ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (τC x))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · change combPathEvalMap P n m (s i ⟨τ v.1, hU_sub i v.1 v.2⟩) = tauPowerMap P n (r + 1) v.1
    rw [hsec i ⟨τ v.1, hU_sub i v.1 v.2⟩, tauPowerMap_succ]; rfl

/-- The **$n$-th combinatorial complexity**
$\mathsf{CC}_n(P) := \min_{r \ge 0} \mathsf{CC}_n^r(P)$. -/
noncomputable def combinatorialComplexity (P : Type*) [PartialOrder P] (n : ℕ) : ℕ∞ :=
  ⨅ r : ℕ, combinatorialComplexityStage P n r

theorem combinatorialComplexity_def (P : Type*) [PartialOrder P] (n : ℕ) :
    combinatorialComplexity P n = ⨅ r : ℕ, combinatorialComplexityStage P n r := by rfl

end CombinatorialComplexity

/-! ### 3. Star Fence Retractions and Symmetric Group Actions (Section 4.3) -/

section SymmetricActions

/-- Left permutation action `permActTuple g` on `Fin n → P` bundled as an `OrderHom`. -/
def permActPoset {P : Type*} [PartialOrder P] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (Fin n → P) →o (Fin n → P) where
  toFun := permActTuple g
  monotone' _ _ h j := by rw [permActTuple_apply, permActTuple_apply]; exact h (g⁻¹ j)

theorem permActPoset_def {P : Type*} [PartialOrder P] {n : ℕ} (g : Equiv.Perm (Fin n)) :
    permActPoset (P := P) g =
      ⟨permActTuple g, fun _ _ h j ↦ by
        rw [permActTuple_apply, permActTuple_apply]; exact h (g⁻¹ j)⟩ := by rfl

@[simp] theorem permActPoset_apply {P : Type*} [PartialOrder P] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (x : Fin n → P) :
    permActPoset g x = permActTuple g x := by rfl

@[simp] theorem permActPoset_one {P : Type*} [PartialOrder P] {n : ℕ} :
    permActPoset (P := P) (n := n) 1 = OrderHom.id := by ext x j; simp

theorem permActPoset_mul {P : Type*} [PartialOrder P] {n : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) :
    permActPoset (P := P) (g₁ * g₂) = (permActPoset g₁).comp (permActPoset g₂) := by
  ext x j; simp

/-- `permActTuple` defines an ordered simplicial complex action of $\Sigma_n$ on
$\mathcal{K}(P^n)$. -/
theorem isOrderedSimplicialComplexAction_orderComplexPower (P : Type*) [PartialOrder P]
    (n : ℕ) :
    IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n)) (permActTuple (X := P) (n := n))
      (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) := by
  rcases (isOrderedSimplicialComplexAction_def _ _ _).mp
    (isOrderedSimplicialComplexAction_orderedPower (OrderedSimplicialComplex.ofOrderComplex P) n)
    with ⟨hsim, hord⟩
  rcases (isSimplicialComplexAction_def _ _ _).mp hsim with ⟨h1, hmul, himg⟩
  refine (isOrderedSimplicialComplexAction_def _ _ _).mpr
    ⟨(isSimplicialComplexAction_def _ _ _).mpr ⟨h1, hmul, fun g σ hσ ↦ ?_⟩, fun g σ hσ ↦ ?_⟩
  · rw [OrderedSimplicialComplex.ofOrderComplex_toComplex, ← orderedPower_ofOrderComplex P n]
      at hσ ⊢
    exact himg g hσ
  · rw [OrderedSimplicialComplex.ofOrderComplex_toComplex, ← orderedPower_ofOrderComplex P n]
      at hσ
    exact hord g hσ

private theorem monotone_iterSubdivAction_orderComplexPower (P : Type*) [PartialOrder P]
    (n r : ℕ) (g : Equiv.Perm (Fin n)) :
    Monotone ((iterSubdivAction
      (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).1 g) := by
  let hact := (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial
  cases r with
  | zero =>
    have h0 := congrFun (iterSubdivAction_zero_fst hact) g
    intro a b hab j
    let a' : Fin n → P := a; let b' : Fin n → P := b
    change ((iterSubdivAction hact 0).1 g a' : Fin n → P) j ≤
      ((iterSubdivAction hact 0).1 g b' : Fin n → P) j
    rw [congrFun h0 a', congrFun h0 b', permActTuple_apply, permActTuple_apply]
    exact hab (g⁻¹ j)
  | succ r =>
    classical
    intro σ₁ σ₂ h
    let F := TauCeti.SetLike.Face (iterSubdiv
      (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)).toComplex
      r).toPreAbstractSimplicialComplex
    have hcoe (σ : F) :
        Subtype.val ((iterSubdivAction hact (r + 1)).1 g σ : F) =
          σ.1.image ((iterSubdivAction hact r).1 g) := by
      have heq := congrFun (congrFun (iterSubdivAction_succ_fst hact r) g) σ
      exact (congrArg Subtype.val heq).trans (facePermAct_coe _ g σ)
    let τ₁ : F := (iterSubdivAction hact (r + 1)).1 g σ₁
    let τ₂ : F := (iterSubdivAction hact (r + 1)).1 g σ₂
    change τ₁.1 ⊆ τ₂.1; rw [hcoe σ₁, hcoe σ₂]; exact Finset.image_subset_image h

section IterSubdivPermAct
variable (P : Type*) [PartialOrder P] (n : ℕ)

/-- Induced monotone $\Sigma_n$-action on $\mathrm{sd}^r(P^n)$. -/
noncomputable def iterSubdivPosetPermAct (r : ℕ) (g : Equiv.Perm (Fin n)) :
    IterSubdivVertex (orderComplex (Fin n → P)) r →o
      IterSubdivVertex (orderComplex (Fin n → P)) r where
  toFun := (iterSubdivAction
    (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).1 g
  monotone' := monotone_iterSubdivAction_orderComplexPower P n r g

theorem iterSubdivPosetPermAct_apply (r : ℕ) (g : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    iterSubdivPosetPermAct P n r g v = (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).1 g v := by rfl

theorem iterSubdivPosetPermAct_def (r : ℕ) (g : Equiv.Perm (Fin n)) :
    iterSubdivPosetPermAct P n r g =
      ⟨(iterSubdivAction
        (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).1 g,
        fun _ _ h ↦ by
          rw [← iterSubdivPosetPermAct_apply, ← iterSubdivPosetPermAct_apply]
          exact (iterSubdivPosetPermAct P n r g).monotone h⟩ := by ext v; rfl

@[simp] theorem iterSubdivPosetPermAct_zero_apply (g : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) 0) :
    iterSubdivPosetPermAct P n 0 g v = permActTuple g v := by
  rw [iterSubdivPosetPermAct_apply, iterSubdivAction_zero_fst]

@[simp] theorem iterSubdivPosetPermAct_one (r : ℕ)
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    iterSubdivPosetPermAct P n r 1 v = v := by
  rw [iterSubdivPosetPermAct_apply]
  exact ((isSimplicialComplexAction_def _ _ _).mp (iterSubdivAction
    (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).2).1 v

theorem iterSubdivPosetPermAct_mul (r : ℕ) (g₁ g₂ : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    iterSubdivPosetPermAct P n r (g₁ * g₂) v =
      iterSubdivPosetPermAct P n r g₁ (iterSubdivPosetPermAct P n r g₂ v) := by
  rw [iterSubdivPosetPermAct_apply, iterSubdivPosetPermAct_apply, iterSubdivPosetPermAct_apply]
  exact ((isSimplicialComplexAction_def _ _ _).mp (iterSubdivAction
    (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial r).2).2.1 g₁ g₂ v

@[simp] theorem iterSubdivPosetPermAct_inv_self (r : ℕ) (g : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    iterSubdivPosetPermAct P n r g (iterSubdivPosetPermAct P n r g⁻¹ v) = v := by
  rw [← iterSubdivPosetPermAct_mul, mul_inv_cancel, iterSubdivPosetPermAct_one]

@[simp] theorem inv_iterSubdivPosetPermAct_self (r : ℕ) (g : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    iterSubdivPosetPermAct P n r g⁻¹ (iterSubdivPosetPermAct P n r g v) = v := by
  rw [← iterSubdivPosetPermAct_mul, inv_mul_cancel, iterSubdivPosetPermAct_one]

/-- Equivariance of $\tau_{P^n}^r : \mathrm{sd}^r(P^n) \to P^n$ under
`iterSubdivPosetPermAct`. -/
theorem tauPowerMap_iterSubdivPosetPermAct (r : ℕ) (g : Equiv.Perm (Fin n))
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    tauPowerMap P n r (iterSubdivPosetPermAct P n r g v) =
      permActTuple g (tauPowerMap P n r v) := by
  classical
  have heq := (isEquivariantSimplicialMap_iff _ _ _ _).mp (iterOrderedApproxId_equivariant
    (isOrderedSimplicialComplexAction_orderComplexPower P n) r) g v
  have hcoe := coe_orderComplexMap_iterPosetApproxId (Fin n → P) r
  have hpt (u : IterSubdivVertex (orderComplex (Fin n → P)) r) : tauPowerMap P n r u =
      iterOrderedApproxId (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r u := by
    rw [tauPowerMap_apply, ← orderComplexMap_apply (iterPosetApproxId (Fin n → P) r)]
    exact congrFun hcoe u
  rw [hpt _, hpt v, iterSubdivPosetPermAct_apply]; exact heq

/-- Equivariance of the projections $\rho_j$: $\rho_{g(j)}(g \cdot v) = \rho_j(v)$. -/
theorem combProj_iterSubdivPosetPermAct (r : ℕ) (g : Equiv.Perm (Fin n)) (j : Fin n)
    (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    combProj P n r (g j) (iterSubdivPosetPermAct P n r g v) = combProj P n r j v := by
  rw [combProj_apply, combProj_apply, tauPowerMap_iterSubdivPosetPermAct, permActTuple_apply_self]

/-- Single-step approximation
$\tau_{\mathrm{sd}^r(P^n)} : \mathrm{sd}^{r+1}(P^n) \to \mathrm{sd}^r(P^n)$ is
$\Sigma_n$-equivariant. -/
theorem orderedMaxVertexOrderHom_iterSubdivPosetPermAct (r : ℕ) (g : Equiv.Perm (Fin n))
    (σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1)) :
    orderedMaxVertexOrderHom
        (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r)
        (iterSubdivPosetPermAct P n (r + 1) g σ) =
      iterSubdivPosetPermAct P n r g (orderedMaxVertexOrderHom
        (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r) σ) := by
  classical
  let hact := (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial
  let K' := iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r
  have hord : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (iterSubdivAction hact r).1 K' := by
    cases r with
    | zero =>
      have hK : K' = OrderedSimplicialComplex.ofOrderComplex (Fin n → P) :=
        OrderedSimplicialComplex.ext rfl
      rw [hK, iterSubdivAction_zero_fst]
      exact isOrderedSimplicialComplexAction_orderComplexPower P n
    | succ r =>
      have hK : K' = OrderedSimplicialComplex.ofBarycentricSubdivision
          (iterSubdiv (orderComplex (Fin n → P)) r) := OrderedSimplicialComplex.ext rfl
      rw [hK, iterSubdivAction_succ_fst]
      exact isOrderedSimplicialComplexAction_barycentricSubdivision (iterSubdivAction hact r).2
  let σ' : TauCeti.SetLike.Face K'.toComplex.toPreAbstractSimplicialComplex := σ
  let σ'' : TauCeti.SetLike.Face (iterSubdiv
      (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)).toComplex
      r).toPreAbstractSimplicialComplex := σ
  have hface : facePermAct hord.toSimplicial g σ' =
      (iterSubdivAction hact (r + 1)).1 g σ := by
    refine Subtype.ext ?_
    have heqR := congrFun (congrFun (iterSubdivAction_succ_fst hact r) g) σ''
    exact (facePermAct_coe hord.toSimplicial g σ').trans
      ((congrArg Subtype.val heqR).trans (facePermAct_coe _ g σ'')).symm
  have heq := (isEquivariantSimplicialMap_iff _ _ _ _).mp (orderedApproxId_equivariant hord) g σ'
  rw [orderedApproxId_apply, orderedApproxId_apply] at heq
  have h1 : orderedMaxVertexOrderHom K' (iterSubdivPosetPermAct P n (r + 1) g σ) =
      orderedMaxVertex K' (facePermAct hord.toSimplicial g σ') :=
    (congrArg (orderedMaxVertexOrderHom K')
      ((iterSubdivPosetPermAct_apply P n (r + 1) g σ).trans hface.symm)).trans
      (orderedMaxVertexOrderHom_apply K' _)
  have h2 : iterSubdivPosetPermAct P n r g (orderedMaxVertexOrderHom K' σ) =
      (iterSubdivAction hact r).1 g (orderedMaxVertex K' σ') :=
    (iterSubdivPosetPermAct_apply P n r g (orderedMaxVertexOrderHom K' σ)).trans
      (congrArg _ (orderedMaxVertexOrderHom_apply K' σ'))
  exact h1.trans (heq.trans h2.symm)

end IterSubdivPermAct

section StarFenceFunAct
variable {P : Type*} [PartialOrder P] {n m : ℕ}

/-- Left $\Sigma_n$-action on the mapping poset `StarFencePoset n m →o P` given by
$(g \cdot \gamma)(w) = \gamma(g^{-1} \cdot w)$. -/
def starFenceFunPermAct (g : Equiv.Perm (Fin n)) :
    (StarFencePoset n m →o P) →o (StarFencePoset n m →o P) where
  toFun γ := γ.comp (starFencePermAct g⁻¹)
  monotone' _ _ h w := h (starFencePermAct g⁻¹ w)

theorem starFenceFunPermAct_def (g : Equiv.Perm (Fin n)) :
    starFenceFunPermAct (P := P) (m := m) g =
      ⟨fun γ ↦ γ.comp (starFencePermAct g⁻¹),
        fun _ _ h w ↦ h (starFencePermAct g⁻¹ w)⟩ := by rfl

@[simp] theorem starFenceFunPermAct_apply (g : Equiv.Perm (Fin n))
    (γ : StarFencePoset n m →o P) (w : StarFencePoset n m) :
    starFenceFunPermAct g γ w = γ (starFencePermAct g⁻¹ w) := by rfl

@[simp] theorem starFenceFunPermAct_one (γ : StarFencePoset n m →o P) :
    starFenceFunPermAct (1 : Equiv.Perm (Fin n)) γ = γ := by ext w; simp

theorem starFenceFunPermAct_mul (g₁ g₂ : Equiv.Perm (Fin n)) (γ : StarFencePoset n m →o P) :
    starFenceFunPermAct (g₁ * g₂) γ =
      starFenceFunPermAct g₁ (starFenceFunPermAct g₂ γ) := by
  ext w; simp [starFenceFunPermAct_apply, mul_inv_rev, starFencePermAct_mul]

end StarFenceFunAct

/-- Equivariance of $q_{n,m}$ with respect to `starFenceFunPermAct` and `permActTuple`. -/
theorem combPathEvalMap_starFenceFunPermAct (P : Type*) [PartialOrder P] (n m : ℕ)
    (g : Equiv.Perm (Fin n)) (γ : StarFencePoset n m →o P) :
    combPathEvalMap P n m (starFenceFunPermAct g γ) =
      permActTuple g (combPathEvalMap P n m γ) := by ext j; simp

section SubposetPermAct
variable {P : Type*} [PartialOrder P] {n r : ℕ}
  {Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r))}
  (hQ : IsActionInvariant (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n r g x.toPoset)) Q)

/-- Restricted $\Sigma_n$-action on a $\Sigma_n$-invariant subset
$Q \subseteq \mathrm{sd}^r(P^n)$. -/
noncomputable def subposetPermAct (g : Equiv.Perm (Fin n)) :
    {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q} →o
      {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q} where
  toFun v := ⟨iterSubdivPosetPermAct P n r g v.1, hQ g (ofPoset v.1) v.2⟩
  monotone' _ _ h := (iterSubdivPosetPermAct P n r g).monotone h

theorem subposetPermAct_def (g : Equiv.Perm (Fin n)) :
    subposetPermAct hQ g =
      ⟨fun v ↦ ⟨iterSubdivPosetPermAct P n r g v.1, hQ g (ofPoset v.1) v.2⟩,
        fun _ _ h ↦ (iterSubdivPosetPermAct P n r g).monotone h⟩ := by rfl

@[simp] theorem subposetPermAct_coe (g : Equiv.Perm (Fin n))
    (v : {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q}) :
    (subposetPermAct hQ g v).1 = iterSubdivPosetPermAct P n r g v.1 := by rfl

@[simp] theorem subposetPermAct_one
    (v : {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q}) :
    subposetPermAct hQ 1 v = v := Subtype.ext (iterSubdivPosetPermAct_one P n r v.1)

theorem subposetPermAct_mul (g₁ g₂ : Equiv.Perm (Fin n))
    (v : {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q}) :
    subposetPermAct hQ (g₁ * g₂) v = subposetPermAct hQ g₁ (subposetPermAct hQ g₂ v) :=
  Subtype.ext (iterSubdivPosetPermAct_mul P n r g₁ g₂ v.1)

end SubposetPermAct

private theorem fencePoset_mk_succ_le_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (FencePoset.mk (⟨a, ha⟩ : Fin m).succ : FencePoset m) ≤
        FencePoset.mk (⟨b, hb⟩ : Fin m).succ ↔
      a = b ∨ (Even (a + 1) ∧ (b + 1 = a + 2 ∨ a + 1 = b + 2)) := by
  rw [FencePoset.le_iff]
  constructor
  · rintro (heq | ⟨hev, hstep⟩)
    · exact Or.inl (by simpa using congrArg (fun x : FencePoset m ↦ x.val.1) heq)
    · exact Or.inr ⟨by simpa using hev, by simpa using hstep⟩
  · rintro (rfl | ⟨hev, hstep⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa using hev, by simpa using hstep⟩

/-- Monotone retraction $R : J_{n, m+1} \to J_{n, m}$ collapsing $(m+1)_j$ to $m_j$ and fixing
earlier points on each branch. -/
def starFenceRetract (n m : ℕ) : StarFencePoset n (m + 1) →o StarFencePoset n m where
  toFun w := match w.toOption with
    | none => StarFencePoset.ofOption none
    | some (k, j) => match m with
      | 0 => StarFencePoset.ofOption none
      | m' + 1 => StarFencePoset.ofOption (some (⟨min k.1 m', by omega⟩, j))
  monotone' a b hab := by
    cases m with
    | zero => rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> exact le_rfl
    | succ m' =>
      rcases a with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases b with ⟨_ | ⟨k₂, j₂⟩⟩
      · exact le_rfl
      · exact (StarFencePoset.none_le_some_iff _ j₂).mpr
          (by simp [(StarFencePoset.none_le_some_iff k₂ j₂).mp hab])
      · exact False.elim hab
      · rcases (StarFencePoset.some_le_some_iff k₁ k₂ j₁ j₂).mp hab with ⟨rfl, hle⟩
        refine (StarFencePoset.some_le_some_iff _ _ j₁ j₁).mpr ⟨rfl, ?_⟩
        rw [fencePoset_mk_succ_le_iff]
        rcases (fencePoset_mk_succ_le_iff k₁.isLt k₂.isLt).mp hle with h | ⟨⟨r, hr⟩, hstep⟩
        · exact Or.inl (by rw [h])
        · by_cases h1 : k₁.1 ≤ m' <;> by_cases h2 : k₂.1 ≤ m'
          · rw [min_eq_left h1, min_eq_left h2]; exact Or.inr ⟨⟨r, hr⟩, hstep⟩
          · rw [min_eq_left h1, min_eq_right (by omega : m' ≤ k₂.1)]; exact Or.inl (by omega)
          · rw [min_eq_right (by omega : m' ≤ k₁.1), min_eq_left h2]; exact Or.inl (by omega)
          · exfalso; omega

@[simp] theorem starFenceRetract_none (n m : ℕ) :
    starFenceRetract n m (StarFencePoset.ofOption none) =
      StarFencePoset.ofOption none := by rfl

theorem starFenceRetract_endpoint (n m : ℕ) (j : Fin n) :
    starFenceRetract n m (starFenceEndpoint n (m + 1) j) = starFenceEndpoint n m j := by
  cases m with
  | zero => rw [starFenceEndpoint_zero, starFenceEndpoint_succ]; rfl
  | succ m' =>
    rw [starFenceEndpoint_succ, starFenceEndpoint_succ]
    exact congrArg StarFencePoset.ofOption (congrArg some (Prod.ext (Fin.ext (by simp [Fin.last]))
      rfl))

theorem starFenceRetract_permAct (n m : ℕ) (g : Equiv.Perm (Fin n))
    (w : StarFencePoset n (m + 1)) :
    starFenceRetract n m (starFencePermAct g w) =
      starFencePermAct g (starFenceRetract n m w) := by
  rcases w with ⟨_ | ⟨k, j⟩⟩
  · simp
  · cases m with
    | zero => rw [starFencePermAct_some]; exact (starFencePermAct_none g).symm
    | succ m' => rw [starFencePermAct_some]; exact (starFencePermAct_some g _ j).symm

theorem starFenceRetract_apply (n m : ℕ) (w : StarFencePoset n (m + 1)) :
    starFenceRetract n m w = match w.toOption with
      | none => StarFencePoset.ofOption none
      | some (k, j) => match m with
        | 0 => StarFencePoset.ofOption none
        | m' + 1 => StarFencePoset.ofOption (some (⟨min k.1 m', by omega⟩, j)) := by rfl

theorem starFenceRetract_def (n m : ℕ) :
    starFenceRetract n m =
      ⟨fun w ↦ match w.toOption with
        | none => StarFencePoset.ofOption none
        | some (k, j) => match m with
          | 0 => StarFencePoset.ofOption none
          | m' + 1 => StarFencePoset.ofOption (some (⟨min k.1 m', by omega⟩, j)),
      fun a b h ↦ by
        dsimp only
        rw [← starFenceRetract_apply n m a, ← starFenceRetract_apply n m b]
        exact (starFenceRetract n m).monotone h⟩ := by ext w; rfl

/-- Iterated monotone retraction $J_{n, m_2} \to J_{n, m_1}$ for $m_1 \le m_2$. -/
def starFenceIterRetract {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    StarFencePoset n m₂ →o StarFencePoset n m₁ :=
  match m₂ with
  | 0 => Nat.eq_zero_of_le_zero h ▸ OrderHom.id
  | m' + 1 =>
    if heq : m₁ = m' + 1 then heq ▸ OrderHom.id
    else (starFenceIterRetract (by omega : m₁ ≤ m')).comp (starFenceRetract n m')

@[simp] theorem starFenceIterRetract_refl {n m : ℕ} (h : m ≤ m) :
    starFenceIterRetract (n := n) h = OrderHom.id := by
  cases m <;> simp [starFenceIterRetract]

theorem starFenceIterRetract_endpoint {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (j : Fin n) :
    starFenceIterRetract h (starFenceEndpoint n m₂ j) = starFenceEndpoint n m₁ j := by
  induction m₂ with
  | zero => obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h; rfl
  | succ m' ih =>
    dsimp [starFenceIterRetract]; split_ifs with heq
    · subst heq; rfl
    · change starFenceIterRetract (by omega : m₁ ≤ m')
        (starFenceRetract n m' (starFenceEndpoint n (m' + 1) j)) = starFenceEndpoint n m₁ j
      rw [starFenceRetract_endpoint, ih (by omega)]

theorem starFenceIterRetract_permAct {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (g : Equiv.Perm (Fin n)) (w : StarFencePoset n m₂) :
    starFenceIterRetract h (starFencePermAct g w) =
      starFencePermAct g (starFenceIterRetract h w) := by
  induction m₂ with
  | zero => obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h; rfl
  | succ m' ih =>
    dsimp [starFenceIterRetract]; split_ifs with heq
    · subst heq; rfl
    · change starFenceIterRetract (by omega : m₁ ≤ m')
        (starFenceRetract n m' (starFencePermAct g w)) = starFencePermAct g
          (starFenceIterRetract (by omega : m₁ ≤ m') (starFenceRetract n m' w))
      rw [starFenceRetract_permAct, ih (by omega)]

end SymmetricActions

/-! ### 4. Symmetric Combinatorial Complexity, Lemmas 4.14–4.18(ii), and Prop. 4.17 -/

section SymmetricCC

/-- Level-$(r, m)$ symmetric combinatorial complexity $\mathsf{CC}_{n,m}^{\Sigma, r}(P)$:
minimal $k$ admitting a $\Sigma_n$-invariant open cover $\{Q_i\}_{i < k}$ of $\mathrm{sd}^r(P^n)$
and $\Sigma_n$-equivariant monotone sections $s_i : Q_i \to P^{J_{n,m}}$ of $q_{n,m}$ over
$\tau_{P^n}^r$. -/
noncomputable def symmetricCCLevelStage (P : Type*) [PartialOrder P] (n r m : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (k_nat : ℕ)
    (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
    (s : ∀ i : Fin k_nat,
      {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
        (StarFencePoset n m →o P))
    (hinv : ∀ i, IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n r g x.toPoset)) (Q i)),
    (k : ℕ∞) = k_nat ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
    (∀ (i : Fin k_nat) (v), combPathEvalMap P n m (s i v) = tauPowerMap P n r v.1) ∧
    (∀ (i : Fin k_nat) (g : Equiv.Perm (Fin n)) (v),
      s i (subposetPermAct (hinv i) g v) = starFenceFunPermAct g (s i v))}

theorem symmetricCCLevelStage_def (P : Type*) [PartialOrder P] (n r m : ℕ) :
    symmetricCCLevelStage P n r m =
      sInf {k : ℕ∞ | ∃ (k_nat : ℕ)
        (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
        (s : ∀ i : Fin k_nat,
          {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
            (StarFencePoset n m →o P))
        (hinv : ∀ i, IsActionInvariant
          (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n r g x.toPoset)) (Q i)),
        (k : ℕ∞) = k_nat ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
        (∀ (i : Fin k_nat) (v), combPathEvalMap P n m (s i v) = tauPowerMap P n r v.1) ∧
        (∀ (i : Fin k_nat) (g : Equiv.Perm (Fin n)) (v),
          s i (subposetPermAct (hinv i) g v) = starFenceFunPermAct g (s i v))} := by rfl

/-- **Lemma 4.14**: $\mathsf{CC}_{n, m+1}^{\Sigma, r}(P) \le
\mathsf{CC}_{n, m}^{\Sigma, r}(P)$ for all $m, r, n \ge 0$. -/
theorem symmetricCCLevelStage_antitone_m (P : Type*) [PartialOrder P] (n r m : ℕ) :
    symmetricCCLevelStage P n r (m + 1) ≤ symmetricCCLevelStage P n r m := by
  rw [symmetricCCLevelStage_def, symmetricCCLevelStage_def]
  refine sInf_le_sInf ?_
  rintro k ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, hsec, heq⟩
  let s' : ∀ i : Fin k_nat,
      {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
        (StarFencePoset n (m + 1) →o P) := fun i ↦
    ⟨fun v ↦ (s i v).comp (starFenceRetract n m), fun _ _ h w ↦ (s i).monotone h _⟩
  refine ⟨k_nat, Q, s', hinv, rfl, hopen, hcov, fun i v ↦ ?_, fun i g v ↦ ?_⟩
  · ext j
    change s i v (starFenceRetract n m (starFenceEndpoint n (m + 1) j)) = tauPowerMap P n r v.1 j
    rw [starFenceRetract_endpoint]; exact congrFun (hsec i v) j
  · ext w
    change s i (subposetPermAct (hinv i) g v) (starFenceRetract n m w) =
      s i v (starFenceRetract n m (starFencePermAct g⁻¹ w))
    rw [heq i g v, starFenceFunPermAct_apply, starFenceRetract_permAct]

/-- Monotonicity of $\mathsf{CC}_{n,m}^{\Sigma,r}(P)$ for arbitrary $m_1 \le m_2$. -/
theorem symmetricCCLevelStage_antitone (P : Type*) [PartialOrder P] (n r : ℕ) :
    Antitone (symmetricCCLevelStage P n r) :=
  antitone_nat_of_succ_le (symmetricCCLevelStage_antitone_m P n r)

/-- **Remark 4.15**: the $r$-th stage symmetric combinatorial complexity
$\mathsf{CC}_n^{\Sigma, r}(P) := \inf_{m \ge 0} \mathsf{CC}_{n,m}^{\Sigma, r}(P)$. -/
noncomputable def symmetricCCStage (P : Type*) [PartialOrder P] (n r : ℕ) : ℕ∞ :=
  ⨅ m : ℕ, symmetricCCLevelStage P n r m

theorem symmetricCCStage_def (P : Type*) [PartialOrder P] (n r : ℕ) :
    symmetricCCStage P n r = ⨅ m : ℕ, symmetricCCLevelStage P n r m := by rfl

private theorem nonempty_iterSubdivVertex_orderComplex {P : Type*} [PartialOrder P]
    [Nonempty P] (n r : ℕ) :
    Nonempty (IterSubdivVertex (orderComplex (Fin n → P)) r) := by
  induction r with
  | zero => exact ⟨fun _ ↦ Classical.arbitrary P⟩
  | succ r ih =>
    obtain ⟨v⟩ := ih; exact ⟨⟨{v}, (iterSubdiv (orderComplex (Fin n → P)) r).singleton_mem v⟩⟩

/-- **Remark 4.15**: when $P$ is nonempty, $\mathsf{CC}_n^{\Sigma, r}(P) \ge 1$. -/
theorem symmetricCCStage_pos_of_nonempty {P : Type*} [PartialOrder P] [Nonempty P]
    (n r : ℕ) : 1 ≤ symmetricCCStage P n r := by
  have : Nonempty (IterSubdivVertex (orderComplex (Fin n → P)) r) :=
    nonempty_iterSubdivVertex_orderComplex n r
  refine le_iInf fun m ↦ le_sInf ?_
  rintro k ⟨k_nat, Q, _, _, rfl, _, hcov, _, _⟩
  by_contra hlt
  obtain rfl : k_nat = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt))
  exact absurd (hcov ▸ Set.mem_univ _ : ofPoset (Classical.arbitrary _) ∈ ⋃ i : Fin 0, Q i)
    (by simp)

/-- **Lemma 4.16**: $\mathsf{CC}_n^{\Sigma, r}(P)$ equals the
minimum $k$ admitting a $\Sigma_n$-invariant open cover $\{Q_i\}_{i < k}$ of $\mathrm{sd}^r(P^n)$
on each piece of which $\rho_1, \dots, \rho_n|_{Q_i}$ are symmetrically combinatorially
homotopic. -/
theorem symmetricCCStage_eq_sInf_symmetricallyHomotopic
    (P : Type*) [PartialOrder P] (n r : ℕ) :
    symmetricCCStage P n r =
      sInf {k : ℕ∞ | ∃ (k_nat : ℕ)
        (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
        (hinv : ∀ i, IsActionInvariant
          (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n r g x.toPoset)) (Q i)),
        (k : ℕ∞) = k_nat ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
        ∀ i, SymmetricallyCombinatoriallyHomotopic (fun g v ↦ subposetPermAct (hinv i) g v)
          (fun j ↦ restrictOrderHom (Q i) (combProj P n r j))} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro k ⟨k_nat, Q, hinv, rfl, hopen, hcov, hsym⟩
    choose m_i H_i hH1_i hHeq_i using fun i ↦
      ((symmetricallyCombinatoriallyHomotopic_def _ _).mp (hsym i)).2
    let M : ℕ := Finset.univ.sup m_i
    have hM_le : ∀ i : Fin k_nat, m_i i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
    let s : ∀ i : Fin k_nat,
        {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
          (StarFencePoset n M →o P) := fun i ↦ OrderHom.curry
      ((H_i i).comp (OrderHom.prodMap OrderHom.id (starFenceIterRetract (hM_le i))))
    refine iInf_le_of_le M (sInf_le ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, fun i v ↦ ?_,
      fun i g v ↦ ?_⟩)
    · ext j
      change H_i i (v, starFenceIterRetract (hM_le i) (starFenceEndpoint n M j)) =
        tauPowerMap P n r v.1 j
      rw [starFenceIterRetract_endpoint, hH1_i i v j, restrictOrderHom_apply, combProj_apply]
    · ext w
      change H_i i (subposetPermAct (hinv i) g v, starFenceIterRetract (hM_le i) w) =
        H_i i (v, starFenceIterRetract (hM_le i) (starFencePermAct g⁻¹ w))
      rw [show starFenceIterRetract (hM_le i) w = starFencePermAct g
          (starFenceIterRetract (hM_le i) (starFencePermAct g⁻¹ w)) by
        rw [← starFenceIterRetract_permAct, ← starFencePermAct_mul, mul_inv_cancel,
          starFencePermAct_one], hHeq_i i g v]
  · refine le_iInf fun m ↦ le_sInf ?_
    rintro k ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, hsec, heq⟩
    refine sInf_le ⟨k_nat, Q, hinv, rfl, hopen, hcov, fun i ↦
      (symmetricallyCombinatoriallyHomotopic_def _ _).mpr ⟨fun g j v ↦ ?_, m,
        OrderHom.curry.symm (s i), fun v j ↦ ?_, fun g v w ↦ ?_⟩⟩
    · rw [restrictOrderHom_apply, restrictOrderHom_apply, subposetPermAct_coe,
        combProj_iterSubdivPosetPermAct]
    · change s i v (starFenceEndpoint n m j) = combProj P n r j v.1
      rw [← combPathEvalMap_apply, hsec i v, combProj_apply]
    · change s i (subposetPermAct (hinv i) g v) (starFencePermAct g w) = s i v w
      rw [heq i g v, starFenceFunPermAct_apply, ← starFencePermAct_mul, inv_mul_cancel,
        starFencePermAct_one]

/-- Non-symmetric exponential-law characterization of $\mathsf{CC}_n^r(P)$: minimal open cover
of $\mathrm{sd}^r(P^n)$ on which the projections $\rho_1, \dots, \rho_n$ are combinatorially
homotopic. -/
theorem combinatorialComplexityStage_eq_sInf_combinatoriallyHomotopic
    (P : Type*) [PartialOrder P] (n r : ℕ) :
    combinatorialComplexityStage P n r =
      sInf {k : ℕ∞ | ∃ (k_nat : ℕ)
        (Q : Fin k_nat →
          Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r))),
        (k : ℕ∞) = k_nat ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
        ∀ i, CombinatoriallyHomotopic
          (fun j ↦ restrictOrderHom (Q i) (combProj P n r j))} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro k ⟨k_nat, Q, rfl, hopen, hcov, hcomb⟩
    choose m_i H_i hH1_i using fun i ↦ (combinatoriallyHomotopic_def _).mp (hcomb i)
    let M : ℕ := max 1 (Finset.univ.sup m_i)
    have hM_le : ∀ i : Fin k_nat, m_i i ≤ M := fun i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)
    let s : ∀ i : Fin k_nat,
        {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} →o
          (StarFencePoset n M →o P) := fun i ↦ OrderHom.curry
      ((H_i i).comp (OrderHom.prodMap OrderHom.id (starFenceIterRetract (hM_le i))))
    refine sInf_le ⟨k_nat, M, Q, s, rfl, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
      hopen, hcov, fun i v ↦ ?_⟩
    ext j
    change H_i i (v, starFenceIterRetract (hM_le i) (starFenceEndpoint n M j)) =
      tauPowerMap P n r v.1 j
    rw [starFenceIterRetract_endpoint, hH1_i i v j, restrictOrderHom_apply, combProj_apply]
  · refine le_sInf ?_
    rintro k ⟨k_nat, m, Q, s, rfl, _, hopen, hcov, hsec⟩
    refine sInf_le ⟨k_nat, Q, rfl, hopen, hcov, fun i ↦
      (combinatoriallyHomotopic_def _).mpr ⟨m, OrderHom.curry.symm (s i), fun v j ↦ ?_⟩⟩
    change s i v (starFenceEndpoint n m j) = combProj P n r j v.1
    rw [← combPathEvalMap_apply, hsec i v, combProj_apply]

private theorem symmetricallyHomotopic_congr_homeomorph
    {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    {n : ℕ} (h : X₁ ≃ₜ X₂) (act₁ : Equiv.Perm (Fin n) → X₁ → X₁)
    (act₂ : Equiv.Perm (Fin n) → X₂ → X₂) (hact : ∀ g x, h (act₁ g x) = act₂ g (h x))
    (f₁ : Fin n → C(X₁, Y)) (f₂ : Fin n → C(X₂, Y)) (hf : ∀ j x, f₂ j (h x) = f₁ j x) :
    SymmetricallyHomotopic act₁ f₁ ↔ SymmetricallyHomotopic act₂ f₂ := by
  have hsym (g : Equiv.Perm (Fin n)) (y : X₂) : h.symm (act₂ g y) = act₁ g (h.symm y) :=
    h.injective (by rw [h.apply_symm_apply, hact, h.apply_symm_apply])
  rw [symmetricallyHomotopic_def, symmetricallyHomotopic_def]
  constructor
  · rintro ⟨hf₁, H, hH1, hHeq⟩
    let hSymm : C(X₂, X₁) := ⟨h.symm, h.symm.continuous⟩
    refine ⟨fun g j y ↦ ?_, H.comp (hSymm.prodMap (ContinuousMap.id _)),
      fun y j ↦ (hH1 (h.symm y) j).trans
        ((hf j (h.symm y)).symm.trans (congrArg (f₂ j) (h.apply_symm_apply y))),
      fun g y w ↦ by simpa [hSymm, hsym] using hHeq g (h.symm y) w⟩
    have h1 : act₂ g y = h (act₁ g (h.symm y)) := by rw [hact, h.apply_symm_apply]
    rw [h1, hf, hf₁, ← hf j (h.symm y), h.apply_symm_apply]
  · rintro ⟨hf₂, H, hH1, hHeq⟩
    let hCont : C(X₁, X₂) := ⟨h, h.continuous⟩
    refine ⟨fun g j x ↦ ?_, H.comp (hCont.prodMap (ContinuousMap.id _)),
      fun x j ↦ (hH1 (h x) j).trans (hf j x),
      fun g x w ↦ by simpa [hCont, hact] using hHeq g (h x) w⟩
    rw [← hf (g j) (act₁ g x), hact, hf₂, hf j x]

/-- **Proposition 4.17**: for any finite poset $P$ and $n > 0$,
$\mathsf{CC}_n^{\Sigma, 0}(P) = \mathsf{TC}_n^\Sigma(P)$. -/
theorem symmetricCCStage_zero_eq_symmetricTC {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} (hn : 0 < n) :
    symmetricCCStage P n 0 = symmetricTC (AlexandrovSpace P) n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [symmetricCCStage_eq_sInf_symmetricallyHomotopic,
    symmetricTC_eq_sInf_symmetricallyHomotopic]
  let e := piAlexandrovHomeomorph (Fin n) P
  let act₀ : Equiv.Perm (Fin n) → AlexandrovSpace (Fin n → P) → AlexandrovSpace (Fin n → P) :=
    fun g x ↦ ofPoset (iterSubdivPosetPermAct P n 0 g x.toPoset)
  have he_act (g : Equiv.Perm (Fin n)) (x : Fin n → AlexandrovSpace P) :
      e (permActTuple g x) = act₀ g (e x) := AlexandrovSpace.ext (funext fun j ↦ by
    simp only [e, act₀, piAlexandrovHomeomorph_apply, toPoset_ofPoset, permActTuple_apply]
    have h0 := congrFun (iterSubdivPosetPermAct_zero_apply P n g (fun i ↦ (x i).toPoset)) j
    rw [permActTuple_apply] at h0; exact h0.symm)
  have he_act_symm (g : Equiv.Perm (Fin n)) (z : AlexandrovSpace (Fin n → P)) :
      e.symm (act₀ g z) = permActTuple g (e.symm z) :=
    e.injective (by rw [e.apply_symm_apply, he_act, e.apply_symm_apply])
  have hbridge :
      ∀ (Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) 0)))
        (hQ : IsActionInvariant
          (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n 0 g x.toPoset)) Q)
        (hU : IsActionInvariant permActTuple (e ⁻¹' Q)),
        SymmetricallyCombinatoriallyHomotopic (fun g v ↦ subposetPermAct hQ g v)
          (fun j ↦ restrictOrderHom Q (combProj P n 0 j)) ↔
        SymmetricallyHomotopic (subsetPermAct hU) (subsetProj (e ⁻¹' Q)) := by
    intro Q hQ hU
    let S := {v : IterSubdivVertex (orderComplex (Fin n → P)) 0 // ofPoset v ∈ Q}
    let _ : Finite S := Subtype.finite (α := Fin n → P)
    let eU : ↥(e ⁻¹' Q) ≃ₜ ↥Q :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun z ↦ ⟨e.symm z.1, by
          let z' : AlexandrovSpace (Fin n → P) := z.1
          change e (e.symm z') ∈ Q; rw [e.apply_symm_apply]; exact z.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ by
          let z' : AlexandrovSpace (Fin n → P) := z.1
          change e (e.symm z') ∈ Q; rw [e.apply_symm_apply]; exact z.2 }
    let eQ : ↥(e ⁻¹' Q) ≃ₜ AlexandrovSpace S := eU.trans (alexandrovSubtypeHomeomorph Q)
    have heQ_val (y : ↥(e ⁻¹' Q)) : (eQ y).toPoset.1 = (fun i ↦ (y.1 i).toPoset) :=
      (congrArg (fun z : AlexandrovSpace S ↦ z.toPoset.1)
        (alexandrovSubtypeHomeomorph_apply Q ⟨e y.1, y.2⟩)).trans
        (congrArg toPoset (piAlexandrovHomeomorph_apply y.1))
    have heQ_act (g : Equiv.Perm (Fin n)) (x : ↥(e ⁻¹' Q)) :
        eQ (subsetPermAct hU g x) = ofPoset (subposetPermAct hQ g (eQ x).toPoset) := by
      refine AlexandrovSpace.ext (Subtype.ext (funext fun j ↦ ?_))
      rw [heQ_val, toPoset_ofPoset, subposetPermAct_coe, iterSubdivPosetPermAct_zero_apply,
        subsetPermAct_coe, heQ_val x]
      dsimp only; rw [permActTuple_apply, permActTuple_apply]
    have heQ_proj (j : Fin n) (x : ↥(e ⁻¹' Q)) :
        orderHomToContinuousMap (restrictOrderHom Q (combProj P n 0 j)) (eQ x) =
          subsetProj (e ⁻¹' Q) j x := by
      apply AlexandrovSpace.ext
      rw [orderHomToContinuousMap_apply, toPoset_ofPoset, restrictOrderHom_apply, combProj_apply,
        tauPowerMap_zero, subsetProj_apply]
      exact congrFun (heQ_val x) j
    rw [← symmetricallyHomotopic_iff_symmetricallyCombinatoriallyHomotopic
      (subposetPermAct hQ) (subposetPermAct_one hQ) (subposetPermAct_mul hQ)]
    exact (symmetricallyHomotopic_congr_homeomorph eQ (subsetPermAct hU)
      (fun g y ↦ ofPoset (subposetPermAct hQ g y.toPoset)) heQ_act (subsetProj (e ⁻¹' Q))
      (fun j ↦ orderHomToContinuousMap (restrictOrderHom Q (combProj P n 0 j)))
      heQ_proj).symm
  apply le_antisymm <;> refine sInf_le_sInf ?_
  · rintro k ⟨k_nat, U, hUinv, rfl, hUopen, hUcov, hUsym⟩
    let Q : Fin k_nat →
        Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) 0)) :=
      fun i ↦ e.symm ⁻¹' U i
    have hQinv : ∀ i, IsActionInvariant
        (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n 0 g x.toPoset)) (Q i) := fun i g z hz ↦ by
      let z' : AlexandrovSpace (Fin n → P) := z
      change e.symm (act₀ g z') ∈ U i; rw [he_act_symm]; exact hUinv i g (e.symm z') hz
    refine ⟨k_nat, Q, hQinv, rfl, fun i ↦ (hUopen i).preimage e.symm.continuous,
      Set.eq_univ_of_forall fun z ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hUcov ▸ Set.mem_univ (e.symm z))
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · have hUeq : e ⁻¹' Q i = U i := by
        ext x; change e.symm (e x) ∈ U i ↔ x ∈ U i; rw [e.symm_apply_apply]
      have hUinv' : IsActionInvariant permActTuple (e ⁻¹' Q i) := fun g x hx ↦ by
        rw [hUeq] at hx ⊢; exact hUinv i g x hx
      exact (hbridge (Q i) (hQinv i) hUinv').mpr
        ((symmetricallyHomotopic_congr_homeomorph (Homeomorph.setCongr hUeq)
          (subsetPermAct hUinv') (subsetPermAct (hUinv i)) (fun _ _ ↦ Subtype.ext (by simp))
          (subsetProj (e ⁻¹' Q i)) (subsetProj (U i)) (fun _ _ ↦ by simp)).mpr (hUsym i))
  · rintro k ⟨k_nat, Q, hQinv, rfl, hQopen, hQcov, hQsym⟩
    let U : Fin k_nat → Set (Fin n → AlexandrovSpace P) := fun i ↦ e ⁻¹' Q i
    have hUinv : ∀ i, IsActionInvariant permActTuple (U i) := fun i g x hx ↦ by
      change e (permActTuple g x) ∈ Q i; rw [he_act]; exact hQinv i g (e x) hx
    refine ⟨k_nat, U, hUinv, rfl, fun i ↦ (hQopen i).preimage e.continuous,
      Set.eq_univ_of_forall fun x ↦ ?_, fun i ↦ (hbridge (Q i) (hQinv i) (hUinv i)).mp (hQsym i)⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hQcov ▸ Set.mem_univ (e x))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Stage monotonicity of $\mathsf{CC}_{n, m}^{\Sigma, r}(P)$ in $r$:
$\mathsf{CC}_{n, m}^{\Sigma, r+1}(P) \le \mathsf{CC}_{n, m}^{\Sigma, r}(P)$. -/
theorem symmetricCCLevelStage_succ_le (P : Type*) [PartialOrder P] (n r m : ℕ) :
    symmetricCCLevelStage P n (r + 1) m ≤ symmetricCCLevelStage P n r m := by
  rw [symmetricCCLevelStage_def, symmetricCCLevelStage_def]
  refine sInf_le_sInf ?_
  rintro k ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, hsec, heq⟩
  let τ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) →o
      IterSubdivVertex (orderComplex (Fin n → P)) r :=
    orderedMaxVertexOrderHom
      (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex (Fin n → P)) r)
  let τC := orderHomToContinuousMap τ
  let U : Fin k_nat →
      Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))) :=
    fun i ↦ τC ⁻¹' Q i
  have hU_sub : ∀ (i : Fin k_nat) (v), ofPoset v ∈ U i → ofPoset (τ v) ∈ Q i := fun i v hv ↦ by
    change τC (ofPoset v) ∈ Q i at hv; rwa [orderHomToContinuousMap_apply, toPoset_ofPoset] at hv
  have hUinv : ∀ i, IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n (r + 1) g x.toPoset)) (U i) := by
    intro i g x hx
    have heqτ : τ (iterSubdivPosetPermAct P n (r + 1) g x.toPoset) =
        iterSubdivPosetPermAct P n r g (τ x.toPoset) :=
      orderedMaxVertexOrderHom_iterSubdivPosetPermAct P n r g x.toPoset
    change τC (ofPoset (iterSubdivPosetPermAct P n (r + 1) g x.toPoset)) ∈ Q i
    rw [orderHomToContinuousMap_apply, toPoset_ofPoset, heqτ]
    rw [Set.mem_preimage, orderHomToContinuousMap_apply] at hx
    exact hinv i g (ofPoset (τ x.toPoset)) hx
  refine ⟨k_nat, U, fun i ↦ (s i).comp (subposetMap (U i) (Q i) τ (hU_sub i)), hUinv, rfl,
    fun i ↦ (hopen i).preimage τC.continuous, Set.eq_univ_of_forall fun x ↦ ?_,
    fun i v ↦ ?_, fun i g v ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (τC x))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · change combPathEvalMap P n m (s i ⟨τ v.1, hU_sub i v.1 v.2⟩) = tauPowerMap P n (r + 1) v.1
    rw [hsec i ⟨τ v.1, hU_sub i v.1 v.2⟩, tauPowerMap_succ]; rfl
  · exact (congrArg (s i) (Subtype.ext
      (orderedMaxVertexOrderHom_iterSubdivPosetPermAct P n r g v.1))).trans (heq i g _)

/-- **Lemma 4.18(ii)**: $\mathsf{CC}_n^{\Sigma, r+1}(P) \le \mathsf{CC}_n^{\Sigma, r}(P)$. -/
theorem symmetricCCStage_succ_le (P : Type*) [PartialOrder P] (n r : ℕ) :
    symmetricCCStage P n (r + 1) ≤ symmetricCCStage P n r :=
  iInf_mono fun m ↦ symmetricCCLevelStage_succ_le P n r m

end SymmetricCC

/-! ### 5. Non-Symmetric Poset/Contiguity Bridges and Naturality Helpers -/

section NonSymmetricBridges

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

private theorem sameContiguityClass_orderComplexMap_of_le
    {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [DecidableEq Q]
    (a b : P →o Q) (hle : ∀ x : P, a x ≤ b x) :
    SameContiguityClass (orderComplexMap a) (orderComplexMap b) := by
  let _ : Fintype P := Fintype.ofFinite P; classical
  let A (u : P →o Q) : Finset P := Finset.univ.filter (fun x : P ↦ u x ≠ b x)
  suffices hrec : ∀ (k : ℕ) (a : P →o Q), (∀ x, a x ≤ b x) → (A a).card ≤ k →
      SameContiguityClass (orderComplexMap a) (orderComplexMap b) from
    hrec (A a).card a hle le_rfl
  intro k; induction k with
  | zero =>
    intro a _ hcard
    have heq : a = b := OrderHom.ext _ _ (funext fun x ↦ by_contra fun hne ↦ by
      have : 0 < (A a).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, hne⟩⟩
      omega)
    subst heq; exact .refl _
  | succ k ih =>
    intro a hle hcard
    by_cases hne : ∃ x : P, a x ≠ b x
    · obtain ⟨m₀, hm₀⟩ := (A a).finite_toSet.exists_maximal
        (let ⟨x, hx⟩ := hne; ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
      let afun (x : P) : Q := if x = m₀ then b m₀ else a x
      have hale : ∀ x, a x ≤ afun x := fun x ↦ by
        dsimp only [afun]; split_ifs with h1 <;> [exact h1 ▸ hle m₀; exact le_rfl]
      have halt : ∀ x₁ x₂, x₁ < x₂ → afun x₁ ≤ a x₂ := fun x₁ x₂ hlt ↦ by
        dsimp only [afun]; split_ifs with h1
        · subst h1
          have hx₂ : a x₂ = b x₂ := by_contra fun hne₂ ↦
            absurd (hm₀.2 (Finset.mem_filter.mpr ⟨mem_univ _, hne₂⟩) hlt.le) (not_le_of_gt hlt)
          exact hx₂ ▸ b.monotone hlt.le
        · exact a.monotone hlt.le
      let a' : P →o Q := ⟨afun, fun x₁ x₂ hx ↦
        (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (halt x₁ x₂ h).trans (hale x₂)⟩
      have ha'b : ∀ x, a' x ≤ b x := fun x ↦ by
        change afun x ≤ b x; dsimp only [afun]
        split_ifs with h1 <;> [exact h1 ▸ le_rfl; exact hle x]
      have hsub : A a' ⊆ A a := fun x hx ↦ Finset.mem_filter.mpr ⟨mem_univ _, fun heq ↦
        (Finset.mem_filter.mp hx).2 (by
          change afun x = b x; dsimp only [afun]
          split_ifs with h1 <;> [exact h1 ▸ rfl; exact heq])⟩
      have hm₀_not : m₀ ∉ A a' := fun h ↦
        (Finset.mem_filter.mp h).2 (by change afun m₀ = b m₀; simp [afun])
      have hcard_lt : (A a').card < (A a).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hm₀_not (heq ▸ hm₀.1)⟩)
      have hcontig : AreContiguous (orderComplexMap a) (orderComplexMap a') := by
        intro σ hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
          at hσ ⊢
        refine ⟨Finset.Nonempty.inl (image_nonempty.mpr hσ.1), fun q₁ hq₁ q₂ hq₂ _ ↦ ?_⟩
        have extract : ∀ q ∈ ((σ.image (orderComplexMap a) ∪
            σ.image (orderComplexMap a') : Finset Q) : Set Q),
            ∃ x ∈ σ, q = a x ∨ q = a' x := fun q hq ↦ by
          rcases Finset.mem_union.mp (mem_coe.mp hq) with hq | hq <;>
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq <;>
            [exact ⟨x, hx, Or.inl (by rw [orderComplexMap_apply])⟩;
             exact ⟨x, hx, Or.inr (by rw [orderComplexMap_apply])⟩]
        obtain ⟨x₁, hx₁, hq₁⟩ := extract q₁ hq₁; obtain ⟨x₂, hx₂, hq₂⟩ := extract q₂ hq₂
        have cmp (y₁ y₂ : P) (hy : y₁ ≤ y₂) {u₁ u₂ : Q} (hu₁ : u₁ = a y₁ ∨ u₁ = a' y₁)
            (hu₂ : u₂ = a y₂ ∨ u₂ = a' y₂) : u₁ ≤ u₂ ∨ u₂ ≤ u₁ := by
          rcases eq_or_lt_of_le hy with rfl | hlt
          · rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
              first | exact Or.inl le_rfl | exact Or.inl (hale y₁) | exact Or.inr (hale y₁)
          · refine Or.inl ?_
            rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
              exact le_trans (by first | exact hale y₁ | exact le_rfl)
                (le_trans (halt y₁ y₂ hlt) (by first | exact hale y₂ | exact le_rfl))
        rcases hσ.2.total (mem_coe.mpr hx₁) (mem_coe.mpr hx₂) with hx | hx
        · exact cmp x₁ x₂ hx hq₁ hq₂
        · exact (cmp x₂ x₁ hx hq₂ hq₁).symm
      exact (SameContiguityClass.of_areContiguous hcontig).trans
        (ih a' ha'b (Nat.le_of_lt_succ (hcard_lt.trans_le hcard)))
    · push Not at hne
      have hab : a = b := OrderHom.ext _ _ (funext hne); subst hab; exact .refl _

/-- **Non-symmetric Proposition 4.7**: combinatorially homotopic poset maps $f_1, \dots, f_n :
P \to Q$ ($P$ finite) induce simplicial maps $\mathcal{K}(f_1), \dots, \mathcal{K}(f_n)$ in the
same contiguity class. -/
theorem sameContiguityClass_orderComplexMap_of_combinatoriallyHomotopic
    {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [DecidableEq Q]
    {n : ℕ} (f : Fin n → (P →o Q)) (hf : CombinatoriallyHomotopic f) (i j : Fin n) :
    SameContiguityClass (orderComplexMap (f i)) (orderComplexMap (f j)) := by
  rw [combinatoriallyHomotopic_def] at hf; obtain ⟨m, H, hH1⟩ := hf
  let ptOf : (k : ℕ) → k ≤ m → Fin n → StarFencePoset n m
    | 0, _, _ => StarFencePoset.ofOption none
    | r + 1, _, l => StarFencePoset.ofOption (some (⟨r, by omega⟩, l))
  let stage (k : ℕ) (hk : k ≤ m) (l : Fin n) : P →o Q :=
    ⟨fun x ↦ H (x, ptOf k hk l), fun _ _ hx ↦ H.monotone ⟨hx, le_rfl⟩⟩
  have hreach : ∀ k (hk : k ≤ m) (l : Fin n),
      SameContiguityClass (orderComplexMap (stage 0 (Nat.zero_le m) l))
        (orderComplexMap (stage k hk l)) := by
    intro k; induction k with
    | zero => exact fun _ _ ↦ .refl _
    | succ k ih =>
      intro hk l; have hprev := ih (Nat.le_of_succ_le hk) l
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine hprev.trans (sameContiguityClass_orderComplexMap_of_le
          (stage k (Nat.le_of_succ_le hk) l) (stage (k + 1) hk l) fun x ↦
          H.monotone ⟨le_rfl, ?_⟩)
        cases k with
        | zero => exact (StarFencePoset.none_le_some_iff _ l).mpr rfl
        | succ _ => exact (StarFencePoset.some_le_some_iff _ _ l l).mpr ⟨rfl,
            FencePoset.le_iff.mpr (Or.inr ⟨⟨r, by simp [hr]⟩, Or.inl (by simp)⟩)⟩
      · refine hprev.trans (sameContiguityClass_orderComplexMap_of_le
          (stage (k + 1) hk l) (stage k (Nat.le_of_succ_le hk) l) fun x ↦
          H.monotone ⟨le_rfl, ?_⟩).symm
        cases k with
        | zero => omega
        | succ _ => exact (StarFencePoset.some_le_some_iff _ _ l l).mpr ⟨rfl,
            FencePoset.le_iff.mpr (Or.inr ⟨⟨r + 1, by simp; omega⟩, Or.inr (by simp)⟩)⟩
  have hlast_eq (l : Fin n) : stage m le_rfl l = f l := OrderHom.ext _ _ (funext fun x ↦ by
    change H (x, ptOf m le_rfl l) = f l x; cases m with
    | zero => simpa [ptOf] using hH1 x l
    | succ m' =>
      rw [show ptOf (m' + 1) le_rfl l = starFenceEndpoint n (m' + 1) l from by
        rw [starFenceEndpoint_succ]; rfl, hH1 x l])
  have hi := hreach m le_rfl i; have hj := hreach m le_rfl j
  rw [hlast_eq i] at hi
  rw [hlast_eq j, show stage 0 (Nat.zero_le m) j = stage 0 (Nat.zero_le m) i from by ext; rfl]
    at hj
  exact hi.symm.trans hj

/-- **Non-symmetric Lemma 4.8**: simplicial maps $\phi_1, \dots, \phi_n : K \to L$ ($n > 0$)
in the same contiguity class induce combinatorially homotopic face-poset maps
$\mathcal{X}(\phi_1), \dots, \mathcal{X}(\phi_n) : \mathcal{X}(K) \to \mathcal{X}(L)$. -/
theorem combinatoriallyHomotopic_faceOrderHom_of_sameContiguityClass
    {V W : Type*} [DecidableEq W] (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) {n : ℕ} (hn : 0 < n)
    (φ : Fin n → (K →ₛ L)) (hφ : ∀ i j, SameContiguityClass (φ i) (φ j)) :
    CombinatoriallyHomotopic (fun j ↦ faceOrderHom (φ j)) := by
  classical
  obtain ⟨c, hc, φ_star, chain, h0, hlast, hcont⟩ :=
    exists_cContiguous_of_pairwise_sameContiguityClass hn φ hφ
  let Hfun : 𝒳(K) × StarFencePoset n (2 * c) → 𝒳(L) := fun p ↦ match p.2.toOption with
    | none => faceOrderHom φ_star p.1
    | some (k, j) =>
      if Even (k.1 + 1) then faceOrderHom (chain ⟨(k.1 + 1) / 2, by omega⟩ j) p.1
      else ⟨p.1.1.image (chain ⟨k.1 / 2, by omega⟩ j) ∪
          p.1.1.image (chain ⟨k.1 / 2 + 1, by omega⟩ j),
        (areContiguous_iff.mp (hcont ⟨k.1 / 2, by omega⟩ j)) p.1.2⟩
  have hH_mono : Monotone Hfun := by
    rintro ⟨σ₁, w₁⟩ ⟨σ₂, w₂⟩ ⟨hσ, hw⟩
    rcases w₁ with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨k₂, j₂⟩⟩
    · exact (faceOrderHom φ_star).monotone hσ
    · have hk₂ : k₂.1 = 0 := (StarFencePoset.none_le_some_iff k₂ j₂).mp hw
      change (faceOrderHom φ_star σ₁).1 ⊆ (Hfun (σ₂, StarFencePoset.ofOption (some (k₂, j₂)))).1
      dsimp only [Hfun]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hk₂]), coe_faceOrderHom_apply, ← h0 j₂]
      simp only [hk₂, Nat.zero_div, Fin.zero_eta]
      exact (Finset.image_subset_image hσ).trans Finset.subset_union_left
    · exact False.elim hw
    · rcases (StarFencePoset.some_le_some_iff k₁ k₂ j₁ j₂).mp hw with ⟨rfl, hle⟩
      rcases FencePoset.le_iff.mp hle with heq | ⟨⟨r, hr⟩, hstep⟩
      · obtain rfl : k₁ = k₂ := Fin.ext (Nat.succ.inj (by
          simpa [Fin.val_succ] using congrArg (fun x : FencePoset (2 * c) ↦ x.val.1) heq))
        change (Hfun (σ₁, StarFencePoset.ofOption (some (k₁, j₁)))).1 ⊆
          (Hfun (σ₂, StarFencePoset.ofOption (some (k₁, j₁)))).1
        dsimp only [Hfun]; split_ifs
        · rw [coe_faceOrderHom_apply, coe_faceOrderHom_apply]; exact Finset.image_subset_image hσ
        · exact Finset.union_subset_union
            (Finset.image_subset_image hσ) (Finset.image_subset_image hσ)
      · have hev : Even (k₁.1 + 1) := ⟨r, by simpa using hr⟩
        have hodd : ¬ Even (k₂.1 + 1) := fun ⟨_, hs⟩ ↦ by
          simp only [Fin.val_succ] at hr hstep; omega
        change (Hfun (σ₁, StarFencePoset.ofOption (some (k₁, j₁)))).1 ⊆
          (Hfun (σ₂, StarFencePoset.ofOption (some (k₂, j₁)))).1
        dsimp only [Hfun]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hodd, coe_faceOrderHom_apply]
        simp only [Fin.val_succ] at hr hstep
        rcases hstep with h1 | h1
        · rw [show (⟨(k₁.1 + 1) / 2, by omega⟩ : Fin (c + 1)) = ⟨k₂.1 / 2, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact (Finset.image_subset_image hσ).trans Finset.subset_union_left
        · rw [show (⟨(k₁.1 + 1) / 2, by omega⟩ : Fin (c + 1)) = ⟨k₂.1 / 2 + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact (Finset.image_subset_image hσ).trans Finset.subset_union_right
  refine (combinatoriallyHomotopic_def _).mpr ⟨2 * c, ⟨Hfun, hH_mono⟩, fun σ j ↦ ?_⟩
  rw [starFenceEndpoint_of_pos (by omega)]; dsimp only [OrderHom.coe_mk, Hfun]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨c, by omega⟩ h,
    show (⟨(2 * c - 1 + 1) / 2, by omega⟩ : Fin (c + 1)) = Fin.last c from
      Fin.ext (by simp; omega), hlast j]

/-- Naturality of the greatest-vertex approximation $\tau_Q : \mathcal{X}(K) \to Q$ under a
monotone simplicial map $\phi : K \to \mathcal{K}(Q)$: $\tau_Q(\mathcal{X}(\phi)(\sigma)) =
\phi(\tau_K(\sigma))$. -/
theorem posetApproxId_faceOrderHom_of_monotone {V Q : Type*} [PartialOrder V] [PartialOrder Q]
    [DecidableEq Q] (K : OrderedSimplicialComplex V) (φ : K.toComplex →ₛ orderComplex Q)
    (hφ : Monotone φ) (σ : 𝒳(K.toComplex)) :
    posetApproxId Q (faceOrderHom φ σ) = φ (orderedMaxVertexOrderHom K σ) := by
  classical
  rw [posetApproxId_apply]
  refine le_antisymm ?_
    (le_orderedMaxVertex (OrderedSimplicialComplex.ofOrderComplex Q) (faceOrderHom φ σ) (by
      rw [coe_faceOrderHom_apply, orderedMaxVertexOrderHom_apply]
      exact Finset.mem_image_of_mem φ (orderedMaxVertex_mem K σ)))
  obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp (coe_faceOrderHom_apply φ σ ▸
    orderedMaxVertex_mem (OrderedSimplicialComplex.ofOrderComplex Q) (faceOrderHom φ σ))
  rw [orderedMaxVertexOrderHom_apply, ← hve]; exact hφ (le_orderedMaxVertex K σ hv)

end NonSymmetricBridges

end Papers.arxiv_2104_03038
