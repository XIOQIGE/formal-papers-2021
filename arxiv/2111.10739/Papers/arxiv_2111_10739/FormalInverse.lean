module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_10739.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Data.Finsupp.Option

/-!
# Universal Formal Inverse, Tree Expansion, and Fern Factorization (DeFranco Lemmas 1–2)

Formalization of the universal formal inverse power series, rooted tree polynomial expansion,
equivalence-class fern factorization, and specialization bridge to any $\mathbb{Q}$-algebra `K`,
from Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two
variables* (`arXiv:2111.10739v1`, Sections 1 and 3, citing DeFranco's Lemmas 1–2), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.treesOfNumInternal`, `treePoly`, `invHomog`, `TreeLabeling`,
  `treeWeight`, `leafMonomial`, `treePoly_eq_sum_treeLabeling`: tree enumeration & expansion.
- `Papers.arxiv_2111_10739.univFormalInverse`, `subst_univDLinearPoly_univFormalInverse`,
  `eq_univFormalInverse_of_subst_eq`, `subst_univFormalInverse_univDLinearPoly`: Lemma 1 inverse.
- `Papers.arxiv_2111_10739.fernIdeal`, `fernEquivClass`, `sum_fernEquivClass_eq`,
  `coeff_treePoly_mem_fernSpan`, `coeff_invHomog_mem_fernSpan`: Lemma 2 fern factorization.
- `Papers.arxiv_2111_10739.dLinearPolyTruncInv`,
  `isPolyInverse_dLinearPoly_of_fernWeight_eq_zero`,
  `isPolyInverse_dLinearPoly_of_invHomog_map_eq_zero`, `eq_of_subst_dLinearPoly_eq`: bridge.

## Source correspondence

`arXiv:2111.10739v1`, Section 1 (p. 2) & Section 3 (``, ``,
DeFranco Lemmas 1–2): `univFormalInverse`, `subst_univDLinearPoly_univFormalInverse`,
`subst_univFormalInverse_univDLinearPoly`, `sum_fernEquivClass_eq`, `coeff_invHomog_mem_fernSpan`,
`isPolyInverse_dLinearPoly_of_fernWeight_eq_zero`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2111_10739

/-! ### 1. Finite Tree Enumeration, Recursive Tree Polynomials, and Vertex Labelings -/
section TreePolynomials

private def nodeEmb (d : ℕ) : (Fin d → DRegPlaneTree d) ↪ DRegPlaneTree d :=
  ⟨.node, fun _ _ h ↦ DRegPlaneTree.node.inj h⟩
private lemma mem_map_nodeEmb {d : ℕ} {s : Finset (Fin d → DRegPlaneTree d)}
    {T : DRegPlaneTree d} :
    T ∈ s.map (nodeEmb d) ↔ ∃ ch ∈ s, DRegPlaneTree.node ch = T := Finset.mem_map

private def treesUpTo (d : ℕ) :
    (B : ℕ) → ∀ M ≤ B, { s : Finset (DRegPlaneTree d) // ∀ T, T ∈ s ↔ T.numInternal = M }
  | 0, _, hM => ⟨{.leaf}, fun T ↦ by
      have := Nat.eq_zero_of_le_zero hM; subst this; cases T <;> simp⟩
  | _ + 1, 0, _ => ⟨{.leaf}, fun T ↦ by cases T <;> simp⟩
  | b + 1, m + 1, hm => by
      have hlt (μ : Fin d → ℕ) (hμ : μ ∈ compositions m d) (r : Fin d) : μ r ≤ b :=
        Nat.le_trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)).trans_eq (mem_compositions_iff.mp hμ)) (Nat.le_of_succ_le_succ hm)
      let f : {μ // μ ∈ compositions m d} → Finset (DRegPlaneTree d) := fun ⟨μ, hμ⟩ ↦
        (Fintype.piFinset fun r ↦ (treesUpTo d b (μ r) (hlt μ hμ r)).1).map (nodeEmb d)
      have hf : ((compositions m d).attach : Set _).PairwiseDisjoint f := by
        rintro ⟨μ₁, hμ₁⟩ _ ⟨μ₂, hμ₂⟩ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro T hT₁ hT₂; simp only [f, mem_map_nodeEmb, Fintype.mem_piFinset] at hT₁ hT₂
        rcases hT₁ with ⟨ch₁, hch₁, rfl⟩; rcases hT₂ with ⟨ch₂, hch₂, heq⟩
        cases DRegPlaneTree.node.inj heq; refine hne (Subtype.ext (funext fun r ↦ ?_))
        exact (((treesUpTo d b (μ₁ r) (hlt μ₁ hμ₁ r)).2 (ch₁ r)).mp (hch₁ r)).symm.trans
          (((treesUpTo d b (μ₂ r) (hlt μ₂ hμ₂ r)).2 (ch₁ r)).mp (hch₂ r))
      refine ⟨(compositions m d).attach.disjiUnion f hf, fun T ↦ ⟨?_, fun hT ↦ ?_⟩⟩
      · rw [Finset.mem_disjiUnion]; rintro ⟨⟨μ, hμ⟩, _, hT⟩
        simp only [f, mem_map_nodeEmb, Fintype.mem_piFinset] at hT
        rcases hT with ⟨ch, hch, rfl⟩; rw [DRegPlaneTree.numInternal_node]
        have := (Finset.sum_congr rfl fun r _ ↦
          ((treesUpTo d b _ (hlt μ hμ r)).2 (ch r)).mp (hch r)).trans (mem_compositions_iff.mp hμ)
        omega
      · cases T with | leaf => simp at hT | node ch =>
          rw [DRegPlaneTree.numInternal_node] at hT
          have hμ : (fun r : Fin d ↦ (ch r).numInternal) ∈ compositions m d :=
            mem_compositions_iff.mpr (by omega)
          rw [Finset.mem_disjiUnion]; refine ⟨⟨_, hμ⟩, Finset.mem_attach _ _, ?_⟩
          simp only [f, mem_map_nodeEmb, Fintype.mem_piFinset]
          exact ⟨ch, fun r ↦ ((treesUpTo d b _ (hlt _ hμ r)).2 (ch r)).mpr rfl, rfl⟩

/-- The finite set of all rooted $d$-regular plane trees with exactly `M` internal vertices. -/
def treesOfNumInternal (d M : ℕ) : Finset (DRegPlaneTree d) := (treesUpTo d M M le_rfl).1
@[simp] theorem treesOfNumInternal_zero (d : ℕ) : treesOfNumInternal d 0 = {.leaf} := by
  ext T; rw [Finset.mem_singleton, treesOfNumInternal, (treesUpTo d 0 0 le_rfl).2]
  cases T <;> simp
@[simp, grind =] theorem mem_treesOfNumInternal_iff {d M : ℕ} {T : DRegPlaneTree d} :
    T ∈ treesOfNumInternal d M ↔ T.numInternal = M := (treesUpTo d M M le_rfl).2 T

private def treeChildren {d : ℕ} : DRegPlaneTree d → Fin d → DRegPlaneTree d
  | .leaf => fun _ ↦ .leaf | .node ch => ch
private lemma sum_treesOfNumInternal_succ {M₀ : Type*} [AddCommMonoid M₀] (d m : ℕ)
    (F : DRegPlaneTree d → M₀) : ∑ T ∈ treesOfNumInternal d (m + 1), F T = ∑ μ ∈ compositions m d,
      ∑ ch ∈ Fintype.piFinset (fun r : Fin d ↦ treesOfNumInternal d (μ r)), F (.node ch) := by
  rw [Finset.sum_sigma' (compositions m d)
    (fun μ ↦ Fintype.piFinset fun r ↦ treesOfNumInternal d (μ r)) (fun _ ch ↦ F (.node ch))]
  refine Finset.sum_bij' (fun T _ ↦ ⟨fun r ↦ (treeChildren T r).numInternal, treeChildren T⟩)
    (fun p _ ↦ .node p.2) (fun T hT ↦ by cases T with | leaf => simp at hT | node ch =>
      rw [mem_treesOfNumInternal_iff, DRegPlaneTree.numInternal_node] at hT
      rw [Finset.mem_sigma, mem_compositions_iff, Fintype.mem_piFinset]
      exact ⟨by dsimp only [treeChildren]; omega, fun _ ↦ mem_treesOfNumInternal_iff.mpr rfl⟩)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, mem_compositions_iff, Fintype.mem_piFinset] at hp
      rw [mem_treesOfNumInternal_iff, DRegPlaneTree.numInternal_node]
      have := (Finset.sum_congr rfl fun r _ ↦ mem_treesOfNumInternal_iff.mp (hp.2 r)).trans hp.1
      omega) (fun T hT ↦ by cases T with | leaf => simp at hT | node _ => rfl)
    (fun p hp ↦ Sigma.ext (funext fun r ↦ mem_treesOfNumInternal_iff.mp
      ((Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp).2) r)) HEq.rfl)
    (fun T hT ↦ by cases T with | leaf => simp at hT | node _ => rfl)

/-- Recursive tree polynomial $P_{T, i}(x) \in R[x_0, \dots, x_{n-1}]$ for `T` and root `i`. -/
noncomputable def treePoly (d n : ℕ) :
    DRegPlaneTree d → Fin n → MvPolynomial (Fin n) (CoeffRing n)
  | .leaf, i => MvPolynomial.X i
  | .node ch, i => ∏ r : Fin d, ∑ j : Fin n, MvPolynomial.C (aVar i j) * treePoly d n (ch r) j
@[simp, grind =] theorem treePoly_leaf (d n : ℕ) (i : Fin n) :
    treePoly d n .leaf i = MvPolynomial.X i := by rfl
@[simp, grind =] theorem treePoly_node (d n : ℕ) (ch : Fin d → DRegPlaneTree d) (i : Fin n) :
    treePoly d n (.node ch) i =
      ∏ r : Fin d, ∑ j : Fin n, MvPolynomial.C (aVar i j) * treePoly d n (ch r) j := by rfl

/-- The $M$-th homogeneous component (coefficient of $t^{dM}$) of the universal formal inverse. -/
noncomputable def invHomog (d n M : ℕ) (i : Fin n) : MvPolynomial (Fin n) (CoeffRing n) :=
  ∑ T ∈ treesOfNumInternal d M, treePoly d n T i
/-- Definitional expansion of `Papers.arxiv_2111_10739.invHomog`. -/
theorem invHomog_def (d n M : ℕ) (i : Fin n) :
    invHomog d n M i = ∑ T ∈ treesOfNumInternal d M, treePoly d n T i := by rfl
@[simp] theorem invHomog_zero (d n : ℕ) (i : Fin n) : invHomog d n 0 i = MvPolynomial.X i := by
  rw [invHomog_def, treesOfNumInternal_zero, Finset.sum_singleton, treePoly_leaf]
/-- Tree-decomposition recurrence for `invHomog` at `m + 1`. -/
theorem invHomog_succ (d n m : ℕ) (i : Fin n) :
    invHomog d n (m + 1) i = ∑ μ ∈ compositions m d,
      ∏ r : Fin d, ∑ j : Fin n, MvPolynomial.C (aVar i j) * invHomog d n (μ r) j := by
  rw [invHomog_def, sum_treesOfNumInternal_succ]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [treePoly_node, ← Finset.prod_univ_sum (fun r ↦ treesOfNumInternal d (μ r))
    (fun r T ↦ ∑ j : Fin n, MvPolynomial.C (aVar i j) * treePoly d n T j)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, invHomog_def]

private lemma sum_eq_of_mem_support_mul {σ R : Type*} [CommSemiring R] {p q : MvPolynomial σ R}
    {d₁ d₂ : ℕ} (hp : ∀ α ∈ p.support, α.sum (fun _ k ↦ k) = d₁)
    (hq : ∀ β ∈ q.support, β.sum (fun _ k ↦ k) = d₂) {γ : σ →₀ ℕ} (hγ : γ ∈ (p * q).support) :
    γ.sum (fun _ k ↦ k) = d₁ + d₂ := by
  classical
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hγ)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hp α hα, hq β hβ]

private lemma sum_eq_of_mem_support_prod {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (deg : ι → ℕ)
    (hf : ∀ r ∈ s, ∀ α ∈ (f r).support, α.sum (fun _ k ↦ k) = deg r) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (∏ r ∈ s, f r).support) : γ.sum (fun _ k ↦ k) = ∑ r ∈ s, deg r := by
  classical
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    rw [Finset.prod_empty] at hγ
    obtain rfl : γ = 0 := by_contra fun hne ↦
      (MvPolynomial.mem_support_iff.mp hγ) (by simp [MvPolynomial.coeff_one, Ne.symm hne])
    simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons] at *
    exact sum_eq_of_mem_support_mul (hf a (Finset.mem_cons_self _ _))
      (fun β hβ ↦ ih (fun r hr ↦ hf r (Finset.mem_cons_of_mem hr)) hβ) hγ

/-- For `1 ≤ d`, every monomial in `(treePoly d n T i).support` has degree
`1 + (d - 1) * T.numInternal`. -/
theorem deg_eq_of_mem_support_treePoly {d n : ℕ} (hd : 1 ≤ d) (T : DRegPlaneTree d) (i : Fin n)
    {α : Fin n →₀ ℕ} (hα : α ∈ (treePoly d n T i).support) :
    α.sum (fun _ k ↦ k) = 1 + (d - 1) * T.numInternal := by
  classical
  induction T generalizing i α with
  | leaf => rw [treePoly_leaf, MvPolynomial.support_X, Finset.mem_singleton] at hα; subst hα; simp
  | node ch ih =>
    rw [treePoly_node] at hα
    have hfac : ∀ r ∈ (Finset.univ : Finset (Fin d)), ∀ β ∈
        (∑ j : Fin n, MvPolynomial.C (aVar i j) * treePoly d n (ch r) j).support,
        β.sum (fun _ k ↦ k) = 1 + (d - 1) * (ch r).numInternal := fun r _ β hβ ↦ by
      obtain ⟨j, -, hβj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hβ)
      have hc0 := MvPolynomial.mem_support_iff.mp hβj; rw [MvPolynomial.coeff_C_mul] at hc0
      exact ih r j (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc0))
    rw [sum_eq_of_mem_support_prod Finset.univ _ _ hfac hα, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum,
      DRegPlaneTree.numInternal_node, Nat.mul_add, Nat.mul_one]; omega

/-- For `1 ≤ d`, every monomial in `(invHomog d n M i).support` has degree `1 + (d - 1) * M`. -/
theorem deg_eq_of_mem_support_invHomog {d n M : ℕ} (hd : 1 ≤ d) (i : Fin n)
    {α : Fin n →₀ ℕ} (hα : α ∈ (invHomog d n M i).support) :
    α.sum (fun _ k ↦ k) = 1 + (d - 1) * M := by
  classical
  rw [invHomog_def] at hα
  obtain ⟨T, hT, hαT⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
  rw [← mem_treesOfNumInternal_iff.mp hT]; exact deg_eq_of_mem_support_treePoly hd T i hαT

/-- Upper bound on the total degree of `treePoly d n T i` for `1 ≤ d`. -/
theorem totalDegree_treePoly_le {d n : ℕ} (hd : 1 ≤ d) (T : DRegPlaneTree d) (i : Fin n) :
    (treePoly d n T i).totalDegree ≤ 1 + (d - 1) * T.numInternal :=
  Finset.sup_le fun _ hα ↦ le_of_eq (deg_eq_of_mem_support_treePoly hd T i hα)
/-- Upper bound on the total degree of `invHomog d n M i` for `1 ≤ d`. -/
theorem totalDegree_invHomog_le {d n M : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (invHomog d n M i).totalDegree ≤ 1 + (d - 1) * M :=
  Finset.sup_le fun _ hα ↦ le_of_eq (deg_eq_of_mem_support_invHomog hd i hα)
@[simp] theorem coeff_zero_treePoly {d n : ℕ} (hd : 1 ≤ d) (T : DRegPlaneTree d) (i : Fin n) :
    (treePoly d n T i).coeff 0 = 0 := by
  by_contra h0
  have := deg_eq_of_mem_support_treePoly hd T i (MvPolynomial.mem_support_iff.mpr h0)
  simp only [Finsupp.sum_zero_index] at this; omega
@[simp] theorem coeff_zero_invHomog {d n M : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    (invHomog d n M i).coeff 0 = 0 := by
  rw [invHomog_def, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun T _ ↦ coeff_zero_treePoly hd T i

/-- A vertex labeling of a rooted $d$-regular plane tree `T` with labels in `Fin n`. -/
@[expose] def TreeLabeling {d : ℕ} (n : ℕ) : DRegPlaneTree d → Type
  | .leaf => Fin n | .node ch => Fin n × ((r : Fin d) → TreeLabeling n (ch r))
instance instFintypeTreeLabeling {d n : ℕ} : (T : DRegPlaneTree d) → Fintype (TreeLabeling n T)
  | .leaf => inferInstanceAs (Fintype (Fin n))
  | .node ch => @instFintypeProd _ _ inferInstance
      (@Pi.instFintype _ _ _ _ fun r ↦ instFintypeTreeLabeling (ch r))
instance instDecidableEqTreeLabeling {d n : ℕ} :
    (T : DRegPlaneTree d) → DecidableEq (TreeLabeling n T)
  | .leaf => inferInstanceAs (DecidableEq (Fin n))
  | .node ch => @instDecidableEqProd _ _ inferInstance
      (@Fintype.decidablePiFintype _ _ (fun r ↦ instDecidableEqTreeLabeling (ch r)) _)

/-- The root vertex label of a vertex labeling of `T`. -/
def TreeLabeling.root {d n : ℕ} : {T : DRegPlaneTree d} → TreeLabeling n T → Fin n
  | .leaf, u => u | .node _, (u, _) => u
@[simp] theorem TreeLabeling.root_leaf {d n : ℕ}
    (u : TreeLabeling n (.leaf : DRegPlaneTree d)) : u.root = u := by rfl
@[simp] theorem TreeLabeling.root_node {d n : ℕ} (ch : Fin d → DRegPlaneTree d)
    (lam : TreeLabeling n (.node ch)) : lam.root = lam.1 := by rfl

/-- The edge-product weight $w(T, \lambda) \in R$ of a vertex labeling `λ` of `T`. -/
noncomputable def treeWeight {d n : ℕ} : {T : DRegPlaneTree d} → TreeLabeling n T → CoeffRing n
  | .leaf, _ => 1 | .node _, (u, sub) => ∏ r : Fin d, aVar u (sub r).root * treeWeight (sub r)
@[simp] theorem treeWeight_leaf {d n : ℕ} (u : TreeLabeling n (.leaf : DRegPlaneTree d)) :
    treeWeight u = 1 := by rfl
@[simp] theorem treeWeight_node {d n : ℕ} (ch : Fin d → DRegPlaneTree d) (u : Fin n)
    (sub : ∀ r : Fin d, TreeLabeling n (ch r)) : treeWeight (T := .node ch) (u, sub) =
      ∏ r : Fin d, aVar u (sub r).root * treeWeight (sub r) := by rfl

/-- The product of leaf indeterminates $x^{\lambda(\mathrm{leaves})}$ of a vertex labeling. -/
noncomputable def leafMonomial {d n : ℕ} :
    {T : DRegPlaneTree d} → TreeLabeling n T → MvPolynomial (Fin n) (CoeffRing n)
  | .leaf, u => MvPolynomial.X u | .node _, (_, sub) => ∏ r : Fin d, leafMonomial (sub r)
@[simp] theorem leafMonomial_leaf {d n : ℕ} (u : TreeLabeling n (.leaf : DRegPlaneTree d)) :
    leafMonomial u = MvPolynomial.X u := by rfl
@[simp] theorem leafMonomial_node {d n : ℕ} (ch : Fin d → DRegPlaneTree d) (u : Fin n)
    (sub : ∀ r : Fin d, TreeLabeling n (ch r)) :
    leafMonomial (T := .node ch) (u, sub) = ∏ r : Fin d, leafMonomial (sub r) := by rfl

/-- Explicit vertex-labeling expansion of `treePoly d n T i` (DeFranco Lemma 1 representation). -/
theorem treePoly_eq_sum_treeLabeling (d n : ℕ) (T : DRegPlaneTree d) (i : Fin n) :
    treePoly d n T i = ∑ lam ∈ Finset.univ.filter (fun lam : TreeLabeling n T ↦ lam.root = i),
      MvPolynomial.C (treeWeight lam) * leafMonomial lam := by
  induction T generalizing i with
  | leaf =>
    rw [treePoly_leaf, Finset.sum_filter]; change MvPolynomial.X i = ∑ a : Fin n,
      if a = i then MvPolynomial.C (1 : CoeffRing n) * MvPolynomial.X a else 0
    rw [Fintype.sum_eq_single i fun u hu ↦ by simp [hu]]; simp
  | node ch ih =>
    rw [treePoly_node]
    have hterm (r : Fin d) : (∑ j : Fin n, MvPolynomial.C (aVar i j) * treePoly d n (ch r) j) =
        ∑ lam : TreeLabeling n (ch r),
          MvPolynomial.C (aVar i lam.root * treeWeight lam) * leafMonomial lam := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun lam : TreeLabeling n (ch r) ↦ lam.root)
        (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ih r j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2, map_mul, mul_assoc]
    simp_rw [hterm, Finset.prod_univ_sum (fun _ : Fin d ↦ (Finset.univ : Finset _)),
      Fintype.piFinset_univ]
    refine Finset.sum_bij' (fun sub _ ↦ ((i, sub) : TreeLabeling n (.node ch)))
      (fun lam _ ↦ lam.2) (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
      (fun lam hlam ↦ Prod.ext (Finset.mem_filter.mp hlam).2.symm rfl)
      fun sub _ ↦ by rw [treeWeight_node, leafMonomial_node, map_prod, Finset.prod_mul_distrib]

/-- Explicit vertex-labeling expansion of `invHomog d n M i`. -/
theorem invHomog_eq_sum_treeLabeling (d n M : ℕ) (i : Fin n) :
    invHomog d n M i = ∑ T ∈ treesOfNumInternal d M,
      ∑ lam ∈ Finset.univ.filter (fun lam : TreeLabeling n T ↦ lam.root = i),
        MvPolynomial.C (treeWeight lam) * leafMonomial lam :=
  invHomog_def d n M i ▸ Finset.sum_congr rfl fun T _ ↦ treePoly_eq_sum_treeLabeling d n T i

end TreePolynomials

/-! ### 2. Universal Formal Inverse in `R[[t, x]]` (DeFranco Lemma 1) -/
section UniversalFormalInverse

/-- The $i$-th coordinate of the universal formal inverse $g(t, x) \in R[[t, x]]^n$. -/
noncomputable def univFormalInverse (d n : ℕ) (i : Fin n) :
    MvPowerSeries (Option (Fin n)) (CoeffRing n) :=
  fun m ↦ if 1 ≤ d ∧ d ∣ m none then (invHomog d n (m none / d) i).coeff m.some else 0
/-- Coefficient characterization of `univFormalInverse d n i`. -/
theorem coeff_univFormalInverse (d n : ℕ) (i : Fin n) (m : Option (Fin n) →₀ ℕ) :
    (univFormalInverse d n i).coeff m =
      if 1 ≤ d ∧ d ∣ m none then (invHomog d n (m none / d) i).coeff m.some else 0 := by rfl
private lemma some_txExp {n : ℕ} (N : ℕ) (α : Fin n → ℕ) :
    (txExp N α).some = Finsupp.equivFunOnFinite.symm α := by
  ext j; simp [Finsupp.some_apply, txExp_some]
/-- Coefficient of `txExp (d * M) α` in `univFormalInverse d n i`. -/
theorem coeff_txExp_univFormalInverse {d : ℕ} (hd : 1 ≤ d) (n M : ℕ) (i : Fin n) (α : Fin n → ℕ) :
    (univFormalInverse d n i).coeff (txExp (d * M) α) =
      (invHomog d n M i).coeff (Finsupp.equivFunOnFinite.symm α) := by
  rw [coeff_univFormalInverse, txExp_none, some_txExp]
  simp only [hd, dvd_mul_right, and_self, ↓reduceIte,
    Nat.mul_div_cancel_left M (by omega : 0 < d)]
@[simp] theorem constantCoeff_univFormalInverse (d n : ℕ) (i : Fin n) :
    MvPowerSeries.constantCoeff (univFormalInverse d n i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_univFormalInverse]
  split_ifs <;> simp
/-- `Option.elim · (X none) (univFormalInverse d n)` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_univFormalInverse (d n : ℕ) :
    MvPowerSeries.HasSubst
      (fun s ↦ Option.elim s (MvPowerSeries.X none) (univFormalInverse d n)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by cases s <;> simp
/-- For `1 ≤ d`, `Option.elim · (X none) univDLinearPoly` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_univDLinearPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    MvPowerSeries.HasSubst (fun s ↦ Option.elim s (MvPowerSeries.X none)
      (fun i ↦ (univDLinearPoly d n i : MvPowerSeries (Option (Fin n)) (CoeffRing n)))) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    cases s with | none => simp | some i =>
      rw [Option.elim_some, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, univDLinearPoly_apply]
      simp [zero_pow (by omega : d ≠ 0)]

private lemma coeff_X_some_eq_coeff_X {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) {m : Option (Fin n) →₀ ℕ} (hm0 : m none = 0) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R).coeff m.some =
      (MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin n)) R).coeff m := by
  classical
  have heq : Finsupp.single i 1 = m.some ↔ m = Finsupp.single (some i) 1 :=
    ⟨fun h ↦ by ext (_ | j) <;> [simpa using hm0;
      simpa [Finsupp.some_apply, Finsupp.single_apply] using congrArg (fun f ↦ f j) h.symm],
     fun h ↦ by subst h; ext j; simp⟩
  rw [MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
  by_cases h : Finsupp.single i 1 = m.some
  · simp only [h, heq.mp h, ↓reduceIte]
  · simp only [h, mt heq.mpr h, ↓reduceIte]

private lemma coeff_prod_mvPolynomial {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    [DecidableEq σ] (f : ι → MvPolynomial σ R) (d : σ →₀ ℕ) (s : Finset ι) :
    (∏ j ∈ s, f j).coeff d = ∑ l ∈ Finset.finsuppAntidiag s d, ∏ i ∈ s, (f i).coeff (l i) := by
  rw [← MvPolynomial.coeff_coe, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod,
    MvPowerSeries.coeff_prod]
  simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]

private lemma coeff_prod_univFormalInverse {d : ℕ} (hd : 1 ≤ d) (n k : ℕ) (i : Fin n)
    (m' : Option (Fin n) →₀ ℕ) (hm'_none : m' none = d * k) :
    MvPowerSeries.coeff m' (∏ _r : Fin d, ∑ j : Fin n,
      MvPowerSeries.C (aVar i j) * univFormalInverse d n j) =
      ∑ μ ∈ compositions k d,
        (∏ r : Fin d, ∑ j : Fin n, MvPolynomial.C (aVar i j) * invHomog d n (μ r) j).coeff
          m'.some := by
  classical
  let L := ∑ j : Fin n, MvPowerSeries.C (aVar i j) * univFormalInverse d n j
  rw [MvPowerSeries.coeff_prod]
  have hfilt : (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) m',
      ∏ r : Fin d, MvPowerSeries.coeff (l r) L) = ∑ l ∈ (Finset.finsuppAntidiag
        (Finset.univ : Finset (Fin d)) m').filter (fun l ↦ ∀ r : Fin d, d ∣ (l r) none),
      ∏ r : Fin d, MvPowerSeries.coeff (l r) L := by
    rw [Finset.sum_filter_of_ne]; intro l _ hne r; by_contra hr; apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ r) (by
      simp only [L, map_sum, MvPowerSeries.coeff_C_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_univFormalInverse, ite_eq_right fun h ↦ absurd h.2 hr, mul_zero])
  rw [hfilt]; simp_rw [coeff_prod_mvPolynomial]
  conv_rhs => rw [Finset.sum_sigma' (compositions k d)
    (fun _ ↦ Finset.finsuppAntidiag (Finset.univ : Finset (Fin d)) m'.some)]
  refine Finset.sum_bij' (fun l _ ↦ ⟨fun r ↦ (l r) none / d,
      Finsupp.onFinset Finset.univ (fun r ↦ (l r).some) (fun _ _ ↦ Finset.mem_univ _)⟩)
    (fun p _ ↦ Finsupp.onFinset Finset.univ
      (fun r ↦ (p.2 r).optionElim (d * p.1 r)) (fun _ _ ↦ Finset.mem_univ _))
    (fun l hl ↦ by
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      rw [Finset.mem_sigma, mem_compositions_iff, Finset.mem_finsuppAntidiag]
      refine ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) ?_, ?_, fun _ _ ↦ Finset.mem_univ _⟩
      · rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ Nat.mul_div_cancel' (hl.2 r),
          ← Finset.sum_apply' none, hl.1.1, hm'_none]
      · ext j; rw [Finset.sum_apply']; simp [Finsupp.some_apply, ← hl.1.1, Finset.sum_apply'])
    (fun ⟨μ, β⟩ hmb ↦ by
      rw [Finset.mem_sigma, mem_compositions_iff, Finset.mem_finsuppAntidiag] at hmb
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun r ↦ by simp⟩
      ext (_ | j) <;> rw [Finset.sum_apply']
      · simp [← Finset.mul_sum, hmb.1, hm'_none]
      · simpa [Finsupp.some_apply] using congrArg (fun f ↦ f j) hmb.2.1)
    (fun l hl ↦ by ext r (_ | j) <;> simp [Nat.mul_div_cancel' ((Finset.mem_filter.mp hl).2 r)])
    (fun ⟨_, _⟩ _ ↦ Sigma.ext
      (funext fun r ↦ by simp [Nat.mul_div_cancel_left _ (by omega : 0 < d)])
      (heq_of_eq (by ext r j; simp)))
    (fun l hl ↦ Finset.prod_congr rfl fun r _ ↦ by
      simp only [L, map_sum, MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, Finsupp.onFinset_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [coeff_univFormalInverse]; simp [hd, (Finset.mem_filter.mp hl).2 r])

private lemma subst_univDLinearPoly_eq {d n : ℕ}
    (g : Fin n → MvPowerSeries (Option (Fin n)) (CoeffRing n)) (i : Fin n) :
    MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none) g)
      (univDLinearPoly d n i : MvPowerSeries (Option (Fin n)) (CoeffRing n)) =
      g i - MvPowerSeries.monomial (Finsupp.single none d) 1 *
        ∏ _r : Fin d, ∑ j : Fin n, MvPowerSeries.C (aVar i j) * g j := by
  rw [MvPowerSeries.subst_coe, univDLinearPoly_apply]
  simp [← MvPowerSeries.c_eq_algebraMap, mul_pow, MvPowerSeries.X_pow_eq]

/-- **Right-Inverse Identity for Universal Formal Inverse** (`arXiv:2111.10739v1`, Lemma 1). -/
theorem subst_univDLinearPoly_univFormalInverse {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (i : Fin n) :
    MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none) (univFormalInverse d n))
      (univDLinearPoly d n i : MvPowerSeries (Option (Fin n)) (CoeffRing n)) =
      MvPowerSeries.X (some i) := by
  classical
  rw [subst_univDLinearPoly_eq, sub_eq_iff_eq_add]; apply MvPowerSeries.ext; intro m; rw [map_add]
  by_cases hlt : m none < d
  · have hmul0 : MvPowerSeries.coeff m (MvPowerSeries.monomial (Finsupp.single none d) 1 *
        ∏ _r : Fin d, ∑ j : Fin n, MvPowerSeries.C (aVar i j) * univFormalInverse d n j) = 0 := by
      rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right]
      exact fun h ↦ absurd (h none) (by simp; omega)
    rw [hmul0, add_zero, coeff_univFormalInverse]
    rcases eq_or_ne (m none) 0 with h0 | hpos
    · simp only [hd, h0, dvd_zero, and_self, ↓reduceIte, Nat.zero_div, invHomog_zero]
      exact coeff_X_some_eq_coeff_X i h0
    · simp only [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpos) hlt, and_false, ↓reduceIte]
      rw [MvPowerSeries.coeff_X, ite_eq_right]; rintro rfl; simp at hpos
  · have hle : Finsupp.single none d ≤ m := fun s ↦ by cases s <;> simp; omega
    have hX0 : MvPowerSeries.coeff m (MvPowerSeries.X (some i) :
        MvPowerSeries (Option (Fin n)) (CoeffRing n)) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right]; rintro rfl; simp at hlt; omega
    rw [hX0, zero_add, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle, one_mul]
    set m' := m - Finsupp.single none d
    have hm_none : m none = d + m' none := by simp [m']; omega
    have hm'_some : m'.some = m.some := by ext j; simp [m', Finsupp.some_apply]
    by_cases hdvd : d ∣ m' none
    · obtain ⟨k, hk⟩ := hdvd
      have hm_dvd : d ∣ m none := ⟨k + 1, by rw [hm_none, hk]; ring⟩
      have hm_div : m none / d = k + 1 := by
        rw [hm_none, hk, show d + d * k = d * (k + 1) by ring]
        exact Nat.mul_div_cancel_left (k + 1) (by omega)
      rw [coeff_univFormalInverse]; simp only [hd, hm_dvd, and_self, ↓reduceIte, hm_div,
        invHomog_succ, MvPolynomial.coeff_sum, ← hm'_some]
      exact (coeff_prod_univFormalInverse hd n k i m' hk).symm
    · have hm_ndvd : ¬ d ∣ m none := fun h ↦
        hdvd ((Nat.dvd_add_right (dvd_refl d)).mp (hm_none ▸ h))
      rw [coeff_univFormalInverse, ite_eq_right fun h ↦ absurd h.2 hm_ndvd,
        MvPowerSeries.coeff_prod]
      symm; refine Finset.sum_eq_zero fun l hl ↦ ?_; rw [Finset.mem_finsuppAntidiag] at hl
      obtain ⟨r, hr⟩ : ∃ r : Fin d, ¬ d ∣ (l r) none := by
        by_contra hall; push Not at hall; apply hdvd
        rw [← hl.1, Finset.sum_apply' none]; exact Finset.dvd_sum fun r _ ↦ hall r
      refine Finset.prod_eq_zero (Finset.mem_univ r) (by
        simp only [map_sum, MvPowerSeries.coeff_C_mul]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [coeff_univFormalInverse, ite_eq_right fun h ↦ absurd h.2 hr, mul_zero])

/-- Uniqueness of formal power series solutions to `subst (X none, g) (univDLinearPoly) = X` for
`1 ≤ d` (zero constant coefficient follows automatically from `hsubst`). -/
theorem eq_univFormalInverse_of_subst_eq {d : ℕ} (hd : 1 ≤ d) {n : ℕ}
    {g : Fin n → MvPowerSeries (Option (Fin n)) (CoeffRing n)}
    (hsubst : ∀ i, MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none) g)
      (univDLinearPoly d n i : MvPowerSeries (Option (Fin n)) (CoeffRing n)) =
      MvPowerSeries.X (some i)) : g = univFormalInverse d n := by
  classical
  have hrel (h : Fin n → MvPowerSeries (Option (Fin n)) (CoeffRing n))
      (hh : ∀ i, MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none) h)
        (univDLinearPoly d n i : MvPowerSeries (Option (Fin n)) (CoeffRing n)) =
        MvPowerSeries.X (some i)) (i : Fin n) :
      h i = MvPowerSeries.X (some i) + MvPowerSeries.monomial (Finsupp.single none d) 1 *
        (∏ _r : Fin d, ∑ j : Fin n, MvPowerSeries.C (aVar i j) * h j) := by
    have hi := hh i; rwa [subst_univDLinearPoly_eq, sub_eq_iff_eq_add] at hi
  have hrel_u := hrel (univFormalInverse d n) (subst_univDLinearPoly_univFormalInverse hd n)
  have hcoeff : ∀ N : ℕ, ∀ m : Option (Fin n) →₀ ℕ, m none = N →
      ∀ i, (g i).coeff m = (univFormalInverse d n i).coeff m := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hm i; rw [hrel g hsubst i, hrel_u i, map_add, map_add]; congr 1
      by_cases hlt : N < d
      · have h0 (L : MvPowerSeries (Option (Fin n)) (CoeffRing n)) :
            MvPowerSeries.coeff m (MvPowerSeries.monomial (Finsupp.single none d) 1 * L) = 0 := by
          rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right]; exact fun hle ↦ by
            have := hle none; simp only [Finsupp.single_eq_same, hm] at this; omega
        rw [h0, h0]
      · have hle : Finsupp.single none d ≤ m := fun s ↦ by cases s <;> simp [hm]; omega
        rw [MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
        simp only [hle, ↓reduceIte, one_mul, MvPowerSeries.coeff_prod]
        refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Finset.mem_finsuppAntidiag] at hl
        have h1 : (l r) none ≤ (m - Finsupp.single (none : Option (Fin n)) d) none := by
          rw [← hl.1, Finset.sum_apply' none]
          exact Finset.single_le_sum (f := fun s : Fin d ↦ (l s) none)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm] at h1
        simp only [map_sum, MvPowerSeries.coeff_C_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ih ((l r) none) (by omega) (l r) rfl j]
  funext i; exact MvPowerSeries.ext fun m ↦ hcoeff (m none) m rfl i

private lemma coeff_mul_of_none_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {f₁ f₂ g₁ g₂ : MvPowerSeries (Option (Fin n)) R}
    (hf : ∀ m, m none = 0 → f₁.coeff m = f₂.coeff m)
    (hg : ∀ m, m none = 0 → g₁.coeff m = g₂.coeff m) {m : Option (Fin n) →₀ ℕ}
    (hm : m none = 0) : (f₁ * g₁).coeff m = (f₂ * g₂).coeff m := by
  classical
  simp only [MvPowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  have h0 : u none + v none = 0 := by
    simpa [hm] using
      congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f none) (Finset.mem_antidiagonal.mp huv)
  rw [hf u (by omega), hg v (by omega)]

private lemma coeff_pow_of_none_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {f₁ f₂ : MvPowerSeries (Option (Fin n)) R} (hf : ∀ m, m none = 0 → f₁.coeff m = f₂.coeff m) :
    ∀ k (m : Option (Fin n) →₀ ℕ), m none = 0 → (f₁ ^ k).coeff m = (f₂ ^ k).coeff m
  | 0, _, _ => by simp
  | k + 1, _, hm => pow_succ f₁ k ▸ pow_succ f₂ k ▸
      coeff_mul_of_none_zero (coeff_pow_of_none_zero hf k) hf hm

private lemma coeff_prod_of_none_zero {R ι : Type*} [CommSemiring R] {n : ℕ} (s : Finset ι)
    {f₁ f₂ : ι → MvPowerSeries (Option (Fin n)) R}
    (hf : ∀ i ∈ s, ∀ m, m none = 0 → (f₁ i).coeff m = (f₂ i).coeff m) :
    ∀ m, m none = 0 → (∏ i ∈ s, f₁ i).coeff m = (∏ i ∈ s, f₂ i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      intro m hm; rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact coeff_mul_of_none_zero (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hm

private lemma injective_subst_of_tCoeff_eq_X {R : Type*} [CommRing R] {n : ℕ}
    {a : Option (Fin n) → MvPowerSeries (Option (Fin n)) R}
    (ha : MvPowerSeries.HasSubst a) (ha_none : a none = MvPowerSeries.X none)
    (ha_some : ∀ i (m : Option (Fin n) →₀ ℕ), m none = 0 → (a (some i)).coeff m =
      (MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin n)) R).coeff m) :
    Function.Injective (MvPowerSeries.subst a : MvPowerSeries (Option (Fin n)) R → _) := by
  classical
  rw [← MvPowerSeries.coe_substAlgHom ha, injective_iff_map_eq_zero]
  intro ψ hψ; rw [MvPowerSeries.substAlgHom_apply ha] at hψ
  have hzero : ∀ N : ℕ, ∀ m : Option (Fin n) →₀ ℕ, m none = N → ψ.coeff m = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hm
      have hm_sub : MvPowerSeries.coeff m (MvPowerSeries.subst a ψ) = 0 := by simp [hψ]
      rw [MvPowerSeries.coeff_subst ha,
        finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite ha ψ m)] at hm_sub
      have hterm (e : Option (Fin n) →₀ ℕ) : ψ.coeff e •
          MvPowerSeries.coeff m (e.prod fun s k ↦ a s ^ k) = if e = m then ψ.coeff m else 0 := by
        rcases lt_trichotomy (e none) N with he | heN | hgt
        · rw [ih (e none) he e rfl, zero_smul, ite_eq_right]; rintro rfl; omega
        · have h1 : MvPowerSeries.coeff m (e.prod fun s k ↦ a s ^ k) =
              if e = m then 1 else 0 := by
            have hdec : m = Finsupp.single none N + m.some.embDomain .some := by
              ext (_ | j) <;> simp [hm, Finsupp.some_apply]
            have hX : (e.some.prod fun i k ↦
                (MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin n)) R) ^ k) =
                MvPowerSeries.monomial (e.some.embDomain .some) 1 := by
              rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_option_index _ _
                (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
            have heqm : e.some = m.some ↔ e = m :=
              ⟨fun h ↦ by
                ext (_ | j)
                · exact heN.trans hm.symm
                · simpa [Finsupp.some_apply] using congrArg (fun f : Fin n →₀ ℕ ↦ f j) h,
               fun h ↦ congrArg Finsupp.some h⟩
            rw [Finsupp.prod_option_index e _ (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              ha_none, heN, MvPowerSeries.X_pow_eq]
            nth_rw 1 [hdec]; rw [MvPowerSeries.coeff_add_monomial_mul, one_mul, Finsupp.prod,
              coeff_prod_of_none_zero e.some.support (fun i _ m₀ hm₀ ↦
                coeff_pow_of_none_zero (ha_some i) (e.some i) m₀ hm₀) _
                (Finsupp.embDomain_some_none _)]
            change (e.some.prod fun i k ↦ (MvPowerSeries.X (some i) :
              MvPowerSeries (Option (Fin n)) R) ^ k).coeff (m.some.embDomain .some) = _
            rw [hX, MvPowerSeries.coeff_monomial]; by_cases h : e = m
            · simp [h, (heqm.mpr h).symm]
            · have hne : m.some ≠ e.some := fun h1 ↦ h (heqm.mp h1.symm); simp [h, hne]
          rw [h1]; split_ifs with h2 <;> [subst h2; simp]; simp
        · have h0 : MvPowerSeries.coeff m (e.prod fun s k ↦ a s ^ k) = 0 := by
            rw [Finsupp.prod_option_index e _ (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              ha_none, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, ite_eq_right]
            exact fun hle ↦ by
              have := hle none; simp only [Finsupp.single_eq_same, hm] at this; omega
          rw [h0, smul_zero, ite_eq_right]; rintro rfl; omega
      rw [← hm_sub]; symm
      rw [Finset.sum_eq_single m (fun e _ hem ↦ (hterm e).trans (ite_eq_right hem)) fun hm_not ↦
        by by_contra hne; exact hm_not ((Set.Finite.mem_toFinset
          (MvPowerSeries.coeff_subst_finite ha ψ m)).mpr (Function.mem_support.mpr hne))]
      exact (hterm m).trans (by simp)
  exact MvPowerSeries.ext fun m ↦ hzero (m none) m rfl

/-- **Left-Inverse Identity for Universal Formal Inverse** (`arXiv:2111.10739v1`, Lemma 1). -/
theorem subst_univFormalInverse_univDLinearPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (i : Fin n) :
    MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none)
      (fun j ↦ (univDLinearPoly d n j : MvPowerSeries (Option (Fin n)) (CoeffRing n))))
      (univFormalInverse d n i) = MvPowerSeries.X (some i) := by
  let f : Option (Fin n) → MvPowerSeries (Option (Fin n)) (CoeffRing n) := fun s ↦
    Option.elim s (MvPowerSeries.X none)
      fun j ↦ (univDLinearPoly d n j : MvPowerSeries (Option (Fin n)) (CoeffRing n))
  let g : Option (Fin n) → MvPowerSeries (Option (Fin n)) (CoeffRing n) :=
    fun s ↦ Option.elim s (MvPowerSeries.X none) (univFormalInverse d n)
  have hf := hasSubst_univDLinearPoly hd n; have hg := hasSubst_univFormalInverse d n
  have hcomp : (fun s ↦ MvPowerSeries.subst g (f s)) = MvPowerSeries.X := funext fun s ↦ by
    cases s with
    | none => simp [f, g, MvPowerSeries.subst_X hg]
    | some j => exact subst_univDLinearPoly_univFormalInverse hd n j
  have hsub : MvPowerSeries.subst g (MvPowerSeries.subst f (univFormalInverse d n i)) =
      MvPowerSeries.subst g
        (MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin n)) (CoeffRing n)) := by
    rw [MvPowerSeries.subst_comp_subst_apply hf hg, hcomp,
      MvPowerSeries.subst_self (R := CoeffRing n), id_eq, MvPowerSeries.subst_X hg]; rfl
  refine injective_subst_of_tCoeff_eq_X hg rfl (fun j m hm0 ↦ ?_) hsub
  rw [Option.elim_some, coeff_univFormalInverse]
  simp only [hd, hm0, dvd_zero, and_self, ↓reduceIte, Nat.zero_div, invHomog_zero]
  exact coeff_X_some_eq_coeff_X j hm0

end UniversalFormalInverse

/-! ### 3. Fern Factorization for Height $\ge 2$ Trees (DeFranco Lemma 2) -/
section FernFactorization

/-- The ideal in $R = \mathbb{Q}[a_{r,s}]$ generated by height-$2$ fern weights rooted at `i`. -/
noncomputable def fernIdeal (d n : ℕ) (i : Fin n) : Ideal (CoeffRing n) :=
  Ideal.span { c : CoeffRing n |
    ∃ (u₂ : Fin n) (ν : LevelLabeling d n 2), c = fernWeight d i u₂ ν }
/-- Definitional expansion of `Papers.arxiv_2111_10739.fernIdeal`. -/
theorem fernIdeal_def (d n : ℕ) (i : Fin n) : fernIdeal d n i = Ideal.span { c : CoeffRing n |
    ∃ (u₂ : Fin n) (ν : LevelLabeling d n 2), c = fernWeight d i u₂ ν } := by rfl
/-- Every height-$2$ fern weight rooted at `i` lies in `fernIdeal d n i`. -/
theorem fernWeight_mem_fernIdeal (d n : ℕ) (i u₂ : Fin n) (ν : LevelLabeling d n 2) :
    fernWeight d i u₂ ν ∈ fernIdeal d n i := Ideal.subset_span ⟨u₂, ν, rfl⟩

/-- Every $d$-regular plane tree with at least `2` internal vertices has height at least `2`. -/
theorem height_ge_two_of_numInternal_ge_two {d : ℕ} {T : DRegPlaneTree d}
    (hT : 2 ≤ T.numInternal) : 2 ≤ T.height := by
  by_contra hlt
  have := DRegPlaneTree.numInternal_le_one_of_height_le_one (T := T) (by omega); omega
/-- For `2 ≤ M`, every tree in `treesOfNumInternal d M` has height at least `2`. -/
theorem height_ge_two_of_mem_treesOfNumInternal {d M : ℕ} (hM : 2 ≤ M)
    {T : DRegPlaneTree d} (hT : T ∈ treesOfNumInternal d M) : 2 ≤ T.height :=
  height_ge_two_of_numInternal_ge_two ((mem_treesOfNumInternal_iff.mp hT).symm ▸ hM)

/-- Replace the root label of a tree vertex labeling. -/
def TreeLabeling.withRoot {d n : ℕ} :
    {T : DRegPlaneTree d} → Fin n → TreeLabeling n T → TreeLabeling n T
  | .leaf, u, _ => u | .node _, u, (_, sub) => (u, sub)
@[simp] theorem TreeLabeling.root_withRoot {d n : ℕ} {T : DRegPlaneTree d} (u : Fin n)
    (lam : TreeLabeling n T) : (lam.withRoot u).root = u := by cases T <;> rfl

/-- Relabel the root of the `r₁`-th child subtree of `lam : TreeLabeling n (.node ch)` to `u₁`. -/
def TreeLabeling.relabelChild {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    (r₁ : Fin d) (u₁ : Fin n) : TreeLabeling n (.node ch) → TreeLabeling n (.node ch)
  | (u, sub) => (u, fun r ↦ if r = r₁ then (sub r).withRoot u₁ else sub r)
/-- Relabeling a child subtree preserves the root label. -/
theorem TreeLabeling.root_relabelChild {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    (r₁ : Fin d) (u₁ : Fin n) (lam : TreeLabeling n (.node ch)) :
    (lam.relabelChild r₁ u₁).root = lam.root := by rcases lam with ⟨_, _⟩; rfl

/-- The fern equivalence class $K(T, \lambda)$ varying only the root of child `r₁`. -/
def fernEquivClass {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    (r₁ : Fin d) (lam : TreeLabeling n (.node ch)) : Finset (TreeLabeling n (.node ch)) :=
  Finset.univ.image (fun u₁ : Fin n ↦ lam.relabelChild r₁ u₁)
@[simp] theorem mem_fernEquivClass_iff {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    {r₁ : Fin d} {lam lam' : TreeLabeling n (.node ch)} :
    lam' ∈ fernEquivClass r₁ lam ↔ ∃ u₁ : Fin n, lam.relabelChild r₁ u₁ = lam' := by
  simp [fernEquivClass]

private def TreeLabeling.childRoot {d n : ℕ} {ch : Fin d → DRegPlaneTree d} (r : Fin d) :
    TreeLabeling n (.node ch) → Fin n | (_, sub) => (sub r).root
private lemma relabelChild_injective {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    (r₁ : Fin d) (lam : TreeLabeling n (.node ch)) :
    Function.Injective (fun u₁ : Fin n ↦ lam.relabelChild r₁ u₁) := fun _ _ h ↦ by
  rcases lam with ⟨_, _⟩
  simpa [TreeLabeling.relabelChild] using
    congrArg (fun l : TreeLabeling n (.node ch) ↦ (l.2 r₁).root) h
private lemma leafMonomial_withRoot_of_node {d n : ℕ} {T : DRegPlaneTree d}
    (hT : 1 ≤ T.height) (u : Fin n) (lam : TreeLabeling n T) :
    leafMonomial (lam.withRoot u) = leafMonomial lam := by
  cases T with | leaf => simp at hT | node _ => rfl

/-- Invariance of `leafMonomial` on `fernEquivClass r₁ lam` when `ch r₁` is an internal node. -/
theorem leafMonomial_of_mem_fernEquivClass {d n : ℕ} {ch : Fin d → DRegPlaneTree d}
    {r₁ : Fin d} (hr₁ : 1 ≤ (ch r₁).height) {lam lam' : TreeLabeling n (.node ch)}
    (hmem : lam' ∈ fernEquivClass r₁ lam) : leafMonomial lam' = leafMonomial lam := by
  obtain ⟨u₁, rfl⟩ := mem_fernEquivClass_iff.mp hmem; rcases lam with ⟨_, sub⟩
  simp only [TreeLabeling.relabelChild, leafMonomial_node]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  split_ifs with hr <;> [subst hr; rfl]; exact leafMonomial_withRoot_of_node hr₁ u₁ (sub r)

private lemma cast_treeWeight {d n : ℕ} {T₁ T₂ : DRegPlaneTree d} (h : T₁ = T₂)
    (lam : TreeLabeling n T₁) : treeWeight (h ▸ lam) = treeWeight lam := by cases h; rfl
private lemma cast_withRoot {d n : ℕ} {T₁ T₂ : DRegPlaneTree d} (h : T₁ = T₂) (u : Fin n)
    (lam : TreeLabeling n T₁) : h ▸ (lam.withRoot u) = (h ▸ lam).withRoot u := by cases h; rfl

/-- **Vertex-Labeling Equivalence-Class Fern Factorization** (DeFranco Lemma 2). -/
theorem sum_fernEquivClass_eq {d : ℕ} (hd : 1 ≤ d) {n : ℕ}
    {ch : Fin d → DRegPlaneTree d} (r₁ : Fin d) {ch₁ : Fin d → DRegPlaneTree d}
    (hch₁ : ch r₁ = .node ch₁) (lam : TreeLabeling n (.node ch)) :
    ∃ (u₂ : Fin n) (ν : LevelLabeling d n 2) (wRest : CoeffRing n),
      ∑ lam' ∈ fernEquivClass r₁ lam, MvPolynomial.C (treeWeight lam') * leafMonomial lam' =
        MvPolynomial.C (fernWeight d lam.root u₂ ν * wRest) * leafMonomial lam := by
  have hr₁_h : 1 ≤ (ch r₁).height := by rw [hch₁, DRegPlaneTree.height_node]; omega
  have hsum_eq : (∑ lam' ∈ fernEquivClass r₁ lam, MvPolynomial.C (treeWeight lam') *
      leafMonomial lam') = (∑ u₁ : Fin n,
        MvPolynomial.C (treeWeight (lam.relabelChild r₁ u₁))) * leafMonomial lam := by
    rw [fernEquivClass, Finset.sum_image (fun _ _ _ _ h ↦ relabelChild_injective r₁ lam h),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun u₁ _ ↦ by
      rw [leafMonomial_of_mem_fernEquivClass hr₁_h (mem_fernEquivClass_iff.mpr ⟨u₁, rfl⟩)]
  rcases lam with ⟨u₀, sub⟩
  let e : Fin ((d - 1) + 1) ≃ Fin d := ⟨Fin.cast (Nat.sub_add_cancel hd),
    Fin.cast (Nat.sub_add_cancel hd).symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  let r₁' := e.symm r₁; let r₂ : Fin d := ⟨0, hd⟩; let r₂' := e.symm r₂
  let sub₁ : TreeLabeling n (.node ch₁) := hch₁ ▸ sub r₁; let u₂ : Fin n := (sub₁.2 r₂).root
  let ν : LevelLabeling d n 2 := fun h k ↦
    if h.1 = 0 then (sub (e (r₁'.succAbove k))).root else (sub₁.2 (e (r₂'.succAbove k))).root
  let wRest : CoeffRing n := (∏ k : Fin (d - 1), treeWeight (sub (e (r₁'.succAbove k)))) *
    treeWeight (sub₁.2 r₂) * (∏ k : Fin (d - 1), treeWeight (sub₁.2 (e (r₂'.succAbove k))))
  refine ⟨u₂, ν, wRest, ?_⟩; rw [hsum_eq]
  have hwt (u₁ : Fin n) : treeWeight (TreeLabeling.relabelChild r₁ u₁ (u₀, sub)) =
      ((aVar u₀ u₁ * ∏ k : Fin (d - 1), aVar u₀ (ν 0 k)) *
        (aVar u₁ u₂ * ∏ k : Fin (d - 1), aVar u₁ (ν 1 k))) * wRest := by
    rw [TreeLabeling.relabelChild, treeWeight_node, ← Equiv.prod_comp e,
      Fin.prod_univ_succAbove _ r₁']
    have her₁ : e r₁' = r₁ := e.apply_symm_apply r₁
    have hcond (k : Fin (d - 1)) : (if e (r₁'.succAbove k) = r₁ then
        (sub (e (r₁'.succAbove k))).withRoot u₁ else sub (e (r₁'.succAbove k))) =
        sub (e (r₁'.succAbove k)) :=
      ite_eq_right fun h ↦ Fin.succAbove_ne r₁' k (e.injective (h.trans her₁.symm))
    have hdep (x : Fin d) (hx : x = r₁) :
        treeWeight ((sub x).withRoot u₁) = treeWeight ((sub r₁).withRoot u₁) := by subst hx; rfl
    simp only [her₁, ↓reduceIte, TreeLabeling.root_withRoot, hcond, hdep _ her₁,
      Finset.prod_mul_distrib]
    have hν₀ : (∏ k : Fin (d - 1), aVar u₀ (sub (e (r₁'.succAbove k))).root) =
        ∏ k : Fin (d - 1), aVar u₀ (ν 0 k) := Finset.prod_congr rfl fun k _ ↦ by simp [ν]
    have hsub₁_wt : treeWeight ((sub r₁).withRoot u₁) =
        (aVar u₁ u₂ * ∏ k : Fin (d - 1), aVar u₁ (ν 1 k)) * (treeWeight (sub₁.2 r₂) *
          ∏ k : Fin (d - 1), treeWeight (sub₁.2 (e (r₂'.succAbove k)))) := by
      rw [← cast_treeWeight hch₁ ((sub r₁).withRoot u₁), cast_withRoot hch₁ u₁ (sub r₁)]
      change treeWeight (T := .node ch₁) (u₁, sub₁.2) = _
      rw [treeWeight_node, ← Equiv.prod_comp e, Fin.prod_univ_succAbove _ r₂', e.apply_symm_apply,
        Finset.prod_mul_distrib]
      rw [show (∏ k : Fin (d - 1), aVar u₁ (sub₁.2 (e (r₂'.succAbove k))).root) =
        ∏ k : Fin (d - 1), aVar u₁ (ν 1 k) from Finset.prod_congr rfl fun k _ ↦ by simp [ν]]
      change (aVar u₁ u₂ * treeWeight (sub₁.2 r₂)) * _ = _; ring
    rw [hν₀, hsub₁_wt]; simp only [wRest]; ring
  change (∑ u₁ : Fin n, MvPolynomial.C (treeWeight (TreeLabeling.relabelChild r₁ u₁ (u₀, sub)))) *
    _ = MvPolynomial.C (fernWeight d u₀ u₂ ν * wRest) * _
  rw [← map_sum]; congr 2; simp_rw [hwt, ← Finset.sum_mul, ← fernWeight_two d u₀ u₂ ν]

private lemma exists_child_height_ge_one {d : ℕ} {ch : Fin d → DRegPlaneTree d}
    (hT : 2 ≤ (DRegPlaneTree.node ch).height) : ∃ r₁ : Fin d, 1 ≤ (ch r₁).height := by
  rw [DRegPlaneTree.height_node] at hT; by_contra hnot; push Not at hnot
  have := Finset.sup_le (s := (Finset.univ : Finset (Fin d))) fun r _ ↦ Nat.le_of_lt_succ (hnot r)
  omega
private lemma withRoot_root {d n : ℕ} {T : DRegPlaneTree d} (lam : TreeLabeling n T) :
    lam.withRoot lam.root = lam := by cases T <;> rfl
private lemma relabelChild_relabelChild {d n : ℕ} {ch : Fin d → DRegPlaneTree d} (r₁ : Fin d)
    (u₁ u₂ : Fin n) (lam : TreeLabeling n (.node ch)) :
    (lam.relabelChild r₁ u₁).relabelChild r₁ u₂ = lam.relabelChild r₁ u₂ := by
  have hww {T : DRegPlaneTree d} (l : TreeLabeling n T) :
      (l.withRoot u₁).withRoot u₂ = l.withRoot u₂ := by cases T <;> rfl
  rcases lam with ⟨u, sub⟩; simp only [TreeLabeling.relabelChild]; congr 1; funext r
  split_ifs <;> [exact hww _; rfl]
private lemma relabelChild_self {d n : ℕ} {ch : Fin d → DRegPlaneTree d} (r₁ : Fin d)
    (lam : TreeLabeling n (.node ch)) : lam.relabelChild r₁ (lam.childRoot r₁) = lam := by
  rcases lam with ⟨u, sub⟩; simp only [TreeLabeling.relabelChild, TreeLabeling.childRoot]
  congr 1; funext r; split_ifs with hr <;> [subst hr; rfl]; exact withRoot_root _

/-- Direct polynomial fern factorization of `treePoly d n T i` when `1 ≤ d` and `2 ≤ T.height`
(DeFranco Lemma 2). -/
theorem treePoly_eq_sum_fernWeight_mul {d n : ℕ} (hd : 1 ≤ d) {T : DRegPlaneTree d}
    (hT : 2 ≤ T.height) (i : Fin n) :
    ∃ (P : Fin n → LevelLabeling d n 2 → MvPolynomial (Fin n) (CoeffRing n)),
      treePoly d n T i = ∑ u₂ : Fin n, ∑ ν : LevelLabeling d n 2,
        MvPolynomial.C (fernWeight d i u₂ ν) * P u₂ ν := by
  classical
  cases T with | leaf => simp at hT | node ch =>
    obtain ⟨r₁, hr₁⟩ := exists_child_height_ge_one hT
    obtain ⟨ch₁, hch₁⟩ : ∃ ch₁, ch r₁ = .node ch₁ := by
      cases hc : ch r₁ with | leaf => rw [hc] at hr₁; simp at hr₁ | node ch₁ => exact ⟨ch₁, rfl⟩
    let S₀ : Finset (TreeLabeling n (.node ch)) :=
      Finset.univ.filter fun lam ↦ lam.root = i ∧ lam.childRoot r₁ = i
    let g (lam : TreeLabeling n (.node ch)) := lam.relabelChild r₁ i
    have hg_mem : ∀ lam ∈ Finset.univ.filter (fun l : TreeLabeling n (.node ch) ↦ l.root = i),
        g lam ∈ S₀ := fun lam hlam ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (lam.root_relabelChild r₁ i).trans (Finset.mem_filter.mp hlam).2,
        by rcases lam with ⟨u, sub⟩; simp [g, TreeLabeling.relabelChild, TreeLabeling.childRoot]⟩
    have hfib (lam₀ : TreeLabeling n (.node ch)) (h₀ : lam₀ ∈ S₀) :
        (Finset.univ.filter fun l : TreeLabeling n (.node ch) ↦ l.root = i).filter
          (fun l ↦ g l = lam₀) = fernEquivClass r₁ lam₀ := by
      obtain ⟨-, hroot, hr1⟩ := Finset.mem_filter.mp h₀; ext lam'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fernEquivClass_iff]
      refine ⟨fun ⟨_, h⟩ ↦ ⟨lam'.childRoot r₁, by
          dsimp only [g] at h; rw [← h, relabelChild_relabelChild, relabelChild_self]⟩,
        fun ⟨u₁, h⟩ ↦ ⟨h ▸ (lam₀.root_relabelChild r₁ u₁).trans hroot, by
          subst h; dsimp only [g]; rw [relabelChild_relabelChild]
          nth_rw 2 [← relabelChild_self r₁ lam₀]; rw [hr1]⟩⟩
    have hfact (lam₀ : TreeLabeling n (.node ch)) (h₀ : lam₀ ∈ S₀) :
        ∃ (u₂ : Fin n) (ν : LevelLabeling d n 2) (wRest : CoeffRing n),
        ∑ lam' ∈ fernEquivClass r₁ lam₀, MvPolynomial.C (treeWeight lam') * leafMonomial lam' =
          MvPolynomial.C (fernWeight d i u₂ ν * wRest) * leafMonomial lam₀ :=
      (Finset.mem_filter.mp h₀).2.1 ▸ sum_fernEquivClass_eq hd r₁ hch₁ lam₀
    choose u2_of ν_of w_of h_of using hfact
    refine ⟨fun u₂ ν ↦ ∑ lam₀ ∈ S₀.attach, if u2_of lam₀.1 lam₀.2 = u₂ ∧ ν_of lam₀.1 lam₀.2 = ν
        then MvPolynomial.C (w_of lam₀.1 lam₀.2) * leafMonomial lam₀.1 else 0, ?_⟩
    rw [treePoly_eq_sum_treeLabeling, ← Finset.sum_fiberwise_of_maps_to hg_mem,
      Finset.sum_congr rfl fun lam₀ h₀ ↦ by rw [hfib lam₀ h₀], ← Finset.sum_attach S₀]
    have hstep : (∑ lam₀ ∈ S₀.attach, ∑ lam' ∈ fernEquivClass r₁ lam₀.1,
          MvPolynomial.C (treeWeight lam') * leafMonomial lam') =
        ∑ lam₀ ∈ S₀.attach, ∑ u₂ : Fin n, ∑ ν : LevelLabeling d n 2,
          MvPolynomial.C (fernWeight d i u₂ ν) *
            (if u2_of lam₀.1 lam₀.2 = u₂ ∧ ν_of lam₀.1 lam₀.2 = ν
              then MvPolynomial.C (w_of lam₀.1 lam₀.2) * leafMonomial lam₀.1 else 0) :=
      Finset.sum_congr rfl fun lam₀ _ ↦ by
        rw [h_of lam₀.1 lam₀.2, map_mul, mul_assoc,
          Fintype.sum_eq_single (u2_of lam₀.1 lam₀.2) fun u hu ↦ by simp [Ne.symm hu],
          Fintype.sum_eq_single (ν_of lam₀.1 lam₀.2) fun ν hν ↦ by simp [Ne.symm hν]]; simp
    rw [hstep, Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Fern Ideal Membership for Tree Polynomials** (DeFranco Lemma 2). -/
theorem coeff_treePoly_mem_fernSpan {d n : ℕ} (hd : 1 ≤ d) {T : DRegPlaneTree d}
    (hT : 2 ≤ T.height) (i : Fin n) (α : Fin n →₀ ℕ) :
    (treePoly d n T i).coeff α ∈ fernIdeal d n i := by
  obtain ⟨P, hP⟩ := treePoly_eq_sum_fernWeight_mul hd hT i
  rw [hP, MvPolynomial.coeff_sum]; refine Submodule.sum_mem _ fun u₂ _ ↦ ?_
  rw [MvPolynomial.coeff_sum]; exact Submodule.sum_mem _ fun ν _ ↦ by
    rw [MvPolynomial.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (fernWeight_mem_fernIdeal d n i u₂ ν)

/-- **Fern Ideal Membership for Higher Inverse Components** (DeFranco Lemma 2). -/
theorem coeff_invHomog_mem_fernSpan {d n M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (i : Fin n) (α : Fin n →₀ ℕ) : (invHomog d n M i).coeff α ∈ fernIdeal d n i := by
  rw [invHomog_def, MvPolynomial.coeff_sum]
  exact Submodule.sum_mem _ fun T hT ↦
    coeff_treePoly_mem_fernSpan hd (height_ge_two_of_mem_treesOfNumInternal hM hT) i α

end FernFactorization

/-! ### 4. Specialization Bridge to Any $\mathbb{Q}$-Algebra `K` -/
section SpecializationBridge

/-- The truncated degree-$1$ (in $t^d$) candidate polynomial inverse of `dLinearPoly d t A`. -/
noncomputable def dLinearPolyTruncInv {K : Type*} [CommRing K] [Algebra ℚ K]
    (d : ℕ) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) : Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ ∑ M ∈ Finset.range 2, (t ^ (d * M)) • (invHomog d n M i).map (evalMatrix A).toRingHom
/-- Definitional expansion of `Papers.arxiv_2111_10739.dLinearPolyTruncInv`. -/
theorem dLinearPolyTruncInv_def {K : Type*} [CommRing K] [Algebra ℚ K]
    (d : ℕ) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) :
    dLinearPolyTruncInv d t A = fun i ↦ ∑ M ∈ Finset.range 2,
      (t ^ (d * M)) • (invHomog d n M i).map (evalMatrix A).toRingHom := by rfl
@[simp, grind =] theorem dLinearPolyTruncInv_apply {K : Type*} [CommRing K] [Algebra ℚ K]
    (d : ℕ) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    dLinearPolyTruncInv d t A i = ∑ M ∈ Finset.range 2,
      (t ^ (d * M)) • (invHomog d n M i).map (evalMatrix A).toRingHom := by rfl
/-- Explicit two-term expansion `X i + t^d • (invHomog d n 1 i).map (evalMatrix A)`. -/
theorem dLinearPolyTruncInv_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    (d : ℕ) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    dLinearPolyTruncInv d t A i =
      MvPolynomial.X i + t ^ d • (invHomog d n 1 i).map (evalMatrix A).toRingHom := by
  rw [dLinearPolyTruncInv_apply, Finset.sum_range_succ, Finset.sum_range_one]; simp
/-- The constant term of `dLinearPolyTruncInv d t A i` is `0` (`1 ≤ d`). -/
theorem coeff_zero_dLinearPolyTruncInv {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (dLinearPolyTruncInv d t A i).coeff 0 = 0 := by
  simp [MvPolynomial.coeff_map, coeff_zero_invHomog hd]

/-- Vanishing of `evalMatrix A` on height-$2$ fern weights implies vanishing of higher
specialized components `(invHomog d n M i).map (evalMatrix A)` (`M ≥ 2`). -/
theorem invHomog_map_evalMatrix_eq_zero_of_fernWeight_eq_zero {K : Type*} [CommRing K]
    [Algebra ℚ K] {d : ℕ} (hd : 1 ≤ d) {n M : ℕ} (hM : 2 ≤ M) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n)
    (hfern : ∀ (u₂ : Fin n) (ν : LevelLabeling d n 2), evalMatrix A (fernWeight d i u₂ ν) = 0) :
    (invHomog d n M i).map (evalMatrix A).toRingHom = 0 := by
  have hker : fernIdeal d n i ≤ RingHom.ker (evalMatrix A).toRingHom := by
    rw [fernIdeal_def, Ideal.span_le]; rintro _ ⟨u₂, ν, rfl⟩; exact hfern u₂ ν
  ext α; rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
  exact hker (coeff_invHomog_mem_fernSpan hd hM i α)

private lemma coeff_rename_some {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (u : Option (Fin n) →₀ ℕ) :
    (MvPolynomial.rename some p).coeff u = if u none = 0 then p.coeff u.some else 0 := by
  classical
  split_ifs with hu0
  · nth_rw 1 [show u = u.some.embDomain .some by ext (_ | j) <;> simp [hu0, Finsupp.some_apply]]
    exact MvPolynomial.coeff_rename_embDomain .some p u.some
  · refine MvPolynomial.coeff_rename_eq_zero some p u fun v hv ↦ False.elim (hu0 ?_)
    have h0 := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f none) hv
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h0; exact h0.symm

private lemma coe_aeval_mvPolynomial {σ τ R : Type*} [CommRing R] (g : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : (MvPolynomial.aeval g p : MvPowerSeries τ R) =
      MvPolynomial.aeval (fun s ↦ (g s : MvPowerSeries τ R)) p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.algebraMap_eq, MvPowerSeries.c_eq_algebraMap]
  | add _ _ hp hq =>
    rw [map_add, map_add, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_add,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, map_mul, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, hp]

private lemma univFormalInverse_map_evalMatrix_eq_coe {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0)
    (i : Fin n) :
    (univFormalInverse d n i).map (evalMatrix A).toRingHom =
      ((∑ M ∈ Finset.range 2, MvPolynomial.X none ^ (d * M) *
          MvPolynomial.rename some ((invHomog d n M i).map (evalMatrix A).toRingHom) :
          MvPolynomial (Option (Fin n)) K) : MvPowerSeries (Option (Fin n)) K) := by
  classical
  apply MvPowerSeries.ext; intro m
  rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, coeff_univFormalInverse,
    MvPolynomial.coeff_sum]
  have hpoly (M : ℕ) (p : MvPolynomial (Fin n) K) : (MvPolynomial.X none ^ (d * M) *
      MvPolynomial.rename some p).coeff m = if m none = d * M then p.coeff m.some else 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    by_cases hmn : m none = d * M
    · have hle : Finsupp.single none (d * M) ≤ m := fun s ↦ by cases s <;> simp [hmn]
      let m' := m - Finsupp.single none (d * M)
      have hsub0 : m' none = 0 := by simp [m', hmn]
      have hsub_some : m'.some = m.some := by ext j; simp [m', Finsupp.some_apply]
      simp only [hle, hmn, ↓reduceIte, one_mul, coeff_rename_some]
      change (if m' none = 0 then p.coeff m'.some else 0) = p.coeff m.some
      simp only [hsub0, ↓reduceIte, hsub_some]
    · simp only [hmn, ↓reduceIte]; split_ifs with hle
      · rw [coeff_rename_some, ite_eq_right, mul_zero]; intro hsub0
        have := hle none; simp only [Finsupp.single_eq_same] at this
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hsub0; omega
      · rfl
  simp_rw [hpoly]; by_cases hdvd : d ∣ m none
  · simp only [hd, hdvd, and_self, ↓reduceIte]
    set M₀ := m none / d; have hm_eq : m none = d * M₀ := (Nat.mul_div_cancel' hdvd).symm
    by_cases hM₀ : M₀ < 2
    · rw [Finset.sum_eq_single M₀ (fun M _ hne ↦ ite_eq_right fun hdm ↦
          absurd (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hdm.symm.trans hm_eq)) hne)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hM₀) hnot)]; simp [hm_eq, MvPolynomial.coeff_map]
    · rw [← MvPolynomial.coeff_map, hvan i M₀ (Nat.le_of_not_lt hM₀)]
      simp only [AddMonoidAlgebra.coeff_zero]; symm
      refine Finset.sum_eq_zero fun M hM ↦ ite_eq_right fun hdm ↦ by
        have := Finset.mem_range.mp hM
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (hdm.symm.trans hm_eq); omega
  · simp only [hdvd, and_false, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun M _ ↦ ite_eq_right fun hdm ↦ absurd ⟨M, hdm⟩ hdvd

private noncomputable def evalTAlgHom {K : Type*} [CommRing K] (n : ℕ) (t : K) :
    MvPolynomial (Option (Fin n)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun o ↦ Option.elim o (MvPolynomial.C t) MvPolynomial.X
private lemma evalTAlgHom_map_univDLinearPoly {K : Type*} [CommRing K] [Algebra ℚ K]
    (d n : ℕ) (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : evalTAlgHom n t
      ((univDLinearPoly d n i).map (evalMatrix A).toRingHom) = dLinearPoly d t A i := by
  rw [univDLinearPoly_apply, dLinearPoly_apply]
  simp [evalTAlgHom, AlgHom.toRingHom_eq_coe, MvPolynomial.algebraMap_eq]
private lemma evalTAlgHom_truncInv {K : Type*} [CommRing K] [Algebra ℚ K]
    (d n : ℕ) (t : K) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    evalTAlgHom n t (∑ M ∈ Finset.range 2, MvPolynomial.X none ^ (d * M) *
        MvPolynomial.rename some ((invHomog d n M i).map (evalMatrix A).toRingHom)) =
      dLinearPolyTruncInv d t A i := by
  rw [map_sum, dLinearPolyTruncInv_apply]; refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [map_mul, map_pow, evalTAlgHom, MvPolynomial.aeval_X, Option.elim_none, ← MvPolynomial.C_pow,
    MvPolynomial.aeval_rename, show (fun o ↦ Option.elim o (MvPolynomial.C t)
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ∘ some = MvPolynomial.X from rfl,
    MvPolynomial.aeval_X_left_apply, MvPolynomial.smul_eq_C_mul]
private lemma aeval_eq_X_of_map_subst {R K : Type*} [CommRing R] [CommRing K] {n : ℕ}
    (hmap : R →+* K) {φ : Fin n → MvPowerSeries (Option (Fin n)) R}
    (ha : MvPowerSeries.HasSubst (fun s ↦ Option.elim s (MvPowerSeries.X none) φ))
    {Q : Fin n → MvPolynomial (Option (Fin n)) K}
    (hQ : ∀ j, (φ j).map hmap = (Q j : MvPowerSeries (Option (Fin n)) K))
    {Ψ : MvPowerSeries (Option (Fin n)) R} {p : MvPolynomial (Option (Fin n)) K}
    (hp : Ψ.map hmap = (p : MvPowerSeries (Option (Fin n)) K)) {i : Fin n}
    (hsub : MvPowerSeries.subst (fun s ↦ Option.elim s (MvPowerSeries.X none) φ) Ψ =
      MvPowerSeries.X (some i)) : MvPolynomial.aeval
      (fun s ↦ Option.elim s (MvPolynomial.X none) Q) p = MvPolynomial.X (some i) := by
  have h1 := congrArg (MvPowerSeries.map hmap) hsub
  rw [MvPowerSeries.map_subst ha, hp, MvPowerSeries.map_X] at h1
  have hm : (fun s ↦ (Option.elim s (MvPowerSeries.X none) φ).map hmap) = fun s ↦
      ((Option.elim s (MvPolynomial.X none) Q : MvPolynomial _ K) : MvPowerSeries _ K) :=
    funext fun s ↦ by cases s <;> simp [hQ]
  rw [hm, MvPowerSeries.subst_coe, ← coe_aeval_mvPolynomial, ← MvPolynomial.coe_X] at h1
  exact MvPolynomial.coe_injective (Option (Fin n)) K h1

/-- **Polynomial Invertibility from Vanishing of Higher Inverse Components**. -/
theorem isPolyInverse_dLinearPoly_of_invHomog_map_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0) :
    MvPolynomial.IsPolyInverse (dLinearPoly d t A) (dLinearPolyTruncInv d t A) := by
  let P_t : Fin n → MvPolynomial (Option (Fin n)) K :=
    fun i ↦ (univDLinearPoly d n i).map (evalMatrix A).toRingHom
  let Q_t : Fin n → MvPolynomial (Option (Fin n)) K := fun i ↦ ∑ M ∈ Finset.range 2,
    MvPolynomial.X none ^ (d * M) *
      MvPolynomial.rename some ((invHomog d n M i).map (evalMatrix A).toRingHom)
  have hQ_coe := univFormalInverse_map_evalMatrix_eq_coe hd A hvan
  have hP_coe (i : Fin n) : ((univDLinearPoly d n i :
      MvPowerSeries (Option (Fin n)) (CoeffRing n))).map (evalMatrix A).toRingHom =
      (P_t i : MvPowerSeries (Option (Fin n)) K) := by
    ext m; rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
      ← MvPolynomial.coeff_map]
  have hQP (i : Fin n) := aeval_eq_X_of_map_subst (evalMatrix A).toRingHom
    (hasSubst_univFormalInverse d n) hQ_coe (hP_coe i)
    (subst_univDLinearPoly_univFormalInverse hd n i)
  have hPQ (i : Fin n) := aeval_eq_X_of_map_subst (evalMatrix A).toRingHom
    (hasSubst_univDLinearPoly hd n) hP_coe (hQ_coe i)
    (subst_univFormalInverse_univDLinearPoly hd n i)
  have hX (j : Fin n) : evalTAlgHom n t (MvPolynomial.X (some j)) = MvPolynomial.X j := by
    simp [evalTAlgHom]
  have hev (R_t : Fin n → MvPolynomial (Option (Fin n)) K) (r_t : Fin n → MvPolynomial (Fin n) K)
      (hR : ∀ j, evalTAlgHom n t (R_t j) = r_t j) : (evalTAlgHom n t).comp
      (MvPolynomial.aeval fun s ↦ Option.elim s (MvPolynomial.X none) R_t) =
      (MvPolynomial.aeval r_t).comp (evalTAlgHom n t) :=
    MvPolynomial.algHom_ext fun s ↦ by
      cases s with
      | none => simp [evalTAlgHom]
      | some j => simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Option.elim_some, hX, hR]
  rw [MvPolynomial.isPolyInverse_def]; refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hc := AlgHom.congr_fun (hev P_t (dLinearPoly d t A)
      (evalTAlgHom_map_univDLinearPoly d n t A)) (Q_t i)
    rw [MvPolynomial.compPoly_apply, ← evalTAlgHom_truncInv d n t A i, ← AlgHom.comp_apply, ← hc,
      AlgHom.comp_apply, congrArg (evalTAlgHom n t) (hPQ i), hX]
  · have hc := AlgHom.congr_fun (hev Q_t (dLinearPolyTruncInv d t A)
      (evalTAlgHom_truncInv d n t A)) (P_t i)
    rw [MvPolynomial.compPoly_apply, ← evalTAlgHom_map_univDLinearPoly d n t A i,
      ← AlgHom.comp_apply, ← hc, AlgHom.comp_apply, congrArg (evalTAlgHom n t) (hQP i), hX]

/-- **Polynomial Invertibility from Fern-Weight Vanishing** over any $\mathbb{Q}$-algebra `K`. -/
theorem isPolyInverse_dLinearPoly_of_fernWeight_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hfern : ∀ (i u₂ : Fin n) (ν : LevelLabeling d n 2), evalMatrix A (fernWeight d i u₂ ν) = 0) :
    MvPolynomial.IsPolyInverse (dLinearPoly d t A) (dLinearPolyTruncInv d t A) :=
  isPolyInverse_dLinearPoly_of_invHomog_map_eq_zero hd t A fun i _ hM ↦
    invHomog_map_evalMatrix_eq_zero_of_fernWeight_eq_zero hd hM A i (hfern i)

/-- Vanishing higher inverse components yield right formal inverse `dLinearPolyTruncInv`. -/
theorem subst_dLinearPoly_dLinearPolyTruncInv {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0)
    (i : Fin n) :
    MvPowerSeries.subst (fun j ↦ (dLinearPolyTruncInv d t A j : MvPowerSeries (Fin n) K))
      (dLinearPoly d t A i : MvPowerSeries (Fin n) K) = MvPowerSeries.X i := by
  have h := congrFun ((MvPolynomial.isPolyInverse_def _ _).mp
    (isPolyInverse_dLinearPoly_of_invHomog_map_eq_zero hd t A hvan)).2 i
  rw [MvPolynomial.compPoly_apply] at h
  rw [MvPowerSeries.subst_coe, ← coe_aeval_mvPolynomial, h, MvPolynomial.coe_X]

/-- Vanishing higher inverse components yield left formal inverse `dLinearPolyTruncInv`. -/
theorem subst_dLinearPolyTruncInv_dLinearPoly {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0)
    (i : Fin n) :
    MvPowerSeries.subst (fun j ↦ (dLinearPoly d t A j : MvPowerSeries (Fin n) K))
      (dLinearPolyTruncInv d t A i : MvPowerSeries (Fin n) K) = MvPowerSeries.X i := by
  have h := congrFun ((MvPolynomial.isPolyInverse_def _ _).mp
    (isPolyInverse_dLinearPoly_of_invHomog_map_eq_zero hd t A hvan)).1 i
  rw [MvPolynomial.compPoly_apply] at h
  rw [MvPowerSeries.subst_coe, ← coe_aeval_mvPolynomial, h, MvPolynomial.coe_X]

private lemma hasSubst_dLinearPoly {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d) {n : ℕ}
    (t : K) (A : Matrix (Fin n) (Fin n) K) :
    MvPowerSeries.HasSubst (fun j ↦ (dLinearPoly d t A j : MvPowerSeries (Fin n) K)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, dLinearPoly_apply]; simp [zero_pow (by omega : d ≠ 0)]

/-- For `2 ≤ d`, formal power series right inverses of `dLinearPoly d t A` with zero constant
term are unique. -/
theorem eq_of_subst_dLinearPoly_eq {K : Type*} [CommRing K] {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) {g₁ g₂ : Fin n → MvPowerSeries (Fin n) K}
    (hg₁ : ∀ i, MvPowerSeries.constantCoeff (g₁ i) = 0)
    (hg₂ : ∀ i, MvPowerSeries.constantCoeff (g₂ i) = 0)
    (h₁ : ∀ i, MvPowerSeries.subst g₁ (dLinearPoly d t A i : MvPowerSeries (Fin n) K) =
      MvPowerSeries.X i)
    (h₂ : ∀ i, MvPowerSeries.subst g₂ (dLinearPoly d t A i : MvPowerSeries (Fin n) K) =
      MvPowerSeries.X i) : g₁ = g₂ := by
  classical
  have hrel (g : Fin n → MvPowerSeries (Fin n) K)
      (h : ∀ i, MvPowerSeries.subst g (dLinearPoly d t A i : MvPowerSeries (Fin n) K) =
        MvPowerSeries.X i) (i : Fin n) : g i = MvPowerSeries.X i +
      (MvPowerSeries.C t * ∑ j : Fin n, MvPowerSeries.C (A i j) * g j) ^ d := by
    have hi := h i; rw [MvPowerSeries.subst_coe, dLinearPoly_apply] at hi
    simp only [map_sub, map_pow, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      ← MvPowerSeries.c_eq_algebraMap] at hi; rwa [sub_eq_iff_eq_add] at hi
  have hcoeff : ∀ k : ℕ, ∀ α : Fin n →₀ ℕ, α.degree = k →
      ∀ i, (g₁ i).coeff α = (g₂ i).coeff α := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hα i; by_cases hk0 : k = 0
      · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (hα.trans hk0); subst hα0
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using (hg₁ i).trans (hg₂ i).symm
      · rw [hrel g₁ h₁ i, hrel g₂ h₂ i, map_add, map_add]; congr 1
        rw [MvPowerSeries.coeff_pow, MvPowerSeries.coeff_pow]
        refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_finsuppAntidiag] at hl
        by_cases hex0 : ∃ r ∈ Finset.range d, l r = 0
        · obtain ⟨r, hr, hr0⟩ := hex0
          have hz (g : Fin n → MvPowerSeries (Fin n) K)
              (hg : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) : MvPowerSeries.coeff (l r)
              (MvPowerSeries.C t * ∑ j : Fin n, MvPowerSeries.C (A i j) * g j) = 0 := by
            rw [hr0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [hg]
          rw [Finset.prod_eq_zero hr (hz g₁ hg₁), Finset.prod_eq_zero hr (hz g₂ hg₂)]
        · push Not at hex0; refine Finset.prod_congr rfl fun r hr ↦ ?_
          obtain ⟨r', hr', hne⟩ : ∃ r' ∈ Finset.range d, r' ≠ r :=
            if hr0 : r = 0 then ⟨1, Finset.mem_range.mpr (by omega), by omega⟩
            else ⟨0, Finset.mem_range.mpr (by omega), Ne.symm hr0⟩
          have hpos : 1 ≤ (l r').degree :=
            Nat.pos_of_ne_zero fun h0 ↦ hex0 r' hr' ((Finsupp.degree_eq_zero_iff (l r')).mp h0)
          have hle : l r + l r' ≤ ∑ s ∈ Finset.range d, l s := by
            rw [← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase
              ((Finset.range d).erase r) l (Finset.mem_erase.mpr ⟨hne, hr'⟩)]
            exact add_le_add_right le_self_add (l r)
          have hdeg : (l r).degree + (l r').degree ≤ α.degree := by
            rw [hl.1] at hle; simpa [map_add] using Finsupp.degree_mono hle
          simp only [MvPowerSeries.coeff_C_mul, map_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (l r).degree (by omega) (l r) rfl j]
  funext i; exact MvPowerSeries.ext fun α ↦ hcoeff α.degree α rfl i

/-- Under vanishing of higher inverse components, `dLinearPolyTruncInv d t A` is the unique
formal power series right inverse of `dLinearPoly d t A` with zero constant term (`1 ≤ d`). -/
theorem eq_dLinearPolyTruncInv_of_subst_dLinearPoly_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0)
    {g : Fin n → MvPowerSeries (Fin n) K} (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (hsubst : ∀ i, MvPowerSeries.subst g (dLinearPoly d t A i : MvPowerSeries (Fin n) K) =
      MvPowerSeries.X i) :
    g = fun i ↦ (dLinearPolyTruncInv d t A i : MvPowerSeries (Fin n) K) := by
  have hg := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hp := hasSubst_dLinearPoly hd t A; funext i
  have h1 : g i = MvPowerSeries.subst g (MvPowerSeries.X i : MvPowerSeries (Fin n) K) :=
    (MvPowerSeries.subst_X hg i).symm
  rw [h1, ← subst_dLinearPolyTruncInv_dLinearPoly hd t A hvan i,
    MvPowerSeries.subst_comp_subst_apply hp hg]; simp_rw [hsubst]
  rw [MvPowerSeries.subst_self (R := K)]; rfl

/-- Under vanishing of higher inverse components, `dLinearPolyTruncInv d t A` is the unique
formal power series left inverse of `dLinearPoly d t A` (`1 ≤ d`). -/
theorem eq_dLinearPolyTruncInv_of_subst_eq {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K)
    (hvan : ∀ i : Fin n, ∀ M ≥ 2, (invHomog d n M i).map (evalMatrix A).toRingHom = 0)
    {g : Fin n → MvPowerSeries (Fin n) K}
    (hsubst : ∀ i, MvPowerSeries.subst (fun j ↦ (dLinearPoly d t A j : MvPowerSeries (Fin n) K))
      (g i) = MvPowerSeries.X i) :
    g = fun i ↦ (dLinearPolyTruncInv d t A i : MvPowerSeries (Fin n) K) := by
  have hp := hasSubst_dLinearPoly hd t A
  have hq : MvPowerSeries.HasSubst
      (fun j ↦ (dLinearPolyTruncInv d t A j : MvPowerSeries (Fin n) K)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        coeff_zero_dLinearPolyTruncInv hd]
  funext i
  have h1 : g i = MvPowerSeries.subst (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)
      (g i) := by rw [MvPowerSeries.subst_self]; rfl
  rw [h1, show (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) = fun j ↦ MvPowerSeries.subst
    (fun k ↦ (dLinearPolyTruncInv d t A k : MvPowerSeries (Fin n) K))
    (dLinearPoly d t A j : MvPowerSeries (Fin n) K) from
    (funext (subst_dLinearPoly_dLinearPolyTruncInv hd t A hvan)).symm,
    ← MvPowerSeries.subst_comp_subst_apply hp hq, hsubst i, MvPowerSeries.subst_X hq]

end SpecializationBridge
end Papers.arxiv_2111_10739
