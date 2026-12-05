module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Papers.arxiv_2109_12620.Defs

/-!
# Möbius Function of Monotone Chain Posets and $n$-Slices

This module formalizes the poset-theoretic Möbius inversion results of Section 4 (lines 775–778
and 825–870) of Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), proved under
standard Lean axioms:

- Recalled defining properties of the integer-valued Möbius function $\mu_{\mathcal{X}}$
  (`IncidenceAlgebra.mu ℤ`) of a finite or locally finite poset $(\mathcal{X}, \le)$: diagonal
  normalization $\mu_{\mathcal{X}}(x, x) = 1$, vanishing $\mu_{\mathcal{X}}(x, y) = 0$ for
  $x \nleq y$, and interval cancellation $\sum_{t \in [x, y]} \mu_{\mathcal{X}}(x, t) = 0$ (as
  well as $\sum_{t \le y} \mu_{\mathcal{X}}(x, t) = 0$ on finite posets) for $x < y$.
- The poset $\Pi_n(\mathcal{X})$ (`PiChain n X := Fin (n + 1) →o X`) of monotone chains
  $x_0 \le x_1 \le \dots \le x_n$ in $(\mathcal{X}, \le)$ ordered coordinatewise, its scoped
  finiteness and locally finite order instances, and the alternating chain interleaving predicate
  `IsInterleavedChain x y` capturing $x_0 \le y_0 \le x_1 \le y_1 \le \dots \le x_n \le y_n$.
- The product formula for the Möbius function $\mu_{\Pi}$ of $\Pi_n(\mathcal{X})$ in terms of
  $\mu_{\mathcal{X}}$, proved inductively via the interval factorization over $\mathcal{P}_n$ and
  $\mathcal{P}'_{n-1}$ and uniqueness of inverses in the incidence algebra.
- Specialization to the poset $\Pi_n(G)$ (`Slice n G`) of $n$-slices of a finite group $G$ in
  terms of the subgroup-lattice Möbius function on `Subgroup G`.

## Main declarations

- `Papers.arxiv_2109_12620.PiChain`, `Papers.arxiv_2109_12620.IsInterleavedChain`:
  monotone $(n + 1)$-chains $\Pi_n(\mathcal{X})$ and the alternating interleaving relation
  $x_0 \le y_0 \le x_1 \le y_1 \le \dots \le x_n \le y_n$.
- `Papers.arxiv_2109_12620.instFiniteOrderHom`,
  `Papers.arxiv_2109_12620.instLocallyFiniteOrderOrderHom`,
  `Papers.arxiv_2109_12620.instFiniteSubgroup`,
  `Papers.arxiv_2109_12620.instLocallyFiniteOrderSubgroup`,
  `Papers.arxiv_2109_12620.locallyFiniteOrderOfFinite`:
  finiteness and locally finite order structures on monotone chains and subgroup lattices.
- `Papers.arxiv_2109_12620.mu_apply_self`, `Papers.arxiv_2109_12620.mu_eq_zero_of_not_le`,
  `Papers.arxiv_2109_12620.sum_Icc_mu_eq_zero_of_lt`,
  `Papers.arxiv_2109_12620.sum_le_mu_eq_zero_of_lt`:
  defining properties of $\mu_{\mathcal{X}}$.
- `Papers.arxiv_2109_12620.mu_orderHom_eq`, `Papers.arxiv_2109_12620.chainMobius_eq`:
  product formula for the Möbius function of $\Pi_n(\mathcal{X})$.
- `Papers.arxiv_2109_12620.mu_slice_eq`:
  specialization of the chain Möbius formula to $n$-slices $\bar{\mathcal{T}}, \bar{\mathcal{S}}$
  of a finite group $G$.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 4):
  - Recalled Möbius function identities (L775–778): `mu_apply_self`, `mu_eq_zero_of_not_le`,
    `sum_Icc_mu_eq_zero_of_lt`, `sum_Icc_mu_left_eq_zero_of_lt`, `sum_le_mu_eq_zero_of_lt`.
  - Proposition 4.3 and Equation `` (L825–861): `PiChain`, `piChain_le_iff`,
    `IsInterleavedChain`, `isInterleavedChain_iff`, `IsInterleavedChain.le`,
    `isInterleavedChain_refl`, `isInterleavedChain_zero_iff`, `mu_orderHom_eq`, `chainMobius_eq`,
    `mu_orderHom_eq_prod_of_isInterleavedChain`,
    `mu_orderHom_eq_zero_of_not_isInterleavedChain`.
  - Corollary 4.4, first formula (L863–870): `mu_slice_eq`,
    `mu_slice_eq_prod_of_isInterleavedChain`, `mu_slice_eq_zero_of_not_isInterleavedChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

universe u v

/-! ### Monotone chains $\Pi_n(\mathcal{X})$ and locally finite order instances -/

/-- The poset $\Pi_n(\mathcal{X})$ of monotone chains $(x_0, \dots, x_n)$ with
$x_0 \le \dots \le x_n$ in a preorder $\mathcal{X}$, ordered coordinatewise. When
$\mathcal{X} = \mathrm{Subgroup}\, G$, `PiChain n (Subgroup G)` is definitionally `Slice n G`. -/
abbrev PiChain (n : ℕ) (X : Type u) [Preorder X] := Fin (n + 1) →o X

/-- Coordinatewise characterization of the partial order $\preceq$ on $\Pi_n(\mathcal{X})$. -/
lemma piChain_le_iff {n : ℕ} {X : Type u} [Preorder X] {x y : PiChain n X} :
    x ≤ y ↔ ∀ i : Fin (n + 1), x i ≤ y i := by
  rfl

/-- Every finite preorder carries a canonical `LocallyFiniteOrder` structure. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderOfFinite (X : Type u) [Preorder X] [Finite X] :
    LocallyFiniteOrder X :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Scoped finiteness of the monotone map space `α →o β` between finite preorders. -/
scoped instance instFiniteOrderHom {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    [Finite α] [Finite β] : Finite (α →o β) :=
  Finite.of_injective (fun f : α →o β ↦ (f : α → β)) DFunLike.coe_injective

/-- Scoped locally finite order structure on monotone maps `α →o β` from a finite preorder into a
locally finite preorder. On `Slice n G`, this is definitionally equal to
`instLocallyFiniteOrderSlice` by proof irrelevance of `Set.Finite`. -/
noncomputable scoped instance instLocallyFiniteOrderOrderHom {α : Type u} {β : Type v}
    [Preorder α] [Preorder β] [Finite α] [LocallyFiniteOrder β] :
    LocallyFiniteOrder (α →o β) :=
  LocallyFiniteOrder.ofFiniteIcc fun f g ↦ by
    have : Finite (Set.Icc f g) :=
      Finite.of_injective
        (fun (t : Set.Icc f g) (a : α) ↦
          (⟨t.1 a, Finset.mem_Icc.mpr ⟨t.2.1 a, t.2.2 a⟩⟩ : ↥(Finset.Icc (f a) (g a))))
        fun s t h ↦ Subtype.ext <| DFunLike.ext _ _ fun a ↦
          congrArg Subtype.val (congrFun h a)
    exact Set.toFinite (Set.Icc f g)

/-- Scoped finiteness of the subgroup lattice `Subgroup G` of a finite group `G`. -/
scoped instance instFiniteSubgroup {G : Type u} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective

/-- Scoped locally finite order structure on the subgroup lattice `Subgroup G` of a finite group
`G`. -/
noncomputable scoped instance instLocallyFiniteOrderSubgroup {G : Type u} [Group G] [Finite G] :
    LocallyFiniteOrder (Subgroup G) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-! ### Defining properties of the poset Möbius function -/

section MobiusProperties

variable {X : Type u} [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Diagonal normalization $\mu_{\mathcal{X}}(x, x) = 1$ of the integer Möbius function. -/
theorem mu_apply_self (x : X) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) x x = 1 :=
  IncidenceAlgebra.mu_self x

/-- Vanishing $\mu_{\mathcal{X}}(x, y) = 0$ of the integer Möbius function when $x \nleq y$. -/
theorem mu_eq_zero_of_not_le {x y : X} (h : ¬ x ≤ y) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) x y = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Right interval cancellation $\sum_{t \in [x, y]} \mu_{\mathcal{X}}(x, t) = 0$ for $x < y$. -/
theorem sum_Icc_mu_eq_zero_of_lt {x y : X} (hxy : x < y) :
    (∑ t ∈ Finset.Icc x y, (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) x t) = 0 := by
  rw [IncidenceAlgebra.sum_Icc_mu_right, ite_eq_right_iff]
  exact fun h ↦ (hxy.ne h).elim

/-- Left interval cancellation $\sum_{t \in [x, y]} \mu_{\mathcal{X}}(t, y) = 0$ for $x < y$. -/
theorem sum_Icc_mu_left_eq_zero_of_lt {x y : X} (hxy : x < y) :
    (∑ t ∈ Finset.Icc x y, (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) t y) = 0 := by
  rw [IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right_iff]
  exact fun h ↦ (hxy.ne h).elim

/-- On a finite poset, $\sum_{t \le y} \mu_{\mathcal{X}}(x, t) = 0$ whenever $x < y$. -/
theorem sum_le_mu_eq_zero_of_lt [Fintype X] [DecidableLE X] {x y : X} (hxy : x < y) :
    (∑ t ∈ Finset.univ.filter (· ≤ y), (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) x t) =
      0 := by
  rw [← sum_Icc_mu_eq_zero_of_lt hxy]
  symm
  refine Finset.sum_subset (fun t ht ↦ ?_) (fun t ht hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_Icc.mp ht).2⟩
  · refine IncidenceAlgebra.apply_eq_zero_of_not_le (fun hxt ↦ hnot ?_) _
    exact Finset.mem_Icc.mpr ⟨hxt, (Finset.mem_filter.mp ht).2⟩

end MobiusProperties

/-! ### Alternating chain interleaving relation -/

/-- Alternating chain interleaving predicate on $\Pi_n(\mathcal{X})$: for monotone chains
$x = (x_0, \dots, x_n)$ and $y = (y_0, \dots, y_n)$, `IsInterleavedChain x y` holds iff
$x_0 \le y_0 \le x_1 \le y_1 \le \dots \le x_n \le y_n$, i.e. $x_i \le y_i$ for all
$0 \le i \le n$ and $y_i \le x_{i+1}$ for all $0 \le i < n$. -/
def IsInterleavedChain {n : ℕ} {X : Type u} [Preorder X] (x y : Fin (n + 1) →o X) : Prop :=
  (∀ i : Fin (n + 1), x i ≤ y i) ∧ (∀ i : Fin n, y i.castSucc ≤ x i.succ)

theorem isInterleavedChain_def {n : ℕ} {X : Type u} [Preorder X] (x y : Fin (n + 1) →o X) :
    IsInterleavedChain x y =
      ((∀ i : Fin (n + 1), x i ≤ y i) ∧ (∀ i : Fin n, y i.castSucc ≤ x i.succ)) := by
  rfl

@[simp]
theorem isInterleavedChain_iff {n : ℕ} {X : Type u} [Preorder X] {x y : Fin (n + 1) →o X} :
    IsInterleavedChain x y ↔
      (∀ i : Fin (n + 1), x i ≤ y i) ∧ (∀ i : Fin n, y i.castSucc ≤ x i.succ) := by
  rfl

instance instDecidableIsInterleavedChain {n : ℕ} {X : Type u} [Preorder X] [DecidableLE X]
    (x y : Fin (n + 1) →o X) : Decidable (IsInterleavedChain x y) :=
  inferInstanceAs
    (Decidable ((∀ i : Fin (n + 1), x i ≤ y i) ∧ (∀ i : Fin n, y i.castSucc ≤ x i.succ)))

/-- Interleaved chains satisfy the coordinatewise order $x \preceq y$. -/
theorem IsInterleavedChain.le {n : ℕ} {X : Type u} [Preorder X] {x y : Fin (n + 1) →o X}
    (h : IsInterleavedChain x y) : x ≤ y :=
  h.1

/-- Adjacent step bound $y_i \le x_{i+1}$ for interleaved chains. -/
theorem IsInterleavedChain.castSucc_le_succ {n : ℕ} {X : Type u} [Preorder X]
    {x y : Fin (n + 1) →o X} (h : IsInterleavedChain x y) (i : Fin n) :
    y i.castSucc ≤ x i.succ :=
  h.2 i

/-- Every monotone chain $x \in \Pi_n(\mathcal{X})$ is interleaved with itself. -/
theorem isInterleavedChain_refl {n : ℕ} {X : Type u} [Preorder X] (x : Fin (n + 1) →o X) :
    IsInterleavedChain x x :=
  ⟨fun _ ↦ le_rfl, fun i ↦ x.monotone (Fin.castSucc_le_succ i)⟩

/-- For $0$-chains ($n = 0$), `IsInterleavedChain x y` reduces to $x_0 \le y_0$. -/
theorem isInterleavedChain_zero_iff {X : Type u} [Preorder X] {x y : Fin 1 →o X} :
    IsInterleavedChain x y ↔ x 0 ≤ y 0 := by
  simp [IsInterleavedChain, Fin.forall_fin_one]

/-! ### Inductive factorization and Möbius function of $\Pi_n(\mathcal{X})$ -/

section ChainMobiusProof

private def initChain {k : ℕ} {X : Type u} [Preorder X] (x : Fin (k + 2) →o X) :
    Fin (k + 1) →o X where
  toFun i := x i.castSucc
  monotone' _ _ h := x.monotone (Fin.castSucc_le_castSucc_iff.mpr h)

@[simp]
private lemma initChain_apply {k : ℕ} {X : Type u} [Preorder X] (x : Fin (k + 2) →o X)
    (i : Fin (k + 1)) : initChain x i = x i.castSucc :=
  rfl

private lemma initChain_mono {k : ℕ} {X : Type u} [Preorder X] {x y : Fin (k + 2) →o X}
    (h : x ≤ y) : initChain x ≤ initChain y :=
  fun i ↦ h i.castSucc

private def snocChain {k : ℕ} {X : Type u} [Preorder X] (u : Fin (k + 1) →o X) (z : X)
    (hz : u (Fin.last k) ≤ z) : Fin (k + 2) →o X where
  toFun := Fin.lastCases z u
  monotone' := by
    intro a
    refine Fin.lastCases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a
    · revert hab
      refine Fin.lastCases (fun _ ↦ ?_) (fun j hab ↦ ?_) b
      · simp
      · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last j))
    · revert hab
      refine Fin.lastCases (fun _ ↦ ?_) (fun j hab ↦ ?_) b
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact (u.monotone (Fin.le_last i)).trans hz
      · simp only [Fin.lastCases_castSucc]
        exact u.monotone (Fin.castSucc_le_castSucc_iff.mp hab)

@[simp]
private lemma snocChain_castSucc {k : ℕ} {X : Type u} [Preorder X] (u : Fin (k + 1) →o X) (z : X)
    (hz : u (Fin.last k) ≤ z) (i : Fin (k + 1)) :
    snocChain u z hz i.castSucc = u i := by
  change Fin.lastCases z u i.castSucc = u i
  exact Fin.lastCases_castSucc i

@[simp]
private lemma snocChain_last {k : ℕ} {X : Type u} [Preorder X] (u : Fin (k + 1) →o X) (z : X)
    (hz : u (Fin.last k) ≤ z) :
    snocChain u z hz (Fin.last (k + 1)) = z := by
  change Fin.lastCases z u (Fin.last (k + 1)) = z
  exact Fin.lastCases_last

private lemma initChain_snocChain {k : ℕ} {X : Type u} [Preorder X] (u : Fin (k + 1) →o X)
    (z : X) (hz : u (Fin.last k) ≤ z) :
    initChain (snocChain u z hz) = u :=
  DFunLike.ext _ _ fun i ↦ by simp

/-- Candidate right inverse $m(\bar{x}, \bar{y})$ of $\zeta_{\Pi}$ in the incidence algebra of
$\Pi_n(\mathcal{X})$. -/
private noncomputable def chainMobiusCandidate (n : ℕ) (X : Type u) [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] : IncidenceAlgebra ℤ (Fin (n + 1) →o X) where
  toFun x y := by
    classical
    exact if IsInterleavedChain x y then
      ∏ i : Fin (n + 1), IncidenceAlgebra.mu ℤ (x i) (y i)
    else 0
  eq_zero_of_not_le' _ _ hnotle := by
    classical
    exact ite_eq_right_iff.mpr fun hinter ↦ (hnotle hinter.le).elim

/-- The interleaved interval $\mathcal{P}_n(\bar{x}, \bar{y}) =
\{\bar{t} \in [\bar{x}, \bar{y}] \mid \bar{x}, \bar{t} \text{ interleaved}\}$. -/
private noncomputable def interleavedIcc {n : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] (x y : Fin (n + 1) →o X) : Finset (Fin (n + 1) →o X) := by
  classical
  exact (Finset.Icc x y).filter (IsInterleavedChain x)

/-- The truncated interleaved interval $\mathcal{P}'_k(\bar{x}, \bar{y})$ of prefix chains
$u \in \mathcal{P}_k(x', y')$ bounded above at index $k$ by $x_{k+1}$. -/
private noncomputable def truncatedInterleavedIcc {k : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] (x y : Fin (k + 2) →o X) : Finset (Fin (k + 1) →o X) := by
  classical
  exact (interleavedIcc (initChain x) (initChain y)).filter fun u ↦
    u (Fin.last k) ≤ x (Fin.last (k + 1))

private lemma sum_Icc_chainMobiusCandidate_eq {n : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (x y : Fin (n + 1) →o X) :
    (∑ t ∈ Finset.Icc x y, chainMobiusCandidate n X x t) =
      ∑ t ∈ interleavedIcc x y, ∏ i : Fin (n + 1), IncidenceAlgebra.mu ℤ (x i) (t i) := by
  classical
  change (∑ t ∈ Finset.Icc x y,
      if IsInterleavedChain x t then
        ∏ i : Fin (n + 1), IncidenceAlgebra.mu ℤ (x i) (t i)
      else 0) = _
  rw [← Finset.sum_filter]
  rfl

private lemma sum_interleavedIcc_zero_eq {X : Type u} [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] (x y : Fin 1 →o X) :
    (∑ t ∈ interleavedIcc x y, ∏ i : Fin 1, IncidenceAlgebra.mu ℤ (x i) (t i)) =
      if x 0 = y 0 then 1 else 0 := by
  classical
  have hsum :
      (∑ t ∈ interleavedIcc x y, ∏ i : Fin 1, IncidenceAlgebra.mu ℤ (x i) (t i)) =
        ∑ z ∈ Finset.Icc (x 0) (y 0), IncidenceAlgebra.mu ℤ (x 0) z := by
    refine Finset.sum_bij (fun t _ ↦ t 0) ?_ ?_ ?_ ?_
    · intro t ht
      have htIcc := (Finset.mem_filter.mp ht).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp htIcc).1 0, (Finset.mem_Icc.mp htIcc).2 0⟩
    · intro t₁ _ t₂ _ h0
      exact DFunLike.ext _ _ (Fin.forall_fin_one.mpr h0)
    · intro z hz
      rcases Finset.mem_Icc.mp hz with ⟨hxz, hzy⟩
      refine ⟨OrderHom.const (Fin 1) z, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
      · exact ⟨Fin.forall_fin_one.mpr hxz, Fin.forall_fin_one.mpr hzy⟩
      · exact isInterleavedChain_zero_iff.mpr hxz
    · intro t _
      exact Fin.prod_univ_one _
  rw [hsum, IncidenceAlgebra.sum_Icc_mu_right]

private lemma sum_interleavedIcc_succ_eq {k : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] (x y : Fin (k + 2) →o X) :
    (∑ t ∈ interleavedIcc x y, ∏ i : Fin (k + 2), IncidenceAlgebra.mu ℤ (x i) (t i)) =
      (∑ z ∈ Finset.Icc (x (Fin.last (k + 1))) (y (Fin.last (k + 1))),
          IncidenceAlgebra.mu ℤ (x (Fin.last (k + 1))) z) *
        (∑ u ∈ truncatedInterleavedIcc x y,
          ∏ i : Fin (k + 1), IncidenceAlgebra.mu ℤ (initChain x i) (u i)) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun t _ ↦ (t (Fin.last (k + 1)), initChain t)) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htInter⟩
    rcases Finset.mem_Icc.mp htIcc with ⟨hxt, hty⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hxt _, hty _⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨initChain_mono hxt, initChain_mono hty⟩
    · refine ⟨fun i ↦ hxt i.castSucc, fun i ↦ ?_⟩
      change t i.castSucc.castSucc ≤ x i.succ.castSucc
      rw [← Fin.succ_castSucc]
      exact htInter.2 i.castSucc
    · change t (Fin.last k).castSucc ≤ x (Fin.last (k + 1))
      rw [← Fin.succ_last]
      exact htInter.2 (Fin.last k)
  · intro t₁ _ t₂ _ hp
    have hlast : t₁ (Fin.last (k + 1)) = t₂ (Fin.last (k + 1)) := congrArg Prod.fst hp
    have hinit : initChain t₁ = initChain t₂ := congrArg Prod.snd hp
    exact DFunLike.ext _ _ fun i ↦ Fin.lastCases hlast
      (fun j ↦ DFunLike.congr_fun hinit j) i
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hzIcc, huTrunc⟩
    rcases Finset.mem_Icc.mp hzIcc with ⟨hxz, hzy⟩
    rcases Finset.mem_filter.mp huTrunc with ⟨huInterIcc, hulast⟩
    rcases Finset.mem_filter.mp huInterIcc with ⟨huIcc, huInter⟩
    rcases Finset.mem_Icc.mp huIcc with ⟨hxu, huy⟩
    let t := snocChain p.2 p.1 (hulast.trans hxz)
    refine ⟨t, ?_, Prod.ext (snocChain_last _ _ _) (initChain_snocChain _ _ _)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact fun i ↦ Fin.lastCases (by simpa [t] using hxz) (fun j ↦ by simpa [t] using hxu j) i
    · exact fun i ↦ Fin.lastCases (by simpa [t] using hzy) (fun j ↦ by simpa [t] using huy j) i
    · exact fun i ↦ Fin.lastCases (by simpa [t] using hxz) (fun j ↦ by simpa [t] using hxu j) i
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last]
        simpa [t] using hulast
      · rw [Fin.succ_castSucc]
        simpa [t] using huInter.2 j
  · intro t _
    rw [Fin.prod_univ_castSucc, mul_comm]
    rfl

private lemma truncatedInterleavedIcc_eq_of_last_eq {k : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] {x y : Fin (k + 2) →o X}
    (hlast : x (Fin.last (k + 1)) = y (Fin.last (k + 1))) :
    truncatedInterleavedIcc x y = interleavedIcc (initChain x) (initChain y) := by
  classical
  refine Finset.filter_eq_self.mpr fun u hu ↦ ?_
  have huy : u (Fin.last k) ≤ y (Fin.last k).castSucc :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2 (Fin.last k)
  exact huy.trans ((y.monotone (Fin.le_last _)).trans hlast.symm.le)

private lemma sum_interleavedIcc_eq_prod_delta :
    ∀ {n : ℕ} {X : Type u} [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]
      (x y : Fin (n + 1) →o X),
      (∑ t ∈ interleavedIcc x y, ∏ i : Fin (n + 1), IncidenceAlgebra.mu ℤ (x i) (t i)) =
        ∏ i : Fin (n + 1), (if x i = y i then (1 : ℤ) else 0)
  | 0, _, _, _, _, x, y => by
      rw [sum_interleavedIcc_zero_eq x y, Fin.prod_univ_one]
  | k + 1, _, _, _, _, x, y => by
      rw [sum_interleavedIcc_succ_eq x y,
        IncidenceAlgebra.sum_Icc_mu_right (x (Fin.last (k + 1))) (y (Fin.last (k + 1))),
        Fin.prod_univ_castSucc]
      split_ifs with hlast
      · rw [one_mul, mul_one, truncatedInterleavedIcc_eq_of_last_eq hlast,
          sum_interleavedIcc_eq_prod_delta (initChain x) (initChain y)]
        rfl
      · simp

private lemma prod_delta_eq_ite {n : ℕ} {X : Type u} [Preorder X] [DecidableEq X]
    [DecidableEq (Fin (n + 1) →o X)] (x y : Fin (n + 1) →o X) :
    (∏ i : Fin (n + 1), (if x i = y i then (1 : ℤ) else 0)) = if x = y then 1 else 0 := by
  split_ifs with hxy
  · subst hxy
    simp
  · refine Finset.prod_eq_zero_iff.mpr ?_
    have hnotall : ¬ ∀ i : Fin (n + 1), x i = y i := fun hall ↦
      hxy (DFunLike.ext _ _ hall)
    push Not at hnotall
    rcases hnotall with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, ite_eq_right_iff.mpr fun h ↦ (hi h).elim⟩

private lemma chainMobiusCandidate_mul_zeta (n : ℕ) (X : Type u) [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] [DecidableEq (Fin (n + 1) →o X)]
    [DecidableLE (Fin (n + 1) →o X)] :
    chainMobiusCandidate n X * IncidenceAlgebra.zeta ℤ = 1 := by
  refine DFunLike.coe_injective (funext₂ fun x y ↦ ?_)
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hzeta :
      (∑ t ∈ Finset.Icc x y, chainMobiusCandidate n X x t * IncidenceAlgebra.zeta ℤ t y) =
        ∑ t ∈ Finset.Icc x y, chainMobiusCandidate n X x t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp ht).2, mul_one]
  rw [hzeta, sum_Icc_chainMobiusCandidate_eq, sum_interleavedIcc_eq_prod_delta x y,
    prod_delta_eq_ite]

end ChainMobiusProof

/-- Product formula for the Möbius function $\mu_{\Pi}$ of the poset $\Pi_n(\mathcal{X})$ of
monotone chains in $(\mathcal{X}, \le)$: for any $\bar{x}, \bar{y} \in \Pi_n(\mathcal{X})$,
$\mu_{\Pi}(\bar{x}, \bar{y}) = \prod_{i=0}^n \mu_{\mathcal{X}}(x_i, y_i)$ if
$x_0 \le y_0 \le x_1 \le y_1 \le \dots \le x_n \le y_n$, and $0$ otherwise. -/
theorem mu_orderHom_eq {n : ℕ} {X : Type u} [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] [DecidableEq (Fin (n + 1) →o X)] (x y : Fin (n + 1) →o X)
    [Decidable (IsInterleavedChain x y)] :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Fin (n + 1) →o X)) x y =
      if IsInterleavedChain x y then
        ∏ i : Fin (n + 1), (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) (x i) (y i)
      else 0 := by
  classical
  have hmu :
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Fin (n + 1) →o X)) =
        chainMobiusCandidate n X :=
    (left_inv_eq_right_inv
      (chainMobiusCandidate_mul_zeta n X)
      (IncidenceAlgebra.zeta_mul_mu (𝕜 := ℤ) (α := Fin (n + 1) →o X))).symm
  have hxy := congrFun (DFunLike.congr_fun hmu x) y
  exact hxy.trans (by dsimp [chainMobiusCandidate]; congr)

/-- Alias for `mu_orderHom_eq` on `PiChain n X`. -/
theorem chainMobius_eq {n : ℕ} {X : Type u} [PartialOrder X] [LocallyFiniteOrder X]
    [DecidableEq X] [DecidableEq (PiChain n X)] (x y : PiChain n X)
    [Decidable (IsInterleavedChain x y)] :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (PiChain n X)) x y =
      if IsInterleavedChain x y then
        ∏ i : Fin (n + 1), (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) (x i) (y i)
      else 0 :=
  mu_orderHom_eq x y

/-- When $\bar{x}$ and $\bar{y}$ are interleaved, $\mu_{\Pi}(\bar{x}, \bar{y})$ factors as the
coordinatewise product $\prod_{i=0}^n \mu_{\mathcal{X}}(x_i, y_i)$. -/
theorem mu_orderHom_eq_prod_of_isInterleavedChain {n : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq X] [DecidableEq (Fin (n + 1) →o X)]
    {x y : Fin (n + 1) →o X} (h : IsInterleavedChain x y) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Fin (n + 1) →o X)) x y =
      ∏ i : Fin (n + 1), (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ X) (x i) (y i) := by
  classical
  rw [mu_orderHom_eq]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- When $\bar{x}$ and $\bar{y}$ are not interleaved, $\mu_{\Pi}(\bar{x}, \bar{y}) = 0$. -/
theorem mu_orderHom_eq_zero_of_not_isInterleavedChain {n : ℕ} {X : Type u} [PartialOrder X]
    [LocallyFiniteOrder X] [DecidableEq (Fin (n + 1) →o X)]
    {x y : Fin (n + 1) →o X} (h : ¬ IsInterleavedChain x y) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Fin (n + 1) →o X)) x y = 0 := by
  classical
  rw [mu_orderHom_eq]
  exact ite_eq_right_iff.mpr fun hinter ↦ (h hinter).elim

/-! ### Möbius function of the $n$-slice poset $\Pi_n(G)$ -/

/-- Explicit formula for the Möbius function $\mu_{\Pi}(\bar{\mathcal{T}}, \bar{\mathcal{S}})$
of the poset $\Pi_n(G)$ of $n$-slices of a finite group $G$:
$\mu_{\Pi}(\bar{\mathcal{T}}, \bar{\mathcal{S}}) = \prod_{i=0}^n \mu(T_i, S_i)$ when
$T_0 \le S_0 \le T_1 \le S_1 \le \dots \le T_n \le S_n$, and $0$ otherwise, where $\mu$ is the
Möbius function of the subgroup lattice `Subgroup G`. -/
theorem mu_slice_eq {n : ℕ} {G : Type u} [Group G] [Finite G] [DecidableEq (Subgroup G)]
    [DecidableEq (Slice n G)] (T S : Slice n G) [Decidable (IsInterleavedChain T S)] :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S =
      if IsInterleavedChain T S then
        ∏ i : Fin (n + 1),
          (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) (T i) (S i)
      else 0 :=
  mu_orderHom_eq T S

/-- Coordinatewise product formula for $\mu_{\Pi}(\bar{\mathcal{T}}, \bar{\mathcal{S}})$ on
interleaved $n$-slices $T_0 \le S_0 \le \dots \le T_n \le S_n$. -/
theorem mu_slice_eq_prod_of_isInterleavedChain {n : ℕ} {G : Type u} [Group G] [Finite G]
    [DecidableEq (Subgroup G)] [DecidableEq (Slice n G)] {T S : Slice n G}
    (h : IsInterleavedChain T S) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S =
      ∏ i : Fin (n + 1),
        (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Subgroup G)) (T i) (S i) :=
  mu_orderHom_eq_prod_of_isInterleavedChain h

/-- Vanishing of $\mu_{\Pi}(\bar{\mathcal{T}}, \bar{\mathcal{S}})$ when $\bar{\mathcal{T}}$ and
$\bar{\mathcal{S}}$ are not interleaved. -/
theorem mu_slice_eq_zero_of_not_isInterleavedChain {n : ℕ} {G : Type u} [Group G] [Finite G]
    [DecidableEq (Slice n G)] {T S : Slice n G}
    (h : ¬ IsInterleavedChain T S) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (Slice n G)) T S = 0 :=
  mu_orderHom_eq_zero_of_not_isInterleavedChain h

end Papers.arxiv_2109_12620
