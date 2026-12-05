module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02042.Preliminaries

/-!
# Line-Like Schreier Graphs, Bi-Infinite Geodesics, and the Half-Line Cocycle

Formalization of Sections 3.1–3.3 of Szőke, *"Topological full groups of line-like minimal group
actions are amenable"* (`arXiv:2101.02042v1`), under standard Lean axioms:

- **Finite fibers and bi-infinite geodesics** (§3.1, `le:localfin`, `le:bi-inf`, `prop:bi-inf`,
  `prop:m_geod`): finiteness of singleton and bounded-interval preimages, `IsCenteredGeodesic`,
  `IsBiInfiniteGeodesic`, König's-lemma existence (`exists_biInfiniteGeodesic_through_iff`,
  `exists_biInfiniteGeodesic_of_intQuasiIsometry`), and `mGeodConst`.
- **Quasi-half-lines and the finite-symmetric-difference cocycle** (§3.2, `def:Y`, `le:boundY`–
  `rem:cocycle`): `quasiHalfLine`, `graphBoundary`, infinitude of `Y` and `Yᶜ`, finiteness of
  `∂Y` and `∂Yᶜ`, `piecewiseCocycle`, `fullGroupCocycle`, and `orbitSetStabilizer`.
- **Displacement bounds and geodesic ends** (§3.3, `le:d_phi`, `def:N_phi`, `le:oneend`,
  `cor:oneend`): `piecewiseDispBound` and the `orbitCocycle` sup bound, `PosEndIn` / `NegEndIn`,
  `stabRadiusBound`, and `exists_biInfiniteGeodesic_quasiHalfLine_ends`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02042

open Set Function Filter
open scoped Pointwise symmDiff

/-! ### 1. Finite Fibers and Interval Preimages (`le:localfin`) -/

section LocalFiniteness

/-- **Lemma 3.2 (`le:localfin`)**: every singleton fiber $f^{-1}(\{n\})$ of an integer
quasi-isometry on a locally finite connected simple graph is finite. -/
theorem finite_preimage_eq_of_intQuasiIsometry {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) (n : ℤ) : (f ⁻¹' {n}).Finite := by
  by_cases hne : (f ⁻¹' {n}).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [mem_preimage, mem_singleton_iff] at hx
    refine (SimpleGraph.finite_graphBall Γ x (Nat.ceil (α * β))).subset fun y hy ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hy
    rw [mem_graphBall_iff_dist_le_of_connected hconn]
    have h0 : |(f x : ℝ) - f y| = 0 := by rw [hx, hy, sub_self, abs_zero]
    have hle := hf.le_abs_sub x y
    rw [h0] at hle
    have hα : 0 < α := lt_of_lt_of_le zero_lt_one hf.one_le
    have hdist : (Γ.dist x y : ℝ) ≤ α * β := by
      have h1 : α⁻¹ * (Γ.dist x y : ℝ) ≤ β := by linarith
      calc
        (Γ.dist x y : ℝ) = α * (α⁻¹ * (Γ.dist x y : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
        _ ≤ α * β := mul_le_mul_of_nonneg_left h1 hα.le
    exact Nat.cast_le.mp (hdist.trans (Nat.le_ceil (α * β)))
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact finite_empty

/-- Every bounded integer-interval preimage $f^{-1}([a, b])$ of an integer quasi-isometry on a
locally finite connected simple graph is finite. -/
theorem finite_preimage_Icc_of_intQuasiIsometry {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) (a b : ℤ) : (f ⁻¹' Icc a b).Finite := by
  rw [show f ⁻¹' Icc a b = ⋃ n ∈ Icc a b, f ⁻¹' {n} by ext x; simp]
  exact (finite_Icc a b).biUnion fun n _ ↦ finite_preimage_eq_of_intQuasiIsometry hconn hf n

end LocalFiniteness

/-! ### 2. Centered and Bi-Infinite Geodesics (`le:bi-inf`, `prop:bi-inf`) -/

section Geodesics

/-- A centered geodesic of length $2n$ with midpoint $v$ in a simple graph $\Gamma$,
parametrized isometrically on $\{k \in \mathbb{Z} : |k| \le n\}$. -/
def IsCenteredGeodesic {V : Type*} (Γ : SimpleGraph V) (v : V) (n : ℕ)
    (γ : {k : ℤ // k.natAbs ≤ n} → V) : Prop :=
  γ ⟨0, Nat.zero_le n⟩ = v ∧
    ∀ i j : {k : ℤ // k.natAbs ≤ n}, Γ.dist (γ i) (γ j) = (i.1 - j.1).natAbs

/-- Definitional unfolding of `IsCenteredGeodesic`. -/
theorem isCenteredGeodesic_def {V : Type*} (Γ : SimpleGraph V) (v : V) (n : ℕ)
    (γ : {k : ℤ // k.natAbs ≤ n} → V) :
    IsCenteredGeodesic Γ v n γ =
      (γ ⟨0, Nat.zero_le n⟩ = v ∧
        ∀ i j : {k : ℤ // k.natAbs ≤ n}, Γ.dist (γ i) (γ j) = (i.1 - j.1).natAbs) := by rfl

/-- Logical characterization of `IsCenteredGeodesic`. -/
@[simp, grind =]
theorem isCenteredGeodesic_iff {V : Type*} {Γ : SimpleGraph V} {v : V} {n : ℕ}
    {γ : {k : ℤ // k.natAbs ≤ n} → V} :
    IsCenteredGeodesic Γ v n γ ↔
      γ ⟨0, Nat.zero_le n⟩ = v ∧
        ∀ i j : {k : ℤ // k.natAbs ≤ n}, Γ.dist (γ i) (γ j) = (i.1 - j.1).natAbs := by rfl

/-- Midpoint equality for a centered geodesic. -/
theorem IsCenteredGeodesic.center {V : Type*} {Γ : SimpleGraph V} {v : V} {n : ℕ}
    {γ : {k : ℤ // k.natAbs ≤ n} → V} (hγ : IsCenteredGeodesic Γ v n γ) :
    γ ⟨0, Nat.zero_le n⟩ = v := hγ.1

/-- Distance formula for a centered geodesic. -/
theorem IsCenteredGeodesic.dist_apply {V : Type*} {Γ : SimpleGraph V} {v : V} {n : ℕ}
    {γ : {k : ℤ // k.natAbs ≤ n} → V} (hγ : IsCenteredGeodesic Γ v n γ)
    (i j : {k : ℤ // k.natAbs ≤ n}) : Γ.dist (γ i) (γ j) = (i.1 - j.1).natAbs := hγ.2 i j

/-- A bi-infinite geodesic $\ell : \mathbb{Z} \to V$ in a simple graph $\Gamma$. -/
def IsBiInfiniteGeodesic {V : Type*} (Γ : SimpleGraph V) (ℓ : ℤ → V) : Prop :=
  ∀ i j : ℤ, Γ.dist (ℓ i) (ℓ j) = (i - j).natAbs

/-- Definitional unfolding of `IsBiInfiniteGeodesic`. -/
theorem isBiInfiniteGeodesic_def {V : Type*} (Γ : SimpleGraph V) (ℓ : ℤ → V) :
    IsBiInfiniteGeodesic Γ ℓ = (∀ i j : ℤ, Γ.dist (ℓ i) (ℓ j) = (i - j).natAbs) := by rfl

/-- Logical characterization of `IsBiInfiniteGeodesic`. -/
@[simp, grind =]
theorem isBiInfiniteGeodesic_iff {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V} :
    IsBiInfiniteGeodesic Γ ℓ ↔ ∀ i j : ℤ, Γ.dist (ℓ i) (ℓ j) = (i - j).natAbs := by rfl

/-- Distance evaluation along a bi-infinite geodesic. -/
theorem IsBiInfiniteGeodesic.dist_apply {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (i j : ℤ) :
    Γ.dist (ℓ i) (ℓ j) = (i - j).natAbs := hℓ i j

/-- Consecutive vertices along a bi-infinite geodesic are adjacent. -/
theorem IsBiInfiniteGeodesic.adj_succ {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (k : ℤ) : Γ.Adj (ℓ k) (ℓ (k + 1)) := by
  rw [← SimpleGraph.dist_eq_one_iff_adj, hℓ.dist_apply]
  have h : k - (k + 1) = -1 := by omega
  rw [h]; rfl

/-- Predecessor adjacency along a bi-infinite geodesic. -/
theorem IsBiInfiniteGeodesic.adj_pred {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (k : ℤ) : Γ.Adj (ℓ k) (ℓ (k - 1)) := by
  rw [← SimpleGraph.dist_eq_one_iff_adj, hℓ.dist_apply]
  have h : k - (k - 1) = 1 := by omega
  rw [h]; rfl

/-- Reversing the orientation of a bi-infinite geodesic yields a bi-infinite geodesic. -/
theorem IsBiInfiniteGeodesic.neg {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) : IsBiInfiniteGeodesic Γ (fun k ↦ ℓ (-k)) := fun i j ↦ by
  rw [hℓ.dist_apply, show (-i - -j) = -(i - j) by ring, Int.natAbs_neg]

/-- Translating the index of a bi-infinite geodesic yields a bi-infinite geodesic. -/
theorem IsBiInfiniteGeodesic.shift {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (m : ℤ) :
    IsBiInfiniteGeodesic Γ (fun k ↦ ℓ (k + m)) := fun i j ↦ by
  rw [hℓ.dist_apply]; congr 1; omega

/-- A bi-infinite geodesic is injective. -/
theorem IsBiInfiniteGeodesic.injective {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) : Function.Injective ℓ := fun i j hij ↦ by
  have h0 : (i - j).natAbs = 0 := by rw [← hℓ.dist_apply i j, hij, SimpleGraph.dist_self]
  omega

private lemma exists_mem_forall_of_antitone_finset {α : Type*} (C : ℕ → Finset α)
    (hanti : ∀ m : ℕ, C (m + 1) ⊆ C m) (hne : ∀ m : ℕ, (C m).Nonempty) :
    ∃ x : α, ∀ m : ℕ, x ∈ C m := by
  classical
  have hanti_le : ∀ {m n : ℕ}, m ≤ n → C n ⊆ C m := fun hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hanti k).trans ih
  have hex : ∃ c : ℕ, ∃ M : ℕ, (C M).card = c := ⟨(C 0).card, 0, rfl⟩
  obtain ⟨M, hM⟩ := Nat.find_spec hex
  obtain ⟨x, hxM⟩ := hne M
  refine ⟨x, fun m ↦ ?_⟩
  rcases le_total m M with hm | hm
  · exact hanti_le hm hxM
  · have hcard : (C M).card ≤ (C m).card := hM ▸ Nat.find_min' hex ⟨m, rfl⟩
    rw [← Finset.eq_of_subset_of_card_le (hanti_le hm) hcard] at hxM
    exact hxM

private lemma finite_isCenteredGeodesic_set {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (v : V) (n : ℕ) :
    {γ : {k : ℤ // k.natAbs ≤ n} → V | IsCenteredGeodesic Γ v n γ}.Finite := by
  have hsub : {k : ℤ // k.natAbs ≤ n} ↪ Icc (-(n : ℤ)) n :=
    ⟨fun k ↦ ⟨k.1, by
      have := Int.natAbs_eq k.1; have := Int.ofNat_le.mpr k.2; constructor <;> omega⟩,
      fun _ _ h ↦ by simpa [Subtype.ext_iff] using h⟩
  have hfinDom : Finite {k : ℤ // k.natAbs ≤ n} :=
    @Finite.of_injective _ _ (finite_Icc (-(n : ℤ)) n).to_subtype hsub hsub.injective
  have hfinCod : Finite (Γ.graphBall v n) := (SimpleGraph.finite_graphBall Γ v n).to_subtype
  have hfinFn : Finite ({k : ℤ // k.natAbs ≤ n} → Γ.graphBall v n) := Pi.finite
  refine (finite_range fun (φ : {k : ℤ // k.natAbs ≤ n} → Γ.graphBall v n) k ↦ (φ k).1).subset
    fun γ hγ ↦ ⟨fun k ↦ ⟨γ k, ?_⟩, rfl⟩
  rw [SimpleGraph.mem_graphBall_iff]
  by_cases hk : k.1 = 0
  · rw [show k = ⟨0, Nat.zero_le n⟩ from Subtype.ext hk, hγ.center]
    exact ⟨SimpleGraph.Walk.nil, Nat.zero_le n⟩
  · have hpos : Γ.dist v (γ k) ≠ 0 := by rw [← hγ.center, hγ.dist_apply]; simpa using hk
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hpos
    exact ⟨w, by rw [hw, ← hγ.center, hγ.dist_apply]; simpa using k.2⟩

private def restrictGeod {V : Type*} {m n : ℕ} (hmn : m ≤ n)
    (γ : {k : ℤ // k.natAbs ≤ n} → V) : {k : ℤ // k.natAbs ≤ m} → V :=
  fun k ↦ γ ⟨k.1, k.2.trans hmn⟩

private lemma isCenteredGeodesic_restrictGeod {V : Type*} {Γ : SimpleGraph V} {v : V}
    {m n : ℕ} (hmn : m ≤ n) {γ : {k : ℤ // k.natAbs ≤ n} → V}
    (hγ : IsCenteredGeodesic Γ v n γ) : IsCenteredGeodesic Γ v m (restrictGeod hmn γ) :=
  ⟨hγ.center, fun i j ↦ hγ.dist_apply ⟨i.1, i.2.trans hmn⟩ ⟨j.1, j.2.trans hmn⟩⟩

/-- **Lemma 3.4 (`le:bi-inf`)**: in a locally finite simple graph $\Gamma$, a vertex $v$ lies on
a bi-infinite geodesic if and only if for every $n \in \mathbb{N}$ there exists a centered
geodesic of length $2n$ with midpoint $v$. -/
theorem exists_biInfiniteGeodesic_through_iff {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (v : V) :
    (∀ n : ℕ, ∃ γ : {k : ℤ // k.natAbs ≤ n} → V, IsCenteredGeodesic Γ v n γ) ↔
      ∃ ℓ : ℤ → V, IsBiInfiniteGeodesic Γ ℓ ∧ ℓ 0 = v := by
  classical
  constructor
  · intro hall
    let Ext : ∀ n : ℕ, ({k : ℤ // k.natAbs ≤ n} → V) → Prop := fun n γ ↦
      IsCenteredGeodesic Γ v n γ ∧
        ∀ m : ℕ, (hnm : n ≤ m) → ∃ δ, IsCenteredGeodesic Γ v m δ ∧ restrictGeod hnm δ = γ
    have h0 : ∃ γ : {k : ℤ // k.natAbs ≤ 0} → V, Ext 0 γ := by
      refine ⟨fun _ ↦ v, ⟨rfl, fun i j ↦ ?_⟩, fun m hm ↦ ?_⟩
      · have hi : i.1 = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp i.2)
        have hj : j.1 = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp j.2)
        simp [hi, hj]
      · obtain ⟨δ, hδ⟩ := hall m
        refine ⟨δ, hδ, funext fun k ↦ ?_⟩
        rw [show k = ⟨0, Nat.zero_le 0⟩ from
          Subtype.ext (Int.natAbs_eq_zero.mp (Nat.le_zero.mp k.2))]
        exact hδ.center
    have hstep : ∀ (n : ℕ) (γ : {k : ℤ // k.natAbs ≤ n} → V),
        Ext n γ → ∃ δ : {k : ℤ // k.natAbs ≤ n + 1} → V,
          Ext (n + 1) δ ∧ restrictGeod (Nat.le_succ n) δ = γ := by
      intro n γ hγ
      let Gfin : Finset ({k : ℤ // k.natAbs ≤ n + 1} → V) :=
        (finite_isCenteredGeodesic_set Γ v (n + 1)).toFinset
      let C : ℕ → Finset ({k : ℤ // k.natAbs ≤ n + 1} → V) := fun t ↦
        Gfin.filter fun δ ↦ restrictGeod (Nat.le_succ n) δ = γ ∧
          ∃ η, IsCenteredGeodesic Γ v (n + 1 + t) η ∧
            restrictGeod (Nat.le_add_right (n + 1) t) η = δ
      have hC_anti : ∀ t : ℕ, C (t + 1) ⊆ C t := fun t δ hδ ↦ by
        simp only [C, Finset.mem_filter] at hδ ⊢
        rcases hδ with ⟨hG, hres, η, hη, rfl⟩
        exact ⟨hG, hres, restrictGeod (Nat.le_succ _) η,
          isCenteredGeodesic_restrictGeod (Nat.le_succ _) hη, by ext k; rfl⟩
      have hC_ne : ∀ t : ℕ, (C t).Nonempty := fun t ↦ by
        obtain ⟨η, hη, hη_res⟩ := hγ.2 (n + 1 + t) (by omega)
        refine ⟨restrictGeod (Nat.le_add_right (n + 1) t) η, ?_⟩
        simp only [C, Finset.mem_filter, Gfin, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨isCenteredGeodesic_restrictGeod _ hη, by rw [← hη_res]; ext k; rfl, η, hη, rfl⟩
      obtain ⟨δ, hδ_all⟩ := exists_mem_forall_of_antitone_finset C hC_anti hC_ne
      have hδ0 := hδ_all 0
      simp only [C, Finset.mem_filter, Gfin, Set.Finite.mem_toFinset, mem_ofPred_eq] at hδ0
      refine ⟨δ, ⟨hδ0.1, fun m hm ↦ ?_⟩, hδ0.2.1⟩
      have hδt := hδ_all (m - (n + 1))
      simp only [C, Finset.mem_filter] at hδt
      obtain ⟨η, hη, hη_res⟩ := hδt.2.2
      refine ⟨fun k ↦ η ⟨k.1, by have := k.2; omega⟩, ?_, ?_⟩
      · exact ⟨hη.center, fun i j ↦ hη.dist_apply _ _⟩
      · rw [← hη_res]; ext k; rfl
    let seq : ∀ n : ℕ, {γ : {k : ℤ // k.natAbs ≤ n} → V // Ext n γ} :=
      Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun n prev ↦
        ⟨(hstep n prev.1 prev.2).choose, (hstep n prev.1 prev.2).choose_spec.1⟩
    have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n), restrictGeod hmn (seq n).1 = (seq m).1 := by
      intro m n hmn
      induction hmn with
      | refl => ext k; rfl
      | @step k hmk ih =>
        ext x
        have h1 := congrFun (hstep k (seq k).1 (seq k).2).choose_spec.2 ⟨x.1, x.2.trans hmk⟩
        exact h1.trans (congrFun ih x)
    refine ⟨fun k ↦ (seq k.natAbs).1 ⟨k, le_rfl⟩, fun i j ↦ ?_, (seq 0).2.1.center⟩
    let N : ℕ := max i.natAbs j.natAbs
    have hi : (seq i.natAbs).1 ⟨i, le_rfl⟩ = (seq N).1 ⟨i, le_max_left _ _⟩ :=
      (congrFun (hcompat (le_max_left i.natAbs j.natAbs)) ⟨i, le_rfl⟩).symm
    have hj : (seq j.natAbs).1 ⟨j, le_rfl⟩ = (seq N).1 ⟨j, le_max_right _ _⟩ :=
      (congrFun (hcompat (le_max_right i.natAbs j.natAbs)) ⟨j, le_rfl⟩).symm
    change Γ.dist ((seq i.natAbs).1 ⟨i, le_rfl⟩) ((seq j.natAbs).1 ⟨j, le_rfl⟩) = _
    rw [hi, hj]
    exact (seq N).2.1.dist_apply ⟨i, le_max_left _ _⟩ ⟨j, le_max_right _ _⟩
  · rintro ⟨ℓ, hℓ, h0⟩ n
    exact ⟨fun k ↦ ℓ k.1, h0, fun i j ↦ hℓ.dist_apply i.1 j.1⟩

private lemma walk_dist_getVert_le {V : Type*} {Γ : SimpleGraph V} {x y : V}
    (w : Γ.Walk x y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    Γ.dist (w.getVert a) (w.getVert b) ≤ b - a := by
  induction w generalizing a b with
  | nil =>
    have ha : a = 0 := by simp only [SimpleGraph.Walk.length_nil] at hb; omega
    have hb0 : b = 0 := by simp only [SimpleGraph.Walk.length_nil] at hb; omega
    simp [ha, hb0]
  | @cons u v z hadj w' ih =>
    rcases a with _ | a' <;> rcases b with _ | b'
    · simp
    · rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
      rw [SimpleGraph.Walk.length_cons] at hb
      have hstep := ih (Nat.zero_le b') (Nat.succ_le_succ_iff.mp hb)
      rw [SimpleGraph.Walk.getVert_zero] at hstep
      have htri : Γ.dist u (w'.getVert b') ≤ Γ.dist u v + Γ.dist v (w'.getVert b') :=
        hadj.reachable.dist_triangle_left _
      have he : Γ.dist u v ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
      omega
    · omega
    · rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      rw [SimpleGraph.Walk.length_cons] at hb
      simpa [Nat.succ_sub_succ_eq_sub] using
        ih (Nat.succ_le_succ_iff.mp hab) (Nat.succ_le_succ_iff.mp hb)

private lemma geodesicWalk_dist_getVert {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {x y : V} {w : Γ.Walk x y} (hw : w.length = Γ.dist x y) {a b : ℕ} (ha : a ≤ w.length)
    (hb : b ≤ w.length) :
    Γ.dist (w.getVert a) (w.getVert b) = ((a : ℤ) - b).natAbs := by
  wlog hab : a ≤ b generalizing a b
  · rw [SimpleGraph.dist_comm, this hb ha (le_of_not_ge hab)]
    rw [show ((b : ℤ) - a) = -((a : ℤ) - b) by ring, Int.natAbs_neg]
  have h1 : Γ.dist x (w.getVert a) ≤ a := by
    simpa [SimpleGraph.Walk.getVert_zero] using walk_dist_getVert_le w (Nat.zero_le a) ha
  have h2 : Γ.dist (w.getVert a) (w.getVert b) ≤ b - a := walk_dist_getVert_le w hab hb
  have h3 : Γ.dist (w.getVert b) y ≤ w.length - b := by
    simpa [SimpleGraph.Walk.getVert_length] using walk_dist_getVert_le w hb le_rfl
  have htri : Γ.dist x y ≤
      Γ.dist x (w.getVert a) + Γ.dist (w.getVert a) (w.getVert b) + Γ.dist (w.getVert b) y :=
    le_trans hconn.dist_triangle (Nat.add_le_add_right hconn.dist_triangle _)
  have heq : Γ.dist (w.getVert a) (w.getVert b) = b - a := by omega
  rw [heq]; omega

private lemma exists_getVert_between_of_walk {V : Type*} {Γ : SimpleGraph V}
    {f : V → ℤ} {c : ℝ} (hc : ∀ {u v : V}, Γ.Adj u v → |(f u : ℝ) - f v| ≤ c)
    {x₁ x₂ : V} (w : Γ.Walk x₁ x₂) (hx₁ : (f x₁ : ℝ) < 0) (hx₂ : 0 ≤ (f x₂ : ℝ)) :
    ∃ t ≤ w.length, 0 ≤ f (w.getVert t) ∧ (f (w.getVert t) : ℝ) ≤ c := by
  induction w with
  | nil => linarith
  | @cons u z y hadj w' ih =>
    by_cases hz : 0 ≤ (f z : ℝ)
    · refine ⟨1, by simp, ?_, ?_⟩
      · rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
        exact_mod_cast hz
      rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hfu : (f u : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt (Int.cast_lt_zero.mp hx₁)
      have hdiff : (f z : ℝ) - f u ≤ c := by
        have h := hc hadj; rw [abs_sub_comm] at h; exact (le_abs_self _).trans h
      linarith
    · obtain ⟨t, ht, h0, hle⟩ := ih (lt_of_not_ge hz) hx₂
      exact ⟨t + 1, by simp [ht], h0, by simpa [SimpleGraph.Walk.getVert_cons_succ] using hle⟩

/-- **Proposition 3.3 (`prop:bi-inf`)**: every locally finite connected simple graph admitting an
integer quasi-isometry contains a bi-infinite geodesic. -/
theorem exists_biInfiniteGeodesic_of_intQuasiIsometry {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) :
    ∃ ℓ : ℤ → V, IsBiInfiniteGeodesic Γ ℓ := by
  classical
  let B : Set V := f ⁻¹' Icc (0 : ℤ) ⌊α + β⌋
  have hB_fin : B.Finite := finite_preimage_Icc_of_intQuasiIsometry hconn hf 0 ⌊α + β⌋
  let C : ℕ → Finset V := fun i ↦
    hB_fin.toFinset.filter fun y ↦ ∃ γ : {k : ℤ // k.natAbs ≤ i} → V, IsCenteredGeodesic Γ y i γ
  have hC_anti : ∀ i : ℕ, C (i + 1) ⊆ C i := fun i y hy ↦ by
    simp only [C, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, restrictGeod (Nat.le_succ i) hy.2.choose,
      isCenteredGeodesic_restrictGeod (Nat.le_succ i) hy.2.choose_spec⟩
  have hC_ne : ∀ i : ℕ, (C i).Nonempty := fun i ↦ by
    let k : ℝ := α * i + β
    obtain ⟨x₁, hx₁⟩ := hf.quasiDense (-⌈k + γ⌉ - 1)
    obtain ⟨x₂, hx₂⟩ := hf.quasiDense (⌈α + β + k + γ⌉ + 1)
    have hx₁_lt : (f x₁ : ℝ) < -k := by
      have h1 := (le_abs_self ((f x₁ : ℝ) - (-⌈k + γ⌉ - 1 : ℤ))).trans hx₁
      have h2 : k + γ ≤ (⌈k + γ⌉ : ℝ) := Int.le_ceil _
      push_cast at h1; linarith
    have hx₂_gt : α + β + k < (f x₂ : ℝ) := by
      have h1 := (neg_le_abs ((f x₂ : ℝ) - (⌈α + β + k + γ⌉ + 1 : ℤ))).trans hx₂
      have h2 : α + β + k + γ ≤ (⌈α + β + k + γ⌉ : ℝ) := Int.le_ceil _
      push_cast at h1; linarith
    have hα : 0 < α := lt_of_lt_of_le zero_lt_one hf.one_le
    have hk_nn : 0 ≤ k := add_nonneg (mul_nonneg hα.le (Nat.cast_nonneg i)) hf.nonneg_beta
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x₁ x₂
    have hadj_bd : ∀ {u v : V}, Γ.Adj u v → |(f u : ℝ) - f v| ≤ α + β := fun {u v} hadj ↦ by
      simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using hf.abs_sub_le u v
    obtain ⟨t, ht_le, ht0, ht_le_αβ⟩ := exists_getVert_between_of_walk hadj_bd w
      (lt_of_lt_of_le hx₁_lt (neg_nonpos.mpr hk_nn))
      (le_of_lt (lt_of_le_of_lt (add_nonneg (add_nonneg hα.le hf.nonneg_beta) hk_nn) hx₂_gt))
    let y : V := w.getVert t
    have hi_lt_left : i < Γ.dist x₁ y := by
      have h0y : (0 : ℝ) ≤ f y := by exact_mod_cast ht0
      have h1 : k < |(f x₁ : ℝ) - f y| := by
        rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have hbd := h1.trans_le (hf.abs_sub_le x₁ y)
      exact_mod_cast (mul_lt_mul_iff_right₀ hα).mp (by linarith : α * (i : ℝ) < α * Γ.dist x₁ y)
    have hi_lt_right : i < Γ.dist y x₂ := by
      have h1 : k < |(f y : ℝ) - f x₂| := by
        rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      have hbd := h1.trans_le (hf.abs_sub_le y x₂)
      exact_mod_cast (mul_lt_mul_iff_right₀ hα).mp (by linarith : α * (i : ℝ) < α * Γ.dist y x₂)
    have ht_ge : i ≤ t := by
      have h1 : Γ.dist x₁ y = t := by
        simpa [y, SimpleGraph.Walk.getVert_zero] using
          geodesicWalk_dist_getVert hconn hw (Nat.zero_le _) ht_le
      omega
    have hti_le : t + i ≤ w.length := by
      have h2 : Γ.dist y x₂ = w.length - t := by
        have := geodesicWalk_dist_getVert hconn hw ht_le le_rfl
        rw [SimpleGraph.Walk.getVert_length] at this; rw [this]; omega
      omega
    refine ⟨y, Finset.mem_filter.mpr ⟨hB_fin.mem_toFinset.mpr ⟨ht0, Int.le_floor.mpr ht_le_αβ⟩,
      fun k ↦ w.getVert ((t : ℤ) + k.1).toNat, by simp [y], fun a b ↦ ?_⟩⟩
    have ha_bd : ((t : ℤ) + a.1).toNat ≤ w.length := by have := a.2; omega
    have hb_bd : ((t : ℤ) + b.1).toNat ≤ w.length := by have := b.2; omega
    rw [geodesicWalk_dist_getVert hconn hw ha_bd hb_bd]
    have ha_c : (((t : ℤ) + a.1).toNat : ℤ) = (t : ℤ) + a.1 := by have := a.2; omega
    have hb_c : (((t : ℤ) + b.1).toNat : ℤ) = (t : ℤ) + b.1 := by have := b.2; omega
    rw [ha_c, hb_c]; congr 1; omega
  obtain ⟨y, hy_all⟩ := exists_mem_forall_of_antitone_finset C hC_anti hC_ne
  exact ⟨_, ((exists_biInfiniteGeodesic_through_iff y).mp
    fun i ↦ (Finset.mem_filter.mp (hy_all i)).2).choose_spec.1⟩

end Geodesics

/-! ### 3. Coarse Neighborhood of a Bi-Infinite Geodesic (`prop:m_geod`) -/

section GeodesicNbhd

/-- Coarse neighborhood radius $m = \lceil \alpha^2 + 2\alpha\beta \rceil$ from Proposition 3.5
(`prop:m_geod`). -/
def mGeodConst (α β : ℝ) : ℕ := Nat.ceil (α ^ 2 + 2 * α * β)

/-- Definitional unfolding of `mGeodConst`. -/
theorem mGeodConst_def (α β : ℝ) : mGeodConst α β = Nat.ceil (α ^ 2 + 2 * α * β) := by rfl

/-- Positivity $1 \le m(\alpha, \beta)$ whenever $\alpha \ge 1$ and $\beta \ge 0$. -/
theorem one_le_mGeodConst {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) : 1 ≤ mGeodConst α β := by
  rw [mGeodConst_def, Nat.one_le_ceil_iff]; nlinarith

private lemma IntQuasiIsometry.neg {V : Type*} {Γ : SimpleGraph V} {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) : IntQuasiIsometry Γ α β γ (fun x ↦ -f x) := by
  rw [intQuasiIsometry_iff]
  refine ⟨hf.one_le, hf.nonneg_beta, hf.nonneg_gamma, fun x y ↦ ?_, fun n ↦ ?_⟩
  · have h : |((-f x : ℤ) : ℝ) - (-f y : ℤ)| = |(f x : ℝ) - f y| := by
      rw [show ((-f x : ℤ) : ℝ) - (-f y : ℤ) = -((f x : ℝ) - f y) by push_cast; ring, abs_neg]
    rw [h]
    exact ⟨hf.le_abs_sub x y, hf.abs_sub_le x y⟩
  · obtain ⟨x, hx⟩ := hf.quasiDense (-n)
    refine ⟨x, ?_⟩
    rwa [show ((-f x : ℤ) : ℝ) - n = -((f x : ℝ) - (-n : ℤ)) by push_cast; ring, abs_neg]

private lemma IntQuasiIsometry.neg_sub_one {V : Type*} {Γ : SimpleGraph V} {α β γ : ℝ}
    {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f) :
    IntQuasiIsometry Γ α β γ (fun x ↦ -f x - 1) := by
  rw [intQuasiIsometry_iff]
  refine ⟨hf.one_le, hf.nonneg_beta, hf.nonneg_gamma, fun x y ↦ ?_, fun n ↦ ?_⟩
  · have h : |((-f x - 1 : ℤ) : ℝ) - (-f y - 1 : ℤ)| = |(f x : ℝ) - f y| := by
      rw [show ((-f x - 1 : ℤ) : ℝ) - (-f y - 1 : ℤ) = -((f x : ℝ) - f y) by push_cast; ring,
        abs_neg]
    rw [h]
    exact ⟨hf.le_abs_sub x y, hf.abs_sub_le x y⟩
  · obtain ⟨x, hx⟩ := hf.quasiDense (-n - 1)
    refine ⟨x, ?_⟩
    rwa [show ((-f x - 1 : ℤ) : ℝ) - n = -((f x : ℝ) - (-n - 1 : ℤ)) by push_cast; ring,
      abs_neg]

private lemma abs_sub_gt_of_gt_mGeodConst {V : Type*} {Γ : SimpleGraph V} {α β γ : ℝ}
    {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f) {u v : V}
    (hdist : mGeodConst α β < Γ.dist u v) : α + β < |(f u : ℝ) - f v| := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hf.one_le
  have hm : α ^ 2 + 2 * α * β ≤ (mGeodConst α β : ℝ) := by
    rw [mGeodConst_def]; exact Nat.le_ceil _
  have h1 : α⁻¹ * (α ^ 2 + 2 * α * β) - β < α⁻¹ * (Γ.dist u v : ℝ) - β := by
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hm (Nat.cast_lt.mpr hdist)) (inv_pos.mpr hα)]
  have h2 : α⁻¹ * (α ^ 2 + 2 * α * β) - β = α + β := by field_simp [hα.ne']; ring
  linarith [hf.le_abs_sub u v]

private lemma exists_lt_of_intQuasiIsometry_geodesic {V : Type*} {Γ : SimpleGraph V}
    {α β γ : ℝ} {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f) {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (N : ℤ) : ∃ i : ℤ, f (ℓ i) < N := by
  classical
  by_contra! hge
  have hex : ∃ n : ℕ, ∃ k : ℤ, (f (ℓ k) - N).toNat = n := ⟨(f (ℓ 0) - N).toNat, 0, rfl⟩
  let k₀ : ℤ := (Nat.find_spec hex).choose
  have hk₀_eq : (f (ℓ k₀) - N).toNat = Nat.find hex := (Nat.find_spec hex).choose_spec
  have hmin : ∀ k : ℤ, f (ℓ k₀) ≤ f (ℓ k) := fun k ↦ by
    have hle : Nat.find hex ≤ (f (ℓ k) - N).toNat := Nat.find_min' hex ⟨k, rfl⟩
    rw [← hk₀_eq] at hle
    have h1 := hge k₀; have h2 := hge k; omega
  let m : ℕ := mGeodConst α β
  have hcontra : ∀ (ℓ' : ℤ → V) (hℓ' : IsBiInfiniteGeodesic Γ ℓ') (c₀ : ℤ),
      (∀ k : ℤ, f (ℓ' c₀) ≤ f (ℓ' k)) →
      f (ℓ' (c₀ - (m + 1 : ℤ))) ≤ f (ℓ' (c₀ + (m + 1 : ℤ))) → False := by
    intro ℓ' hℓ' c₀ hc₀_min h12
    let c₁ : ℤ := c₀ - (m + 1 : ℤ)
    have hexj : ∃ j : ℕ, f (ℓ' c₁) ≤ f (ℓ' (c₀ + j)) :=
      ⟨m + 1, by simpa [Nat.cast_add] using h12⟩
    let j₀ : ℕ := Nat.find hexj
    have hj₀ : f (ℓ' c₁) ≤ f (ℓ' (c₀ + j₀)) := Nat.find_spec hexj
    have hdiff_le : |(f (ℓ' (c₀ + j₀)) : ℝ) - f (ℓ' c₁)| ≤ α + β := by
      cases hfind : Nat.find hexj with
      | zero =>
        have hj₀' : f (ℓ' c₁) ≤ f (ℓ' (c₀ + (0 : ℕ))) := by simpa [j₀, hfind] using hj₀
        have heq : f (ℓ' (c₀ + (0 : ℕ))) = f (ℓ' c₁) := by
          have := hc₀_min c₁; simp only [Nat.cast_zero, add_zero] at hj₀' ⊢; omega
        rw [show j₀ = 0 from hfind, heq, sub_self, abs_zero]
        exact add_nonneg (le_trans zero_le_one hf.one_le) hf.nonneg_beta
      | succ j' =>
        have hlt_find : j' < Nat.find hexj := hfind ▸ Nat.lt_succ_self j'
        have hprev : f (ℓ' (c₀ + j')) < f (ℓ' c₁) := lt_of_not_ge (Nat.find_min hexj hlt_find)
        have hstep : |(f (ℓ' (c₀ + j')) : ℝ) - f (ℓ' (c₀ + j' + 1))| ≤ α + β := by
          simpa [SimpleGraph.dist_eq_one_iff_adj.mpr (hℓ'.adj_succ (c₀ + j'))] using
            hf.abs_sub_le (ℓ' (c₀ + j')) (ℓ' (c₀ + j' + 1))
        rw [abs_sub_comm] at hstep
        have hj₀' : f (ℓ' c₁) ≤ f (ℓ' (c₀ + (j' + 1 : ℕ))) := by
          simpa [j₀, hfind] using hj₀
        have h0 : 0 ≤ (f (ℓ' (c₀ + (j' + 1 : ℕ))) : ℝ) - f (ℓ' c₁) := by
          exact_mod_cast sub_nonneg.mpr hj₀'
        have hstep' : |(f (ℓ' (c₀ + (j' + 1 : ℕ))) : ℝ) - f (ℓ' (c₀ + j'))| ≤ α + β := by
          simpa [Nat.cast_add, add_assoc] using hstep
        have hprev_r : (f (ℓ' (c₀ + j')) : ℝ) < (f (ℓ' c₁) : ℝ) := Int.cast_lt.mpr hprev
        rw [show j₀ = j' + 1 from hfind, abs_of_nonneg h0]
        linarith [(le_abs_self _).trans hstep']
    have hdist_gt : m < Γ.dist (ℓ' c₁) (ℓ' (c₀ + j₀)) := by
      rw [hℓ'.dist_apply]; dsimp [c₁]; omega
    have hdiff_gt := abs_sub_gt_of_gt_mGeodConst hf hdist_gt
    rw [abs_sub_comm] at hdiff_gt; linarith
  by_cases h12 : f (ℓ (k₀ - (m + 1 : ℤ))) ≤ f (ℓ (k₀ + (m + 1 : ℤ)))
  · exact hcontra ℓ hℓ k₀ hmin h12
  · refine hcontra (fun k ↦ ℓ (-k)) hℓ.neg (-k₀) (fun k ↦ by simpa using hmin (-k)) ?_
    have h21 : f (ℓ (k₀ + (m + 1 : ℤ))) ≤ f (ℓ (k₀ - (m + 1 : ℤ))) := le_of_not_ge h12
    simpa [show -(-k₀ - (m + 1 : ℤ)) = k₀ + (m + 1 : ℤ) by ring,
      show -(-k₀ + (m + 1 : ℤ)) = k₀ - (m + 1 : ℤ) by ring] using h21

/-- Along any bi-infinite geodesic in a graph quasi-isometric to $\mathbb{Z}$, the
quasi-isometry takes values strictly on both sides of any threshold $N \in \mathbb{Z}$. -/
theorem geodesic_opposite_sides_of_intQuasiIsometry {V : Type*} {Γ : SimpleGraph V}
    {α β γ : ℝ} {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f) {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) (N : ℤ) :
    ∃ i j : ℤ, f (ℓ i) < N ∧ N < f (ℓ j) := by
  obtain ⟨i, hi⟩ := exists_lt_of_intQuasiIsometry_geodesic hf hℓ N
  obtain ⟨j, hj⟩ := exists_lt_of_intQuasiIsometry_geodesic hf.neg hℓ (-N)
  exact ⟨i, j, hi, by omega⟩

/-- **Proposition 3.5 (`prop:m_geod`)**: every vertex of a connected graph $\Gamma$ lies in the
combinatorial `mGeodConst α β`-ball around some vertex of any bi-infinite geodesic $\ell$. -/
theorem subset_graphNbhd_biInfiniteGeodesic_of_intQuasiIsometry {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f)
    {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ) :
    ∀ x : V, ∃ k : ℤ, x ∈ Γ.graphBall (ℓ k) (mGeodConst α β) := by
  have hdist : ∀ x : V, ∃ k : ℤ, Γ.dist x (ℓ k) ≤ mGeodConst α β := by
    intro x
    by_contra! hgt
    have hgap : ∀ k : ℤ, α + β < |(f x : ℝ) - f (ℓ k)| := fun k ↦
      abs_sub_gt_of_gt_mGeodConst hf (hgt k)
    have hstep : ∀ k : ℤ, |(f (ℓ (k + 1)) : ℝ) - f (ℓ k)| ≤ α + β := fun k ↦ by
      have hadj : Γ.Adj (ℓ (k + 1)) (ℓ k) := (hℓ.adj_succ k).symm
      simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using hf.abs_sub_le (ℓ (k + 1)) (ℓ k)
    have hside_succ : ∀ k : ℤ, (f (ℓ k) < f x ↔ f (ℓ (k + 1)) < f x) := fun k ↦ by
      have hk := hgap k; have hk1 := hgap (k + 1); have hs := hstep k
      constructor <;> intro hlt <;> by_contra! hge
      · have h1 : α + β < (f x : ℝ) - f (ℓ k) := by
          rwa [abs_of_pos (sub_pos.mpr (Int.cast_lt.mpr hlt))] at hk
        have h2 : α + β < (f (ℓ (k + 1)) : ℝ) - f x := by
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hge))] at hk1
        linarith [hf.one_le, hf.nonneg_beta,
          (le_abs_self ((f (ℓ (k + 1)) : ℝ) - f (ℓ k))).trans hs]
      · have h1 : α + β < (f (ℓ k) : ℝ) - f x := by
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hge))] at hk
        have h2 : α + β < (f x : ℝ) - f (ℓ (k + 1)) := by
          rwa [abs_of_pos (sub_pos.mpr (Int.cast_lt.mpr hlt))] at hk1
        linarith [hf.one_le, hf.nonneg_beta,
          (neg_le_abs ((f (ℓ (k + 1)) : ℝ) - f (ℓ k))).trans hs]
    have hconst : ∀ k : ℤ, (f (ℓ k) < f x ↔ f (ℓ 0) < f x) := fun k ↦ by
      induction k using Int.induction_on with
      | zero => exact Iff.rfl
      | succ n ih => exact (hside_succ n).symm.trans ih
      | pred n ih =>
        have h1 := hside_succ (-↑n - 1)
        rw [sub_add_cancel] at h1
        exact h1.trans ih
    obtain ⟨i, j, hi, hj⟩ := geodesic_opposite_sides_of_intQuasiIsometry hf hℓ (f x)
    have h0_lt := (hconst i).mp hi
    have h0_not : ¬ f (ℓ 0) < f x := fun h ↦ by have := (hconst j).mpr h; omega
    exact h0_not h0_lt
  intro x
  obtain ⟨k, hk⟩ := hdist x
  exact ⟨k, (mem_graphBall_iff_dist_le_of_connected hconn).mpr
    (SimpleGraph.dist_comm.trans_le hk)⟩

/-- Every vertex of a connected graph $\Gamma$ belongs to the `mGeodConst α β`-neighborhood of
`Set.range ℓ`. -/
theorem univ_subset_graphNbhd_biInfiniteGeodesic {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ} (hf : IntQuasiIsometry Γ α β γ f)
    {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ) :
    univ ⊆ graphNbhd Γ (mGeodConst α β) (range ℓ) := fun x _ ↦ by
  obtain ⟨k, hk⟩ := subset_graphNbhd_biInfiniteGeodesic_of_intQuasiIsometry hconn hf hℓ x
  exact mem_graphNbhd_iff.mpr ⟨ℓ k, mem_range_self k, hk⟩

end GeodesicNbhd

/-! ### 4. Quasi-Half-Lines, Boundaries, and Cocycles (`def:Y`, `le:boundY`–`rem:cocycle`) -/

section HalfLinesAndCocycles

/-- **Definition 3.6 (`def:Y`)**: the quasi-half-line
$Y = f^{-1}(\mathbb{N}) = \{x \mid f(x) \ge 0\}$. -/
def quasiHalfLine {V : Type*} (f : V → ℤ) : Set V := {x | 0 ≤ f x}

/-- Definitional unfolding of `quasiHalfLine`. -/
theorem quasiHalfLine_def {V : Type*} (f : V → ℤ) :
    quasiHalfLine f = {x | 0 ≤ f x} := by rfl

/-- Membership characterization for `quasiHalfLine`. -/
@[simp, grind =]
theorem mem_quasiHalfLine_iff {V : Type*} {f : V → ℤ} {x : V} :
    x ∈ quasiHalfLine f ↔ 0 ≤ f x := by rfl

/-- Complement identity for `quasiHalfLine`. -/
theorem compl_quasiHalfLine_eq {V : Type*} (f : V → ℤ) :
    (quasiHalfLine f)ᶜ = quasiHalfLine (fun x ↦ -f x - 1) := by
  ext x; simp only [mem_compl_iff, mem_quasiHalfLine_iff]; omega

/-- The inner vertex boundary
$\partial H = \{x \in H \mid \exists y \notin H,\, \mathrm{Adj}(x, y)\}$
of a vertex subset $H \subseteq V$ in a simple graph $\Gamma$. -/
def graphBoundary {V : Type*} (Γ : SimpleGraph V) (H : Set V) : Set V :=
  {x ∈ H | ∃ y ∉ H, Γ.Adj x y}

/-- Definitional unfolding of `graphBoundary`. -/
theorem graphBoundary_def {V : Type*} (Γ : SimpleGraph V) (H : Set V) :
    graphBoundary Γ H = {x ∈ H | ∃ y ∉ H, Γ.Adj x y} := by rfl

/-- Membership characterization for `graphBoundary`. -/
@[simp, grind =]
theorem mem_graphBoundary_iff {V : Type*} {Γ : SimpleGraph V} {H : Set V} {x : V} :
    x ∈ graphBoundary Γ H ↔ x ∈ H ∧ ∃ y ∉ H, Γ.Adj x y := by rfl

/-- In a locally finite simple graph, if $\partial A$ is finite then $\partial A^c$ is also
finite. -/
theorem finite_graphBoundary_compl_of_finite {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {A : Set V} (hA : (graphBoundary Γ A).Finite) :
    (graphBoundary Γ Aᶜ).Finite := by
  refine (hA.biUnion fun x _ ↦ (Γ.neighborFinset x).finite_toSet).subset fun y hy ↦ ?_
  rcases mem_graphBoundary_iff.mp hy with ⟨hyA, x, hxA, hadj⟩
  exact mem_iUnion₂.mpr ⟨x, ⟨not_not.mp hxA, y, hyA, hadj.symm⟩,
    (Γ.mem_neighborFinset x y).mpr hadj.symm⟩

/-- **Lemma 3.7 (`le:boundY`, part 1)**: `quasiHalfLine f` is infinite. -/
theorem infinite_quasiHalfLine {V : Type*} {Γ : SimpleGraph V} {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) : (quasiHalfLine f).Infinite := by
  let step : ℤ := ⌈2 * γ⌉ + 1
  have hstep : 2 * γ < (step : ℝ) := by
    have := Int.le_ceil (2 * γ); push_cast [step]; linarith
  have hγ : 0 ≤ γ := hf.nonneg_gamma
  let pts : ℕ → V := fun k ↦ (hf.quasiDense (⌈γ⌉ + step * k)).choose
  have hpts : ∀ k : ℕ, 0 ≤ f (pts k) ∧
      (⌈γ⌉ : ℝ) + (step : ℝ) * k - γ ≤ (f (pts k) : ℝ) ∧
      (f (pts k) : ℝ) ≤ (⌈γ⌉ : ℝ) + (step : ℝ) * k + γ := fun k ↦ by
    have h := (hf.quasiDense (⌈γ⌉ + step * k)).choose_spec
    have hlow : (⌈γ⌉ + step * k : ℤ) - γ ≤ (f (pts k) : ℝ) := by
      have := (neg_le_abs _).trans h; linarith
    have hhi : (f (pts k) : ℝ) ≤ (⌈γ⌉ + step * k : ℤ) + γ := by
      have := (le_abs_self _).trans h; linarith
    have h0 : 0 ≤ (f (pts k) : ℝ) := by
      have hc : γ ≤ (⌈γ⌉ : ℝ) := Int.le_ceil γ
      have hsk : 0 ≤ (step : ℝ) * k := mul_nonneg (by linarith) (Nat.cast_nonneg k)
      push_cast at hlow; linarith
    exact ⟨by exact_mod_cast h0, by push_cast at hlow; exact hlow,
      by push_cast at hhi; exact hhi⟩
  refine infinite_of_injective_forall_mem (f := pts) (fun j k hjk ↦ ?_) fun k ↦ (hpts k).1
  by_contra hne
  rcases lt_trichotomy j k with hlt | rfl | hlt
  · have h1 := (hpts j).2.2; have h2 := (hpts k).2.1
    have hcast : (f (pts j) : ℝ) = (f (pts k) : ℝ) := by rw [hjk]
    have hjk_r : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    nlinarith
  · exact hne rfl
  · have h1 := (hpts k).2.2; have h2 := (hpts j).2.1
    have hcast : (f (pts k) : ℝ) = (f (pts j) : ℝ) := by rw [hjk]
    have hkj_r : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    nlinarith

/-- **Lemma 3.7 (`le:boundY`, part 2)**: the complement `(quasiHalfLine f)ᶜ` is infinite. -/
theorem infinite_compl_quasiHalfLine {V : Type*} {Γ : SimpleGraph V} {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) : (quasiHalfLine f)ᶜ.Infinite := by
  simpa [compl_quasiHalfLine_eq] using infinite_quasiHalfLine hf.neg_sub_one

/-- **Lemma 3.7 (`le:boundY`, part 3)**: `graphBoundary Γ (quasiHalfLine f)` is finite. -/
theorem finite_graphBoundary_quasiHalfLine {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) : (graphBoundary Γ (quasiHalfLine f)).Finite := by
  refine (finite_preimage_Icc_of_intQuasiIsometry hconn hf 0 ⌊α + β⌋).subset fun x hx ↦ ?_
  rcases mem_graphBoundary_iff.mp hx with ⟨hxY, y, hyY, hadj⟩
  have hfx0 : 0 ≤ f x := mem_quasiHalfLine_iff.mp hxY
  have hfy : f y ≤ -1 := by
    have : ¬ 0 ≤ f y := fun h ↦ hyY (mem_quasiHalfLine_iff.mpr h)
    omega
  have hbd : |(f x : ℝ) - f y| ≤ α + β := by
    simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using hf.abs_sub_le x y
  have hfy_r : (f y : ℝ) ≤ -1 := by exact_mod_cast hfy
  exact ⟨hfx0, Int.le_floor.mpr (by linarith [(le_abs_self _).trans hbd])⟩

/-- **Lemma 3.7 (`le:boundY`, part 4)**: `graphBoundary Γ (quasiHalfLine f)ᶜ` is finite. -/
theorem finite_graphBoundary_compl_quasiHalfLine {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) : (graphBoundary Γ (quasiHalfLine f)ᶜ).Finite :=
  finite_graphBoundary_compl_of_finite (finite_graphBoundary_quasiHalfLine hconn hf)

/-- Along any walk whose vertices avoid `graphBoundary Γ H`, membership in `H` is invariant. -/
theorem mem_iff_mem_of_walk_disjoint_graphBoundary {V : Type*} {Γ : SimpleGraph V}
    {H : Set V} {a b : V} (w : Γ.Walk a b) (hw : ∀ v ∈ w.support, v ∉ graphBoundary Γ H) :
    a ∈ H ↔ b ∈ H := by
  have hfwd : ∀ {x y : V} (p : Γ.Walk x y),
      (∀ v ∈ p.support, v ∉ graphBoundary Γ H) → x ∈ H → y ∈ H := by
    intro x y p hp hx
    induction p with
    | nil => exact hx
    | @cons u z _ hadj p' ih =>
      have hu : u ∉ graphBoundary Γ H := hp u (SimpleGraph.Walk.start_mem_support _)
      have hz : z ∈ H := by by_contra hz'; exact hu ⟨hx, z, hz', hadj⟩
      exact ih (fun v hv ↦ hp v (List.mem_cons_of_mem u hv)) hz
  refine ⟨hfwd w hw, hfwd w.reverse fun v hv ↦ hw v ?_⟩
  rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv

private lemma dist_mem_support_le_length {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    (w : Γ.Walk a b) (hu : u ∈ w.support) : Γ.dist u a ≤ w.length ∧ Γ.dist u b ≤ w.length := by
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hu
  obtain ⟨k, rfl, hk⟩ := hu
  have h1 : Γ.dist (w.getVert k) a ≤ k := by
    rw [SimpleGraph.dist_comm]
    simpa [SimpleGraph.Walk.getVert_zero] using walk_dist_getVert_le w (Nat.zero_le k) hk
  have h2 : Γ.dist (w.getVert k) b ≤ w.length - k := by
    simpa [SimpleGraph.Walk.getVert_length] using walk_dist_getVert_le w hk le_rfl
  exact ⟨h1.trans hk, h2.trans (Nat.sub_le _ _)⟩

private lemma symmDiff_perm_image_subset_graphNbhd {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {H : Set V} (φ : Equiv.Perm V) {d : ℕ}
    (hd : ∀ x : V, Γ.dist x (φ x) ≤ d) :
    H ∆ (φ '' H) ⊆ graphNbhd Γ d (graphBoundary Γ H) := by
  intro z hz
  have hcross : ∀ {a b : V} (w : Γ.Walk a b), a ∈ H → b ∉ H →
      ∃ u ∈ graphBoundary Γ H, u ∈ w.support := fun w ha hb ↦ by
    by_contra! hnone
    exact hb ((mem_iff_mem_of_walk_disjoint_graphBoundary w fun v hv hb' ↦ hnone v hb' hv).mp ha)
  rcases mem_symmDiff.mp hz with ⟨hzH, hzIm⟩ | ⟨⟨x, hxH, rfl⟩, hzH⟩
  · have hxz : φ.symm z ∉ H := fun h ↦ hzIm ⟨φ.symm z, h, φ.apply_symm_apply z⟩
    have hdist : Γ.dist z (φ.symm z) ≤ d := by
      have h1 := hd (φ.symm z)
      rwa [φ.apply_symm_apply, SimpleGraph.dist_comm] at h1
    obtain ⟨w, hw⟩ := exists_walk_of_dist_le hconn hdist
    obtain ⟨u, huB, huW⟩ := hcross w hzH hxz
    exact (mem_graphNbhd_iff_dist_le_of_connected hconn).mpr
      ⟨u, huB, (dist_mem_support_le_length w huW).1.trans hw⟩
  · obtain ⟨w, hw⟩ := exists_walk_of_dist_le hconn (hd x)
    obtain ⟨u, huB, huW⟩ := hcross w hxH hzH
    exact (mem_graphNbhd_iff_dist_le_of_connected hconn).mpr
      ⟨u, huB, (dist_mem_support_le_length w huW).2.trans hw⟩

/-- For every $g \in G$, the symmetric difference $Y \triangle (g \cdot Y)$ is finite. -/
theorem finite_symmDiff_smul_quasiHalfLine {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hconn : (SimpleGraph.leftSchreier G (X := X) S).Connected)
    {α β γ : ℝ} {f : X → ℤ}
    (hf : IntQuasiIsometry (SimpleGraph.leftSchreier G (X := X) S) α β γ f) (g : G) :
    (quasiHalfLine f ∆ (g • quasiHalfLine f)).Finite := by
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hFin
  have hsmul : g • quasiHalfLine f = (MulAction.toPerm g : Equiv.Perm X) '' quasiHalfLine f := by
    ext x; simp [Set.mem_smul_set]
  rw [hsmul]
  exact (finite_graphNbhd (Group.wordLength S g)
    (finite_graphBoundary_quasiHalfLine hconn hf)).subset
    (symmDiff_perm_image_subset_graphNbhd hconn (MulAction.toPerm g) fun x ↦
      dist_smul_le_wordLength hGen x g)

/-- **Lemma 3.8 (`le:cocycle`)**: for every $g \in G$, $(g \cdot Y) \setminus Y$ is finite. -/
theorem finite_smul_quasiHalfLine_sdiff {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hconn : (SimpleGraph.leftSchreier G (X := X) S).Connected)
    {α β γ : ℝ} {f : X → ℤ}
    (hf : IntQuasiIsometry (SimpleGraph.leftSchreier G (X := X) S) α β γ f) (g : G) :
    ((g • quasiHalfLine f) \ quasiHalfLine f).Finite :=
  (finite_symmDiff_smul_quasiHalfLine hFin hGen hconn hf g).subset
    fun _ hx ↦ mem_symmDiff.mpr (Or.inr hx)

/-- **Lemma 3.14 (`le:d_phi`)**: every piecewise $G$-map on $X$ has uniformly bounded
displacement in the left Schreier graph of a generating set $S$. -/
theorem piecewiseDispBound {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (φ : MulAction.piecewiseSubgroup G X) :
    ∃ dφ : ℕ, ∀ x : X,
      (SimpleGraph.leftSchreier G (X := X) S).dist x ((φ : Equiv.Perm X) x) ≤ dφ := by
  classical
  obtain ⟨T, hT⟩ := MulAction.mem_piecewiseSubgroup_iff_finset.mp φ.2
  refine ⟨T.sup (Group.wordLength S), fun x ↦ ?_⟩
  obtain ⟨t, ht, htx⟩ := hT x
  rw [htx]
  exact (dist_smul_le_wordLength hGen x t).trans (Finset.le_sup ht)

/-- Supremum word-length displacement bound for `epsOrbitHom x₀ φ` from any locally constant
orbit cocycle witnessing `φ ∈ [[G ↷ Ω]]`. -/
theorem dist_epsOrbitHom_le_sup_wordLength_of_isOrbitCocycle {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [CompactSpace Ω] [MulAction G Ω] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (x₀ : Ω) {φ : MulAction.topologicalFullGroup G Ω}
    {c : LocallyConstant Ω G} (hc : MulAction.IsOrbitCocycle c (φ : Ω ≃ₜ Ω))
    (y : MulAction.orbit G x₀) :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S).dist y
      ((epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y) ≤
        c.range_finite.toFinset.sup (Group.wordLength S) := by
  have heq : (epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y = c y.1 • y := by
    apply Subtype.ext
    rw [coe_epsOrbitHom_apply]
    exact (MulAction.isOrbitCocycle_iff.mp hc) y.1
  rw [heq]
  exact (dist_smul_le_wordLength hGen y (c y.1)).trans
    (Finset.le_sup (c.range_finite.mem_toFinset.mpr (mem_range_self y.1)))

/-- Exact `orbitCocycle` supremum bound for the graph displacement of `epsOrbitHom x₀ φ` on
the left Schreier graph of `MulAction.orbit G x₀`. -/
theorem dist_epsOrbitHom_le_sup_wordLength_orbitCocycle {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [CompactSpace Ω] [MulAction G Ω] [MulAction.IsTopologicallyFree G Ω]
    {S : Set G} (hGen : Subgroup.closure S = ⊤) (x₀ : Ω)
    (φ : MulAction.topologicalFullGroup G Ω) (y : MulAction.orbit G x₀) :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S).dist y
      ((epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y) ≤
        (MulAction.orbitCocycle φ).range_finite.toFinset.sup (Group.wordLength S) :=
  dist_epsOrbitHom_le_sup_wordLength_of_isOrbitCocycle hGen x₀ (MulAction.orbitCocycle_spec φ) y

/-- **Proposition 3.9 (`prop:cocycle`)**: for every piecewise map $\varphi \in \mathrm{PW}(G
\curvearrowright X)$, the symmetric difference $Y \triangle \varphi(Y)$ is finite. -/
theorem finite_symmDiff_piecewise_quasiHalfLine {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hconn : (SimpleGraph.leftSchreier G (X := X) S).Connected)
    {α β γ : ℝ} {f : X → ℤ}
    (hf : IntQuasiIsometry (SimpleGraph.leftSchreier G (X := X) S) α β γ f)
    (φ : MulAction.piecewiseSubgroup G X) :
    (quasiHalfLine f ∆ (φ • quasiHalfLine f)).Finite := by
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hFin
  obtain ⟨dφ, hdφ⟩ := piecewiseDispBound hGen φ
  have hsmul : φ • quasiHalfLine f = (φ : Equiv.Perm X) '' quasiHalfLine f := by
    ext x; simp only [Set.mem_smul_set, Set.mem_image]; rfl
  rw [hsmul]
  exact (finite_graphNbhd dφ (finite_graphBoundary_quasiHalfLine hconn hf)).subset
    (symmDiff_perm_image_subset_graphNbhd hconn (φ : Equiv.Perm X) hdφ)

/-- **Definition 3.10 (`def:cocycle`)**: the finite symmetric-difference cocycle
$c_\varphi = Y \triangle \varphi(Y)$ on the piecewise group
$\mathrm{PW}(G \curvearrowright X)$. -/
def piecewiseCocycle (G : Type*) {X : Type*} [Group G] [MulAction G X] (Y : Set X)
    (φ : MulAction.piecewiseSubgroup G X) : Set X :=
  Y ∆ (φ • Y)

/-- Definitional unfolding of `piecewiseCocycle`. -/
theorem piecewiseCocycle_def (G : Type*) {X : Type*} [Group G] [MulAction G X] (Y : Set X) :
    piecewiseCocycle G Y = fun φ : MulAction.piecewiseSubgroup G X ↦ Y ∆ (φ • Y) := by rfl

/-- Pointwise evaluation of `piecewiseCocycle`. -/
@[simp, grind =]
theorem piecewiseCocycle_apply (G : Type*) {X : Type*} [Group G] [MulAction G X] (Y : Set X)
    (φ : MulAction.piecewiseSubgroup G X) :
    piecewiseCocycle G Y φ = Y ∆ (φ • Y) := by rfl

/-- `piecewiseCocycle G (quasiHalfLine f)` is an `IsFiniteSymmDiffCocycle`. -/
theorem isFiniteSymmDiffCocycle_piecewiseCocycle {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hconn : (SimpleGraph.leftSchreier G (X := X) S).Connected)
    {α β γ : ℝ} {f : X → ℤ}
    (hf : IntQuasiIsometry (SimpleGraph.leftSchreier G (X := X) S) α β γ f) :
    MulAction.IsFiniteSymmDiffCocycle (piecewiseCocycle G (quasiHalfLine f)) := by
  rw [piecewiseCocycle_def]
  exact MulAction.isFiniteSymmDiffCocycle_symmDiff_smul (quasiHalfLine f)
    (finite_symmDiff_piecewise_quasiHalfLine hFin hGen hconn hf)

/-- **Remark 3.11 (`rem:cocycle`)**: restriction of `piecewiseCocycle` to the topological full
group $[[G \curvearrowright \Omega]]$ acting on the orbit $G \cdot x_0$ via `epsOrbitHom x₀`. -/
def fullGroupCocycle {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (Y : Set (MulAction.orbit G x₀))
    (φ : MulAction.topologicalFullGroup G Ω) : Set (MulAction.orbit G x₀) :=
  Y ∆ (epsOrbitHom x₀ φ • Y)

/-- Definitional unfolding of `fullGroupCocycle`. -/
theorem fullGroupCocycle_def {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (Y : Set (MulAction.orbit G x₀)) :
    fullGroupCocycle x₀ Y = fun φ : MulAction.topologicalFullGroup G Ω ↦
      Y ∆ (epsOrbitHom x₀ φ • Y) := by rfl

/-- Pointwise evaluation of `fullGroupCocycle`. -/
@[simp, grind =]
theorem fullGroupCocycle_apply {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (Y : Set (MulAction.orbit G x₀))
    (φ : MulAction.topologicalFullGroup G Ω) :
    fullGroupCocycle x₀ Y φ = Y ∆ (epsOrbitHom x₀ φ • Y) := by rfl

/-- `fullGroupCocycle x₀ (quasiHalfLine f)` is an `IsFiniteSymmDiffCocycle` for the induced
action of $[[G \curvearrowright \Omega]]$ on $G \cdot x_0$ via `epsOrbitHom x₀`. -/
theorem isFiniteSymmDiffCocycle_fullGroupCocycle {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [MulAction G Ω] [CompactSpace Ω] (x₀ : Ω) {S : Set G} (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {α β γ : ℝ} {f : MulAction.orbit G x₀ → ℤ}
    (hf : IntQuasiIsometry
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S) α β γ f) :
    @MulAction.IsFiniteSymmDiffCocycle (MulAction.topologicalFullGroup G Ω)
      (MulAction.orbit G x₀) _
      (MulAction.compHom (MulAction.orbit G x₀) (epsOrbitHom (G := G) x₀))
      (fullGroupCocycle x₀ (quasiHalfLine f)) := by
  let _ : MulAction (MulAction.topologicalFullGroup G Ω) (MulAction.orbit G x₀) :=
    MulAction.compHom (MulAction.orbit G x₀) (epsOrbitHom (G := G) x₀)
  rw [fullGroupCocycle_def]
  exact MulAction.isFiniteSymmDiffCocycle_symmDiff_smul (quasiHalfLine f) fun φ ↦
    finite_symmDiff_piecewise_quasiHalfLine hFin hGen (schreierOrbitConnected hGen x₀) hf
      (epsOrbitHom x₀ φ)

/-- The set stabilizer $[[G \curvearrowright \Omega]]_Y \le [[G \curvearrowright \Omega]]$ of a
subset $Y \subseteq G \cdot x_0$ under the orbit restriction `epsOrbitHom x₀`. -/
def orbitSetStabilizer {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (Y : Set (MulAction.orbit G x₀)) :
    Subgroup (MulAction.topologicalFullGroup G Ω) :=
  Subgroup.comap (epsOrbitHom x₀)
    (MulAction.stabilizer (MulAction.piecewiseSubgroup G (MulAction.orbit G x₀)) Y)

/-- Definitional unfolding of `orbitSetStabilizer`. -/
theorem orbitSetStabilizer_def {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (Y : Set (MulAction.orbit G x₀)) :
    orbitSetStabilizer x₀ Y = Subgroup.comap (epsOrbitHom x₀)
      (MulAction.stabilizer (MulAction.piecewiseSubgroup G (MulAction.orbit G x₀)) Y) := by rfl

/-- Membership characterization for `orbitSetStabilizer`. -/
@[simp, grind =]
theorem mem_orbitSetStabilizer_iff {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] {x₀ : Ω} {Y : Set (MulAction.orbit G x₀)}
    {φ : MulAction.topologicalFullGroup G Ω} :
    φ ∈ orbitSetStabilizer x₀ Y ↔ epsOrbitHom x₀ φ • Y = Y := by rfl

/-- **Remark 3.11 (`eq:kernel_stab`)**: the kernel subgroup of `fullGroupCocycle x₀ Y` equals
`orbitSetStabilizer x₀ Y`. -/
theorem kerSubgroup_fullGroupCocycle_eq_orbitSetStabilizer {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [MulAction G Ω] [CompactSpace Ω] {x₀ : Ω}
    {Y : Set (MulAction.orbit G x₀)}
    (hc : @MulAction.IsFiniteSymmDiffCocycle (MulAction.topologicalFullGroup G Ω)
      (MulAction.orbit G x₀) _
      (MulAction.compHom (MulAction.orbit G x₀) (epsOrbitHom (G := G) x₀))
      (fullGroupCocycle x₀ Y)) :
    @MulAction.IsFiniteSymmDiffCocycle.kerSubgroup (MulAction.topologicalFullGroup G Ω)
      (MulAction.orbit G x₀) _
      (MulAction.compHom (MulAction.orbit G x₀) (epsOrbitHom (G := G) x₀))
      (fullGroupCocycle x₀ Y) hc = orbitSetStabilizer x₀ Y := by
  ext φ
  rw [@MulAction.IsFiniteSymmDiffCocycle.mem_kerSubgroup_iff (MulAction.topologicalFullGroup G Ω)
    (MulAction.orbit G x₀) _
    (MulAction.compHom (MulAction.orbit G x₀) (epsOrbitHom (G := G) x₀))
    (fullGroupCocycle x₀ Y) hc φ,
    fullGroupCocycle_apply, ← Set.bot_eq_empty, symmDiff_eq_bot, eq_comm,
    mem_orbitSetStabilizer_iff]

end HalfLinesAndCocycles

/-! ### 5. Ends of a Bi-Infinite Geodesic (`def:N_phi`, `le:oneend`, `cor:oneend`) -/

section GeodesicEnds

/-- **Definition 3.15 (`def:N_phi`, positive end)**: $A \subseteq V$ contains $+\infty$ of $\ell$
if $\ell(k) \in A$ for all sufficiently large $k \in \mathbb{Z}$. -/
def PosEndIn {V : Type*} (ℓ : ℤ → V) (A : Set V) : Prop :=
  ∃ n : ℤ, ∀ k : ℤ, n ≤ k → ℓ k ∈ A

/-- Definitional unfolding of `PosEndIn`. -/
theorem posEndIn_def {V : Type*} (ℓ : ℤ → V) (A : Set V) :
    PosEndIn ℓ A = ∃ n : ℤ, ∀ k : ℤ, n ≤ k → ℓ k ∈ A := by rfl

/-- Logical characterization of `PosEndIn`. -/
@[simp, grind =]
theorem posEndIn_iff {V : Type*} {ℓ : ℤ → V} {A : Set V} :
    PosEndIn ℓ A ↔ ∃ n : ℤ, ∀ k : ℤ, n ≤ k → ℓ k ∈ A := by rfl

/-- **Definition 3.15 (`def:N_phi`, negative end)**: $A \subseteq V$ contains $-\infty$ of $\ell$
if $\ell(k) \in A$ for all sufficiently negative $k \in \mathbb{Z}$. -/
def NegEndIn {V : Type*} (ℓ : ℤ → V) (A : Set V) : Prop :=
  ∃ n : ℤ, ∀ k : ℤ, k ≤ n → ℓ k ∈ A

/-- Definitional unfolding of `NegEndIn`. -/
theorem negEndIn_def {V : Type*} (ℓ : ℤ → V) (A : Set V) :
    NegEndIn ℓ A = ∃ n : ℤ, ∀ k : ℤ, k ≤ n → ℓ k ∈ A := by rfl

/-- Logical characterization of `NegEndIn`. -/
@[simp, grind =]
theorem negEndIn_iff {V : Type*} {ℓ : ℤ → V} {A : Set V} :
    NegEndIn ℓ A ↔ ∃ n : ℤ, ∀ k : ℤ, k ≤ n → ℓ k ∈ A := by rfl

/-- Reversing $\ell$ swaps `PosEndIn` and `NegEndIn`. -/
theorem posEndIn_neg_iff {V : Type*} {ℓ : ℤ → V} {A : Set V} :
    PosEndIn (fun k ↦ ℓ (-k)) A ↔ NegEndIn ℓ A := by
  simp only [posEndIn_iff, negEndIn_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, fun k hk ↦ by simpa using hn (-k) (by omega)⟩

/-- Reversing $\ell$ swaps `NegEndIn` and `PosEndIn`. -/
theorem negEndIn_neg_iff {V : Type*} {ℓ : ℤ → V} {A : Set V} :
    NegEndIn (fun k ↦ ℓ (-k)) A ↔ PosEndIn ℓ A := by
  simpa using (posEndIn_neg_iff (ℓ := fun k ↦ ℓ (-k)) (A := A)).symm

/-- Disjointness of positive-end containment for a set and its complement. -/
theorem not_posEndIn_compl {V : Type*} {ℓ : ℤ → V} {A : Set V} (h : PosEndIn ℓ A) :
    ¬ PosEndIn ℓ Aᶜ := by
  rintro ⟨n₂, hn₂⟩; obtain ⟨n₁, hn₁⟩ := h
  exact hn₂ (max n₁ n₂) (le_max_right _ _) (hn₁ (max n₁ n₂) (le_max_left _ _))

/-- Disjointness of negative-end containment for a set and its complement. -/
theorem not_negEndIn_compl {V : Type*} {ℓ : ℤ → V} {A : Set V} (h : NegEndIn ℓ A) :
    ¬ NegEndIn ℓ Aᶜ := by
  rintro ⟨n₂, hn₂⟩; obtain ⟨n₁, hn₁⟩ := h
  exact hn₂ (min n₁ n₂) (min_le_right _ _) (hn₁ (min n₁ n₂) (min_le_left _ _))

/-- **Definition 3.15 (`def:N_phi`)**: the stabilizer pattern radius
$N_\varphi = 6m + R + 2 d_\varphi$. -/
def stabRadiusBound (m R dφ : ℕ) : ℕ := 6 * m + R + 2 * dφ

/-- Definitional unfolding of `stabRadiusBound`. -/
theorem stabRadiusBound_def (m R dφ : ℕ) :
    stabRadiusBound m R dφ = 6 * m + R + 2 * dφ := by rfl

private lemma walk_between_geodesic_pos_outside {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) {r : ℕ} {a b : ℤ} (hab : a ≤ b) (ha : (r : ℤ) + 1 ≤ a) :
    ∃ w : Γ.Walk (ℓ a) (ℓ b), ∀ v ∈ w.support, v ∉ Γ.graphBall (ℓ 0) r := by
  have hk_not : ∀ k : ℤ, (r : ℤ) + 1 ≤ k → ℓ k ∉ Γ.graphBall (ℓ 0) r := fun k hk ⟨p, hp⟩ ↦ by
    have hdist := (SimpleGraph.dist_le p).trans hp
    rw [hℓ.dist_apply, zero_sub, Int.natAbs_neg] at hdist
    omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ hk_not a ha
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : Γ.Adj (ℓ (a + n)) (ℓ (a + (n + 1 : ℕ))) := by
      simpa [Nat.cast_add, add_assoc] using hℓ.adj_succ (a + n)
    refine ⟨w.concat hadj, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hvw | rfl
    · exact hw v hvw
    · exact hk_not (a + (n + 1 : ℕ)) (by omega)

private lemma not_mem_of_not_posEndIn {V : Type*} {Γ : SimpleGraph V} {ℓ : ℤ → V}
    (hℓ : IsBiInfiniteGeodesic Γ ℓ) {A : Set V} {r : ℕ}
    (hr : graphBoundary Γ A ⊆ Γ.graphBall (ℓ 0) r) (hnpos : ¬ PosEndIn ℓ A) :
    ∀ k : ℤ, (r : ℤ) + 1 ≤ k → ℓ k ∉ A := by
  have hex : ∃ k₀ : ℤ, (r : ℤ) + 1 ≤ k₀ ∧ ℓ k₀ ∉ A := by
    by_contra! hno; exact hnpos ⟨(r : ℤ) + 1, hno⟩
  obtain ⟨k₀, hk₀_ge, hk₀_not⟩ := hex
  intro k hk
  wlog hle : k₀ ≤ k generalizing k₀ k
  · obtain ⟨w, hw⟩ := walk_between_geodesic_pos_outside hℓ (le_of_not_ge hle) hk
    exact fun hmem ↦ hk₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
      fun v hv hb ↦ hw v hv (hr hb)).mp hmem)
  obtain ⟨w, hw⟩ := walk_between_geodesic_pos_outside hℓ hle hk₀_ge
  exact fun hmem ↦ hk₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
    fun v hv hb ↦ hw v hv (hr hb)).mpr hmem)

/-- **Lemma 3.16 (`le:oneend`, first half)**: if $A \subseteq V$ is infinite and has finite
boundary $\partial A$, then $A$ contains at least one end ($+\infty$ or $-\infty$) of $\ell$. -/
theorem exists_end_of_infinite_finite_boundary {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ)
    {m : ℕ} (hm : ∀ x : V, ∃ k : ℤ, Γ.dist x (ℓ k) ≤ m)
    {A : Set V} (hA_inf : A.Infinite) (hdA : (graphBoundary Γ A).Finite) :
    PosEndIn ℓ A ∨ NegEndIn ℓ A := by
  by_contra! hneither
  obtain ⟨r, hr⟩ := SimpleGraph.exists_subset_graphBall_of_finite hconn (ℓ 0) hdA
  have hpos_out := not_mem_of_not_posEndIn hℓ hr hneither.1
  have hneg_out : ∀ k : ℤ, k ≤ -(r : ℤ) - 1 → ℓ k ∉ A := fun k hk ↦ by
    have hneg_pos : ¬ PosEndIn (fun k ↦ ℓ (-k)) A := by
      rw [posEndIn_neg_iff]; exact hneither.2
    have hneg := not_mem_of_not_posEndIn hℓ.neg hr hneg_pos
    simpa using hneg (-k) (by omega)
  have hA_sub : A ⊆ Γ.graphBall (ℓ 0) (r + m) := fun y hyA ↦ by
    by_contra hy_out
    rw [mem_graphBall_iff_dist_le_of_connected hconn, not_le] at hy_out
    obtain ⟨k, hk_dist⟩ := hm y
    have hk_natAbs : r < k.natAbs := by
      have htri : Γ.dist (ℓ 0) y ≤ Γ.dist (ℓ 0) (ℓ k) + Γ.dist (ℓ k) y := hconn.dist_triangle
      rw [hℓ.dist_apply, zero_sub, Int.natAbs_neg, SimpleGraph.dist_comm (u := ℓ k) (v := y)]
        at htri
      omega
    have hℓk_not : ℓ k ∉ A := by
      rcases le_or_gt 0 k with hk0 | hk0
      · exact hpos_out k (by omega)
      · exact hneg_out k (by omega)
    obtain ⟨w, hw⟩ := exists_walk_of_dist_le hconn hk_dist
    have hdisj : ∀ v ∈ w.support, v ∉ graphBoundary Γ A := fun v hv hb ↦ by
      have hdist_vy : Γ.dist v y ≤ m := (dist_mem_support_le_length w hv).1.trans hw
      have htri : Γ.dist (ℓ 0) y ≤ Γ.dist (ℓ 0) v + Γ.dist v y := hconn.dist_triangle
      have hv_ball : Γ.dist (ℓ 0) v ≤ r :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hr hb)
      omega
    exact hℓk_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w hdisj).mp hyA)
  exact hA_inf ((SimpleGraph.finite_graphBall Γ (ℓ 0) (r + m)).subset hA_sub)

/-- **Lemma 3.16 (`le:oneend`)**: if $A$ and $A^c$ are both infinite and $\partial A$ is finite,
then $A$ contains exactly one end of $\ell$. -/
theorem unique_end_of_infinite_compl_finite_boundary {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ)
    {m : ℕ} (hm : ∀ x : V, ∃ k : ℤ, Γ.dist x (ℓ k) ≤ m)
    {A : Set V} (hA_inf : A.Infinite) (hAc_inf : Aᶜ.Infinite)
    (hdA : (graphBoundary Γ A).Finite) :
    (PosEndIn ℓ A ∧ ¬ NegEndIn ℓ A) ∨ (NegEndIn ℓ A ∧ ¬ PosEndIn ℓ A) := by
  have h1 := exists_end_of_infinite_finite_boundary hconn hℓ hm hA_inf hdA
  have h2 := exists_end_of_infinite_finite_boundary hconn hℓ hm hAc_inf
    (finite_graphBoundary_compl_of_finite hdA)
  rcases h1 with hpos | hneg
  · refine Or.inl ⟨hpos, fun hn ↦ ?_⟩
    rcases h2 with hpc | hnc
    · exact not_posEndIn_compl hpos hpc
    · exact not_negEndIn_compl hn hnc
  · refine Or.inr ⟨hneg, fun hp ↦ ?_⟩
    rcases h2 with hpc | hnc
    · exact not_posEndIn_compl hp hpc
    · exact not_negEndIn_compl hneg hnc

/-- **Corollary 3.17 (`cor:oneend`)**: in a locally finite connected simple graph admitting an
integer quasi-isometry $f$, there exists a bi-infinite geodesic $\ell$ whose positive end lies in
$Y = \{x \mid 0 \le f(x)\}$ and whose negative end lies in $Y^c$. -/
theorem exists_biInfiniteGeodesic_quasiHalfLine_ends {V : Type*} {Γ : SimpleGraph V}
    [Γ.LocallyFinite] (hconn : Γ.Connected) {α β γ : ℝ} {f : V → ℤ}
    (hf : IntQuasiIsometry Γ α β γ f) :
    ∃ ℓ : ℤ → V, IsBiInfiniteGeodesic Γ ℓ ∧
      PosEndIn ℓ (quasiHalfLine f) ∧ ¬ NegEndIn ℓ (quasiHalfLine f) ∧
      NegEndIn ℓ (quasiHalfLine f)ᶜ := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_biInfiniteGeodesic_of_intQuasiIsometry hconn hf
  have hm : ∀ x : V, ∃ k : ℤ, Γ.dist x (ℓ₀ k) ≤ mGeodConst α β := fun x ↦ by
    obtain ⟨k, hk⟩ := subset_graphNbhd_biInfiniteGeodesic_of_intQuasiIsometry hconn hf hℓ₀ x
    exact ⟨k, SimpleGraph.dist_comm.trans_le
      ((mem_graphBall_iff_dist_le_of_connected hconn).mp hk)⟩
  have hdY := finite_graphBoundary_quasiHalfLine hconn hf
  have huniq := unique_end_of_infinite_compl_finite_boundary hconn hℓ₀ hm
    (infinite_quasiHalfLine hf) (infinite_compl_quasiHalfLine hf) hdY
  have hc := exists_end_of_infinite_finite_boundary hconn hℓ₀ hm
    (infinite_compl_quasiHalfLine hf) (finite_graphBoundary_compl_of_finite hdY)
  rcases huniq with ⟨hpos, hnneg⟩ | ⟨hneg, hnpos⟩
  · refine ⟨ℓ₀, hℓ₀, hpos, hnneg, ?_⟩
    rcases hc with hpc | hnc
    · exact absurd hpc (not_posEndIn_compl hpos)
    · exact hnc
  · refine ⟨fun k ↦ ℓ₀ (-k), hℓ₀.neg, by rwa [posEndIn_neg_iff], by rwa [negEndIn_neg_iff], ?_⟩
    rcases hc with hpc | hnc
    · rwa [negEndIn_neg_iff]
    · exact absurd hnc (not_negEndIn_compl hneg)

end GeodesicEnds

end Papers.arxiv_2101_02042

end

end
