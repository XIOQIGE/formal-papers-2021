module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08036.TorusGrading
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Root Lattice Grading, Laurent Trivialization, and Surjectivity of Torus Quotients

Root-lattice spanning-tree basis, Laurent polynomial trivialization of group-graded algebras,
`RootLattice n`-grading on `Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h)`, and surjectivity of
the GIT quotient morphism for `T = SLDiagTorus K n` acting on torus-weight-homogeneous Plücker
quotients over an infinite field `K` with `0 < k` and `Nat.Coprime k n`.

## Main declarations

- `RootLattice`, `rootEdge`, `rootLatticeEquivFin`: root lattice of rank `n - 1`.
- `exists_spanning_tree_edges_of_connected`: spanning tree yielding a `ℤ`-basis of `RootLattice n`.
- `laurent_trivialization_of_spanning_units`, `isStandardSmoothOfRelativeDimension_laurent`,
  `laurentRetraction`, `laurentRetraction_surjective`, `surjective_comap_of_graded_retraction`:
  Laurent trivialization, standard smoothness, retraction, and prime spectrum surjectivity.
- `totalDegHomogeneousIdeal`, `pluckerTotalGrading`, `gradedAlgebraPluckerTotalGrading`,
  `torusInvariantsSubalgebra`, `gradedAlgebraTorusInvariants`, `awayRootPiece`,
  `mk_mem_awayRootPiece`, `gradedAlgebra_awayRootPiece`: `RootLattice n`-grading on `Away`.
- `surjective_partialMap_torusQuotient`: surjectivity of the GIT quotient morphism.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory DirectSum HomogeneousLocalization MvPolynomial
  Module.Grassmannian
open scoped BigOperators

universe u

/-! ### 1. Root Lattice and Spanning-Tree Basis -/

section RootLattice

/-- The root lattice `RootLattice n = { e : Fin n → ℤ // ∑ i, e i = 0 }`, the `ℤ`-submodule of
zero-sum integer vectors in `Fin n → ℤ`. -/
abbrev RootLattice (n : ℕ) : Type :=
  { e : Fin n → ℤ // ∑ i : Fin n, e i = 0 }

/-- `AddCommGroup` structure on `RootLattice n`. -/
scoped instance instAddCommGroupRootLattice (n : ℕ) : AddCommGroup (RootLattice n) where
  add a b := ⟨a.1 + b.1, by simp [Finset.sum_add_distrib, a.2, b.2]⟩
  zero := ⟨0, by simp⟩
  neg a := ⟨-a.1, by simp [a.2]⟩
  sub a b := ⟨a.1 - b.1, by simp [Finset.sum_sub_distrib, a.2, b.2]⟩
  nsmul m a := ⟨m • a.1, by simp [Pi.smul_apply, ← Finset.mul_sum, a.2]⟩
  zsmul m a := ⟨m • a.1, by simp [Pi.smul_apply, ← Finset.mul_sum, a.2]⟩
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  zero_add a := Subtype.ext (zero_add _)
  add_zero a := Subtype.ext (add_zero _)
  neg_add_cancel a := Subtype.ext (neg_add_cancel _)
  add_comm a b := Subtype.ext (add_comm _ _)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero a := Subtype.ext (zero_nsmul _)
  nsmul_succ m a := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' a := Subtype.ext (zero_zsmul _)
  zsmul_succ' m a := Subtype.ext (funext fun i ↦ by
    change ((m + 1 : ℕ) : ℤ) * a.1 i = (m : ℤ) * a.1 i + a.1 i
    push_cast; ring)
  zsmul_neg' m a := Subtype.ext (funext fun i ↦ by
    change (Int.negSucc m) * a.1 i = -(((m + 1 : ℕ) : ℤ) * a.1 i)
    rw [Int.negSucc_eq]; push_cast; ring)

/-- `Module ℤ (RootLattice n)` structure induced from `AddCommGroup`. -/
scoped instance instModuleIntRootLattice (n : ℕ) : Module ℤ (RootLattice n) :=
  AddCommGroup.toIntModule (RootLattice n)

@[scoped simp, scoped grind =] theorem rootLattice_zero_val {n : ℕ} (i : Fin n) :
    (0 : RootLattice n).1 i = 0 := rfl
@[scoped simp, scoped grind =] theorem rootLattice_add_val {n : ℕ} (a b : RootLattice n)
    (i : Fin n) : (a + b).1 i = a.1 i + b.1 i := rfl
@[scoped simp, scoped grind =] theorem rootLattice_sub_val {n : ℕ} (a b : RootLattice n)
    (i : Fin n) : (a - b).1 i = a.1 i - b.1 i := rfl
@[scoped simp, scoped grind =] theorem rootLattice_neg_val {n : ℕ} (a : RootLattice n)
    (i : Fin n) : (-a).1 i = -a.1 i := rfl
@[scoped simp, scoped grind =] theorem rootLattice_zsmul_val {n : ℕ} (c : ℤ) (a : RootLattice n)
    (i : Fin n) : (c • a).1 i = c * a.1 i := rfl

/-- The elementary root vector `rootEdge a b = Pi.single b 1 - Pi.single a 1 : RootLattice n`. -/
@[expose]
def rootEdge {n : ℕ} (a b : Fin n) : RootLattice n :=
  ⟨Pi.single b (1 : ℤ) - Pi.single a (1 : ℤ), by
    classical
    simp [Finset.sum_sub_distrib, Pi.single_apply]⟩

/-- Definitional formula for `rootEdge a b`. -/
@[simp, grind =]
theorem rootEdge_val {n : ℕ} (a b i : Fin n) :
    (rootEdge a b).1 i = (if i = b then (1 : ℤ) else 0) - (if i = a then 1 else 0) := by
  classical
  simp [rootEdge, Pi.single_apply]

/-- `RootLattice n` is linearly equivalent to `Fin (n - 1) → ℤ` whenever `1 ≤ n`. -/
def rootLatticeEquivFin {n : ℕ} (hn : 1 ≤ n) : RootLattice n ≃ₗ[ℤ] (Fin (n - 1) → ℤ) where
  toFun e r := e.1 ⟨r.1 + 1, by omega⟩
  invFun f :=
    ⟨fun i ↦ if h : i.1 = 0 then -(∑ r : Fin (n - 1), f r) else f ⟨i.1 - 1, by omega⟩, by
      classical
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
      simp only [↓reduceDIte]
      have hbij : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
          (if h : i.1 = 0 then -(∑ r : Fin (n - 1), f r) else f ⟨i.1 - 1, by omega⟩) =
          ∑ r : Fin (n - 1), f r := by
        refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - 1, by
            have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
          have h2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp [Finset.mem_erase, Fin.ext_iff]
        · intro i hi
          have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [hne]
      rw [hbij, neg_add_cancel]⟩
  map_add' a b := by ext r; rfl
  map_smul' c a := by ext r; rfl
  left_inv e := by
    classical
    ext i
    dsimp only
    split_ifs with h0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi]
      have hsum := e.2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hsum
      have hbij : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), e.1 i =
          ∑ r : Fin (n - 1), e.1 ⟨r.1 + 1, by omega⟩ := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1 - 1, by
            have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hne0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            have hjlt : j.1 < n := j.2
            omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
          have h2 : j₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
          have hval : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp [Finset.mem_erase, Fin.ext_iff]
        · intro j hj
          have hne : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have h1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by
            change j.1 - 1 + 1 = j.1
            omega)
          rw [h1]
      rw [hbij] at hsum
      linarith
    · have h0' : i.1 ≠ 0 := h0
      have h1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by
        change i.1 - 1 + 1 = i.1
        omega)
      rw [h1]
  right_inv f := by
    ext r
    simp

/-- `RootLattice n` is a finite free `ℤ`-module for all `n : ℕ`. -/
scoped instance instModuleFreeRootLattice (n : ℕ) : Module.Free ℤ (RootLattice n) := by
  cases n with
  | zero =>
    let _ : Subsingleton (RootLattice 0) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact Module.Free.of_subsingleton ℤ (RootLattice 0)
  | succ m =>
    exact Module.Free.of_equiv (rootLatticeEquivFin (n := m + 1) (by omega)).symm

/-- `RootLattice n` is finitely generated over `ℤ` for all `n : ℕ`. -/
scoped instance instModuleFiniteRootLattice (n : ℕ) : Module.Finite ℤ (RootLattice n) := by
  cases n with
  | zero =>
    let _ : Subsingleton (RootLattice 0) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact Module.Finite.of_basis (Module.Basis.empty (RootLattice 0) (ι := Empty))
  | succ m =>
    exact Module.Finite.equiv (rootLatticeEquivFin (n := m + 1) (by omega)).symm

/-- Given any connected simple graph `G` on `Fin n` (`1 ≤ n`), there exist `n - 1` edges
`e : Fin (n - 1) → Fin n × Fin n` of `G` whose difference vectors `rootEdge (e r).1 (e r).2`
form a `ℤ`-basis of `RootLattice n`. -/
theorem exists_spanning_tree_edges_of_connected {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    ∃ (e : Fin (n - 1) → Fin n × Fin n),
      (∀ r, G.Adj (e r).1 (e r).2) ∧
      ∃ b : Module.Basis (Fin (n - 1)) ℤ (RootLattice n),
        ∀ r, b r = rootEdge (e r).1 (e r).2 := by
  classical
  have hbasis_tree : ∀ (m : ℕ), m ≤ n - 1 →
      ∃ (V : Finset (Fin n)) (e : Fin m → Fin n × Fin n),
        V.card = m + 1 ∧
        (∀ r, G.Adj (e r).1 (e r).2) ∧
        (∀ r, (e r).1 ∈ V ∧ (e r).2 ∈ V) ∧
        (∀ x : RootLattice n, (∀ i ∉ V, x.1 i = 0) →
          ∃! c : Fin m → ℤ, ∑ r : Fin m, c r • rootEdge (e r).1 (e r).2 = x) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨{⟨0, by omega⟩}, Fin.elim0, by simp, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_⟩
      intro x hx
      refine ⟨Fin.elim0, ?_, fun c _ ↦ funext fun r ↦ Fin.elim0 r⟩
      ext i
      simp only [Finset.univ_eq_empty, Finset.sum_empty, rootLattice_zero_val]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi
        have hsum := x.2
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at hsum
        · exact hsum.symm
        · intro j _ hj
          exact hx j (by simpa using hj)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · exact (hx i (by simpa using hi)).symm
    | succ m ih =>
      obtain ⟨V, e, hVcard, hadj, hmem, huniq⟩ := ih (by omega)
      have hne_compl : (Finset.univ \ V).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_univ, Fintype.card_fin, hVcard] at hle
        omega
      obtain ⟨u₀, hu₀⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w₀, hw₀⟩ := hne_compl
      have hwalk_edge : ∀ {x y : Fin n} (p : G.Walk x y), x ∈ V → y ∉ V →
          ∃ a ∈ V, ∃ b ∉ V, G.Adj a b := by
        intro x y p
        induction p with
        | nil => intro hx hy; exact absurd hx hy
        | @cons u v w huv p ihp =>
          intro hu hw
          by_cases hv : v ∈ V
          · exact ihp hv hw
          · exact ⟨u, hu, v, hv, huv⟩
      obtain ⟨a, haV, b, hbV, hab⟩ :=
        hwalk_edge (hconn u₀ w₀).some hu₀ (Finset.mem_sdiff.mp hw₀).2
      have hba : b ≠ a := fun h ↦ hbV (h ▸ haV)
      let V' : Finset (Fin n) := insert b V
      let e' : Fin (m + 1) → Fin n × Fin n := Fin.snoc e (a, b)
      refine ⟨V', e', ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbV, hVcard]
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa [e'] using hab
        · intro r'; simpa [e'] using hadj r'
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simp [e', V', haV]
        · intro r'
          simp only [e', Fin.snoc_castSucc, V', Finset.mem_insert]
          exact ⟨Or.inr (hmem r').1, Or.inr (hmem r').2⟩
      · intro x hx
        let x₀ : RootLattice n := x - x.1 b • rootEdge a b
        have hx₀ : ∀ i ∉ V, x₀.1 i = 0 := by
          intro i hiV
          simp only [x₀, rootLattice_sub_val, rootLattice_zsmul_val, rootEdge_val]
          by_cases hib : i = b
          · subst hib
            simp [hba]
          · have hiV' : i ∉ V' := by simp [V', hib, hiV]
            have hia : i ≠ a := fun h ↦ hiV (h ▸ haV)
            simp [hx i hiV', hib, hia]
        obtain ⟨c₀, hc₀, hc₀_uniq⟩ := huniq x₀ hx₀
        refine ⟨Fin.snoc c₀ (x.1 b), ?_, ?_⟩
        · dsimp only
          rw [Fin.sum_univ_castSucc]
          simp only [e', Fin.snoc_castSucc, Fin.snoc_last]
          rw [hc₀]
          simp [x₀]
        · intro c hc
          have hcb : c (Fin.last m) = x.1 b := by
            have hval := congrArg (fun z : RootLattice n ↦ z.1 b) hc
            rw [Fin.sum_univ_castSucc] at hval
            have hsum_val : (∑ r : Fin m, c r.castSucc • rootEdge (e' r.castSucc).1
                (e' r.castSucc).2).1 b = 0 := by
              have hstep : ∀ (s : Finset (Fin m)),
                  (∑ r ∈ s, c r.castSucc • rootEdge (e' r.castSucc).1 (e' r.castSucc).2).1 b =
                    ∑ r ∈ s, (c r.castSucc • rootEdge (e' r.castSucc).1 (e' r.castSucc).2).1 b := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert r s hrs ihs =>
                  rw [Finset.sum_insert hrs, Finset.sum_insert hrs, rootLattice_add_val, ihs]
              rw [hstep]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              simp only [e', Fin.snoc_castSucc, rootLattice_zsmul_val, rootEdge_val]
              have h1 : b ≠ (e r).1 := fun h ↦ hbV (h ▸ (hmem r).1)
              have h2 : b ≠ (e r).2 := fun h ↦ hbV (h ▸ (hmem r).2)
              simp [h1, h2]
            rw [rootLattice_add_val, hsum_val, zero_add] at hval
            simp only [e', Fin.snoc_last, rootLattice_zsmul_val, rootEdge_val, ↓reduceIte,
              hba, sub_zero, mul_one] at hval
            exact hval
          have hc_rest : ∀ r : Fin m, c r.castSucc = c₀ r := by
            have hsum' : ∑ r : Fin m, c r.castSucc • rootEdge (e r).1 (e r).2 = x₀ := by
              rw [Fin.sum_univ_castSucc] at hc
              simp only [e', Fin.snoc_castSucc, Fin.snoc_last, hcb] at hc
              exact eq_sub_of_add_eq hc
            exact congrFun (hc₀_uniq (fun r ↦ c r.castSucc) hsum')
          ext r
          refine Fin.lastCases ?_ ?_ r
          · simp [hcb]
          · intro r'; simp [hc_rest r']
  obtain ⟨V, e, hVcard, hadj, -, huniq⟩ := hbasis_tree (n - 1) le_rfl
  have hVuniv : V = Finset.univ := Finset.eq_univ_of_card V (by rw [Fintype.card_fin]; omega)
  let φ : (Fin (n - 1) → ℤ) →ₗ[ℤ] RootLattice n :=
    Fintype.linearCombination ℤ (fun r ↦ rootEdge (e r).1 (e r).2)
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      have h1 : ∑ r : Fin (n - 1), c₁ r • rootEdge (e r).1 (e r).2 = φ c₂ := by
        simpa [φ, Fintype.linearCombination_apply] using h
      have h2 : ∑ r : Fin (n - 1), c₂ r • rootEdge (e r).1 (e r).2 = φ c₂ := by
        simp [φ, Fintype.linearCombination_apply]
      obtain ⟨c, _, hcuniq⟩ := huniq (φ c₂) (fun i hi ↦ absurd (hVuniv ▸ Finset.mem_univ i) hi)
      exact (hcuniq c₁ h1).trans (hcuniq c₂ h2).symm
    · intro x
      obtain ⟨c, hc, _⟩ := huniq x (fun i hi ↦ absurd (hVuniv ▸ Finset.mem_univ i) hi)
      exact ⟨c, by simpa [φ, Fintype.linearCombination_apply] using hc⟩
  let eqv : RootLattice n ≃ₗ[ℤ] (Fin (n - 1) →₀ ℤ) :=
    (LinearEquiv.ofBijective φ hbij).symm.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
  refine ⟨e, hadj, Module.Basis.ofRepr eqv, fun r ↦ ?_⟩
  apply eqv.injective
  rw [Module.Basis.repr_self]
  symm
  change (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm
      ((LinearEquiv.ofBijective φ hbij).symm (rootEdge (e r).1 (e r).2)) =
      Finsupp.single r 1
  apply (Finsupp.linearEquivFunOnFinite ℤ ℤ _).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (LinearEquiv.ofBijective φ hbij).injective
  rw [LinearEquiv.apply_symm_apply]
  change rootEdge (e r).1 (e r).2 =
    Fintype.linearCombination ℤ (fun s ↦ rootEdge (e s).1 (e s).2) (Finsupp.single r 1)
  rw [Fintype.linearCombination_apply, Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; simp [Finsupp.single_eq_of_ne hsr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

end RootLattice

/-! ### 2. Abstract Laurent Trivialization and Graded Retraction Surjectivity -/

section LaurentTrivialization

/-- If `B` is an `R`-algebra graded by an abelian group `Γ` with degree-`0` piece `R`
(`hB0`, `hinj`) and homogeneous units `u : Fin r → Bˣ` whose degrees `b i` form a `ℤ`-basis of `Γ`,
then `B` is isomorphic as an `R`-algebra to the Laurent polynomial ring
`Localization.Away (∏ i, X i : MvPolynomial (Fin r) R)`. -/
theorem laurent_trivialization_of_spanning_units {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]
    (hB0 : ∀ x ∈ ℬ 0, ∃ r : R, algebraMap R B r = x)
    (hinj : Function.Injective (algebraMap R B))
    {r : ℕ} (u : Fin r → Bˣ) (b : Module.Basis (Fin r) ℤ Γ)
    (hu : ∀ i : Fin r, (u i : B) ∈ ℬ (b i)) :
    Nonempty (B ≃ₐ[R]
      Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R))) := by
  classical
  let P : MvPolynomial (Fin r) R := ∏ i : Fin r, MvPolynomial.X i
  let L := Localization.Away P
  let φ : MvPolynomial (Fin r) R →ₐ[R] B := MvPolynomial.aeval (fun i ↦ (u i : B))
  have hφP : IsUnit (φ P) := by
    simp only [P, map_prod, φ, MvPolynomial.aeval_X]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ (u i).isUnit
  let Φ : L →ₐ[R] B := IsLocalization.Away.liftAlgHom (S := L) P hφP
  let uPow (γ : Γ) : Bˣ := ∏ i : Fin r, (u i) ^ (b.repr γ i)
  have hu_inv : ∀ i : Fin r, ((u i)⁻¹ : Bˣ).val ∈ ℬ (-b i) := by
    intro i
    have hone : (1 : B) = (u i : B) * ((u i)⁻¹ : Bˣ).val := by simp
    have hcomp_zero : ∀ γ : Γ, γ ≠ -b i →
        (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) γ : B) = 0 := by
      intro γ hγ
      have hsum : ((u i)⁻¹ : Bˣ).val =
          ∑ δ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support,
            (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) δ : B) := by
        simpa [DirectSum.sum_support_of] using
          (DirectSum.sum_support_decompose ℬ (((u i)⁻¹ : Bˣ).val)).symm
      have h1_eq : (1 : B) = ∑ δ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support,
          (u i : B) * (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) δ : B) := by
        conv_lhs => rw [hone, hsum]
        rw [Finset.mul_sum]
      have hbiγ_ne0 : b i + γ ≠ 0 := fun h0 ↦ hγ (eq_neg_of_add_eq_zero_right h0)
      have hdec1 : (DirectSum.decompose ℬ (1 : B) (b i + γ) : B) = 0 := by
        rw [DirectSum.decompose_of_mem ℬ (SetLike.GradedOne.one_mem (A := ℬ))]
        change (DirectSum.of (fun j ↦ ↥(ℬ j)) 0 ⟨1, SetLike.GradedOne.one_mem⟩ (b i + γ) : B) = 0
        rw [DirectSum.of_eq_of_ne _ _ _ hbiγ_ne0, Submodule.coe_zero]
      have hdec_sum : (DirectSum.decompose ℬ (1 : B) (b i + γ) : B) =
          (u i : B) * (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) γ : B) := by
        conv_lhs => rw [h1_eq]
        rw [← DirectSum.decomposeAddEquiv_apply, map_sum, DirectSum.sum_apply, Submodule.coe_sum]
        have hterm : ∀ δ, (u i : B) * (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) δ : B) ∈
            ℬ (b i + δ) :=
          fun δ ↦ SetLike.mul_mem_graded (hu i) (SetLike.coe_mem _)
        trans ∑ δ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support,
            ((DirectSum.of (fun j ↦ ↥(ℬ j)) (b i + δ) ⟨_, hterm δ⟩) (b i + γ) : B)
        · refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem ℬ (hterm δ)]
        by_cases hγsupp : γ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support
        · rw [Finset.sum_eq_single γ]
          · rw [DirectSum.of_eq_same]
          · intro δ _ hδγ
            have hne : b i + δ ≠ b i + γ := fun h ↦ hδγ (add_left_cancel h)
            rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
          · intro hnot; exact absurd hγsupp hnot
        · have hz : (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) γ : B) = 0 := by
            rw [DFinsupp.mem_support_toFun, not_not] at hγsupp
            rw [hγsupp, Submodule.coe_zero]
          rw [hz, mul_zero]
          refine Finset.sum_eq_zero fun δ hδ ↦ ?_
          have hδγ : δ ≠ γ := fun h ↦ hγsupp (h ▸ hδ)
          have hne : b i + δ ≠ b i + γ := fun h ↦ hδγ (add_left_cancel h)
          rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
      rw [hdec_sum] at hdec1
      have := congrArg (((u i)⁻¹ : Bˣ).val * ·) hdec1
      simpa [← mul_assoc] using this
    have hsum : ((u i)⁻¹ : Bˣ).val =
        ∑ γ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support,
          (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) γ : B) := by
      simpa [DirectSum.sum_support_of] using
        (DirectSum.sum_support_decompose ℬ (((u i)⁻¹ : Bˣ).val)).symm
    rw [hsum]
    by_cases hmem : -b i ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support
    · rw [Finset.sum_eq_single (-b i)]
      · exact SetLike.coe_mem _
      · intro γ _ hγ; exact hcomp_zero γ hγ
      · intro hnot; exact absurd hmem hnot
    · have hz : ∑ γ ∈ (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val)).support,
          (DirectSum.decompose ℬ (((u i)⁻¹ : Bˣ).val) γ : B) = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ hcomp_zero γ (fun h ↦ hmem (h ▸ hγ))
      rw [hz]
      exact Submodule.zero_mem _
  have hu_zpow : ∀ (i : Fin r) (m : ℤ), ((u i ^ m : Bˣ) : B) ∈ ℬ (m • b i) := by
    intro i m
    cases m with
    | ofNat k =>
      simpa [Units.val_pow_eq_pow_val] using SetLike.pow_mem_graded k (hu i)
    | negSucc k =>
      have hpow : (((u i ^ Int.negSucc k : Bˣ) : B)) = (((u i)⁻¹ : Bˣ) : B) ^ (k + 1) := by
        simp [zpow_negSucc]
      rw [hpow, show Int.negSucc k • b i = (k + 1 : ℕ) • (-b i) by
        rw [negSucc_zsmul, smul_neg]]
      exact SetLike.pow_mem_graded (k + 1) (hu_inv i)
  have huPow_mem : ∀ γ : Γ, (uPow γ : B) ∈ ℬ γ := by
    intro γ
    have hlin : ∑ i : Fin r, (b.repr γ i) • b i = γ := by simp
    rw [← hlin]
    have hgen : ∀ s : Finset (Fin r),
        (∏ i ∈ s, ((u i ^ (b.repr γ i) : Bˣ) : B)) ∈ ℬ (∑ i ∈ s, (b.repr γ i) • b i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using SetLike.GradedOne.one_mem (A := ℬ)
      | @insert i s his ihs =>
        rw [Finset.prod_insert his, Finset.sum_insert his]
        exact SetLike.mul_mem_graded (hu_zpow i _) ihs
    simpa [uPow, Units.coe_prod] using hgen Finset.univ
  have huPow_neg : ∀ γ : Γ, uPow (-γ) = (uPow γ)⁻¹ := by
    intro γ
    simp only [uPow, map_neg, Finsupp.neg_apply, zpow_neg, Finset.prod_inv_distrib]
  have hX_unit : ∀ i : Fin r,
      IsUnit (algebraMap (MvPolynomial (Fin r) R) L (MvPolynomial.X i)) := by
    intro i
    have hP_unit : IsUnit (algebraMap (MvPolynomial (Fin r) R) L P) :=
      IsLocalization.Away.algebraMap_isUnit P
    have hdvd : MvPolynomial.X i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact isUnit_of_dvd_unit (map_dvd _ hdvd) hP_unit
  let xUnit (i : Fin r) : Lˣ := (hX_unit i).unit
  have hΦ_xUnit : ∀ i : Fin r, Φ (xUnit i : L) = (u i : B) := fun i ↦ by
    change IsLocalization.Away.liftAlgHom (S := L) P hφP (algebraMap _ L (MvPolynomial.X i)) = _
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    simp [φ]
  have hΦ_xUnit_zpow : ∀ (i : Fin r) (m : ℤ),
      Φ ((xUnit i ^ m : Lˣ) : L) = ((u i ^ m : Bˣ) : B) := by
    intro i m
    have hunit : Units.map Φ.toMonoidHom (xUnit i) = u i := Units.ext (hΦ_xUnit i)
    have hpow := congrArg Units.val (map_zpow (Units.map Φ.toMonoidHom) (xUnit i) m)
    rw [hunit] at hpow
    have hcoe : ((Units.map Φ.toMonoidHom (xUnit i ^ m) : Bˣ) : B) =
        Φ ((xUnit i ^ m : Lˣ) : L) := rfl
    rw [hcoe] at hpow
    exact hpow
  have hsurj : Function.Surjective Φ := by
    intro y
    have hsum : y = ∑ γ ∈ (DirectSum.decompose ℬ y).support, (DirectSum.decompose ℬ y γ : B) := by
      simpa [DirectSum.sum_support_of] using (DirectSum.sum_support_decompose ℬ y).symm
    rw [hsum]
    suffices h : ∀ γ : Γ, ∀ z ∈ ℬ γ, z ∈ Φ.range from
      Subalgebra.sum_mem _ fun γ _ ↦ h γ _ (SetLike.coe_mem _)
    intro γ z hz
    have hz0 : z * ((uPow (-γ) : Bˣ) : B) ∈ ℬ 0 := by
      have := SetLike.mul_mem_graded hz (huPow_mem (-γ))
      rwa [add_neg_cancel] at this
    obtain ⟨c, hc⟩ := hB0 _ hz0
    refine ⟨algebraMap R L c * (∏ i : Fin r, ((xUnit i ^ (b.repr γ i) : Lˣ) : L)), ?_⟩
    change Φ (algebraMap R L c * (∏ i : Fin r, ((xUnit i ^ (b.repr γ i) : Lˣ) : L))) = z
    rw [map_mul, AlgHom.commutes, map_prod]
    simp_rw [hΦ_xUnit_zpow]
    have hprod : (∏ i : Fin r, ((u i ^ (b.repr γ i) : Bˣ) : B)) = (uPow γ : B) := by
      simp [uPow, Units.coe_prod]
    rw [hprod, hc, mul_assoc, ← Units.val_mul, huPow_neg, inv_mul_cancel, Units.val_one, mul_one]
  have hinjΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨m, p, hzp⟩ := IsLocalization.Away.surj P z
    have hφp : φ p = 0 := by
      have h1 := congrArg Φ hzp
      rw [map_mul, hz, zero_mul] at h1
      change 0 = IsLocalization.Away.liftAlgHom (S := L) P hφP (algebraMap _ L p) at h1
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
      exact h1.symm
    have hp0 : p = 0 := by
      ext d
      rw [AddMonoidAlgebra.coeff_zero]
      let deg (e : Fin r →₀ ℕ) : Γ := ∑ i : Fin r, (e i : ℤ) • b i
      have hdeg_inj : Function.Injective deg := by
        intro e₁ e₂ he
        ext i
        have hrepr := congrArg (fun g ↦ b.repr g i) he
        simp only [deg, map_sum, map_zsmul, Module.Basis.repr_self] at hrepr
        have hsum_eval : ∀ e : Fin r →₀ ℕ,
            (∑ j : Fin r, (e j : ℤ) • Finsupp.single j (1 : ℤ)) i = (e i : ℤ) := by
          intro e
          have : ∀ s : Finset (Fin r),
              (∑ j ∈ s, ((e j : ℤ) • Finsupp.single j (1 : ℤ)) : Fin r →₀ ℤ) i =
                ∑ j ∈ s, ((e j : ℤ) • Finsupp.single j (1 : ℤ)) i := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hjs ih => simp [Finset.sum_insert hjs]
          rw [this]
          simp [Finsupp.single_apply]
        rw [hsum_eval, hsum_eval] at hrepr
        exact Int.ofNat.inj hrepr
      have hmon_mem : ∀ e : Fin r →₀ ℕ, φ (MvPolynomial.monomial e (p.coeff e)) ∈ ℬ (deg e) := by
        intro e
        rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          map_finsuppProd]
        simp_rw [map_pow, φ, MvPolynomial.aeval_X]
        have hprod_mem : (e.prod fun i k ↦ (u i : B) ^ k) ∈ ℬ (deg e) := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          have hgen : ∀ s : Finset (Fin r),
              (∏ i ∈ s, (u i : B) ^ e i) ∈ ℬ (∑ i ∈ s, (e i : ℤ) • b i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using SetLike.GradedOne.one_mem (A := ℬ)
            | @insert i s his ihs =>
              rw [Finset.prod_insert his, Finset.sum_insert his]
              have hpow : (u i : B) ^ e i ∈ ℬ ((e i : ℤ) • b i) := by
                simpa [natCast_zsmul] using SetLike.pow_mem_graded (e i) (hu i)
              exact SetLike.mul_mem_graded hpow ihs
          exact hgen Finset.univ
        rw [← Algebra.smul_def]
        exact (ℬ (deg e)).smul_mem _ hprod_mem
      have hdec0 : (DirectSum.decompose ℬ (φ p) (deg d) : B) = 0 := by
        rw [hφp, ← DirectSum.decomposeAddEquiv_apply, map_zero, DirectSum.zero_apply,
          Submodule.coe_zero]
      have hdec_p : (DirectSum.decompose ℬ (φ p) (deg d) : B) =
          φ (MvPolynomial.monomial d (p.coeff d)) := by
        conv_lhs => rw [p.as_sum, map_sum]
        rw [← DirectSum.decomposeAddEquiv_apply, map_sum, DirectSum.sum_apply, Submodule.coe_sum]
        trans ∑ e ∈ p.support,
            ((DirectSum.of (fun j ↦ ↥(ℬ j)) (deg e) ⟨_, hmon_mem e⟩) (deg d) : B)
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem ℬ (hmon_mem e)]
        by_cases hd : d ∈ p.support
        · rw [Finset.sum_eq_single d]
          · rw [DirectSum.of_eq_same]
          · intro e _ hed
            have hne : deg e ≠ deg d := fun h ↦ hed (hdeg_inj h)
            rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
          · intro hnot; exact absurd hd hnot
        · rw [MvPolynomial.mem_support_iff, not_not] at hd
          rw [hd, MvPolynomial.monomial_zero, map_zero]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hed : e ≠ d := fun h ↦ (MvPolynomial.mem_support_iff.mp he) (h ▸ hd)
          have hne : deg e ≠ deg d := fun h ↦ hed (hdeg_inj h)
          rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
      rw [hdec_p] at hdec0
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        map_finsuppProd] at hdec0
      have hprod_unit : IsUnit (d.prod fun i k ↦ φ (MvPolynomial.X i) ^ k) := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
          fun i _ ↦ ?_
        simp only [φ, MvPolynomial.aeval_X]
        exact (u i).isUnit.pow _
      have hprod_eq : (d.prod fun i k ↦ φ (MvPolynomial.X i ^ k)) =
          d.prod fun i k ↦ φ (MvPolynomial.X i) ^ k :=
        Finsupp.prod_congr fun i _ ↦ map_pow φ _ _
      rw [hprod_eq] at hdec0
      have halg0 : algebraMap R B (p.coeff d) = 0 := by
        have := congrArg (· * (hprod_unit.unit⁻¹ : Bˣ).val) hdec0
        simpa [mul_assoc] using this
      exact hinj (halg0.trans (map_zero _).symm)
    rw [hp0, map_zero] at hzp
    have hP_unit : IsUnit ((algebraMap (MvPolynomial (Fin r) R) L P) ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit P).pow m
    have h0' : Φ z = 0 := hz
    have hprod_z : z * (algebraMap (MvPolynomial (Fin r) R) L P) ^ m = 0 := hzp
    have hinv_mul := congrArg (· * (hP_unit.unit⁻¹ : Lˣ).val) hprod_z
    simpa [mul_assoc] using hinv_mul
  exact ⟨(AlgEquiv.ofBijective Φ ⟨hinjΦ, hsurj⟩).symm⟩

/-- The Laurent polynomial ring `Localization.Away (∏ i, X i : MvPolynomial (Fin r) R)` is standard
smooth of relative dimension `r` over `R`. -/
theorem isStandardSmoothOfRelativeDimension_laurent (R : Type*) [CommRing R] (r : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension r R
      (Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R))) := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension r R (MvPolynomial (Fin r) R) :=
    inferInstance
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin r) R)
      (Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R))) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R))
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans r 0 R (MvPolynomial (Fin r) R)
    (Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R)))

/-- The Laurent polynomial ring `Localization.Away (∏ i, X i : MvPolynomial (Fin r) R)` admits an
`R`-algebra retraction to `R` (sending every `X i` to `1`). -/
noncomputable def laurentRetraction (R : Type*) [CommRing R] (r : ℕ) :
    Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R)) →ₐ[R] R :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R)))
    (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) R))
    (f := MvPolynomial.aeval (fun _ : Fin r ↦ (1 : R))) <| by
      simp [map_prod, MvPolynomial.aeval_X]

/-- `laurentRetraction R r` is surjective. -/
theorem laurentRetraction_surjective (R : Type*) [CommRing R] (r : ℕ) :
    Function.Surjective (laurentRetraction R r) :=
  fun x ↦ ⟨algebraMap R _ x, AlgHom.commutes _ x⟩

/-- For any `Γ`-graded commutative ring `B` (`GradedAlgebra ℬ`) with `R →+* B` landing
isomorphically onto `ℬ 0`, the induced map `PrimeSpectrum B → PrimeSpectrum R` is surjective. -/
theorem surjective_comap_of_graded_retraction {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (ℬ : Γ → Submodule R B) [GradedAlgebra ℬ]
    (hB0 : ∀ x ∈ ℬ 0, ∃ r : R, algebraMap R B r = x)
    (hinj : Function.Injective (algebraMap R B)) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) := by
  classical
  intro P
  let proj0 : B →ₗ[R] B :=
    (ℬ 0).subtype.comp ((DirectSum.component R Γ (fun i ↦ ↥(ℬ i)) 0).comp
      (DirectSum.decomposeLinearEquiv ℬ).toLinearMap)
  have hproj0_alg : ∀ r : R, proj0 (algebraMap R B r) = algebraMap R B r := fun r ↦ by
    have hmem : algebraMap R B r ∈ ℬ 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (ℬ 0).smul_mem r SetLike.GradedOne.one_mem
    change (DirectSum.decompose ℬ (algebraMap R B r) 0 : B) = algebraMap R B r
    rw [DirectSum.decompose_of_mem_same ℬ hmem]
  have hproj0_mem : ∀ x : B, ∃ r : R, proj0 x = algebraMap R B r := fun x ↦ by
    obtain ⟨r, hr⟩ := hB0 (proj0 x) (SetLike.coe_mem _)
    exact ⟨r, hr.symm⟩
  have hproj0_map : ∀ x ∈ Ideal.map (algebraMap R B) P.asIdeal,
      ∃ p ∈ P.asIdeal, proj0 x = algebraMap R B p := by
    intro x hx
    rw [Ideal.map, Ideal.span, Submodule.mem_span_set] at hx
    obtain ⟨c, hc_supp, rfl⟩ := hx
    have hterm : ∀ z ∈ c.support, ∃ p ∈ P.asIdeal, proj0 (c z • z) = algebraMap R B p := by
      intro z hz
      obtain ⟨p, hp, hzp⟩ := hc_supp hz
      obtain ⟨r, hr⟩ := hproj0_mem (c z)
      let cz : B := c z
      refine ⟨p * r, P.asIdeal.mul_mem_right r hp, ?_⟩
      change proj0 (cz • z) = algebraMap R B (p * r)
      rw [← hzp, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, hr, Algebra.smul_def,
        map_mul]
    have hsum : ∀ s : Finset B, (∀ w ∈ s, ∃ p ∈ P.asIdeal, proj0 (c w • w) = algebraMap R B p) →
        ∃ p ∈ P.asIdeal, proj0 (∑ w ∈ s, c w • w) = algebraMap R B p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, P.asIdeal.zero_mem, by simp⟩
      | @insert w s hws ih =>
        intro hs
        obtain ⟨p₁, hp₁, h₁⟩ := hs w (Finset.mem_insert_self w s)
        obtain ⟨p₂, hp₂, h₂⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
        exact ⟨p₁ + p₂, P.asIdeal.add_mem hp₁ hp₂, by
          rw [Finset.sum_insert hws, map_add, h₁, h₂, map_add]⟩
    exact hsum c.support hterm
  have hdisj : Disjoint (Ideal.map (algebraMap R B) P.asIdeal : Set B)
      (P.asIdeal.primeCompl.map (algebraMap R B) : Set B) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨s, hs, rfl⟩
    obtain ⟨p, hp, hpeq⟩ := hproj0_map _ hx
    rw [hproj0_alg] at hpeq
    exact hs (hinj hpeq ▸ hp)
  obtain ⟨Q, hQprime, hIQ, hQdisj⟩ :=
    Ideal.exists_le_prime_disjoint (Ideal.map (algebraMap R B) P.asIdeal)
      (P.asIdeal.primeCompl.map (algebraMap R B)) hdisj
  refine ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext (le_antisymm ?_ ?_)⟩
  · intro r hr
    by_contra hrP
    exact Set.disjoint_left.mp hQdisj hr ⟨r, hrP, rfl⟩
  · exact Ideal.map_le_iff_le_comap.mp hIQ

end LaurentTrivialization

/-! ### 3. Root-Lattice Grading on `Away 𝒜 h` and Quotient Surjectivity -/

section AwayRootGrading

/-- Given a torus-weight `w : Fin n → ℕ` and an integer `c : ℕ` with `∑ j, w j = n * c`,
`shiftedWeight w c h` is the root-lattice vector `fun j ↦ (w j : ℤ) - c`. -/
private def shiftedWeight {n : ℕ} (w : Fin n → ℕ) (c : ℕ)
    (hsum : ∑ j : Fin n, w j = n * c) : RootLattice n :=
  ⟨fun j ↦ (w j : ℤ) - (c : ℤ), by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum' : ∑ j : Fin n, (w j : ℤ) = (n : ℤ) * (c : ℤ) := by exact_mod_cast hsum
    omega⟩

/-- Bundle the total-degree `HomogeneousIdeal` associated with a torus-weight-homogeneous ideal
`J` (`0 < k`). -/
@[expose]
noncomputable def totalDegHomogeneousIdeal {K : Type*} [CommRing K] {k n : ℕ} (hk : 0 < k)
    (J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K))
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  ⟨J, isHomogeneous_totalDegree_of_torusWeight hk hJ⟩

/-- Total-degree `ℕ`-grading pieces on the quotient `K[p_I] ⧸ J`. -/
noncomputable abbrev pluckerTotalGrading (K : Type*) [CommRing K] (k n : ℕ)
    (J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)) :
    ℕ → Submodule K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) :=
  TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J

/-- Total-degree `GradedAlgebra` structure on `K[p_I] ⧸ J` for a torus-weight-homogeneous ideal
`J` (`0 < k`). -/
@[instance_reducible, expose]
noncomputable def gradedAlgebraPluckerTotalGrading {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 0 < k) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    GradedAlgebra (pluckerTotalGrading K k n J) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
    (isHomogeneous_totalDegree_of_torusWeight hk hJ)

/-- The `SLDiagTorus K n`-invariant subalgebra `(K[p_I] ⧸ J)^T` for a torus-weight-homogeneous
ideal `J`. -/
noncomputable abbrev torusInvariantsSubalgebra {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    Subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) :=
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) (SLDiagTorus K n)

/-- Induced `ℕ`-graded algebra structure on `(torusInvariantsSubalgebra hJ).grading
(pluckerTotalGrading K k n J)` (`0 < k`). -/
@[instance_reducible, expose]
noncomputable def gradedAlgebraTorusInvariants {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 0 < k) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    GradedAlgebra ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  Subalgebra.gradedAlgebra (isHomogeneous_fixedPoints_subalgebra hk hJ)

/-- Auxiliary helper: any homogeneous `h` of degree `d` invariant under `SLDiagTorus K n`
has pure torus weight `fun _ ↦ k * (d / n)`. -/
private theorem torusWeight_mem_of_fixedPoints_deg {K : Type*} [Field K] [Infinite K]
    {k n d : ℕ} (hn_pos : 0 < n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {h : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J}
    (hh_deg : h ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J d)
    (hh_inv : let _ := mulSemiringActionSLDiagTorusQuotient hJ
      let _ := smulCommClassSLDiagTorusQuotient hJ
      h ∈ FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
        (SLDiagTorus K n))
    {q : ℕ} (hdn : n * q = d) :
    h ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J (fun _ ↦ k * q) := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  rw [← DirectSum.sum_support_decompose 𝒲 h]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hw_ne : ((DirectSum.decompose 𝒲 h w : _) :
      MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ≠ 0 := by
    intro h0; rw [DFinsupp.mem_support_toFun] at hw; exact hw (Subtype.ext h0)
  obtain ⟨c, hc⟩ := (mem_fixedPoints_subalgebra_iff_const_weight hJ h).mp hh_inv w hw_ne
  obtain ⟨p, hp_deg, hp_eq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hh_deg
  have hw_ne' := hw_ne
  rw [← hp_eq, decompose_quotientPiece_mk hJ p w] at hw_ne'
  have hcomp_ne0 : MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw_ne'; exact hw_ne' rfl
  obtain ⟨e, he_supp⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne0
  have he_coeff := MvPolynomial.mem_support_iff.mp he_supp
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he_coeff
  split_ifs at he_coeff with hew
  · have hdeg_e : e.sum (fun _ t ↦ t) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp_deg he_coeff
    have hsum_w : ∑ j : Fin n, w j = k * d := by
      rw [← show monomialTorusWeight e = w from hew, sum_monomialTorusWeight, hdeg_e]
    have hsum_c : ∑ j : Fin n, w j = n * c := by simp [hc]
    have hcq : c = k * q :=
      Nat.eq_of_mul_eq_mul_left hn_pos (by rw [← hsum_c, hsum_w, ← hdn]; ring)
    rw [← show w = fun _ ↦ k * q from funext fun j ↦ (hc j).trans hcq]
    exact SetLike.coe_mem _
  · exact absurd rfl he_coeff

/-- Subsingleton property of `Away 𝒜 h` when `h = 0`. -/
private theorem subsingleton_away_of_eq_zero {A σ : Type*} [CommRing A] [SetLike σ A]
    (𝒜 : ℕ → σ) {h : A} (hh0 : h = 0) :
    Subsingleton (Away 𝒜 h) := by
  refine ⟨fun x y ↦ HomogeneousLocalization.val_injective _ ?_⟩
  obtain ⟨r₁, rfl⟩ := HomogeneousLocalization.mk_surjective x
  obtain ⟨r₂, rfl⟩ := HomogeneousLocalization.mk_surjective y
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨⟨h, ⟨1, pow_one h⟩⟩, by simp [hh0]⟩

/-- Every torus-weight component of a degree-`m` element of `A = K[p_I] ⧸ J` still has total
degree `m`, and if `m = m₀ • d` with `n * q = d` and the `w`-component is nonzero, then
`∑ j, w j = n * (m₀ * k * q)`. -/
private theorem decompose_torusWeight_mem_and_sum {K : Type*} [CommRing K] {k n m : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {a : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J}
    (ha : a ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J m)
    {z : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J} {w : Fin n → ℕ}
    (hz : z = (let _ := gradedAlgebraTorusWeightSubmodule K k n
      let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
      (DirectSum.decompose (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J)
        a w : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J))) :
    z ∈ TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J m ∧
      (∀ {m₀ d q : ℕ}, m = m₀ • d → n * q = d → z ≠ 0 → ∑ j : Fin n, w j = n * (m₀ * k * q)) := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  obtain ⟨p, hp_deg, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  have hz' :
      z = Ideal.Quotient.mk J (MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p) :=
    hz.trans (decompose_quotientPiece_mk hJ p w)
  refine ⟨?_, fun {m₀ d q} hm hdn hzne ↦ ?_⟩
  · rw [hz']
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ fun e he ↦ ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he
    split_ifs at he with hew
    · exact hp_deg he
    · exact absurd rfl he
  · rw [hz'] at hzne
    have hcomp_ne0 : MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p ≠ 0 := by
      intro h0; rw [h0, map_zero] at hzne; exact hzne rfl
    obtain ⟨e, he_supp⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne0
    have he_coeff := MvPolynomial.mem_support_iff.mp he_supp
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he_coeff
    split_ifs at he_coeff with hew
    · have hdeg_e : e.sum (fun _ t ↦ t) = m₀ * d := by
        simpa [Finsupp.weight_apply, Finsupp.sum, hm, smul_eq_mul] using hp_deg he_coeff
      have hsum_w : ∑ j : Fin n, w j = k * (m₀ * d) := by
        rw [← show monomialTorusWeight e = w from hew, sum_monomialTorusWeight, hdeg_e]
      rw [hsum_w, ← hdn]; ring
    · exact absurd rfl he_coeff

section Aux

variable {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 0 < k) (hcop : Nat.Coprime k n)
  {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
  (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
    J.IsHomogeneous (torusWeightSubmodule K k n))
  [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J)]
  {d : ℕ} (hd : 0 < d) {h' : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J}
  (hh'_deg : h' ∈ TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J d)
  (hh'_inv : let _ := mulSemiringActionSLDiagTorusQuotient hJ
    let _ := smulCommClassSLDiagTorusQuotient hJ
    h' ∈ FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
      (SLDiagTorus K n))

/-- Auxiliary carrier submodule on `Away 𝒜 h'` for `h' : A`. -/
private noncomputable def awayRootPieceAux (γ : RootLattice n) :
    Submodule K (Away (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) h') := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  exact if hh0 : h' = 0 then ⊥
    else
      have hndvd : n ∣ d := dvd_degree_of_mem_fixedPoints_subalgebra hcop hJ hh0 hh'_deg hh'_inv
      let q := d / n
      have hdn : n * q = d := Nat.mul_div_cancel' hndvd
      have hqpos : 0 < q := by
        by_contra hq0; rw [Nat.eq_zero_of_not_pos hq0, mul_zero] at hdn; exact hd.ne hdn
      have hn_pos : 0 < n := by
        by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, zero_mul] at hdn; exact hd.ne hdn
      { carrier := { z | ∃ (m : ℕ) (a : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
          (ha : a ∈ 𝒜 (m • d)) (w : Fin n → ℕ),
          a ∈ 𝒲 w ∧ (∀ j : Fin n, (w j : ℤ) - ((m * k * q : ℕ) : ℤ) = γ.1 j) ∧
          z = Away.mk 𝒜 hh'_deg m a ha }
        zero_mem' := by
          let M₀ : ℕ := (Finset.univ.image fun j : Fin n ↦ (-γ.1 j).toNat).sup id
          have hM : ∀ j : Fin n, -(M₀ : ℤ) ≤ γ.1 j := fun j ↦ by
            have hle : (-γ.1 j).toNat ≤ M₀ :=
              Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hj1 : -(((-γ.1 j).toNat : ℤ)) ≤ γ.1 j := by omega
            have hj2 : ((-γ.1 j).toNat : ℤ) ≤ (M₀ : ℤ) := by exact_mod_cast hle
            linarith
          let w : Fin n → ℕ := fun j ↦ (((M₀ * k * q : ℕ) : ℤ) + γ.1 j).toNat
          refine ⟨M₀, 0, Submodule.zero_mem _, w, Submodule.zero_mem _, fun j ↦ ?_, ?_⟩
          · have hnonneg : 0 ≤ ((M₀ * k * q : ℕ) : ℤ) + γ.1 j := by
              have h1 := hM j
              have hmul : M₀ ≤ M₀ * (k * q) := Nat.le_mul_of_pos_right M₀ (Nat.mul_pos hk hqpos)
              have h3 : (M₀ : ℤ) ≤ ((M₀ * k * q : ℕ) : ℤ) := by
                exact_mod_cast (by simpa [mul_assoc] using hmul : M₀ ≤ M₀ * k * q)
              linarith
            simp only [w, Int.toNat_of_nonneg hnonneg]; ring
          · symm; apply HomogeneousLocalization.val_injective
            rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]
        add_mem' := by
          rintro z₁ z₂ ⟨m₁, a₁, ha₁, w₁, hw₁, hγ₁, rfl⟩ ⟨m₂, a₂, ha₂, w₂, hw₂, hγ₂, rfl⟩
          have hh_wt : h' ∈ 𝒲 (fun _ ↦ k * q) :=
            torusWeight_mem_of_fixedPoints_deg hn_pos hJ hh'_deg hh'_inv hdn
          have hpow_wt : ∀ m : ℕ, h' ^ m ∈ 𝒲 (fun _ ↦ m * k * q) := fun m ↦ by
            have hm := SetLike.pow_mem_graded m hh_wt
            rwa [show (m • fun _ : Fin n ↦ k * q) = fun _ ↦ m * k * q by ext; simp [mul_assoc]]
              at hm
          have hw_eq1 : w₁ + (fun _ ↦ m₂ * k * q) = w₂ + (fun _ ↦ m₁ * k * q) := by
            ext j; have h1 := hγ₁ j; have h2 := hγ₂ j
            exact_mod_cast (by linarith :
              (w₁ j : ℤ) + ((m₂ * k * q : ℕ) : ℤ) = (w₂ j : ℤ) + ((m₁ * k * q : ℕ) : ℤ))
          have ha_deg : a₁ * h' ^ m₂ + a₂ * h' ^ m₁ ∈ 𝒜 ((m₁ + m₂) • d) := by
            refine Submodule.add_mem _ ?_ ?_
            · rw [add_smul]; exact SetLike.mul_mem_graded ha₁ (SetLike.pow_mem_graded m₂ hh'_deg)
            · rw [add_smul, add_comm (m₁ • d)]
              exact SetLike.mul_mem_graded ha₂ (SetLike.pow_mem_graded m₁ hh'_deg)
          have ha_wt : a₁ * h' ^ m₂ + a₂ * h' ^ m₁ ∈ 𝒲 (w₁ + fun _ ↦ m₂ * k * q) := by
            refine Submodule.add_mem _ (SetLike.mul_mem_graded hw₁ (hpow_wt m₂)) ?_
            rw [hw_eq1]; exact SetLike.mul_mem_graded hw₂ (hpow_wt m₁)
          refine ⟨m₁ + m₂, a₁ * h' ^ m₂ + a₂ * h' ^ m₁, ha_deg, w₁ + fun _ ↦ m₂ * k * q,
            ha_wt, fun j ↦ ?_, ?_⟩
          · have h1 := hγ₁ j; simp only [Pi.add_apply, Nat.cast_add, Nat.cast_mul]
            push_cast at h1 ⊢; linarith
          · apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
              Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_add]; ring⟩
        smul_mem' := by
          rintro c z ⟨m, a, ha, w, hw, hγ, rfl⟩
          refine ⟨m, c • a, Submodule.smul_mem _ c ha, w, Submodule.smul_mem _ c hw, hγ, ?_⟩
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_smul, Away.val_mk, Away.val_mk, Localization.smul_mk] }

private theorem awayRootPieceAux_of_eq_zero (hh0 : h' = 0) (γ : RootLattice n) :
    awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv γ = ⊥ := by
  dsimp only [awayRootPieceAux]
  rw [dite_eq_left_of_eq_true (eq_true hh0)]

private theorem mem_awayRootPieceAux_iff_of_ne_zero (hh0 : h' ≠ 0) (γ : RootLattice n)
    (z : Away (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) h') :
    z ∈ awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv γ ↔
      ∃ (m : ℕ) (a : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
        (ha : a ∈ TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J (m • d))
        (w : Fin n → ℕ),
        a ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J w ∧
        (∀ j : Fin n, (w j : ℤ) - ((m * k * (d / n) : ℕ) : ℤ) = γ.1 j) ∧
        z = Away.mk (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) hh'_deg m a ha := by
  dsimp only [awayRootPieceAux]
  rw [dite_eq_right_of_eq_false (eq_false hh0)]
  rfl

private theorem mk_mem_awayRootPieceAux (γ : RootLattice n) (m : ℕ)
    (a : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
    (ha : a ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J (m • d))
    (w : Fin n → ℕ)
    (hw : a ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J w)
    (hγ : ∀ j : Fin n, (w j : ℤ) - ((m * k * (d / n) : ℕ) : ℤ) = γ.1 j) :
    Away.mk _ hh'_deg m a ha ∈ awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv γ := by
  by_cases hh0 : h' = 0
  · have _ := subsingleton_away_of_eq_zero (pluckerTotalGrading K k n J) hh0
    rw [awayRootPieceAux_of_eq_zero hk hcop hJ hd hh'_deg hh'_inv hh0, Submodule.mem_bot]
    exact Subsingleton.elim _ _
  · rw [mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0]
    exact ⟨m, a, ha, w, hw, hγ, rfl⟩

private theorem gradedMonoid_awayRootPieceAux :
    SetLike.GradedMonoid (awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv) := by
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  by_cases hh0 : h' = 0
  · have _ := subsingleton_away_of_eq_zero 𝒜 hh0
    exact
      { one_mem := by
          rw [awayRootPieceAux_of_eq_zero hk hcop hJ hd hh'_deg hh'_inv hh0, Submodule.mem_bot]
          exact Subsingleton.elim _ _
        mul_mem := fun _ _ _ _ _ _ ↦ by
          rw [awayRootPieceAux_of_eq_zero hk hcop hJ hd hh'_deg hh'_inv hh0, Submodule.mem_bot]
          exact Subsingleton.elim _ _ }
  · refine { one_mem := ?_, mul_mem := fun γ₁ γ₂ z₁ z₂ hz₁ hz₂ ↦ ?_ }
    · rw [mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0]
      refine ⟨0, 1, (zero_smul ℕ d).symm ▸ SetLike.GradedOne.one_mem, 0,
        SetLike.GradedOne.one_mem, fun _ ↦ by simp, ?_⟩
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_one, Away.val_mk,
        show (⟨h' ^ 0, 0, rfl⟩ : Submonoid.powers h') = 1 from Subtype.ext (pow_zero h')]
      exact Localization.mk_one.symm
    · obtain ⟨m₁, a₁, ha₁, w₁, hw₁, hγ₁, rfl⟩ :=
        (mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0 _ _).mp hz₁
      obtain ⟨m₂, a₂, ha₂, w₂, hw₂, hγ₂, rfl⟩ :=
        (mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0 _ _).mp hz₂
      rw [mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0]
      have ha₁₂ : a₁ * a₂ ∈ 𝒜 ((m₁ + m₂) • d) := by
        rw [add_smul]; exact SetLike.mul_mem_graded ha₁ ha₂
      refine ⟨m₁ + m₂, a₁ * a₂, ha₁₂, w₁ + w₂, SetLike.mul_mem_graded hw₁ hw₂, fun j ↦ ?_, ?_⟩
      · have h1 := hγ₁ j; have h2 := hγ₂ j
        simp only [Pi.add_apply, rootLattice_add_val, Nat.cast_add, Nat.cast_mul]
        push_cast at h1 h2 ⊢; linarith
      · apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
          Localization.mk_mul]
        congr 1
        exact Subtype.ext (pow_add h' m₁ m₂).symm

private theorem iSup_awayRootPieceAux_eq_top (hh0 : h' ≠ 0) :
    ⨆ γ : RootLattice n, awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv γ = ⊤ := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let A := MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  have hdn : n * (d / n) = d :=
    Nat.mul_div_cancel' (dvd_degree_of_mem_fixedPoints_subalgebra hcop hJ hh0 hh'_deg hh'_inv)
  rw [eq_top_iff]
  intro z _
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hh'_deg z
  have hmem_deg : ∀ w, (DirectSum.decompose 𝒲 a w : A) ∈ 𝒜 (m • d) :=
    fun w ↦ (decompose_torusWeight_mem_and_sum hJ ha rfl).1
  have hsum : a = ∑ w ∈ (DirectSum.decompose 𝒲 a).support, (DirectSum.decompose 𝒲 a w : A) := by
    simpa [DirectSum.sum_support_of] using (DirectSum.sum_support_decompose 𝒲 a).symm
  have hz_sum : Away.mk 𝒜 hh'_deg m a ha =
      ∑ w ∈ (DirectSum.decompose 𝒲 a).support,
        Away.mk 𝒜 hh'_deg m (DirectSum.decompose 𝒲 a w : A) (hmem_deg w) := by
    apply HomogeneousLocalization.val_injective
    conv_lhs => rw [Away.val_mk, hsum]
    have hloc : ∀ (s : Finset (Fin n → ℕ)),
        Localization.mk (∑ w ∈ s, (DirectSum.decompose 𝒲 a w : A))
          (⟨h' ^ m, m, rfl⟩ : Submonoid.powers h') =
          HomogeneousLocalization.val (∑ w ∈ s,
            Away.mk 𝒜 hh'_deg m (DirectSum.decompose 𝒲 a w : A) (hmem_deg w)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | @insert w s hws ih =>
        rw [Finset.sum_insert hws, Finset.sum_insert hws, HomogeneousLocalization.val_add,
          Away.val_mk, ← ih, Localization.add_mk_self]
    exact hloc _
  rw [hz_sum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hw_ne : ((DirectSum.decompose 𝒲 a w : _) : A) ≠ 0 := by
    intro h0; rw [DFinsupp.mem_support_toFun] at hw; exact hw (Subtype.ext h0)
  have hsum_w : ∑ j : Fin n, w j = n * (m * k * (d / n)) :=
    (decompose_torusWeight_mem_and_sum hJ ha rfl).2 rfl hdn hw_ne
  refine Submodule.mem_iSup_of_mem (shiftedWeight w (m * k * (d / n)) hsum_w) ?_
  rw [mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0]
  exact ⟨m, _, hmem_deg w, w, SetLike.coe_mem _, fun _ ↦ rfl, rfl⟩

private theorem iSupIndep_awayRootPieceAux (hh0 : h' ≠ 0) :
    iSupIndep (awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv) := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let A := MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  let q := d / n
  have hdn : n * q = d :=
    Nat.mul_div_cancel' (dvd_degree_of_mem_fixedPoints_subalgebra hcop hJ hh0 hh'_deg hh'_inv)
  have hn_pos : 0 < n := by
    by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, zero_mul] at hdn; exact hd.ne hdn
  have hh_wt : h' ∈ 𝒲 (fun _ ↦ k * q) :=
    torusWeight_mem_of_fixedPoints_deg hn_pos hJ hh'_deg hh'_inv hdn
  have hpow_wt : ∀ m : ℕ, h' ^ m ∈ 𝒲 (fun _ ↦ m * k * q) := fun m ↦ by
    have hm := SetLike.pow_mem_graded m hh_wt
    rwa [show (m • fun _ : Fin n ↦ k * q) = fun _ ↦ m * k * q by ext; simp [mul_assoc]] at hm
  have hmk_eq_zero : ∀ {m : ℕ} {a : A} (ha : a ∈ 𝒜 (m • d)),
      Away.mk 𝒜 hh'_deg m a ha = 0 ↔ ∃ s : ℕ, h' ^ s * a = 0 := by
    intro m a ha
    rw [← (HomogeneousLocalization.val_injective _).eq_iff, Away.val_mk,
      HomogeneousLocalization.val_zero,
      ← Localization.mk_zero (S := Submonoid.powers h') (1 : Submonoid.powers h'),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    simp only [OneMemClass.coe_one, one_mul, mul_zero]
    exact ⟨fun ⟨⟨_, s, rfl⟩, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨⟨h' ^ s, s, rfl⟩, hs⟩⟩
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum γ hγ
  have hrep : ∀ δ ∈ s, ∃ (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • d)) (w : Fin n → ℕ),
      a ∈ 𝒲 w ∧ (∀ j : Fin n, (w j : ℤ) - ((m * k * q : ℕ) : ℤ) = δ.1 j) ∧
      f δ = Away.mk 𝒜 hh'_deg m a ha := fun δ hδ ↦
    (mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0 _ _).mp (hf δ hδ)
  choose m a ha w hw hδw hf_eq using hrep
  let M : ℕ := s.sup fun δ ↦ if hδ : δ ∈ s then m δ hδ else 0
  have hm_le : ∀ δ (hδ : δ ∈ s), m δ hδ ≤ M := fun δ hδ ↦ by
    simpa [hδ] using Finset.le_sup (f := fun δ ↦ if hδ : δ ∈ s then m δ hδ else 0) hδ
  let b (δ : RootLattice n) : A := if hδ : δ ∈ s then a δ hδ * h' ^ (M - m δ hδ) else 0
  have hb_deg : ∀ δ, b δ ∈ 𝒜 (M • d) := fun δ ↦ by
    by_cases hδ : δ ∈ s
    · simp only [b, hδ, ↓reduceDIte]
      have hsumM : m δ hδ • d + (M - m δ hδ) • d = M • d := by
        rw [← add_smul, Nat.add_sub_of_le (hm_le δ hδ)]
      rw [← hsumM]
      exact SetLike.mul_mem_graded (ha δ hδ) (SetLike.pow_mem_graded _ hh'_deg)
    · simp [b, hδ]
  have hf_M : ∀ δ (hδ : δ ∈ s), f δ = Away.mk 𝒜 hh'_deg M (b δ) (hb_deg δ) := by
    intro δ hδ
    rw [hf_eq δ hδ]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [b, hδ, ↓reduceDIte, OneMemClass.coe_one, one_mul]
    have hpow : h' ^ m δ hδ * h' ^ (M - m δ hδ) = h' ^ M := by
      rw [← pow_add, Nat.add_sub_of_le (hm_le δ hδ)]
    rw [← hpow]; ring
  have hsum_mk : Away.mk 𝒜 hh'_deg M (∑ δ ∈ s, b δ)
      (Submodule.sum_mem _ fun δ _ ↦ hb_deg δ) = 0 := by
    rw [← hsum]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]
    have hloc : ∀ (t : Finset (RootLattice n)), (∀ δ ∈ t, δ ∈ s) →
        Localization.mk (∑ δ ∈ t, b δ) (⟨h' ^ M, M, rfl⟩ : Submonoid.powers h') =
          HomogeneousLocalization.val (∑ δ ∈ t, f δ) := by
      intro t ht_sub
      induction t using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | @insert δ t hδt ih =>
        have hδs : δ ∈ s := ht_sub δ (Finset.mem_insert_self δ t)
        rw [Finset.sum_insert hδt, Finset.sum_insert hδt, HomogeneousLocalization.val_add,
          hf_M δ hδs, Away.val_mk, ← ih (fun x hx ↦ ht_sub x (Finset.mem_insert_of_mem hx)),
          Localization.add_mk_self]
    exact hloc s fun _ h ↦ h
  obtain ⟨t, ht⟩ := (hmk_eq_zero _).mp hsum_mk
  rw [Finset.mul_sum] at ht
  let W (δ : RootLattice n) : Fin n → ℕ :=
    if hδ : δ ∈ s then (fun _ ↦ t * k * q) + (w δ hδ + fun _ ↦ (M - m δ hδ) * k * q) else 0
  have hW_mem : ∀ δ : RootLattice n, h' ^ t * b δ ∈ 𝒲 (W δ) := fun δ ↦ by
    by_cases hδ : δ ∈ s
    · simp only [b, W, hδ, ↓reduceDIte]
      exact SetLike.mul_mem_graded (hpow_wt t)
        (SetLike.mul_mem_graded (hw δ hδ) (hpow_wt (M - m δ hδ)))
    · simp only [b, hδ, ↓reduceDIte, mul_zero]; exact Submodule.zero_mem _
  have hW_inj : ∀ δ₁ ∈ s, ∀ δ₂ ∈ s, W δ₁ = W δ₂ → δ₁ = δ₂ := by
    intro δ₁ hδ₁ δ₂ hδ₂ hW
    ext j
    have hW_j := congrFun hW j
    simp only [W, hδ₁, hδ₂, ↓reduceDIte, Pi.add_apply] at hW_j
    have h1 := hδw δ₁ hδ₁ j; have h2 := hδw δ₂ hδ₂ j
    have hW_z : ((t * k * q + (w δ₁ hδ₁ j + (M - m δ₁ hδ₁) * k * q) : ℕ) : ℤ) =
        ((t * k * q + (w δ₂ hδ₂ j + (M - m δ₂ hδ₂) * k * q) : ℕ) : ℤ) :=
      congrArg Nat.cast hW_j
    push_cast [Int.ofNat_sub (hm_le δ₁ hδ₁), Int.ofNat_sub (hm_le δ₂ hδ₂)] at h1 h2 hW_z
    have hexp1 : ((M : ℤ) - (m δ₁ hδ₁ : ℤ)) * (k : ℤ) * (q : ℤ) =
        (M : ℤ) * (k : ℤ) * (q : ℤ) - (m δ₁ hδ₁ : ℤ) * (k : ℤ) * (q : ℤ) := by ring
    have hexp2 : ((M : ℤ) - (m δ₂ hδ₂ : ℤ)) * (k : ℤ) * (q : ℤ) =
        (M : ℤ) * (k : ℤ) * (q : ℤ) - (m δ₂ hδ₂ : ℤ) * (k : ℤ) * (q : ℤ) := by ring
    linarith
  have hdec0 : (DirectSum.decompose 𝒲 (∑ δ ∈ s, h' ^ t * b δ) (W γ) : A) = 0 := by
    rw [ht, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
  have hdec_eq : (DirectSum.decompose 𝒲 (∑ δ ∈ s, h' ^ t * b δ) (W γ) : A) = h' ^ t * b γ := by
    have hdec_sum : ∀ (u : Finset (RootLattice n)),
        DirectSum.decompose 𝒲 (∑ δ ∈ u, h' ^ t * b δ) =
          ∑ δ ∈ u, DirectSum.decompose 𝒲 (h' ^ t * b δ) := by
      intro u
      induction u using Finset.cons_induction with
      | empty => simp [DirectSum.decompose_zero]
      | cons a u ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, DirectSum.decompose_add, ih]
    rw [hdec_sum, DirectSum.sum_apply, Submodule.coe_sum]
    trans ∑ δ ∈ s, ((DirectSum.of (fun i ↦ ↥(𝒲 i)) (W δ) ⟨_, hW_mem δ⟩) (W γ) : A)
    · refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [DirectSum.decompose_of_mem 𝒲 (hW_mem δ)]
    rw [Finset.sum_eq_single γ]
    · rw [DirectSum.of_eq_same]
    · intro δ hδ hδγ
      have hne : W δ ≠ W γ := fun hW ↦ hδγ (hW_inj δ hδ γ hγ hW)
      rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
    · intro hnot; exact absurd hγ hnot
  rw [hdec_eq] at hdec0
  rw [hf_M γ hγ]
  exact (hmk_eq_zero _).mpr ⟨t, hdec0⟩

private theorem isInternal_awayRootPieceAux :
    DirectSum.IsInternal (awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv) := by
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  by_cases hh0 : h' = 0
  · have _ := subsingleton_away_of_eq_zero 𝒜 hh0
    refine ⟨fun x y _ ↦ DFinsupp.ext fun γ ↦ Subtype.ext (Subsingleton.elim _ _),
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv hh0)
      (iSup_awayRootPieceAux_eq_top hk hcop hJ hd hh'_deg hh'_inv hh0)

end Aux

/-- The `RootLattice n`-graded pieces of `Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h)` for a
positive-degree homogeneous `SLDiagTorus K n`-invariant element `h ∈ AT.grading 𝒜 d`. -/
noncomputable def awayRootPiece {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k n) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {d : ℕ} (hd : 0 < d) (h : torusInvariantsSubalgebra hJ)
    (hh_deg : h ∈ (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) d)
    (γ : RootLattice n) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Submodule K (Away (pluckerTotalGrading K k n J)
      (((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J)).toGradedRingHom
        h)) :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  awayRootPieceAux hk hcop hJ hd
    (Graded.map_mem (AT.gradedVal 𝒜).toGradedRingHom hh_deg)
    ((congrFun (Subalgebra.coe_gradedVal AT 𝒜) h).symm ▸ h.2) γ

/-- Introduction rule for `awayRootPiece`: a homogeneous fraction `Away.mk ... m a ha` whose
numerator `a` has torus weight `w` satisfying `(w j : ℤ) - m * k * (d / n) = γ j` belongs to
`awayRootPiece ... γ`. -/
theorem mk_mem_awayRootPiece {K : Type*} [Field K] [Infinite K] {k n : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k n) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {d : ℕ} (hd : 0 < d) (h : torusInvariantsSubalgebra hJ)
    (hh_deg : h ∈ (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) d)
    (γ : RootLattice n) (m : ℕ) (a : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
    (ha : a ∈ pluckerTotalGrading K k n J (m • d))
    (w : Fin n → ℕ)
    (hw : a ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J w)
    (hγ : ∀ j : Fin n, (w j : ℤ) - ((m * k * (d / n) : ℕ) : ℤ) = γ.1 j) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let 𝒜 := pluckerTotalGrading K k n J
    let AT := torusInvariantsSubalgebra hJ
    Away.mk 𝒜 (Graded.map_mem (AT.gradedVal 𝒜).toGradedRingHom hh_deg) m a ha ∈
      awayRootPiece hk hcop hJ hd h hh_deg γ :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  mk_mem_awayRootPieceAux hk hcop hJ hd
    (Graded.map_mem (AT.gradedVal 𝒜).toGradedRingHom hh_deg)
    ((congrFun (Subalgebra.coe_gradedVal AT 𝒜) h).symm ▸ h.2) γ m a ha w hw hγ

/-- Structural theorem for `awayRootPiece`: it forms an internal `RootLattice n`-graded algebra on
`Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h)` whose degree-`0` piece coincides isomorphically with
`Away (AT.grading 𝒜) h`. -/
theorem gradedAlgebra_awayRootPiece {K : Type u} [Field K] [Infinite K] {k n : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime k n) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {d : ℕ} (hd : 0 < d) (h : torusInvariantsSubalgebra hJ)
    (hh_deg : h ∈ (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) d) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let 𝒜 := pluckerTotalGrading K k n J
    let AT := torusInvariantsSubalgebra hJ
    DirectSum.IsInternal (awayRootPiece hk hcop hJ hd h hh_deg) ∧
      SetLike.GradedMonoid (awayRootPiece hk hcop hJ hd h hh_deg) ∧
      Function.Injective (Away.map (AT.gradedVal 𝒜).toGradedRingHom h) ∧
      (∀ z ∈ awayRootPiece hk hcop hJ hd h hh_deg 0,
        ∃ y : Away (AT.grading 𝒜) h,
          Away.map (AT.gradedVal 𝒜).toGradedRingHom h y = z) ∧
      (∀ y : Away (AT.grading 𝒜) h,
        Away.map (AT.gradedVal 𝒜).toGradedRingHom h y ∈
          awayRootPiece hk hcop hJ hd h hh_deg 0) := by
  classical
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let A := MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J
  let 𝒜 := pluckerTotalGrading K k n J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  let AT := torusInvariantsSubalgebra hJ
  let f := (AT.gradedVal 𝒜).toGradedRingHom
  have hh'_eq : f h = h.1 := congrFun (Subalgebra.coe_gradedVal AT 𝒜) h
  have hh'_deg : f h ∈ 𝒜 d := Graded.map_mem f hh_deg
  have hh'_inv : f h ∈ AT := hh'_eq.symm ▸ h.2
  refine ⟨isInternal_awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv,
    gradedMonoid_awayRootPieceAux hk hcop hJ hd hh'_deg hh'_inv, ?_, ?_, ?_⟩
  · intro y₁ y₂ hy
    obtain ⟨m₁, a₁, ha₁, rfl⟩ := Away.mk_surjective (AT.grading 𝒜) hh_deg y₁
    obtain ⟨m₂, a₂, ha₂, rfl⟩ := Away.mk_surjective (AT.grading 𝒜) hh_deg y₂
    rw [Away.map_mk, Away.map_mk] at hy
    have hval := congrArg HomogeneousLocalization.val hy
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨_, s, rfl⟩, hs⟩ := hval
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨h ^ s, s, rfl⟩, Subtype.ext ?_⟩
    have hcoe1 : f a₁ = a₁.1 := congrFun (Subalgebra.coe_gradedVal AT 𝒜) a₁
    have hcoe2 : f a₂ = a₂.1 := congrFun (Subalgebra.coe_gradedVal AT 𝒜) a₂
    dsimp only at hs ⊢
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [← hh'_eq, ← hcoe1, ← hcoe2]
    exact hs
  · by_cases hh0 : f h = 0
    · have _ := subsingleton_away_of_eq_zero 𝒜 hh0
      exact fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩
    · intro z hz
      obtain ⟨m, a, ha, w, hw, h0, rfl⟩ :=
        (mem_awayRootPieceAux_iff_of_ne_zero hk hcop hJ hd hh'_deg hh'_inv hh0 0 z).mp hz
      have hw_const : ∀ j : Fin n, w j = m * k * (d / n) := fun j ↦ by
        have hj := h0 j; simp only [rootLattice_zero_val] at hj
        exact_mod_cast sub_eq_zero.mp hj
      have ha_inv : a ∈ AT := fun t ↦ by
        rw [quotient_smul_of_mem_quotientPiece hJ t hw,
          show w = fun _ ↦ m * k * (d / n) from funext hw_const,
          SLDiagTorus.weightChar_const, one_smul]
      have ha_grad : (⟨a, ha_inv⟩ : AT) ∈ AT.grading 𝒜 (m • d) :=
        (Subalgebra.mem_grading_iff AT 𝒜).mpr ha
      refine ⟨Away.mk (AT.grading 𝒜) hh_deg m ⟨a, ha_inv⟩ ha_grad, ?_⟩
      rw [Away.map_mk]
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk, Away.val_mk]
      have hcoe : f ⟨a, ha_inv⟩ = a := congrFun (Subalgebra.coe_gradedVal AT 𝒜) ⟨a, ha_inv⟩
      rw [hcoe]
  · by_cases hh0 : f h = 0
    · have _ := subsingleton_away_of_eq_zero 𝒜 hh0
      intro y
      dsimp only [awayRootPiece]
      rw [awayRootPieceAux_of_eq_zero hk hcop hJ hd hh'_deg hh'_inv hh0, Submodule.mem_bot]
      exact Subsingleton.elim _ _
    · have hdn : n * (d / n) = d :=
        Nat.mul_div_cancel' (dvd_degree_of_mem_fixedPoints_subalgebra hcop hJ hh0 hh'_deg hh'_inv)
      have hn_pos : 0 < n := by
        by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, zero_mul] at hdn; exact hd.ne hdn
      intro y
      obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective (AT.grading 𝒜) hh_deg y
      rw [Away.map_mk]
      have ha_coe : f a = a.1 := congrFun (Subalgebra.coe_gradedVal AT 𝒜) a
      have ha_deg' : a.1 ∈ 𝒜 (m • d) := (Subalgebra.mem_grading_iff AT 𝒜).mp ha
      have ha_wt : f a ∈ 𝒲 (fun _ ↦ m * k * (d / n)) := by
        rw [ha_coe, ← DirectSum.sum_support_decompose 𝒲 a.1]
        refine Submodule.sum_mem _ fun w hw ↦ ?_
        have hw_ne : ((DirectSum.decompose 𝒲 a.1 w : _) : A) ≠ 0 := by
          intro h0; rw [DFinsupp.mem_support_toFun] at hw; exact hw (Subtype.ext h0)
        obtain ⟨c, hc⟩ := (mem_fixedPoints_subalgebra_iff_const_weight hJ a.1).mp a.2 w hw_ne
        have hsum_w : ∑ j : Fin n, w j = n * (m * k * (d / n)) :=
          (decompose_torusWeight_mem_and_sum hJ ha_deg' rfl).2 rfl hdn hw_ne
        have hsum_c : ∑ j : Fin n, w j = n * c := by simp [hc]
        have hcq : c = m * k * (d / n) := Nat.eq_of_mul_eq_mul_left hn_pos (by linarith)
        rw [← show w = fun _ ↦ m * k * (d / n) from funext fun j ↦ (hc j).trans hcq]
        exact SetLike.coe_mem _
      exact mk_mem_awayRootPiece hk hcop hJ hd h hh_deg 0 m (f a) (Graded.map_mem f ha)
        (fun _ ↦ m * k * (d / n)) ha_wt (fun _ ↦ by simp)

/-- **Surjectivity of the GIT quotient morphism.** For any torus-weight-homogeneous ideal `J`
(`0 < k`, `Nat.Coprime k n`, `[Field K]`, `[Infinite K]`), the GIT quotient morphism
`Proj.partialMap (AT.gradedVal 𝒜) : (Proj.domainOpen _).toScheme ⟶ Proj (AT.grading 𝒜)`
is surjective. -/
theorem surjective_partialMap_torusQuotient {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Surjective (Proj.partialMap
      ((torusInvariantsSubalgebra hJ).gradedVal
        (pluckerTotalGrading K k n J)).toGradedRingHom) := by
  classical
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨d, hd, h, hh_deg, hh_notMem⟩ :
      ∃ d > 0, ∃ h ∈ AT.grading 𝒜 d, h ∉ y.asHomogeneousIdeal := by
    by_contra! hall
    exact y.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr hall)
  obtain ⟨p, hp⟩ : y ∈ Set.range (Proj.awayι (AT.grading 𝒜) h hh_deg hd) := by
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    exact hh_notMem
  let φ := Away.map (AT.gradedVal 𝒜).toGradedRingHom h
  let _ : Algebra (Away (AT.grading 𝒜) h) (Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h)) :=
    φ.toAlgebra
  obtain ⟨hInt, hGM, hInj, hSurj0, hMap0⟩ :=
    gradedAlgebra_awayRootPiece hk hcop hJ hd h hh_deg
  let ℬ (γ : RootLattice n) :
      Submodule (Away (AT.grading 𝒜) h) (Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h)) :=
    { carrier := awayRootPiece hk hcop hJ hd h hh_deg γ
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun r z hz ↦ by
        change φ r * z ∈ _
        simpa [zero_add] using hGM.mul_mem (hMap0 r) hz }
  let _ : SetLike.GradedMonoid ℬ :=
    { one_mem := hGM.one_mem
      mul_mem := fun _ _ _ _ ha hb ↦ hGM.mul_mem ha hb }
  let _ : GradedAlgebra ℬ := DirectSum.IsInternal.gradedAlgebra
    (show DirectSum.IsInternal ℬ from hInt)
  obtain ⟨q, hq⟩ := surjective_comap_of_graded_retraction ℬ hSurj0 hInj p
  let qSpec : Spec (CommRingCat.of (Away 𝒜 ((AT.gradedVal 𝒜).toGradedRingHom h))) := q
  refine ⟨Proj.domainAwayι (AT.gradedVal 𝒜).toGradedRingHom hd h hh_deg qSpec, ?_⟩
  rw [← Scheme.Hom.comp_apply, Proj.domainAwayι_partialMap, Scheme.Hom.comp_apply]
  have hspec : (Spec.map (CommRingCat.ofHom φ)) qSpec = p := hq
  rw [hspec, hp]

end AwayRootGrading

end Papers.arxiv_2112_08036
