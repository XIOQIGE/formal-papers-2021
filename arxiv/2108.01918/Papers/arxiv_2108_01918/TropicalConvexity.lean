module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Kumar Tewari, "Fundamental Theorem of
   Projective Geometry over Semirings", arXiv:2108.01918, https://arxiv.org/abs/2108.01918.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.LinearAlgebra.Projectivization.Semifield
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.Finset.Lattice.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Tropical Convexity and Automorphisms of Projective Tropical Polytopes

This module formalizes the tropical convexity definitions and Theorem `thm:finite_trop`
(Izhakian–Johnson–Kambites 2018, Theorem 5.4) discussed in Ayush Kumar Tewari, *Fundamental
Theorem of Projective Geometry over Semirings* (`arXiv:2108.01918`):

* Tropical convexity over `MaxTropical (WithBot ℝ)` (`IsTropicallyConvex`, `tropicalConvexHull`,
  `IsTropicalPolytope`, `IsProjectiveTropicalPolytope`), the equivalence between nonempty
  tropically convex sets and subsemimodules (`nonemptyTropicallyConvexEquivSubmodule`), and the
  correspondence with finitely generated subsemimodules.
* Finitary tropical convexity over `𝔽𝕋 = (ℝ, max, +)` (`finTropSmul`, `IsFinTropConvex`,
  `FinTropAut`), idempotent tropical matrices with tropically independent columns
  (`IsFinTropIdempotentMatrix`, `FinTropColIndep`, `IsKleeneProjectiveMatrix`), and projective
  `n`-polytopes (`finTropColumnSpan`, `IsProjectiveNPolytope`).
* Join-irreducible characterization (`isJoinIrreducibleIn_finTropColumnSpan_iff`) and Theorem 5.4
  of Izhakian–Johnson–Kambites (2018) (`thm_finite_trop`): every `𝔽𝕋`-automorphism of a projective
  `n`-polytope in `𝔽𝕋^n` is given by a coordinate permutation and translation, extends to an
  `𝔽𝕋`-automorphism of all of `𝔽𝕋^n`, and is a classical affine linear map.
* Explicit non-vacuity witness in `𝔽𝕋³` (`sampleProjectivePolytope3`, `sampleCyclicAut3`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.arxiv_2108_01918

open Projectivization (SemifieldProjectivization)

section TropicalConvexity

variable {n : ℕ}

/-- A subset `S` of `(Fin n → MaxTropical (WithBot ℝ))` is tropically convex if it is closed under
all two-term tropical linear combinations `a • x + b • y`. -/
def IsTropicallyConvex (S : Set (Fin n → MaxTropical (WithBot ℝ))) : Prop :=
  ∀ ⦃x y : Fin n → MaxTropical (WithBot ℝ)⦄, x ∈ S → y ∈ S →
    ∀ a b : MaxTropical (WithBot ℝ), a • x + b • y ∈ S

theorem isTropicallyConvex_def (S : Set (Fin n → MaxTropical (WithBot ℝ))) :
    IsTropicallyConvex S =
      ∀ ⦃x y : Fin n → MaxTropical (WithBot ℝ)⦄, x ∈ S → y ∈ S →
        ∀ a b : MaxTropical (WithBot ℝ), a • x + b • y ∈ S := by rfl

@[simp]
theorem isTropicallyConvex_iff {S : Set (Fin n → MaxTropical (WithBot ℝ))} :
    IsTropicallyConvex S ↔
      ∀ ⦃x y : Fin n → MaxTropical (WithBot ℝ)⦄, x ∈ S → y ∈ S →
        ∀ a b : MaxTropical (WithBot ℝ), a • x + b • y ∈ S := by rfl

/-- The empty subset of `𝕋^n` is tropically convex. -/
theorem isTropicallyConvex_empty :
    IsTropicallyConvex (∅ : Set (Fin n → MaxTropical (WithBot ℝ))) := by
  intro x _ hx
  exact False.elim hx

/-- Every nonempty tropically convex subset contains `0`. -/
theorem IsTropicallyConvex.zero_mem {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S) (hne : S.Nonempty) : (0 : Fin n → MaxTropical (WithBot ℝ)) ∈ S := by
  rcases hne with ⟨x, hx⟩
  have h := hS hx hx 0 0
  simpa using h

/-- A tropically convex subset is closed under addition. -/
theorem IsTropicallyConvex.add_mem {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S) {x y : Fin n → MaxTropical (WithBot ℝ)} (hx : x ∈ S) (hy : y ∈ S) :
    x + y ∈ S := by
  have h := hS hx hy 1 1
  simpa using h

/-- A tropically convex subset is closed under scalar multiplication. -/
theorem IsTropicallyConvex.smul_mem {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S) (a : MaxTropical (WithBot ℝ))
    {x : Fin n → MaxTropical (WithBot ℝ)} (hx : x ∈ S) : a • x ∈ S := by
  have h := hS hx hx a 0
  simpa using h

/-- A nonempty tropically convex subset of `𝕋^n` forms a subsemimodule of `𝕋^n`. -/
def IsTropicallyConvex.toSubmodule {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S) (hne : S.Nonempty) :
    Submodule (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ)) where
  carrier := S
  zero_mem' := hS.zero_mem hne
  add_mem' hx hy := hS.add_mem hx hy
  smul_mem' a _ hx := hS.smul_mem a hx

@[simp]
theorem IsTropicallyConvex.mem_toSubmodule {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S) (hne : S.Nonempty) (x : Fin n → MaxTropical (WithBot ℝ)) :
    x ∈ hS.toSubmodule hne ↔ x ∈ S := by rfl

/-- Every subsemimodule of `𝕋^n` has tropically convex carrier. -/
theorem submodule_isTropicallyConvex
    (M : Submodule (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ))) :
    IsTropicallyConvex (M : Set (Fin n → MaxTropical (WithBot ℝ))) := by
  intro x y hx hy a b
  exact M.add_mem (M.smul_mem a hx) (M.smul_mem b hy)

/-- Nonempty tropically convex subsets of `𝕋^n` are equivalent to subsemimodules of `𝕋^n`. -/
noncomputable def nonemptyTropicallyConvexEquivSubmodule (n : ℕ) :
    { S : Set (Fin n → MaxTropical (WithBot ℝ)) // S.Nonempty ∧ IsTropicallyConvex S } ≃
      Submodule (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ)) where
  toFun S := S.2.2.toSubmodule S.2.1
  invFun M := ⟨(M : Set _), ⟨0, M.zero_mem⟩, submodule_isTropicallyConvex M⟩
  left_inv S := by
    ext x
    rfl
  right_inv M := by
    ext x
    rfl

@[simp]
theorem nonemptyTropicallyConvexEquivSubmodule_apply (n : ℕ)
    (S : { S : Set (Fin n → MaxTropical (WithBot ℝ)) // S.Nonempty ∧ IsTropicallyConvex S }) :
    (nonemptyTropicallyConvexEquivSubmodule n S : Set (Fin n → MaxTropical (WithBot ℝ))) = S.1 := by
  rfl

@[simp]
theorem nonemptyTropicallyConvexEquivSubmodule_symm_apply (n : ℕ)
    (M : Submodule (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ))) :
    ((nonemptyTropicallyConvexEquivSubmodule n).symm M).1 = (M : Set _) := by
  rfl

/-- The tropical convex hull of a subset `V ⊆ 𝕋^n` is the smallest tropically convex subset of
`𝕋^n` containing `V`. -/
def tropicalConvexHull (V : Set (Fin n → MaxTropical (WithBot ℝ))) :
    Set (Fin n → MaxTropical (WithBot ℝ)) :=
  ⋂ (S : Set (Fin n → MaxTropical (WithBot ℝ))) (_ : V ⊆ S) (_ : IsTropicallyConvex S), S

theorem tropicalConvexHull_def (V : Set (Fin n → MaxTropical (WithBot ℝ))) :
    tropicalConvexHull V =
      ⋂ (S : Set (Fin n → MaxTropical (WithBot ℝ))) (_ : V ⊆ S) (_ : IsTropicallyConvex S), S := by
  rfl

theorem mem_tropicalConvexHull_iff {V : Set (Fin n → MaxTropical (WithBot ℝ))}
    {x : Fin n → MaxTropical (WithBot ℝ)} :
    x ∈ tropicalConvexHull V ↔
      ∀ S : Set (Fin n → MaxTropical (WithBot ℝ)), V ⊆ S → IsTropicallyConvex S → x ∈ S := by
  simp [tropicalConvexHull_def]

/-- Every subset is contained in its tropical convex hull. -/
theorem subset_tropicalConvexHull (V : Set (Fin n → MaxTropical (WithBot ℝ))) :
    V ⊆ tropicalConvexHull V := by
  intro x hx
  rw [mem_tropicalConvexHull_iff]
  intro S hVS _
  exact hVS hx

/-- The tropical convex hull of any subset is tropically convex. -/
theorem isTropicallyConvex_tropicalConvexHull (V : Set (Fin n → MaxTropical (WithBot ℝ))) :
    IsTropicallyConvex (tropicalConvexHull V) := by
  intro x y hx hy a b
  rw [mem_tropicalConvexHull_iff] at hx hy ⊢
  intro S hVS hS
  exact hS (hx S hVS hS) (hy S hVS hS) a b

/-- The tropical convex hull is the smallest tropically convex superset. -/
theorem tropicalConvexHull_min {V S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hV : V ⊆ S) (hS : IsTropicallyConvex S) : tropicalConvexHull V ⊆ S := by
  intro x hx
  exact (mem_tropicalConvexHull_iff.mp hx) S hV hS

/-- The tropical convex hull of the empty set is empty. -/
@[simp]
theorem tropicalConvexHull_empty :
    tropicalConvexHull (∅ : Set (Fin n → MaxTropical (WithBot ℝ))) = ∅ := by
  apply Set.eq_empty_of_subset_empty
  exact tropicalConvexHull_min (Set.Subset.refl ∅) isTropicallyConvex_empty

/-- For a nonempty subset `V ⊆ 𝕋^n`, the tropical convex hull coincides with the subsemimodule
spanned by `V`. -/
theorem tropicalConvexHull_eq_span {V : Set (Fin n → MaxTropical (WithBot ℝ))} (hV : V.Nonempty) :
    tropicalConvexHull V =
      (Submodule.span (MaxTropical (WithBot ℝ)) V : Set (Fin n → MaxTropical (WithBot ℝ))) := by
  apply Set.Subset.antisymm
  · exact tropicalConvexHull_min Submodule.subset_span (submodule_isTropicallyConvex _)
  · have hne : (tropicalConvexHull V).Nonempty := hV.mono (subset_tropicalConvexHull V)
    have hsub :
        Submodule.span (MaxTropical (WithBot ℝ)) V ≤
          (isTropicallyConvex_tropicalConvexHull V).toSubmodule hne :=
      Submodule.span_le.mpr (subset_tropicalConvexHull V)
    exact hsub

/-- A subset equals its own tropical convex hull if and only if it is tropically convex. -/
theorem tropicalConvexHull_eq_self_iff {V : Set (Fin n → MaxTropical (WithBot ℝ))} :
    tropicalConvexHull V = V ↔ IsTropicallyConvex V := by
  constructor
  · intro h
    rw [← h]
    exact isTropicallyConvex_tropicalConvexHull V
  · intro hV
    exact Set.Subset.antisymm (tropicalConvexHull_min Set.Subset.rfl hV)
      (subset_tropicalConvexHull V)

/-- A subset of `𝕋^n` is a tropical polytope if it is the tropical convex hull of a finite set of
points. -/
def IsTropicalPolytope (S : Set (Fin n → MaxTropical (WithBot ℝ))) : Prop :=
  ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)), S = tropicalConvexHull (V : Set _)

theorem isTropicalPolytope_def (S : Set (Fin n → MaxTropical (WithBot ℝ))) :
    IsTropicalPolytope S =
      ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)), S = tropicalConvexHull (V : Set _) := by rfl

@[simp]
theorem isTropicalPolytope_iff {S : Set (Fin n → MaxTropical (WithBot ℝ))} :
    IsTropicalPolytope S ↔
      ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)), S = tropicalConvexHull (V : Set _) := by rfl

/-- Every tropical polytope is tropically convex. -/
theorem IsTropicalPolytope.isTropicallyConvex {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicalPolytope S) : IsTropicallyConvex S := by
  rcases hS with ⟨V, rfl⟩
  exact isTropicallyConvex_tropicalConvexHull (V : Set (Fin n → MaxTropical (WithBot ℝ)))

/-- Every nonempty tropical polytope corresponds to a finitely generated subsemimodule of `𝕋^n`. -/
theorem IsTropicalPolytope.fg_toSubmodule {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicalPolytope S) (hne : S.Nonempty) :
    (hS.isTropicallyConvex.toSubmodule hne).FG := by
  rcases hS with ⟨V, hVeq⟩
  have hVne : (V : Set (Fin n → MaxTropical (WithBot ℝ))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hVeq, h, tropicalConvexHull_empty] at hne
    exact Set.not_nonempty_empty hne
  refine ⟨V, ?_⟩
  ext x
  change x ∈ Submodule.span (MaxTropical (WithBot ℝ)) (V : Set _) ↔ x ∈ S
  rw [hVeq, tropicalConvexHull_eq_span hVne]
  rfl

/-- Image of a subset `S ⊆ 𝕋^n` in the tropical projective space `𝕋ℙ^{n-1}`. -/
def projectivizeSet (S : Set (Fin n → MaxTropical (WithBot ℝ))) :
    Set (SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ))) :=
  { p | ∃ (x : Fin n → MaxTropical (WithBot ℝ)) (hx : x ≠ 0),
      x ∈ S ∧ p = SemifieldProjectivization.mk (MaxTropical (WithBot ℝ)) x hx }

theorem projectivizeSet_def (S : Set (Fin n → MaxTropical (WithBot ℝ))) :
    projectivizeSet S =
      { p | ∃ (x : Fin n → MaxTropical (WithBot ℝ)) (hx : x ≠ 0),
          x ∈ S ∧ p = SemifieldProjectivization.mk (MaxTropical (WithBot ℝ)) x hx } := by rfl

theorem mem_projectivizeSet_iff {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    {p : SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ))} :
    p ∈ projectivizeSet S ↔
      ∃ (x : Fin n → MaxTropical (WithBot ℝ)) (hx : x ≠ 0),
        x ∈ S ∧ p = SemifieldProjectivization.mk (MaxTropical (WithBot ℝ)) x hx := by rfl

/-- For a tropically convex set `S ⊆ 𝕋^n`, a projective point lies in `projectivizeSet S` if and
only if its representative lies in `S`. -/
theorem mem_projectivizeSet_iff_rep {S : Set (Fin n → MaxTropical (WithBot ℝ))}
    (hS : IsTropicallyConvex S)
    (p : SemifieldProjectivization (MaxTropical (WithBot ℝ)) (Fin n → MaxTropical (WithBot ℝ))) :
    p ∈ projectivizeSet S ↔ p.rep ∈ S := by
  constructor
  · rintro ⟨x, hx, hxS, rfl⟩
    obtain ⟨a, ha⟩ :=
      SemifieldProjectivization.exists_smul_eq_mk_rep (R := MaxTropical (WithBot ℝ)) x hx
    rw [← ha, Units.smul_def]
    exact hS.smul_mem (a : MaxTropical (WithBot ℝ)) hxS
  · intro hp
    exact ⟨p.rep, p.rep_ne_zero, hp, (SemifieldProjectivization.mk_rep p).symm⟩

/-- A tropical polytope in tropical projective space is the projectivization of the tropical convex
hull of a finite set of points. -/
def IsProjectiveTropicalPolytope
    (P : Set (SemifieldProjectivization (MaxTropical (WithBot ℝ))
      (Fin n → MaxTropical (WithBot ℝ)))) : Prop :=
  ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)),
    P = projectivizeSet (tropicalConvexHull (V : Set _))

theorem isProjectiveTropicalPolytope_def
    (P : Set (SemifieldProjectivization (MaxTropical (WithBot ℝ))
      (Fin n → MaxTropical (WithBot ℝ)))) :
    IsProjectiveTropicalPolytope P =
      ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)),
        P = projectivizeSet (tropicalConvexHull (V : Set _)) := by rfl

@[simp]
theorem isProjectiveTropicalPolytope_iff
    {P : Set (SemifieldProjectivization (MaxTropical (WithBot ℝ))
      (Fin n → MaxTropical (WithBot ℝ)))} :
    IsProjectiveTropicalPolytope P ↔
      ∃ V : Finset (Fin n → MaxTropical (WithBot ℝ)),
        P = projectivizeSet (tropicalConvexHull (V : Set _)) := by rfl

end TropicalConvexity

section FinitaryTropical

variable {n : ℕ}

/-- Scalar action of the finitary tropical semiring `𝔽𝕋 = (ℝ, max, +)` on `𝔽𝕋^n = (Fin n → ℝ)`,
given by uniform real translation `(a ⊙ x) i = a + x i`. -/
def finTropSmul (a : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ a + x i

theorem finTropSmul_def (a : ℝ) (x : Fin n → ℝ) :
    finTropSmul a x = fun i ↦ a + x i := by rfl

@[simp]
theorem finTropSmul_apply (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    finTropSmul a x i = a + x i := by rfl

@[simp]
theorem finTropSmul_zero (x : Fin n → ℝ) : finTropSmul (0 : ℝ) x = x := by
  ext i
  simp

theorem finTropSmul_add (a b : ℝ) (x : Fin n → ℝ) :
    finTropSmul (a + b) x = finTropSmul a (finTropSmul b x) := by
  ext i
  simp [add_assoc]

theorem finTropSmul_sup (a : ℝ) (x y : Fin n → ℝ) :
    finTropSmul a (x ⊔ y) = finTropSmul a x ⊔ finTropSmul a y := by
  ext i
  simp [add_max]

theorem finTropSmul_le_finTropSmul_iff (a : ℝ) {x y : Fin n → ℝ} :
    finTropSmul a x ≤ finTropSmul a y ↔ x ≤ y := by
  constructor
  · intro h i
    have hi := h i
    simp only [finTropSmul_apply] at hi
    linarith
  · intro h i
    simp only [finTropSmul_apply]
    linarith [h i]

/-- Bridge between componentwise `finTropSmul` on `Fin n → ℝ` and multiplication in
`MaxTropical ℝ`. -/
theorem trop_finTropSmul (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    MaxTropical.trop (finTropSmul a x i) = MaxTropical.trop a * MaxTropical.trop (x i) := by
  rfl

/-- A subset `P ⊆ 𝔽𝕋^n` is finitary tropically convex (`𝔽𝕋`-subsemimodule) if it is closed under
pairwise componentwise `sup` (`max`) and uniform real translation `finTropSmul`. -/
def IsFinTropConvex (P : Set (Fin n → ℝ)) : Prop :=
  (∀ ⦃x y : Fin n → ℝ⦄, x ∈ P → y ∈ P → x ⊔ y ∈ P) ∧
  (∀ (a : ℝ) ⦃x : Fin n → ℝ⦄, x ∈ P → finTropSmul a x ∈ P)

theorem isFinTropConvex_def (P : Set (Fin n → ℝ)) :
    IsFinTropConvex P =
      ((∀ ⦃x y : Fin n → ℝ⦄, x ∈ P → y ∈ P → x ⊔ y ∈ P) ∧
       (∀ (a : ℝ) ⦃x : Fin n → ℝ⦄, x ∈ P → finTropSmul a x ∈ P)) := by rfl

@[simp]
theorem isFinTropConvex_iff {P : Set (Fin n → ℝ)} :
    IsFinTropConvex P ↔
      (∀ ⦃x y : Fin n → ℝ⦄, x ∈ P → y ∈ P → x ⊔ y ∈ P) ∧
      (∀ (a : ℝ) ⦃x : Fin n → ℝ⦄, x ∈ P → finTropSmul a x ∈ P) := by rfl

/-- The ambient space `𝔽𝕋^n` is finitary tropically convex. -/
theorem isFinTropConvex_univ : IsFinTropConvex (Set.univ : Set (Fin n → ℝ)) :=
  ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩

/-- A finitary tropically convex set is closed under nonempty finite suprema. -/
theorem IsFinTropConvex.sup'_mem {P : Set (Fin n → ℝ)} (hP : IsFinTropConvex P)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Fin n → ℝ}
    (hf : ∀ i ∈ s, f i ∈ P) : s.sup' hs f ∈ P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons ht]
    exact hP.1 (hf a (Finset.mem_cons_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- An `𝔽𝕋`-automorphism of a subset `P ⊆ 𝔽𝕋^n`: a bijection `P ≃ P` preserving pairwise
componentwise `sup` and uniform real translation whenever the result stays in `P`. -/
structure FinTropAut (P : Set (Fin n → ℝ)) where
  /-- Underlying bijection `P ≃ P`. -/
  toEquiv : P ≃ P
  /-- Preservation of pairwise `sup`. -/
  map_sup' : ∀ (x y : P) (h : (x : Fin n → ℝ) ⊔ (y : Fin n → ℝ) ∈ P),
    (toEquiv ⟨(x : Fin n → ℝ) ⊔ y, h⟩ : Fin n → ℝ) =
      (toEquiv x : Fin n → ℝ) ⊔ (toEquiv y : Fin n → ℝ)
  /-- Preservation of uniform real translation. -/
  map_smul' : ∀ (a : ℝ) (x : P) (h : finTropSmul a (x : Fin n → ℝ) ∈ P),
    (toEquiv ⟨finTropSmul a (x : Fin n → ℝ), h⟩ : Fin n → ℝ) =
      finTropSmul a (toEquiv x : Fin n → ℝ)

/-- Every `𝔽𝕋`-automorphism of a finitary tropically convex set is an order isomorphism for the
coordinatewise order. -/
theorem FinTropAut.le_iff_le {P : Set (Fin n → ℝ)} (hP : IsFinTropConvex P)
    (φ : FinTropAut P) (x y : P) :
    (x : Fin n → ℝ) ≤ (y : Fin n → ℝ) ↔
      (φ.toEquiv x : Fin n → ℝ) ≤ (φ.toEquiv y : Fin n → ℝ) := by
  constructor
  · intro hxy
    have hsup : (x : Fin n → ℝ) ⊔ (y : Fin n → ℝ) = (y : Fin n → ℝ) := sup_eq_right.mpr hxy
    have hmem : (x : Fin n → ℝ) ⊔ (y : Fin n → ℝ) ∈ P := hP.1 x.2 y.2
    have h1 := φ.map_sup' x y hmem
    have hsub : (⟨(x : Fin n → ℝ) ⊔ (y : Fin n → ℝ), hmem⟩ : P) = y := Subtype.ext hsup
    rw [hsub] at h1
    exact sup_eq_right.mp h1.symm
  · intro hφ
    have hmem : (x : Fin n → ℝ) ⊔ (y : Fin n → ℝ) ∈ P := hP.1 x.2 y.2
    have h1 := φ.map_sup' x y hmem
    rw [sup_eq_right.mpr hφ] at h1
    have hsub : (⟨(x : Fin n → ℝ) ⊔ (y : Fin n → ℝ), hmem⟩ : P) = y :=
      φ.toEquiv.injective (Subtype.ext h1)
    exact sup_eq_right.mp (congrArg Subtype.val hsub)

/-- The inverse of an `𝔽𝕋`-automorphism of a finitary tropically convex set is an
`𝔽𝕋`-automorphism. -/
def FinTropAut.symm {P : Set (Fin n → ℝ)} (hP : IsFinTropConvex P) (φ : FinTropAut P) :
    FinTropAut P where
  toEquiv := φ.toEquiv.symm
  map_sup' u v huv := by
    have hmem : (φ.toEquiv.symm u : Fin n → ℝ) ⊔ (φ.toEquiv.symm v : Fin n → ℝ) ∈ P :=
      hP.1 (φ.toEquiv.symm u).2 (φ.toEquiv.symm v).2
    have h1 := φ.map_sup' (φ.toEquiv.symm u) (φ.toEquiv.symm v) hmem
    simp only [Equiv.apply_symm_apply] at h1
    have h2 : φ.toEquiv ⟨(φ.toEquiv.symm u : Fin n → ℝ) ⊔ (φ.toEquiv.symm v : Fin n → ℝ), hmem⟩ =
        ⟨(u : Fin n → ℝ) ⊔ (v : Fin n → ℝ), huv⟩ := Subtype.ext h1
    have h3 := congrArg (fun z ↦ (φ.toEquiv.symm z : Fin n → ℝ)) h2
    simpa only [Equiv.symm_apply_apply] using h3.symm
  map_smul' a u hau := by
    have hmem : finTropSmul a (φ.toEquiv.symm u : Fin n → ℝ) ∈ P :=
      hP.2 a (φ.toEquiv.symm u).2
    have h1 := φ.map_smul' a (φ.toEquiv.symm u) hmem
    simp only [Equiv.apply_symm_apply] at h1
    have h2 : φ.toEquiv ⟨finTropSmul a (φ.toEquiv.symm u : Fin n → ℝ), hmem⟩ =
        ⟨finTropSmul a (u : Fin n → ℝ), hau⟩ := Subtype.ext h1
    have h3 := congrArg (fun z ↦ (φ.toEquiv.symm z : Fin n → ℝ)) h2
    simpa only [Equiv.symm_apply_apply] using h3.symm

/-- Every `𝔽𝕋`-automorphism preserves nonempty finite suprema. -/
theorem FinTropAut.map_finset_sup' {P : Set (Fin n → ℝ)} (hP : IsFinTropConvex P)
    (φ : FinTropAut P) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → P) :
    (φ.toEquiv ⟨s.sup' hs (fun i ↦ (f i : Fin n → ℝ)),
        hP.sup'_mem hs (fun i _ ↦ (f i).2)⟩ : Fin n → ℝ) =
      s.sup' hs (fun i ↦ (φ.toEquiv (f i) : Fin n → ℝ)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a t ha ht ih =>
    have hsup : (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ (f i : Fin n → ℝ)) =
        (f a : Fin n → ℝ) ⊔ t.sup' ht (fun i ↦ (f i : Fin n → ℝ)) := by
      rw [Finset.sup'_cons ht]
    have hmem_t : t.sup' ht (fun i ↦ (f i : Fin n → ℝ)) ∈ P :=
      hP.sup'_mem ht (fun i _ ↦ (f i).2)
    have hmem_c : (f a : Fin n → ℝ) ⊔ t.sup' ht (fun i ↦ (f i : Fin n → ℝ)) ∈ P :=
      hP.1 (f a).2 hmem_t
    have hsub : (⟨(Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ (f i : Fin n → ℝ)),
        hP.sup'_mem (Finset.cons_nonempty ha) (fun i _ ↦ (f i).2)⟩ : P) =
        ⟨(f a : Fin n → ℝ) ⊔ t.sup' ht (fun i ↦ (f i : Fin n → ℝ)), hmem_c⟩ :=
      Subtype.ext hsup
    rw [hsub, φ.map_sup' (f a) ⟨t.sup' ht (fun i ↦ (f i : Fin n → ℝ)), hmem_t⟩ hmem_c, ih,
      Finset.sup'_cons ht]

end FinitaryTropical

section ProjectivePolytopes

variable {n : ℕ}

/-- The `k`-th column of a real `n × n` matrix `E`. -/
def matCol (E : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : Fin n → ℝ :=
  fun i ↦ E i k

theorem matCol_def (E : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    matCol E k = fun i ↦ E i k := by rfl

@[simp]
theorem matCol_apply (E : Matrix (Fin n) (Fin n) ℝ) (k i : Fin n) :
    matCol E k i = E i k := by rfl

/-- Finitary tropical matrix-vector product `(E ⊙ x) i = max_k (E i k + x k)`. -/
def finTropMulVec [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ E i k + x k)

theorem finTropMulVec_def [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    finTropMulVec E x = fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ E i k + x k) := by
  rfl

@[simp]
theorem finTropMulVec_apply [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    finTropMulVec E x i = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ E i k + x k) := by rfl

/-- Finitary tropical matrix multiplication `(A ⊙ B) i j = max_k (A i k + B k j)`. -/
def finTropMatrixMul [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ A i k + B k j)

theorem finTropMatrixMul_def [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) :
    finTropMatrixMul A B =
      fun i j ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ A i k + B k j) := by rfl

@[simp]
theorem finTropMatrixMul_apply [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    finTropMatrixMul A B i j = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ A i k + B k j) := by
  rfl

/-- An `n × n` matrix `E` over `𝔽𝕋` is idempotent if `E ⊙ E = E`. -/
def IsFinTropIdempotentMatrix [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  finTropMatrixMul E E = E

theorem isFinTropIdempotentMatrix_def [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) :
    IsFinTropIdempotentMatrix E = (finTropMatrixMul E E = E) := by rfl

@[simp]
theorem isFinTropIdempotentMatrix_iff [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ} :
    IsFinTropIdempotentMatrix E ↔ finTropMatrixMul E E = E := by rfl

/-- The columns of `E` are tropically independent over `𝔽𝕋` if no column equals a nonempty
finitary tropical linear combination of the remaining columns. -/
def FinTropColIndep (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : Fin n) (s : Finset (Fin n)) (hs : s.Nonempty), k ∉ s → ∀ a : Fin n → ℝ,
    matCol E k ≠ s.sup' hs (fun j ↦ finTropSmul (a j) (matCol E j))

theorem finTropColIndep_def (E : Matrix (Fin n) (Fin n) ℝ) :
    FinTropColIndep E =
      ∀ (k : Fin n) (s : Finset (Fin n)) (hs : s.Nonempty), k ∉ s → ∀ a : Fin n → ℝ,
        matCol E k ≠ s.sup' hs (fun j ↦ finTropSmul (a j) (matCol E j)) := by rfl

@[simp]
theorem finTropColIndep_iff {E : Matrix (Fin n) (Fin n) ℝ} :
    FinTropColIndep E ↔
      ∀ (k : Fin n) (s : Finset (Fin n)) (hs : s.Nonempty), k ∉ s → ∀ a : Fin n → ℝ,
        matCol E k ≠ s.sup' hs (fun j ↦ finTropSmul (a j) (matCol E j)) := by rfl

/-- Kleene-star characterization of an idempotent `n × n` matrix over `𝔽𝕋` with tropically
independent columns: zero diagonal, triangle inequality, and strictly negative 2-cycles. -/
def IsKleeneProjectiveMatrix (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, E i i = 0) ∧ (∀ i j k, E i j + E j k ≤ E i k) ∧ (∀ i j, i ≠ j → E i j + E j i < 0)

theorem isKleeneProjectiveMatrix_def (E : Matrix (Fin n) (Fin n) ℝ) :
    IsKleeneProjectiveMatrix E =
      ((∀ i, E i i = 0) ∧ (∀ i j k, E i j + E j k ≤ E i k) ∧
       (∀ i j, i ≠ j → E i j + E j i < 0)) := by rfl

@[simp]
theorem isKleeneProjectiveMatrix_iff {E : Matrix (Fin n) (Fin n) ℝ} :
    IsKleeneProjectiveMatrix E ↔
      (∀ i, E i i = 0) ∧ (∀ i j k, E i j + E j k ≤ E i k) ∧
      (∀ i j, i ≠ j → E i j + E j i < 0) := by rfl

/-- An `n × n` matrix over `𝔽𝕋` (`n ≥ 1`) satisfies the Kleene projective matrix axioms if and only
if it is tropically idempotent (`E ⊙ E = E`) and has tropically independent columns. -/
theorem isKleeneProjectiveMatrix_iff_idempotent_and_colIndep [NeZero n]
    {E : Matrix (Fin n) (Fin n) ℝ} :
    IsKleeneProjectiveMatrix E ↔ IsFinTropIdempotentMatrix E ∧ FinTropColIndep E := by
  constructor
  · rintro ⟨hdiag, htri, hneg⟩
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [finTropMatrixMul_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun k _ ↦ htri i k j)
      · calc E i j = E i j + E j j := by rw [hdiag j, add_zero]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ E i k + E k j) :=
            Finset.le_sup' (fun k ↦ E i k + E k j) (Finset.mem_univ j)
    · intro k s hs hk a heq
      have hkk : E k k = s.sup' hs (fun j ↦ a j + E k j) := by
        have := congrFun heq k
        simpa [Finset.sup'_apply] using this
      rw [hdiag k] at hkk
      obtain ⟨j₀, hj₀, hval⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ a j + E k j)
      rw [← hkk] at hval
      have hj₀k : j₀ ≠ k := fun h ↦ hk (h ▸ hj₀)
      have hj₀_ge : a j₀ + E j₀ j₀ ≤ E j₀ k := by
        have := congrFun heq j₀
        simp only [matCol_apply, Finset.sup'_apply, finTropSmul_apply] at this
        rw [this]
        exact Finset.le_sup' (fun j ↦ a j + E j₀ j) hj₀
      rw [hdiag j₀, add_zero] at hj₀_ge
      have hcycle := hneg j₀ k hj₀k
      linarith
  · rintro ⟨hidem, hindep⟩
    have htri : ∀ i j k, E i j + E j k ≤ E i k := by
      intro i j k
      have h := congrFun (congrFun hidem i) k
      simp only [finTropMatrixMul_apply] at h
      rw [← h]
      exact Finset.le_sup' (fun m ↦ E i m + E m k) (Finset.mem_univ j)
    have hdiag : ∀ k, E k k = 0 := by
      intro k
      have hle : E k k ≤ 0 := by linarith [htri k k k]
      by_contra hne
      have hlt : E k k < 0 := lt_of_le_of_ne hle hne
      have h0 : E k k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ E k j + E j k) :=
        (congrFun (congrFun hidem k) k).symm
      obtain ⟨j₀, _, hj₀eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ E k j + E j k)
      rw [← h0] at hj₀eq
      have hj₀ne : j₀ ≠ k := by
        intro h
        subst h
        linarith
      let s : Finset (Fin n) := Finset.univ.erase k
      have hs : s.Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ j₀⟩⟩
      have hks : k ∉ s := Finset.notMem_erase k Finset.univ
      apply hindep k s hs hks (fun j ↦ E j k)
      ext i
      simp only [matCol_apply, Finset.sup'_apply, finTropSmul_apply]
      have hi : E i k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ E i j + E j k) :=
        (congrFun (congrFun hidem i) k).symm
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ E i j + E j k)
      rw [← hi] at hm
      have hmk : m ≠ k := by
        intro h
        subst h
        linarith
      apply le_antisymm
      · rw [hm, add_comm]
        exact Finset.le_sup' (fun j ↦ E j k + E i j) (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩)
      · exact Finset.sup'_le _ _ (fun j _ ↦ by linarith [htri i j k])
    have hneg : ∀ i j, i ≠ j → E i j + E j i < 0 := by
      intro i j hij
      have hle : E i j + E j i ≤ 0 := by linarith [htri i j i, hdiag i]
      by_contra hnotlt
      have heq0 : E i j + E j i = 0 := le_antisymm hle (not_lt.mp hnotlt)
      apply hindep j {i} (Finset.singleton_nonempty i)
        (by simp [hij.symm]) (fun _ ↦ E i j)
      ext m
      simp only [matCol_apply, Finset.sup'_singleton, finTropSmul_apply]
      have h1 : E m i + E i j ≤ E m j := htri m i j
      have h2 : E m j + E j i ≤ E m i := htri m j i
      linarith
    exact ⟨hdiag, htri, hneg⟩

/-- The finitary tropical column span of a matrix `E`: vectors `y ∈ 𝔽𝕋^n` satisfying
`E i j + y j ≤ y i` for all `i, j`. -/
def finTropColumnSpan (E : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  { y | ∀ i j, E i j + y j ≤ y i }

theorem finTropColumnSpan_def (E : Matrix (Fin n) (Fin n) ℝ) :
    finTropColumnSpan E = { y | ∀ i j, E i j + y j ≤ y i } := by rfl

@[simp]
theorem mem_finTropColumnSpan_iff {E : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    y ∈ finTropColumnSpan E ↔ ∀ i j, E i j + y j ≤ y i := by rfl

/-- Every column of a Kleene projective matrix belongs to its finitary tropical column span. -/
theorem matCol_mem_finTropColumnSpan {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) (k : Fin n) :
    matCol E k ∈ finTropColumnSpan E :=
  fun i j ↦ hE.2.1 i j k

/-- The finitary tropical column span of any matrix is finitary tropically convex. -/
theorem isFinTropConvex_finTropColumnSpan (E : Matrix (Fin n) (Fin n) ℝ) :
    IsFinTropConvex (finTropColumnSpan E) := by
  refine ⟨fun x y hx hy i j ↦ ?_, fun a x hx i j ↦ ?_⟩
  · simp only [Pi.sup_apply, add_max]
    exact max_le_max (hx i j) (hy i j)
  · simp only [finTropSmul_apply]
    linarith [hx i j]

/-- Every `y ∈ finTropColumnSpan E` equals the finitary tropical combination of the columns of `E`
with coefficients `y k`. -/
theorem eq_sup'_matCols_of_mem [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) {y : Fin n → ℝ} (hy : y ∈ finTropColumnSpan E) :
    y = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ finTropSmul (y k) (matCol E k)) := by
  ext i
  simp only [Finset.sup'_apply, finTropSmul_apply, matCol_apply]
  apply le_antisymm
  · calc y i = y i + E i i := by rw [hE.1 i, add_zero]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ y k + E i k) :=
        Finset.le_sup' (fun k ↦ y k + E i k) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ (fun k _ ↦ by linarith [hy i k])

/-- `finTropMulVec E` lands in `finTropColumnSpan E` whenever `E` satisfies the triangle
inequality. -/
theorem finTropMulVec_mem_finTropColumnSpan [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) (x : Fin n → ℝ) :
    finTropMulVec E x ∈ finTropColumnSpan E := by
  intro i j
  simp only [finTropMulVec_apply]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ E j k + x k)
  rw [hk]
  calc E i j + (E j k + x k) = (E i j + E j k) + x k := by ring
    _ ≤ E i k + x k := by linarith [hE.2.1 i j k]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ E i m + x m) :=
      Finset.le_sup' (fun m ↦ E i m + x m) (Finset.mem_univ k)

/-- `finTropColumnSpan E` is the fixed-point set of `finTropMulVec E`, exhibiting it as a retract
of `𝔽𝕋^n`. -/
theorem finTropMulVec_eq_self_iff [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) {y : Fin n → ℝ} :
    finTropMulVec E y = y ↔ y ∈ finTropColumnSpan E := by
  constructor
  · intro h
    rw [← h]
    exact finTropMulVec_mem_finTropColumnSpan hE y
  · intro hy
    ext i
    simp only [finTropMulVec_apply]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun k _ ↦ hy i k)
    · calc y i = E i i + y i := by rw [hE.1 i, zero_add]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ E i k + y k) :=
          Finset.le_sup' (fun k ↦ E i k + y k) (Finset.mem_univ i)

/-- The retract `finTropMulVec E` is idempotent and its range equals `finTropColumnSpan E`. -/
theorem finTropMulVec_idempotent [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) (x : Fin n → ℝ) :
    finTropMulVec E (finTropMulVec E x) = finTropMulVec E x :=
  (finTropMulVec_eq_self_iff hE).mpr (finTropMulVec_mem_finTropColumnSpan hE x)

theorem finTropColumnSpan_eq_range_mulVec [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) :
    finTropColumnSpan E = Set.range (finTropMulVec E) := by
  ext y
  constructor
  · intro hy
    exact ⟨y, (finTropMulVec_eq_self_iff hE).mpr hy⟩
  · rintro ⟨x, rfl⟩
    exact finTropMulVec_mem_finTropColumnSpan hE x

/-- `finTropMulVec E` preserves `⊔` and `finTropSmul`, so `finTropColumnSpan E` is a retract of
`𝔽𝕋^n` in the category of `𝔽𝕋`-semimodules. -/
theorem finTropMulVec_sup [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    finTropMulVec E (x ⊔ y) = finTropMulVec E x ⊔ finTropMulVec E y := by
  ext i
  simp only [finTropMulVec_apply, Pi.sup_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun k _ ↦ ?_)
    rw [add_max]
    exact max_le_max
      (Finset.le_sup' (fun m ↦ E i m + x m) (Finset.mem_univ k))
      (Finset.le_sup' (fun m ↦ E i m + y m) (Finset.mem_univ k))
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ (fun k _ ↦ ?_)
      calc E i k + x k ≤ E i k + max (x k) (y k) := by linarith [le_max_left (x k) (y k)]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ E i m + max (x m) (y m)) :=
          Finset.le_sup' (fun m ↦ E i m + max (x m) (y m)) (Finset.mem_univ k)
    · refine Finset.sup'_le _ _ (fun k _ ↦ ?_)
      calc E i k + y k ≤ E i k + max (x k) (y k) := by linarith [le_max_right (x k) (y k)]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ E i m + max (x m) (y m)) :=
          Finset.le_sup' (fun m ↦ E i m + max (x m) (y m)) (Finset.mem_univ k)

theorem finTropMulVec_smul [NeZero n] (E : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    finTropMulVec E (finTropSmul a x) = finTropSmul a (finTropMulVec E x) := by
  ext i
  simp only [finTropMulVec_apply, finTropSmul_apply]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m ↦ E i m + x m)
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun m _ ↦ ?_)
    have hm : E i m + x m ≤ Finset.univ.sup' Finset.univ_nonempty (fun r ↦ E i r + x r) :=
      Finset.le_sup' (fun r ↦ E i r + x r) (Finset.mem_univ m)
    linarith
  · rw [hk]
    have hle : E i k + (a + x k) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun m ↦ E i m + (a + x m)) :=
      Finset.le_sup' (fun m ↦ E i m + (a + x m)) (Finset.mem_univ k)
    linarith

/-- A subset `P ⊆ 𝔽𝕋^n` is a projective `n`-polytope if it is the finitary tropical column span
of a Kleene projective `n × n` matrix (equivalently, an idempotent `n × n` matrix with tropically
independent columns). -/
def IsProjectiveNPolytope (P : Set (Fin n → ℝ)) : Prop :=
  ∃ E : Matrix (Fin n) (Fin n) ℝ, IsKleeneProjectiveMatrix E ∧ P = finTropColumnSpan E

theorem isProjectiveNPolytope_def (P : Set (Fin n → ℝ)) :
    IsProjectiveNPolytope P =
      ∃ E : Matrix (Fin n) (Fin n) ℝ, IsKleeneProjectiveMatrix E ∧ P = finTropColumnSpan E := by
  rfl

@[simp]
theorem isProjectiveNPolytope_iff {P : Set (Fin n → ℝ)} :
    IsProjectiveNPolytope P ↔
      ∃ E : Matrix (Fin n) (Fin n) ℝ, IsKleeneProjectiveMatrix E ∧ P = finTropColumnSpan E := by
  rfl

/-- An element `y ∈ P` is join-irreducible in `P` if `y = a ⊔ b` with `a, b ∈ P` implies
`y = a ∨ y = b`. -/
def IsJoinIrreducibleIn (P : Set (Fin n → ℝ)) (y : Fin n → ℝ) : Prop :=
  y ∈ P ∧ ∀ a ∈ P, ∀ b ∈ P, y = a ⊔ b → y = a ∨ y = b

theorem isJoinIrreducibleIn_def (P : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    IsJoinIrreducibleIn P y = (y ∈ P ∧ ∀ a ∈ P, ∀ b ∈ P, y = a ⊔ b → y = a ∨ y = b) := by rfl

@[simp]
theorem isJoinIrreducibleIn_iff {P : Set (Fin n → ℝ)} {y : Fin n → ℝ} :
    IsJoinIrreducibleIn P y ↔ y ∈ P ∧ ∀ a ∈ P, ∀ b ∈ P, y = a ⊔ b → y = a ∨ y = b := by rfl

private theorem isJoinIrreducibleIn_exists_eq_of_sup' {P : Set (Fin n → ℝ)}
    (hP : IsFinTropConvex P) {y : Fin n → ℝ} (hy : IsJoinIrreducibleIn P y)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Fin n → ℝ}
    (hf : ∀ i ∈ s, f i ∈ P) (heq : y = s.sup' hs f) :
    ∃ i ∈ s, y = f i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, by simpa using heq⟩
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons ht] at heq
    have hmem_t : t.sup' ht f ∈ P := hP.sup'_mem ht (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    rcases hy.2 (f a) (hf a (Finset.mem_cons_self a t)) (t.sup' ht f) hmem_t heq with hfa | hft
    · exact ⟨a, Finset.mem_cons_self a t, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)) hft
      exact ⟨i, Finset.mem_cons_of_mem hi, hfi⟩

/-- An element of `finTropColumnSpan E` is join-irreducible if and only if it is a finitary
tropical scalar multiple `a ⊙ c_k` of some column `c_k` of `E`. -/
theorem isJoinIrreducibleIn_finTropColumnSpan_iff [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) {y : Fin n → ℝ} :
    IsJoinIrreducibleIn (finTropColumnSpan E) y ↔
      ∃ (k : Fin n) (a : ℝ), y = finTropSmul a (matCol E k) := by
  constructor
  · intro hy
    have heq := eq_sup'_matCols_of_mem hE hy.1
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        finTropSmul (y k) (matCol E k) ∈ finTropColumnSpan E :=
      fun k _ ↦ (isFinTropConvex_finTropColumnSpan E).2 (y k) (matCol_mem_finTropColumnSpan hE k)
    obtain ⟨k, _, hk⟩ := isJoinIrreducibleIn_exists_eq_of_sup'
      (isFinTropConvex_finTropColumnSpan E) hy Finset.univ_nonempty hmem heq
    exact ⟨k, y k, hk⟩
  · rintro ⟨k, a, rfl⟩
    refine ⟨(isFinTropConvex_finTropColumnSpan E).2 a (matCol_mem_finTropColumnSpan hE k), ?_⟩
    intro u hu v hv huv
    have hk : a = max (u k) (v k) := by
      have := congrFun huv k
      simpa [hE.1 k] using this
    rcases max_choice (u k) (v k) with hmax | hmax
    · left
      have huk : u k = a := by linarith
      ext i
      have hle : u i ≤ a + E i k := by
        have := congrFun huv i
        simp only [finTropSmul_apply, matCol_apply, Pi.sup_apply] at this
        linarith [le_max_left (u i) (v i)]
      have hge : E i k + u k ≤ u i := hu i k
      simp only [finTropSmul_apply, matCol_apply]
      linarith
    · right
      have hvk : v k = a := by linarith
      ext i
      have hle : v i ≤ a + E i k := by
        have := congrFun huv i
        simp only [finTropSmul_apply, matCol_apply, Pi.sup_apply] at this
        linarith [le_max_right (u i) (v i)]
      have hge : E i k + v k ≤ v i := hv i k
      simp only [finTropSmul_apply, matCol_apply]
      linarith

/-- The column rays `{ a ⊙ c_k | a ∈ ℝ }` of a Kleene projective matrix are pairwise disjoint and
freely parametrized by `a ∈ ℝ`. -/
theorem finTropSmul_matCol_injective {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) {k j : Fin n} {a b : ℝ}
    (h : finTropSmul a (matCol E k) = finTropSmul b (matCol E j)) :
    k = j ∧ a = b := by
  have hk : a = b + E k j := by
    have := congrFun h k
    simpa [hE.1 k] using this
  have hj : a + E j k = b := by
    have := congrFun h j
    simpa [hE.1 j] using this
  have hkj : k = j := by
    by_contra hne
    linarith [hE.2.2 k j hne]
  subst hkj
  rw [hE.1 k, add_zero] at hk
  exact ⟨rfl, hk⟩

private theorem finTropSmul_matCol_le_matCol_iff {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) (k j : Fin n) (a : ℝ) :
    finTropSmul a (matCol E k) ≤ matCol E j ↔ a ≤ E k j := by
  constructor
  · intro h
    have hk := h k
    simp only [finTropSmul_apply, matCol_apply, hE.1 k, add_zero] at hk
    exact hk
  · intro h m
    simp only [finTropSmul_apply, matCol_apply]
    linarith [hE.2.1 m k j]

private theorem FinTropAut.isJoinIrreducibleIn {P : Set (Fin n → ℝ)}
    (hP : IsFinTropConvex P) (φ : FinTropAut P) {y : P}
    (hy : IsJoinIrreducibleIn P (y : Fin n → ℝ)) :
    IsJoinIrreducibleIn P (φ.toEquiv y : Fin n → ℝ) := by
  refine ⟨(φ.toEquiv y).2, ?_⟩
  intro a ha b hb hab
  let φinv := φ.symm hP
  have hmem : a ⊔ b ∈ P := hP.1 ha hb
  have h1 : (φ.toEquiv y : Fin n → ℝ) = (⟨a ⊔ b, hmem⟩ : P) := hab
  have h2 : y = φinv.toEquiv ⟨a ⊔ b, hmem⟩ := by
    have := congrArg φ.toEquiv.symm (Subtype.ext h1)
    simpa [φinv, FinTropAut.symm] using this
  have h3 : (y : Fin n → ℝ) =
      (φinv.toEquiv ⟨a, ha⟩ : Fin n → ℝ) ⊔ (φinv.toEquiv ⟨b, hb⟩ : Fin n → ℝ) := by
    have hsup := φinv.map_sup' ⟨a, ha⟩ ⟨b, hb⟩ hmem
    rw [← hsup]
    exact congrArg Subtype.val h2
  rcases hy.2 _ (φinv.toEquiv ⟨a, ha⟩).2 _ (φinv.toEquiv ⟨b, hb⟩).2 h3 with hya | hyb
  · left
    have : y = φ.toEquiv.symm ⟨a, ha⟩ := Subtype.ext hya
    have := congrArg (fun z ↦ (φ.toEquiv z : Fin n → ℝ)) this
    simpa using this
  · right
    have : y = φ.toEquiv.symm ⟨b, hb⟩ := Subtype.ext hyb
    have := congrArg (fun z ↦ (φ.toEquiv z : Fin n → ℝ)) this
    simpa using this

end ProjectivePolytopes

section MainTheorem

variable {n : ℕ}

/-- Every `𝔽𝕋`-automorphism of `finTropColumnSpan E` (for a Kleene projective matrix `E`) acts
by a coordinate permutation `π` and coordinatewise translation `d`. -/
theorem finTropAut_perm_translation [NeZero n] {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : IsKleeneProjectiveMatrix E) (φ : FinTropAut (finTropColumnSpan E)) :
    ∃ (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ),
      ∀ (y : finTropColumnSpan E) (j : Fin n),
        (φ.toEquiv y : Fin n → ℝ) (π j) = (y : Fin n → ℝ) j + d j := by
  have hP := isFinTropConvex_finTropColumnSpan E
  have hcol_ji : ∀ k : Fin n,
      ∃ (j : Fin n) (a : ℝ),
        (φ.toEquiv ⟨matCol E k, matCol_mem_finTropColumnSpan hE k⟩ : Fin n → ℝ) =
          finTropSmul a (matCol E j) := by
    intro k
    have hji : IsJoinIrreducibleIn (finTropColumnSpan E) (matCol E k) :=
      (isJoinIrreducibleIn_finTropColumnSpan_iff hE).mpr ⟨k, 0, by simp⟩
    exact (isJoinIrreducibleIn_finTropColumnSpan_iff hE).mp
      (φ.isJoinIrreducibleIn hP (y := ⟨matCol E k, matCol_mem_finTropColumnSpan hE k⟩) hji)
  choose p d hpd using hcol_ji
  have hφ_ray : ∀ (k : Fin n) (a : ℝ),
      (φ.toEquiv ⟨finTropSmul a (matCol E k),
          hP.2 a (matCol_mem_finTropColumnSpan hE k)⟩ : Fin n → ℝ) =
        finTropSmul (a + d k) (matCol E (p k)) := by
    intro k a
    rw [φ.map_smul' a ⟨matCol E k, matCol_mem_finTropColumnSpan hE k⟩
      (hP.2 a (matCol_mem_finTropColumnSpan hE k)), hpd k, ← finTropSmul_add]
  have hp_inj : Function.Injective p := by
    intro k₁ k₂ hp
    have h1 := hφ_ray k₁ (d k₂ - d k₁)
    have h2 : (φ.toEquiv ⟨finTropSmul (d k₂ - d k₁) (matCol E k₁),
        hP.2 (d k₂ - d k₁) (matCol_mem_finTropColumnSpan hE k₁)⟩ : Fin n → ℝ) =
        (φ.toEquiv ⟨matCol E k₂, matCol_mem_finTropColumnSpan hE k₂⟩ : Fin n → ℝ) := by
      rw [h1, hpd k₂, hp, sub_add_cancel]
    have h3 : finTropSmul (d k₂ - d k₁) (matCol E k₁) = finTropSmul 0 (matCol E k₂) := by
      have hsub := φ.toEquiv.injective (Subtype.ext h2)
      simpa using congrArg Subtype.val hsub
    exact (finTropSmul_matCol_injective hE h3).1
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  have hπ : ∀ k, π k = p k := fun _ ↦ rfl
  have hE_rel : ∀ k j : Fin n, E (π k) (π j) = E k j + d k - d j := by
    intro k j
    have hiff : ∀ a : ℝ, a ≤ E k j ↔ a + d k - d j ≤ E (π k) (π j) := by
      intro a
      calc a ≤ E k j
          ↔ finTropSmul a (matCol E k) ≤ matCol E j :=
            (finTropSmul_matCol_le_matCol_iff hE k j a).symm
        _ ↔ (φ.toEquiv ⟨finTropSmul a (matCol E k),
                hP.2 a (matCol_mem_finTropColumnSpan hE k)⟩ : Fin n → ℝ) ≤
              (φ.toEquiv ⟨matCol E j, matCol_mem_finTropColumnSpan hE j⟩ : Fin n → ℝ) :=
            φ.le_iff_le hP
              ⟨finTropSmul a (matCol E k), hP.2 a (matCol_mem_finTropColumnSpan hE k)⟩
              ⟨matCol E j, matCol_mem_finTropColumnSpan hE j⟩
        _ ↔ finTropSmul (a + d k) (matCol E (π k)) ≤ finTropSmul (d j) (matCol E (π j)) := by
            rw [hφ_ray k a, hpd j, hπ k, hπ j]
        _ ↔ finTropSmul (a + d k - d j) (matCol E (π k)) ≤ matCol E (π j) := by
            have hadd : a + d k = d j + (a + d k - d j) := by ring
            conv_lhs => rw [hadd, finTropSmul_add]
            exact finTropSmul_le_finTropSmul_iff (d j)
        _ ↔ a + d k - d j ≤ E (π k) (π j) :=
            finTropSmul_matCol_le_matCol_iff hE (π k) (π j) _
    have h1 := (hiff (E k j)).mp le_rfl
    have h2 := (hiff (E (π k) (π j) - d k + d j)).mpr (by linarith)
    linarith
  refine ⟨π, d, fun y j ↦ ?_⟩
  let f : Fin n → finTropColumnSpan E := fun k ↦
    ⟨finTropSmul ((y : Fin n → ℝ) k) (matCol E k),
      hP.2 ((y : Fin n → ℝ) k) (matCol_mem_finTropColumnSpan hE k)⟩
  have hy_eq : y = ⟨Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (f k : Fin n → ℝ)),
      hP.sup'_mem Finset.univ_nonempty (fun k _ ↦ (f k).2)⟩ :=
    Subtype.ext (eq_sup'_matCols_of_mem hE y.2)
  have hφy : (φ.toEquiv y : Fin n → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (φ.toEquiv (f k) : Fin n → ℝ)) := by
    conv_lhs => rw [hy_eq]
    exact φ.map_finset_sup' hP Finset.univ_nonempty f
  rw [hφy, Finset.sup'_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun k _ ↦ ?_)
    have hfk : (φ.toEquiv (f k) : Fin n → ℝ) =
        finTropSmul ((y : Fin n → ℝ) k + d k) (matCol E (π k)) := hφ_ray k ((y : Fin n → ℝ) k)
    rw [hfk, finTropSmul_apply, matCol_apply, hE_rel j k]
    linarith [y.2 j k]
  · calc (y : Fin n → ℝ) j + d j
        = ((y : Fin n → ℝ) j + d j) + E (π j) (π j) := by rw [hE.1 (π j), add_zero]
      _ = (φ.toEquiv (f j) : Fin n → ℝ) (π j) := by
          rw [hφ_ray j ((y : Fin n → ℝ) j), finTropSmul_apply, matCol_apply, hπ j]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (φ.toEquiv (f k) : Fin n → ℝ) (π j)) :=
          Finset.le_sup' (fun k ↦ (φ.toEquiv (f k) : Fin n → ℝ) (π j)) (Finset.mem_univ j)

/-- The `𝔽𝕋`-automorphism of all of `𝔽𝕋^n` induced by a coordinate permutation `π` and
translation vector `d`, mapping `x ↦ (fun i ↦ x (π.symm i) + d (π.symm i))`. -/
def finTropAutOfPermTranslation (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    FinTropAut (Set.univ : Set (Fin n → ℝ)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨fun i ↦ (x : Fin n → ℝ) (π.symm i) + d (π.symm i), Set.mem_univ _⟩
      invFun := fun z ↦ ⟨fun j ↦ (z : Fin n → ℝ) (π j) - d j, Set.mem_univ _⟩
      left_inv := fun x ↦ by
        ext j
        simp
      right_inv := fun z ↦ by
        ext i
        simp }
  map_sup' x y _ := by
    ext i
    simp [max_add]
  map_smul' a x _ := by
    ext i
    simp [add_assoc]

@[simp]
theorem finTropAutOfPermTranslation_apply (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ)
    (x : (Set.univ : Set (Fin n → ℝ))) (i : Fin n) :
    ((finTropAutOfPermTranslation π d).toEquiv x : Fin n → ℝ) i =
      (x : Fin n → ℝ) (π.symm i) + d (π.symm i) := by rfl

/-- The classical affine linear map `(Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)` induced by a coordinate
permutation `π` and translation vector `d`. -/
def affineMapOfPermTranslation (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ x (π.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (fun i ↦ d (π.symm i))

@[simp]
theorem affineMapOfPermTranslation_apply (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    affineMapOfPermTranslation π d x i = x (π.symm i) + d (π.symm i) := by
  rfl

/-- Theorem 5.4 of Izhakian–Johnson–Kambites (2018) (`thm:finite_trop`): every `𝔽𝕋`-automorphism
`φ` of a projective `n`-polytope `P` in `𝔽𝕋^n` (`n ≥ 1`):
1. acts via a coordinate permutation `π` and translation `d`, `φ y (π j) = y j + d j`;
2. extends to an `𝔽𝕋`-automorphism `Φ` of all of `𝔽𝕋^n`; and
3. agrees with a classical affine linear map `A : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)`. -/
theorem thm_finite_trop [NeZero n] {P : Set (Fin n → ℝ)} (hP : IsProjectiveNPolytope P)
    (φ : FinTropAut P) :
    ∃ (π : Equiv.Perm (Fin n)) (d : Fin n → ℝ)
      (Φ : FinTropAut (Set.univ : Set (Fin n → ℝ)))
      (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
      (∀ (y : P) (j : Fin n), (φ.toEquiv y : Fin n → ℝ) (π j) = (y : Fin n → ℝ) j + d j) ∧
      (∀ (y : P), (Φ.toEquiv ⟨y, Set.mem_univ _⟩ : Fin n → ℝ) = (φ.toEquiv y : Fin n → ℝ)) ∧
      (∀ (x : Fin n → ℝ), (Φ.toEquiv ⟨x, Set.mem_univ _⟩ : Fin n → ℝ) = A x) := by
  rcases hP with ⟨E, hE, rfl⟩
  obtain ⟨π, d, hπd⟩ := finTropAut_perm_translation hE φ
  refine ⟨π, d, finTropAutOfPermTranslation π d, affineMapOfPermTranslation π d,
    hπd, ?_, ?_⟩
  · intro y
    ext i
    have hi := hπd y (π.symm i)
    simp only [Equiv.apply_symm_apply] at hi
    simpa [finTropAutOfPermTranslation_apply] using hi.symm
  · intro x
    ext i
    rfl

end MainTheorem

section NonVacuity

/-- Explicit `3 × 3` Kleene projective matrix with `0` on the diagonal and `-1` off-diagonal. -/
def sampleProjectiveMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = j then 0 else -1

theorem sampleProjectiveMatrix3_def :
    sampleProjectiveMatrix3 = fun (i j : Fin 3) ↦ if i = j then (0 : ℝ) else -1 := by rfl

@[simp]
theorem sampleProjectiveMatrix3_apply (i j : Fin 3) :
    sampleProjectiveMatrix3 i j = if i = j then 0 else -1 := by rfl

/-- `sampleProjectiveMatrix3` is a Kleene projective matrix. -/
theorem sampleProjectiveMatrix3_isKleeneProjective :
    IsKleeneProjectiveMatrix sampleProjectiveMatrix3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j k
    simp only [sampleProjectiveMatrix3_apply]
    split_ifs with h1 h2 h3
    all_goals try (subst_vars; contradiction)
    all_goals norm_num
  · intro i j hij
    simp [sampleProjectiveMatrix3_apply, hij, hij.symm]

/-- Explicit projective `3`-polytope in `𝔽𝕋³`. -/
def sampleProjectivePolytope3 : Set (Fin 3 → ℝ) :=
  finTropColumnSpan sampleProjectiveMatrix3

theorem sampleProjectivePolytope3_def :
    sampleProjectivePolytope3 = finTropColumnSpan sampleProjectiveMatrix3 := by rfl

/-- `sampleProjectivePolytope3` is a projective `3`-polytope. -/
theorem sampleProjectivePolytope3_isProjectiveNPolytope :
    IsProjectiveNPolytope sampleProjectivePolytope3 :=
  ⟨sampleProjectiveMatrix3, sampleProjectiveMatrix3_isKleeneProjective, rfl⟩

/-- Nontrivial cyclic-shift automorphism of `sampleProjectivePolytope3`. -/
def sampleCyclicAut3 : FinTropAut sampleProjectivePolytope3 where
  toEquiv :=
    { toFun := fun x ↦ ⟨fun i ↦ (x : Fin 3 → ℝ) (i - 1), by
        intro i j
        have h := x.2 (i - 1) (j - 1)
        simp only [sampleProjectiveMatrix3_apply] at h ⊢
        have hiff : i = j ↔ i - 1 = j - 1 :=
          ⟨fun hij ↦ by rw [hij], fun hij ↦ sub_left_inj.mp hij⟩
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          simpa only [hiff.mp hij, ↓reduceIte] using h
        · simp only [hij, ↓reduceIte]
          simpa only [mt hiff.mpr hij, ↓reduceIte] using h⟩
      invFun := fun x ↦ ⟨fun i ↦ (x : Fin 3 → ℝ) (i + 1), by
        intro i j
        have h := x.2 (i + 1) (j + 1)
        simp only [sampleProjectiveMatrix3_apply] at h ⊢
        have hiff : i = j ↔ i + 1 = j + 1 :=
          ⟨fun hij ↦ by rw [hij], fun hij ↦ add_right_cancel hij⟩
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          simpa only [hiff.mp hij, ↓reduceIte] using h
        · simp only [hij, ↓reduceIte]
          simpa only [mt hiff.mpr hij, ↓reduceIte] using h⟩
      left_inv := fun x ↦ by
        ext i
        simp
      right_inv := fun x ↦ by
        ext i
        simp }
  map_sup' _ _ _ := by
    ext i
    rfl
  map_smul' _ _ _ := by
    ext i
    rfl

/-- `sampleCyclicAut3` is a nontrivial automorphism of `sampleProjectivePolytope3`. -/
theorem sampleCyclicAut3_nontrivial :
    ∃ y : sampleProjectivePolytope3,
      (sampleCyclicAut3.toEquiv y : Fin 3 → ℝ) ≠ (y : Fin 3 → ℝ) := by
  let c0 : sampleProjectivePolytope3 :=
    ⟨matCol sampleProjectiveMatrix3 0,
      matCol_mem_finTropColumnSpan sampleProjectiveMatrix3_isKleeneProjective 0⟩
  refine ⟨c0, ?_⟩
  intro heq
  have h0 := congrFun heq 0
  have hval : sampleProjectiveMatrix3 (0 - 1 : Fin 3) 0 = sampleProjectiveMatrix3 0 0 := h0
  simp only [sampleProjectiveMatrix3_apply] at hval
  norm_num at hval

/-- Non-vacuity witness for `thm_finite_trop` in `𝔽𝕋³`. -/
theorem nonvacuity_thm_finite_trop :
    IsProjectiveNPolytope sampleProjectivePolytope3 ∧
      (∃ y : sampleProjectivePolytope3,
        (sampleCyclicAut3.toEquiv y : Fin 3 → ℝ) ≠ (y : Fin 3 → ℝ)) ∧
      ∃ (π : Equiv.Perm (Fin 3)) (d : Fin 3 → ℝ)
        (Φ : FinTropAut (Set.univ : Set (Fin 3 → ℝ)))
        (A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)),
        (∀ (y : sampleProjectivePolytope3) (j : Fin 3),
          (sampleCyclicAut3.toEquiv y : Fin 3 → ℝ) (π j) = (y : Fin 3 → ℝ) j + d j) ∧
        (∀ (y : sampleProjectivePolytope3),
          (Φ.toEquiv ⟨y, Set.mem_univ _⟩ : Fin 3 → ℝ) =
            (sampleCyclicAut3.toEquiv y : Fin 3 → ℝ)) ∧
        (∀ (x : Fin 3 → ℝ), (Φ.toEquiv ⟨x, Set.mem_univ _⟩ : Fin 3 → ℝ) = A x) :=
  ⟨sampleProjectivePolytope3_isProjectiveNPolytope, sampleCyclicAut3_nontrivial,
    thm_finite_trop sampleProjectivePolytope3_isProjectiveNPolytope sampleCyclicAut3⟩

end NonVacuity

end Papers.arxiv_2108_01918
