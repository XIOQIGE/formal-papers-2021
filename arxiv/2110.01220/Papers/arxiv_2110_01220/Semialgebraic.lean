module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Set-Valued Upper Limits, Level Boundedness, Semialgebraic Calculus, and the KL Property

This module formalizes the variational-analytic and real-semialgebraic preliminaries of
`arXiv:2110.01220v1` (Section 2):

1. **Sequential Painlevé–Kuratowski upper limits and level boundedness**:
   `seqUpperLimit` (`limsup_{x → x*} Θ(x)`), `lowerLevelSet` (`l_α`),
   and `IsLevelBounded`, together with inclusion and comparison monotonicity lemmas.
2. **Semialgebraic sets and functions on Euclidean spaces and `WithLp 2` products**:
   `IsSemialgebraicSet`, `IsSemialgebraicVecMap`,
   `IsSemialgebraicFun`, the joint isometric coordinate equivalence
   `jointEquiv`, `IsSemialgebraicJointFun`, and extended-real
   semialgebraic functions `IsSemialgebraicExtFun`, together with the equivalence
   between `IsSemialgebraicSet` and finite unions of basic polynomial equality/strict-inequality
   loci.
3. **Closure properties of semialgebraic functions**:
   finite linear combinations and algebraic/lattice operations (`sum_smul`, `add`, `sub`, `smul`,
   `mul`, `pow`, `max`, `min`, `posPart`, squared Euclidean norm), composition, set-valued inverse
   graphs/fibers and one-dimensional extended-real generalized inverses, and unconditional
   extended-real as well as guarded real-valued parametric suprema and infima over semialgebraic
   sets via cylindrical algebraic decomposition (`TauCeti.HasSemialgebraicProjections ℝ`).
4. **Nonsmooth and `C¹` gradient Kurdyka–Łojasiewicz properties**:
   bridges to `VariationalAnalysis.IsSubdiffKLFun` and smooth `C¹` gradient Łojasiewicz
   inequalities on `EuclideanSpace ℝ (Fin n)` and `WithLp 2` products, paired with a formalization
   note on the printed subgradient argument in Definition 2.2.

## Main declarations

- `seqUpperLimit`, `lowerLevelSet`, `IsLevelBounded`,
  `IsLevelBounded.of_le`.
- `IsSemialgebraicSet`,
  `isSemialgebraicSet_iff_exists_iUnion_eval_eq_zero_and_lt_zero`,
  `IsSemialgebraicVecMap`, `IsSemialgebraicFun`,
  `jointEquiv`, `IsSemialgebraicJointFun`,
  `IsSemialgebraicExtFun`.
- `IsSemialgebraicVecMap.sum_smul`, `IsSemialgebraicFun.sum_smul`,
  `isSemialgebraicFun_max`, `isSemialgebraicFun_min`,
  `isSemialgebraicFun_posPart`, `isSemialgebraicFun_sq_norm`,
  `IsSemialgebraicVecMap.comp`, `IsSemialgebraicFun.comp_vecMap`,
  `IsSemialgebraicVecMap.isSemialgebraicSet_invGraph`,
  `IsSemialgebraicVecMap.isSemialgebraicSet_fiber`,
  `IsSemialgebraicFun.isSemialgebraicExtFun_genInv`,
  `isSemialgebraicExtFun_biSup`, `isSemialgebraicExtFun_biInf`,
  `isSemialgebraicFun_sSup_image`, `isSemialgebraicFun_sInf_image`.
- `isSubdiffKLFun_of_isSemialgebraicFun`,
  `exists_gradient_lojasiewicz_of_isSemialgebraicFun`,
  `exists_gradient_lojasiewicz_of_isSemialgebraicJointFun`,
  `PrintedKLAt`, `not_printedKLAt_sq_firstCoord`.

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 2 (Preliminaries, lines 170–198):
- Lines 170–172 (set-valued upper limit): `seqUpperLimit`, `seqUpperLimit_def`,
  `mem_seqUpperLimit_iff`, `self_subset_seqUpperLimit`, `seqUpperLimit_mono`.
- Lines 173–175 (lower level sets and level boundedness): `lowerLevelSet`, `lowerLevelSet_def`,
  `mem_lowerLevelSet_iff`, `lowerLevelSet_mono`, `IsLevelBounded`, `isLevelBounded_def`,
  `isLevelBounded_iff`, `IsLevelBounded.of_le`.
- Lines 175–178 (semialgebraic sets, graphs, and polynomial functions): `IsSemialgebraicSet`,
  `isSemialgebraicSet_basic`, `isSemialgebraicSet_iff_exists_iUnion_eval_eq_zero_and_lt_zero`,
  `IsSemialgebraicVecMap`, `isSemialgebraicVecMap_iff_forall_coord`, `IsSemialgebraicFun`,
  `isSemialgebraicFun_mvPolynomial`, `IsSemialgebraicFun.isSemialgebraicEReal`, `jointEquiv`,
  `IsSemialgebraicJointFun`, `IsSemialgebraicExtFun`.
- Lines 179–188, Lemma 2.1 (``):
  - Bullet 1 (finite linear combinations): `IsSemialgebraicVecMap.sum_smul`,
    `IsSemialgebraicFun.sum_smul`, algebraic and lattice closure lemmas.
  - Bullet 2 (composition): `IsSemialgebraicVecMap.comp`, `IsSemialgebraicFun.comp_vecMap`.
  - Bullet 3 (generalized inverse): `IsSemialgebraicVecMap.isSemialgebraicSet_invGraph`,
    `IsSemialgebraicVecMap.isSemialgebraicSet_preimage`,
    `IsSemialgebraicVecMap.isSemialgebraicSet_fiber`,
    `IsSemialgebraicFun.isSemialgebraicExtFun_genInv`.
  - Bullet 4 (parametric `sup` and `inf` over `C`): `isSemialgebraicExtFun_biSup`,
    `isSemialgebraicExtFun_biInf`, `isSemialgebraicFun_sSup_image`,
    `isSemialgebraicFun_sInf_image`.
- Lines 190–198, Definition 2.2 (``, Eq. (4)):
  `isSubdiffKLFun_of_isSemialgebraicFun`, `isSubdiffKLFun_of_isSemialgebraicExtFun`,
  `isSubdiffKLFun_of_isSemialgebraicJointFun`,
  `exists_gradient_lojasiewicz_of_isSemialgebraicFun`,
  `exists_gradient_lojasiewicz_of_isSemialgebraicJointFun`, `PrintedKLAt`,
  `not_printedKLAt_sq_firstCoord`.

## Formalization Notes

In `arXiv:2110.01220v1`, Definition 2.2, Eq. (4) (``, line 195), the Kurdyka–Łojasiewicz
bound is printed with `v ∈ ∂f(x*)` rather than `v ∈ ∂f(x)` (cf. Attouch–Bolte 2009 and the
moving-iterate gradient bound applied in Section 5, Eq. (27), ``, line 731). At any
limiting-critical point `x*` (`0 ∈ ∂f(x*)`), specializing a universal quantifier over
`v ∈ ∂f(x*)` to `v = 0` forces `C |f(x) - f(x*)|^θ ≤ 0`, so `f(x) = f(x*)` for all `‖x - x*‖ ≤ ε`.
Theorem `not_printedKLAt_sq_firstCoord` records that the smooth semialgebraic
polynomial `f(x₁, x₂) = x₁²` on `ℝ²` has `0 ∈ ∂f(0)` yet fails `PrintedKLAt` at `0`,
while `isSubdiffKLFun_of_isSemialgebraicFun`,
`exists_gradient_lojasiewicz_of_isSemialgebraicFun`, and
`exists_gradient_lojasiewicz_of_isSemialgebraicJointFun` establish the standard
nonsmooth and `C¹` gradient Kurdyka–Łojasiewicz inequalities with subgradients evaluated at `x`.
-/

@[expose] public section

open Filter Set MvPolynomial
open scoped Topology

namespace Papers.arxiv_2110_01220

/-! ### Sequential Painlevé–Kuratowski Upper Limit and Level Boundedness -/

section UpperLimitAndLevelBounded

/-- The sequential Painlevé–Kuratowski upper limit `limsup_{x → x*} Θ(x)` of a set-valued map
`Θ : X → Set Y` at `xStar : X`, consisting of all limits `z` of sequences `zSeq k ∈ Θ (xSeq k)`
along sequences `xSeq k → xStar`. -/
def seqUpperLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Θ : X → Set Y) (xStar : X) : Set Y :=
  {z | ∃ (xSeq : ℕ → X) (zSeq : ℕ → Y),
    Tendsto xSeq atTop (𝓝 xStar) ∧ Tendsto zSeq atTop (𝓝 z) ∧ ∀ k, zSeq k ∈ Θ (xSeq k)}

/-- Definitional unfolding of `seqUpperLimit`. -/
theorem seqUpperLimit_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Θ : X → Set Y) (xStar : X) :
    seqUpperLimit Θ xStar =
      {z | ∃ (xSeq : ℕ → X) (zSeq : ℕ → Y),
        Tendsto xSeq atTop (𝓝 xStar) ∧ Tendsto zSeq atTop (𝓝 z) ∧
          ∀ k, zSeq k ∈ Θ (xSeq k)} := rfl

/-- Membership characterization for `seqUpperLimit`. -/
@[simp, grind =]
theorem mem_seqUpperLimit_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Θ : X → Set Y} {xStar : X} {z : Y} :
    z ∈ seqUpperLimit Θ xStar ↔
      ∃ (xSeq : ℕ → X) (zSeq : ℕ → Y),
        Tendsto xSeq atTop (𝓝 xStar) ∧ Tendsto zSeq atTop (𝓝 z) ∧
          ∀ k, zSeq k ∈ Θ (xSeq k) := Iff.rfl

/-- At every base point `xStar`, `Θ xStar` is contained in `seqUpperLimit Θ xStar`. -/
theorem self_subset_seqUpperLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Θ : X → Set Y) (xStar : X) : Θ xStar ⊆ seqUpperLimit Θ xStar :=
  fun z hz ↦ ⟨fun _ ↦ xStar, fun _ ↦ z, tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ hz⟩

/-- Pointwise set-inclusion monotonicity of `seqUpperLimit`. -/
theorem seqUpperLimit_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Θ₁ Θ₂ : X → Set Y} (h : ∀ x, Θ₁ x ⊆ Θ₂ x) (xStar : X) :
    seqUpperLimit Θ₁ xStar ⊆ seqUpperLimit Θ₂ xStar :=
  fun _ ⟨xSeq, zSeq, hx, hz, hmem⟩ ↦ ⟨xSeq, zSeq, hx, hz, fun k ↦ h (xSeq k) (hmem k)⟩

/-- The lower `α`-level set `{x : X | l x ≤ α}` of a real-valued function `l : X → ℝ`. -/
def lowerLevelSet {X : Type*} (l : X → ℝ) (α : ℝ) : Set X := {x | l x ≤ α}

/-- Definitional unfolding of `lowerLevelSet`. -/
theorem lowerLevelSet_def {X : Type*} (l : X → ℝ) (α : ℝ) :
    lowerLevelSet l α = {x | l x ≤ α} := rfl

/-- Membership characterization for `lowerLevelSet`. -/
@[simp, grind =]
theorem mem_lowerLevelSet_iff {X : Type*} {l : X → ℝ} {α : ℝ} {x : X} :
    x ∈ lowerLevelSet l α ↔ l x ≤ α := Iff.rfl

/-- Level monotonicity of `lowerLevelSet` in the threshold `α`. -/
theorem lowerLevelSet_mono {X : Type*} (l : X → ℝ) {α β : ℝ} (h : α ≤ β) :
    lowerLevelSet l α ⊆ lowerLevelSet l β :=
  fun _ hx ↦ hx.trans h

/-- A real-valued function `l : X → ℝ` is level bounded if every lower level set
`lowerLevelSet l α` (`α : ℝ`) is bounded in `X`. -/
def IsLevelBounded {X : Type*} [Bornology X] (l : X → ℝ) : Prop :=
  ∀ α : ℝ, Bornology.IsBounded (lowerLevelSet l α)

/-- Definitional unfolding of `IsLevelBounded`. -/
theorem isLevelBounded_def {X : Type*} [Bornology X] (l : X → ℝ) :
    IsLevelBounded l = (∀ α : ℝ, Bornology.IsBounded (lowerLevelSet l α)) := rfl

/-- Simplification equivalence for `IsLevelBounded`. -/
@[simp, grind =]
theorem isLevelBounded_iff {X : Type*} [Bornology X] {l : X → ℝ} :
    IsLevelBounded l ↔ ∀ α : ℝ, Bornology.IsBounded (lowerLevelSet l α) := Iff.rfl

/-- Comparison principle for level boundedness: any function bounded below pointwise by a
level-bounded function is itself level bounded. -/
theorem IsLevelBounded.of_le {X : Type*} [Bornology X] {l₁ l₂ : X → ℝ}
    (hl₁ : IsLevelBounded l₁) (hle : ∀ x, l₁ x ≤ l₂ x) : IsLevelBounded l₂ :=
  fun α ↦ (hl₁ α).subset fun x hx ↦ (hle x).trans hx

end UpperLimitAndLevelBounded

/-! ### Semialgebraic Sets and Functions on Euclidean Spaces and `WithLp 2` Products -/

section SemialgebraicDefs

/-- A subset `C` of `EuclideanSpace ℝ (Fin n)` is semialgebraic if its coordinate preimage in
`Fin n → ℝ` is semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicSet {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  TauCeti.IsSemialgebraic {x : Fin n → ℝ | WithLp.toLp 2 x ∈ C}

/-- Definitional unfolding of `IsSemialgebraicSet`. -/
theorem isSemialgebraicSet_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsSemialgebraicSet C = TauCeti.IsSemialgebraic {x : Fin n → ℝ | WithLp.toLp 2 x ∈ C} := rfl

@[simp, grind =]
theorem isSemialgebraicSet_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsSemialgebraicSet C ↔ TauCeti.IsSemialgebraic {x : Fin n → ℝ | WithLp.toLp 2 x ∈ C} :=
  Iff.rfl

/-- The empty subset of `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicSet_empty {n : ℕ} :
    IsSemialgebraicSet (∅ : Set (EuclideanSpace ℝ (Fin n))) := TauCeti.isSemialgebraic_empty

/-- The whole space `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicSet_univ {n : ℕ} :
    IsSemialgebraicSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := TauCeti.isSemialgebraic_univ

/-- The complement of a semialgebraic subset of `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem IsSemialgebraicSet.compl {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSemialgebraicSet C) : IsSemialgebraicSet Cᶜ := TauCeti.IsSemialgebraic.compl hC

/-- Binary union closure of `IsSemialgebraicSet`. -/
theorem IsSemialgebraicSet.union {n : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsSemialgebraicSet C₁) (h₂ : IsSemialgebraicSet C₂) : IsSemialgebraicSet (C₁ ∪ C₂) :=
  TauCeti.IsSemialgebraic.union h₁ h₂

/-- Binary intersection closure of `IsSemialgebraicSet`. -/
theorem IsSemialgebraicSet.inter {n : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsSemialgebraicSet C₁) (h₂ : IsSemialgebraicSet C₂) : IsSemialgebraicSet (C₁ ∩ C₂) :=
  TauCeti.IsSemialgebraic.inter h₁ h₂

/-- Set-difference closure of `IsSemialgebraicSet`. -/
theorem IsSemialgebraicSet.sdiff {n : ℕ} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsSemialgebraicSet C₁) (h₂ : IsSemialgebraicSet C₂) : IsSemialgebraicSet (C₁ \ C₂) :=
  TauCeti.IsSemialgebraic.sdiff h₁ h₂

/-- Finite indexed union closure of `IsSemialgebraicSet`. -/
theorem IsSemialgebraicSet.iUnion {n : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, IsSemialgebraicSet (C i)) :
    IsSemialgebraicSet (⋃ i, C i) := by
  rw [isSemialgebraicSet_iff]
  convert TauCeti.IsSemialgebraic.iUnion fun i ↦ isSemialgebraicSet_iff.1 (hC i) using 1
  ext x; simp

/-- Finite indexed intersection closure of `IsSemialgebraicSet`. -/
theorem IsSemialgebraicSet.iInter {n : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, IsSemialgebraicSet (C i)) :
    IsSemialgebraicSet (⋂ i, C i) := by
  rw [isSemialgebraicSet_iff]
  convert TauCeti.IsSemialgebraic.iInter fun i ↦ isSemialgebraicSet_iff.1 (hC i) using 1
  ext x; simp

/-- Every basic semialgebraic locus cut out by finitely many polynomial equalities `u i = 0` and
strict polynomial inequalities `v i < 0` on `EuclideanSpace ℝ (Fin n)` is `IsSemialgebraicSet`. -/
theorem isSemialgebraicSet_basic {n : ℕ} {ι : Type*} [Finite ι]
    (u v : ι → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicSet
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : ι, MvPolynomial.eval x.ofLp (u i) = 0 ∧ MvPolynomial.eval x.ofLp (v i) < 0} := by
  rw [isSemialgebraicSet_iff]
  convert TauCeti.IsSemialgebraic.iInter fun i ↦
    (TauCeti.isSemialgebraic_eval_eq_zero (u i)).inter
      (TauCeti.isSemialgebraic_eval_neg (v i)) using 1
  ext x; simp

private noncomputable def signEqPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    SignType → MvPolynomial (Fin n) ℝ
  | .zero => q
  | .neg => 0
  | .pos => 0

private noncomputable def signLtPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    SignType → MvPolynomial (Fin n) ℝ
  | .zero => -1
  | .neg => q
  | .pos => -q

private lemma sign_eval_eq_iff_eval_signPolys {n : ℕ} (x : Fin n → ℝ)
    (q : MvPolynomial (Fin n) ℝ) (s : SignType) :
    SignType.sign (MvPolynomial.eval x q) = s ↔
      MvPolynomial.eval x (signEqPoly q s) = 0 ∧ MvPolynomial.eval x (signLtPoly q s) < 0 := by
  cases s with
  | zero => simp [signEqPoly, signLtPoly, sign_eq_zero_iff]
  | neg => simp [signEqPoly, signLtPoly, sign_eq_neg_one_iff]
  | pos => simp [signEqPoly, signLtPoly, sign_eq_one_iff]

/-- Equivalence of `IsSemialgebraicSet` with finite unions of basic polynomial loci
`{x | ∀ i, eval x.ofLp (u j i) = 0 ∧ eval x.ofLp (v j i) < 0}`. -/
theorem isSemialgebraicSet_iff_exists_iUnion_eval_eq_zero_and_lt_zero {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsSemialgebraicSet C ↔
      ∃ (k : ℕ) (p : Fin k → ℕ)
        (u v : ∀ j : Fin k, Fin (p j) → MvPolynomial (Fin n) ℝ),
        C = ⋃ j : Fin k,
          {x : EuclideanSpace ℝ (Fin n) |
            ∀ i : Fin (p j),
              MvPolynomial.eval x.ofLp (u j i) = 0 ∧
              MvPolynomial.eval x.ofLp (v j i) < 0} := by
  constructor
  · intro hC
    classical
    obtain ⟨m, q, Φ, hEq⟩ := (isSemialgebraicSet_iff.1 hC).exists_eq_setOf_sign_eval
    let S := {ε : Fin m → SignType // Φ ε}
    let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    refine ⟨Fintype.card S, fun _ ↦ m, fun j i ↦ signEqPoly (q i) ((e j).1 i),
      fun j i ↦ signLtPoly (q i) ((e j).1 i), ?_⟩
    ext x
    have hx : x ∈ C ↔ Φ fun i ↦ SignType.sign (MvPolynomial.eval x.ofLp (q i)) := by
      simpa only [mem_ofPred_eq, WithLp.toLp_ofLp] using Set.ext_iff.1 hEq x.ofLp
    rw [hx, mem_iUnion]
    refine ⟨fun hΦ ↦ ⟨e.symm ⟨_, hΦ⟩, fun i ↦ ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · simpa only [mem_ofPred_eq, Equiv.apply_symm_apply] using
        (sign_eval_eq_iff_eval_signPolys x.ofLp (q i) _).1 rfl
    · have hfun : (fun i ↦ SignType.sign (MvPolynomial.eval x.ofLp (q i))) = (e j).1 :=
        funext fun i ↦ (sign_eval_eq_iff_eval_signPolys x.ofLp (q i) ((e j).1 i)).2 (hj i)
      exact hfun ▸ (e j).2
  · rintro ⟨k, p, u, v, rfl⟩
    exact IsSemialgebraicSet.iUnion fun j ↦ isSemialgebraicSet_basic (u j) (v j)

/-- A vector-valued map `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is semialgebraic
if its coordinate representation `(Fin n → ℝ) → (Fin m → ℝ)` is a `TauCeti.IsSemialgebraicMap`. -/
def IsSemialgebraicVecMap {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  TauCeti.IsSemialgebraicMap (fun x : Fin n → ℝ ↦ (F (WithLp.toLp 2 x)).ofLp)

/-- Definitional unfolding of `IsSemialgebraicVecMap`. -/
theorem isSemialgebraicVecMap_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsSemialgebraicVecMap F =
      TauCeti.IsSemialgebraicMap (fun x : Fin n → ℝ ↦ (F (WithLp.toLp 2 x)).ofLp) := rfl

@[simp, grind =]
theorem isSemialgebraicVecMap_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsSemialgebraicVecMap F ↔
      TauCeti.IsSemialgebraicMap (fun x : Fin n → ℝ ↦ (F (WithLp.toLp 2 x)).ofLp) := Iff.rfl

/-- A real-valued function `f : EuclideanSpace ℝ (Fin n) → ℝ` is semialgebraic if its scalar
coordinate representation `(Fin n → ℝ) → (Unit → ℝ)` is a `TauCeti.IsSemialgebraicMap`. -/
def IsSemialgebraicFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  TauCeti.IsSemialgebraicMap (fun x : Fin n → ℝ ↦ fun (_ : Unit) ↦ f (WithLp.toLp 2 x))

/-- Definitional unfolding of `IsSemialgebraicFun`. -/
theorem isSemialgebraicFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSemialgebraicFun f =
      TauCeti.IsSemialgebraicMap
        (fun x : Fin n → ℝ ↦ fun (_ : Unit) ↦ f (WithLp.toLp 2 x)) := rfl

@[simp, grind =]
theorem isSemialgebraicFun_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSemialgebraicFun f ↔
      TauCeti.IsSemialgebraicMap
        (fun x : Fin n → ℝ ↦ fun (_ : Unit) ↦ f (WithLp.toLp 2 x)) := Iff.rfl

/-- A vector-valued map into `EuclideanSpace ℝ (Fin m)` is semialgebraic if and only if each of its
coordinate functions is `IsSemialgebraicFun`. -/
theorem isSemialgebraicVecMap_iff_forall_coord {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsSemialgebraicVecMap F ↔ ∀ i : Fin m, IsSemialgebraicFun (fun x ↦ F x i) := by
  simp only [isSemialgebraicVecMap_iff, isSemialgebraicFun_iff, ← TauCeti.isSemialgebraicOn_univ]
  rw [TauCeti.isSemialgebraicOn_pi_iff]
  simp [TauCeti.isSemialgebraic_univ]

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicFun_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicFun (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp P) :=
  TauCeti.isSemialgebraicMap_eval fun _ : Unit ↦ P

/-- Every constant real function on `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicFun_const {n : ℕ} (c : ℝ) :
    IsSemialgebraicFun (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  TauCeti.isSemialgebraicMap_const fun _ : Unit ↦ c

/-- Every coordinate projection `x ↦ x i` on `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicFun_coord {n : ℕ} (i : Fin n) :
    IsSemialgebraicFun (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by
  simpa using isSemialgebraicFun_mvPolynomial (MvPolynomial.X i)

/-- Every linear functional `EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ` is semialgebraic. -/
theorem isSemialgebraicFun_linearMap {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    IsSemialgebraicFun L := by
  convert isSemialgebraicFun_mvPolynomial
    (∑ i : Fin n, MvPolynomial.C (L (EuclideanSpace.single i 1)) * MvPolynomial.X i) using 1
  ext x
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hx : x = ∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Every vector of multivariate polynomials defines a semialgebraic vector map. -/
theorem isSemialgebraicVecMap_mvPolynomial {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraicVecMap (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (P i)) :=
  TauCeti.isSemialgebraicMap_eval P

/-- Every constant vector map between Euclidean spaces is semialgebraic. -/
theorem isSemialgebraicVecMap_const {n m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    IsSemialgebraicVecMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  TauCeti.isSemialgebraicMap_const c.ofLp

/-- The identity map on `EuclideanSpace ℝ (Fin n)` is semialgebraic. -/
theorem isSemialgebraicVecMap_id {n : ℕ} :
    IsSemialgebraicVecMap (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  TauCeti.isSemialgebraicMap_id

/-- Every linear map between finite-dimensional Euclidean spaces is semialgebraic. -/
theorem isSemialgebraicVecMap_linearMap {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsSemialgebraicVecMap L :=
  isSemialgebraicVecMap_iff_forall_coord.2 fun i ↦
    isSemialgebraicFun_linearMap ((EuclideanSpace.projₗ i).comp L)

/-- Coercing an `IsSemialgebraicFun` to `EReal` along `WithLp.toLp 2` yields a
`VariationalAnalysis.IsSemialgebraicEReal` function on `Fin n → ℝ`. -/
theorem IsSemialgebraicFun.isSemialgebraicEReal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSemialgebraicFun f) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin n → ℝ ↦ (f (WithLp.toLp 2 x) : EReal)) :=
  VariationalAnalysis.isSemialgebraicEReal_coe (isSemialgebraicFun_iff.1 hf)

/-- Canonical linear isometric equivalence between the `L²` product
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))` and
`EuclideanSpace ℝ (Fin (n + k))` given by appending coordinates. -/
noncomputable def jointEquiv {n k : ℕ} :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + k)) where
  toFun z := WithLp.toLp 2 (Fin.append z.ofLp.1.ofLp z.ofLp.2.ofLp)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd k i)), WithLp.toLp 2 (fun j ↦ w (Fin.natAdd n j)))
  left_inv z := by
    rcases z with ⟨p₁, p₂⟩
    apply congrArg (WithLp.toLp 2)
    refine Prod.ext ?_ ?_ <;> ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := by
    ext m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp [Fin.append_left, Fin.append_right]
  map_add' z₁ z₂ := by
    ext m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp [Fin.append_left, Fin.append_right]
  map_smul' r z := by
    ext m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp [Fin.append_left, Fin.append_right]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_add, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
      simp [Fin.append_left, Fin.append_right]

/-- Definitional coordinate formula for `jointEquiv`. -/
theorem jointEquiv_def {n k : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))) :
    jointEquiv z = WithLp.toLp 2 (Fin.append z.ofLp.1.ofLp z.ofLp.2.ofLp) := rfl

@[simp, grind =]
theorem jointEquiv_apply_castAdd {n k : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))) (i : Fin n) :
    jointEquiv z (Fin.castAdd k i) = z.ofLp.1 i :=
  Fin.append_left z.ofLp.1.ofLp z.ofLp.2.ofLp i

@[simp, grind =]
theorem jointEquiv_apply_natAdd {n k : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))) (j : Fin k) :
    jointEquiv z (Fin.natAdd n j) = z.ofLp.2 j :=
  Fin.append_right z.ofLp.1.ofLp z.ofLp.2.ofLp j

/-- First-component formula for `jointEquiv.symm`. -/
@[grind =]
theorem jointEquiv_symm_fst {n k : ℕ} (w : EuclideanSpace ℝ (Fin (n + k))) :
    (jointEquiv.symm w).ofLp.1 = WithLp.toLp 2 (fun i ↦ w (Fin.castAdd k i)) := rfl

/-- Second-component formula for `jointEquiv.symm`. -/
@[grind =]
theorem jointEquiv_symm_snd {n k : ℕ} (w : EuclideanSpace ℝ (Fin (n + k))) :
    (jointEquiv.symm w).ofLp.2 = WithLp.toLp 2 (fun j ↦ w (Fin.natAdd n j)) := rfl

/-- Graph characterization of `IsSemialgebraicVecMap`: a vector map is semialgebraic if and only if
its graph in `EuclideanSpace ℝ (Fin (n + m))` (via `jointEquiv`) is `IsSemialgebraicSet`. -/
theorem isSemialgebraicVecMap_iff_isSemialgebraicSet_graph {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    IsSemialgebraicVecMap F ↔
      IsSemialgebraicSet
        {w : EuclideanSpace ℝ (Fin (n + m)) |
          F (jointEquiv.symm w).ofLp.1 = (jointEquiv.symm w).ofLp.2} := by
  rw [isSemialgebraicVecMap_iff, TauCeti.isSemialgebraicMap_def, isSemialgebraicSet_iff]
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  rw [← TauCeti.isSemialgebraic_preimage_comp_equiv e]
  have hset : ((fun x : Fin (n + m) → ℝ ↦ x ∘ e) ⁻¹'
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹'
        univ.graphOn fun x ↦ (F (WithLp.toLp 2 x)).ofLp)) =
      {w : Fin (n + m) → ℝ |
        WithLp.toLp 2 w ∈ {w | F (jointEquiv.symm w).ofLp.1 = (jointEquiv.symm w).ofLp.2}} := by
    ext w
    rw [mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    change ((w ∘ e) ∘ Sum.inl ∈ (univ : Set (Fin n → ℝ)) ∧
        (F (WithLp.toLp 2 ((w ∘ e) ∘ Sum.inl))).ofLp = (w ∘ e) ∘ Sum.inr) ↔
      F (jointEquiv.symm (WithLp.toLp 2 w)).ofLp.1 =
        (jointEquiv.symm (WithLp.toLp 2 w)).ofLp.2
    rw [jointEquiv_symm_fst, jointEquiv_symm_snd]
    have hinl : (w ∘ e) ∘ Sum.inl = fun i ↦ w (Fin.castAdd m i) := funext fun i ↦ by simp [e]
    have hinr : (w ∘ e) ∘ Sum.inr = fun j ↦ w (Fin.natAdd n j) := funext fun j ↦ by simp [e]
    rw [hinl, hinr]
    exact ⟨fun ⟨_, h⟩ ↦ WithLp.ofLp_injective 2 h, fun h ↦ ⟨mem_univ _, congrArg WithLp.ofLp h⟩⟩
  rw [hset]

/-- A real-valued function on `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))` is
semialgebraic if its pullback along `jointEquiv.symm` on `EuclideanSpace ℝ (Fin (n + k))` is
`IsSemialgebraicFun`. -/
def IsSemialgebraicJointFun {n k : ℕ}
    (f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ) : Prop :=
  IsSemialgebraicFun (fun w : EuclideanSpace ℝ (Fin (n + k)) ↦ f (jointEquiv.symm w))

/-- Definitional unfolding of `IsSemialgebraicJointFun`. -/
theorem isSemialgebraicJointFun_def {n k : ℕ}
    (f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ) :
    IsSemialgebraicJointFun f =
      IsSemialgebraicFun (fun w : EuclideanSpace ℝ (Fin (n + k)) ↦ f (jointEquiv.symm w)) := rfl

@[simp, grind =]
theorem isSemialgebraicJointFun_iff {n k : ℕ}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ} :
    IsSemialgebraicJointFun f ↔
      IsSemialgebraicFun (fun w : EuclideanSpace ℝ (Fin (n + k)) ↦ f (jointEquiv.symm w)) :=
  Iff.rfl

/-- An extended-real function `Φ : EuclideanSpace ℝ (Fin n) → EReal` is semialgebraic if its
finite-value graph in `Fin (n + 1) → ℝ`, its `+∞` locus in `Fin n → ℝ`, and its `-∞` locus in
`Fin n → ℝ` are all semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicExtFun {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  TauCeti.IsSemialgebraic
      {z : Fin (n + 1) → ℝ | Φ (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} ∧
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊤} ∧
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊥}

/-- Definitional unfolding of `IsSemialgebraicExtFun`. -/
theorem isSemialgebraicExtFun_def {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsSemialgebraicExtFun Φ =
      (TauCeti.IsSemialgebraic
          {z : Fin (n + 1) → ℝ | Φ (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} ∧
        TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊤} ∧
        TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊥}) := rfl

@[simp, grind =]
theorem isSemialgebraicExtFun_iff {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal} :
    IsSemialgebraicExtFun Φ ↔
      TauCeti.IsSemialgebraic
          {z : Fin (n + 1) → ℝ | Φ (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} ∧
        TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊤} ∧
        TauCeti.IsSemialgebraic {x : Fin n → ℝ | Φ (WithLp.toLp 2 x) = ⊥} := Iff.rfl

/-- Coercing a real-valued `IsSemialgebraicFun` to `EReal` yields an `IsSemialgebraicExtFun`. -/
theorem IsSemialgebraicFun.isSemialgebraicExtFun_coe {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicExtFun (fun x ↦ (f x : EReal)) := by
  refine ⟨(VariationalAnalysis.isSemialgebraicEReal_iff.1 hf.isSemialgebraicEReal).2, ?_, ?_⟩ <;>
    · convert TauCeti.isSemialgebraic_empty (σ := Fin n) (R := ℝ) using 1; ext x; simp

/-- A real-valued function coerced to `EReal` is `IsSemialgebraicExtFun` if and only if it is
`IsSemialgebraicFun`. -/
theorem isSemialgebraicExtFun_coe_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSemialgebraicExtFun (fun x ↦ (f x : EReal)) ↔ IsSemialgebraicFun f := by
  refine ⟨fun h ↦ ?_, IsSemialgebraicFun.isSemialgebraicExtFun_coe⟩
  rw [isSemialgebraicFun_iff, TauCeti.isSemialgebraicMap_def]
  let g : Fin (n + 1) → Fin n ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
  convert h.1.preimage_comp g using 1
  ext z
  have hinit : Fin.init (z ∘ g) = z ∘ Sum.inl := funext fun i ↦ by simp [Fin.init, g]
  have hlast : (z ∘ g) (Fin.last n) = z (Sum.inr ()) := by simp [g]
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_preimage]
  change (z ∘ Sum.inl ∈ (univ : Set (Fin n → ℝ)) ∧
      f (WithLp.toLp 2 (z ∘ Sum.inl)) = z (Sum.inr ())) ↔
    (f (WithLp.toLp 2 (Fin.init (z ∘ g))) : EReal) = ((z ∘ g) (Fin.last n) : EReal)
  rw [EReal.coe_eq_coe_iff, hinit, hlast]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- Pointwise negation preserves `IsSemialgebraicExtFun` (swapping `+∞` and `-∞` loci and
reflecting the finite-value graph). -/
theorem IsSemialgebraicExtFun.neg {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsSemialgebraicExtFun Φ) : IsSemialgebraicExtFun (fun x ↦ -Φ x) := by
  rcases isSemialgebraicExtFun_iff.1 hΦ with ⟨hfin, htop, hbot⟩
  refine ⟨?_, ?_, ?_⟩
  · let p : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
      Fin.lastCases (-MvPolynomial.X (Fin.last n)) (fun i ↦ MvPolynomial.X i.castSucc)
    convert hfin.preimage_eval p using 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage]
    have hinit : Fin.init (fun k ↦ MvPolynomial.eval z (p k)) = Fin.init z :=
      funext fun i ↦ by simp [Fin.init, p]
    have hlast : MvPolynomial.eval z (p (Fin.last n)) = -z (Fin.last n) := by simp [p]
    rw [hinit, hlast, EReal.coe_neg, neg_eq_iff_eq_neg]
  · convert hbot using 1
    ext x; simp only [mem_ofPred_eq]; generalize Φ (WithLp.toLp 2 x) = a; cases a <;> simp
  · convert htop using 1
    ext x; simp only [mem_ofPred_eq]; generalize Φ (WithLp.toLp 2 x) = a; cases a <;> simp

/-- Any `IsSemialgebraicExtFun` that never takes `-∞` induces a
`VariationalAnalysis.IsSemialgebraicEReal` function on `Fin n → ℝ`. -/
theorem IsSemialgebraicExtFun.isSemialgebraicEReal {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsSemialgebraicExtFun Φ) (hbot : ∀ x, Φ x ≠ ⊥) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x : Fin n → ℝ ↦ Φ (WithLp.toLp 2 x)) :=
  VariationalAnalysis.isSemialgebraicEReal_iff.2
    ⟨fun x ↦ hbot (WithLp.toLp 2 x), (isSemialgebraicExtFun_iff.1 hΦ).1⟩

end SemialgebraicDefs

/-! ### Closure Properties of Semialgebraic Functions -/

section SemialgebraicClosure

/-! #### Linear Combinations, Algebraic Operations, and Lattice Operations -/

section VecMapOps

variable {n m : ℕ} {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Pointwise addition of semialgebraic vector maps is semialgebraic. -/
theorem IsSemialgebraicVecMap.add (hF : IsSemialgebraicVecMap F) (hG : IsSemialgebraicVecMap G) :
    IsSemialgebraicVecMap (fun x ↦ F x + G x) := TauCeti.IsSemialgebraicMap.add hF hG

/-- Pointwise subtraction of semialgebraic vector maps is semialgebraic. -/
theorem IsSemialgebraicVecMap.sub (hF : IsSemialgebraicVecMap F) (hG : IsSemialgebraicVecMap G) :
    IsSemialgebraicVecMap (fun x ↦ F x - G x) := TauCeti.IsSemialgebraicMap.sub hF hG

/-- Pointwise negation of a semialgebraic vector map is semialgebraic. -/
theorem IsSemialgebraicVecMap.neg (hF : IsSemialgebraicVecMap F) :
    IsSemialgebraicVecMap (fun x ↦ -F x) := TauCeti.IsSemialgebraicMap.neg hF

/-- Scalar multiplication of a semialgebraic vector map by `c : ℝ` is semialgebraic. -/
theorem IsSemialgebraicVecMap.smul (c : ℝ) (hF : IsSemialgebraicVecMap F) :
    IsSemialgebraicVecMap (fun x ↦ c • F x) :=
  isSemialgebraicVecMap_iff.2 ((TauCeti.isSemialgebraicMap_const (fun _ : Fin m ↦ c)).mul hF)

end VecMapOps

/-- Any finite linear combination `x ↦ ∑ i, c i • F i x` of semialgebraic vector maps is
semialgebraic. -/
theorem IsSemialgebraicVecMap.sum_smul {n m : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ∀ i, IsSemialgebraicVecMap (F i)) :
    IsSemialgebraicVecMap (fun x ↦ ∑ i : ι, c i • F i x) := by
  have hfin : ∀ s : Finset ι, IsSemialgebraicVecMap (fun x ↦ ∑ i ∈ s, c i • F i x) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using ((hF a).smul (c a)).add ih
  exact hfin Finset.univ

section FunOps

variable {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Pointwise addition of semialgebraic real functions is semialgebraic. -/
theorem IsSemialgebraicFun.add (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun (fun x ↦ f x + g x) := TauCeti.IsSemialgebraicMap.add hf hg

/-- Pointwise subtraction of semialgebraic real functions is semialgebraic. -/
theorem IsSemialgebraicFun.sub (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun (fun x ↦ f x - g x) := TauCeti.IsSemialgebraicMap.sub hf hg

/-- Pointwise negation of a semialgebraic real function is semialgebraic. -/
theorem IsSemialgebraicFun.neg (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun (fun x ↦ -f x) := TauCeti.IsSemialgebraicMap.neg hf

/-- Pointwise multiplication of semialgebraic real functions is semialgebraic. -/
theorem IsSemialgebraicFun.mul (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun (fun x ↦ f x * g x) := TauCeti.IsSemialgebraicMap.mul hf hg

/-- Scalar multiplication of a semialgebraic real function by `c : ℝ` is semialgebraic. -/
theorem IsSemialgebraicFun.smul (c : ℝ) (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun (fun x ↦ c • f x) := (isSemialgebraicFun_const c).mul hf

/-- Natural-number powers `x ↦ f x ^ k` of a semialgebraic real function are semialgebraic. -/
theorem IsSemialgebraicFun.pow (hf : IsSemialgebraicFun f) (k : ℕ) :
    IsSemialgebraicFun (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ] using ih.mul hf

/-- Pointwise maximum of two semialgebraic real functions is semialgebraic. -/
theorem isSemialgebraicFun_max (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun (fun x ↦ max (f x) (g x)) := by
  rw [isSemialgebraicFun_iff, ← TauCeti.isSemialgebraicOn_univ]
  have hf' : TauCeti.IsSemialgebraicOn
      (fun x : Fin n → ℝ ↦ fun (_ : Unit) ↦ f (WithLp.toLp 2 x)) univ :=
    TauCeti.isSemialgebraicOn_univ.2 hf
  have hg' : TauCeti.IsSemialgebraicOn
      (fun x : Fin n → ℝ ↦ fun (_ : Unit) ↦ g (WithLp.toLp 2 x)) univ :=
    TauCeti.isSemialgebraicOn_univ.2 hg
  let t : Set (Fin n → ℝ) := univ ∩ {x | (fun _ : Unit ↦ f (WithLp.toLp 2 x)) ≤
    fun _ : Unit ↦ g (WithLp.toLp 2 x)}
  have ht : TauCeti.IsSemialgebraic t := hf'.isSemialgebraic_inter_setOf_le hg'
  refine TauCeti.IsSemialgebraicOn.glue
    (hg.isSemialgebraicOn (TauCeti.isSemialgebraic_univ.inter ht))
    (hf.isSemialgebraicOn (TauCeti.isSemialgebraic_univ.sdiff ht))
    (fun x hx ↦ funext fun _ ↦ max_eq_right (hx.2.2 ()))
    (fun x hx ↦ funext fun _ ↦ max_eq_left (le_of_not_ge fun hfg ↦ hx.2 ⟨trivial, fun _ ↦ hfg⟩))

/-- Pointwise minimum of two semialgebraic real functions is semialgebraic. -/
theorem isSemialgebraicFun_min (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun (fun x ↦ min (f x) (g x)) := by
  convert (isSemialgebraicFun_max hf.neg hg.neg).neg using 1
  ext x
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

/-- Positive part `x ↦ max (f x) 0` of a semialgebraic real function is semialgebraic. -/
theorem isSemialgebraicFun_posPart (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun (fun x ↦ max (f x) 0) :=
  isSemialgebraicFun_max hf (isSemialgebraicFun_const 0)

end FunOps

/-- Any finite linear combination `x ↦ ∑ i, c i • f i x` of semialgebraic real functions is
semialgebraic. -/
theorem IsSemialgebraicFun.sum_smul {n : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, IsSemialgebraicFun (f i)) :
    IsSemialgebraicFun (fun x ↦ ∑ i : ι, c i • f i x) := by
  have hfin : ∀ s : Finset ι, IsSemialgebraicFun (fun x ↦ ∑ i ∈ s, c i • f i x) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simpa [Finset.sum_insert ha] using ((hf a).smul (c a)).add ih
  exact hfin Finset.univ

/-- Squared Euclidean norm `x ↦ ‖F x‖ ^ 2` of a semialgebraic vector map is semialgebraic. -/
theorem isSemialgebraicFun_sq_norm {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : IsSemialgebraicVecMap F) : IsSemialgebraicFun (fun x ↦ ‖F x‖ ^ 2) := by
  have hcoord := isSemialgebraicVecMap_iff_forall_coord.1 hF
  convert IsSemialgebraicFun.sum_smul (fun _ : Fin m ↦ (1 : ℝ))
    (fun i ↦ (hcoord i).pow 2) using 1
  ext x; simp [EuclideanSpace.real_norm_sq_eq]

/-! #### Composition -/

/-- Composition of semialgebraic vector maps is semialgebraic. -/
theorem IsSemialgebraicVecMap.comp {n m p : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hG : IsSemialgebraicVecMap G) (hF : IsSemialgebraicVecMap F) :
    IsSemialgebraicVecMap (G ∘ F) := by
  rw [isSemialgebraicVecMap_iff] at hG hF ⊢
  simpa [Function.comp_def] using hG.comp hF

/-- Composition of a semialgebraic real function with a semialgebraic vector map is
semialgebraic. -/
theorem IsSemialgebraicFun.comp_vecMap {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : IsSemialgebraicFun g) (hF : IsSemialgebraicVecMap F) :
    IsSemialgebraicFun (g ∘ F) := by
  rw [isSemialgebraicFun_iff] at hg ⊢
  rw [isSemialgebraicVecMap_iff] at hF
  simpa [Function.comp_def] using hg.comp hF

/-! #### Joint-Space Closure Calculus -/

section JointClosure

variable {n k : ℕ}

/-- Every constant function on `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))` is
`IsSemialgebraicJointFun`. -/
theorem isSemialgebraicJointFun_const (c : ℝ) :
    IsSemialgebraicJointFun
      (fun _ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦ c) :=
  isSemialgebraicFun_const c

/-- Pulling back a semialgebraic function on `EuclideanSpace ℝ (Fin n)` along the first component
of `WithLp 2` gives an `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicFun.comp_fst {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsSemialgebraicFun g) :
    IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦ g z.ofLp.1) := by
  rw [isSemialgebraicJointFun_iff]
  let P₁ : EuclideanSpace ℝ (Fin (n + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w (Fin.castAdd k i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  exact hg.comp_vecMap (isSemialgebraicVecMap_linearMap P₁)

/-- Pulling back a semialgebraic function on `EuclideanSpace ℝ (Fin k)` along the second component
of `WithLp 2` gives an `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicFun.comp_snd {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : IsSemialgebraicFun h) :
    IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦ h z.ofLp.2) := by
  rw [isSemialgebraicJointFun_iff]
  let P₂ : EuclideanSpace ℝ (Fin (n + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ w (Fin.natAdd n j)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  exact hh.comp_vecMap (isSemialgebraicVecMap_linearMap P₂)

/-- First-block coordinate projections on `WithLp 2` are `IsSemialgebraicJointFun`. -/
theorem isSemialgebraicJointFun_fst_coord (i : Fin n) :
    IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦ z.ofLp.1 i) :=
  (isSemialgebraicFun_coord i).comp_fst

/-- Second-block coordinate projections on `WithLp 2` are `IsSemialgebraicJointFun`. -/
theorem isSemialgebraicJointFun_snd_coord (j : Fin k) :
    IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) ↦ z.ofLp.2 j) :=
  (isSemialgebraicFun_coord j).comp_snd

section JointOps

variable {f g : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}

/-- Addition closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.add
    (hf : IsSemialgebraicJointFun f) (hg : IsSemialgebraicJointFun g) :
    IsSemialgebraicJointFun (fun z ↦ f z + g z) := IsSemialgebraicFun.add hf hg

/-- Subtraction closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.sub
    (hf : IsSemialgebraicJointFun f) (hg : IsSemialgebraicJointFun g) :
    IsSemialgebraicJointFun (fun z ↦ f z - g z) := IsSemialgebraicFun.sub hf hg

/-- Negation closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.neg (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicJointFun (fun z ↦ -f z) := IsSemialgebraicFun.neg hf

/-- Multiplication closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.mul
    (hf : IsSemialgebraicJointFun f) (hg : IsSemialgebraicJointFun g) :
    IsSemialgebraicJointFun (fun z ↦ f z * g z) := IsSemialgebraicFun.mul hf hg

/-- Scalar multiplication closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.smul (c : ℝ) (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicJointFun (fun z ↦ c • f z) := IsSemialgebraicFun.smul c hf

/-- Power closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.pow (hf : IsSemialgebraicJointFun f) (m : ℕ) :
    IsSemialgebraicJointFun (fun z ↦ f z ^ m) := IsSemialgebraicFun.pow hf m

/-- Squaring closure `z ↦ (f z) ^ 2` of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.sq (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicJointFun (fun z ↦ f z ^ 2) := hf.pow 2

/-- Positive-part closure `z ↦ max (f z) 0` of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.posPart (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicJointFun (fun z ↦ max (f z) 0) := isSemialgebraicFun_posPart hf

end JointOps

/-- Finite linear combination closure of `IsSemialgebraicJointFun`. -/
theorem IsSemialgebraicJointFun.sum_smul {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {f : ι → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hf : ∀ i, IsSemialgebraicJointFun (f i)) :
    IsSemialgebraicJointFun (fun z ↦ ∑ i : ι, c i • f i z) := IsSemialgebraicFun.sum_smul c hf

end JointClosure

/-! #### Quantifier-Elimination Engine for Parametric Extrema and Generalized Inverses -/

private lemma isSemialgebraic_le_scalar {σ : Type*} {a b : (σ → ℝ) → ℝ}
    (ha : TauCeti.IsSemialgebraicMap (fun w ↦ fun (_ : Unit) ↦ a w))
    (hb : TauCeti.IsSemialgebraicMap (fun w ↦ fun (_ : Unit) ↦ b w)) :
    TauCeti.IsSemialgebraic {w : σ → ℝ | a w ≤ b w} := by
  convert (TauCeti.isSemialgebraicOn_univ.2 ha).isSemialgebraic_inter_setOf_le
    (TauCeti.isSemialgebraicOn_univ.2 hb) using 1
  ext w; simp [Pi.le_def]

private lemma isSemialgebraic_lt_scalar {σ : Type*} {a b : (σ → ℝ) → ℝ}
    (ha : TauCeti.IsSemialgebraicMap (fun w ↦ fun (_ : Unit) ↦ a w))
    (hb : TauCeti.IsSemialgebraicMap (fun w ↦ fun (_ : Unit) ↦ b w)) :
    TauCeti.IsSemialgebraic {w : σ → ℝ | a w < b w} := by
  convert (isSemialgebraic_le_scalar hb ha).compl using 1
  ext w; simp

private lemma isSemialgebraic_imp {σ : Type*} {P Q : (σ → ℝ) → Prop}
    (hP : TauCeti.IsSemialgebraic {w | P w}) (hQ : TauCeti.IsSemialgebraic {w | Q w}) :
    TauCeti.IsSemialgebraic {w | P w → Q w} := by
  convert hP.compl.union hQ using 1
  ext w; simp [imp_iff_not_or]

private lemma isSemialgebraic_forall_real {σ : Type*} {P : (σ → ℝ) → ℝ → Prop}
    (hP : TauCeti.IsSemialgebraic {z : σ ⊕ Unit → ℝ | P (z ∘ Sum.inl) (z (Sum.inr ()))}) :
    TauCeti.IsSemialgebraic {x : σ → ℝ | ∀ r : ℝ, P x r} := by
  convert hP.setOf_forall_sumElim using 1
  ext x
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h y ↦ h (y ()), fun h r ↦ h fun _ ↦ r⟩

private lemma biSup_coe_eq_coe_iff {α : Type*} {P : α → Prop} {g : α → ℝ} {t : ℝ} :
    (⨆ (y : α) (_ : P y), (g y : EReal)) = (t : EReal) ↔
      (∀ y, P y → g y ≤ t) ∧ (∀ ε : ℝ, 0 < ε → ∃ y, P y ∧ t - ε < g y) := by
  set val : EReal := ⨆ (y : α) (_ : P y), (g y : EReal)
  constructor
  · intro hval
    refine ⟨fun y hy ↦ EReal.coe_le_coe_iff.1 (hval ▸ le_iSup₂ (f := fun y _ ↦ (g y : EReal)) y hy),
      fun ε hε ↦ ?_⟩
    have hgt : ((t - ε : ℝ) : EReal) < val := hval ▸ EReal.coe_lt_coe_iff.2 (sub_lt_self t hε)
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 hgt
    obtain ⟨hyP, hyt⟩ := lt_iSup_iff.1 hy
    exact ⟨y, hyP, EReal.coe_lt_coe_iff.1 hyt⟩
  · rintro ⟨hub, hlb⟩
    refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 (hub y hy)) ?_
    generalize hval : val = z
    induction z with
    | top => exact le_top
    | bot =>
      obtain ⟨y, hy, _⟩ := hlb 1 one_pos
      have hle : (g y : EReal) ≤ val := le_iSup₂ (f := fun y _ ↦ (g y : EReal)) y hy
      rw [hval] at hle
      exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot _)
    | coe s =>
      refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨y, hy, hgt⟩ := hlb ε hε
      have hle : g y ≤ s :=
        EReal.coe_le_coe_iff.1 (hval ▸ le_iSup₂ (f := fun y _ ↦ (g y : EReal)) y hy)
      linarith

private lemma biSup_coe_eq_top_iff {α : Type*} {P : α → Prop} {g : α → ℝ} :
    (⨆ (y : α) (_ : P y), (g y : EReal)) = ⊤ ↔ ∀ M : ℝ, ∃ y, P y ∧ M < g y := by
  set val : EReal := ⨆ (y : α) (_ : P y), (g y : EReal)
  constructor
  · intro hval M
    have hgt : (M : EReal) < val := hval ▸ EReal.coe_lt_top M
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 hgt
    obtain ⟨hyP, hyM⟩ := lt_iSup_iff.1 hy
    exact ⟨y, hyP, EReal.coe_lt_coe_iff.1 hyM⟩
  · intro h
    generalize hval : val = z
    induction z with
    | top => rfl
    | bot =>
      obtain ⟨y, hy, _⟩ := h 0
      have hle : (g y : EReal) ≤ val := le_iSup₂ (f := fun y _ ↦ (g y : EReal)) y hy
      rw [hval] at hle
      exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot _)
    | coe s =>
      obtain ⟨y, hy, hgt⟩ := h s
      have hle : g y ≤ s :=
        EReal.coe_le_coe_iff.1 (hval ▸ le_iSup₂ (f := fun y _ ↦ (g y : EReal)) y hy)
      exact False.elim (hgt.not_ge hle)

private lemma isSemialgebraicMap_coord {σ : Type} (i : σ) :
    TauCeti.IsSemialgebraicMap (fun (w : σ → ℝ) (_ : Unit) ↦ w i) := by
  convert TauCeti.isSemialgebraicMap_eval (fun _ : Unit ↦ MvPolynomial.X i) using 1
  ext w _; simp

private lemma isSemialgebraicMap_sub_coord {σ : Type} (i j : σ) :
    TauCeti.IsSemialgebraicMap (fun (w : σ → ℝ) (_ : Unit) ↦ w i - w j) :=
  (isSemialgebraicMap_coord i).sub (isSemialgebraicMap_coord j)

private lemma ereal_le_neg_iff (a b : EReal) : a ≤ -b ↔ b ≤ -a := by
  induction a <;> induction b <;> simp [← EReal.coe_neg, le_neg]

private lemma ereal_neg_le_iff (a b : EReal) : -a ≤ b ↔ -b ≤ a := by
  induction a <;> induction b <;> simp [← EReal.coe_neg, neg_le]

private lemma ereal_biInf_coe_eq_neg_biSup {α : Type*} (P : α → Prop) (g : α → ℝ) :
    (⨅ (y : α) (_ : P y), (g y : EReal)) = -⨆ (y : α) (_ : P y), ((-g y : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ (f := fun (y : α) (_ : P y) ↦ (g y : EReal)) fun y hy ↦ ?_)
  · rw [ereal_le_neg_iff]
    exact iSup₂_le fun y hy ↦ by
      rw [EReal.coe_neg, ← ereal_le_neg_iff, neg_neg]
      exact iInf₂_le (f := fun (z : α) (_ : P z) ↦ (g z : EReal)) y hy
  · rw [ereal_neg_le_iff, ← EReal.coe_neg]
    exact le_iSup₂ (f := fun z _ ↦ ((-g z : ℝ) : EReal)) y hy

private lemma isSemialgebraicExtFun_biSup_rel {n k : ℕ} {S : Set (Fin n ⊕ Fin k → ℝ)}
    {g : (Fin n ⊕ Fin k → ℝ) → ℝ}
    (hS : TauCeti.IsSemialgebraic S)
    (hg : TauCeti.IsSemialgebraicMap (fun w (_ : Unit) ↦ g w)) :
    IsSemialgebraicExtFun (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⨆ (y : Fin k → ℝ) (_ : Sum.elim x.ofLp y ∈ S), (g (Sum.elim x.ofLp y) : EReal)) := by
  have hg_pull : ∀ {σ : Type} (πx : Fin n → σ) (πy : Fin k → σ),
      TauCeti.IsSemialgebraicMap
        (fun (w : σ → ℝ) (_ : Unit) ↦ g (Sum.elim (w ∘ πx) (w ∘ πy))) := by
    intro σ πx πy
    convert hg.comp_eval (fun m ↦ MvPolynomial.X (Sum.elim πx πy m)) using 1
    ext w u
    have heq : (fun m ↦ MvPolynomial.eval w (MvPolynomial.X (Sum.elim πx πy m))) =
        Sum.elim (w ∘ πx) (w ∘ πy) := by ext (i | j) <;> simp
    dsimp only [Function.comp_apply]
    rw [heq]
  have hS_pull : ∀ {σ : Type} (πx : Fin n → σ) (πy : Fin k → σ),
      TauCeti.IsSemialgebraic {w : σ → ℝ | Sum.elim (w ∘ πx) (w ∘ πy) ∈ S} := by
    intro σ πx πy
    convert hS.preimage_comp (Sum.elim πx πy) using 1
    ext w
    have heq : w ∘ Sum.elim πx πy = Sum.elim (w ∘ πx) (w ∘ πy) := by ext (i | j) <;> rfl
    rw [mem_ofPred_eq, mem_preimage, heq]
  refine isSemialgebraicExtFun_iff.2 ⟨?_, ?_, ?_⟩
  · have hub : TauCeti.IsSemialgebraic
        {z : Fin (n + 1) → ℝ | ∀ y : Fin k → ℝ, Sum.elim (Fin.init z) y ∈ S →
          g (Sum.elim (Fin.init z) y) ≤ z (Fin.last n)} := by
      convert (isSemialgebraic_imp
        (hS_pull (fun i ↦ Sum.inl i.castSucc) (Sum.inr : Fin k → Fin (n + 1) ⊕ Fin k))
        (isSemialgebraic_le_scalar
          (hg_pull (fun i ↦ Sum.inl i.castSucc) (Sum.inr : Fin k → Fin (n + 1) ⊕ Fin k))
          (isSemialgebraicMap_coord (Sum.inl (Fin.last n))))).setOf_forall_sumElim using 1
      ext z; simp only [mem_ofPred_eq, Function.comp_def]; rfl
    have hlb : TauCeti.IsSemialgebraic
        {z : Fin (n + 1) → ℝ | ∀ ε : ℝ, 0 < ε → ∃ y : Fin k → ℝ, Sum.elim (Fin.init z) y ∈ S ∧
          z (Fin.last n) - ε < g (Sum.elim (Fin.init z) y)} := by
      have hex : TauCeti.IsSemialgebraic
          {u : (Fin (n + 1) ⊕ Unit) → ℝ | ∃ y : Fin k → ℝ,
            Sum.elim (Fin.init (u ∘ Sum.inl)) y ∈ S ∧
              u (Sum.inl (Fin.last n)) - u (Sum.inr ()) <
                g (Sum.elim (Fin.init (u ∘ Sum.inl)) y)} := by
        convert ((hS_pull (fun i ↦ Sum.inl (Sum.inl i.castSucc))
            (Sum.inr : Fin k → (Fin (n + 1) ⊕ Unit) ⊕ Fin k)).inter
          (isSemialgebraic_lt_scalar
            (isSemialgebraicMap_sub_coord
              (Sum.inl (Sum.inl (Fin.last n)) : (Fin (n + 1) ⊕ Unit) ⊕ Fin k)
              (Sum.inl (Sum.inr ()) : (Fin (n + 1) ⊕ Unit) ⊕ Fin k))
            (hg_pull (fun i ↦ Sum.inl (Sum.inl i.castSucc))
              (Sum.inr : Fin k → (Fin (n + 1) ⊕ Unit) ⊕ Fin k)))).setOf_exists_sumElim using 1
        ext u; simp only [mem_ofPred_eq, mem_inter_iff, Function.comp_def]; rfl
      exact isSemialgebraic_forall_real <| isSemialgebraic_imp
        (isSemialgebraic_lt_scalar (TauCeti.isSemialgebraicMap_const fun _ ↦ 0)
          (isSemialgebraicMap_coord (Sum.inr ()))) hex
    convert hub.inter hlb using 1
    ext z; simp [biSup_coe_eq_coe_iff]
  · have htop : TauCeti.IsSemialgebraic
        {x : Fin n → ℝ | ∀ M : ℝ, ∃ y : Fin k → ℝ, Sum.elim x y ∈ S ∧ M < g (Sum.elim x y)} := by
      have hex : TauCeti.IsSemialgebraic
          {u : (Fin n ⊕ Unit) → ℝ | ∃ y : Fin k → ℝ,
            Sum.elim (u ∘ Sum.inl) y ∈ S ∧ u (Sum.inr ()) < g (Sum.elim (u ∘ Sum.inl) y)} := by
        convert ((hS_pull (fun i ↦ Sum.inl (Sum.inl i))
            (Sum.inr : Fin k → (Fin n ⊕ Unit) ⊕ Fin k)).inter
          (isSemialgebraic_lt_scalar
            (isSemialgebraicMap_coord (Sum.inl (Sum.inr ())))
            (hg_pull (fun i ↦ Sum.inl (Sum.inl i))
              (Sum.inr : Fin k → (Fin n ⊕ Unit) ⊕ Fin k)))).setOf_exists_sumElim using 1
        ext u; simp [Function.comp_def]
      exact isSemialgebraic_forall_real hex
    convert htop using 1
    ext x; simp [biSup_coe_eq_top_iff]
  · convert (hS_pull (Sum.inl : Fin n → Fin n ⊕ Fin k)
      (Sum.inr : Fin k → Fin n ⊕ Fin k)).compl.setOf_forall_sumElim using 1
    ext x; simp [iSup_eq_bot]

/-! #### Generalized Inverses -/

/-- For any semialgebraic vector map `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`,
its set-valued inverse graph `{(y, x) | F x = y}` in `EuclideanSpace ℝ (Fin (m + n))` is
semialgebraic. -/
theorem IsSemialgebraicVecMap.isSemialgebraicSet_invGraph {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : IsSemialgebraicVecMap F) :
    IsSemialgebraicSet
      {w : EuclideanSpace ℝ (Fin (m + n)) |
        F (jointEquiv.symm w).ofLp.2 = (jointEquiv.symm w).ofLp.1} := by
  rw [isSemialgebraicVecMap_iff, TauCeti.isSemialgebraicMap_def] at hF
  rw [isSemialgebraicSet_iff]
  let σ : Fin n ⊕ Fin m → Fin (m + n) := Sum.elim (Fin.natAdd m) (Fin.castAdd n)
  convert hF.preimage_comp σ using 1
  ext w
  rw [mem_ofPred_eq, mem_preimage, TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [mem_univ, true_and, jointEquiv_symm_fst, jointEquiv_symm_snd]
  have hinl : (w ∘ σ) ∘ Sum.inl = fun j ↦ w (Fin.natAdd m j) := funext fun _ ↦ rfl
  have hinr : (w ∘ σ) ∘ Sum.inr = fun i ↦ w (Fin.castAdd n i) := funext fun _ ↦ rfl
  rw [hinl, hinr]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- The preimage of any semialgebraic set under a semialgebraic vector map is semialgebraic. -/
theorem IsSemialgebraicVecMap.isSemialgebraicSet_preimage {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : IsSemialgebraicVecMap F) {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : IsSemialgebraicSet S) : IsSemialgebraicSet (F ⁻¹' S) := by
  rw [isSemialgebraicSet_iff] at hS ⊢
  convert (isSemialgebraicVecMap_iff.1 hF).isSemialgebraic_preimage hS using 1
  ext x; simp

/-- Every fiber `F ⁻¹' {y}` of a semialgebraic vector map `F` is a semialgebraic set. -/
theorem IsSemialgebraicVecMap.isSemialgebraicSet_fiber {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : IsSemialgebraicVecMap F) (y : EuclideanSpace ℝ (Fin m)) :
    IsSemialgebraicSet (F ⁻¹' {y}) := by
  refine hF.isSemialgebraicSet_preimage ?_
  rw [isSemialgebraicSet_iff]
  convert TauCeti.isSemialgebraic_singleton y.ofLp using 1
  ext z
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- For any one-dimensional semialgebraic function `f : EuclideanSpace ℝ (Fin 1) → ℝ`, its
extended-real generalized inverse `y ↦ ⨅ (x) (_ : y 0 ≤ f x), (x 0 : EReal)` is
`IsSemialgebraicExtFun`. -/
theorem IsSemialgebraicFun.isSemialgebraicExtFun_genInv {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IsSemialgebraicFun f) :
    IsSemialgebraicExtFun (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ⨅ (x : EuclideanSpace ℝ (Fin 1)) (_ : y 0 ≤ f x), (x 0 : EReal)) := by
  let S : Set (Fin 1 ⊕ Fin 1 → ℝ) := {z | z (Sum.inl 0) ≤ f (WithLp.toLp 2 (z ∘ Sum.inr))}
  have hf_inr : TauCeti.IsSemialgebraicMap
      (fun (z : Fin 1 ⊕ Fin 1 → ℝ) (_ : Unit) ↦ f (WithLp.toLp 2 (z ∘ Sum.inr))) := by
    convert (isSemialgebraicFun_iff.1 hf).comp_eval (fun i ↦ MvPolynomial.X (Sum.inr i)) using 1
    ext z _; simp [Function.comp_def]
  have hS : TauCeti.IsSemialgebraic S :=
    isSemialgebraic_le_scalar (isSemialgebraicMap_coord (Sum.inl 0)) hf_inr
  have hg : TauCeti.IsSemialgebraicMap
      (fun (z : Fin 1 ⊕ Fin 1 → ℝ) (_ : Unit) ↦ -z (Sum.inr 0)) :=
    (isSemialgebraicMap_coord (Sum.inr 0)).neg
  convert (isSemialgebraicExtFun_biSup_rel hS hg).neg using 1
  ext y
  simp only [Sum.elim_inr]
  rw [← ereal_biInf_coe_eq_neg_biSup (fun x : Fin 1 → ℝ ↦ Sum.elim y.ofLp x ∈ S)
    (fun x : Fin 1 → ℝ ↦ x 0)]
  exact Equiv.iInf_congr (WithLp.equiv 2 (Fin 1 → ℝ)) fun x ↦ by simp [S]

/-! #### Parametric Suprema and Infima over a Semialgebraic Set -/

/-- **Parametric supremum over a semialgebraic set**: if `C ⊆ EuclideanSpace ℝ (Fin k)` is
`IsSemialgebraicSet` and `f` is `IsSemialgebraicJointFun`, then
`x ↦ ⨆ y ∈ C, (f (WithLp.toLp 2 (x, y)) : EReal)` is `IsSemialgebraicExtFun`. -/
theorem isSemialgebraicExtFun_biSup {n k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hC : IsSemialgebraicSet C) (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicExtFun
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ⨆ y ∈ C, (f (WithLp.toLp 2 (x, y)) : EReal)) := by
  let S : Set (Fin n ⊕ Fin k → ℝ) := {z | WithLp.toLp 2 (z ∘ Sum.inr) ∈ C}
  have hS : TauCeti.IsSemialgebraic S := (isSemialgebraicSet_iff.1 hC).preimage_comp Sum.inr
  let p : Fin (n + k) → MvPolynomial (Fin n ⊕ Fin k) ℝ :=
    Fin.addCases (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun j ↦ MvPolynomial.X (Sum.inr j))
  have hg : TauCeti.IsSemialgebraicMap (fun (z : Fin n ⊕ Fin k → ℝ) (_ : Unit) ↦
      f (WithLp.toLp 2 (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)))) := by
    convert (isSemialgebraicFun_iff.1 (isSemialgebraicJointFun_iff.1 hf)).comp_eval p using 1
    ext z u
    have heq : jointEquiv.symm (WithLp.toLp 2 fun m ↦ MvPolynomial.eval z (p m)) =
        WithLp.toLp 2 (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) := by
      refine jointEquiv.injective ?_
      rw [jointEquiv.apply_symm_apply]
      ext m; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp [p]
    simp [heq]
  convert isSemialgebraicExtFun_biSup_rel hS hg using 1
  ext x
  exact Equiv.iSup_congr (WithLp.equiv 2 (Fin k → ℝ)) fun y ↦ by simp [S]

/-- **Parametric infimum over a semialgebraic set**: if `C ⊆ EuclideanSpace ℝ (Fin k)` is
`IsSemialgebraicSet` and `f` is `IsSemialgebraicJointFun`, then
`x ↦ ⨅ y ∈ C, (f (WithLp.toLp 2 (x, y)) : EReal)` is `IsSemialgebraicExtFun`. -/
theorem isSemialgebraicExtFun_biInf {n k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hC : IsSemialgebraicSet C) (hf : IsSemialgebraicJointFun f) :
    IsSemialgebraicExtFun
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ⨅ y ∈ C, (f (WithLp.toLp 2 (x, y)) : EReal)) := by
  convert (isSemialgebraicExtFun_biSup hC hf.neg).neg using 1
  ext x
  exact ereal_biInf_coe_eq_neg_biSup (· ∈ C) fun y ↦ f (WithLp.toLp 2 (x, y))

/-- **Real-valued parametric supremum over a nonempty semialgebraic set**: if `C` is nonempty and
semialgebraic, `f` is `IsSemialgebraicJointFun`, and `y ↦ f (WithLp.toLp 2 (x, y))` is bounded
above on `C` for every `x`, then `x ↦ sSup ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)` is
`IsSemialgebraicFun`. -/
theorem isSemialgebraicFun_sSup_image {n k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hC : IsSemialgebraicSet C) (hf : IsSemialgebraicJointFun f) (hne : C.Nonempty)
    (hbdd : ∀ x, BddAbove ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)) :
    IsSemialgebraicFun
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sSup ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)) := by
  rw [← isSemialgebraicExtFun_coe_iff]
  convert isSemialgebraicExtFun_biSup hC hf using 1
  ext x
  symm
  rw [biSup_coe_eq_coe_iff]
  refine ⟨fun y hy ↦ le_csSup (hbdd x) ⟨y, hy, rfl⟩, fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) (sub_lt_self _ hε)
  exact ⟨y, hy, hlt⟩

/-- **Real-valued parametric infimum over a nonempty semialgebraic set**: if `C` is nonempty and
semialgebraic, `f` is `IsSemialgebraicJointFun`, and `y ↦ f (WithLp.toLp 2 (x, y))` is bounded
below on `C` for every `x`, then `x ↦ sInf ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)` is
`IsSemialgebraicFun`. -/
theorem isSemialgebraicFun_sInf_image {n k : ℕ} {C : Set (EuclideanSpace ℝ (Fin k))}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hC : IsSemialgebraicSet C) (hf : IsSemialgebraicJointFun f) (hne : C.Nonempty)
    (hbdd : ∀ x, BddBelow ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)) :
    IsSemialgebraicFun
      (fun x : EuclideanSpace ℝ (Fin n) ↦ sInf ((fun y ↦ f (WithLp.toLp 2 (x, y))) '' C)) := by
  have hbdd' : ∀ x, BddAbove ((fun y ↦ -f (WithLp.toLp 2 (x, y))) '' C) := fun x ↦ by
    obtain ⟨m, hm⟩ := hbdd x
    exact ⟨-m, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hm ⟨y, hy, rfl⟩)⟩
  convert (isSemialgebraicFun_sSup_image hC hf.neg hne hbdd').neg using 1
  ext x
  refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
  · rw [le_neg]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (csInf_le (hbdd x) ⟨y, hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    rw [neg_le]
    exact le_csSup (hbdd' x) ⟨y, hy, rfl⟩

end SemialgebraicClosure

/-! ### Nonsmooth and Smooth `C¹` Semialgebraic Kurdyka–Łojasiewicz Properties -/

section SemialgebraicKL

/-- Every semialgebraic real function on `EuclideanSpace ℝ (Fin n)` (coerced to `EReal`) satisfies
the nonsmooth subdifferential Kurdyka–Łojasiewicz property `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_of_isSemialgebraicFun {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSemialgebraicFun f) :
    VariationalAnalysis.IsSubdiffKLFun (fun x ↦ (f x : EReal)) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm hf.isSemialgebraicEReal

/-- Every extended-real semialgebraic function `Φ : EuclideanSpace ℝ (Fin n) → EReal` that never
takes `-∞` satisfies `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_of_isSemialgebraicExtFun {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsSemialgebraicExtFun Φ) (hbot : ∀ x, Φ x ≠ ⊥) :
    VariationalAnalysis.IsSubdiffKLFun Φ :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm (hΦ.isSemialgebraicEReal hbot)

/-- Every semialgebraic joint function on `WithLp 2` (coerced to `EReal`) satisfies
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_of_isSemialgebraicJointFun {n k : ℕ}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hf : IsSemialgebraicJointFun f) :
    VariationalAnalysis.IsSubdiffKLFun (fun z ↦ (f z : EReal)) := by
  have h := (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv
    jointEquiv.toContinuousLinearEquiv).2 (isSubdiffKLFun_of_isSemialgebraicFun hf)
  convert h using 1
  ext z; simp

private lemma exists_oneSided_gradient_lojasiewicz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_diff : ContDiff ℝ 1 g) (hg_sa : IsSemialgebraicFun g)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ U ∈ 𝓝 xStar, ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ U, g x ∈ Set.Ioo (g xStar) (g xStar + η) →
        C * (g x - g xStar) ^ θ ≤ ‖gradient g x‖ := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let φ : (Fin n → ℝ) → EReal := fun y ↦ (g (WithLp.toLp 2 y) : EReal)
  obtain ⟨V, hV, η, c, θ, hc, hθ, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal
      hg_sa.isSemialgebraicEReal (e.symm xStar)
  obtain ⟨hdes, hkl_ineq⟩ := VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl
  have htoLp_symm : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.toLp 2 (e.symm x) = x :=
    fun x ↦ e.apply_symm_apply x
  have hφ_star : (g (WithLp.toLp 2 (e.symm xStar)) : EReal).toReal = g xStar := by
    rw [htoLp_symm, EReal.toReal_coe]
  rw [hφ_star] at hkl_ineq
  let K : ℝ := ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
  have hK : 0 < K := by positivity
  have hcK : 0 < (c * K)⁻¹ := inv_pos.2 (mul_pos hc hK)
  refine ⟨e.symm ⁻¹' V, e.symm.continuous.continuousAt.preimage_mem_nhds hV,
    η, hdes.eta_pos, (c * K)⁻¹, hcK, θ, hθ, fun x hx hval ↦ ?_⟩
  have hcomp_diff : ContDiff ℝ 1 (g ∘ e) := hg_diff.comp e.contDiff
  have hmem : fderiv ℝ (g ∘ e) (e.symm x) ∈ VariationalAnalysis.limitingSubdiff φ (e.symm x) := by
    have heq := VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (g := g ∘ e) (x := e.symm x) hcomp_diff.contDiffAt
    have hφ_eq : (fun y ↦ ((g ∘ e) y : EReal)) = φ := rfl
    rw [hφ_eq] at heq
    rw [heq]; exact mem_singleton _
  have hgx_eq : (g (WithLp.toLp 2 (e.symm x)) : EReal).toReal = g x := by
    rw [htoLp_symm, EReal.toReal_coe]
  have h1 := hkl_ineq (e.symm x) hx (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (hgx_eq.symm ▸ hval) _ hmem
  rw [hgx_eq] at h1
  have hdiff_g : DifferentiableAt ℝ g (e (e.symm x)) := by
    rw [e.apply_symm_apply]; exact hg_diff.contDiffAt.differentiableAt one_ne_zero
  have hfderiv_comp : fderiv ℝ (g ∘ e) (e.symm x) =
      (fderiv ℝ g x).comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [fderiv_comp (e.symm x) hdiff_g e.differentiableAt, e.apply_symm_apply, e.fderiv]
  have hnorm_le : ‖fderiv ℝ (g ∘ e) (e.symm x)‖ ≤ K * ‖gradient g x‖ := by
    rw [hfderiv_comp]
    calc ‖(fderiv ℝ g x).comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
        ≤ ‖fderiv ℝ g x‖ * ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖gradient g x‖ * ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
          rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      _ ≤ K * ‖gradient g x‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
  set t : ℝ := g x - g xStar
  have ht_pos : 0 < t := sub_pos.2 hval.1
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos] at h1
  have h2 : 1 ≤ c * t ^ (-θ) * (K * ‖gradient g x‖) :=
    h1.trans (mul_le_mul_of_nonneg_left hnorm_le
      (mul_pos hc (Real.rpow_pos_of_pos ht_pos (-θ))).le)
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_pos hcK (Real.rpow_pos_of_pos ht_pos θ)).le
  have hcancel : (c * K)⁻¹ * t ^ θ * (c * t ^ (-θ) * (K * ‖gradient g x‖)) = ‖gradient g x‖ := by
    have ht_cancel : t ^ θ * t ^ (-θ) = 1 := by
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
    calc (c * K)⁻¹ * t ^ θ * (c * t ^ (-θ) * (K * ‖gradient g x‖))
        = ((c * K)⁻¹ * (c * K)) * (t ^ θ * t ^ (-θ)) * ‖gradient g x‖ := by ring
      _ = 1 * 1 * ‖gradient g x‖ := by rw [inv_mul_cancel₀ (mul_pos hc hK).ne', ht_cancel]
      _ = ‖gradient g x‖ := by ring
  linarith

/-- **Smooth `C¹` Semialgebraic Gradient Łojasiewicz Theorem**: for every `C¹` semialgebraic real
function `f : EuclideanSpace ℝ (Fin n) → ℝ` and every point `xStar`, there exist `ε > 0`, `C > 0`,
and `θ ∈ Set.Ioo 0 1` such that `C * |f x - f xStar| ^ θ ≤ ‖gradient f x‖` for all `x` with
`‖x - xStar‖ ≤ ε`. -/
theorem exists_gradient_lojasiewicz_of_isSemialgebraicFun {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_diff : ContDiff ℝ 1 f) (hf_sa : IsSemialgebraicFun f)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xStar‖ ≤ ε →
        C * |f x - f xStar| ^ θ ≤ ‖gradient f x‖ := by
  obtain ⟨U₁, hU₁, η₁, hη₁, C₁, hC₁, θ₁, hθ₁, hkl₁⟩ :=
    exists_oneSided_gradient_lojasiewicz hf_diff hf_sa xStar
  obtain ⟨U₂, hU₂, η₂, hη₂, C₂, hC₂, θ₂, hθ₂, hkl₂⟩ :=
    exists_oneSided_gradient_lojasiewicz hf_diff.neg hf_sa.neg xStar
  let θ : ℝ := max (max θ₁ θ₂) (1 / 2)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (max_lt hθ₁.2 hθ₂.2) (by norm_num)⟩
  let C : ℝ := min C₁ C₂
  have hC_pos : 0 < C := lt_min hC₁ hC₂
  let η : ℝ := min 1 (min η₁ η₂)
  have hη_pos : 0 < η := lt_min one_pos (lt_min hη₁ hη₂)
  have hval_nhds : {x | |f x - f xStar| < η} ∈ 𝓝 xStar :=
    ((hf_diff.continuous.continuousAt.sub continuousAt_const).abs).preimage_mem_nhds
      (Iio_mem_nhds (by simp [hη_pos]))
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hval_nhds)
  refine ⟨r / 2, half_pos hr_pos, C, hC_pos, θ, hθ_mem, fun x hx_norm ↦ ?_⟩
  obtain ⟨⟨hxU₁, hxU₂⟩, habs_lt⟩ := hball (by
    rw [Metric.mem_ball, dist_eq_norm]; exact hx_norm.trans_lt (half_lt_self hr_pos))
  have habs_le1 : |f x - f xStar| ≤ 1 := (habs_lt.trans_le (min_le_left _ _)).le
  rcases lt_trichotomy (f x) (f xStar) with hlt | heq | hgt
  · have hpos : 0 < f xStar - f x := sub_pos.2 hlt
    have habs : |f x - f xStar| = f xStar - f x := by rw [abs_sub_comm, abs_of_pos hpos]
    have hlt_η₂ : f xStar - f x < η₂ :=
      habs ▸ habs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hgrad_neg : ‖gradient (fun y ↦ -f y) x‖ = ‖gradient f x‖ := by
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _), toDual_gradient,
        fderiv_fun_neg, norm_neg, ← toDual_gradient, LinearIsometryEquiv.norm_map]
    have hstep := hkl₂ x hxU₂ ⟨by linarith, by linarith⟩
    rw [hgrad_neg, show -f x - -f xStar = f xStar - f x by ring] at hstep
    rw [habs]
    exact (mul_le_mul (min_le_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hpos (habs ▸ habs_le1)
        ((le_max_right θ₁ θ₂).trans (le_max_left _ _)))
      (Real.rpow_nonneg hpos.le _) hC₂.le).trans hstep
  · rw [heq, sub_self, abs_zero, Real.zero_rpow hθ_mem.1.ne', mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < f x - f xStar := sub_pos.2 hgt
    have habs : |f x - f xStar| = f x - f xStar := abs_of_pos hpos
    have hlt_η₁ : f x - f xStar < η₁ :=
      habs ▸ habs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hstep := hkl₁ x hxU₁ ⟨hgt, by linarith⟩
    rw [habs]
    exact (mul_le_mul (min_le_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hpos (habs ▸ habs_le1)
        ((le_max_left θ₁ θ₂).trans (le_max_left _ _)))
      (Real.rpow_nonneg hpos.le _) hC₁.le).trans hstep

private lemma norm_gradient_comp_linearIsometryEquiv_symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (L : H₁ ≃ₗᵢ[ℝ] H₂) {f : H₁ → ℝ} (hf : ContDiff ℝ 1 f) (z : H₁) :
    ‖gradient (fun w ↦ f (L.symm w)) (L z)‖ = ‖gradient f z‖ := by
  let L_clm : H₁ →L[ℝ] H₂ := L.toLinearIsometry.toContinuousLinearMap
  let Lsymm_clm : H₂ →L[ℝ] H₁ := L.symm.toLinearIsometry.toContinuousLinearMap
  set g : H₂ → ℝ := fun w ↦ f (Lsymm_clm w)
  have hg : ContDiff ℝ 1 g := hf.comp Lsymm_clm.contDiff
  have hfeq : f = g ∘ L_clm := by ext y; exact (congrArg f (L.symm_apply_apply y)).symm
  have hfderiv : fderiv ℝ f z = (fderiv ℝ g (L z)).comp L_clm := by
    conv_lhs => rw [hfeq]
    rw [fderiv_comp z (hg.contDiffAt.differentiableAt one_ne_zero) L_clm.differentiableAt,
      L_clm.fderiv]
    rfl
  have hgrad : gradient f z = L.symm (gradient g (L z)) := by
    refine (InnerProductSpace.toDual ℝ H₁).injective ?_
    rw [toDual_gradient, hfderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
    change (InnerProductSpace.toDual ℝ H₂ (gradient g (L z))) (L v) = _
    rw [InnerProductSpace.toDual_apply_apply]
    conv_lhs => rw [← L.apply_symm_apply (gradient g (L z)), L.inner_map_map]
  rw [hgrad, L.symm.norm_map]
  rfl

/-- **Smooth `C¹` Semialgebraic Gradient Łojasiewicz Theorem on `WithLp 2` Products**: for every
`C¹` semialgebraic joint function `f` on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))` and every point `zStar`, there
exist `ε > 0`, `C > 0`, and `θ ∈ Set.Ioo 0 1` such that `C * |f z - f zStar| ^ θ ≤ ‖gradient f z‖`
for all `z` with `‖z - zStar‖ ≤ ε`. -/
theorem exists_gradient_lojasiewicz_of_isSemialgebraicJointFun {n k : ℕ}
    {f : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) → ℝ}
    (hf_diff : ContDiff ℝ 1 f) (hf_sa : IsSemialgebraicJointFun f)
    (zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)),
        ‖z - zStar‖ ≤ ε → C * |f z - f zStar| ^ θ ≤ ‖gradient f z‖ := by
  let g : EuclideanSpace ℝ (Fin (n + k)) → ℝ := fun w ↦ f (jointEquiv.symm w)
  have hg_diff : ContDiff ℝ 1 g :=
    hf_diff.comp jointEquiv.symm.toLinearIsometry.toContinuousLinearMap.contDiff
  obtain ⟨ε, hε, C, hC, θ, hθ, hbound⟩ :=
    exists_gradient_lojasiewicz_of_isSemialgebraicFun hg_diff
      (isSemialgebraicJointFun_iff.1 hf_sa) (jointEquiv zStar)
  refine ⟨ε, hε, C, hC, θ, hθ, fun z hz ↦ ?_⟩
  have hw_norm : ‖jointEquiv z - jointEquiv zStar‖ ≤ ε := by
    rwa [← map_sub, jointEquiv.norm_map]
  simpa only [g, LinearIsometryEquiv.symm_apply_apply,
    norm_gradient_comp_linearIsometryEquiv_symm jointEquiv hf_diff z] using
    hbound (jointEquiv z) hw_norm

/-! ### Counterexample to the Literal `v ∈ ∂f(x*)` Subgradient Quantifier -/

/-- The literal subdifferential bound at `xStar` with the subgradient quantified over
`VariationalAnalysis.limitingSubdiff φ xStar` rather than `VariationalAnalysis.limitingSubdiff φ x`.
-/
def PrintedKLAt {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xStar →
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xStar‖ ≤ ε →
        ∀ v ∈ VariationalAnalysis.limitingSubdiff φ xStar,
          C * |(φ x).toReal - (φ xStar).toReal| ^ θ ≤ ‖v‖

/-- Definitional unfolding of `PrintedKLAt`. -/
theorem printedKLAt_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EReal)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    PrintedKLAt φ xStar =
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xStar →
        ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xStar‖ ≤ ε →
            ∀ v ∈ VariationalAnalysis.limitingSubdiff φ xStar,
              C * |(φ x).toReal - (φ xStar).toReal| ^ θ ≤ ‖v‖) := rfl

@[simp, grind =]
theorem printedKLAt_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    PrintedKLAt φ xStar ↔
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xStar →
        ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x : EuclideanSpace ℝ (Fin n), ‖x - xStar‖ ≤ ε →
            ∀ v ∈ VariationalAnalysis.limitingSubdiff φ xStar,
              C * |(φ x).toReal - (φ xStar).toReal| ^ θ ≤ ‖v‖) := Iff.rfl

/-- Counterexample to `PrintedKLAt`: the smooth semialgebraic polynomial
`f : EuclideanSpace ℝ (Fin 2) → ℝ`, `f x = (x 0) ^ 2`, satisfies `IsSemialgebraicFun f`,
`ContDiff ℝ 1 f`, and `0 ∈ VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) 0`, yet
`¬ PrintedKLAt (fun x ↦ (f x : EReal)) 0`. -/
theorem not_printedKLAt_sq_firstCoord :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    IsSemialgebraicFun f ∧
      ContDiff ℝ 1 f ∧
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) 0 ∧
      ¬ PrintedKLAt (fun x ↦ (f x : EReal)) 0 := by
  intro f
  have hf_sa : IsSemialgebraicFun f := (isSemialgebraicFun_coord 0).pow 2
  have hf_diff : ContDiff ℝ 1 f :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) 0 := by
    refine VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (Filter.Eventually.of_forall fun x ↦ EReal.coe_le_coe_iff.2 ?_)
    simpa [f] using sq_nonneg (x 0)
  refine ⟨hf_sa, hf_diff, h0_mem, fun hkl ↦ ?_⟩
  obtain ⟨ε, hε, C, hC, θ, _, hbound⟩ := (printedKLAt_iff.1 hkl) h0_mem
  let x : EuclideanSpace ℝ (Fin 2) := ε • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx_norm : ‖x - 0‖ ≤ ε := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hε.le, PiLp.norm_single, norm_one, mul_one]
  have hx_val : f x = ε ^ 2 := by simp [f, x]
  have h0_val : f 0 = 0 := by simp [f]
  have hstep := hbound x hx_norm 0 h0_mem
  rw [EReal.toReal_coe, EReal.toReal_coe, hx_val, h0_val, sub_zero, norm_zero,
    abs_of_pos (sq_pos_of_pos hε)] at hstep
  have hpos : 0 < C * (ε ^ 2) ^ θ :=
    mul_pos hC (Real.rpow_pos_of_pos (sq_pos_of_pos hε) θ)
  linarith

end SemialgebraicKL

end Papers.arxiv_2110_01220
