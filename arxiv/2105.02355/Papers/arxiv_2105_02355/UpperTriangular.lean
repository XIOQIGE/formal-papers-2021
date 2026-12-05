module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2105_02355.Additivity
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Upper-Triangular $2 \times 2$ Artin Algebra Homological System

This module instantiates `IsHomologicalSystem` on the canonical non-commutative Artin $k$-algebra
`UpperTriangularTwo k` of $2 \times 2$ upper-triangular matrices over any field $k$, indexed by the
two-element poset `Fin 2` ($0 < 1$), under standard Lean axioms (`arXiv:2105.02355v1`).

This concrete benchmark verifies joint satisfiability of all standing assumptions on a
non-commutative Artin $k$-algebra with strictly separated preorder heights ($h(0) = 1 < 2 = h(1)$),
nonzero first extension $\mathrm{Ext}^1_\Lambda(\Delta_0, \Delta_1) \neq 0$, and an indecomposable
non-split $\Delta$-filtered projective module $P_1 \in \mathfrak{F}(\Delta)$ of $\Delta$-length $2$.

## Main declarations

* `Papers.arxiv_2105_02355.UpperTriangularTwo`: the $k$-algebra of $2 \times 2$ upper-triangular
  matrices over a field $k$, together with `instIsArtinianRingUpperTriangularTwo` and
  `exists_mul_ne_mul_upperTriangularTwo`.
* `Papers.arxiv_2105_02355.upperTriangularDelta` and
  `Papers.arxiv_2105_02355.instIsHomologicalSystemUpperTriangularTwo`: the standard module family
  $\Delta : \mathrm{Fin}\;2 \to \mathrm{FGModuleCat}\;\Lambda$ and its `IsHomologicalSystem`
  instance.
* `Papers.arxiv_2105_02355.nontrivial_ext_upperTriangularDelta`: non-vanishing of
  $\mathrm{Ext}^1_\Lambda(\Delta_0, \Delta_1)$, witnessing that axiom HS4 is non-vacuously
  inhabited.
* `Papers.arxiv_2105_02355.upperTriangularProj`,
  `Papers.arxiv_2105_02355.indecomposable_upperTriangularProj`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_upperTriangularProj`, and
  `Papers.arxiv_2105_02355.deltaLength_upperTriangularProj`: the 2-dimensional indecomposable
  projective $\Delta$-filtered module $P_1$ with $\ell(P_1) = 2$.

## Source correspondence

Concrete intended-domain Artin $k$-algebra instantiation and non-vacuity verification for
Definitions 1–4, Propositions `\ref{arrangement}` and `\ref{slices}`, and Corollary
`\ref{additivity}` in `main.tex` (`arXiv:2105.02355v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02355

open CategoryTheory

universe u

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-- The non-commutative Artin $k$-algebra of $2 \times 2$ upper-triangular matrices over a field
$k$. -/
abbrev UpperTriangularTwo (k : Type u) [Field k] : Type u :=
  ↥(Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2))

/-- The $2 \times 2$ upper-triangular matrix algebra over a field $k$ is left Artinian. -/
instance instIsArtinianRingUpperTriangularTwo (k : Type u) [Field k] :
    IsArtinianRing (UpperTriangularTwo k) := by
  have : IsArtinian k (UpperTriangularTwo k) := isArtinian_of_fg_of_artinian'
  exact isArtinian_of_tower k inferInstance

private theorem mem_upperTriangularTwo_iff {k : Type u} [Field k]
    {A : Matrix (Fin 2) (Fin 2) k} :
    A ∈ Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2) ↔ A 1 0 = 0 := by
  rw [Matrix.mem_blockTriangularSubalgebra]
  refine ⟨fun h => h (show id (0 : Fin 2) < id 1 by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact absurd hij (by decide)
  · exact h
  · exact absurd hij (lt_irrefl _)

private def e00 (k : Type u) [Field k] : UpperTriangularTwo k :=
  ⟨Matrix.single 0 0 1, mem_upperTriangularTwo_iff.mpr (by simp)⟩

private def e01 (k : Type u) [Field k] : UpperTriangularTwo k :=
  ⟨Matrix.single 0 1 1, mem_upperTriangularTwo_iff.mpr (by simp)⟩

private def e11 (k : Type u) [Field k] : UpperTriangularTwo k :=
  ⟨Matrix.single 1 1 1, mem_upperTriangularTwo_iff.mpr (by simp)⟩

/-- `UpperTriangularTwo k` is non-commutative for every field $k$. -/
theorem exists_mul_ne_mul_upperTriangularTwo (k : Type u) [Field k] :
    ∃ a b : UpperTriangularTwo k, a * b ≠ b * a := by
  refine ⟨e00 k, e01 k, fun h => ?_⟩
  have h01 : ((e00 k * e01 k).1 : Matrix (Fin 2) (Fin 2) k) 0 1 =
      ((e01 k * e00 k).1 : Matrix (Fin 2) (Fin 2) k) 0 1 :=
    congrArg (fun x : UpperTriangularTwo k => x.1 0 1) h
  change (e00 k * e01 k).1 0 1 = (e01 k * e00 k).1 0 1 at h01
  have hL : (e00 k * e01 k).1 0 1 = 1 := by
    change ((e00 k).1 * (e01 k).1) 0 1 = 1
    simp [e00, e01, Matrix.mul_apply]
  have hR : (e01 k * e00 k).1 0 1 = 0 := by
    change ((e01 k).1 * (e00 k).1) 0 1 = 0
    simp [e00, e01, Matrix.mul_apply]
  exact one_ne_zero (hL.symm.trans (h01.trans hR))

private theorem diag_mul {k : Type u} [Field k] (a b : UpperTriangularTwo k) (i : Fin 2) :
    (a * b).1 i i = a.1 i i * b.1 i i := by
  have ha : a.1 1 0 = 0 := mem_upperTriangularTwo_iff.mp a.2
  have hb : b.1 1 0 = 0 := mem_upperTriangularTwo_iff.mp b.2
  change (a.1 * b.1) i i = a.1 i i * b.1 i i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private theorem offDiag_mul {k : Type u} [Field k] (a b : UpperTriangularTwo k) :
    (a * b).1 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 * b.1 1 1 := by
  change (a.1 * b.1) 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 * b.1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Simple modules $\Delta_0, \Delta_1$ and indecomposable projective $P_1$ -/

@[ext]
private structure SimpleAt (i : Fin 2) (k : Type u) : Type u where
  val : k

private instance {i : Fin 2} {k : Type u} [Field k] : Zero (SimpleAt i k) := ⟨⟨0⟩⟩
private instance {i : Fin 2} {k : Type u} [Field k] : Add (SimpleAt i k) :=
  ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance {i : Fin 2} {k : Type u} [Field k] : Neg (SimpleAt i k) := ⟨fun x => ⟨-x.val⟩⟩
private instance {i : Fin 2} {k : Type u} [Field k] : Sub (SimpleAt i k) :=
  ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance {i : Fin 2} {k : Type u} [Field k] : SMul ℕ (SimpleAt i k) :=
  ⟨fun n x => ⟨n • x.val⟩⟩
private instance {i : Fin 2} {k : Type u} [Field k] : SMul ℤ (SimpleAt i k) :=
  ⟨fun z x => ⟨z • x.val⟩⟩

private instance {i : Fin 2} {k : Type u} [Field k] : AddCommGroup (SimpleAt i k) :=
  Function.Injective.addCommGroup SimpleAt.val (fun _ _ => SimpleAt.ext) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance {i : Fin 2} {k : Type u} [Field k] :
    SMul (UpperTriangularTwo k) (SimpleAt i k) :=
  ⟨fun a x => ⟨a.1 i i * x.val⟩⟩

private instance {i : Fin 2} {k : Type u} [Field k] :
    Module (UpperTriangularTwo k) (SimpleAt i k) where
  one_smul x := SimpleAt.ext (by
    change (1 : Matrix (Fin 2) (Fin 2) k) i i * x.val = x.val
    simp)
  mul_smul a b x := SimpleAt.ext (by
    change (a * b).1 i i * x.val = a.1 i i * (b.1 i i * x.val)
    rw [diag_mul, mul_assoc])
  smul_zero a := SimpleAt.ext (mul_zero _)
  smul_add a x y := SimpleAt.ext (mul_add _ _ _)
  add_smul a b x := SimpleAt.ext (add_mul _ _ _)
  zero_smul x := SimpleAt.ext (zero_mul _)

private def projSimple (i : Fin 2) (k : Type u) [Field k] :
    UpperTriangularTwo k →ₗ[UpperTriangularTwo k] SimpleAt i k where
  toFun a := ⟨a.1 i i⟩
  map_add' _ _ := rfl
  map_smul' r a := SimpleAt.ext (diag_mul r a i)

private theorem projSimple_surjective (i : Fin 2) (k : Type u) [Field k] :
    Function.Surjective (projSimple i k) := fun x =>
  ⟨algebraMap k (UpperTriangularTwo k) x.val, SimpleAt.ext (by
    change (algebraMap k (UpperTriangularTwo k) x.val).1 i i = x.val
    rw [Algebra.algebraMap_eq_smul_one]
    simp)⟩

private instance {i : Fin 2} {k : Type u} [Field k] :
    Module.Finite (UpperTriangularTwo k) (SimpleAt i k) :=
  Module.Finite.of_surjective (projSimple i k) (projSimple_surjective i k)

@[ext]
private structure ColTwo (k : Type u) : Type u where
  fst : k
  snd : k

private instance {k : Type u} [Field k] : Zero (ColTwo k) := ⟨⟨0, 0⟩⟩
private instance {k : Type u} [Field k] : Add (ColTwo k) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance {k : Type u} [Field k] : Neg (ColTwo k) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance {k : Type u} [Field k] : Sub (ColTwo k) :=
  ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance {k : Type u} [Field k] : SMul ℕ (ColTwo k) :=
  ⟨fun n x => ⟨n • x.fst, n • x.snd⟩⟩
private instance {k : Type u} [Field k] : SMul ℤ (ColTwo k) :=
  ⟨fun z x => ⟨z • x.fst, z • x.snd⟩⟩

private instance {k : Type u} [Field k] : AddCommGroup (ColTwo k) :=
  Function.Injective.addCommGroup (fun v : ColTwo k => (v.fst, v.snd))
    (fun _ _ h => ColTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance {k : Type u} [Field k] :
    SMul (UpperTriangularTwo k) (ColTwo k) :=
  ⟨fun a v => ⟨a.1 0 0 * v.fst + a.1 0 1 * v.snd, a.1 1 1 * v.snd⟩⟩

private theorem colTwo_zero_def {k : Type u} [Field k] :
    (0 : ColTwo k) = ⟨0, 0⟩ := rfl

private theorem colTwo_add_def {k : Type u} [Field k] (x y : ColTwo k) :
    x + y = ⟨x.fst + y.fst, x.snd + y.snd⟩ := rfl

private theorem colTwo_smul_def {k : Type u} [Field k] (a : UpperTriangularTwo k) (v : ColTwo k) :
    a • v = ⟨a.1 0 0 * v.fst + a.1 0 1 * v.snd, a.1 1 1 * v.snd⟩ := rfl

private instance {k : Type u} [Field k] :
    Module (UpperTriangularTwo k) (ColTwo k) where
  one_smul v := ColTwo.ext
    (by rw [colTwo_smul_def]; change (1 : Matrix (Fin 2) (Fin 2) k) 0 0 * v.fst +
          (1 : Matrix (Fin 2) (Fin 2) k) 0 1 * v.snd = v.fst; simp)
    (by rw [colTwo_smul_def]; change (1 : Matrix (Fin 2) (Fin 2) k) 1 1 * v.snd = v.snd; simp)
  mul_smul a b v := ColTwo.ext
    (by
      simp only [colTwo_smul_def]
      rw [diag_mul, offDiag_mul]
      ring)
    (by
      simp only [colTwo_smul_def]
      rw [diag_mul, mul_assoc])
  smul_zero a := ColTwo.ext
    (by simp only [colTwo_smul_def, colTwo_zero_def]; ring)
    (by simp only [colTwo_smul_def, colTwo_zero_def]; ring)
  smul_add a x y := ColTwo.ext
    (by simp only [colTwo_smul_def, colTwo_add_def]; ring)
    (by simp only [colTwo_smul_def, colTwo_add_def]; ring)
  add_smul a b x := ColTwo.ext
    (by
      simp only [colTwo_smul_def, colTwo_add_def]
      change (a.1 0 0 + b.1 0 0) * x.fst + (a.1 0 1 + b.1 0 1) * x.snd = _
      ring)
    (by
      simp only [colTwo_smul_def, colTwo_add_def]
      change (a.1 1 1 + b.1 1 1) * x.snd = _
      ring)
  zero_smul x := ColTwo.ext
    (by simp only [colTwo_smul_def, colTwo_zero_def]; change 0 * x.fst + 0 * x.snd = 0; ring)
    (by simp only [colTwo_smul_def, colTwo_zero_def]; change 0 * x.snd = 0; ring)

private def projCol (k : Type u) [Field k] :
    UpperTriangularTwo k →ₗ[UpperTriangularTwo k] ColTwo k where
  toFun a := ⟨a.1 0 1, a.1 1 1⟩
  map_add' _ _ := rfl
  map_smul' r a := ColTwo.ext (offDiag_mul r a) (diag_mul r a 1)

private def sectCol (k : Type u) [Field k] :
    ColTwo k →ₗ[UpperTriangularTwo k] UpperTriangularTwo k where
  toFun v := v.fst • e01 k + v.snd • e11 k
  map_add' x y := by
    rw [colTwo_add_def]
    dsimp only
    rw [add_smul, add_smul]
    abel
  map_smul' r v := by
    apply Subtype.ext
    ext i j
    have hr : r.1 1 0 = 0 := mem_upperTriangularTwo_iff.mp r.2
    rw [colTwo_smul_def]
    change ((r.1 0 0 * v.fst + r.1 0 1 * v.snd) • (e01 k).1 +
        (r.1 1 1 * v.snd) • (e11 k).1) i j =
      (r.1 * (v.fst • (e01 k).1 + v.snd • (e11 k).1)) i j
    fin_cases i <;> fin_cases j <;>
      simp [e01, e11, Matrix.mul_apply, Fin.sum_univ_two, hr]

private theorem projCol_sectCol {k : Type u} [Field k] (v : ColTwo k) :
    projCol k (sectCol k v) = v := by
  ext
  · change (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 1 = v.fst
    simp [e01, e11]
  · change (v.fst • (e01 k).1 + v.snd • (e11 k).1) 1 1 = v.snd
    simp [e01, e11]

private instance {k : Type u} [Field k] :
    Module.Finite (UpperTriangularTwo k) (ColTwo k) :=
  Module.Finite.of_surjective (projCol k) fun v => ⟨sectCol k v, projCol_sectCol v⟩

private def sectSimple0 (k : Type u) [Field k] :
    SimpleAt 0 k →ₗ[UpperTriangularTwo k] UpperTriangularTwo k where
  toFun x := x.val • e00 k
  map_add' x y := add_smul x.val y.val (e00 k)
  map_smul' r x := by
    apply Subtype.ext
    ext i j
    have hr : r.1 1 0 = 0 := mem_upperTriangularTwo_iff.mp r.2
    change ((r.1 0 0 * x.val) • (e00 k).1) i j = (r.1 * (x.val • (e00 k).1)) i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, Matrix.mul_apply, Fin.sum_univ_two, hr]

private theorem projSimple0_sectSimple0 {k : Type u} [Field k] (x : SimpleAt 0 k) :
    projSimple 0 k (sectSimple0 k x) = x :=
  SimpleAt.ext (by change (x.val • (e00 k).1) 0 0 = x.val; simp [e00])

/-- The 2-dimensional indecomposable projective module $P_1 \cong \Lambda e_{11}$ over
`UpperTriangularTwo k`. -/
def upperTriangularProj (k : Type u) [Field k] : FGModuleCat.{u} (UpperTriangularTwo k) :=
  FGModuleCat.of (UpperTriangularTwo k) (ColTwo k)

/-- The standard module family $\Delta : \mathrm{Fin}\;2 \to \mathrm{FGModuleCat}\;\Lambda$ over
`UpperTriangularTwo k`, where $\Delta_0$ and $\Delta_1$ are the two non-isomorphic simple
modules corresponding to vertices $1$ and $0$. -/
def upperTriangularDelta (k : Type u) [Field k] :
    Fin 2 → FGModuleCat.{u} (UpperTriangularTwo k)
  | 0 => FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)
  | 1 => FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)

private theorem simpleAt_eq_smul {i : Fin 2} {k : Type u} [Field k] (x : SimpleAt i k) :
    x = algebraMap k (UpperTriangularTwo k) x.val • (⟨1⟩ : SimpleAt i k) :=
  SimpleAt.ext (by
    change x.val = (algebraMap k (UpperTriangularTwo k) x.val).1 i i * 1
    rw [Algebra.algebraMap_eq_smul_one]
    simp)

private theorem indecomposable_simpleAt (i : Fin 2) (k : Type u) [Field k] :
    Indecomposable (FGModuleCat.of (UpperTriangularTwo k) (SimpleAt i k)) := by
  let X := FGModuleCat.of (UpperTriangularTwo k) (SimpleAt i k)
  let oneX : SimpleAt i k := ⟨1⟩
  let φ : (X ⟶ X) → k := fun f => (f.hom.hom oneX).val
  refine TauCeti.indecomposable_of_injective_of_isLocalRing φ ?_ rfl rfl ?_
  · intro f g hfg
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [simpleAt_eq_smul x, map_smul, map_smul, simpleAt_eq_smul (f.hom.hom oneX),
      simpleAt_eq_smul (g.hom.hom oneX)]
    change algebraMap k (UpperTriangularTwo k) x.val •
        (algebraMap k (UpperTriangularTwo k) (φ f) • oneX) =
      algebraMap k (UpperTriangularTwo k) x.val •
        (algebraMap k (UpperTriangularTwo k) (φ g) • oneX)
    rw [hfg]
  · intro f
    change (f.hom.hom (f.hom.hom oneX)).val = φ f * φ f
    conv_lhs => rw [simpleAt_eq_smul (f.hom.hom oneX), map_smul]
    change ((algebraMap k (UpperTriangularTwo k) (φ f)).1 i i * (f.hom.hom oneX).val) =
      φ f * φ f
    rw [Algebra.algebraMap_eq_smul_one]
    simp [φ]

/-- The projective module `upperTriangularProj k` over `UpperTriangularTwo k` is indecomposable. -/
theorem indecomposable_upperTriangularProj (k : Type u) [Field k] :
    Indecomposable (upperTriangularProj k) := by
  change Indecomposable (FGModuleCat.of (UpperTriangularTwo k) (ColTwo k))
  let X := FGModuleCat.of (UpperTriangularTwo k) (ColTwo k)
  let g₁ : ColTwo k := ⟨0, 1⟩
  let φ : (X ⟶ X) → k := fun f => (f.hom.hom g₁).snd
  have he11_g₁ : e11 k • g₁ = g₁ := ColTwo.ext
    (by change (e11 k).1 0 0 * 0 + (e11 k).1 0 1 * 1 = 0; simp [e11])
    (by change (e11 k).1 1 1 * 1 = 1; simp [e11])
  have he11_any : ∀ v : ColTwo k,
      e11 k • v = algebraMap k (UpperTriangularTwo k) v.snd • g₁ := fun v =>
    ColTwo.ext
      (by
        change (e11 k).1 0 0 * v.fst + (e11 k).1 0 1 * v.snd =
          (algebraMap k (UpperTriangularTwo k) v.snd).1 0 0 * 0 +
            (algebraMap k (UpperTriangularTwo k) v.snd).1 0 1 * 1
        rw [Algebra.algebraMap_eq_smul_one]
        simp [e11])
      (by
        change (e11 k).1 1 1 * v.snd =
          (algebraMap k (UpperTriangularTwo k) v.snd).1 1 1 * 1
        rw [Algebra.algebraMap_eq_smul_one]
        simp [e11])
  have hgen : ∀ f : X ⟶ X,
      f.hom.hom g₁ = algebraMap k (UpperTriangularTwo k) (φ f) • g₁ := fun f =>
    calc
      f.hom.hom g₁ = f.hom.hom (e11 k • g₁) := by rw [he11_g₁]
      _ = e11 k • f.hom.hom g₁ := f.hom.hom.map_smul _ _
      _ = algebraMap k (UpperTriangularTwo k) (φ f) • g₁ := he11_any _
  have hv_eq : ∀ v : ColTwo k, v = sectCol k v • g₁ := fun v =>
    ColTwo.ext
      (by
        change v.fst = (sectCol k v).1 0 0 * 0 + (sectCol k v).1 0 1 * 1
        change v.fst = (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 0 * 0 +
          (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 1 * 1
        simp [e01, e11])
      (by
        change v.snd = (sectCol k v).1 1 1 * 1
        change v.snd = (v.fst • (e01 k).1 + v.snd • (e11 k).1) 1 1 * 1
        simp [e01, e11])
  refine TauCeti.indecomposable_of_injective_of_isLocalRing φ ?_ rfl rfl ?_
  · intro f g hfg
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rw [hv_eq v, map_smul, map_smul, hgen f, hgen g, hfg]
  · intro f
    change (f.hom.hom (f.hom.hom g₁)).snd = φ f * φ f
    rw [hgen f, map_smul, hgen f, ← mul_smul, ← map_mul]
    change ((algebraMap k (UpperTriangularTwo k) (φ f * φ f)).1 1 1 * 1) = φ f * φ f
    rw [Algebra.algebraMap_eq_smul_one]
    simp

private theorem subsingleton_hom_simpleAt {i j : Fin 2} (hij : i ≠ j) (k : Type u) [Field k] :
    Subsingleton (FGModuleCat.of (UpperTriangularTwo k) (SimpleAt i k) ⟶
      FGModuleCat.of (UpperTriangularTwo k) (SimpleAt j k)) := by
  refine subsingleton_of_forall_eq 0 fun f => FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  let ei : UpperTriangularTwo k :=
    ⟨Matrix.single i i 1, mem_upperTriangularTwo_iff.mpr (by fin_cases i <;> simp)⟩
  have hei_i : ei • (⟨1⟩ : SimpleAt i k) = ⟨1⟩ :=
    SimpleAt.ext (by change (Matrix.single i i (1 : k)) i i * 1 = 1; simp)
  have hei_j : ∀ y : SimpleAt j k, ei • y = 0 := fun y =>
    SimpleAt.ext (by
      change (Matrix.single i i (1 : k)) j j * y.val = 0
      simp [hij])
  have hf1 : f.hom.hom ⟨1⟩ = 0 := by
    calc
      f.hom.hom ⟨1⟩ = f.hom.hom (ei • ⟨1⟩) := by rw [hei_i]
      _ = ei • f.hom.hom ⟨1⟩ := f.hom.hom.map_smul _ _
      _ = 0 := hei_j _
  rw [simpleAt_eq_smul x, map_smul, hf1, smul_zero]
  rfl

private theorem subsingleton_hom_colTwo_simple0 (k : Type u) [Field k] :
    Subsingleton (ColTwo k →ₗ[UpperTriangularTwo k] SimpleAt 0 k) := by
  refine subsingleton_of_forall_eq 0 fun f => LinearMap.ext fun v => ?_
  let g₁ : ColTwo k := ⟨0, 1⟩
  have hv : v = sectCol k v • g₁ := ColTwo.ext
    (by
      change v.fst = (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 0 * 0 +
        (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 1 * 1
      simp [e01, e11])
    (by
      change v.snd = (v.fst • (e01 k).1 + v.snd • (e11 k).1) 1 1 * 1
      simp [e01, e11])
  have hsect0 : (sectCol k v).1 0 0 = 0 := by
    change (v.fst • (e01 k).1 + v.snd • (e11 k).1) 0 0 = 0
    simp [e01, e11]
  rw [hv, map_smul]
  exact SimpleAt.ext (by
    change (sectCol k v).1 0 0 * (f g₁).val = 0
    rw [hsect0, zero_mul])

private theorem projective_simple0 (k : Type u) [Field k] :
    Projective (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)) := by
  let Λ := UpperTriangularTwo k
  have : Projective (ModuleCat.of Λ Λ) :=
    (IsProjective.iff_projective (R := Λ) Λ).mp inferInstance
  let r : Retract (ModuleCat.of Λ (SimpleAt 0 k)) (ModuleCat.of Λ Λ) :=
    { i := ModuleCat.ofHom (sectSimple0 k)
      r := ModuleCat.ofHom (projSimple 0 k)
      retract := ModuleCat.hom_ext (LinearMap.ext projSimple0_sectSimple0) }
  exact r.projective

private theorem projective_colTwo (k : Type u) [Field k] :
    Projective (ModuleCat.of (UpperTriangularTwo k) (ColTwo k)) := by
  let Λ := UpperTriangularTwo k
  have : Projective (ModuleCat.of Λ Λ) :=
    (IsProjective.iff_projective (R := Λ) Λ).mp inferInstance
  let r : Retract (ModuleCat.of Λ (ColTwo k)) (ModuleCat.of Λ Λ) :=
    { i := ModuleCat.ofHom (sectCol k)
      r := ModuleCat.ofHom (projCol k)
      retract := ModuleCat.hom_ext (LinearMap.ext projCol_sectCol) }
  exact r.projective

private def inclSimple0 (k : Type u) [Field k] :
    SimpleAt 0 k →ₗ[UpperTriangularTwo k] ColTwo k where
  toFun x := ⟨x.val, 0⟩
  map_add' x y := ColTwo.ext rfl (add_zero 0).symm
  map_smul' r x := ColTwo.ext
    (by change r.1 0 0 * x.val = r.1 0 0 * x.val + r.1 0 1 * 0; ring)
    (by change 0 = r.1 1 1 * 0; ring)

private def quotSimple1 (k : Type u) [Field k] :
    ColTwo k →ₗ[UpperTriangularTwo k] SimpleAt 1 k where
  toFun v := ⟨v.snd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inclSimple0_injective (k : Type u) [Field k] :
    Function.Injective (inclSimple0 k) :=
  fun _ _ h => SimpleAt.ext (congrArg ColTwo.fst h)

private theorem quotSimple1_surjective (k : Type u) [Field k] :
    Function.Surjective (quotSimple1 k) :=
  fun y => ⟨⟨0, y.val⟩, SimpleAt.ext rfl⟩

private theorem exact_inclSimple0_quotSimple1 (k : Type u) [Field k] :
    Function.Exact (inclSimple0 k) (quotSimple1 k) := by
  intro v
  rw [Set.mem_range]
  refine ⟨fun hv => ⟨⟨v.fst⟩, ColTwo.ext rfl (congrArg SimpleAt.val hv).symm⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact SimpleAt.ext rfl

private def projSeqShortComplex (k : Type u) [Field k] :
    ShortComplex (ModuleCat.{u} (UpperTriangularTwo k)) :=
  ShortComplex.mk
    (ModuleCat.ofHom (inclSimple0 k))
    (ModuleCat.ofHom (quotSimple1 k))
    (ModuleCat.hom_ext (exact_inclSimple0_quotSimple1 k).linearMap_comp_eq_zero)

private theorem projSeqShortComplex_shortExact (k : Type u) [Field k] :
    (projSeqShortComplex k).ShortExact :=
  ModuleCat.shortComplex_shortExact (projSeqShortComplex k)
    (exact_inclSimple0_quotSimple1 k)
    (inclSimple0_injective k)
    (quotSimple1_surjective k)

private theorem subsingleton_ext_of_projective_left {Λ : Type u} [Ring Λ]
    (X Y : ModuleCat.{u} Λ) [Projective X] :
    Subsingleton (CategoryTheory.Abelian.Ext.{u} X Y 1) := by
  let Z : ModuleCat.{u} Λ := ModuleCat.of Λ PUnit
  let zMap : Z →ₗ[Λ] X := 0
  let S : ShortComplex (ModuleCat.{u} Λ) :=
    ShortComplex.mk (ModuleCat.ofHom zMap) (ModuleCat.ofHom LinearMap.id)
      (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  have hS : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S
      (fun x => ⟨fun hx => ⟨PUnit.unit, (hx : x = 0).symm⟩, fun ⟨_, h⟩ => h.symm⟩)
      (fun a b _ => Subsingleton.elim a b)
      Function.surjective_id
  have : Projective S.X₂ := ‹Projective X›
  refine subsingleton_of_forall_eq 0 fun x =>
    hS.ext_eq_zero_of_exists_f_comp_eq (fun φ => ⟨0, ?_⟩) x
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  have hz : z = 0 := Subsingleton.elim z 0
  rw [hz]
  exact (φ.hom.map_zero).symm

private theorem subsingleton_ext_simple1_self (k : Type u) [Field k] :
    Subsingleton (CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k))
      (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)) 1) := by
  have hS := projSeqShortComplex_shortExact k
  have : Projective (projSeqShortComplex k).X₂ := projective_colTwo k
  refine subsingleton_of_forall_eq 0 fun x =>
    hS.ext_eq_zero_of_exists_f_comp_eq (fun φ => ⟨0, ?_⟩) x
  let φ' : SimpleAt 0 k →ₗ[UpperTriangularTwo k] SimpleAt 1 k := φ.hom
  have h0 : FGModuleCat.ofHom φ' =
      (0 : FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) ⟶
        FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)) :=
    @Subsingleton.elim _ (subsingleton_hom_simpleAt (by decide) k) _ 0
  exact Limits.comp_zero.trans (ModuleCat.hom_ext (congrArg (fun ψ :
    FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) ⟶
      FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k) => ψ.hom.hom) h0.symm))

/-- The family `upperTriangularDelta k` over `UpperTriangularTwo k` indexed by `Fin 2` ($0 < 1$)
forms a homological system. -/
instance instIsHomologicalSystemUpperTriangularTwo (k : Type u) [Field k] :
    IsHomologicalSystem (Fin 2) (upperTriangularDelta k) where
  indecomposable
    | ⟨0, _⟩ => indecomposable_simpleAt 1 k
    | ⟨1, _⟩ => indecomposable_simpleAt 0 k
  pairwise_noniso := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hne
    interval_cases a <;> interval_cases b
    · exact absurd rfl hne
    · refine ⟨fun iso => ?_⟩
      change FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k) ≅
        FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) at iso
      have h0 : iso.hom = 0 :=
        @Subsingleton.elim _ (subsingleton_hom_simpleAt (by decide) k) _ 0
      have hid : 𝟙 (FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)) = 0 := by
        rw [← iso.hom_inv_id, h0, Limits.zero_comp]
      exact (indecomposable_simpleAt 1 k).1 ((Limits.IsZero.iff_id_eq_zero _).mpr hid)
    · refine ⟨fun iso => ?_⟩
      change FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) ≅
        FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k) at iso
      have h0 : iso.hom = 0 :=
        @Subsingleton.elim _ (subsingleton_hom_simpleAt (by decide) k) _ 0
      have hid : 𝟙 (FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)) = 0 := by
        rw [← iso.hom_inv_id, h0, Limits.zero_comp]
      exact (indecomposable_simpleAt 0 k).1 ((Limits.IsZero.iff_id_eq_zero _).mpr hid)
    · exact absurd rfl hne
  hom_le := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hnt
    interval_cases a <;> interval_cases b
    · exact le_rfl
    · exact Fin.zero_le 1
    · change Nontrivial (FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) ⟶
        FGModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)) at hnt
      exact absurd (subsingleton_hom_simpleAt (by decide) k)
        (not_subsingleton_iff_nontrivial.mpr hnt)
    · exact le_rfl
  ext_lt := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hnt
    interval_cases a <;> interval_cases b
    · exact absurd (subsingleton_ext_simple1_self k)
        (not_subsingleton_iff_nontrivial.mpr hnt)
    · exact ⟨Fin.zero_le 1, by simp⟩
    · have : Projective (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)) :=
        projective_simple0 k
      exact absurd (subsingleton_ext_of_projective_left
        (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k))
        (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k)))
        (not_subsingleton_iff_nontrivial.mpr hnt)
    · have : Projective (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)) :=
        projective_simple0 k
      exact absurd (subsingleton_ext_of_projective_left
        (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k))
        (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)))
        (not_subsingleton_iff_nontrivial.mpr hnt)

/-- Non-vanishing of $\mathrm{Ext}^1_\Lambda(\Delta_0, \Delta_1)$ over `UpperTriangularTwo k`,
witnessing that the extension condition HS4 of `IsHomologicalSystem` is non-vacuously inhabited. -/
theorem nontrivial_ext_upperTriangularDelta (k : Type u) [Field k] :
    Nontrivial (CategoryTheory.Abelian.Ext.{u}
      (upperTriangularDelta k 0).obj (upperTriangularDelta k 1).obj 1) := by
  change Nontrivial (CategoryTheory.Abelian.Ext.{u}
    (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 1 k))
    (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)) 1)
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hS := projSeqShortComplex_shortExact k
  obtain ⟨g, hg⟩ := hS.exists_f_comp_eq_of_ext_eq_zero
    (fun x => @Subsingleton.elim _ hsub x 0)
    (𝟙 (ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k)))
  have hg0 : g.hom = 0 := @Subsingleton.elim _ (subsingleton_hom_colTwo_simple0 k) g.hom 0
  have happ : ((ModuleCat.ofHom (inclSimple0 k) ≫ g).hom ⟨1⟩).val = 1 :=
    congrArg (fun φ :
      ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) ⟶
        ModuleCat.of (UpperTriangularTwo k) (SimpleAt 0 k) => (φ.hom ⟨1⟩).val) hg
  change (g.hom (inclSimple0 k ⟨1⟩)).val = 1 at happ
  rw [hg0] at happ
  exact one_ne_zero happ.symm

private noncomputable def deltaFiltrationSingleton (k : Type u) [Field k] (ω : Fin 2) :
    DeltaFiltration (upperTriangularDelta k) (upperTriangularDelta k ω) where
  length := 1
  step := fun i => if i.1 = 0 then ⊥ else ⊤
  step_zero := rfl
  step_last := rfl
  strictMono := fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · have := IsHomologicalSystem.nontrivial (Δ := upperTriangularDelta k) ω
      exact bot_lt_top
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  quot_iso := fun i => by
    fin_cases i
    exact ⟨ω, ⟨(Submodule.quotEquivOfEqBot _ (by simp)).trans Submodule.topEquiv⟩⟩

/-- The indecomposable projective module `upperTriangularProj k` belongs to
$\mathfrak{F}(\Delta)$. -/
theorem isDeltaFiltered_upperTriangularProj (k : Type u) [Field k] :
    IsDeltaFiltered (upperTriangularDelta k) (upperTriangularProj k) :=
  isDeltaFiltered_of_shortExact (Δ := upperTriangularDelta k)
    (L := upperTriangularDelta k 1) (M := upperTriangularProj k) (N := upperTriangularDelta k 0)
    IsHomologicalSystem.indecomposable
    (inclSimple0_injective k)
    (quotSimple1_surjective k)
    (exact_inclSimple0_quotSimple1 k)
    ⟨deltaFiltrationSingleton k 1⟩
    ⟨deltaFiltrationSingleton k 0⟩

/-- The $\Delta$-length of the indecomposable projective module `upperTriangularProj k` is $2$. -/
theorem deltaLength_upperTriangularProj (k : Type u) [Field k] :
    deltaLength (upperTriangularDelta k) (upperTriangularProj k)
      (isDeltaFiltered_upperTriangularProj k) = 2 := by
  let F₁ := deltaFiltrationSingleton k 1
  let F₀ := deltaFiltrationSingleton k 0
  have hadd := deltaLength_eq_add_of_exact (Δ := upperTriangularDelta k)
    (L := upperTriangularDelta k 1) (M := upperTriangularProj k) (N := upperTriangularDelta k 0)
    (inclSimple0_injective k)
    (quotSimple1_surjective k)
    (exact_inclSimple0_quotSimple1 k)
    ⟨F₁⟩ ⟨F₀⟩ (isDeltaFiltered_upperTriangularProj k)
  rw [hadd, ← deltaFiltration_length_eq_deltaLength F₁ ⟨F₁⟩,
    ← deltaFiltration_length_eq_deltaLength F₀ ⟨F₀⟩]
  rfl

end Papers.arxiv_2105_02355
