module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.LinearAlgebra.Alternating.Basis
public import Papers.arxiv_2108_10199.AnchoredBundle
public import Papers.arxiv_2108_10199.BianchiAndCartan
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Graded Commutative Algebra of `E`-Forms `Ω(E)`

Formalizes the graded commutative algebra `Ω(E) = ⨁_{p = 0}^{rank(E)} Ω^p(E)` from Section 3 of
`arXiv:2108.10199` (`main.tex:1146`):

1. **Fiberwise representation & top-degree vanishing**: `pointwiseEForm` represents any
   `E`-`p`-form pointwise as an alternating form on `V x`, and `eForm_eq_zero_of_finrank_lt` proves
   `Ω^p(E) = 0` for `p > rank(E)` via `AlternatingMap.eq_zero_of_finrank_lt`.
2. **Graded commutative algebra `EFormAlgebra`**: equips `⨁ p : ℕ, EForm I F V p` with
   `DirectSum.GRing`, `DirectSum.GAlgebra ℝ`, the `ℤ`-grading `eFormGrading` via
   `TauCeti.Graded.extendByZero`, vanishing graded commutator
   `TauCeti.gradedCommutator (eFormGrading I F V) = 0`, and the bounded direct-sum equivalence
   `eFormAlgebraBoundedEquiv : (⨁ p : Fin (rank(E) + 1), Ω^p(E)) ≃ₗ[ℝ] Ω(E)`.

## Source correspondence
* `main.tex` (`arXiv:2108.10199`, Section 3, line 1146).

## Formalization notes
None.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module TauCeti
open scoped ContDiff DirectSum

namespace Papers.arxiv_2108_10199

/-! ### 1. Pointwise `E`-forms and vanishing above bundle rank -/

section PointwiseEForms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (I F) in
private def repSection {x : M} (v : V x) : Cₛ^∞⟮I; F, V⟯ :=
  ⟨(FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose,
    (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.1⟩

variable (I F) in
omit [FiniteDimensional ℝ F] in
private lemma repSection_apply {x : M} (v : V x) :
    repSection I F (V := V) v x = v :=
  (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.2

/-- Fiberwise alternating `p`-form `V x [⋀^Fin p]→ₗ[ℝ] ℝ` induced by `Ω : EForm I F V p` at `x`.
-/
def pointwiseEForm {p : ℕ} (Ω : EForm I F V p) (x : M) : V x [⋀^Fin p]→ₗ[ℝ] ℝ where
  toFun v := Ω (fun i ↦ repSection I F (v i)) x
  map_update_add' v i a b := by
    obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
    have hs : Ω (fun j ↦ repSection I F (Function.update v i (a + b) j)) x =
        Ω (Function.update (fun j ↦ repSection I F (v j)) i
          (repSection I F a + repSection I F b)) x := by
      refine eForm_eq_of_section_eq Ω fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp [repSection_apply]
      · simp [Function.update_of_ne hji]
    rw [hs, Ω.map_update_add, ContMDiffMap.coe_add, Pi.add_apply]
    have h1 : Ω (Function.update (fun j ↦ repSection I F (v j)) i (repSection I F a)) x =
        Ω (fun j ↦ repSection I F (Function.update v i a j)) x :=
      eForm_eq_of_section_eq Ω fun j ↦ by
        by_cases hji : j = i <;> simp [Function.update, hji]
    have h2 : Ω (Function.update (fun j ↦ repSection I F (v j)) i (repSection I F b)) x =
        Ω (fun j ↦ repSection I F (Function.update v i b j)) x :=
      eForm_eq_of_section_eq Ω fun j ↦ by
        by_cases hji : j = i <;> simp [Function.update, hji]
    rw [h1, h2]
  map_update_smul' v i c a := by
    obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
    let cf : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c
    have hs : Ω (fun j ↦ repSection I F (Function.update v i (c • a) j)) x =
        Ω (Function.update (fun j ↦ repSection I F (v j)) i (cf • repSection I F a)) x := by
      refine eForm_eq_of_section_eq Ω fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp [cf, repSection_apply]; rfl
      · simp [Function.update_of_ne hji]
    rw [hs, Ω.map_update_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
    have h1 : Ω (Function.update (fun j ↦ repSection I F (v j)) i (repSection I F a)) x =
        Ω (fun j ↦ repSection I F (Function.update v i a j)) x :=
      eForm_eq_of_section_eq Ω fun j ↦ by
        by_cases hji : j = i <;> simp [Function.update, hji]
    rw [h1]; rfl
  map_eq_zero_of_eq' v i j hv hij := by
    classical
    let s : Fin p → Cₛ^∞⟮I; F, V⟯ :=
      fun k ↦ if k = j then repSection I F (v i) else repSection I F (v k)
    have hs : Ω (fun k ↦ repSection I F (v k)) x = Ω s x := by
      refine eForm_eq_of_section_eq Ω fun k ↦ ?_
      dsimp only [s]
      split_ifs with hkj
      · rw [hkj, ← hv]
      · rfl
    have heq : s i = s j := by simp [s]
    rw [hs, Ω.map_eq_zero_of_eq s heq hij]
    simp

@[simp]
theorem pointwiseEForm_apply {p : ℕ} (Ω : EForm I F V p)
    (v : Fin p → Cₛ^∞⟮I; F, V⟯) (x : M) :
    pointwiseEForm Ω x (fun i ↦ v i x) = Ω v x := by
  rw [pointwiseEForm]
  dsimp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk]
  exact eForm_eq_of_section_eq Ω fun i ↦ repSection_apply I F (v i x)

/-- Vanishing of `E`-forms above the bundle rank (`main.tex:1146`): `Ω^p(E) = 0` for `p > rank(E)`.
-/
theorem eForm_eq_zero_of_finrank_lt {p : ℕ} (hp : Module.finrank ℝ F < p)
    (Ω : EForm I F V p) : Ω = 0 := by
  ext v x
  rw [← pointwiseEForm_apply]
  let eVx := (trivializationAt F V x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F V x)
  have : Module.Finite ℝ (V x) := Module.Finite.equiv eVx.symm
  have hfin : Module.finrank ℝ (V x) = Module.finrank ℝ F := eVx.finrank_eq
  have hzero : pointwiseEForm Ω x = 0 :=
    AlternatingMap.eq_zero_of_finrank_lt (by rw [hfin]; exact hp) (pointwiseEForm Ω x)
  simp [hzero]

end PointwiseEForms

/-! ### 2. Graded commutative algebra `Ω(E) = ⨁ p, Ω^p(E)` -/

section GradedAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- The graded algebra `Ω(E) := ⨁ p : ℕ, Ω^p(E)` of all `E`-forms on `V → M`
(`main.tex:1146`). -/
abbrev EFormAlgebra : Type _ := ⨁ p : ℕ, EForm I F V p

/-- Constant smooth real scalar viewed as a degree-`0` `E`-form. -/
def eFormConstZero (r : ℝ) : EForm I F V 0 :=
  eFormZeroEquiv.symm (ContMDiffMap.const r)

@[simp]
theorem eFormConstZero_apply (r : ℝ) (v : Fin 0 → Cₛ^∞⟮I; F, V⟯) (x : M) :
    eFormConstZero (I := I) (F := F) (V := V) r v x = r := by
  rw [eFormConstZero, eFormZeroEquiv_symm_apply]; rfl

theorem eFormConstZero_one_eq_unitForm :
    eFormConstZero (I := I) (F := F) (V := V) 1 =
      AlternatingMap.unitForm C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ C^∞⟮I, M; ℝ⟯ := by
  ext v x; simp

private lemma gradedMonoid_mk_eq {i j : ℕ} (h : i = j) (η₁ : EForm I F V i)
    (η₂ : EForm I F V j)
    (hη : ∀ v : Fin i → Cₛ^∞⟮I; F, V⟯, η₁ v = η₂ (v ∘ Fin.cast h.symm)) :
    GradedMonoid.mk i η₁ = GradedMonoid.mk j η₂ := by
  subst h
  congr 1
  ext v x
  simpa using congrArg (· x) (hη v)

/-- Graded multiplication on `EForm I F V` given by `eWedge`. -/
instance eFormGMul : GradedMonoid.GMul (EForm I F V) where
  mul a b := eWedge a b

/-- Graded unit on `EForm I F V` given by `eFormConstZero 1`. -/
instance eFormGOne : GradedMonoid.GOne (EForm I F V) where
  one := eFormConstZero 1

@[simp]
theorem eFormGMul_mul {k l : ℕ} (a : EForm I F V k) (b : EForm I F V l) :
    GradedMonoid.GMul.mul a b = eWedge a b := rfl

@[simp]
theorem eFormGOne_one :
    (GradedMonoid.GOne.one : EForm I F V 0) = eFormConstZero 1 := rfl

/-- Graded monoid structure on `EForm I F V`. -/
instance eFormGMonoid : GradedMonoid.GMonoid (EForm I F V) where
  one_mul a := by
    rcases a with ⟨i, α⟩
    change GradedMonoid.mk (0 + i) (eWedge (eFormConstZero 1) α) = GradedMonoid.mk i α
    refine gradedMonoid_mk_eq (Nat.zero_add i) _ _ fun v ↦ ?_
    rw [eWedge_apply_zero_left]
    ext x
    simp only [eFormConstZero_apply, ContMDiffMap.coe_mul, Pi.mul_apply, one_mul]
    congr 1; exact congrArg α (funext fun k ↦ congrArg v (Fin.ext (by simp)))
  mul_one a := by
    rcases a with ⟨i, α⟩
    change GradedMonoid.mk (i + 0) (eWedge α (eFormConstZero 1)) = GradedMonoid.mk i α
    refine gradedMonoid_mk_eq (Nat.add_zero i) _ _ fun v ↦ ?_
    rw [eWedge_apply_zero_right]
    ext x
    simp only [eFormConstZero_apply, ContMDiffMap.coe_mul, Pi.mul_apply, mul_one]
    congr 1
  mul_assoc a b c := by
    rcases a with ⟨i, α⟩
    rcases b with ⟨j, β⟩
    rcases c with ⟨k, γ⟩
    change GradedMonoid.mk _ (eWedge (eWedge α β) γ) =
      GradedMonoid.mk _ (eWedge α (eWedge β γ))
    refine gradedMonoid_mk_eq (Nat.add_assoc i j k) _ _ fun v ↦ ?_
    have ha := congrArg (fun η : EForm I F V (i + (j + k)) ↦
      η (v ∘ Fin.cast (Nat.add_assoc i j k).symm)) (eWedge_assoc α β γ)
    rw [AlternatingMap.domDomCongr_apply] at ha
    refine Eq.trans ?_ ha
    congr 1

/-- Graded ring structure on `EForm I F V`. -/
instance eFormGRing : DirectSum.GRing (EForm I F V) where
  mul_zero a := by rw [eFormGMul_mul, map_zero]
  zero_mul b := by rw [eFormGMul_mul, LinearMap.map_zero₂]
  mul_add a b c := by rw [eFormGMul_mul, eFormGMul_mul, eFormGMul_mul, map_add]
  add_mul a b c := by rw [eFormGMul_mul, eFormGMul_mul, eFormGMul_mul, LinearMap.map_add₂]
  one_mul := eFormGMonoid.one_mul
  mul_one := eFormGMonoid.mul_one
  mul_assoc := eFormGMonoid.mul_assoc
  natCast n := eFormConstZero (n : ℝ)
  natCast_zero := by ext v x; simp
  natCast_succ n := by
    rw [eFormGOne_one]
    ext v x
    simp only [add_apply, ContMDiffMap.coe_add, Pi.add_apply, eFormConstZero_apply]
    push_cast; rfl
  intCast n := eFormConstZero (n : ℝ)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat n := by
    ext v x
    simp only [neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, eFormConstZero_apply]
    push_cast; rfl

/-- Graded `ℝ`-algebra structure on `EForm I F V`, endowing `EFormAlgebra I F V` with `Algebra ℝ`.
-/
instance eFormGAlgebra : DirectSum.GAlgebra ℝ (EForm I F V) where
  toFun :=
    { toFun r := eFormConstZero r
      map_zero' := by ext v x; simp
      map_add' r s := by ext v x; simp }
  map_one := rfl
  map_mul r s := by
    refine congrArg (GradedMonoid.mk 0) ?_
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply AlternatingMap.ext; intro v
    rw [eFormGMul_mul, eWedge_apply_zero_left]
    ext x
    simp only [eFormConstZero_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  commutes r a := by
    rcases a with ⟨i, α⟩
    change GradedMonoid.mk (0 + i) (eWedge (eFormConstZero r) α) =
      GradedMonoid.mk (i + 0) (eWedge α (eFormConstZero r))
    refine gradedMonoid_mk_eq ((Nat.zero_add i).trans (Nat.add_zero i).symm) _ _ fun v ↦ ?_
    rw [eWedge_apply_zero_left, eWedge_apply_zero_right]
    ext x
    simp only [eFormConstZero_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
    rw [show v ∘ Fin.natAdd 0 =
        v ∘ Fin.cast ((Nat.zero_add i).trans (Nat.add_zero i).symm).symm from
      funext fun k ↦ congrArg v (Fin.ext (by simp)), mul_comm]
  smul_def r a := by
    rcases a with ⟨i, α⟩
    change GradedMonoid.mk i (r • α) =
      GradedMonoid.mk (0 + i) (eWedge (eFormConstZero r) α)
    refine gradedMonoid_mk_eq (Nat.zero_add i).symm _ _ fun v ↦ ?_
    rw [smul_apply, eWedge_apply_zero_left]
    ext x
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, eFormConstZero_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply]
    congr 2; exact congrArg α (funext fun k ↦ congrArg v (Fin.ext (by simp)))

@[simp]
theorem eFormGAlgebra_toFun (r : ℝ) :
    DirectSum.GAlgebra.toFun (A := EForm I F V) r = eFormConstZero r := rfl

@[simp]
theorem eFormAlgebra_of_mul_of {k l : ℕ} (a : EForm I F V k) (b : EForm I F V l) :
    DirectSum.of (EForm I F V) k a * DirectSum.of (EForm I F V) l b =
      DirectSum.of (EForm I F V) (k + l) (eWedge a b) :=
  (DirectSum.of_mul_of a b).trans (by rw [eFormGMul_mul])

/-- Homogeneous elements of `EFormAlgebra I F V` satisfy Koszul graded commutativity
(`main.tex:1146`). -/
theorem eFormAlgebra_of_mul_of_comm {k l : ℕ} (a : EForm I F V k) (b : EForm I F V l) :
    DirectSum.of (EForm I F V) k a * DirectSum.of (EForm I F V) l b =
      (-1 : ℤ) ^ (k * l) •
        (DirectSum.of (EForm I F V) l b * DirectSum.of (EForm I F V) k a) := by
  rw [eFormAlgebra_of_mul_of, eFormAlgebra_of_mul_of, ← DirectSum.of_smul]
  refine DirectSum.of_eq_of_gradedMonoid_eq ?_
  refine gradedMonoid_mk_eq (Nat.add_comm k l) _ _ fun v ↦ ?_
  have hc := congrArg (fun η : EForm I F V (l + k) ↦
    η (v ∘ Fin.cast (Nat.add_comm k l).symm)) (eWedge_comm b a)
  rw [AlternatingMap.domDomCongr_apply, mul_comm l k] at hc
  refine Eq.trans ?_ hc
  congr 1

variable (I F V) in
/-- Internal `ℤ`-grading on `EFormAlgebra I F V` obtained by extending its `ℕ`-summand grading by
`⊥` in negative degrees (`TauCeti.Graded.extendByZero`). -/
abbrev eFormGrading : ℤ → Submodule ℝ (EFormAlgebra I F V) :=
  TauCeti.Graded.extendByZero (DirectSum.summand ℝ (EForm I F V))

instance eFormGradedAlgebra : GradedAlgebra (eFormGrading I F V) :=
  TauCeti.Graded.gradedAlgebraExtendByZero (DirectSum.summand ℝ (EForm I F V))

theorem mem_eFormGrading_of {k : ℕ} (a : EForm I F V k) :
    DirectSum.of (EForm I F V) k a ∈ eFormGrading I F V (k : ℤ) := by
  rw [eFormGrading, TauCeti.Graded.extendByZero_natCast]
  exact DirectSum.of_mem_summand k a

/-- **`main.tex:1146`**: `Ω(E)` is a graded commutative algebra (`TauCeti.gradedCommutator = 0`). -/
theorem eFormAlgebra_gradedCommutator_eq_zero :
    TauCeti.gradedCommutator (eFormGrading I F V) = 0 := by
  rw [TauCeti.gradedCommutator_eq_zero_iff]
  intro p q a b ha hb
  rcases lt_or_ge p 0 with hp | hp
  · rw [eFormGrading, TauCeti.Graded.extendByZero_of_neg _ hp, Submodule.mem_bot] at ha
    simp [ha]
  rcases lt_or_ge q 0 with hq | hq
  · rw [eFormGrading, TauCeti.Graded.extendByZero_of_neg _ hq, Submodule.mem_bot] at hb
    simp [hb]
  lift p to ℕ using hp
  lift q to ℕ using hq
  rw [eFormGrading, TauCeti.Graded.extendByZero_natCast] at ha hb
  obtain ⟨α, rfl⟩ := (DirectSum.mem_summand (R := ℝ)).mp ha
  obtain ⟨β, rfl⟩ := (DirectSum.mem_summand (R := ℝ)).mp hb
  rw [eFormAlgebra_of_mul_of_comm, Units.smul_def, ← Nat.cast_mul, Int.negOnePow_def]
  simp only [Int.reduceNeg, Int.natCast_mul]
  rfl

section BoundedDirectSum

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I]

variable (I F V) in
/-- Bounded direct-sum identification `⨁_{p = 0}^{rank(E)} Ω^p(E) ≃ₗ[ℝ] Ω(E)` (`main.tex:1146`),
using `eForm_eq_zero_of_finrank_lt` for degrees `p > rank(E)`. -/
def eFormAlgebraBoundedEquiv :
    (⨁ p : Fin (Module.finrank ℝ F + 1), EForm I F V p) ≃ₗ[ℝ] EFormAlgebra I F V :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule ℝ (Fin (Module.finrank ℝ F + 1)) (EFormAlgebra I F V) fun p ↦
      DirectSum.lof ℝ ℕ (EForm I F V) p.val)
    (DirectSum.toModule ℝ ℕ (⨁ p : Fin (Module.finrank ℝ F + 1), EForm I F V p) fun p ↦
      if hp : p < Module.finrank ℝ F + 1 then
        DirectSum.lof ℝ (Fin (Module.finrank ℝ F + 1)) (fun q ↦ EForm I F V q) ⟨p, hp⟩
      else 0)
    (DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ by
      by_cases hp : p < Module.finrank ℝ F + 1
      · simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply,
          hp, ↓reduceDIte]
      · have hlt : Module.finrank ℝ F < p := by omega
        have h0 : Ω = 0 := eForm_eq_zero_of_finrank_lt hlt Ω
        simp [h0])
    (DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply,
        p.isLt, ↓reduceDIte])

end BoundedDirectSum

end GradedAlgebra

end Papers.arxiv_2108_10199
