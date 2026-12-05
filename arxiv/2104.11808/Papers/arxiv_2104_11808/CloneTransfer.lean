module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Clone Transfer, Congruence Theory, Linkedness, and Finite Inv–Pol

Infrastructure lemmas transferring clones, Taylor algebras, and congruences across subalgebras,
products, powers, and quotients, together with the linkedness congruence and the finite
Geiger–Bodnarčuk Inv–Pol Galois connection.

## Main results

* `Papers.arxiv_2104_11808.FinAlg.isTaylor_congr_clone`: being Taylor depends only on `Clo(𝒜)`.
* `Papers.arxiv_2104_11808.FinAlg.IsTaylor.restrict`, `IsTaylor.quotient`, `IsTaylor.pow_fin`:
  closure of Taylor algebras under subalgebras, quotients, and finite powers.
* `Papers.arxiv_2104_11808.FinAlg.exists_maximal_congruence` and `quotient_isSimple_of_isMaximal`:
  existence of maximal congruences and simplicity of maximal quotients.
* `Papers.arxiv_2104_11808.FinAlg.mem_clone_iff_isPolymorphism_subpowers`: finite Inv–Pol
  characterization of term operations.
* `Papers.arxiv_2104_11808.linkedCongruence` and `isLinked_of_simple_irredundant`: linkedness
  congruence of subdirect binary subpowers.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u u' v w

/-! ### Clone Transfer Across Subalgebras, Products, Powers, and Quotients -/

namespace FinAlg

/-- Restrict a term operation of `𝒜` to a subuniverse `B`. -/
theorem termOp_restrict_exists {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} {f : (Fin n → A) → A}
    (hf : 𝒜.TermOp n f) :
    (𝒜.restrict B hB).TermOp n
      (fun x => ⟨f (fun i => (x i).1), hB.termOp hf (fun i => (x i).2)⟩) := by
  induction hf with
  | proj i => exact TermOp.proj i
  | comp s hn _ ih => exact TermOp.comp s hn ih

/-- Lift a term operation of a subalgebra `𝒜.restrict B hB` to a term operation of `𝒜`. -/
theorem termOp_of_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} {g : (Fin n → B) → B}
    (hg : (𝒜.restrict B hB).TermOp n g) :
    ∃ f : (Fin n → A) → A, 𝒜.TermOp n f ∧ ∀ x : Fin n → B, (g x).1 = f (fun i => (x i).1) := by
  induction hg with
  | proj i => exact ⟨fun a => a i, TermOp.proj i, fun _ => rfl⟩
  | comp s hn _ ih =>
    choose f hf hfeq using ih
    refine ⟨fun a => 𝒜.interp s (fun i => f i a), TermOp.comp s hn hf, fun x => ?_⟩
    dsimp only [restrict]
    congr 1
    funext i
    exact hfeq i x

/-- Term operations on a direct power `𝒜.pow I` act coordinatewise. -/
theorem termOp_pow_of_termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (I : Type w) {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f) :
    (𝒜.pow I).TermOp n (fun x i => f (fun j => x j i)) := by
  induction hf with
  | proj i => exact TermOp.proj i
  | comp s hn _ ih => exact TermOp.comp s hn ih

/-- Characterization of term operations on a direct power `𝒜.pow I`. -/
theorem termOp_pow_iff {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {I : Type w} {n : ℕ} {g : (Fin n → I → A) → (I → A)} :
    (𝒜.pow I).TermOp n g ↔
      ∃ f : (Fin n → A) → A, 𝒜.TermOp n f ∧ ∀ x i, g x i = f (fun j => x j i) := by
  constructor
  · intro hg
    induction hg with
    | proj i => exact ⟨fun a => a i, TermOp.proj i, fun _ _ => rfl⟩
    | comp s hn _ ih =>
      choose f hf hfeq using ih
      refine ⟨fun a => 𝒜.interp s (fun k => f k a), TermOp.comp s hn hf, fun x i => ?_⟩
      dsimp only
      rw [pow_interp_apply]
      congr 1
      funext k
      exact hfeq k x i
  · rintro ⟨f, hf, hgeq⟩
    have hg : g = fun x i => f (fun j => x j i) := funext fun x => funext fun i => hgeq x i
    rw [hg]
    exact termOp_pow_of_termOp I hf

/-- Term operations on `𝒜.prod ℬ` pair compatible term operations of `𝒜` and `ℬ`. -/
theorem termOp_prod_of_same {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} {g : (Fin n → A × B) → A × B}
    (hg : (𝒜.prod ℬ).TermOp n g) :
    ∃ (fA : (Fin n → A) → A) (fB : (Fin n → B) → B),
      𝒜.TermOp n fA ∧ ℬ.TermOp n fB ∧
      ∀ x, g x = (fA (fun i => (x i).1), fB (fun i => (x i).2)) := by
  induction hg with
  | proj i => exact ⟨fun a => a i, fun b => b i, TermOp.proj i, TermOp.proj i, fun _ => rfl⟩
  | comp s hn _ ih =>
    choose fA fB hfA hfB hfeq using ih
    refine ⟨fun a => 𝒜.interp s (fun k => fA k a), fun b => ℬ.interp s (fun k => fB k b),
      TermOp.comp s hn hfA, TermOp.comp s hn hfB, fun x => ?_⟩
    apply Prod.ext
    · dsimp only; rw [prod_interp_fst]; congr 1; funext k; exact congrArg Prod.fst (hfeq k x)
    · dsimp only; rw [prod_interp_snd]; congr 1; funext k; exact congrArg Prod.snd (hfeq k x)

/-- Term operations on a quotient `𝒜.quotient θ` lift to term operations of `𝒜`. -/
theorem termOp_quotient_iff {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) {n : ℕ} {g : (Fin n → Quotient θ.toSetoid) → Quotient θ.toSetoid} :
    (𝒜.quotient θ).TermOp n g ↔
      ∃ f : (Fin n → A) → A, 𝒜.TermOp n f ∧
        ∀ x : Fin n → A, g (fun i => Quotient.mk θ.toSetoid (x i)) =
          Quotient.mk θ.toSetoid (f x) := by
  constructor
  · intro hg
    induction hg with
    | proj i => exact ⟨fun a => a i, TermOp.proj i, fun _ => rfl⟩
    | comp s hn _ ih =>
      choose f hf hfeq using ih
      refine ⟨fun a => 𝒜.interp s (fun k => f k a), TermOp.comp s hn hf, fun x => ?_⟩
      dsimp only
      simp_rw [hfeq]
      exact quotient_interp_mk 𝒜 θ s _
  · rintro ⟨f, hf, hfeq⟩
    obtain ⟨g', hg', hcomm⟩ := (𝒜.quotientHom θ).map_termOp hf
    simp only [quotientHom_apply] at hcomm
    have hgeq : g = g' := by
      funext q
      have hq' : q = fun i => Quotient.mk θ.toSetoid (Quotient.out (q i)) :=
        funext fun i => (Quotient.out_eq (q i)).symm
      rw [hq', hfeq, hcomm]
    rwa [hgeq]

/-- Transport a congruence along clone inclusion `ℬ.clone ≤ 𝒜.clone`. -/
@[expose] def Congruence.ofCloneLe {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone)
    (θ : 𝒜.Congruence) : ℬ.Congruence where
  rel := θ.rel
  iseqv := θ.iseqv
  compat s _ _ hxy := θ.compat_termOp (mem_clone_iff.mp (hle _ (ℬ.interp_mem_clone s))) hxy

/-- Clone of a direct power `𝒜.pow I` depends monotonically on `𝒜.clone`. -/
theorem clone_pow_mono {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone) (I : Type w) :
    (ℬ.pow I).clone ≤ (𝒜.pow I).clone := by
  rw [clone_le_iff]
  intro s
  exact mem_clone_iff.mpr (termOp_pow_of_termOp I (mem_clone_iff.mp (hle _ (ℬ.interp_mem_clone s))))

/-- Clone of a restriction depends monotonically on `𝒜.clone`. -/
theorem clone_restrict_mono {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone)
    {B : Set A} (hB : 𝒜.IsSubuniverse B) :
    (ℬ.restrict B (hB.of_clone_le hle)).clone ≤ (𝒜.restrict B hB).clone := by
  rw [clone_le_iff]
  intro s
  exact mem_clone_iff.mpr
    (termOp_restrict_exists hB (mem_clone_iff.mp (hle _ (ℬ.interp_mem_clone s))))

/-- Being Taylor is monotone in the clone: any superclone of a Taylor algebra is Taylor. -/
theorem IsTaylor.of_clone_le {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hle : ℬ.clone ≤ 𝒜.clone) (hB : ℬ.IsTaylor) :
    𝒜.IsTaylor := by
  intro n S hS θ ⟨heq, hproj⟩
  have hpow : (ℬ.pow (Fin n)).clone ≤ (𝒜.pow (Fin n)).clone := clone_pow_mono hle (Fin n)
  have hSB : (ℬ.pow (Fin n)).IsSubuniverse S := hS.of_clone_le hpow
  have hres : ((ℬ.pow (Fin n)).restrict S hSB).clone ≤ ((𝒜.pow (Fin n)).restrict S hS).clone :=
    clone_restrict_mono hpow hS
  let θB := θ.ofCloneLe hres
  have hproj_clone : (((𝒜.pow (Fin n)).restrict S hS).quotient θ).clone =
      Clone.projClone (Quotient θ.toSetoid) :=
    (isProjectionAlg_iff_clone_eq _).mp hproj
  let qe : Quotient θB.toSetoid ≃ Quotient θ.toSetoid :=
    { toFun := Quotient.lift (Quotient.mk θ.toSetoid) (fun _ _ h => Quotient.sound h)
      invFun := Quotient.lift (Quotient.mk θB.toSetoid) (fun _ _ h => Quotient.sound h)
      left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
      right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }
  have hprojB : (((ℬ.pow (Fin n)).restrict S hSB).quotient θB).IsProjectionAlg := by
    intro s
    have hmem : ((ℬ.pow (Fin n)).restrict S hSB).interp s ∈
        ((𝒜.pow (Fin n)).restrict S hS).clone.ops (σ'.arity s) :=
      hres _ (((ℬ.pow (Fin n)).restrict S hSB).interp_mem_clone s)
    obtain ⟨g, hg, hcomm⟩ :=
      (((𝒜.pow (Fin n)).restrict S hS).quotientHom θ).map_termOp (mem_clone_iff.mp hmem)
    simp only [quotientHom_apply] at hcomm
    have hg_proj : g ∈ (Clone.projClone (Quotient θ.toSetoid)).ops (σ'.arity s) := by
      rw [← hproj_clone]; exact mem_clone_iff.mpr hg
    obtain ⟨i, hi⟩ := Set.mem_ofPred.mp hg_proj
    refine ⟨i, fun q => ?_⟩
    apply qe.injective
    have hqeq : q = fun k => Quotient.mk θB.toSetoid (Quotient.out (q k)) :=
      funext fun k => (Quotient.out_eq (q k)).symm
    rw [hqeq, quotient_interp_mk]
    change Quotient.mk θ.toSetoid (((ℬ.pow (Fin n)).restrict S hSB).interp s _) =
      Quotient.mk θ.toSetoid (Quotient.out (q i))
    rw [hcomm, hi]
  exact hB n S hSB θB ⟨⟨qe.trans heq.some⟩, hprojB⟩

/-- Being Taylor depends only on the clone `𝒜.clone`. -/
theorem isTaylor_congr_clone {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hclone : 𝒜.clone = ℬ.clone) :
    𝒜.IsTaylor ↔ ℬ.IsTaylor :=
  ⟨IsTaylor.of_clone_le (le_of_eq hclone), IsTaylor.of_clone_le (le_of_eq hclone.symm)⟩

/-- `IsMinimalTaylor` is equivalent to having no proper Taylor reduct of any signature. -/
theorem isMinimalTaylor_iff_reducts {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) :
    𝒜.IsMinimalTaylor ↔
      𝒜.IsTaylor ∧ ∀ (σ' : AlgSignature.{v}) (ℬ : FinAlg σ' A),
        ℬ.IsProperReductOf 𝒜 → ¬ ℬ.IsTaylor := by
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun σ' ℬ hlt hBT => ?_⟩
    exact hmin ℬ.clone hlt ((isTaylor_congr_clone (toFinAlg_clone ℬ.clone)).mpr hBT)
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun C hlt hCT => ?_⟩
    exact hmin C.toSignature C.toFinAlg (by change C.toFinAlg.clone < 𝒜.clone; rwa [toFinAlg_clone])
      hCT

private theorem clone_prod_self_mono {σ₁ : AlgSignature.{u}} {σ₂ : AlgSignature.{u'}} {A : Type v}
    {𝒞₁ : FinAlg σ₁ A} {𝒞₂ : FinAlg σ₂ A}
    (hle : 𝒞₂.clone ≤ 𝒞₁.clone) : (𝒞₂.prod 𝒞₂).clone ≤ (𝒞₁.prod 𝒞₁).clone := by
  rw [clone_le_iff]
  intro s
  have hm : 𝒞₁.TermOp (σ₂.arity s) (𝒞₂.interp s) :=
    mem_clone_iff.mp (hle _ (𝒞₂.interp_mem_clone s))
  have hprod_op : ∀ {n : ℕ} {f : (Fin n → A) → A}, 𝒞₁.TermOp n f →
      (𝒞₁.prod 𝒞₁).TermOp n (fun x => (f (fun i => (x i).1), f (fun i => (x i).2))) := by
    intro n f hf
    induction hf with
    | proj i => exact TermOp.proj i
    | comp s' hn _ ih => exact TermOp.comp s' hn ih
  exact mem_clone_iff.mpr (hprod_op hm)

/-- Being abelian depends only on the clone `𝒜.clone`. -/
theorem isAbelian_congr_clone {σ : AlgSignature.{u}} {σ' : AlgSignature.{u'}} {A : Type v}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ' A} (hclone : 𝒜.clone = ℬ.clone) :
    𝒜.IsAbelian ↔ ℬ.IsAbelian := by
  constructor
  · rintro ⟨θ, h1, h2⟩
    exact ⟨θ.ofCloneLe (clone_prod_self_mono (le_of_eq hclone.symm)), h1, h2⟩
  · rintro ⟨θ, h1, h2⟩
    exact ⟨θ.ofCloneLe (clone_prod_self_mono (le_of_eq hclone)), h1, h2⟩

/-- Pull back a two-element projection quotient along a surjective homomorphism `φ : 𝒰 → 𝒱`. -/
private theorem pullback_two_elem_proj {σ : AlgSignature.{u}} {U : Type v} {V : Type w}
    {𝒰 : FinAlg σ U} {𝒱 : FinAlg σ V} (φ : U → V) (hsurj : Function.Surjective φ)
    (hhom : ∀ s (x : Fin (σ.arity s) → U), φ (𝒰.interp s x) = 𝒱.interp s (fun k => φ (x k)))
    (θ : 𝒱.Congruence)
    (hbad : Nonempty (Quotient θ.toSetoid ≃ Bool) ∧ (𝒱.quotient θ).IsProjectionAlg) :
    ∃ θ' : 𝒰.Congruence,
      Nonempty (Quotient θ'.toSetoid ≃ Bool) ∧ (𝒰.quotient θ').IsProjectionAlg := by
  obtain ⟨heq, hproj⟩ := hbad
  let θ' : 𝒰.Congruence :=
    { rel := fun x y => θ.rel (φ x) (φ y)
      iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h₁ h₂ => θ.iseqv.3 h₁ h₂⟩
      compat := fun s x y hxy => by rw [hhom, hhom]; exact θ.compat s _ _ hxy }
  let qe : Quotient θ'.toSetoid ≃ Quotient θ.toSetoid :=
    Equiv.ofBijective
      (Quotient.lift (fun x => Quotient.mk θ.toSetoid (φ x)) (fun _ _ h => Quotient.sound h))
      ⟨fun q₁ q₂ h => by
        induction q₁ using Quotient.ind with | _ x₁ =>
        induction q₂ using Quotient.ind with | _ x₂ =>
        exact Quotient.sound (Quotient.exact (s := θ.toSetoid) h),
       fun q => by
        induction q using Quotient.ind with | _ y =>
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨Quotient.mk θ'.toSetoid x, rfl⟩⟩
  refine ⟨θ', ⟨qe.trans heq.some⟩, fun s => ?_⟩
  obtain ⟨i, hi⟩ := hproj s
  refine ⟨i, fun q => ?_⟩
  apply qe.injective
  have hqfun : q = fun k => Quotient.mk θ'.toSetoid (Quotient.out (q k)) :=
    funext fun k => (Quotient.out_eq (q k)).symm
  rw [hqfun, quotient_interp_mk]
  change Quotient.mk θ.toSetoid (φ (𝒰.interp s _)) =
    qe (Quotient.mk θ'.toSetoid (Quotient.out (q i)))
  rw [hhom, ← quotient_interp_mk]
  exact hi (fun k => Quotient.mk θ.toSetoid (φ (Quotient.out (q k))))

/-- Subalgebras of Taylor algebras are Taylor. -/
theorem IsTaylor.restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hT : 𝒜.IsTaylor) {B : Set A} (hB : 𝒜.IsSubuniverse B) :
    (𝒜.restrict B hB).IsTaylor := by
  intro n S hS θ hbad
  let S' : Set (Fin n → A) := {x | ∃ y ∈ S, (fun i => (y i).1) = x}
  have hS' : (𝒜.pow (Fin n)).IsSubuniverse S' := by
    intro s x hx
    choose y hy hyeq using hx
    refine ⟨((𝒜.restrict B hB).pow (Fin n)).interp s y, hS s y hy, ?_⟩
    funext i
    rw [pow_interp_apply, restrict_interp_val, pow_interp_apply]
    congr 1; funext j; exact congrFun (hyeq j) i
  let φ : S' → S := fun x =>
    ⟨fun i => ⟨x.1 i, by obtain ⟨y, _, hy⟩ := x.2; rw [← hy]; exact (y i).2⟩,
     by obtain ⟨y, hy, hyeq⟩ := x.2; convert hy using 1; funext i
        exact Subtype.ext (congrFun hyeq i).symm⟩
  have hφ_surj : Function.Surjective φ := fun y =>
    ⟨⟨fun i => (y.1 i).1, ⟨y.1, y.2, rfl⟩⟩, Subtype.ext (funext fun _ => Subtype.ext rfl)⟩
  have hφ_hom : ∀ s (x : Fin (σ.arity s) → S'),
      φ (((𝒜.pow (Fin n)).restrict S' hS').interp s x) =
        (((𝒜.restrict B hB).pow (Fin n)).restrict S hS).interp s (fun k => φ (x k)) :=
    fun _ _ => Subtype.ext (funext fun _ => Subtype.ext rfl)
  obtain ⟨θ', hbad'⟩ := pullback_two_elem_proj φ hφ_surj hφ_hom θ hbad
  exact hT n S' hS' θ' hbad'

/-- Quotients of Taylor algebras are Taylor. -/
theorem IsTaylor.quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hT : 𝒜.IsTaylor) (η : 𝒜.Congruence) : (𝒜.quotient η).IsTaylor := by
  intro n S hS θ hbad
  let S' : Set (Fin n → A) := {x | (fun i => Quotient.mk η.toSetoid (x i)) ∈ S}
  have hS' : (𝒜.pow (Fin n)).IsSubuniverse S' := by
    intro s x hx
    change (fun i => Quotient.mk η.toSetoid (𝒜.interp s (fun j => x j i))) ∈ S
    have hrew : (fun i => Quotient.mk η.toSetoid (𝒜.interp s (fun j => x j i))) =
        ((𝒜.quotient η).pow (Fin n)).interp s (fun j i => Quotient.mk η.toSetoid (x j i)) := by
      funext i
      exact (quotient_interp_mk 𝒜 η s (fun j => x j i)).symm
    rw [hrew]
    exact hS s _ hx
  let φ : S' → S := fun x => ⟨fun i => Quotient.mk η.toSetoid (x.1 i), x.2⟩
  have hφ_surj : Function.Surjective φ := fun y =>
    ⟨⟨fun i => Quotient.out (y.1 i), by
        change (fun i => Quotient.mk η.toSetoid (Quotient.out (y.1 i))) ∈ S
        simp [Quotient.out_eq, y.2]⟩,
      Subtype.ext (funext fun i => Quotient.out_eq (y.1 i))⟩
  have hφ_hom : ∀ s (x : Fin (σ.arity s) → S'),
      φ (((𝒜.pow (Fin n)).restrict S' hS').interp s x) =
        (((𝒜.quotient η).pow (Fin n)).restrict S hS).interp s (fun k => φ (x k)) := by
    intro s x
    apply Subtype.ext
    funext i
    exact (quotient_interp_mk 𝒜 η s (fun k => (x k).1 i)).symm
  obtain ⟨θ', hbad'⟩ := pullback_two_elem_proj φ hφ_surj hφ_hom θ hbad
  exact hT n S' hS' θ' hbad'

/-- Finite powers of Taylor algebras are Taylor. -/
theorem IsTaylor.pow_fin {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hT : 𝒜.IsTaylor) (m : ℕ) : (𝒜.pow (Fin m)).IsTaylor := by
  intro n S hS θ hbad
  let eIdx : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let eFun : (Fin n → Fin m → A) ≃ (Fin (n * m) → A) :=
    { toFun := fun f k => f (eIdx.symm k).1 (eIdx.symm k).2
      invFun := fun g i j => g (eIdx (i, j))
      left_inv := fun f => by funext i j; simp
      right_inv := fun g => by funext k; simp }
  let S' : Set (Fin (n * m) → A) := eFun '' S
  have hS' : (𝒜.pow (Fin (n * m))).IsSubuniverse S' := by
    intro s x hx
    choose y hy hyeq using hx
    refine ⟨((𝒜.pow (Fin m)).pow (Fin n)).interp s y, hS s y hy, ?_⟩
    funext k
    change 𝒜.interp s (fun r => y r (eIdx.symm k).1 (eIdx.symm k).2) =
      𝒜.interp s (fun r => x r k)
    congr 1; funext r; exact congrFun (hyeq r) k
  let eS : S ≃ S' :=
    { toFun := fun y => ⟨eFun y.1, ⟨y.1, y.2, rfl⟩⟩
      invFun := fun x => ⟨eFun.symm x.1, by
        obtain ⟨y, hy, hyeq⟩ := x.2
        rw [← hyeq, eFun.symm_apply_apply]; exact hy⟩
      left_inv := fun y => Subtype.ext (eFun.symm_apply_apply y.1)
      right_inv := fun x => Subtype.ext (eFun.apply_symm_apply x.1) }
  have heS_hom : ∀ s (x : Fin (σ.arity s) → S'),
      eS.symm (((𝒜.pow (Fin (n * m))).restrict S' hS').interp s x) =
        (((𝒜.pow (Fin m)).pow (Fin n)).restrict S hS).interp s (fun r => eS.symm (x r)) :=
    fun _ _ => Subtype.ext (funext fun _ => funext fun _ => rfl)
  obtain ⟨θ', hbad'⟩ := pullback_two_elem_proj eS.symm eS.symm.surjective heS_hom θ hbad
  exact hT (n * m) S' hS' θ' hbad'

/-! ### Maximal Congruences and Simplicity -/

/-- Every proper congruence on a finite algebra is contained in a maximal congruence. -/
theorem exists_maximal_congruence {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    (𝒜 : FinAlg σ A) (θ : 𝒜.Congruence) (hθ : θ.IsProper) :
    ∃ η : 𝒜.Congruence, θ ≤ η ∧ η.IsMaximal := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let cardOf (η : 𝒜.Congruence) : ℕ :=
    (Finset.univ.filter (fun p : A × A => η.rel p.1 p.2)).card
  have hbound : ∀ η : 𝒜.Congruence, cardOf η ≤ Fintype.card (A × A) :=
    fun η => Finset.card_le_univ _
  have hstrict : ∀ {η₁ η₂ : 𝒜.Congruence}, η₁ < η₂ → cardOf η₁ < cardOf η₂ := by
    intro η₁ η₂ hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · by_contra hno
      push Not at hno
      apply hlt.ne
      apply le_antisymm hlt.le
      intro a b hab
      have hmem : (a, b) ∈ Finset.univ.filter (fun p : A × A => η₂.rel p.1 p.2) := by
        simp [hab]
      have hmem1 := hno (a, b) hmem
      exact (Finset.mem_filter.mp hmem1).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hlt.le p.1 p.2 hp
  suffices h : ∀ k : ℕ, ∀ η : 𝒜.Congruence, η.IsProper →
      Fintype.card (A × A) - cardOf η ≤ k → ∃ μ : 𝒜.Congruence, η ≤ μ ∧ μ.IsMaximal by
    exact h (Fintype.card (A × A)) θ hθ (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro η hη hle
    refine ⟨η, le_rfl, hη, fun μ hlt => ?_⟩
    have hc := hstrict hlt
    have hb := hbound μ
    omega
  | succ k ih =>
    intro η hη hle
    by_cases hmax : η.IsMaximal
    · exact ⟨η, le_rfl, hmax⟩
    · have hmax' : ¬ (∀ μ : 𝒜.Congruence, η < μ → μ = Congruence.top 𝒜) :=
        fun h => hmax ⟨hη, h⟩
      push Not at hmax'
      obtain ⟨μ, hlt, hμprop⟩ := hmax'
      have hc := hstrict hlt
      have hb := hbound μ
      obtain ⟨ν, hμν, hνmax⟩ := ih μ hμprop (by omega)
      exact ⟨ν, hlt.le.trans hμν, hνmax⟩

/-- A congruence `θ` on `𝒜` is proper iff `Quotient θ.toSetoid` is nontrivial. -/
theorem isProper_iff_nontrivial_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) :
    θ.IsProper ↔ Nontrivial (Quotient θ.toSetoid) := by
  constructor
  · intro h
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply h
    apply Congruence.ext
    funext a b
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    have heq : Quotient.mk θ.toSetoid a = Quotient.mk θ.toSetoid b := Subsingleton.elim _ _
    exact Quotient.exact heq
  · intro h heq
    obtain ⟨q₁, q₂, hne⟩ := h
    induction q₁ using Quotient.ind with
    | _ a =>
      induction q₂ using Quotient.ind with
      | _ b =>
        apply hne
        apply Quotient.sound
        rw [heq]
        trivial

/-- The quotient of `𝒜` by a maximal congruence is simple. -/
theorem quotient_isSimple_of_isMaximal {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {θ : 𝒜.Congruence} (hmax : θ.IsMaximal) : (𝒜.quotient θ).IsSimple := by
  refine ⟨(isProper_iff_nontrivial_quotient θ).mp hmax.1, fun η => ?_⟩
  let θ' : 𝒜.Congruence :=
    { rel := fun a b => η.rel (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
      iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h₁ h₂ => η.iseqv.3 h₁ h₂⟩
      compat := fun s x y hxy => by
        rw [← quotient_interp_mk, ← quotient_interp_mk]
        exact η.compat s _ _ hxy }
  have hle : θ ≤ θ' := fun a b hab => by
    change η.rel (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
    rw [Quotient.sound hab]
    exact η.iseqv.1 _
  by_cases heq : θ = θ'
  · left
    apply Congruence.ext
    funext q₁ q₂
    induction q₁ using Quotient.ind with
    | _ a =>
      induction q₂ using Quotient.ind with
      | _ b =>
        apply propext
        constructor
        · intro h
          have hab : θ.rel a b := by rw [heq]; exact h
          exact Quotient.sound hab
        · intro h
          rw [h]
          exact η.iseqv.1 _
  · right
    have htop := hmax.2 θ' (lt_of_le_of_ne hle heq)
    apply Congruence.ext
    funext q₁ q₂
    induction q₁ using Quotient.ind with
    | _ a =>
      induction q₂ using Quotient.ind with
      | _ b =>
        apply propext
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hrel : θ'.rel a b := by rw [htop]; trivial
        exact hrel

/-! ### Finite Free Algebra and Geiger–Bodnarčuk Inv–Pol (Appendix A.2) -/

/-- `Clo_k(𝒜)` is a subpower of `𝒜` indexed by `Fin k → A` (Appendix A.2). -/
theorem cloneOps_isSubpower {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    {k : ℕ} (hk : 0 < k) :
    𝒜.IsSubpower (𝒜.clone.ops k) := by
  intro s g hg
  exact mem_clone_iff.mpr (TermOp.comp s hk (fun i => mem_clone_iff.mp (hg i)))

/-- Finite Geiger–Bodnarčuk Inv–Pol Galois connection: for finite `A`, a positive-arity
operation `f : A^k → A` belongs to `Clo(𝒜)` iff `f` preserves every finitary subpower of `𝒜`. -/
theorem mem_clone_iff_isPolymorphism_subpowers {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    (𝒜 : FinAlg σ A) {k : ℕ} (hk : 0 < k) (f : (Fin k → A) → A) :
    f ∈ 𝒜.clone.ops k ↔
      ∀ (m : ℕ) (R : Set (Fin m → A)), 𝒜.IsSubpower R → IsPolymorphism f R := by
  constructor
  · intro hf m R hR
    exact hR.isPolymorphism_termOp (mem_clone_iff.mp hf)
  · intro hpres
    have : Fintype A := Fintype.ofFinite A
    let e : (Fin k → A) ≃ Fin (Fintype.card (Fin k → A)) := Fintype.equivFin (Fin k → A)
    let R : Set (Fin (Fintype.card (Fin k → A)) → A) :=
      {u | (fun a => u (e a)) ∈ 𝒜.clone.ops k}
    have hR : 𝒜.IsSubpower R := by
      intro s g hg
      change (fun a => 𝒜.interp s (fun j => g j (e a))) ∈ 𝒜.clone.ops k
      exact (𝒜.cloneOps_isSubpower hk s) (fun j a => g j (e a)) hg
    have hfR := hpres _ R hR (fun i j => e.symm j i) fun i => by
      change (fun a => e.symm (e a) i) ∈ 𝒜.clone.ops k
      simpa using 𝒜.clone.proj i
    change (fun a => f (fun i => e.symm (e a) i)) ∈ 𝒜.clone.ops k at hfR
    simpa using hfR

end FinAlg

/-! ### Multisorted Relation Closure and Linkedness Congruence (Appendix A.2) -/

/-- Subuniverse closure of `relInv` in the multisorted setting `𝒜 × ℬ`. -/
theorem isSubuniverse_relInv {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {R : Set (A × B)}
    (hR : (𝒜.prod ℬ).IsSubuniverse R) :
    (ℬ.prod 𝒜).IsSubuniverse (relInv R) :=
  fun s x hx => hR s (fun i => ((x i).2, (x i).1)) hx

/-- Subuniverse closure of `relComp` in the multisorted setting `𝒜 × ℬ` and `ℬ × 𝒞`. -/
theorem isSubuniverse_relComp {σ : AlgSignature.{u}} {A : Type u'} {B : Type v} {C : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {𝒞 : FinAlg σ C}
    {R : Set (A × B)} {S : Set (B × C)}
    (hR : (𝒜.prod ℬ).IsSubuniverse R) (hS : (ℬ.prod 𝒞).IsSubuniverse S) :
    (𝒜.prod 𝒞).IsSubuniverse (relComp R S) := by
  intro s x hx
  choose b hbR hbS using hx
  exact ⟨ℬ.interp s b, hR s (fun i => ((x i).1, b i)) hbR, hS s (fun i => (b i, (x i).2)) hbS⟩

/-- Subuniverse closure of `relSub` in the multisorted setting. -/
theorem isSubuniverse_relSub {σ : AlgSignature.{u}} {A : Type u'} {B : Type v} {C : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {𝒞 : FinAlg σ C}
    {R : Set (A × B)} {S : Set (C × B)}
    (hR : (𝒜.prod ℬ).IsSubuniverse R) (hS : (𝒞.prod ℬ).IsSubuniverse S) :
    (𝒜.prod 𝒞).IsSubuniverse (relSub R S) :=
  isSubuniverse_relComp hR (isSubuniverse_relInv hS)

/-- Subuniverse closure of `relIterComp`. -/
theorem isSubuniverse_relIterComp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {R : Set (A × A)} (hR : (𝒜.prod 𝒜).IsSubuniverse R) :
    ∀ k : ℕ, (𝒜.prod 𝒜).IsSubuniverse (relIterComp R k)
  | 0 => hR
  | k + 1 => isSubuniverse_relComp (isSubuniverse_relIterComp hR k) hR

/-- Subuniverse closure of `setImage B + S`. -/
theorem isSubuniverse_setImage {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {X : Set A} {S : Set (A × B)}
    (hX : 𝒜.IsSubuniverse X) (hS : (𝒜.prod ℬ).IsSubuniverse S) :
    ℬ.IsSubuniverse (setImage X S) := by
  intro s x hx
  choose a haX haS using hx
  exact ⟨𝒜.interp s a, hX s a haX, hS s (fun i => (a i, x i)) haS⟩

/-- Subuniverse closure of `leftCenter R` for idempotent `ℬ`. -/
theorem isSubuniverse_leftCenter {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (hBid : ℬ.IsIdempotent)
    {R : Set (A × B)} (hR : (𝒜.prod ℬ).IsSubuniverse R) :
    𝒜.IsSubuniverse (leftCenter R) := by
  intro s x hx b
  have h := hR s (fun i => (x i, b)) (fun i => hx i b)
  change (𝒜.interp s x, ℬ.interp s (fun _ => b)) ∈ R at h
  rwa [hBid s b] at h

/-- Subuniverse closure of `rightCenter R` for idempotent `𝒜`. -/
theorem isSubuniverse_rightCenter {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (hAid : 𝒜.IsIdempotent)
    {R : Set (A × B)} (hR : (𝒜.prod ℬ).IsSubuniverse R) :
    ℬ.IsSubuniverse (rightCenter R) :=
  isSubuniverse_leftCenter hAid (isSubuniverse_relInv hR)

/-- Every center of `𝒜` is a subuniverse of `𝒜`. -/
theorem IsCenter.isSubuniverse {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsCenter B) : 𝒜.IsSubuniverse B := by
  obtain ⟨_, _, _, _, _, hCid, _, hR, _, rfl⟩ := hB
  exact isSubuniverse_leftCenter hCid hR

/-- Reflexive-transitive closure of `R - R` equals `relIterComp (R - R) (card A)` on a finite
carrier `A` when `R` is subdirect on `A`. -/
theorem relIterComp_relSub_eq_eqvGen {A : Type v} {B : Type w} [Fintype A]
    {R : Set (A × B)} (hsub : ∀ a : A, ∃ b : B, (a, b) ∈ R) :
    ∀ a₁ a₂ : A,
      (a₁, a₂) ∈ relIterComp (relSub R R) (Fintype.card A) ↔
        Relation.ReflTransGen (fun x y => (x, y) ∈ relSub R R) a₁ a₂ := by
  have hrefl : ∀ a : A, (a, a) ∈ relSub R R := fun a => by
    obtain ⟨b, hb⟩ := hsub a
    exact ⟨b, hb, hb⟩
  have hmono : ∀ {k : ℕ}, relIterComp (relSub R R) k ⊆ relIterComp (relSub R R) (k + 1) := by
    intro k p hp
    exact ⟨p.2, hp, hrefl p.2⟩
  have hle_iter : ∀ {k m : ℕ}, k ≤ m →
      relIterComp (relSub R R) k ⊆ relIterComp (relSub R R) m := by
    intro k m hkm
    induction hkm with
    | refl => exact fun _ h => h
    | step _ ih => exact ih.trans hmono
  have hto_rtg : ∀ k a₁ a₂, (a₁, a₂) ∈ relIterComp (relSub R R) k →
      Relation.ReflTransGen (fun x y => (x, y) ∈ relSub R R) a₁ a₂ := by
    intro k
    induction k with
    | zero => intro a₁ a₂ h; exact Relation.ReflTransGen.single h
    | succ k ih =>
      intro a₁ a₂ ⟨c, h1, h2⟩
      exact (ih a₁ c h1).tail h2
  have hpath_short : ∀ a₁ a₂,
      Relation.ReflTransGen (fun x y => (x, y) ∈ relSub R R) a₁ a₂ →
      ∃ k ≤ Fintype.card A, (a₁, a₂) ∈ relIterComp (relSub R R) k := by
    intro a₁ a₂ hrtg
    have hex : ∃ k : ℕ, (a₁, a₂) ∈ relIterComp (relSub R R) k := by
      induction hrtg with
      | refl => exact ⟨0, hrefl a₁⟩
      | tail _ hstep ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, ⟨_, hk, hstep⟩⟩
    classical
    let k := Nat.find hex
    have hk : (a₁, a₂) ∈ relIterComp (relSub R R) k := Nat.find_spec hex
    refine ⟨k, ?_, hk⟩
    by_contra hgt
    push Not at hgt
    have hverts : ∀ m x y, (x, y) ∈ relIterComp (relSub R R) m →
        ∃ v : Fin (m + 2) → A, v 0 = x ∧ v ⟨m + 1, by omega⟩ = y ∧
          ∀ i : Fin (m + 1), (v ⟨i.1, by omega⟩, v ⟨i.1 + 1, by omega⟩) ∈ relSub R R := by
      intro m
      induction m with
      | zero =>
        intro x y hxy
        refine ⟨![x, y], rfl, rfl, fun i => ?_⟩
        fin_cases i
        exact hxy
      | succ m ih =>
        intro x y ⟨c, h1, h2⟩
        obtain ⟨v, hv0, hvm, hstep⟩ := ih x c h1
        refine ⟨fun idx => if h : idx.1 ≤ m + 1 then v ⟨idx.1, by omega⟩ else y, ?_, ?_, ?_⟩
        · simp [hv0]
        · simp
        · intro i
          by_cases hi : i.1 < m + 1
          · have hi1 : i.1 ≤ m + 1 := by omega
            have hi2 : i.1 + 1 ≤ m + 1 := by omega
            simp only [hi1, hi2, ↓reduceDIte]
            exact hstep ⟨i.1, hi⟩
          · have hieq : i.1 = m + 1 := by omega
            have hi1 : i.1 ≤ m + 1 := by omega
            have hi2 : ¬ (i.1 + 1 ≤ m + 1) := by omega
            simp only [hi1, hi2, ↓reduceDIte]
            have hveq : v ⟨i.1, by omega⟩ = c := by
              convert hvm using 2
              exact Fin.ext hieq
            rw [hveq]
            exact h2
    obtain ⟨v, hv0, hvk, hstep⟩ := hverts k a₁ a₂ hk
    have hcard_lt : Fintype.card A < Fintype.card (Fin (k + 2)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hvij⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard_lt
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hvij.symm (by omega)
    have hreach : ∀ (d : ℕ) (p q : Fin (k + 2)), q.1 = p.1 + d + 1 →
        (v p, v q) ∈ relIterComp (relSub R R) d := by
      intro d
      induction d with
      | zero =>
        intro p q hq
        have hqeq : q = ⟨p.1 + 1, by omega⟩ := Fin.ext (by omega)
        rw [hqeq]
        exact hstep ⟨p.1, by omega⟩
      | succ d ih =>
        intro p q hq
        let q' : Fin (k + 2) := ⟨p.1 + d + 1, by omega⟩
        have h1 : (v p, v q') ∈ relIterComp (relSub R R) d := ih p q' rfl
        have h2 : (v q', v q) ∈ relSub R R := by
          have hqeq : q = ⟨q'.1 + 1, by dsimp [q']; omega⟩ := Fin.ext (by dsimp [q']; omega)
          rw [hqeq]
          exact hstep ⟨q'.1, by dsimp [q']; omega⟩
        exact ⟨v q', h1, h2⟩
    have hcomp_add : ∀ {m₁ m₂ : ℕ} {x y z : A},
        (x, y) ∈ relIterComp (relSub R R) m₁ →
        (y, z) ∈ relIterComp (relSub R R) m₂ →
        (x, z) ∈ relIterComp (relSub R R) (m₁ + m₂ + 1) := by
      intro m₁ m₂
      induction m₂ with
      | zero => intro x y z h1 h2; exact ⟨y, h1, h2⟩
      | succ m₂ ih =>
        intro x y z h1 ⟨w, h2, h3⟩
        exact ⟨w, ih h1 h2, h3⟩
    have hshort : ∃ k' < k, (a₁, a₂) ∈ relIterComp (relSub R R) k' := by
      by_cases hi0 : i.1 = 0
      · by_cases hjk : j.1 = k + 1
        · have haeq : a₁ = a₂ := by
            rw [← hv0, ← hvk]
            have hi' : (0 : Fin (k + 2)) = i := Fin.ext hi0.symm
            have hj' : (⟨k + 1, by omega⟩ : Fin (k + 2)) = j := Fin.ext hjk.symm
            rw [hi', hj', hvij]
          exact ⟨0, by omega, by rw [haeq]; exact hrefl a₂⟩
        · have hjlt : j.1 < k + 1 := by omega
          have h2 := hreach (k - j.1) j ⟨k + 1, by omega⟩ (by dsimp only; omega)
          rw [hvk, ← hvij, show i = 0 from Fin.ext hi0, hv0] at h2
          exact ⟨k - j.1, by omega, h2⟩
      · by_cases hjk : j.1 = k + 1
        · have h1 := hreach (i.1 - 1) 0 i (by simp only [Fin.val_zero]; omega)
          rw [hv0, hvij, show j = ⟨k + 1, by omega⟩ from Fin.ext hjk, hvk] at h1
          exact ⟨i.1 - 1, by omega, h1⟩
        · have hjlt : j.1 < k + 1 := by omega
          have h1 := hreach (i.1 - 1) 0 i (by simp only [Fin.val_zero]; omega)
          have h2 := hreach (k - j.1) j ⟨k + 1, by omega⟩ (by dsimp only; omega)
          rw [hv0] at h1
          rw [hvk, ← hvij] at h2
          exact ⟨(i.1 - 1) + (k - j.1) + 1, by omega, hcomp_add h1 h2⟩
    obtain ⟨k', hk'lt, hk'mem⟩ := hshort
    exact Nat.find_min hex hk'lt hk'mem
  intro a₁ a₂
  constructor
  · exact hto_rtg _ a₁ a₂
  · intro h
    obtain ⟨k, hkle, hk⟩ := hpath_short a₁ a₂ h
    exact hle_iter hkle hk

/-- The linkedness congruence of a subdirect subuniverse `R ≤_sd 𝒜 × ℬ` (Appendix A.2). -/
@[expose] def linkedCongruence {σ : AlgSignature.{u}} {A : Type v} {B : Type w} [Fintype A]
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {R : Set (A × B)}
    (hR : (𝒜.prod ℬ).IsSubuniverse R) (hsub : ∀ a : A, ∃ b : B, (a, b) ∈ R) :
    𝒜.Congruence where
  rel a₁ a₂ := (a₁, a₂) ∈ relIterComp (relSub R R) (Fintype.card A)
  iseqv := by
    have hiff := relIterComp_relSub_eq_eqvGen hsub
    refine ⟨fun a => (hiff a a).mpr Relation.ReflTransGen.refl, ?_, ?_⟩
    · intro a₁ a₂ h
      rw [hiff] at h ⊢
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨b, h1, h2⟩ := hstep
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨b, h2, h1⟩) ih
    · intro a₁ a₂ a₃ h₁ h₂
      rw [hiff] at h₁ h₂ ⊢
      exact h₁.trans h₂
  compat s x y hxy :=
    isSubuniverse_relIterComp (isSubuniverse_relSub hR hR) (Fintype.card A)
      s (fun i => (x i, y i)) hxy

/-- For a simple finite algebra `𝒜`, every irredundant subdirect binary subpower `R ≤_sd 𝒜²` is
linked (Appendix A.2). -/
theorem isLinked_of_simple_irredundant {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hsimp : 𝒜.IsSimple) {R : Set (A × A)}
    (hR : (𝒜.prod 𝒜).IsSubuniverse R) (hsub : IsSubdirect₂ R)
    (hirr : IsIrredundant (binToRel2 R)) :
    IsLinked R := by
  have : Fintype A := Fintype.ofFinite A
  let θ := linkedCongruence hR hsub.1
  rcases hsimp.2 θ with hbot | htop
  · exfalso
    apply hirr
    refine ⟨0, 1, by decide, ?_⟩
    have hleft : ∀ a₁ a₂ b, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂ := by
      intro a₁ a₂ b h1 h2
      have hrel : θ.rel a₁ a₂ :=
        (relIterComp_relSub_eq_eqvGen hsub.1 a₁ a₂).mpr (Relation.ReflTransGen.single ⟨b, h1, h2⟩)
      rw [hbot] at hrel
      exact hrel
    have hinj : ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := by
      classical
      choose f hf using hsub.2
      have hfsurj : Function.Surjective f := by
        intro a
        obtain ⟨b, hb⟩ := hsub.1 a
        exact ⟨b, hleft (f b) a b (hf b) hb⟩
      have hfinj : Function.Injective f := Finite.injective_iff_surjective.mpr hfsurj
      intro a b₁ b₂ h1 h2
      apply hfinj
      rw [hleft (f b₁) a b₁ (hf b₁) h1, hleft (f b₂) a b₂ (hf b₂) h2]
    classical
    choose efun hefun using hsub.1
    have heinj : Function.Injective efun := fun a₁ a₂ h => by
      have h2 := hefun a₂
      rw [← h] at h2
      exact hleft a₁ a₂ (efun a₁) (hefun a₁) h2
    have hebij : Function.Bijective efun :=
      ⟨heinj, Finite.injective_iff_surjective.mp heinj⟩
    refine ⟨Equiv.ofBijective efun hebij, fun a b => ?_⟩
    constructor
    · rintro ⟨x, hxR, hx0, hx1⟩
      change (x 0, x 1) ∈ R at hxR
      rw [hx0, hx1] at hxR
      exact hinj a b (efun a) hxR (hefun a)
    · rintro rfl
      exact ⟨![a, efun a], hefun a, rfl, rfl⟩
  · refine ⟨Fintype.card A, ?_⟩
    ext ⟨a₁, a₂⟩
    have hfst : Prod.fst '' R = Set.univ := by
      ext a
      simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
        iff_true]
      exact hsub.1 a
    rw [hfst, Set.univ_prod_univ]
    simp only [Set.mem_univ, iff_true]
    have hrel : θ.rel a₁ a₂ := by rw [htop]; trivial
    exact hrel

end Papers.arxiv_2104_11808
