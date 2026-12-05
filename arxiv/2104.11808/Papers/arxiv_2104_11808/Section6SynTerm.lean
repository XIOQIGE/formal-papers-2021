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
public import Papers.arxiv_2104_11808.Section6Omitting

import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.Section4Edges
import Papers.arxiv_2104_11808.Section4Connected
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Part 4a): Syntactic Terms, `a`-Free Closure, and the `3`-Absorption Loop Lemma

This module provides foundational universal-algebraic infrastructure for Theorem 6.1:
- Dependent products `FinAlg.pi` and syntactic `σ`-terms `SynTerm` with uniform evaluation;
- Closure of `IsAFree` under subalgebras, quotients, isomorphisms, binary products, and finite
  powers, together with `isAFree_iff_no_subalg_abelian_quotient` and `isTaylor_of_isAFree`;
- `FinAlg.IsAbs3Free` and `isPolynomiallyComplete_quotient_of_isMaximal`;
- `loop_of_subdirect_abs3`: every subdirect binary relation `S ≤_sd B × B` absorbed by an
  idempotent ternary operation with respect to `Δ_B` contains a diagonal element `(y, y) ∈ S`.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

namespace Papers.arxiv_2104_11808

universe u v w

public section

/-! ### Dependent Product Algebras and Syntactic Terms -/

/-- Dependent product of a family of `σ`-algebras. -/
@[expose] def FinAlg.pi {σ : AlgSignature.{u}} {ι : Type w} {Q : ι → Type v}
    (𝒬 : ∀ i, FinAlg σ (Q i)) : FinAlg σ (∀ i, Q i) where
  interp s x i := (𝒬 i).interp s (fun r => x r i)

/-- Coordinate evaluation of a basic operation in a dependent product `FinAlg.pi`. -/
theorem FinAlg.pi_interp_apply {σ : AlgSignature.{u}} {ι : Type w} {Q : ι → Type v}
    (𝒬 : ∀ i, FinAlg σ (Q i)) (s : σ.Sym) (x : Fin (σ.arity s) → ∀ i, Q i) (i : ι) :
    (FinAlg.pi 𝒬).interp s x i = (𝒬 i).interp s (fun r => x r i) := rfl

/-- Dependent product preserves idempotence. -/
theorem FinAlg.pi_idempotent {σ : AlgSignature.{u}} {ι : Type w} {Q : ι → Type v}
    {𝒬 : ∀ i, FinAlg σ (Q i)} (hid : ∀ i, (𝒬 i).IsIdempotent) :
    (FinAlg.pi 𝒬).IsIdempotent :=
  fun s x => funext fun i => hid i s (x i)

/-- A syntactic `n`-ary term over signature `σ`. -/
inductive SynTerm (σ : AlgSignature.{u}) (n : ℕ) : Type u
  | var : Fin n → SynTerm σ n
  | app (s : σ.Sym) (args : Fin (σ.arity s) → SynTerm σ n) : SynTerm σ n

/-- Evaluate a syntactic term in an algebra `𝒜`. -/
@[expose] def SynTerm.eval {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) {n : ℕ} :
    SynTerm σ n → (Fin n → A) → A
  | .var i, x => x i
  | .app s args, x => 𝒜.interp s (fun r => SynTerm.eval 𝒜 (args r) x)

/-- Every syntactic term of positive arity evaluates to a term operation. -/
theorem SynTerm.eval_termOp {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A)
    {n : ℕ} (hn : 0 < n) (τ : SynTerm σ n) : 𝒜.TermOp n (τ.eval 𝒜) := by
  induction τ with
  | var i => exact FinAlg.TermOp.proj i
  | app s args ih => exact FinAlg.TermOp.comp s hn ih

/-- Every `𝒜.TermOp n f` is the evaluation of a syntactic term. -/
theorem SynTerm.of_termOp {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {n : ℕ} {f : (Fin n → A) → A} (hf : 𝒜.TermOp n f) :
    ∃ τ : SynTerm σ n, τ.eval 𝒜 = f := by
  induction hf with
  | proj i => exact ⟨.var i, rfl⟩
  | comp s _ _ ih =>
    choose ts hts using ih
    refine ⟨.app s ts, funext fun x => ?_⟩
    change 𝒜.interp s (fun r => (ts r).eval 𝒜 x) = _
    congr 1; funext r; exact congrFun (hts r) x

/-- Homomorphisms commute with evaluation of syntactic terms. -/
theorem SynTerm.map_hom {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (φ : 𝒜.Hom ℬ) {n : ℕ} (τ : SynTerm σ n)
    (x : Fin n → A) : φ.toFun (τ.eval 𝒜 x) = τ.eval ℬ (fun i => φ.toFun (x i)) := by
  induction τ with
  | var i => rfl
  | app s args ih =>
    change φ.toFun (𝒜.interp s _) = ℬ.interp s _
    rw [φ.map_interp]
    congr 1; funext r; exact ih r

/-- Syntactic term evaluation on a subalgebra agrees with evaluation in the ambient algebra. -/
theorem SynTerm.eval_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} (τ : SynTerm σ n) (x : Fin n → B) :
    (τ.eval (𝒜.restrict B hB) x).1 = τ.eval 𝒜 (fun i => (x i).1) := by
  induction τ with
  | var i => rfl
  | app s args ih =>
    change 𝒜.interp s (fun r => (SynTerm.eval (𝒜.restrict B hB) (args r) x).1) =
      𝒜.interp s (fun r => SynTerm.eval 𝒜 (args r) (fun i => (x i).1))
    congr 1; funext r; exact ih r

/-- Syntactic term evaluation on a binary product acts coordinatewise. -/
theorem SynTerm.eval_prod {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} (τ : SynTerm σ n) (x : Fin n → A × B) :
    τ.eval (𝒜.prod ℬ) x = (τ.eval 𝒜 (fun i => (x i).1), τ.eval ℬ (fun i => (x i).2)) := by
  induction τ with
  | var i => rfl
  | app s args ih =>
    change (𝒜.interp s _, ℬ.interp s _) = _
    congr 1
    · congr 1; funext r; exact congrArg Prod.fst (ih r)
    · congr 1; funext r; exact congrArg Prod.snd (ih r)

/-- Syntactic term evaluation on a dependent product acts coordinatewise. -/
theorem SynTerm.eval_pi {σ : AlgSignature.{u}} {ι : Type w} {Q : ι → Type v}
    {𝒬 : ∀ i, FinAlg σ (Q i)} {n : ℕ} (τ : SynTerm σ n) (x : Fin n → ∀ i, Q i) (j : ι) :
    τ.eval (FinAlg.pi 𝒬) x j = τ.eval (𝒬 j) (fun r => x r j) := by
  induction τ with
  | var i => rfl
  | app s args ih =>
    change (𝒬 j).interp s (fun r => SynTerm.eval (FinAlg.pi 𝒬) (args r) x j) = _
    congr 1; funext r; exact ih r

/-- Syntactic term evaluation on a power acts coordinatewise. -/
theorem SynTerm.eval_pow {σ : AlgSignature.{u}} {A : Type v} {I : Type w}
    {𝒜 : FinAlg σ A} {n : ℕ} (τ : SynTerm σ n) (x : Fin n → I → A) (j : I) :
    τ.eval (𝒜.pow I) x j = τ.eval 𝒜 (fun i => x i j) := by
  induction τ with
  | var i => rfl
  | app s args ih =>
    change 𝒜.interp s (fun r => SynTerm.eval (𝒜.pow I) (args r) x j) = _
    congr 1; funext r; exact ih r

/-- Syntactic term evaluation on a quotient commutes with `Quotient.mk`. -/
theorem SynTerm.eval_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) {n : ℕ} (τ : SynTerm σ n) (x : Fin n → A) :
    τ.eval (𝒜.quotient θ) (fun i => Quotient.mk θ.toSetoid (x i)) =
      Quotient.mk θ.toSetoid (τ.eval 𝒜 x) :=
  (τ.map_hom (𝒜.quotientHom θ) x).symm

/-- A cyclic syntactic term remains cyclic on subalgebras. -/
theorem SynTerm.isCyclic_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) {n : ℕ} {τ : SynTerm σ n}
    (hcyc : IsCyclic (τ.eval 𝒜)) : IsCyclic (τ.eval (𝒜.restrict B hB)) := fun x => by
  apply Subtype.ext
  rw [τ.eval_restrict hB, τ.eval_restrict hB]
  exact hcyc (fun i => (x i).1)

/-- A cyclic syntactic term remains cyclic on quotients. -/
theorem SynTerm.isCyclic_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) {n : ℕ} {τ : SynTerm σ n}
    (hcyc : IsCyclic (τ.eval 𝒜)) : IsCyclic (τ.eval (𝒜.quotient θ)) := fun q => by
  choose x hx using fun i => Quotient.exists_rep (q i)
  have hq : q = fun i => Quotient.mk θ.toSetoid (x i) := funext fun i => (hx i).symm
  rw [hq, τ.eval_quotient θ, τ.eval_quotient θ]
  exact congrArg (Quotient.mk θ.toSetoid) (hcyc x)

/-- A cyclic syntactic term remains cyclic on binary products. -/
theorem SynTerm.isCyclic_prod {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} {τ : SynTerm σ n}
    (hA : IsCyclic (τ.eval 𝒜)) (hB : IsCyclic (τ.eval ℬ)) :
    IsCyclic (τ.eval (𝒜.prod ℬ)) := fun x => by
  rw [τ.eval_prod, τ.eval_prod, hA (fun i => (x i).1), hB (fun i => (x i).2)]

/-- A cyclic syntactic term remains cyclic on dependent products. -/
theorem SynTerm.isCyclic_pi {σ : AlgSignature.{u}} {ι : Type w} {Q : ι → Type v}
    {𝒬 : ∀ i, FinAlg σ (Q i)} {n : ℕ} {τ : SynTerm σ n}
    (hQ : ∀ i, IsCyclic (τ.eval (𝒬 i))) : IsCyclic (τ.eval (FinAlg.pi 𝒬)) := fun x =>
  funext fun j => by
    rw [τ.eval_pi, τ.eval_pi]
    exact hQ j (fun i => x i j)

/-- A cyclic syntactic term remains cyclic on powers. -/
theorem SynTerm.isCyclic_pow {σ : AlgSignature.{u}} {A : Type v} {I : Type w}
    {𝒜 : FinAlg σ A} {n : ℕ} {τ : SynTerm σ n}
    (hA : IsCyclic (τ.eval 𝒜)) : IsCyclic (τ.eval (𝒜.pow I)) := fun x => funext fun j => by
  rw [τ.eval_pow, τ.eval_pow]
  exact hA (fun i => x i j)

/-! ### `IsAFree` Closure Properties and `IsAFree → IsTaylor` -/

/-- Abelianness pulls back along any injective homomorphism. -/
private theorem isAbelian_of_inj_hom {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (φ : 𝒜.Hom ℬ) (hinj : Function.Injective φ.toFun)
    (hab : ℬ.IsAbelian) : 𝒜.IsAbelian := by
  obtain ⟨ξ, hξd, hξo⟩ := hab
  refine ⟨{
    rel := fun p q => ξ.rel (φ.toFun p.1, φ.toFun p.2) (φ.toFun q.1, φ.toFun q.2)
    iseqv := ⟨fun _ => ξ.iseqv.1 _, fun h => ξ.iseqv.2 h, fun h1 h2 => ξ.iseqv.3 h1 h2⟩
    compat := fun s ps qs hpq => by
      have hc := ξ.compat s (fun i => (φ.toFun (ps i).1, φ.toFun (ps i).2))
        (fun i => (φ.toFun (qs i).1, φ.toFun (qs i).2)) hpq
      change ξ.rel (φ.toFun (𝒜.interp s (fun i => (ps i).1)),
        φ.toFun (𝒜.interp s (fun i => (ps i).2)))
        (φ.toFun (𝒜.interp s (fun i => (qs i).1)),
        φ.toFun (𝒜.interp s (fun i => (qs i).2)))
      rw [φ.map_interp, φ.map_interp, φ.map_interp, φ.map_interp]
      exact hc },
    fun p q => hξd (φ.toFun p) (φ.toFun q),
    fun p q r h => hinj (hξo (φ.toFun p) (φ.toFun q) (φ.toFun r) h)⟩

/-- Abelianness transfers forward across algebraic isomorphisms. -/
private theorem isAbelian_of_iso_fwd {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (e : FinAlg.Iso 𝒜 ℬ) (hab : 𝒜.IsAbelian) :
    ℬ.IsAbelian := by
  let ψ : ℬ.Hom 𝒜 :=
    { toFun := e.toEquiv.symm
      map_interp := fun s x => e.toEquiv.injective (by
        rw [e.toEquiv.apply_symm_apply, e.map_interp]
        congr 1; funext i; exact (e.toEquiv.apply_symm_apply (x i)).symm) }
  exact isAbelian_of_inj_hom ψ e.toEquiv.symm.injective hab

/-- `𝒜` is `a`-free iff no subalgebra of `𝒜` has a nontrivial abelian quotient. -/
theorem isAFree_iff_no_subalg_abelian_quotient {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} :
    𝒜.IsAFree ↔
      ∀ (B : Set A) (hB : 𝒜.IsSubuniverse B) (θ : (𝒜.restrict B hB).Congruence),
        θ.IsProper → ¬ ((𝒜.restrict B hB).quotient θ).IsAbelian := by
  constructor
  · intro hA B hB θ hθprop hθab
    have hex : ∃ x y : B, ¬ θ.rel x y := by
      by_contra hall; push Not at hall
      apply hθprop; ext u v; exact ⟨fun _ => trivial, fun _ => hall u v⟩
    obtain ⟨x, y, hxy⟩ := hex
    have hsub : 𝒜.sgPair x.1 y.1 ⊆ B :=
      𝒜.sg_min hB (by rintro z (rfl | rfl); exacts [x.2, y.2])
    let ι : 𝒜.sgPair x.1 y.1 → B := fun z => ⟨z.1, hsub z.2⟩
    let η : (𝒜.sgPairAlg x.1 y.1).Congruence :=
      { rel := fun u v => θ.rel (ι u) (ι v)
        iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => θ.compat s (fun i => ι (us i)) (fun i => ι (vs i)) huv }
    have hηprop : η.IsProper := fun htop => hxy (by
      have h : η.rel ⟨x.1, 𝒜.left_mem_sgPair x.1 y.1⟩ ⟨y.1, 𝒜.right_mem_sgPair x.1 y.1⟩ := by
        rw [htop]; trivial
      exact h)
    let f : Quotient η.toSetoid → Quotient θ.toSetoid :=
      Quotient.lift (fun u => Quotient.mk θ.toSetoid (ι u)) (fun _ _ h => Quotient.sound h)
    have hfinj : Function.Injective f := fun q₁ q₂ h => by
      induction q₁ using Quotient.ind with | _ u₁ =>
      induction q₂ using Quotient.ind with | _ u₂ =>
      exact Quotient.sound (show θ.rel (ι u₁) (ι u₂) from Quotient.exact h)
    let φ : ((𝒜.sgPairAlg x.1 y.1).quotient η).Hom ((𝒜.restrict B hB).quotient θ) :=
      { toFun := f
        map_interp := fun s qs => by
          choose us hus using fun i => Quotient.exists_rep (qs i)
          rw [show qs = fun i => Quotient.mk η.toSetoid (us i) from funext fun i => (hus i).symm,
            FinAlg.quotient_interp_mk]
          change Quotient.mk θ.toSetoid (ι ((𝒜.sgPairAlg x.1 y.1).interp s us)) =
            ((𝒜.restrict B hB).quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (ι (us i)))
          rw [FinAlg.quotient_interp_mk]; rfl }
    exact hA x.1 y.1 ⟨η, hηprop, isAbelian_of_inj_hom φ hfinj hθab⟩
  · intro hno a b ⟨θ, hθprop, hθab⟩
    exact hno (𝒜.sgPair a b) (𝒜.sg_isSubuniverse {a, b}) θ hθprop hθab

/-- Every finite idempotent `a`-free algebra is Taylor. -/
theorem isTaylor_of_isAFree {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) : 𝒜.IsTaylor := by
  rw [isTaylor_iff_no_subalg_quotient_proj hid]
  rintro B hB θ ⟨⟨e⟩, hproj⟩
  have hθprop : θ.IsProper := fun htop => Bool.false_ne_true (by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm false)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (e.symm true)
    have hrel : θ.rel x y := by rw [htop]; trivial
    have hq : Quotient.mk θ.toSetoid x = Quotient.mk θ.toSetoid y := Quotient.sound hrel
    rw [hx, hy] at hq
    exact (((congrArg e hq).trans (e.apply_symm_apply true)).symm.trans
      (e.apply_symm_apply false)).symm)
  exact isAFree_iff_no_subalg_abelian_quotient.mp hA B hB θ hθprop
    (isAbelian_of_isProjectionAlg hproj)

/-- `IsAFree` passes to subalgebras. -/
theorem isAFree_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} (hB : 𝒜.IsSubuniverse B) (hA : 𝒜.IsAFree) :
    (𝒜.restrict B hB).IsAFree := by
  rw [isAFree_iff_no_subalg_abelian_quotient] at hA ⊢
  intro C hC θ hθprop hθab
  let C' : Set A := {a | ∃ h : a ∈ B, (⟨a, h⟩ : B) ∈ C}
  have hC' : 𝒜.IsSubuniverse C' := fun s xs hxs =>
    ⟨hB s xs (fun i => (hxs i).1), hC s (fun i => ⟨xs i, (hxs i).1⟩) (fun i => (hxs i).2)⟩
  let e : C' ≃ C :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let θ' : (𝒜.restrict C' hC').Congruence :=
    { rel := fun u v => θ.rel (e u) (e v)
      iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => θ.compat s (fun i => e (us i)) (fun i => e (vs i)) huv }
  have hθ'prop : θ'.IsProper := fun htop => hθprop (by
    ext u v; have h : θ'.rel (e.symm u) (e.symm v) := by rw [htop]; trivial
    exact ⟨fun _ => trivial, fun _ => h⟩)
  let qe : Quotient θ.toSetoid ≃ Quotient θ'.toSetoid :=
    { toFun := Quotient.lift (fun u => Quotient.mk θ'.toSetoid (e.symm u))
        (fun _ _ h => Quotient.sound h)
      invFun := Quotient.lift (fun u => Quotient.mk θ.toSetoid (e u))
        (fun _ _ h => Quotient.sound h)
      left_inv := fun q => by induction q using Quotient.ind with | _ u => rfl
      right_inv := fun q => by induction q using Quotient.ind with | _ u => rfl }
  have hiso : FinAlg.Iso (((𝒜.restrict B hB).restrict C hC).quotient θ)
      ((𝒜.restrict C' hC').quotient θ') :=
    { toEquiv := qe
      map_interp := fun s qs => by
        choose us hus using fun i => Quotient.exists_rep (qs i)
        rw [show qs = fun i => Quotient.mk θ.toSetoid (us i) from funext fun i => (hus i).symm,
          FinAlg.quotient_interp_mk]
        change Quotient.mk θ'.toSetoid (e.symm _) =
          ((𝒜.restrict C' hC').quotient θ').interp s
            (fun i => Quotient.mk θ'.toSetoid (e.symm (us i)))
        rw [FinAlg.quotient_interp_mk]; rfl }
  exact hA C' hC' θ' hθ'prop (isAbelian_of_iso_fwd hiso hθab)

/-- `IsAFree` passes to quotients. -/
theorem isAFree_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (η : 𝒜.Congruence) (hA : 𝒜.IsAFree) : (𝒜.quotient η).IsAFree := by
  rw [isAFree_iff_no_subalg_abelian_quotient] at hA ⊢
  intro C hC θ hθprop hθab
  let C' : Set A := {a | Quotient.mk η.toSetoid a ∈ C}
  have hC' : 𝒜.IsSubuniverse C' := fun s xs hxs => by
    change Quotient.mk η.toSetoid (𝒜.interp s xs) ∈ C
    rw [← FinAlg.quotient_interp_mk]
    exact hC s (fun i => Quotient.mk η.toSetoid (xs i)) hxs
  let φ : C' → C := fun a => ⟨Quotient.mk η.toSetoid a.1, a.2⟩
  have hφ_surj : Function.Surjective φ := fun c => by
    obtain ⟨a, ha⟩ := Quotient.exists_rep c.1
    exact ⟨⟨a, by change Quotient.mk η.toSetoid a ∈ C; rw [ha]; exact c.2⟩, Subtype.ext ha⟩
  let θ' : (𝒜.restrict C' hC').Congruence :=
    { rel := fun u v => θ.rel (φ u) (φ v)
      iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => by
        have hc := θ.compat s (fun i => φ (us i)) (fun i => φ (vs i)) huv
        have hm : ∀ ws : Fin (σ.arity s) → C',
            φ ((𝒜.restrict C' hC').interp s ws) =
              ((𝒜.quotient η).restrict C hC).interp s (fun i => φ (ws i)) := fun ws => by
          apply Subtype.ext
          change Quotient.mk η.toSetoid (𝒜.interp s (fun i => (ws i).1)) =
            (𝒜.quotient η).interp s (fun i => Quotient.mk η.toSetoid (ws i).1)
          rw [FinAlg.quotient_interp_mk]
        rw [hm us, hm vs]; exact hc }
  have hθ'prop : θ'.IsProper := fun htop => hθprop (by
    ext u v; obtain ⟨a, rfl⟩ := hφ_surj u; obtain ⟨b, rfl⟩ := hφ_surj v
    have h : θ'.rel a b := by rw [htop]; trivial
    exact ⟨fun _ => trivial, fun _ => h⟩)
  let qmap : Quotient θ'.toSetoid → Quotient θ.toSetoid :=
    Quotient.lift (fun u => Quotient.mk θ.toSetoid (φ u)) (fun _ _ h => Quotient.sound h)
  have hqbij : Function.Bijective qmap := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.ind with | _ u₁ =>
      induction q₂ using Quotient.ind with | _ u₂ =>
      exact Quotient.sound (show θ.rel (φ u₁) (φ u₂) from Quotient.exact h)
    · induction q using Quotient.ind with | _ c =>
      obtain ⟨u, rfl⟩ := hφ_surj c
      exact ⟨Quotient.mk θ'.toSetoid u, rfl⟩
  let qe : Quotient θ'.toSetoid ≃ Quotient θ.toSetoid := Equiv.ofBijective qmap hqbij
  have hiso : FinAlg.Iso ((𝒜.restrict C' hC').quotient θ')
      (((𝒜.quotient η).restrict C hC).quotient θ) :=
    { toEquiv := qe
      map_interp := fun s qs => by
        choose us hus using fun i => Quotient.exists_rep (qs i)
        rw [show qs = fun i => Quotient.mk θ'.toSetoid (us i) from funext fun i => (hus i).symm,
          FinAlg.quotient_interp_mk]
        change Quotient.mk θ.toSetoid (φ ((𝒜.restrict C' hC').interp s us)) =
          (((𝒜.quotient η).restrict C hC).quotient θ).interp s
            (fun i => Quotient.mk θ.toSetoid (φ (us i)))
        rw [FinAlg.quotient_interp_mk]
        congr 1; apply Subtype.ext
        change Quotient.mk η.toSetoid (𝒜.interp s (fun i => (us i).1)) =
          (𝒜.quotient η).interp s (fun i => Quotient.mk η.toSetoid (us i).1)
        rw [FinAlg.quotient_interp_mk] }
  let hiso_symm : FinAlg.Iso (((𝒜.quotient η).restrict C hC).quotient θ)
      ((𝒜.restrict C' hC').quotient θ') :=
    { toEquiv := hiso.toEquiv.symm
      map_interp := fun s x => hiso.toEquiv.injective (by
        rw [hiso.toEquiv.apply_symm_apply, hiso.map_interp]
        congr 1; funext i; exact (hiso.toEquiv.apply_symm_apply (x i)).symm) }
  exact hA C' hC' θ' hθ'prop (isAbelian_of_iso_fwd hiso_symm hθab)

/-- `IsAFree` passes across algebraic isomorphisms. -/
theorem isAFree_of_iso {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (e : FinAlg.Iso 𝒜 ℬ) (hA : 𝒜.IsAFree) :
    ℬ.IsAFree := by
  rw [isAFree_iff_no_subalg_abelian_quotient] at hA ⊢
  intro C hC θ hθprop hθab
  let C' : Set A := e.toEquiv ⁻¹' C
  have hC' : 𝒜.IsSubuniverse C' := fun s xs hxs => by
    change e.toEquiv (𝒜.interp s xs) ∈ C
    rw [e.map_interp]; exact hC s (fun i => e.toEquiv (xs i)) hxs
  let eC : C' ≃ C :=
    { toFun := fun a => ⟨e.toEquiv a.1, a.2⟩
      invFun := fun b => ⟨e.toEquiv.symm b.1, by
        change e.toEquiv (e.toEquiv.symm b.1) ∈ C; rw [e.toEquiv.apply_symm_apply]; exact b.2⟩
      left_inv := fun a => Subtype.ext (e.toEquiv.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.toEquiv.apply_symm_apply b.1) }
  let θ' : (𝒜.restrict C' hC').Congruence :=
    { rel := fun u v => θ.rel (eC u) (eC v)
      iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
      compat := fun s us vs huv => by
        have hc := θ.compat s (fun i => eC (us i)) (fun i => eC (vs i)) huv
        have hm : ∀ ws : Fin (σ.arity s) → C',
            eC ((𝒜.restrict C' hC').interp s ws) =
              (ℬ.restrict C hC).interp s (fun i => eC (ws i)) := fun ws =>
          Subtype.ext (e.map_interp s (fun i => (ws i).1))
        rw [hm us, hm vs]; exact hc }
  have hθ'prop : θ'.IsProper := fun htop => hθprop (by
    ext u v; have h : θ'.rel (eC.symm u) (eC.symm v) := by rw [htop]; trivial
    exact ⟨fun _ => trivial, fun _ => by simpa [θ'] using h⟩)
  let qe : Quotient θ.toSetoid ≃ Quotient θ'.toSetoid :=
    { toFun := Quotient.lift (fun b => Quotient.mk θ'.toSetoid (eC.symm b))
        (fun _ _ h => Quotient.sound (show θ.rel (eC (eC.symm _)) (eC (eC.symm _)) by
          rw [eC.apply_symm_apply, eC.apply_symm_apply]; exact h))
      invFun := Quotient.lift (fun a => Quotient.mk θ.toSetoid (eC a))
        (fun _ _ h => Quotient.sound h)
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ b => exact congrArg (Quotient.mk θ.toSetoid) (eC.apply_symm_apply b)
      right_inv := fun q => by
        induction q using Quotient.ind with
        | _ a => exact congrArg (Quotient.mk θ'.toSetoid) (eC.symm_apply_apply a) }
  have hiso : FinAlg.Iso ((ℬ.restrict C hC).quotient θ) ((𝒜.restrict C' hC').quotient θ') :=
    { toEquiv := qe
      map_interp := fun s qs => by
        choose us hus using fun i => Quotient.exists_rep (qs i)
        rw [show qs = fun i => Quotient.mk θ.toSetoid (us i) from funext fun i => (hus i).symm,
          FinAlg.quotient_interp_mk]
        change Quotient.mk θ'.toSetoid (eC.symm _) =
          ((𝒜.restrict C' hC').quotient θ').interp s
            (fun i => Quotient.mk θ'.toSetoid (eC.symm (us i)))
        rw [FinAlg.quotient_interp_mk]
        congr 1; apply eC.injective
        rw [eC.apply_symm_apply]
        apply Subtype.ext
        change ℬ.interp s (fun i => (us i).1) = e.toEquiv (𝒜.interp s (fun i => (eC.symm (us i)).1))
        rw [e.map_interp]
        congr 1; funext i; exact (e.toEquiv.apply_symm_apply (us i).1).symm }
  exact hA C' hC' θ' hθ'prop (isAbelian_of_iso_fwd hiso hθab)

/-- Helper: if `φ : 𝒰 → 𝒞` is a surjective homomorphism whose kernel lies inside a proper
congruence `η` on `𝒰`, then `𝒰 / η` is isomorphic to a proper quotient of `𝒞`. -/
private theorem exists_proper_quotient_iso_of_ker_le {σ : AlgSignature.{u}} {U : Type v}
    {C : Type w} {𝒰 : FinAlg σ U} {𝒞 : FinAlg σ C} (φ : 𝒰.Hom 𝒞)
    (hsurj : Function.Surjective φ.toFun) {η : 𝒰.Congruence} (hηprop : η.IsProper)
    (hle : ∀ x y : U, φ.toFun x = φ.toFun y → η.rel x y) :
    ∃ (θ : 𝒞.Congruence), θ.IsProper ∧ Nonempty (FinAlg.Iso (𝒰.quotient η) (𝒞.quotient θ)) := by
  let θ : 𝒞.Congruence :=
    { rel := fun a b => ∀ x y : U, φ.toFun x = a → φ.toFun y = b → η.rel x y
      iseqv := ⟨fun _ x y hx hy => hle x y (hx.trans hy.symm),
        fun h x y hx hy => η.iseqv.symm (h y x hy hx),
        fun {a b c} h12 h23 x z hx hz => by
          obtain ⟨y, hy⟩ := hsurj b
          exact η.iseqv.trans (h12 x y hx hy) (h23 y z hy hz)⟩
      compat := fun s as bs hab x y hx hy => by
        choose xs hxs using fun i => hsurj (as i)
        choose ys hys using fun i => hsurj (bs i)
        have h1 : η.rel x (𝒰.interp s xs) := hle x _ (hx.trans (by
          rw [φ.map_interp]; congr 1; funext i; exact (hxs i).symm))
        have h2 : η.rel (𝒰.interp s xs) (𝒰.interp s ys) :=
          η.compat s xs ys (fun i => hab i (xs i) (ys i) (hxs i) (hys i))
        have h3 : η.rel (𝒰.interp s ys) y := hle _ y ((show φ.toFun (𝒰.interp s ys) =
          𝒞.interp s bs by rw [φ.map_interp]; congr 1; funext i; exact hys i).trans hy.symm)
        exact η.iseqv.trans h1 (η.iseqv.trans h2 h3) }
  have hθprop : θ.IsProper := fun htop => hηprop (by
    ext x y; have h : θ.rel (φ.toFun x) (φ.toFun y) := by rw [htop]; trivial
    exact ⟨fun _ => trivial, fun _ => h x y rfl rfl⟩)
  let qmap : Quotient η.toSetoid → Quotient θ.toSetoid :=
    Quotient.lift (fun x => Quotient.mk θ.toSetoid (φ.toFun x)) (fun x y hxy =>
      Quotient.sound fun x' y' hx' hy' =>
        η.iseqv.trans (hle x' x hx') (η.iseqv.trans hxy (hle y y' hy'.symm)))
  have hqbij : Function.Bijective qmap := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.ind with | _ x =>
      induction q₂ using Quotient.ind with | _ y =>
      exact Quotient.sound (Quotient.exact (show Quotient.mk θ.toSetoid (φ.toFun x) =
        Quotient.mk θ.toSetoid (φ.toFun y) from h) x y rfl rfl)
    · induction q using Quotient.ind with | _ c =>
      obtain ⟨x, rfl⟩ := hsurj c
      exact ⟨Quotient.mk η.toSetoid x, rfl⟩
  refine ⟨θ, hθprop, ⟨{
    toEquiv := Equiv.ofBijective qmap hqbij
    map_interp := fun s qs => by
      choose xs hxs using fun i => Quotient.exists_rep (qs i)
      rw [show qs = fun i => Quotient.mk η.toSetoid (xs i) from funext fun i => (hxs i).symm,
        FinAlg.quotient_interp_mk]
      change Quotient.mk θ.toSetoid (φ.toFun (𝒰.interp s xs)) =
        (𝒞.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid (φ.toFun (xs i)))
      rw [FinAlg.quotient_interp_mk, φ.map_interp] }⟩⟩

/-- Binary product of finite idempotent `a`-free algebras is `a`-free. -/
theorem isAFree_prod {σ : AlgSignature.{u}} {A : Type v} {B : Type v} [Finite A] [Finite B]
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (hAid : 𝒜.IsIdempotent) (hBid : ℬ.IsIdempotent)
    (hA : 𝒜.IsAFree) (hB : ℬ.IsAFree) : (𝒜.prod ℬ).IsAFree := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [isAFree_iff_no_subalg_abelian_quotient]
  intro S hS θ hθprop hθab
  have hex : ∃ k : ℕ, ∃ (U : Set (A × B)) (hU : (𝒜.prod ℬ).IsSubuniverse U)
      (η : ((𝒜.prod ℬ).restrict U hU).Congruence),
      Nat.card U = k ∧ η.IsProper ∧ (((𝒜.prod ℬ).restrict U hU).quotient η).IsAbelian :=
    ⟨Nat.card S, S, hS, θ, rfl, hθprop, hθab⟩
  let k₀ := Nat.find hex
  obtain ⟨U, hU, η, hcardU, hηprop, hηab⟩ := Nat.find_spec hex
  let 𝒰 := (𝒜.prod ℬ).restrict U hU
  have hUid : 𝒰.IsIdempotent := fun s u => Subtype.ext (Prod.ext (hAid s u.1.1) (hBid s u.1.2))
  have hT_const : ∀ (T : Set U), 𝒰.IsSubuniverse T → T ≠ Set.univ →
      ∀ x ∈ T, ∀ y ∈ T, η.rel x y := by
    intro T hTsub hTprop x hx y hy
    by_contra hne
    let T' : Set (A × B) := {p | ∃ h : p ∈ U, (⟨p, h⟩ : U) ∈ T}
    have hT'sub : (𝒜.prod ℬ).IsSubuniverse T' := fun s ps hps =>
      ⟨hU s ps (fun i => (hps i).1), hTsub s (fun i => ⟨ps i, (hps i).1⟩) (fun i => (hps i).2)⟩
    let eT : T' ≃ T :=
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ηT : ((𝒜.prod ℬ).restrict T' hT'sub).Congruence :=
      { rel := fun u v => η.rel (eT u).1 (eT v).1
        iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
        compat := fun s us vs huv =>
          η.compat s (fun i => (eT (us i)).1) (fun i => (eT (vs i)).1) huv }
    have hηTprop : ηT.IsProper := fun htop => hne (by
      have h : ηT.rel (eT.symm ⟨x, hx⟩) (eT.symm ⟨y, hy⟩) := by rw [htop]; trivial
      exact h)
    let f : Quotient ηT.toSetoid → Quotient η.toSetoid :=
      Quotient.lift (fun u => Quotient.mk η.toSetoid (eT u).1) (fun _ _ h => Quotient.sound h)
    have hfinj : Function.Injective f := fun q₁ q₂ h => by
      induction q₁ using Quotient.ind with | _ u₁ =>
      induction q₂ using Quotient.ind with | _ u₂ =>
      exact Quotient.sound (show η.rel (eT u₁).1 (eT u₂).1 from Quotient.exact h)
    let φ : (((𝒜.prod ℬ).restrict T' hT'sub).quotient ηT).Hom (𝒰.quotient η) :=
      { toFun := f
        map_interp := fun s qs => by
          choose us hus using fun i => Quotient.exists_rep (qs i)
          rw [show qs = fun i => Quotient.mk ηT.toSetoid (us i) from funext fun i => (hus i).symm,
            FinAlg.quotient_interp_mk]
          change Quotient.mk η.toSetoid (eT _).1 =
            (𝒰.quotient η).interp s (fun i => Quotient.mk η.toSetoid (eT (us i)).1)
          rw [FinAlg.quotient_interp_mk]; rfl }
    have hlt : Nat.card T' < k₀ := by
      have : Fintype U := Fintype.ofFinite U
      have : Fintype T := Fintype.ofFinite T
      dsimp only [k₀]
      rw [← hcardU, Nat.card_congr eT, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      have hne_u : Finset.univ.filter (· ∈ T) ≠ Finset.univ := fun h => hTprop (by
        ext z; simpa using Finset.ext_iff.mp h z)
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
    exact Nat.find_min hex hlt ⟨T', hT'sub, ηT, rfl, hηTprop, isAbelian_of_inj_hom φ hfinj hηab⟩
  have hcong_le : ∀ (κ : 𝒰.Congruence), κ.IsProper → ∀ x y : U, κ.rel x y → η.rel x y := by
    intro κ hκprop x y hxy
    have hblk_prop : κ.block x ≠ Set.univ := fun hall => hκprop (by
      ext a b
      have ha : a ∈ κ.block x := hall ▸ Set.mem_univ a
      have hb : b ∈ κ.block x := hall ▸ Set.mem_univ b
      exact ⟨fun _ => trivial, fun _ => κ.iseqv.trans (κ.iseqv.symm ha) hb⟩)
    exact hT_const (κ.block x) (κ.block_isSubuniverse hUid x) hblk_prop x (κ.iseqv.refl x) y hxy
  have hex_ne : ∃ u v : U, ¬ η.rel u v := by
    by_contra hall; push Not at hall
    apply hηprop; ext u v; exact ⟨fun _ => trivial, fun _ => hall u v⟩
  obtain ⟨u, v, huv⟩ := hex_ne
  have hcoord : u.1.1 ≠ v.1.1 ∨ u.1.2 ≠ v.1.2 := by
    by_contra h; push Not at h
    exact huv (by rw [show u = v from Subtype.ext (Prod.ext h.1 h.2)]; exact η.iseqv.refl v)
  rcases hcoord with h1 | h2
  · let κ₁ : 𝒰.Congruence :=
      { rel := fun x y => x.1.1 = y.1.1
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
        compat := fun s xs ys hxy => by
          change 𝒜.interp s (fun i => (xs i).1.1) = 𝒜.interp s (fun i => (ys i).1.1)
          congr 1; funext i; exact hxy i }
    have hκ₁prop : κ₁.IsProper := fun htop => h1 (by
      have h : κ₁.rel u v := by rw [htop]; trivial
      exact h)
    let P₁ : Set A := {a | ∃ x : U, x.1.1 = a}
    have hP₁ : 𝒜.IsSubuniverse P₁ := fun s as has => by
      choose xs hxs using has
      refine ⟨𝒰.interp s xs, ?_⟩
      change 𝒜.interp s (fun i => (xs i).1.1) = 𝒜.interp s as
      congr 1; funext i; exact hxs i
    let φ₁ : 𝒰.Hom (𝒜.restrict P₁ hP₁) :=
      { toFun := fun x => ⟨x.1.1, x, rfl⟩
        map_interp := fun _ _ => rfl }
    have hsurj₁ : Function.Surjective φ₁.toFun := fun ⟨a, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    obtain ⟨θ₁, hθ₁prop, ⟨hiso₁⟩⟩ := exists_proper_quotient_iso_of_ker_le φ₁ hsurj₁ hηprop
      (fun x y hxy => hcong_le κ₁ hκ₁prop x y (congrArg Subtype.val hxy))
    exact isAFree_iff_no_subalg_abelian_quotient.mp hA P₁ hP₁ θ₁ hθ₁prop
      (isAbelian_of_iso_fwd hiso₁ hηab)
  · let κ₂ : 𝒰.Congruence :=
      { rel := fun x y => x.1.2 = y.1.2
        iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
        compat := fun s xs ys hxy => by
          change ℬ.interp s (fun i => (xs i).1.2) = ℬ.interp s (fun i => (ys i).1.2)
          congr 1; funext i; exact hxy i }
    have hκ₂prop : κ₂.IsProper := fun htop => h2 (by
      have h : κ₂.rel u v := by rw [htop]; trivial
      exact h)
    let P₂ : Set B := {b | ∃ x : U, x.1.2 = b}
    have hP₂ : ℬ.IsSubuniverse P₂ := fun s bs hbs => by
      choose xs hxs using hbs
      refine ⟨𝒰.interp s xs, ?_⟩
      change ℬ.interp s (fun i => (xs i).1.2) = ℬ.interp s bs
      congr 1; funext i; exact hxs i
    let φ₂ : 𝒰.Hom (ℬ.restrict P₂ hP₂) :=
      { toFun := fun x => ⟨x.1.2, x, rfl⟩
        map_interp := fun _ _ => rfl }
    have hsurj₂ : Function.Surjective φ₂.toFun := fun ⟨b, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    obtain ⟨θ₂, hθ₂prop, ⟨hiso₂⟩⟩ := exists_proper_quotient_iso_of_ker_le φ₂ hsurj₂ hηprop
      (fun x y hxy => hcong_le κ₂ hκ₂prop x y (congrArg Subtype.val hxy))
    exact isAFree_iff_no_subalg_abelian_quotient.mp hB P₂ hP₂ θ₂ hθ₂prop
      (isAbelian_of_iso_fwd hiso₂ hηab)

/-- Finite powers of finite idempotent `a`-free algebras are `a`-free. -/
theorem isAFree_pow {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) {I : Type w} [Finite I] :
    (𝒜.pow I).IsAFree := by
  have : Fintype I := Fintype.ofFinite I
  have hfin : ∀ n : ℕ, (𝒜.pow (Fin n)).IsAFree := by
    intro n
    induction n with
    | zero =>
      rw [isAFree_iff_no_subalg_abelian_quotient]
      intro B hB θ hθprop _
      apply hθprop; ext x y
      exact ⟨fun _ => trivial, fun _ => by
        rw [show x = y from Subtype.ext (funext fun i => i.elim0)]; exact θ.iseqv.refl y⟩
    | succ n ih =>
      have hprod := isAFree_prod (fun s x => funext fun i => hid s (x i)) hid ih hA
      let e : ((Fin n → A) × A) ≃ (Fin (n + 1) → A) :=
        { toFun := fun p => Fin.snoc (α := fun _ => A) p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last n))
          left_inv := fun p => Prod.ext (by ext i; simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
          right_inv := fun f => Fin.snoc_init_self f }
      refine isAFree_of_iso { toEquiv := e, map_interp := fun s xs => ?_ } hprod
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Fin.snoc (α := fun _ => A) _ _ (Fin.last n) =
          𝒜.interp s (fun r => Fin.snoc (α := fun _ => A) (xs r).1 (xs r).2 (Fin.last n))
        simp [Fin.snoc]; rfl
      · change Fin.snoc (α := fun _ => A) _ _ j.castSucc =
          𝒜.interp s (fun r => Fin.snoc (α := fun _ => A) (xs r).1 (xs r).2 j.castSucc)
        simp [Fin.snoc]; rfl
  let eI : (Fin (Fintype.card I) → A) ≃ (I → A) :=
    Equiv.arrowCongr (Fintype.equivFin I).symm (Equiv.refl A)
  refine isAFree_of_iso { toEquiv := eI, map_interp := fun s xs => ?_ } (hfin (Fintype.card I))
  funext i; rfl

/-! ### `3`-Absorption-Free Algebras and Polynomial Completeness -/

/-- `𝒜` is `3`-absorption-free if it has no nontrivial `3`-absorbing subuniverse. -/
@[expose] def FinAlg.IsAbs3Free {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) : Prop :=
  ∀ B : Set A, IsNontrivial B → ¬ 𝒜.Absorbs 3 B

/-- `IsAbs3Free` passes across surjective homomorphisms. -/
theorem isAbs3Free_of_surj_hom {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (φ : 𝒜.Hom ℬ) (hsurj : Function.Surjective φ.toFun)
    (hA3 : 𝒜.IsAbs3Free) : ℬ.IsAbs3Free := by
  intro C ⟨⟨c₀, hc₀⟩, hCprop⟩ ⟨hCsub, tB, htB_clo, htB_abs⟩
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htB_clo)
  let C' : Set A := φ.toFun ⁻¹' C
  have hC'ne : C'.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hsurj c₀
    exact ⟨a₀, by change φ.toFun a₀ ∈ C; rw [ha₀]; exact hc₀⟩
  have hC'prop : C' ≠ Set.univ := fun hall => hCprop (by
    ext b; obtain ⟨a, rfl⟩ := hsurj b
    have ha : a ∈ C' := hall ▸ Set.mem_univ a
    exact ⟨fun _ => trivial, fun _ => ha⟩)
  have hC'sub : 𝒜.IsSubuniverse C' := fun s xs hxs => by
    change φ.toFun (𝒜.interp s xs) ∈ C
    rw [φ.map_interp]; exact hCsub s (fun i => φ.toFun (xs i)) hxs
  refine hA3 C' ⟨hC'ne, hC'prop⟩ ⟨hC'sub, τ.eval 𝒜,
    FinAlg.mem_clone_iff.mpr (τ.eval_termOp 𝒜 (by decide)), fun xs hxs => ?_⟩
  change φ.toFun (τ.eval 𝒜 xs) ∈ C
  rw [τ.map_hom φ, hτ]
  exact htB_abs (fun i => φ.toFun (xs i)) hxs

/-- `IsAbs3Free` passes to quotients. -/
theorem isAbs3Free_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (θ : 𝒜.Congruence) (hA3 : 𝒜.IsAbs3Free) : (𝒜.quotient θ).IsAbs3Free :=
  isAbs3Free_of_surj_hom (𝒜.quotientHom θ) Quotient.mk_surjective hA3

/-- Polynomial completeness transfers across algebraic isomorphisms. -/
theorem isPolynomiallyComplete_of_iso {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} (e : FinAlg.Iso 𝒜 ℬ)
    (hA : 𝒜.IsPolynomiallyComplete) : ℬ.IsPolynomiallyComplete := by
  intro n hn f
  let fA : (Fin n → A) → A := fun x => e.toEquiv.symm (f (fun i => e.toEquiv (x i)))
  obtain ⟨m, tA, cA, htA_clo, hfA⟩ := hA n hn fA
  obtain ⟨τ, hτ⟩ := SynTerm.of_termOp (FinAlg.mem_clone_iff.mp htA_clo)
  refine ⟨m, τ.eval ℬ, fun j => e.toEquiv (cA j),
    FinAlg.mem_clone_iff.mpr (τ.eval_termOp ℬ (by omega)), fun x => ?_⟩
  let φ : 𝒜.Hom ℬ := ⟨e.toEquiv, e.map_interp⟩
  have h := congrArg e.toEquiv (hfA (fun i => e.toEquiv.symm (x i)))
  dsimp only [fA] at h
  rw [e.toEquiv.apply_symm_apply] at h
  have harg : (fun i => e.toEquiv (e.toEquiv.symm (x i))) = x :=
    funext fun i => e.toEquiv.apply_symm_apply (x i)
  rw [harg, ← hτ] at h
  have hmap := τ.map_hom φ (Fin.append (fun i => e.toEquiv.symm (x i)) cA)
  dsimp only [φ] at hmap
  rw [hmap] at h
  refine h.trans (congrArg (τ.eval ℬ) ?_)
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Every maximal congruence quotient of a finite idempotent `a`-free, `3`-absorption-free algebra
is polynomially complete. -/
theorem isPolynomiallyComplete_quotient_of_isMaximal {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hA : 𝒜.IsAFree) (h3 : 𝒜.IsAbs3Free)
    {θ : 𝒜.Congruence} (hmax : θ.IsMaximal) :
    (𝒜.quotient θ).IsPolynomiallyComplete := by
  let 𝒬 := 𝒜.quotient θ
  have hQsimp : 𝒬.IsSimple := 𝒜.quotient_isSimple_of_isMaximal hmax
  have : Nontrivial (Quotient θ.toSetoid) := hQsimp.1
  have hQid : 𝒬.IsIdempotent := 𝒜.quotient_idempotent hid θ
  have hQA : 𝒬.IsAFree := isAFree_quotient θ hA
  have hQT : 𝒬.IsTaylor := isTaylor_of_isAFree hQid hQA
  have hQ3 : 𝒬.IsAbs3Free := isAbs3Free_quotient θ h3
  rcases cor_4types hQid with ⟨B, hBnt, hB2⟩ | ⟨B, hBnt, _, hBTc⟩ |
      ⟨α, hαprop, hαab⟩ | ⟨α, hαprop, hαpc⟩
  · exact (hQ3 B hBnt (absorbs_mono_arity (by decide) (by decide) hB2)).elim
  · exact (hQ3 B hBnt (prop_center_absorbs hQid (hBTc hQT))).elim
  · let α' : (𝒬.restrict Set.univ 𝒬.isSubuniverse_univ).Congruence :=
      { rel := fun x y => α.rel x.1 y.1
        iseqv := ⟨fun _ => α.iseqv.1 _, fun h => α.iseqv.2 h, fun h1 h2 => α.iseqv.3 h1 h2⟩
        compat := fun s xs ys hxy => α.compat s (fun i => (xs i).1) (fun i => (ys i).1) hxy }
    have hα'prop : α'.IsProper := fun htop => hαprop (by
      ext u v
      have h : α'.rel ⟨u, trivial⟩ ⟨v, trivial⟩ := by rw [htop]; trivial
      exact ⟨fun _ => trivial, fun _ => h⟩)
    let qe : Quotient α.toSetoid ≃ Quotient α'.toSetoid :=
      { toFun := Quotient.lift (fun x => Quotient.mk α'.toSetoid ⟨x, Set.mem_univ x⟩)
          (fun _ _ h => Quotient.sound h)
        invFun := Quotient.lift (fun x => Quotient.mk α.toSetoid x.1)
          (fun _ _ h => Quotient.sound h)
        left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
        right_inv := fun q => by induction q using Quotient.ind with | _ x => rfl }
    have hiso : FinAlg.Iso (𝒬.quotient α) ((𝒬.restrict Set.univ 𝒬.isSubuniverse_univ).quotient α')
      :=
      { toEquiv := qe
        map_interp := fun s qs => by
          choose xs hxs using fun i => Quotient.exists_rep (qs i)
          rw [show qs = fun i => Quotient.mk α.toSetoid (xs i) from funext fun i => (hxs i).symm,
            FinAlg.quotient_interp_mk]
          change Quotient.mk α'.toSetoid ⟨𝒬.interp s xs, Set.mem_univ _⟩ =
            ((𝒬.restrict Set.univ 𝒬.isSubuniverse_univ).quotient α').interp s
              (fun i => Quotient.mk α'.toSetoid ⟨xs i, Set.mem_univ _⟩)
          rw [FinAlg.quotient_interp_mk]; rfl }
    exact (isAFree_iff_no_subalg_abelian_quotient.mp hQA Set.univ 𝒬.isSubuniverse_univ α' hα'prop
      (isAbelian_of_iso_fwd hiso hαab)).elim
  · rcases hQsimp.2 α with rfl | htop
    · let e : Quotient (FinAlg.Congruence.bot 𝒬).toSetoid ≃ Quotient θ.toSetoid :=
        { toFun := Quotient.lift id (fun _ _ h => h)
          invFun := Quotient.mk _
          left_inv := fun q => by induction q using Quotient.ind with | _ x => rfl
          right_inv := fun _ => rfl }
      refine isPolynomiallyComplete_of_iso { toEquiv := e, map_interp := fun s qs => ?_ } hαpc
      choose xs hxs using fun i => Quotient.exists_rep (qs i)
      rw [show qs = fun i => Quotient.mk _ (xs i) from funext fun i => (hxs i).symm,
        FinAlg.quotient_interp_mk]
      rfl
    · exact (hαprop htop).elim

/-! ### Diagonal Loop Lemma for `3`-Absorbed Subdirect Binary Relations -/

/-- Every finite self-map has a positive idempotent iterate. -/
private theorem exists_idemp_iterate {B : Type v} [Finite B] (f : B → B) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : B, f^[m] (f^[m] x) = f^[m] x := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let N := Fintype.card (B → B)
  have hlt : Fintype.card (B → B) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => f^[k.1]) hlt
  wlog hltij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  let d := j.1 - i.1
  have hd : 0 < d := by omega
  have hper : ∀ k ≥ i.1, f^[k + d] = f^[k] := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : f^[i.1 + r + d] = f^[r] ∘ f^[i.1 + d] := by
      rw [show i.1 + r + d = r + (i.1 + d) by omega, Function.iterate_add]
    have h2 : f^[i.1 + r] = f^[r] ∘ f^[i.1] := by
      rw [show i.1 + r = r + i.1 by omega, Function.iterate_add]
    rw [h1, h2, show i.1 + d = j.1 by omega, hfeq]
  have hper_mul : ∀ q k, i.1 ≤ k → f^[k + q * d] = f^[k] := by
    intro q
    induction q with
    | zero => intro k _; simp
    | succ q ih =>
      intro k hk
      rw [show k + (q + 1) * d = (k + q * d) + d by ring, hper _ (by omega), ih k hk]
  let m := (i.1 + 1) * d
  have hmpos : 0 < m := Nat.mul_pos (Nat.succ_pos _) hd
  have hige : i.1 ≤ m := by
    calc i.1 ≤ i.1 + 1 := Nat.le_succ _
      _ = (i.1 + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (i.1 + 1) * d := Nat.mul_le_mul_left _ hd
  refine ⟨m, hmpos, fun x => ?_⟩
  have h := congrFun (hper_mul (i.1 + 1) m hige) x
  simpa [Function.iterate_add_apply, m] using h

/-- Elementary diagonal-loop theorem: if `S ≤_sd B × B` is a subdirect binary relation on a finite
nonempty type `B` and `t : (Fin 3 → B) → B` is an idempotent ternary operation satisfying
`t(S,S,S), t(Δ,S,S), t(S,Δ,S), t(S,S,Δ) ⊆ S`, then `S` contains a loop `(y, y)`. -/
theorem loop_of_subdirect_abs3 {B : Type v} [Finite B] [Nonempty B]
    {S : Set (B × B)} (hS : IsSubdirect₂ S)
    {t : (Fin 3 → B) → B} (ht_id : ∀ b : B, t ![b, b, b] = b)
    (ht_sub : ∀ p₀ p₁ p₂ : B × B, p₀ ∈ S → p₁ ∈ S → p₂ ∈ S →
      (t ![p₀.1, p₁.1, p₂.1], t ![p₀.2, p₁.2, p₂.2]) ∈ S)
    (ht_abs0 : ∀ (b : B) (p₁ p₂ : B × B), p₁ ∈ S → p₂ ∈ S →
      (t ![b, p₁.1, p₂.1], t ![b, p₁.2, p₂.2]) ∈ S)
    (ht_abs1 : ∀ (p₀ : B × B) (b : B) (p₂ : B × B), p₀ ∈ S → p₂ ∈ S →
      (t ![p₀.1, b, p₂.1], t ![p₀.2, b, p₂.2]) ∈ S)
    (ht_abs2 : ∀ (p₀ p₁ : B × B) (b : B), p₀ ∈ S → p₁ ∈ S →
      (t ![p₀.1, p₁.1, b], t ![p₀.2, p₁.2, b]) ∈ S) :
    ∃ y : B, (y, y) ∈ S := by
  classical
  have hind : ∀ n : ℕ, ∀ {C : Type v} [Fintype C] [Nonempty C], Fintype.card C ≤ n →
      ∀ {R : Set (C × C)}, IsSubdirect₂ R →
      ∀ {f : (Fin 3 → C) → C}, (∀ c, f ![c, c, c] = c) →
        (∀ p₀ p₁ p₂, p₀ ∈ R → p₁ ∈ R → p₂ ∈ R →
          (f ![p₀.1, p₁.1, p₂.1], f ![p₀.2, p₁.2, p₂.2]) ∈ R) →
        (∀ c p₁ p₂, p₁ ∈ R → p₂ ∈ R → (f ![c, p₁.1, p₂.1], f ![c, p₁.2, p₂.2]) ∈ R) →
        (∀ p₀ c p₂, p₀ ∈ R → p₂ ∈ R → (f ![p₀.1, c, p₂.1], f ![p₀.2, c, p₂.2]) ∈ R) →
        (∀ p₀ p₁ c, p₀ ∈ R → p₁ ∈ R → (f ![p₀.1, p₁.1, c], f ![p₀.2, p₁.2, c]) ∈ R) →
        ∃ y : C, (y, y) ∈ R := by
    intro n
    induction n with
    | zero =>
      intro C _ hne hle
      have hpos : 0 < Fintype.card C := Fintype.card_pos
      omega
    | succ n ih =>
      intro C _ hne hle R hR f hf_id hf_sub hf_abs0 hf_abs1 hf_abs2
      have hiter_props : ∀ (g : C → C → C),
          (∀ c, g c c = c) →
          (∀ p q, p ∈ R → q ∈ R → (g p.1 q.1, g p.2 q.2) ∈ R) →
          (∀ c q, q ∈ R → (g c q.1, g c q.2) ∈ R) →
          ∀ k : ℕ, (∀ c, (g c)^[k] c = c) ∧
            (∀ p q, p ∈ R → q ∈ R → ((g p.1)^[k] q.1, (g p.2)^[k] q.2) ∈ R) ∧
            (∀ c q, q ∈ R → ((g c)^[k] q.1, (g c)^[k] q.2) ∈ R) := by
        intro g hgid hgSS hgDS k
        induction k with
        | zero => exact ⟨fun _ => rfl, fun _ _ _ hq => hq, fun _ _ hq => hq⟩
        | succ k ihk =>
          refine ⟨fun c => by rw [Function.iterate_succ_apply', ihk.1 c, hgid c],
            fun p q hp hq => by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact hgSS p _ hp (ihk.2.1 p q hp hq),
            fun c q hq => by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact hgDS c _ (ihk.2.2 c q hq)⟩
      have hretract : ∀ (g : C → C → C),
          (∀ c, g c c = c) →
          (∀ c q, q ∈ R → (g c q.1, g c q.2) ∈ R) →
          ∀ (c₀ : C), ¬ Function.Bijective (g c₀) → ∃ y : C, (y, y) ∈ R := by
        intro g hgid hgDS c₀ hnotbij
        have hnsurj : ¬ Function.Surjective (g c₀) := fun hsurj =>
          hnotbij ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        obtain ⟨m, hmpos, he_idemp⟩ := exists_idemp_iterate (g c₀)
        let e : C → C := (g c₀)^[m]
        have he_DS : ∀ q, q ∈ R → (e q.1, e q.2) ∈ R := by
          have : ∀ k q, q ∈ R → ((g c₀)^[k] q.1, (g c₀)^[k] q.2) ∈ R := fun k => by
            induction k with
            | zero => exact fun _ hq => hq
            | succ k ihk =>
              intro q hq
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact hgDS c₀ _ (ihk q hq)
          exact this m
        have he_c0 : e c₀ = c₀ := by
          have : ∀ k, (g c₀)^[k] c₀ = c₀ := fun k => by
            induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply', ihk, hgid c₀]
          exact this m
        let C' := Set.range e
        have hneC' : Nonempty C' := ⟨⟨c₀, c₀, he_c0⟩⟩
        have he_nsurj : ¬ Function.Surjective e := by
          intro hsurj
          apply hnsurj
          intro y
          obtain ⟨x, hx⟩ := hsurj y
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          exact ⟨(g c₀)^[m'] x, (Function.iterate_succ_apply' (g c₀) m' x).symm.trans hx⟩
        have hcard_lt : Fintype.card C' < Fintype.card C := by
          rw [Fintype.card_subtype]
          apply Finset.card_lt_card
          rw [Finset.ssubset_univ_iff]
          intro hall
          apply he_nsurj
          intro y
          have hy : y ∈ Finset.univ.filter (· ∈ C') := by rw [hall]; exact Finset.mem_univ y
          exact (Finset.mem_filter.mp hy).2
        let R' : Set (C' × C') := {p | (p.1.1, p.2.1) ∈ R}
        have hR' : IsSubdirect₂ R' := by
          constructor
          · rintro ⟨a, x, rfl⟩
            obtain ⟨b, hb⟩ := hR.1 (e x)
            refine ⟨⟨e b, b, rfl⟩, ?_⟩
            change (e x, e b) ∈ R
            have h1 := he_DS (e x, b) hb
            change (e (e x), e b) ∈ R at h1
            rwa [show e (e x) = e x from he_idemp x] at h1
          · rintro ⟨b, y, rfl⟩
            obtain ⟨a, ha⟩ := hR.2 (e y)
            refine ⟨⟨e a, a, rfl⟩, ?_⟩
            change (e a, e y) ∈ R
            have h1 := he_DS (a, e y) ha
            change (e a, e (e y)) ∈ R at h1
            rwa [show e (e y) = e y from he_idemp y] at h1
        let f' : (Fin 3 → C') → C' := fun v => ⟨e (f (fun i => (v i).1)), _, rfl⟩
        have hf'_id : ∀ c : C', f' ![c, c, c] = c := fun ⟨_, x, rfl⟩ => by
          apply Subtype.ext
          let cx : C' := ⟨e x, x, rfl⟩
          change e (f (fun i => (![cx, cx, cx] i).1)) = e x
          have harg : (fun i : Fin 3 => (![cx, cx, cx] i).1) = ![e x, e x, e x] := by
            funext i; fin_cases i <;> rfl
          rw [harg, hf_id]; exact he_idemp x
        have hf'_sub : ∀ p₀ p₁ p₂ : C' × C', p₀ ∈ R' → p₁ ∈ R' → p₂ ∈ R' →
            (f' ![p₀.1, p₁.1, p₂.1], f' ![p₀.2, p₁.2, p₂.2]) ∈ R' := fun p₀ p₁ p₂ h0 h1 h2 => by
          have harg1 : (fun i : Fin 3 => (![p₀.1, p₁.1, p₂.1] i).1) =
            ![p₀.1.1, p₁.1.1, p₂.1.1] := by
            funext i; fin_cases i <;> rfl
          have harg2 : (fun i : Fin 3 => (![p₀.2, p₁.2, p₂.2] i).1) =
            ![p₀.2.1, p₁.2.1, p₂.2.1] := by
            funext i; fin_cases i <;> rfl
          change (e (f _), e (f _)) ∈ R
          rw [harg1, harg2]
          exact he_DS _ (hf_sub (p₀.1.1, p₀.2.1) (p₁.1.1, p₁.2.1) (p₂.1.1, p₂.2.1) h0 h1 h2)
        have hf'_abs0 : ∀ (c : C') (p₁ p₂ : C' × C'), p₁ ∈ R' → p₂ ∈ R' →
            (f' ![c, p₁.1, p₂.1], f' ![c, p₁.2, p₂.2]) ∈ R' := fun c p₁ p₂ h1 h2 => by
          have harg1 : (fun i : Fin 3 => (![c, p₁.1, p₂.1] i).1) = ![c.1, p₁.1.1, p₂.1.1] := by
            funext i; fin_cases i <;> rfl
          have harg2 : (fun i : Fin 3 => (![c, p₁.2, p₂.2] i).1) = ![c.1, p₁.2.1, p₂.2.1] := by
            funext i; fin_cases i <;> rfl
          change (e (f _), e (f _)) ∈ R
          rw [harg1, harg2]
          exact he_DS _ (hf_abs0 c.1 (p₁.1.1, p₁.2.1) (p₂.1.1, p₂.2.1) h1 h2)
        have hf'_abs1 : ∀ (p₀ : C' × C') (c : C') (p₂ : C' × C'), p₀ ∈ R' → p₂ ∈ R' →
            (f' ![p₀.1, c, p₂.1], f' ![p₀.2, c, p₂.2]) ∈ R' := fun p₀ c p₂ h0 h2 => by
          have harg1 : (fun i : Fin 3 => (![p₀.1, c, p₂.1] i).1) = ![p₀.1.1, c.1, p₂.1.1] := by
            funext i; fin_cases i <;> rfl
          have harg2 : (fun i : Fin 3 => (![p₀.2, c, p₂.2] i).1) = ![p₀.2.1, c.1, p₂.2.1] := by
            funext i; fin_cases i <;> rfl
          change (e (f _), e (f _)) ∈ R
          rw [harg1, harg2]
          exact he_DS _ (hf_abs1 (p₀.1.1, p₀.2.1) c.1 (p₂.1.1, p₂.2.1) h0 h2)
        have hf'_abs2 : ∀ (p₀ p₁ : C' × C') (c : C'), p₀ ∈ R' → p₁ ∈ R' →
            (f' ![p₀.1, p₁.1, c], f' ![p₀.2, p₁.2, c]) ∈ R' := fun p₀ p₁ c h0 h1 => by
          have harg1 : (fun i : Fin 3 => (![p₀.1, p₁.1, c] i).1) = ![p₀.1.1, p₁.1.1, c.1] := by
            funext i; fin_cases i <;> rfl
          have harg2 : (fun i : Fin 3 => (![p₀.2, p₁.2, c] i).1) = ![p₀.2.1, p₁.2.1, c.1] := by
            funext i; fin_cases i <;> rfl
          change (e (f _), e (f _)) ∈ R
          rw [harg1, harg2]
          exact he_DS _ (hf_abs2 (p₀.1.1, p₀.2.1) (p₁.1.1, p₁.2.1) c.1 h0 h1)
        obtain ⟨y, hy⟩ := ih (by omega : Fintype.card C' ≤ n) hR' hf'_id hf'_sub
          hf'_abs0 hf'_abs1 hf'_abs2
        exact ⟨y.1, hy⟩
      let M := Fintype.card (Equiv.Perm C)
      have hMpos : 0 < M := Fintype.card_pos
      have hperm_inv : ∀ (h : C → C), Function.Bijective h → ∀ u : C, h^[M - 1] (h u) = u := by
        intro h hbij u
        let π : Equiv.Perm C := Equiv.ofBijective h hbij
        have hpow : π ^ M = 1 := pow_card_eq_one
        have hiter : ∀ k x, (π ^ k : Equiv.Perm C) x = h^[k] x := fun k => by
          induction k with
          | zero => intro x; rfl
          | succ k ihk =>
            intro x
            rw [pow_succ', Equiv.Perm.mul_apply, ihk, Function.iterate_succ_apply']
            rfl
        have h1 : h^[M - 1] (h u) = h^[M] u := by
          rw [← Function.iterate_succ_apply, show (M - 1).succ = M by omega]
        rw [h1, ← hiter M u, hpow]; rfl
      -- Step 1: normalize `f ![x, y, y] = y` using `g₁ x u := f ![x, u, u]`.
      let g₁ : C → C → C := fun x u => f ![x, u, u]
      have hg₁_id : ∀ c, g₁ c c = c := fun c => hf_id c
      have hg₁_SS : ∀ p q, p ∈ R → q ∈ R → (g₁ p.1 q.1, g₁ p.2 q.2) ∈ R := fun p q hp hq =>
        hf_sub p q q hp hq hq
      have hg₁_DS : ∀ c q, q ∈ R → (g₁ c q.1, g₁ c q.2) ∈ R := fun c q hq => hf_abs0 c q q hq hq
      by_cases hbij1 : ∀ c, Function.Bijective (g₁ c)
      · have hi1 := hiter_props g₁ hg₁_id hg₁_SS hg₁_DS (M - 1)
        let f₁ : (Fin 3 → C) → C := fun v => (g₁ (v 0))^[M - 1] (f v)
        have hf₁_id : ∀ c, f₁ ![c, c, c] = c := fun c => by
          dsimp [f₁]; rw [hf_id, hi1.1]
        have hf₁_sub : ∀ p₀ p₁ p₂, p₀ ∈ R → p₁ ∈ R → p₂ ∈ R →
            (f₁ ![p₀.1, p₁.1, p₂.1], f₁ ![p₀.2, p₁.2, p₂.2]) ∈ R := fun p₀ p₁ p₂ h0 h1 h2 =>
          hi1.2.1 p₀ _ h0 (hf_sub p₀ p₁ p₂ h0 h1 h2)
        have hf₁_abs0 : ∀ c p₁ p₂, p₁ ∈ R → p₂ ∈ R →
            (f₁ ![c, p₁.1, p₂.1], f₁ ![c, p₁.2, p₂.2]) ∈ R := fun c p₁ p₂ h1 h2 =>
          hi1.2.2 c _ (hf_abs0 c p₁ p₂ h1 h2)
        have hf₁_abs1 : ∀ p₀ c p₂, p₀ ∈ R → p₂ ∈ R →
            (f₁ ![p₀.1, c, p₂.1], f₁ ![p₀.2, c, p₂.2]) ∈ R := fun p₀ c p₂ h0 h2 =>
          hi1.2.1 p₀ _ h0 (hf_abs1 p₀ c p₂ h0 h2)
        have hf₁_abs2 : ∀ p₀ p₁ c, p₀ ∈ R → p₁ ∈ R →
            (f₁ ![p₀.1, p₁.1, c], f₁ ![p₀.2, p₁.2, c]) ∈ R := fun p₀ p₁ c h0 h1 =>
          hi1.2.1 p₀ _ h0 (hf_abs2 p₀ p₁ c h0 h1)
        have hf₁_eq1 : ∀ x y, f₁ ![x, y, y] = y := fun x y => hperm_inv (g₁ x) (hbij1 x) y
        -- Step 2: normalize `f₂ ![x, y, x] = x` using `g₂ y u := f₁ ![u, y, u]`.
        let g₂ : C → C → C := fun y u => f₁ ![u, y, u]
        have hg₂_id : ∀ c, g₂ c c = c := fun c => hf₁_id c
        have hg₂_SS : ∀ p q, p ∈ R → q ∈ R → (g₂ p.1 q.1, g₂ p.2 q.2) ∈ R := fun p q hp hq =>
          hf₁_sub q p q hq hp hq
        have hg₂_DS : ∀ c q, q ∈ R → (g₂ c q.1, g₂ c q.2) ∈ R := fun c q hq =>
          hf₁_abs1 q c q hq hq
        by_cases hbij2 : ∀ c, Function.Bijective (g₂ c)
        · have hi2 := hiter_props g₂ hg₂_id hg₂_SS hg₂_DS (M - 1)
          let f₂ : (Fin 3 → C) → C := fun v => (g₂ (v 1))^[M - 1] (f₁ v)
          have hf₂_id : ∀ c, f₂ ![c, c, c] = c := fun c => by
            dsimp [f₂]; rw [hf₁_id, hi2.1]
          have hf₂_sub : ∀ p₀ p₁ p₂, p₀ ∈ R → p₁ ∈ R → p₂ ∈ R →
              (f₂ ![p₀.1, p₁.1, p₂.1], f₂ ![p₀.2, p₁.2, p₂.2]) ∈ R := fun p₀ p₁ p₂ h0 h1 h2 =>
            hi2.2.1 p₁ _ h1 (hf₁_sub p₀ p₁ p₂ h0 h1 h2)
          have hf₂_abs2 : ∀ p₀ p₁ c, p₀ ∈ R → p₁ ∈ R →
              (f₂ ![p₀.1, p₁.1, c], f₂ ![p₀.2, p₁.2, c]) ∈ R := fun p₀ p₁ c h0 h1 =>
            hi2.2.1 p₁ _ h1 (hf₁_abs2 p₀ p₁ c h0 h1)
          have hf₂_eq1 : ∀ x y, f₂ ![x, y, y] = y := fun x y => by
            dsimp [f₂]; rw [hf₁_eq1, hi2.1]
          have hf₂_eq2 : ∀ x y, f₂ ![x, y, x] = x := fun x y => hperm_inv (g₂ y) (hbij2 y) x
          -- Step 3: normalize `f₃ ![x, x, z] = x` using `g₃ z u := f₂ ![u, u, z]`.
          let g₃ : C → C → C := fun z u => f₂ ![u, u, z]
          have hg₃_id : ∀ c, g₃ c c = c := fun c => hf₂_id c
          have hg₃_SS : ∀ p q, p ∈ R → q ∈ R → (g₃ p.1 q.1, g₃ p.2 q.2) ∈ R := fun p q hp hq =>
            hf₂_sub q q p hq hq hp
          have hg₃_DS : ∀ c q, q ∈ R → (g₃ c q.1, g₃ c q.2) ∈ R := fun c q hq =>
            hf₂_abs2 q q c hq hq
          by_cases hbij3 : ∀ c, Function.Bijective (g₃ c)
          · have hi3 := hiter_props g₃ hg₃_id hg₃_SS hg₃_DS (M - 1)
            let f₃ : (Fin 3 → C) → C := fun v => (g₃ (v 2))^[M - 1] (f₂ v)
            have hf₃_abs2 : ∀ p₀ p₁ c, p₀ ∈ R → p₁ ∈ R →
                (f₃ ![p₀.1, p₁.1, c], f₃ ![p₀.2, p₁.2, c]) ∈ R := fun p₀ p₁ c h0 h1 =>
              hi3.2.2 c _ (hf₂_abs2 p₀ p₁ c h0 h1)
            have hf₃_eq1 : ∀ x y, f₃ ![x, y, y] = y := fun x y => by
              dsimp [f₃]; rw [hf₂_eq1, hi3.1]
            have hf₃_eq2 : ∀ x y, f₃ ![x, y, x] = x := fun x y => by
              dsimp [f₃]; rw [hf₂_eq2, hi3.1]
            obtain ⟨y⟩ := hne
            obtain ⟨x, hx⟩ := hR.2 y
            obtain ⟨z, hz⟩ := hR.1 y
            have hloop := hf₃_abs2 (x, y) (y, z) y hx hz
            rw [hf₃_eq1 x y, hf₃_eq2 y z] at hloop
            exact ⟨y, hloop⟩
          · push Not at hbij3
            obtain ⟨c₀, hc₀⟩ := hbij3
            exact hretract g₃ hg₃_id hg₃_DS c₀ hc₀
        · push Not at hbij2
          obtain ⟨c₀, hc₀⟩ := hbij2
          exact hretract g₂ hg₂_id hg₂_DS c₀ hc₀
      · push Not at hbij1
        obtain ⟨c₀, hc₀⟩ := hbij1
        exact hretract g₁ hg₁_id hg₁_DS c₀ hc₀
  have : Fintype B := Fintype.ofFinite B
  exact hind (Fintype.card B) le_rfl hS ht_id ht_sub ht_abs0 ht_abs1 ht_abs2

end

end Papers.arxiv_2104_11808
