module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junche Yu, Dexue Zhang, "Continuous
   [0,1]-lattices and injective [0,1]-approach spaces", arXiv:2102.02939,
   https://arxiv.org/abs/2102.02939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ContinuousTNorm
public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2102_02939.ApproachSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Quantale-Valued Cotopologies and Strong `[0, 1]`-Cotopological Spaces

This module formalizes quantale-valued cotopologies (`Q`-cotopological spaces), their closure
operators and point-to-fuzzy-set representations, continuous maps and the category `Q-CTop`, the
comparison functor `ζ : Q-CTop ⥤ Q-App` and its left adjoint right-inverse functor
`κ : Q-App ⥤ Q-CTop` over linearly ordered quantales, closed fuzzy sets of Alexandroff spaces and
of `K` over left-continuous t-norms, strong `Q`-cotopologies and scalar commutation of closure,
the level-cut closure formula and subbasis representation over continuous t-norms, the isomorphism
of categories between `[0, 1]`-approach spaces and strong `[0, 1]`-cotopological spaces, initial
and product structures, injectivity of `K` and its powers, and characterization of separated
injective `[0, 1]`-approach spaces as retracts of powers of `K`. All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_02939

open CategoryTheory Order
open scoped Quantale Topology

universe u v w

/-! ### Crisp level indicators `p_A` -/

section CrispIndicator

variable (Q : Type u) [Bot Q] {X : Type v}

/-- The fuzzy subset `p_A : X → Q` taking value `p` on `A` and `⊥` outside `A`. -/
noncomputable def crispIndicator (p : Q) (A : Set X) : X → Q := by
  classical
  exact fun x ↦ if x ∈ A then p else ⊥

theorem crispIndicator_apply (p : Q) (A : Set X) (x : X) [Decidable (x ∈ A)] :
    crispIndicator Q p A x = if x ∈ A then p else ⊥ := by
  dsimp only [crispIndicator]; split_ifs <;> rfl

@[simp] theorem crispIndicator_apply_of_mem {p : Q} {A : Set X} {x : X} (hx : x ∈ A) :
    crispIndicator Q p A x = p := by
  classical
  rw [crispIndicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp] theorem crispIndicator_apply_of_notMem {p : Q} {A : Set X} {x : X} (hx : x ∉ A) :
    crispIndicator Q p A x = ⊥ := by
  classical
  rw [crispIndicator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

@[simp] theorem crispIndicator_empty (p : Q) : crispIndicator Q p (∅ : Set X) = fun _ ↦ ⊥ := by
  ext x; simp

@[simp] theorem crispIndicator_bot (A : Set X) : crispIndicator Q (⊥ : Q) A = fun _ ↦ ⊥ := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

end CrispIndicator

section CrispIndicatorLattice

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] {X : Type v}

private theorem rightMulResiduation_mono_right_cotop {p r₁ r₂ : Q} (h : r₁ ≤ r₂) :
    p ⇨ᵣ r₁ ≤ p ⇨ᵣ r₂ :=
  mul_le_iff_le_rightMulResiduation.mp ((mul_le_iff_le_rightMulResiduation.mpr le_rfl).trans h)

private theorem rightMulResiduation_anti_left_cotop {p₁ p₂ r : Q} (h : p₁ ≤ p₂) :
    p₂ ⇨ᵣ r ≤ p₁ ⇨ᵣ r :=
  mul_le_iff_le_rightMulResiduation.mp
    ((mul_le_mul' h le_rfl).trans (mul_le_iff_le_rightMulResiduation.mpr le_rfl))

private theorem bot_rightMulResiduation_eq_top (r : Q) : (⊥ : Q) ⇨ᵣ r = ⊤ :=
  eq_top_iff.mpr <| mul_le_iff_le_rightMulResiduation.mp (by simp)

omit [CommMonoid Q] [IsQuantale Q] in
theorem crispIndicator_union (p : Q) (A B : Set X) :
    crispIndicator Q p (A ∪ B) = crispIndicator Q p A ⊔ crispIndicator Q p B := by
  ext x; by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

omit [CommMonoid Q] [IsQuantale Q] in
theorem crispIndicator_le_iff {p : Q} {A : Set X} {φ : X → Q} :
    crispIndicator Q p A ≤ φ ↔ ∀ x ∈ A, p ≤ φ x := by
  refine ⟨fun h x hx ↦ by simpa [hx] using h x, fun h x ↦ ?_⟩
  by_cases hx : x ∈ A
  · simpa [hx] using h x hx
  · simp [hx]

theorem mul_crispIndicator (p q : Q) (A : Set X) (x : X) :
    p * crispIndicator Q q A x = crispIndicator Q (p * q) A x := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem subOrder_crispIndicator_one (A : Set X) (φ : X → Q) :
    subOrder Q X (crispIndicator Q 1 A) φ = ⨅ a ∈ A, φ a := by
  rw [subOrder_apply]
  refine le_antisymm (le_iInf₂ fun a ha ↦ (iInf_le _ a).trans_eq <| by
      rw [crispIndicator_apply_of_mem Q ha, one_rightMulResiduation])
    (le_iInf fun x ↦ ?_)
  by_cases hx : x ∈ A
  · rw [crispIndicator_apply_of_mem Q hx, one_rightMulResiduation]; exact iInf₂_le x hx
  · rw [crispIndicator_apply_of_notMem Q hx, bot_rightMulResiduation_eq_top]; exact le_top

end CrispIndicatorLattice

/-! ### `Q`-cotopologies, closure operators, and point-fuzzy representations -/

/-- A `Q`-cotopology on `X`: a family `isClosed ⊆ Q^X` closed under `0_X`, finite joins,
arbitrary infima, and implication `p ⇨ᵣ -`. -/
@[ext]
structure QCotopology (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (X : Type v) where
  /-- The family of closed fuzzy subsets `X → Q`. -/
  isClosed : Set (X → Q)
  /-- The constant bottom fuzzy set `0_X` is closed. -/
  bot_mem : crispIndicator Q ⊥ Set.univ ∈ isClosed
  /-- Binary joins of closed fuzzy sets are closed. -/
  sup_mem : ∀ {φ ψ : X → Q}, φ ∈ isClosed → ψ ∈ isClosed → φ ⊔ ψ ∈ isClosed
  /-- Arbitrary infima of subsets of closed fuzzy sets are closed. -/
  sInf_mem : ∀ {S : Set (X → Q)}, S ⊆ isClosed → sInf S ∈ isClosed
  /-- Stratification under implication: `(x ↦ p ⇨ᵣ φ x)` is closed whenever `φ` is closed. -/
  imp_mem : ∀ (p : Q) {φ : X → Q}, φ ∈ isClosed → (fun x ↦ p ⇨ᵣ φ x) ∈ isClosed

/-- Bundled closure operator on `X → Q` satisfying the `Q`-cotopological closure axioms. -/
@[ext]
structure QCotopClosureOp (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (X : Type v) where
  /-- Closure map `(X → Q) → (X → Q)`. -/
  cl : (X → Q) → (X → Q)
  /-- Preservation of `0_X`. -/
  cl_bot : cl (crispIndicator Q ⊥ Set.univ) = crispIndicator Q ⊥ Set.univ
  /-- Extensivity `μ ≤ cl μ`. -/
  le_cl : ∀ μ : X → Q, μ ≤ cl μ
  /-- Additivity `cl (φ ⊔ ψ) = cl φ ⊔ cl ψ`. -/
  cl_sup : ∀ φ ψ : X → Q, cl (φ ⊔ ψ) = cl φ ⊔ cl ψ
  /-- Idempotence `cl (cl μ) = cl μ`. -/
  cl_idem : ∀ μ : X → Q, cl (cl μ) = cl μ
  /-- `Q`-order preservation `sub_X(φ, ψ) ≤ sub_X(cl φ, cl ψ)`. -/
  subOrder_le_cl : ∀ φ ψ : X → Q, subOrder Q X φ ψ ≤ subOrder Q X (cl φ) (cl ψ)

/-- Bundled point-to-fuzzy-set operator `X → (X → Q) → Q` characterizing a `Q`-cotopology. -/
@[ext]
structure QCotopPointOp (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    (X : Type v) where
  /-- Point evaluation `τ(x, μ) ∈ Q`. -/
  toFun : X → (X → Q) → Q
  /-- Extensivity `μ x ≤ τ(x, μ)`. -/
  le_apply : ∀ (x : X) (μ : X → Q), μ x ≤ toFun x μ
  /-- Vanishing on `0_X`: `τ(x, 0_X) = ⊥`. -/
  apply_bot : ∀ x : X, toFun x (crispIndicator Q ⊥ Set.univ) = ⊥
  /-- Finite-join additivity `τ(x, φ ⊔ ψ) = τ(x, φ) ⊔ τ(x, ψ)`. -/
  apply_sup : ∀ (x : X) (φ ψ : X → Q), toFun x (φ ⊔ ψ) = toFun x φ ⊔ toFun x ψ
  /-- Quantale composition law `τ(x, μ) * sub_X(μ, τ(-, φ)) ≤ τ(x, φ)`. -/
  mul_subOrder_le : ∀ (x : X) (φ μ : X → Q),
    toFun x μ * subOrder Q X μ (fun y ↦ toFun y φ) ≤ toFun x φ

section CotopologyBasic

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

theorem QCotopology.const_bot_mem (τ : QCotopology Q X) :
    (fun _ : X ↦ (⊥ : Q)) ∈ τ.isClosed := by simpa using τ.bot_mem

theorem QCotopology.iInf_mem {ι : Sort*} (τ : QCotopology Q X) {f : ι → X → Q}
    (hf : ∀ i, f i ∈ τ.isClosed) : (⨅ i, f i) ∈ τ.isClosed := by
  rw [← sInf_range]; exact τ.sInf_mem (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- The closure operator `μ̄ = sInf {φ ∈ τ.isClosed | μ ≤ φ}` of a `Q`-cotopological space. -/
def cotopClosure (τ : QCotopology Q X) (μ : X → Q) : X → Q := sInf {φ ∈ τ.isClosed | μ ≤ φ}

theorem cotopClosure_def (τ : QCotopology Q X) (μ : X → Q) :
    cotopClosure τ μ = sInf {φ ∈ τ.isClosed | μ ≤ φ} := by rfl

theorem cotopClosure_apply (τ : QCotopology Q X) (μ : X → Q) (x : X) :
    cotopClosure τ μ x = ⨅ φ ∈ {φ ∈ τ.isClosed | μ ≤ φ}, φ x := by
  rw [cotopClosure_def, sInf_apply, iInf_subtype']

theorem cotopClosure_mem (τ : QCotopology Q X) (μ : X → Q) :
    cotopClosure τ μ ∈ τ.isClosed := τ.sInf_mem fun _ hφ ↦ hφ.1

theorem cotopClosure_le_of_mem {τ : QCotopology Q X} {μ φ : X → Q}
    (hφ : φ ∈ τ.isClosed) (hμ : μ ≤ φ) : cotopClosure τ μ ≤ φ := sInf_le ⟨hφ, hμ⟩

theorem le_cotopClosure (τ : QCotopology Q X) (μ : X → Q) : μ ≤ cotopClosure τ μ :=
  le_sInf fun _ hφ ↦ hφ.2

theorem cotopClosure_mono (τ : QCotopology Q X) {φ ψ : X → Q} (h : φ ≤ ψ) :
    cotopClosure τ φ ≤ cotopClosure τ ψ := sInf_le_sInf fun _ hχ ↦ ⟨hχ.1, h.trans hχ.2⟩

theorem mem_isClosed_iff_cotopClosure_eq {τ : QCotopology Q X} {φ : X → Q} :
    φ ∈ τ.isClosed ↔ cotopClosure τ φ = φ :=
  ⟨fun hφ ↦ le_antisymm (cotopClosure_le_of_mem hφ le_rfl) (le_cotopClosure τ φ),
   fun h ↦ h ▸ cotopClosure_mem τ φ⟩

theorem cotopClosure_bot (τ : QCotopology Q X) :
    cotopClosure τ (crispIndicator Q ⊥ Set.univ) = crispIndicator Q ⊥ Set.univ :=
  mem_isClosed_iff_cotopClosure_eq.mp τ.bot_mem

@[simp] theorem cotopClosure_const_bot (τ : QCotopology Q X) :
    cotopClosure τ (fun _ : X ↦ (⊥ : Q)) = fun _ ↦ ⊥ :=
  mem_isClosed_iff_cotopClosure_eq.mp τ.const_bot_mem

theorem cotopClosure_sup (τ : QCotopology Q X) (φ ψ : X → Q) :
    cotopClosure τ (φ ⊔ ψ) = cotopClosure τ φ ⊔ cotopClosure τ ψ :=
  le_antisymm
    (cotopClosure_le_of_mem (τ.sup_mem (cotopClosure_mem τ φ) (cotopClosure_mem τ ψ))
      (sup_le_sup (le_cotopClosure τ φ) (le_cotopClosure τ ψ)))
    (sup_le (cotopClosure_mono τ le_sup_left) (cotopClosure_mono τ le_sup_right))

@[simp] theorem cotopClosure_idem (τ : QCotopology Q X) (μ : X → Q) :
    cotopClosure τ (cotopClosure τ μ) = cotopClosure τ μ :=
  mem_isClosed_iff_cotopClosure_eq.mp (cotopClosure_mem τ μ)

theorem subOrder_le_subOrder_cotopClosure (τ : QCotopology Q X) (φ ψ : X → Q) :
    subOrder Q X φ ψ ≤ subOrder Q X (cotopClosure τ φ) (cotopClosure τ ψ) := by
  let p := subOrder Q X φ ψ
  have hle : φ ≤ fun x ↦ p ⇨ᵣ cotopClosure τ ψ x := fun x ↦ by
    rw [← mul_le_iff_le_rightMulResiduation, mul_comm, mul_le_iff_le_rightMulResiduation]
    have hp : subOrder Q X φ ψ ≤ φ x ⇨ᵣ ψ x := by
      rw [subOrder_apply]; exact iInf_le (fun z ↦ φ z ⇨ᵣ ψ z) x
    exact hp.trans (rightMulResiduation_mono_right_cotop (le_cotopClosure τ ψ x))
  have hcl := cotopClosure_le_of_mem (τ.imp_mem p (cotopClosure_mem τ ψ)) hle
  rw [subOrder_apply (φ := cotopClosure τ φ)]
  refine le_iInf fun x ↦ ?_
  rw [← mul_le_iff_le_rightMulResiduation, mul_comm, mul_le_iff_le_rightMulResiduation]
  exact hcl x

theorem mul_cotopClosure_le (τ : QCotopology Q X) (p : Q) (μ : X → Q) (x : X) :
    p * cotopClosure τ μ x ≤ cotopClosure τ (fun y ↦ p * μ y) x :=
  mul_le_iff_le_rightMulResiduation.mpr <|
    cotopClosure_le_of_mem (τ.imp_mem p (cotopClosure_mem τ (fun z ↦ p * μ z)))
      (fun y ↦ mul_le_iff_le_rightMulResiduation.mp (le_cotopClosure τ (fun z ↦ p * μ z) y)) x

theorem QCotopClosureOp.mono (c : QCotopClosureOp Q X) {φ ψ : X → Q} (h : φ ≤ ψ) :
    c.cl φ ≤ c.cl ψ :=
  le_sup_left.trans <| (c.cl_sup φ ψ).symm.trans_le <| by rw [sup_eq_right.mpr h]

/-- Bijection between `Q`-cotopologies and `Q`-cotopological closure operators on `X → Q`. -/
def qCotopologyEquivClosureOp : QCotopology Q X ≃ QCotopClosureOp Q X where
  toFun τ := ⟨cotopClosure τ, cotopClosure_bot τ, le_cotopClosure τ, cotopClosure_sup τ,
    cotopClosure_idem τ, subOrder_le_subOrder_cotopClosure τ⟩
  invFun c :=
    { isClosed := {φ : X → Q | c.cl φ = φ}
      bot_mem := c.cl_bot
      sup_mem := fun {φ ψ} hφ hψ ↦ by
        change c.cl φ = φ at hφ; change c.cl ψ = ψ at hψ
        change c.cl (φ ⊔ ψ) = φ ⊔ ψ; rw [c.cl_sup, hφ, hψ]
      sInf_mem := fun {S} hS ↦ by
        change c.cl (sInf S) = sInf S
        exact le_antisymm (le_sInf fun φ hφ ↦ (c.mono (sInf_le hφ)).trans_eq (hS hφ))
          (c.le_cl (sInf S))
      imp_mem := fun p {φ} hφ ↦ by
        change c.cl φ = φ at hφ; set ψ : X → Q := fun x ↦ p ⇨ᵣ φ x; change c.cl ψ = ψ
        refine le_antisymm (fun x ↦ ?_) (c.le_cl ψ)
        rw [← mul_le_iff_le_rightMulResiduation, mul_comm,
          mul_le_iff_le_rightMulResiduation, ← hφ]
        have hp : p ≤ subOrder Q X ψ φ := by
          rw [subOrder_apply]; refine le_iInf fun y ↦ ?_
          rw [← mul_le_iff_le_rightMulResiduation, mul_comm]
          exact mul_le_iff_le_rightMulResiduation.mpr le_rfl
        have hcl : p ≤ subOrder Q X (c.cl ψ) (c.cl φ) := hp.trans (c.subOrder_le_cl ψ φ)
        rw [subOrder_apply] at hcl; exact hcl.trans (iInf_le _ x) }
  left_inv τ := by ext φ; exact mem_isClosed_iff_cotopClosure_eq.symm
  right_inv c := by
    ext μ x
    change sInf {φ : X → Q | c.cl φ = φ ∧ μ ≤ φ} x = c.cl μ x
    have heq : sInf {φ : X → Q | c.cl φ = φ ∧ μ ≤ φ} = c.cl μ :=
      le_antisymm (sInf_le ⟨c.cl_idem μ, c.le_cl μ⟩)
        (le_sInf fun φ hφ ↦ (c.mono hφ.2).trans_eq hφ.1)
    rw [heq]

/-- Bijection between `Q`-cotopological closure operators and point-to-fuzzy-set operators. -/
def qCotopClosureOpEquivPointOp : QCotopClosureOp Q X ≃ QCotopPointOp Q X where
  toFun c :=
    { toFun := fun x μ ↦ c.cl μ x
      le_apply := fun x μ ↦ c.le_cl μ x
      apply_bot := fun x ↦ by have hb := congrFun c.cl_bot x; simpa using hb
      apply_sup := fun x φ ψ ↦ congrFun (c.cl_sup φ ψ) x
      mul_subOrder_le := fun x φ μ ↦ by
        have hstep := (c.subOrder_le_cl μ (c.cl φ)).trans_eq (by rw [c.cl_idem])
        have hproj : subOrder Q X (c.cl μ) (c.cl φ) ≤ c.cl μ x ⇨ᵣ c.cl φ x := by
          rw [subOrder_apply]; exact iInf_le _ x
        exact (mul_le_mul' le_rfl (hstep.trans hproj)).trans
          (mul_le_iff_le_rightMulResiduation.mpr le_rfl) }
  invFun t :=
    { cl := fun μ x ↦ t.toFun x μ
      cl_bot := funext fun x ↦ by rw [t.apply_bot x]; simp
      le_cl := fun μ x ↦ t.le_apply x μ
      cl_sup := fun φ ψ ↦ funext fun x ↦ t.apply_sup x φ ψ
      cl_idem := fun μ ↦ le_antisymm
        (fun x ↦ ((mul_one _).symm.trans_le
          (mul_le_mul' le_rfl ((subOrder Q X).refl_ge_one (fun y ↦ t.toFun y μ)))).trans
          (t.mul_subOrder_le x μ (fun y ↦ t.toFun y μ)))
        (fun x ↦ t.le_apply x (fun y ↦ t.toFun y μ))
      subOrder_le_cl := fun φ ψ ↦ by
        rw [subOrder_apply, subOrder_apply]
        refine le_iInf fun x ↦ ?_
        rw [← mul_le_iff_le_rightMulResiduation]
        have hsub : (⨅ y : X, φ y ⇨ᵣ ψ y) ≤ subOrder Q X φ (fun y ↦ t.toFun y ψ) := by
          rw [subOrder_apply]
          exact le_iInf fun y ↦ (iInf_le _ y).trans
            (rightMulResiduation_mono_right_cotop (t.le_apply y ψ))
        exact (mul_le_mul' le_rfl hsub).trans (t.mul_subOrder_le x ψ φ) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Bijection between `Q`-cotopologies and point-to-fuzzy-set operators `X → (X → Q) → Q`. -/
def qCotopologyEquivPointOp : QCotopology Q X ≃ QCotopPointOp Q X :=
  qCotopologyEquivClosureOp.trans qCotopClosureOpEquivPointOp

@[simp] theorem qCotopologyEquivPointOp_apply (τ : QCotopology Q X) (x : X) (μ : X → Q) :
    (qCotopologyEquivPointOp τ).toFun x μ = cotopClosure τ μ x := by rfl

/-! ### Continuous maps, `Q-CTop`, and the functor `ζ : Q-CTop ⥤ Q-App` -/

/-- Continuity of a map `f : X → Y` between `Q`-cotopological spaces: pullbacks of closed fuzzy
subsets are closed. -/
def IsCotopContinuous (τX : QCotopology Q X) (τY : QCotopology Q Y) (f : X → Y) : Prop :=
  ∀ φ ∈ τY.isClosed, (φ ∘ f) ∈ τX.isClosed

theorem isCotopContinuous_def (τX : QCotopology Q X) (τY : QCotopology Q Y) (f : X → Y) :
    IsCotopContinuous τX τY f = ∀ φ ∈ τY.isClosed, (φ ∘ f) ∈ τX.isClosed := by rfl

@[grind =] theorem isCotopContinuous_iff {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {f : X → Y} :
    IsCotopContinuous τX τY f ↔ ∀ φ ∈ τY.isClosed, (φ ∘ f) ∈ τX.isClosed := by rfl

theorem IsCotopContinuous.id (τ : QCotopology Q X) : IsCotopContinuous τ τ _root_.id :=
  fun _ hφ ↦ hφ

theorem IsCotopContinuous.comp {Z : Type*} {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {τZ : QCotopology Q Z} {g : Y → Z} {f : X → Y}
    (hg : IsCotopContinuous τY τZ g) (hf : IsCotopContinuous τX τY f) :
    IsCotopContinuous τX τZ (g ∘ f) := fun φ hφ ↦ hf (φ ∘ g) (hg φ hφ)

theorem isCotopContinuous_iff_cotopClosure {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {f : X → Y} :
    IsCotopContinuous τX τY f ↔ ∀ μ : Y → Q, cotopClosure τX (μ ∘ f) ≤ cotopClosure τY μ ∘ f :=
  ⟨fun hf μ ↦ cotopClosure_le_of_mem (hf _ (cotopClosure_mem τY μ))
      (fun x ↦ le_cotopClosure τY μ (f x)),
   fun h φ hφ ↦ by
     rw [mem_isClosed_iff_cotopClosure_eq] at hφ ⊢
     exact le_antisymm ((h φ).trans_eq (by rw [hφ])) (le_cotopClosure τX (φ ∘ f))⟩

/-- Bundled continuous morphism between `Q`-cotopological spaces. -/
structure QCTopHom (τX : QCotopology Q X) (τY : QCotopology Q Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Cotopological continuity of `toFun`. -/
  continuous_toFun' : IsCotopContinuous τX τY toFun

instance instCoeFunQCTopHom {τX : QCotopology Q X} {τY : QCotopology Q Y} :
    CoeFun (QCTopHom τX τY) (fun _ ↦ X → Y) := ⟨QCTopHom.toFun⟩

@[simp] theorem QCTopHom.mk_apply {τX : QCotopology Q X} {τY : QCotopology Q Y}
    (f : X → Y) (hf : IsCotopContinuous τX τY f) (x : X) :
    (QCTopHom.mk f hf : QCTopHom τX τY) x = f x := by rfl

@[ext] theorem QCTopHom.ext {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {f g : QCTopHom τX τY} (h : ∀ x : X, f x = g x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

theorem QCTopHom.continuous_toFun {τX : QCotopology Q X} {τY : QCotopology Q Y}
    (f : QCTopHom τX τY) : IsCotopContinuous τX τY f := f.continuous_toFun'

/-- Identity morphism of a `Q`-cotopological space. -/
def QCTopHom.id (τ : QCotopology Q X) : QCTopHom τ τ := ⟨_root_.id, IsCotopContinuous.id τ⟩
@[simp, grind =] theorem QCTopHom.id_apply (τ : QCotopology Q X) (x : X) :
    QCTopHom.id τ x = x := by rfl

/-- Composition of continuous maps between `Q`-cotopological spaces. -/
def QCTopHom.comp {Z : Type*} {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {τZ : QCotopology Q Z} (g : QCTopHom τY τZ) (f : QCTopHom τX τY) : QCTopHom τX τZ :=
  ⟨g ∘ f, g.continuous_toFun.comp f.continuous_toFun⟩
@[simp, grind =] theorem QCTopHom.comp_apply {Z : Type*} {τX : QCotopology Q X}
    {τY : QCotopology Q Y} {τZ : QCotopology Q Z}
    (g : QCTopHom τY τZ) (f : QCTopHom τX τY) (x : X) : (g.comp f) x = g (f x) := by rfl

end CotopologyBasic

/-- The category `Q-CTop` of `Q`-cotopological spaces and continuous maps. -/
structure QCTopCat (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- The `Q`-cotopology on `carrier`. -/
  str : QCotopology Q carrier

section QCTopCategory

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
variable {X : Type v} {Y : Type w}

instance instCoeSortQCTopCat : CoeSort (QCTopCat.{u, v} Q) (Type v) := ⟨QCTopCat.carrier⟩

/-- Bundle a `Q`-cotopology as an object of `QCTopCat Q`. -/
@[expose] def QCTopCat.of (τ : QCotopology Q X) : QCTopCat.{u, v} Q := ⟨X, τ⟩
@[simp] theorem QCTopCat.coe_of (τ : QCotopology Q X) : (QCTopCat.of τ : Type v) = X := by rfl
@[simp] theorem QCTopCat.str_of (τ : QCotopology Q X) : (QCTopCat.of τ).str = τ := by rfl

instance instCategoryQCTopCat : Category.{v} (QCTopCat.{u, v} Q) where
  Hom X Y := QCTopHom X.str Y.str
  id X := QCTopHom.id X.str
  comp f g := g.comp f

@[simp] theorem QCTopCat.id_toFun (X : QCTopCat.{u, v} Q) (x : X) :
    (𝟙 X : X ⟶ X).toFun x = x := by rfl
@[simp] theorem QCTopCat.comp_toFun {X Y Z : QCTopCat.{u, v} Q} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl
@[ext] theorem QCTopCat.hom_ext {X Y : QCTopCat.{u, v} Q} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g := QCTopHom.ext h

/-- The underlying `Q`-approach structure `ζ(τ)(x, A) = cotopClosure τ (1_A) x`. -/
noncomputable def cotopToApproach (τ : QCotopology Q X) : QApproachSpace Q X where
  dist x A := cotopClosure τ (crispIndicator Q 1 A) x
  singleton_ge_one' x := by simpa using le_cotopClosure τ (crispIndicator Q 1 {x}) x
  empty_eq_bot' x := by simp
  union_eq_sup' x A B := by rw [crispIndicator_union, cotopClosure_sup]; rfl
  le_inf_mul' x A B := by
    have hpt := (qCotopologyEquivPointOp τ).mul_subOrder_le x
      (crispIndicator Q 1 A) (crispIndicator Q 1 B)
    simp only [qCotopologyEquivPointOp_apply] at hpt
    change cotopClosure τ (crispIndicator Q 1 B) x *
      subOrder Q X (crispIndicator Q 1 B) (cotopClosure τ (crispIndicator Q 1 A)) ≤
      cotopClosure τ (crispIndicator Q 1 A) x at hpt
    rw [subOrder_crispIndicator_one, mul_comm] at hpt; exact hpt

theorem cotopToApproach_def (τ : QCotopology Q X) :
    (cotopToApproach τ : X → Set X → Q) = fun x A ↦ cotopClosure τ (crispIndicator Q 1 A) x := by
  rfl
@[simp, grind =] theorem cotopToApproach_apply (τ : QCotopology Q X) (x : X) (A : Set X) :
    cotopToApproach τ x A = cotopClosure τ (crispIndicator Q 1 A) x := by rfl

theorem IsCotopContinuous.isApproachContinuous {τX : QCotopology Q X} {τY : QCotopology Q Y}
    {f : X → Y} (hf : IsCotopContinuous τX τY f) :
    IsApproachContinuous (cotopToApproach τX) (cotopToApproach τY) f := by
  rw [isApproachContinuous_iff]; intro x A; simp only [cotopToApproach_apply]
  have hle : crispIndicator Q (1 : Q) A ≤ crispIndicator Q (1 : Q) (f '' A) ∘ f :=
    crispIndicator_le_iff.mpr fun a ha ↦ by simp [Set.mem_image_of_mem f ha]
  exact (cotopClosure_mono τX hle x).trans
    (isCotopContinuous_iff_cotopClosure.mp hf (crispIndicator Q 1 (f '' A)) x)

variable (Q) in
/-- The functor `ζ : Q-CTop ⥤ Q-App` restricting closure to crisp subsets. -/
noncomputable def zetaFunctor : QCTopCat.{u, v} Q ⥤ QAppCat.{u, v} Q where
  obj X := QAppCat.of (cotopToApproach X.str)
  map f := ⟨f.toFun, f.continuous_toFun.isApproachContinuous⟩
  map_id _ := by ext x; simp; rfl
  map_comp _ _ := by ext x; simp; rfl

/-- Specialization `Q`-order `Ω(τ) = Ω(ζ(τ))` of a `Q`-cotopological space. -/
noncomputable def cotopSpecQOrder (τ : QCotopology Q X) : QOrder Q X :=
  specQOrder (cotopToApproach τ)
theorem cotopSpecQOrder_def (τ : QCotopology Q X) :
    cotopSpecQOrder τ = specQOrder (cotopToApproach τ) := by rfl
@[simp, grind =] theorem cotopSpecQOrder_apply (τ : QCotopology Q X) (x y : X) :
    cotopSpecQOrder τ x y = cotopClosure τ (crispIndicator Q 1 {y}) x := by
  rw [cotopSpecQOrder_def, specQOrder_apply, cotopToApproach_apply]

/-- A `Q`-cotopological space is `T_0` if its specialization `Q`-order is separated. -/
def IsT0Cotopology (τ : QCotopology Q X) : Prop := (cotopSpecQOrder τ).IsSeparated
theorem isT0Cotopology_def (τ : QCotopology Q X) :
    IsT0Cotopology τ = (cotopSpecQOrder τ).IsSeparated := by rfl
@[simp, grind =] theorem isT0Cotopology_iff_isSeparated_cotopToApproach {τ : QCotopology Q X} :
    IsT0Cotopology τ ↔ (cotopToApproach τ).IsSeparated := by
  rw [isT0Cotopology_def, cotopSpecQOrder_def, QApproachSpace.isSeparated_def]

end QCTopCategory

/-! ### Left adjoint right-inverse functor `κ : Q-App ⥤ Q-CTop` over linearly ordered quantales -/

section LinearlyOrderedCotopology

variable {Q : Type u} [CommMonoid Q] [CompleteLinearOrder Q] [IsQuantale Q]

/-- Over a linearly ordered quantale `Q`, the set `κ(δ)` of continuous maps `(X, δ) → K` forms a
`Q`-cotopology on `X`. -/
noncomputable def approachToCotop {X : Type v} (δ : QApproachSpace Q X) : QCotopology Q X where
  isClosed := {φ : X → Q | IsApproachContinuous δ (spaceK Q) φ}
  bot_mem := by
    change IsApproachContinuous δ (spaceK Q) (crispIndicator Q ⊥ Set.univ)
    rw [isApproachContinuous_iff]
    intro x A
    by_cases hA : A.Nonempty
    · rw [spaceK_apply_of_nonempty Q (hA.image _)]
      rcases hA with ⟨a₀, ha₀⟩
      have hbot : sInf (crispIndicator Q (⊥ : Q) Set.univ '' A) = ⊥ :=
        eq_bot_iff.mpr <| (sInf_le (Set.mem_image_of_mem _ ha₀)).trans_eq (by simp)
      rw [hbot, bot_rightMulResiduation_eq_top]; exact le_top
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le
  sup_mem := fun {φ ψ} hφ hψ ↦ by
    change IsApproachContinuous δ (spaceK Q) φ at hφ
    change IsApproachContinuous δ (spaceK Q) ψ at hψ
    change IsApproachContinuous δ (spaceK Q) (φ ⊔ ψ)
    rw [isApproachContinuous_iff] at hφ hψ ⊢
    intro x A
    set B : Set X := {a ∈ A | ψ a ≤ φ a}
    set C : Set X := {a ∈ A | φ a ≤ ψ a}
    have hBC : A = B ∪ C := by
      ext a; simp only [Set.mem_union, B, C]
      exact ⟨fun ha ↦ (le_total (ψ a) (φ a)).imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩),
        by rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha⟩
    have himB : (φ ⊔ ψ) '' B = φ '' B := by
      ext y; simp only [Set.mem_image, Pi.sup_apply, B]
      exact ⟨fun ⟨a, ⟨ha, hle⟩, h⟩ ↦ ⟨a, ⟨ha, hle⟩, (sup_eq_left.mpr hle).symm.trans h⟩,
        fun ⟨a, ⟨ha, hle⟩, h⟩ ↦ ⟨a, ⟨ha, hle⟩, (sup_eq_left.mpr hle).trans h⟩⟩
    have himC : (φ ⊔ ψ) '' C = ψ '' C := by
      ext y; simp only [Set.mem_image, Pi.sup_apply, C]
      exact ⟨fun ⟨a, ⟨ha, hle⟩, h⟩ ↦ ⟨a, ⟨ha, hle⟩, (sup_eq_right.mpr hle).symm.trans h⟩,
        fun ⟨a, ⟨ha, hle⟩, h⟩ ↦ ⟨a, ⟨ha, hle⟩, (sup_eq_right.mpr hle).trans h⟩⟩
    calc
      δ x A = δ x B ⊔ δ x C := by rw [hBC, δ.union_eq_sup]
      _ ≤ spaceK Q (φ x) (φ '' B) ⊔ spaceK Q (ψ x) (ψ '' C) := sup_le_sup (hφ x B) (hψ x C)
      _ = spaceK Q (φ x) ((φ ⊔ ψ) '' B) ⊔ spaceK Q (ψ x) ((φ ⊔ ψ) '' C) := by rw [himB, himC]
      _ ≤ spaceK Q ((φ ⊔ ψ) x) ((φ ⊔ ψ) '' B) ⊔ spaceK Q ((φ ⊔ ψ) x) ((φ ⊔ ψ) '' C) :=
        sup_le_sup (spaceK_mono_left Q le_sup_left _) (spaceK_mono_left Q le_sup_right _)
      _ = spaceK Q ((φ ⊔ ψ) x) ((φ ⊔ ψ) '' A) := by
        rw [← (spaceK Q).union_eq_sup, ← Set.image_union, ← hBC]
  sInf_mem := fun {S} hS ↦ by
    change IsApproachContinuous δ (spaceK Q) (sInf S)
    rw [isApproachContinuous_iff]
    intro x A
    by_cases hA : A.Nonempty
    · rw [spaceK_apply_of_nonempty Q (hA.image _), sInf_apply, rightMulResiduation_iInf]
      refine le_iInf fun φ ↦ ?_
      have hstep := isApproachContinuous_iff.mp (hS φ.2) x A
      rw [spaceK_apply_of_nonempty Q (hA.image _)] at hstep
      have hinf_le : sInf (sInf S '' A) ≤ sInf (φ.1 '' A) := by
        rw [sInf_image, sInf_image]; exact iInf₂_mono fun a _ ↦ sInf_le φ.2 a
      exact hstep.trans (rightMulResiduation_anti_left_cotop hinf_le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le
  imp_mem := fun p {φ} hφ ↦ by
    change IsApproachContinuous δ (spaceK Q) φ at hφ
    change IsApproachContinuous δ (spaceK Q) (fun x ↦ p ⇨ᵣ φ x)
    rw [isApproachContinuous_iff] at hφ ⊢
    intro x A
    by_cases hA : A.Nonempty
    · rw [spaceK_apply_of_nonempty Q (hA.image _)]
      have hstep := hφ x A; rw [spaceK_apply_of_nonempty Q (hA.image _)] at hstep
      have him : sInf ((fun a ↦ p ⇨ᵣ φ a) '' A) = p ⇨ᵣ sInf (φ '' A) := by
        rw [sInf_image, sInf_image, rightMulResiduation_iInf]
        refine congrArg iInf <| funext fun a ↦ ?_
        exact (rightMulResiduation_iInf p (fun _ : a ∈ A ↦ φ a)).symm
      have htrans : sInf (φ '' A) ⇨ᵣ φ x ≤ (p ⇨ᵣ sInf (φ '' A)) ⇨ᵣ (p ⇨ᵣ φ x) := by
        rw [← mul_le_iff_le_rightMulResiduation, mul_comm]
        exact rightMulResiduation_trans p (sInf (φ '' A)) (φ x)
      rw [him]; exact hstep.trans htrans
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le

@[simp, grind =] theorem mem_approachToCotop_iff {X : Type v} {δ : QApproachSpace Q X}
    {φ : X → Q} : φ ∈ (approachToCotop δ).isClosed ↔ IsApproachContinuous δ (spaceK Q) φ := by rfl

/-- Closed fuzzy subsets of `κ(Γ(α))` coincide with the weights of `α`. -/
theorem mem_approachToCotop_alexandroffApproach_iff {X : Type v} (α : QOrder Q X) (φ : X → Q) :
    φ ∈ (approachToCotop (alexandroffApproach α)).isClosed ↔ IsWeight α φ := by
  rw [mem_approachToCotop_iff, isApproachContinuous_alexandroffApproach_iff,
    specQOrder_spaceK, isWeight_iff_isQOrderPreserving_alphaR]

theorem approachToCotop_alexandroffApproach_isClosed {X : Type v} (α : QOrder Q X) :
    (approachToCotop (alexandroffApproach α)).isClosed = {φ : X → Q | IsWeight α φ} := by
  ext φ; exact mem_approachToCotop_alexandroffApproach_iff α φ

/-- In `(X, κ(δ))`, the closure of the crisp indicator `1_A` equals `x ↦ δ(x, A)`. -/
theorem cotopClosure_approachToCotop_crispIndicator_one {X : Type v} (δ : QApproachSpace Q X)
    (A : Set X) :
    cotopClosure (approachToCotop δ) (crispIndicator Q 1 A) = fun x ↦ δ x A := by
  refine le_antisymm
    (cotopClosure_le_of_mem (dist_isApproachContinuous_spaceK δ A)
      (crispIndicator_le_iff.mpr fun x hx ↦ δ.mem_ge_one hx))
    (le_sInf fun φ ⟨hφ, hle⟩ x ↦ ?_)
  by_cases hA : A.Nonempty
  · have hstep := isApproachContinuous_iff.mp hφ x A
    rw [spaceK_apply_of_nonempty Q (hA.image _)] at hstep
    have hone : (1 : Q) ≤ sInf (φ '' A) := by
      rw [sInf_image]; exact le_iInf₂ fun a ha ↦ (crispIndicator_le_iff.mp hle) a ha
    exact hstep.trans
      ((rightMulResiduation_anti_left_cotop hone).trans_eq (one_rightMulResiduation (φ x)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le

/-- `κ` is right inverse to `ζ`: `ζ(κ(δ)) = δ` for every `Q`-approach space `δ`. -/
@[simp, grind =] theorem cotopToApproach_approachToCotop {X : Type v} (δ : QApproachSpace Q X) :
    cotopToApproach (approachToCotop δ) = δ := by
  ext x A; rw [cotopToApproach_apply, cotopClosure_approachToCotop_crispIndicator_one]

theorem IsApproachContinuous.isCotopContinuous_approachToCotop {X : Type v} {Y : Type w}
    {δX : QApproachSpace Q X} {δY : QApproachSpace Q Y} {f : X → Y}
    (hf : IsApproachContinuous δX δY f) :
    IsCotopContinuous (approachToCotop δX) (approachToCotop δY) f := fun _ hφ ↦ hφ.comp hf

/-- Hom-level adjunction `κ ⊣ ζ` between `Q`-approach spaces and `Q`-cotopological spaces. -/
theorem isCotopContinuous_approachToCotop_iff {X : Type v} {Y : Type w}
    {δ : QApproachSpace Q X} {τ : QCotopology Q Y} {f : X → Y} :
    IsCotopContinuous (approachToCotop δ) τ f ↔
      IsApproachContinuous δ (cotopToApproach τ) f := by
  refine ⟨fun hf ↦ by simpa [cotopToApproach_approachToCotop] using hf.isApproachContinuous,
    fun hf φ hφ ↦ ?_⟩
  rw [mem_approachToCotop_iff, isApproachContinuous_iff]
  intro x A
  by_cases hA : A.Nonempty
  · set p := sInf ((φ ∘ f) '' A)
    have hcrisp : crispIndicator Q (1 : Q) (f '' A) ≤ fun y ↦ p ⇨ᵣ φ y :=
      crispIndicator_le_iff.mpr fun y ⟨a, ha, hay⟩ ↦ by
        subst hay; rw [one_le_rightMulResiduation_iff]
        exact sInf_le (Set.mem_image_of_mem (φ ∘ f) ha)
    have hcl := cotopClosure_le_of_mem (τ.imp_mem p hφ) hcrisp
    calc
      δ x A ≤ cotopClosure τ (crispIndicator Q 1 (f '' A)) (f x) :=
        isApproachContinuous_iff.mp hf x A
      _ ≤ p ⇨ᵣ φ (f x) := hcl (f x)
      _ = spaceK Q ((φ ∘ f) x) ((φ ∘ f) '' A) := by
        rw [spaceK_apply_of_nonempty Q (hA.image _)]; rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le

variable (Q) in
/-- The functor `κ : Q-App ⥤ Q-CTop` sending `(X, δ)` to its continuous maps into `K`. -/
noncomputable def kappaFunctor : QAppCat.{u, v} Q ⥤ QCTopCat.{u, v} Q where
  obj X := QCTopCat.of (approachToCotop X.str)
  map f := ⟨f.toFun, f.continuous_toFun.isCotopContinuous_approachToCotop⟩
  map_id X := QCTopCat.hom_ext fun x ↦ QAppCat.id_toFun X x
  map_comp f g := QCTopCat.hom_ext fun x ↦ QAppCat.comp_toFun f g x

variable (Q) in
/-- The adjunction `κ ⊣ ζ` between `Q`-approach spaces and `Q`-cotopological spaces. -/
noncomputable def kappaZetaAdjunction : kappaFunctor.{u, v} Q ⊣ zetaFunctor.{u, v} Q :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun (f : QCTopHom (approachToCotop X.str) Y.str) ↦
            ({ toFun := f.toFun
               continuous_toFun' :=
                 isCotopContinuous_approachToCotop_iff.mp f.continuous_toFun } :
              QApproachHom X.str (cotopToApproach Y.str))
          invFun := fun (g : QApproachHom X.str (cotopToApproach Y.str)) ↦
            ({ toFun := g.toFun
               continuous_toFun' :=
                 isCotopContinuous_approachToCotop_iff.mpr g.continuous_toFun } :
              QCTopHom (approachToCotop X.str) Y.str)
          left_inv := fun _ ↦ QCTopHom.ext fun _ ↦ rfl
          right_inv := fun _ ↦ QApproachHom.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun f g ↦ QCTopHom.ext fun x ↦ QAppCat.comp_toFun f g x
      homEquiv_naturality_right := fun _ _ ↦ by
        apply QAppCat.hom_ext; intro x; rw [QAppCat.comp_toFun]; rfl }

variable (Q) in
/-- Natural isomorphism `κ ⋙ ζ ≅ 𝟭` witnessing that `κ` is right inverse to `ζ`. -/
noncomputable def kappaZetaCompIso :
    kappaFunctor.{u, v} Q ⋙ zetaFunctor.{u, v} Q ≅ 𝟭 (QAppCat.{u, v} Q) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := ⟨_root_.id, by
          change IsApproachContinuous (cotopToApproach (approachToCotop X.str)) X.str _root_.id
          rw [cotopToApproach_approachToCotop]; exact IsApproachContinuous.id X.str⟩
        inv := ⟨_root_.id, by
          change IsApproachContinuous X.str (cotopToApproach (approachToCotop X.str)) _root_.id
          rw [cotopToApproach_approachToCotop]; exact IsApproachContinuous.id X.str⟩
        hom_inv_id := QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.id_toFun]; rfl
        inv_hom_id := QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.id_toFun]; rfl })
    (fun _ ↦ QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.comp_toFun]; rfl)

end LinearlyOrderedCotopology

/-! ### Closed fuzzy subsets of `K` over a left-continuous t-norm -/

section ResiduatedTNormCotopology

/-- Over `([0, 1], &, 1)` for a left-continuous (residuated) t-norm `T`, the closed fuzzy subsets
of `κ(δ_K)` are precisely the maps `φ : [0, 1] → [0, 1]` satisfying `y ⇨ᵣ x ≤ φ y ⇨ᵣ φ x` that
are right-continuous at every point. -/
theorem mem_approachToCotop_spaceK_iff (T : ResiduatedTNorm)
    (φ : Order.TNormQuantale T.toTNorm → Order.TNormQuantale T.toTNorm) :
    φ ∈ (approachToCotop (spaceK (Order.TNormQuantale T.toTNorm))).isClosed ↔
      (∀ x y : Order.TNormQuantale T.toTNorm, y ⇨ᵣ x ≤ φ y ⇨ᵣ φ x) ∧
        ∀ x : Order.TNormQuantale T.toTNorm, ContinuousWithinAt φ (Set.Ici x) x := by
  let Q := Order.TNormQuantale T.toTNorm
  rw [mem_approachToCotop_iff, isApproachContinuous_iff]
  constructor
  · intro hφ
    have hrel : ∀ x y : Q, y ⇨ᵣ x ≤ φ y ⇨ᵣ φ x := fun x y ↦ by
      have h := hφ x {y}
      rw [Set.image_singleton, spaceK_singleton, spaceK_singleton] at h; exact h
    have hmono : Monotone φ := fun x y hxy ↦ by
      rw [← one_le_rightMulResiduation_iff] at hxy ⊢; exact hxy.trans (hrel y x)
    have hpres : ∀ {A : Set Q}, A.Nonempty → φ (sInf A) = sInf (φ '' A) := fun {A} hA ↦ by
      refine le_antisymm (le_sInf fun _ ⟨a, ha, hb⟩ ↦ hb ▸ hmono (sInf_le ha)) ?_
      rw [← one_le_rightMulResiduation_iff]
      have h := hφ (sInf A) A
      rw [spaceK_apply_of_nonempty Q hA, spaceK_apply_of_nonempty Q (hA.image φ)] at h
      exact (rightMulResiduation_self_ge_one (sInf A)).trans h
    refine ⟨hrel, fun x ↦ ?_⟩
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy; exact hb.trans_le (hmono hy)
    · by_cases hIoi : (Set.Ioi x).Nonempty
      · have hle : x ≤ sInf (Set.Ioi x) := le_sInf fun y hy ↦ le_of_lt hy
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hinf_lt : sInf (φ '' Set.Ioi x) < b := by rw [← hpres hIoi, ← heq]; exact hb
          rw [sInf_image, iInf_lt_iff] at hinf_lt
          rcases hinf_lt with ⟨a, ha⟩; rw [iInf_lt_iff] at ha; rcases ha with ⟨hxa, hφa⟩
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxa)] with y hy
          exact (hmono (le_of_lt hy)).trans_lt hφa
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with
            y hy₁ hy₂
          have hyx : y = x := le_antisymm
            (not_lt.mp fun hxy : x < y ↦
              not_le_of_gt hy₂ (sInf_le (show y ∈ Set.Ioi x from hxy))) hy₁
          simpa [hyx] using hb
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hyx : y = x := le_antisymm (not_lt.mp fun hxy ↦ hIoi ⟨y, hxy⟩) hy
        simpa [hyx] using hb
  · rintro ⟨hrel, hcont⟩ x A
    have hmono : Monotone φ := fun u v huv ↦ by
      rw [← one_le_rightMulResiduation_iff] at huv ⊢; exact huv.trans (hrel v u)
    by_cases hA : A.Nonempty
    · rw [spaceK_apply_of_nonempty Q hA, spaceK_apply_of_nonempty Q (hA.image φ)]
      have hpres : φ (sInf A) = sInf (φ '' A) := by
        refine le_antisymm (le_sInf fun _ ⟨a, ha, hb⟩ ↦ hb ▸ hmono (sInf_le ha)) ?_
        have hne : Filter.NeBot (𝓝[A] (sInf A)) :=
          mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hA (OrderBot.bddBelow A))
        have htend : Filter.Tendsto φ (𝓝[A] (sInf A)) (𝓝 (φ (sInf A))) :=
          (hcont (sInf A)).mono fun a ha ↦ sInf_le ha
        exact (isClosed_Ici (a := sInf (φ '' A))).mem_of_tendsto htend
          (Filter.eventually_inf_principal.mpr <|
            Filter.Eventually.of_forall fun a ha ↦ sInf_le (Set.mem_image_of_mem φ ha))
      rw [← hpres]; exact hrel x (sInf A)
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, (spaceK Q).empty_eq_bot]; exact bot_le

end ResiduatedTNormCotopology

/-! ### Strong `Q`-cotopologies, initial structures, and scalar commutation -/

section StrongCotopologyGeneral

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- A `Q`-cotopology `τ` is strong if `p * φ` is closed for all `p : Q` and `φ ∈ τ.isClosed`. -/
def QCotopology.IsStrong {X : Type v} (τ : QCotopology Q X) : Prop :=
  ∀ (p : Q) {φ : X → Q}, φ ∈ τ.isClosed → (fun x ↦ p * φ x) ∈ τ.isClosed

theorem QCotopology.isStrong_def {X : Type v} (τ : QCotopology Q X) :
    τ.IsStrong = ∀ (p : Q) {φ : X → Q}, φ ∈ τ.isClosed → (fun x ↦ p * φ x) ∈ τ.isClosed := by
  rfl

@[grind =] theorem QCotopology.isStrong_iff {X : Type v} {τ : QCotopology Q X} :
    τ.IsStrong ↔ ∀ (p : Q) {φ : X → Q}, φ ∈ τ.isClosed → (fun x ↦ p * φ x) ∈ τ.isClosed := by
  rfl

/-- A `Q`-cotopological space is strong if and only if its closure operator commutes with scalar
quantale multiplication `p * -`. -/
theorem QCotopology.isStrong_iff_cotopClosure_mul {X : Type v} (τ : QCotopology Q X) :
    τ.IsStrong ↔
      ∀ (p : Q) (μ : X → Q),
        cotopClosure τ (fun x ↦ p * μ x) = fun x ↦ p * cotopClosure τ μ x :=
  ⟨fun hstrong p μ ↦ funext fun x ↦ le_antisymm
      (cotopClosure_le_of_mem (hstrong p (cotopClosure_mem τ μ))
        (fun y ↦ mul_le_mul' le_rfl (le_cotopClosure τ μ y)) x)
      (mul_cotopClosure_le τ p μ x),
   fun hmul p φ hφ ↦ by
     rw [mem_isClosed_iff_cotopClosure_eq] at hφ ⊢; rw [hmul p φ, hφ]⟩

private theorem iSup_fin_mem_isClosed {X : Type v} (τ : QCotopology Q X) :
    ∀ {m : ℕ} (g : Fin (m + 1) → X → Q),
      (∀ i, g i ∈ τ.isClosed) → (⨆ i : Fin (m + 1), g i) ∈ τ.isClosed
  | 0, g, hg => by
    have heq : (⨆ i : Fin 1, g i) = g 0 :=
      le_antisymm (iSup_le fun i ↦ by rw [Fin.eq_zero i]) (le_iSup g 0)
    rw [heq]; exact hg 0
  | m + 1, g, hg => by
    have heq : (⨆ i : Fin (m + 2), g i) = g 0 ⊔ ⨆ j : Fin (m + 1), g j.succ :=
      le_antisymm
        (iSup_le fun i ↦ Fin.cases le_sup_left
          (fun j ↦ le_sup_of_le_right (le_iSup (fun k : Fin (m + 1) ↦ g k.succ) j)) i)
        (sup_le (le_iSup g 0) (iSup_le fun j ↦ le_iSup g j.succ))
    rw [heq]
    exact τ.sup_mem (hg 0) (iSup_fin_mem_isClosed τ (fun j ↦ g j.succ) fun j ↦ hg j.succ)

/-- Finite-supremum commutation for `cotopClosure`. -/
theorem cotopClosure_iSup_fin {X : Type v} (τ : QCotopology Q X) {n : ℕ} (hn : 0 < n)
    (g : Fin n → X → Q) :
    cotopClosure τ (⨆ i : Fin n, g i) = ⨆ i : Fin n, cotopClosure τ (g i) := by
  cases n with
  | zero => omega
  | succ m =>
    exact le_antisymm
      (cotopClosure_le_of_mem
        (iSup_fin_mem_isClosed τ (fun i ↦ cotopClosure τ (g i)) fun i ↦ cotopClosure_mem τ (g i))
        (iSup_mono fun i ↦ le_cotopClosure τ (g i)))
      (iSup_le fun i ↦ cotopClosure_mono τ (le_iSup g i))

end StrongCotopologyGeneral

/-- The full subcategory `Strong-Q-CTop` of strong `Q`-cotopological spaces. -/
structure StrongQCTopCat (Q : Type u) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Type (max u (v + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- The `Q`-cotopology on `carrier`. -/
  str : QCotopology Q carrier
  /-- Strength condition on `str`. -/
  isStrong' : str.IsStrong

section StrongQCTopCategory

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]

instance instCoeSortStrongQCTopCat : CoeSort (StrongQCTopCat.{u, v} Q) (Type v) :=
  ⟨StrongQCTopCat.carrier⟩

/-- Bundle a strong `Q`-cotopology as an object of `StrongQCTopCat Q`. -/
@[expose] def StrongQCTopCat.of {X : Type v} (τ : QCotopology Q X) (h : τ.IsStrong) :
    StrongQCTopCat.{u, v} Q := ⟨X, τ, h⟩
theorem StrongQCTopCat.isStrong (X : StrongQCTopCat.{u, v} Q) : X.str.IsStrong := X.isStrong'

instance instCategoryStrongQCTopCat : Category.{v} (StrongQCTopCat.{u, v} Q) where
  Hom X Y := QCTopHom X.str Y.str
  id X := QCTopHom.id X.str
  comp f g := g.comp f

@[simp] theorem StrongQCTopCat.id_toFun (X : StrongQCTopCat.{u, v} Q) (x : X) :
    (𝟙 X : X ⟶ X).toFun x = x := by rfl
@[simp] theorem StrongQCTopCat.comp_toFun {X Y Z : StrongQCTopCat.{u, v} Q}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl
@[ext] theorem StrongQCTopCat.hom_ext {X Y : StrongQCTopCat.{u, v} Q} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toFun x = g.toFun x) : f = g := QCTopHom.ext h

/-- The initial strong `Q`-cotopology on `X` induced by an indexed family of maps
`f i : X → Y i` into `Q`-cotopological spaces `(Y i, τ i)`. -/
def initialStrongCotopology {I : Type*} {X : Type*} {Y : I → Type*}
    (τ : ∀ i : I, QCotopology Q (Y i)) (f : ∀ i : I, X → Y i) : QCotopology Q X where
  isClosed :=
    {φ : X → Q | ∀ σ : QCotopology Q X, σ.IsStrong →
      (∀ i : I, IsCotopContinuous σ (τ i) (f i)) → φ ∈ σ.isClosed}
  bot_mem := fun σ _ _ ↦ σ.bot_mem
  sup_mem := fun hφ hψ σ hσ hcont ↦ σ.sup_mem (hφ σ hσ hcont) (hψ σ hσ hcont)
  sInf_mem := fun hS σ hσ hcont ↦ σ.sInf_mem fun _ hφ ↦ hS hφ σ hσ hcont
  imp_mem := fun p {_} hφ σ hσ hcont ↦ σ.imp_mem p (hφ σ hσ hcont)

theorem initialStrongCotopology_isStrong {I : Type*} {X : Type*} {Y : I → Type*}
    (τ : ∀ i : I, QCotopology Q (Y i)) (f : ∀ i : I, X → Y i) :
    (initialStrongCotopology τ f).IsStrong :=
  fun p {_} hφ σ hσ hcont ↦ hσ p (hφ σ hσ hcont)

theorem initialStrongCotopology_map_continuous {I : Type*} {X : Type*} {Y : I → Type*}
    (τ : ∀ i : I, QCotopology Q (Y i)) (f : ∀ i : I, X → Y i) (i : I) :
    IsCotopContinuous (initialStrongCotopology τ f) (τ i) (f i) :=
  fun φ hφ _ _ hcont ↦ hcont i φ hφ

/-- Universal property of `initialStrongCotopology` among strong `Q`-cotopological spaces. -/
theorem isCotopContinuous_initialStrongCotopology_iff {I : Type*} {W X : Type*} {Y : I → Type*}
    {τW : QCotopology Q W} (hW : τW.IsStrong) (τ : ∀ i : I, QCotopology Q (Y i))
    (f : ∀ i : I, X → Y i) {g : W → X} :
    IsCotopContinuous τW (initialStrongCotopology τ f) g ↔
      ∀ i : I, IsCotopContinuous τW (τ i) (f i ∘ g) := by
  refine ⟨fun hg i ↦ (initialStrongCotopology_map_continuous τ f i).comp hg, fun h φ hφ ↦ ?_⟩
  let push : QCotopology Q X :=
    { isClosed := {ψ : X → Q | (ψ ∘ g) ∈ τW.isClosed}
      bot_mem := by
        change (crispIndicator Q (⊥ : Q) Set.univ ∘ g) ∈ τW.isClosed
        have hb : crispIndicator Q (⊥ : Q) Set.univ ∘ g = crispIndicator Q (⊥ : Q) Set.univ := by
          ext w; simp
        rw [hb]; exact τW.bot_mem
      sup_mem := fun h₁ h₂ ↦ τW.sup_mem h₁ h₂
      sInf_mem := fun {S} hS ↦ by
        change (fun w ↦ sInf S (g w)) ∈ τW.isClosed
        have heq : (fun w ↦ sInf S (g w)) = ⨅ ψ : S, (ψ.1 ∘ g) := by ext w; simp [sInf_apply]
        rw [heq]; exact τW.iInf_mem fun ψ ↦ hS ψ.2
      imp_mem := fun p {_} hψ ↦ τW.imp_mem p hψ }
  exact hφ push (fun p {_} hψ ↦ hW p hψ) fun i ψ hψ ↦ h i ψ hψ

/-- Product strong `Q`-cotopology on `∀ i : I, X i`. -/
def piStrongCotopology {I : Type w} {X : I → Type v} (τ : ∀ i : I, QCotopology Q (X i)) :
    QCotopology Q (∀ i : I, X i) :=
  initialStrongCotopology τ (fun i (p : ∀ j, X j) ↦ p i)
theorem piStrongCotopology_def {I : Type w} {X : I → Type v}
    (τ : ∀ i : I, QCotopology Q (X i)) :
    piStrongCotopology τ = initialStrongCotopology τ (fun i (p : ∀ j, X j) ↦ p i) := by rfl
theorem piStrongCotopology_isStrong {I : Type w} {X : I → Type v}
    (τ : ∀ i : I, QCotopology Q (X i)) : (piStrongCotopology τ).IsStrong :=
  initialStrongCotopology_isStrong τ (fun i (p : ∀ j, X j) ↦ p i)
theorem piStrongCotopology_proj_continuous {I : Type w} {X : I → Type v}
    (τ : ∀ i : I, QCotopology Q (X i)) (i : I) :
    IsCotopContinuous (piStrongCotopology τ) (τ i) (fun p : ∀ j, X j ↦ p i) :=
  initialStrongCotopology_map_continuous τ (fun j (p : ∀ k, X k) ↦ p j) i
theorem isCotopContinuous_piStrongCotopology_iff {W : Type*} {I : Type w} {X : I → Type v}
    {τW : QCotopology Q W} (hW : τW.IsStrong) (τ : ∀ i : I, QCotopology Q (X i))
    {g : W → ∀ i, X i} :
    IsCotopContinuous τW (piStrongCotopology τ) g ↔
      ∀ i : I, IsCotopContinuous τW (τ i) (fun w ↦ g w i) :=
  isCotopContinuous_initialStrongCotopology_iff hW τ (fun i (p : ∀ j, X j) ↦ p i)

end StrongQCTopCategory

/-! ### Product approach spaces and continuous t-norm theory -/

/-- Product `Q`-approach structure on `∀ i : I, X i` over a linearly ordered quantale `Q`,
defined via `ζ` of the product strong `Q`-cotopology of `κ(δ i)`. -/
noncomputable def piApproachSpace {Q : Type u} [CommMonoid Q] [CompleteLinearOrder Q]
    [IsQuantale Q] {I : Type w} {X : I → Type v} (δ : ∀ i : I, QApproachSpace Q (X i)) :
    QApproachSpace Q (∀ i : I, X i) :=
  cotopToApproach (piStrongCotopology (fun i ↦ approachToCotop (δ i)))

theorem piApproachSpace_def {Q : Type u} [CommMonoid Q] [CompleteLinearOrder Q] [IsQuantale Q]
    {I : Type w} {X : I → Type v} (δ : ∀ i : I, QApproachSpace Q (X i)) :
    piApproachSpace δ = cotopToApproach (piStrongCotopology (fun i ↦ approachToCotop (δ i))) := by
  rfl

theorem piApproachSpace_proj_continuous {Q : Type u} [CommMonoid Q] [CompleteLinearOrder Q]
    [IsQuantale Q] {I : Type w} {X : I → Type v} (δ : ∀ i : I, QApproachSpace Q (X i)) (i : I) :
    IsApproachContinuous (piApproachSpace δ) (δ i) (fun p ↦ p i) := by
  have h :=
    (piStrongCotopology_proj_continuous (fun j ↦ approachToCotop (δ j)) i).isApproachContinuous
  simpa [piApproachSpace_def, cotopToApproach_approachToCotop] using h

section ContinuousTNormCotopology

/-- Uniform rational grid value `projIcc 0 1 (k / n)` in `Order.TNormQuantale T.toTNorm`. -/
noncomputable def gridQuantale (T : Order.ContinuousTNorm) (k n : ℕ) :
    Order.TNormQuantale T.toTNorm :=
  ⟨Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ))⟩

theorem gridQuantale_def (T : Order.ContinuousTNorm) (k n : ℕ) :
    gridQuantale T k n = ⟨Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ))⟩ := by rfl

private theorem coe_gridQuantale_of_le (T : Order.ContinuousTNorm) {k n : ℕ} (hk : k ≤ n) :
    ((gridQuantale T k n).val : ℝ) = (k : ℝ) / (n : ℝ) := by
  change (Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ)) : ℝ) = (k : ℝ) / (n : ℝ)
  exact congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
     div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg n)⟩

private theorem coe_projIcc_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (Set.projIcc 0 1 zero_le_one u : ℝ) ≤ u := by
  change max (0 : ℝ) (min 1 u) ≤ u; exact max_le hu (min_le_right 1 u)

private theorem le_projIcc_quantale_of_coe_le (T : Order.ContinuousTNorm)
    {q : Order.TNormQuantale T.toTNorm} {u : ℝ} (hle : (q.val : ℝ) ≤ u) :
    q ≤ ⟨Set.projIcc 0 1 zero_le_one u⟩ := by
  rw [← Order.TNormQuantale.val_le_val_iff, ← Subtype.coe_le_coe]
  change (q.val : ℝ) ≤ max (0 : ℝ) (min 1 u)
  exact le_max_of_le_right (le_min q.val.2.2 hle)

/-- Over a continuous t-norm `T`, the closure of any fuzzy set `φ` in a strong cotopology `τ` is
given by the level-cut supremum `⨆ p, p * cotopClosure τ (1_{φ ≥ p})`, together with its countable
rational approximation. -/
theorem cotopClosure_eq_iSup_levelCut_and_grid (T : Order.ContinuousTNorm) {X : Type v}
    (τ : QCotopology (Order.TNormQuantale T.toTNorm) X) (hτ : τ.IsStrong)
    (φ : X → Order.TNormQuantale T.toTNorm) (x : X) :
    cotopClosure τ φ x =
      (⨆ p : Order.TNormQuantale T.toTNorm,
        p * cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {y | p ≤ φ y}) x) ∧
    cotopClosure τ φ x =
      ⨅ (n : ℕ) (_ : 2 ≤ n), ⨆ i : Fin n,
        gridQuantale T (i.1 + 1) n *
          cotopClosure τ
            (crispIndicator (Order.TNormQuantale T.toTNorm) 1
              {y | gridQuantale T i.1 n ≤ φ y}) x := by
  let Q := Order.TNormQuantale T.toTNorm
  have hcl6 := (QCotopology.isStrong_iff_cotopClosure_mul τ).mp hτ
  set L : Q := ⨆ p : Q, p * cotopClosure τ (crispIndicator Q 1 {y | p ≤ φ y}) x
  set G : Q := ⨅ (n : ℕ) (_ : 2 ≤ n), ⨆ i : Fin n,
    gridQuantale T (i.1 + 1) n *
      cotopClosure τ (crispIndicator Q 1 {y | gridQuantale T i.1 n ≤ φ y}) x
  have hlow : L ≤ cotopClosure τ φ x := iSup_le fun p ↦ by
    have hle : (fun y ↦ p * crispIndicator Q 1 {z | p ≤ φ z} y) ≤ φ := fun y ↦ by
      by_cases hy : p ≤ φ y <;> simp [hy]
    exact (congrFun (hcl6 p _) x).symm.trans_le (cotopClosure_mono τ hle x)
  have hcl_le_G : cotopClosure τ φ x ≤ G := le_iInf₂ fun n hn ↦ by
    have hn0 : 0 < n := by omega
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hpt : φ ≤ ⨆ i : Fin n, fun y ↦
        gridQuantale T (i.1 + 1) n *
          crispIndicator Q 1 {z | gridQuantale T i.1 n ≤ φ z} y := fun y ↦ by
      set r : ℝ := ((φ y).val : ℝ)
      have hr0 : 0 ≤ r := (φ y).val.2.1
      have hr1 : r ≤ 1 := (φ y).val.2.2
      set m : ℕ := min (Nat.floor (r * n)) (n - 1)
      have hm_lt : m < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hqm_le : gridQuantale T m n ≤ φ y := by
        rw [← Order.TNormQuantale.val_le_val_iff, ← Subtype.coe_le_coe,
          coe_gridQuantale_of_le T (le_of_lt hm_lt)]
        by_cases hfl : Nat.floor (r * n) ≤ n - 1
        · have hm_eq : m = Nat.floor (r * n) := min_eq_left hfl
          rw [hm_eq, div_le_iff₀ hnr]
          exact Nat.floor_le (mul_nonneg hr0 (le_of_lt hnr))
        · have hfl_ge : n ≤ Nat.floor (r * n) := by omega
          have hnr_le : (n : ℝ) ≤ r * (n : ℝ) :=
            (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le (mul_nonneg hr0 (le_of_lt hnr)))
          have h1 : (1 : ℝ) ≤ r := by nlinarith
          have hm_eq : m = n - 1 := min_eq_right (le_of_not_ge hfl)
          rw [hm_eq]
          exact (div_le_one_of_le₀ (Nat.cast_le.mpr (by omega)) (le_of_lt hnr)).trans h1
      have hφ_le_qm1 : φ y ≤ gridQuantale T (m + 1) n := by
        rw [← Order.TNormQuantale.val_le_val_iff, ← Subtype.coe_le_coe,
          coe_gridQuantale_of_le T hm_lt]
        by_cases hfl : Nat.floor (r * n) ≤ n - 1
        · have hm_eq : m = Nat.floor (r * n) := min_eq_left hfl
          rw [hm_eq, le_div_iff₀ hnr]
          exact le_of_lt (by
            simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r * n))
        · have hm_eq : m = n - 1 := min_eq_right (le_of_not_ge hfl)
          have hsucc : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : m + 1 = n)
          rw [hsucc, div_self (ne_of_gt hnr)]; exact hr1
      refine hφ_le_qm1.trans (by
        rw [iSup_apply]
        refine le_iSup_of_le ⟨m, hm_lt⟩ ?_
        change gridQuantale T (m + 1) n ≤
          gridQuantale T (m + 1) n * crispIndicator Q 1 {z | gridQuantale T m n ≤ φ z} y
        rw [crispIndicator_apply_of_mem Q hqm_le, mul_one])
    calc
      cotopClosure τ φ x ≤ cotopClosure τ (⨆ i : Fin n, fun y ↦ gridQuantale T (i.1 + 1) n *
            crispIndicator Q 1 {z | gridQuantale T i.1 n ≤ φ z} y) x := cotopClosure_mono τ hpt x
      _ = (⨆ i : Fin n, cotopClosure τ (fun y ↦ gridQuantale T (i.1 + 1) n *
            crispIndicator Q 1 {z | gridQuantale T i.1 n ≤ φ z} y)) x := by
        rw [cotopClosure_iSup_fin τ hn0]
      _ = ⨆ i : Fin n, gridQuantale T (i.1 + 1) n *
            cotopClosure τ (crispIndicator Q 1 {y | gridQuantale T i.1 n ≤ φ y}) x := by
        rw [iSup_apply]
        exact congrArg iSup (funext fun i ↦ congrFun (hcl6 (gridQuantale T (i.1 + 1) n) _) x)
  have hG_le_L : G ≤ L := by
    rw [← Order.TNormQuantale.val_le_val_iff, ← Subtype.coe_le_coe]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have huc :
        UniformContinuous (fun p : unitInterval × unitInterval ↦ (T.toTNorm p.1 p.2 : ℝ)) :=
      CompactSpace.uniformContinuous_of_continuous
        (continuous_subtype_val.comp T.continuous')
    obtain ⟨δ_step, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ_step)
    set n : ℕ := max N 2
    have hn2 : 2 ≤ n := le_max_right N 2
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hinv_lt : 1 / (n : ℝ) < δ_step := by
      have hN_lt : 1 / δ_step < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left N 2))
      rw [div_lt_iff₀ hnr_pos, mul_comm, ← div_lt_iff₀ hδ_pos]; exact hN_lt
    set u : ℝ := (L.val : ℝ) + ε
    have hu_nonneg : 0 ≤ u := add_nonneg L.val.2.1 (le_of_lt hε)
    have hbound : (⨆ i : Fin n, gridQuantale T (i.1 + 1) n *
          cotopClosure τ (crispIndicator Q 1 {y | gridQuantale T i.1 n ≤ φ y}) x) ≤
        ⟨Set.projIcc 0 1 zero_le_one u⟩ := by
      refine iSup_le fun i ↦ le_projIcc_quantale_of_coe_le T ?_
      set z := cotopClosure τ (crispIndicator Q 1 {y | gridQuantale T i.1 n ≤ φ y}) x
      have hd1 : dist (gridQuantale T (i.1 + 1) n).val (gridQuantale T i.1 n).val < δ_step := by
        change |((gridQuantale T (i.1 + 1) n).val : ℝ) -
          ((gridQuantale T i.1 n).val : ℝ)| < δ_step
        rw [coe_gridQuantale_of_le T i.2, coe_gridQuantale_of_le T (le_of_lt i.2)]
        have hdiff : ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) - (i.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          push_cast; ring
        rw [hdiff, abs_of_pos (by positivity)]; exact hinv_lt
      have hclose := hδ (show dist ((gridQuantale T (i.1 + 1) n).val, z.val)
          ((gridQuantale T i.1 n).val, z.val) < δ_step by
        rw [Prod.dist_eq]; exact max_lt hd1 (by simp [hδ_pos]))
      rw [Real.dist_eq] at hclose
      have hstep1 : (T.toTNorm (gridQuantale T (i.1 + 1) n).val z.val : ℝ) ≤
          (T.toTNorm (gridQuantale T i.1 n).val z.val : ℝ) + ε := by
        linarith [(abs_lt.mp hclose).2]
      have hstep2 : (T.toTNorm (gridQuantale T i.1 n).val z.val : ℝ) ≤ (L.val : ℝ) :=
        Subtype.coe_le_coe.mpr (Order.TNormQuantale.val_le_val_iff.mpr <| le_iSup
          (fun p : Q ↦ p * cotopClosure τ (crispIndicator Q 1 {y | p ≤ φ y}) x)
          (gridQuantale T i.1 n))
      change (T.toTNorm (gridQuantale T (i.1 + 1) n).val z.val : ℝ) ≤ (L.val : ℝ) + ε
      linarith
    exact (Subtype.coe_le_coe.mpr (Order.TNormQuantale.val_le_val_iff.mpr <|
      (iInf₂_le n hn2).trans hbound)).trans (coe_projIcc_le_of_nonneg hu_nonneg)
  exact ⟨le_antisymm (hcl_le_G.trans hG_le_L) hlow,
    le_antisymm hcl_le_G (hG_le_L.trans hlow)⟩

/-- Level-cut closure formula in a strong `[0, 1]`-cotopological space over continuous `T`. -/
theorem cotopClosure_eq_iSup_levelCut (T : Order.ContinuousTNorm) {X : Type v}
    (τ : QCotopology (Order.TNormQuantale T.toTNorm) X) (hτ : τ.IsStrong)
    (φ : X → Order.TNormQuantale T.toTNorm) (x : X) :
    cotopClosure τ φ x =
      ⨆ p : Order.TNormQuantale T.toTNorm,
        p * cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {y | p ≤ φ y}) x :=
  (cotopClosure_eq_iSup_levelCut_and_grid T τ hτ φ x).1

/-- Subbasis representation of closed fuzzy sets in a strong `[0, 1]`-cotopological space. -/
theorem closed_eq_biInf_grid (T : Order.ContinuousTNorm) {X : Type v}
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} (hτ : τ.IsStrong)
    {φ : X → Order.TNormQuantale T.toTNorm} (hφ : φ ∈ τ.isClosed) (x : X) :
    φ x =
      ⨅ (n : ℕ) (_ : 2 ≤ n), ⨆ i : Fin n,
        gridQuantale T (i.1 + 1) n *
          cotopClosure τ (crispIndicator (Order.TNormQuantale T.toTNorm) 1
            {y | gridQuantale T i.1 n ≤ φ y}) x := by
  have heq := mem_isClosed_iff_cotopClosure_eq.mp hφ
  simpa [heq] using (cotopClosure_eq_iSup_levelCut_and_grid T τ hτ φ x).2

/-- The crisp closures `{cotopClosure τ (1_A) | A ⊆ X}` form a subbasis of any strong
`[0, 1]`-cotopology `τ`. -/
theorem isClosed_subset_of_crispClosure_mem (T : Order.ContinuousTNorm) {X : Type v}
    {τ₁ τ₂ : QCotopology (Order.TNormQuantale T.toTNorm) X}
    (h₁ : τ₁.IsStrong) (h₂ : τ₂.IsStrong)
    (hsub : ∀ A : Set X,
      cotopClosure τ₁ (crispIndicator (Order.TNormQuantale T.toTNorm) 1 A) ∈ τ₂.isClosed) :
    τ₁.isClosed ⊆ τ₂.isClosed := by
  intro φ hφ
  have hrep : φ = ⨅ n : {m : ℕ // 2 ≤ m}, ⨆ i : Fin n.1, fun x ↦
      gridQuantale T (i.1 + 1) n.1 * cotopClosure τ₁
        (crispIndicator (Order.TNormQuantale T.toTNorm) 1
          {y | gridQuantale T i.1 n.1 ≤ φ y}) x := by
    ext x; rw [closed_eq_biInf_grid T h₁ hφ x]; simp [iInf_subtype]
  rw [hrep]
  refine τ₂.iInf_mem fun ⟨n, hn⟩ ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact iSup_fin_mem_isClosed τ₂
    (fun i : Fin (m + 1) ↦ fun x ↦ gridQuantale T (i.1 + 1) (m + 1) * cotopClosure τ₁
      (crispIndicator (Order.TNormQuantale T.toTNorm) 1 {y | gridQuantale T i.1 (m + 1) ≤ φ y}) x)
    fun i ↦ h₂ _ (hsub _)

private theorem mul_sInf_tnormQuantale (T : Order.ContinuousTNorm)
    (p : Order.TNormQuantale T.toTNorm) {S : Set (Order.TNormQuantale T.toTNorm)}
    (hS : S.Nonempty) : p * sInf S = sInf ((fun q ↦ p * q) '' S) := by
  apply Order.TNormQuantale.ext
  rw [Order.TNormQuantale.val_mul, Order.TNormQuantale.val_sInf, Order.TNormQuantale.val_sInf]
  change T.toTNorm p.val (⨅ a ∈ S, a.val) = ⨅ b ∈ (fun q ↦ p * q) '' S, b.val
  have him : (⨅ a ∈ S, a.val) = sInf (Order.TNormQuantale.val '' S) := sInf_image.symm
  rw [him, T.coe_toTNorm, T.mul_sInf p.val (hS.image Order.TNormQuantale.val)]
  exact le_antisymm
    (le_iInf₂ fun _ ⟨q, hq, hqb⟩ ↦ hqb ▸ iInf₂_le q.val (Set.mem_image_of_mem _ hq))
    (le_iInf₂ fun _ ⟨q, hq, hqa⟩ ↦ hqa ▸ iInf₂_le (p * q) (Set.mem_image_of_mem _ hq))

/-- Over a continuous t-norm `T`, `κ(δ)` is strong for every `[0, 1]`-approach space `δ`. -/
theorem approachToCotop_isStrong (T : Order.ContinuousTNorm) {X : Type v}
    (δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X) :
    (approachToCotop δ).IsStrong := by
  let Q := Order.TNormQuantale T.toTNorm
  intro p φ hφ
  rw [mem_approachToCotop_iff, isApproachContinuous_iff] at hφ ⊢
  intro x A
  by_cases hA : A.Nonempty
  · rw [spaceK_apply_of_nonempty Q (hA.image _)]
    have hstep := hφ x A; rw [spaceK_apply_of_nonempty Q (hA.image _)] at hstep
    have hmul_inf : p * sInf (φ '' A) = sInf ((fun a ↦ p * φ a) '' A) := by
      rw [mul_sInf_tnormQuantale T p (hA.image φ), Set.image_image]
    have hres : sInf (φ '' A) ⇨ᵣ φ x ≤ (p * sInf (φ '' A)) ⇨ᵣ (p * φ x) := by
      rw [← mul_le_iff_le_rightMulResiduation, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_iff_le_rightMulResiduation.mpr le_rfl)
    rw [← hmul_inf]; exact hstep.trans hres
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, δ.empty_eq_bot]; exact bot_le

/-- Over a continuous t-norm `T`, `κ(ζ(τ)) = τ` for every strong `[0, 1]`-cotopology `τ`. -/
theorem approachToCotop_cotopToApproach_of_isStrong (T : Order.ContinuousTNorm) {X : Type v}
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} (hτ : τ.IsStrong) :
    approachToCotop (cotopToApproach τ) = τ := by
  let Q := Order.TNormQuantale T.toTNorm
  have hcl6 := (QCotopology.isStrong_iff_cotopClosure_mul τ).mp hτ
  ext φ
  rw [mem_approachToCotop_iff, isApproachContinuous_iff]
  constructor
  · intro hφ
    rw [mem_isClosed_iff_cotopClosure_eq]
    refine le_antisymm (fun x ↦ ?_) (le_cotopClosure τ φ)
    rw [cotopClosure_eq_iSup_levelCut T τ hτ φ x]
    refine iSup_le fun p ↦ ?_
    set A : Set X := {a : X | p ≤ φ a}
    by_cases hA : A.Nonempty
    · have hstep := hφ x A
      rw [cotopToApproach_apply, spaceK_apply_of_nonempty Q (hA.image φ)] at hstep
      have hp_le : p ≤ sInf (φ '' A) := by rw [sInf_image]; exact le_iInf₂ fun a ha ↦ ha
      exact mul_le_iff_le_rightMulResiduation.mpr
        (hstep.trans (rightMulResiduation_anti_left_cotop hp_le))
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, crispIndicator_empty, cotopClosure_const_bot]; simp
  · intro hφ x A
    by_cases hA : A.Nonempty
    · rw [cotopToApproach_apply, spaceK_apply_of_nonempty Q (hA.image φ),
        ← mul_le_iff_le_rightMulResiduation]
      set p := sInf (φ '' A)
      have hcrisp : (fun y ↦ p * crispIndicator Q 1 A y) ≤ φ := fun y ↦ by
        change p * crispIndicator Q 1 A y ≤ φ y
        by_cases hy : y ∈ A
        · rw [crispIndicator_apply_of_mem Q hy, mul_one]
          exact sInf_le (Set.mem_image_of_mem φ hy)
        · rw [crispIndicator_apply_of_notMem Q hy]; simp
      calc
        p * cotopClosure τ (crispIndicator Q 1 A) x =
            cotopClosure τ (fun y ↦ p * crispIndicator Q 1 A y) x :=
          (congrFun (hcl6 p _) x).symm
        _ ≤ cotopClosure τ φ x := cotopClosure_mono τ hcrisp x
        _ = φ x := by rw [mem_isClosed_iff_cotopClosure_eq.mp hφ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, (cotopToApproach τ).empty_eq_bot]; exact bot_le

/-- Bijection between `[0, 1]`-approach structures on `X` and strong `[0, 1]`-cotopologies on `X`
over a continuous t-norm `T`. -/
noncomputable def qApproachEquivStrongCotopology (T : Order.ContinuousTNorm) (X : Type v) :
    QApproachSpace (Order.TNormQuantale T.toTNorm) X ≃
      {τ : QCotopology (Order.TNormQuantale T.toTNorm) X // τ.IsStrong} where
  toFun δ := ⟨approachToCotop δ, approachToCotop_isStrong T δ⟩
  invFun τ := cotopToApproach τ.1
  left_inv δ := cotopToApproach_approachToCotop δ
  right_inv τ := Subtype.ext (approachToCotop_cotopToApproach_of_isStrong T τ.2)

/-- The functor `κ : Q-App ⥤ Strong-Q-CTop` over `Order.TNormQuantale T.toTNorm`. -/
noncomputable def qAppToStrongFunctor (T : Order.ContinuousTNorm) :
    QAppCat.{0, v} (Order.TNormQuantale T.toTNorm) ⥤
      StrongQCTopCat.{0, v} (Order.TNormQuantale T.toTNorm) where
  obj X := StrongQCTopCat.of (approachToCotop X.str) (approachToCotop_isStrong T X.str)
  map f := ⟨f.toFun, f.continuous_toFun.isCotopContinuous_approachToCotop⟩
  map_id X := StrongQCTopCat.hom_ext fun x ↦ QAppCat.id_toFun X x
  map_comp f g := StrongQCTopCat.hom_ext fun x ↦ QAppCat.comp_toFun f g x

/-- The functor `ζ : Strong-Q-CTop ⥤ Q-App` over `Order.TNormQuantale T.toTNorm`. -/
noncomputable def strongToQAppFunctor (T : Order.ContinuousTNorm) :
    StrongQCTopCat.{0, v} (Order.TNormQuantale T.toTNorm) ⥤
      QAppCat.{0, v} (Order.TNormQuantale T.toTNorm) where
  obj Y := QAppCat.of (cotopToApproach Y.str)
  map g := ⟨g.toFun, g.continuous_toFun.isApproachContinuous⟩
  map_id _ := by ext x; simp; rfl
  map_comp _ _ := by ext x; simp; rfl

@[simp] theorem strongToQAppFunctor_obj_qAppToStrongFunctor_obj (T : Order.ContinuousTNorm)
    (X : QAppCat.{0, v} (Order.TNormQuantale T.toTNorm)) :
    (strongToQAppFunctor T).obj ((qAppToStrongFunctor T).obj X) = X := by
  rcases X with ⟨carrier, str⟩
  have hstr : cotopToApproach (approachToCotop str) = str := cotopToApproach_approachToCotop str
  change QAppCat.of (cotopToApproach (approachToCotop str)) = QAppCat.of str
  rw [hstr]

@[simp] theorem qAppToStrongFunctor_obj_strongToQAppFunctor_obj (T : Order.ContinuousTNorm)
    (Y : StrongQCTopCat.{0, v} (Order.TNormQuantale T.toTNorm)) :
    (qAppToStrongFunctor T).obj ((strongToQAppFunctor T).obj Y) = Y := by
  rcases Y with ⟨carrier, str, hstrong⟩
  have hstr : approachToCotop (cotopToApproach str) = str :=
    approachToCotop_cotopToApproach_of_isStrong T hstrong
  change StrongQCTopCat.of (approachToCotop (cotopToApproach str)) _ =
    StrongQCTopCat.of str hstrong
  congr 1

/-- Category equivalence (strict isomorphism on objects) between `[0, 1]`-approach spaces and
strong `[0, 1]`-cotopological spaces over a continuous t-norm `T`. -/
noncomputable def qAppStrongQCTopEquivalence (T : Order.ContinuousTNorm) :
    QAppCat.{0, v} (Order.TNormQuantale T.toTNorm) ≌
      StrongQCTopCat.{0, v} (Order.TNormQuantale T.toTNorm) where
  functor := qAppToStrongFunctor T
  inverse := strongToQAppFunctor T
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨_root_.id, by
          change IsApproachContinuous X.str (cotopToApproach (approachToCotop X.str)) _root_.id
          rw [cotopToApproach_approachToCotop]; exact IsApproachContinuous.id X.str⟩
        inv := ⟨_root_.id, by
          change IsApproachContinuous (cotopToApproach (approachToCotop X.str)) X.str _root_.id
          rw [cotopToApproach_approachToCotop]; exact IsApproachContinuous.id X.str⟩
        hom_inv_id := QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.id_toFun]; rfl
        inv_hom_id := QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.id_toFun]; rfl })
    (fun _ ↦ QAppCat.hom_ext fun x ↦ by rw [QAppCat.comp_toFun, QAppCat.comp_toFun]; rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦
      { hom := ⟨_root_.id, by
          change IsCotopContinuous (approachToCotop (cotopToApproach Y.str)) Y.str _root_.id
          rw [approachToCotop_cotopToApproach_of_isStrong T Y.isStrong]
          exact IsCotopContinuous.id Y.str⟩
        inv := ⟨_root_.id, by
          change IsCotopContinuous Y.str (approachToCotop (cotopToApproach Y.str)) _root_.id
          rw [approachToCotop_cotopToApproach_of_isStrong T Y.isStrong]
          exact IsCotopContinuous.id Y.str⟩
        hom_inv_id := StrongQCTopCat.hom_ext fun x ↦ by
          rw [StrongQCTopCat.comp_toFun, StrongQCTopCat.id_toFun]; rfl
        inv_hom_id := StrongQCTopCat.hom_ext fun x ↦ by
          rw [StrongQCTopCat.comp_toFun, StrongQCTopCat.id_toFun]; rfl })
    (fun _ ↦ StrongQCTopCat.hom_ext fun x ↦ by
      rw [StrongQCTopCat.comp_toFun, StrongQCTopCat.comp_toFun]; rfl)
  functor_unitIso_comp _ := StrongQCTopCat.hom_ext fun x ↦ by
    rw [StrongQCTopCat.comp_toFun, StrongQCTopCat.id_toFun]; rfl

/-! ### Products, powers of `K`, and characterization of injective `[0, 1]`-approach spaces -/

theorem approachToCotop_piApproachSpace {T : Order.ContinuousTNorm} {I : Type w}
    {X : I → Type v} (δ : ∀ i : I, QApproachSpace (Order.TNormQuantale T.toTNorm) (X i)) :
    approachToCotop (piApproachSpace δ) =
      piStrongCotopology (fun i ↦ approachToCotop (δ i)) :=
  approachToCotop_cotopToApproach_of_isStrong T
    (piStrongCotopology_isStrong (fun i ↦ approachToCotop (δ i)))

/-- Universal property of the product `[0, 1]`-approach space `piApproachSpace δ`. -/
theorem isApproachContinuous_piApproachSpace_iff {T : Order.ContinuousTNorm} {W : Type*}
    {I : Type w} {X : I → Type v}
    {δW : QApproachSpace (Order.TNormQuantale T.toTNorm) W}
    (δ : ∀ i : I, QApproachSpace (Order.TNormQuantale T.toTNorm) (X i))
    {g : W → ∀ i, X i} :
    IsApproachContinuous δW (piApproachSpace δ) g ↔
      ∀ i : I, IsApproachContinuous δW (δ i) (fun w ↦ g w i) := by
  rw [piApproachSpace_def, ← isCotopContinuous_approachToCotop_iff,
    isCotopContinuous_piStrongCotopology_iff (approachToCotop_isStrong T δW)]
  simp only [isCotopContinuous_approachToCotop_iff, cotopToApproach_approachToCotop]

/-- Specialization `[0, 1]`-order commutes with arbitrary products of `[0, 1]`-approach spaces. -/
theorem specQOrder_piApproachSpace {T : Order.ContinuousTNorm} {I : Type w} {X : I → Type v}
    (δ : ∀ i : I, QApproachSpace (Order.TNormQuantale T.toTNorm) (X i)) :
    specQOrder (piApproachSpace δ) = piQOrder (fun i ↦ specQOrder (δ i)) := by
  ext x y
  refine le_antisymm
    (by rw [piQOrder_apply]
        exact le_iInf fun i ↦ isQOrderPreserving_iff.mp
          (piApproachSpace_proj_continuous δ i).isQOrderPreserving x y) ?_
  set αP := piQOrder (fun i ↦ specQOrder (δ i))
  have hid : IsApproachContinuous (alexandroffApproach αP) (piApproachSpace δ) _root_.id := by
    rw [isApproachContinuous_piApproachSpace_iff (T := T)]
    intro i; rw [isApproachContinuous_alexandroffApproach_iff, isQOrderPreserving_iff]
    intro a b
    exact (by rw [piQOrder_apply]; exact iInf_le _ i : αP a b ≤ specQOrder (δ i) (a i) (b i))
  have hord := isQOrderPreserving_iff.mp hid.isQOrderPreserving x y
  rw [specQOrder_alexandroffApproach] at hord; exact hord

theorem piApproachSpace_isSeparated {T : Order.ContinuousTNorm} {I : Type w} {X : I → Type v}
    {δ : ∀ i : I, QApproachSpace (Order.TNormQuantale T.toTNorm) (X i)}
    (h : ∀ i : I, (δ i).IsSeparated) : (piApproachSpace δ).IsSeparated := by
  rw [QApproachSpace.isSeparated_def, specQOrder_piApproachSpace (T := T)]
  exact piQOrder_isSeparated fun i ↦ (QApproachSpace.isSeparated_def (δ i)) ▸ h i

/-- The `I`-indexed power `K^I` of the canonical `[0, 1]`-approach space `K`. -/
noncomputable def powerSpaceK (T : Order.ContinuousTNorm) (I : Type v) :
    QApproachSpace (Order.TNormQuantale T.toTNorm) (I → Order.TNormQuantale T.toTNorm) :=
  piApproachSpace (fun _ : I ↦ spaceK (Order.TNormQuantale T.toTNorm))

theorem powerSpaceK_def (T : Order.ContinuousTNorm) (I : Type v) :
    powerSpaceK T I = piApproachSpace (fun _ : I ↦ spaceK (Order.TNormQuantale T.toTNorm)) := by
  rfl

theorem isApproachContinuous_powerSpaceK_iff (T : Order.ContinuousTNorm) (I : Type v)
    {W : Type*} {δW : QApproachSpace (Order.TNormQuantale T.toTNorm) W}
    {g : W → I → Order.TNormQuantale T.toTNorm} :
    IsApproachContinuous δW (powerSpaceK T I) g ↔
      ∀ i : I, IsApproachContinuous δW (spaceK (Order.TNormQuantale T.toTNorm))
        (fun w ↦ g w i) :=
  isApproachContinuous_piApproachSpace_iff (T := T) _

theorem specQOrder_powerSpaceK (T : Order.ContinuousTNorm) (I : Type v) :
    specQOrder (powerSpaceK T I) =
      piQOrder (fun _ : I ↦ alphaR (Order.TNormQuantale T.toTNorm)) := by
  rw [powerSpaceK_def, specQOrder_piApproachSpace (T := T)]; simp only [specQOrder_spaceK]

theorem powerSpaceK_isSeparated (T : Order.ContinuousTNorm) (I : Type v) :
    (powerSpaceK T I).IsSeparated :=
  piApproachSpace_isSeparated (T := T) fun _ ↦ spaceK_isSeparated _

/-- `κ(δ_K)` is the coarsest strong `[0, 1]`-cotopology on `[0, 1]` containing `id`. -/
theorem approachToCotop_spaceK_isClosed_subset_of_id_mem (T : Order.ContinuousTNorm)
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) (Order.TNormQuantale T.toTNorm)}
    (hτ : τ.IsStrong) (hid : _root_.id ∈ τ.isClosed) :
    (approachToCotop (spaceK (Order.TNormQuantale T.toTNorm))).isClosed ⊆ τ.isClosed := by
  refine isClosed_subset_of_crispClosure_mem T (approachToCotop_isStrong T _) hτ fun A ↦ ?_
  rw [cotopClosure_approachToCotop_crispIndicator_one]
  by_cases hA : A.Nonempty
  · have heq : (fun x ↦ spaceK (Order.TNormQuantale T.toTNorm) x A) =
        fun x ↦ sInf A ⇨ᵣ _root_.id x := funext fun x ↦ spaceK_apply_of_nonempty _ hA
    rw [heq]; exact τ.imp_mem (sInf A) hid
  · have heq : (fun x ↦ spaceK (Order.TNormQuantale T.toTNorm) x A) = fun _ ↦ ⊥ :=
      funext fun x ↦ by rw [Set.not_nonempty_iff_eq_empty.mp hA, QApproachSpace.empty_eq_bot]
    rw [heq]; exact τ.const_bot_mem

/-- Closed fuzzy sets of a strong `[0, 1]`-cotopology `τ` coincide with cotopologically continuous
maps into `([0, 1], κ(δ_K))`. -/
theorem mem_isClosed_iff_isCotopContinuous_spaceK (T : Order.ContinuousTNorm) {X : Type v}
    {τ : QCotopology (Order.TNormQuantale T.toTNorm) X} (hτ : τ.IsStrong)
    (φ : X → Order.TNormQuantale T.toTNorm) :
    φ ∈ τ.isClosed ↔
      IsCotopContinuous τ (approachToCotop (spaceK (Order.TNormQuantale T.toTNorm))) φ := by
  have hτ_eq := approachToCotop_cotopToApproach_of_isStrong T hτ
  refine ⟨fun hφ ↦ ?_, fun hcont ↦ hcont _root_.id (IsApproachContinuous.id _)⟩
  rw [← hτ_eq, isCotopContinuous_approachToCotop_iff, cotopToApproach_approachToCotop]
  rw [← hτ_eq, mem_approachToCotop_iff] at hφ; exact hφ

/-- Universe-polymorphic extension of continuous maps into `spaceK` from any subspace of any
`[0, 1]`-approach space `(X, δX)`. -/
theorem spaceK_extension_of_subspace (T : Order.ContinuousTNorm) {X : Type w}
    (δX : QApproachSpace (Order.TNormQuantale T.toTNorm) X) (S : Set X)
    (f : S → Order.TNormQuantale T.toTNorm)
    (hf : IsApproachContinuous (subspaceApproach δX S)
      (spaceK (Order.TNormQuantale T.toTNorm)) f) :
    ∃ fBar : X → Order.TNormQuantale T.toTNorm,
      IsApproachContinuous δX (spaceK (Order.TNormQuantale T.toTNorm)) fBar ∧
        ∀ y : S, fBar y.1 = f y := by
  classical
  let Q := Order.TNormQuantale T.toTNorm
  let zeroExt : X → Q := fun x ↦ if hx : x ∈ S then f ⟨x, hx⟩ else ⊥
  let fBar : X → Q := cotopClosure (approachToCotop δX) zeroExt
  refine ⟨fBar, cotopClosure_mem (approachToCotop δX) zeroExt, fun y ↦ le_antisymm ?_ ?_⟩
  · change cotopClosure (approachToCotop δX) zeroExt y.1 ≤ f y
    rw [cotopClosure_eq_iSup_levelCut T (approachToCotop δX) (approachToCotop_isStrong T δX)
      zeroExt y.1]
    refine iSup_le fun p ↦ ?_
    rw [cotopClosure_approachToCotop_crispIndicator_one]
    by_cases hp : p = ⊥
    · rw [hp]; simp
    · set B : Set S := {b : S | p ≤ f b}
      have hset : {z : X | p ≤ zeroExt z} = Subtype.val '' B := by
        ext z; simp only [Set.mem_image, B, zeroExt]
        refine ⟨fun hz ↦ ?_, fun ⟨⟨b, hbS⟩, hpb, hbz⟩ ↦ by subst hbz; simpa [hbS] using hpb⟩
        change p ≤ (if hx : z ∈ S then f ⟨z, hx⟩ else ⊥) at hz
        split_ifs at hz with hzs
        · exact ⟨⟨z, hzs⟩, hz, rfl⟩
        · exact absurd (eq_bot_iff.mpr hz) hp
      rw [hset]
      by_cases hB : B.Nonempty
      · have hstep := isApproachContinuous_iff.mp hf y B
        rw [subspaceApproach_apply, spaceK_apply_of_nonempty Q (hB.image f),
          ← mul_le_iff_le_rightMulResiduation] at hstep
        have hp_inf : p ≤ sInf (f '' B) := by rw [sInf_image]; exact le_iInf₂ fun b hb ↦ hb
        exact (mul_le_mul' hp_inf le_rfl).trans hstep
      · rw [Set.not_nonempty_iff_eq_empty.mp hB, Set.image_empty]
        change p * δX y.1 ∅ ≤ f y; rw [δX.empty_eq_bot]; simp
  · have hy : f y = zeroExt y.1 := by simp [zeroExt, y.2]
    rw [hy]; exact le_cotopClosure (approachToCotop δX) zeroExt y.1

/-- The canonical `[0, 1]`-approach space `K` is injective. -/
theorem spaceK_isInjective (T : Order.ContinuousTNorm) :
    (spaceK (Order.TNormQuantale T.toTNorm)).IsInjective := by
  rw [QApproachSpace.isInjective_def]; intro _ δX S f hf
  exact spaceK_extension_of_subspace T δX S f hf

/-- Universe-polymorphic extension of continuous maps into `powerSpaceK T I` from any subspace of
any `[0, 1]`-approach space `(X, δX)`. -/
theorem powerSpaceK_extension_of_subspace (T : Order.ContinuousTNorm) (I : Type v) {X : Type w}
    (δX : QApproachSpace (Order.TNormQuantale T.toTNorm) X) (S : Set X)
    (f : S → I → Order.TNormQuantale T.toTNorm)
    (hf : IsApproachContinuous (subspaceApproach δX S) (powerSpaceK T I) f) :
    ∃ fBar : X → I → Order.TNormQuantale T.toTNorm,
      IsApproachContinuous δX (powerSpaceK T I) fBar ∧ ∀ y : S, fBar y.1 = f y := by
  have hcoord : ∀ i : I, ∃ g : X → Order.TNormQuantale T.toTNorm,
      IsApproachContinuous δX (spaceK (Order.TNormQuantale T.toTNorm)) g ∧
        ∀ y : S, g y.1 = f y i := fun i ↦
    spaceK_extension_of_subspace T δX S (fun y ↦ f y i)
      ((isApproachContinuous_powerSpaceK_iff T I).mp hf i)
  choose g hg_cont hg_ext using hcoord
  exact ⟨fun x i ↦ g i x, (isApproachContinuous_powerSpaceK_iff T I).mpr hg_cont,
    fun y ↦ funext fun i ↦ hg_ext i y⟩

/-- Every power `K^I` of `K` is injective in `Q-App`. -/
theorem powerSpaceK_isInjective (T : Order.ContinuousTNorm) (I : Type v) :
    (powerSpaceK T I).IsInjective := by
  rw [QApproachSpace.isInjective_def]; intro _ δX S f hf
  exact powerSpaceK_extension_of_subspace T I δX S f hf

/-- Over a continuous t-norm `T`, a separated `[0, 1]`-approach space is injective if and only if
it is a retract in `Q-App` of some power `K^I` of `K`. -/
theorem isInjective_iff_retract_powerSpaceK (T : Order.ContinuousTNorm) {X : Type v}
    {δ : QApproachSpace (Order.TNormQuantale T.toTNorm) X} (hsep : δ.IsSeparated) :
    δ.IsInjective ↔
      ∃ (I : Type v) (s : X → I → Order.TNormQuantale T.toTNorm)
        (r : (I → Order.TNormQuantale T.toTNorm) → X),
        IsApproachContinuous δ (powerSpaceK T I) s ∧
          IsApproachContinuous (powerSpaceK T I) δ r ∧ ∀ x : X, r (s x) = x := by
  constructor
  · intro hinj
    rw [QApproachSpace.isInjective_def] at hinj
    let Q := Order.TNormQuantale T.toTNorm
    let s : X → Set X → Q := fun x A ↦ δ x A
    have hs_cont : IsApproachContinuous δ (powerSpaceK T (Set X)) s :=
      (isApproachContinuous_powerSpaceK_iff T (Set X)).mpr fun A ↦
        dist_isApproachContinuous_spaceK δ A
    have hs_inj : Function.Injective s := fun x y hxy ↦
      QApproachSpace.isSeparated_iff.mp hsep
        ((show δ x {y} = δ y {y} from congrFun hxy {y}) ▸ δ.singleton_ge_one y)
        ((show δ y {x} = δ x {x} from (congrFun hxy {x}).symm) ▸ δ.singleton_ge_one x)
    let e : X ≃ Set.range s := Equiv.ofInjective s hs_inj
    have he_symm_cont : IsApproachContinuous
        (subspaceApproach (powerSpaceK T (Set X)) (Set.range s)) δ e.symm := by
      rw [isApproachContinuous_iff_forall_spaceK]
      intro A
      have hproj : (fun w : Set.range s ↦ δ (e.symm w) A) =
          (fun p : Set X → Q ↦ p A) ∘ Subtype.val := funext fun w ↦
        congrFun (congrArg Subtype.val (e.apply_symm_apply w) : s (e.symm w) = w.1) A
      rw [hproj]
      exact (piApproachSpace_proj_continuous (fun _ : Set X ↦ spaceK Q) A).comp
        (subspaceApproach_val_isApproachContinuous (powerSpaceK T (Set X)) (Set.range s))
    obtain ⟨r, hr_cont, hr_ext⟩ := hinj (powerSpaceK T (Set X)) (Set.range s) e.symm he_symm_cont
    exact ⟨Set X, s, r, hs_cont, hr_cont, fun x ↦ by simpa [e] using hr_ext (e x)⟩
  · rintro ⟨I, s, r, hs, hr, hrs⟩
    exact (powerSpaceK_isInjective T I).of_retract hs hr hrs

end ContinuousTNormCotopology

end Papers.arxiv_2102_02939
