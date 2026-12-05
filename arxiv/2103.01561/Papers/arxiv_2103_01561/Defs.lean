module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.IdealDetermined

/-!
# Definitions, Coset Predicates, and Characterization Conditions

Core definitions and coset-inclusion API for Dali Zangurashvili, *Ideals in BIT speciale varieties*
(`arXiv:2103.01561`), formalized over `FirstOrder.Language.{u, v}` under standard Lean axioms:

- Equivalence relation `ursiniEquiv` (`a ~_H b ↔ θ(H, …, H, a) = θ(H, …, H, b)`), its setoid
  `ursiniSetoid`, and equivalence classes `ursiniClass`.
- Closure predicates `ClosedUnderTheta`, `ClosedUnderAlpha`, `ClosedUnderAlphaZero`, and
  `IsSubalgebra` (with `L.Substructure` equivalence and closure under `0`, `θ`, `αᵢ`, `αᵢ(-, 0)`).
- Coset-inclusion predicates `AlphaThetaDiagSub`, `opThetaSet`, `AlphaOpThetaSub`,
  `AlphaFunThetaSub`, `AlphaThetaOpSub`, `AlphaAlphaOpSub`, `opSingleThetaSet`,
  `AlphaOpSingleThetaSub`, `AlphaFunSingleThetaSub`, composite characterization conditions
  `Thm25CondII`–`Thm25CondVII` (plus semi-abelian counterparts `Thm25SemiAbelianCondII`–`V`), and
  right-cancellability `IsRightCancellable`.

## Main declarations

- `Papers.«arxiv-2103.01561».ursiniEquiv`, `Papers.«arxiv-2103.01561».ursiniSetoid`,
  `Papers.«arxiv-2103.01561».ursiniClass`.
- `Papers.«arxiv-2103.01561».ClosedUnderTheta`, `Papers.«arxiv-2103.01561».ClosedUnderAlpha`,
  `Papers.«arxiv-2103.01561».ClosedUnderAlphaZero`, `Papers.«arxiv-2103.01561».IsSubalgebra`.
- `Papers.«arxiv-2103.01561».AlphaThetaDiagSub`, `Papers.«arxiv-2103.01561».AlphaOpThetaSub`,
  `Papers.«arxiv-2103.01561».AlphaFunThetaSub`, `Papers.«arxiv-2103.01561».AlphaThetaOpSub`,
  `Papers.«arxiv-2103.01561».AlphaAlphaOpSub`, `Papers.«arxiv-2103.01561».AlphaOpSingleThetaSub`,
  `Papers.«arxiv-2103.01561».AlphaFunSingleThetaSub`,
  `Papers.«arxiv-2103.01561».IsRightCancellable`.
- `Papers.«arxiv-2103.01561».Thm25CondII`–`Papers.«arxiv-2103.01561».Thm25CondVII`,
  `Papers.«arxiv-2103.01561».Thm25SemiAbelianCondII`–`Thm25SemiAbelianCondV`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 2:
  - Equivalence `~_H` and classes `[a]` (lines 146–149): `ursiniEquiv`, `ursiniClass`.
  - Closure conditions and subalgebra replacement (lines 169, 239–275): `ClosedUnderTheta`,
    `ClosedUnderAlpha`, `ClosedUnderAlphaZero`, `IsSubalgebra`.
  - Inclusions `(2.1)`, `(2.8)`, `(2.9)`, `(2.10)`, Theorem 2.5 conditions, and right-cancellable
    algebras (lines 136–138, 233–276, 330–334): `AlphaThetaDiagSub`, `AlphaOpThetaSub`,
    `AlphaOpSingleThetaSub`, `Thm25CondII`–`Thm25CondVII`, `Thm25SemiAbelianCondII`–`V`,
    `IsRightCancellable`.
-/

public section

universe u v w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

/-! ### 1. Equivalence Relation `~_H` and Equivalence Classes `[a]` -/

section UrsiniEquiv
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Equivalence relation `a ~_H b` defined by equality of Ursini cosets `θ(H, …, H, a)` and
`θ(H, …, H, b)`. -/
def ursiniEquiv (ut : L.UrsiniTerms) (H : Set M) (a b : M) : Prop :=
  ut.thetaSet H a = ut.thetaSet H b
theorem ursiniEquiv_def (ut : L.UrsiniTerms) (H : Set M) (a b : M) :
    ursiniEquiv ut H a b = (ut.thetaSet H a = ut.thetaSet H b) := by rfl
@[simp, grind =] theorem ursiniEquiv_iff (ut : L.UrsiniTerms) (H : Set M) (a b : M) :
    ursiniEquiv ut H a b ↔ ut.thetaSet H a = ut.thetaSet H b := by rfl
theorem ursiniEquiv_refl (ut : L.UrsiniTerms) (H : Set M) (a : M) : ursiniEquiv ut H a a := by rfl
theorem ursiniEquiv_symm {ut : L.UrsiniTerms} {H : Set M} {a b : M}
    (h : ursiniEquiv ut H a b) : ursiniEquiv ut H b a := h.symm
theorem ursiniEquiv_comm {ut : L.UrsiniTerms} {H : Set M} {a b : M} :
    ursiniEquiv ut H a b ↔ ursiniEquiv ut H b a := eq_comm
theorem ursiniEquiv_trans {ut : L.UrsiniTerms} {H : Set M} {a b c : M}
    (hab : ursiniEquiv ut H a b) (hbc : ursiniEquiv ut H b c) : ursiniEquiv ut H a c :=
  hab.trans hbc
theorem equivalence_ursiniEquiv (ut : L.UrsiniTerms) (H : Set M) :
    Equivalence (ursiniEquiv ut H) :=
  ⟨ursiniEquiv_refl ut H, ursiniEquiv_symm, ursiniEquiv_trans⟩

/-- Setoid on `M` associated with `ursiniEquiv ut H`. -/
def ursiniSetoid (ut : L.UrsiniTerms) (H : Set M) : Setoid M :=
  ⟨ursiniEquiv ut H, equivalence_ursiniEquiv ut H⟩
theorem ursiniSetoid_def (ut : L.UrsiniTerms) (H : Set M) :
    ursiniSetoid ut H = ⟨ursiniEquiv ut H, equivalence_ursiniEquiv ut H⟩ := by rfl
@[simp] theorem ursiniSetoid_rel (ut : L.UrsiniTerms) (H : Set M) (a b : M) :
    (ursiniSetoid ut H).r a b ↔ ursiniEquiv ut H a b := by rfl

/-- Equivalence class `[a] = {b ∈ M | a ~_H b}` of `a` under `ursiniEquiv ut H`. -/
def ursiniClass (ut : L.UrsiniTerms) (H : Set M) (a : M) : Set M :=
  {b : M | ursiniEquiv ut H a b}
theorem ursiniClass_def (ut : L.UrsiniTerms) (H : Set M) (a : M) :
    ursiniClass ut H a = {b : M | ursiniEquiv ut H a b} := by rfl
@[simp, grind =] theorem mem_ursiniClass_iff {ut : L.UrsiniTerms} {H : Set M} {a b : M} :
    b ∈ ursiniClass ut H a ↔ ursiniEquiv ut H a b := by rfl
theorem self_mem_ursiniClass (ut : L.UrsiniTerms) (H : Set M) (a : M) :
    a ∈ ursiniClass ut H a := ursiniEquiv_refl ut H a
theorem ursiniClass_eq_of_equiv {ut : L.UrsiniTerms} {H : Set M} {a b : M}
    (h : ursiniEquiv ut H a b) : ursiniClass ut H a = ursiniClass ut H b := by
  ext c; simp only [mem_ursiniClass_iff, ursiniEquiv_iff] at h ⊢; rw [h]
theorem ursiniClass_eq_iff {ut : L.UrsiniTerms} {H : Set M} {a b : M} :
    ursiniClass ut H a = ursiniClass ut H b ↔ ursiniEquiv ut H a b :=
  ⟨fun h ↦ mem_ursiniClass_iff.mp (h ▸ self_mem_ursiniClass ut H b), ursiniClass_eq_of_equiv⟩
end UrsiniEquiv

/-! ### 2. Closure Predicates on Subsets `H : Set M` -/

section ClosurePredicates
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Subset `H` is closed under the `(n + 1)`-ary Ursini reconstruction term `θ`. -/
def ClosedUnderTheta (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ (h : Fin ut.arity → M) (y : M), (∀ r, h r ∈ H) → y ∈ H → ut.evalTheta h y ∈ H
theorem closedUnderTheta_def (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderTheta ut H =
      ∀ (h : Fin ut.arity → M) (y : M), (∀ r, h r ∈ H) → y ∈ H → ut.evalTheta h y ∈ H := by rfl
@[grind =] theorem closedUnderTheta_iff (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderTheta ut H ↔
      ∀ (h : Fin ut.arity → M) (y : M), (∀ r, h r ∈ H) → y ∈ H → ut.evalTheta h y ∈ H := by rfl

/-- Subset `H` is closed under all binary Ursini terms `αᵢ(x, y)`. -/
def ClosedUnderAlpha (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ (i : Fin ut.arity) ⦃x y : M⦄, x ∈ H → y ∈ H → ut.evalAlpha i x y ∈ H
theorem closedUnderAlpha_def (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderAlpha ut H =
      ∀ (i : Fin ut.arity) ⦃x y : M⦄, x ∈ H → y ∈ H → ut.evalAlpha i x y ∈ H := by rfl
@[grind =] theorem closedUnderAlpha_iff (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderAlpha ut H ↔
      ∀ (i : Fin ut.arity) ⦃x y : M⦄, x ∈ H → y ∈ H → ut.evalAlpha i x y ∈ H := by rfl

/-- Subset `H` is closed under all unary specializations `αᵢ(x, 0)`. -/
def ClosedUnderAlphaZero (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ (i : Fin ut.arity) ⦃x : M⦄, x ∈ H → ut.evalAlpha i x (ut.evalZero M) ∈ H
theorem closedUnderAlphaZero_def (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderAlphaZero ut H =
      ∀ (i : Fin ut.arity) ⦃x : M⦄, x ∈ H → ut.evalAlpha i x (ut.evalZero M) ∈ H := by rfl
@[grind =] theorem closedUnderAlphaZero_iff (ut : L.UrsiniTerms) (H : Set M) :
    ClosedUnderAlphaZero ut H ↔
      ∀ (i : Fin ut.arity) ⦃x : M⦄, x ∈ H → ut.evalAlpha i x (ut.evalZero M) ∈ H := by rfl

theorem ClosedUnderAlpha.zero_mem {ut : L.UrsiniTerms} {H : Set M}
    (hα : ClosedUnderAlpha ut H) (hM : ut.HoldsIn M) (hne : H.Nonempty) :
    ut.evalZero M ∈ H := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hn : ut.arity = 0
  · have hfn (a b : M) : (fun i : Fin ut.arity ↦ ut.evalAlpha i a b) =
        (fun i : Fin ut.arity ↦ ut.evalAlpha i b b) := funext fun i ↦ (hn ▸ i : Fin 0).elim0
    have hsub (a b : M) : a = b := (hM.theta_alpha a b).symm.trans
      ((congrArg (fun f ↦ ut.evalTheta f b) (hfn a b)).trans (hM.theta_alpha b b))
    rwa [hsub (ut.evalZero M) x₀]
  · let i₀ : Fin ut.arity := ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [← hM.alpha_diag i₀ x₀]; exact hα i₀ hx₀ hx₀

theorem ClosedUnderAlpha.closedUnderAlphaZero {ut : L.UrsiniTerms} {H : Set M}
    (hα : ClosedUnderAlpha ut H) (hz : ut.evalZero M ∈ H) : ClosedUnderAlphaZero ut H :=
  fun i _ hx ↦ hα i hx hz
end ClosurePredicates

section SubalgebraPredicates
variable (L : Language.{u, v}) {M : Type w} [L.Structure M]

/-- Subset `H : Set M` is closed under all function symbols of `L` (including `0`-ary constants). -/
def IsSubalgebra (H : Set M) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : L.Functions k) (x : Fin k → M), (∀ r, x r ∈ H) → Structure.funMap f x ∈ H
theorem isSubalgebra_def (H : Set M) :
    IsSubalgebra L H = ∀ ⦃k : ℕ⦄ (f : L.Functions k) (x : Fin k → M),
      (∀ r, x r ∈ H) → Structure.funMap f x ∈ H := by rfl
@[grind =] theorem isSubalgebra_iff (H : Set M) :
    IsSubalgebra L H ↔ ∀ ⦃k : ℕ⦄ (f : L.Functions k) (x : Fin k → M),
      (∀ r, x r ∈ H) → Structure.funMap f x ∈ H := by rfl

variable {L}

/-- Convert `IsSubalgebra L H` into a bundled `L.Substructure M`. -/
def IsSubalgebra.toSubstructure {H : Set M} (hS : IsSubalgebra L H) : L.Substructure M :=
  ⟨H, fun {_} f x hx ↦ ((isSubalgebra_iff L H).mp hS) f x hx⟩
@[simp, grind =] theorem IsSubalgebra.coe_toSubstructure {H : Set M} (hS : IsSubalgebra L H) :
    (hS.toSubstructure : Set M) = H := by rfl
@[simp, grind =] theorem IsSubalgebra.mem_toSubstructure_iff {H : Set M} (hS : IsSubalgebra L H)
    {x : M} : x ∈ hS.toSubstructure ↔ x ∈ H := by rfl

theorem isSubalgebra_iff_exists_substructure {H : Set M} :
    IsSubalgebra L H ↔ ∃ S : L.Substructure M, (S : Set M) = H := by
  refine ⟨fun hS ↦ ⟨hS.toSubstructure, rfl⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  subst hS; exact (isSubalgebra_iff L (S : Set M)).mpr fun _ f x hx ↦ S.fun_mem f x hx

theorem IsSubalgebra.realize_mem {H : Set M} (hS : IsSubalgebra L H) {α : Type*}
    (t : L.Term α) (xs : α → M) (hxs : ∀ a, xs a ∈ H) : t.realize xs ∈ H :=
  Term.realize_mem (S := hS.toSubstructure) t xs hxs
theorem IsSubalgebra.zero_mem (ut : L.UrsiniTerms) {H : Set M} (hS : IsSubalgebra L H) :
    ut.evalZero M ∈ H :=
  ut.evalZero_def M ▸ mem_substructure_closedEval ut.zero hS.toSubstructure
theorem IsSubalgebra.closedUnderTheta (ut : L.UrsiniTerms) {H : Set M} (hS : IsSubalgebra L H) :
    ClosedUnderTheta ut H :=
  (closedUnderTheta_iff ut H).mpr fun h y hh hy ↦ ut.evalTheta_def h y ▸
    hS.realize_mem ut.theta (Fin.snoc h y)
      (Fin.lastCases (by simpa using hy) (fun i ↦ by simpa using hh i))
theorem IsSubalgebra.closedUnderAlpha (ut : L.UrsiniTerms) {H : Set M} (hS : IsSubalgebra L H) :
    ClosedUnderAlpha ut H :=
  (closedUnderAlpha_iff ut H).mpr fun i x y hx hy ↦ ut.evalAlpha_def i x y ▸
    hS.realize_mem (ut.alpha i) ![x, y] fun j ↦ by fin_cases j <;> assumption
theorem IsSubalgebra.closedUnderAlphaZero (ut : L.UrsiniTerms) {H : Set M}
    (hS : IsSubalgebra L H) : ClosedUnderAlphaZero ut H :=
  (hS.closedUnderAlpha ut).closedUnderAlphaZero (hS.zero_mem ut)
end SubalgebraPredicates

/-! ### 3. Coset-Inclusion Predicates, Characterization Conditions, and Right-Cancellability -/

section InclusionPredicates
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Diagonal coset inclusion `αᵢ(θ(H, …, H, a), θ(H, …, H, a)) ⊆ H` for all `a` and `i`. -/
def AlphaThetaDiagSub (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ (a : M) (i : Fin ut.arity), Set.image2 (ut.evalAlpha i) (ut.thetaSet H a) (ut.thetaSet H a) ⊆ H
theorem alphaThetaDiagSub_def (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaDiagSub ut H = ∀ (a : M) (i : Fin ut.arity),
      Set.image2 (ut.evalAlpha i) (ut.thetaSet H a) (ut.thetaSet H a) ⊆ H := by rfl
@[grind =] theorem alphaThetaDiagSub_iff (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaDiagSub ut H ↔ ∀ (a : M) (i : Fin ut.arity),
      Set.image2 (ut.evalAlpha i) (ut.thetaSet H a) (ut.thetaSet H a) ⊆ H := by rfl

theorem alphaThetaDiagSub_iff_forall (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaDiagSub ut H ↔ ∀ (a : M) (i : Fin ut.arity) (h h' : Fin ut.arity → M),
      (∀ r, h r ∈ H) → (∀ r, h' r ∈ H) →
        ut.evalAlpha i (ut.evalTheta h a) (ut.evalTheta h' a) ∈ H := by
  rw [alphaThetaDiagSub_iff]
  refine ⟨fun hsub a i h h' hh hh' ↦ hsub a i (Set.mem_image2_of_mem
    ((ut.mem_thetaSet_iff).mpr ⟨h, hh, rfl⟩) ((ut.mem_thetaSet_iff).mpr ⟨h', hh', rfl⟩)),
    fun hforall a i z hz ↦ ?_⟩
  rcases Set.mem_image2.mp hz with ⟨u, hu, v, hv, rfl⟩
  rcases (ut.mem_thetaSet_iff).mp hu with ⟨h, hh, rfl⟩
  rcases (ut.mem_thetaSet_iff).mp hv with ⟨h', hh', rfl⟩
  exact hforall a i h h' hh hh'

/-- Image `op(θ(H, …, H, a₁), …, θ(H, …, H, aₖ))` of coordinatewise Ursini cosets under `op`. -/
def opThetaSet {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M)
    (a : Fin k → M) : Set M :=
  {z : M | ∃ b : Fin k → M, (∀ r, b r ∈ ut.thetaSet H (a r)) ∧ op b = z}
theorem opThetaSet_def {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M)
    (a : Fin k → M) : opThetaSet ut op H a =
      {z : M | ∃ b : Fin k → M, (∀ r, b r ∈ ut.thetaSet H (a r)) ∧ op b = z} := by rfl
@[simp, grind =] theorem mem_opThetaSet_iff {k : ℕ} {ut : L.UrsiniTerms}
    {op : (Fin k → M) → M} {H : Set M} {a : Fin k → M} {z : M} :
    z ∈ opThetaSet ut op H a ↔ ∃ b : Fin k → M, (∀ r, b r ∈ ut.thetaSet H (a r)) ∧ op b = z := by
  rfl

/-- Multi-coordinate Ursini-coset inclusion `αᵢ(op(θ(H, a₁), …, θ(H, aₖ)), op(a₁, …, aₖ)) ⊆ H`. -/
def AlphaOpThetaSub {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M) : Prop :=
  ∀ (i : Fin ut.arity) (a : Fin k → M),
    (fun z ↦ ut.evalAlpha i z (op a)) '' opThetaSet ut op H a ⊆ H
theorem alphaOpThetaSub_def {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M) :
    AlphaOpThetaSub ut op H = ∀ (i : Fin ut.arity) (a : Fin k → M),
      (fun z ↦ ut.evalAlpha i z (op a)) '' opThetaSet ut op H a ⊆ H := by rfl
@[grind =] theorem alphaOpThetaSub_iff {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M)
    (H : Set M) : AlphaOpThetaSub ut op H ↔ ∀ (i : Fin ut.arity) (a : Fin k → M),
      (fun z ↦ ut.evalAlpha i z (op a)) '' opThetaSet ut op H a ⊆ H := by rfl

theorem alphaOpThetaSub_iff_forall {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M)
    (H : Set M) : AlphaOpThetaSub ut op H ↔
      ∀ (i : Fin ut.arity) (a : Fin k → M) (h : Fin k → Fin ut.arity → M),
        (∀ r s, h r s ∈ H) →
          ut.evalAlpha i (op fun r ↦ ut.evalTheta (h r) (a r)) (op a) ∈ H := by
  rw [alphaOpThetaSub_iff]
  refine ⟨fun hsub i a h hh ↦ hsub i a (Set.mem_image_of_mem _
    (mem_opThetaSet_iff.mpr ⟨fun r ↦ ut.evalTheta (h r) (a r),
      fun r ↦ (ut.mem_thetaSet_iff).mpr ⟨h r, hh r, rfl⟩, rfl⟩)),
    fun hforall i a w hw ↦ ?_⟩
  rcases hw with ⟨z, hz, rfl⟩
  rcases mem_opThetaSet_iff.mp hz with ⟨b, hb, rfl⟩
  choose h hh heq using fun r ↦ (ut.mem_thetaSet_iff).mp (hb r)
  rw [show b = fun r ↦ ut.evalTheta (h r) (a r) from funext fun r ↦ (heq r).symm]
  exact hforall i a h hh

/-- Multi-coordinate Ursini-coset inclusion for all signature operations `f : L.Functions k`. -/
def AlphaFunThetaSub (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpThetaSub ut (Structure.funMap f) H
theorem alphaFunThetaSub_def (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunThetaSub ut H =
      ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpThetaSub ut (Structure.funMap f) H := by rfl
@[grind =] theorem alphaFunThetaSub_iff (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunThetaSub ut H ↔
      ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpThetaSub ut (Structure.funMap f) H := by rfl
theorem alphaFunThetaSub_iff_forall (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunThetaSub ut H ↔ ∀ ⦃k : ℕ⦄ (f : L.Functions k) (i : Fin ut.arity) (a : Fin k → M)
      (h : Fin k → Fin ut.arity → M), (∀ r s, h r s ∈ H) →
        ut.evalAlpha i (Structure.funMap f fun r ↦ ut.evalTheta (h r) (a r))
          (Structure.funMap f a) ∈ H := by
  simp only [alphaFunThetaSub_iff, alphaOpThetaSub_iff_forall]

/-- Multi-coordinate Ursini-coset inclusion specialized to the operation `θ`. -/
def AlphaThetaOpSub (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  AlphaOpThetaSub ut (fun x : Fin (ut.arity + 1) → M ↦ ut.theta.realize x) H
theorem alphaThetaOpSub_def (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaOpSub ut H =
      AlphaOpThetaSub ut (fun x : Fin (ut.arity + 1) → M ↦ ut.theta.realize x) H := by rfl
@[grind =] theorem alphaThetaOpSub_iff (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaOpSub ut H ↔
      AlphaOpThetaSub ut (fun x : Fin (ut.arity + 1) → M ↦ ut.theta.realize x) H := by rfl
theorem alphaThetaOpSub_iff_forall (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaOpSub ut H ↔ ∀ (i : Fin ut.arity) (a : Fin (ut.arity + 1) → M)
      (h : Fin (ut.arity + 1) → Fin ut.arity → M), (∀ r s, h r s ∈ H) →
        ut.evalAlpha i (ut.theta.realize fun r ↦ ut.evalTheta (h r) (a r))
          (ut.theta.realize a) ∈ H := by
  rw [alphaThetaOpSub_iff, alphaOpThetaSub_iff_forall]

theorem alphaThetaOpSub_iff_evalTheta (ut : L.UrsiniTerms) (H : Set M) :
    AlphaThetaOpSub ut H ↔ ∀ (i : Fin ut.arity) (a : Fin ut.arity → M) (a₀ : M)
      (h : Fin ut.arity → Fin ut.arity → M) (h₀ : Fin ut.arity → M),
      (∀ r s, h r s ∈ H) → (∀ s, h₀ s ∈ H) →
        ut.evalAlpha i (ut.evalTheta (fun r ↦ ut.evalTheta (h r) (a r)) (ut.evalTheta h₀ a₀))
          (ut.evalTheta a a₀) ∈ H := by
  rw [alphaThetaOpSub_iff_forall]
  refine ⟨fun Hθ i a a₀ h h₀ hh hh₀ ↦ ?_, fun Hθ i x h hh ↦ ?_⟩
  · let as : Fin (ut.arity + 1) → M := Fin.snoc (α := fun _ ↦ M) a a₀
    let hs : Fin (ut.arity + 1) → Fin ut.arity → M :=
      Fin.snoc (α := fun _ ↦ Fin ut.arity → M) h h₀
    have hmem := Hθ i as hs
      (fun r ↦ Fin.lastCases (by simpa [hs] using hh₀) (fun j ↦ by simpa [hs] using hh j) r)
    have hsnoc : (fun r : Fin (ut.arity + 1) ↦ ut.evalTheta (hs r) (as r)) =
        Fin.snoc (fun r ↦ ut.evalTheta (h r) (a r)) (ut.evalTheta h₀ a₀) :=
      funext fun r ↦ Fin.lastCases (by simp [as, hs]) (fun _ ↦ by simp [as, hs]) r
    rw [ut.evalTheta_def, ut.evalTheta_def]
    rwa [hsnoc] at hmem
  · have hmem := Hθ i (Fin.init x) (x (Fin.last ut.arity)) (Fin.init h) (h (Fin.last ut.arity))
      (fun r s ↦ hh r.castSucc s) (fun s ↦ hh (Fin.last ut.arity) s)
    rw [ut.evalTheta_def (fun r ↦ ut.evalTheta (Fin.init h r) (Fin.init x r)),
      ut.evalTheta_def (Fin.init x)] at hmem
    have hsnoc : Fin.snoc (fun r : Fin ut.arity ↦ ut.evalTheta (Fin.init h r) (Fin.init x r))
        (ut.evalTheta (h (Fin.last ut.arity)) (x (Fin.last ut.arity))) =
        (fun r ↦ ut.evalTheta (h r) (x r)) :=
      funext fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) r
    rwa [hsnoc, Fin.snoc_init_self] at hmem

/-- Multi-coordinate Ursini-coset inclusion specialized to all binary operations `αⱼ`. -/
def AlphaAlphaOpSub (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ j : Fin ut.arity, AlphaOpThetaSub ut (fun x : Fin 2 → M ↦ (ut.alpha j).realize x) H
theorem alphaAlphaOpSub_def (ut : L.UrsiniTerms) (H : Set M) :
    AlphaAlphaOpSub ut H = ∀ j : Fin ut.arity,
      AlphaOpThetaSub ut (fun x : Fin 2 → M ↦ (ut.alpha j).realize x) H := by rfl
@[grind =] theorem alphaAlphaOpSub_iff (ut : L.UrsiniTerms) (H : Set M) :
    AlphaAlphaOpSub ut H ↔ ∀ j : Fin ut.arity,
      AlphaOpThetaSub ut (fun x : Fin 2 → M ↦ (ut.alpha j).realize x) H := by rfl
theorem alphaAlphaOpSub_iff_forall (ut : L.UrsiniTerms) (H : Set M) :
    AlphaAlphaOpSub ut H ↔ ∀ (j i : Fin ut.arity) (a : Fin 2 → M) (h : Fin 2 → Fin ut.arity → M),
      (∀ r s, h r s ∈ H) →
        ut.evalAlpha i ((ut.alpha j).realize fun r ↦ ut.evalTheta (h r) (a r))
          ((ut.alpha j).realize a) ∈ H := by
  simp only [alphaAlphaOpSub_iff, alphaOpThetaSub_iff_forall]

theorem alphaAlphaOpSub_iff_evalAlpha (ut : L.UrsiniTerms) (H : Set M) :
    AlphaAlphaOpSub ut H ↔ ∀ (j i : Fin ut.arity) (a₀ a₁ : M) (h₀ h₁ : Fin ut.arity → M),
      (∀ s, h₀ s ∈ H) → (∀ s, h₁ s ∈ H) →
        ut.evalAlpha i (ut.evalAlpha j (ut.evalTheta h₀ a₀) (ut.evalTheta h₁ a₁))
          (ut.evalAlpha j a₀ a₁) ∈ H := by
  rw [alphaAlphaOpSub_iff_forall]
  refine ⟨fun Hα j i a₀ a₁ h₀ h₁ hh₀ hh₁ ↦ ?_, fun Hα j i a h hh ↦ ?_⟩
  · let hs : Fin 2 → Fin ut.arity → M := ![h₀, h₁]
    have hmem := Hα j i ![a₀, a₁] hs fun r ↦ by fin_cases r <;> assumption
    have hpair : (fun r : Fin 2 ↦ ut.evalTheta (hs r) (![a₀, a₁] r)) =
        ![ut.evalTheta h₀ a₀, ut.evalTheta h₁ a₁] := funext fun r ↦ by fin_cases r <;> rfl
    rw [ut.evalAlpha_def j, ut.evalAlpha_def j]
    rwa [hpair] at hmem
  · have hmem := Hα j i (a 0) (a 1) (h 0) (h 1) (hh 0) (hh 1)
    rw [ut.evalAlpha_def j, ut.evalAlpha_def j] at hmem
    have ha : ![a 0, a 1] = a := funext fun r ↦ by fin_cases r <;> rfl
    have hpair : ![ut.evalTheta (h 0) (a 0), ut.evalTheta (h 1) (a 1)] =
        (fun r : Fin 2 ↦ ut.evalTheta (h r) (a r)) := funext fun r ↦ by fin_cases r <;> rfl
    rwa [ha, hpair] at hmem

/-- Single-coordinate Ursini-coset image `op(a₁, …, θ(H, …, H, aⱼ), …, aₖ)`. -/
def opSingleThetaSet {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M)
    (a : Fin k → M) (j : Fin k) : Set M :=
  (fun b ↦ op (Function.update a j b)) '' ut.thetaSet H (a j)
theorem opSingleThetaSet_def {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M)
    (a : Fin k → M) (j : Fin k) : opSingleThetaSet ut op H a j =
      (fun b ↦ op (Function.update a j b)) '' ut.thetaSet H (a j) := by rfl
@[simp, grind =] theorem mem_opSingleThetaSet_iff {k : ℕ} {ut : L.UrsiniTerms}
    {op : (Fin k → M) → M} {H : Set M} {a : Fin k → M} {j : Fin k} {z : M} :
    z ∈ opSingleThetaSet ut op H a j ↔
      ∃ b ∈ ut.thetaSet H (a j), op (Function.update a j b) = z := by rfl

/-- Single-coordinate Ursini-coset inclusion
`αᵢ(op(a₁, …, θ(H, …, H, aⱼ), …, aₖ), op(a₁, …, aₖ)) ⊆ H`. -/
def AlphaOpSingleThetaSub {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M) : Prop :=
  ∀ (i : Fin ut.arity) (j : Fin k) (a : Fin k → M),
    (fun z ↦ ut.evalAlpha i z (op a)) '' opSingleThetaSet ut op H a j ⊆ H
theorem alphaOpSingleThetaSub_def {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M) (H : Set M) :
    AlphaOpSingleThetaSub ut op H = ∀ (i : Fin ut.arity) (j : Fin k) (a : Fin k → M),
      (fun z ↦ ut.evalAlpha i z (op a)) '' opSingleThetaSet ut op H a j ⊆ H := by rfl
@[grind =] theorem alphaOpSingleThetaSub_iff {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M)
    (H : Set M) : AlphaOpSingleThetaSub ut op H ↔ ∀ (i : Fin ut.arity) (j : Fin k) (a : Fin k → M),
      (fun z ↦ ut.evalAlpha i z (op a)) '' opSingleThetaSet ut op H a j ⊆ H := by rfl

theorem alphaOpSingleThetaSub_iff_forall {k : ℕ} (ut : L.UrsiniTerms) (op : (Fin k → M) → M)
    (H : Set M) : AlphaOpSingleThetaSub ut op H ↔
      ∀ (i : Fin ut.arity) (j : Fin k) (a : Fin k → M) (h : Fin ut.arity → M),
        (∀ s, h s ∈ H) →
          ut.evalAlpha i (op (Function.update a j (ut.evalTheta h (a j)))) (op a) ∈ H := by
  rw [alphaOpSingleThetaSub_iff]
  refine ⟨fun hsub i j a h hh ↦ hsub i j a (Set.mem_image_of_mem _
    (mem_opSingleThetaSet_iff.mpr ⟨ut.evalTheta h (a j),
      (ut.mem_thetaSet_iff).mpr ⟨h, hh, rfl⟩, rfl⟩)),
    fun hforall i j a w hw ↦ ?_⟩
  rcases hw with ⟨z, hz, rfl⟩
  rcases mem_opSingleThetaSet_iff.mp hz with ⟨b, hb, rfl⟩
  rcases (ut.mem_thetaSet_iff).mp hb with ⟨h, hh, rfl⟩
  exact hforall i j a h hh

/-- Single-coordinate Ursini-coset inclusion for all signature operations `f : L.Functions k`. -/
def AlphaFunSingleThetaSub (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpSingleThetaSub ut (Structure.funMap f) H
theorem alphaFunSingleThetaSub_def (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunSingleThetaSub ut H =
      ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpSingleThetaSub ut (Structure.funMap f) H := by rfl
@[grind =] theorem alphaFunSingleThetaSub_iff (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunSingleThetaSub ut H ↔
      ∀ ⦃k : ℕ⦄ (f : L.Functions k), AlphaOpSingleThetaSub ut (Structure.funMap f) H := by rfl
theorem alphaFunSingleThetaSub_iff_forall (ut : L.UrsiniTerms) (H : Set M) :
    AlphaFunSingleThetaSub ut H ↔
      ∀ ⦃k : ℕ⦄ (f : L.Functions k) (i : Fin ut.arity) (j : Fin k) (a : Fin k → M)
        (h : Fin ut.arity → M), (∀ s, h s ∈ H) →
          ut.evalAlpha i (Structure.funMap f (Function.update a j (ut.evalTheta h (a j))))
            (Structure.funMap f a) ∈ H := by
  simp only [alphaFunSingleThetaSub_iff, alphaOpSingleThetaSub_iff_forall]

/-- Ideal characterization condition via closure under `θ`, `αᵢ`, and multi-coordinate coset
inclusion for `L`-operations and `θ`. -/
def Thm25CondII (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ClosedUnderTheta ut H ∧ ClosedUnderAlpha ut H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H
theorem thm25CondII_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondII ut H = (ClosedUnderTheta ut H ∧ ClosedUnderAlpha ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H) := by rfl
@[grind =] theorem thm25CondII_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondII ut H ↔ ClosedUnderTheta ut H ∧ ClosedUnderAlpha ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H := by rfl

/-- Ideal characterization condition via `0 ∈ H`, closure under `θ` and `αᵢ(-, 0)`, and
multi-coordinate coset inclusion for `L`-operations, `θ`, and `αⱼ`. -/
def Thm25CondIII (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
    AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H ∧ AlphaAlphaOpSub ut H
theorem thm25CondIII_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondIII ut H = (ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H ∧ AlphaAlphaOpSub ut H) := by rfl
@[grind =] theorem thm25CondIII_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondIII ut H ↔ ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H ∧ AlphaAlphaOpSub ut H := by rfl

/-- Ideal characterization condition via closure under `θ` and `αᵢ(-, 0)`, multi-coordinate coset
inclusion for `L`-operations, and diagonal coset inclusion. -/
def Thm25CondIV (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
    AlphaFunThetaSub ut H ∧ AlphaThetaDiagSub ut H
theorem thm25CondIV_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondIV ut H = (ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaDiagSub ut H) := by rfl
@[grind =] theorem thm25CondIV_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondIV ut H ↔ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaFunThetaSub ut H ∧ AlphaThetaDiagSub ut H := by rfl

/-- Ideal characterization condition via closure under `θ` and `αᵢ(-, 0)`, diagonal coset
inclusion, and single-coordinate coset inclusion for `L`-operations. -/
def Thm25CondV (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
    AlphaThetaDiagSub ut H ∧ AlphaFunSingleThetaSub ut H
theorem thm25CondV_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondV ut H = (ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaThetaDiagSub ut H ∧ AlphaFunSingleThetaSub ut H) := by rfl
@[grind =] theorem thm25CondV_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondV ut H ↔ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      AlphaThetaDiagSub ut H ∧ AlphaFunSingleThetaSub ut H := by rfl

/-- Ideal characterization condition via `0 ∈ H`, closure under `θ` and `αᵢ(-, 0)`, equality
`[a] = θ(H, …, H, a)`, and single-coordinate coset inclusion for `L`-operations. -/
def Thm25CondVI (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
    (∀ a : M, ursiniClass ut H a = ut.thetaSet H a) ∧ AlphaFunSingleThetaSub ut H
theorem thm25CondVI_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondVI ut H = (ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      (∀ a : M, ursiniClass ut H a = ut.thetaSet H a) ∧ AlphaFunSingleThetaSub ut H) := by rfl
@[grind =] theorem thm25CondVI_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondVI ut H ↔ ut.evalZero M ∈ H ∧ ClosedUnderTheta ut H ∧ ClosedUnderAlphaZero ut H ∧
      (∀ a : M, ursiniClass ut H a = ut.thetaSet H a) ∧ AlphaFunSingleThetaSub ut H := by rfl

/-- Ideal characterization condition stating that `ursiniEquiv ut H` is an `L`-congruence on `M`
with `0`-kernel `H`. -/
def Thm25CondVII (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  ∃ θ : L.Congruence M, (∀ a b : M, θ a b ↔ ursiniEquiv ut H a b) ∧ θ.kerClass ut.zero = H
theorem thm25CondVII_def (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondVII ut H = (∃ θ : L.Congruence M,
      (∀ a b : M, θ a b ↔ ursiniEquiv ut H a b) ∧ θ.kerClass ut.zero = H) := by rfl
@[grind =] theorem thm25CondVII_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25CondVII ut H ↔ ∃ θ : L.Congruence M,
      (∀ a b : M, θ a b ↔ ursiniEquiv ut H a b) ∧ θ.kerClass ut.zero = H := by rfl

/-- Semi-abelian variant of `Thm25CondII` with `IsSubalgebra L H`. -/
def Thm25SemiAbelianCondII (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H
@[grind =] theorem thm25SemiAbelianCondII_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25SemiAbelianCondII ut H ↔
      IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H := by rfl

/-- Semi-abelian variant of `Thm25CondIII` with `IsSubalgebra L H`. -/
def Thm25SemiAbelianCondIII (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H ∧ AlphaAlphaOpSub ut H
@[grind =] theorem thm25SemiAbelianCondIII_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25SemiAbelianCondIII ut H ↔
      IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaOpSub ut H ∧ AlphaAlphaOpSub ut H := by
  rfl

/-- Semi-abelian variant of `Thm25CondIV` with `IsSubalgebra L H`. -/
def Thm25SemiAbelianCondIV (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaDiagSub ut H
@[grind =] theorem thm25SemiAbelianCondIV_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25SemiAbelianCondIV ut H ↔
      IsSubalgebra L H ∧ AlphaFunThetaSub ut H ∧ AlphaThetaDiagSub ut H := by rfl

/-- Semi-abelian variant of `Thm25CondV` with `IsSubalgebra L H`. -/
def Thm25SemiAbelianCondV (ut : L.UrsiniTerms) (H : Set M) : Prop :=
  IsSubalgebra L H ∧ AlphaThetaDiagSub ut H ∧ AlphaFunSingleThetaSub ut H
@[grind =] theorem thm25SemiAbelianCondV_iff (ut : L.UrsiniTerms) (H : Set M) :
    Thm25SemiAbelianCondV ut H ↔
      IsSubalgebra L H ∧ AlphaThetaDiagSub ut H ∧ AlphaFunSingleThetaSub ut H := by rfl

/-- Right-cancellability of an `L`-structure `A` with respect to `ut : L.UrsiniTerms`:
`αᵢ(θ(a, b), θ(a', b)) = αᵢ(θ(a, b'), θ(a', b'))` for all `a, a', b, b', i`. -/
def IsRightCancellable (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] : Prop :=
  ∀ (a a' : Fin ut.arity → A) (b b' : A) (i : Fin ut.arity),
    ut.evalAlpha i (ut.evalTheta a b) (ut.evalTheta a' b) =
      ut.evalAlpha i (ut.evalTheta a b') (ut.evalTheta a' b')
theorem isRightCancellable_def (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] :
    IsRightCancellable ut A = ∀ (a a' : Fin ut.arity → A) (b b' : A) (i : Fin ut.arity),
      ut.evalAlpha i (ut.evalTheta a b) (ut.evalTheta a' b) =
        ut.evalAlpha i (ut.evalTheta a b') (ut.evalTheta a' b') := by rfl
@[grind =] theorem isRightCancellable_iff (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] :
    IsRightCancellable ut A ↔ ∀ (a a' : Fin ut.arity → A) (b b' : A) (i : Fin ut.arity),
      ut.evalAlpha i (ut.evalTheta a b) (ut.evalTheta a' b) =
        ut.evalAlpha i (ut.evalTheta a b') (ut.evalTheta a' b') := by rfl
end InclusionPredicates

end Papers.arxiv_2103_01561
