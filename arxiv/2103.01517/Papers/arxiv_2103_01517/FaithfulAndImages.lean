module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Papers.arxiv_2103_01517.Defs
public import Papers.arxiv_2103_01517.ExplicitIrreps
public import Papers.arxiv_2103_01517.Irreps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Faithful Representations and Image Classification for `DihedralGroup m`

This module formalizes Section 3 and Theorem 1.4 of `arXiv:2103.01517v1`: kernel characterization
of all explicit irreducible representations of `DihedralGroup m`, exact counts of faithful and
non-faithful irreducible representations, image isomorphism theorems for irreducible and arbitrary
finite-dimensional complex representations, and the exact count of non-isomorphic images of
irreducible representations. All results are proved under standard Lean axioms.

## Main declarations

- `rangeMulEquivOfEquiv`, `orderOf_eq_of_equiv`, `ker_eq_of_equiv`: transport of image subgroups,
  element orders, and kernels along a representation equivalence `ρ.Equiv σ`.
- `irrepRep_degOne_not_injective`, `mem_ker_irrepRep_degTwo_iff`, `ker_irrepRep_degTwo_eq_bot_iff`,
  `isFaithful_irrepRep_degTwo_iff`: kernel description and faithfulness criterion.
- `card_faithful_irrep`, `card_nonfaithful_irrep`: exact counts `φ(m) / 2` and
  `2|Z(D_m)| + ⌊(m - 1) / 2⌋ - φ(m) / 2`.
- `range_irrepRep_degOne_nontrivial`, `range_degOne_nontrivial`, `range_irrepRep_degTwo`,
  `range_irred_degTwo`, `range_irred_nontrivial`: image theorems for irreducible representations.
- `irrepImageSetoid`, `IrrepImageClass`, `card_irrepImageClass`,
  `card_irrepImageClass_primeFactors`: exact count `2 + d(m) - |Z(D_m)|` of non-isomorphic
  irreducible image groups.
- `activeDegTwoLcm`, `rotOrderLcm`, `orderOf_rep_r_one`, `image_rep_odd`,
  `image_rep_classification`, `image_rep_of_degTwo_active`,
  `image_rep_pure_degOne_two_nontrivial`: image classification for arbitrary finite-dimensional
  representations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`):
- Section 1 & Section 6: Theorem 1.4 (``, `main.tex:174-181, 640-641`).
- Section 3: Theorem 3.1 (``, `main.tex:380-386`), Theorem 3.2 (``,
  `main.tex:387-393`), Corollary 3.1 (``, `main.tex:394-400`), Theorem 3.3
  (``, `main.tex:401-407`), Theorem 3.4 (``, `main.tex:408-414`),
  Corollary 3.2 (`main.tex:416-421`), Corollary 3.3 (`main.tex:422-427`), and Corollary 3.4
  (``, `main.tex:434-441`).

## Formalization Notes

Two verified discrepancies in `main.tex` (`arXiv:2103.01517v1`):
1. **Theorem 3.1, Corollary 3.1, Theorem 1.4(1)** (`main.tex:381, 395, 176`): conflating
   `1 ≤ t ≤ ⌊(m - 1) / 2⌋` with `gcd(m, t) > 1` with divisors of `m` in `(1, m / 2)` fails at
   `m = 10` (`t = 4` has `gcd(10, 4) = 2 > 1` yet `4 ∤ 10`; true faithful count `φ(10) / 2 = 2`
   vs. paper's `3`). Proved in repaired form in `card_faithful_irrep` and `card_nonfaithful_irrep`.
2. **Corollary 3.4 and Theorem 1.4(2)** (`main.tex:435, 178`): verbatim true for odd `m ≥ 3`
   (`image_rep_odd`), but for even `m ≥ 4` omits (a) `DihedralGroup 2 ≅ Z₂ × Z₂` from `≥ 2`
   distinct nontrivial degree-1 irreps (e.g. `ρ₂ ⊕ ρ₃` at `m = 4`), and (b) the factor of `2`
   contributed to `ord(ρ(r 1))` by `ρ₃` or `ρ₄` (e.g. `ρ₄ ⊕ ρ₆` at `m = 6` has image `D₆`, not
   `D₃`). Replacing `activeDegTwoLcm` by `rotOrderLcm` repairs the statement for all `m`.
-/

public section

namespace Papers.arxiv_2103_01517

open Matrix

section EquivAndDihedralHelpers

private theorem conjRingEquiv_apply_rep {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) (g : G) :
    e.toLinearEquiv.conjRingEquiv (ρ g) = σ g := by
  ext w; change e (ρ g (e.symm w)) = σ g w
  simpa using LinearMap.congr_fun (e.isIntertwining' g) (e.symm w)

/-- Conjugation by a representation equivalence `e : ρ.Equiv σ` induces a group isomorphism
`ρ.asGroupHom.range ≃* σ.asGroupHom.range` between the image subgroups in `GL(V)` and `GL(W)`. -/
noncomputable def rangeMulEquivOfEquiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) :
    ρ.asGroupHom.range ≃* σ.asGroupHom.range := by
  let φ := Units.mapEquiv e.toLinearEquiv.conjRingEquiv.toMulEquiv
  have hφ : ∀ g : G, φ (ρ.asGroupHom g) = σ.asGroupHom g :=
    fun g ↦ Units.ext (conjRingEquiv_apply_rep e g)
  exact
    { toFun := fun x ↦ ⟨φ x.1, by rcases x.2 with ⟨g, hg⟩; exact ⟨g, by rw [← hg, hφ g]⟩⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        rcases y.2 with ⟨g, hg⟩; exact ⟨g, by rw [← hg, ← hφ g, MulEquiv.symm_apply_apply]⟩⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1) }

/-- Equivalent representations have the same element order on every group element `g`. -/
theorem orderOf_eq_of_equiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) (g : G) :
    orderOf (ρ g) = orderOf (σ g) := by
  let ψ := e.toLinearEquiv.conjRingEquiv.toMulEquiv
  rw [← conjRingEquiv_apply_rep e g]
  exact (orderOf_injective ψ.toMonoidHom ψ.injective (ρ g)).symm

/-- Equivalent representations have identical kernels. -/
theorem ker_eq_of_equiv {F G V W : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) :
    ρ.ker = σ.ker := by
  ext g; simp only [MonoidHom.mem_ker]
  let ψ := e.toLinearEquiv.conjRingEquiv
  rw [← conjRingEquiv_apply_rep e g, ← map_one ψ]; exact ψ.injective.eq_iff.symm

private theorem orderOf_asGroupHom {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (g : G) :
    orderOf (ρ.asGroupHom g) = orderOf (ρ g) := by
  have h := orderOf_injective (Units.coeHom (V →ₗ[F] V)) Units.val_injective (ρ.asGroupHom g)
  simpa [Representation.asGroupHom_apply] using h.symm

private theorem asGroupHom_eq_one_iff {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (g : G) :
    ρ.asGroupHom g = 1 ↔ ρ g = 1 := by
  rw [← Units.val_eq_one, Representation.asGroupHom_apply]

private theorem closure_pair_one_left {G : Type*} [Group G] (x : G) :
    Subgroup.closure ({1, x} : Set G) = Subgroup.closure {x} :=
  le_antisymm ((Subgroup.closure_le _).mpr (by
    rintro y (rfl | rfl); exacts [Subgroup.one_mem _, Subgroup.subset_closure rfl]))
    (Subgroup.closure_mono (by simp))

private theorem closure_sr_zero_sr_one {m : ℕ} (hm : 1 ≤ m) :
    Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) = ⊤ := by
  have : NeZero m := ⟨by omega⟩
  rw [eq_top_iff]; intro g _
  have h0 : DihedralGroup.sr (0 : ZMod m) ∈ Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) :=
    Subgroup.subset_closure (by simp)
  have h1 : DihedralGroup.sr (1 : ZMod m) ∈ Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) :=
    Subgroup.subset_closure (by simp)
  have hr1 : DihedralGroup.r (1 : ZMod m) ∈ Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) := by
    simpa [DihedralGroup.sr_mul_sr] using Subgroup.mul_mem _ h0 h1
  have hr : ∀ s : ZMod m, DihedralGroup.r s ∈ Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m)) := fun s ↦ by
    have hp := Subgroup.pow_mem _ hr1 s.val
    rwa [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at hp
  rcases g with s | s
  · exact hr s
  · simpa [DihedralGroup.sr_mul_r] using Subgroup.mul_mem _ h0 (hr s)

private noncomputable def mulEquivZModOneOfSubsingleton {G : Type*} [Group G] [Subsingleton G] :
    G ≃* Multiplicative (ZMod 1) where
  toFun _ := 1
  invFun _ := 1
  left_inv x := Subsingleton.elim _ x
  right_inv x := Subsingleton.elim _ x
  map_mul' _ _ := by simp

private noncomputable def mulEquivZModTwoOfInvolutionGen {G : Type*} [Group G] {u : G}
    (hu : u * u = 1) (hu1 : u ≠ 1) (hgen : Subgroup.closure ({u} : Set G) = ⊤) :
    G ≃* Multiplicative (ZMod 2) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  let f : Multiplicative (ZMod 2) →* G :=
    { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else u
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases h2 (Multiplicative.toAdd x) with hx | hx <;>
          rcases h2 (Multiplicative.toAdd y) with hy | hy <;>
          simp [toAdd_mul, hx, hy, hu, h11] }
  have hfinj : Function.Injective f := fun x y hxy ↦ Multiplicative.toAdd.injective (by
    change (if Multiplicative.toAdd x = 0 then (1 : G) else u) =
      (if Multiplicative.toAdd y = 0 then 1 else u) at hxy
    rcases h2 (Multiplicative.toAdd x) with hx | hx <;>
      rcases h2 (Multiplicative.toAdd y) with hy | hy
    · exact hx.trans hy.symm
    · exact (hu1 (by simpa [hx, hy] using hxy.symm)).elim
    · exact (hu1 (by simpa [hx, hy] using hxy)).elim
    · exact hx.trans hy.symm)
  have hfsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx; rw [Set.mem_singleton_iff.mp hx]
    exact ⟨Multiplicative.ofAdd (1 : ZMod 2), by simp [f]⟩
  exact (MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩).symm

private theorem closure_rangeRestrict_sr {m : ℕ} (hm : 1 ≤ m) {G : Type*} [Group G]
    (φ : DihedralGroup m →* G) :
    Subgroup.closure
      ({φ.rangeRestrict (.sr 0), φ.rangeRestrict (.sr 1)} : Set φ.range) = ⊤ := by
  have hmap : Subgroup.map φ.rangeRestrict (Subgroup.closure
      ({DihedralGroup.sr 0, DihedralGroup.sr 1} : Set (DihedralGroup m))) = ⊤ := by
    rw [closure_sr_zero_sr_one hm, Subgroup.map_top, MonoidHom.range_eq_top]
    exact φ.rangeRestrict_surjective
  rwa [MonoidHom.map_closure, Set.image_pair] at hmap

private theorem rangeRestrict_sr_mul_self {m : ℕ} {G : Type*} [Group G]
    (φ : DihedralGroup m →* G) (a : ZMod m) :
    φ.rangeRestrict (.sr a) * φ.rangeRestrict (.sr a) = 1 :=
  Subtype.ext (by
    change φ (.sr a) * φ (.sr a) = 1
    rw [← map_mul, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero, map_one])

private noncomputable def rangeMulEquivDihedralOfSrNeOne {m : ℕ} (hm : 1 ≤ m) {G : Type*}
    [Group G] (φ : DihedralGroup m →* G) (h0 : φ (.sr 0) ≠ 1) (h1 : φ (.sr 1) ≠ 1) :
    φ.range ≃* DihedralGroup (orderOf (φ (.r 1))) := by
  set s : φ.range := φ.rangeRestrict (.sr 0)
  set t : φ.range := φ.rangeRestrict (.sr 1)
  have hst : s * t = φ.rangeRestrict (.r 1) := Subtype.ext (by
    change φ (.sr 0) * φ (.sr 1) = φ (.r 1); rw [← map_mul, DihedralGroup.sr_mul_sr, sub_zero])
  have hord : orderOf (s * t) = orderOf (φ (.r 1)) := by
    rw [hst]
    exact (orderOf_injective φ.range.subtype Subtype.val_injective (φ.rangeRestrict (.r 1))).symm
  exact (TauCeti.dihedralGroupMulEquiv (rangeRestrict_sr_mul_self φ 0)
    (rangeRestrict_sr_mul_self φ 1) (fun h ↦ h0 (congrArg Subtype.val h))
    (fun h ↦ h1 (congrArg Subtype.val h)) hord (closure_rangeRestrict_sr hm φ)).symm

private theorem range_dihedral_trichotomy {m : ℕ} (hm : 1 ≤ m) {G : Type*} [Group G]
    (φ : DihedralGroup m →* G) :
    Nonempty (φ.range ≃* Multiplicative (ZMod 1)) ∨
      Nonempty (φ.range ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (φ.range ≃* DihedralGroup (orderOf (φ (.r 1)))) := by
  set s : φ.range := φ.rangeRestrict (.sr 0)
  set t : φ.range := φ.rangeRestrict (.sr 1)
  have hs := rangeRestrict_sr_mul_self φ 0
  have ht := rangeRestrict_sr_mul_self φ 1
  have hgen : Subgroup.closure ({s, t} : Set φ.range) = ⊤ := closure_rangeRestrict_sr hm φ
  by_cases h0 : φ (.sr 0) = 1
  · have hs_eq : s = 1 := Subtype.ext h0
    by_cases h1 : φ (.sr 1) = 1
    · have ht_eq : t = 1 := Subtype.ext h1
      have htop_bot : (⊤ : Subgroup φ.range) = ⊥ := by
        rw [← hgen, hs_eq, ht_eq, Set.pair_eq_singleton, Subgroup.closure_singleton_one]
      have : Subsingleton φ.range := ⟨fun a b ↦
        (Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top a)).trans
          (Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top b)).symm⟩
      exact Or.inl ⟨mulEquivZModOneOfSubsingleton⟩
    · rw [hs_eq, closure_pair_one_left] at hgen
      exact Or.inr (Or.inl ⟨mulEquivZModTwoOfInvolutionGen ht
        (fun h ↦ h1 (congrArg Subtype.val h)) hgen⟩)
  · have hs1 : s ≠ 1 := fun h ↦ h0 (congrArg Subtype.val h)
    by_cases h1 : φ (.sr 1) = 1
    · have ht_eq : t = 1 := Subtype.ext h1
      rw [ht_eq, Set.pair_comm, closure_pair_one_left] at hgen
      exact Or.inr (Or.inl ⟨mulEquivZModTwoOfInvolutionGen hs hs1 hgen⟩)
    · by_cases hr : φ (.r 1) = 1
      · have hst : s * t = 1 := Subtype.ext (by
          change φ (.sr 0) * φ (.sr 1) = 1
          rw [← map_mul, DihedralGroup.sr_mul_sr, sub_zero, hr])
        have ht_eq : t = s := by
          calc t = (s * s) * t := by rw [hs, one_mul]
            _ = s * (s * t) := mul_assoc s s t
            _ = s := by rw [hst, mul_one]
        rw [ht_eq, Set.pair_eq_singleton] at hgen
        exact Or.inr (Or.inl ⟨mulEquivZModTwoOfInvolutionGen hs hs1 hgen⟩)
      · exact Or.inr (Or.inr ⟨rangeMulEquivDihedralOfSrNeOne hm φ h0 h1⟩)

private theorem irrepRep_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (i : IrrepIdx m)
    (g : DihedralGroup m) :
    irrepRep m hm i g = 1 ↔ irrepMat i g = 1 := by
  have h1 : (1 : Module.End ℂ (Fin (irrepDeg i) → ℂ)) = Matrix.toLin' 1 := Matrix.toLin'_one.symm
  rw [irrepRep_def, h1]; exact Matrix.toLin'.injective.eq_iff

private theorem degTwo_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2))
    (g : DihedralGroup m) :
    irrepRep m hm (.degTwo t) g = 1 ↔ degTwoMat t g = 1 := by
  rw [irrepRep_eq_one_iff]; exact Eq.congr_left (irrepMat_degTwo t g)

private theorem degOne_eq_one_iff {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (if Even m then 4 else 2)) (g : DihedralGroup m) :
    irrepRep m hm (.degOne j) g = 1 ↔ degOneSign j g = 1 := by
  rw [irrepRep_eq_one_iff, irrepMat_degOne]
  change (Matrix.of fun _ _ : Fin 1 ↦ degOneSign j g) = 1 ↔ degOneSign j g = 1
  exact ⟨fun h ↦ by simpa using congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1),
    fun h ↦ by ext a b; fin_cases a; fin_cases b; simp [h]⟩

private theorem modelRep_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (k : IrrepIdx m → ℕ)
    (g : DihedralGroup m) :
    modelRep m hm k g = 1 ↔ ∀ i : IrrepIdx m, 0 < k i → irrepRep m hm i g = 1 := by
  have hmat_iff : modelRep m hm k g = 1 ↔
      repMatrix (modelRep m hm k) (modelBasis m k) g = 1 := by
    rw [repMatrix_def]
    have h1 : (1 : Matrix (BlockIdx m k) (BlockIdx m k) ℂ) =
        LinearMap.toMatrix (modelBasis m k) (modelBasis m k) 1 := (LinearMap.toMatrix_one _).symm
    rw [h1]; exact (LinearMap.toMatrix (modelBasis m k) (modelBasis m k)).injective.eq_iff.symm
  rw [hmat_iff]
  constructor
  · intro h i hi; rw [irrepRep_eq_one_iff]; ext u v
    have he := congrFun (congrFun h ⟨i, ⟨0, hi⟩, u⟩) ⟨i, ⟨0, hi⟩, v⟩
    rw [repMatrix_modelRep_apply] at he
    simpa [Matrix.one_apply] using he
  · intro h; ext ⟨i, a, u⟩ ⟨j, b, v⟩; rw [repMatrix_modelRep_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b
      · subst hab
        have hmat_i := (irrepRep_eq_one_iff hm i g).mp
          (h i (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ a)))
        simp [hmat_i, Matrix.one_apply]
      · simp [hab]
    · simp [hij]

end EquivAndDihedralHelpers

section KernelAndFaithfulness

private theorem dvd_mul_iff_div_gcd_dvd {m a b : ℕ} (hm : 0 < m) :
    m ∣ a * b ↔ m / Nat.gcd m a ∣ b := by
  set d := Nat.gcd m a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hm
  have hcop : Nat.Coprime (m / d) (a / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)).symm
  have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m a)).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hm_eq, ha_eq, mul_assoc] at h
    exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hd_pos.ne').mp h)
  · rw [hm_eq, ha_eq, mul_assoc]
    exact mul_dvd_mul_left d (dvd_mul_of_dvd_right h (a / d))

/-- For `m ≥ 3`, no degree-1 irreducible representation of `DihedralGroup m` is faithful:
every degree-1 irreducible representation maps `r 2 ≠ 1` to `1`. -/
theorem irrepRep_degOne_not_injective {m : ℕ} {hm : 1 ≤ m} (hm3 : 3 ≤ m)
    (j : Fin (if Even m then 4 else 2)) :
    ¬ Function.Injective (irrepRep m hm (.degOne j)) := by
  intro hinj
  have hval2 : ((2 : ZMod m)).val = 2 := ZMod.val_natCast_of_lt (a := 2) (n := m) (by omega)
  have hr2_ne : (DihedralGroup.r (2 : ZMod m)) ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val (DihedralGroup.r.inj h); rw [hval2, ZMod.val_zero] at hv; omega
  have h1 : irrepRep m hm (.degOne j) (.r 2) = 1 := by
    rw [degOne_eq_one_iff, degOneSign_r, hval2]; split_ifs <;> norm_num
  exact hr2_ne (hinj (h1.trans (map_one _).symm))

private theorem degTwoMat_sr_ne_one {m : ℕ} (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    degTwoMat t (.sr s) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [degTwoMat_sr, Matrix.mul_apply, Fin.sum_univ_two, rotMat_apply_zero_zero,
    rotMat_apply_zero_one, rotMat_apply_one_zero, rotMat_apply_one_one, reflMat_apply_zero_zero,
    reflMat_apply_zero_one, reflMat_apply_one_zero, reflMat_apply_one_one, Matrix.one_apply_eq,
    mul_one, mul_zero, add_zero, zero_add, mul_neg] at h00 h11
  have : (1 : ℂ) = -1 := by linear_combination -h00 - h11
  norm_num at this

private theorem degTwoMat_r_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) (s : ZMod m) :
    degTwoMat t (.r s) = 1 ↔ m ∣ (t.val + 1) * s.val := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [degTwoMat_r, rotMat_apply_zero_zero, Matrix.one_apply_eq] at h00
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp
      (Complex.ofReal_injective (by rw [h00, Complex.ofReal_one]))
    rw [degTwoAngle_def] at hk
    have hmulR : (((t.val + 1) * s.val : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := by
      have h1 : (k : ℝ) * (2 * Real.pi) =
          (((t.val + 1) * s.val : ℕ) : ℝ) / (m : ℝ) * (2 * Real.pi) := by
        rw [hk]; push_cast; ring
      rw [mul_right_cancel₀ h2pi h1, div_mul_cancel₀ _ hmR]
    have hmulZ : (((t.val + 1) * s.val : ℕ) : ℤ) = k * (m : ℤ) := by exact_mod_cast hmulR
    have hk_nonneg : 0 ≤ k := by
      by_contra hneg
      have : k * (m : ℤ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (by exact_mod_cast hm)
      omega
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
    exact ⟨q, by have hnat : (t.val + 1) * s.val = q * m := by exact_mod_cast hmulZ
                 rw [hnat, mul_comm]⟩
  · rintro ⟨q, hq⟩; rw [degTwoMat_r]
    have hqR : ((t.val + 1 : ℕ) : ℝ) * (s.val : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hangle : (s.val : ℝ) * degTwoAngle m t = 0 + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [degTwoAngle_def, zero_add]
      calc (s.val : ℝ) * (2 * Real.pi * ((t.val + 1 : ℕ) : ℝ) / (m : ℝ))
          = ((t.val + 1 : ℕ) : ℝ) * (s.val : ℝ) / (m : ℝ) * (2 * Real.pi) := by ring
        _ = (m : ℝ) * (q : ℝ) / (m : ℝ) * (2 * Real.pi) := by rw [hqR]
        _ = ((q : ℤ) : ℝ) * (2 * Real.pi) := by rw [mul_div_cancel_left₀ _ hmR]; push_cast; rfl
    rw [hangle, rotMat_periodic_two_pi, rotMat_zero]

/-- Explicit kernel characterization for every degree-2 irreducible representation of
`DihedralGroup m`: `g ∈ ker (irrepRep m hm (.degTwo t))` iff `g = r s` with
`m ∣ (t.val + 1) * s.val`. -/
theorem mem_ker_irrepRep_degTwo_iff {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2))
    (g : DihedralGroup m) :
    g ∈ (irrepRep m hm (.degTwo t)).ker ↔
      ∃ s : ZMod m, g = .r s ∧ m ∣ (t.val + 1) * s.val := by
  rw [MonoidHom.mem_ker, degTwo_eq_one_iff]
  rcases g with s | s
  · rw [degTwoMat_r_eq_one_iff hm t s]
    exact ⟨fun hdvd ↦ ⟨s, rfl, hdvd⟩, fun ⟨_, hs', hdvd⟩ ↦ (DihedralGroup.r.inj hs') ▸ hdvd⟩
  · exact ⟨fun h ↦ (degTwoMat_sr_ne_one t s h).elim, fun ⟨_, hs', _⟩ ↦ by cases hs'⟩

/-- Equivalent reduced-modulus kernel characterization for degree-2 irreducible representations:
`g ∈ ker (irrepRep m hm (.degTwo t))` iff `g = r s` with `m / Nat.gcd m (t.val + 1) ∣ s.val`. -/
theorem mem_ker_irrepRep_degTwo_iff_div_gcd {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2))
    (g : DihedralGroup m) :
    g ∈ (irrepRep m hm (.degTwo t)).ker ↔
      ∃ s : ZMod m, g = .r s ∧ m / Nat.gcd m (t.val + 1) ∣ s.val := by
  rw [mem_ker_irrepRep_degTwo_iff hm t g]
  simp only [dvd_mul_iff_div_gcd_dvd (show 0 < m by omega)]

/-- The `(t + 1)`-th degree-2 irreducible representation of `DihedralGroup m` has trivial kernel if
and only if `Nat.Coprime m (t.val + 1)`. -/
theorem ker_irrepRep_degTwo_eq_bot_iff {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) :
    (irrepRep m hm (.degTwo t)).ker = ⊥ ↔ Nat.Coprime m (t.val + 1) := by
  have hm3 : 3 ≤ m := by have := t.isLt; omega
  have : NeZero m := ⟨by omega⟩
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · intro hbot; rw [Nat.Coprime]; by_contra hne
    set d := Nat.gcd m (t.val + 1)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (t.val + 1) (by omega)
    have hq_pos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd_pos
    have hq_lt : m / d < m := Nat.div_lt_self (by omega) (by omega)
    let s : ZMod m := ((m / d : ℕ) : ZMod m)
    have hs_val : s.val = m / d := ZMod.val_natCast_of_lt hq_lt
    have hr1 : DihedralGroup.r s = 1 :=
      hbot _ ((mem_ker_irrepRep_degTwo_iff_div_gcd hm t _).mpr ⟨s, rfl, by rw [hs_val]⟩)
    have hval0 : s.val = 0 := by rw [DihedralGroup.r.inj hr1, ZMod.val_zero]
    omega
  · intro hcop g hg
    obtain ⟨s, rfl, hdvd⟩ := (mem_ker_irrepRep_degTwo_iff_div_gcd hm t g).mp hg
    rw [hcop.gcd_eq_one, Nat.div_one] at hdvd
    have hs_zero : s.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt s)
    rw [← ZMod.natCast_zmod_val s, hs_zero, Nat.cast_zero, DihedralGroup.r_zero]

/-- The `(t + 1)`-th degree-2 irreducible representation of `DihedralGroup m` is faithful
(injective) if and only if `Nat.Coprime m (t.val + 1)`. -/
theorem isFaithful_irrepRep_degTwo_iff {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) :
    Function.Injective (irrepRep m hm (.degTwo t)) ↔ Nat.Coprime m (t.val + 1) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_irrepRep_degTwo_eq_bot_iff hm t]

end KernelAndFaithfulness

section FaithfulCounts

private theorem card_coprime_half {m : ℕ} (hm : 3 ≤ m) :
    ((Finset.range m).filter fun k ↦ 2 * k < m ∧ Nat.Coprime m k).card = Nat.totient m / 2 := by
  let C := (Finset.range m).filter fun k ↦ Nat.Coprime m k
  let A := C.filter fun k ↦ 2 * k < m
  let B := C.filter fun k ↦ m < 2 * k
  have hA_eq : A = (Finset.range m).filter fun k ↦ 2 * k < m ∧ Nat.Coprime m k := by
    ext k; simp only [A, C, Finset.mem_filter, Finset.mem_range]; tauto
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hA hB ↦ by
    simp only [A, B, Finset.mem_filter] at hA hB; omega
  have hunion : A ∪ B = C := by
    ext k; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun ⟨hk_lt, hcop⟩ ↦ ?_⟩
    by_cases hlt : 2 * k < m
    · exact Or.inl ⟨⟨hk_lt, hcop⟩, hlt⟩
    · refine Or.inr ⟨⟨hk_lt, hcop⟩, ?_⟩
      by_contra hle
      have hk1 : k = 1 := by rw [← Nat.gcd_eq_right (⟨2, by omega⟩ : k ∣ m)]; exact hcop.gcd_eq_one
      omega
  have hAB : A.card = B.card := Finset.card_bij (fun k _ ↦ m - k)
    (fun k hk ↦ by
      simp only [A, B, C, Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hk_pos : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        rw [this, Nat.coprime_zero_right] at hk; omega
      exact ⟨⟨by omega, (Nat.coprime_self_sub_right hk.1.1.le).mpr hk.1.2⟩, by omega⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      simp only [A, C, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega)
    (fun k hk ↦ by
      simp only [B, C, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨m - k, ?_, by omega⟩
      simp only [A, C, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, (Nat.coprime_self_sub_right hk.1.1.le).mpr hk.1.2⟩, by omega⟩)
  have htot : Nat.totient m = 2 * A.card := by
    rw [Nat.totient_eq_card_coprime]
    change C.card = 2 * A.card
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hAB]; omega
  rw [← hA_eq, htot]; omega

/-- For `m ≥ 3`, the number of faithful irreducible complex representations of `DihedralGroup m` is
`Nat.totient m / 2`. -/
theorem card_faithful_irrep {m : ℕ} {hm : 1 ≤ m} (hm3 : 3 ≤ m) :
    Nat.card {i : IrrepIdx m // Function.Injective (irrepRep m hm i)} = Nat.totient m / 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_coprime_half hm3]
  refine Finset.card_bij
    (fun i _ ↦ match i with | .degOne _ => 0 | .degTwo t => t.val + 1) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases i with
    | degOne j => exact (irrepRep_degOne_not_injective hm3 j hi).elim
    | degTwo t =>
      have ht := t.isLt; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, (isFaithful_irrepRep_degTwo_iff hm t).mp hi⟩
  · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    cases i₁ with
    | degOne j => exact (irrepRep_degOne_not_injective hm3 j hi₁).elim
    | degTwo t₁ =>
      cases i₂ with
      | degOne j => exact (irrepRep_degOne_not_injective hm3 j hi₂).elim
      | degTwo t₂ => dsimp only at heq; exact congrArg IrrepIdx.degTwo (Fin.ext (by omega))
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.coprime_zero_right] at hk; omega
    let t : Fin ((m - 1) / 2) := ⟨k - 1, by omega⟩
    refine ⟨.degTwo t, ?_, by dsimp only [t]; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFaithful_irrepRep_degTwo_iff]
    rw [show t.val + 1 = k by dsimp only [t]; omega]; exact hk.2.2

/-- For `m ≥ 3`, the number of irreducible complex representations of `DihedralGroup m` with
non-trivial kernel is `2 * |Z(D_m)| + (m - 1) / 2 - Nat.totient m / 2`. -/
theorem card_nonfaithful_irrep {m : ℕ} {hm : 1 ≤ m} (hm3 : 3 ≤ m) :
    Nat.card {i : IrrepIdx m // (irrepRep m hm i).ker ≠ ⊥} =
      2 * Nat.card (Subgroup.center (DihedralGroup m)) + (m - 1) / 2 - Nat.totient m / 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcomp : (Finset.univ.filter fun i : IrrepIdx m ↦ (irrepRep m hm i).ker ≠ ⊥) =
      (Finset.univ.filter fun i : IrrepIdx m ↦ ¬ Function.Injective (irrepRep m hm i)) := by
    ext i; simp [MonoidHom.ker_eq_bot_iff]
  rw [hcomp]
  have hfaith : (Finset.univ.filter fun i : IrrepIdx m ↦
      Function.Injective (irrepRep m hm i)).card = Nat.totient m / 2 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_faithful_irrep hm3]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (IrrepIdx m)))
    (p := fun i : IrrepIdx m ↦ Function.Injective (irrepRep m hm i))
  rw [hfaith, Finset.card_univ, card_irrepIdx_eq_two_mul_center_add hm3] at hsum
  omega

end FaithfulCounts

section IrreducibleImages

/-- For every degree-2 irreducible index `t : Fin ((m - 1) / 2)`, the rotation order
`m / Nat.gcd m (t.val + 1)` is at least `3`. -/
theorem three_le_div_gcd_degTwo {m : ℕ} (t : Fin ((m - 1) / 2)) :
    3 ≤ m / Nat.gcd m (t.val + 1) := by
  have ht := t.isLt
  set d := Nat.gcd m (t.val + 1)
  have hd_le : d ≤ t.val + 1 := Nat.gcd_le_right m (by omega)
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (t.val + 1))
  by_contra hlt
  have : d * (m / d) ≤ d * 2 := Nat.mul_le_mul_left d (by omega)
  omega

/-- For every degree-2 irreducible representation `irrepRep m hm (.degTwo t)`, the order of the
rotation generator `r 1` is `m / Nat.gcd m (t.val + 1)`. -/
theorem orderOf_irrepRep_degTwo_r_one {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) :
    orderOf (irrepRep m hm (.degTwo t) (.r 1)) = m / Nat.gcd m (t.val + 1) := by
  have : NeZero m := ⟨by omega⟩
  set q := m / Nat.gcd m (t.val + 1)
  have hqm : q ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m (t.val + 1))
  have hpow : ∀ n : ℕ, (irrepRep m hm (.degTwo t) (.r 1)) ^ n = 1 ↔ q ∣ n := by
    intro n
    rw [← map_pow, DihedralGroup.r_one_pow, ← MonoidHom.mem_ker,
      mem_ker_irrepRep_degTwo_iff_div_gcd hm t]
    refine ⟨fun ⟨s, hs, hdvd⟩ ↦ ?_, fun hdvd ↦ ⟨(n : ZMod m), rfl, by
      rw [ZMod.val_natCast]; exact (Nat.dvd_mod_iff hqm).mpr hdvd⟩⟩
    rw [(DihedralGroup.r.inj hs).symm, ZMod.val_natCast] at hdvd
    exact (Nat.dvd_mod_iff hqm).mp hdvd
  exact Nat.dvd_antisymm (by rw [orderOf_dvd_iff_pow_eq_one, hpow])
    ((hpow _).mp (pow_orderOf_eq_one _))

/-- The trivial degree-1 representation `irrepRep m hm (.degOne j)` (`j.val = 0`) has image
isomorphic to `Multiplicative (ZMod 1)`. -/
theorem range_irrepRep_degOne_trivial {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (if Even m then 4 else 2)) (hj : j.val = 0) :
    Nonempty ((irrepRep m hm (.degOne j)).asGroupHom.range ≃* Multiplicative (ZMod 1)) := by
  have htriv : ∀ g : DihedralGroup m, (irrepRep m hm (.degOne j)).asGroupHom g = 1 := fun g ↦ by
    rw [asGroupHom_eq_one_iff, degOne_eq_one_iff]
    rcases g with s | s
    · rw [degOneSign_r]; simp [hj]
    · rw [degOneSign_sr, hj]; rfl
  have : Subsingleton (irrepRep m hm (.degOne j)).asGroupHom.range := ⟨fun a b ↦ Subtype.ext (by
    rcases a.2 with ⟨g₁, hg₁⟩; rcases b.2 with ⟨g₂, hg₂⟩
    rw [← hg₁, ← hg₂, htriv g₁, htriv g₂])⟩
  exact ⟨mulEquivZModOneOfSubsingleton⟩

/-- Every non-trivial degree-1 irreducible representation of `DihedralGroup m` has image isomorphic
to `Multiplicative (ZMod 2)`. -/
theorem range_irrepRep_degOne_nontrivial {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (if Even m then 4 else 2)) (hj : j.val ≠ 0) :
    Nonempty ((irrepRep m hm (.degOne j)).asGroupHom.range ≃* Multiplicative (ZMod 2)) := by
  set φ := (irrepRep m hm (.degOne j)).asGroupHom
  have hex : ∃ g : DihedralGroup m, degOneSign j g = -1 := by
    have hj_lt : j.val < 4 := by have := j.isLt; split_ifs at this <;> omega
    match hjv : j.val with
    | 0 => exact (hj hjv).elim
    | 1 => exact ⟨.sr 0, by rw [degOneSign_sr, hjv]; rfl⟩
    | 2 => exact ⟨.sr 0, by rw [degOneSign_sr, hjv, ZMod.val_zero, pow_zero]; rfl⟩
    | 3 =>
      have hev : Even m := by by_contra hne; have := j.isLt; simp [hne] at this; omega
      have : Fact (1 < m) := ⟨by obtain ⟨k, rfl⟩ := hev; omega⟩
      exact ⟨.sr 1, by rw [degOneSign_sr, hjv, ZMod.val_one]; norm_num⟩
    | _ + 4 => omega
  obtain ⟨g₀, hg₀⟩ := hex
  let u : φ.range := φ.rangeRestrict g₀
  have hu : u * u = 1 := Subtype.ext (by
    change φ g₀ * φ g₀ = 1
    rw [← map_mul, asGroupHom_eq_one_iff, degOne_eq_one_iff, degOneSign_mul hm, degOneSign_sq])
  have hu1 : u ≠ 1 := fun h ↦ by
    have h1 := (degOne_eq_one_iff hm j g₀).mp
      ((asGroupHom_eq_one_iff _ g₀).mp (congrArg Subtype.val h))
    rw [hg₀] at h1; norm_num at h1
  have hgen : Subgroup.closure ({u} : Set φ.range) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, g, rfl⟩ _
    rcases mul_self_eq_one_iff.mp (degOneSign_sq j g) with hpos | hneg
    · have hy : (⟨φ g, ⟨g, rfl⟩⟩ : φ.range) = 1 :=
        Subtype.ext ((asGroupHom_eq_one_iff _ g).mpr ((degOne_eq_one_iff hm j g).mpr hpos))
      rw [hy]; exact Subgroup.one_mem _
    · have hy : (⟨φ g, ⟨g, rfl⟩⟩ : φ.range) = u := Subtype.ext (Units.ext (by
        change irrepRep m hm (.degOne j) g = irrepRep m hm (.degOne j) g₀
        rw [irrepRep_def, irrepRep_def, irrepMat_degOne, irrepMat_degOne, hneg, hg₀]))
      rw [hy]; exact Subgroup.subset_closure rfl
  exact ⟨mulEquivZModTwoOfInvolutionGen hu hu1 hgen⟩

/-- Any non-trivial one-dimensional complex representation `ρ` of `DihedralGroup m` has image
isomorphic to `Multiplicative (ZMod 2)`. -/
theorem range_degOne_nontrivial {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V)
    (hdim : Module.finrank ℂ V = 1) (hnt : ∃ g, ρ g ≠ 1) :
    Nonempty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 2)) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : ρ.IsIrreducible := Representation.isIrreducible_of_finrank_eq_one ρ hdim
  obtain ⟨i, ⟨e⟩, _⟩ := exists_unique_irrep_equiv hm ρ
  have hdeg : irrepDeg i = 1 := by
    have h := LinearEquiv.finrank_eq e.toLinearEquiv
    rw [hdim, Module.finrank_fin_fun] at h; exact h.symm
  cases i with
  | degOne j =>
    have hj : j.val ≠ 0 := fun hj0 ↦ by
      obtain ⟨g, hg⟩ := hnt
      have hmem : g ∈ (irrepRep m hm (.degOne j)).ker := by
        rw [MonoidHom.mem_ker, degOne_eq_one_iff]
        rcases g with s | s
        · rw [degOneSign_r]; simp [hj0]
        · rw [degOneSign_sr, hj0]; rfl
      rw [← ker_eq_of_equiv e, MonoidHom.mem_ker] at hmem; exact hg hmem
    obtain ⟨e₂⟩ := range_irrepRep_degOne_nontrivial hm j hj
    exact ⟨(rangeMulEquivOfEquiv e).trans e₂⟩
  | degTwo t => simp [irrepDeg_degTwo] at hdeg

/-- The image of the `(t + 1)`-th degree-2 irreducible representation of `DihedralGroup m` is
isomorphic to `DihedralGroup (m / Nat.gcd m (t.val + 1))`. -/
theorem range_irrepRep_degTwo {m : ℕ} (hm : 1 ≤ m) (t : Fin ((m - 1) / 2)) :
    Nonempty ((irrepRep m hm (.degTwo t)).asGroupHom.range ≃*
      DihedralGroup (m / Nat.gcd m (t.val + 1))) := by
  have hsr : ∀ s : ZMod m, (irrepRep m hm (.degTwo t)).asGroupHom (.sr s) ≠ 1 := fun s h ↦
    degTwoMat_sr_ne_one t s
      ((degTwo_eq_one_iff hm t (.sr s)).mp ((asGroupHom_eq_one_iff _ _).mp h))
  have hord : orderOf ((irrepRep m hm (.degTwo t)).asGroupHom (.r 1)) =
      m / Nat.gcd m (t.val + 1) := by
    rw [orderOf_asGroupHom, orderOf_irrepRep_degTwo_r_one hm t]
  have e := rangeMulEquivDihedralOfSrNeOne hm
    (irrepRep m hm (.degTwo t)).asGroupHom (hsr 0) (hsr 1)
  rw [hord] at e; exact ⟨e⟩

/-- Any irreducible two-dimensional complex representation `σ` of `DihedralGroup m` has image
isomorphic to `DihedralGroup (m / Nat.gcd m (t.val + 1))` for some `t : Fin ((m - 1) / 2)`. -/
theorem range_irred_degTwo {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (DihedralGroup m) V)
    [σ.IsIrreducible] (hdim : Module.finrank ℂ V = 2) :
    ∃ t : Fin ((m - 1) / 2),
      Nonempty (σ.asGroupHom.range ≃* DihedralGroup (m / Nat.gcd m (t.val + 1))) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨i, ⟨e⟩, _⟩ := exists_unique_irrep_equiv hm σ
  have hdeg : irrepDeg i = 2 := by
    have h := LinearEquiv.finrank_eq e.toLinearEquiv
    rw [hdim, Module.finrank_fin_fun] at h; exact h.symm
  cases i with
  | degOne j => simp [irrepDeg_degOne] at hdeg
  | degTwo t =>
    obtain ⟨e₂⟩ := range_irrepRep_degTwo hm t
    exact ⟨t, ⟨(rangeMulEquivOfEquiv e).trans e₂⟩⟩

/-- Any non-trivial irreducible complex representation `σ` of `DihedralGroup m` has image
isomorphic to either `Multiplicative (ZMod 2)` or `DihedralGroup (m / Nat.gcd m (t.val + 1))` for
some `t : Fin ((m - 1) / 2)`. -/
theorem range_irred_nontrivial {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (DihedralGroup m) V) [σ.IsIrreducible] (hnt : ∃ g, σ g ≠ 1) :
    Nonempty (σ.asGroupHom.range ≃* Multiplicative (ZMod 2)) ∨
      ∃ t : Fin ((m - 1) / 2),
        Nonempty (σ.asGroupHom.range ≃* DihedralGroup (m / Nat.gcd m (t.val + 1))) := by
  obtain ⟨i, ⟨e⟩, _⟩ := exists_unique_irrep_equiv hm σ
  have hdim : Module.finrank ℂ V = irrepDeg i := by
    rw [LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_fin_fun]
  cases i with
  | degOne j => exact Or.inl (range_degOne_nontrivial hm σ hdim hnt)
  | degTwo t => exact Or.inr (range_irred_degTwo hm σ hdim)

/-- Equivalence relation on `IrrepIdx m` identifying irreducible representations whose image
subgroups in `GL(V)` are isomorphic as groups. -/
def irrepImageSetoid (m : ℕ) (hm : 1 ≤ m) : Setoid (IrrepIdx m) where
  r i j :=
    Nonempty ((irrepRep m hm i).asGroupHom.range ≃* (irrepRep m hm j).asGroupHom.range)
  iseqv := ⟨fun _ ↦ ⟨MulEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of image subgroups `(irrepRep m hm i).asGroupHom.range` of irreducible
representations of `DihedralGroup m`. -/
def IrrepImageClass (m : ℕ) (hm : 1 ≤ m) : Type :=
  Quotient (irrepImageSetoid m hm)

private theorem natCard_range_irrepRep {m : ℕ} (hm : 1 ≤ m) (i : IrrepIdx m) :
    Nat.card (irrepRep m hm i).asGroupHom.range =
      match i with
      | .degOne j => if j.val = 0 then 1 else 2
      | .degTwo t => 2 * (m / Nat.gcd m (t.val + 1)) := by
  cases i with
  | degOne j =>
    dsimp only; by_cases hj : j.val = 0
    · obtain ⟨e⟩ := range_irrepRep_degOne_trivial hm j hj
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card]; simp [hj]
    · obtain ⟨e⟩ := range_irrepRep_degOne_nontrivial hm j hj
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card]; simp [hj]
  | degTwo t =>
    obtain ⟨e⟩ := range_irrepRep_degTwo hm t
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]

private theorem irrepImageSetoid_iff_card_eq {m : ℕ} (hm : 1 ≤ m) (i j : IrrepIdx m) :
    (irrepImageSetoid m hm).r i j ↔
      Nat.card (irrepRep m hm i).asGroupHom.range =
        Nat.card (irrepRep m hm j).asGroupHom.range := by
  refine ⟨fun ⟨e⟩ ↦ Nat.card_congr e.toEquiv, fun hcard ↦ ?_⟩
  cases i with
  | degOne a =>
    cases j with
    | degOne b =>
      rw [natCard_range_irrepRep, natCard_range_irrepRep] at hcard; dsimp only at hcard
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · obtain ⟨e₁⟩ := range_irrepRep_degOne_trivial hm a ha
        obtain ⟨e₂⟩ := range_irrepRep_degOne_trivial hm b hb; exact ⟨e₁.trans e₂.symm⟩
      · simp [ha, hb] at hcard
      · simp [ha, hb] at hcard
      · obtain ⟨e₁⟩ := range_irrepRep_degOne_nontrivial hm a ha
        obtain ⟨e₂⟩ := range_irrepRep_degOne_nontrivial hm b hb; exact ⟨e₁.trans e₂.symm⟩
    | degTwo t =>
      rw [natCard_range_irrepRep, natCard_range_irrepRep] at hcard
      have h3 := three_le_div_gcd_degTwo t
      by_cases ha : a.val = 0 <;> (simp [ha] at hcard; omega)
  | degTwo t₁ =>
    cases j with
    | degOne b =>
      rw [natCard_range_irrepRep, natCard_range_irrepRep] at hcard
      have h3 := three_le_div_gcd_degTwo t₁
      by_cases hb : b.val = 0
      · simp [hb] at hcard
      · simp [hb] at hcard; omega
    | degTwo t₂ =>
      rw [natCard_range_irrepRep, natCard_range_irrepRep] at hcard; dsimp only at hcard
      have hq : m / Nat.gcd m (t₁.val + 1) = m / Nat.gcd m (t₂.val + 1) := by omega
      obtain ⟨e₁⟩ := range_irrepRep_degTwo hm t₁
      obtain ⟨e₂⟩ := range_irrepRep_degTwo hm t₂
      rw [hq] at e₁; exact ⟨e₁.trans e₂.symm⟩

private theorem card_divisors_half_add_center {m : ℕ} (hm : 3 ≤ m) :
    (m.divisors.filter fun d ↦ 2 * d < m).card +
        Nat.card (Subgroup.center (DihedralGroup m)) = m.divisors.card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := m.divisors) (p := fun d ↦ 2 * d < m)
  have hge_cases : ∀ d ∈ m.divisors.filter fun d ↦ ¬ 2 * d < m, d = m ∨ 2 * d = m := by
    intro d hd; simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨⟨q, hq⟩, _⟩, hge⟩
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0; simp at hq; omega
    have hq_le : q ≤ 2 := by nlinarith
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> omega
  have hcomp : (m.divisors.filter fun d ↦ ¬ 2 * d < m).card =
      Nat.card (Subgroup.center (DihedralGroup m)) := by
    rw [card_center_dihedral hm]
    by_cases hev : Even m
    · have hset : (m.divisors.filter fun d ↦ ¬ 2 * d < m) = {m / 2, m} := by
        ext d; refine ⟨fun hd ↦ ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hge_cases d hd with rfl | h2 <;> [exact Or.inr rfl; exact Or.inl (by omega)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Nat.mem_divisors]
          rintro (rfl | rfl)
          · obtain ⟨k, rfl⟩ := hev; exact ⟨⟨⟨2, by omega⟩, by omega⟩, by omega⟩
          · exact ⟨⟨dvd_rfl, by omega⟩, by omega⟩
      rw [hset, Finset.card_pair (by omega)]; simp [hev]
    · have hset : (m.divisors.filter fun d ↦ ¬ 2 * d < m) = {m} := by
        ext d; refine ⟨fun hd ↦ ?_, ?_⟩
        · simp only [Finset.mem_singleton]
          rcases hge_cases d hd with rfl | h2
          · rfl
          · exact (hev ⟨d, by omega⟩).elim
        · simp only [Finset.mem_singleton, Finset.mem_filter, Nat.mem_divisors]
          rintro rfl; exact ⟨⟨dvd_rfl, by omega⟩, by omega⟩
      rw [hset, Finset.card_singleton]; simp [hev]
  omega

/-- For `m ≥ 3`, the number of non-isomorphic image groups of irreducible representations of
`DihedralGroup m` equals `2 + m.divisors.card - |Z(D_m)|`. -/
theorem card_irrepImageClass {m : ℕ} {hm : 1 ≤ m} (hm3 : 3 ≤ m) :
    Nat.card (IrrepImageClass m hm) =
      2 + m.divisors.card - Nat.card (Subgroup.center (DihedralGroup m)) := by
  let cardOf : IrrepIdx m → ℕ := fun i ↦ Nat.card (irrepRep m hm i).asGroupHom.range
  let imgFinset : Finset ℕ := Finset.univ.image cardOf
  let qMap : IrrepImageClass m hm → imgFinset :=
    Quotient.lift
      (fun i ↦ ⟨cardOf i, Finset.mem_image_of_mem cardOf (Finset.mem_univ i)⟩)
      (fun i j hij ↦ Subtype.ext ((irrepImageSetoid_iff_card_eq hm i j).mp hij))
  have hbij : Function.Bijective qMap := ⟨
    fun x y hxy ↦ Quotient.inductionOn₂ x y (fun i j h ↦
      Quotient.sound ((irrepImageSetoid_iff_card_eq hm i j).mpr (congrArg Subtype.val h)))
      hxy,
    fun ⟨_, hn⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn; exact ⟨Quotient.mk _ i, rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective qMap hbij), Nat.card_eq_fintype_card, Fintype.card_coe]
  let D := m.divisors.filter fun d ↦ 2 * d < m
  let degTwoImgs := D.image fun d ↦ 2 * (m / d)
  have himg_eq : imgFinset = insert 1 (insert 2 degTwoImgs) := by
    ext n
    simp only [imgFinset, degTwoImgs, D, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [cardOf]; rw [natCard_range_irrepRep]
      cases i with
      | degOne j =>
        dsimp only; by_cases hj : j.val = 0
        · exact Or.inl (by simp [hj])
        · exact Or.inr (Or.inl (by simp [hj]))
      | degTwo t =>
        have hd_le : Nat.gcd m (t.val + 1) ≤ t.val + 1 := Nat.gcd_le_right m (by omega)
        have ht := t.isLt
        exact Or.inr (Or.inr ⟨Nat.gcd m (t.val + 1),
          ⟨⟨Nat.gcd_dvd_left _ _, by omega⟩, by omega⟩, rfl⟩)
    · rintro (rfl | rfl | ⟨d, ⟨⟨hd_dvd, _⟩, h2d⟩, rfl⟩)
      · exact ⟨.degOne ⟨0, by split_ifs <;> omega⟩,
          (natCard_range_irrepRep hm _).trans (by simp)⟩
      · exact ⟨.degOne ⟨1, by split_ifs <;> omega⟩,
          (natCard_range_irrepRep hm _).trans (by simp)⟩
      · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        let t : Fin ((m - 1) / 2) := ⟨d - 1, by omega⟩
        refine ⟨.degTwo t, (natCard_range_irrepRep hm _).trans ?_⟩
        dsimp only [t]; rw [show d - 1 + 1 = d by omega, Nat.gcd_eq_right hd_dvd]
  have h1_notMem : 1 ∉ insert 2 degTwoImgs := by
    simp only [degTwoImgs, D, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Nat.mem_divisors, not_or, not_exists, not_and]
    exact ⟨by omega, fun _ _ _ ↦ by omega⟩
  have h2_notMem : 2 ∉ degTwoImgs := by
    simp only [degTwoImgs, D, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors,
      not_exists, not_and]
    rintro d ⟨⟨hd_dvd, _⟩, h2d⟩ heq
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
    rw [show m / d = 1 by omega, mul_one] at hmul; omega
  have hdegTwo_card : degTwoImgs.card = D.card :=
    Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ heq ↦ by
      simp only [D, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hq : m / d₁ = m / d₂ := by omega
      have hq_pos : 0 < m / d₁ :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1.1) (Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega))
      exact Nat.eq_of_mul_eq_mul_right hq_pos
        (by rw [Nat.mul_div_cancel' hd₁.1.1, hq, Nat.mul_div_cancel' hd₂.1.1])
  have hhalf : D.card + Nat.card (Subgroup.center (DihedralGroup m)) = m.divisors.card :=
    card_divisors_half_add_center hm3
  rw [himg_eq, Finset.card_insert_of_notMem h1_notMem, Finset.card_insert_of_notMem h2_notMem,
    hdegTwo_card]
  omega

/-- Prime-factorization form of `card_irrepImageClass`: for `m ≥ 3`, the number of non-isomorphic
image groups of irreducible representations of `DihedralGroup m` equals
`2 + (∏ p ∈ m.primeFactors, (m.factorization p + 1)) - |Z(D_m)|`. -/
theorem card_irrepImageClass_primeFactors {m : ℕ} {hm : 1 ≤ m} (hm3 : 3 ≤ m) :
    Nat.card (IrrepImageClass m hm) =
      2 + (∏ p ∈ m.primeFactors, (m.factorization p + 1)) -
        Nat.card (Subgroup.center (DihedralGroup m)) := by
  rw [card_irrepImageClass hm3, Nat.card_divisors (by omega)]

end IrreducibleImages

section GeneralRepresentationImages

/-- Least common multiple of `m / Nat.gcd m (t.val + 1)` over all degree-2 irreducible
representations appearing with positive multiplicity in `ρ`. -/
noncomputable def activeDegTwoLcm {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V) : ℕ :=
  Finset.lcm
    (Finset.univ.filter fun t : Fin ((m - 1) / 2) ↦ 0 < multiplicity hm ρ (.degTwo t))
    (fun t ↦ m / Nat.gcd m (t.val + 1))

theorem activeDegTwoLcm_def {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V) :
    activeDegTwoLcm hm ρ =
      Finset.lcm
        (Finset.univ.filter fun t : Fin ((m - 1) / 2) ↦ 0 < multiplicity hm ρ (.degTwo t))
        (fun t ↦ m / Nat.gcd m (t.val + 1)) := by
  rfl

/-- Exact order of `ρ (r 1)` for a finite-dimensional representation `ρ` of `DihedralGroup m`:
the least common multiple of `activeDegTwoLcm hm ρ` and `2` (if `m` is even and one of the two
rotation-alternating degree-1 irreps `degOne 2` or `degOne 3` appears in `ρ`) or `1` otherwise. -/
noncomputable def rotOrderLcm {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V) : ℕ :=
  Nat.lcm (activeDegTwoLcm hm ρ)
    (if ∃ j : Fin (if Even m then 4 else 2),
        (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j) then 2 else 1)

theorem rotOrderLcm_def {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V) :
    rotOrderLcm hm ρ =
      Nat.lcm (activeDegTwoLcm hm ρ)
        (if ∃ j : Fin (if Even m then 4 else 2),
            (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j) then 2 else 1) := by
  rfl

/-- For odd `m`, `rotOrderLcm hm ρ` coincides with `activeDegTwoLcm hm ρ`. -/
theorem rotOrderLcm_eq_activeDegTwoLcm_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (DihedralGroup m) V) :
    rotOrderLcm hm ρ = activeDegTwoLcm hm ρ := by
  have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  have hno : ¬ ∃ j : Fin (if Even m then 4 else 2),
      (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j) := by
    rintro ⟨j, h23, _⟩; have hlt := j.isLt; simp [hnot] at hlt; omega
  rw [rotOrderLcm_def, ite_eq_right_iff.mpr fun h ↦ (hno h).elim, Nat.lcm_one_right]

private theorem orderOf_irrepRep_degOne_r_one {m : ℕ} (hm : 1 ≤ m)
    (j : Fin (if Even m then 4 else 2)) :
    orderOf (irrepRep m hm (.degOne j) (.r 1)) = if j.val = 2 ∨ j.val = 3 then 2 else 1 := by
  by_cases h23 : j.val = 2 ∨ j.val = 3
  · have heven : Even m := by by_contra hne; have := j.isLt; simp [hne] at this; omega
    have : Fact (1 < m) := ⟨by obtain ⟨k, rfl⟩ := heven; omega⟩
    have hsign : degOneSign j (.r 1) = -1 := by
      rw [degOneSign_r, ZMod.val_one, ite_eq_right_iff.mpr (by omega)]; norm_num
    have hne1 : irrepRep m hm (.degOne j) (.r 1) ≠ 1 := by
      rw [ne_eq, degOne_eq_one_iff hm j (.r 1), hsign]; norm_num
    have hsq : (irrepRep m hm (.degOne j) (.r 1)) ^ 2 = 1 := by
      rw [sq, ← map_mul, degOne_eq_one_iff hm j, degOneSign_mul hm, hsign]; norm_num
    simpa [h23] using orderOf_eq_prime hsq hne1
  · have h01 : j.val = 0 ∨ j.val = 1 := by have := j.isLt; split_ifs at this <;> omega
    have h1 : irrepRep m hm (.degOne j) (.r 1) = 1 := by
      rw [degOne_eq_one_iff hm j (.r 1), degOneSign_r, ite_eq_left_iff.mpr fun h ↦ (h h01).elim]
    rw [h1, orderOf_one, ite_eq_right_iff.mpr fun h ↦ (h23 h).elim]

/-- For every finite-dimensional complex representation `ρ` of `DihedralGroup m` (`m ≥ 1`), the
order of the rotation operator `ρ (r 1)` equals `rotOrderLcm hm ρ`. -/
theorem orderOf_rep_r_one {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    orderOf (ρ (.r 1)) = rotOrderLcm hm ρ := by
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  rw [orderOf_eq_of_equiv e (.r 1)]
  set k := multiplicity hm ρ
  have hpow : ∀ n : ℕ, (modelRep m hm k (.r 1)) ^ n = 1 ↔ rotOrderLcm hm ρ ∣ n := by
    intro n
    rw [← map_pow, modelRep_eq_one_iff]
    simp only [map_pow, ← orderOf_dvd_iff_pow_eq_one]
    rw [rotOrderLcm_def, Nat.lcm_dvd_iff, activeDegTwoLcm_def, Finset.lcm_dvd_iff]
    constructor
    · intro h; refine ⟨fun t ht ↦ ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have ht' := h (.degTwo t) ht; rwa [orderOf_irrepRep_degTwo_r_one hm t] at ht'
      · by_cases hex : ∃ j : Fin (if Even m then 4 else 2),
            (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j)
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hex).elim]
          obtain ⟨j, hj23, hpos⟩ := hex
          have hord := h (.degOne j) hpos
          rwa [orderOf_irrepRep_degOne_r_one hm j,
            ite_eq_left_iff.mpr fun h' ↦ (h' hj23).elim] at hord
        · rw [ite_eq_right_iff.mpr fun h' ↦ (hex h').elim]; exact one_dvd n
    · rintro ⟨h2, h1⟩ i hi
      cases i with
      | degTwo t => rw [orderOf_irrepRep_degTwo_r_one hm t]; exact h2 t (by simp [k, hi])
      | degOne j =>
        rw [orderOf_irrepRep_degOne_r_one hm j]
        by_cases hj23 : j.val = 2 ∨ j.val = 3
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hj23).elim]
          have hex : ∃ j : Fin (if Even m then 4 else 2),
              (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j) := ⟨j, hj23, hi⟩
          rwa [ite_eq_left_iff.mpr fun h' ↦ (h' hex).elim] at h1
        · rw [ite_eq_right_iff.mpr fun h' ↦ (hj23 h').elim]; exact one_dvd n
  exact Nat.dvd_antisymm (by rw [orderOf_dvd_iff_pow_eq_one, hpow])
    ((hpow _).mp (pow_orderOf_eq_one _))

/-- For every finite-dimensional complex representation `ρ` of `DihedralGroup m` (`m ≥ 1`), the
image subgroup `ρ.asGroupHom.range` is isomorphic to `Multiplicative (ZMod 1)`,
`Multiplicative (ZMod 2)`, or `DihedralGroup (rotOrderLcm hm ρ)`. -/
theorem image_rep_classification {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Nonempty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 1)) ∨
      Nonempty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (ρ.asGroupHom.range ≃* DihedralGroup (rotOrderLcm hm ρ)) := by
  rw [← orderOf_rep_r_one hm ρ, ← orderOf_asGroupHom ρ (.r 1)]
  exact range_dihedral_trichotomy hm ρ.asGroupHom

/-- When `m` is odd, every finite-dimensional complex representation `ρ` of `DihedralGroup m` has
image isomorphic to `Multiplicative (ZMod 1)`, `Multiplicative (ZMod 2)`, or
`DihedralGroup (activeDegTwoLcm hm ρ)`. -/
theorem image_rep_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V) :
    Nonempty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 1)) ∨
      Nonempty (ρ.asGroupHom.range ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (ρ.asGroupHom.range ≃* DihedralGroup (activeDegTwoLcm hm ρ)) := by
  rw [← rotOrderLcm_eq_activeDegTwoLcm_of_odd hm hodd ρ]
  exact image_rep_classification hm ρ

/-- When at least one degree-2 irreducible representation occurs with positive multiplicity in `ρ`,
the image subgroup `ρ.asGroupHom.range` is isomorphic to `DihedralGroup (rotOrderLcm hm ρ)`. -/
theorem image_rep_of_degTwo_active {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V)
    (hact : ∃ t : Fin ((m - 1) / 2), 0 < multiplicity hm ρ (.degTwo t)) :
    Nonempty (ρ.asGroupHom.range ≃* DihedralGroup (rotOrderLcm hm ρ)) := by
  obtain ⟨t, ht⟩ := hact
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  have hsr : ∀ s : ZMod m,
      (modelRep m hm (multiplicity hm ρ)).asGroupHom (.sr s) ≠ 1 := fun s h ↦ by
    have ht1 := (modelRep_eq_one_iff hm _ _).mp ((asGroupHom_eq_one_iff _ _).mp h) (.degTwo t) ht
    exact degTwoMat_sr_ne_one t s ((degTwo_eq_one_iff hm t (.sr s)).mp ht1)
  have hord : orderOf ((modelRep m hm (multiplicity hm ρ)).asGroupHom (.r 1)) =
      rotOrderLcm hm ρ := by
    rw [orderOf_asGroupHom, ← orderOf_eq_of_equiv e (.r 1), orderOf_rep_r_one hm ρ]
  have e₂ := rangeMulEquivDihedralOfSrNeOne hm
    (modelRep m hm (multiplicity hm ρ)).asGroupHom (hsr 0) (hsr 1)
  rw [hord] at e₂; exact ⟨(rangeMulEquivOfEquiv e).trans e₂⟩

private theorem degOneSign_sr_zero_eq_one_imp {m : ℕ} (j : Fin (if Even m then 4 else 2))
    (hj0 : j.val ≠ 0) (h : degOneSign j (.sr 0) = 1) : j.val = 3 := by
  have hj_lt : j.val < 4 := by have := j.isLt; split_ifs at this <;> omega
  rw [degOneSign_sr, ZMod.val_zero, pow_zero] at h
  match hv : j.val with
  | 0 => omega
  | 1 => rw [hv] at h; norm_num at h
  | 2 => rw [hv] at h; norm_num at h
  | 3 => rfl
  | _ + 4 => omega

private theorem degOneSign_sr_one_eq_one_imp {m : ℕ} [Fact (1 < m)]
    (j : Fin (if Even m then 4 else 2)) (hj0 : j.val ≠ 0) (h : degOneSign j (.sr 1) = 1) :
    j.val = 2 := by
  have hj_lt : j.val < 4 := by have := j.isLt; split_ifs at this <;> omega
  rw [degOneSign_sr, ZMod.val_one] at h
  match hv : j.val with
  | 0 => omega
  | 1 => rw [hv] at h; norm_num at h
  | 2 => rfl
  | 3 => rw [hv] at h; norm_num at h
  | _ + 4 => omega

/-- When `ρ` contains no degree-2 irreducible summands and at least two distinct non-trivial
degree-1 irreducible summands with positive multiplicity (forcing `m` to be even),
`ρ.asGroupHom.range` is isomorphic to `DihedralGroup 2`. -/
theorem image_rep_pure_degOne_two_nontrivial {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup m) V)
    (hno2 : ∀ t : Fin ((m - 1) / 2), multiplicity hm ρ (.degTwo t) = 0)
    (h2 : ∃ j₁ j₂ : Fin (if Even m then 4 else 2),
      j₁ ≠ j₂ ∧ j₁.val ≠ 0 ∧ j₂.val ≠ 0 ∧
        0 < multiplicity hm ρ (.degOne j₁) ∧ 0 < multiplicity hm ρ (.degOne j₂)) :
    Nonempty (ρ.asGroupHom.range ≃* DihedralGroup 2) := by
  obtain ⟨j₁, j₂, hne, hj₁0, hj₂0, hpos₁, hpos₂⟩ := h2
  have heven : Even m := by
    by_contra hodd; have h1 := j₁.isLt; have h2 := j₂.isLt; simp [hodd] at h1 h2
    exact hne (Fin.ext (by omega))
  have : Fact (1 < m) := ⟨by obtain ⟨k, rfl⟩ := heven; omega⟩
  have hval_ne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  have hj₁_lt : j₁.val < 4 := by simpa [heven] using j₁.isLt
  have hj₂_lt : j₂.val < 4 := by simpa [heven] using j₂.isLt
  have hrot2 : rotOrderLcm hm ρ = 2 := by
    have hact1 : activeDegTwoLcm hm ρ = 1 := by
      rw [activeDegTwoLcm_def]
      have hempty : (Finset.univ.filter fun t : Fin ((m - 1) / 2) ↦
          0 < multiplicity hm ρ (.degTwo t)) = ∅ := by ext t; simp [hno2 t]
      rw [hempty, Finset.lcm_empty]
    have hex : ∃ j : Fin (if Even m then 4 else 2),
        (j.val = 2 ∨ j.val = 3) ∧ 0 < multiplicity hm ρ (.degOne j) := by
      by_cases h1 : j₁.val = 2 ∨ j₁.val = 3
      · exact ⟨j₁, h1, hpos₁⟩
      · exact ⟨j₂, by omega, hpos₂⟩
    rw [rotOrderLcm_def, hact1, Nat.lcm_one_left, ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
  obtain ⟨e⟩ := equiv_modelRep hm ρ
  have hsr0 : (modelRep m hm (multiplicity hm ρ)).asGroupHom (.sr 0) ≠ 1 := fun h ↦ by
    have h1 := (asGroupHom_eq_one_iff _ _).mp h
    have hm1 := (degOne_eq_one_iff hm j₁ _).mp ((modelRep_eq_one_iff hm _ _).mp h1 _ hpos₁)
    have hm2 := (degOne_eq_one_iff hm j₂ _).mp ((modelRep_eq_one_iff hm _ _).mp h1 _ hpos₂)
    exact hval_ne ((degOneSign_sr_zero_eq_one_imp j₁ hj₁0 hm1).trans
      (degOneSign_sr_zero_eq_one_imp j₂ hj₂0 hm2).symm)
  have hsr1 : (modelRep m hm (multiplicity hm ρ)).asGroupHom (.sr 1) ≠ 1 := fun h ↦ by
    have h1 := (asGroupHom_eq_one_iff _ _).mp h
    have hm1 := (degOne_eq_one_iff hm j₁ _).mp ((modelRep_eq_one_iff hm _ _).mp h1 _ hpos₁)
    have hm2 := (degOne_eq_one_iff hm j₂ _).mp ((modelRep_eq_one_iff hm _ _).mp h1 _ hpos₂)
    exact hval_ne ((degOneSign_sr_one_eq_one_imp j₁ hj₁0 hm1).trans
      (degOneSign_sr_one_eq_one_imp j₂ hj₂0 hm2).symm)
  have hord : orderOf ((modelRep m hm (multiplicity hm ρ)).asGroupHom (.r 1)) = 2 := by
    rw [orderOf_asGroupHom, ← orderOf_eq_of_equiv e (.r 1), orderOf_rep_r_one hm ρ, hrot2]
  have e₂ := rangeMulEquivDihedralOfSrNeOne hm
    (modelRep m hm (multiplicity hm ρ)).asGroupHom hsr0 hsr1
  rw [hord] at e₂; exact ⟨(rangeMulEquivOfEquiv e).trans e₂⟩

end GeneralRepresentationImages

end Papers.arxiv_2103_01517
