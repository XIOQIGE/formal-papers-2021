module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.PowersetQuantale
public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.ModalAlgebra
public import Papers.arxiv_2105_00188.PosetPathExamples
public import Papers.arxiv_2105_00188.ValueQuantales
import Mathlib.Tactic.Linarith

/-!
# Topological Path Algebras: Raw Paths, Homotopy Classes, and Traces

Formalizes parts (1)–(3) of Section 9 Example 9.4 (`\label{ex:continuous-paths}`, lines
2250–2286) of Uli Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański,
*$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s (Moore paths
`TauCeti.MoorePath X` and Section 11 continuous-path modal operator shapes `L2883–2885` are
formalized in `Papers.arxiv_2105_00188.MoorePathExamples`):

1. **Raw continuous paths `C(unitInterval, X)` and `FormalContPath X`**: midpoint concatenation
   `contConcat`, partiality, non-associativity and the absence of any compatible `LRMultimagma` on
   `C(unitInterval, ℝ)`, formal length-0 unit adjunction `FormalContPath X` forming a local
   partial $\ell r$-multimagma, non-associativity on `PowQuantale` and `Conv`, and proofs that full
   domain/codomain locality (`PowQuantale.powDom`, `PowQuantale.powCod`, and `Conv` over any
   `ModalQuantale Q`) nonetheless holds despite non-associativity.
2. **Homotopy path category `PathCatHomotopy X`**: path-homotopy classes as a local partial
   $\ell r$-multisemigroup (`CatOps`).
3. **Reparametrisation traces `PathTrace X`**: monotone surjective continuous reparametrisations
   `IsReparamMap`, one-step reparametrisation equivalence `ReparamStep` and its equivalence closure
   `reparamEqv`, congruence and associativity proofs, and local partial $\ell r$-multisemigroup
   structure.
4. **Moore paths and Section 11 modal shapes**: see `Papers.arxiv_2105_00188.MoorePathExamples`
   for `TauCeti.MoorePath X` (`mooreCatOps`, `instLocalLRMultisemigroupMoorePath`), modal powerset
   and convolution quantale liftings, and Section 11 `PowQuantale` modal operator formulas.

## Main declarations

- `Papers.arxiv_2105_00188.contConcat`, `contConcatMcomp`, `contConcatMcomp_isPartialOp`,
  `contConcatMcomp_not_assoc`, `contConcatMcomp_no_lrMultimagma`, `FormalContPath`,
  `formalContPath_not_assoc`, `formalContPath_powDom_locality`, `formalContPath_powCod_locality`,
  `formalContPath_convDom_locality`, `formalContPath_convCod_locality`.
- `Papers.arxiv_2105_00188.PathCatHomotopy`, `PathCatHomotopy.catOps`,
  `PathCatHomotopy.instLocalLRMultisemigroup`.
- `Papers.arxiv_2105_00188.IsReparamMap`, `ReparamStep`, `reparamEqv`, `PathTrace`,
  `PathTrace.catOps`, `PathTrace.instLocalLRMultisemigroup`.
- In `Papers.arxiv_2105_00188.MoorePathExamples`: `mooreCatOps`,
  `MoorePathOps.instLocalLRMultisemigroupMoorePath`, `moorePath_powQuantale_modalQuantale`,
  `moorePath_conv_modalQuantale`, `homotopyIdPaths`, `traceIdPaths`, `mooreIdPaths`,
  `formalContIdPaths`, and their `*_powQuantale_{fdia,bdia,fbox,bbox}` theorems.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 9 (`\label{ex:continuous-paths}`, lines 2250–2307).
  - Section 11 (continuous-path modal operators remark, lines 2883–2885).

## Formalization Notes

- In `chantale.tex` lines 2267–2273, the paper states that weak locality fails in
  $\mathcal{P}(X^{[0,1]})$ and $Q^{X^{[0,1]}}$ due to non-associativity. Once formal length-0
  units are adjoined (`FormalContPath X`), multiplication on `PowQuantale` and `Conv` is indeed
  non-associative (`formalContPath_not_assoc`), yet full domain and codomain locality hold on both
  `PowQuantale (FormalContPath X)` (`formalContPath_powDom_locality`,
  `formalContPath_powCod_locality`) and `Conv (FormalContPath X) Q` for every `ModalQuantale Q`
  (`formalContPath_convDom_locality`, `formalContPath_convCod_locality`).
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Raw Continuous Paths `C(unitInterval, X)` and `FormalContPath X` (`L2252–2273`) -/

section ContPaths

variable {X : Type u} [TopologicalSpace X]

/-- Midpoint concatenation of continuous paths `f g : C(unitInterval, X)` with `f 1 = g 0`,
rescaling `f` to `[0, 1/2]` and `g` to `[1/2, 1]`. -/
noncomputable def contConcat (f g : C(unitInterval, X)) (h : f 1 = g 0) : C(unitInterval, X) :=
  ((Path.mk f rfl rfl).trans (Path.mk g h.symm rfl)).toContinuousMap

@[simp]
theorem contConcat_apply_zero (f g : C(unitInterval, X)) (h : f 1 = g 0) :
    contConcat f g h 0 = f 0 :=
  ((Path.mk f rfl rfl).trans (Path.mk g h.symm rfl)).source

@[simp]
theorem contConcat_apply_one (f g : C(unitInterval, X)) (h : f 1 = g 0) :
    contConcat f g h 1 = g 1 :=
  ((Path.mk f rfl rfl).trans (Path.mk g h.symm rfl)).target

theorem contConcat_apply_le {f g : C(unitInterval, X)} (h : f 1 = g 0) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    contConcat f g h t =
      f ⟨2 * (t : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨unitInterval.nonneg t, ht⟩⟩ := by
  let p := Path.mk f rfl rfl
  let q := Path.mk g h.symm rfl
  change (p.trans q) t = _
  rw [← Path.extend_apply (p.trans q) t.2, Path.extend_trans_of_le_half p q ht,
    Path.extend_apply p
      ((unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨unitInterval.nonneg t, ht⟩)]
  rfl

theorem contConcat_apply_ge {f g : C(unitInterval, X)} (h : f 1 = g 0) {t : unitInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) :
    contConcat f g h t =
      g ⟨2 * (t : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht, unitInterval.le_one t⟩⟩ := by
  let p := Path.mk f rfl rfl
  let q := Path.mk g h.symm rfl
  change (p.trans q) t = _
  rw [← Path.extend_apply (p.trans q) t.2, Path.extend_trans_of_half_le p q ht,
    Path.extend_apply q (unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht, unitInterval.le_one t⟩)]
  rfl

/-- Partial multioperation on `C(unitInterval, X)` induced by midpoint concatenation. -/
noncomputable def contConcatMcomp (f g : C(unitInterval, X)) : Set C(unitInterval, X) :=
  {k | ∃ h : f 1 = g 0, k = contConcat f g h}

theorem contConcatMcomp_def (f g : C(unitInterval, X)) :
    contConcatMcomp f g = {k | ∃ h : f 1 = g 0, k = contConcat f g h} := by rfl

@[simp]
theorem mem_contConcatMcomp_iff {f g k : C(unitInterval, X)} :
    k ∈ contConcatMcomp f g ↔ ∃ h : f 1 = g 0, k = contConcat f g h := by rfl

end ContPaths

/-- Midpoint concatenation `contConcatMcomp` is a partial operation (`|f ⊙ g| ≤ 1`). -/
theorem contConcatMcomp_isPartialOp (X : Type u) [TopologicalSpace X] :
    @IsPartialOp C(unitInterval, X) ⟨contConcatMcomp⟩ := by
  let _ : Multimagma C(unitInterval, X) := ⟨contConcatMcomp⟩
  rw [isPartialOp_iff]; intro f g a ha b hb
  rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; rfl

private noncomputable def idUnitRealPath : C(unitInterval, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def constOneRealPath : C(unitInterval, ℝ) :=
  ContinuousMap.const unitInterval 1

/-- Raw midpoint concatenation on `C(unitInterval, ℝ)` is not associative. -/
theorem contConcatMcomp_not_assoc : ¬Hyperop.IsAssoc (contConcatMcomp (X := ℝ)) := by
  intro hassoc
  let f := idUnitRealPath
  let g := constOneRealPath
  have hfg : f 1 = g 0 := by simp [f, g, idUnitRealPath, constOneRealPath]
  have hgk : g 1 = g 0 := by simp [g, constOneRealPath]
  let lhs := contConcat (contConcat f g hfg) g (by simp [hgk])
  let rhs := contConcat f (contConcat g g hgk) (by simp [hfg])
  have hlhs : lhs ∈ Hyperop.hopRight (contConcatMcomp (X := ℝ)) (contConcatMcomp f g) g :=
    Hyperop.mem_hopRight_iff.mpr
      ⟨contConcat f g hfg, mem_contConcatMcomp_iff.mpr ⟨hfg, rfl⟩,
        mem_contConcatMcomp_iff.mpr ⟨by simp [g, constOneRealPath], rfl⟩⟩
  rw [hassoc] at hlhs
  rcases Hyperop.mem_hopLeft_iff.mp hlhs with ⟨w, hw, hlw⟩
  rcases mem_contConcatMcomp_iff.mp hw with ⟨_, rfl⟩
  rcases mem_contConcatMcomp_iff.mp hlw with ⟨_, heq⟩
  have hval := congrArg (fun p : C(unitInterval, ℝ) ↦ p ⟨3 / 8, by norm_num, by norm_num⟩) heq
  have hlhs_val :
      lhs ⟨3 / 8, by norm_num, by norm_num⟩ = 1 := by
    dsimp [lhs]
    rw [contConcat_apply_le (by simp [hgk]) (by norm_num)]
    rw [contConcat_apply_ge hfg (by norm_num)]
    rfl
  have hrhs_val :
      rhs ⟨3 / 8, by norm_num, by norm_num⟩ = 3 / 4 := by
    dsimp [rhs]
    rw [contConcat_apply_le (by simp [hfg]) (by norm_num)]
    dsimp [f, idUnitRealPath]; norm_num
  rw [hlhs_val, hrhs_val] at hval
  norm_num at hval

/-- `C(unitInterval, ℝ)` with `contConcatMcomp` admits no compatible `LRMultimagma` instance
because no continuous path acts as a left unit for `t ↦ t`. -/
theorem contConcatMcomp_no_lrMultimagma :
    ¬∃ inst : LRMultimagma C(unitInterval, ℝ), inst.mcomp = contConcatMcomp := by
  rintro ⟨inst, hm⟩
  let f := idUnitRealPath
  have hmem : f ∈ (@Multimagma.mcomp _ inst.toMultimagma) (inst.leftMap f) f := by
    rw [inst.leftMap_mcomp_self]; exact Set.mem_singleton f
  rw [hm] at hmem
  rcases mem_contConcatMcomp_iff.mp hmem with ⟨huf, heq⟩
  have hval := congrArg (fun p : C(unitInterval, ℝ) ↦ p ⟨3 / 4, by norm_num, by norm_num⟩) heq
  rw [contConcat_apply_ge huf (by norm_num)] at hval
  dsimp [f, idUnitRealPath] at hval
  norm_num at hval

/-- Continuous unit-interval paths in `X` together with formal length-0 unit paths `.unit x`. -/
inductive FormalContPath (X : Type u) [TopologicalSpace X] : Type u
  | /-- Formal constant length-0 unit path at `x`. -/ unit (x : X)
  | /-- Continuous unit-interval path `f : C(unitInterval, X)`. -/ path (f : C(unitInterval, X))

namespace FormalContPath

section Basic

variable {X : Type u} [TopologicalSpace X]

/-- Source point of a formal continuous path. -/
@[expose] def src : FormalContPath X → X
  | .unit x => x
  | .path f => f 0

/-- Target point of a formal continuous path. -/
@[expose] def tgt : FormalContPath X → X
  | .unit x => x
  | .path f => f 1

@[simp] theorem src_unit (x : X) : src (.unit x) = x := by rfl
@[simp] theorem tgt_unit (x : X) : tgt (.unit x) = x := by rfl
@[simp] theorem src_path (f : C(unitInterval, X)) : src (.path f) = f 0 := by rfl
@[simp] theorem tgt_path (f : C(unitInterval, X)) : tgt (.path f) = f 1 := by rfl
theorem unit_injective : Function.Injective (unit (X := X)) := fun _ _ h ↦ congrArg src h

/-- Concatenation of composable formal continuous paths `tgt p = src q`. -/
@[expose] noncomputable def comp : (p q : FormalContPath X) → tgt p = src q → FormalContPath X
  | .unit x, .unit _, _ => .unit x
  | .unit _, .path g, _ => .path g
  | .path f, .unit _, _ => .path f
  | .path f, .path g, h => .path (contConcat f g h)

@[simp]
theorem src_comp (p q : FormalContPath X) (h : tgt p = src q) : src (comp p q h) = src p := by
  cases p <;> cases q <;> first | rfl | exact h.symm | exact contConcat_apply_zero _ _ h

@[simp]
theorem tgt_comp (p q : FormalContPath X) (h : tgt p = src q) : tgt (comp p q h) = tgt q := by
  cases p <;> cases q <;> first | rfl | exact h | exact contConcat_apply_one _ _ h

theorem comp_unit_left (p : FormalContPath X) : comp (.unit (src p)) p rfl = p := by
  cases p <;> rfl
theorem comp_unit_right (p : FormalContPath X) : comp p (.unit (tgt p)) rfl = p := by
  cases p <;> rfl

/-- Multimagma structure on `FormalContPath X`. -/
noncomputable instance instMultimagma : Multimagma (FormalContPath X) where
  mcomp p q := {r | ∃ h : tgt p = src q, r = comp p q h}

@[simp] theorem mem_mcomp_iff {p q r : FormalContPath X} :
    r ∈ mcomp p q ↔ ∃ h : tgt p = src q, r = comp p q h := by rfl

/-- Partiality (`|p ⊙ q| ≤ 1`) of composition on `FormalContPath X`. -/
theorem isPartialOp : IsPartialOp (FormalContPath X) := by
  rw [isPartialOp_iff]; intro p q a ha b hb
  rcases mem_mcomp_iff.mp ha with ⟨_, rfl⟩; rcases mem_mcomp_iff.mp hb with ⟨_, rfl⟩; rfl

/-- $\ell r$-multimagma structure on `FormalContPath X`. -/
noncomputable instance instLRMultimagma : LRMultimagma (FormalContPath X) where
  leftMap p := .unit (src p)
  rightMap p := .unit (tgt p)
  defined_imp_right_eq_left p q h := by
    rcases defined_iff.mp h with ⟨_, hz⟩; exact congrArg unit (mem_mcomp_iff.mp hz).1
  leftMap_mcomp_self p := by
    ext r; simp only [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.trans (comp_unit_left p),
      fun hr ↦ ⟨rfl, hr.trans (comp_unit_left p).symm⟩⟩
  self_mcomp_rightMap p := by
    ext r; simp only [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.trans (comp_unit_right p),
      fun hr ↦ ⟨rfl, hr.trans (comp_unit_right p).symm⟩⟩

@[simp] theorem leftMap_eq (p : FormalContPath X) : leftMap p = .unit (src p) := by rfl
@[simp] theorem rightMap_eq (p : FormalContPath X) : rightMap p = .unit (tgt p) := by rfl

theorem mem_leftUnits_iff {p : FormalContPath X} :
    p ∈ leftUnits (FormalContPath X) ↔ ∃ x : X, p = .unit x := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_eq]
  exact ⟨fun h ↦ ⟨src p, h.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩

theorem leftUnits_eq : leftUnits (FormalContPath X) = Set.range unit := by
  ext p; exact mem_leftUnits_iff.trans (by simp [eq_comm])

/-- `FormalContPath X` is $\ell r$-local (`IsLRLocal`). -/
theorem isLRLocal : IsLRLocal (FormalContPath X) := by
  rw [isLRLocal_iff]; intro p q hpq
  have hts : tgt p = src q := unit_injective hpq
  exact defined_iff.mpr ⟨comp p q hts, mem_mcomp_iff.mpr ⟨hts, rfl⟩⟩

theorem leftMap_of_mem_mcomp {p q r : FormalContPath X} (hr : r ∈ mcomp p q) :
    leftMap r = leftMap p := by
  rcases mem_mcomp_iff.mp hr with ⟨hts, rfl⟩; simp [src_comp p q hts]

theorem rightMap_of_mem_mcomp {p q r : FormalContPath X} (hr : r ∈ mcomp p q) :
    rightMap r = rightMap q := by
  rcases mem_mcomp_iff.mp hr with ⟨hts, rfl⟩; simp [tgt_comp p q hts]

end Basic
end FormalContPath

/-- Non-associativity of `FormalContPath ℝ`, `PowQuantale (FormalContPath ℝ)`, and
`Conv (FormalContPath ℝ) BoolQuantale`. -/
theorem formalContPath_not_assoc :
    ¬Hyperop.IsAssoc (mcomp (X := FormalContPath ℝ)) ∧
      (∃ A B C : PowQuantale (FormalContPath ℝ), (A * B) * C ≠ A * (B * C)) ∧
      (∃ f g h : Conv (FormalContPath ℝ) BoolQuantale, (f * g) * h ≠ f * (g * h)) := by
  let f : C(unitInterval, ℝ) := idUnitRealPath
  let g : C(unitInterval, ℝ) := constOneRealPath
  let fp : FormalContPath ℝ := .path f
  let gp : FormalContPath ℝ := .path g
  have hfg : f 1 = g 0 := by simp [f, g, idUnitRealPath, constOneRealPath]
  have hgg : g 1 = g 0 := by simp [g, constOneRealPath]
  have hfgk : (contConcat f g hfg) 1 = g 0 := by simp [hgg]
  have hfgk' : f 1 = (contConcat g g hgg) 0 := by simp [hfg]
  let lhs : FormalContPath ℝ := .path (contConcat (contConcat f g hfg) g hfgk)
  let rhs : FormalContPath ℝ := .path (contConcat f (contConcat g g hgg) hfgk')
  have hne : lhs ≠ rhs := by
    intro heq
    have hval := congrArg (fun p : FormalContPath ℝ ↦ match p with
      | .unit x => x
      | .path c => c ⟨3 / 8, by norm_num, by norm_num⟩) heq
    have hlhs : (match lhs with
        | .unit x => x
        | .path c => c ⟨3 / 8, by norm_num, by norm_num⟩) = 1 := by
      dsimp [lhs]
      rw [contConcat_apply_le hfgk (by norm_num), contConcat_apply_ge hfg (by norm_num)]; rfl
    have hrhs : (match rhs with
        | .unit x => x
        | .path c => c ⟨3 / 8, by norm_num, by norm_num⟩) = 3 / 4 := by
      dsimp [rhs]
      rw [contConcat_apply_le]; · dsimp [f, idUnitRealPath]; norm_num
      · norm_num
    rw [hlhs, hrhs] at hval; norm_num at hval
  have hlhs_pow : lhs ∈ ((PowQuantale.ofSet {fp} * PowQuantale.ofSet {gp}) *
      PowQuantale.ofSet {gp}).toSet := by
    simp only [PowQuantale.toSet_mul, mem_mcompSet_iff, Set.mem_singleton_iff,
      FormalContPath.mem_mcomp_iff]
    exact ⟨.path (contConcat f g hfg), ⟨fp, rfl, gp, rfl, hfg, rfl⟩, gp, rfl, hfgk, rfl⟩
  have hlhs_not_pow : lhs ∉ (PowQuantale.ofSet {fp} *
      (PowQuantale.ofSet {gp} * PowQuantale.ofSet {gp})).toSet := by
    simp only [PowQuantale.toSet_mul, mem_mcompSet_iff, Set.mem_singleton_iff,
      FormalContPath.mem_mcomp_iff]
    rintro ⟨_, rfl, _, ⟨_, rfl, _, rfl, _, rfl⟩, _, hlhs'⟩
    exact hne hlhs'
  refine ⟨fun hassoc ↦ ?_,
    ⟨PowQuantale.ofSet {fp}, PowQuantale.ofSet {gp}, PowQuantale.ofSet {gp},
      fun heq ↦ hlhs_not_pow (heq ▸ hlhs_pow)⟩,
    ⟨Conv.delta fp, Conv.delta gp, Conv.delta gp, fun heq ↦ ?_⟩⟩
  · have hlhs_mem :
        lhs ∈ Hyperop.hopRight (mcomp (X := FormalContPath ℝ)) (mcomp fp gp) gp :=
      Hyperop.mem_hopRight_iff.mpr
        ⟨.path (contConcat f g hfg), FormalContPath.mem_mcomp_iff.mpr ⟨hfg, rfl⟩,
          FormalContPath.mem_mcomp_iff.mpr ⟨hfgk, rfl⟩⟩
    rw [hassoc] at hlhs_mem
    rcases Hyperop.mem_hopLeft_iff.mp hlhs_mem with ⟨w, hw, hlw⟩
    rcases FormalContPath.mem_mcomp_iff.mp hw with ⟨_, rfl⟩
    rcases FormalContPath.mem_mcomp_iff.mp hlw with ⟨_, heq⟩
    exact hne heq
  · have hdelta (x : FormalContPath ℝ) :
        powQuantaleEquivConvBool (PowQuantale.ofSet {x}) = Conv.delta x := by
      ext y; simp [Conv.delta_apply, eq_comm]
    have he_pow : PowQuantale.ofSet {fp} * PowQuantale.ofSet {gp} * PowQuantale.ofSet {gp} =
        PowQuantale.ofSet {fp} * (PowQuantale.ofSet {gp} * PowQuantale.ofSet {gp}) := by
      apply powQuantaleEquivConvBool.injective
      simpa only [powQuantaleEquivConvBool_mul, hdelta] using heq
    exact hlhs_not_pow (he_pow ▸ hlhs_pow)

/-- Full domain locality `powDom (A * powDom B) = powDom (A * B)` holds on
`PowQuantale (FormalContPath X)` despite non-associativity. -/
theorem formalContPath_powDom_locality {X : Type u} [TopologicalSpace X]
    (A B : PowQuantale (FormalContPath X)) :
    PowQuantale.powDom (A * PowQuantale.powDom B) = PowQuantale.powDom (A * B) := by
  apply PowQuantale.ext; ext e
  simp only [PowQuantale.toSet_powDom, PowQuantale.toSet_mul, mem_leftImage_iff, mem_mcompSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨a, ha, u, ⟨b, hb, rfl⟩, hza⟩, rfl⟩
    have hdef : Defined a b := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hza⟩)).trans
        (leftMap_idem b))
    rcases defined_iff.mp hdef with ⟨z', hz'⟩
    have hlz' : leftMap z' = leftMap z :=
      (FormalContPath.leftMap_of_mem_mcomp hz').trans
        (FormalContPath.leftMap_of_mem_mcomp hza).symm
    exact ⟨z', ⟨a, ha, b, hb, hz'⟩, hlz'⟩
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    have hdef : Defined a (leftMap b) := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hzab⟩)).trans
        (leftMap_idem b).symm)
    rcases defined_iff.mp hdef with ⟨z', hz'⟩
    have hlz' : leftMap z' = leftMap z :=
      (FormalContPath.leftMap_of_mem_mcomp hz').trans
        (FormalContPath.leftMap_of_mem_mcomp hzab).symm
    exact ⟨z', ⟨a, ha, leftMap b, ⟨b, hb, rfl⟩, hz'⟩, hlz'⟩

/-- Full codomain locality `powCod (powCod A * B) = powCod (A * B)` holds on
`PowQuantale (FormalContPath X)` despite non-associativity. -/
theorem formalContPath_powCod_locality {X : Type u} [TopologicalSpace X]
    (A B : PowQuantale (FormalContPath X)) :
    PowQuantale.powCod (PowQuantale.powCod A * B) = PowQuantale.powCod (A * B) := by
  apply PowQuantale.ext; ext e
  simp only [PowQuantale.toSet_powCod, PowQuantale.toSet_mul, mem_rightImage_iff, mem_mcompSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨u, ⟨a, ha, rfl⟩, b, hb, hzb⟩, rfl⟩
    have hdef : Defined a b := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((rightMap_idem a).symm.trans
        (LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hzb⟩)))
    rcases defined_iff.mp hdef with ⟨z', hz'⟩
    have hrz' : rightMap z' = rightMap z :=
      (FormalContPath.rightMap_of_mem_mcomp hz').trans
        (FormalContPath.rightMap_of_mem_mcomp hzb).symm
    exact ⟨z', ⟨a, ha, b, hb, hz'⟩, hrz'⟩
  · rintro ⟨z, ⟨a, ha, b, hb, hzab⟩, rfl⟩
    have hdef : Defined (rightMap a) b := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((rightMap_idem a).trans
        (LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hzab⟩)))
    rcases defined_iff.mp hdef with ⟨z', hz'⟩
    have hrz' : rightMap z' = rightMap z :=
      (FormalContPath.rightMap_of_mem_mcomp hz').trans
        (FormalContPath.rightMap_of_mem_mcomp hzab).symm
    exact ⟨z', ⟨rightMap a, ⟨a, ha, rfl⟩, b, hb, hz'⟩, hrz'⟩

/-- Full domain locality `dom (f * dom g) = dom (f * g)` holds on `Conv (FormalContPath X) Q`
for every modal quantale `Q` despite non-associativity. -/
theorem formalContPath_convDom_locality {X : Type u} [TopologicalSpace X]
    {Q : Type v} [CompleteLattice Q] [ModalQuantale Q]
    (f g : Conv (FormalContPath X) Q) :
    ModalPrequantale.dom (f * ModalPrequantale.dom g) = ModalPrequantale.dom (f * g) := by
  ext e; rw [Conv.dom_apply, Conv.dom_apply]; apply le_antisymm
  · refine iSup₂_le fun x hxe ↦ ?_; rw [Conv.mul_apply]
    simp only [Conv.dom_apply, NonUnitalPrequantale.mul_iSup_distrib, ModalPrequantale.dom_iSup]
    refine iSup₂_le fun y u ↦ iSup_le fun hxyu ↦ iSup₂_le fun z hzu ↦ ?_; subst hzu
    have hdef : Defined y z := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨x, hxyu⟩)).trans (leftMap_idem z))
    rcases defined_iff.mp hdef with ⟨w, hwyz⟩
    have hwe : leftMap w = e := (FormalContPath.leftMap_of_mem_mcomp hwyz).trans
      ((FormalContPath.leftMap_of_mem_mcomp hxyu).symm.trans hxe)
    rw [ModalQuantale.dom_locality]
    refine le_iSup₂_of_le w hwe (ModalPrequantale.dom_mono ?_)
    rw [Conv.mul_apply]; exact le_iSup₂_of_le y z (le_iSup_of_le hwyz le_rfl)
  · refine iSup₂_le fun w hwe ↦ ?_; rw [Conv.mul_apply, ModalPrequantale.dom_iSup]
    refine iSup_le fun y ↦ ?_; rw [ModalPrequantale.dom_iSup]
    refine iSup_le fun z ↦ ?_; rw [ModalPrequantale.dom_iSup]; refine iSup_le fun hwyz ↦ ?_
    have hdef : Defined y (leftMap z) := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨w, hwyz⟩)).trans
        (leftMap_idem z).symm)
    rcases defined_iff.mp hdef with ⟨x, hxyu⟩
    have hxe : leftMap x = e := (FormalContPath.leftMap_of_mem_mcomp hxyu).trans
      ((FormalContPath.leftMap_of_mem_mcomp hwyz).symm.trans hwe)
    rw [← ModalQuantale.dom_locality]
    refine le_iSup₂_of_le x hxe (ModalPrequantale.dom_mono ?_); rw [Conv.mul_apply]
    refine le_iSup₂_of_le y (leftMap z) (le_iSup_of_le hxyu ?_)
    refine NonUnitalPrequantale.mul_mono_right (f y) ?_
    rw [Conv.dom_apply]; exact le_iSup₂_of_le z rfl le_rfl

/-- Full codomain locality `cod (cod f * g) = cod (f * g)` holds on `Conv (FormalContPath X) Q`
for every modal quantale `Q` despite non-associativity. -/
theorem formalContPath_convCod_locality {X : Type u} [TopologicalSpace X]
    {Q : Type v} [CompleteLattice Q] [ModalQuantale Q]
    (f g : Conv (FormalContPath X) Q) :
    ModalPrequantale.cod (ModalPrequantale.cod f * g) = ModalPrequantale.cod (f * g) := by
  ext e; rw [Conv.cod_apply, Conv.cod_apply]; apply le_antisymm
  · refine iSup₂_le fun x hxe ↦ ?_; rw [Conv.mul_apply]
    simp only [Conv.cod_apply, NonUnitalPrequantale.iSup_mul_distrib, ModalPrequantale.cod_iSup]
    refine iSup₂_le fun u z ↦ iSup_le fun hxuz ↦ iSup₂_le fun y hyu ↦ ?_; subst hyu
    have hdef : Defined y z := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((rightMap_idem y).symm.trans
        (LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨x, hxuz⟩)))
    rcases defined_iff.mp hdef with ⟨w, hwyz⟩
    have hwe : rightMap w = e := (FormalContPath.rightMap_of_mem_mcomp hwyz).trans
      ((FormalContPath.rightMap_of_mem_mcomp hxuz).symm.trans hxe)
    rw [ModalQuantale.cod_locality]
    refine le_iSup₂_of_le w hwe (ModalPrequantale.cod_mono ?_)
    rw [Conv.mul_apply]; exact le_iSup₂_of_le y z (le_iSup_of_le hwyz le_rfl)
  · refine iSup₂_le fun w hwe ↦ ?_; rw [Conv.mul_apply, ModalPrequantale.cod_iSup]
    refine iSup_le fun y ↦ ?_; rw [ModalPrequantale.cod_iSup]
    refine iSup_le fun z ↦ ?_; rw [ModalPrequantale.cod_iSup]; refine iSup_le fun hwyz ↦ ?_
    have hdef : Defined (rightMap y) z := isLRLocal_iff.mp FormalContPath.isLRLocal
      ((rightMap_idem y).trans
        (LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨w, hwyz⟩)))
    rcases defined_iff.mp hdef with ⟨x, hxuz⟩
    have hxe : rightMap x = e := (FormalContPath.rightMap_of_mem_mcomp hxuz).trans
      ((FormalContPath.rightMap_of_mem_mcomp hwyz).symm.trans hwe)
    rw [← ModalQuantale.cod_locality]
    refine le_iSup₂_of_le x hxe (ModalPrequantale.cod_mono ?_); rw [Conv.mul_apply]
    refine le_iSup₂_of_le (rightMap y) z (le_iSup_of_le hxuz ?_)
    refine NonUnitalPrequantale.mul_mono_left ?_ (g z)
    rw [Conv.cod_apply]; exact le_iSup₂_of_le y rfl le_rfl

/-! ### 2. Homotopy Path Category `PathCatHomotopy X` (`L2275–2277`) -/

/-- Path-homotopy category carrier on `X`, wrapping `(src, tgt, path : Path.Homotopic.Quotient)`. -/
structure PathCatHomotopy (X : Type u) [TopologicalSpace X] : Type u where
  /-- Source point. -/ src : X
  /-- Target point. -/ tgt : X
  /-- Homotopy class of paths from `src` to `tgt`. -/ path : Path.Homotopic.Quotient src tgt

namespace PathCatHomotopy

variable {X : Type u} [TopologicalSpace X]

/-- Extensionality for `PathCatHomotopy X`. -/
@[ext]
theorem ext {p q : PathCatHomotopy X} (hs : p.src = q.src) (ht : p.tgt = q.tgt)
    (hp : HEq p.path q.path) : p = q := by
  rcases p with ⟨s₁, t₁, p₁⟩; rcases q with ⟨s₂, t₂, p₂⟩
  dsimp at hs ht hp; subst hs; subst ht; cases hp; rfl

/-- Identity (constant) homotopy class at `x`. -/
def idPath (x : X) : PathCatHomotopy X := ⟨x, x, Path.Homotopic.Quotient.refl x⟩

@[simp] theorem src_idPath (x : X) : (idPath x).src = x := by rfl
@[simp] theorem tgt_idPath (x : X) : (idPath x).tgt = x := by rfl

theorem idPath_injective : Function.Injective (idPath (X := X)) :=
  fun _ _ h ↦ congrArg src h

/-- Concatenation of composable path-homotopy classes `p.tgt = q.src`. -/
noncomputable def join (p q : PathCatHomotopy X) (h : p.tgt = q.src) : PathCatHomotopy X :=
  ⟨p.src, q.tgt, p.path.trans (q.path.cast h rfl)⟩

@[simp] theorem src_join (p q : PathCatHomotopy X) (h : p.tgt = q.src) :
    (join p q h).src = p.src := by rfl
@[simp] theorem tgt_join (p q : PathCatHomotopy X) (h : p.tgt = q.src) :
    (join p q h).tgt = q.tgt := by rfl

theorem join_idPath_left (p : PathCatHomotopy X) :
    join (idPath p.src) p (tgt_idPath p.src) = p := by
  rcases p with ⟨s, t, γ⟩
  exact ext rfl rfl (heq_of_eq (by simp [join, idPath, Path.Homotopic.Quotient.cast_rfl_rfl]))

theorem join_idPath_right (p : PathCatHomotopy X) :
    join p (idPath p.tgt) (src_idPath p.tgt).symm = p := by
  rcases p with ⟨s, t, γ⟩
  exact ext rfl rfl (heq_of_eq (by simp [join, idPath, Path.Homotopic.Quotient.cast_rfl_rfl]))

/-- Small-category operations on `PathCatHomotopy X`. -/
@[expose] noncomputable def catOps : CatOps (PathCatHomotopy X) X where
  src := src; tgt := tgt; id := idPath; comp := join
  src_id := src_idPath; tgt_id := tgt_idPath
  comp_id_left := join_idPath_left; comp_id_right := join_idPath_right
  src_comp := src_join; tgt_comp := tgt_join
  comp_assoc p q r hpq hqr := by
    rcases p with ⟨a, b, p'⟩; rcases q with ⟨c, d, q'⟩; rcases r with ⟨e, f, r'⟩
    dsimp at hpq hqr; subst hpq; subst hqr
    exact ext rfl rfl (heq_of_eq (by
      simp [join, Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]))

/-- Multimagma structure on `PathCatHomotopy X`. -/
noncomputable instance instMultimagma : Multimagma (PathCatHomotopy X) where
  mcomp := catMcomp catOps
@[simp] theorem mem_mcomp_iff {p q r : PathCatHomotopy X} :
    r ∈ mcomp p q ↔ ∃ h : p.tgt = q.src, r = join p q h := by rfl
/-- Partiality of homotopy path concatenation. -/
theorem isPartialOp : IsPartialOp (PathCatHomotopy X) := cat_isPartialOp catOps rfl
/-- $\ell r$-multimagma structure on `PathCatHomotopy X`. -/
noncomputable instance instLRMultimagma : LRMultimagma (PathCatHomotopy X) where
  leftMap p := idPath p.src; rightMap p := idPath p.tgt
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `PathCatHomotopy X`. -/
noncomputable instance instMultisemigroup : Multisemigroup (PathCatHomotopy X) :=
  ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `PathCatHomotopy X`. -/
noncomputable instance instLRMultisemigroup : LRMultisemigroup (PathCatHomotopy X) := {}
/-- Local $\ell r$-multisemigroup structure on `PathCatHomotopy X`. -/
noncomputable instance instLocalLRMultisemigroup : LocalLRMultisemigroup (PathCatHomotopy X) :=
  ⟨cat_lr_local catOps rfl rfl rfl idPath_injective⟩
@[simp] theorem leftMap_eq (p : PathCatHomotopy X) : leftMap p = idPath p.src := by rfl
@[simp] theorem rightMap_eq (p : PathCatHomotopy X) : rightMap p = idPath p.tgt := by rfl

theorem mem_leftUnits_iff {p : PathCatHomotopy X} :
    p ∈ leftUnits (PathCatHomotopy X) ↔ ∃ x : X, p = idPath x := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_eq]
  exact ⟨fun h ↦ ⟨p.src, h.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩
theorem leftUnits_eq : leftUnits (PathCatHomotopy X) = Set.range idPath := by
  ext p; exact mem_leftUnits_iff.trans (by simp [eq_comm])

end PathCatHomotopy

/-! ### 3. Reparametrisation Traces `PathTrace X` (`L2277–2286`) -/

/-- A continuous reparametrisation map `φ : C(unitInterval, unitInterval)` is monotone and
surjective. -/
def IsReparamMap (φ : C(unitInterval, unitInterval)) : Prop :=
  Monotone φ ∧ Function.Surjective φ
theorem isReparamMap_def (φ : C(unitInterval, unitInterval)) :
    IsReparamMap φ = (Monotone φ ∧ Function.Surjective φ) := by rfl
@[simp] theorem isReparamMap_iff {φ : C(unitInterval, unitInterval)} :
    IsReparamMap φ ↔ Monotone φ ∧ Function.Surjective φ := by rfl

theorem IsReparamMap.zero {φ : C(unitInterval, unitInterval)} (hφ : IsReparamMap φ) : φ 0 = 0 := by
  obtain ⟨t, ht⟩ := hφ.2 0; have hle : φ 0 ≤ φ t := hφ.1 unitInterval.nonneg'
  rw [ht] at hle; exact le_antisymm hle unitInterval.nonneg'
theorem IsReparamMap.one {φ : C(unitInterval, unitInterval)} (hφ : IsReparamMap φ) : φ 1 = 1 := by
  obtain ⟨t, ht⟩ := hφ.2 1; have hle : φ t ≤ φ 1 := hφ.1 unitInterval.le_one'
  rw [ht] at hle; exact le_antisymm unitInterval.le_one' hle
theorem IsReparamMap.id : IsReparamMap (ContinuousMap.id unitInterval) :=
  ⟨monotone_id, Function.surjective_id⟩
theorem IsReparamMap.comp {φ ψ : C(unitInterval, unitInterval)} (hφ : IsReparamMap φ)
    (hψ : IsReparamMap ψ) : IsReparamMap (φ.comp ψ) := ⟨hφ.1.comp hψ.1, hφ.2.comp hψ.2⟩

/-- One-step reparametrisation relation on `C(unitInterval, X)`: there exist `h` and surjective
monotone maps `φ, ψ : C(unitInterval, unitInterval)` with `f = h ∘ φ` and `g = h ∘ ψ`. -/
def ReparamStep (X : Type u) [TopologicalSpace X] (f g : C(unitInterval, X)) : Prop :=
  ∃ (h : C(unitInterval, X)) (φ ψ : C(unitInterval, unitInterval)),
    IsReparamMap φ ∧ IsReparamMap ψ ∧ f = h.comp φ ∧ g = h.comp ψ
theorem reparamStep_def {X : Type u} [TopologicalSpace X] (f g : C(unitInterval, X)) :
    ReparamStep X f g =
      (∃ (h : C(unitInterval, X)) (φ ψ : C(unitInterval, unitInterval)),
        IsReparamMap φ ∧ IsReparamMap ψ ∧ f = h.comp φ ∧ g = h.comp ψ) := by rfl
theorem reparamStep_iff {X : Type u} [TopologicalSpace X] {f g : C(unitInterval, X)} :
    ReparamStep X f g ↔
      ∃ (h : C(unitInterval, X)) (φ ψ : C(unitInterval, unitInterval)),
        IsReparamMap φ ∧ IsReparamMap ψ ∧ f = h.comp φ ∧ g = h.comp ψ := by rfl

/-- Reparametrisation equivalence setoid on `C(unitInterval, X)`, generated by `ReparamStep X`. -/
def reparamEqv (X : Type u) [TopologicalSpace X] : Setoid C(unitInterval, X) :=
  Relation.EqvGen.setoid (ReparamStep X)

/-- Continuous trace space `PathTrace X`: continuous paths modulo reparametrisation equivalence. -/
@[expose] def PathTrace (X : Type u) [TopologicalSpace X] : Type u := Quotient (reparamEqv X)

section ReparamSoundness
variable {X : Type u} [TopologicalSpace X]

theorem src_eq_of_eqv {f g : C(unitInterval, X)} (h : (reparamEqv X).r f g) : f 0 = g 0 := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨k, φ, ψ, hφ, hψ, rfl, rfl⟩
    simp [ContinuousMap.comp_apply, hφ.zero, hψ.zero]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tgt_eq_of_eqv {f g : C(unitInterval, X)} (h : (reparamEqv X).r f g) : f 1 = g 1 := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with ⟨k, φ, ψ, hφ, hψ, rfl, rfl⟩
    simp [ContinuousMap.comp_apply, hφ.one, hψ.one]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Continuous monotone rescaling `t ↦ t / 2` mapping `[0, 1]` onto `[0, 1 / 2]`. -/
noncomputable def lowerHalf : C(unitInterval, unitInterval) where
  toFun t := ⟨(t : ℝ) / 2,
    ⟨by linarith [unitInterval.nonneg t], by linarith [unitInterval.le_one t]⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.div_const 2) _

/-- Continuous monotone rescaling `t ↦ (1 + t) / 2` mapping `[0, 1]` onto `[1 / 2, 1]`. -/
noncomputable def upperHalf : C(unitInterval, unitInterval) where
  toFun t := ⟨(1 + (t : ℝ)) / 2,
    ⟨by linarith [unitInterval.nonneg t], by linarith [unitInterval.le_one t]⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _

@[simp] theorem lowerHalf_coe (t : unitInterval) : (lowerHalf t : ℝ) = (t : ℝ) / 2 := by rfl
@[simp] theorem upperHalf_coe (t : unitInterval) : (upperHalf t : ℝ) = (1 + (t : ℝ)) / 2 := by rfl
@[simp] theorem lowerHalf_zero : lowerHalf 0 = 0 := by ext; simp
@[simp] theorem upperHalf_one : upperHalf 1 = 1 := by ext; simp
theorem lowerHalf_one_eq_upperHalf_zero : lowerHalf 1 = upperHalf 0 := by ext; simp

theorem monotone_lowerHalf : Monotone lowerHalf := fun _ _ hab ↦
  Subtype.coe_le_coe.mp (by simp only [lowerHalf_coe]; linarith [Subtype.coe_le_coe.mpr hab])
theorem monotone_upperHalf : Monotone upperHalf := fun _ _ hab ↦
  Subtype.coe_le_coe.mp (by simp only [upperHalf_coe]; linarith [Subtype.coe_le_coe.mpr hab])
private lemma monotone_comp {f g : C(unitInterval, unitInterval)} (hf : Monotone f)
    (hg : Monotone g) : Monotone (f.comp g) := fun _ _ h ↦ hf (hg h)

theorem monotone_contConcat {f g : C(unitInterval, unitInterval)} (hf : Monotone f)
    (hg : Monotone g) (h : f 1 = g 0) : Monotone (contConcat f g h) := by
  intro a b hab
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · by_cases hb : (b : ℝ) ≤ 1 / 2
    · rw [contConcat_apply_le h ha, contConcat_apply_le h hb]
      exact hf (Subtype.coe_le_coe.mp
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hab) (by norm_num)))
    · rw [contConcat_apply_le h ha, contConcat_apply_ge h (le_of_not_ge hb)]
      exact (hf unitInterval.le_one').trans (h.symm ▸ hg unitInterval.nonneg')
  · have hb : 1 / 2 ≤ (b : ℝ) := le_trans (le_of_not_ge ha) (Subtype.coe_le_coe.mpr hab)
    rw [contConcat_apply_ge h (le_of_not_ge ha), contConcat_apply_ge h hb]
    exact hg (Subtype.coe_le_coe.mp
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hab) (by norm_num)) 1))

theorem surjective_of_zero_one (φ : C(unitInterval, unitInterval))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Function.Surjective φ := by
  intro y
  have himg := isPreconnected_univ.intermediate_value
    (Set.mem_univ (0 : unitInterval)) (Set.mem_univ 1) φ.continuous.continuousOn
  have hy : y ∈ Set.Icc (φ 0) (φ 1) := by
    rw [h0, h1]; exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rcases himg hy with ⟨x, _, hx⟩; exact ⟨x, hx⟩

theorem isReparamMap_contConcat {φ ψ : C(unitInterval, unitInterval)}
    (hφm : Monotone φ) (hψm : Monotone ψ) (h : φ 1 = ψ 0)
    (hφ0 : φ 0 = 0) (hψ1 : ψ 1 = 1) : IsReparamMap (contConcat φ ψ h) :=
  ⟨monotone_contConcat hφm hψm h, surjective_of_zero_one _ (by simp [hφ0]) (by simp [hψ1])⟩

/-- Lift a left-hand reparametrisation `φ` across midpoint concatenation `contConcat`. -/
noncomputable def concatLeftReparam (φ : C(unitInterval, unitInterval)) (hφ1 : φ 1 = 1) :
    C(unitInterval, unitInterval) :=
  contConcat (lowerHalf.comp φ) upperHalf
    (by simp [ContinuousMap.comp_apply, hφ1, lowerHalf_one_eq_upperHalf_zero])

/-- Lift a right-hand reparametrisation `ψ` across midpoint concatenation `contConcat`. -/
noncomputable def concatRightReparam (ψ : C(unitInterval, unitInterval)) (hψ0 : ψ 0 = 0) :
    C(unitInterval, unitInterval) :=
  contConcat lowerHalf (upperHalf.comp ψ)
    (by simp [ContinuousMap.comp_apply, hψ0, lowerHalf_one_eq_upperHalf_zero])

theorem isReparamMap_concatLeftReparam {φ : C(unitInterval, unitInterval)} (hφ : IsReparamMap φ) :
    IsReparamMap (concatLeftReparam φ hφ.one) :=
  isReparamMap_contConcat (monotone_comp monotone_lowerHalf hφ.1) monotone_upperHalf _
    (by simp [hφ.zero]) (by simp)

theorem isReparamMap_concatRightReparam {ψ : C(unitInterval, unitInterval)} (hψ : IsReparamMap ψ) :
    IsReparamMap (concatRightReparam ψ hψ.zero) :=
  isReparamMap_contConcat monotone_lowerHalf (monotone_comp monotone_upperHalf hψ.1) _
    (by simp) (by simp [hψ.one])

theorem contConcat_comp_concatLeftReparam (f g : C(unitInterval, X)) (h : f 1 = g 0)
    (φ : C(unitInterval, unitInterval)) (hφ1 : φ 1 = 1) :
    (contConcat f g h).comp (concatLeftReparam φ hφ1) =
      contConcat (f.comp φ) g (by simp [ContinuousMap.comp_apply, hφ1, h]) := by
  ext t; rw [ContinuousMap.comp_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · let u : unitInterval := ⟨2 * (t : ℝ),
      (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨unitInterval.nonneg t, ht⟩⟩
    have hl : (concatLeftReparam φ hφ1 t : ℝ) = (φ u : ℝ) / 2 := by
      rw [concatLeftReparam, contConcat_apply_le _ ht]; rfl
    have hle : (concatLeftReparam φ hφ1 t : ℝ) ≤ 1 / 2 := by
      rw [hl]; linarith [unitInterval.le_one (φ u)]
    rw [contConcat_apply_le h hle, contConcat_apply_le _ ht, ContinuousMap.comp_apply]
    exact congrArg f (Subtype.ext (by dsimp; rw [hl]; ring))
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    have hu : (concatLeftReparam φ hφ1 t : ℝ) = (t : ℝ) := by
      rw [concatLeftReparam, contConcat_apply_ge _ ht']; simp
    have hge : 1 / 2 ≤ (concatLeftReparam φ hφ1 t : ℝ) := by rw [hu]; exact ht'
    rw [contConcat_apply_ge h hge, contConcat_apply_ge _ ht']
    exact congrArg g (Subtype.ext (by dsimp; rw [hu]))

theorem contConcat_comp_concatRightReparam (f g : C(unitInterval, X)) (h : f 1 = g 0)
    (ψ : C(unitInterval, unitInterval)) (hψ0 : ψ 0 = 0) :
    (contConcat f g h).comp (concatRightReparam ψ hψ0) =
      contConcat f (g.comp ψ) (by simp [ContinuousMap.comp_apply, hψ0, h]) := by
  ext t; rw [ContinuousMap.comp_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hl : (concatRightReparam ψ hψ0 t : ℝ) = (t : ℝ) := by
      rw [concatRightReparam, contConcat_apply_le _ ht]; simp
    have hle : (concatRightReparam ψ hψ0 t : ℝ) ≤ 1 / 2 := by rw [hl]; exact ht
    rw [contConcat_apply_le h hle, contConcat_apply_le _ ht]
    exact congrArg f (Subtype.ext (by dsimp; rw [hl]))
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    let u : unitInterval := ⟨2 * (t : ℝ) - 1,
      unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht', unitInterval.le_one t⟩⟩
    have hu : (concatRightReparam ψ hψ0 t : ℝ) = (1 + (ψ u : ℝ)) / 2 := by
      rw [concatRightReparam, contConcat_apply_ge _ ht']; rfl
    have hge : 1 / 2 ≤ (concatRightReparam ψ hψ0 t : ℝ) := by
      rw [hu]; linarith [unitInterval.nonneg (ψ u)]
    rw [contConcat_apply_ge h hge, contConcat_apply_ge _ ht', ContinuousMap.comp_apply]
    exact congrArg g (Subtype.ext (by dsimp; rw [hu]; ring))

theorem reparamStep_contConcat_left {f₁ f₂ g : C(unitInterval, X)} (hf : ReparamStep X f₁ f₂)
    (h₁ : f₁ 1 = g 0) (h₂ : f₂ 1 = g 0) :
    ReparamStep X (contConcat f₁ g h₁) (contConcat f₂ g h₂) := by
  rcases hf with ⟨k, φ₁, φ₂, hφ₁, hφ₂, rfl, rfl⟩
  have hk : k 1 = g 0 := by simpa [ContinuousMap.comp_apply, hφ₁.one] using h₁
  exact ⟨contConcat k g hk, concatLeftReparam φ₁ hφ₁.one, concatLeftReparam φ₂ hφ₂.one,
    isReparamMap_concatLeftReparam hφ₁, isReparamMap_concatLeftReparam hφ₂,
    (contConcat_comp_concatLeftReparam k g hk φ₁ hφ₁.one).symm,
    (contConcat_comp_concatLeftReparam k g hk φ₂ hφ₂.one).symm⟩

theorem reparamStep_contConcat_right {f g₁ g₂ : C(unitInterval, X)} (hg : ReparamStep X g₁ g₂)
    (h₁ : f 1 = g₁ 0) (h₂ : f 1 = g₂ 0) :
    ReparamStep X (contConcat f g₁ h₁) (contConcat f g₂ h₂) := by
  rcases hg with ⟨k, ψ₁, ψ₂, hψ₁, hψ₂, rfl, rfl⟩
  have hk : f 1 = k 0 := by simpa [ContinuousMap.comp_apply, hψ₁.zero] using h₁
  exact ⟨contConcat f k hk, concatRightReparam ψ₁ hψ₁.zero, concatRightReparam ψ₂ hψ₂.zero,
    isReparamMap_concatRightReparam hψ₁, isReparamMap_concatRightReparam hψ₂,
    (contConcat_comp_concatRightReparam f k hk ψ₁ hψ₁.zero).symm,
    (contConcat_comp_concatRightReparam f k hk ψ₂ hψ₂.zero).symm⟩

theorem reparamEqv_contConcat_left {f₁ f₂ g : C(unitInterval, X)} (hf : (reparamEqv X).r f₁ f₂) :
    ∀ (h₁ : f₁ 1 = g 0) (h₂ : f₂ 1 = g 0),
      (reparamEqv X).r (contConcat f₁ g h₁) (contConcat f₂ g h₂) := by
  induction hf with
  | rel _ _ hstep =>
    exact fun h₁ h₂ ↦ Relation.EqvGen.rel _ _ (reparamStep_contConcat_left hstep h₁ h₂)
  | refl _ => exact fun _ _ ↦ Relation.EqvGen.refl _
  | symm _ _ _ ih => exact fun h₁ h₂ ↦ Relation.EqvGen.symm _ _ (ih h₂ h₁)
  | trans _ b _ hab _ ih₁ ih₂ =>
    intro h₁ h₂; have hb : b 1 = g 0 := (tgt_eq_of_eqv hab).symm.trans h₁
    exact Relation.EqvGen.trans _ _ _ (ih₁ h₁ hb) (ih₂ hb h₂)

theorem reparamEqv_contConcat_right {f g₁ g₂ : C(unitInterval, X)} (hg : (reparamEqv X).r g₁ g₂) :
    ∀ (h₁ : f 1 = g₁ 0) (h₂ : f 1 = g₂ 0),
      (reparamEqv X).r (contConcat f g₁ h₁) (contConcat f g₂ h₂) := by
  induction hg with
  | rel _ _ hstep =>
    exact fun h₁ h₂ ↦ Relation.EqvGen.rel _ _ (reparamStep_contConcat_right hstep h₁ h₂)
  | refl _ => exact fun _ _ ↦ Relation.EqvGen.refl _
  | symm _ _ _ ih => exact fun h₁ h₂ ↦ Relation.EqvGen.symm _ _ (ih h₂ h₁)
  | trans _ b _ hab _ ih₁ ih₂ =>
    intro h₁ h₂; have hb : f 1 = b 0 := h₁.trans (src_eq_of_eqv hab)
    exact Relation.EqvGen.trans _ _ _ (ih₁ h₁ hb) (ih₂ hb h₂)

theorem reparamEqv_contConcat {f₁ f₂ g₁ g₂ : C(unitInterval, X)}
    (hf : (reparamEqv X).r f₁ f₂) (hg : (reparamEqv X).r g₁ g₂)
    (h₁ : f₁ 1 = g₁ 0) (h₂ : f₂ 1 = g₂ 0) :
    (reparamEqv X).r (contConcat f₁ g₁ h₁) (contConcat f₂ g₂ h₂) := by
  have hm : f₂ 1 = g₁ 0 := (tgt_eq_of_eqv hf).symm.trans h₁
  exact Relation.EqvGen.trans _ _ _
    (reparamEqv_contConcat_left hf h₁ hm) (reparamEqv_contConcat_right hg hm h₂)

/-- Piecewise-linear reparametrisation witnessing associativity `(f · g) · k = (f · (g · k)) ∘ φ`
in one `ReparamStep`. -/
noncomputable def assocReparam : C(unitInterval, unitInterval) :=
  contConcat
    (contConcat lowerHalf (upperHalf.comp lowerHalf)
      (by simp [ContinuousMap.comp_apply, lowerHalf_one_eq_upperHalf_zero]))
    (upperHalf.comp upperHalf) (by ext; simp)

theorem isReparamMap_assocReparam : IsReparamMap assocReparam :=
  isReparamMap_contConcat
    (monotone_contConcat monotone_lowerHalf (monotone_comp monotone_upperHalf monotone_lowerHalf) _)
    (monotone_comp monotone_upperHalf monotone_upperHalf) _ (by simp) (by simp)

private theorem assocReparam_coe_le_quarter {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 4) :
    (assocReparam t : ℝ) = 2 * (t : ℝ) := by
  have ht2 : (t : ℝ) ≤ 1 / 2 := by linarith
  rw [assocReparam, contConcat_apply_le _ ht2, contConcat_apply_le _ (by dsimp; linarith)]; simp

private theorem assocReparam_coe_quarter_half {t : unitInterval} (ht1 : 1 / 4 ≤ (t : ℝ))
    (ht2 : (t : ℝ) ≤ 1 / 2) : (assocReparam t : ℝ) = (t : ℝ) + 1 / 4 := by
  rw [assocReparam, contConcat_apply_le _ ht2, contConcat_apply_ge _ (by dsimp; linarith)]
  simp [ContinuousMap.comp_apply]; ring

private theorem assocReparam_coe_ge_half {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    (assocReparam t : ℝ) = (1 + (t : ℝ)) / 2 := by
  rw [assocReparam, contConcat_apply_ge _ ht]; simp [ContinuousMap.comp_apply]

theorem contConcat_assoc_comp (f g k : C(unitInterval, X)) (hfg : f 1 = g 0) (hgk : g 1 = k 0) :
    contConcat (contConcat f g hfg) k (by simp [hgk]) =
      (contConcat f (contConcat g k hgk) (by simp [hfg])).comp assocReparam := by
  ext t; rw [ContinuousMap.comp_apply]
  by_cases ht2 : (t : ℝ) ≤ 1 / 2
  · by_cases ht1 : (t : ℝ) ≤ 1 / 4
    · have hcoe := assocReparam_coe_le_quarter ht1
      have hrle : (assocReparam t : ℝ) ≤ 1 / 2 := by rw [hcoe]; linarith
      rw [contConcat_apply_le _ ht2, contConcat_apply_le hfg (by dsimp; linarith),
        contConcat_apply_le _ hrle]
      exact congrArg f (Subtype.ext (by dsimp; rw [hcoe]))
    · have hcoe := assocReparam_coe_quarter_half (le_of_not_ge ht1) ht2
      have hrge : 1 / 2 ≤ (assocReparam t : ℝ) := by rw [hcoe]; linarith
      have hsle : (2 * (assocReparam t : ℝ) - 1) ≤ 1 / 2 := by rw [hcoe]; linarith
      rw [contConcat_apply_le _ ht2, contConcat_apply_ge hfg (by dsimp; linarith),
        contConcat_apply_ge _ hrge, contConcat_apply_le hgk hsle]
      exact congrArg g (Subtype.ext (by dsimp; rw [hcoe]; ring))
  · have hcoe := assocReparam_coe_ge_half (le_of_not_ge ht2)
    have hrge : 1 / 2 ≤ (assocReparam t : ℝ) := by rw [hcoe]; linarith [unitInterval.nonneg t]
    have hsge : 1 / 2 ≤ (2 * (assocReparam t : ℝ) - 1) := by rw [hcoe]; linarith
    rw [contConcat_apply_ge _ (le_of_not_ge ht2), contConcat_apply_ge _ hrge,
      contConcat_apply_ge hgk hsge]
    exact congrArg k (Subtype.ext (by dsimp; rw [hcoe]; ring))

theorem contConcat_assoc_reparamStep (f g k : C(unitInterval, X)) (hfg : f 1 = g 0)
    (hgk : g 1 = k 0) :
    ReparamStep X (contConcat (contConcat f g hfg) k (by simp [hgk]))
      (contConcat f (contConcat g k hgk) (by simp [hfg])) :=
  ⟨contConcat f (contConcat g k hgk) (by simp [hfg]),
    assocReparam, ContinuousMap.id unitInterval,
    isReparamMap_assocReparam, IsReparamMap.id, contConcat_assoc_comp f g k hfg hgk, rfl⟩

/-- Reparametrisation collapsing the constant first half `0` to `0` (`(const 0 · id)`). -/
noncomputable def leftUnitReparam : C(unitInterval, unitInterval) :=
  contConcat (ContinuousMap.const unitInterval 0) (ContinuousMap.id unitInterval) rfl

/-- Reparametrisation collapsing the constant second half `1` to `1` (`(id · const 1)`). -/
noncomputable def rightUnitReparam : C(unitInterval, unitInterval) :=
  contConcat (ContinuousMap.id unitInterval) (ContinuousMap.const unitInterval 1) rfl

theorem isReparamMap_leftUnitReparam : IsReparamMap leftUnitReparam :=
  isReparamMap_contConcat monotone_const monotone_id rfl rfl rfl

theorem isReparamMap_rightUnitReparam : IsReparamMap rightUnitReparam :=
  isReparamMap_contConcat monotone_id monotone_const rfl rfl rfl

theorem contConcat_leftUnit_reparamStep (f : C(unitInterval, X)) :
    ReparamStep X (contConcat (ContinuousMap.const unitInterval (f 0)) f rfl) f := by
  refine ⟨f, leftUnitReparam, ContinuousMap.id unitInterval,
    isReparamMap_leftUnitReparam, IsReparamMap.id, ?_, rfl⟩
  ext t; rw [ContinuousMap.comp_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have h1 := contConcat_apply_le (f := ContinuousMap.const unitInterval (f 0)) (g := f) rfl ht
    have h2 := contConcat_apply_le (f := ContinuousMap.const unitInterval 0)
      (g := ContinuousMap.id unitInterval) rfl ht
    rw [h1, leftUnitReparam, h2]; rfl
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    have h1 := contConcat_apply_ge (f := ContinuousMap.const unitInterval (f 0)) (g := f) rfl ht'
    have h2 := contConcat_apply_ge (f := ContinuousMap.const unitInterval 0)
      (g := ContinuousMap.id unitInterval) rfl ht'
    rw [h1, leftUnitReparam, h2]; rfl

theorem contConcat_rightUnit_reparamStep (f : C(unitInterval, X)) :
    ReparamStep X (contConcat f (ContinuousMap.const unitInterval (f 1)) rfl) f := by
  refine ⟨f, rightUnitReparam, ContinuousMap.id unitInterval,
    isReparamMap_rightUnitReparam, IsReparamMap.id, ?_, rfl⟩
  ext t; rw [ContinuousMap.comp_apply]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have h1 := contConcat_apply_le (f := f) (g := ContinuousMap.const unitInterval (f 1)) rfl ht
    have h2 := contConcat_apply_le (f := ContinuousMap.id unitInterval)
      (g := ContinuousMap.const unitInterval 1) rfl ht
    rw [h1, rightUnitReparam, h2]; rfl
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    have h1 := contConcat_apply_ge (f := f) (g := ContinuousMap.const unitInterval (f 1)) rfl ht'
    have h2 := contConcat_apply_ge (f := ContinuousMap.id unitInterval)
      (g := ContinuousMap.const unitInterval 1) rfl ht'
    rw [h1, rightUnitReparam, h2]; rfl

end ReparamSoundness

namespace PathTrace

variable {X : Type u} [TopologicalSpace X]

/-- Quotient constructor from a continuous path `C(unitInterval, X)` to `PathTrace X`. -/
abbrev mk (f : C(unitInterval, X)) : PathTrace X := Quotient.mk (reparamEqv X) f

@[elab_as_elim]
private theorem ind {motive : PathTrace X → Prop} (h : ∀ f : C(unitInterval, X), motive (mk f)) :
    ∀ p : PathTrace X, motive p :=
  Quotient.ind h

/-- Source point of a continuous trace. -/
@[expose] def src (p : PathTrace X) : X :=
  Quotient.lift (fun f : C(unitInterval, X) ↦ f 0) (fun _ _ h ↦ src_eq_of_eqv h) p

/-- Target point of a continuous trace. -/
@[expose] def tgt (p : PathTrace X) : X :=
  Quotient.lift (fun f : C(unitInterval, X) ↦ f 1) (fun _ _ h ↦ tgt_eq_of_eqv h) p

@[simp] theorem src_mk (f : C(unitInterval, X)) : (mk f).src = f 0 := by rfl
@[simp] theorem tgt_mk (f : C(unitInterval, X)) : (mk f).tgt = f 1 := by rfl

/-- Constant (identity) trace at `x`. -/
def idPath (x : X) : PathTrace X := mk (ContinuousMap.const unitInterval x)
theorem idPath_def (x : X) : idPath x = mk (ContinuousMap.const unitInterval x) := by rfl
@[simp] theorem src_idPath (x : X) : (idPath x).src = x := by rfl
@[simp] theorem tgt_idPath (x : X) : (idPath x).tgt = x := by rfl
theorem idPath_injective : Function.Injective (idPath (X := X)) := fun _ _ h ↦ congrArg src h

section RawConcat

private noncomputable def rawConcat (f g : C(unitInterval, X)) : PathTrace X :=
  have := Classical.propDecidable (f 1 = g 0)
  if h : f 1 = g 0 then mk (contConcat f g h) else idPath (f 0)

private lemma rawConcat_pos {f g : C(unitInterval, X)} (h : f 1 = g 0) :
    rawConcat f g = mk (contConcat f g h) := by
  rw [rawConcat]; exact dite_eq_left h

private lemma rawConcat_neg {f g : C(unitInterval, X)} (h : f 1 ≠ g 0) :
    rawConcat f g = idPath (f 0) := by
  rw [rawConcat]; exact dite_eq_right h

private theorem rawConcat_sound {f₁ g₁ f₂ g₂ : C(unitInterval, X)}
    (hf : (reparamEqv X).r f₁ f₂) (hg : (reparamEqv X).r g₁ g₂) :
    rawConcat f₁ g₁ = rawConcat f₂ g₂ := by
  have hs : f₁ 0 = f₂ 0 := src_eq_of_eqv hf
  have h1 : f₁ 1 = f₂ 1 := tgt_eq_of_eqv hf
  have h0 : g₁ 0 = g₂ 0 := src_eq_of_eqv hg
  by_cases h : f₁ 1 = g₁ 0
  · have h' : f₂ 1 = g₂ 0 := h1.symm.trans (h.trans h0)
    rw [rawConcat_pos h, rawConcat_pos h']
    exact Quotient.sound (reparamEqv_contConcat hf hg h h')
  · have h' : f₂ 1 ≠ g₂ 0 := fun h' ↦ h (h1.trans (h'.trans h0.symm))
    rw [rawConcat_neg h, rawConcat_neg h', hs]

/-- Concatenation of composable traces `p.tgt = q.src`. -/
noncomputable def join (p q : PathTrace X) (_ : p.tgt = q.src) : PathTrace X :=
  Quotient.lift₂ rawConcat (fun _ _ _ _ hf hg ↦ rawConcat_sound hf hg) p q

@[simp] theorem join_mk (f g : C(unitInterval, X)) (h : f 1 = g 0) :
    join (mk f) (mk g) h = mk (contConcat f g h) := rawConcat_pos h

end RawConcat

private theorem join_eq_of_eq {p₁ p₂ q₁ q₂ : PathTrace X} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h₁ : p₁.tgt = q₁.src) (h₂ : p₂.tgt = q₂.src) :
    join p₁ q₁ h₁ = join p₂ q₂ h₂ := by subst hp hq; rfl

@[simp] theorem src_join (p q : PathTrace X) (h : p.tgt = q.src) : (join p q h).src = p.src := by
  induction p using ind with | _ f =>
  induction q using ind with | _ g =>
  have h' : f 1 = g 0 := h
  change (join (mk f) (mk g) h').src = (mk f).src
  rw [join_mk f g h', src_mk, src_mk, contConcat_apply_zero f g h']

@[simp] theorem tgt_join (p q : PathTrace X) (h : p.tgt = q.src) : (join p q h).tgt = q.tgt := by
  induction p using ind with | _ f =>
  induction q using ind with | _ g =>
  have h' : f 1 = g 0 := h
  change (join (mk f) (mk g) h').tgt = (mk g).tgt
  rw [join_mk f g h', tgt_mk, tgt_mk, contConcat_apply_one f g h']

theorem join_idPath_left (p : PathTrace X) : join (idPath p.src) p (tgt_idPath p.src) = p := by
  induction p using ind with | _ f =>
  have h0 : (ContinuousMap.const unitInterval (f 0)) 1 = f 0 := rfl
  change join (mk (ContinuousMap.const unitInterval (f 0))) (mk f) h0 = mk f
  rw [join_mk _ f h0]
  exact Quotient.sound (Relation.EqvGen.rel _ _ (contConcat_leftUnit_reparamStep f))

theorem join_idPath_right (p : PathTrace X) :
    join p (idPath p.tgt) (src_idPath p.tgt).symm = p := by
  induction p using ind with | _ f =>
  have h1 : f 1 = (ContinuousMap.const unitInterval (f 1)) 0 := rfl
  change join (mk f) (mk (ContinuousMap.const unitInterval (f 1))) h1 = mk f
  rw [join_mk f _ h1]
  exact Quotient.sound (Relation.EqvGen.rel _ _ (contConcat_rightUnit_reparamStep f))

/-- Small-category operations on `PathTrace X`. -/
@[expose] noncomputable def catOps : CatOps (PathTrace X) X where
  src := src; tgt := tgt; id := idPath; comp := join
  src_id := src_idPath; tgt_id := tgt_idPath
  comp_id_left := join_idPath_left; comp_id_right := join_idPath_right
  src_comp := src_join; tgt_comp := tgt_join
  comp_assoc p q r hpq hqr := by
    induction p using ind with | _ f =>
    induction q using ind with | _ g =>
    induction r using ind with | _ k =>
    have hfg : f 1 = g 0 := hpq
    have hgk : g 1 = k 0 := hqr
    have hfgk : (contConcat f g hfg) 1 = k 0 := (contConcat_apply_one f g hfg).trans hgk
    have hfgk' : f 1 = (contConcat g k hgk) 0 := hfg.trans (contConcat_apply_zero g k hgk).symm
    have hl : join (mk f) (mk g) hpq = mk (contConcat f g hfg) := by
      change join (mk f) (mk g) hfg = _; exact join_mk f g hfg
    have hr : join (mk g) (mk k) hqr = mk (contConcat g k hgk) := by
      change join (mk g) (mk k) hgk = _; exact join_mk g k hgk
    have h1 : (mk (contConcat f g hfg)).tgt = (mk k).src := hfgk
    have h2 : (mk f).tgt = (mk (contConcat g k hgk)).src := hfgk'
    calc join (join (mk f) (mk g) hpq) (mk k) _
        = join (mk (contConcat f g hfg)) (mk k) h1 := join_eq_of_eq hl rfl _ h1
      _ = join (mk (contConcat f g hfg)) (mk k) hfgk := rfl
      _ = mk (contConcat (contConcat f g hfg) k hfgk) := join_mk _ k hfgk
      _ = mk (contConcat f (contConcat g k hgk) hfgk') :=
          Quotient.sound (Relation.EqvGen.rel _ _ (contConcat_assoc_reparamStep f g k hfg hgk))
      _ = join (mk f) (mk (contConcat g k hgk)) hfgk' := (join_mk f _ hfgk').symm
      _ = join (mk f) (mk (contConcat g k hgk)) h2 := rfl
      _ = join (mk f) (join (mk g) (mk k) hqr) _ := join_eq_of_eq rfl hr.symm h2 _

/-- Multimagma structure on `PathTrace X`. -/
noncomputable instance instMultimagma : Multimagma (PathTrace X) where mcomp := catMcomp catOps
@[simp] theorem mem_mcomp_iff {p q r : PathTrace X} :
    r ∈ mcomp p q ↔ ∃ h : p.tgt = q.src, r = join p q h := by rfl
/-- Partiality of continuous trace concatenation. -/
theorem isPartialOp : IsPartialOp (PathTrace X) := cat_isPartialOp catOps rfl
/-- $\ell r$-multimagma structure on `PathTrace X`. -/
noncomputable instance instLRMultimagma : LRMultimagma (PathTrace X) where
  leftMap p := idPath p.src; rightMap p := idPath p.tgt
  defined_imp_right_eq_left _ _ h := cat_defined_imp catOps rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self catOps rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap catOps rfl
/-- Multisemigroup structure on `PathTrace X`. -/
noncomputable instance instMultisemigroup : Multisemigroup (PathTrace X) :=
  ⟨cat_mcomp_assoc catOps rfl⟩
/-- $\ell r$-multisemigroup structure on `PathTrace X`. -/
noncomputable instance instLRMultisemigroup : LRMultisemigroup (PathTrace X) := {}
/-- Local $\ell r$-multisemigroup structure on `PathTrace X`. -/
noncomputable instance instLocalLRMultisemigroup : LocalLRMultisemigroup (PathTrace X) :=
  ⟨cat_lr_local catOps rfl rfl rfl idPath_injective⟩
@[simp] theorem leftMap_eq (p : PathTrace X) : leftMap p = idPath p.src := by rfl
@[simp] theorem rightMap_eq (p : PathTrace X) : rightMap p = idPath p.tgt := by rfl

theorem mem_leftUnits_iff {p : PathTrace X} :
    p ∈ leftUnits (PathTrace X) ↔ ∃ x : X, p = idPath x := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_eq]
  exact ⟨fun h ↦ ⟨p.src, h.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩
theorem leftUnits_eq : leftUnits (PathTrace X) = Set.range idPath := by
  ext p; exact mem_leftUnits_iff.trans (by simp [eq_comm])

end PathTrace

end Papers.arxiv_2105_00188
