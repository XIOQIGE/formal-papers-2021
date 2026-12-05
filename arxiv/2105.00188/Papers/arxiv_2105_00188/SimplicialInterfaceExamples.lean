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

public import Papers.arxiv_2105_00188.ComplexExamples

/-!
# Higher-Dimensional Examples: Simplices with Interfaces

This module formalizes the second construction of $\Delta$-set $\ell r$-multisemigroups in
Section 9 of Uli Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański,
*$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`), under standard
Lean axioms:

1. **Simplices with interfaces $\mathrm{Int}(K)$**: `SimplexWithInterface K` representing
   triples $(s_i(x), x, t_j(x))$ (`toTriple`, `toTriple_injective`, `equivTripleSubtype`) and
   its $\ell r$-multisemigroup structure (`instMultimagma`, `instLRMultimagma`,
   `instLRMultisemigroup`).
2. **Embedding from `TotalSimplex K`**: `embedInt K` sending $x \mapsto (s_0(x), x, t_0(x))$,
   proved to be an injective $\ell r$-multimagma homomorphism (`embedInt_injective`,
   `embedInt_isLRMultimagmaHom`) preserving units.
3. **Counterexamples**: witnesses `exists_simplexWithInterface_not_isPartialOp` and
   `exists_simplexWithInterface_not_isLRLocal` using `truncatedPresimplicial`.
4. **Category nerves**: `mem_mcomp_categoryNerve_interface_iff`,
   `isPartialOp_categoryNerve_interface`, `isLRLocal_categoryNerve_interface`, and the partial
   local $\ell r$-multisemigroup `categoryNerveInterfaceLocalLRMultisemigroup`.

## Main declarations

- `Papers.arxiv_2105_00188.SimplexWithInterface`, `SimplexWithInterface.toTriple`,
  `SimplexWithInterface.equivTripleSubtype`, `SimplexWithInterface.instLRMultisemigroup`.
- `Papers.arxiv_2105_00188.embedInt`, `embedInt_injective`, `embedInt_isLRMultimagmaHom`.
- `Papers.arxiv_2105_00188.exists_simplexWithInterface_not_isPartialOp`,
  `exists_simplexWithInterface_not_isLRLocal`.
- `Papers.arxiv_2105_00188.isPartialOp_categoryNerve_interface`,
  `isLRLocal_categoryNerve_interface`, `categoryNerveInterfaceLocalLRMultisemigroup`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 9: Example ($\Delta$-sets, simplices with interfaces $\mathrm{Int}(K)$, lines
    2353–2382).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Simplices with Interfaces `Int(K)` -/

/-- A simplex with interfaces `(s_i(x), x, t_j(x))` in a presimplicial set `K`, represented by
the ambient simplex `val : K.simplex dim` and interface indices `leftIdx, rightIdx ≤ dim`. -/
structure SimplexWithInterface (K : PresimplicialSet.{u}) : Type u where
  /-- Ambient simplex dimension `n`. -/
  dim : ℕ
  /-- Underlying `n`-simplex `x ∈ K_n`. -/
  val : K.simplex dim
  /-- Left interface index `i ≤ n` selecting `s_i(x)`. -/
  leftIdx : ℕ
  /-- Right interface index `j ≤ n` selecting `t_j(x)`. -/
  rightIdx : ℕ
  /-- Bound `i ≤ n`. -/
  leftIdx_le : leftIdx ≤ dim
  /-- Bound `j ≤ n`. -/
  rightIdx_le : rightIdx ≤ dim

namespace SimplexWithInterface

section Triple

variable {K : PresimplicialSet.{u}}

/-- Heterogeneous extensionality for `SimplexWithInterface K`. -/
lemma ext_heq {a b : SimplexWithInterface K} (hdim : a.dim = b.dim)
    (hl : a.leftIdx = b.leftIdx) (hr : a.rightIdx = b.rightIdx) (hval : HEq a.val b.val) :
    a = b := by
  cases a; cases b; simp only at hdim hl hr
  subst hdim; subst hl; subst hr; congr 1; exact eq_of_heq hval

/-- Underlying simplex `⟨s.dim, s.val⟩` in `TotalSimplex K`. -/
def toTotal (s : SimplexWithInterface K) : TotalSimplex K :=
  ⟨s.dim, s.val⟩

lemma toTotal_def (s : SimplexWithInterface K) :
    s.toTotal = ⟨s.dim, s.val⟩ := by rfl

/-- Left interface `s_i(x)` in `TotalSimplex K`. -/
def leftFace (s : SimplexWithInterface K) : TotalSimplex K :=
  ⟨s.leftIdx, K.initFace s.leftIdx s.leftIdx_le s.val⟩

lemma leftFace_def (s : SimplexWithInterface K) :
    s.leftFace = ⟨s.leftIdx, K.initFace s.leftIdx s.leftIdx_le s.val⟩ := by rfl

/-- Right interface `t_j(x)` in `TotalSimplex K`. -/
def rightFace (s : SimplexWithInterface K) : TotalSimplex K :=
  ⟨s.rightIdx, K.termFace s.rightIdx s.rightIdx_le s.val⟩

lemma rightFace_def (s : SimplexWithInterface K) :
    s.rightFace = ⟨s.rightIdx, K.termFace s.rightIdx s.rightIdx_le s.val⟩ := by rfl

/-- Triple representation `(s_i(x), x, t_j(x))` in `(TotalSimplex K)³`. -/
def toTriple (s : SimplexWithInterface K) :
    TotalSimplex K × TotalSimplex K × TotalSimplex K :=
  (s.leftFace, s.toTotal, s.rightFace)

lemma toTriple_def (s : SimplexWithInterface K) :
    s.toTriple = (s.leftFace, s.toTotal, s.rightFace) := by rfl

/-- `toTriple : SimplexWithInterface K → (TotalSimplex K)³` is injective. -/
theorem toTriple_injective (K : PresimplicialSet.{u}) :
    Function.Injective (toTriple (K := K)) := by
  intro a b h
  have h1 := congrArg (fun p ↦ p.1) h
  have h2 := congrArg (fun p ↦ p.2.1) h
  have h3 := congrArg (fun p ↦ p.2.2) h
  exact ext_heq (congrArg TotalSimplex.dim h2) (congrArg TotalSimplex.dim h1)
    (congrArg TotalSimplex.dim h3) (TotalSimplex.ext_iff.mp h2).2

/-- Explicit equivalence between `SimplexWithInterface K` and the subtype of triples
`(s_i(x), x, t_j(x))` in `(TotalSimplex K)³`. -/
def equivTripleSubtype (K : PresimplicialSet.{u}) :
    SimplexWithInterface K ≃
      {t : TotalSimplex K × TotalSimplex K × TotalSimplex K //
        ∃ (hi : t.1.dim ≤ t.2.1.dim) (hj : t.2.2.dim ≤ t.2.1.dim),
          t.1.val = K.initFace t.1.dim hi t.2.1.val ∧
            t.2.2.val = K.termFace t.2.2.dim hj t.2.1.val} where
  toFun s := ⟨s.toTriple, s.leftIdx_le, s.rightIdx_le, rfl, rfl⟩
  invFun t :=
    ⟨t.1.2.1.dim, t.1.2.1.val, t.1.1.dim, t.1.2.2.dim, t.2.choose, t.2.choose_spec.choose⟩
  left_inv s := ext_heq rfl rfl rfl HEq.rfl
  right_inv t := by
    rcases t with ⟨⟨⟨i, si⟩, ⟨n, x⟩, ⟨j, tj⟩⟩, hi, hj, hsi, htj⟩
    refine Subtype.ext ?_
    simp only [toTriple, leftFace, toTotal, rightFace]
    exact Prod.ext (TotalSimplex.eq_of_heq_dim rfl (heq_of_eq hsi.symm))
      (Prod.ext rfl (TotalSimplex.eq_of_heq_dim rfl (heq_of_eq htj.symm)))

lemma equivTripleSubtype_apply (s : SimplexWithInterface K) :
    (equivTripleSubtype K s).1 = s.toTriple := by rfl

end Triple

/-! ### 2. $\ell r$-Multisemigroup Structure on `SimplexWithInterface K` -/

section LRStructure

variable {K : PresimplicialSet.{u}}

/-- Multimagma operation on `SimplexWithInterface K` matching the paper's triple formula:
`(s_p(x), x, t_q(x)) ∈ (s_i(y), y, t_j(y)) ⊙ (s_k(z), z, t_l(z))` iff `s_p(x) = s_i(y)`,
`t_j(y) = s_k(z)`, `t_q(x) = t_l(z)`, `y = s_u(x)`, and `z = t_{n-u+j}(x)`. -/
instance instMultimagma {K : PresimplicialSet.{u}} : Multimagma (SimplexWithInterface K) where
  mcomp y z :=
    {x : SimplexWithInterface K |
      x.leftFace = y.leftFace ∧
        y.rightFace = z.leftFace ∧
        x.rightFace = z.rightFace ∧
        ∃ (hu : y.dim ≤ x.dim),
          y.toTotal = ⟨y.dim, K.initFace y.dim hu x.val⟩ ∧
            z.toTotal = ⟨x.dim - y.dim + y.rightIdx,
              K.termFace (x.dim - y.dim + y.rightIdx)
                (by have := y.rightIdx_le; omega) x.val⟩}

@[simp]
lemma mem_mcomp_iff {x y z : SimplexWithInterface K} :
    x ∈ mcomp y z ↔
      x.leftFace = y.leftFace ∧
        y.rightFace = z.leftFace ∧
        x.rightFace = z.rightFace ∧
        ∃ (hu : y.dim ≤ x.dim),
          y.toTotal = ⟨y.dim, K.initFace y.dim hu x.val⟩ ∧
            z.toTotal = ⟨x.dim - y.dim + y.rightIdx,
              K.termFace (x.dim - y.dim + y.rightIdx)
                (by have := y.rightIdx_le; omega) x.val⟩ := by rfl

/-- Reduced membership criterion for `SimplexWithInterface K`: the three interface equalities
follow automatically from `y = s_u(x)` and `z = t_{n-u+j}(x)` via `initFace_initFace`,
`termFace_initFace`, and `termFace_termFace`. -/
theorem mem_mcomp_iff_reduced {x y z : SimplexWithInterface K} :
    x ∈ mcomp y z ↔
      x.leftIdx = y.leftIdx ∧
        y.rightIdx = z.leftIdx ∧
        x.rightIdx = z.rightIdx ∧
        ∃ (hu : y.dim ≤ x.dim),
          z.dim = x.dim - y.dim + y.rightIdx ∧
            y.val = K.initFace y.dim hu x.val ∧
            HEq z.val (K.termFace (x.dim - y.dim + y.rightIdx)
              (by have := y.rightIdx_le; omega) x.val) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hl, hjk, hr, hu, hy, hz⟩
    exact ⟨congrArg TotalSimplex.dim hl, congrArg TotalSimplex.dim hjk,
      congrArg TotalSimplex.dim hr, hu, congrArg TotalSimplex.dim hz,
      eq_of_heq (TotalSimplex.ext_iff.mp hy).2, (TotalSimplex.ext_iff.mp hz).2⟩
  · rintro ⟨hl, hjk, hr, hu, hzdim, hyval, hzval⟩
    have hyr := y.rightIdx_le
    have hk_le : x.dim - y.dim + y.rightIdx ≤ x.dim := by omega
    refine ⟨?_, ?_, ?_, hu, TotalSimplex.eq_of_heq_dim rfl (heq_of_eq hyval),
      TotalSimplex.eq_of_heq_dim hzdim hzval⟩
    · refine TotalSimplex.eq_of_heq_dim hl ?_
      change HEq (K.initFace x.leftIdx x.leftIdx_le x.val)
        (K.initFace y.leftIdx y.leftIdx_le y.val)
      have h1 : K.initFace y.leftIdx y.leftIdx_le y.val =
          K.initFace y.leftIdx (y.leftIdx_le.trans hu) x.val := by
        rw [hyval, K.initFace_initFace]
      exact (K.initFace_heq hl rfl x.leftIdx_le (y.leftIdx_le.trans hu)
        x.val x.val HEq.rfl).trans (heq_of_eq h1.symm)
    · refine TotalSimplex.eq_of_heq_dim hjk ?_
      change HEq (K.termFace y.rightIdx y.rightIdx_le y.val)
        (K.initFace z.leftIdx z.leftIdx_le z.val)
      have hleft : K.termFace y.rightIdx y.rightIdx_le y.val =
          K.initFace y.rightIdx (by omega)
            (K.termFace (x.dim - y.dim + y.rightIdx) hk_le x.val) := by
        rw [hyval]; exact K.termFace_initFace hu hk_le hyr (by omega) (by omega) x.val
      have hright := K.initFace_heq hjk.symm hzdim z.leftIdx_le
        (by omega : y.rightIdx ≤ x.dim - y.dim + y.rightIdx) z.val _ hzval
      exact (heq_of_eq hleft).trans hright.symm
    · refine TotalSimplex.eq_of_heq_dim hr ?_
      change HEq (K.termFace x.rightIdx x.rightIdx_le x.val)
        (K.termFace z.rightIdx z.rightIdx_le z.val)
      have htr := K.termFace_heq rfl hzdim z.rightIdx_le (hzdim ▸ z.rightIdx_le) z.val _ hzval
      have hcomp := K.termFace_termFace (hzdim ▸ z.rightIdx_le) hk_le x.val
      exact (K.termFace_heq hr rfl x.rightIdx_le (z.rightIdx_le.trans (hzdim ▸ hk_le))
        x.val x.val HEq.rfl).trans (htr.trans (heq_of_eq hcomp)).symm

lemma mem_mcomp_elim {x y z : SimplexWithInterface K} (h : x ∈ mcomp y z) :
    x.leftIdx = y.leftIdx ∧
      y.rightIdx = z.leftIdx ∧
      x.rightIdx = z.rightIdx ∧
      ∃ (hu : y.dim ≤ x.dim),
        z.dim = x.dim - y.dim + y.rightIdx ∧
          y.val = K.initFace y.dim hu x.val ∧
          HEq z.val (K.termFace (x.dim - y.dim + y.rightIdx)
            (by have := y.rightIdx_le; omega) x.val) :=
  mem_mcomp_iff_reduced.mp h

lemma mem_mcomp_intro {x y z : SimplexWithInterface K}
    (hl : x.leftIdx = y.leftIdx) (hjk : y.rightIdx = z.leftIdx) (hr : x.rightIdx = z.rightIdx)
    (hu : y.dim ≤ x.dim) (hzdim : z.dim = x.dim - y.dim + y.rightIdx)
    (hyval : y.val = K.initFace y.dim hu x.val)
    (hzval : HEq z.val (K.termFace (x.dim - y.dim + y.rightIdx)
      (by have := y.rightIdx_le; omega) x.val)) :
    x ∈ mcomp y z :=
  mem_mcomp_iff_reduced.mpr ⟨hl, hjk, hr, hu, hzdim, hyval, hzval⟩

/-- $\ell r$-multimagma structure on `SimplexWithInterface K`:
`ℓ(s_i(x), x, t_j(x)) = (s_i(x), s_i(x), s_i(x))` and
`r(s_i(x), x, t_j(x)) = (t_j(x), t_j(x), t_j(x))`. -/
instance instLRMultimagma {K : PresimplicialSet.{u}} :
    LRMultimagma (SimplexWithInterface K) where
  leftMap s :=
    ⟨s.leftIdx, K.initFace s.leftIdx s.leftIdx_le s.val, s.leftIdx, s.leftIdx, le_rfl, le_rfl⟩
  rightMap s :=
    ⟨s.rightIdx, K.termFace s.rightIdx s.rightIdx_le s.val,
      s.rightIdx, s.rightIdx, le_rfl, le_rfl⟩
  defined_imp_right_eq_left y z h := by
    rcases defined_iff.mp h with ⟨x, hx⟩
    have hyz : y.rightFace = z.leftFace := (mem_mcomp_iff.mp hx).2.1
    exact ext_heq (congrArg TotalSimplex.dim hyz) (congrArg TotalSimplex.dim hyz)
      (congrArg TotalSimplex.dim hyz) (TotalSimplex.ext_iff.mp hyz).2
  leftMap_mcomp_self x := Set.ext fun u ↦ by
    have hxl := x.leftIdx_le
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_mcomp_elim hu with ⟨hl, _, hr, hu_le, hzdim, _, hzval⟩
      dsimp only at hu_le hzdim hzval
      have hux : u.dim = x.dim := by omega
      cases u with
      | mk udim uval ul ur uhl uhr =>
        simp only at hl hr hux; subst hl; subst hr; subst hux
        have ht := (K.termFace_heq (by omega : x.dim - x.leftIdx + x.leftIdx = x.dim) rfl
          (by have := hxl; omega) le_rfl uval uval HEq.rfl).trans
          (heq_of_eq (K.termFace_self le_rfl uval))
        exact ext_heq rfl rfl rfl (hzval.trans ht).symm
    · rw [Set.mem_singleton_iff.mp h]
      refine mem_mcomp_intro rfl rfl rfl hxl (by dsimp only; omega) rfl ?_
      dsimp only
      exact (heq_of_eq (K.termFace_self le_rfl x.val)).symm.trans
        (K.termFace_heq (by omega) rfl le_rfl _ x.val x.val HEq.rfl)
  self_mcomp_rightMap x := Set.ext fun u ↦ by
    have hxr := x.rightIdx_le
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_mcomp_elim hu with ⟨hl, _, hr, hu_le, hzdim, hyval, _⟩
      dsimp only at hu_le hzdim
      have hux : u.dim = x.dim := by omega
      cases u with
      | mk udim uval ul ur uhl uhr =>
        simp only at hl hr hux; subst hl; subst hr; subst hux
        exact ext_heq rfl rfl rfl (heq_of_eq (hyval.trans (K.initFace_self le_rfl uval))).symm
    · rw [Set.mem_singleton_iff.mp h]
      refine mem_mcomp_intro rfl rfl rfl le_rfl (by dsimp only; omega)
        (K.initFace_self le_rfl x.val).symm ?_
      dsimp only
      exact K.termFace_heq (by omega) rfl hxr _ x.val x.val HEq.rfl

lemma leftMap_def (s : SimplexWithInterface K) :
    leftMap s = ⟨s.leftIdx, K.initFace s.leftIdx s.leftIdx_le s.val,
      s.leftIdx, s.leftIdx, le_rfl, le_rfl⟩ := by rfl

lemma rightMap_def (s : SimplexWithInterface K) :
    rightMap s = ⟨s.rightIdx, K.termFace s.rightIdx s.rightIdx_le s.val,
      s.rightIdx, s.rightIdx, le_rfl, le_rfl⟩ := by rfl

/-- Triple form `ℓ(s_i(x), x, t_j(x)) = (s_i(x), s_i(x), s_i(x))`. -/
theorem leftMap_triple (s : SimplexWithInterface K) :
    (leftMap s).toTriple = (s.leftFace, s.leftFace, s.leftFace) := by
  rw [leftMap_def]
  simp only [toTriple, leftFace, toTotal, rightFace,
    PresimplicialSet.initFace_self, PresimplicialSet.termFace_self]

/-- Triple form `r(s_i(x), x, t_j(x)) = (t_j(x), t_j(x), t_j(x))`. -/
theorem rightMap_triple (s : SimplexWithInterface K) :
    (rightMap s).toTriple = (s.rightFace, s.rightFace, s.rightFace) := by
  rw [rightMap_def]
  simp only [toTriple, leftFace, toTotal, rightFace,
    PresimplicialSet.initFace_self, PresimplicialSet.termFace_self]

/-- Characterization of the unit set `X_ℓ` on `SimplexWithInterface K`. -/
theorem mem_leftUnits_iff {s : SimplexWithInterface K} :
    s ∈ leftUnits (SimplexWithInterface K) ↔ s.leftIdx = s.dim ∧ s.rightIdx = s.dim := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, leftMap_def]
  refine ⟨fun h ↦ ⟨congrArg dim h, (congrArg rightIdx h).symm.trans (congrArg dim h)⟩,
    fun ⟨hl, hr⟩ ↦ ext_heq hl rfl (hl.trans hr.symm) ?_⟩
  exact (K.initFace_heq hl rfl s.leftIdx_le le_rfl s.val s.val HEq.rfl).trans
    (heq_of_eq (K.initFace_self le_rfl s.val))

/-- Associativity of composition on `SimplexWithInterface K`. -/
instance instMultisemigroup {K : PresimplicialSet.{u}} :
    Multisemigroup (SimplexWithInterface K) where
  mcomp_assoc y z w := Set.ext fun x ↦ by
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hxu⟩
      rcases mem_mcomp_elim hu with ⟨huy_l, hyz_jk, huz_r, hbu, hzdim, hy_val, hz_val⟩
      rcases mem_mcomp_elim hxu with ⟨hxu_l, huw_jk, hxw_r, hau, hwdim, hu_val, hw_val⟩
      have h1 := y.rightIdx_le; have h2 := z.rightIdx_le; have h3 := w.rightIdx_le
      have hv_le : x.dim - y.dim + y.rightIdx ≤ x.dim := by omega
      let v : SimplexWithInterface K :=
        ⟨x.dim - y.dim + y.rightIdx, K.termFace (x.dim - y.dim + y.rightIdx) hv_le x.val,
          y.rightIdx, x.rightIdx, by omega, by omega⟩
      refine ⟨v, mem_mcomp_intro hyz_jk (huz_r.symm.trans huw_jk) hxw_r
        (by dsimp only [v]; omega) (by dsimp only [v]; omega) ?_ ?_,
        mem_mcomp_intro (hxu_l.trans huy_l) rfl rfl (hbu.trans hau) rfl
          (by rw [hy_val, hu_val, K.initFace_initFace hbu hau x.val]) HEq.rfl⟩
      · have hzx : HEq z.val
            (K.termFace z.dim (by omega : z.dim ≤ u.dim) (K.initFace u.dim hau x.val)) :=
          hz_val.trans (K.termFace_heq hzdim.symm rfl _ (by omega) u.val _ (heq_of_eq hu_val))
        have hcomm := K.termFace_initFace hau hv_le (by omega : z.dim ≤ u.dim)
          (by omega : z.dim ≤ x.dim - y.dim + y.rightIdx) (by omega) x.val
        exact eq_of_heq (hzx.trans (heq_of_eq hcomm))
      · have ht := K.termFace_termFace (j := v.dim - z.dim + z.rightIdx)
          (i := x.dim - y.dim + y.rightIdx) (by dsimp only [v]; omega) hv_le x.val
        exact hw_val.trans ((K.termFace_heq (by dsimp only [v]; omega) rfl _ _ x.val x.val
          HEq.rfl).trans (heq_of_eq ht.symm))
    · rintro ⟨v, hv, hyv⟩
      rcases mem_mcomp_elim hv with ⟨hvz_l, hzw_jk, hvw_r, hzv, hwdim, hz_val, hw_val⟩
      rcases mem_mcomp_elim hyv with ⟨hxy_l, hyv_jk, hxv_r, hbx, hvdim, hy_val, hv_val⟩
      have h1 := y.leftIdx_le; have h2 := y.rightIdx_le
      have h3 := z.leftIdx_le; have h4 := z.rightIdx_le
      have hau : y.dim + z.dim - y.rightIdx ≤ x.dim := by omega
      have hv_le : x.dim - y.dim + y.rightIdx ≤ x.dim := by omega
      let u : SimplexWithInterface K :=
        ⟨y.dim + z.dim - y.rightIdx, K.initFace (y.dim + z.dim - y.rightIdx) hau x.val,
          y.leftIdx, z.rightIdx, by omega, by omega⟩
      refine ⟨u, mem_mcomp_intro rfl (hyv_jk.trans hvz_l) rfl
        (by dsimp only [u]; omega) (by dsimp only [u]; omega) ?_ ?_,
        mem_mcomp_intro hxy_l hzw_jk (hxv_r.trans hvw_r) hau (by dsimp only [u]; omega) rfl ?_⟩
      · rw [hy_val]; exact (K.initFace_initFace (by omega) hau x.val).symm
      · have hcomm := K.termFace_initFace hau hv_le
          (by omega : z.dim ≤ y.dim + z.dim - y.rightIdx)
          (by omega : z.dim ≤ x.dim - y.dim + y.rightIdx) (by omega) x.val
        have hzv_eq := K.initFace_heq rfl hvdim hzv
          (by omega : z.dim ≤ x.dim - y.dim + y.rightIdx) v.val _ hv_val
        refine (heq_of_eq hz_val).trans (hzv_eq.trans ?_)
        rw [← hcomm]
        exact K.termFace_heq (by dsimp only [u]; omega) rfl _ _ _ _ HEq.rfl
      · have hvt := K.termFace_heq rfl hvdim (by omega : v.dim - z.dim + z.rightIdx ≤ v.dim)
          (by omega : v.dim - z.dim + z.rightIdx ≤ x.dim - y.dim + y.rightIdx) v.val _ hv_val
        refine hw_val.trans (hvt.trans ?_)
        rw [K.termFace_termFace (by omega) hv_le x.val]
        exact K.termFace_heq (by dsimp only [u]; omega) rfl _ _ _ _ HEq.rfl

/-- $\ell r$-multisemigroup structure on `SimplexWithInterface K`. -/
instance instLRMultisemigroup {K : PresimplicialSet.{u}} :
    LRMultisemigroup (SimplexWithInterface K) where

end LRStructure

end SimplexWithInterface

/-! ### 3. Embedding `K → Int(K)` -/

/-- Canonical embedding `K → Int(K)` sending `x ∈ K_n` to `(s_0(x), x, t_0(x))`. -/
def embedInt (K : PresimplicialSet.{u}) (x : TotalSimplex K) : SimplexWithInterface K where
  dim := x.dim
  val := x.val
  leftIdx := 0
  rightIdx := 0
  leftIdx_le := Nat.zero_le _
  rightIdx_le := Nat.zero_le _

lemma embedInt_def (K : PresimplicialSet.{u}) (x : TotalSimplex K) :
    embedInt K x = ⟨x.dim, x.val, 0, 0, Nat.zero_le _, Nat.zero_le _⟩ := by rfl

@[simp]
lemma embedInt_dim (K : PresimplicialSet.{u}) (x : TotalSimplex K) :
    (embedInt K x).dim = x.dim := by rfl

@[simp]
lemma embedInt_leftIdx (K : PresimplicialSet.{u}) (x : TotalSimplex K) :
    (embedInt K x).leftIdx = 0 := by rfl

@[simp]
lemma embedInt_rightIdx (K : PresimplicialSet.{u}) (x : TotalSimplex K) :
    (embedInt K x).rightIdx = 0 := by rfl

lemma embedInt_toTriple (K : PresimplicialSet.{u}) (x : TotalSimplex K) :
    (embedInt K x).toTriple = (leftMap x, x, rightMap x) := by rfl

/-- `embedInt K : TotalSimplex K → SimplexWithInterface K` is injective. -/
theorem embedInt_injective (K : PresimplicialSet.{u}) : Function.Injective (embedInt K) := by
  intro a b h
  exact TotalSimplex.eq_of_heq_dim (congrArg SimplexWithInterface.dim h)
    (by cases a; cases b; cases h; exact HEq.rfl)

/-- Composition membership characterization along `embedInt K`. -/
theorem mem_mcomp_embedInt_iff {K : PresimplicialSet.{u}} {x y z : TotalSimplex K} :
    embedInt K x ∈ mcomp (embedInt K y) (embedInt K z) ↔ x ∈ mcomp y z := by
  rw [SimplexWithInterface.mem_mcomp_iff_reduced, TotalSimplex.mem_mcomp_iff]
  refine ⟨fun ⟨_, _, _, hu, hzdim, hyval, hzval⟩ ↦ ?_, fun ⟨hi, hy, hz⟩ ↦ ?_⟩
  · refine ⟨hu, TotalSimplex.eq_of_heq_dim rfl (heq_of_eq hyval),
      TotalSimplex.eq_of_heq_dim (hzdim.trans (Nat.add_zero _)) ?_⟩
    exact hzval.trans (K.termFace_heq (Nat.add_zero _) rfl _ (Nat.sub_le _ _) _ _ HEq.rfl)
  · refine ⟨rfl, rfl, rfl, hi, (congrArg TotalSimplex.dim hz).trans (Nat.add_zero _).symm,
      eq_of_heq (TotalSimplex.ext_iff.mp hy).2, ?_⟩
    exact (TotalSimplex.ext_iff.mp hz).2.trans
      (K.termFace_heq (Nat.add_zero _).symm rfl (Nat.sub_le _ _) _ _ _ HEq.rfl)

/-- `embedInt K` is an $\ell r$-multimagma homomorphism from `TotalSimplex K` into
`SimplexWithInterface K`. -/
theorem embedInt_isLRMultimagmaHom (K : PresimplicialSet.{u}) :
    IsLRMultimagmaHom (embedInt K) := by
  rw [isLRMultimagmaHom_iff]
  refine ⟨isMultimagmaHom_iff_mem.mpr fun _ _ _ hx ↦ mem_mcomp_embedInt_iff.mpr hx,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `embedInt K` maps left units of `TotalSimplex K` into left units of
`SimplexWithInterface K`. -/
theorem embedInt_mem_leftUnits_of_mem_leftUnits {K : PresimplicialSet.{u}}
    {e : TotalSimplex K} (he : e ∈ leftUnits (TotalSimplex K)) :
    embedInt K e ∈ leftUnits (SimplexWithInterface K) := by
  rw [SimplexWithInterface.mem_leftUnits_iff]
  have hdim : 0 = e.dim := congrArg TotalSimplex.dim (mem_leftUnits_iff.mp he)
  exact ⟨hdim, hdim⟩

/-- `embedInt K` preserves and reflects left units. -/
theorem embedInt_mem_leftUnits_iff {K : PresimplicialSet.{u}} {e : TotalSimplex K} :
    embedInt K e ∈ leftUnits (SimplexWithInterface K) ↔ e ∈ leftUnits (TotalSimplex K) := by
  rw [SimplexWithInterface.mem_leftUnits_iff, mem_leftUnits_iff]
  refine ⟨fun ⟨hl, _⟩ ↦ TotalSimplex.eq_of_heq_dim hl ?_, fun h ↦ ?_⟩
  · exact (K.initFace_heq hl rfl (Nat.zero_le _) le_rfl e.val e.val HEq.rfl).trans
      (heq_of_eq (K.initFace_self le_rfl e.val))
  · have hdim : 0 = e.dim := congrArg TotalSimplex.dim h
    exact ⟨hdim, hdim⟩

/-! ### 4. Counterexamples for `SimplexWithInterface K` -/

/-- `SimplexWithInterface K` is not partial in general (`IsPartialOp` fails). -/
theorem exists_simplexWithInterface_not_isPartialOp :
    ∃ K : PresimplicialSet.{u}, ¬IsPartialOp (SimplexWithInterface K) := by
  refine ⟨truncatedPresimplicial.{u}, fun hpart ↦ ?_⟩
  let e : TotalSimplex truncatedPresimplicial.{u} := ⟨1, PUnit.unit⟩
  let x₀ : TotalSimplex truncatedPresimplicial.{u} := ⟨2, ULift.up false⟩
  let x₁ : TotalSimplex truncatedPresimplicial.{u} := ⟨2, ULift.up true⟩
  have hx₀ : embedInt _ x₀ ∈ mcomp (embedInt _ e) (embedInt _ e) :=
    mem_mcomp_embedInt_iff.mpr ⟨by decide, rfl, rfl⟩
  have hx₁ : embedInt _ x₁ ∈ mcomp (embedInt _ e) (embedInt _ e) :=
    mem_mcomp_embedInt_iff.mpr ⟨by decide, rfl, rfl⟩
  have heq := embedInt_injective _ ((isPartialOp_iff.mp hpart _ _) hx₀ hx₁)
  exact Bool.false_ne_true (congrArg ULift.down (eq_of_heq (TotalSimplex.ext_iff.mp heq).2))

/-- `SimplexWithInterface K` is not local in general (`IsLRLocal` fails). -/
theorem exists_simplexWithInterface_not_isLRLocal :
    ∃ K : PresimplicialSet.{u}, ¬IsLRLocal (SimplexWithInterface K) := by
  refine ⟨truncatedPresimplicial.{u}, fun hloc ↦ ?_⟩
  let y := embedInt truncatedPresimplicial.{u} ⟨2, ULift.up false⟩
  let z := embedInt truncatedPresimplicial.{u} ⟨1, PUnit.unit⟩
  rcases defined_iff.mp (isLRLocal_iff.mp hloc (by rfl : rightMap y = leftMap z)) with ⟨x, hx⟩
  rcases SimplexWithInterface.mem_mcomp_elim hx with ⟨_, _, _, _, hzdim, _, _⟩
  have hdim : x.dim = 3 := by change 1 = x.dim - 2 + 0 at hzdim; omega
  exact (hdim ▸ x.val : truncatedSimplex.{u} 3).elim

/-! ### 5. Category Nerves with Interfaces `Int(CategoryNerve C)` -/

section CategoryNerveInterface

open CategoryTheory

variable {C : Type u} [Category C]

private lemma nerveSimplex_heq_elim {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {x₁ : NerveSimplex C n₁} {x₂ : NerveSimplex C n₂} (hx : HEq x₁ x₂) :
    x₁.src = x₂.src ∧ x₁.dst = x₂.dst ∧ HEq x₁.path x₂.path := by
  subst hn; cases eq_of_heq hx; exact ⟨rfl, rfl, HEq.rfl⟩

private lemma nervePath_src_cast_heq {n : ℕ} {a₁ a₂ b : C} (ha : a₁ = a₂)
    (p : NervePath C n a₁ b) : HEq (ha ▸ p) p := by
  subst ha; rfl

private lemma nervePath_exists_split_suffix {n j : ℕ} (hj : j ≤ n) {a c : C}
    (p : NervePath C n a c) :
    ∃ (b : C) (pre : NervePath C (n - j) a b) (suf : NervePath C j b c),
      HEq p (pre.append suf) := by
  rcases NervePath.exists_split (Nat.sub_le n j) p with ⟨b, pre, suf0, hsplit⟩
  have hlen : n - (n - j) = j := by omega
  exact ⟨b, pre, hlen ▸ suf0, hsplit.trans
    (NervePath.append_heq rfl hlen rfl rfl rfl HEq.rfl (NervePath.path_cast_heq hlen suf0).symm)⟩

private lemma categoryNerve_initFace_split {n i : ℕ} (hi : i ≤ n) {x : NerveSimplex C n}
    {b : C} {p : NervePath C i x.src b} {q : NervePath C (n - i) b x.dst}
    (hsplit : HEq x.path (p.append q)) :
    (CategoryNerve C).initFace i hi x = ⟨x.src, b, p⟩ := by
  have hxmk : HEq x (⟨x.src, x.dst, p.append q⟩ : NerveSimplex C (i + (n - i))) :=
    NerveSimplex.heq_mk (by omega) rfl rfl hsplit
  have h := (CategoryNerve C).initFace_heq rfl (by omega) hi (Nat.le_add_right i (n - i)) x _ hxmk
  rw [categoryNerve_initFace_append] at h
  exact eq_of_heq h

private lemma categoryNerve_termFace_split {n j : ℕ} (hj : j ≤ n) {x : NerveSimplex C n}
    {b : C} {p : NervePath C (n - j) x.src b} {q : NervePath C j b x.dst}
    (hsplit : HEq x.path (p.append q)) :
    (CategoryNerve C).termFace j hj x = ⟨b, x.dst, q⟩ := by
  have hxmk : HEq x (⟨x.src, x.dst, p.append q⟩ : NerveSimplex C ((n - j) + j)) :=
    NerveSimplex.heq_mk (by omega) rfl rfl hsplit
  have h := (CategoryNerve C).termFace_heq rfl (by omega) hj (Nat.le_add_left j (n - j)) x _ hxmk
  rw [categoryNerve_termFace_append] at h
  exact eq_of_heq h

private lemma categoryNerve_termFace_dst {n j : ℕ} (hj : j ≤ n) (x : NerveSimplex C n) :
    ((CategoryNerve C).termFace j hj x).dst = x.dst := by
  rcases nervePath_exists_split_suffix hj x.path with ⟨_, _, _, hsplit⟩
  rw [categoryNerve_termFace_split hj hsplit]

/-- Characterization of composition in `SimplexWithInterface (CategoryNerve C)`: paths `y` and
`z` compose iff their distinguished terminal/initial segments `r(y)` and `ℓ(z)` coincide, yielding
their unique glued concatenation along the shared segment. -/
theorem mem_mcomp_categoryNerve_interface_iff
    {x y z : SimplexWithInterface (CategoryNerve C)} :
    x ∈ mcomp y z ↔
      rightMap y = leftMap z ∧
        ∃ (q : NervePath C z.leftIdx z.val.src y.val.dst)
          (r : NervePath C (z.dim - z.leftIdx) y.val.dst z.val.dst),
          HEq z.val.path (q.append r) ∧
            x.leftIdx = y.leftIdx ∧
            x.rightIdx = z.rightIdx ∧
            x.dim = y.dim + (z.dim - z.leftIdx) ∧
            HEq x.val (⟨y.val.src, z.val.dst, y.val.path.append r⟩ :
              NerveSimplex C (y.dim + (z.dim - z.leftIdx))) := by
  refine ⟨fun hx ↦ ?_, fun ⟨hrl, q, r, hzsplit, hl, hr, hxdim, hxval⟩ ↦ ?_⟩
  · have hrl : rightMap y = leftMap z :=
      LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨x, hx⟩)
    rcases SimplexWithInterface.mem_mcomp_elim hx with
      ⟨hl, hjk, hr, hu, hzdim, hy_val, hz_val⟩
    have hyle := y.rightIdx_le; have hzle := z.leftIdx_le
    rcases NervePath.exists_split hu x.val.path with ⟨b1, a, r0, hsplit_x⟩
    have hy0 : y.val = ⟨x.val.src, b1, a⟩ :=
      hy_val ▸ categoryNerve_initFace_split hu hsplit_x
    rcases y with ⟨ydim, ⟨ysrc, ydst, ypath⟩, yl, yr, hyl, hyr⟩
    rcases z with ⟨zdim, ⟨zsrc, zdst, zpath⟩, zl, zr, hzl, hzr⟩
    dsimp only at hrl hl hjk hr hu hzdim hy_val hz_val hyle hzle hy0
    cases hy0
    rcases nervePath_exists_split_suffix hyr ypath with ⟨b0, y_pre, y_suf, hsplit_y⟩
    have hx_split2 : HEq x.val.path (y_pre.append (y_suf.append r0)) :=
      hsplit_x.trans ((NervePath.append_heq (by have := hyr; omega) rfl rfl rfl rfl
        hsplit_y HEq.rfl).trans (NervePath.append_assoc_heq y_pre y_suf r0))
    have htf_x : HEq ((CategoryNerve C).termFace (x.dim - ydim + yr) (by have := hu; omega) x.val)
        (⟨b0, x.val.dst, y_suf.append r0⟩ : NerveSimplex C (yr + (x.dim - ydim))) := by
      have hxmk : HEq x.val (⟨x.val.src, x.val.dst, y_pre.append (y_suf.append r0)⟩ :
          NerveSimplex C ((ydim - yr) + (yr + (x.dim - ydim)))) :=
        NerveSimplex.heq_mk (by change x.dim = _; have := hu; have := hyr; omega) rfl rfl hx_split2
      have ht := (CategoryNerve C).termFace_heq (by omega : x.dim - ydim + yr = yr + (x.dim - ydim))
        (by omega) (by have := hu; omega : x.dim - ydim + yr ≤ x.dim)
        (Nat.le_add_left (yr + (x.dim - ydim)) (ydim - yr)) x.val _ hxmk
      rw [categoryNerve_termFace_append] at ht; exact ht
    have hz_eq := hz_val.trans htf_x
    obtain ⟨hb0, hzdst, hz_p⟩ :=
      nerveSimplex_heq_elim (by have := hu; omega : zdim = yr + (x.dim - ydim)) hz_eq
    have hzdst' : zdst = x.val.dst := hzdst
    have hq_len : yr = zl := hjk
    have hr_len : x.dim - ydim = zdim - zl := by have := hu; omega
    subst hb0; subst hzdst'; subst hq_len
    let r : NervePath C (zdim - yr) b1 x.val.dst := hr_len ▸ r0
    have hr_heq : HEq r0 r := (NervePath.path_cast_heq hr_len r0).symm
    have hzsplit : HEq zpath (y_suf.append r) :=
      hz_p.trans (NervePath.append_heq rfl hr_len rfl rfl rfl HEq.rfl hr_heq)
    have hdim_x : x.dim = ydim + (zdim - yr) := by have := hu; omega
    refine ⟨hrl, y_suf, r, hzsplit, hl, hr, hdim_x, ?_⟩
    exact NerveSimplex.heq_mk hdim_x rfl rfl
      (hsplit_x.trans (NervePath.append_heq rfl hr_len rfl rfl rfl HEq.rfl hr_heq))
  · have hjk : y.rightIdx = z.leftIdx := congrArg SimplexWithInterface.dim hrl
    have hyle := y.rightIdx_le; have hzle := z.leftIdx_le
    have hu : y.dim ≤ x.dim := by have := hzle; omega
    have hzdim : z.dim = x.dim - y.dim + y.rightIdx := by have := hzle; omega
    refine SimplexWithInterface.mem_mcomp_intro hl hjk hr hu hzdim ?_ ?_
    · have hi := (CategoryNerve C).initFace_heq rfl hxdim hu
        (Nat.le_add_right y.dim (z.dim - z.leftIdx)) x.val _ hxval
      rw [categoryNerve_initFace_append] at hi; exact (eq_of_heq hi).symm
    · rcases nervePath_exists_split_suffix hyle y.val.path with ⟨b0, y_pre, y_suf, hsplit_y⟩
      have hy_tf := categoryNerve_termFace_split hyle hsplit_y
      have hz_if := categoryNerve_initFace_split hzle hzsplit
      have hv : HEq (⟨b0, y.val.dst, y_suf⟩ : NerveSimplex C y.rightIdx)
          (⟨z.val.src, y.val.dst, q⟩ : NerveSimplex C z.leftIdx) := by
        rw [← hy_tf, ← hz_if]; change HEq (rightMap y).val (leftMap z).val; rw [hrl]
      obtain ⟨hb0, _, hsuf_q⟩ := nerveSimplex_heq_elim hjk hv
      have hb0' : b0 = z.val.src := hb0
      obtain ⟨hxsrc, hxdst, hxpath0⟩ := nerveSimplex_heq_elim hxdim hxval
      have hqr : HEq (y_suf.append r) z.val.path :=
        (NervePath.append_heq hjk rfl hb0' rfl rfl hsuf_q HEq.rfl).trans hzsplit.symm
      have hxpath : HEq x.val.path (y_pre.append (hb0'.symm ▸ z.val.path)) := by
        refine hxpath0.trans ((NervePath.append_heq (by have := hyle; omega) rfl rfl rfl rfl
          hsplit_y HEq.rfl).trans ((NervePath.append_assoc_heq y_pre y_suf r).trans ?_))
        exact NervePath.append_heq rfl
          (by have := hzle; rw [hjk]; omega : y.rightIdx + (z.dim - z.leftIdx) = z.dim)
          rfl rfl rfl HEq.rfl (hqr.trans (nervePath_src_cast_heq hb0'.symm z.val.path).symm)
      have hxmk : HEq x.val (⟨y.val.src, z.val.dst, y_pre.append (hb0'.symm ▸ z.val.path)⟩ :
          NerveSimplex C ((y.dim - y.rightIdx) + z.dim)) :=
        NerveSimplex.heq_mk
          (by change x.dim = _; have := hxdim; have := hjk; have := hyle; have := hzle; omega)
          hxsrc hxdst hxpath
      have htf := (CategoryNerve C).termFace_heq hzdim.symm (by have := hyle; omega)
        (by have := hyle; have := hzle; omega : x.dim - y.dim + y.rightIdx ≤ x.dim)
        (Nat.le_add_left z.dim (y.dim - y.rightIdx)) x.val _ hxmk
      rw [categoryNerve_termFace_append] at htf
      have hzp : HEq z.val (⟨b0, z.val.dst, hb0'.symm ▸ z.val.path⟩ : NerveSimplex C z.dim) :=
        NerveSimplex.heq_mk rfl hb0'.symm rfl (nervePath_src_cast_heq hb0'.symm z.val.path).symm
      exact hzp.trans htf.symm

/-- Composition in `SimplexWithInterface (CategoryNerve C)` is partial (`IsPartialOp`). -/
theorem isPartialOp_categoryNerve_interface (C : Type u) [CategoryTheory.Category.{v} C] :
    IsPartialOp (SimplexWithInterface (CategoryNerve C)) := by
  rw [isPartialOp_iff]; intro y z x₁ hx₁ x₂ hx₂
  rcases mem_mcomp_categoryNerve_interface_iff.mp hx₁ with
    ⟨_, q₁, r₁, hq₁, hl₁, hr₁, hdim₁, hval₁⟩
  rcases mem_mcomp_categoryNerve_interface_iff.mp hx₂ with
    ⟨_, q₂, r₂, hq₂, hl₂, hr₂, hdim₂, hval₂⟩
  rcases NervePath.append_split_unique (eq_of_heq (hq₁.symm.trans hq₂)) with ⟨_, _, hr_heq⟩
  obtain rfl : r₁ = r₂ := eq_of_heq hr_heq
  exact SimplexWithInterface.ext_heq (hdim₁.trans hdim₂.symm) (hl₁.trans hl₂.symm)
    (hr₁.trans hr₂.symm) (hval₁.trans hval₂.symm)

/-- `SimplexWithInterface (CategoryNerve C)` is $\ell r$-local (`IsLRLocal`). -/
theorem isLRLocal_categoryNerve_interface (C : Type u) [CategoryTheory.Category.{v} C] :
    IsLRLocal (SimplexWithInterface (CategoryNerve C)) := by
  rw [isLRLocal_iff]; intro y z hrl
  have hjk : y.rightIdx = z.leftIdx := congrArg SimplexWithInterface.dim hrl
  have hyle := y.rightIdx_le; have hzle := z.leftIdx_le
  rcases NervePath.exists_split hzle z.val.path with ⟨mid, q, r, hzsplit⟩
  have hif := categoryNerve_initFace_split hzle hzsplit
  have hdst : y.val.dst = mid := by
    have h1 := congrArg (fun s ↦ s.val.dst) hrl
    rw [SimplexWithInterface.rightMap_def, SimplexWithInterface.leftMap_def] at h1
    rw [categoryNerve_termFace_dst, hif] at h1
    exact h1
  subst hdst
  let x : SimplexWithInterface (CategoryNerve C) :=
    ⟨y.dim + (z.dim - z.leftIdx), ⟨y.val.src, z.val.dst, y.val.path.append r⟩,
      y.leftIdx, z.rightIdx, le_trans y.leftIdx_le (Nat.le_add_right _ _),
      le_trans z.rightIdx_le (by omega)⟩
  exact defined_iff.mpr ⟨x, mem_mcomp_categoryNerve_interface_iff.mpr
    ⟨hrl, q, r, hzsplit, rfl, rfl, rfl, HEq.rfl⟩⟩

/-- Partial local $\ell r$-multisemigroup structure on
`SimplexWithInterface (CategoryNerve C)`. -/
@[instance_reducible]
def categoryNerveInterfaceLocalLRMultisemigroup (C : Type u) [CategoryTheory.Category.{v} C] :
    LocalLRMultisemigroup (SimplexWithInterface (CategoryNerve C)) where
  lr_local := isLRLocal_categoryNerve_interface C

end CategoryNerveInterface

end Papers.arxiv_2105_00188
