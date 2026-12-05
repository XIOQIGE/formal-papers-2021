module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.AlgebraRepresentation.OuterTwist
public import Papers.arxiv_2103_00698.AnickAutomorphisms
public import Papers.arxiv_2103_00698.SimpleClosedModules

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Anick-Twisted Simple Modules $S^{f,p}_c$ over $L_K(R_n)$ (`arXiv:2103.00698`)

Formalizes Lemma 3.5 (`\label{Scalarmult}`), Theorem 3.6(1)–(5) (`\label{Irrrep1}`), and finite
presentation of both `SimpleClosedModule K c f` and `TwistedSimpleClosedModule K hn c f p` from
`main.tex` lines 466–553 & 578 (`arXiv:2103.00698`).

## Main declarations

* `Papers.«arxiv-2103.00698».TwistedSimpleClosedModule`,
  `Papers.«arxiv-2103.00698».twistedSimpleClosedGen`: the twisted $L_K(R_n)$-module
  $S^{f, p}_c = (S^f_c)^{\sigma_p}$ built via `Algebra.TwistModule`.
* `Papers.«arxiv-2103.00698».finitePresentation_simpleClosedModule`,
  `Papers.«arxiv-2103.00698».finitePresentation_twistedSimpleClosedModule`: finite presentation over
  `RowFiniteLeavittPathAlgebra`.
* `Papers.«arxiv-2103.00698».realPath_smul_twistedSimpleClosedModule`,
  `Papers.«arxiv-2103.00698».ghostPath_loopPow_smul_twistedSimpleClosedGen`: Lemma 3.5(1)–(2).
* `Papers.«arxiv-2103.00698».isSimpleModule_twistedSimpleClosedModule`,
  `Papers.«arxiv-2103.00698».nonempty_twistedSimpleClosedModule_linearEquiv_iff`,
  `Papers.«arxiv-2103.00698».nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff`,
  `Papers.«arxiv-2103.00698».twistedSimpleClosedEndAlgEquiv`,
  `Papers.«arxiv-2103.00698».twistedSimpleClosedQuotEquiv`: Theorem 3.6(1)–(5).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra Polynomial

/-! ### 1. Carrier $S^{f, p}_c$, twist reduction, and finite presentation of $S^f_c$ -/

section CarrierAndReduction

variable (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n)

/-- The Anick-twisted left $L_K(R_n)$-module $S^{f, p}_c = (S^f_c)^{\sigma_p}$
(`main.tex` lines 466–467), instantiated on the canonical shared `Algebra.TwistModule` carrier. -/
abbrev TwistedSimpleClosedModule
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base)
    (f : Polynomial K) (p : anickRoseSubalgebra K hn) : Type w :=
  Algebra.TwistModule (anickRoseAutomorphism hn p.2).toAlgHom (SimpleClosedModule K c f)

/-- Canonical cyclic generator $z \in S^{f, p}_c$ corresponding to `simpleClosedGen K c f`. -/
noncomputable def twistedSimpleClosedGen
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base)
    (f : Polynomial K) (p : anickRoseSubalgebra K hn) :
    TwistedSimpleClosedModule K hn c f p :=
  Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom
    (SimpleClosedModule K c f) (simpleClosedGen K c f)

/-- Definitional unfolding of `twistedSimpleClosedGen`. -/
theorem twistedSimpleClosedGen_def
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base)
    (f : Polynomial K) (p : anickRoseSubalgebra K hn) :
    twistedSimpleClosedGen K hn c f p =
      Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom
        (SimpleClosedModule K c f) (simpleClosedGen K c f) := by
  rfl

variable {K hn}

/-- Nontriviality of the cyclic generator $z \in S^{f, p}_c$. -/
theorem twistedSimpleClosedGen_ne_zero
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : 0 < c.length) {f : Polynomial K} (hf0 : f.coeff 0 = 1) (hndvd : ¬ f ∣ 1)
    (p : anickRoseSubalgebra K hn) :
    twistedSimpleClosedGen K hn c f p ≠ 0 := by
  intro h0
  apply simpleClosedGen_ne_zero (K := K) hc hf0 hndvd
  have h1 := congrArg
    (Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom
      (SimpleClosedModule K c f)).symm h0
  simpa [twistedSimpleClosedGen] using h1

/-- Every element of $S^{f, p}_c$ has the form `r • twistedSimpleClosedGen K hn c f p`. -/
theorem exists_lpa_smul_twistedSimpleClosedGen
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    {f : Polynomial K} {p : anickRoseSubalgebra K hn}
    (y : TwistedSimpleClosedModule K hn c f p) :
    ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
      y = r • twistedSimpleClosedGen K hn c f p := by
  let φ := anickRoseAutomorphism hn p.2
  obtain ⟨s, hs⟩ := exists_lpa_smul_simpleClosedGen
    ((Algebra.TwistModule.of φ.toAlgHom (SimpleClosedModule K c f)).symm y)
  refine ⟨φ.symm s, ?_⟩
  apply Algebra.TwistModule.ext (f := φ.toAlgHom) (M := SimpleClosedModule K c f)
  rw [twistedSimpleClosedGen_def, Algebra.TwistModule.symm_smul,
    Algebra.TwistModule.of_symm_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    lpa_smul_simpleClosedModule_def, hs]

/-- Composition of Anick automorphisms $\sigma_p \circ \sigma_q^{-1} = \sigma_{p - q}$. -/
theorem anickRoseAutomorphism_trans_symm
    {p q : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
    (hp : p ∈ anickRoseSubalgebra K hn) (hq : q ∈ anickRoseSubalgebra K hn) :
    (anickRoseAutomorphism hn hq).symm.trans (anickRoseAutomorphism hn hp) =
      anickRoseAutomorphism hn (Subalgebra.sub_mem _ hp hq) := by
  refine (existsUnique_anickRoseAutomorphism hn (Subalgebra.sub_mem _ hp hq)).unique ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, anickRoseAutomorphism_symm_petalTwo, map_sub,
        anickRoseAutomorphism_petalTwo, map_mul,
        anickRoseAutomorphism_eq_self_of_mem hn hp
          (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn)),
        anickRoseAutomorphism_eq_self_of_mem hn hp hq, mul_sub]
      abel
    · rw [AlgEquiv.trans_apply, anickRoseAutomorphism_symm_ghost_petalOne, map_add,
        anickRoseAutomorphism_ghost_petalOne, map_mul,
        anickRoseAutomorphism_eq_self_of_mem hn hp hq,
        anickRoseAutomorphism_eq_self_of_mem hn hp
          (ghost_second_mem_anickSubalgebra (petalOne_ne_petalTwo hn)), sub_mul]
      abel
    · rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
        anickRoseAutomorphism_symm_petalTwo, map_sub,
        anickRoseAutomorphism_petalTwo, map_mul,
        anickRoseAutomorphism_eq_self_of_mem hn hq
          (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn)),
        anickRoseAutomorphism_eq_self_of_mem hn hq hp, mul_sub]
      abel
    · rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
        anickRoseAutomorphism_symm_ghost_petalOne, map_add,
        anickRoseAutomorphism_ghost_petalOne, map_mul,
        anickRoseAutomorphism_eq_self_of_mem hn hq hp,
        anickRoseAutomorphism_eq_self_of_mem hn hq
          (ghost_second_mem_anickSubalgebra (petalOne_ne_petalTwo hn)), sub_mul]
      abel
    · intro r hr
      rw [AlgEquiv.trans_apply, anickRoseAutomorphism_symm_eq_self_of_mem hn hq hr,
        anickRoseAutomorphism_eq_self_of_mem hn hp hr]
  · exact ⟨anickRoseAutomorphism_petalTwo hn _, anickRoseAutomorphism_ghost_petalOne hn _,
      anickRoseAutomorphism_symm_petalTwo hn _, anickRoseAutomorphism_symm_ghost_petalOne hn _,
      fun _ h ↦ anickRoseAutomorphism_eq_self_of_mem hn _ h⟩

private noncomputable def twistSymmOfTwistedEquiv
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    {f : Polynomial K} (p q : anickRoseSubalgebra K hn) :
    Algebra.TwistModule (anickRoseAutomorphism hn q.2).symm.toAlgHom
        (TwistedSimpleClosedModule K hn c f p) ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      TwistedSimpleClosedModule K hn c f (p - q) :=
  let eComp :=
    (Algebra.TwistModule.compEquiv (anickRoseAutomorphism hn p.2).toAlgHom
      (anickRoseAutomorphism hn q.2).symm.toAlgHom (SimpleClosedModule K c f)).symm
  have hhom : (anickRoseAutomorphism hn p.2).toAlgHom.comp
      (anickRoseAutomorphism hn q.2).symm.toAlgHom =
      (anickRoseAutomorphism hn (p - q).2).toAlgHom :=
    DFunLike.ext _ _ fun x ↦ AlgEquiv.congr_fun (anickRoseAutomorphism_trans_symm p.2 q.2) x
  eComp.trans (Algebra.TwistModule.homCongr hhom (SimpleClosedModule K c f))

private noncomputable def twistedZeroEquivUntwisted
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base} {f : Polynomial K} :
    TwistedSimpleClosedModule K hn c f 0 ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      SimpleClosedModule K c f :=
  have hhom : (anickRoseAutomorphism hn (0 : anickRoseSubalgebra K hn).2).toAlgHom =
      AlgHom.id K _ :=
    DFunLike.ext _ _ fun x ↦ AlgEquiv.congr_fun (anickRoseAutomorphism_zero (K := K) hn) x
  (Algebra.TwistModule.homCongr hhom (SimpleClosedModule K c f)).trans
    (Algebra.TwistModule.idEquiv (SimpleClosedModule K c f))

private theorem nonempty_twistedLinearEquiv_iff_sub
    {c d : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    {f g : Polynomial K} (p q : anickRoseSubalgebra K hn) :
    Nonempty (TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      TwistedSimpleClosedModule K hn d g q) ↔
      Nonempty (TwistedSimpleClosedModule K hn c f (p - q) ≃ₗ[
          RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        SimpleClosedModule K d g) := by
  let R := RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)
  let σq := anickRoseAutomorphism hn q.2
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have e1 : TwistedSimpleClosedModule K hn c f (p - q) ≃ₗ[R]
        Algebra.TwistModule σq.symm.toAlgHom (TwistedSimpleClosedModule K hn c f p) :=
      (twistSymmOfTwistedEquiv p q).symm
    have e2 : Algebra.TwistModule σq.symm.toAlgHom (TwistedSimpleClosedModule K hn c f p) ≃ₗ[R]
        Algebra.TwistModule σq.symm.toAlgHom (TwistedSimpleClosedModule K hn d g q) :=
      Algebra.TwistModule.congr σq.symm.toAlgHom e
    have e3 : Algebra.TwistModule σq.symm.toAlgHom (TwistedSimpleClosedModule K hn d g q) ≃ₗ[R]
        SimpleClosedModule K d g :=
      Algebra.TwistModule.symmTwistEquiv σq (SimpleClosedModule K d g)
    exact ⟨e1.trans (e2.trans e3)⟩
  · have e1 : TwistedSimpleClosedModule K hn c f p ≃ₗ[R]
        Algebra.TwistModule σq.toAlgHom (TwistedSimpleClosedModule K hn c f (p - q)) := by
      have eA := (Algebra.TwistModule.twistSymmEquiv σq (TwistedSimpleClosedModule K hn c f p)).symm
      exact eA.trans (Algebra.TwistModule.congr σq.toAlgHom (twistSymmOfTwistedEquiv p q))
    have e2 : Algebra.TwistModule σq.toAlgHom (TwistedSimpleClosedModule K hn c f (p - q)) ≃ₗ[R]
        TwistedSimpleClosedModule K hn d g q :=
      Algebra.TwistModule.congr σq.toAlgHom e
    exact ⟨e1.trans e2⟩

end CarrierAndReduction

section FinitePresentationSimpleClosed

/-- Over a finite quiver `V`, for any primitive closed path `c` and `f ∈ Irr(K[x])`,
the simple module $S^f_c$ is finitely presented over `RowFiniteLeavittPathAlgebra K V`
(`main.tex` line 578, citing Theorem 3.2). -/
theorem finitePresentation_simpleClosedModule {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]
    [Finite V] {u : V} (c : Path u u) {f : Polynomial K} (hf0 : f.coeff 0 = 1) :
    Module.FinitePresentation (RowFiniteLeavittPathAlgebra K V) (SimpleClosedModule K c f) := by
  let R := RowFiniteLeavittPathAlgebra K V
  let π : R →ₗ[R] SimpleClosedModule K c f :=
    LinearMap.toSpanSingleton R (SimpleClosedModule K c f) (simpleClosedGen K c f)
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨r, rfl⟩ := exists_lpa_smul_simpleClosedGen y
    exact ⟨r, rfl⟩
  have hker : LinearMap.ker π =
      Submodule.span R ({1 - vertex (k := K) u, evalClosedPathVal K c f} : Set R) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro r hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, lpa_smul_simpleClosedModule_def,
        lpa_smul_simpleClosedGen_eq_zero_iff c hf0] at hr
      obtain ⟨b, hb⟩ := hr
      have hr_eq : r = r • (1 - vertex (k := K) u) + b • evalClosedPathVal K c f := by
        rw [smul_eq_mul, smul_eq_mul, mul_sub, mul_one, ← hb, sub_add_cancel]
      rw [hr_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · intro x hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change x • simpleClosedGen K c f = 0
      rw [lpa_smul_simpleClosedModule_def]
      rcases hx with rfl | rfl
      · rw [Unitization.inr_sub, sub_smul, one_inr_smul_simpleClosedModule,
          vertex_smul_simpleClosedGen, sub_self]
      · exact evalClosedPathVal_smul_simpleClosedGen_self c hf0
  have hfg : (LinearMap.ker π).FG := by
    rw [hker]
    exact Submodule.fg_span ((Set.finite_singleton _).insert _)
  exact Module.finitePresentation_of_surjective π hsurj hfg

end FinitePresentationSimpleClosed

/-! ### 2. Lemma 3.5 (`\label{Scalarmult}`): Twisted scalar multiplication formulas -/

section ScalarMult

variable {K : Type w} [Field K] {n : ℕ} {hn : 2 ≤ n}

private theorem not_mem_toTotalList_petalTwo_of_stem
    {stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hstem : ∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) :
    (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
        Quiver.Total (WeightedRoseQuiver n)) ∉ stem.toTotalList := by
  intro hmem
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hil : i < stem.length := by simpa [Path.length_toTotalList] using hi
  rw [Path.toTotalList_getElem_eq stem hil] at hget
  obtain ⟨hv0, hv1, har⟩ := Quiver.Total.ext_iff.mp hget
  cases hv0; cases hv1
  exact hstem i hil har.eq

private theorem realPath_mem_anickRoseSubalgebra_of_not_mem
    {u w : WeightedRoseQuiver n} {s : Path u w}
    (hs : (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
        Quiver.Total (WeightedRoseQuiver n)) ∉ s.toTotalList) :
    realPath (k := K) s ∈ anickRoseSubalgebra K hn := by
  induction s with
  | nil =>
    rw [realPath_nil]
    exact vertex_mem_anickSubalgebra _ _ _
  | @cons _ _ s' e ih =>
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton, not_or] at hs
    rw [realPath_cons]
    exact Subalgebra.mul_mem _ (ih hs.1) (arrow_mem_anickSubalgebra _ _ e (Ne.symm hs.2))

private theorem realPath_mem_anickRoseSubalgebra_of_ne_petalTwo
    {stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hstem : ∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) :
    realPath (k := K) stem ∈ anickRoseSubalgebra K hn :=
  realPath_mem_anickRoseSubalgebra_of_not_mem (not_mem_toTotalList_petalTwo_of_stem hstem)

private theorem anickRoseAutomorphism_realPath_special
    (p : anickRoseSubalgebra K hn)
    {stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hstem : ∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn)
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : c = stem.cons (petalTwo hn)) :
    anickRoseAutomorphism hn p.2 (realPath (k := K) c) =
      realPath (k := K) c + realPath (k := K) (stem.cons (petalOne hn)) * p.1 := by
  subst hc
  rw [realPath_cons, map_mul,
    anickRoseAutomorphism_eq_self_of_mem hn p.2
      (realPath_mem_anickRoseSubalgebra_of_ne_petalTwo hstem),
    anickRoseAutomorphism_petalTwo, mul_add, ← realPath_cons, ← mul_assoc, ← realPath_cons]

private theorem anickRoseAutomorphism_ghostPath_mul_realPath_of_not_mem
    (p : anickRoseSubalgebra K hn) {u w : WeightedRoseQuiver n} {s : Path u w}
    (hs : (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
        Quiver.Total (WeightedRoseQuiver n)) ∉ s.toTotalList) :
    anickRoseAutomorphism hn p.2 (ghostPath (k := K) s) * realPath (k := K) s = 1 := by
  induction s with
  | nil =>
    cases u
    rw [ghostPath_nil, realPath_nil, vertex_weightedRose_base_eq_one, map_one, one_mul]
  | @cons b c s' e ih =>
    cases b; cases c
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton, not_or] at hs
    rw [ghostPath_cons, realPath_cons, map_mul, mul_assoc, ← mul_assoc _ (realPath s'),
      ih hs.1, one_mul]
    by_cases he1 : e = petalOne hn
    · subst he1
      rw [anickRoseAutomorphism_ghost_petalOne, sub_mul,
        ghost_mul_arrow_self, vertex_weightedRose_base_eq_one, mul_assoc p.1,
        ghost_mul_arrow_of_ne (x := ⟨_, petalTwo hn⟩) (y := ⟨_, petalOne hn⟩)
          (fun h ↦ petalOne_ne_petalTwo hn (Sigma.mk.inj h).2.eq.symm),
        mul_zero, sub_zero]
    · have hmem : ghost (k := K) e ∈ anickRoseSubalgebra K hn :=
        ghost_mem_anickSubalgebra _ _ e fun h ↦ he1 (Quiver.Total.ext_iff.mp h).2.2.eq
      rw [anickRoseAutomorphism_eq_self_of_mem hn p.2 hmem, ghost_mul_arrow_self,
        vertex_weightedRose_base_eq_one]

private theorem anickRoseAutomorphism_ghostPath_mul_realPath_special
    (p : anickRoseSubalgebra K hn)
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) :
    anickRoseAutomorphism hn p.2 (ghostPath (k := K) c) * realPath (k := K) c = 1 := by
  obtain ⟨stem, hstem, rfl⟩ := isSpecialClosedPath_iff.mp hc
  rw [ghostPath_cons, realPath_cons, map_mul,
    anickRoseAutomorphism_eq_self_of_mem hn p.2 (ghost_second_mem_anickSubalgebra
      (petalOne_ne_petalTwo hn)),
    mul_assoc, ← mul_assoc _ (realPath stem),
    anickRoseAutomorphism_ghostPath_mul_realPath_of_not_mem p
      (not_mem_toTotalList_petalTwo_of_stem hstem),
    one_mul, ghost_mul_arrow_self, vertex_weightedRose_base_eq_one]

private theorem anickRoseAutomorphism_ghostPath_loopPow_mul_realPath
    (p : anickRoseSubalgebra K hn)
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (m : ℕ) :
    anickRoseAutomorphism hn p.2 (ghostPath (k := K) (c.loopPow m)) *
      realPath (k := K) (c.loopPow m) = 1 := by
  induction m with
  | zero => rw [Path.loopPow_zero, ghostPath_nil, realPath_nil, vertex_weightedRose_base_eq_one,
      map_one, one_mul]
  | succ m ih =>
    rw [Path.loopPow_succ', ghostPath_comp, realPath_comp, map_mul, mul_assoc,
      ← mul_assoc (anickRoseAutomorphism hn p.2 (ghostPath c)),
      anickRoseAutomorphism_ghostPath_mul_realPath_special p hc, one_mul, ih]

/-- **Lemma 3.5(1)** (`\label{Scalarmult}`, `main.tex` line 472): in the twisted module
$S^{f, p}_c$ with $c = \mathrm{stem} \cdot e_2 \in C_s(R_n)$, left multiplication by $c$
satisfies $c * y = c y + (\mathrm{stem} \cdot e_1) p y$. -/
theorem realPath_smul_twistedSimpleClosedModule
    {stem c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hstem : ∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn)
    (hc : c = stem.cons (petalTwo hn))
    (f : Polynomial K) (p : anickRoseSubalgebra K hn)
    (y : TwistedSimpleClosedModule K hn c f p) :
    realPath (k := K) c • y =
      Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom (SimpleClosedModule K c f)
          (realPath (k := K) c •
            (Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom
              (SimpleClosedModule K c f)).symm y) +
        (realPath (k := K) (stem.cons (petalOne hn)) * p.1) • y := by
  let φ := anickRoseAutomorphism hn p.2
  have hmem : realPath (k := K) (stem.cons (petalOne hn)) * p.1 ∈ anickRoseSubalgebra K hn := by
    rw [realPath_cons]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (realPath_mem_anickRoseSubalgebra_of_ne_petalTwo hstem)
      (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn))) p.2
  apply Algebra.TwistModule.ext (f := φ.toAlgHom) (M := SimpleClosedModule K c f)
  rw [map_add, Algebra.TwistModule.symm_smul, Algebra.TwistModule.of_symm_apply,
    Algebra.TwistModule.symm_smul]
  change φ (realPath (k := K) c) • _ =
    _ + φ (realPath (k := K) (stem.cons (petalOne hn)) * p.1) • _
  rw [anickRoseAutomorphism_realPath_special p hstem hc,
    anickRoseAutomorphism_eq_self_of_mem hn p.2 hmem, add_smul]

/-- **Lemma 3.5(2)** (`\label{Scalarmult}`, `main.tex` line 474): in $S^{f, p}_c$, the powers
$(c^*)^m$ act on the generator $z$ identically as in the untwisted module $S^f_c$, i.e.,
$(c^*)^m * z = (c^*)^m z$ for all $m$. -/
theorem ghostPath_loopPow_smul_twistedSimpleClosedGen
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (f : Polynomial K) (p : anickRoseSubalgebra K hn)
    (m : ℕ) :
    ghostPath (k := K) (c.loopPow m) • twistedSimpleClosedGen K hn c f p =
      Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom (SimpleClosedModule K c f)
        (ghostPath (k := K) (c.loopPow m) • simpleClosedGen K c f) := by
  let φ := anickRoseAutomorphism hn p.2
  apply Algebra.TwistModule.ext (f := φ.toAlgHom) (M := SimpleClosedModule K c f)
  rw [twistedSimpleClosedGen_def, Algebra.TwistModule.symm_smul,
    Algebra.TwistModule.of_symm_apply, Algebra.TwistModule.of_symm_apply]
  change (φ (ghostPath (k := K) (c.loopPow m)) :
      LPAUnitization K (WeightedRoseQuiver n)) • simpleClosedGen K c f = _
  rw [lpa_smul_simpleClosedModule_def, ghostPath_loopPow_smul_simpleClosedGen c f m]
  conv_lhs => rhs; rw [simpleClosedGen_eq_loopPow_tailPoly c f m]
  rw [← mul_smul]
  simp only [← Unitization.inr_mul]
  rw [← mul_assoc, anickRoseAutomorphism_ghostPath_loopPow_mul_realPath p hc m, one_mul]

end ScalarMult

/-! ### 3. Theorem 3.6 (`\label{Irrrep1}`):
Simplicity, endomorphisms, presentation, and classification -/

section Theorem36

variable {K : Type w} [Field K] {n : ℕ} {hn : 2 ≤ n}

/-- **Theorem 3.6(1)** (`\label{Irrrep1}`, `main.tex` line 491): $S^{f, p}_c$ is a simple left
`RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)`-module. -/
theorem isSimpleModule_twistedSimpleClosedModule
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) {f : Polynomial K} (hf : IsConstOneIrreducible f)
    (p : anickRoseSubalgebra K hn) :
    IsSimpleModule (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
      (TwistedSimpleClosedModule K hn c f p) := by
  rw [Algebra.TwistModule.isSimpleModule_iff]
  exact isSimpleModule_simpleClosedModule_unital hc.isPrimitiveClosed hf

/-- **Theorem 3.6(4)** (`\label{Irrrep1}`, `main.tex` line 497):
$\mathrm{End}_{L_K(R_n)}(S^{f, p}_c) \cong K[x]/(f)$ as $K$-algebras. -/
noncomputable def twistedSimpleClosedEndAlgEquiv
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) {f : Polynomial K} (hf : IsConstOneIrreducible f)
    (p : anickRoseSubalgebra K hn) :
    Module.End (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (TwistedSimpleClosedModule K hn c f p) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span ({f} : Set (Polynomial K))) :=
  (Algebra.TwistModule.endAlgEquiv (anickRoseAutomorphism hn p.2)
    (SimpleClosedModule K c f)).symm.trans
      (simpleClosedUnitalEndAlgEquiv hc.isPrimitiveClosed hf)

/-- **Theorem 3.6(5)** (`\label{Irrrep1}`, `main.tex` line 499):
$S^{f, p}_c \cong L_K(R_n) / L_K(R_n) f(\sigma_p^{-1}(c))$ as left $L_K(R_n)$-modules. -/
noncomputable def twistedSimpleClosedQuotEquiv
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base)
    {f : Polynomial K} (hf : IsConstOneIrreducible f)
    (p : anickRoseSubalgebra K hn) :
    TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) ⧸
        Submodule.span (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
          {Polynomial.aeval ((anickRoseAutomorphism hn p.2).symm (realPath (k := K) c)) f}) := by
  let R := RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)
  let φ := anickRoseAutomorphism hn p.2
  let π : R →ₗ[R] TwistedSimpleClosedModule K hn c f p :=
    LinearMap.toSpanSingleton R (TwistedSimpleClosedModule K hn c f p)
      (twistedSimpleClosedGen K hn c f p)
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨r, rfl⟩ := exists_lpa_smul_twistedSimpleClosedGen y
    exact ⟨r, by simp [π]⟩
  obtain ⟨_, hf0⟩ := isConstOneIrreducible_iff.mp hf
  have hker : LinearMap.ker π =
      Submodule.span R {Polynomial.aeval (φ.symm (realPath (k := K) c)) f} := by
    ext r
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Submodule.mem_span_singleton]
    have hsmul : r • twistedSimpleClosedGen K hn c f p = 0 ↔
        (φ r : LPAUnitization K (WeightedRoseQuiver n)) • simpleClosedGen K c f = 0 := by
      rw [twistedSimpleClosedGen_def, Algebra.TwistModule.smul_of]
      change Algebra.TwistModule.of φ.toAlgHom (SimpleClosedModule K c f)
          ((φ r : R) • simpleClosedGen K c f) = 0 ↔ _
      rw [lpa_smul_simpleClosedModule_def]
      constructor
      · intro h
        have h' := congrArg
          (Algebra.TwistModule.of φ.toAlgHom (SimpleClosedModule K c f)).symm h
        simpa using h'
      · intro h
        rw [h, map_zero]
    have hev : Polynomial.aeval (φ.symm (realPath (k := K) c)) f =
        φ.symm (evalClosedPathVal K c f) := by
      rw [evalClosedPathVal_weightedRose_eq_aeval]
      exact Polynomial.aeval_algHom_apply φ.symm.toAlgHom (realPath (k := K) c) f
    rw [hsmul, hev, lpa_smul_simpleClosedGen_eq_zero_iff c hf0,
      vertex_weightedRose_base_eq_one, mul_one]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨φ.symm b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨φ b, ?_⟩⟩
    · rw [smul_eq_mul, ← map_mul, hb, φ.symm_apply_apply]
    · rw [smul_eq_mul] at hb
      rw [← φ.apply_symm_apply (evalClosedPathVal K c f), ← map_mul, hb]
  exact (π.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)

/-- Every Anick-twisted simple module $S^{f, p}_c$ is finitely presented over $L_K(R_n)$
(`main.tex` line 578, citing Theorem 3.6). -/
theorem finitePresentation_twistedSimpleClosedModule
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base)
    {f : Polynomial K} (hf : IsConstOneIrreducible f)
    (p : anickRoseSubalgebra K hn) :
    Module.FinitePresentation (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
      (TwistedSimpleClosedModule K hn c f p) := by
  let R := RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)
  let I := Submodule.span R
    {Polynomial.aeval ((anickRoseAutomorphism hn p.2).symm (realPath (k := K) c)) f}
  let e := (twistedSimpleClosedQuotEquiv (K := K) c hf p).symm
  have hfg : I.FG := Submodule.fg_span (Set.finite_singleton _)
  have : Module.FinitePresentation R (R ⧸ I) :=
    Module.finitePresentation_of_surjective I.mkQ (Submodule.mkQ_surjective I) (by simpa using hfg)
  exact Module.finitePresentation_of_surjective e.toLinearMap e.surjective
    (by rw [LinearEquiv.ker]; exact Submodule.fg_bot)

private theorem dvd_of_isUnit_constOne_eq {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) (hdvd : g ∣ f) : f = g := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨hg_irr, hg0⟩ := isConstOneIrreducible_iff.mp hg
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hf_irr.isUnit_or_isUnit hu).resolve_left hg_irr.not_isUnit
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu_unit
  have hr1 : r = 1 := by
    have hc0 := congrArg (fun P : Polynomial K ↦ P.coeff 0) hu
    rw [← hr, Polynomial.coeff_mul_C, hf0, hg0, one_mul] at hc0
    exact hc0.symm
  rw [hu, ← hr, hr1, map_one, mul_one]

private theorem exists_cyclicRotation_of_twisted_equiv_simpleClosed
    {c α : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hα : α.IsPrimitiveClosed)
    {f g : Polynomial K} (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g)
    {p : anickRoseSubalgebra K hn}
    (e : TwistedSimpleClosedModule K hn c f p
      ≃ₗ[RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        SimpleClosedModule K α g) :
    c.IsCyclicRotation α := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨_, hg0⟩ := isConstOneIrreducible_iff.mp hg
  obtain ⟨s, β, q, _, _, hez⟩ :=
    exists_distinctRay_rep_simpleClosedModule hα hg0 (e (twistedSimpleClosedGen K hn c f p))
  have hex : ∃ i₀ : Fin s,
      prependPeriodicRay c hc.isPrimitiveClosed.length_pos ⟨WeightedRoseQuiver.base, Path.nil⟩ =
        prependPeriodicRay α hα.length_pos (β i₀) := by
    by_contra hnone; push Not at hnone
    obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_zero (K := K)
      hc.isPrimitiveClosed.length_pos hα.length_pos g β q hnone
    have h0 : e (ghostPath (k := K) (c.loopPow L) • twistedSimpleClosedGen K hn c f p) = 0 := by
      rw [map_smul, hez, lpa_smul_simpleClosedModule_def]
      simpa [Path.nil_comp] using hL L le_rfl
    have hgz : (evalClosedPathVal K c (tailPoly f ^ L) :
        LPAUnitization K (WeightedRoseQuiver n)) • simpleClosedGen K c f = 0 := by
      rw [← ghostPath_loopPow_smul_simpleClosedGen, ← lpa_smul_simpleClosedModule_def]
      have h1 := e.injective (h0.trans (map_zero e).symm)
      rw [ghostPath_loopPow_smul_twistedSimpleClosedGen hc f p L] at h1
      have h2 := congrArg
        (Algebra.TwistModule.of (anickRoseAutomorphism hn p.2).toAlgHom
          (SimpleClosedModule K c f)).symm h1
      simpa using h2
    have hdvd :=
      (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.isPrimitiveClosed.length_pos hf0
        _).mp hgz
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    exact not_dvd_tailPoly hf (hprime.dvd_of_dvd_pow hdvd)
  obtain ⟨i₀, hi₀⟩ := hex
  have htail : (c.periodicInfinitePath hc.isPrimitiveClosed.length_pos).TailEquiv
      (α.periodicInfinitePath hα.length_pos) := by
    have hnil : prependPeriodicRay c hc.isPrimitiveClosed.length_pos
        ⟨WeightedRoseQuiver.base, Path.nil⟩ =
        c.periodicInfinitePath hc.isPrimitiveClosed.length_pos := by
      rw [prependPeriodicRay_def]
      exact InfinitePath.prependPath_of_length_zero _ _ (by simp)
    rw [← hnil, hi₀, prependPeriodicRay_def]
    exact InfinitePath.tailEquiv_prependPath (α.periodicInfinitePath hα.length_pos)
      ((β i₀).2.cast rfl (Path.periodicInfinitePath_vertex_zero α hα.length_pos).symm)
  exact (Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc.isPrimitiveClosed hα).mp
    htail

private theorem ghostPath_loopPow_smul_eval_simpleClosedGen
    {v : WeightedRoseQuiver n} (c : Path v v) (g : Polynomial K) (a : Polynomial K) (i : ℕ) :
    ghostPath (k := K) (c.loopPow i) •
      ((evalClosedPathVal K c a : LPAUnitization K (WeightedRoseQuiver n)) •
        simpleClosedGen K c g) =
      (evalClosedPathVal K c (a * tailPoly g ^ i) :
        LPAUnitization K (WeightedRoseQuiver n)) • simpleClosedGen K c g := by
  cases v
  rw [lpa_smul_simpleClosedModule_def]
  conv_lhs => rhs; rhs; rw [simpleClosedGen_eq_loopPow_tailPoly c g i]
  rw [← mul_smul, ← mul_smul]
  simp only [← Unitization.inr_mul]
  have hcomm : evalClosedPathVal K c a * realPath (c.loopPow i) =
      realPath (c.loopPow i) * evalClosedPathVal K c a := by
    rw [← evalClosedPathVal_X_pow c i, ← evalClosedPathVal_mul, ← evalClosedPathVal_mul,
      mul_comm]
  rw [mul_assoc (ghostPath _), ← mul_assoc (evalClosedPathVal K c a), hcomm,
    mul_assoc (realPath _), ← mul_assoc (ghostPath _), ghostPath_mul_realPath_self,
    vertex_weightedRose_base_eq_one, one_mul, ← evalClosedPathVal_mul]

private theorem twistedSimpleClosedModule_equiv_simpleClosed_same_mp
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g)
    {p : anickRoseSubalgebra K hn}
    (e : TwistedSimpleClosedModule K hn c f p
      ≃ₗ[RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)] SimpleClosedModule K c g) :
    f = g ∧ ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
      p.1 = r * evalClosedPathVal K c f := by
  let R := RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)
  let σp := anickRoseAutomorphism hn p.2
  let z_p := twistedSimpleClosedGen K hn c f p
  let z := simpleClosedGen K c f
  let z' := simpleClosedGen K c g
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨hg_irr, hg0⟩ := isConstOneIrreducible_iff.mp hg
  obtain ⟨stem, hstem, hcs⟩ := isSpecialClosedPath_iff.mp hc
  obtain ⟨d, β, q, hinj, hndvd, hez⟩ :=
    exists_distinctRay_rep_simpleClosedModule hc.isPrimitiveClosed hg0 (e z_p)
  have hex : ∃ i₀ : Fin d,
      prependPeriodicRay c hc.isPrimitiveClosed.length_pos
          ⟨WeightedRoseQuiver.base, Path.nil⟩ =
        prependPeriodicRay c hc.isPrimitiveClosed.length_pos (β i₀) := by
    by_contra hnone; push Not at hnone
    obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_zero (K := K)
      hc.isPrimitiveClosed.length_pos hc.isPrimitiveClosed.length_pos g β q hnone
    have h0 : e (ghostPath (k := K) (c.loopPow L) • z_p) = 0 := by
      rw [map_smul, hez, lpa_smul_simpleClosedModule_def]
      simpa [Path.nil_comp] using hL L le_rfl
    have hgz : (evalClosedPathVal K c (tailPoly f ^ L) :
        LPAUnitization K (WeightedRoseQuiver n)) • z = 0 := by
      rw [← ghostPath_loopPow_smul_simpleClosedGen, ← lpa_smul_simpleClosedModule_def]
      have h1 := e.injective (h0.trans (map_zero e).symm)
      rw [ghostPath_loopPow_smul_twistedSimpleClosedGen hc f p L] at h1
      simpa using congrArg (Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f)).symm h1
    have hdvd :=
      (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.isPrimitiveClosed.length_pos hf0
        _).mp hgz
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    exact not_dvd_tailPoly hf (hprime.dvd_of_dvd_pow hdvd)
  obtain ⟨i₀, hi₀⟩ := hex
  rcases hβ0 : β i₀ with ⟨u₀, α₀⟩
  rw [hβ0] at hi₀
  obtain ⟨hu, hloop⟩ := (prependPeriodicRay_eq_iff hc.isPrimitiveClosed).mp hi₀
  cases u₀
  have hα₀ : ∃ t : ℕ, α₀ = c.loopPow t := by
    rcases hloop with ⟨t, ht⟩ | ⟨k, hk⟩
    · exact ⟨t, by simpa using ht⟩
    · have hlen := congrArg Path.length hk
      simp only [Path.length_cast, Path.length_nil, Path.length_comp] at hlen
      exact ⟨0, (Path.eq_nil_of_length_zero α₀ (by omega)).trans (Path.loopPow_zero c).symm⟩
  obtain ⟨t, rfl⟩ := hα₀
  obtain ⟨L, hL⟩ :=
    ghostPath_smul_distinctRay_sum_eq_term (K := K) hc.isPrimitiveClosed.length_pos g β q hinj i₀
  let k : ℕ := t + L
  let a : Polynomial K := q i₀ * tailPoly g ^ L
  have ha_ndvd : ¬ g ∣ a := not_dvd_mul_tailPoly_pow hg (hndvd i₀) L
  have hk_base : e (ghostPath (k := K) (c.loopPow k) • z_p) =
      (evalClosedPathVal K c a : LPAUnitization K (WeightedRoseQuiver n)) • z' := by
    rw [map_smul, hez, lpa_smul_simpleClosedModule_def]
    have hstep := hL L le_rfl
    have heq : ∀ {γ : Σ u : WeightedRoseQuiver n,
        Path u (@WeightedRoseQuiver.base n)}, γ = ⟨.base, c.loopPow t⟩ →
        ghostPath (k := K) (γ.2.comp (c.loopPow L)) = ghostPath (k := K) (c.loopPow (t + L)) := by
      rintro _ rfl; rw [← Path.loopPow_add]
    rwa [heq hβ0] at hstep
  have hk_shift (i : ℕ) : e (ghostPath (k := K) (c.loopPow (k + i)) • z_p) =
      (evalClosedPathVal K c (a * tailPoly g ^ i) :
        LPAUnitization K (WeightedRoseQuiver n)) • z' := by
    have hcomp : ghostPath (k := K) (c.loopPow (k + i)) =
        ghostPath (k := K) (c.loopPow i) * ghostPath (k := K) (c.loopPow k) := by
      rw [Path.loopPow_add, ghostPath_comp]
    rw [hcomp, mul_smul, map_smul, hk_base, ghostPath_loopPow_smul_eval_simpleClosedGen]
  let w0 : SimpleClosedModule K c f :=
    (evalClosedPathVal K c (tailPoly f ^ (k + 1)) : LPAUnitization K (WeightedRoseQuiver n)) • z
  have hcw0 : realPath (k := K) c • w0 =
      (evalClosedPathVal K c (tailPoly f ^ k) : LPAUnitization K (WeightedRoseQuiver n)) • z := by
    dsimp [w0]
    rw [lpa_smul_simpleClosedModule_def, ← mul_smul, ← Unitization.inr_mul,
      ← evalClosedPathVal_X c, ← evalClosedPathVal_mul,
      show Polynomial.X * tailPoly f ^ (k + 1) =
        tailPoly f ^ k * (Polynomial.X * tailPoly f) by rw [pow_succ]; ring,
      evalClosedPathVal_mul, Unitization.inr_mul, mul_smul, ← simpleClosedGen_eq_tail c f]
  have hzp_k1 : ghostPath (k := K) (c.loopPow (k + 1)) • z_p =
      Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f) w0 := by
    rw [ghostPath_loopPow_smul_twistedSimpleClosedGen hc f p (k + 1),
      lpa_smul_simpleClosedModule_def, ghostPath_loopPow_smul_simpleClosedGen]
  have hzp_k : ghostPath (k := K) (c.loopPow k) • z_p =
      Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f)
        ((evalClosedPathVal K c (tailPoly f ^ k) :
          LPAUnitization K (WeightedRoseQuiver n)) • z) := by
    rw [ghostPath_loopPow_smul_twistedSimpleClosedGen hc f p k,
      lpa_smul_simpleClosedModule_def, ghostPath_loopPow_smul_simpleClosedGen]
  have hc_twist : realPath (k := K) c • (ghostPath (k := K) (c.loopPow (k + 1)) • z_p) =
      ghostPath (k := K) (c.loopPow k) • z_p +
        (realPath (k := K) (stem.cons (petalOne hn)) * p.1) •
          (ghostPath (k := K) (c.loopPow (k + 1)) • z_p) := by
    rw [hzp_k1, realPath_smul_twistedSimpleClosedModule hstem hcs f p,
      Algebra.TwistModule.of_symm_apply, hcw0, hzp_k]
  have hdiff_zero :
      ((realPath (k := K) (stem.cons (petalOne hn)) * p.1) •
        (evalClosedPathVal K c (a * tailPoly g) :
          LPAUnitization K (WeightedRoseQuiver n)) • z') = 0 := by
    have h1 := congrArg e hc_twist
    rw [map_smul e (realPath (k := K) c), map_add,
      map_smul e (realPath (k := K) (stem.cons (petalOne hn)) * p.1),
      hk_shift 1, hk_base, pow_one] at h1
    have hleft : realPath (k := K) c •
        ((evalClosedPathVal K c (a * tailPoly g) :
          LPAUnitization K (WeightedRoseQuiver n)) • z') =
        (evalClosedPathVal K c a : LPAUnitization K (WeightedRoseQuiver n)) • z' := by
      rw [lpa_smul_simpleClosedModule_def, ← mul_smul, ← Unitization.inr_mul,
        ← evalClosedPathVal_X c, ← evalClosedPathVal_mul,
        show Polynomial.X * (a * tailPoly g) = a * (Polynomial.X * tailPoly g) by ring,
        evalClosedPathVal_mul, Unitization.inr_mul, mul_smul, ← simpleClosedGen_eq_tail c g]
    rw [hleft] at h1
    exact (add_eq_left.mp h1.symm)
  have hpg0 : (p.1 * evalClosedPathVal K c (a * tailPoly g) : R) • z' = 0 := by
    have h2 := congrArg (ghostPath (k := K) (stem.cons (petalOne hn)) • ·) hdiff_zero
    rw [smul_zero, ← mul_smul, ← mul_assoc, ghostPath_mul_realPath_self,
      vertex_weightedRose_base_eq_one, one_mul, lpa_smul_simpleClosedModule_def,
      ← mul_smul, ← Unitization.inr_mul, ← lpa_smul_simpleClosedModule_def] at h2
    exact h2
  have hpg_mul : ∃ b : R, p.1 * evalClosedPathVal K c (a * tailPoly g) =
      b * evalClosedPathVal K c g := by
    obtain ⟨b, hb⟩ := (lpa_smul_simpleClosedGen_eq_zero_iff c hg0
      (p.1 * evalClosedPathVal K c (a * tailPoly g))).mp hpg0
    rw [vertex_weightedRose_base_eq_one, mul_one] at hb
    exact ⟨b, hb.symm⟩
  obtain ⟨b, hb⟩ := hpg_mul
  obtain ⟨α, βg, hbez⟩ := hg_irr.coprime_iff_not_dvd.mpr (not_dvd_mul_tailPoly_pow hg ha_ndvd 1)
  have hbez1 : evalClosedPathVal K c (a * tailPoly g) * evalClosedPathVal K c βg +
      evalClosedPathVal K c α * evalClosedPathVal K c g = 1 := by
    rw [← evalClosedPathVal_mul, ← evalClosedPathVal_mul, ← evalClosedPathVal_add,
      show a * tailPoly g * βg + α * g = 1 by
        rw [← pow_one (tailPoly g), mul_comm (a * tailPoly g ^ 1) βg, add_comm]
        exact hbez,
      evalClosedPathVal_one, vertex_weightedRose_base_eq_one]
  have hp_div_g : ∃ r : R, p.1 = r * evalClosedPathVal K c g := by
    refine ⟨b * evalClosedPathVal K c βg + p.1 * evalClosedPathVal K c α, ?_⟩
    calc p.1 = p.1 * 1 := (mul_one _).symm
      _ = p.1 * (evalClosedPathVal K c (a * tailPoly g) * evalClosedPathVal K c βg +
            evalClosedPathVal K c α * evalClosedPathVal K c g) := by rw [hbez1]
      _ = (b * evalClosedPathVal K c g) * evalClosedPathVal K c βg +
            p.1 * evalClosedPathVal K c α * evalClosedPathVal K c g := by
          rw [mul_add, ← mul_assoc p.1, hb, ← mul_assoc p.1]
      _ = (b * evalClosedPathVal K c βg + p.1 * evalClosedPathVal K c α) *
            evalClosedPathVal K c g := by
          have hcomm : evalClosedPathVal K c g * evalClosedPathVal K c βg =
              evalClosedPathVal K c βg * evalClosedPathVal K c g := by
            rw [← evalClosedPathVal_mul, ← evalClosedPathVal_mul, mul_comm]
          rw [add_mul, mul_assoc b, hcomm, ← mul_assoc b]
  let s := f.natDegree
  have hsum_f_z : (∑ m ∈ Finset.range (s + 1),
      f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z)) = 0 := by
    have hitem (m : ℕ) (hm : m ∈ Finset.range (s + 1)) :
        f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z) =
          f.coeff m • ((ghostPath (k := K) (c.loopPow (k + s)) *
            realPath (k := K) (c.loopPow m)) • z) := by
      have hmle : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hadd : k + s = m + (k + (s - m)) := by omega
      conv_rhs =>
        rw [hadd, Path.loopPow_add, ghostPath_comp, mul_assoc, ghostPath_mul_realPath_self,
          vertex_weightedRose_base_eq_one, mul_one]
    rw [Finset.sum_congr rfl hitem]
    simp_rw [← smul_assoc, ← mul_smul_comm, mul_smul]
    rw [← Finset.smul_sum, ← Finset.sum_smul]
    have hfz : (∑ m ∈ Finset.range (s + 1), f.coeff m • realPath (k := K) (c.loopPow m)) •
        z = 0 := by
      have hfsum : (∑ m ∈ Finset.range (s + 1), f.coeff m • realPath (k := K) (c.loopPow m)) =
          evalClosedPathVal K c f := by
        rw [evalClosedPathVal_eq_sum]
        refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)).symm
        · rw [Finset.mem_range, Nat.lt_succ_iff]
          exact Polynomial.le_natDegree_of_mem_supp m hm
        · rw [Polynomial.mem_support_iff, not_not] at hm
          simp [hm]
      rw [hfsum, lpa_smul_simpleClosedModule_def,
        evalClosedPathVal_smul_simpleClosedGen_self c hf0]
    rw [hfz, smul_zero]
  have hsum_f_zp : (∑ m ∈ Finset.range (s + 1),
      f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z_p)) = 0 := by
    have hstep (m : ℕ) :
        f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z_p) =
          Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f)
            (f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z)) := by
      rw [ghostPath_loopPow_smul_twistedSimpleClosedGen hc f p (k + (s - m))]
      exact (map_smul (Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f))
        (f.coeff m) _).symm
    rw [Finset.sum_congr rfl fun m _ ↦ hstep m, ← map_sum, hsum_f_z, map_zero]
  have hesum : (evalClosedPathVal K c (a * tailPoly g ^ s * f) :
      LPAUnitization K (WeightedRoseQuiver n)) • z' = 0 := by
    have h0 := congrArg e hsum_f_zp
    rw [map_zero, map_sum] at h0
    have hterm (m : ℕ) (hm : m ∈ Finset.range (s + 1)) :
        e (f.coeff m • (ghostPath (k := K) (c.loopPow (k + (s - m))) • z_p)) =
          (f.coeff m • evalClosedPathVal K c (a * tailPoly g ^ s * Polynomial.X ^ m)) •
            z' := by
      have hmle : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← algebraMap_smul R (f.coeff m), map_smul, algebraMap_smul, hk_shift (s - m)]
      dsimp only [z']
      conv_lhs => rhs; rhs; rw [simpleClosedGen_eq_loopPow_tailPoly c g m]
      simp_rw [← mul_smul, ← Unitization.inr_mul]
      rw [← evalClosedPathVal_X_pow c m, ← evalClosedPathVal_mul, ← evalClosedPathVal_mul,
        ← lpa_smul_simpleClosedModule_def, ← smul_assoc]
      refine congrArg (fun P ↦ (f.coeff m • evalClosedPathVal K c P) • z') ?_
      calc a * tailPoly g ^ (s - m) * (Polynomial.X ^ m * tailPoly g ^ m)
          = a * (tailPoly g ^ (s - m) * tailPoly g ^ m) * Polynomial.X ^ m := by ring
        _ = a * tailPoly g ^ ((s - m) + m) * Polynomial.X ^ m := by rw [pow_add]
        _ = a * tailPoly g ^ s * Polynomial.X ^ m := by rw [Nat.sub_add_cancel hmle]
    rw [Finset.sum_congr rfl hterm] at h0
    have hfsum : (∑ m ∈ Finset.range (s + 1),
        f.coeff m • evalClosedPathVal K c (a * tailPoly g ^ s * Polynomial.X ^ m)) =
        evalClosedPathVal K c (a * tailPoly g ^ s * f) := by
      simp_rw [evalClosedPathVal_weightedRose_eq_aeval, ← map_smul, ← map_sum]
      congr 1
      simp_rw [← mul_smul_comm]
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [s]
      have h1 := f.as_sum_range_C_mul_X_pow
      conv_rhs => rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul]
    rw [← Finset.sum_smul, hfsum, lpa_smul_simpleClosedModule_def] at h0
    exact h0
  have hdvd : g ∣ a * tailPoly g ^ s * f :=
    (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.isPrimitiveClosed.length_pos hg0 _).mp
      hesum
  have hprime_g : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hg_dvd_f : g ∣ f :=
    ((hprime_g.dvd_or_dvd hdvd).resolve_left
      (fun h ↦ (hprime_g.dvd_or_dvd h).elim ha_ndvd
        (fun hs ↦ not_dvd_tailPoly hg (hprime_g.dvd_of_dvd_pow hs))))
  have hfg : f = g := dvd_of_isUnit_constOne_eq hf hg hg_dvd_f
  subst hfg
  exact ⟨rfl, hp_div_g⟩

private theorem twistedSimpleClosedModule_equiv_simpleClosed_same_mpr
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) {f : Polynomial K} (hf : IsConstOneIrreducible f)
    {p : anickRoseSubalgebra K hn} {r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
    (hr : p.1 = r * evalClosedPathVal K c f) :
    Nonempty (TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      SimpleClosedModule K c f) := by
  let R := RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)
  let σp := anickRoseAutomorphism hn p.2
  let z := simpleClosedGen K c f
  let z_p := twistedSimpleClosedGen K hn c f p
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨stem, hstem, hcs⟩ := isSpecialClosedPath_iff.mp hc
  have hc_pow (m : ℕ) :
      ((σp.symm (realPath (k := K) c)) ^ m) • z = (realPath (k := K) c ^ m) • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_smul, mul_smul, ih]
      have hsymm_c : σp.symm (realPath (k := K) c) =
          realPath (k := K) c - realPath (k := K) (stem.cons (petalOne hn)) * p.1 := by
        have hneg := anickRoseAutomorphism_realPath_special (-p) hstem hcs
        have hinv : σp.symm = anickRoseAutomorphism hn (-p).2 :=
          anickRoseAutomorphism_symm hn p.2
        simpa [hinv, sub_eq_add_neg, mul_neg] using hneg
      have hfz_pow : (realPath (k := K) (stem.cons (petalOne hn)) * p.1) •
          ((realPath (k := K) c ^ m) • z) = 0 := by
        have hcomm : (evalClosedPathVal K c f : R) • ((realPath (k := K) c ^ m) • z) = 0 := by
          rw [lpa_smul_simpleClosedModule_def, lpa_smul_simpleClosedModule_def, ← mul_smul,
            ← Unitization.inr_mul, evalClosedPathVal_weightedRose_eq_aeval,
            show realPath (k := K) c ^ m = Polynomial.aeval (realPath (k := K) c)
              (Polynomial.X ^ m : Polynomial K) by simp,
            ← map_mul, mul_comm f (Polynomial.X ^ m), map_mul,
            ← evalClosedPathVal_weightedRose_eq_aeval, ← evalClosedPathVal_weightedRose_eq_aeval,
            Unitization.inr_mul, mul_smul]
          dsimp only [z]
          rw [evalClosedPathVal_smul_simpleClosedGen_self c hf0, smul_zero]
        rw [hr, mul_smul, mul_smul, hcomm, smul_zero, smul_zero]
      rw [hsymm_c, sub_smul, hfz_pow, sub_zero]
  have hfaeval_z :
      Polynomial.aeval (σp.symm (realPath (k := K) c)) f • z = 0 := by
    have heq : ∀ x : R, Polynomial.aeval x f • z =
        ∑ m ∈ f.support, f.coeff m • ((x ^ m) • z) := fun x ↦ by
      have hsum : Polynomial.aeval x f = ∑ m ∈ f.support, f.coeff m • x ^ m := by
        conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
        simp [Algebra.smul_def]
      rw [hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ ↦ smul_assoc _ _ _
    rw [heq (σp.symm (realPath (k := K) c))]
    simp_rw [hc_pow]
    rw [← heq (realPath (k := K) c), ← evalClosedPathVal_weightedRose_eq_aeval,
      lpa_smul_simpleClosedModule_def, evalClosedPathVal_smul_simpleClosedGen_self c hf0]
  let πp : R →ₗ[R] TwistedSimpleClosedModule K hn c f p :=
    LinearMap.toSpanSingleton R (TwistedSimpleClosedModule K hn c f p) z_p
  let π0 : R →ₗ[R] SimpleClosedModule K c f :=
    LinearMap.toSpanSingleton R (SimpleClosedModule K c f) z
  have hsurj : Function.Surjective πp := fun y ↦ by
    obtain ⟨s, rfl⟩ := exists_lpa_smul_twistedSimpleClosedGen y
    exact ⟨s, rfl⟩
  have hker_le : LinearMap.ker πp ≤ LinearMap.ker π0 := fun s hs ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hs ⊢
    have hs1 : (σp s : LPAUnitization K (WeightedRoseQuiver n)) • z = 0 := by
      have h := congrArg (Algebra.TwistModule.of σp.toAlgHom (SimpleClosedModule K c f)).symm hs
      dsimp only [z_p, σp] at h
      rw [Algebra.TwistModule.symm_smul, twistedSimpleClosedGen_def,
        Algebra.TwistModule.of_symm_apply, map_zero] at h
      change (σp s : R) • z = 0 at h
      rwa [lpa_smul_simpleClosedModule_def] at h
    obtain ⟨b, hb⟩ := (lpa_smul_simpleClosedGen_eq_zero_iff c hf0 (σp s)).mp hs1
    rw [vertex_weightedRose_base_eq_one, mul_one] at hb
    have hev_symm : σp.symm (evalClosedPathVal K c f) =
        Polynomial.aeval (σp.symm (realPath (k := K) c)) f := by
      rw [evalClosedPathVal_weightedRose_eq_aeval]
      exact (Polynomial.aeval_algHom_apply σp.symm.toAlgHom (realPath (k := K) c) f).symm
    have hs_eq : s = σp.symm b * Polynomial.aeval (σp.symm (realPath (k := K) c)) f := by
      have h' := congrArg σp.symm hb.symm
      rwa [σp.symm_apply_apply, map_mul, hev_symm] at h'
    rw [hs_eq, mul_smul, hfaeval_z, smul_zero]
  let ψ : TwistedSimpleClosedModule K hn c f p →ₗ[R] SimpleClosedModule K c f :=
    (Submodule.liftQ (LinearMap.ker πp) π0 hker_le).comp
      (πp.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hψgen : ψ z_p = z := by
    have h1 : πp 1 = z_p := by simp [πp]
    have h2 : (πp.quotKerEquivOfSurjective hsurj).symm z_p = Submodule.Quotient.mk 1 := by
      apply (πp.quotKerEquivOfSurjective hsurj).injective
      rw [LinearEquiv.apply_symm_apply]
      exact h1.symm
    dsimp [ψ]
    rw [h2, Submodule.liftQ_apply]
    simp [π0]
  have hψne : ψ ≠ 0 := fun h0 ↦
    simpleClosedGen_ne_zero (K := K) hc.isPrimitiveClosed.length_pos hf0
      (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h))
      (hψgen.symm.trans (LinearMap.congr_fun h0 z_p))
  have : IsSimpleModule R (TwistedSimpleClosedModule K hn c f p) :=
    isSimpleModule_twistedSimpleClosedModule hc hf p
  have : IsSimpleModule R (SimpleClosedModule K c f) :=
    isSimpleModule_simpleClosedModule_unital hc.isPrimitiveClosed hf
  refine ⟨LinearEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker ψ) with hbot | htop
    · exact hbot
    · exact absurd (LinearMap.ker_eq_top.mp htop) hψne
  · rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range ψ) with hbot | htop
    · exact absurd (LinearMap.range_eq_bot.mp hbot) hψne
    · exact htop

private noncomputable def simpleClosedModuleUnitalEquivOfIsCyclicRotation
    {V : Type u} [Quiver.{v} V] [Finite V] {u w : V} {c : Path u u} {d : Path w w}
    (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) {f : Polynomial K}
    (hf : IsConstOneIrreducible f) (hrot : c.IsCyclicRotation d) :
    SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V] SimpleClosedModule K d f :=
  let e := simpleClosedModuleEquivOfIsCyclicRotation (K := K) hc hd hf hrot
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := fun a y ↦ by
      rw [RingHom.id_apply, lpa_smul_simpleClosedModule_def, lpa_smul_simpleClosedModule_def,
        e.map_smul] }

/-- General isomorphism criterion between $S^{f, p}_c$ ($c \in C_s(R_n)$) and any untwisted
simple closed module $S^g_\alpha$ ($\alpha \in SCP(R_n)$). -/
theorem nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff
    {c α : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hα : α.IsPrimitiveClosed)
    {f g : Polynomial K} (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g)
    (p : anickRoseSubalgebra K hn) :
    Nonempty (TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      SimpleClosedModule K α g) ↔
      f = g ∧ α.IsCyclicRotation c ∧
        ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
          p.1 = r * evalClosedPathVal K c f := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hfg, hrot, r, hr⟩ ↦ ?_⟩
  · have hrot : c.IsCyclicRotation α :=
      exists_cyclicRotation_of_twisted_equiv_simpleClosed hc hα hf hg e
    have e_rot := simpleClosedModuleUnitalEquivOfIsCyclicRotation (K := K)
      hα hc.isPrimitiveClosed hg hrot.symm
    obtain ⟨hfg, r, hr⟩ := twistedSimpleClosedModule_equiv_simpleClosed_same_mp hc hf hg
      (e.trans e_rot)
    exact ⟨hfg, hrot.symm, r, hr⟩
  · subst hfg
    obtain ⟨e1⟩ := twistedSimpleClosedModule_equiv_simpleClosed_same_mpr hc hf hr
    exact ⟨e1.trans (simpleClosedModuleUnitalEquivOfIsCyclicRotation (K := K)
      hc.isPrimitiveClosed hα hf hrot.symm)⟩

/-- **Theorem 3.6(3)** (`\label{Irrrep1}`, `main.tex` line 495): for any simple closed path
$\alpha$ in $R_n$, $S^{f, p}_c \cong S^f_{\Pi_\alpha}$ iff $\alpha \in \Pi_c$ and
$p = r f(c)$ for some $r \in L_K(R_n)$. -/
theorem nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff_same
    {c α : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hα : α.IsPrimitiveClosed)
    {f : Polynomial K} (hf : IsConstOneIrreducible f) (p : anickRoseSubalgebra K hn) :
    Nonempty (TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      SimpleClosedModule K α f) ↔
      α.IsCyclicRotation c ∧
        ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
          p.1 = r * evalClosedPathVal K c f := by
  rw [nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff hc hα hf hf p]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- **Theorem 3.6(2)** (`\label{Irrrep1}`, `main.tex` line 493):
$S^{f, p}_c \cong S^{g, q}_d$ as left $L_K(R_n)$-modules iff $f = g$, $c = d$, and
$p - q = r f(c)$ for some $r \in L_K(R_n)$. -/
theorem nonempty_twistedSimpleClosedModule_linearEquiv_iff
    {c d : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hd : IsSpecialClosedPath hn d)
    {f g : Polynomial K} (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g)
    (p q : anickRoseSubalgebra K hn) :
    Nonempty (TwistedSimpleClosedModule K hn c f p ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      TwistedSimpleClosedModule K hn d g q) ↔
      f = g ∧ c = d ∧
        ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
          p.1 - q.1 = r * evalClosedPathVal K c f := by
  rw [nonempty_twistedLinearEquiv_iff_sub p q,
    nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff hc hd.isPrimitiveClosed hf hg]
  refine ⟨fun ⟨hfg, hrot, r, hr⟩ ↦ ⟨hfg, ?_, r, hr⟩, fun ⟨hfg, hcd, r, hr⟩ ↦ ⟨hfg, ?_, r, hr⟩⟩
  · exact eq_of_isSpecialClosedPath_of_isCyclicRotation hc hd hrot.symm
  · subst hcd; exact Path.IsCyclicRotation.refl c

end Theorem36

end Papers.arxiv_2103_00698
