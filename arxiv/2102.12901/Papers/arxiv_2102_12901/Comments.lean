module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.Lattice.PrimeLattice.FiniteCofinite
public import Papers.arxiv_2102_12901.Rothberger

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Nth

/-!
# Spatiality, Non-Complete Pawlikowski Lattices, Bounded Selection, and Hurewicz Lattices

Formalizes Section 3 of Renan Maneli Mezabarba, *Pointless proofs of the Menger and Rothberger
games* (`lattices.tex`), establishing Johnstone's spatiality
characterization for frames and general lattices (including frame-category isomorphism), verifying
that the finite-or-cofinite Boolean algebra `Set.FiniteOrCofinite X` is a non-complete (hence
non-spatial) Pawlikowski lattice for infinite `X` alongside concrete selection-game witnesses on
`ℕ` and `ℝ`, proving the lattice generalization of the García-Ferreira--Tamariz-Mascarúa bounded
selection equivalence for $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, and formalizing the Hurewicz
lattice property `Papers.arxiv_2102_12901.IsHurewiczLattice` with its sober-space open-cover
equivalence.

## Main declarations

- `Papers.arxiv_2102_12901.isSpatial_frame_iff_hasEnoughInfPrimes`,
  `Papers.arxiv_2102_12901.isSpatial_lattice_iff_complete_hasEnoughInfPrimes`,
  `Papers.arxiv_2102_12901.isSpatial_frame_iff_frameIso_opens`,
  `Papers.arxiv_2102_12901.isSpatial_lattice_iff_frameIso_opens`: Johnstone's spatiality
  characterization for complete lattices (frames) and arbitrary lattices, and frame-category
  isomorphism to open-set lattices.
- `Papers.arxiv_2102_12901.finiteOrCofinite_isPawlikowski_and_not_complete`,
  `Papers.arxiv_2102_12901.finiteOrCofinite_prime_and_lub_char`,
  `Papers.arxiv_2102_12901.not_isSpatial_finiteOrCofinite_of_infinite`: non-complete and
  non-spatial Pawlikowski lattice example `Set.FiniteOrCofinite X` for infinite `X`.
- `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_finiteOrCofinite_nat`,
  `Papers.arxiv_2102_12901.not_hasWinningSingleStrategyOne_supCovers_top_finiteOrCofinite_nat`,
  `Papers.arxiv_2102_12901.not_hasWinningFinStrategyOne_supCovers_top_finiteOrCofinite_nat`,
  `Papers.arxiv_2102_12901.not_hasFinSelection_supCovers_top_finiteOrCofinite_real`: concrete
  positive and negative intended-domain witnesses on `Set.FiniteOrCofinite ℕ` and
  `Set.FiniteOrCofinite ℝ`.
- `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection`,
  `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection_of_pos`,
  `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_of_isPawlikowski_iff_bounded_selection`:
  bounded selection characterization of $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ for functions
  $f : \mathbb{N} \to \mathbb{N}$ that are positive infinitely often (and everywhere positive).
- `Papers.arxiv_2102_12901.IsHurewiczLattice.hasFinSelection`,
  `Papers.arxiv_2102_12901.isHurewiczLattice_bool`,
  `Papers.arxiv_2102_12901.not_isHurewiczLattice_finiteOrCofinite_real`,
  `Papers.arxiv_2102_12901.IsHurewiczLattice.opens_pointwise_cofinite`,
  `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_pointwise_cofinite`,
  `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_hasUnionFinSelection_properOpenCovers`:
  order-theoretic Hurewicz property implication to $S_{\mathrm{fin}}(\mathsf{V}_{\top},
  \mathsf{V}_{\top})$, witnesses on `Bool` and `Set.FiniteOrCofinite ℝ`, and characterizations
  on `TopologicalSpace.Opens X` for sober spaces.

## Source correspondence

- `lattices.tex` (Section 3, "Further comments"):
  - Johnstone's spatiality characterization (lines 266--268):
    `Papers.arxiv_2102_12901.isSpatial_frame_iff_hasEnoughInfPrimes`,
    `Papers.arxiv_2102_12901.isSpatial_lattice_iff_complete_hasEnoughInfPrimes`,
    `Papers.arxiv_2102_12901.isSpatial_frame_iff_frameIso_opens`,
    `Papers.arxiv_2102_12901.isSpatial_lattice_iff_frameIso_opens`.
  - Non-complete Pawlikowski lattice (`Example`, lines 270--272):
    `Papers.arxiv_2102_12901.finiteOrCofinite_isPawlikowski_and_not_complete`,
    `Papers.arxiv_2102_12901.finiteOrCofinite_prime_and_lub_char`,
    `Papers.arxiv_2102_12901.not_isSpatial_finiteOrCofinite_of_infinite`.
  - Bounded selection equivalence (lines 282--288):
    `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection`,
    `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection_of_pos`,
    `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_of_isPawlikowski_iff_bounded_selection`.
  - Hurewicz property on bounded lattices (lines 290--292):
    `Papers.arxiv_2102_12901.IsHurewiczLattice`,
    `Papers.arxiv_2102_12901.IsHurewiczLattice.hasFinSelection`,
    `Papers.arxiv_2102_12901.IsHurewiczLattice.opens_pointwise_cofinite`,
    `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_pointwise_cofinite`,
    `Papers.arxiv_2102_12901.isHurewiczLattice_opens_iff_hasUnionFinSelection_properOpenCovers`.

## Formalization notes

- Section 3 (`lattices.tex`, lines 282--288) states the bounded selection equivalence for an
  arbitrary function $f : \omega \to \omega$ on a Pawlikowski lattice without requiring `Nontrivial`
  or that $f(n) > 0$ infinitely often. Both hypotheses are necessary (see
  `Papers.arxiv_2102_12901.exists_pawlikowski_s1_not_bounded_selection` and
  `Papers.arxiv_2102_12901.exists_punit_bounded_selection_not_s1` in
  `Papers/arxiv_2102_12901/Errata.lean`); moreover, sup-meet distributivity
  (`Order.IsSupMeetDistrib`) is not needed for either direction, so
  `Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection` holds for every
  nontrivial pre-Pawlikowski lattice (and in particular every nontrivial Pawlikowski lattice).
-/

public section

namespace Set
export PaperLib.Order (FiniteOrCofinite)
namespace FiniteOrCofinite
export PaperLib.Order.FiniteOrCofinite (singleton)
end FiniteOrCofinite
end Set

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

/-! ### Johnstone's spatiality characterization -/

section Spatiality

universe u

/-- A complete lattice `L` is order-isomorphic to the open-set lattice `TopologicalSpace.Opens X`
of some topological space `X` (in the same universe) if and only if `L` has enough meet-primes. -/
theorem isSpatial_frame_iff_hasEnoughInfPrimes {L : Type u} [CompleteLattice L] :
    (∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (L ≃o TopologicalSpace.Opens X)) ↔
      HasEnoughInfPrimes L := by
  refine ⟨?_, fun hprimes ↦ ?_⟩
  · rintro ⟨X, instX, ⟨e⟩⟩
    exact @HasEnoughInfPrimes.of_orderIso (TopologicalSpace.Opens X) L _ _
      (@TopologicalSpace.Opens.instHasEnoughInfPrimes X instX) e.symm
  · have hsp : IsSpatial L := isSpatial_iff_hasEnoughInfPrimes.mpr hprimes
    exact ⟨Locale.PT L, inferInstance, ⟨Locale.spatialOpenOrderIso L⟩⟩

private lemma complete_and_hasEnoughInfPrimes_of_orderIso_opens {P : Type*} {X : Type*}
    [Lattice P] [TopologicalSpace X] (e : P ≃o TopologicalSpace.Opens X) :
    (∀ S : Set P, ∃ s : P, IsLUB S s) ∧ HasEnoughInfPrimes P := by
  refine ⟨fun S ↦ ?_, HasEnoughInfPrimes.of_orderIso e.symm⟩
  refine ⟨e.symm (sSup (e '' S)), e.isLUB_image'.mp ?_⟩
  simpa only [e.apply_symm_apply] using isLUB_sSup (e '' S)

/-- A lattice `P` is order-isomorphic to `TopologicalSpace.Opens X` for some topological space `X`
(in the same universe) if and only if `P` is complete (every subset admits a least upper bound) and
has enough meet-primes. -/
theorem isSpatial_lattice_iff_complete_hasEnoughInfPrimes {P : Type u} [Lattice P] :
    (∃ (X : Type u) (_ : TopologicalSpace X), Nonempty (P ≃o TopologicalSpace.Opens X)) ↔
      (∀ S : Set P, ∃ s : P, IsLUB S s) ∧ HasEnoughInfPrimes P := by
  refine ⟨?_, fun ⟨hsup, hprimes⟩ ↦ ?_⟩
  · rintro ⟨X, instX, ⟨e⟩⟩
    exact @complete_and_hasEnoughInfPrimes_of_orderIso_opens P X _ instX e
  · let instSup : SupSet P := ⟨fun S ↦ Classical.choose (hsup S)⟩
    let instBase : CompleteLattice P :=
      @completeLatticeOfSup P inferInstance instSup (fun S ↦ Classical.choose_spec (hsup S))
    let instCL : CompleteLattice P :=
      { toLattice := ‹Lattice P›
        sSup := instSup.sSup
        isLUB_sSup := instBase.isLUB_sSup
        sInf := instBase.sInf
        isGLB_sInf := instBase.isGLB_sInf
        top := instBase.top
        le_top := instBase.le_top
        bot := instBase.bot
        bot_le := instBase.bot_le }
    exact (@isSpatial_frame_iff_hasEnoughInfPrimes P instCL).mpr hprimes

/-- A complete lattice `L` is spatial (`Order.IsSpatial L`) if and only if there exists a
topological space `X` (in the same universe) such that `L` is isomorphic to
`TopologicalSpace.Opens X` in the frame category (witnessed by mutually inverse `FrameHom`s,
equivalently an `OrderIso` preserving `sSup`, binary meets `⊓`, `⊤`, and `⊥`). -/
theorem isSpatial_frame_iff_frameIso_opens {L : Type u} [CompleteLattice L] :
    IsSpatial L ↔
      ∃ (X : Type u) (_ : TopologicalSpace X)
        (f : FrameHom L (TopologicalSpace.Opens X))
        (g : FrameHom (TopologicalSpace.Opens X) L),
        f.comp g = FrameHom.id _ ∧ g.comp f = FrameHom.id _ := by
  refine ⟨fun hsp ↦ ?_, ?_⟩
  · let e := Locale.spatialOpenOrderIso L
    refine ⟨Locale.PT L, inferInstance, Locale.spatialOpenHom L,
      ⟨⟨⟨e.symm, map_inf e.symm⟩, map_top e.symm⟩,
        fun s ↦ by dsimp only; rw [OrderIso.map_sSup, sSup_image]⟩,
      FrameHom.ext e.apply_symm_apply, FrameHom.ext e.symm_apply_apply⟩
  · rintro ⟨X, instX, f, g, hfg, hgf⟩
    let e : L ≃o TopologicalSpace.Opens X :=
      { toFun := f
        invFun := g
        left_inv := DFunLike.congr_fun hgf
        right_inv := DFunLike.congr_fun hfg
        map_rel_iff' {a b} := ⟨fun h ↦ by
          have ha : g (f a) = a := DFunLike.congr_fun hgf a
          have hb : g (f b) = b := DFunLike.congr_fun hgf b
          have h' : g (f a) ≤ g (f b) := OrderHomClass.mono g h
          rwa [ha, hb] at h', fun h ↦ OrderHomClass.mono f h⟩ }
    exact isSpatial_iff_hasEnoughInfPrimes.mpr
      (isSpatial_frame_iff_hasEnoughInfPrimes.mp ⟨X, instX, ⟨e⟩⟩)

/-- Frame-category formulation of Johnstone's spatiality characterization for an arbitrary
lattice `P`: `P` admits a complete-lattice structure compatible with its lattice order that
is isomorphic in the frame category to `TopologicalSpace.Opens X` for some topological space
`X` (in the same universe) if and only if `P` is complete and has enough meet-primes. -/
theorem isSpatial_lattice_iff_frameIso_opens {P : Type u} [Lattice P] :
    (∃ (X : Type u) (_ : TopologicalSpace X) (instCL : CompleteLattice P),
      instCL.toLattice = ‹Lattice P› ∧
        ∃ (f : @FrameHom P (TopologicalSpace.Opens X) instCL inferInstance)
          (g : @FrameHom (TopologicalSpace.Opens X) P inferInstance instCL),
          f.comp g = FrameHom.id _ ∧ g.comp f = FrameHom.id _) ↔
      (∀ S : Set P, ∃ s : P, IsLUB S s) ∧ HasEnoughInfPrimes P := by
  refine ⟨?_, fun ⟨hsup, hprimes⟩ ↦ ?_⟩
  · rintro ⟨X, instX, instCL, hlat, f, g, hfg, hgf⟩
    have hsp : @IsSpatial P instCL :=
      (@isSpatial_frame_iff_frameIso_opens P instCL).mpr ⟨X, instX, f, g, hfg, hgf⟩
    let e₀ := @Locale.spatialOpenOrderIso P instCL hsp
    let e : @OrderIso P (TopologicalSpace.Opens (@Locale.PT P instCL))
        ‹Lattice P›.toPartialOrder.toLE inferInstance :=
      { toEquiv := e₀.toEquiv
        map_rel_iff' {a b} := by
          have h := @OrderIso.le_iff_le P (TopologicalSpace.Opens (@Locale.PT P instCL))
            instCL.toPartialOrder.toLE inferInstance e₀ a b
          change (e₀.toEquiv a ≤ e₀.toEquiv b ↔
            @LE.le P instCL.toPartialOrder.toLE a b) at h
          have hle : (@LE.le P instCL.toPartialOrder.toLE a b) =
              (@LE.le P ‹Lattice P›.toPartialOrder.toLE a b) :=
            congrArg (fun (L : LE P) ↦ @LE.le P L a b)
              (congrArg (fun L : Lattice P ↦ L.toPartialOrder.toPreorder.toLE) hlat)
          exact hle ▸ h }
    exact isSpatial_lattice_iff_complete_hasEnoughInfPrimes.mp
      ⟨@Locale.PT P instCL, inferInstance, ⟨e⟩⟩
  · let instSup : SupSet P := ⟨fun S ↦ Classical.choose (hsup S)⟩
    let instBase : CompleteLattice P :=
      @completeLatticeOfSup P inferInstance instSup (fun S ↦ Classical.choose_spec (hsup S))
    let instCL : CompleteLattice P :=
      { toLattice := ‹Lattice P›
        sSup := instSup.sSup
        isLUB_sSup := instBase.isLUB_sSup
        sInf := instBase.sInf
        isGLB_sInf := instBase.isGLB_sInf
        top := instBase.top
        le_top := instBase.le_top
        bot := instBase.bot
        bot_le := instBase.bot_le }
    obtain ⟨X, instX, f, g, hfg, hgf⟩ := (@isSpatial_frame_iff_frameIso_opens P instCL).mp
      ((@isSpatial_iff_hasEnoughInfPrimes P instCL).mpr hprimes)
    exact ⟨X, instX, instCL, rfl, f, g, hfg, hgf⟩

end Spatiality

/-! ### Non-complete Pawlikowski lattice example and intended-domain witnesses -/

section FiniteOrCofiniteExamples

/-- For every infinite type `X`, the finite-or-cofinite Boolean algebra `Set.FiniteOrCofinite X`
is a Pawlikowski lattice that fails to be complete. -/
theorem finiteOrCofinite_isPawlikowski_and_not_complete (X : Type*) [Infinite X] :
    IsPawlikowski (Set.FiniteOrCofinite X) ∧
      ∃ 𝒜 : Set (Set.FiniteOrCofinite X), ¬ ∃ S : Set.FiniteOrCofinite X, IsLUB 𝒜 S :=
  ⟨isPawlikowski_of_boundedOrder, FiniteOrCofinite.exists_no_isLUB_of_infinite⟩

/-- Structural properties of the finite-or-cofinite Boolean algebra `Set.FiniteOrCofinite X`
(`Example` in Section 3): its meet-prime elements are precisely the complements of singletons,
and a subset `𝒜` has least upper bound `S` if and only if `(S : Set X)` is the union of `𝒜`. -/
theorem finiteOrCofinite_prime_and_lub_char (X : Type*) :
    (∀ Q : Set.FiniteOrCofinite X,
      InfPrime Q ↔ ∃ x : X, Q = (Set.FiniteOrCofinite.singleton x)ᶜ) ∧
    (∀ (𝒜 : Set (Set.FiniteOrCofinite X)) (S : Set.FiniteOrCofinite X),
      IsLUB 𝒜 S ↔ (S : Set X) = ⋃₀ (SetLike.coe '' 𝒜)) :=
  ⟨fun _ ↦ FiniteOrCofinite.infPrime_iff,
    fun _ _ ↦ FiniteOrCofinite.isLUB_iff_sUnion_eq⟩

/-- For every infinite type `X`, `Set.FiniteOrCofinite X` is not spatial (not order-isomorphic to
`TopologicalSpace.Opens Y` for any topological space `Y`). -/
theorem not_isSpatial_finiteOrCofinite_of_infinite (X : Type*) [Infinite X] :
    ¬ ∃ (Y : Type*) (_ : TopologicalSpace Y),
      Nonempty (Set.FiniteOrCofinite X ≃o TopologicalSpace.Opens Y) := by
  rintro ⟨Y, instY, ⟨e⟩⟩
  have hcomp := (@complete_and_hasEnoughInfPrimes_of_orderIso_opens
    (FiniteOrCofinite X) Y _ instY e).1
  obtain ⟨𝒜, hno⟩ := FiniteOrCofinite.exists_no_isLUB_of_infinite (X := X)
  exact hno (hcomp 𝒜)

/-- Concrete positive witness: the non-complete Pawlikowski lattice `Set.FiniteOrCofinite ℕ`
satisfies $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem hasSingleSelection_supCovers_top_finiteOrCofinite_nat :
    Topology.HasSingleSelection (supCovers (⊤ : Set.FiniteOrCofinite ℕ))
      (supCovers (⊤ : Set.FiniteOrCofinite ℕ)) := by
  rw [Topology.hasSingleSelection_iff]
  intro A hA
  have hmem : ∀ n : ℕ, ∃ a ∈ A n, n ∈ a := fun n ↦ by
    have hsUnion : ((⊤ : FiniteOrCofinite ℕ) : Set ℕ) =
        ⋃₀ (SetLike.coe '' A n) :=
      FiniteOrCofinite.isLUB_iff_sUnion_eq.mp (mem_supCovers_iff.mp (hA n))
    have hn : n ∈ ⋃₀ (SetLike.coe '' A n) := by
      rw [← hsUnion, FiniteOrCofinite.coe_top]
      exact Set.mem_univ n
    obtain ⟨_, ⟨a, haA, rfl⟩, hna⟩ := Set.mem_sUnion.mp hn
    exact ⟨a, haA, hna⟩
  choose u hu_mem hnu using hmem
  refine ⟨u, hu_mem, mem_supCovers_iff.mpr (FiniteOrCofinite.isLUB_iff_sUnion_eq.mpr ?_)⟩
  rw [FiniteOrCofinite.coe_top]
  refine (Set.eq_univ_iff_forall.mpr fun n ↦ ?_).symm
  exact Set.mem_sUnion.mpr ⟨(u n : Set ℕ), ⟨u n, ⟨n, rfl⟩, rfl⟩, hnu n⟩

/-- Concrete negative game witness: Player I has no winning strategy in
$\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ on the non-complete Pawlikowski lattice
`Set.FiniteOrCofinite ℕ`. -/
theorem not_hasWinningSingleStrategyOne_supCovers_top_finiteOrCofinite_nat :
    ¬ Topology.HasWinningSingleStrategyOne (supCovers (⊤ : Set.FiniteOrCofinite ℕ))
      (supCovers (⊤ : Set.FiniteOrCofinite ℕ)) :=
  not_hasWinningSingleStrategyOne_supCovers_top
    hasSingleSelection_supCovers_top_finiteOrCofinite_nat

/-- Concrete negative game witness: Player I has no winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ on the non-complete
Pawlikowski lattice `Set.FiniteOrCofinite ℕ`. -/
theorem not_hasWinningFinStrategyOne_supCovers_top_finiteOrCofinite_nat :
    ¬ Topology.HasWinningFinStrategyOne (supCovers (⊤ : Set.FiniteOrCofinite ℕ))
      (supCovers (⊤ : Set.FiniteOrCofinite ℕ)) :=
  fun h ↦ not_hasWinningSingleStrategyOne_supCovers_top_finiteOrCofinite_nat
    h.hasWinningSingleStrategyOne

/-- Concrete negative selection witness: `Set.FiniteOrCofinite ℝ` fails
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$, witnessed by the constant sequence of
all singletons. -/
theorem not_hasFinSelection_supCovers_top_finiteOrCofinite_real :
    ¬ Topology.HasFinSelection (supCovers (⊤ : Set.FiniteOrCofinite ℝ))
      (supCovers (⊤ : Set.FiniteOrCofinite ℝ)) := by
  intro hsel
  let U : Set (FiniteOrCofinite ℝ) := Set.range FiniteOrCofinite.singleton
  have hU : U ∈ supCovers (⊤ : FiniteOrCofinite ℝ) := by
    rw [mem_supCovers_iff, FiniteOrCofinite.isLUB_iff_sUnion_eq, FiniteOrCofinite.coe_top]
    refine (Set.eq_univ_iff_forall.mpr fun x ↦ ?_).symm
    exact Set.mem_sUnion.mpr
      ⟨({x} : Set ℝ), ⟨FiniteOrCofinite.singleton x, ⟨x, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨V, hV, hVcov⟩ := (Topology.hasFinSelection_iff.mp hsel) (fun _ ↦ U) (fun _ ↦ hU)
  have hsUnion : Set.univ = ⋃₀ (SetLike.coe '' (⋃ n, V n)) := by
    rw [← FiniteOrCofinite.coe_top]
    exact FiniteOrCofinite.isLUB_iff_sUnion_eq.mp (mem_supCovers_iff.mp hVcov)
  have hV_cnt : (⋃ n, V n).Countable := Set.countable_iUnion fun n ↦ (hV n).2.countable
  have h_cnt : (⋃₀ (SetLike.coe '' (⋃ n, V n))).Countable := by
    refine Set.Countable.sUnion (hV_cnt.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    obtain ⟨x, rfl⟩ := (hV n).1 hn
    rw [FiniteOrCofinite.coe_singleton]
    exact Set.countable_singleton x
  rw [← hsUnion] at h_cnt
  exact Cardinal.not_countable_real h_cnt

end FiniteOrCofiniteExamples

/-! ### Bounded selection equivalence -/

section BoundedSelection

private lemma infPrime_finset_inf'_le {P ι : Type*} [SemilatticeInf P] {q : P}
    (hq : InfPrime q) {s : Finset ι} (hs : s.Nonempty) {f : ι → P} (hle : s.inf' hs f ≤ q) :
    ∃ i ∈ s, f i ≤ q := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨i, Finset.mem_singleton_self i, by simpa using hle⟩
  | cons i t hit ht ih =>
    rw [Finset.inf'_cons (H := ht)] at hle
    rcases hq.inf_le.mp hle with hi | ht_le
    · exact ⟨i, Finset.mem_cons_self i t, hi⟩
    · obtain ⟨j, hj, hjq⟩ := ih ht_le
      exact ⟨j, Finset.mem_cons_of_mem hj, hjq⟩

private lemma cover_calV_mem_supCovers {P : Type*} [Lattice P] [BoundedOrder P]
    [HasEnoughInfPrimes P] {F : ℕ → Finset P}
    (hinf : ∀ p : P, p ≠ ⊤ → {n : ℕ | ¬ (F n).sup id ≤ p}.Infinite) (m : ℕ) (hm : 0 < m) :
    {x : P | ∃ (J : Finset ℕ) (hJ : J.Nonempty) (g : ℕ → P),
      J.card = m ∧ (∀ j ∈ J, g j ∈ F j) ∧ J.inf' hJ g = x} ∈ supCovers (⊤ : P) := by
  classical
  rw [mem_supCovers_iff]
  refine ⟨fun _ _ ↦ le_top, fun u hu ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨q, hq_prime, huq, htop_not_le⟩ := HasEnoughInfPrimes.exists_infPrime_le_not_le hnot
  have hq_ne : q ≠ ⊤ := fun hq_eq ↦ htop_not_le (hq_eq ▸ le_rfl)
  obtain ⟨J, hJsub, hJcard⟩ := (hinf q hq_ne).exists_subset_card_eq m
  have hJne : J.Nonempty := Finset.card_pos.mp (hJcard ▸ hm)
  have hchoose : ∀ j : ℕ, ∃ a : P, (j ∈ J → a ∈ F j ∧ ¬ a ≤ q) := fun j ↦ by
    by_cases hj : j ∈ J
    · have hnot_sup : ¬ (F j).sup id ≤ q := hJsub hj
      rw [Finset.sup_le_iff] at hnot_sup
      push Not at hnot_sup
      obtain ⟨a, haF, haq⟩ := hnot_sup
      exact ⟨a, fun _ ↦ ⟨haF, haq⟩⟩
    · exact ⟨⊥, fun h ↦ (hj h).elim⟩
  choose g hg using hchoose
  have hmem : J.inf' hJne g ∈
      {x : P | ∃ (J : Finset ℕ) (hJ : J.Nonempty) (g : ℕ → P),
        J.card = m ∧ (∀ j ∈ J, g j ∈ F j) ∧ J.inf' hJ g = x} :=
    ⟨J, hJne, g, hJcard, fun j hj ↦ (hg j hj).1, rfl⟩
  have hle_q : J.inf' hJne g ≤ q := (hu hmem).trans huq
  obtain ⟨j, hj, hjq⟩ := infPrime_finset_inf'_le hq_prime hJne hle_q
  exact (hg j hj).2 hjq

private lemma exists_injective_mem_finset_seq (J : ℕ → Finset ℕ)
    (hcard : ∀ m : ℕ, m < (J m).card) :
    ∃ j : ℕ → ℕ, Function.Injective j ∧ ∀ m : ℕ, j m ∈ J m := by
  classical
  let step (m : ℕ) (prev : ∀ i, i < m → ℕ) : ℕ :=
    let used : Finset ℕ := (Finset.univ : Finset (Fin m)).image fun i ↦ prev i.1 i.2
    have hlt : used.card < (J m).card :=
      lt_of_le_of_lt ((Finset.card_image_le).trans_eq (Finset.card_fin m)) (hcard m)
    have hdiff_ne : (J m \ used).Nonempty := by
      obtain ⟨a, haJ, haU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨a, Finset.mem_sdiff.mpr ⟨haJ, haU⟩⟩
    (J m \ used).min' hdiff_ne
  let j : ℕ → ℕ := WellFounded.fix Nat.lt_wfRel.wf step
  have hj_eq : ∀ m, j m = step m (fun i _ ↦ j i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
  have hj_mem : ∀ m, j m ∈ J m := fun m ↦ by
    rw [hj_eq m]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).1
  have hj_ne_prev : ∀ {i m : ℕ}, i < m → j m ≠ j i := fun {i m} him hEq ↦ by
    have hmem_sdiff : j m ∈ J m \
        ((Finset.univ : Finset (Fin m)).image fun r : Fin m ↦ j r.1) := by
      rw [hj_eq m]
      exact Finset.min'_mem _ _
    have him' : j i ∈ (Finset.univ : Finset (Fin m)).image fun r : Fin m ↦ j r.1 :=
      Finset.mem_image.mpr ⟨⟨i, him⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp hmem_sdiff).2 (hEq ▸ him')
  have hj_inj : Function.Injective j := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab.symm (hj_ne_prev h)
    · rfl
    · exact absurd hab (hj_ne_prev h)
  exact ⟨j, hj_inj, hj_mem⟩

private lemma nonempty_of_mem_supCovers_top {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Nontrivial P] {A : Set P} (hA : A ∈ supCovers (⊤ : P)) : A.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, mem_supCovers_iff] at hA
  have hle : (⊤ : P) ≤ ⊥ := hA.2 fun _ h ↦ h.elim
  exact bot_ne_top (top_le_iff.mp hle)

private lemma bounded_selection_of_hasSingleSelection
    {P : Type*} [Lattice P] [BoundedOrder P]
    (hsel : Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)))
    {f : ℕ → ℕ} (hf : {n : ℕ | 0 < f n}.Infinite)
    (A : ℕ → Set P) (hA : ∀ n, A n ∈ supCovers (⊤ : P)) :
    ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < f n + 1) ∧
      (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P) := by
  classical
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ 0 < f n)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hf
  have hφ_pos : ∀ k, 0 < f (φ k) := fun k ↦ Nat.nth_mem_of_infinite hf k
  obtain ⟨u, hu_mem, hu_sup⟩ :=
    (Topology.hasSingleSelection_iff.mp hsel) (fun k ↦ A (φ k)) (fun k ↦ hA (φ k))
  let B : ℕ → Finset P := fun n ↦
    if h : ∃ k, φ k = n then {u (Classical.choose h)} else ∅
  refine ⟨B, fun n ↦ ⟨?_, ?_⟩, ?_⟩
  · dsimp only [B]
    split_ifs with h
    · simpa only [Finset.coe_singleton, Set.singleton_subset_iff, Classical.choose_spec h] using
        hu_mem (Classical.choose h)
    · simp
  · dsimp only [B]
    split_ifs with h
    · rw [Finset.card_singleton, ← Classical.choose_spec h]
      exact Nat.succ_lt_succ (hφ_pos _)
    · rw [Finset.card_empty]
      exact Nat.succ_pos _
  · have hun : (⋃ n, (B n : Set P)) = Set.range u := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_range, B]
      constructor
      · rintro ⟨n, hn⟩
        split_ifs at hn with h
        · exact ⟨Classical.choose h, (Finset.mem_singleton.mp hn).symm⟩
        · exact False.elim (Finset.notMem_empty x hn)
      · rintro ⟨k, rfl⟩
        refine ⟨φ k, ?_⟩
        have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
        have hch : Classical.choose hex = k := hφ_mono.injective (Classical.choose_spec hex)
        simp [hex, hch]
    rwa [hun]

private lemma hasSingleSelection_of_bounded_selection
    {P : Type*} [Lattice P] [BoundedOrder P] [Nontrivial P] [HasEnoughInfPrimes P]
    {f : ℕ → ℕ}
    (hbdd : ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
      ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < f n + 1) ∧
        (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P)) :
    Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) := by
  classical
  have hsel_fin : Topology.HasFinSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) := by
    rw [Topology.hasFinSelection_iff]
    intro A hA
    obtain ⟨B, hB, hBcov⟩ := hbdd A hA
    exact ⟨fun n ↦ (B n : Set P), fun n ↦ ⟨(hB n).1, (B n).finite_toSet⟩, hBcov⟩
  rw [Topology.hasSingleSelection_iff]
  intro U hU
  let σ : List (Finset P) → Set P := fun s ↦ U s.length
  have hσ : Topology.IsFinGameStrategy (supCovers (⊤ : P)) σ :=
    Topology.isFinGameStrategy_iff.mpr fun s ↦ hU s.length
  obtain ⟨F, hF_legal, hF_inf⟩ :=
    exists_legalFinPlay_forall_not_le_infinitely_often hsel_fin σ hσ
  have hF_sub : ∀ n, (F n : Set P) ⊆ U n := fun n ↦ by
    simpa [σ, List.length_ofFn] using (Topology.isLegalFinPlay_iff.mp hF_legal) n
  let M : ℕ → ℕ := fun k ↦ 1 + ∑ i ∈ Finset.range (k + 1), f i
  let 𝒱 : ℕ → Set P := fun k ↦
    {x : P | ∃ (J : Finset ℕ) (hJ : J.Nonempty) (g : ℕ → P),
      J.card = M k ∧ (∀ j ∈ J, g j ∈ F j) ∧ J.inf' hJ g = x}
  have h𝒱 : ∀ k, 𝒱 k ∈ supCovers (⊤ : P) := fun k ↦
    cover_calV_mem_supCovers hF_inf (M k) (by dsimp only [M]; omega)
  obtain ⟨B, hB_prop, hB_sup⟩ := hbdd 𝒱 h𝒱
  have hB_le : ∀ k, (B k).card ≤ f k := fun k ↦ Nat.lt_succ_iff.mp (hB_prop k).2
  let IdxPair := Σ k : ℕ, Fin (B k).card
  let elem (p : IdxPair) : P := (((B p.1).equivFin).symm p.2).1
  have helem_mem : ∀ p : IdxPair, elem p ∈ B p.1 := fun p ↦ (((B p.1).equivFin).symm p.2).2
  choose Jp hJp gp hJp_card hgp_mem hinfp_eq using
    fun p : IdxPair ↦ (hB_prop p.1).1 (helem_mem p)
  let off : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, (B i).card
  have hoff_mono : Monotone off := fun a b hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let pos : IdxPair → ℕ := fun p ↦ off p.1 + p.2.1
  have hpos_inj : Function.Injective pos := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
    dsimp only [pos] at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
    · have h1 : off k₁ + i₁.1 < off (k₁ + 1) := by
        dsimp only [off]
        rw [Finset.sum_range_succ]
        exact Nat.add_lt_add_left i₁.2 _
      have h2 : off (k₁ + 1) ≤ off k₂ + i₂.1 :=
        (hoff_mono hlt).trans (Nat.le_add_right _ _)
      omega
    · exact congrArg (Sigma.mk k₁) (Fin.ext (Nat.add_left_cancel heq))
    · have h1 : off k₂ + i₂.1 < off (k₂ + 1) := by
        dsimp only [off]
        rw [Finset.sum_range_succ]
        exact Nat.add_lt_add_left i₂.2 _
      have h2 : off (k₂ + 1) ≤ off k₁ + i₁.1 :=
        (hoff_mono hlt).trans (Nat.le_add_right _ _)
      omega
  have hpos_lt : ∀ p : IdxPair, pos p < M p.1 := fun p ↦ by
    have hoff_le : off p.1 ≤ ∑ i ∈ Finset.range p.1, f i :=
      Finset.sum_le_sum fun i _ ↦ hB_le i
    have hi_lt : p.2.1 < f p.1 := lt_of_lt_of_le p.2.2 (hB_le p.1)
    have hsum : off p.1 + p.2.1 < ∑ i ∈ Finset.range (p.1 + 1), f i := by
      rw [Finset.sum_range_succ]
      exact Nat.add_lt_add_of_le_of_lt hoff_le hi_lt
    exact lt_of_lt_of_le hsum (by dsimp only [M]; omega)
  let J_at (m : ℕ) : Finset ℕ :=
    if h : ∃ p : IdxPair, pos p = m then Jp (Classical.choose h) else Finset.range (m + 1)
  have hJ_at_card : ∀ m : ℕ, m < (J_at m).card := fun m ↦ by
    dsimp only [J_at]
    split_ifs with h
    · calc m = pos (Classical.choose h) := (Classical.choose_spec h).symm
        _ < M (Classical.choose h).1 := hpos_lt _
        _ = (Jp (Classical.choose h)).card := (hJp_card _).symm
    · rw [Finset.card_range]
      exact Nat.lt_succ_self m
  obtain ⟨j, hj_inj, hj_mem⟩ := exists_injective_mem_finset_seq J_at hJ_at_card
  have hU_ne : ∀ n, (U n).Nonempty := fun n ↦ nonempty_of_mem_supCovers_top (hU n)
  let u : ℕ → P := fun n ↦
    if hj : ∃ m, j m = n then
      if hp : ∃ p : IdxPair, pos p = Classical.choose hj then
        gp (Classical.choose hp) n
      else Classical.choose (hU_ne n)
    else Classical.choose (hU_ne n)
  refine ⟨u, fun n ↦ ?_, mem_supCovers_iff.mpr ⟨fun _ _ ↦ le_top, fun w hw ↦ ?_⟩⟩
  · dsimp only [u]
    split_ifs with hj hp
    · have hjn : j (Classical.choose hj) ∈ J_at (Classical.choose hj) :=
        hj_mem (Classical.choose hj)
      have hJ_eq : J_at (Classical.choose hj) = Jp (Classical.choose hp) := by
        dsimp only [J_at]
        simp [hp]
      rw [hJ_eq, Classical.choose_spec hj] at hjn
      exact hF_sub n (hgp_mem (Classical.choose hp) n hjn)
    · exact Classical.choose_spec (hU_ne n)
    · exact Classical.choose_spec (hU_ne n)
  · refine (mem_supCovers_iff.mp hB_sup).2 fun b hb ↦ ?_
    obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp hb
    let i : Fin (B k).card := (B k).equivFin ⟨b, hbk⟩
    let p : IdxPair := ⟨k, i⟩
    have hb_eq : elem p = b := by
      dsimp only [elem, p, i]
      simp
    let m : ℕ := pos p
    let n : ℕ := j m
    have hex_j : ∃ m', j m' = n := ⟨m, rfl⟩
    have hch_j : Classical.choose hex_j = m := hj_inj (Classical.choose_spec hex_j)
    have hex_p : ∃ p' : IdxPair, pos p' = m := ⟨p, rfl⟩
    have hch_p : Classical.choose hex_p = p := hpos_inj (Classical.choose_spec hex_p)
    have hun_eq : u n = gp p n := by
      dsimp only [u]
      simp only [hex_j, ↓reduceDIte, hch_j, hex_p, hch_p]
    have hnj : n ∈ Jp p := by
      have hm := hj_mem m
      dsimp only [J_at] at hm
      simp only [hex_p, ↓reduceDIte, hch_p] at hm
      exact hm
    have hble : b ≤ u n := by
      rw [← hb_eq, ← hinfp_eq p, hun_eq]
      exact Finset.inf'_le (gp p) hnj
    exact hble.trans (hw ⟨n, rfl⟩)

/-- Lattice generalization of the García-Ferreira--Tamariz-Mascarúa bounded selection theorem:
in a nontrivial bounded lattice with enough meet-primes, if `f : ℕ → ℕ` is positive infinitely
often, then $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ holds if and only if every sequence of
top supremum covers admits finite subselections `B n ⊆ A n` of cardinality `< f n + 1` whose union
lies in `Order.supCovers ⊤`. -/
theorem hasSingleSelection_supCovers_top_iff_bounded_selection
    {P : Type*} [Lattice P] [BoundedOrder P] [Nontrivial P] [HasEnoughInfPrimes P]
    {f : ℕ → ℕ} (hf : {n : ℕ | 0 < f n}.Infinite) :
    Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) ↔
      ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
        ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < f n + 1) ∧
          (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P) :=
  ⟨fun hsel ↦ bounded_selection_of_hasSingleSelection hsel hf,
    hasSingleSelection_of_bounded_selection⟩

/-- Everywhere-positive specialization of
`Papers.arxiv_2102_12901.hasSingleSelection_supCovers_top_iff_bounded_selection`: for `f : ℕ → ℕ`
with `∀ n, 0 < f n`, $S_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ is equivalent to bounded finite
selection of size `< f n + 1`. -/
theorem hasSingleSelection_supCovers_top_iff_bounded_selection_of_pos
    {P : Type*} [Lattice P] [BoundedOrder P] [Nontrivial P] [HasEnoughInfPrimes P]
    {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) :
    Topology.HasSingleSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) ↔
      ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
        ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < f n + 1) ∧
          (⋃ n, (B n : Set P)) ∈ supCovers (⊤ : P) :=
  hasSingleSelection_supCovers_top_iff_bounded_selection (Set.infinite_univ.mono fun n _ ↦ hf n)

/-- Predicate form of the Section 3 bounded selection equivalence for a nontrivial
Pawlikowski lattice (`Papers.arxiv_2102_12901.IsPawlikowski`) with maximum `topP` and
`f : ℕ → ℕ` positive infinitely often. -/
theorem hasSingleSelection_supCovers_of_isPawlikowski_iff_bounded_selection
    {P : Type*} [Lattice P] (hP : IsPawlikowski P) [Nontrivial P]
    (topP : P) (htop : ∀ x, x ≤ topP) {f : ℕ → ℕ} (hf : {n : ℕ | 0 < f n}.Infinite) :
    Topology.HasSingleSelection (supCovers topP) (supCovers topP) ↔
      ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers topP) →
        ∃ B : ℕ → Finset P, (∀ n, (B n : Set P) ⊆ A n ∧ (B n).card < f n + 1) ∧
          (⋃ n, (B n : Set P)) ∈ supCovers topP := by
  classical
  obtain ⟨⟨botP, _, hbt⟩, hprimes⟩ := isPrePawlikowski_iff.mp (isPawlikowski_iff.mp hP).1
  let _ : BoundedOrder P :=
    { bot := botP, bot_le := fun x ↦ (hbt x).1, top := topP, le_top := htop }
  let _ : HasEnoughInfPrimes P := hprimes
  exact hasSingleSelection_supCovers_top_iff_bounded_selection hf

end BoundedSelection

/-! ### Hurewicz property on bounded lattices -/

section HurewiczLattice

/-- Every Hurewicz lattice satisfies $S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem IsHurewiczLattice.hasFinSelection {P : Type*} [Lattice P] [BoundedOrder P]
    (h : IsHurewiczLattice P) :
    Topology.HasFinSelection (supCovers (⊤ : P)) (supCovers (⊤ : P)) := by
  rw [isHurewiczLattice_iff] at h
  rw [Topology.hasFinSelection_iff]
  intro A hA
  obtain ⟨F, hF_sub, hF_sup, _⟩ := h A hA
  refine ⟨fun n ↦ (F n : Set P), fun n ↦ ⟨hF_sub n, (F n).finite_toSet⟩,
    mem_supCovers_iff.mpr ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact le_of_mem_supCovers (hA n) (hF_sub n hn)
  · refine (mem_supCovers_iff.mp hF_sup).2 ?_
    rintro _ ⟨n, rfl⟩
    exact Finset.sup_le fun x hx ↦ hu (Set.mem_iUnion.mpr ⟨n, hx⟩)

/-- Positive witness: the two-element Boolean algebra `Bool` is a Hurewicz lattice. -/
theorem isHurewiczLattice_bool : IsHurewiczLattice Bool := by
  rw [isHurewiczLattice_iff]
  intro A hA
  have htrue : ∀ n, (⊤ : Bool) ∈ A n := fun n ↦ by
    by_contra hnot
    have hub : false ∈ upperBounds (A n) := fun b hb ↦ by
      cases b <;> [exact le_rfl; exact False.elim (hnot hb)]
    exact absurd ((mem_supCovers_iff.mp (hA n)).2 hub) (by decide)
  refine ⟨fun _ ↦ {⊤}, fun n ↦ by simpa using htrue n, ?_, fun p hp ↦ ?_⟩
  · rw [show Set.range (fun _ : ℕ ↦ ({⊤} : Finset Bool).sup id) = {⊤} by ext b; simp]
    exact singleton_mem_supCovers (⊤ : Bool)
  · cases p <;> [simp; exact absurd rfl hp.ne_top]

/-- Negative witness: `Set.FiniteOrCofinite ℝ` is not a Hurewicz lattice, as it fails
$S_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$. -/
theorem not_isHurewiczLattice_finiteOrCofinite_real :
    ¬ IsHurewiczLattice (Set.FiniteOrCofinite ℝ) :=
  fun h ↦ not_hasFinSelection_supCovers_top_finiteOrCofinite_real h.hasFinSelection

private noncomputable def toOpenFinset {X : Type*} [TopologicalSpace X]
    (F : Finset (Set X)) : Finset (TopologicalSpace.Opens X) :=
  let := Classical.propDecidable
  (F.finite_toSet.preimage SetLike.coe_injective.injOn).toFinset

private lemma mem_toOpenFinset_iff {X : Type*} [TopologicalSpace X]
    {F : Finset (Set X)} {W : TopologicalSpace.Opens X} :
    W ∈ toOpenFinset F ↔ (W : Set X) ∈ F := by
  classical
  simp [toOpenFinset]

private lemma image_coe_supCovers_top_iff {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (TopologicalSpace.Opens X)} :
    (((↑) : TopologicalSpace.Opens X → Set X) '' 𝒰) ∈
        Topology.unrestrictedCoversIn {U : Set X | IsOpen U} ↔
      𝒰 ∈ supCovers (⊤ : TopologicalSpace.Opens X) := by
  rw [Topology.mem_unrestrictedCoversIn_iff, Topology.isUnrestrictedCover_iff,
    TopologicalSpace.Opens.mem_supCovers_top_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ ?_, fun hcov ↦ ⟨?_, ?_⟩⟩
  · simpa [Set.sUnion_image] using hcov
  · rintro _ ⟨W, _, rfl⟩; exact W.isOpen
  · simpa [Set.sUnion_image] using hcov

private lemma preimage_coe_supCovers_top_iff {X : Type*} [TopologicalSpace X]
    {𝒱 : Set (Set X)} (hopen : 𝒱 ⊆ {U : Set X | IsOpen U}) :
    (((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' 𝒱) ∈
        supCovers (⊤ : TopologicalSpace.Opens X) ↔
      𝒱 ∈ Topology.unrestrictedCoversIn {U : Set X | IsOpen U} := by
  have himg : ((↑) : TopologicalSpace.Opens X → Set X) ''
      (((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' 𝒱) = 𝒱 := by
    ext U
    refine ⟨fun ⟨W, hW, hWU⟩ ↦ hWU ▸ hW, fun hU ↦ ?_⟩
    exact ⟨⟨U, hopen hU⟩, hU, rfl⟩
  rw [← image_coe_supCovers_top_iff, himg]

private lemma mem_finset_sup_opens_iff {X : Type*} [TopologicalSpace X]
    (F : Finset (TopologicalSpace.Opens X)) (x : X) :
    x ∈ ((F.sup id : TopologicalSpace.Opens X) : Set X) ↔ ∃ W ∈ F, x ∈ (W : Set X) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert W s _ ih =>
    simp only [Finset.sup_insert, id_eq, TopologicalSpace.Opens.coe_sup, Set.mem_union,
      SetLike.mem_coe, Finset.mem_insert, ih]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨W, Or.inl rfl, hx⟩) (fun ⟨V, hV, hx⟩ ↦ ⟨V, Or.inr hV, hx⟩),
      fun ⟨V, hV, hx⟩ ↦ hV.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨V, h, hx⟩)⟩

/-- For any topological space `X`, if `TopologicalSpace.Opens X` is a Hurewicz lattice, then every
sequence of unrestricted open covers admits finite subcollections `F n ⊆ U n` such that every
point of `X` misses `⋃ W ∈ F n, W` for only finitely many `n`. -/
theorem IsHurewiczLattice.opens_pointwise_cofinite {X : Type*} [TopologicalSpace X]
    (h : IsHurewiczLattice (TopologicalSpace.Opens X)) :
    ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.unrestrictedCoversIn {W | IsOpen W}) →
      ∃ F : ℕ → Finset (Set X), (∀ n, (F n : Set (Set X)) ⊆ U n) ∧
        (∀ x : X, {n : ℕ | x ∉ ⋃ W ∈ F n, W}.Finite) := by
  classical
  rw [isHurewiczLattice_iff] at h
  intro U hU
  let U' : ℕ → Set (TopologicalSpace.Opens X) :=
    fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' U n
  have hU' : ∀ n, U' n ∈ supCovers (⊤ : TopologicalSpace.Opens X) := fun n ↦
    (preimage_coe_supCovers_top_iff (Topology.mem_unrestrictedCoversIn_iff.mp (hU n)).1).mpr (hU n)
  obtain ⟨F', hF'_sub, _, hF'_prime⟩ := h U' hU'
  let F : ℕ → Finset (Set X) := fun n ↦ (F' n).image ((↑) : TopologicalSpace.Opens X → Set X)
  refine ⟨F, fun n V hV ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    exact hF'_sub n hW
  · let ξ : Locale.PT (TopologicalSpace.Opens X) := Locale.localePointOfSpacePoint X x
    let p : TopologicalSpace.Opens X := ξ.primeElement
    have hp : InfPrime p := ξ.primeElement_infPrime
    refine (hF'_prime p hp).subset fun n hn ↦ ?_
    refine not_not_intro (Locale.PT.le_primeElement_iff.mpr ?_)
    change ¬ x ∈ (((F' n).sup id : TopologicalSpace.Opens X) : Set X)
    rw [mem_finset_sup_opens_iff]
    intro ⟨W, hW, hxW⟩
    exact hn (Set.mem_iUnion₂.mpr ⟨(W : Set X), Finset.mem_image_of_mem _ hW, hxW⟩)

/-- For any sober topological space `X`, `TopologicalSpace.Opens X` is a Hurewicz lattice if and
only if every sequence of unrestricted open covers admits finite subcollections `F n ⊆ U n` such
that every point of `X` misses `⋃ W ∈ F n, W` for only finitely many `n`. -/
theorem isHurewiczLattice_opens_iff_pointwise_cofinite
    {X : Type*} [TopologicalSpace X] [T0Space X] [QuasiSober X] :
    IsHurewiczLattice (TopologicalSpace.Opens X) ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.unrestrictedCoversIn {W | IsOpen W}) →
        ∃ F : ℕ → Finset (Set X), (∀ n, (F n : Set (Set X)) ⊆ U n) ∧
          (∀ x : X, {n : ℕ | x ∉ ⋃ W ∈ F n, W}.Finite) := by
  classical
  refine ⟨IsHurewiczLattice.opens_pointwise_cofinite,
    fun h ↦ isHurewiczLattice_iff.mpr fun A hA ↦ ?_⟩
  let U : ℕ → Set (Set X) := fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) '' A n
  have hU : ∀ n, U n ∈ Topology.unrestrictedCoversIn {W | IsOpen W} :=
    fun n ↦ image_coe_supCovers_top_iff.mpr (hA n)
  obtain ⟨F, hF_sub, hF_cof⟩ := h U hU
  let F' : ℕ → Finset (TopologicalSpace.Opens X) := fun n ↦ toOpenFinset (F n)
  have hmem_iff : ∀ n x, x ∈ (((F' n).sup id : TopologicalSpace.Opens X) : Set X) ↔
      x ∈ ⋃ W ∈ F n, W := fun n x ↦ by
    rw [mem_finset_sup_opens_iff]
    refine ⟨fun ⟨W, hW, hxW⟩ ↦ Set.mem_iUnion₂.mpr ⟨(W : Set X), mem_toOpenFinset_iff.mp hW, hxW⟩,
      fun hx ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨W, _, hWV⟩ := hF_sub n hV
    exact ⟨W, mem_toOpenFinset_iff.mpr (hWV.symm ▸ hV), hWV.symm ▸ hxV⟩
  refine ⟨F', fun n W hW ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · obtain ⟨W₀, hW₀, hEq⟩ := hF_sub n (mem_toOpenFinset_iff.mp hW)
    exact SetLike.coe_injective hEq ▸ hW₀
  · rw [TopologicalSpace.Opens.mem_supCovers_top_iff]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, -, hn⟩ := (Set.infinite_univ.sdiff (hF_cof x)).nonempty
    have hxn : x ∈ (((F' n).sup id : TopologicalSpace.Opens X) : Set X) :=
      (hmem_iff n x).mpr (by_contra fun hnot ↦ hn hnot)
    exact Set.mem_iUnion₂.mpr ⟨(F' n).sup id, ⟨n, rfl⟩, hxn⟩
  · let ξ : Locale.PT (TopologicalSpace.Opens X) := Locale.PT.ofInfPrime hp
    let x : X := (Locale.homeomorphPTOpens X).symm ξ
    refine (hF_cof x).subset fun n hn ↦ ?_
    change ¬ ¬ (F' n).sup id ≤ p at hn
    rw [not_not] at hn
    rw [Set.mem_ofPred_eq, ← hmem_iff n x]
    intro hx
    have hξ : ξ ((F' n).sup id) := (Locale.mem_open_homeomorphPTOpens_symm_iff ξ _).mp hx
    exact ((Locale.PT.ofInfPrime_apply hp ((F' n).sup id)).mp hξ) hn

/-- For any sober topological space `X`, `TopologicalSpace.Opens X` is a Hurewicz lattice if
and only if `X` satisfies the Scheepers Hurewicz selection principle
$\mathsf{U}_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$. -/
theorem isHurewiczLattice_opens_iff_hasUnionFinSelection_properOpenCovers
    {X : Type*} [TopologicalSpace X] [T0Space X] [QuasiSober X] :
    IsHurewiczLattice (TopologicalSpace.Opens X) ↔
      Topology.HasUnionFinSelection (Topology.properOpenCovers X)
        (Topology.gammaOpenCovers X) := by
  classical
  rw [isHurewiczLattice_opens_iff_pointwise_cofinite, Topology.hasUnionFinSelection_iff]
  refine ⟨fun hpc U hU ↦ ?_, fun hsel U hU ↦ ?_⟩
  · obtain ⟨F, hF_sub, hF_cof⟩ := hpc U fun n ↦
      Topology.properCoversIn_subset_unrestrictedCoversIn _
        (Topology.properOpenCovers_def (X := X) ▸ hU n)
    refine ⟨fun n ↦ (F n : Set (Set X)), fun n ↦ ⟨hF_sub n, (F n).finite_toSet⟩, ?_⟩
    by_cases hex : ∃ n, ⋃₀ (F n : Set (Set X)) = Set.univ
    · exact Or.inr hex
    · push Not at hex
      refine Or.inl (Topology.mem_gammaOpenCovers_iff.mpr ⟨fun _ ⟨n, hEq⟩ ↦
        hEq ▸ isOpen_sUnion fun W hW ↦
          (Topology.mem_properOpenCovers_iff.mp (hU n)).1 W (hF_sub n hW),
        Topology.isGammaCover_range_of_eventually_mem hex fun x ↦ ?_⟩)
      rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
      simpa [Set.compl_ofPred, Set.sUnion_eq_biUnion] using hF_cof x
  · have hUopen : ∀ n, ∀ W ∈ U n, IsOpen W := fun n ↦
      (Topology.mem_unrestrictedCoversIn_iff.mp (hU n)).1
    have hUcov : ∀ n, ⋃₀ U n = Set.univ := fun n ↦
      Topology.isUnrestrictedCover_iff.mp (Topology.mem_unrestrictedCoversIn_iff.mp (hU n)).2
    by_cases hcomp : CompactSpace X
    · choose B hB_sub hB_fin hB_cov using fun n ↦ isCompact_univ.elim_finite_subcover_image
        (hUopen n) fun x _ ↦ by
          obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp ((hUcov n).symm ▸ Set.mem_univ x)
          exact Set.mem_iUnion₂.mpr ⟨W, hW, hxW⟩
      refine ⟨fun n ↦ (hB_fin n).toFinset, fun n ↦ by simpa using hB_sub n, fun x ↦ ?_⟩
      have hemp : {n : ℕ | x ∉ ⋃ W ∈ (hB_fin n).toFinset, W} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦
          hn (by simpa using hB_cov n (Set.mem_univ x))
      rw [hemp]; exact Set.finite_empty
    · have hnc : ¬ IsCompact (Set.univ : Set X) := mt isCompact_univ_iff.mp hcomp
      rw [isCompact_iff_finite_subcover] at hnc; push Not at hnc
      obtain ⟨ι, c, hc_open, hc_cov, hc_nofin⟩ := hnc
      let U' : ℕ → Set (Set X) := fun k ↦ {G : Set X | ∃ (A : Fin (k + 1) → Set X) (i : ι),
        (∀ j, A j ∈ U j.1) ∧ G = (⋂ j, A j) ∩ c i}
      have hU' : ∀ k, U' k ∈ Topology.properOpenCovers X := fun k ↦ by
        refine Topology.mem_properOpenCovers_iff.mpr ⟨?_, Topology.isProperCover_iff.mpr ⟨?_, ?_⟩⟩
        · rintro G ⟨A, i, hA, rfl⟩
          exact (isOpen_iInter_of_finite fun j ↦ hUopen j.1 (A j) (hA j)).inter (hc_open i)
        · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
          choose A hAU hxA using fun j : Fin (k + 1) ↦
            Set.mem_sUnion.mp ((hUcov j.1).symm ▸ Set.mem_univ x)
          obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hc_cov (Set.mem_univ x))
          exact Set.mem_sUnion.mpr ⟨_, ⟨A, i, hAU, rfl⟩, Set.mem_iInter.mpr hxA, hxi⟩
        · rintro ⟨A, i, _, hEq⟩
          exact hc_nofin {i} fun x _ ↦
            Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, (hEq ▸ Set.mem_univ x).2⟩
      obtain ⟨V', hV', hV'_res⟩ := hsel U' hU'
      have hV'_sub : ∀ k, V' k ⊆ U' k := fun k ↦ (hV' k).1
      have hV'_fin : ∀ k, (V' k).Finite := fun k ↦ (hV' k).2
      have hGamma : Set.range (fun k ↦ ⋃₀ V' k) ∈ Topology.gammaOpenCovers X := by
        rcases hV'_res with hGamma | ⟨k, hk⟩
        · exact hGamma
        · exfalso
          have hex_i : ∀ G : V' k, ∃ i : ι, (G : Set X) ⊆ c i := by
            intro G
            have hmem : G.1 ∈ U' k := hV'_sub k G.2
            obtain ⟨_, i, _, hEq⟩ := hmem
            exact ⟨i, hEq ▸ Set.inter_subset_right⟩
          choose idx hidx using hex_i
          let t : Finset ι := (hV'_fin k).toFinset.attach.image fun G ↦
            idx ⟨G.1, (hV'_fin k).mem_toFinset.mp G.2⟩
          refine hc_nofin t fun x _ ↦ ?_
          obtain ⟨G, hG, hxG⟩ := Set.mem_sUnion.mp (hk.symm ▸ Set.mem_univ x)
          let g₀ : {G // G ∈ (hV'_fin k).toFinset} := ⟨G, (hV'_fin k).mem_toFinset.mpr hG⟩
          exact Set.mem_iUnion₂.mpr
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ g₀), hidx ⟨G, hG⟩ hxG⟩
      obtain ⟨g, hg_inj, hg_sub, hg_evt⟩ :=
        (Topology.mem_gammaOpenCovers_iff.mp hGamma).2.exists_injective_seq_eventually_mem
      choose k hk_eq using fun m ↦ hg_sub ⟨m, rfl⟩
      have hk_inj : Function.Injective k :=
        fun m₁ m₂ h ↦ hg_inj (by rw [← hk_eq m₁, ← hk_eq m₂, h])
      have hex : ∀ prev n : ℕ, ∃ j, prev < j ∧ n ≤ k j := fun prev n ↦ by
        by_contra! hall
        have hsub : Set.Ioi prev ⊆ k ⁻¹' (Finset.range n : Set ℕ) := fun j hj ↦
          Finset.mem_coe.mpr (Finset.mem_range.mpr (hall j hj))
        exact absurd (((Finset.finite_toSet (Finset.range n)).preimage hk_inj.injOn).subset hsub)
          (Set.Ioi_infinite prev)
      let m : ℕ → ℕ :=
        Nat.rec (Classical.choose (hex 0 0)) fun n prev ↦ Classical.choose (hex prev (n + 1))
      have hm_mono : StrictMono m :=
        strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hex (m n) (n + 1))).1
      have hm_le : ∀ n, n ≤ k (m n)
        | 0 => (Classical.choose_spec (hex 0 0)).2
        | n + 1 => (Classical.choose_spec (hex (m n) (n + 1))).2
      let pick (n K : ℕ) (hK : n ≤ K) (G : Set X) : Set X :=
        if h : G ∈ U' K then Classical.choose h ⟨n, Nat.lt_succ_of_le hK⟩ else Set.univ
      let F : ℕ → Finset (Set X) :=
        fun n ↦ (hV'_fin (k (m n))).toFinset.image (pick n (k (m n)) (hm_le n))
      refine ⟨F, fun n W hW ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
        have hGU : G ∈ U' (k (m n)) := hV'_sub _ ((hV'_fin _).mem_toFinset.mp hG)
        obtain ⟨_, hA, _⟩ := Classical.choose_spec hGU
        simpa [pick, hGU] using hA ⟨n, Nat.lt_succ_of_le (hm_le n)⟩
      · obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hg_evt x)
        refine ((Finset.range J).finite_toSet).subset fun n hn ↦ ?_; by_contra hlt
        have hx_g : x ∈ g (m n) :=
          hJ (m n) ((Nat.le_of_not_lt (by simpa using hlt)).trans (hm_mono.id_le n))
        obtain ⟨G, hG, hxG⟩ := Set.mem_sUnion.mp ((hk_eq (m n)).symm ▸ hx_g)
        have hGU : G ∈ U' (k (m n)) := hV'_sub (k (m n)) hG
        obtain ⟨_, _, hGeq⟩ := Classical.choose_spec hGU
        have hx_pick : x ∈ pick n (k (m n)) (hm_le n) G := by
          dsimp only [pick]; split_ifs; rw [hGeq] at hxG
          exact Set.mem_iInter.mp hxG.1 ⟨n, Nat.lt_succ_of_le (hm_le n)⟩
        exact hn (Set.mem_iUnion₂.mpr ⟨pick n (k (m n)) (hm_le n) G,
          Finset.mem_image_of_mem _ ((hV'_fin (k (m n))).mem_toFinset.mpr hG), hx_pick⟩)

end HurewiczLattice

end Papers.arxiv_2102_12901
