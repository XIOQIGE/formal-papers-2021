module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Subprobability Valuations, the Stochastic Order, Dirac Valuations, and Push-Forwards

This module formalizes the foundational domain-theoretic and topological valuation infrastructure
from Section 1 and Section 2 of Xiaodong Jia, Michael Mislove, and Vladimir Zamdzhiev,
*The Central Valuations Monad* (`arXiv:2111.10873v1`):

- Lower semi-continuous maps `f : X → D` from a topological space `X` into a directed-complete
  partial order (or preorder) `D`, i.e., maps continuous when `D` is equipped with its Scott
  topology `Topology.WithScott D` (`IsLowerSemicontinuousToDcpo`), together with the equivalence
  with `ScottContinuous` when `X = Topology.WithScott C` and with real-valued
  `LowerSemicontinuous` when `D = unitInterval`.
- Subprobability valuations `Valuation X` on a topological space `X` (and `DcpoValuation D` on a
  dcpo `D` equipped with its Scott topology $\sigma D$), defined as Scott-continuous maps
  $\nu : \mathcal{O}X \to [0, 1]$ satisfying strictness ($\nu(\emptyset) = 0$) and modularity
  ($\nu(U) + \nu(V) = \nu(U \cup V) + \nu(U \cap V)$).
- The stochastic partial order $\nu_1 \le \nu_2 \iff \forall U \in \mathcal{O}X,\; \nu_1(U) \le
  \nu_2(U)$ and the directed-complete partial order (dcpo) structure on `Valuation X` and
  `DcpoValuation D`, with pointwise directed suprema and pointwise characterization of
  Scott-continuous maps into `Valuation X`.
- The Dirac valuation $\delta_x$ (`dirac`), the monad unit $\eta_D : D \to \mathcal{V}D$ (`unit`)
  and its Scott-continuity, the push-forward valuation $f_*(\nu)$ (`pushforward`,
  `pushforwardToDcpo`) along continuous / lower semi-continuous maps, and the functorial action
  $\mathcal{V}(g)$ (`map`) along Scott-continuous maps.

## Main declarations

- `Papers.arxiv_2111_10873.IsLowerSemicontinuousToDcpo`: continuity of `f : X → D` into
  `Topology.WithScott D`, with characterizations for `Topology.WithScott C → D` (`ScottContinuous`)
  and `X → unitInterval` (`LowerSemicontinuous`).
- `Papers.arxiv_2111_10873.Valuation`, `Papers.arxiv_2111_10873.DcpoValuation`: continuous
  subprobability valuations on topological spaces and dcpos, with `PartialOrder`, `OrderBot`,
  `Order.IsDirectedComplete`, and `scottContinuous_iff_forall_apply`.
- `Papers.arxiv_2111_10873.dirac`, `Papers.arxiv_2111_10873.unit`: Dirac valuations and the
  Scott-continuous unit $\eta_D : D \to \mathcal{V}D$.
- `Papers.arxiv_2111_10873.pushforward`, `Papers.arxiv_2111_10873.pushforwardToDcpo`,
  `Papers.arxiv_2111_10873.map`: push-forward valuations along continuous, lower
  semi-continuous, and Scott-continuous maps.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, lines 121–125: subprobability valuations $\mathcal{V}D$, strictness, modularity,
    stochastic order, dcpo structure on $\mathcal{V}D$, Dirac valuation $\delta_x$, unit $\eta_D$,
    and push-forward $\mathcal{V}(g)(\nu)(U) = \nu(g^{-1}(U))$.
  - Section 2, Lemma 3 (lines 186–189) and Theorem 4 (lines 201–204): lower semi-continuous maps
    $f : X \to D$ into a dcpo $D$ and push-forward valuations $f_*(\nu)(O) = \nu(f^{-1}(O))$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

/-! ### Lower Semi-Continuous Maps into a DCPO and Scott-Continuous Maps -/

section LowerSemicontinuousToDcpo

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]

/-- A map `f : X → D` from a topological space `X` to a preorder (or dcpo) `D` is *lower
semi-continuous* if `f` is continuous when `D` is equipped with its Scott topology
`Topology.WithScott D`. -/
def IsLowerSemicontinuousToDcpo (f : X → D) : Prop :=
  Continuous (Topology.WithScott.toScott ∘ f)

/-- Unfolding equation for `IsLowerSemicontinuousToDcpo`. -/
theorem isLowerSemicontinuousToDcpo_def (f : X → D) :
    IsLowerSemicontinuousToDcpo f = Continuous (Topology.WithScott.toScott ∘ f) :=
  rfl

/-- Characterization of `IsLowerSemicontinuousToDcpo`. -/
@[simp, grind =]
theorem isLowerSemicontinuousToDcpo_iff {f : X → D} :
    IsLowerSemicontinuousToDcpo f ↔ Continuous (Topology.WithScott.toScott ∘ f) :=
  Iff.rfl

/-- `f : X → D` is lower semi-continuous into `D` if and only if the preimage of every Scott-open
subset of `D` is open in `X`. -/
theorem isLowerSemicontinuousToDcpo_iff_isOpen_preimage {f : X → D} :
    IsLowerSemicontinuousToDcpo f ↔
      ∀ U : Opens (Topology.WithScott D),
        IsOpen (f ⁻¹' (Topology.WithScott.ofScott '' (U : Set (Topology.WithScott D)))) := by
  rw [isLowerSemicontinuousToDcpo_iff, continuous_def]
  constructor
  · intro h U
    have hpre : f ⁻¹' (Topology.WithScott.ofScott '' (U : Set (Topology.WithScott D))) =
        (Topology.WithScott.toScott ∘ f) ⁻¹' (U : Set (Topology.WithScott D)) := by
      ext x
      simp
    rw [hpre]
    exact h U U.isOpen
  · intro h s hs
    have hpre : (Topology.WithScott.toScott ∘ f) ⁻¹' s =
        f ⁻¹' (Topology.WithScott.ofScott '' s) := by
      ext x
      simp
    rw [hpre]
    exact h ⟨s, hs⟩

/-- Preimage of a Scott-open subset of `D` under a lower semi-continuous map `f : X → D` as an
open subset of `X`. -/
def preimageScottOpen (f : X → D) (hf : IsLowerSemicontinuousToDcpo f)
    (U : Opens (Topology.WithScott D)) : Opens X :=
  U.comap ⟨Topology.WithScott.toScott ∘ f, hf⟩

/-- Underlying set of `preimageScottOpen f hf U`. -/
@[simp]
theorem coe_preimageScottOpen (f : X → D) (hf : IsLowerSemicontinuousToDcpo f)
    (U : Opens (Topology.WithScott D)) :
    (preimageScottOpen f hf U : Set X) =
      (Topology.WithScott.toScott ∘ f) ⁻¹' (U : Set (Topology.WithScott D)) :=
  rfl

/-- Membership in `preimageScottOpen f hf U`. -/
@[simp, grind =]
theorem mem_preimageScottOpen_iff {f : X → D} {hf : IsLowerSemicontinuousToDcpo f}
    {U : Opens (Topology.WithScott D)} {x : X} :
    x ∈ preimageScottOpen f hf U ↔ Topology.WithScott.toScott (f x) ∈ U :=
  Iff.rfl

/-- `preimageScottOpen f hf` preserves the empty open set `⊥`. -/
@[simp]
theorem preimageScottOpen_bot (f : X → D) (hf : IsLowerSemicontinuousToDcpo f) :
    preimageScottOpen f hf ⊥ = ⊥ :=
  rfl

/-- `preimageScottOpen f hf` preserves binary joins `⊔`. -/
@[simp]
theorem preimageScottOpen_sup (f : X → D) (hf : IsLowerSemicontinuousToDcpo f)
    (U V : Opens (Topology.WithScott D)) :
    preimageScottOpen f hf (U ⊔ V) = preimageScottOpen f hf U ⊔ preimageScottOpen f hf V :=
  rfl

/-- `preimageScottOpen f hf` preserves binary meets `⊓`. -/
@[simp]
theorem preimageScottOpen_inf (f : X → D) (hf : IsLowerSemicontinuousToDcpo f)
    (U V : Opens (Topology.WithScott D)) :
    preimageScottOpen f hf (U ⊓ V) = preimageScottOpen f hf U ⊓ preimageScottOpen f hf V :=
  rfl

/-- `preimageScottOpen f hf` is Scott-continuous on `Opens (Topology.WithScott D)`. -/
theorem scottContinuous_preimageScottOpen (f : X → D) (hf : IsLowerSemicontinuousToDcpo f) :
    ScottContinuous (preimageScottOpen f hf) := by
  intro S hSne hSdir U hUlub
  rw [isLUB_iff_sSup_eq] at hUlub ⊢
  subst hUlub
  ext x
  simp

/-- The identity map `Topology.WithScott D → D` (`Topology.WithScott.ofScott`) is lower
semi-continuous. -/
theorem isLowerSemicontinuousToDcpo_ofScott :
    IsLowerSemicontinuousToDcpo (Topology.WithScott.ofScott : Topology.WithScott D → D) :=
  continuous_id

/-- Precomposition of a lower semi-continuous map `f : Y → D` with a continuous map `g : X → Y`
is lower semi-continuous. -/
theorem IsLowerSemicontinuousToDcpo.comp_continuous {f : Y → D}
    (hf : IsLowerSemicontinuousToDcpo f) {g : X → Y} (hg : Continuous g) :
    IsLowerSemicontinuousToDcpo (f ∘ g) :=
  hf.comp hg

/-- A map `g : C → D` between preorders is Scott-continuous if and only if it is continuous from
`Topology.WithScott C` to `Topology.WithScott D`. -/
theorem scottContinuous_iff_continuous_withScott {g : C → D} :
    ScottContinuous g ↔
      Continuous (Topology.WithScott.toScott ∘ g ∘ Topology.WithScott.ofScott) := by
  have h1 :=
    Topology.IsScott.scottContinuousOn_iff_continuous
      (α := Topology.WithScott C) (β := Topology.WithScott D)
      (D := Set.univ)
      (f := Topology.WithScott.toScott ∘ g ∘ Topology.WithScott.ofScott)
      (fun _ _ _ ↦ Set.mem_univ _)
  rw [← h1, scottContinuousOn_univ]
  rfl

/-- A map `g : C → D` is Scott-continuous if and only if `g ∘ WithScott.ofScott` is lower
semi-continuous from `Topology.WithScott C` to `D`. -/
theorem scottContinuous_iff_isLowerSemicontinuousToDcpo {g : C → D} :
    ScottContinuous g ↔
      IsLowerSemicontinuousToDcpo (g ∘ Topology.WithScott.ofScott) :=
  scottContinuous_iff_continuous_withScott

/-- Postcomposition of a lower semi-continuous map `f : X → D` with a Scott-continuous map
`g : D → E` is lower semi-continuous. -/
theorem IsLowerSemicontinuousToDcpo.comp_scottContinuous {f : X → D}
    (hf : IsLowerSemicontinuousToDcpo f) {g : D → E} (hg : ScottContinuous g) :
    IsLowerSemicontinuousToDcpo (g ∘ f) := by
  have hg' : Continuous (Topology.WithScott.toScott ∘ g ∘ Topology.WithScott.ofScott) :=
    scottContinuous_iff_continuous_withScott.mp hg
  exact hg'.comp hf

/-- A map `h : X → unitInterval` is lower semi-continuous into the dcpo `unitInterval` (i.e.
continuous into `Topology.WithScott unitInterval`) if and only if `LowerSemicontinuous h`. -/
theorem isLowerSemicontinuousToDcpo_unitInterval_iff_lowerSemicontinuous {h : X → I} :
    IsLowerSemicontinuousToDcpo h ↔ LowerSemicontinuous h := by
  rw [isLowerSemicontinuousToDcpo_iff, continuous_def, lowerSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro hc t
    have hopen : IsOpen (Topology.WithScott.ofScott ⁻¹' Set.Ioi t) := by
      rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott I) (D := Set.univ), dirSupInaccOn_univ]
      refine ⟨fun _ _ hxy hx ↦ lt_of_lt_of_le hx hxy, fun S _ _ u hulub hu ↦ ?_⟩
      by_contra hno
      exact not_le_of_gt hu
        (hulub.2 fun s hs ↦ le_of_not_gt fun hst ↦ hno ⟨s, hs, hst⟩)
    exact hc _ hopen
  · intro hlsc U hU
    have hUboth :=
      (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott I) (D := Set.univ)).mp hU
    have hUup : IsUpperSet U := hUboth.1
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    let V : Set I := Topology.WithScott.toScott ⁻¹' U
    have hpre_eq : (Topology.WithScott.toScott ∘ h) ⁻¹' U = h ⁻¹' V := rfl
    rw [hpre_eq]
    by_cases hV0 : (0 : I) ∈ V
    · have hVuniv : V = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ hUup (bot_le : (0 : I) ≤ x) hV0
      rw [hVuniv, preimage_univ]
      exact isOpen_univ
    · by_cases hVne : V.Nonempty
      · let a : I := sInf V
        have ha_notMem : a ∉ V := by
          intro haV
          have ha_pos : (0 : I) < a := lt_of_le_of_ne bot_le fun h0 ↦ hV0 (h0 ▸ haV)
          let S : Set (Topology.WithScott I) := Topology.WithScott.ofScott ⁻¹' Set.Iio a
          have hSne : S.Nonempty := ⟨Topology.WithScott.toScott 0, ha_pos⟩
          have hSdir : DirectedOn (· ≤ ·) S := fun x hx y hy ↦ by
            by_cases hxy : Topology.WithScott.ofScott x ≤ Topology.WithScott.ofScott y
            · exact ⟨y, hy, hxy, le_rfl⟩
            · exact ⟨x, hx, le_rfl, le_of_not_ge hxy⟩
          have hSlub : IsLUB S (Topology.WithScott.toScott a) := by
            refine ⟨fun _ hx ↦ le_of_lt hx, fun b hb ↦ ?_⟩
            by_contra hba
            have hba' : Topology.WithScott.ofScott b < a := lt_of_not_ge hba
            obtain ⟨c, hbc, hca⟩ := exists_between hba'
            exact not_le_of_gt hbc (hb (a := Topology.WithScott.toScott c) hca)
          obtain ⟨s, hsS, hsU⟩ := hUinacc hSne hSdir hSlub haV
          exact not_le_of_gt hsS (sInf_le (s := V) (a := Topology.WithScott.ofScott s) hsU)
        have hVeq : V = Set.Ioi a := by
          ext x
          refine ⟨fun hxV ↦ lt_of_le_of_ne (sInf_le hxV)
            (fun hxa ↦ ha_notMem (Subtype.ext hxa ▸ hxV)), fun hax ↦ ?_⟩
          by_contra hxV
          have hle : x ≤ a := le_sInf fun y hyV ↦
            le_of_not_gt fun hyx ↦ hxV (hUup hyx.le hyV)
          exact not_le_of_gt hax hle
        rw [hVeq]
        exact hlsc a
      · rw [Set.not_nonempty_iff_eq_empty.mp hVne, preimage_empty]
        exact isOpen_empty

/-- If `h : X → unitInterval` satisfies `LowerSemicontinuous h`, then for every real `t : ℝ`, the
upper level set `{x : X | t < (h x : ℝ)}` is open in `X`. -/
theorem isOpen_gt_real_of_lowerSemicontinuous {h : X → I} (hh : LowerSemicontinuous h) (t : ℝ) :
    IsOpen {x : X | t < (h x : ℝ)} := by
  by_cases ht0 : t < 0
  · have heq : {x : X | t < (h x : ℝ)} = Set.univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ht0.trans_le (h x).2.1
    rw [heq]
    exact isOpen_univ
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · have heq : {x : X | t < (h x : ℝ)} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (h x).2.2.trans ht1
      rw [heq]
      exact isOpen_empty
    · push Not at ht1
      let tI : I := ⟨t, ht0, ht1.le⟩
      have heq : {x : X | t < (h x : ℝ)} = h ⁻¹' Set.Ioi tI := by
        ext x
        rfl
      rw [heq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hh tI

/-- A map `h : D → unitInterval` from a preorder `D` into `unitInterval` is Scott-continuous if and
only if `h ∘ WithScott.ofScott : WithScott D → unitInterval` is `LowerSemicontinuous`. -/
theorem scottContinuous_unitInterval_iff_lowerSemicontinuous {h : D → I} :
    ScottContinuous h ↔ LowerSemicontinuous (h ∘ Topology.WithScott.ofScott) := by
  rw [scottContinuous_iff_isLowerSemicontinuousToDcpo,
    isLowerSemicontinuousToDcpo_unitInterval_iff_lowerSemicontinuous]

/-- If `h : D → unitInterval` is Scott-continuous, then for every `t : ℝ`, the set
`{x : WithScott D | t < (h (WithScott.ofScott x) : ℝ)}` is Scott-open in `D`. -/
theorem ScottContinuous.isOpen_withScott_gt_real {h : D → I} (hh : ScottContinuous h) (t : ℝ) :
    IsOpen {x : Topology.WithScott D | t < (h (Topology.WithScott.ofScott x) : ℝ)} :=
  isOpen_gt_real_of_lowerSemicontinuous
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh) t

end LowerSemicontinuousToDcpo

/-! ### Continuous Subprobability Valuations and the Stochastic Order -/

/-- A *subprobability valuation* (or continuous subprobability valuation) on a topological space
`X` is a Scott-continuous function `ν : Opens X → unitInterval` satisfying strictness (`ν ⊥ = 0`)
and modularity (`ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V)`). -/
structure Valuation (X : Type*) [TopologicalSpace X] where
  /-- Evaluation of the valuation on an open set. -/
  toFun : Opens X → I
  /-- Strictness: `ν ∅ = 0`. -/
  strict' : toFun ⊥ = 0
  /-- Modularity: `ν U + ν V = ν (U ∪ V) + ν (U ∩ V)`. -/
  modular' : ∀ U V : Opens X,
    (toFun U : ℝ) + (toFun V : ℝ) = (toFun (U ⊔ V) : ℝ) + (toFun (U ⊓ V) : ℝ)
  /-- Scott-continuity on the frame of open sets `Opens X`. -/
  scottContinuous' : ScottContinuous toFun

/-- For a preorder (in particular, a dcpo) `D`, `DcpoValuation D` ($\mathcal{V}D$) is the type of
subprobability valuations on `D` equipped with its Scott topology $\sigma D$. -/
abbrev DcpoValuation (D : Type*) [Preorder D] : Type _ :=
  Valuation (Topology.WithScott D)

namespace Valuation

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

instance instFunLike : FunLike (Valuation X) (Opens X) I where
  coe ν := ν.toFun
  coe_injective := by
    rintro ⟨f₁, _, _, _⟩ ⟨f₂, _, _, _⟩ rfl
    rfl

@[simp]
theorem toFun_eq_coe (ν : Valuation X) : ν.toFun = ν :=
  rfl

@[ext]
theorem ext {ν₁ ν₂ : Valuation X} (h : ∀ U : Opens X, ν₁ U = ν₂ U) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

theorem ext_real {ν₁ ν₂ : Valuation X} (h : ∀ U : Opens X, (ν₁ U : ℝ) = (ν₂ U : ℝ)) :
    ν₁ = ν₂ :=
  ext fun U ↦ Subtype.ext (h U)

/-- Strictness of a valuation: `ν ⊥ = 0`. -/
@[simp]
theorem apply_bot (ν : Valuation X) : ν ⊥ = 0 :=
  ν.strict'

/-- Modularity of a valuation: `ν U + ν V = ν (U ⊔ V) + ν (U ⊓ V)`. -/
theorem modular (ν : Valuation X) (U V : Opens X) :
    (ν U : ℝ) + (ν V : ℝ) = (ν (U ⊔ V) : ℝ) + (ν (U ⊓ V) : ℝ) :=
  ν.modular' U V

/-- Scott-continuity of a valuation on `Opens X`. -/
theorem scottContinuous (ν : Valuation X) : ScottContinuous ν :=
  ν.scottContinuous'

/-- Every valuation is monotone with respect to open-set inclusion. -/
theorem monotone (ν : Valuation X) : Monotone ν :=
  ν.scottContinuous.monotone

/-- Monotonicity of a valuation valued in `ℝ`. -/
theorem apply_mono (ν : Valuation X) {U V : Opens X} (hUV : U ≤ V) :
    (ν U : ℝ) ≤ (ν V : ℝ) :=
  Subtype.coe_le_coe.mpr (ν.monotone hUV)

/-- Every valuation value is non-negative. -/
@[simp]
theorem apply_nonneg (ν : Valuation X) (U : Opens X) : (0 : ℝ) ≤ (ν U : ℝ) :=
  (ν U).2.1

/-- Every subprobability valuation value is at most `1`. -/
@[simp]
theorem apply_le_one (ν : Valuation X) (U : Opens X) : (ν U : ℝ) ≤ 1 :=
  (ν U).2.2

/-- Subadditivity of a valuation: `ν (U ⊔ V) ≤ ν U + ν V`. -/
theorem apply_sup_le_add (ν : Valuation X) (U V : Opens X) :
    (ν (U ⊔ V) : ℝ) ≤ (ν U : ℝ) + (ν V : ℝ) := by
  have hmod := ν.modular U V
  have hnonneg : (0 : ℝ) ≤ (ν (U ⊓ V) : ℝ) := ν.apply_nonneg (U ⊓ V)
  linarith

/-- For a nonempty directed family `D : Set (Opens X)` of open sets, `ν (sSup D) = sSup (ν '' D)`.
-/
theorem apply_sSup_of_directedOn (ν : Valuation X) {D : Set (Opens X)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) :
    ν (sSup D) = sSup (ν '' D) :=
  (ν.scottContinuous hDne hDdir (isLUB_sSup D)).sSup_eq.symm

/-- Real-valued directed supremum preservation for a valuation `ν`. -/
theorem isLUB_real_image_of_directedOn (ν : Valuation X) {D : Set (Opens X)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) :
    IsLUB ((fun U : Opens X ↦ (ν U : ℝ)) '' D) (ν (sSup D) : ℝ) := by
  have hlub : IsLUB (ν '' D) (ν (sSup D)) := ν.scottContinuous hDne hDdir (isLUB_sSup D)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨U, hUD, rfl⟩
    exact Subtype.coe_le_coe.mpr (hlub.1 ⟨U, hUD, rfl⟩)
  · by_cases hb1 : 1 ≤ b
    · exact (ν.apply_le_one _).trans hb1
    · push Not at hb1
      obtain ⟨U₀, hU₀D⟩ := hDne
      have hb0 : 0 ≤ b := (ν.apply_nonneg U₀).trans (hb ⟨U₀, hU₀D, rfl⟩)
      let bI : I := ⟨b, hb0, hb1.le⟩
      have hle : ν (sSup D) ≤ bI := hlub.2 (by
        rintro _ ⟨U, hUD, rfl⟩
        exact Subtype.coe_le_coe.mp (hb ⟨U, hUD, rfl⟩))
      exact Subtype.coe_le_coe.mpr hle

/-! #### The Stochastic Order and DCPO Structure on `Valuation X` -/

/-- The *stochastic order* on `Valuation X`: `ν₁ ≤ ν₂ ↔ ∀ U : Opens X, ν₁ U ≤ ν₂ U`. -/
instance instPartialOrder : PartialOrder (Valuation X) :=
  PartialOrder.lift (fun ν : Valuation X ↦ (ν : Opens X → I)) DFunLike.coe_injective

/-- Characterization of the stochastic order on `Valuation X`. -/
@[simp, grind =]
theorem le_iff {ν₁ ν₂ : Valuation X} :
    ν₁ ≤ ν₂ ↔ ∀ U : Opens X, ν₁ U ≤ ν₂ U :=
  Iff.rfl

/-- Real-valued characterization of the stochastic order on `Valuation X`. -/
theorem le_iff_real {ν₁ ν₂ : Valuation X} :
    ν₁ ≤ ν₂ ↔ ∀ U : Opens X, (ν₁ U : ℝ) ≤ (ν₂ U : ℝ) :=
  Iff.rfl

/-- The zero valuation `⊥` sending every open set to `0`. -/
instance instOrderBot : OrderBot (Valuation X) where
  bot :=
    { toFun := fun _ ↦ 0
      strict' := rfl
      modular' := fun _ _ ↦ by simp
      scottContinuous' := fun _ hne _ _ _ ↦ by
        rw [hne.image_const]
        exact isLUB_singleton }
  bot_le _ _ := bot_le

@[simp]
theorem bot_apply (U : Opens X) : (⊥ : Valuation X) U = 0 :=
  rfl

/-- Helper lemma: if `S` is a nonempty directed set of valuations, then the sum of the least upper
bounds of `{ν U | ν ∈ S}` and `{ν V | ν ∈ S}` in `ℝ` is the least upper bound of
`{ν U + ν V | ν ∈ S}`. -/
private theorem isLUB_add_of_directedOn {S : Set (Valuation X)} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (U V : Opens X) :
    IsLUB ((fun ν : Valuation X ↦ (ν U : ℝ) + (ν V : ℝ)) '' S)
      ((sSup ((fun ν : Valuation X ↦ ν U) '' S) : I) +
        (sSup ((fun ν : Valuation X ↦ ν V) '' S) : I)) := by
  let aU : I := sSup ((fun ν : Valuation X ↦ ν U) '' S)
  let aV : I := sSup ((fun ν : Valuation X ↦ ν V) '' S)
  have hlubU : IsLUB ((fun ν : Valuation X ↦ ν U) '' S) aU := isLUB_sSup _
  have hlubV : IsLUB ((fun ν : Valuation X ↦ ν V) '' S) aV := isLUB_sSup _
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨ν, hνS, rfl⟩
    have h1 : (ν U : ℝ) ≤ (aU : ℝ) := Subtype.coe_le_coe.mpr (hlubU.1 ⟨ν, hνS, rfl⟩)
    have h2 : (ν V : ℝ) ≤ (aV : ℝ) := Subtype.coe_le_coe.mpr (hlubV.1 ⟨ν, hνS, rfl⟩)
    exact add_le_add h1 h2
  · have hU_le : ∀ ν₁ ∈ S, ∀ ν₂ ∈ S, (ν₁ U : ℝ) + (ν₂ V : ℝ) ≤ b := by
      intro ν₁ hν₁ ν₂ hν₂
      obtain ⟨ν, hνS, h₁, h₂⟩ := hSdir ν₁ hν₁ ν₂ hν₂
      have h1U : (ν₁ U : ℝ) ≤ (ν U : ℝ) := h₁ U
      have h2V : (ν₂ V : ℝ) ≤ (ν V : ℝ) := h₂ V
      exact (add_le_add h1U h2V).trans (hb ⟨ν, hνS, rfl⟩)
    have haU_le : ∀ ν₂ ∈ S, (aU : ℝ) ≤ b - (ν₂ V : ℝ) := by
      intro ν₂ hν₂
      by_cases htop : 1 ≤ b - (ν₂ V : ℝ)
      · exact aU.2.2.trans htop
      · push Not at htop
        obtain ⟨ν₁, hν₁⟩ := hSne
        have h0 : 0 ≤ b - (ν₂ V : ℝ) := by
          have := hU_le ν₁ hν₁ ν₂ hν₂
          have h10 : (0 : ℝ) ≤ (ν₁ U : ℝ) := ν₁.apply_nonneg U
          linarith
        let cI : I := ⟨b - (ν₂ V : ℝ), h0, htop.le⟩
        have hle : aU ≤ cI := hlubU.2 (by
          rintro _ ⟨ν, hνS, rfl⟩
          change (ν U : ℝ) ≤ b - (ν₂ V : ℝ)
          linarith [hU_le ν hνS ν₂ hν₂])
        exact Subtype.coe_le_coe.mpr hle
    have haV_le : (aV : ℝ) ≤ b - (aU : ℝ) := by
      by_cases htop : 1 ≤ b - (aU : ℝ)
      · exact aV.2.2.trans htop
      · push Not at htop
        obtain ⟨ν₂, hν₂⟩ := hSne
        have h0 : 0 ≤ b - (aU : ℝ) := by
          have := haU_le ν₂ hν₂
          have h20 : (0 : ℝ) ≤ (ν₂ V : ℝ) := ν₂.apply_nonneg V
          linarith
        let cI : I := ⟨b - (aU : ℝ), h0, htop.le⟩
        have hle : aV ≤ cI := hlubV.2 (by
          rintro _ ⟨ν, hνS, rfl⟩
          change (ν V : ℝ) ≤ b - (aU : ℝ)
          linarith [haU_le ν hνS])
        exact Subtype.coe_le_coe.mpr hle
    linarith

/-- Pointwise supremum of a nonempty directed set `S : Set (Valuation X)` of valuations is again
a valuation on `X`. -/
noncomputable def directedSupValuation (S : Set (Valuation X)) (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) : Valuation X where
  toFun U := sSup ((fun ν : Valuation X ↦ ν U) '' S)
  strict' := by
    apply le_antisymm _ bot_le
    refine sSup_le ?_
    rintro _ ⟨ν, _, rfl⟩
    dsimp
    rw [ν.apply_bot]
    exact le_rfl
  modular' U V := by
    have hL := isLUB_add_of_directedOn hSne hSdir U V
    have hR := isLUB_add_of_directedOn hSne hSdir (U ⊔ V) (U ⊓ V)
    have hset : ((fun ν : Valuation X ↦ (ν U : ℝ) + (ν V : ℝ)) '' S) =
        ((fun ν : Valuation X ↦ (ν (U ⊔ V) : ℝ) + (ν (U ⊓ V) : ℝ)) '' S) := by
      ext r
      constructor
      · rintro ⟨ν, hνS, rfl⟩
        exact ⟨ν, hνS, (ν.modular U V).symm⟩
      · rintro ⟨ν, hνS, rfl⟩
        exact ⟨ν, hνS, ν.modular U V⟩
    rw [hset] at hL
    exact hL.unique hR
  scottContinuous' := by
    intro D hDne hDdir W hWlub
    have hWeq : W = sSup D := hWlub.sSup_eq.symm
    subst hWeq
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨U, hUD, rfl⟩
      refine sSup_le ?_
      rintro _ ⟨ν, hνS, rfl⟩
      exact (ν.monotone (le_sSup hUD)).trans (le_sSup ⟨ν, hνS, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨ν, hνS, rfl⟩
      have hνlub : IsLUB (ν '' D) (ν (sSup D)) := ν.scottContinuous hDne hDdir (isLUB_sSup D)
      have hUb : b ∈ upperBounds (ν '' D) := by
        rintro _ ⟨U, hUD, rfl⟩
        have hbU : sSup ((fun μ : Valuation X ↦ μ U) '' S) ≤ b := hb ⟨U, hUD, rfl⟩
        exact (le_sSup (s := (fun μ : Valuation X ↦ μ U) '' S) ⟨ν, hνS, rfl⟩).trans hbU
      exact hνlub.2 hUb

@[simp]
theorem directedSupValuation_apply (S : Set (Valuation X)) (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (U : Opens X) :
    directedSupValuation S hSne hSdir U = sSup ((fun ν : Valuation X ↦ ν U) '' S) :=
  rfl

/-- `directedSupValuation S hSne hSdir` is the least upper bound of `S` in the stochastic order. -/
theorem isLUB_directedSupValuation {S : Set (Valuation X)} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) :
    IsLUB S (directedSupValuation S hSne hSdir) := by
  refine ⟨fun ν hνS U ↦ le_sSup ⟨ν, hνS, rfl⟩, fun μ hμ U ↦ sSup_le ?_⟩
  rintro _ ⟨ν, hνS, rfl⟩
  exact hμ hνS U

/-- `Valuation X` (and in particular `DcpoValuation D`) is a directed-complete partial order (dcpo)
under the stochastic order. -/
instance instIsDirectedComplete : Order.IsDirectedComplete (Valuation X) where
  exists_isLUB _ hSne hSdir :=
    ⟨directedSupValuation _ hSne hSdir, isLUB_directedSupValuation hSne hSdir⟩

/-- If `ν` is the least upper bound of a nonempty directed family `S` of valuations, then for every
open set `U : Opens X`, `ν U` is the least upper bound of `{μ U | μ ∈ S}`. -/
theorem isLUB_apply_of_isLUB {S : Set (Valuation X)} {ν : Valuation X} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S ν) (U : Opens X) :
    IsLUB ((fun μ : Valuation X ↦ μ U) '' S) (ν U) := by
  have heq : ν = directedSupValuation S hSne hSdir :=
    hlub.unique (isLUB_directedSupValuation hSne hSdir)
  rw [heq, directedSupValuation_apply]
  exact isLUB_sSup _

/-- If `ν` is the least upper bound of a nonempty directed family `S` of valuations, then for every
`U : Opens X`, `ν U = sSup ((fun μ ↦ μ U) '' S)`. -/
theorem apply_eq_sSup_of_isLUB {S : Set (Valuation X)} {ν : Valuation X} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S ν) (U : Opens X) :
    ν U = sSup ((fun μ : Valuation X ↦ μ U) '' S) :=
  (isLUB_apply_of_isLUB hSne hSdir hlub U).sSup_eq.symm

/-- Real-valued least upper bound property for pointwise evaluation of a directed supremum of
valuations. -/
theorem isLUB_real_apply_of_isLUB {S : Set (Valuation X)} {ν : Valuation X} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S ν) (U : Opens X) :
    IsLUB ((fun μ : Valuation X ↦ (μ U : ℝ)) '' S) (ν U : ℝ) := by
  have hlubI := isLUB_apply_of_isLUB hSne hSdir hlub U
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨μ, hμS, rfl⟩
    exact Subtype.coe_le_coe.mpr (hlubI.1 ⟨μ, hμS, rfl⟩)
  · by_cases hb1 : 1 ≤ b
    · exact (ν.apply_le_one U).trans hb1
    · push Not at hb1
      obtain ⟨μ₀, hμ₀S⟩ := hSne
      have hb0 : 0 ≤ b := (μ₀.apply_nonneg U).trans (hb ⟨μ₀, hμ₀S, rfl⟩)
      let bI : I := ⟨b, hb0, hb1.le⟩
      have hle : ν U ≤ bI := hlubI.2 (by
        rintro _ ⟨μ, hμS, rfl⟩
        exact Subtype.coe_le_coe.mp (hb ⟨μ, hμS, rfl⟩))
      exact Subtype.coe_le_coe.mpr hle

/-- For every open set `U : Opens X`, the evaluation map `ν ↦ ν U` is Scott-continuous. -/
theorem scottContinuous_eval (U : Opens X) :
    ScottContinuous (fun ν : Valuation X ↦ ν U) := by
  intro S hSne hSdir ν hlub
  exact isLUB_apply_of_isLUB hSne hSdir hlub U

/-- A map `f : P → Valuation X` from a preorder `P` is Scott-continuous if and only if for every
open set `U : Opens X`, the component `p ↦ f p U` is Scott-continuous. -/
theorem scottContinuous_iff_forall_apply {P : Type*} [Preorder P] {f : P → Valuation X} :
    ScottContinuous f ↔ ∀ U : Opens X, ScottContinuous (fun p : P ↦ f p U) := by
  constructor
  · intro hf U
    exact hf.comp (scottContinuous_eval U)
  · intro hall D hDne hDdir p hplub
    refine ⟨?_, fun μ hμ U ↦ ?_⟩
    · rintro _ ⟨d, hdD, rfl⟩ U
      exact (hall U hDne hDdir hplub).1 ⟨d, hdD, rfl⟩
    · refine (hall U hDne hDdir hplub).2 ?_
      intro y hy
      rcases hy with ⟨d, hdD, rfl⟩
      exact hμ ⟨d, hdD, rfl⟩ U

end Valuation

/-! ### Dirac Valuations, Monad Unit, and Push-Forward Valuations -/

section DiracAndPushforward

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {C D E : Type*} [Preorder C] [Preorder D] [Preorder E]

/-- The *Dirac valuation* $\delta_x$ at a point `x : X`, defined by $\delta_x(U) = 1$ if $x \in U$
and $\delta_x(U) = 0$ otherwise. -/
noncomputable def dirac (x : X) : Valuation X where
  toFun U := by
    classical
    exact if x ∈ U then 1 else 0
  strict' := by
    classical
    simp
  modular' U V := by
    classical
    by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;> simp [hU, hV]
  scottContinuous' := by
    classical
    intro D hDne hDdir W hWlub
    have hWeq : W = sSup D := hWlub.sSup_eq.symm
    subst hWeq
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨U, hUD, rfl⟩
      by_cases hxU : x ∈ U
      · have hxS : x ∈ sSup D := Opens.mem_sSup.mpr ⟨U, hUD, hxU⟩
        simp [hxU, hxS]
      · simp [hxU]
    · by_cases hxS : x ∈ sSup D
      · obtain ⟨U, hUD, hxU⟩ := Opens.mem_sSup.mp hxS
        have h1 : (1 : I) ≤ b := by
          have := hb ⟨U, hUD, rfl⟩
          simpa [hxU] using this
        simpa [hxS] using h1
      · simp [hxS]

/-- Evaluation of `dirac x` on an open set `U`. -/
theorem dirac_apply (x : X) (U : Opens X) :
    dirac x U = (by classical exact if x ∈ U then (1 : I) else 0) :=
  rfl

/-- `dirac x U = 1` when `x ∈ U`. -/
@[simp]
theorem dirac_apply_of_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    dirac x U = 1 := by
  classical
  change (if x ∈ U then (1 : I) else 0) = 1
  simp [hx]

/-- `dirac x U = 0` when `x ∉ U`. -/
@[simp]
theorem dirac_apply_of_notMem {x : X} {U : Opens X} (hx : x ∉ U) :
    dirac x U = 0 := by
  classical
  change (if x ∈ U then (1 : I) else 0) = 0
  simp [hx]

/-- The monad *unit* $\eta_D : D \to \mathcal{V}D$ sending `x : D` to the Dirac valuation
$\delta_x$. -/
noncomputable def unit (P : Type*) [Preorder P] (x : P) : DcpoValuation P :=
  dirac (Topology.WithScott.toScott x)

/-- Unfolding equation for `unit`. -/
theorem unit_def (P : Type*) [Preorder P] (x : P) :
    unit P x = dirac (Topology.WithScott.toScott x) :=
  rfl

/-- Evaluation of `unit D x` on a Scott-open set `U`. -/
theorem unit_apply (x : D) (U : Opens (Topology.WithScott D)) :
    unit D x U = (by classical exact if Topology.WithScott.toScott x ∈ U then (1 : I) else 0) :=
  rfl

/-- `unit D x U = 1` when `toScott x ∈ U`. -/
@[simp]
theorem unit_apply_of_mem {x : D} {U : Opens (Topology.WithScott D)}
    (hx : Topology.WithScott.toScott x ∈ U) :
    unit D x U = 1 :=
  dirac_apply_of_mem hx

/-- `unit D x U = 0` when `toScott x ∉ U`. -/
@[simp]
theorem unit_apply_of_notMem {x : D} {U : Opens (Topology.WithScott D)}
    (hx : Topology.WithScott.toScott x ∉ U) :
    unit D x U = 0 :=
  dirac_apply_of_notMem hx

/-- The monad unit $\eta_D : D \to \mathcal{V}D$ is Scott-continuous. -/
theorem scottContinuous_unit (P : Type*) [Preorder P] :
    ScottContinuous (unit P) := by
  rw [Valuation.scottContinuous_iff_forall_apply]
  intro U S hSne hSdir a halub
  have hUopen : IsOpen (U : Set (Topology.WithScott P)) := U.isOpen
  have hUboth :=
    (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott P) (D := Set.univ)).mp hUopen
  have hUup : IsUpperSet (U : Set (Topology.WithScott P)) := hUboth.1
  have hUinacc : DirSupInacc (U : Set (Topology.WithScott P)) :=
    dirSupInaccOn_univ.mp hUboth.2
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨s, hsS, rfl⟩
    by_cases hsU : Topology.WithScott.toScott s ∈ U
    · have haU : Topology.WithScott.toScott a ∈ U := hUup (halub.1 hsS) hsU
      simp [hsU, haU]
    · simp [hsU]
  · by_cases haU : Topology.WithScott.toScott a ∈ U
    · obtain ⟨s, hsS, hsU⟩ := hUinacc hSne hSdir halub haU
      have h1 : (1 : I) ≤ b := by
        have hsb : unit P s U ≤ b := hb ⟨s, hsS, rfl⟩
        rwa [unit_apply_of_mem hsU] at hsb
      change unit P a U ≤ b
      rwa [unit_apply_of_mem haU]
    · change unit P a U ≤ b
      rw [unit_apply_of_notMem haU]
      exact bot_le

/-- The *push-forward valuation* $f_*(\nu)$ of a valuation $\nu$ on `X` along a continuous map
`f : X → Y`, defined by $f_*(\nu)(U) = \nu(f^{-1}(U))$. -/
def pushforward (f : X → Y) (hf : Continuous f) (ν : Valuation X) : Valuation Y where
  toFun U := ν (U.comap ⟨f, hf⟩)
  strict' := ν.apply_bot
  modular' U V := ν.modular (U.comap ⟨f, hf⟩) (V.comap ⟨f, hf⟩)
  scottContinuous' := by
    intro D hDne hDdir W hWlub
    have hcomap : ScottContinuous (fun U : Opens Y ↦ U.comap ⟨f, hf⟩) := by
      intro S hSne hSdir V hVlub
      rw [isLUB_iff_sSup_eq] at hVlub ⊢
      subst hVlub
      ext x
      simp
    exact (hcomap.comp ν.scottContinuous) hDne hDdir hWlub

/-- Evaluation of `pushforward f hf ν` on an open set `U : Opens Y`. -/
@[simp]
theorem pushforward_apply (f : X → Y) (hf : Continuous f) (ν : Valuation X) (U : Opens Y) :
    pushforward f hf ν U = ν (U.comap ⟨f, hf⟩) :=
  rfl

/-- `pushforward f hf` is Scott-continuous in the valuation argument. -/
theorem scottContinuous_pushforward (f : X → Y) (hf : Continuous f) :
    ScottContinuous (pushforward f hf) := by
  rw [Valuation.scottContinuous_iff_forall_apply]
  intro U
  exact Valuation.scottContinuous_eval (U.comap ⟨f, hf⟩)

/-- Push-forward along the identity map is the identity on valuations. -/
@[simp]
theorem pushforward_id (ν : Valuation X) :
    pushforward (id : X → X) continuous_id ν = ν := by
  ext U
  rfl

/-- Push-forward along a composition of continuous maps is the composition of push-forwards. -/
theorem pushforward_comp {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (ν : Valuation X) :
    pushforward (g ∘ f) (hg.comp hf) ν = pushforward g hg (pushforward f hf ν) := by
  ext U
  rfl

/-- Push-forward of a Dirac valuation is a Dirac valuation at the image point. -/
@[simp]
theorem pushforward_dirac (f : X → Y) (hf : Continuous f) (x : X) :
    pushforward f hf (dirac x) = dirac (f x) := by
  apply Valuation.ext
  intro U
  by_cases hx : f x ∈ U
  · have hx' : x ∈ U.comap ⟨f, hf⟩ := hx
    rw [pushforward_apply, dirac_apply_of_mem hx', dirac_apply_of_mem hx]
  · have hx' : x ∉ U.comap ⟨f, hf⟩ := hx
    rw [pushforward_apply, dirac_apply_of_notMem hx', dirac_apply_of_notMem hx]

/-- The *push-forward valuation* $f_*(\nu) \in \mathcal{V}D$ of a valuation $\nu$ on a topological
space `X` along a lower semi-continuous map `f : X → D` into a preorder / dcpo `D`
(Theorem 4, line 203: $f_*(\nu) \defeq \lambda O \in \sigma D.\, \nu(f^{-1}(O))$). -/
def pushforwardToDcpo (f : X → D) (hf : IsLowerSemicontinuousToDcpo f) (ν : Valuation X) :
    DcpoValuation D :=
  pushforward (Topology.WithScott.toScott ∘ f) hf ν

/-- Evaluation of `pushforwardToDcpo f hf ν` on a Scott-open set `O : Opens (WithScott D)`. -/
@[simp]
theorem pushforwardToDcpo_apply (f : X → D) (hf : IsLowerSemicontinuousToDcpo f)
    (ν : Valuation X) (O : Opens (Topology.WithScott D)) :
    pushforwardToDcpo f hf ν O = ν (preimageScottOpen f hf O) :=
  rfl

/-- `pushforwardToDcpo f hf` is Scott-continuous in the valuation argument. -/
theorem scottContinuous_pushforwardToDcpo (f : X → D) (hf : IsLowerSemicontinuousToDcpo f) :
    ScottContinuous (pushforwardToDcpo f hf) :=
  scottContinuous_pushforward (Topology.WithScott.toScott ∘ f) hf

/-- Push-forward of a Dirac valuation along a lower semi-continuous map `f : X → D` is the unit
valuation at `f x`. -/
@[simp]
theorem pushforwardToDcpo_dirac (f : X → D) (hf : IsLowerSemicontinuousToDcpo f) (x : X) :
    pushforwardToDcpo f hf (dirac x) = unit D (f x) :=
  pushforward_dirac (Topology.WithScott.toScott ∘ f) hf x

/-- Push-forward along the identity map `WithScott.ofScott : WithScott D → D` is the identity on
`DcpoValuation D`. -/
@[simp]
theorem pushforwardToDcpo_ofScott (ν : DcpoValuation D) :
    pushforwardToDcpo (Topology.WithScott.ofScott : Topology.WithScott D → D)
      isLowerSemicontinuousToDcpo_ofScott ν = ν :=
  pushforward_id ν

/-- The functorial action $\mathcal{V}(g) : \mathcal{V}D \to \mathcal{V}E$ of the valuation
functor on a Scott-continuous map `g : D → E`, defined concretely by
$\mathcal{V}(g)(\nu)(U) = \nu(g^{-1}(U))$. -/
def map (g : D → E) (hg : ScottContinuous g) (ν : DcpoValuation D) : DcpoValuation E :=
  pushforwardToDcpo (g ∘ Topology.WithScott.ofScott)
    (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) ν

/-- Evaluation of `map g hg ν` on a Scott-open set `U : Opens (WithScott E)`. -/
@[simp]
theorem map_apply (g : D → E) (hg : ScottContinuous g) (ν : DcpoValuation D)
    (U : Opens (Topology.WithScott E)) :
    map g hg ν U =
      ν (preimageScottOpen (g ∘ Topology.WithScott.ofScott)
        (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) U) :=
  rfl

/-- `map g hg` is Scott-continuous from `DcpoValuation D` to `DcpoValuation E`. -/
theorem scottContinuous_map (g : D → E) (hg : ScottContinuous g) :
    ScottContinuous (map g hg) :=
  scottContinuous_pushforwardToDcpo (g ∘ Topology.WithScott.ofScott)
    (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg)

/-- Functor identity law: `map id ScottContinuous.id ν = ν`. -/
@[simp]
theorem map_id (ν : DcpoValuation D) :
    map (id : D → D) ScottContinuous.id ν = ν := by
  ext U
  rfl

/-- Functor composition law: `map (h ∘ g) _ ν = map h _ (map g _ ν)`. -/
theorem map_comp {g : C → D} (hg : ScottContinuous g) {h : D → E} (hh : ScottContinuous h)
    (ν : DcpoValuation C) :
    map (h ∘ g) (hg.comp hh) ν = map h hh (map g hg ν) := by
  ext U
  rfl

/-- Action of `map g hg` on the unit valuation $\eta_D(x) = \delta_x$. -/
@[simp]
theorem map_unit (g : D → E) (hg : ScottContinuous g) (x : D) :
    map g hg (unit D x) = unit E (g x) :=
  pushforwardToDcpo_dirac (g ∘ Topology.WithScott.ofScott)
    (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) (Topology.WithScott.toScott x)

end DiracAndPushforward

end Papers.arxiv_2111_10873
