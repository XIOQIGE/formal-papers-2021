module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, Anand Srivastav, "Hemivariational Inequalities on Graphs",
   arXiv:2106.05136, https://arxiv.org/abs/2106.05136. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.AubinLions
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts
public import Papers.arxiv_2106_05136.WeightedGraphCompactness

/-!
# Bochner–Sobolev Evolution Spaces on Graphs

This module formalizes the evolution function spaces $\mathcal{V}$, $\mathcal{W}_0$, and
$\mathcal{M}_0$ and their continuous and Aubin–Lions–Simon compact embeddings from Section 5
of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav,
*Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`, `main.tex`, lines 607–644).

## Main declarations

- `Papers.arxiv_2106_05136.TimeVertexL2`, `Papers.arxiv_2106_05136.TimeGraphW0`,
  `Papers.arxiv_2106_05136.GelfandEvolution`, `Papers.arxiv_2106_05136.TimeGraphM0`:
  Bochner–Sobolev evolution spaces $\mathcal{V} = L^2(0, \mathsf{T}; \ell^2(\mathsf{V}, \mu))$,
  $\mathcal{W}_0 = L^2(0, \mathsf{T}; \mathsf{W}_0)$, and the Gelfand-triple evolution space
  $\mathcal{M}_0 = \{\phi \in \mathcal{W}_0 \mid \partial_t \phi \in \mathcal{W}_0^*\}$
  relative to the pivot embedding $\mathsf{W}_0 \hookrightarrow \ell^2(\mathsf{V}, \mu)$.
- `Papers.arxiv_2106_05136.timeGraphM0SumNorm`,
  `Papers.arxiv_2106_05136.norm_le_timeGraphM0SumNorm`,
  `Papers.arxiv_2106_05136.timeGraphM0SumNorm_le_two_mul_norm`: two-sided equivalence between
  the Hilbert graph norm and the sum norm
  $\|\phi\|_{\mathcal{W}_0} + \|\partial_t \phi\|_{\mathcal{W}_0^*}$.
- `Papers.arxiv_2106_05136.w0ToTimeVertexL2`,
  `Papers.arxiv_2106_05136.m0ToContinuousVertexL2`,
  `Papers.arxiv_2106_05136.m0ToTimeVertexL2`,
  `Papers.arxiv_2106_05136.isCompactOperator_m0ToTimeVertexL2`: continuous embedding
  $\mathcal{W}_0 \hookrightarrow \mathcal{V}$, continuous time-trace embedding
  $\mathcal{M}_0 \hookrightarrow C([0, \mathsf{T}]; \ell^2(\mathsf{V}, \mu))$, and
  Aubin–Lions–Simon compact embedding $\mathcal{M}_0 \hookrightarrow \mathcal{V}$.

## Source correspondence

- Section 5 (`main.tex`, lines 607, 637–644): `TimeVertexL2`, `TimeGraphW0`, `TimeGraphM0`,
  `timeGraphM0SumNorm`, `norm_le_timeGraphM0SumNorm`, `timeGraphM0SumNorm_le_two_mul_norm`,
  `w0ToTimeVertexL2`, `m0ToContinuousVertexL2`, `m0ToTimeVertexL2`,
  `isCompactOperator_m0ToTimeVertexL2`.

## Formalization Notes

Formalization notes:

- As in Section 4 (`main.tex`, lines 531, 569, 572), Section 5 (`main.tex`, lines 639, 642, 669,
  690, 703) writes $\mathcal{W}_0$ interchangeably with its dual $\mathcal{W}_0^*$, stating
  $\partial_t \phi \in \mathcal{W}_0$ in line 639. Relative to the Gelfand triple
  $\mathsf{W}_0 \hookrightarrow \ell^2(\mathsf{V}, \mu) \hookrightarrow \mathsf{W}_0^*$, the
  weak time derivative $\partial_t \phi$ is taken in the $\ell^2(\mathsf{V}, \mu)$ pivot pairing
  and belongs to $L^2(0, \mathsf{T}; \mathsf{W}_0^*)$ (`TimeGraphM0` via `GelfandEvolution`),
  preserving the continuous trace into $C([0, \mathsf{T}]; \ell^2(\mathsf{V}, \mu))$, compact
  embedding into $\mathcal{V}$, integration by parts, and maximal monotonicity of $\partial_t$.
- In line 643, the continuous embedding $\mathcal{M}_0 \subset C(0, T; \ell^2(\mathsf{V}, \mu))$
  denotes continuous trajectories on the closed interval $[0, T]$, formalized via
  `C(Set.Icc 0 T, VertexL2 G)`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

universe u v

namespace Papers.arxiv_2106_05136

section GelfandEvol

/-- Banach-valued Gelfand-triple evolution space `L²(0, T; V₀) ∩ H¹(0, T; V₀*)` relative to the
pivot embedding `ι : V₀ →L[ℝ] H₀`. Wrapping `TauCeti.EvolutionSpace ι 0 T` keeps typeclass
resolution decoupled from the underlying `GraphStep` carrier. -/
structure GelfandEvolution {V₀ : Type u} {H₀ : Type v} [NormedAddCommGroup V₀]
    [NormedSpace ℝ V₀] [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    (ι : V₀ →L[ℝ] H₀) (T : ℝ) where
  /-- Underlying `TauCeti.EvolutionSpace` element on `(0, T)`. -/
  val : TauCeti.EvolutionSpace ι 0 T

variable {V₀ : Type u} {H₀ : Type v} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] {ι : V₀ →L[ℝ] H₀} {T : ℝ}

/-- Injectivity of `GelfandEvolution.val`. -/
theorem GelfandEvolution.val_injective :
    Function.Injective (GelfandEvolution.val :
      GelfandEvolution ι T → TauCeti.EvolutionSpace ι 0 T) := by
  rintro ⟨u⟩ ⟨v⟩ h; congr

/-- Zero element of `GelfandEvolution ι T`. -/
instance instZeroGelfandEvolution : Zero (GelfandEvolution ι T) := ⟨⟨0⟩⟩
/-- Addition on `GelfandEvolution ι T`. -/
instance instAddGelfandEvolution : Add (GelfandEvolution ι T) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
/-- Negation on `GelfandEvolution ι T`. -/
instance instNegGelfandEvolution : Neg (GelfandEvolution ι T) := ⟨fun u ↦ ⟨-u.val⟩⟩
/-- Subtraction on `GelfandEvolution ι T`. -/
instance instSubGelfandEvolution : Sub (GelfandEvolution ι T) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
/-- Real scalar multiplication on `GelfandEvolution ι T`. -/
instance instSMulRealGelfandEvolution : SMul ℝ (GelfandEvolution ι T) := ⟨fun c u ↦ ⟨c • u.val⟩⟩
/-- Natural-number scalar multiplication on `GelfandEvolution ι T`. -/
instance instSMulNatGelfandEvolution : SMul ℕ (GelfandEvolution ι T) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
/-- Integer scalar multiplication on `GelfandEvolution ι T`. -/
instance instSMulIntGelfandEvolution : SMul ℤ (GelfandEvolution ι T) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

@[simp] theorem GelfandEvolution.val_zero : (0 : GelfandEvolution ι T).val = 0 := rfl
@[simp] theorem GelfandEvolution.val_add (u v : GelfandEvolution ι T) :
    (u + v).val = u.val + v.val := rfl
@[simp] theorem GelfandEvolution.val_neg (u : GelfandEvolution ι T) :
    (-u).val = -u.val := rfl
@[simp] theorem GelfandEvolution.val_sub (u v : GelfandEvolution ι T) :
    (u - v).val = u.val - v.val := rfl
@[simp] theorem GelfandEvolution.val_smul (c : ℝ) (u : GelfandEvolution ι T) :
    (c • u).val = c • u.val := rfl
@[simp] theorem GelfandEvolution.val_nsmul (n : ℕ) (u : GelfandEvolution ι T) :
    (n • u).val = n • u.val := rfl
@[simp] theorem GelfandEvolution.val_zsmul (n : ℤ) (u : GelfandEvolution ι T) :
    (n • u).val = n • u.val := rfl

/-- Additive commutative group structure on `GelfandEvolution ι T`. -/
instance instAddCommGroupGelfandEvolution : AddCommGroup (GelfandEvolution ι T) :=
  Function.Injective.addCommGroup GelfandEvolution.val GelfandEvolution.val_injective
    GelfandEvolution.val_zero GelfandEvolution.val_add GelfandEvolution.val_neg
    GelfandEvolution.val_sub (fun u n ↦ GelfandEvolution.val_nsmul n u)
    (fun u n ↦ GelfandEvolution.val_zsmul n u)

/-- Real module structure on `GelfandEvolution ι T`. -/
instance instModuleGelfandEvolution : Module ℝ (GelfandEvolution ι T) :=
  Function.Injective.module ℝ
    ({ toFun := GelfandEvolution.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      GelfandEvolution ι T →+ TauCeti.EvolutionSpace ι 0 T)
    GelfandEvolution.val_injective GelfandEvolution.val_smul

/-- Normed additive commutative group structure on `GelfandEvolution ι T`. -/
instance instNormedAddCommGroupGelfandEvolution : NormedAddCommGroup (GelfandEvolution ι T) :=
  NormedAddCommGroup.induced (GelfandEvolution ι T) (TauCeti.EvolutionSpace ι 0 T)
    ({ toFun := GelfandEvolution.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      GelfandEvolution ι T →+ TauCeti.EvolutionSpace ι 0 T)
    GelfandEvolution.val_injective

/-- Definitional norm identity `‖u‖ = ‖u.val‖` on `GelfandEvolution ι T`. -/
theorem GelfandEvolution.norm_def (u : GelfandEvolution ι T) : ‖u‖ = ‖u.val‖ := rfl

/-- Normed real vector space structure on `GelfandEvolution ι T`. -/
instance instNormedSpaceGelfandEvolution : NormedSpace ℝ (GelfandEvolution ι T) where
  norm_smul_le c u := by
    rw [GelfandEvolution.norm_def, GelfandEvolution.val_smul, norm_smul,
      GelfandEvolution.norm_def]

/-- Completeness of `GelfandEvolution ι T` whenever `V₀` is complete. -/
instance instCompleteSpaceGelfandEvolution [CompleteSpace V₀] :
    CompleteSpace (GelfandEvolution ι T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hc : CauchySeq (fun n ↦ (u n).val) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨v⟩, ?_⟩
  rw [Metric.tendsto_nhds] at hv ⊢
  exact hv

/-- Value trajectory `u.value ∈ L²(0, T; V₀)` of `u : GelfandEvolution ι T`. -/
def GelfandEvolution.value (u : GelfandEvolution ι T) :
    MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T)) :=
  TauCeti.EvolutionSpace.value u.val

/-- Gelfand-triple weak time derivative `u.timeDeriv ∈ L²(0, T; V₀*)` of
`u : GelfandEvolution ι T`. -/
def GelfandEvolution.timeDeriv (u : GelfandEvolution ι T) :
    MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)) :=
  TauCeti.EvolutionSpace.timeDeriv u.val

/-- Construct a `GelfandEvolution ι T` element from `value`, `timeDeriv`, and the weak
derivative witness in the Gelfand pivot pairing. -/
def GelfandEvolution.ofWeakDeriv
    (u : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T)))
    (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) d 1) : GelfandEvolution ι T :=
  ⟨TauCeti.EvolutionSpace.mk u d h⟩

@[simp] theorem GelfandEvolution.value_ofWeakDeriv
    (u : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T)))
    (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) d 1) :
    (GelfandEvolution.ofWeakDeriv u d h).value = u :=
  TauCeti.EvolutionSpace.value_mk u d h

@[simp] theorem GelfandEvolution.timeDeriv_ofWeakDeriv
    (u : MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T)))
    (d : MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)))
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) d 1) :
    (GelfandEvolution.ofWeakDeriv u d h).timeDeriv = d :=
  TauCeti.EvolutionSpace.timeDeriv_mk u d h

/-- Weak derivative relation satisfied by `u.value` and `u.timeDeriv` on `(0, T)`. -/
theorem GelfandEvolution.hasWeakLineDerivOn (u : GelfandEvolution ι T) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u.value t))) u.timeDeriv 1 :=
  TauCeti.EvolutionSpace.hasWeakLineDerivOn u.val

/-- Extensionality for `GelfandEvolution ι T` from equality of `value`. -/
@[ext] theorem GelfandEvolution.ext {u v : GelfandEvolution ι T} (h : u.value = v.value) :
    u = v :=
  GelfandEvolution.val_injective (TauCeti.EvolutionSpace.ext h)

@[simp] theorem GelfandEvolution.value_zero : (0 : GelfandEvolution ι T).value = 0 :=
  TauCeti.EvolutionSpace.value_zero
@[simp] theorem GelfandEvolution.value_add (u v : GelfandEvolution ι T) :
    (u + v).value = u.value + v.value :=
  TauCeti.EvolutionSpace.value_add u.val v.val
@[simp] theorem GelfandEvolution.value_neg (u : GelfandEvolution ι T) :
    (-u).value = -u.value :=
  TauCeti.EvolutionSpace.value_neg u.val
@[simp] theorem GelfandEvolution.value_sub (u v : GelfandEvolution ι T) :
    (u - v).value = u.value - v.value :=
  TauCeti.EvolutionSpace.value_sub u.val v.val
@[simp] theorem GelfandEvolution.value_smul (c : ℝ) (u : GelfandEvolution ι T) :
    (c • u).value = c • u.value :=
  TauCeti.EvolutionSpace.value_smul c u.val

@[simp] theorem GelfandEvolution.timeDeriv_zero : (0 : GelfandEvolution ι T).timeDeriv = 0 :=
  TauCeti.EvolutionSpace.timeDeriv_zero
@[simp] theorem GelfandEvolution.timeDeriv_add (u v : GelfandEvolution ι T) :
    (u + v).timeDeriv = u.timeDeriv + v.timeDeriv :=
  TauCeti.EvolutionSpace.timeDeriv_add u.val v.val
@[simp] theorem GelfandEvolution.timeDeriv_neg (u : GelfandEvolution ι T) :
    (-u).timeDeriv = -u.timeDeriv :=
  TauCeti.EvolutionSpace.timeDeriv_neg u.val
@[simp] theorem GelfandEvolution.timeDeriv_sub (u v : GelfandEvolution ι T) :
    (u - v).timeDeriv = u.timeDeriv - v.timeDeriv :=
  TauCeti.EvolutionSpace.timeDeriv_sub u.val v.val
@[simp] theorem GelfandEvolution.timeDeriv_smul (c : ℝ) (u : GelfandEvolution ι T) :
    (c • u).timeDeriv = c • u.timeDeriv :=
  TauCeti.EvolutionSpace.timeDeriv_smul c u.val

/-- Squared Hilbert norm identity `‖u‖ ^ 2 = ‖u.value‖ ^ 2 + ‖u.timeDeriv‖ ^ 2`. -/
theorem GelfandEvolution.norm_sq_eq (u : GelfandEvolution ι T) :
    ‖u‖ ^ 2 = ‖u.value‖ ^ 2 + ‖u.timeDeriv‖ ^ 2 :=
  TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq u.val

/-- Component bound `‖u.value‖ ≤ ‖u‖`. -/
theorem GelfandEvolution.norm_value_le (u : GelfandEvolution ι T) : ‖u.value‖ ≤ ‖u‖ :=
  TauCeti.EvolutionSpace.norm_value_le u.val

/-- Component bound `‖u.timeDeriv‖ ≤ ‖u‖`. -/
theorem GelfandEvolution.norm_timeDeriv_le (u : GelfandEvolution ι T) : ‖u.timeDeriv‖ ≤ ‖u‖ :=
  TauCeti.EvolutionSpace.norm_timeDeriv_le u.val

/-- Continuous linear projection `GelfandEvolution ι T →L[ℝ] L²(0, T; V₀)`. -/
def GelfandEvolution.valueL (ι : V₀ →L[ℝ] H₀) (T : ℝ) :
    GelfandEvolution ι T →L[ℝ] MeasureTheory.Lp V₀ 2 (volume.restrict (Set.Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := GelfandEvolution.value
      map_add' := GelfandEvolution.value_add
      map_smul' := GelfandEvolution.value_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_value_le)

@[simp] theorem GelfandEvolution.valueL_apply (u : GelfandEvolution ι T) :
    GelfandEvolution.valueL ι T u = u.value := by
  unfold GelfandEvolution.valueL; rfl

/-- Continuous linear projection `GelfandEvolution ι T →L[ℝ] L²(0, T; V₀*)`. -/
def GelfandEvolution.timeDerivL (ι : V₀ →L[ℝ] H₀) (T : ℝ) :
    GelfandEvolution ι T →L[ℝ]
      MeasureTheory.Lp (StrongDual ℝ V₀) 2 (volume.restrict (Set.Ioo 0 T)) :=
  LinearMap.mkContinuous
    { toFun := GelfandEvolution.timeDeriv
      map_add' := GelfandEvolution.timeDeriv_add
      map_smul' := GelfandEvolution.timeDeriv_smul }
    1 (fun u ↦ by rw [one_mul]; exact u.norm_timeDeriv_le)

@[simp] theorem GelfandEvolution.timeDerivL_apply (u : GelfandEvolution ι T) :
    GelfandEvolution.timeDerivL ι T u = u.timeDeriv := by
  unfold GelfandEvolution.timeDerivL; rfl

/-- Continuous time-trace map `GelfandEvolution ι T →L[ℝ] C([0, T], H₀)` for `0 < T`. -/
def GelfandEvolution.toContinuousMap [CompleteSpace V₀] [CompleteSpace H₀]
    (hT : 0 < T) : GelfandEvolution ι T →L[ℝ] C(Set.Icc 0 T, H₀) :=
  let L : TauCeti.EvolutionSpace ι 0 T →L[ℝ] C(Set.Icc 0 T, H₀) :=
    TauCeti.EvolutionSpace.toContinuousMap hT
  LinearMap.mkContinuous
    { toFun := fun u ↦ L u.val
      map_add' := fun u₁ u₂ ↦ L.map_add u₁.val u₂.val
      map_smul' := fun c u ↦ L.map_smul c u.val }
    ‖L‖ (fun u ↦ by rw [GelfandEvolution.norm_def]; exact L.le_opNorm u.val)

/-- Almost-everywhere agreement of `t ↦ ι (u.value t)` with the continuous representative
`GelfandEvolution.toContinuousMap hT u` on `(0, T)`. -/
theorem GelfandEvolution.value_ae_eq_toContinuousMap [CompleteSpace V₀] [CompleteSpace H₀]
    (hT : 0 < T) (u : GelfandEvolution ι T) :
    (fun t ↦ ι (u.value t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ GelfandEvolution.toContinuousMap hT u (Set.projIcc 0 T hT.le t) :=
  TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT u.val

/-- Characterization of `GelfandEvolution.toContinuousMap hT u = w` via almost-everywhere
equality on `(0, T)`. -/
theorem GelfandEvolution.toContinuousMap_eq_iff [CompleteSpace V₀] [CompleteSpace H₀]
    (hT : 0 < T) (u : GelfandEvolution ι T) (w : C(Set.Icc 0 T, H₀)) :
    GelfandEvolution.toContinuousMap hT u = w ↔
      (fun t ↦ ι (u.value t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ w (Set.projIcc 0 T hT.le t) :=
  TauCeti.EvolutionSpace.toContinuousMap_eq_iff hT u.val w

/-- Injectivity of `GelfandEvolution.toContinuousMap hT` when `ι` is injective. -/
theorem GelfandEvolution.toContinuousMap_injective [CompleteSpace V₀] [CompleteSpace H₀]
    (hT : 0 < T) (hι : Function.Injective ι) :
    Function.Injective (GelfandEvolution.toContinuousMap (ι := ι) hT) := fun _ _ h ↦
  GelfandEvolution.val_injective
    (TauCeti.EvolutionSpace.toContinuousMap_injective hT hι h)

/-- Continuous linear map `GelfandEvolution ι T →L[ℝ] L²(0, T; H₀)` induced by `ι`. -/
def GelfandEvolution.pivotLpL (ι : V₀ →L[ℝ] H₀) (T : ℝ) :
    GelfandEvolution ι T →L[ℝ] MeasureTheory.Lp H₀ 2 (volume.restrict (Set.Ioo 0 T)) :=
  (ι.compLpL 2 (volume.restrict (Set.Ioo 0 T))).comp (GelfandEvolution.valueL ι T)

/-- Formula for `GelfandEvolution.pivotLpL ι T u`. -/
theorem GelfandEvolution.pivotLpL_apply (ι : V₀ →L[ℝ] H₀) (T : ℝ) (u : GelfandEvolution ι T) :
    GelfandEvolution.pivotLpL ι T u = ι.compLp u.value := by
  unfold GelfandEvolution.pivotLpL
  rfl

/-- Compactness of `GelfandEvolution.pivotLpL ι T` when `ι` is compact (Aubin–Lions–Simon). -/
theorem GelfandEvolution.isCompactOperator_pivotLpL [CompleteSpace V₀] [CompleteSpace H₀]
    (hι : IsCompactOperator ι) (T : ℝ) :
    IsCompactOperator (GelfandEvolution.pivotLpL ι T) := by
  obtain ⟨K, hK, hK0⟩ := TauCeti.EvolutionSpace.isCompactOperator_pivotLpL hι 0 T
  refine ⟨K, hK, ?_⟩
  have hcont : Continuous (GelfandEvolution.val :
      GelfandEvolution ι T → TauCeti.EvolutionSpace ι 0 T) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {_} h ↦ h⟩
  have hpre : (GelfandEvolution.pivotLpL ι T) ⁻¹' K =
      GelfandEvolution.val ⁻¹' ((TauCeti.EvolutionSpace.pivotLpL ι 0 T) ⁻¹' K) := by
    ext u
    simp only [Set.mem_preimage]
    have heq : GelfandEvolution.pivotLpL ι T u = TauCeti.EvolutionSpace.pivotLpL ι 0 T u.val := by
      rw [GelfandEvolution.pivotLpL_apply, TauCeti.EvolutionSpace.pivotLpL_apply]
      rfl
    rw [heq]
  rw [hpre]
  exact hcont.continuousAt.preimage_mem_nhds hK0

/-- Interval integrability of the duality pairing `r ↦ u.timeDeriv r (v.value r)` on `[s, t]`. -/
theorem GelfandEvolution.intervalIntegrable_timeDeriv_value (u v : GelfandEvolution ι T)
    (s t : Set.Icc 0 T) :
    IntervalIntegrable (fun r ↦ u.timeDeriv r (v.value r)) volume (s : ℝ) (t : ℝ) :=
  TauCeti.EvolutionSpace.intervalIntegrable_timeDeriv_value u.val v.val s t

/-- Integration by parts for `u, v : GelfandEvolution ι T` on `[s, t] ⊆ [0, T]`. -/
theorem GelfandEvolution.integral_timeDeriv_value_eq_sub [CompleteSpace V₀] [CompleteSpace H₀]
    (hT : 0 < T) (u v : GelfandEvolution ι T) (s t : Set.Icc 0 T) :
    ∫ r in (s : ℝ)..(t : ℝ), u.timeDeriv r (v.value r) =
      ⟪GelfandEvolution.toContinuousMap hT u t, GelfandEvolution.toContinuousMap hT v t⟫_ℝ -
        ⟪GelfandEvolution.toContinuousMap hT u s, GelfandEvolution.toContinuousMap hT v s⟫_ℝ -
          ∫ r in (s : ℝ)..(t : ℝ), v.timeDeriv r (u.value r) :=
  TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hT u.val v.val s t

end GelfandEvol

section EvolutionSpaces

variable {V : Type u}

/-- Bochner space `V = L²(0, T; ℓ²(V, μ))` on `(0, T)` (line 607). -/
abbrev TimeVertexL2 (G : WeightedDigraph V) (T : ℝ) :=
  MeasureTheory.Lp (VertexL2 G) 2 (volume.restrict (Set.Ioo 0 T))

/-- Bochner–Sobolev space `W_0 = L²(0, T; W_0)` on `(0, T)` (line 639). -/
abbrev TimeGraphW0 (G : WeightedDigraph V) [Fact G.IsLocallyFinite] (T : ℝ) :=
  MeasureTheory.Lp (GraphW0 G) 2 (volume.restrict (Set.Ioo 0 T))

/-- Parabolic energy space `M_0 = {φ ∈ W_0 | ∂_t φ ∈ W_0*}` realized via `GelfandEvolution`
with respect to the Gelfand triple `W_0 ↪ ℓ²(V, μ) ↪ W_0*` (line 639). -/
abbrev TimeGraphM0 (G : WeightedDigraph V) [Fact G.IsLocallyFinite] (T : ℝ) :=
  GelfandEvolution (w0ToVertexL2 G) T

section M0NormAndEmbeddings

variable {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Explicit sum norm `‖u‖_{M_0} = ‖u.value‖ + ‖u.timeDeriv‖` on `TimeGraphM0 G T` (line 642). -/
def timeGraphM0SumNorm {T : ℝ} (u : TimeGraphM0 G T) : ℝ :=
  ‖u.value‖ + ‖u.timeDeriv‖

/-- Definitional unfolding of `timeGraphM0SumNorm`. -/
theorem timeGraphM0SumNorm_def {T : ℝ} (u : TimeGraphM0 G T) :
    timeGraphM0SumNorm u = ‖u.value‖ + ‖u.timeDeriv‖ := by
  unfold timeGraphM0SumNorm; rfl

/-- The Hilbert graph norm on `TimeGraphM0 G T` is bounded above by `timeGraphM0SumNorm`. -/
theorem norm_le_timeGraphM0SumNorm {T : ℝ} (u : TimeGraphM0 G T) :
    ‖u‖ ≤ timeGraphM0SumNorm u := by
  have hsq := u.norm_sq_eq
  have hv := norm_nonneg u.value
  have hd := norm_nonneg u.timeDeriv
  have hu := norm_nonneg u
  rw [timeGraphM0SumNorm_def]
  nlinarith

/-- The sum norm `timeGraphM0SumNorm u` is at most `2 * ‖u‖` (line 642). -/
theorem timeGraphM0SumNorm_le_two_mul_norm {T : ℝ} (u : TimeGraphM0 G T) :
    timeGraphM0SumNorm u ≤ 2 * ‖u‖ := by
  rw [timeGraphM0SumNorm_def]
  linarith [u.norm_value_le, u.norm_timeDeriv_le]

variable (G)

/-- Continuous linear embedding `W_0 →L[ℝ] V` induced pointwise in time by `w0ToVertexL2 G`. -/
def w0ToTimeVertexL2 (T : ℝ) : TimeGraphW0 G T →L[ℝ] TimeVertexL2 G T :=
  (w0ToVertexL2 G).compLpL 2 (volume.restrict (Set.Ioo 0 T))

/-- Definitional unfolding of `w0ToTimeVertexL2`. -/
theorem w0ToTimeVertexL2_def (T : ℝ) :
    w0ToTimeVertexL2 G T = (w0ToVertexL2 G).compLpL 2 (volume.restrict (Set.Ioo 0 T)) := by
  unfold w0ToTimeVertexL2; rfl

/-- Pointwise almost-everywhere evaluation of `w0ToTimeVertexL2 G T u`. -/
theorem coeFn_w0ToTimeVertexL2 (T : ℝ) (u : TimeGraphW0 G T) :
    w0ToTimeVertexL2 G T u =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ w0ToVertexL2 G (u t) := by
  rw [w0ToTimeVertexL2_def]
  exact ContinuousLinearMap.coeFn_compLpL (w0ToVertexL2 G) u

/-- Contraction bound `‖w0ToTimeVertexL2 G T u‖ ≤ ‖u‖`. -/
theorem norm_w0ToTimeVertexL2_le (T : ℝ) (u : TimeGraphW0 G T) :
    ‖w0ToTimeVertexL2 G T u‖ ≤ ‖u‖ := by
  rw [w0ToTimeVertexL2_def]
  have heq : ((w0ToVertexL2 G).compLpL 2 (volume.restrict (Set.Ioo 0 T))) u =
      (w0ToVertexL2 G).compLp u := rfl
  rw [heq]
  calc ‖(w0ToVertexL2 G).compLp u‖ ≤ ‖w0ToVertexL2 G‖ * ‖u‖ :=
        (w0ToVertexL2 G).norm_compLp_le u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (opNorm_w0ToVertexL2_le_one G) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

/-- Injectivity of `w0ToTimeVertexL2 G T`. -/
theorem w0ToTimeVertexL2_injective (T : ℝ) :
    Function.Injective (w0ToTimeVertexL2 G T) := by
  intro u₁ u₂ h
  apply Lp.ext
  filter_upwards [coeFn_w0ToTimeVertexL2 G T u₁, coeFn_w0ToTimeVertexL2 G T u₂,
    Lp.ext_iff.mp h] with t ht₁ ht₂ heq
  exact w0ToVertexL2_injective G (ht₁.symm.trans (heq.trans ht₂))

/-- Continuous time-trace embedding `M_0 →L[ℝ] C([0, T], ℓ²(V, μ))` for `0 < T` (line 643). -/
def m0ToContinuousVertexL2 {T : ℝ} (hT : 0 < T) :
    TimeGraphM0 G T →L[ℝ] C(Set.Icc 0 T, VertexL2 G) :=
  GelfandEvolution.toContinuousMap hT

/-- Definitional unfolding of `m0ToContinuousVertexL2`. -/
theorem m0ToContinuousVertexL2_def {T : ℝ} (hT : 0 < T) :
    m0ToContinuousVertexL2 G hT = GelfandEvolution.toContinuousMap hT := by
  unfold m0ToContinuousVertexL2; rfl

/-- Almost-everywhere agreement of `t ↦ w0ToVertexL2 G (u.value t)` with its continuous
representative `m0ToContinuousVertexL2 G hT u` on `(0, T)`. -/
theorem m0_value_ae_eq_toContinuousMap {T : ℝ} (hT : 0 < T) (u : TimeGraphM0 G T) :
    (fun t ↦ w0ToVertexL2 G (u.value t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ m0ToContinuousVertexL2 G hT u (Set.projIcc 0 T hT.le t) := by
  rw [m0ToContinuousVertexL2_def]
  exact GelfandEvolution.value_ae_eq_toContinuousMap hT u

/-- Characterization of `m0ToContinuousVertexL2 G hT u = w` via almost-everywhere equality on
`(0, T)`. -/
theorem m0ToContinuousVertexL2_eq_iff {T : ℝ} (hT : 0 < T) (u : TimeGraphM0 G T)
    (w : C(Set.Icc 0 T, VertexL2 G)) :
    m0ToContinuousVertexL2 G hT u = w ↔
      (fun t ↦ w0ToVertexL2 G (u.value t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ w (Set.projIcc 0 T hT.le t) := by
  rw [m0ToContinuousVertexL2_def]
  exact GelfandEvolution.toContinuousMap_eq_iff hT u w

/-- Injectivity of `m0ToContinuousVertexL2 G hT` for `0 < T`. -/
theorem m0ToContinuousVertexL2_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (m0ToContinuousVertexL2 G hT) := by
  rw [m0ToContinuousVertexL2_def]
  exact GelfandEvolution.toContinuousMap_injective hT (w0ToVertexL2_injective G)

/-- Canonical continuous linear embedding `M_0 →L[ℝ] V` (line 643). -/
def m0ToTimeVertexL2 (T : ℝ) : TimeGraphM0 G T →L[ℝ] TimeVertexL2 G T :=
  GelfandEvolution.pivotLpL (w0ToVertexL2 G) T

/-- Definitional unfolding of `m0ToTimeVertexL2`. -/
theorem m0ToTimeVertexL2_def (T : ℝ) :
    m0ToTimeVertexL2 G T =
      (w0ToTimeVertexL2 G T).comp (GelfandEvolution.valueL (w0ToVertexL2 G) T) := by
  unfold m0ToTimeVertexL2 GelfandEvolution.pivotLpL w0ToTimeVertexL2
  rfl

/-- Evaluation of `m0ToTimeVertexL2 G T u`. -/
@[simp] theorem m0ToTimeVertexL2_apply (T : ℝ) (u : TimeGraphM0 G T) :
    m0ToTimeVertexL2 G T u = w0ToTimeVertexL2 G T u.value := by
  rw [m0ToTimeVertexL2_def]; rfl

/-- Contraction bound `‖m0ToTimeVertexL2 G T u‖ ≤ ‖u‖`. -/
theorem norm_m0ToTimeVertexL2_le (T : ℝ) (u : TimeGraphM0 G T) :
    ‖m0ToTimeVertexL2 G T u‖ ≤ ‖u‖ := by
  rw [m0ToTimeVertexL2_apply]
  exact (norm_w0ToTimeVertexL2_le G T u.value).trans u.norm_value_le

/-- Aubin–Lions–Simon compactness of `m0ToTimeVertexL2 G T : M_0 →L[ℝ] V` whenever
`w0ToVertexL2 G` is compact (line 643). -/
theorem isCompactOperator_m0ToTimeVertexL2_of_isCompactOperator
    (hcomp : IsCompactOperator (w0ToVertexL2 G)) (T : ℝ) :
    IsCompactOperator (m0ToTimeVertexL2 G T) := by
  unfold m0ToTimeVertexL2
  exact GelfandEvolution.isCompactOperator_pivotLpL hcomp T

/-- Aubin–Lions–Simon compactness of `m0ToTimeVertexL2 G T : M_0 →L[ℝ] V` under the Sobolev tail
compactness condition `IsCompactSobolevTail G 2` (line 643). -/
theorem isCompactOperator_m0ToTimeVertexL2 (htail : IsCompactSobolevTail G 2) (T : ℝ) :
    IsCompactOperator (m0ToTimeVertexL2 G T) :=
  isCompactOperator_m0ToTimeVertexL2_of_isCompactOperator G
    (isCompactOperator_w0ToVertexL2 htail) T

/-- Integration by parts for `u, v : TimeGraphM0 G T` on `[s, t] ⊆ [0, T]`. -/
theorem m0_integral_timeDeriv_value_eq_sub {T : ℝ} (hT : 0 < T) (u v : TimeGraphM0 G T)
    (s t : Set.Icc 0 T) :
    ∫ r in (s : ℝ)..(t : ℝ), u.timeDeriv r (v.value r) =
      ⟪m0ToContinuousVertexL2 G hT u t, m0ToContinuousVertexL2 G hT v t⟫_ℝ -
        ⟪m0ToContinuousVertexL2 G hT u s, m0ToContinuousVertexL2 G hT v s⟫_ℝ -
          ∫ r in (s : ℝ)..(t : ℝ), v.timeDeriv r (u.value r) := by
  rw [m0ToContinuousVertexL2_def]
  exact GelfandEvolution.integral_timeDeriv_value_eq_sub hT u v s t

/-- Energy identity `∫ r in 0..T, u.timeDeriv r (u.value r) = (1/2) * (‖u(T)‖² - ‖u(0)‖²)`
in the `ℓ²(V, μ)` pivot norm for `u : TimeGraphM0 G T`. -/
theorem m0_integral_timeDeriv_self_eq {T : ℝ} (hT : 0 < T) (u : TimeGraphM0 G T) :
    ∫ r in (0 : ℝ)..T, u.timeDeriv r (u.value r) =
      (1 / 2 : ℝ) *
        (‖m0ToContinuousVertexL2 G hT u ⟨T, hT.le, le_rfl⟩‖ ^ 2 -
          ‖m0ToContinuousVertexL2 G hT u ⟨0, le_rfl, hT.le⟩‖ ^ 2) := by
  have h := m0_integral_timeDeriv_value_eq_sub G hT u u ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩
  simp only [real_inner_self_eq_norm_sq] at h
  linarith

end M0NormAndEmbeddings

end EvolutionSpaces

end Papers.arxiv_2106_05136
