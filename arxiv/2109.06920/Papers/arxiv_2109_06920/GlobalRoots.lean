module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2109_06920.PowerCovering
public import Papers.arxiv_2109_06920.SliceDecomposition

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Papers.arxiv_2109_06920.CoveringHelpers
import Papers.arxiv_2109_06920.SigmaJacobian
import Papers.arxiv_2109_06920.SingularLoci

/-!
# Global $\star$-Roots, Split-Domain Lifts, $\mathcal{J}$, and Peirce Decomposition

Section 5 (`\label{starrootsec}`, Assumption 5.1 through Definition 5.6 + Peirce decomposition,
lines 996--1130) of A. Altavilla and S. Mongodi, *Slice regular functions as covering maps and
global $\star$-roots* (`arXiv:2109.06920`):

* Proposition 5.2 (`\label{prplifts}`): continuous lifts `sigmaLiftSet` and `sLiftSet`, basepoint
  uniqueness (`existsUnique_sigmaLift_at`), fiber bijection (`sigmaLiftSetEquivFiber`), exact count
  `k ^ 2` (`natCard_sigmaLiftSet`, `natCard_sLiftSet`, `exists_fin_sigmaLifts`,
  `exists_fin_sigmaLifts_of_mem_omegaPaper`), $\star$-power equivalence
  (`sigmaMap_comp_iff_sliceStarPow`), and holomorphicity (`isHolomorphicStem_of_sigmaMap_comp`).
* Remark 5.1 (`\label{remarkslice}`) and Theorem 5.3 (`\label{casosenzareali}`): conjugation
  reflection (`stemConjReflect`, `curveConjReflect`, `sigmaMap_stemConjReflect`) and $k^2$
  continuous/slice-regular $k$-th $\star$-roots when $\mathcal{U} \cap \mathbb{R} = \emptyset$
  (`exists_k_sq_slice_roots_of_disjoint_real`, `exists_k_sq_sliceRegular_roots_of_disjoint_real`).
* Theorem 5.4 (`\label{teo_kroots}`), Corollary 5.5, and post-Corollary 5.5 analysis of
  $\xi^a F_m$: `realEmbed`, exact $k$-element quaternionic $k$-th root fibers
  (`natCard_quat_pow_fiber_of_im_ne_zero`), $k$ continuous/slice-regular $\star$-roots
  (`exists_k_slice_roots_of_inter_real`, `exists_k_sliceRegular_roots_of_inter_real`), uniqueness
  of stem roots (`existsUnique_k_stem_roots_of_inter_real`), root-of-unity reflections/overlaps
  (`stemConjReflect_rootOfUnity_smul`, `rootOfUnity_smul_lifts_eq_iff`), and odd-$k$ exhaustion
  (`exists_all_sigmaLifts_of_odd_inter_real`).
* Definition 5.6 (`\label{defcJ}`): $\mathcal{J}$ (`sliceJ`, `stemJ`), orthogonal
  $\star$-idempotents $\ell_\pm$ (`ellPlus`, `ellMinus`, `stemEllPlus`, `stemEllMinus`), and
  Peirce decomposition (`peirce_decomp_stem`, `peirce_decomp_slice`, `induceSlice_peirce_combine`).

## Source correspondence

`main_revised__2_.tex` (Section 5, `\label{starrootsec}`).
All proofs use standard Lean axioms.

## Formalization notes

Proposition 5.2, Theorem 5.3, and Theorem 5.4 use the repaired covering codomain
$\widetilde{\Omega}$ and source $\widetilde{\Omega}_k$ (`omegaTilde`, `omegaTildeK`) rather than
the literal $\Omega = \{z_0 \ne 0\}$ of `main_revised__2_.tex`.
-/

public section

open Filter Function Set Topology
open scoped Quaternion

namespace Papers.arxiv_2109_06920

/-! ### 1. Lifts on simply connected domains (Proposition 5.2) -/

section Proposition51

private noncomputable def toOmegaTildeMap {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) : C(↥U₀, ↥omegaTilde) :=
  ⟨fun z ↦ ⟨phiLinearEquiv (F z.1), hF_mem z.1 z.2⟩,
    (hF_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _⟩

/-- Set of continuous lifts `G : C(↥U₀, ↥(omegaTildeK k))` of `F` along `sigmaMap k`. -/
def sigmaLiftSet (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) : Set C(↥U₀, ↥(omegaTildeK k)) :=
  {G | ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1)}

/-- Definitional unfolding of `sigmaLiftSet`. -/
theorem sigmaLiftSet_def (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    sigmaLiftSet k U₀ F = {G : C(↥U₀, ↥(omegaTildeK k)) |
      ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1)} := by rfl

@[simp, grind =]
theorem mem_sigmaLiftSet_iff {k : ℕ} {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    {G : C(↥U₀, ↥(omegaTildeK k))} :
    G ∈ sigmaLiftSet k U₀ F ↔ ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1) := by rfl

/-- Set of continuous lifts `G' : C(↥U₀, ↥(wTildeK k))` along `sMap k`. -/
def sLiftSet (k : ℕ) (U₀ : Set ℂ) (F' : ℂ → (Fin 2 → ℂ) × ↥complexUnitSphere) :
    Set C(↥U₀, ↥(wTildeK k)) :=
  {G' | ∀ z : ↥U₀, sMap k (G' z).1 = F' z.1}

/-- Definitional unfolding of `sLiftSet`. -/
theorem sLiftSet_def (k : ℕ) (U₀ : Set ℂ) (F' : ℂ → (Fin 2 → ℂ) × ↥complexUnitSphere) :
    sLiftSet k U₀ F' = {G' : C(↥U₀, ↥(wTildeK k)) | ∀ z : ↥U₀, sMap k (G' z).1 = F' z.1} := by rfl

@[simp, grind =]
theorem mem_sLiftSet_iff {k : ℕ} {U₀ : Set ℂ}
    {F' : ℂ → (Fin 2 → ℂ) × ↥complexUnitSphere} {G' : C(↥U₀, ↥(wTildeK k))} :
    G' ∈ sLiftSet k U₀ F' ↔ ∀ z : ↥U₀, sMap k (G' z).1 = F' z.1 := by rfl

/-- Extension of `G : ↥U₀ → ↥(omegaTildeK k)` to `ℂ → ℍ[ℂ]`, equal to `ϕ⁻¹(G z)` on `U₀`
and `0` outside. -/
noncomputable def extendLift {k : ℕ} (U₀ : Set ℂ) (G : ↥U₀ → ↥(omegaTildeK k)) : ℂ → ℍ[ℂ] :=
  Function.extend (Subtype.val : ↥U₀ → ℂ) (fun z : ↥U₀ ↦ phiLinearEquiv.symm (G z).1) 0

/-- Definitional unfolding of `extendLift`. -/
theorem extendLift_def {k : ℕ} (U₀ : Set ℂ) (G : ↥U₀ → ↥(omegaTildeK k)) :
    extendLift U₀ G =
      Function.extend (Subtype.val : ↥U₀ → ℂ) (fun z : ↥U₀ ↦ phiLinearEquiv.symm (G z).1) 0 := by
  rfl

@[simp, grind =]
theorem extendLift_apply_mem {k : ℕ} {U₀ : Set ℂ} (G : ↥U₀ → ↥(omegaTildeK k)) {z : ℂ}
    (hz : z ∈ U₀) : extendLift U₀ G z = phiLinearEquiv.symm (G ⟨z, hz⟩).1 :=
  Subtype.val_injective.extend_apply (fun w : ↥U₀ ↦ phiLinearEquiv.symm (G w).1) 0 ⟨z, hz⟩

@[simp, grind =]
theorem extendLift_apply_notMem {k : ℕ} {U₀ : Set ℂ} (G : ↥U₀ → ↥(omegaTildeK k)) {z : ℂ}
    (hz : z ∉ U₀) : extendLift U₀ G z = 0 :=
  Function.extend_apply' _ _ _ fun ⟨w, hw⟩ ↦ hz (hw ▸ w.2)

theorem phiLinearEquiv_extendLift_mem {k : ℕ} {U₀ : Set ℂ} (G : ↥U₀ → ↥(omegaTildeK k)) {z : ℂ}
    (hz : z ∈ U₀) : phiLinearEquiv (extendLift U₀ G z) = (G ⟨z, hz⟩).1 := by
  rw [extendLift_apply_mem G hz, phiLinearEquiv.apply_symm_apply]

theorem continuousOn_phiLinearEquiv_extendLift {k : ℕ} {U₀ : Set ℂ}
    (G : C(↥U₀, ↥(omegaTildeK k))) :
    ContinuousOn (fun z ↦ phiLinearEquiv (extendLift U₀ G z)) U₀ :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtype_val.comp G.continuous).congr fun z ↦
      (phiLinearEquiv_extendLift_mem G z.2).symm

private lemma mem_sigmaLiftSet_iff_comp_eq {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) {G : C(↥U₀, ↥(omegaTildeK k))} :
    G ∈ sigmaLiftSet k U₀ F ↔
      sigmaMapOmegaTildeK k hk ∘ G = toOmegaTildeMap hF_cont hF_mem :=
  ⟨fun hG ↦ funext fun z ↦ Subtype.ext <| by
      rw [Function.comp_apply, val_sigmaMapOmegaTildeK]; exact hG z,
    fun hcomp z ↦ by
      have hz := congrArg Subtype.val (congrFun hcomp z)
      rwa [Function.comp_apply, val_sigmaMapOmegaTildeK] at hz⟩

private lemma eq_of_mem_sigmaLiftSet_eq_at {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hconn : IsPreconnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {G₁ G₂ : C(↥U₀, ↥(omegaTildeK k))} (h₁ : G₁ ∈ sigmaLiftSet k U₀ F)
    (h₂ : G₂ ∈ sigmaLiftSet k U₀ F) {z₀ : ↥U₀} (hat : G₁ z₀ = G₂ z₀) : G₁ = G₂ := by
  have _ : PreconnectedSpace ↥U₀ := isPreconnected_iff_preconnectedSpace.mp hconn
  exact DFunLike.ext' <| (isCoveringMap_sigmaMapOmegaTildeK hk).eq_of_comp_eq
    G₁.continuous G₂.continuous (((mem_sigmaLiftSet_iff_comp_eq hk hF_cont hF_mem).mp h₁).trans
      ((mem_sigmaLiftSet_iff_comp_eq hk hF_cont hF_mem).mp h₂).symm) z₀ hat

/-- Existence and uniqueness of a continuous lift `G ∈ sigmaLiftSet k U₀ F` taking a prescribed
value `w₀` at a basepoint `z₀ ∈ U₀`. -/
theorem existsUnique_sigmaLift_at {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U₀) {w₀ : Fin 4 → ℂ} (hw₀ : w₀ ∈ omegaTildeK k)
    (hsig : sigmaMap k w₀ = phiLinearEquiv (F z₀)) :
    ∃! G : sigmaLiftSet k U₀ F, (G.1 ⟨z₀, hz₀⟩).1 = w₀ := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  obtain ⟨G₀, ⟨hG₀_at, hG₀_comp⟩, hG₀_uniq⟩ :=
    (isCoveringMap_sigmaMapOmegaTildeK hk).existsUnique_continuousMap_lifts
      (toOmegaTildeMap hF_cont hF_mem) ⟨z₀, hz₀⟩ ⟨w₀, hw₀⟩
      (Subtype.ext <| by rw [val_sigmaMapOmegaTildeK]; exact hsig)
  exact ⟨⟨G₀, (mem_sigmaLiftSet_iff_comp_eq hk hF_cont hF_mem).mpr hG₀_comp⟩,
    congrArg Subtype.val hG₀_at, fun ⟨G, hG⟩ hG_at ↦ Subtype.ext <|
      hG₀_uniq G ⟨Subtype.ext hG_at, (mem_sigmaLiftSet_iff_comp_eq hk hF_cont hF_mem).mp hG⟩⟩

/-- Bijection between `sigmaLiftSet k U₀ F` and the $\sigma_k$-fiber over `ϕ(F z₀)`. -/
noncomputable def sigmaLiftSetEquivFiber {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) {z₀ : ℂ} (hz₀ : z₀ ∈ U₀) :
    sigmaLiftSet k U₀ F ≃
      (sigmaMapOmegaTildeK k hk ⁻¹' {⟨phiLinearEquiv (F z₀), hF_mem z₀ hz₀⟩}) :=
  Equiv.ofBijective
    (fun G ↦ ⟨G.1 ⟨z₀, hz₀⟩, Subtype.ext <| by rw [val_sigmaMapOmegaTildeK]; exact G.2 ⟨z₀, hz₀⟩⟩)
    ⟨fun G₁ G₂ h ↦ Subtype.ext <| eq_of_mem_sigmaLiftSet_eq_at hk
        hsc.isPathConnected.isConnected.isPreconnected hF_cont hF_mem G₁.2 G₂.2
        (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨G, hG, -⟩ := existsUnique_sigmaLift_at hk hopen hsc hF_cont hF_mem hz₀ y.1.2
          (by simpa only [val_sigmaMapOmegaTildeK] using congrArg Subtype.val y.2)
        exact ⟨G, Subtype.ext (Subtype.ext hG)⟩⟩

@[simp, grind =]
theorem sigmaLiftSetEquivFiber_apply {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) {z₀ : ℂ} (hz₀ : z₀ ∈ U₀)
    (G : sigmaLiftSet k U₀ F) :
    ((sigmaLiftSetEquivFiber hk hopen hsc hF_cont hF_mem hz₀ G).1 : ↥(omegaTildeK k)) =
      G.1 ⟨z₀, hz₀⟩ := by rfl

/-- `sigmaLiftSet k U₀ F` has exact cardinality `k ^ 2`. -/
theorem natCard_sigmaLiftSet {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Nat.card (sigmaLiftSet k U₀ F) = k ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  rw [Nat.card_congr (sigmaLiftSetEquivFiber hk hopen hsc hF_cont hF_mem hz₀)]
  exact natCard_fiber_sigmaMapOmegaTildeK hk ⟨phiLinearEquiv (F z₀), hF_mem z₀ hz₀⟩

/-- `sLiftSet k U₀ F'` has exact cardinality `k ^ 2`. -/
theorem natCard_sLiftSet {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F' : ℂ → (Fin 2 → ℂ) × ↥complexUnitSphere}
    (hF'_cont : ContinuousOn F' U₀) (hF'_mem : ∀ z ∈ U₀, F' z ∈ wTilde) :
    Nat.card (sLiftSet k U₀ F') = k ^ 2 := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  let fW : C(↥U₀, ↥wTilde) := ⟨fun z ↦ ⟨F' z.1, hF'_mem z.1 z.2⟩,
    (hF'_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _⟩
  have hiff :
      ∀ G' : C(↥U₀, ↥(wTildeK k)), G' ∈ sLiftSet k U₀ F' ↔ sMapWTildeK k hk ∘ G' = fW :=
    fun G' ↦ ⟨fun h ↦ funext fun z ↦ Subtype.ext <| by
        rw [Function.comp_apply, val_sMapWTildeK]; exact h z,
      fun h z ↦ by
        have hz := congrArg Subtype.val (congrFun h z)
        rwa [Function.comp_apply, val_sMapWTildeK] at hz⟩
  let e : sLiftSet k U₀ F' ≃ (sMapWTildeK k hk ⁻¹' {fW ⟨z₀, hz₀⟩}) :=
    Equiv.ofBijective
      (fun G' ↦ ⟨G'.1 ⟨z₀, hz₀⟩,
        Subtype.ext <| by rw [val_sMapWTildeK]; exact G'.2 ⟨z₀, hz₀⟩⟩)
      ⟨fun G₁ G₂ h ↦ Subtype.ext <| DFunLike.ext' <|
        (isCoveringMap_sMapWTildeK hk).eq_of_comp_eq G₁.1.continuous G₂.1.continuous
          (((hiff G₁.1).mp G₁.2).trans ((hiff G₂.1).mp G₂.2).symm) ⟨z₀, hz₀⟩
          (congrArg Subtype.val h),
      fun y ↦ by
        obtain ⟨G', ⟨h0, hc⟩, -⟩ := (isCoveringMap_sMapWTildeK hk).existsUnique_continuousMap_lifts
          fW ⟨z₀, hz₀⟩ y.1 y.2
        exact ⟨⟨G', (hiff G').mpr hc⟩, Subtype.ext h0⟩⟩
  rw [Nat.card_congr e]; exact natCard_fiber_sMapWTildeK hk (fW ⟨z₀, hz₀⟩)

/-- `sigmaLiftSet k U₀ F` is finite. -/
theorem finite_sigmaLiftSet {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Finite (sigmaLiftSet k U₀ F) :=
  (Nat.card_pos_iff.mp
    (by rw [natCard_sigmaLiftSet hk hopen hsc hF_cont hF_mem]; exact pow_pos hk 2)).2

/-- **Proposition 5.2 (`\label{prplifts}`)**: on a simply connected open domain `U₀ ⊆ ℂ`, a
continuous map `F : ℂ → ℍ[ℂ]` taking `U₀` into `omegaTilde` admits `k ^ 2` pairwise distinct
continuous lifts `G : Fin (k ^ 2) → ℂ → ℍ[ℂ]` through `sigmaMap k`. -/
theorem exists_fin_sigmaLifts {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ G : Fin (k ^ 2) → ℂ → ℍ[ℂ],
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (G m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (G m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G m z)) = phiLinearEquiv (F z)) ∧
      (∀ m n, m ≠ n → ∀ z ∈ U₀, G m z ≠ G n z) := by
  classical
  have _ : Finite (sigmaLiftSet k U₀ F) := finite_sigmaLiftSet hk hopen hsc hF_cont hF_mem
  have _ : Fintype (sigmaLiftSet k U₀ F) := Fintype.ofFinite _
  let e : Fin (k ^ 2) ≃ sigmaLiftSet k U₀ F := (Fintype.equivFinOfCardEq <| by
    rw [← Nat.card_eq_fintype_card, natCard_sigmaLiftSet hk hopen hsc hF_cont hF_mem]).symm
  refine ⟨fun m ↦ extendLift U₀ (e m).1, fun m ↦ continuousOn_phiLinearEquiv_extendLift (e m).1,
    fun m z hz ↦ by rw [phiLinearEquiv_extendLift_mem (e m).1 hz]; exact ((e m).1 ⟨z, hz⟩).2,
    fun m z hz ↦ by rw [phiLinearEquiv_extendLift_mem (e m).1 hz]; exact (e m).2 ⟨z, hz⟩,
    fun m n hmn z hz heq ↦ hmn <| e.injective <| Subtype.ext <|
      eq_of_mem_sigmaLiftSet_eq_at hk hsc.isPathConnected.isConnected.isPreconnected
        hF_cont hF_mem (e m).2 (e n).2 (Subtype.ext <| by
          rw [← phiLinearEquiv_extendLift_mem (e m).1 hz,
            ← phiLinearEquiv_extendLift_mem (e n).1 hz]; exact congrArg phiLinearEquiv heq)⟩

/-- Corollary of Proposition 5.2 when `F` maps `U₀` into the paper's smaller locus `omegaPaper`. -/
theorem exists_fin_sigmaLifts_of_mem_omegaPaper {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀) {F : ℂ → ℍ[ℂ]}
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaPaper) :
    ∃ G : Fin (k ^ 2) → ℂ → ℍ[ℂ],
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (G m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (G m z) ∈ omegaPaperPreimageK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G m z)) = phiLinearEquiv (F z)) ∧
      (∀ m n, m ≠ n → ∀ z ∈ U₀, G m z ≠ G n z) := by
  obtain ⟨G, hc, _, hs, hne⟩ := exists_fin_sigmaLifts hk hopen hsc hF_cont
    fun z hz ↦ omegaPaper_subset_omegaTilde (hF_mem z hz)
  exact ⟨G, hc, fun m z hz ↦ by rw [mem_omegaPaperPreimageK_iff, hs m z hz]; exact hF_mem z hz,
    hs, hne⟩

/-- Stem-to-slice equivalence for $k$-th $\star$-roots (`main.tex` lines 1023--1024): for stem
functions `F, G` on a conjugate-symmetric set `U₀`, `σ_k(ϕ(G z)) = ϕ(F z)` on `U₀` iff
`(ℐ(G))^{\star k} = ℐ(F)` on `axialDomain U₀`. -/
theorem sigmaMap_comp_iff_sliceStarPow {k : ℕ} {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G) :
    (∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G z)) = phiLinearEquiv (F z)) ↔
      (∀ q ∈ axialDomain U₀, sliceStarPow (induceSlice G) k q = induceSlice F q) := by
  have hstem : IsStemFunction U₀ (stemPow G k) := isStemFunction_stemPow hG k
  refine ⟨fun h q hq ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [← induceSlice_pow_eq_sliceStarPow hsym hG k hq]
    obtain ⟨z, hz, I, hI, rfl⟩ := hq
    have hpow : stemPow G k z = F z := phiLinearEquiv.injective <| by
      rw [phiLinearEquiv_stemPow_eq_sigmaMap, h z hz]
    rw [induceSlice_sliceEvalC hstem hz hI, induceSlice_sliceEvalC hF hz hI, hpow]
  · rw [← phiLinearEquiv_stemPow_eq_sigmaMap]
    exact congrArg phiLinearEquiv <| eqOn_of_induceSlice_eqOn hstem hF (fun q hq ↦ by
      rw [induceSlice_pow_eq_sliceStarPow hsym hG k hq]; exact h q hq) hz

/-- Any continuous lift `G` of a holomorphic stem `F` into `omegaTildeK k` is holomorphic
(`IsHolomorphicStem U₀ G`), via the inverse function theorem for `sigmaMap k`. -/
theorem isHolomorphicStem_of_sigmaMap_comp {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    {F G : ℂ → ℍ[ℂ]} (hG_cont : ContinuousOn (fun z ↦ phiLinearEquiv (G z)) U₀)
    (hG_mem : ∀ z ∈ U₀, phiLinearEquiv (G z) ∈ omegaTildeK k)
    (hF_hol : IsHolomorphicStem U₀ F)
    (hsig : ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G z)) = phiLinearEquiv (F z)) :
    IsHolomorphicStem U₀ G := fun z₀ hz₀ ↦ by
  set w₀ : Fin 4 → ℂ := phiLinearEquiv (G z₀)
  have hw₀ : w₀ ∈ omegaTildeK k := hG_mem z₀ hz₀
  obtain ⟨L, hL⟩ : (fderiv ℂ (sigmaMap k) w₀).IsInvertible := by
    rw [isInvertible_fderiv_sigmaMap_iff hk, mem_omegaTildeK_iff] at *
    exact ⟨pow_ne_zero (k - 1) hw₀.2.1, hw₀.2.2⟩
  have hstrict : HasStrictFDerivAt (sigmaMap k) (L : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) w₀ := by
    have hs := ((contDiff_sigmaMap k).contDiffAt (x := w₀)).hasStrictFDerivAt_fderiv (by simp)
    rwa [← hL] at hs
  have hdiff : DifferentiableAt ℂ
      (fun z ↦ hstrict.localInverse (sigmaMap k) L w₀ (phiLinearEquiv (F z))) z₀ :=
    ((hsig z₀ hz₀) ▸ hstrict.to_localInverse.differentiableAt).comp z₀
      (hF_hol.differentiableAt (hopen.mem_nhds hz₀))
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hG_cont.continuousAt (hopen.mem_nhds hz₀)).eventually
    hstrict.eventually_left_inverse, hopen.mem_nhds hz₀] with z hz_inv hz_U
  rw [← hsig z hz_U, hz_inv]

end Proposition51

/-! ### 2. Conjugation reflection (Remark 5.1) and split domains (Theorem 5.3) -/

section Remark52AndTheorem53

/-- Conjugation-reflection operator `stemConjReflect G z = complexConj (G (star z))`. -/
noncomputable def stemConjReflect (G : ℂ → ℍ[ℂ]) (z : ℂ) : ℍ[ℂ] :=
  Quaternion.complexConj (G (star z))

/-- Definitional unfolding of `stemConjReflect`. -/
theorem stemConjReflect_def (G : ℂ → ℍ[ℂ]) :
    stemConjReflect G = fun z ↦ Quaternion.complexConj (G (star z)) := by rfl

@[simp, grind =]
theorem stemConjReflect_apply (G : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemConjReflect G z = Quaternion.complexConj (G (star z)) := by rfl

/-- Conjugation-reflection operator `curveConjReflect G z = star (G (star z))`. -/
def curveConjReflect (G : ℂ → Fin 4 → ℂ) (z : ℂ) : Fin 4 → ℂ := star (G (star z))

/-- Definitional unfolding of `curveConjReflect`. -/
theorem curveConjReflect_def (G : ℂ → Fin 4 → ℂ) :
    curveConjReflect G = fun z ↦ star (G (star z)) := by rfl

@[simp, grind =]
theorem curveConjReflect_apply (G : ℂ → Fin 4 → ℂ) (z : ℂ) :
    curveConjReflect G z = star (G (star z)) := by rfl

theorem phiLinearEquiv_stemConjReflect (G : ℂ → ℍ[ℂ]) (z : ℂ) :
    phiLinearEquiv (stemConjReflect G z) = curveConjReflect (fun w ↦ phiLinearEquiv (G w)) z := by
  rw [stemConjReflect_apply, curveConjReflect_apply, phiLinearEquiv_complexConj]

@[simp]
theorem stemConjReflect_stemConjReflect (G : ℂ → ℍ[ℂ]) :
    stemConjReflect (stemConjReflect G) = G := by
  funext z; simp only [stemConjReflect_apply, star_star, Quaternion.complexConj_complexConj]

@[simp]
theorem curveConjReflect_curveConjReflect (G : ℂ → Fin 4 → ℂ) :
    curveConjReflect (curveConjReflect G) = G := by
  funext z; simp only [curveConjReflect_apply, star_star]

/-- On any domain `U₀`, `G` is a stem function iff `stemConjReflect G` agrees with `G` on `U₀`. -/
theorem isStemFunction_iff_eqOn_stemConjReflect {U₀ : Set ℂ} {G : ℂ → ℍ[ℂ]} :
    IsStemFunction U₀ G ↔ Set.EqOn (stemConjReflect G) G U₀ :=
  ⟨fun hG z hz ↦ by rw [stemConjReflect_apply, hG hz, Quaternion.complexConj_complexConj],
    fun hEq z hz ↦ by
      have h := hEq hz; rw [stemConjReflect_apply] at h
      exact (Quaternion.complexConj_complexConj _).symm.trans (congrArg Quaternion.complexConj h)⟩

/-- **Remark 5.1 (`\label{remarkslice}`)**: if `U₀` is conjugate-symmetric, `F` is a stem
function on `U₀`, and `σ_k(ϕ(G z)) = ϕ(F z)` on `U₀`, then `stemConjReflect G` is another
solution on `U₀`. -/
theorem sigmaMap_stemConjReflect {k : ℕ} {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G z)) = phiLinearEquiv (F z)) :
    ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (stemConjReflect G z)) = phiLinearEquiv (F z) :=
  fun z hz ↦ by
    rw [phiLinearEquiv_stemConjReflect, curveConjReflect_apply, sigmaMap_star,
      hG (star z) (hsym hz), hF hz, phiLinearEquiv_complexConj, star_star]

private lemma star_mem_omegaTildeK_iff_loc {k : ℕ} {w : Fin 4 → ℂ} :
    star w ∈ omegaTildeK k ↔ w ∈ omegaTildeK k := by
  have hp1 : p1Poly k (star w 0) (vecSq (star w)) = star (p1Poly k (w 0) (vecSq w)) := by
    rw [vecSq_star]; exact (map_p1Poly (starRingEnd ℂ) k (w 0) (vecSq w)).symm
  rw [mem_omegaTildeK_iff, mem_omegaTildeK_iff, hp1, vecSq_star, quadNormSq_star,
    star_ne_zero, star_ne_zero, star_ne_zero]

private lemma continuousOn_spliced {U₀ : Set ℂ} {A B : ℂ → Fin 4 → ℂ}
    (hA : ContinuousOn A (U₀ ∩ {z : ℂ | 0 < z.im}))
    (hB : ContinuousOn B (U₀ ∩ {z : ℂ | z.im < 0})) (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    ContinuousOn (fun z ↦ if 0 < z.im then A z else B z) U₀ := fun z₀ hz₀ ↦ by
  by_cases hpos : 0 < z₀.im
  · have hnh : {z : ℂ | 0 < z.im} ∈ 𝓝[U₀] z₀ := mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)
    exact ((continuousWithinAt_inter' hnh).mp (hA z₀ ⟨hz₀, hpos⟩)).congr_of_eventuallyEq
      (by filter_upwards [hnh] with z hz; simp [hz]) (by simp [hpos])
  · have hneg : z₀.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hdisj z₀ hz₀)
    have hnh : {z : ℂ | z.im < 0} ∈ 𝓝[U₀] z₀ := mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg)
    exact ((continuousWithinAt_inter' hnh).mp (hB z₀ ⟨hz₀, hneg⟩)).congr_of_eventuallyEq
      (by filter_upwards [hnh] with z hz; simp [not_lt.mpr hz.le]) (by simp [hpos])

/-- **Theorem 5.3 (`\label{casosenzareali}`)**: when `U₀` is open, conjugate-symmetric, disjoint
from `ℝ`, and its upper half `U₀ ∩ {z | 0 < z.im}` is simply connected, a continuous stem
function `F` with `ϕ(F(U₀)) ⊆ omegaTilde` has `k ^ 2` pairwise distinct continuous stem
$k$-th roots on `U₀` (and hence `k ^ 2` distinct slice $k$-th $\star$-roots on
`axialDomain U₀`). -/
theorem exists_k_sq_slice_roots_of_disjoint_real {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0)
    (hsc_pos : IsSimplyConnected (U₀ ∩ {z : ℂ | 0 < z.im})) {F : ℂ → ℍ[ℂ]}
    (hF_stem : IsStemFunction U₀ F) (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin (k ^ 2) → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (F_root m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (F_root m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z)) ∧
      (∀ m, ∀ q ∈ axialDomain U₀,
        sliceStarPow (induceSlice (F_root m)) k q = induceSlice F q) ∧
      (∀ m n, m ≠ n → ∃ q ∈ axialDomain U₀,
        induceSlice (F_root m) q ≠ induceSlice (F_root n) q) := by
  classical
  obtain ⟨G, hG_cont, hG_mem, hG_sig, hG_ne⟩ := exists_fin_sigmaLifts hk
    (hopen.inter (isOpen_lt continuous_const Complex.continuous_im)) hsc_pos
    (hF_cont.mono inter_subset_left) fun z hz ↦ hF_mem z hz.1
  let F_root : Fin (k ^ 2) → ℂ → ℍ[ℂ] := fun m z ↦
    if 0 < z.im then G m z else stemConjReflect (G m) z
  have hstar_pos : ∀ {z : ℂ}, z ∈ U₀ → ¬ 0 < z.im → 0 < (star z).im := fun {z} hz hnp ↦ by
    have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hnp) (hdisj z hz)
    simp only [Complex.star_def, Complex.conj_im]; linarith
  have hstem : ∀ m, IsStemFunction U₀ (F_root m) := fun m z hz ↦ by
    by_cases hpos : 0 < z.im
    · have hsneg : ¬ 0 < (star z).im := by
        simp only [Complex.star_def, Complex.conj_im, not_lt]; linarith
      simp only [F_root, hpos, hsneg, ↓reduceIte, stemConjReflect_apply, star_star]
    · simp only [F_root, hpos, hstar_pos hz hpos, ↓reduceIte, stemConjReflect_apply,
        Quaternion.complexConj_complexConj]
  have hmaps : Set.MapsTo star (U₀ ∩ {z : ℂ | z.im < 0}) (U₀ ∩ {z : ℂ | 0 < z.im}) := fun z hz ↦
    ⟨hsym hz.1, by
      have hzn : z.im < 0 := hz.2
      change 0 < (star z).im; simp only [Complex.star_def, Complex.conj_im]; linarith⟩
  have hsig : ∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z) :=
    fun m z hz ↦ by
      dsimp only [F_root]; by_cases hpos : 0 < z.im
      · simp only [hpos, ↓reduceIte]; exact hG_sig m z ⟨hz, hpos⟩
      · simp only [hpos, ↓reduceIte, phiLinearEquiv_stemConjReflect, curveConjReflect_apply,
          sigmaMap_star]
        rw [hG_sig m (star z) ⟨hsym hz, hstar_pos hz hpos⟩, hF_stem hz,
          phiLinearEquiv_complexConj, star_star]
  refine ⟨F_root, hstem, fun m ↦ ?_, fun m z hz ↦ ?_, hsig,
    fun m ↦ (sigmaMap_comp_iff_sliceStarPow hsym hF_stem (hstem m)).mp (hsig m), fun m n hmn ↦ ?_⟩
  · have hneg_cont : ContinuousOn (fun z ↦ phiLinearEquiv (stemConjReflect (G m) z))
        (U₀ ∩ {z : ℂ | z.im < 0}) :=
      ((hG_cont m).comp continuous_star.continuousOn hmaps).star.congr fun z _ ↦ by
        rw [phiLinearEquiv_stemConjReflect, curveConjReflect_apply]; rfl
    exact (continuousOn_spliced (hG_cont m) hneg_cont hdisj).congr fun z _ ↦ by
      dsimp only [F_root]; split_ifs <;> rfl
  · dsimp only [F_root]; by_cases hpos : 0 < z.im
    · simp only [hpos, ↓reduceIte]; exact hG_mem m z ⟨hz, hpos⟩
    · simp only [hpos, ↓reduceIte, phiLinearEquiv_stemConjReflect, curveConjReflect_apply,
        star_mem_omegaTildeK_iff_loc]
      exact hG_mem m (star z) ⟨hsym hz, hstar_pos hz hpos⟩
  · by_contra h_all; push Not at h_all
    obtain ⟨z₀, hz₀⟩ := hsc_pos.nonempty
    have hpos : 0 < z₀.im := hz₀.2
    have heq_z₀ := eqOn_of_induceSlice_eqOn (hstem m) (hstem n) (fun q hq ↦ h_all q hq) hz₀.1
    simp only [F_root, hpos, ↓reduceIte] at heq_z₀
    exact hG_ne m n hmn z₀ hz₀ heq_z₀

/-- Holomorphic / slice-regular version of Theorem 5.3 (`\label{casosenzareali}`): when `F` is a
holomorphic stem function on `U₀` (with `U₀ ∩ ℝ = ∅` and `U₀⁺` simply connected), all `k ^ 2`
roots `induceSlice (F_root m)` are left slice regular on `axialDomain U₀`. -/
theorem exists_k_sq_sliceRegular_roots_of_disjoint_real {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0)
    (hsc_pos : IsSimplyConnected (U₀ ∩ {z : ℂ | 0 < z.im})) {F : ℂ → ℍ[ℂ]}
    (hF_stem : IsStemFunction U₀ F) (hF_hol : IsHolomorphicStem U₀ F)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin (k ^ 2) → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, IsHolomorphicStem U₀ (F_root m)) ∧
      (∀ m, Quaternion.IsLeftSliceRegularOn (induceSlice (F_root m)) (axialDomain U₀)) ∧
      (∀ m, ∀ q ∈ axialDomain U₀,
        sliceStarPow (induceSlice (F_root m)) k q = induceSlice F q) ∧
      (∀ m n, m ≠ n → ∃ q ∈ axialDomain U₀,
        induceSlice (F_root m) q ≠ induceSlice (F_root n) q) := by
  obtain ⟨F_root, hstem, hcont, hmem, hsig, hslice, hne⟩ :=
    exists_k_sq_slice_roots_of_disjoint_real hk hopen hsym hdisj hsc_pos hF_stem
      hF_hol.continuousOn hF_mem
  have hhol : ∀ m, IsHolomorphicStem U₀ (F_root m) := fun m ↦
    isHolomorphicStem_of_sigmaMap_comp hk hopen (hcont m) (hmem m) hF_hol (hsig m)
  exact ⟨F_root, hstem, hhol, fun m ↦
    (isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym (hstem m)).mp (hhol m),
    hslice, hne⟩

end Remark52AndTheorem53

/-! ### 3. Real-intersection case (Theorem 5.4, Corollary 5.5, and $\xi^a F_m$) -/

section Theorem54AndCorollary55

/-- Embedding `h⁻¹ : ℍ → Fin 4 → ℂ` identifying real quaternions with `ℝ^4 ⊆ ℂ^4`. -/
noncomputable def realEmbed (q : ℍ) : Fin 4 → ℂ := phiLinearEquiv (Quaternion.toComplex q)

/-- Definitional unfolding of `realEmbed`. -/
theorem realEmbed_def (q : ℍ) : realEmbed q = phiLinearEquiv (Quaternion.toComplex q) := by rfl

@[simp, grind =]
theorem realEmbed_apply_zero (q : ℍ) : realEmbed q 0 = (q.re : ℂ) := by
  rw [realEmbed_def, phiLinearEquiv_apply_zero, Quaternion.re_toComplex]

@[simp, grind =]
theorem realEmbed_apply_one (q : ℍ) : realEmbed q 1 = (q.imI : ℂ) := by
  rw [realEmbed_def, phiLinearEquiv_apply_one, Quaternion.imI_toComplex]

@[simp, grind =]
theorem realEmbed_apply_two (q : ℍ) : realEmbed q 2 = (q.imJ : ℂ) := by
  rw [realEmbed_def, phiLinearEquiv_apply_two, Quaternion.imJ_toComplex]

@[simp, grind =]
theorem realEmbed_apply_three (q : ℍ) : realEmbed q 3 = (q.imK : ℂ) := by
  rw [realEmbed_def, phiLinearEquiv_apply_three, Quaternion.imK_toComplex]

theorem realEmbed_injective : Function.Injective realEmbed :=
  phiLinearEquiv.injective.comp Quaternion.toComplex_injective

@[simp]
theorem realEmbed_zero : realEmbed 0 = 0 := by ext m; fin_cases m <;> simp

@[simp]
theorem star_realEmbed (q : ℍ) : star (realEmbed q) = realEmbed q := by
  ext m; fin_cases m <;> simp

/-- Equation `\eqref{eqovvia}` (`main.tex` line 1064): `σ_k(realEmbed q) = realEmbed (q ^ k)`. -/
theorem sigmaMap_realEmbed (k : ℕ) (q : ℍ) : sigmaMap k (realEmbed q) = realEmbed (q ^ k) := by
  have h1 : realEmbed q = ![(Quaternion.toComplex q).re, (Quaternion.toComplex q).imI,
      (Quaternion.toComplex q).imJ, (Quaternion.toComplex q).imK] := by
    rw [realEmbed_def, phiLinearEquiv_apply]
  rw [h1, ← coords_pow_eq_sigmaMap, ← map_pow Quaternion.toComplex q k, ← phiLinearEquiv_apply,
    ← realEmbed_def]

/-- `vecSq (realEmbed q) = ‖q.im‖ ^ 2` in `ℂ`. -/
theorem vecSq_realEmbed (q : ℍ) : vecSq (realEmbed q) = ((‖q.im‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q.im‖ ^ 2 := by
    have h := Quaternion.normSq_eq_norm_mul_self q.im
    rw [Quaternion.normSq_def', ← sq] at h; simpa [zero_pow two_ne_zero] using h
  rw [vecSq_def, realEmbed_apply_one, realEmbed_apply_two, realEmbed_apply_three]
  exact_mod_cast hsq

/-- `quadNormSq (realEmbed q) = q.normSq` in `ℂ`. -/
theorem quadNormSq_realEmbed (q : ℍ) : quadNormSq (realEmbed q) = (q.normSq : ℂ) := by
  have hsq : q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = q.normSq := by
    rw [Quaternion.normSq_def']; ring
  rw [quadNormSq_def, vecSq_def, realEmbed_apply_zero, realEmbed_apply_one, realEmbed_apply_two,
    realEmbed_apply_three]
  exact_mod_cast hsq

/-- `realEmbed q ∈ omegaTilde` iff `q.im ≠ 0` (`q ∈ ℍ \ ℝ`). -/
theorem realEmbed_mem_omegaTilde_iff {q : ℍ} : realEmbed q ∈ omegaTilde ↔ q.im ≠ 0 := by
  rw [mem_omegaTilde_iff, vecSq_realEmbed, quadNormSq_realEmbed]
  refine ⟨fun h him ↦ h.1 (by simp [him]), fun him ↦ ?_⟩
  have hnorm_pos : 0 < ‖q.im‖ := norm_pos_iff.mpr him
  have hq_ne : q ≠ 0 := fun h ↦ him (by simp [h])
  have hnorm_q : 0 < q.normSq := by
    rw [Quaternion.normSq_eq_norm_mul_self]
    exact mul_pos (norm_pos_iff.mpr hq_ne) (norm_pos_iff.mpr hq_ne)
  exact ⟨Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_pos.ne'),
    Complex.ofReal_ne_zero.mpr hnorm_q.ne'⟩

private lemma realEmbed_eq_of_isStemFunction_ofReal {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀) :
    phiLinearEquiv (F (x₀ : ℂ)) = realEmbed (F (x₀ : ℂ)).realPart := by
  have h := Quaternion.eq_toComplex_realPart_add_I_smul_toComplex_imagPart (F (x₀ : ℂ))
  rw [imagPart_eq_zero_of_isStemFunction_ofReal hF hx₀, map_zero, smul_zero, add_zero] at h
  rw [realEmbed_def]; exact congrArg phiLinearEquiv h

private lemma commute_sliceEmbed_iff_of_im_ne_zero {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {w : ℂ} (hw : w.im ≠ 0) {q : ℍ} :
    q * Quaternion.sliceEmbed I w = Quaternion.sliceEmbed I w * q ↔
      q ∈ Set.range (Quaternion.sliceEmbed I) := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨z, hz⟩ ↦ by
    rw [← hz, ← Quaternion.sliceEmbed_mul hI, ← Quaternion.sliceEmbed_mul hI, mul_comm]⟩
  have hqI : q * I = I * q := by
    have h1 : q * ((w.re : ℍ) + w.im • I) = ((w.re : ℍ) + w.im • I) * q := by
      simpa only [Quaternion.sliceEmbed_def] using hcomm
    rw [mul_add, add_mul, ← Quaternion.coe_commutes w.re q, mul_smul_comm, smul_mul_assoc] at h1
    exact smul_right_injective ℍ hw (add_left_cancel h1)
  obtain ⟨J, hJ, hIJ⟩ := Quaternion.exists_mem_imaginaryUnitSphere_orthogonal I
  obtain ⟨⟨z, u⟩, hzu, -⟩ := Quaternion.existsUnique_sliceEmbed_add_mul hI hJ hIJ q
  rw [← hzu] at hqI ⊢
  have hanti : J * I = -(I * J) := by
    rw [Quaternion.anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ, neg_neg]
  have hR (c : ℂ) : Quaternion.sliceEmbed I c * I = Quaternion.sliceEmbed I (c * Complex.I) := by
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  have hL (c : ℂ) : I * Quaternion.sliceEmbed I c = Quaternion.sliceEmbed I (Complex.I * c) := by
    rw [Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I]
  have heq : Quaternion.sliceEmbed I (z * Complex.I) +
      Quaternion.sliceEmbed I (-(u * Complex.I)) * J =
      Quaternion.sliceEmbed I (Complex.I * z) + Quaternion.sliceEmbed I (u * Complex.I) * J := by
    rw [Quaternion.sliceEmbed_neg, neg_mul, ← sub_eq_add_neg]
    calc Quaternion.sliceEmbed I (z * Complex.I) - Quaternion.sliceEmbed I (u * Complex.I) * J
        = (Quaternion.sliceEmbed I z + Quaternion.sliceEmbed I u * J) * I := by
          rw [add_mul, hR, mul_assoc, hanti, mul_neg, ← mul_assoc, hR, ← sub_eq_add_neg]
      _ = I * (Quaternion.sliceEmbed I z + Quaternion.sliceEmbed I u * J) := hqI
      _ = Quaternion.sliceEmbed I (Complex.I * z) +
            Quaternion.sliceEmbed I (u * Complex.I) * J := by
          rw [mul_add, hL, mul_comm Complex.I z, ← mul_assoc, hL, mul_comm Complex.I u]
  have hu0 : -(u * Complex.I) = u * Complex.I :=
    ((Quaternion.sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp heq).2
  have hu : u = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hu0 :
    (2 : ℂ) * (u * Complex.I) = 0)).resolve_left two_ne_zero)).resolve_right Complex.I_ne_zero
  rw [hu, Quaternion.sliceEmbed_zero, zero_mul, add_zero]; exact ⟨z, rfl⟩

/-- Exact fiber cardinality for quaternionic $k$-th roots of `q₀ ∈ ℍ \ ℝ`:
`Nat.card {q : ℍ | q ^ k = q₀} = k` for `1 ≤ k` and `q₀.im ≠ 0`. -/
theorem natCard_quat_pow_fiber_of_im_ne_zero {k : ℕ} (hk : 1 ≤ k) {q₀ : ℍ} (hq₀ : q₀.im ≠ 0) :
    Nat.card {q : ℍ | q ^ k = q₀} = k := by
  obtain ⟨I, hI, hIq₀⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q₀
  set w₀ : ℂ := ⟨q₀.re, ‖q₀.im‖⟩
  have hw₀_im : w₀.im ≠ 0 := norm_ne_zero_iff.mpr hq₀
  let f : {z : ℂ | z ^ k = w₀} → {q : ℍ | q ^ k = q₀} := fun z ↦
    ⟨Quaternion.sliceEmbed I z.1, by
      have hz : z.1 ^ k = w₀ := z.2
      change Quaternion.sliceEmbed I z.1 ^ k = q₀; rw [← Quaternion.sliceEmbed_pow hI, hz, hIq₀]⟩
  have hbij : Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (Quaternion.sliceEmbed_injective hI (congrArg Subtype.val h)),
      fun ⟨r, hr⟩ ↦ by
        have hcomm : r * Quaternion.sliceEmbed I w₀ = Quaternion.sliceEmbed I w₀ * r := by
          rw [hIq₀, ← hr, ← pow_succ, ← pow_succ']
        obtain ⟨z, hz⟩ := (commute_sliceEmbed_iff_of_im_ne_zero hI hw₀_im).mp hcomm
        refine ⟨⟨z, Quaternion.sliceEmbed_injective hI ?_⟩, Subtype.ext hz⟩
        rw [Quaternion.sliceEmbed_pow hI, hz, hr, hIq₀]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  exact natCard_pow_eq_of_ne_zero hk fun h0 ↦ hw₀_im (by rw [h0, Complex.zero_im])

private lemma exists_k_stem_roots_core {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀) {F : ℂ → ℍ[ℂ]} (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (F_root m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (F_root m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z)) ∧
      (∀ m, ∀ q ∈ axialDomain U₀, sliceStarPow (induceSlice (F_root m)) k q = induceSlice F q) ∧
      (∀ m n, m ≠ n → ∃ q ∈ axialDomain U₀, induceSlice (F_root m) q ≠ induceSlice (F_root n) q) ∧
      (∀ m, ∃ q : ℍ, q ≠ 0 ∧ phiLinearEquiv (F_root m (x₀ : ℂ)) = realEmbed q) ∧
      (∀ m n, F_root m (x₀ : ℂ) = F_root n (x₀ : ℂ) → m = n) ∧
      (∀ G : ℂ → ℍ[ℂ], IsStemFunction U₀ G → ContinuousOn (fun z ↦ phiLinearEquiv (G z)) U₀ →
        (∀ z ∈ U₀, phiLinearEquiv (G z) ∈ omegaTildeK k) →
        (∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G z)) = phiLinearEquiv (F z)) →
        ∃! m : Fin k, Set.EqOn G (F_root m) U₀) := by
  classical
  set q₀ : ℍ := (F (x₀ : ℂ)).realPart
  have hFx₀ : phiLinearEquiv (F (x₀ : ℂ)) = realEmbed q₀ :=
    realEmbed_eq_of_isStemFunction_ofReal hF_stem hx₀
  have hq₀_im : q₀.im ≠ 0 := realEmbed_mem_omegaTilde_iff.mp (hFx₀ ▸ hF_mem (x₀ : ℂ) hx₀)
  have _ : Finite {q : ℍ | q ^ k = q₀} :=
    (Nat.card_pos_iff.mp (by rw [natCard_quat_pow_fiber_of_im_ne_zero hk hq₀_im]; exact hk)).2
  have _ : Fintype {q : ℍ | q ^ k = q₀} := Fintype.ofFinite _
  let eq_fin : Fin k ≃ {q : ℍ | q ^ k = q₀} := (Fintype.equivFinOfCardEq <| by
    rw [← Nat.card_eq_fintype_card, natCard_quat_pow_fiber_of_im_ne_zero hk hq₀_im]).symm
  have hlift_spec : ∀ m : Fin k, ∃! G : sigmaLiftSet k U₀ F,
      (G.1 ⟨(x₀ : ℂ), hx₀⟩).1 = realEmbed (eq_fin m).1 := fun m ↦ by
    have hsig_m : sigmaMap k (realEmbed (eq_fin m).1) = phiLinearEquiv (F (x₀ : ℂ)) := by
      rw [sigmaMap_realEmbed, (eq_fin m).2, hFx₀]
    exact existsUnique_sigmaLift_at hk hopen hsc hF_cont hF_mem hx₀
      (by rw [← sigmaMap_preimage_omegaTilde hk, mem_preimage, hsig_m]; exact hF_mem (x₀ : ℂ) hx₀)
      hsig_m
  let Gm : Fin k → sigmaLiftSet k U₀ F := fun m ↦ (hlift_spec m).choose
  let F_root : Fin k → ℂ → ℍ[ℂ] := fun m ↦ extendLift U₀ (Gm m).1
  have hGm_at : ∀ m, ((Gm m).1 ⟨(x₀ : ℂ), hx₀⟩).1 = realEmbed (eq_fin m).1 :=
    fun m ↦ (hlift_spec m).choose_spec.1
  have hsig : ∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z) :=
    fun m z hz ↦ by rw [phiLinearEquiv_extendLift_mem (Gm m).1 hz]; exact (Gm m).2 ⟨z, hz⟩
  have hstem : ∀ m, IsStemFunction U₀ (F_root m) := fun m ↦ by
    let conjG : C(↥U₀, ↥(omegaTildeK k)) :=
      ⟨fun z ↦ ⟨star ((Gm m).1 ⟨star z.1, hsym z.2⟩).1,
          star_mem_omegaTildeK_iff_loc.mpr ((Gm m).1 _).2⟩,
        (continuous_star.comp (continuous_subtype_val.comp ((Gm m).1.continuous.comp
          ((continuous_star.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _⟩
    have hconjG_mem : conjG ∈ sigmaLiftSet k U₀ F := fun z ↦ by
      change sigmaMap k (star ((Gm m).1 ⟨star z.1, hsym z.2⟩).1) = phiLinearEquiv (F z.1)
      rw [sigmaMap_star, (Gm m).2 ⟨star z.1, hsym z.2⟩, hF_stem z.2,
        phiLinearEquiv_complexConj, star_star]
    have hconjG_at : (conjG ⟨(x₀ : ℂ), hx₀⟩).1 = realEmbed (eq_fin m).1 := by
      change star ((Gm m).1 ⟨star (x₀ : ℂ), hsym hx₀⟩).1 = _
      rw [show (⟨star (x₀ : ℂ), hsym hx₀⟩ : ↥U₀) = ⟨(x₀ : ℂ), hx₀⟩ from Subtype.ext (by simp),
        hGm_at m, star_realEmbed]
    have hconj_eq :=
      congrArg Subtype.val ((hlift_spec m).choose_spec.2 ⟨conjG, hconjG_mem⟩ hconjG_at)
    refine isStemFunction_iff_eqOn_stemConjReflect.mpr fun z hz ↦ phiLinearEquiv.injective ?_
    rw [phiLinearEquiv_stemConjReflect, curveConjReflect_apply,
      phiLinearEquiv_extendLift_mem (Gm m).1 (hsym hz),
      phiLinearEquiv_extendLift_mem (Gm m).1 hz]
    exact congrArg (fun g : C(↥U₀, ↥(omegaTildeK k)) ↦ (g ⟨z, hz⟩).1) hconj_eq
  have huniq_at : ∀ m n, F_root m (x₀ : ℂ) = F_root n (x₀ : ℂ) → m = n := fun m n hat ↦ by
    have h1 := congrArg phiLinearEquiv hat
    rw [phiLinearEquiv_extendLift_mem (Gm m).1 hx₀, phiLinearEquiv_extendLift_mem (Gm n).1 hx₀,
      hGm_at m, hGm_at n] at h1
    exact eq_fin.injective (Subtype.ext (realEmbed_injective h1))
  refine ⟨F_root, hstem, fun m ↦ continuousOn_phiLinearEquiv_extendLift (Gm m).1,
    fun m z hz ↦ by rw [phiLinearEquiv_extendLift_mem (Gm m).1 hz]; exact ((Gm m).1 ⟨z, hz⟩).2,
    hsig, fun m ↦ (sigmaMap_comp_iff_sliceStarPow hsym hF_stem (hstem m)).mp (hsig m),
    fun m n hmn ↦ by
      by_contra h_all; push Not at h_all
      exact hmn (huniq_at m n (eqOn_of_induceSlice_eqOn (hstem m) (hstem n)
        (fun q hq ↦ h_all q hq) hx₀)),
    fun m ↦ ⟨(eq_fin m).1, fun h0 ↦ by
      have hv := (mem_omegaTildeK_iff.mp ((Gm m).1 ⟨(x₀ : ℂ), hx₀⟩).2).1
      rw [hGm_at m, h0, realEmbed_zero] at hv; simp [vecSq_def] at hv,
      by rw [phiLinearEquiv_extendLift_mem (Gm m).1 hx₀, hGm_at m]⟩,
    huniq_at, fun G hG_stem hG_cont hG_mem hG_sig ↦ ?_⟩
  set qG : ℍ := (G (x₀ : ℂ)).realPart
  have hGx₀ : phiLinearEquiv (G (x₀ : ℂ)) = realEmbed qG :=
    realEmbed_eq_of_isStemFunction_ofReal hG_stem hx₀
  have hqG_pow : qG ^ k = q₀ := realEmbed_injective <| by
    rw [← sigmaMap_realEmbed, ← hGx₀, hG_sig (x₀ : ℂ) hx₀, hFx₀]
  let m : Fin k := eq_fin.symm ⟨qG, hqG_pow⟩
  let gG : C(↥U₀, ↥(omegaTildeK k)) := ⟨fun z ↦ ⟨phiLinearEquiv (G z.1), hG_mem z.1 z.2⟩,
    (hG_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _⟩
  have hmap : gG = (Gm m).1 := eq_of_mem_sigmaLiftSet_eq_at hk
    hsc.isPathConnected.isConnected.isPreconnected hF_cont hF_mem (fun z ↦ hG_sig z.1 z.2)
    (Gm m).2 (z₀ := ⟨(x₀ : ℂ), hx₀⟩) (Subtype.ext <| by
      change phiLinearEquiv (G (x₀ : ℂ)) = ((Gm m).1 ⟨(x₀ : ℂ), hx₀⟩).1
      rw [hGx₀, hGm_at m, eq_fin.apply_symm_apply])
  have hG_eq : Set.EqOn G (F_root m) U₀ := fun z hz ↦ phiLinearEquiv.injective <| by
    rw [phiLinearEquiv_extendLift_mem (Gm m).1 hz]
    exact congrArg (fun g : C(↥U₀, ↥(omegaTildeK k)) ↦ (g ⟨z, hz⟩).1) hmap
  exact ⟨m, hG_eq, fun n hn ↦ huniq_at n m ((hn hx₀).symm.trans (hG_eq hx₀))⟩

/-- **Theorem 5.4 (`\label{teo_kroots}`)**: when `U₀` is open, conjugate-symmetric, simply
connected, and intersects `ℝ`, any continuous stem function `F` with `ϕ(F(U₀)) ⊆ omegaTilde` has
`k` pairwise distinct continuous stem $k$-th roots on `U₀` (and hence `k` distinct slice $k$-th
$\star$-roots on `axialDomain U₀`). -/
theorem exists_k_slice_roots_of_inter_real {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    (hreal : ∃ x : ℝ, (x : ℂ) ∈ U₀) {F : ℂ → ℍ[ℂ]} (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (F_root m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (F_root m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z)) ∧
      (∀ m, ∀ q ∈ axialDomain U₀,
        sliceStarPow (induceSlice (F_root m)) k q = induceSlice F q) ∧
      (∀ m n, m ≠ n → ∃ q ∈ axialDomain U₀,
        induceSlice (F_root m) q ≠ induceSlice (F_root n) q) := by
  obtain ⟨x₀, hx₀⟩ := hreal
  obtain ⟨F_root, hstem, hcont, hmem, hsig, hslice, hne, -, -, -⟩ :=
    exists_k_stem_roots_core hk hopen hsym hsc hx₀ hF_stem hF_cont hF_mem
  exact ⟨F_root, hstem, hcont, hmem, hsig, hslice, hne⟩

/-- **Corollary 5.5 (`main.tex` lines 1085--1087)**: if in addition `F` is a holomorphic stem
function on `U₀` (`IsHolomorphicStem U₀ F`), then all `k` global $\star$-roots are left slice
regular on `axialDomain U₀`. -/
theorem exists_k_sliceRegular_roots_of_inter_real {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    (hreal : ∃ x : ℝ, (x : ℂ) ∈ U₀) {F : ℂ → ℍ[ℂ]} (hF_stem : IsStemFunction U₀ F)
    (hF_hol : IsHolomorphicStem U₀ F)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, IsHolomorphicStem U₀ (F_root m)) ∧
      (∀ m, Quaternion.IsLeftSliceRegularOn (induceSlice (F_root m)) (axialDomain U₀)) ∧
      (∀ m, ∀ q ∈ axialDomain U₀,
        sliceStarPow (induceSlice (F_root m)) k q = induceSlice F q) ∧
      (∀ m n, m ≠ n → ∃ q ∈ axialDomain U₀,
        induceSlice (F_root m) q ≠ induceSlice (F_root n) q) := by
  obtain ⟨F_root, hstem, hcont, hmem, hsig, hslice, hne⟩ :=
    exists_k_slice_roots_of_inter_real hk hopen hsym hsc hreal hF_stem hF_hol.continuousOn hF_mem
  have hhol : ∀ m, IsHolomorphicStem U₀ (F_root m) := fun m ↦
    isHolomorphicStem_of_sigmaMap_comp hk hopen (hcont m) (hmem m) hF_hol (hsig m)
  exact ⟨F_root, hstem, hhol, fun m ↦
    (isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym (hstem m)).mp (hhol m),
    hslice, hne⟩

/-- Exact stem-root exhaustion for `U₀ ∩ ℝ ≠ ∅` and any `1 ≤ k`: every continuous stem lift of
`F` on `U₀` agrees on `U₀` with a unique `F_root m`. -/
theorem existsUnique_k_stem_roots_of_inter_real {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    (hreal : ∃ x : ℝ, (x : ℂ) ∈ U₀) {F : ℂ → ℍ[ℂ]} (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F_root : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (F_root m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (F_root m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (F_root m z)) = phiLinearEquiv (F z)) ∧
      (∀ G : ℂ → ℍ[ℂ], IsStemFunction U₀ G → ContinuousOn (fun z ↦ phiLinearEquiv (G z)) U₀ →
        (∀ z ∈ U₀, phiLinearEquiv (G z) ∈ omegaTildeK k) →
        (∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G z)) = phiLinearEquiv (F z)) →
        ∃! m : Fin k, Set.EqOn G (F_root m) U₀) := by
  obtain ⟨x₀, hx₀⟩ := hreal
  obtain ⟨F_root, hstem, hcont, hmem, hsig, -, -, -, -, huniq⟩ :=
    exists_k_stem_roots_core hk hopen hsym hsc hx₀ hF_stem hF_cont hF_mem
  exact ⟨F_root, hstem, hcont, hmem, hsig, huniq⟩

/-- Conjugation reflection law (`main.tex` line 1096): for a stem function `G` and `ξ` with
`ξ ^ k = 1`, `stemConjReflect (fun z ↦ ξ ^ a • G z)` equals
`star ξ ^ (2 * a) • (ξ ^ a • G z)`. -/
theorem stemConjReflect_rootOfUnity_smul {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    (hsym : IsConjSymmetric U₀) {G : ℂ → ℍ[ℂ]} (hG : IsStemFunction U₀ G)
    {ξ : ℂ} (hξ : ξ ^ k = 1) (a : ℕ) {z : ℂ} (hz : z ∈ U₀) :
    stemConjReflect (fun w ↦ ξ ^ a • G w) z = star ξ ^ (2 * a) • (ξ ^ a • G z) := by
  have hnorm : ‖ξ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (Nat.ne_of_gt hk)).mp
    (by rw [← norm_pow, hξ, norm_one])
  have hmul : star ξ * ξ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hstar_pow : star (ξ ^ a) = star ξ ^ (2 * a) * ξ ^ a := by
    rw [star_pow, two_mul, pow_add, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]
  apply phiLinearEquiv.injective
  rw [phiLinearEquiv_stemConjReflect, curveConjReflect_apply, map_smul, star_smul,
    ← phiLinearEquiv_complexConj, ← hG (hsym hz), star_star, map_smul, map_smul, hstar_pow,
    mul_smul]

/-- Post-Corollary 5.5 uniqueness/overlap criterion (`main.tex` lines 1091--1094): for a primitive
`k`-th root of unity `ξ` and nonzero real-valued lifts `F_root m` at `x₀ ∈ U₀ ∩ ℝ`,
`ξ^a • F_root m = ξ^b • F_root n` on `U₀` forces `(a = b ∧ m = n)` when `k` is odd (and
`2(a - b) ≡ 0 (mod k)` when `k` is even). -/
theorem rootOfUnity_smul_lifts_eq_iff {k : ℕ} (hk : 1 ≤ k) {U₀ : Set ℂ}
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U₀) {F_root : Fin k → ℂ → ℍ[ℂ]}
    (hreal_val : ∀ m, ∃ q : ℍ, q ≠ 0 ∧ phiLinearEquiv (F_root m (x₀ : ℂ)) = realEmbed q)
    (huniq_at : ∀ m n, F_root m (x₀ : ℂ) = F_root n (x₀ : ℂ) → m = n)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {a b : Fin k} {m n : Fin k} :
    (∀ z ∈ U₀, ξ ^ (a : ℕ) • F_root m z = ξ ^ (b : ℕ) • F_root n z) →
      (a = b ∧ m = n) ∨ (Even k ∧ 2 * ((a : ℤ) - (b : ℤ)) % (k : ℤ) = 0) := by
  intro heq
  obtain ⟨qm, hqm0, hqm⟩ := hreal_val m; obtain ⟨qn, _, hqn⟩ := hreal_val n
  have hat := congrArg phiLinearEquiv (heq (x₀ : ℂ) hx₀)
  simp only [map_smul, hqm, hqn] at hat
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (Nat.ne_of_gt hk)
  have hpow_ne : ξ ^ (b : ℕ) ≠ 0 := pow_ne_zero _ hξ_ne
  set c : ℂ := ξ ^ (a : ℕ) / ξ ^ (b : ℕ)
  have hcm : c • realEmbed qm = realEmbed qn := by
    dsimp only [c]
    rw [div_eq_mul_inv, mul_comm (ξ ^ (a : ℕ)), mul_smul, hat, inv_smul_smul₀ hpow_ne]
  have hc_real : c.im = 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, realEmbed qm i ≠ 0 := by
      by_contra h; push Not at h
      exact hqm0 (realEmbed_injective ((funext h).trans realEmbed_zero.symm))
    have him_m : (realEmbed qm i).im = 0 := by fin_cases i <;> simp
    have him_n : (realEmbed qn i).im = 0 := by fin_cases i <;> simp
    have him_prod := congrArg Complex.im (congrFun hcm i)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, him_m, mul_zero, zero_add,
      him_n] at him_prod
    exact (mul_eq_zero.mp him_prod).resolve_right fun h0 ↦ hi (Complex.ext h0 him_m)
  have hc_pm : c = 1 ∨ c = -1 := by
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_real
    have habs : |c.re| = 1 := by
      have h : ‖c‖ = 1 := by simp [c, hξ.norm'_eq_one (Nat.ne_of_gt hk)]
      rwa [hc_eq, Complex.norm_real, Real.norm_eq_abs] at h
    rcases (abs_eq zero_le_one).mp habs with h1 | h1
    · exact Or.inl (by rw [hc_eq, h1, Complex.ofReal_one])
    · exact Or.inr (by rw [hc_eq, h1, Complex.ofReal_neg, Complex.ofReal_one])
  rcases hc_pm with hc1 | hcn1
  · left
    have ha_eq : a = b := Fin.ext (hξ.pow_inj a.2 b.2 ((div_eq_one_iff_eq hpow_ne).mp hc1))
    subst ha_eq; exact ⟨rfl, huniq_at m n (smul_right_injective ℍ[ℂ] hpow_ne (heq (x₀ : ℂ) hx₀))⟩
  · right
    have hzpow : ξ ^ ((a : ℤ) - (b : ℤ)) = -1 := by
      rw [zpow_sub₀ hξ_ne, zpow_natCast, zpow_natCast]; exact hcn1
    have hdvd : (k : ℤ) ∣ 2 * ((a : ℤ) - (b : ℤ)) :=
      (hξ.zpow_eq_one_iff_dvd _).mp (by rw [mul_comm, zpow_mul, hzpow]; norm_num)
    refine ⟨?_, Int.emod_eq_zero_of_dvd hdvd⟩
    by_contra hodd
    have h1 : ξ ^ ((a : ℤ) - (b : ℤ)) = 1 := (hξ.zpow_eq_one_iff_dvd _).mpr <|
      (by exact_mod_cast (Nat.not_even_iff_odd.mp hodd).coprime_two_right :
        IsCoprime (k : ℤ) 2).dvd_of_dvd_mul_left hdvd
    rw [hzpow] at h1; norm_num at h1

/-- Post-Corollary 5.5 odd-$k$ classification (`main.tex` lines 1093--1097): for odd `k`, a
primitive `k`-th root of unity `ξ`, and `U₀ ∩ ℝ ≠ ∅`, the `k ^ 2` functions
`z ↦ ξ ^ a • F_root m z` (`a, m : Fin k`) are pairwise distinct on `U₀` and exhaust every
continuous lift `G ∈ sigmaLiftSet k U₀ F`, with `k` distinct conjugation-reflection factors
`star ξ ^ (2 * a)` (`a = 0` uniquely giving stem functions). -/
theorem exists_all_sigmaLifts_of_odd_inter_real {k : ℕ} (hodd : Odd k) {U₀ : Set ℂ}
    (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    (hreal : ∃ x : ℝ, (x : ℂ) ∈ U₀) {F : ℂ → ℍ[ℂ]} (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) :
    ∃ F_root : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (F_root m)) ∧
      (∀ a m : Fin k, ∀ z ∈ U₀,
        stemConjReflect (fun w ↦ ξ ^ (a : ℕ) • F_root m w) z =
          star ξ ^ (2 * (a : ℕ)) • (ξ ^ (a : ℕ) • F_root m z)) ∧
      (Injective fun a : Fin k ↦ star ξ ^ (2 * (a : ℕ))) ∧
      (∀ G : sigmaLiftSet k U₀ F, ∃! p : Fin k × Fin k, ∀ z : ↥U₀,
        (G.1 z).1 = phiLinearEquiv (ξ ^ (p.1 : ℕ) • F_root p.2 z.1)) := by
  classical
  have hk : 1 ≤ k := hodd.pos
  obtain ⟨x₀, hx₀⟩ := hreal
  obtain ⟨F_root, hstem, hcont, -, hsig, -, -, hreal_val, huniq_at, -⟩ :=
    exists_k_stem_roots_core hk hopen hsym hsc hx₀ hF_stem hF_cont hF_mem
  have hlift_sig : ∀ (a m : Fin k), ∀ z ∈ U₀,
      sigmaMap k (phiLinearEquiv (ξ ^ (a : ℕ) • F_root m z)) = phiLinearEquiv (F z) :=
    fun a m z hz ↦ by
      rw [map_smul, sigmaMap_smul, ← pow_mul, mul_comm (a : ℕ) k, pow_mul, hξ.pow_eq_one,
        one_pow, one_smul, hsig m z hz]
  have hcont_smul : ∀ (a m : Fin k),
      ContinuousOn (fun z ↦ phiLinearEquiv (ξ ^ (a : ℕ) • F_root m z)) U₀ := fun a m ↦
    ((continuousOn_const (c := ξ ^ (a : ℕ))).smul (hcont m)).congr fun z _ ↦ by rw [map_smul]; rfl
  have hlift_mem : ∀ (a m : Fin k), ∀ z ∈ U₀,
      phiLinearEquiv (ξ ^ (a : ℕ) • F_root m z) ∈ omegaTildeK k := fun a m z hz ↦ by
    rw [← sigmaMap_preimage_omegaTilde hk, mem_preimage, hlift_sig a m z hz]; exact hF_mem z hz
  obtain ⟨mkLift, hmk_val⟩ : ∃ mkLift : Fin k × Fin k → sigmaLiftSet k U₀ F,
      ∀ p z, ((mkLift p).1 z).1 = phiLinearEquiv (ξ ^ (p.1 : ℕ) • F_root p.2 z.1) :=
    ⟨fun p ↦ ⟨⟨fun z ↦ ⟨phiLinearEquiv (ξ ^ (p.1 : ℕ) • F_root p.2 z.1),
          hlift_mem p.1 p.2 z.1 z.2⟩,
      ((hcont_smul p.1 p.2).comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk
        (fun z ↦ hlift_mem p.1 p.2 z.1 z.2)⟩,
      fun z ↦ hlift_sig p.1 p.2 z.1 z.2⟩, fun _ _ ↦ rfl⟩
  have hmk_inj : Injective mkLift := fun ⟨a, m⟩ ⟨b, n⟩ heq ↦ by
    have hpt : ∀ z ∈ U₀, ξ ^ (a : ℕ) • F_root m z = ξ ^ (b : ℕ) • F_root n z := fun z hz ↦
      phiLinearEquiv.injective <| by rw [← hmk_val (a, m) ⟨z, hz⟩, ← hmk_val (b, n) ⟨z, hz⟩, heq]
    rcases rootOfUnity_smul_lifts_eq_iff hk hx₀ hreal_val huniq_at hξ hpt with ⟨rfl, rfl⟩ | ⟨hev, _⟩
    · rfl
    · exact ((Nat.not_even_iff_odd.mpr hodd) hev).elim
  have _ : Finite (sigmaLiftSet k U₀ F) := finite_sigmaLiftSet hk hopen hsc hF_cont hF_mem
  have _ : Fintype (sigmaLiftSet k U₀ F) := Fintype.ofFinite _
  have hmk_bij : Bijective mkLift := (Fintype.bijective_iff_injective_and_card mkLift).mpr
    ⟨hmk_inj, by rw [Fintype.card_prod, Fintype.card_fin, ← sq, ← Nat.card_eq_fintype_card,
      natCard_sigmaLiftSet hk hopen hsc hF_cont hF_mem]⟩
  have hstar_inj : Injective fun a : Fin k ↦ star ξ ^ (2 * (a : ℕ)) := fun a b hab ↦ by
    dsimp only at hab
    have hstar_prim : IsPrimitiveRoot (star ξ) k := by
      simpa only [Complex.star_def] using hξ.map_of_injective (starRingEnd ℂ).injective
    have hne : star ξ ≠ 0 := star_ne_zero.mpr (hξ.ne_zero (Nat.ne_of_gt hk))
    have hdvd : (k : ℤ) ∣ 2 * ((a : ℤ) - (b : ℤ)) :=
      (hstar_prim.zpow_eq_one_iff_dvd _).mp <| by
        rw [mul_sub, zpow_sub₀ hne,
          show (2 : ℤ) * (a : ℤ) = ((2 * (a : ℕ) : ℕ) : ℤ) by push_cast; rfl,
          show (2 : ℤ) * (b : ℤ) = ((2 * (b : ℕ) : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, zpow_natCast, hab, div_self (pow_ne_zero _ hne)]
    obtain ⟨t, ht⟩ := (by exact_mod_cast hodd.coprime_two_right :
      IsCoprime (k : ℤ) 2).dvd_of_dvd_mul_left hdvd
    have ha : (a : ℤ) < k := Int.ofNat_lt.mpr a.2
    have hb : (b : ℤ) < k := Int.ofNat_lt.mpr b.2
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht; exact Fin.ext (Int.ofNat.inj (sub_eq_zero.mp ht))
  refine ⟨F_root, hstem, fun a m z hz ↦
      stemConjReflect_rootOfUnity_smul hk hsym (hstem m) hξ.pow_eq_one a hz,
    hstar_inj, fun G ↦ ?_⟩
  obtain ⟨p, hp⟩ := hmk_bij.2 G
  have hp_eval : ∀ z : ↥U₀, (G.1 z).1 = phiLinearEquiv (ξ ^ (p.1 : ℕ) • F_root p.2 z.1) :=
    fun z ↦ by rw [← hp, hmk_val]
  refine ⟨p, hp_eval, fun q hq ↦ hmk_inj ?_⟩
  apply Subtype.ext; apply DFunLike.ext'; funext z; apply Subtype.ext
  rw [hmk_val, hmk_val]; exact (hq z).symm.trans (hp_eval z)

end Theorem54AndCorollary55

/-! ### 4. The imaginary unit $\mathcal{J}$, idempotents $\ell_{\pm}$, and Peirce decomposition -/

section Definition56AndPeirce

/-- **Definition 5.6 (`\label{defcJ}`)**: the slice-regular imaginary unit
$\mathcal{J}(q) = q_v / \|q_v\|$ on $\mathbb{H} \setminus \mathbb{R}$. -/
noncomputable def sliceJ (q : ℍ) : ℍ := ‖q.im‖⁻¹ • q.im

/-- Definitional unfolding of `sliceJ`. -/
theorem sliceJ_def (q : ℍ) : sliceJ q = ‖q.im‖⁻¹ • q.im := by rfl

@[simp, grind =]
theorem sliceJ_re (q : ℍ) : (sliceJ q).re = 0 := by simp [sliceJ_def]

theorem sliceJ_mem_imaginaryUnitSphere {q : ℍ} (hq : q.im ≠ 0) :
    sliceJ q ∈ Quaternion.imaginaryUnitSphere := by
  rw [Quaternion.mem_imaginaryUnitSphere_iff]
  refine ⟨sliceJ_re q, ?_⟩
  rw [sliceJ_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

@[simp]
theorem sliceJ_mul_sliceJ {q : ℍ} (hq : q.im ≠ 0) : sliceJ q * sliceJ q = -1 :=
  Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere (sliceJ_mem_imaginaryUnitSphere hq)

/-- Stem function inducing `sliceJ`: `Complex.I` on $\mathbb{C}^+$ and `-Complex.I` on
$\mathbb{C}^-$. -/
noncomputable def stemJ (z : ℂ) : ℍ[ℂ] :=
  if 0 < z.im then (Complex.I : ℍ[ℂ]) else if z.im < 0 then -(Complex.I : ℍ[ℂ]) else 0

/-- Definitional unfolding of `stemJ`. -/
theorem stemJ_def : stemJ = fun z : ℂ ↦
    if 0 < z.im then (Complex.I : ℍ[ℂ]) else if z.im < 0 then -(Complex.I : ℍ[ℂ]) else 0 := by rfl

@[simp, grind =]
theorem stemJ_apply_of_im_pos {z : ℂ} (hz : 0 < z.im) : stemJ z = (Complex.I : ℍ[ℂ]) := by
  simp [stemJ_def, hz]

@[simp, grind =]
theorem stemJ_apply_of_im_neg {z : ℂ} (hz : z.im < 0) : stemJ z = -(Complex.I : ℍ[ℂ]) := by
  simp [stemJ_def, not_lt.mpr hz.le, hz]

theorem isStemFunction_stemJ {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsStemFunction U₀ stemJ := fun z hz ↦ by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hs : 0 < (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    rw [stemJ_apply_of_im_pos hs, stemJ_apply_of_im_neg hneg]; ext <;> simp
  · exact (hdisj z hz hzero).elim
  · have hs : (star z).im < 0 := by simp only [Complex.star_def, Complex.conj_im]; linarith
    rw [stemJ_apply_of_im_neg hs, stemJ_apply_of_im_pos hpos]; ext <;> simp

theorem isSlicePreservingStem_stemJ (U₀ : Set ℂ) : IsSlicePreservingStem U₀ stemJ := fun _ _ ↦ by
  rw [mem_range_ofId_iff_im_eq_zero, stemJ_def]; dsimp only; split_ifs <;> simp

private lemma isHolomorphicStem_of_piecewise_im_const {cneg cpos : ℍ[ℂ]} {f : ℂ → ℍ[ℂ]}
    {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0)
    (hneg_eq : ∀ z : ℂ, z.im < 0 → f z = cneg) (hpos_eq : ∀ z : ℂ, 0 < z.im → f z = cpos) :
    IsHolomorphicStem U₀ f := fun z₀ hz₀ ↦ by
  rcases lt_trichotomy z₀.im 0 with hneg | hzero | hpos
  · exact ((differentiableAt_const _).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with z hz
      rw [hneg_eq z hz])).differentiableWithinAt
  · exact (hdisj z₀ hz₀ hzero).elim
  · exact ((differentiableAt_const _).congr_of_eventuallyEq (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with z hz
      rw [hpos_eq z hz])).differentiableWithinAt

private lemma isLeftSliceRegularOn_of_induceSlice_eqOn {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} {f : ℍ → ℍ}
    (hreg : Quaternion.IsLeftSliceRegularOn (induceSlice F) (axialDomain U₀))
    (heq : ∀ q ∈ axialDomain U₀, induceSlice F q = f q) :
    Quaternion.IsLeftSliceRegularOn f (axialDomain U₀) := fun I hI z hz ↦ by
  obtain ⟨b, hb⟩ := hreg hI hz
  refine ⟨b, hb.congr_of_eventuallyEq ?_⟩
  filter_upwards [(Quaternion.continuous_sliceEmbed I).continuousAt.preimage_mem_nhds
    ((isOpen_axialDomain hopen hsym).mem_nhds hz)] with w hw
  exact (heq _ hw).symm

theorem isHolomorphicStem_stemJ {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsHolomorphicStem U₀ stemJ :=
  isHolomorphicStem_of_piecewise_im_const hdisj
    (fun _ hz ↦ stemJ_apply_of_im_neg hz) (fun _ hz ↦ stemJ_apply_of_im_pos hz)

theorem induceSlice_stemJ {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0)
    {q : ℍ} (hq : q ∈ axialDomain U₀) : induceSlice stemJ q = sliceJ q := by
  have hpos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg q.im)
    (Ne.symm (hdisj _ ((mem_axialDomain_iff_re_norm_im hsym).mp hq)))
  rw [induceSlice_def, stemJ_apply_of_im_pos hpos]; simp [sliceJ_def]

theorem isLeftSliceRegularOn_sliceJ {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    Quaternion.IsLeftSliceRegularOn sliceJ (axialDomain U₀) :=
  isLeftSliceRegularOn_of_induceSlice_eqOn hopen hsym
    ((isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym
      (isStemFunction_stemJ hdisj)).mp (isHolomorphicStem_stemJ hdisj))
    fun _ hq ↦ induceSlice_stemJ hsym hdisj hq

/-- First Peirce idempotent $\ell_+(q) = \frac{1}{2}(1 - \mathcal{J}(q) i)$. -/
noncomputable def ellPlus (q : ℍ) : ℍ := (2⁻¹ : ℝ) • (1 - sliceJ q * ⟨0, 1, 0, 0⟩)

/-- Definitional unfolding of `ellPlus`. -/
theorem ellPlus_def (q : ℍ) : ellPlus q = (2⁻¹ : ℝ) • (1 - sliceJ q * ⟨0, 1, 0, 0⟩) := by rfl

/-- Second Peirce idempotent $\ell_-(q) = \frac{1}{2}(1 + \mathcal{J}(q) i)$. -/
noncomputable def ellMinus (q : ℍ) : ℍ := (2⁻¹ : ℝ) • (1 + sliceJ q * ⟨0, 1, 0, 0⟩)

/-- Definitional unfolding of `ellMinus`. -/
theorem ellMinus_def (q : ℍ) : ellMinus q = (2⁻¹ : ℝ) • (1 + sliceJ q * ⟨0, 1, 0, 0⟩) := by rfl

/-- Stem function inducing `ellPlus` on $\mathbb{H} \setminus \mathbb{R}$. -/
noncomputable def stemEllPlus (z : ℂ) : ℍ[ℂ] :=
  (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ))

/-- Definitional unfolding of `stemEllPlus`. -/
theorem stemEllPlus_def (z : ℂ) : stemEllPlus z =
    (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)) := by rfl

/-- Stem function inducing `ellMinus` on $\mathbb{H} \setminus \mathbb{R}$. -/
noncomputable def stemEllMinus (z : ℂ) : ℍ[ℂ] :=
  (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ))

/-- Definitional unfolding of `stemEllMinus`. -/
theorem stemEllMinus_def (z : ℂ) : stemEllMinus z =
    (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)) := by rfl

theorem isStemFunction_stemEllPlus {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsStemFunction U₀ stemEllPlus :=
  IsStemFunction.real_smul _ <| IsStemFunction.sub (fun _ _ ↦ by simp)
    ((isStemFunction_stemJ hdisj).mul (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩))

theorem isStemFunction_stemEllMinus {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsStemFunction U₀ stemEllMinus :=
  IsStemFunction.real_smul _ <| IsStemFunction.add (fun _ _ ↦ by simp)
    ((isStemFunction_stemJ hdisj).mul (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩))

theorem isHolomorphicStem_stemEllPlus {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsHolomorphicStem U₀ stemEllPlus :=
  isHolomorphicStem_of_piecewise_im_const hdisj
    (fun z hz ↦ by rw [stemEllPlus_def, stemJ_apply_of_im_neg hz])
    (fun z hz ↦ by rw [stemEllPlus_def, stemJ_apply_of_im_pos hz])

theorem isHolomorphicStem_stemEllMinus {U₀ : Set ℂ} (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    IsHolomorphicStem U₀ stemEllMinus :=
  isHolomorphicStem_of_piecewise_im_const hdisj
    (fun z hz ↦ by rw [stemEllMinus_def, stemJ_apply_of_im_neg hz])
    (fun z hz ↦ by rw [stemEllMinus_def, stemJ_apply_of_im_pos hz])

theorem induceSlice_stemEllPlus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice stemEllPlus q = ellPlus q := by
  have hpos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg q.im)
    (Ne.symm (hdisj _ ((mem_axialDomain_iff_re_norm_im hsym).mp hq)))
  rw [induceSlice_def, stemEllPlus_def, stemJ_apply_of_im_pos hpos, ellPlus_def, sliceJ_def]
  ext <;> simp <;> ring

theorem induceSlice_stemEllMinus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice stemEllMinus q = ellMinus q := by
  have hpos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg q.im)
    (Ne.symm (hdisj _ ((mem_axialDomain_iff_re_norm_im hsym).mp hq)))
  rw [induceSlice_def, stemEllMinus_def, stemJ_apply_of_im_pos hpos, ellMinus_def, sliceJ_def]
  ext <;> simp <;> ring

theorem isLeftSliceRegularOn_ellPlus {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    Quaternion.IsLeftSliceRegularOn ellPlus (axialDomain U₀) :=
  isLeftSliceRegularOn_of_induceSlice_eqOn hopen hsym
    ((isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym
      (isStemFunction_stemEllPlus hdisj)).mp (isHolomorphicStem_stemEllPlus hdisj))
    fun _ hq ↦ induceSlice_stemEllPlus hsym hdisj hq

theorem isLeftSliceRegularOn_ellMinus {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0) :
    Quaternion.IsLeftSliceRegularOn ellMinus (axialDomain U₀) :=
  isLeftSliceRegularOn_of_induceSlice_eqOn hopen hsym
    ((isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym
      (isStemFunction_stemEllMinus hdisj)).mp (isHolomorphicStem_stemEllMinus hdisj))
    fun _ hq ↦ induceSlice_stemEllMinus hsym hdisj hq

private lemma stemJ_mul_i_sq {z : ℂ} (hz : z.im ≠ 0) :
    (stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)) ^ 2 = 1 := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [stemJ_apply_of_im_neg hneg, sq]; ext <;> simp
  · exact (hz hzero).elim
  · rw [stemJ_apply_of_im_pos hpos, sq]; ext <;> simp

private lemma half_sub_idemp {u : ℍ[ℂ]} (hu : u ^ 2 = 1) :
    ((2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - u)) * ((2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - u)) =
      (2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - u) := by
  have hsq : u * u = 1 := by simpa only [sq] using hu
  have halg : ((1 : ℍ[ℂ]) - u) * ((1 : ℍ[ℂ]) - u) = (2 : ℝ) • ((1 : ℍ[ℂ]) - u) := by
    calc ((1 : ℍ[ℂ]) - u) * ((1 : ℍ[ℂ]) - u) = 1 - u - u + u * u := by noncomm_ring
      _ = 1 + 1 - (u + u) := by rw [hsq]; abel
      _ = (2 : ℝ) • ((1 : ℍ[ℂ]) - u) := by rw [smul_sub, two_smul, two_smul]
  rw [smul_mul_smul_comm, halg, smul_smul]; norm_num

private lemma half_sub_mul_add {u : ℍ[ℂ]} (hu : u ^ 2 = 1) :
    ((2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) - u)) * ((2⁻¹ : ℝ) • ((1 : ℍ[ℂ]) + u)) = 0 := by
  have hsq : u * u = 1 := by simpa only [sq] using hu
  have halg : ((1 : ℍ[ℂ]) - u) * ((1 : ℍ[ℂ]) + u) = 0 := by
    calc ((1 : ℍ[ℂ]) - u) * ((1 : ℍ[ℂ]) + u) = 1 - u * u := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  rw [smul_mul_smul_comm, halg, smul_zero]

/-- Idempotence of `stemEllPlus` off `ℝ`. -/
theorem stemEllPlus_mul_self {z : ℂ} (hz : z.im ≠ 0) :
    stemEllPlus z * stemEllPlus z = stemEllPlus z := by
  rw [stemEllPlus_def]; exact half_sub_idemp (stemJ_mul_i_sq hz)

/-- Idempotence of `stemEllMinus` off `ℝ`. -/
theorem stemEllMinus_mul_self {z : ℂ} (hz : z.im ≠ 0) :
    stemEllMinus z * stemEllMinus z = stemEllMinus z := by
  have h := half_sub_idemp (u := -(stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)))
    (by rw [neg_sq]; exact stemJ_mul_i_sq hz)
  rw [sub_neg_eq_add] at h; rw [stemEllMinus_def]; exact h

/-- Orthogonality `stemEllPlus z * stemEllMinus z = 0` off `ℝ`. -/
theorem stemEllPlus_mul_stemEllMinus {z : ℂ} (hz : z.im ≠ 0) :
    stemEllPlus z * stemEllMinus z = 0 := by
  rw [stemEllPlus_def, stemEllMinus_def]; exact half_sub_mul_add (stemJ_mul_i_sq hz)

/-- Orthogonality `stemEllMinus z * stemEllPlus z = 0` off `ℝ`. -/
theorem stemEllMinus_mul_stemEllPlus {z : ℂ} (hz : z.im ≠ 0) :
    stemEllMinus z * stemEllPlus z = 0 := by
  have h := half_sub_mul_add (u := -(stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)))
    (by rw [neg_sq]; exact stemJ_mul_i_sq hz)
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at h; rw [stemEllPlus_def, stemEllMinus_def]; exact h

/-- Partition of unity `stemEllPlus z + stemEllMinus z = 1` on `ℂ`. -/
@[simp]
theorem stemEllPlus_add_stemEllMinus (z : ℂ) : stemEllPlus z + stemEllMinus z = 1 := by
  rw [stemEllPlus_def, stemEllMinus_def, ← smul_add,
    show ((1 : ℍ[ℂ]) - stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)) +
        ((1 : ℍ[ℂ]) + stemJ z * Quaternion.toComplex (⟨0, 1, 0, 0⟩ : ℍ)) =
        (2 : ℝ) • (1 : ℍ[ℂ]) by rw [two_smul]; abel, smul_smul]; norm_num

/-- Partition of unity `ellPlus q + ellMinus q = 1` on `ℍ`. -/
@[simp]
theorem ellPlus_add_ellMinus (q : ℍ) : ellPlus q + ellMinus q = 1 := by
  rw [ellPlus_def, ellMinus_def, ← smul_add,
    show (1 - sliceJ q * ⟨0, 1, 0, 0⟩) + (1 + sliceJ q * ⟨0, 1, 0, 0⟩) =
        (2 : ℝ) • (1 : ℍ) by rw [two_smul]; abel, smul_smul]; norm_num

private lemma sliceMul_congr_eqOn {U₀ : Set ℂ} {f₁ f₂ g₁ g₂ : ℍ → ℍ}
    (hf : Set.EqOn f₁ f₂ (axialDomain U₀)) (hg : Set.EqOn g₁ g₂ (axialDomain U₀))
    {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul f₁ g₁ q = Quaternion.sliceMul f₂ g₂ q := by
  by_cases hfq : f₁ q = 0
  · rw [Quaternion.sliceMul_of_eq_zero hfq, Quaternion.sliceMul_of_eq_zero ((hf hq).symm.trans hfq)]
  · have hmem : (f₁ q)⁻¹ * q * f₁ q ∈ axialDomain U₀ :=
      isAxiallySymmetric_axialDomain U₀ hq <|
        Quaternion.mem_sAxialSphere_iff_exists_isUnit_conj.mpr ⟨(Units.mk0 (f₁ q) hfq)⁻¹, by simp⟩
    rw [Quaternion.sliceMul_def, Quaternion.sliceMul_def, ← hf hq, hg hmem]

private lemma sliceMul_eq_of_stemMul_eq {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G H : ℂ → ℍ[ℂ]} {f g : ℍ → ℍ} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    (hH : IsStemFunction U₀ H) (hf : Set.EqOn (induceSlice F) f (axialDomain U₀))
    (hg : Set.EqOn (induceSlice G) g (axialDomain U₀))
    (hmul : ∀ z ∈ U₀, F z * G z = H z) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul f g q = induceSlice H q := by
  rw [sliceMul_congr_eqOn (fun _ h ↦ (hf h).symm) (fun _ h ↦ (hg h).symm) hq,
    ← induceSlice_mul_eq_sliceMul hsym hF hG hq]
  obtain ⟨z, hz, I, hI, rfl⟩ := hq
  rw [induceSlice_sliceEvalC (isStemFunction_stemMul hF hG) hz hI, stemMul_apply, hmul z hz,
    induceSlice_sliceEvalC hH hz hI]

/-- Slice $\star$-idempotence: `(ellPlus ⋆ ellPlus) q = ellPlus q` on `axialDomain U₀`. -/
theorem ellPlus_sliceMul_ellPlus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul ellPlus ellPlus q = ellPlus q := by
  rw [sliceMul_eq_of_stemMul_eq hsym (isStemFunction_stemEllPlus hdisj)
      (isStemFunction_stemEllPlus hdisj) (isStemFunction_stemEllPlus hdisj)
      (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h)
      (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h)
      (fun z hz ↦ stemEllPlus_mul_self (hdisj z hz)) hq,
    induceSlice_stemEllPlus hsym hdisj hq]

/-- Slice $\star$-idempotence: `(ellMinus ⋆ ellMinus) q = ellMinus q` on `axialDomain U₀`. -/
theorem ellMinus_sliceMul_ellMinus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul ellMinus ellMinus q = ellMinus q := by
  rw [sliceMul_eq_of_stemMul_eq hsym (isStemFunction_stemEllMinus hdisj)
      (isStemFunction_stemEllMinus hdisj) (isStemFunction_stemEllMinus hdisj)
      (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h)
      (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h)
      (fun z hz ↦ stemEllMinus_mul_self (hdisj z hz)) hq,
    induceSlice_stemEllMinus hsym hdisj hq]

/-- Slice $\star$-orthogonality: `(ellPlus ⋆ ellMinus) q = 0` on `axialDomain U₀`. -/
theorem ellPlus_sliceMul_ellMinus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul ellPlus ellMinus q = 0 := by
  have h0 : IsStemFunction U₀ (fun _ : ℂ ↦ (0 : ℍ[ℂ])) := fun _ _ ↦ by simp
  rw [sliceMul_eq_of_stemMul_eq hsym (isStemFunction_stemEllPlus hdisj)
      (isStemFunction_stemEllMinus hdisj) h0 (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h)
      (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h)
      (fun z hz ↦ stemEllPlus_mul_stemEllMinus (hdisj z hz)) hq, induceSlice_def]
  simp

/-- Slice $\star$-orthogonality: `(ellMinus ⋆ ellPlus) q = 0` on `axialDomain U₀`. -/
theorem ellMinus_sliceMul_ellPlus {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul ellMinus ellPlus q = 0 := by
  have h0 : IsStemFunction U₀ (fun _ : ℂ ↦ (0 : ℍ[ℂ])) := fun _ _ ↦ by simp
  rw [sliceMul_eq_of_stemMul_eq hsym (isStemFunction_stemEllMinus hdisj)
      (isStemFunction_stemEllPlus hdisj) h0 (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h)
      (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h)
      (fun z hz ↦ stemEllMinus_mul_stemEllPlus (hdisj z hz)) hq, induceSlice_def]
  simp

/-- Stem-level Peirce decomposition: `F z = F z * stemEllPlus z + F z * stemEllMinus z`. -/
theorem peirce_decomp_stem (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    F z = stemMul F stemEllPlus z + stemMul F stemEllMinus z := by
  rw [stemMul_apply, stemMul_apply, ← mul_add, stemEllPlus_add_stemEllMinus, mul_one]

/-- Slice-level Peirce decomposition (`main.tex` lines 1126--1127):
`induceSlice F q = (induceSlice F ⋆ ellPlus) q + (induceSlice F ⋆ ellMinus) q`. -/
theorem peirce_decomp_slice {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀) (hdisj : ∀ z ∈ U₀, z.im ≠ 0)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice F q =
      Quaternion.sliceMul (induceSlice F) ellPlus q +
      Quaternion.sliceMul (induceSlice F) ellMinus q := by
  rw [← sliceMul_congr_eqOn (f₁ := induceSlice F) (f₂ := induceSlice F) (fun _ _ ↦ rfl)
      (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h) hq,
    ← sliceMul_congr_eqOn (f₁ := induceSlice F) (f₂ := induceSlice F) (fun _ _ ↦ rfl)
      (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h) hq,
    ← induceSlice_mul_eq_sliceMul hsym hF (isStemFunction_stemEllPlus hdisj) hq,
    ← induceSlice_mul_eq_sliceMul hsym hF (isStemFunction_stemEllMinus hdisj) hq,
    ← induceSlice_add, show (fun z ↦ stemMul F stemEllPlus z + stemMul F stemEllMinus z) = F from
      funext fun z ↦ (peirce_decomp_stem F z).symm]

/-- Peirce combination identity: `induceSlice (F_plus * stemEllPlus + F_minus * stemEllMinus)`
equals `(induceSlice F_plus ⋆ ellPlus) + (induceSlice F_minus ⋆ ellMinus)` on `axialDomain U₀`. -/
theorem induceSlice_peirce_combine {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    (hdisj : ∀ z ∈ U₀, z.im ≠ 0) {F_plus F_minus : ℂ → ℍ[ℂ]} (hFp : IsStemFunction U₀ F_plus)
    (hFm : IsStemFunction U₀ F_minus) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice (fun z ↦ stemMul F_plus stemEllPlus z + stemMul F_minus stemEllMinus z) q =
      Quaternion.sliceMul (induceSlice F_plus) ellPlus q +
      Quaternion.sliceMul (induceSlice F_minus) ellMinus q := by
  rw [induceSlice_add, induceSlice_mul_eq_sliceMul hsym hFp (isStemFunction_stemEllPlus hdisj) hq,
    induceSlice_mul_eq_sliceMul hsym hFm (isStemFunction_stemEllMinus hdisj) hq,
    sliceMul_congr_eqOn (f₁ := induceSlice F_plus) (f₂ := induceSlice F_plus)
      (fun _ _ ↦ rfl) (fun _ h ↦ induceSlice_stemEllPlus hsym hdisj h) hq,
    sliceMul_congr_eqOn (f₁ := induceSlice F_minus) (f₂ := induceSlice F_minus)
      (fun _ _ ↦ rfl) (fun _ h ↦ induceSlice_stemEllMinus hsym hdisj h) hq]

end Definition56AndPeirce

end Papers.arxiv_2109_06920
