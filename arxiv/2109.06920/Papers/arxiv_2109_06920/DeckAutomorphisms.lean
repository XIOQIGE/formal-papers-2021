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

public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Covering.Deck
public import Papers.arxiv_2109_06920.CoveringHelpers
public import Papers.arxiv_2109_06920.PowerCovering
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Topology.Covering.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic

/-!
# Covering Automorphisms and Monodromy of $\rho$, $\mathfrak{s}_k$, and $\sigma_k$

Section 6 (`\label{secmonodromy}`, lines 1217--1399) of A. Altavilla and S. Mongodi, *Slice
regular functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`):

* Definition 6.1 and Remark 6.1 (`\label{gamma}`): the sheet-swapping involution
  $\Gamma((u_0, u_1), s) = ((u_0, -u_1), -s)$ (`gammaMap`, `gammaWPrime`, `gammaWTilde`,
  `gammaWTildeK`) and the identification $\mathrm{Aut}_\rho = \{1, \Gamma\} \cong \mathbb{Z}_2$
  (`deck_rhoWTilde_eq_pair`, `deck_rhoWTildeK_eq_pair`, `deck_rhoWTilde_mulEquiv`).
* The two commuting actions $\xi \mathrm{Id}$ and $A_\eta$ on $\mathbb{C}^2 \times \mathcal{S}$
  (`rotActionC2`, `rotActionW`), invariance of $\mathfrak{s}_k$ (`sMapC2_rotActionC2`),
  deck-transformation constructor (`rotActionDeckSMap`), and exact kernel characterization
  (`rotActionC2_eq_id_iff`, `rotActionDeckSMap_eq_one_iff`).
* Proposition 6.2 (`\label{propautodd}`): for odd $k$, $\mathrm{Aut}_{\mathfrak{s}_k} =
  \{\xi A_\eta : \xi, \eta \in U_k\} \cong \mathbb{Z}_k \times \mathbb{Z}_k$
  (`oddDeckHom`, `oddDeckHom_bijective`, `deck_sMap_odd_eq`, `deck_sMap_odd_mulEquiv`).
* Remark 6.4 and Proposition 6.3: for even $k \ge 2$, the kernel of
  $U_k \times U_k \to \mathrm{Aut}_{\mathfrak{s}_k}$ is $\{(1, 1), (-1, -1)\}$
  (`ker_evenDeckHom`, `natCard_ker_evenDeckHom`,
  `natCard_range_and_index_evenSubgroupHom`), and for primitive $2k$-th roots $\lambda, \mu$,
  $\mathrm{Aut}_{\mathfrak{s}_k} =
  \{\xi A_\eta \Zhe^\delta : \xi, \eta \in U_k,\ \delta \in \{0, 1\}\} \cong
  \mathbb{Z}_k \times \mathbb{Z}_k$ (`deck_sMap_even_eq`, `deckSMapMulEquiv`).
* Corollary 6.4: $\mathfrak{s}_k : \widetilde{W}_k \to \widetilde{W}$ is a regular (normal /
  Galois) covering map (`isRegular_sMapWTildeK`).
* Proposition 6.5: $\mathrm{Aut}_{\sigma_k} \cong \mathbb{Z}_k$ via scalar multiplication by
  $k$-th roots of unity (`scalarDeckSigmaMap`, `scalarDeckSigmaMap_bijective`,
  `deck_sigmaMap_mulEquiv`, `natCard_deck_sigmaMap`), and $\sigma_k$ is never regular for
  $k \ge 2$ (`not_isRegular_sigmaMapOmegaTildeK`).

## Source correspondence

`main_revised__2_.tex` (Section 6, `\label{secmonodromy}`).
All proofs use standard Lean axioms.

## Formalization notes

None in Section 6.0 (Proposition 6.5 assumes $k \ge 2$ for non-regularity since $\sigma_1 =
\mathrm{id}$ has degree $1$).
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2109_06920

/-! ### 1. Involution $\Gamma$ and $\mathrm{Aut}_\rho = \{1, \Gamma\}$ -/

section GammaInvolution

/-- The sheet-swapping involution $\Gamma((u_0, u_1), s) = ((u_0, -u_1), -s)$ on
$\mathbb{C}^2 \times \mathcal{S}$. -/
def gammaMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (Fin 2 → ℂ) × ↥complexUnitSphere :=
  (![p.1 0, -p.1 1], ⟨-p.2.1, neg_mem_complexUnitSphere_iff.mpr p.2.2⟩)

/-- Definitional unfolding of `gammaMap`. -/
theorem gammaMap_def (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    gammaMap p = (![p.1 0, -p.1 1], ⟨-p.2.1, neg_mem_complexUnitSphere_iff.mpr p.2.2⟩) := by
  rfl

@[simp, grind =]
theorem gammaMap_fst_zero (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (gammaMap p).1 0 = p.1 0 := by rfl

@[simp, grind =]
theorem gammaMap_fst_one (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (gammaMap p).1 1 = -p.1 1 := by rfl

@[simp, grind =]
theorem gammaMap_snd_val (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (gammaMap p).2.1 = -p.2.1 := by rfl

/-- `gammaMap` is an involution. -/
@[simp]
theorem gammaMap_gammaMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    gammaMap (gammaMap p) = p := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp
  · exact Subtype.ext (neg_neg p.2.1)

/-- `gammaMap` is continuous. -/
@[fun_prop]
theorem continuous_gammaMap : Continuous gammaMap := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous (fun p : (Fin 2 → ℂ) × ↥complexUnitSphere ↦ p.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : (Fin 2 → ℂ) × ↥complexUnitSphere ↦ -p.1 1)
      exact ((continuous_apply 1).comp continuous_fst).neg
  · exact (continuous_subtype_val.comp continuous_snd).neg.subtype_mk _

/-- `rhoMap` is invariant under `gammaMap`. -/
@[simp]
theorem rhoMap_gammaMap (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap (gammaMap p) = rhoMap p :=
  rhoMap_neg_swap p

/-- `sMap k` commutes with `gammaMap`. -/
theorem sMap_gammaMap (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    sMap k (gammaMap p) = gammaMap (sMap k p) := by
  apply Prod.ext
  · rw [sMap_fst, gammaMap_def, gammaMap_def, sMap_fst, sMapC2_neg_one]
  · simp [sMap_snd, gammaMap_def]

/-- `gammaMap p ≠ p` whenever `p.1 1 ≠ 0`. -/
theorem gammaMap_ne_self {p : (Fin 2 → ℂ) × ↥complexUnitSphere} (hp : p.1 1 ≠ 0) :
    gammaMap p ≠ p := by
  intro h
  have h1 : -p.1 1 = p.1 1 := congrFun (congrArg Prod.fst h) 1
  exact hp ((mul_eq_zero.mp (by linear_combination -h1 : (2 : ℂ) * p.1 1 = 0)).resolve_left
    two_ne_zero)

/-- `gammaMap` preserves `wPrime`. -/
theorem gammaMap_mem_wPrime_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    gammaMap p ∈ wPrime ↔ p ∈ wPrime := by
  rw [← rhoMap_preimage_omegaPrime, mem_preimage, mem_preimage, rhoMap_gammaMap]

/-- `gammaMap` preserves `wTilde`. -/
theorem gammaMap_mem_wTilde_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    gammaMap p ∈ wTilde ↔ p ∈ wTilde := by
  rw [← rhoMap_preimage_omegaTilde, mem_preimage, mem_preimage, rhoMap_gammaMap]

/-- `gammaMap` preserves `wTildeK k`. -/
theorem gammaMap_mem_wTildeK_iff {k : ℕ} {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    gammaMap p ∈ wTildeK k ↔ p ∈ wTildeK k := by
  rw [← rhoMap_preimage_omegaTildeK k, mem_preimage, mem_preimage, rhoMap_gammaMap]

/-- The involution $\Gamma$ restricted as a homeomorphism of `↥wPrime`. -/
def gammaWPrime : ↥wPrime ≃ₜ ↥wPrime where
  toFun p := ⟨gammaMap p.1, gammaMap_mem_wPrime_iff.mpr p.2⟩
  invFun p := ⟨gammaMap p.1, gammaMap_mem_wPrime_iff.mpr p.2⟩
  left_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  right_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  continuous_toFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _

/-- Definitional unfolding of `gammaWPrime`. -/
theorem gammaWPrime_def (p : ↥wPrime) :
    gammaWPrime p = ⟨gammaMap p.1, gammaMap_mem_wPrime_iff.mpr p.2⟩ := by rfl

@[simp, grind =]
theorem val_gammaWPrime (p : ↥wPrime) : (gammaWPrime p).1 = gammaMap p.1 := by rfl

/-- The involution $\Gamma$ restricted as a homeomorphism of `↥wTilde`. -/
def gammaWTilde : ↥wTilde ≃ₜ ↥wTilde where
  toFun p := ⟨gammaMap p.1, gammaMap_mem_wTilde_iff.mpr p.2⟩
  invFun p := ⟨gammaMap p.1, gammaMap_mem_wTilde_iff.mpr p.2⟩
  left_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  right_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  continuous_toFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _

/-- Definitional unfolding of `gammaWTilde`. -/
theorem gammaWTilde_def (p : ↥wTilde) :
    gammaWTilde p = ⟨gammaMap p.1, gammaMap_mem_wTilde_iff.mpr p.2⟩ := by rfl

@[simp, grind =]
theorem val_gammaWTilde (p : ↥wTilde) : (gammaWTilde p).1 = gammaMap p.1 := by rfl

/-- The involution $\Gamma$ restricted as a homeomorphism of `↥(wTildeK k)`. -/
def gammaWTildeK (k : ℕ) : ↥(wTildeK k) ≃ₜ ↥(wTildeK k) where
  toFun p := ⟨gammaMap p.1, gammaMap_mem_wTildeK_iff.mpr p.2⟩
  invFun p := ⟨gammaMap p.1, gammaMap_mem_wTildeK_iff.mpr p.2⟩
  left_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  right_inv p := Subtype.ext (gammaMap_gammaMap p.1)
  continuous_toFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_gammaMap.comp continuous_subtype_val).subtype_mk _

/-- Definitional unfolding of `gammaWTildeK`. -/
theorem gammaWTildeK_def (k : ℕ) (p : ↥(wTildeK k)) :
    gammaWTildeK k p = ⟨gammaMap p.1, gammaMap_mem_wTildeK_iff.mpr p.2⟩ := by rfl

@[simp, grind =]
theorem val_gammaWTildeK (k : ℕ) (p : ↥(wTildeK k)) : (gammaWTildeK k p).1 = gammaMap p.1 := by rfl

/-- `rhoWPrime ∘ gammaWPrime = rhoWPrime`. -/
theorem rhoWPrime_comp_gammaWPrime : rhoWPrime ∘ gammaWPrime = rhoWPrime :=
  funext fun p ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_rhoWPrime, val_gammaWPrime, rhoMap_gammaMap]

/-- `rhoWTilde ∘ gammaWTilde = rhoWTilde`. -/
theorem rhoWTilde_comp_gammaWTilde : rhoWTilde ∘ gammaWTilde = rhoWTilde :=
  funext fun p ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_rhoWTilde, val_gammaWTilde, rhoMap_gammaMap]

/-- `rhoWTildeK k ∘ gammaWTildeK k = rhoWTildeK k`. -/
theorem rhoWTildeK_comp_gammaWTildeK (k : ℕ) : rhoWTildeK k ∘ gammaWTildeK k = rhoWTildeK k :=
  funext fun p ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_rhoWTildeK, val_gammaWTildeK, rhoMap_gammaMap]

/-- The involution $\Gamma$ as a deck transformation of `rhoWPrime`. -/
def gammaDeckWPrime : deck rhoWPrime :=
  ⟨gammaWPrime, deck.mem_iff.mpr rhoWPrime_comp_gammaWPrime⟩

/-- Definitional unfolding of `gammaDeckWPrime`. -/
theorem gammaDeckWPrime_def :
    gammaDeckWPrime = ⟨gammaWPrime, deck.mem_iff.mpr rhoWPrime_comp_gammaWPrime⟩ := by rfl

@[simp, grind =]
theorem coe_gammaDeckWPrime : (gammaDeckWPrime : ↥wPrime ≃ₜ ↥wPrime) = gammaWPrime := by rfl

/-- The involution $\Gamma$ as a deck transformation of `rhoWTilde`. -/
def gammaDeckWTilde : deck rhoWTilde :=
  ⟨gammaWTilde, deck.mem_iff.mpr rhoWTilde_comp_gammaWTilde⟩

/-- Definitional unfolding of `gammaDeckWTilde`. -/
theorem gammaDeckWTilde_def :
    gammaDeckWTilde = ⟨gammaWTilde, deck.mem_iff.mpr rhoWTilde_comp_gammaWTilde⟩ := by rfl

@[simp, grind =]
theorem coe_gammaDeckWTilde : (gammaDeckWTilde : ↥wTilde ≃ₜ ↥wTilde) = gammaWTilde := by rfl

/-- The involution $\Gamma$ as a deck transformation of `rhoWTildeK k`. -/
def gammaDeckWTildeK (k : ℕ) : deck (rhoWTildeK k) :=
  ⟨gammaWTildeK k, deck.mem_iff.mpr (rhoWTildeK_comp_gammaWTildeK k)⟩

/-- Definitional unfolding of `gammaDeckWTildeK`. -/
theorem gammaDeckWTildeK_def (k : ℕ) :
    gammaDeckWTildeK k = ⟨gammaWTildeK k, deck.mem_iff.mpr (rhoWTildeK_comp_gammaWTildeK k)⟩ := by
  rfl

@[simp, grind =]
theorem coe_gammaDeckWTildeK (k : ℕ) :
    (gammaDeckWTildeK k : ↥(wTildeK k) ≃ₜ ↥(wTildeK k)) = gammaWTildeK k := by rfl

/-- `gammaDeckWPrime` equals the canonical sheet swap of `isDoubleCover_rhoWPrime`. -/
theorem gammaDeckWPrime_eq_sheetSwap : gammaDeckWPrime = isDoubleCover_rhoWPrime.sheetSwap := by
  refine Subtype.ext (Homeomorph.ext fun p ↦ ?_)
  have hproj : rhoWPrime (gammaWPrime p) = rhoWPrime p := congrFun rhoWPrime_comp_gammaWPrime p
  have hne : gammaWPrime p ≠ p := fun h ↦
    gammaMap_ne_self (mem_wPrime_iff.mp p.2) (congrArg Subtype.val h)
  exact (isDoubleCover_rhoWPrime.eq_or_eq_sheetSwap_of_proj_eq hproj).resolve_left hne

/-- `gammaDeckWTilde` equals the canonical sheet swap of `isDoubleCover_rhoWTilde`. -/
theorem gammaDeckWTilde_eq_sheetSwap : gammaDeckWTilde = isDoubleCover_rhoWTilde.sheetSwap := by
  refine Subtype.ext (Homeomorph.ext fun p ↦ ?_)
  have hproj : rhoWTilde (gammaWTilde p) = rhoWTilde p := congrFun rhoWTilde_comp_gammaWTilde p
  have hne : gammaWTilde p ≠ p := fun h ↦
    gammaMap_ne_self (mem_wTilde_iff.mp p.2).1 (congrArg Subtype.val h)
  exact (isDoubleCover_rhoWTilde.eq_or_eq_sheetSwap_of_proj_eq hproj).resolve_left hne

/-- `gammaDeckWTildeK k` equals the canonical sheet swap of `isDoubleCover_rhoWTildeK k`. -/
theorem gammaDeckWTildeK_eq_sheetSwap (k : ℕ) :
    gammaDeckWTildeK k = (isDoubleCover_rhoWTildeK k).sheetSwap := by
  refine Subtype.ext (Homeomorph.ext fun p ↦ ?_)
  have hproj : rhoWTildeK k (gammaWTildeK k p) = rhoWTildeK k p :=
    congrFun (rhoWTildeK_comp_gammaWTildeK k) p
  have hne : gammaWTildeK k p ≠ p := fun h ↦
    gammaMap_ne_self (mem_wTildeK_iff.mp p.2).1 (congrArg Subtype.val h)
  exact ((isDoubleCover_rhoWTildeK k).eq_or_eq_sheetSwap_of_proj_eq hproj).resolve_left hne

private lemma preconnectedSpace_omegaPrime : PreconnectedSpace ↥omegaPrime :=
  let _ : PathConnectedSpace ↥omegaPrime :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_omegaPrime
  inferInstance

/-- The deck transformation group of `rhoWPrime` is `{1, gammaDeckWPrime}`. -/
theorem deck_rhoWPrime_eq_pair (φ : deck rhoWPrime) : φ = 1 ∨ φ = gammaDeckWPrime := by
  have _ : PreconnectedSpace ↥omegaPrime := preconnectedSpace_omegaPrime
  rw [gammaDeckWPrime_eq_sheetSwap]
  exact isDoubleCover_rhoWPrime.deck_eq_pair_of_preconnectedSpace φ

/-- The deck transformation group of `rhoWTilde` is `{1, gammaDeckWTilde}`. -/
theorem deck_rhoWTilde_eq_pair (φ : deck rhoWTilde) : φ = 1 ∨ φ = gammaDeckWTilde := by
  have _ : PreconnectedSpace ↥omegaTilde := preconnectedSpace_omegaTilde
  rw [gammaDeckWTilde_eq_sheetSwap]
  exact isDoubleCover_rhoWTilde.deck_eq_pair_of_preconnectedSpace φ

/-- For `1 ≤ k`, the deck transformation group of `rhoWTildeK k` is `{1, gammaDeckWTildeK k}`. -/
theorem deck_rhoWTildeK_eq_pair {k : ℕ} (hk : 1 ≤ k) (φ : deck (rhoWTildeK k)) :
    φ = 1 ∨ φ = gammaDeckWTildeK k := by
  have _ : PreconnectedSpace ↥(omegaTildeK k) := preconnectedSpace_omegaTildeK hk
  rw [gammaDeckWTildeK_eq_sheetSwap k]
  exact (isDoubleCover_rhoWTildeK k).deck_eq_pair_of_preconnectedSpace φ

/-- Group isomorphism $\mathrm{Aut}_{\rho} \cong \mathbb{Z}_2$ on `wPrime`. -/
noncomputable def deck_rhoWPrime_mulEquiv : deck rhoWPrime ≃* Multiplicative (ZMod 2) :=
  let _ : PreconnectedSpace ↥omegaPrime := preconnectedSpace_omegaPrime
  let _ : Nonempty ↥omegaPrime := isPathConnected_omegaPrime.nonempty.to_subtype
  isDoubleCover_rhoWPrime.deckMulEquivOfPreconnectedSpace.symm

/-- Group isomorphism $\mathrm{Aut}_{\rho} \cong \mathbb{Z}_2$ on `wTilde`. -/
noncomputable def deck_rhoWTilde_mulEquiv : deck rhoWTilde ≃* Multiplicative (ZMod 2) :=
  let _ : PreconnectedSpace ↥omegaTilde := preconnectedSpace_omegaTilde
  let _ : Nonempty ↥omegaTilde := isPathConnected_omegaTilde.nonempty.to_subtype
  isDoubleCover_rhoWTilde.deckMulEquivOfPreconnectedSpace.symm

/-- Group isomorphism $\mathrm{Aut}_{\rho} \cong \mathbb{Z}_2$ on `wTildeK k` for `1 ≤ k`. -/
noncomputable def deck_rhoWTildeK_mulEquiv {k : ℕ} (hk : 1 ≤ k) :
    deck (rhoWTildeK k) ≃* Multiplicative (ZMod 2) :=
  let _ : PreconnectedSpace ↥(omegaTildeK k) := preconnectedSpace_omegaTildeK hk
  let _ : Nonempty ↥(omegaTildeK k) := (isPathConnected_omegaTildeK hk).nonempty.to_subtype
  (isDoubleCover_rhoWTildeK k).deckMulEquivOfPreconnectedSpace.symm

end GammaInvolution

/-! ### 2. Actions $\xi \mathrm{Id}$ and $A_\eta$ on $\mathbb{C}^2 \times \mathcal{S}$ -/

section RotAction

/-- The linear action $u \mapsto \xi A_\eta u$ on $\mathbb{C}^2$. -/
noncomputable def rotActionC2 (ξ η : ℂ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ξ • (rotMat η).mulVec u

/-- Definitional unfolding of `rotActionC2`. -/
theorem rotActionC2_def (ξ η : ℂ) (u : Fin 2 → ℂ) :
    rotActionC2 ξ η u = ξ • (rotMat η).mulVec u := by rfl

@[simp, grind =]
theorem rotActionC2_zero_coord (ξ η : ℂ) (u : Fin 2 → ℂ) :
    rotActionC2 ξ η u 0 = ξ * ((η.re : ℂ) * u 0 - (η.im : ℂ) * u 1) := by
  simp [rotActionC2_def, rotMat_mulVec_zero]

@[simp, grind =]
theorem rotActionC2_one_coord (ξ η : ℂ) (u : Fin 2 → ℂ) :
    rotActionC2 ξ η u 1 = ξ * ((η.im : ℂ) * u 0 + (η.re : ℂ) * u 1) := by
  simp [rotActionC2_def, rotMat_mulVec_one]

/-- Identity law for `rotActionC2`. -/
@[simp]
theorem rotActionC2_one_one (u : Fin 2 → ℂ) : rotActionC2 1 1 u = u := by
  simp [rotActionC2_def]

/-- Composition law for `rotActionC2`:
$(\xi_1 A_{\eta_1})(\xi_2 A_{\eta_2}) u = (\xi_1 \xi_2) A_{\eta_1 \eta_2} u$. -/
theorem rotActionC2_comp (ξ₁ η₁ ξ₂ η₂ : ℂ) (u : Fin 2 → ℂ) :
    rotActionC2 ξ₁ η₁ (rotActionC2 ξ₂ η₂ u) = rotActionC2 (ξ₁ * ξ₂) (η₁ * η₂) u := by
  simp only [rotActionC2_def, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, rotMat_mul]

/-- `rotActionC2 ξ η` is continuous. -/
@[fun_prop]
theorem continuous_rotActionC2 (ξ η : ℂ) : Continuous (rotActionC2 ξ η) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous (fun u : Fin 2 → ℂ ↦ rotActionC2 ξ η u 0)
    simp_rw [rotActionC2_zero_coord]
    exact continuous_const.mul
      ((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1)))
  · change Continuous (fun u : Fin 2 → ℂ ↦ rotActionC2 ξ η u 1)
    simp_rw [rotActionC2_one_coord]
    exact continuous_const.mul
      ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))

/-- The action $((u_0, u_1), s) \mapsto (\xi A_\eta (u_0, u_1), s)$ on
$\mathbb{C}^2 \times \mathcal{S}$. -/
noncomputable def rotActionW (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (Fin 2 → ℂ) × ↥complexUnitSphere :=
  (rotActionC2 ξ η p.1, p.2)

/-- Definitional unfolding of `rotActionW`. -/
theorem rotActionW_def (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rotActionW ξ η p = (rotActionC2 ξ η p.1, p.2) := by rfl

@[simp, grind =]
theorem rotActionW_fst (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (rotActionW ξ η p).1 = rotActionC2 ξ η p.1 := by rfl

@[simp, grind =]
theorem rotActionW_snd (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    (rotActionW ξ η p).2 = p.2 := by rfl

/-- Identity law for `rotActionW`. -/
@[simp]
theorem rotActionW_one_one (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rotActionW 1 1 p = p :=
  Prod.ext (rotActionC2_one_one p.1) rfl

/-- Composition law for `rotActionW`. -/
theorem rotActionW_comp (ξ₁ η₁ ξ₂ η₂ : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rotActionW ξ₁ η₁ (rotActionW ξ₂ η₂ p) = rotActionW (ξ₁ * ξ₂) (η₁ * η₂) p :=
  Prod.ext (rotActionC2_comp ξ₁ η₁ ξ₂ η₂ p.1) rfl

/-- `rotActionW ξ η` is continuous. -/
@[fun_prop]
theorem continuous_rotActionW (ξ η : ℂ) : Continuous (rotActionW ξ η) :=
  ((continuous_rotActionC2 ξ η).comp continuous_fst).prodMk continuous_snd

private lemma sMapC2_linear_add_I (k : ℕ) (w : Fin 2 → ℂ) :
    (w 0 + Complex.I * w 1) ^ k = sMapC2 k w 0 + Complex.I * sMapC2 k w 1 := by
  have hv : (Complex.I * w 1) ^ 2 = -algebraMap ℂ ℂ (w 1 ^ 2) := by
    simp [mul_pow, Complex.I_sq]
  have h := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := w 0) hv k
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, sMapC2_zero_coord, sMapC2_one_coord]
  ring

private lemma sMapC2_linear_sub_I (k : ℕ) (w : Fin 2 → ℂ) :
    (w 0 - Complex.I * w 1) ^ k = sMapC2 k w 0 - Complex.I * sMapC2 k w 1 := by
  have hv : (-(Complex.I * w 1)) ^ 2 = -algebraMap ℂ ℂ (w 1 ^ 2) := by
    simp [mul_pow, Complex.I_sq]
  have h := add_pow_eq_p0Poly_add_p1Poly_mul (R := ℂ) (A := ℂ) (x := w 0) hv k
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← sub_eq_add_neg] at h
  rw [h, sMapC2_zero_coord, sMapC2_one_coord]
  ring

private lemma rotMat_mulVec_complex_linear_conj (z : ℂ) (u : Fin 2 → ℂ) :
    (rotMat z).mulVec u 0 - Complex.I * (rotMat z).mulVec u 1 =
      star z * (u 0 - Complex.I * u 1) := by
  rw [rotMat_mulVec_zero, rotMat_mulVec_one]
  have hstar : star z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hstar]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Key invariance lemma: if `ξ ^ k * η ^ k = 1` and `ξ ^ k * (star η) ^ k = 1`, then
`sMapC2 k (rotActionC2 ξ η u) = sMapC2 k u`. -/
theorem sMapC2_rotActionC2 {k : ℕ} {ξ η : ℂ}
    (h1 : ξ ^ k * η ^ k = 1) (h2 : ξ ^ k * (star η) ^ k = 1) (u : Fin 2 → ℂ) :
    sMapC2 k (rotActionC2 ξ η u) = sMapC2 k u := by
  have hadd : sMapC2 k (rotActionC2 ξ η u) 0 + Complex.I * sMapC2 k (rotActionC2 ξ η u) 1 =
      sMapC2 k u 0 + Complex.I * sMapC2 k u 1 := by
    rw [← sMapC2_linear_add_I, ← sMapC2_linear_add_I]
    have hl : rotActionC2 ξ η u 0 + Complex.I * rotActionC2 ξ η u 1 =
        (ξ * η) * (u 0 + Complex.I * u 1) := by
      have hm := rotMat_mulVec_complex_linear η u
      simp only [rotActionC2_def, Pi.smul_apply, smul_eq_mul]
      linear_combination ξ * hm
    rw [hl, mul_pow, mul_pow, h1, one_mul]
  have hsub : sMapC2 k (rotActionC2 ξ η u) 0 - Complex.I * sMapC2 k (rotActionC2 ξ η u) 1 =
      sMapC2 k u 0 - Complex.I * sMapC2 k u 1 := by
    rw [← sMapC2_linear_sub_I, ← sMapC2_linear_sub_I]
    have hl : rotActionC2 ξ η u 0 - Complex.I * rotActionC2 ξ η u 1 =
        (ξ * star η) * (u 0 - Complex.I * u 1) := by
      have hm := rotMat_mulVec_complex_linear_conj η u
      simp only [rotActionC2_def, Pi.smul_apply, smul_eq_mul]
      linear_combination ξ * hm
    rw [hl, mul_pow, mul_pow, h2, one_mul]
  ext i
  fin_cases i
  · have h20 : (2 : ℂ) * (sMapC2 k (rotActionC2 ξ η u) 0 - sMapC2 k u 0) = 0 := by
      linear_combination hadd + hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp h20).resolve_left two_ne_zero)
  · have h21 : (2 * Complex.I) * (sMapC2 k (rotActionC2 ξ η u) 1 - sMapC2 k u 1) = 0 := by
      linear_combination hadd - hsub
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp h21).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))

private lemma pow_eq_one_of_same_sign {k : ℕ} {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    ξ ^ k * η ^ k = 1 ∧ ξ ^ k * (star η) ^ k = 1 := by
  rcases h with ⟨hξ, hη⟩ | ⟨hξ, hη⟩
  · refine ⟨by rw [hξ, hη, one_mul], ?_⟩
    rw [hξ, ← star_pow, hη, star_one, one_mul]
  · refine ⟨by rw [hξ, hη]; norm_num, ?_⟩
    rw [hξ, ← star_pow, hη, star_neg, star_one]; norm_num

private lemma norm_eq_one_of_pow_eq_pm_one {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ^ k = 1 ∨ z ^ k = -1) : ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ k = 1 := by
    rw [← norm_pow]
    rcases hz with h | h <;> simp [h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hk)).mp hpow

private lemma ne_zero_of_pow_eq_pm_one {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ^ k = 1 ∨ z ^ k = -1) : z ≠ 0 := by
  intro h0
  have hn := norm_eq_one_of_pow_eq_pm_one hk hz
  simp [h0] at hn

/-- Closure of the condition `(ξ^k = 1 ∧ η^k = 1) ∨ (ξ^k = -1 ∧ η^k = -1)` under inversion. -/
theorem same_sign_inv {k : ℕ} {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    (ξ⁻¹ ^ k = 1 ∧ η⁻¹ ^ k = 1) ∨ (ξ⁻¹ ^ k = -1 ∧ η⁻¹ ^ k = -1) := by
  rcases h with ⟨hξ, hη⟩ | ⟨hξ, hη⟩
  · left; simp [inv_pow, hξ, hη]
  · right; simp [inv_pow, hξ, hη]

/-- Closure of the condition `(ξ^k = 1 ∧ η^k = 1) ∨ (ξ^k = -1 ∧ η^k = -1)` under
multiplication. -/
theorem same_sign_mul {k : ℕ} {ξ₁ η₁ ξ₂ η₂ : ℂ}
    (h₁ : (ξ₁ ^ k = 1 ∧ η₁ ^ k = 1) ∨ (ξ₁ ^ k = -1 ∧ η₁ ^ k = -1))
    (h₂ : (ξ₂ ^ k = 1 ∧ η₂ ^ k = 1) ∨ (ξ₂ ^ k = -1 ∧ η₂ ^ k = -1)) :
    ((ξ₁ * ξ₂) ^ k = 1 ∧ (η₁ * η₂) ^ k = 1) ∨ ((ξ₁ * ξ₂) ^ k = -1 ∧ (η₁ * η₂) ^ k = -1) := by
  rcases h₁ with ⟨hξ₁, hη₁⟩ | ⟨hξ₁, hη₁⟩ <;> rcases h₂ with ⟨hξ₂, hη₂⟩ | ⟨hξ₂, hη₂⟩
  · left; simp [mul_pow, hξ₁, hη₁, hξ₂, hη₂]
  · right; simp [mul_pow, hξ₁, hη₁, hξ₂, hη₂]
  · right; simp [mul_pow, hξ₁, hη₁, hξ₂, hη₂]
  · left; simp [mul_pow, hξ₁, hη₁, hξ₂, hη₂]

/-- Closure of the condition `(ξ^k = 1 ∧ η^k = 1) ∨ (ξ^k = -1 ∧ η^k = -1)` under natural powers. -/
theorem same_sign_pow {k : ℕ} {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) (m : ℕ) :
    ((ξ ^ m) ^ k = 1 ∧ (η ^ m) ^ k = 1) ∨ ((ξ ^ m) ^ k = -1 ∧ (η ^ m) ^ k = -1) := by
  induction m with
  | zero => left; simp
  | succ m ih =>
    simpa only [pow_succ] using same_sign_mul ih h

/-- `sMap k` is invariant under `rotActionW ξ η` whenever `ξ^k = η^k = ±1`. -/
theorem sMap_rotActionW {k : ℕ} {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1))
    (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    sMap k (rotActionW ξ η p) = sMap k p := by
  obtain ⟨h1, h2⟩ := pow_eq_one_of_same_sign h
  apply Prod.ext
  · rw [sMap_fst, sMap_fst, rotActionW_fst]
    exact sMapC2_rotActionC2 h1 h2 p.1
  · simp [sMap_snd, rotActionW_snd]

/-- `rotActionW ξ η` preserves `wTildeK k` whenever `1 ≤ k` and `ξ^k = η^k = ±1`. -/
theorem rotActionW_mem_wTildeK_iff {k : ℕ} (hk : 1 ≤ k) {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1))
    {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    rotActionW ξ η p ∈ wTildeK k ↔ p ∈ wTildeK k := by
  rw [← sMap_preimage_wTilde hk, mem_preimage, mem_preimage, sMap_rotActionW h]

/-- Homeomorphism of `↥(wTildeK k)` induced by `rotActionW ξ η` when `ξ^k = η^k = ±1`. -/
noncomputable def rotActionHomeomorphWTildeK {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    ↥(wTildeK k) ≃ₜ ↥(wTildeK k) where
  toFun p := ⟨rotActionW ξ η p.1, (rotActionW_mem_wTildeK_iff hk h).mpr p.2⟩
  invFun p := ⟨rotActionW ξ⁻¹ η⁻¹ p.1, (rotActionW_mem_wTildeK_iff hk (same_sign_inv h)).mpr p.2⟩
  left_inv p := by
    have hξ : ξ ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h.imp And.left And.left)
    have hη : η ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h.imp And.right And.right)
    apply Subtype.ext
    dsimp only
    rw [rotActionW_comp, inv_mul_cancel₀ hξ, inv_mul_cancel₀ hη, rotActionW_one_one]
  right_inv p := by
    have hξ : ξ ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h.imp And.left And.left)
    have hη : η ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h.imp And.right And.right)
    apply Subtype.ext
    dsimp only
    rw [rotActionW_comp, mul_inv_cancel₀ hξ, mul_inv_cancel₀ hη, rotActionW_one_one]
  continuous_toFun := ((continuous_rotActionW ξ η).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_rotActionW ξ⁻¹ η⁻¹).comp continuous_subtype_val).subtype_mk _

/-- Definitional unfolding of `rotActionHomeomorphWTildeK`. -/
theorem rotActionHomeomorphWTildeK_def {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) (p : ↥(wTildeK k)) :
    rotActionHomeomorphWTildeK hk ξ η h p =
      ⟨rotActionW ξ η p.1, (rotActionW_mem_wTildeK_iff hk h).mpr p.2⟩ := by rfl

@[simp, grind =]
theorem val_rotActionHomeomorphWTildeK {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) (p : ↥(wTildeK k)) :
    (rotActionHomeomorphWTildeK hk ξ η h p).1 = rotActionW ξ η p.1 := by rfl

/-- `sMapWTildeK k hk ∘ rotActionHomeomorphWTildeK hk ξ η h = sMapWTildeK k hk`. -/
theorem sMapWTildeK_comp_rotActionHomeomorphWTildeK {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    sMapWTildeK k hk ∘ rotActionHomeomorphWTildeK hk ξ η h = sMapWTildeK k hk :=
  funext fun p ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_sMapWTildeK, val_rotActionHomeomorphWTildeK,
      sMap_rotActionW h]

/-- Deck transformation of `sMapWTildeK k hk` induced by `rotActionW ξ η` when `ξ^k = η^k = ±1`. -/
noncomputable def rotActionDeckSMap {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    deck (sMapWTildeK k hk) :=
  ⟨rotActionHomeomorphWTildeK hk ξ η h,
    deck.mem_iff.mpr (sMapWTildeK_comp_rotActionHomeomorphWTildeK hk ξ η h)⟩

/-- Definitional unfolding of `rotActionDeckSMap`. -/
theorem rotActionDeckSMap_def {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    rotActionDeckSMap hk ξ η h =
      ⟨rotActionHomeomorphWTildeK hk ξ η h,
        deck.mem_iff.mpr (sMapWTildeK_comp_rotActionHomeomorphWTildeK hk ξ η h)⟩ := by rfl

@[simp, grind =]
theorem val_rotActionDeckSMap {k : ℕ} (hk : 1 ≤ k) (ξ η : ℂ)
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) (p : ↥(wTildeK k)) :
    ((rotActionDeckSMap hk ξ η h).1 p).1 = rotActionW ξ η p.1 := by rfl

/-- `rotActionDeckSMap hk 1 1 _ = 1`. -/
@[simp]
theorem rotActionDeckSMap_one {k : ℕ} (hk : 1 ≤ k)
    (h : ((1 : ℂ) ^ k = 1 ∧ (1 : ℂ) ^ k = 1) ∨ ((1 : ℂ) ^ k = -1 ∧ (1 : ℂ) ^ k = -1)) :
    rotActionDeckSMap hk 1 1 h = 1 :=
  Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext (rotActionW_one_one p.1))

/-- Multiplication law for `rotActionDeckSMap`. -/
theorem rotActionDeckSMap_mul {k : ℕ} (hk : 1 ≤ k) {ξ₁ η₁ ξ₂ η₂ : ℂ}
    (h₁ : (ξ₁ ^ k = 1 ∧ η₁ ^ k = 1) ∨ (ξ₁ ^ k = -1 ∧ η₁ ^ k = -1))
    (h₂ : (ξ₂ ^ k = 1 ∧ η₂ ^ k = 1) ∨ (ξ₂ ^ k = -1 ∧ η₂ ^ k = -1)) :
    rotActionDeckSMap hk ξ₁ η₁ h₁ * rotActionDeckSMap hk ξ₂ η₂ h₂ =
      rotActionDeckSMap hk (ξ₁ * ξ₂) (η₁ * η₂) (same_sign_mul h₁ h₂) :=
  Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext (rotActionW_comp ξ₁ η₁ ξ₂ η₂ p.1))

/-- Commutativity of `rotActionDeckSMap`. -/
theorem rotActionDeckSMap_mul_comm {k : ℕ} (hk : 1 ≤ k) {ξ₁ η₁ ξ₂ η₂ : ℂ}
    (h₁ : (ξ₁ ^ k = 1 ∧ η₁ ^ k = 1) ∨ (ξ₁ ^ k = -1 ∧ η₁ ^ k = -1))
    (h₂ : (ξ₂ ^ k = 1 ∧ η₂ ^ k = 1) ∨ (ξ₂ ^ k = -1 ∧ η₂ ^ k = -1)) :
    rotActionDeckSMap hk ξ₁ η₁ h₁ * rotActionDeckSMap hk ξ₂ η₂ h₂ =
      rotActionDeckSMap hk ξ₂ η₂ h₂ * rotActionDeckSMap hk ξ₁ η₁ h₁ := by
  rw [rotActionDeckSMap_mul, rotActionDeckSMap_mul]
  refine Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)
  simp only [val_rotActionDeckSMap, mul_comm ξ₁ ξ₂, mul_comm η₁ η₂]

/-- Power law for `rotActionDeckSMap`. -/
theorem rotActionDeckSMap_pow {k : ℕ} (hk : 1 ≤ k) {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) (m : ℕ) :
    (rotActionDeckSMap hk ξ η h) ^ m =
      rotActionDeckSMap hk (ξ ^ m) (η ^ m) (same_sign_pow h m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact (rotActionDeckSMap_one hk _).symm
  | succ m ih =>
    rw [pow_succ, ih, rotActionDeckSMap_mul]
    refine Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)
    simp only [val_rotActionDeckSMap, ← pow_succ]

/-- Kernel characterization on $\mathbb{C}^2$: for `‖η‖ = 1`, `ξ A_η = Id` iff
`(ξ, η) = (1, 1)` or `(ξ, η) = (-1, -1)`. -/
theorem rotActionC2_eq_id_iff {ξ η : ℂ} (hη : ‖η‖ = 1) :
    (∀ u : Fin 2 → ℂ, rotActionC2 ξ η u = u) ↔ (ξ = 1 ∧ η = 1) ∨ (ξ = -1 ∧ η = -1) := by
  constructor
  · intro hid
    have he0 := hid ![1, 0]
    have h00 : ξ * (η.re : ℂ) = 1 := by
      have h := congrFun he0 0
      simpa [rotActionC2_zero_coord] using h
    have h10 : ξ * (η.im : ℂ) = 0 := by
      have h := congrFun he0 1
      simpa [rotActionC2_one_coord] using h
    have hns : Complex.normSq η = 1 := by
      rw [Complex.normSq_eq_norm_sq, hη, one_pow]
    have hdet : ξ ^ 2 = 1 := by
      have hreim : (η.re : ℂ) ^ 2 + (η.im : ℂ) ^ 2 = 1 := by
        have h' := congrArg Complex.ofReal hns
        simpa [Complex.normSq_apply, sq] using h'
      calc ξ ^ 2 = ξ ^ 2 * ((η.re : ℂ) ^ 2 + (η.im : ℂ) ^ 2) := by rw [hreim, mul_one]
        _ = (ξ * (η.re : ℂ)) ^ 2 + (ξ * (η.im : ℂ)) ^ 2 := by ring
        _ = 1 := by rw [h00, h10]; ring
    rcases sq_eq_one_iff.mp hdet with rfl | rfl
    · left
      refine ⟨rfl, Complex.ext ?_ ?_⟩
      · simpa using h00
      · simpa using h10
    · right
      refine ⟨rfl, Complex.ext ?_ ?_⟩
      · have hre : -(η.re : ℂ) = 1 := by simpa using h00
        have hre' : (η.re : ℂ) = ((-1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_neg, Complex.ofReal_one]
          linear_combination -hre
        simpa using Complex.ofReal_injective hre'
      · have him : -(η.im : ℂ) = 0 := by simpa using h10
        simpa using neg_eq_zero.mp him
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) u
    · exact rotActionC2_one_one u
    · rw [rotActionC2_def, rotMat_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul,
        neg_neg]

private lemma rotActionC2_eq_id_of_eq_on_wTildeK {k : ℕ} (hk : 1 ≤ k) {ξ η : ℂ}
    (h : ∀ p : ↥(wTildeK k), rotActionC2 ξ η p.1.1 = p.1.1) :
    ∀ u : Fin 2 → ℂ, rotActionC2 ξ η u = u := by
  obtain ⟨⟨u₀, s₀⟩, hp₀⟩ := (isPathConnected_wTildeK hk).nonempty
  have hopen : IsOpen {u : Fin 2 → ℂ | (u, s₀) ∈ wTildeK k} :=
    (isOpen_wTildeK k).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen u₀ hp₀
  have hlin : ∀ (a b : Fin 2 → ℂ),
      rotActionC2 ξ η (a + b) = rotActionC2 ξ η a + rotActionC2 ξ η b :=
    fun a b ↦ by simp only [rotActionC2_def, Matrix.mulVec_add, smul_add]
  have hsmul : ∀ (c : ℂ) (a : Fin 2 → ℂ), rotActionC2 ξ η (c • a) = c • rotActionC2 ξ η a :=
    fun c a ↦ by simp only [rotActionC2_def, Matrix.mulVec_smul, smul_comm ξ c]
  have hfix_u₀ : rotActionC2 ξ η u₀ = u₀ := h ⟨(u₀, s₀), hp₀⟩
  intro u
  by_cases hu : u = 0
  · subst hu; simp [rotActionC2_def]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let c : ℝ := r / (2 * ‖u‖)
    have hc_pos : 0 < c := by positivity
    have hmem : u₀ + (c : ℂ) • u ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      dsimp only [c]
      have hmul : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hnorm_pos.ne']
      rw [hmul]
      linarith
    have hfix_sum : rotActionC2 ξ η (u₀ + (c : ℂ) • u) = u₀ + (c : ℂ) • u :=
      h ⟨(u₀ + (c : ℂ) • u, s₀), hr_ball hmem⟩
    rw [hlin, hfix_u₀, hsmul] at hfix_sum
    have hsc : (c : ℂ) • rotActionC2 ξ η u = (c : ℂ) • u := add_left_cancel hfix_sum
    exact smul_right_injective (Fin 2 → ℂ) (Complex.ofReal_ne_zero.mpr hc_pos.ne') hsc

/-- Kernel characterization in `deck (sMapWTildeK k hk)`: `rotActionDeckSMap hk ξ η h = 1` iff
`(ξ, η) = (1, 1)` or `(ξ, η) = (-1, -1)`. -/
theorem rotActionDeckSMap_eq_one_iff {k : ℕ} (hk : 1 ≤ k) {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    rotActionDeckSMap hk ξ η h = 1 ↔ (ξ = 1 ∧ η = 1) ∨ (ξ = -1 ∧ η = -1) := by
  have hη : ‖η‖ = 1 := norm_eq_one_of_pow_eq_pm_one hk (h.imp And.right And.right)
  rw [← rotActionC2_eq_id_iff hη]
  constructor
  · intro h1
    refine rotActionC2_eq_id_of_eq_on_wTildeK hk fun p ↦ ?_
    have hp : (rotActionDeckSMap hk ξ η h).1 p = p := by rw [h1]; rfl
    exact congrArg (fun q : ↥(wTildeK k) ↦ q.1.1) hp
  · intro hid
    exact Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext (Prod.ext (hid p.1.1) rfl))

/-- Equality criterion for `rotActionDeckSMap`: two parameters give the same deck transformation
iff they are equal or opposite. -/
theorem rotActionDeckSMap_eq_iff {k : ℕ} (hk : 1 ≤ k) {ξ₁ η₁ ξ₂ η₂ : ℂ}
    (h₁ : (ξ₁ ^ k = 1 ∧ η₁ ^ k = 1) ∨ (ξ₁ ^ k = -1 ∧ η₁ ^ k = -1))
    (h₂ : (ξ₂ ^ k = 1 ∧ η₂ ^ k = 1) ∨ (ξ₂ ^ k = -1 ∧ η₂ ^ k = -1)) :
    rotActionDeckSMap hk ξ₁ η₁ h₁ = rotActionDeckSMap hk ξ₂ η₂ h₂ ↔
      (ξ₁ = ξ₂ ∧ η₁ = η₂) ∨ (ξ₁ = -ξ₂ ∧ η₁ = -η₂) := by
  have hξ₂ : ξ₂ ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h₂.imp And.left And.left)
  have hη₂ : η₂ ≠ 0 := ne_zero_of_pow_eq_pm_one hk (h₂.imp And.right And.right)
  have hinv : (rotActionDeckSMap hk ξ₂ η₂ h₂)⁻¹ =
      rotActionDeckSMap hk ξ₂⁻¹ η₂⁻¹ (same_sign_inv h₂) := by
    apply inv_eq_of_mul_eq_one_right
    rw [rotActionDeckSMap_mul]
    refine (Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)).trans
      (rotActionDeckSMap_one hk (Or.inl ⟨one_pow k, one_pow k⟩))
    simp only [val_rotActionDeckSMap, mul_inv_cancel₀ hξ₂, mul_inv_cancel₀ hη₂]
  rw [← mul_inv_eq_one, hinv, rotActionDeckSMap_mul, rotActionDeckSMap_eq_one_iff hk]
  simp only [mul_inv_eq_one₀ hξ₂, mul_inv_eq_iff_eq_mul₀ hξ₂, mul_inv_eq_one₀ hη₂,
    mul_inv_eq_iff_eq_mul₀ hη₂, neg_one_mul]

end RotAction

/-! ### 3. Cardinality bound, cyclic roots isomorphism, and unified group structure -/

section UnifiedDeckGroup

/-- For `1 ≤ k`, the group `rootsOfUnity k ℂ` is isomorphic to `Multiplicative (ZMod k)`. -/
noncomputable def rootsOfUnityMulEquivZMod {k : ℕ} (hk : 1 ≤ k) :
    rootsOfUnity k ℂ ≃* Multiplicative (ZMod k) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / k)) k :=
    Complex.isPrimitiveRoot_exp k (Nat.ne_of_gt hk)
  let ζu : ℂˣ := (hζ.isUnit (Nat.ne_of_gt hk)).unit
  have hζu : IsPrimitiveRoot ζu k := hζ.isUnit_unit (Nat.ne_of_gt hk)
  let e1 : Multiplicative (ZMod k) ≃* Subgroup.zpowers ζu :=
    AddEquiv.toMultiplicativeLeft hζu.zmodEquivZPowers
  let e2 : Subgroup.zpowers ζu ≃* rootsOfUnity k ℂ :=
    MulEquiv.subgroupCongr hζu.zpowers_eq
  exact (e1.trans e2).symm

/-- `deck (sMapWTildeK k hk)` is finite and has cardinality at most `k ^ 2`. -/
theorem finite_and_natCard_deck_sMap_le {k : ℕ} (hk : 1 ≤ k) :
    Finite (deck (sMapWTildeK k hk)) ∧ Nat.card (deck (sMapWTildeK k hk)) ≤ k ^ 2 := by
  obtain ⟨p₀, hp₀⟩ := (isPathConnected_wTildeK hk).nonempty
  let x₀ : ↥(wTildeK k) := ⟨p₀, hp₀⟩
  let y₀ : ↥wTilde := sMapWTildeK k hk x₀
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  have hinj :
      Injective (fun φ : deck (sMapWTildeK k hk) ↦ φ • (⟨x₀, rfl⟩ : sMapWTildeK k hk ⁻¹' {y₀})) :=
    TauCeti.Deck.orbitMap_injective (isCoveringMap_sMapWTildeK hk) ⟨x₀, rfl⟩
  have hcard_fib : Nat.card (sMapWTildeK k hk ⁻¹' {y₀}) = k ^ 2 :=
    natCard_fiber_sMapWTildeK hk y₀
  have hfin_fib : Finite (sMapWTildeK k hk ⁻¹' {y₀}) :=
    (Nat.card_pos_iff.mp (by rw [hcard_fib]; exact pow_pos hk 2)).2
  have hfin_deck : Finite (deck (sMapWTildeK k hk)) := Finite.of_injective _ hinj
  exact ⟨hfin_deck, hcard_fib ▸ Nat.card_le_card_of_injective _ hinj⟩

/-- `deck (sMapWTildeK k hk)` is finite for `1 ≤ k`. -/
theorem finite_deck_sMap {k : ℕ} (hk : 1 ≤ k) : Finite (deck (sMapWTildeK k hk)) :=
  (finite_and_natCard_deck_sMap_le hk).1

/-- `Nat.card (deck (sMapWTildeK k hk)) ≤ k ^ 2` for `1 ≤ k`. -/
theorem natCard_deck_sMap_le {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (deck (sMapWTildeK k hk)) ≤ k ^ 2 :=
  (finite_and_natCard_deck_sMap_le hk).2

/-- Any primitive `2k`-th root of unity in `ℂ` satisfies `μ ^ k = -1`. -/
theorem pow_eq_neg_one_of_isPrimitiveRoot_two_mul {k : ℕ} (hk : 1 ≤ k) {μ : ℂ}
    (hμ : IsPrimitiveRoot μ (2 * k)) : μ ^ k = -1 := by
  have h2 : IsPrimitiveRoot (μ ^ k) 2 := hμ.pow (by omega) (by ring)
  exact h2.eq_neg_one_of_two_right

private lemma pow_zmod_val_add {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    {g : G} (hg : g ^ k = 1) (a b : ZMod k) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) k
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

/-- The group homomorphism from `Multiplicative (ZMod k) × Multiplicative (ZMod k)` to
`deck (sMapWTildeK k hk)` generated by `μ² Id` and `μ A_μ`, where `μ = exp(2πi / (2k))`. -/
private noncomputable def canonicalDeckSMapHom {k : ℕ} (hk : 1 ≤ k) :
    Multiplicative (ZMod k) × Multiplicative (ZMod k) →* deck (sMapWTildeK k hk) := by
  let μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * k : ℕ))
  have hμ : IsPrimitiveRoot μ (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
  have hμk : μ ^ k = -1 := pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hμ
  have hμ2k : (μ ^ 2) ^ k = 1 := by rw [← pow_mul, mul_comm 2 k, pow_mul, hμk]; norm_num
  let g₁ : deck (sMapWTildeK k hk) := rotActionDeckSMap hk (μ ^ 2) 1 (Or.inl ⟨hμ2k, one_pow k⟩)
  let g₂ : deck (sMapWTildeK k hk) := rotActionDeckSMap hk μ μ (Or.inr ⟨hμk, hμk⟩)
  have hg₁_pow : g₁ ^ k = 1 := by
    dsimp only [g₁]
    rw [rotActionDeckSMap_pow, rotActionDeckSMap_eq_one_iff hk]
    exact Or.inl ⟨hμ2k, one_pow k⟩
  have hg₂_pow : g₂ ^ k = 1 := by
    dsimp only [g₂]
    rw [rotActionDeckSMap_pow, rotActionDeckSMap_eq_one_iff hk]
    exact Or.inr ⟨hμk, hμk⟩
  have hcomm : g₁ * g₂ = g₂ * g₁ := rotActionDeckSMap_mul_comm hk _ _
  refine
    { toFun := fun ab ↦ g₁ ^ (Multiplicative.toAdd ab.1).val * g₂ ^ (Multiplicative.toAdd ab.2).val
      map_one' := by
        have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
        simp
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
        rw [pow_zmod_val_add hk hg₁_pow, pow_zmod_val_add hk hg₂_pow]
        have hcomm_p : g₁ ^ (Multiplicative.toAdd y.1).val * g₂ ^ (Multiplicative.toAdd x.2).val =
            g₂ ^ (Multiplicative.toAdd x.2).val * g₁ ^ (Multiplicative.toAdd y.1).val :=
          (Commute.pow_right (Commute.pow_left hcomm _) _).eq
        calc g₁ ^ (Multiplicative.toAdd x.1).val * g₁ ^ (Multiplicative.toAdd y.1).val *
              (g₂ ^ (Multiplicative.toAdd x.2).val * g₂ ^ (Multiplicative.toAdd y.2).val)
            = g₁ ^ (Multiplicative.toAdd x.1).val *
                (g₁ ^ (Multiplicative.toAdd y.1).val * g₂ ^ (Multiplicative.toAdd x.2).val) *
                g₂ ^ (Multiplicative.toAdd y.2).val := by group
          _ = g₁ ^ (Multiplicative.toAdd x.1).val *
                (g₂ ^ (Multiplicative.toAdd x.2).val * g₁ ^ (Multiplicative.toAdd y.1).val) *
                g₂ ^ (Multiplicative.toAdd y.2).val := by rw [hcomm_p]
          _ = g₁ ^ (Multiplicative.toAdd x.1).val * g₂ ^ (Multiplicative.toAdd x.2).val *
                (g₁ ^ (Multiplicative.toAdd y.1).val * g₂ ^ (Multiplicative.toAdd y.2).val) := by
              group }

private lemma canonicalDeckSMapHom_apply_rotAction {k : ℕ} (hk : 1 ≤ k)
    (a b : Multiplicative (ZMod k)) :
    let μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * k : ℕ))
    let m₁ : ℕ := (Multiplicative.toAdd a).val
    let m₂ : ℕ := (Multiplicative.toAdd b).val
    ∃ h : ((μ ^ (2 * m₁ + m₂)) ^ k = 1 ∧ (μ ^ m₂) ^ k = 1) ∨
        ((μ ^ (2 * m₁ + m₂)) ^ k = -1 ∧ (μ ^ m₂) ^ k = -1),
      canonicalDeckSMapHom hk (a, b) = rotActionDeckSMap hk (μ ^ (2 * m₁ + m₂)) (μ ^ m₂) h := by
  let μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * k : ℕ))
  have hμ : IsPrimitiveRoot μ (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
  have hμk : μ ^ k = -1 := pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hμ
  have hμ2k : (μ ^ 2) ^ k = 1 := by rw [← pow_mul, mul_comm 2 k, pow_mul, hμk]; norm_num
  let m₁ : ℕ := (Multiplicative.toAdd a).val
  let m₂ : ℕ := (Multiplicative.toAdd b).val
  have hsame : ((μ ^ (2 * m₁ + m₂)) ^ k = 1 ∧ (μ ^ m₂) ^ k = 1) ∨
      ((μ ^ (2 * m₁ + m₂)) ^ k = -1 ∧ (μ ^ m₂) ^ k = -1) := by
    have h1 : (μ ^ (2 * m₁ + m₂)) ^ k = (-1 : ℂ) ^ m₂ := by
      rw [← pow_mul, mul_comm (2 * m₁ + m₂) k, pow_mul, hμk, pow_add, pow_mul,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    have h2 : (μ ^ m₂) ^ k = (-1 : ℂ) ^ m₂ := by
      rw [← pow_mul, mul_comm m₂ k, pow_mul, hμk]
    rcases Nat.even_or_odd m₂ with hev | hodd
    · left; rw [h1, h2, hev.neg_one_pow]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2, hodd.neg_one_pow]; exact ⟨rfl, rfl⟩
  refine ⟨hsame, ?_⟩
  change (rotActionDeckSMap hk (μ ^ 2) 1 (Or.inl ⟨hμ2k, one_pow k⟩)) ^ m₁ *
      (rotActionDeckSMap hk μ μ (Or.inr ⟨hμk, hμk⟩)) ^ m₂ =
    rotActionDeckSMap hk (μ ^ (2 * m₁ + m₂)) (μ ^ m₂) hsame
  rw [rotActionDeckSMap_pow, rotActionDeckSMap_pow, rotActionDeckSMap_mul]
  refine Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)
  simp only [val_rotActionDeckSMap, ← pow_mul, ← pow_add, one_pow, one_mul]

private lemma canonicalDeckSMapHom_bijective {k : ℕ} (hk : 1 ≤ k) :
    Bijective (canonicalDeckSMapHom hk) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let μ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * k : ℕ))
  have hμ : IsPrimitiveRoot μ (2 * k) := Complex.isPrimitiveRoot_exp (2 * k) (by omega)
  have hμk : μ ^ k = -1 := pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hμ
  have hinj : Injective (canonicalDeckSMapHom hk) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    obtain ⟨hsame, heq⟩ := canonicalDeckSMapHom_apply_rotAction hk a b
    rw [heq, rotActionDeckSMap_eq_one_iff hk] at hab
    have ha_lt : (Multiplicative.toAdd a).val < k := ZMod.val_lt _
    have hb_lt : (Multiplicative.toAdd b).val < k := ZMod.val_lt _
    rcases hab with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hdvd2 : 2 * k ∣ (Multiplicative.toAdd b).val := (hμ.pow_eq_one_iff_dvd _).mp h2
      have hb0 : (Multiplicative.toAdd b).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
      have h1' : μ ^ (2 * (Multiplicative.toAdd a).val) = 1 := by
        rw [hb0, add_zero] at h1
        exact h1
      have hdvd1 : 2 * k ∣ 2 * (Multiplicative.toAdd a).val := (hμ.pow_eq_one_iff_dvd _).mp h1'
      have hdvd1' : k ∣ (Multiplicative.toAdd a).val :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd1
      have ha0 : (Multiplicative.toAdd a).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd1' ha_lt
      ext
      · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp ha0)
      · exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hb0)
    · have hbk : μ ^ (Multiplicative.toAdd b).val = μ ^ k := h2.trans hμk.symm
      have heq_bk : (Multiplicative.toAdd b).val = k := hμ.pow_inj (by omega) (by omega) hbk
      omega
  have _ : Finite (deck (sMapWTildeK k hk)) := finite_deck_sMap hk
  have _ : Fintype (deck (sMapWTildeK k hk)) := Fintype.ofFinite _
  have hcard_dom : Fintype.card (Multiplicative (ZMod k) × Multiplicative (ZMod k)) = k ^ 2 := by
    simp [Fintype.card_prod, ZMod.card, sq]
  have hcard_le : Fintype.card (deck (sMapWTildeK k hk)) ≤ k ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_deck_sMap_le hk
  have hcard_ge : k ^ 2 ≤ Fintype.card (deck (sMapWTildeK k hk)) := by
    rw [← hcard_dom]; exact Fintype.card_le_of_injective _ hinj
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by omega⟩

/-- Explicit group isomorphism
$\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$ for all `1 ≤ k`. -/
noncomputable def deckSMapMulEquiv {k : ℕ} (hk : 1 ≤ k) :
    deck (sMapWTildeK k hk) ≃* Multiplicative (ZMod k) × Multiplicative (ZMod k) :=
  (MulEquiv.ofBijective (canonicalDeckSMapHom hk) (canonicalDeckSMapHom_bijective hk)).symm

/-- Existence of a group isomorphism
$\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$ for all `1 ≤ k`. -/
theorem deck_sMap_mulEquiv {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (deck (sMapWTildeK k hk) ≃* Multiplicative (ZMod k) × Multiplicative (ZMod k)) :=
  ⟨deckSMapMulEquiv hk⟩

/-- For all `1 ≤ k`, the deck transformation group of `sMapWTildeK k hk` has cardinality `k ^ 2`. -/
theorem natCard_deck_sMap {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (deck (sMapWTildeK k hk)) = k ^ 2 := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [Nat.card_congr (deckSMapMulEquiv hk).toEquiv, Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, ZMod.card, sq]

/-- Unified characterization for all `1 ≤ k`: every deck transformation of `sMapWTildeK k hk` is
given by `rotActionW ξ η` for some `ξ, η : ℂ` with `ξ^k = η^k = 1` or `ξ^k = η^k = -1`. -/
theorem exists_rotAction_of_mem_deck_sMap {k : ℕ} (hk : 1 ≤ k) (φ : deck (sMapWTildeK k hk)) :
    ∃ ξ η : ℂ, ((ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) ∧
      ∀ p : ↥(wTildeK k), (φ.1 p).1 = rotActionW ξ η p.1 := by
  obtain ⟨⟨a, b⟩, hab⟩ := (canonicalDeckSMapHom_bijective hk).2 φ
  obtain ⟨hsame, heq⟩ := canonicalDeckSMapHom_apply_rotAction hk a b
  refine ⟨_, _, hsame, fun p ↦ ?_⟩
  rw [← hab, heq, val_rotActionDeckSMap]

end UnifiedDeckGroup

/-! ### 4. Odd case: $\mathrm{Aut}_{\mathfrak{s}_k} = \{\xi A_\eta : \xi, \eta \in U_k\}$ -/

section OddCase

/-- The group homomorphism $U_k \times U_k \to \mathrm{Aut}_{\mathfrak{s}_k}$ sending
$(\xi, \eta) \mapsto \xi A_\eta$, defined for any `1 ≤ k`. -/
noncomputable def rootsDeckHom {k : ℕ} (hk : 1 ≤ k) :
    rootsOfUnity k ℂ × rootsOfUnity k ℂ →* deck (sMapWTildeK k hk) where
  toFun p :=
    rotActionDeckSMap hk ((p.1 : ℂˣ) : ℂ) ((p.2 : ℂˣ) : ℂ)
      (Or.inl ⟨(mem_rootsOfUnity' k p.1.1).mp p.1.2, (mem_rootsOfUnity' k p.2.1).mp p.2.2⟩)
  map_one' := by
    simpa only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, Units.val_one] using
      rotActionDeckSMap_one hk (Or.inl ⟨one_pow k, one_pow k⟩)
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Units.val_mul]
    exact (rotActionDeckSMap_mul hk _ _).symm

/-- Definitional unfolding of `rootsDeckHom`. -/
theorem rootsDeckHom_def {k : ℕ} (hk : 1 ≤ k) (p : rootsOfUnity k ℂ × rootsOfUnity k ℂ) :
    rootsDeckHom hk p =
      rotActionDeckSMap hk ((p.1 : ℂˣ) : ℂ) ((p.2 : ℂˣ) : ℂ)
        (Or.inl ⟨(mem_rootsOfUnity' k p.1.1).mp p.1.2, (mem_rootsOfUnity' k p.2.1).mp p.2.2⟩) := by
  rfl

@[simp, grind =]
theorem val_rootsDeckHom {k : ℕ} (hk : 1 ≤ k) (ξ η : rootsOfUnity k ℂ) (p : ↥(wTildeK k)) :
    ((rootsDeckHom hk (ξ, η)).1 p).1 = rotActionW ((ξ : ℂˣ) : ℂ) ((η : ℂˣ) : ℂ) p.1 := by rfl

/-- For odd `k`, the homomorphism $U_k \times U_k \to \mathrm{Aut}_{\mathfrak{s}_k}$ sending
$(\xi, \eta) \mapsto \xi A_\eta$. -/
noncomputable def oddDeckHom {k : ℕ} (hodd : Odd k) :
    rootsOfUnity k ℂ × rootsOfUnity k ℂ →* deck (sMapWTildeK k hodd.pos) :=
  rootsDeckHom hodd.pos

/-- Definitional unfolding of `oddDeckHom`. -/
theorem oddDeckHom_def {k : ℕ} (hodd : Odd k) :
    oddDeckHom hodd = rootsDeckHom hodd.pos := by rfl

@[simp, grind =]
theorem val_oddDeckHom {k : ℕ} (hodd : Odd k) (ξ η : rootsOfUnity k ℂ) (p : ↥(wTildeK k)) :
    ((oddDeckHom hodd (ξ, η)).1 p).1 = rotActionW ((ξ : ℂˣ) : ℂ) ((η : ℂˣ) : ℂ) p.1 := by rfl

/-- For odd `k`, `oddDeckHom hodd` is injective. -/
theorem oddDeckHom_injective {k : ℕ} (hodd : Odd k) : Injective (oddDeckHom hodd) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨ξ, η⟩ h
  rw [oddDeckHom_def, rootsDeckHom_def, rotActionDeckSMap_eq_one_iff hodd.pos] at h
  rcases h with ⟨hξ, hη⟩ | ⟨hξ, _⟩
  · exact Prod.ext (rootsOfUnity.coe_injective hξ) (rootsOfUnity.coe_injective hη)
  · exfalso
    have hpow : (((ξ : ℂˣ) : ℂ)) ^ k = 1 := (mem_rootsOfUnity' k ξ.1).mp ξ.2
    rw [hξ, hodd.neg_one_pow] at hpow
    norm_num at hpow

/-- For odd `k`, `oddDeckHom hodd` is bijective. -/
theorem oddDeckHom_bijective {k : ℕ} (hodd : Odd k) : Bijective (oddDeckHom hodd) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hodd.pos⟩
  have _ : Finite (deck (sMapWTildeK k hodd.pos)) := finite_deck_sMap hodd.pos
  have _ : Fintype (rootsOfUnity k ℂ) := Fintype.ofFinite _
  have _ : Fintype (deck (sMapWTildeK k hodd.pos)) := Fintype.ofFinite _
  have hinj := oddDeckHom_injective hodd
  have hcard_dom : Fintype.card (rootsOfUnity k ℂ × rootsOfUnity k ℂ) = k ^ 2 := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity k, sq]
  have hcard_cod : Fintype.card (deck (sMapWTildeK k hodd.pos)) = k ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_deck_sMap hodd.pos
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_dom.trans hcard_cod.symm⟩

/-- For odd `k`, every deck transformation of `sMapWTildeK k hodd.pos` has the form
`oddDeckHom hodd (ξ, η)` for some `ξ, η : rootsOfUnity k ℂ`. -/
theorem deck_sMap_odd_eq {k : ℕ} (hodd : Odd k) (φ : deck (sMapWTildeK k hodd.pos)) :
    ∃ ξ η : rootsOfUnity k ℂ, φ = oddDeckHom hodd (ξ, η) := by
  obtain ⟨⟨ξ, η⟩, h⟩ := (oddDeckHom_bijective hodd).2 φ
  exact ⟨ξ, η, h.symm⟩

/-- For odd `k`, group isomorphism
$\mathrm{Aut}_{\mathfrak{s}_k} \cong \mathbb{Z}_k \times \mathbb{Z}_k$ via `oddDeckHom`. -/
noncomputable def deck_sMap_odd_mulEquiv {k : ℕ} (hodd : Odd k) :
    deck (sMapWTildeK k hodd.pos) ≃* Multiplicative (ZMod k) × Multiplicative (ZMod k) :=
  (MulEquiv.ofBijective (oddDeckHom hodd) (oddDeckHom_bijective hodd)).symm.trans
    ((rootsOfUnityMulEquivZMod hodd.pos).prodCongr (rootsOfUnityMulEquivZMod hodd.pos))

end OddCase

/-! ### 5. Even case: kernel $\{(1, 1), (-1, -1)\}$ and coset decomposition -/

section EvenCase

/-- For `1 ≤ k`, the subgroup homomorphism $U_k \times U_k \to \mathrm{Aut}_{\mathfrak{s}_k}$. -/
noncomputable def evenSubgroupHom {k : ℕ} (hk : 1 ≤ k) :
    rootsOfUnity k ℂ × rootsOfUnity k ℂ →* deck (sMapWTildeK k hk) :=
  rootsDeckHom hk

/-- Definitional unfolding of `evenSubgroupHom`. -/
theorem evenSubgroupHom_def {k : ℕ} (hk : 1 ≤ k) :
    evenSubgroupHom hk = rootsDeckHom hk := by rfl

@[simp, grind =]
theorem val_evenSubgroupHom {k : ℕ} (hk : 1 ≤ k) (ξ η : rootsOfUnity k ℂ) (p : ↥(wTildeK k)) :
    ((evenSubgroupHom hk (ξ, η)).1 p).1 = rotActionW ((ξ : ℂˣ) : ℂ) ((η : ℂˣ) : ℂ) p.1 := by rfl

/-- The element `-1` in `rootsOfUnity k ℂ` when `k` is even and `1 ≤ k`. -/
noncomputable def negOneRootOfUnity {k : ℕ} (hk : 1 ≤ k) (heven : Even k) : rootsOfUnity k ℂ :=
  let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rootsOfUnity.mkOfPowEq (-1 : ℂ) heven.neg_one_pow

@[simp]
theorem coe_negOneRootOfUnity {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    ((negOneRootOfUnity hk heven : ℂˣ) : ℂ) = -1 := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact rootsOfUnity.coe_mkOfPowEq heven.neg_one_pow

/-- For even `k ≥ 1`, the kernel of `evenSubgroupHom hk : U_k × U_k →* Aut_{s_k}` is
`{(1, 1), (-1, -1)}`. -/
theorem ker_evenDeckHom {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    (MonoidHom.ker (evenSubgroupHom hk) : Set (rootsOfUnity k ℂ × rootsOfUnity k ℂ)) =
      {1, (negOneRootOfUnity hk heven, negOneRootOfUnity hk heven)} := by
  ext ⟨ξ, η⟩
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, mem_insert_iff, mem_singleton_iff,
    evenSubgroupHom_def, rootsDeckHom_def, rotActionDeckSMap_eq_one_iff hk]
  constructor
  · rintro (⟨hξ, hη⟩ | ⟨hξ, hη⟩)
    · left; exact Prod.ext (rootsOfUnity.coe_injective hξ) (rootsOfUnity.coe_injective hη)
    · right
      refine Prod.ext (rootsOfUnity.coe_injective ?_) (rootsOfUnity.coe_injective ?_)
      · change ((ξ : ℂˣ) : ℂ) = ((negOneRootOfUnity hk heven : ℂˣ) : ℂ)
        rw [hξ, coe_negOneRootOfUnity]
      · change ((η : ℂˣ) : ℂ) = ((negOneRootOfUnity hk heven : ℂˣ) : ℂ)
        rw [hη, coe_negOneRootOfUnity]
  · rintro (h | h)
    · left
      have h1 : ξ = 1 := congrArg Prod.fst h
      have h2 : η = 1 := congrArg Prod.snd h
      simp [h1, h2]
    · right
      have h1 : ξ = negOneRootOfUnity hk heven := congrArg Prod.fst h
      have h2 : η = negOneRootOfUnity hk heven := congrArg Prod.snd h
      simp [h1, h2]

/-- For even `k ≥ 1`, the kernel of `evenSubgroupHom hk` has cardinality `2`. -/
theorem natCard_ker_evenDeckHom {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    Nat.card (MonoidHom.ker (evenSubgroupHom hk)) = 2 := by
  have hne : (1 : rootsOfUnity k ℂ × rootsOfUnity k ℂ) ≠
      (negOneRootOfUnity hk heven, negOneRootOfUnity hk heven) := by
    intro h
    have h1 : (1 : ℂ) = -1 := by
      have hf := congrArg (fun p : rootsOfUnity k ℂ × rootsOfUnity k ℂ ↦ ((p.1 : ℂˣ) : ℂ)) h
      simpa using hf
    norm_num at h1
  have hcoe : Nat.card (MonoidHom.ker (evenSubgroupHom hk)) =
      Nat.card ((MonoidHom.ker (evenSubgroupHom hk) : Set (rootsOfUnity k ℂ × rootsOfUnity k ℂ))) :=
    rfl
  rw [hcoe, Nat.card_coe_set_eq, ker_evenDeckHom hk heven, Set.ncard_pair hne]

/-- For even `k ≥ 1`, the image of `evenSubgroupHom hk` has cardinality `k ^ 2 / 2` and index `2`
in `deck (sMapWTildeK k hk)`. -/
theorem natCard_range_and_index_evenSubgroupHom {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    Nat.card (MonoidHom.range (evenSubgroupHom hk)) = k ^ 2 / 2 ∧
      (MonoidHom.range (evenSubgroupHom hk)).index = 2 := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hker : Nat.card (MonoidHom.ker (evenSubgroupHom hk)) = 2 := natCard_ker_evenDeckHom hk heven
  have hdom : Nat.card (rootsOfUnity k ℂ × rootsOfUnity k ℂ) = k ^ 2 := by
    rw [Nat.card_prod, Complex.card_rootsOfUnity k, sq]
  have hquot_range : Nat.card (MonoidHom.range (evenSubgroupHom hk)) =
      Nat.card ((rootsOfUnity k ℂ × rootsOfUnity k ℂ) ⧸ MonoidHom.ker (evenSubgroupHom hk)) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (evenSubgroupHom hk)).symm.toEquiv
  have hlag_dom := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MonoidHom.ker (evenSubgroupHom hk))
  rw [hdom, hker, ← hquot_range] at hlag_dom
  have hrange : Nat.card (MonoidHom.range (evenSubgroupHom hk)) = k ^ 2 / 2 := by omega
  have hlag_cod := Subgroup.card_mul_index (MonoidHom.range (evenSubgroupHom hk))
  rw [natCard_deck_sMap hk, hrange] at hlag_cod
  have h2dvd : 2 ∣ k ^ 2 := by
    rcases heven with ⟨m, rfl⟩
    exact ⟨2 * m ^ 2, by ring⟩
  have hmul : k ^ 2 / 2 * 2 = k ^ 2 := Nat.div_mul_cancel h2dvd
  have hpos : 0 < k ^ 2 / 2 := by
    rcases heven with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have : 4 ≤ (m + m) ^ 2 := by nlinarith
    omega
  exact ⟨hrange, Nat.eq_of_mul_eq_mul_left hpos (hlag_cod.trans hmul.symm)⟩

/-- For even `k ≥ 1` and primitive `2k`-th roots `lam, mu`, the element `S = lam A_mu` lies outside
the index-$2$ subgroup `(evenSubgroupHom hk).range`, and its two cosets exhaust
`deck (sMapWTildeK k hk)`. -/
theorem deck_sMap_even_eq {k : ℕ} (hk : 1 ≤ k) (heven : Even k) {lam mu : ℂ}
    (hlam : IsPrimitiveRoot lam (2 * k)) (hmu : IsPrimitiveRoot mu (2 * k))
    (φ : deck (sMapWTildeK k hk)) :
    let S : deck (sMapWTildeK k hk) :=
      rotActionDeckSMap hk lam mu
        (Or.inr ⟨pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hlam,
          pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hmu⟩)
    S ∉ (evenSubgroupHom hk).range ∧
      ∃ (ξ η : rootsOfUnity k ℂ) (δ : Fin 2),
        φ = evenSubgroupHom hk (ξ, η) * S ^ (δ : ℕ) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hlam_k : lam ^ k = -1 := pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hlam
  have hmu_k : mu ^ k = -1 := pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk hmu
  have hlam_ne : lam ≠ 0 := hlam.ne_zero (by omega)
  have hmu_ne : mu ≠ 0 := hmu.ne_zero (by omega)
  intro S
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨ξ, η⟩, hξ⟩
    have hξk : (ξ.1 : ℂ) ^ k = 1 := (mem_rootsOfUnity' k _).mp ξ.2
    have hηk : (η.1 : ℂ) ^ k = 1 := (mem_rootsOfUnity' k _).mp η.2
    have hpair := (rotActionDeckSMap_eq_iff hk (Or.inl ⟨hξk, hηk⟩)
      (Or.inr ⟨hlam_k, hmu_k⟩)).mp (by simpa only [evenSubgroupHom_def, rootsDeckHom_def] using hξ)
    rcases hpair with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, hlam_k] at hξk; norm_num at hξk
    · have hpow : (-(ξ.1 : ℂ)) ^ k = 1 := by
        rw [neg_eq_neg_one_mul, mul_pow, heven.neg_one_pow, one_mul, hξk]
      rw [h1, neg_neg, hlam_k] at hpow; norm_num at hpow
  · obtain ⟨ξ₀, η₀, hsame, hφ⟩ := exists_rotAction_of_mem_deck_sMap hk φ
    have hφ_eq : φ = rotActionDeckSMap hk ξ₀ η₀ hsame := Subtype.ext (Homeomorph.ext fun p ↦
      Subtype.ext (hφ p))
    rcases hsame with ⟨hξ, hη⟩ | ⟨hξ, hη⟩
    · refine ⟨rootsOfUnity.mkOfPowEq ξ₀ hξ, rootsOfUnity.mkOfPowEq η₀ hη, 0, ?_⟩
      simp only [Fin.val_zero, pow_zero, mul_one, hφ_eq]
      refine Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)
      simp only [val_rotActionDeckSMap, val_evenSubgroupHom, rootsOfUnity.coe_mkOfPowEq]
    · have hξ' : (ξ₀ * lam⁻¹) ^ k = 1 := by
        rw [mul_pow, inv_pow, hξ, hlam_k]; norm_num
      have hη' : (η₀ * mu⁻¹) ^ k = 1 := by
        rw [mul_pow, inv_pow, hη, hmu_k]; norm_num
      refine ⟨rootsOfUnity.mkOfPowEq (ξ₀ * lam⁻¹) hξ',
        rootsOfUnity.mkOfPowEq (η₀ * mu⁻¹) hη', 1, ?_⟩
      simp only [Fin.val_one, pow_one, hφ_eq, S, evenSubgroupHom_def, rootsDeckHom_def]
      rw [rotActionDeckSMap_mul]
      refine Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext ?_)
      simp only [val_rotActionDeckSMap, rootsOfUnity.coe_mkOfPowEq, inv_mul_cancel_right₀ hlam_ne,
        inv_mul_cancel_right₀ hmu_ne]

end EvenCase

/-! ### 6. Regularity of $\mathfrak{s}_k$ -/

section RegularitySMap

/-- For every `1 ≤ k`, the covering map `sMapWTildeK k hk : ↥(wTildeK k) → ↥wTilde` is regular
(normal / Galois). -/
theorem isRegular_sMapWTildeK {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.Deck.IsRegular (sMapWTildeK k hk) := by
  rw [TauCeti.Deck.isRegular_iff_exists_apply_eq]
  refine ⟨fun y ↦ ?_, fun {p p'} hp ↦ ?_⟩
  · obtain ⟨⟨p, hp⟩, -⟩ :=
      Nat.card_pos_iff.mp (by rw [natCard_fiber_sMapWTildeK hk y]; exact pow_pos hk 2)
    exact ⟨p, hp⟩
  · let y : ↥wTilde := sMapWTildeK k hk p
    have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
    let orbit : deck (sMapWTildeK k hk) → (sMapWTildeK k hk ⁻¹' {y}) :=
      fun φ ↦ φ • (⟨p, rfl⟩ : sMapWTildeK k hk ⁻¹' {y})
    have hinj : Injective orbit :=
      TauCeti.Deck.orbitMap_injective (isCoveringMap_sMapWTildeK hk) ⟨p, rfl⟩
    have _ : Finite (deck (sMapWTildeK k hk)) := finite_deck_sMap hk
    have _ : Finite (sMapWTildeK k hk ⁻¹' {y}) :=
      (Nat.card_pos_iff.mp (by rw [natCard_fiber_sMapWTildeK hk y]; exact pow_pos hk 2)).2
    have _ : Fintype (deck (sMapWTildeK k hk)) := Fintype.ofFinite _
    have _ : Fintype (sMapWTildeK k hk ⁻¹' {y}) := Fintype.ofFinite _
    have hcard : Fintype.card (deck (sMapWTildeK k hk)) =
        Fintype.card (sMapWTildeK k hk ⁻¹' {y}) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        natCard_deck_sMap hk, natCard_fiber_sMapWTildeK hk y]
    have hbij : Bijective orbit :=
      (Fintype.bijective_iff_injective_and_card orbit).mpr ⟨hinj, hcard⟩
    obtain ⟨φ, hφ⟩ := hbij.2 ⟨p', hp.symm⟩
    exact ⟨φ, congrArg Subtype.val hφ⟩

end RegularitySMap

/-! ### 7. Automorphism group and non-regularity of $\sigma_k$ -/

section SigmaDeckGroup

/-- Scalar multiplication by a `k`-th root of unity preserves `omegaTildeK k` for `1 ≤ k`. -/
theorem smul_mem_omegaTildeK_iff {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : c ^ k = 1)
    {z : Fin 4 → ℂ} : c • z ∈ omegaTildeK k ↔ z ∈ omegaTildeK k := by
  rw [← sigmaMap_preimage_omegaTilde hk, mem_preimage, mem_preimage, sigmaMap_smul, hc, one_smul]

/-- Homeomorphism of `↥(omegaTildeK k)` given by scalar multiplication by `ξ : rootsOfUnity k ℂ`.
-/
noncomputable def scalarHomeomorphOmegaTildeK {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ) :
    ↥(omegaTildeK k) ≃ₜ ↥(omegaTildeK k) where
  toFun z := ⟨((ξ : ℂˣ) : ℂ) • z.1,
    (smul_mem_omegaTildeK_iff hk ((mem_rootsOfUnity' k ξ.1).mp ξ.2)).mpr z.2⟩
  invFun z := ⟨(((ξ⁻¹ : rootsOfUnity k ℂ) : ℂˣ) : ℂ) • z.1,
    (smul_mem_omegaTildeK_iff hk ((mem_rootsOfUnity' k ξ⁻¹.1).mp ξ⁻¹.2)).mpr z.2⟩
  left_inv z := Subtype.ext <| by
    simp only [smul_smul, Subgroup.coe_inv, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero (ξ : ℂˣ)), one_smul]
  right_inv z := Subtype.ext <| by
    simp only [smul_smul, Subgroup.coe_inv, Units.val_inv_eq_inv_val,
      mul_inv_cancel₀ (Units.ne_zero (ξ : ℂˣ)), one_smul]
  continuous_toFun := (continuous_subtype_val.const_smul ((ξ : ℂˣ) : ℂ)).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.const_smul (((ξ⁻¹ : rootsOfUnity k ℂ) : ℂˣ) : ℂ)).subtype_mk _

/-- Definitional unfolding of `scalarHomeomorphOmegaTildeK`. -/
theorem scalarHomeomorphOmegaTildeK_def {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ)
    (z : ↥(omegaTildeK k)) :
    scalarHomeomorphOmegaTildeK hk ξ z =
      ⟨((ξ : ℂˣ) : ℂ) • z.1,
        (smul_mem_omegaTildeK_iff hk ((mem_rootsOfUnity' k ξ.1).mp ξ.2)).mpr z.2⟩ := by rfl

@[simp, grind =]
theorem val_scalarHomeomorphOmegaTildeK {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ)
    (z : ↥(omegaTildeK k)) :
    (scalarHomeomorphOmegaTildeK hk ξ z).1 = ((ξ : ℂˣ) : ℂ) • z.1 := by rfl

/-- `sigmaMapOmegaTildeK k hk ∘ scalarHomeomorphOmegaTildeK hk ξ = sigmaMapOmegaTildeK k hk`. -/
theorem sigmaMapOmegaTildeK_comp_scalarHomeomorph {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ) :
    sigmaMapOmegaTildeK k hk ∘ scalarHomeomorphOmegaTildeK hk ξ = sigmaMapOmegaTildeK k hk :=
  funext fun z ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_sigmaMapOmegaTildeK, val_scalarHomeomorphOmegaTildeK,
      sigmaMap_smul, (mem_rootsOfUnity' k ξ.1).mp ξ.2, one_smul]

/-- The scalar deck-transformation homomorphism
$U_k \to \mathrm{Aut}_{\sigma_k}$ sending $\xi \mapsto (z \mapsto \xi z)$. -/
noncomputable def scalarDeckSigmaMap {k : ℕ} (hk : 1 ≤ k) :
    rootsOfUnity k ℂ →* deck (sigmaMapOmegaTildeK k hk) where
  toFun ξ :=
    ⟨scalarHomeomorphOmegaTildeK hk ξ,
      deck.mem_iff.mpr (sigmaMapOmegaTildeK_comp_scalarHomeomorph hk ξ)⟩
  map_one' := by
    refine Subtype.ext (Homeomorph.ext fun z ↦ Subtype.ext ?_)
    simp only [val_scalarHomeomorphOmegaTildeK, OneMemClass.coe_one, Units.val_one, one_smul,
      Homeomorph.one_apply]
  map_mul' ξ₁ ξ₂ := by
    refine Subtype.ext (Homeomorph.ext fun z ↦ Subtype.ext ?_)
    simp only [Homeomorph.mul_apply, val_scalarHomeomorphOmegaTildeK, Subgroup.coe_mul,
      Units.val_mul, mul_smul]

/-- Definitional unfolding of `scalarDeckSigmaMap`. -/
theorem scalarDeckSigmaMap_def {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ) :
    scalarDeckSigmaMap hk ξ =
      ⟨scalarHomeomorphOmegaTildeK hk ξ,
        deck.mem_iff.mpr (sigmaMapOmegaTildeK_comp_scalarHomeomorph hk ξ)⟩ := by rfl

@[simp, grind =]
theorem val_scalarDeckSigmaMap {k : ℕ} (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ)
    (z : ↥(omegaTildeK k)) :
    ((scalarDeckSigmaMap hk ξ).1 z).1 = ((ξ : ℂˣ) : ℂ) • z.1 := by rfl

/-- `scalarDeckSigmaMap hk` is injective. -/
theorem scalarDeckSigmaMap_injective {k : ℕ} (hk : 1 ≤ k) :
    Injective (scalarDeckSigmaMap hk) := by
  rw [injective_iff_map_eq_one]
  intro ξ hξ
  obtain ⟨z₀, hz₀⟩ := (isPathConnected_omegaTildeK hk).nonempty
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have hv : vecSq z₀ ≠ 0 := (mem_omegaTildeK_iff.mp hz₀).1
    rw [h0] at hv
    simp [vecSq_def] at hv
  have hsmul : ((ξ : ℂˣ) : ℂ) • z₀ = z₀ := by
    have h := congrArg (fun φ : deck (sigmaMapOmegaTildeK k hk) ↦ (φ.1 ⟨z₀, hz₀⟩).1) hξ
    simpa only [val_scalarDeckSigmaMap, OneMemClass.coe_one, Homeomorph.one_apply] using h
  have hsub : (((ξ : ℂˣ) : ℂ) - 1) • z₀ = 0 := by
    rw [sub_smul, one_smul, hsmul, sub_self]
  have hc1 : ((ξ : ℂˣ) : ℂ) = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hz₀_ne)
  exact rootsOfUnity.coe_injective hc1

/-- Lifting of deck transformations from $\sigma_k$ to $\mathfrak{s}_k$: every
`F : deck (sigmaMapOmegaTildeK k hk)` lifts to a `G : deck (sMapWTildeK k hk)` satisfying
`F ∘ ρ = ρ ∘ G`. -/
theorem exists_lift_deck_sigmaMap {k : ℕ} (hk : 1 ≤ k) (F : deck (sigmaMapOmegaTildeK k hk)) :
    ∃ G : deck (sMapWTildeK k hk),
      ∀ p : ↥(wTildeK k), F.1 (rhoWTildeK k p) = rhoWTildeK k (G.1 p) := by
  obtain ⟨p₀raw, hp₀raw⟩ := (isPathConnected_wTildeK hk).nonempty
  let p₀ : ↥(wTildeK k) := ⟨p₀raw, hp₀raw⟩
  let z₁ : ↥(omegaTildeK k) := F.1 (rhoWTildeK k p₀)
  obtain ⟨q₁, hq₁⟩ := (isDoubleCover_rhoWTildeK k).surjective z₁
  have hrho_s : rhoWTilde (sMapWTildeK k hk q₁) = rhoWTilde (sMapWTildeK k hk p₀) := by
    have h1 : rhoWTilde (sMapWTildeK k hk q₁) = sigmaMapOmegaTildeK k hk (rhoWTildeK k q₁) :=
      congrFun (rhoWTilde_comp_sMapWTildeK hk) q₁
    have h2 : rhoWTilde (sMapWTildeK k hk p₀) = sigmaMapOmegaTildeK k hk (rhoWTildeK k p₀) :=
      congrFun (rhoWTilde_comp_sMapWTildeK hk) p₀
    have hF : sigmaMapOmegaTildeK k hk (F.1 (rhoWTildeK k p₀)) =
        sigmaMapOmegaTildeK k hk (rhoWTildeK k p₀) :=
      congrFun (deck.comp_eq F) (rhoWTildeK k p₀)
    rw [h1, h2, hq₁, hF]
  have hex_p₁ : ∃ p₁ : ↥(wTildeK k),
      rhoWTildeK k p₁ = z₁ ∧ sMapWTildeK k hk p₁ = sMapWTildeK k hk p₀ := by
    rcases isDoubleCover_rhoWTilde.eq_or_eq_sheetSwap_of_proj_eq hrho_s with hsame | hswap
    · exact ⟨q₁, hq₁, hsame⟩
    · refine ⟨gammaWTildeK k q₁, ?_, ?_⟩
      · exact (congrFun (rhoWTildeK_comp_gammaWTildeK k) q₁).trans hq₁
      · rw [← gammaDeckWTilde_eq_sheetSwap] at hswap
        apply Subtype.ext
        rw [val_sMapWTildeK, val_sMapWTildeK, val_gammaWTildeK, sMap_gammaMap]
        have hswap_val : sMap k q₁.1 = gammaMap (sMap k p₀.1) := by
          simpa only [val_sMapWTildeK, coe_gammaDeckWTilde, val_gammaWTilde] using
            congrArg Subtype.val hswap
        rw [hswap_val, gammaMap_gammaMap]
  obtain ⟨p₁, hp₁_rho, hp₁_s⟩ := hex_p₁
  obtain ⟨G, hG⟩ := (isRegular_sMapWTildeK hk).exists_apply_eq hp₁_s.symm
  refine ⟨G, fun p ↦ ?_⟩
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  have hcomp : sigmaMapOmegaTildeK k hk ∘ (F.1 ∘ rhoWTildeK k) =
      sigmaMapOmegaTildeK k hk ∘ (rhoWTildeK k ∘ G.1) := by
    funext q
    simp only [Function.comp_apply]
    have hF : sigmaMapOmegaTildeK k hk (F.1 (rhoWTildeK k q)) =
        sigmaMapOmegaTildeK k hk (rhoWTildeK k q) := congrFun (deck.comp_eq F) (rhoWTildeK k q)
    have h1 : rhoWTilde (sMapWTildeK k hk (G.1 q)) =
        sigmaMapOmegaTildeK k hk (rhoWTildeK k (G.1 q)) :=
      congrFun (rhoWTilde_comp_sMapWTildeK hk) (G.1 q)
    have h2 : rhoWTilde (sMapWTildeK k hk q) = sigmaMapOmegaTildeK k hk (rhoWTildeK k q) :=
      congrFun (rhoWTilde_comp_sMapWTildeK hk) q
    have hGcomp : sMapWTildeK k hk (G.1 q) = sMapWTildeK k hk q := congrFun (deck.comp_eq G) q
    rw [hF, ← h1, ← h2, hGcomp]
  have hat : (F.1 ∘ rhoWTildeK k) p₀ = (rhoWTildeK k ∘ G.1) p₀ := by
    change z₁ = rhoWTildeK k (G.1 p₀)
    rw [hG, hp₁_rho]
  have heq := (isCoveringMap_sigmaMapOmegaTildeK hk).eq_of_comp_eq
    (F.1.continuous.comp (continuous_rhoWTildeK k))
    ((continuous_rhoWTildeK k).comp G.1.continuous) hcomp p₀ hat
  exact congrFun heq p

private lemma rhoMap_smul_fst (c : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap (c • p.1, p.2) = c • rhoMap p := by
  ext i
  fin_cases i <;> simp [mul_assoc]

/-- `scalarDeckSigmaMap hk : rootsOfUnity k ℂ →* deck (sigmaMapOmegaTildeK k hk)` is bijective. -/
theorem scalarDeckSigmaMap_bijective {k : ℕ} (hk : 1 ≤ k) :
    Bijective (scalarDeckSigmaMap hk) := by
  refine ⟨scalarDeckSigmaMap_injective hk, fun F ↦ ?_⟩
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨G, hFG⟩ := exists_lift_deck_sigmaMap hk F
  obtain ⟨ξ, η, hsame, hG⟩ := exists_rotAction_of_mem_deck_sMap hk G
  obtain ⟨p₀raw, hp₀raw⟩ := (isPathConnected_wTildeK hk).nonempty
  let p₀ : ↥(wTildeK k) := ⟨p₀raw, hp₀raw⟩
  have hcomm_p₀ : G.1 (gammaWTildeK k p₀) = gammaWTildeK k (G.1 p₀) := by
    have hproj : rhoWTildeK k (G.1 (gammaWTildeK k p₀)) = rhoWTildeK k (G.1 p₀) := by
      have hgp₀ : rhoWTildeK k (gammaWTildeK k p₀) = rhoWTildeK k p₀ :=
        congrFun (rhoWTildeK_comp_gammaWTildeK k) p₀
      rw [← hFG, ← hFG, hgp₀]
    have hne : G.1 (gammaWTildeK k p₀) ≠ G.1 p₀ := fun h ↦
      gammaMap_ne_self (mem_wTildeK_iff.mp p₀.2).1 (congrArg Subtype.val (G.1.injective h))
    have hswap :=
      ((isDoubleCover_rhoWTildeK k).eq_or_eq_sheetSwap_of_proj_eq hproj).resolve_left hne
    rwa [← gammaDeckWTildeK_eq_sheetSwap k] at hswap
  have him_zero : η.im = 0 := by
    have h0 := congrFun (congrArg (fun q : ↥(wTildeK k) ↦ q.1.1) hcomm_p₀) 0
    simp only [hG, val_gammaWTildeK, rotActionW_fst, rotActionC2_zero_coord, gammaMap_fst_zero,
      gammaMap_fst_one, mul_neg, sub_neg_eq_add] at h0
    have h2 : (2 : ℂ) * ξ * (η.im : ℂ) * p₀.1.1 1 = 0 := by linear_combination h0
    have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_eq_pm_one hk (hsame.imp And.left And.left)
    have hp1_ne : p₀.1.1 1 ≠ 0 := (mem_wTildeK_iff.mp p₀.2).1
    have himC : (η.im : ℂ) = 0 := by
      rcases mul_eq_zero.mp h2 with h2' | hp1
      · rcases mul_eq_zero.mp h2' with h2ξ | him
        · exfalso; exact mul_ne_zero two_ne_zero hξ_ne h2ξ
        · exact him
      · exfalso; exact hp1_ne hp1
    exact Complex.ofReal_eq_zero.mp himC
  have hη_pm : η = 1 ∨ η = -1 := by
    have hnorm : ‖η‖ = 1 := norm_eq_one_of_pow_eq_pm_one hk (hsame.imp And.right And.right)
    have hns : Complex.normSq η = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.normSq_apply, him_zero, mul_zero, add_zero, ← sq] at hns
    rcases sq_eq_one_iff.mp hns with hre | hre
    · left; exact Complex.ext hre (by simp [him_zero])
    · right; exact Complex.ext hre (by simp [him_zero])
  let ζ : ℂ := ξ * η
  have hζ_pow : ζ ^ k = 1 := by
    dsimp only [ζ]
    rw [mul_pow]
    exact (pow_eq_one_of_same_sign hsame).1
  have hrot_smul : ∀ u : Fin 2 → ℂ, rotActionC2 ξ η u = ζ • u := fun u ↦ by
    rcases hη_pm with rfl | rfl
    · simp [ζ, rotActionC2_def]
    · rw [rotActionC2_def, rotMat_neg_one, Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg]
      simp [ζ]
  refine ⟨rootsOfUnity.mkOfPowEq ζ hζ_pow, Subtype.ext (Homeomorph.ext fun z ↦ Subtype.ext ?_)⟩
  obtain ⟨p, rfl⟩ := (isDoubleCover_rhoWTildeK k).surjective z
  rw [val_scalarDeckSigmaMap, rootsOfUnity.coe_mkOfPowEq, hFG p, val_rhoWTildeK, val_rhoWTildeK,
    hG p, rotActionW_def, hrot_smul, rhoMap_smul_fst]

/-- Group isomorphism $\mathrm{Aut}_{\sigma_k} \cong \mathbb{Z}_k$ for every `1 ≤ k`. -/
noncomputable def deck_sigmaMap_mulEquiv {k : ℕ} (hk : 1 ≤ k) :
    deck (sigmaMapOmegaTildeK k hk) ≃* Multiplicative (ZMod k) :=
  (MulEquiv.ofBijective (scalarDeckSigmaMap hk) (scalarDeckSigmaMap_bijective hk)).symm.trans
    (rootsOfUnityMulEquivZMod hk)

/-- For every `1 ≤ k`, the deck transformation group of `sigmaMapOmegaTildeK k hk` has cardinality
`k`. -/
theorem natCard_deck_sigmaMap {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (deck (sigmaMapOmegaTildeK k hk)) = k := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [Nat.card_congr (deck_sigmaMap_mulEquiv hk).toEquiv, Nat.card_eq_fintype_card]
  simp [ZMod.card]

/-- For every `2 ≤ k`, the covering map `sigmaMapOmegaTildeK k` is not regular. -/
theorem not_isRegular_sigmaMapOmegaTildeK {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.Deck.IsRegular (sigmaMapOmegaTildeK k (by omega)) := by
  intro hreg
  have hk1 : 1 ≤ k := by omega
  obtain ⟨z₀raw, hz₀raw⟩ := (isPathConnected_omegaTildeK hk1).nonempty
  let z₀ : ↥(omegaTildeK k) := ⟨z₀raw, hz₀raw⟩
  let w₀ : ↥omegaTilde := sigmaMapOmegaTildeK k hk1 z₀
  have _ : PreconnectedSpace ↥(omegaTildeK k) := preconnectedSpace_omegaTildeK hk1
  have heq := TauCeti.Deck.deckEquivFiber (isCoveringMap_sigmaMapOmegaTildeK hk1) hreg
    (⟨z₀, rfl⟩ : sigmaMapOmegaTildeK k hk1 ⁻¹' {w₀})
  have hcard : Nat.card (deck (sigmaMapOmegaTildeK k hk1)) =
      Nat.card (sigmaMapOmegaTildeK k hk1 ⁻¹' {w₀}) := Nat.card_congr heq
  rw [natCard_deck_sigmaMap hk1, natCard_fiber_sigmaMapOmegaTildeK hk1 w₀] at hcard
  nlinarith

end SigmaDeckGroup

end Papers.arxiv_2109_06920
