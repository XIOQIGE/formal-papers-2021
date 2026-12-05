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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2109_06920.DeckAutomorphisms
public import Papers.arxiv_2109_06920.PowerCovering
public import Papers.arxiv_2109_06920.StemFunctions

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Permutations of $k$-th Roots and Conjugate-Symmetric Stem Lifts

Subsection 6.1 ("Permutations of $k$-th roots", lines 1400--1505) of A. Altavilla and S. Mongodi,
*Slice regular functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`):

* Lift set $\mathcal{G}$ (`liftSetG`, `natCard_liftSetG`) and faithful free
  $\mathrm{Aut}_{\sigma_k} \cong U_k$-action (`deckSigmaActLiftG`, `scalarActLiftG`,
  `scalarActLiftG_eq_self_iff`, `natCard_orbit_scalarActLiftG`).
* Proposition 6.6 (`\label{prp_noaction}`): $G_\tau = \rho \circ \tau \circ H$ (`deckSMapLiftG`,
  `deckSMapLiftG_mem`, `bijective_deckSMapLiftG`, `equiv_deckSMap_liftSetG`) and lift-dependence
  (`deckSMapLiftG_gamma_rotAction`, `deckSMapLiftG_depends_on_lift`).
* Definition 6.7 and Lemma 6.8 (`\label{lmm_TG}`): operator $T$ (`conjOpC4`, `conjOpLiftG`,
  `conjOpLiftGPerm`), involution, anti-equivariance, invariance on $\mathcal{G}$, and
  $\langle \mathrm{Aut}_{\sigma_k}, T \rangle \cong D_k$ for $k \ge 2$
  (`dihedralSubgroupLiftG_mulEquiv`).
* Theorem 6.9 (`\label{teo_genrootsodd}`): odd-$k$ parity existence and $k$ stem lifts
  (`exists_conjFixed_liftSetG_of_odd`, `natCard_conjFixed_liftSetG_of_odd`,
  `exists_stem_kth_roots_odd`).
* Lifted $T$ (`conjW`, `conjOpWTilde`, `conjOpLiftGPrime`), automatic $TF' = F'$
  (`conjOpWTilde_eq_self_of_isStem`), Lemma 6.10 (`\label{lmm_TGp}`), Remark 6.6, and Theorem 6.11
  (`\label{teo_genrootseven}`): exact count $k$ of $T$-fixed lifts and $k$ continuous stem $k$-th
  roots for all $k \ge 1$ (`exists_conjFixed_liftSetGPrime`, `natCard_conjFixed_liftSetG`,
  `exists_stem_kth_roots`).

## Source correspondence & notes

`main_revised__2_.tex` (Subsection 6.1); standard Lean axioms.
Notes: (1) Lemma 6.8(4) uses the tacit non-degeneracy hypothesis $k \ge 2$ ($k = 1$ gives
$|\mathcal{G}| = 1$); (2) the proof step in Theorem 6.11 is completed cleanly via
$\tau = \lambda A_\mu$ with $\lambda^2 = \xi$ and $\mu^k = \lambda^k$.
-/

public section

open Filter Function Set Topology
open scoped Quaternion

namespace Papers.arxiv_2109_06920

variable {k : ℕ} {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}

private lemma mul_star_eq_one_of_pow_pm_one (hk : 1 ≤ k) {c : ℂ}
    (hc : c ^ k = 1 ∨ c ^ k = -1) : c * star c = 1 := by
  have hnorm : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg c) (Nat.ne_of_gt hk)).mp <| by
    rw [← norm_pow]; rcases hc with h | h <;> simp [h]
  rw [Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]

private lemma rootsDeckHom_left_eq (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ) :
    rootsDeckHom hk (ξ, 1) = rotActionDeckSMap hk ((ξ : ℂˣ) : ℂ) 1
      (Or.inl ⟨(mem_rootsOfUnity' k ξ.1).mp ξ.2, one_pow k⟩) := by
  rw [rootsDeckHom_def, rotActionDeckSMap_eq_iff hk]; simp

private lemma rootsDeckHom_right_eq (hk : 1 ≤ k) (η : rootsOfUnity k ℂ) :
    rootsDeckHom hk (1, η) = rotActionDeckSMap hk 1 ((η : ℂˣ) : ℂ)
      (Or.inl ⟨one_pow k, (mem_rootsOfUnity' k η.1).mp η.2⟩) := by
  rw [rootsDeckHom_def, rotActionDeckSMap_eq_iff hk]; simp

private lemma exists_rotActionDeckSMap_eq (hk : 1 ≤ k) (τ : deck (sMapWTildeK k hk)) :
    ∃ (α β : ℂ) (h : (α ^ k = 1 ∧ β ^ k = 1) ∨ (α ^ k = -1 ∧ β ^ k = -1)),
      τ = rotActionDeckSMap hk α β h := by
  obtain ⟨α, β, h, hαβ⟩ := exists_rotAction_of_mem_deck_sMap hk τ
  exact ⟨α, β, h, Subtype.ext (Homeomorph.ext fun p ↦ Subtype.ext <|
    (hαβ p).trans (val_rotActionDeckSMap hk α β h p).symm)⟩

private lemma exists_rootsDeckHom_left_of_sq_one (hk : 1 ≤ k) {α β : ℂ}
    (h : (α ^ k = 1 ∧ β ^ k = 1) ∨ (α ^ k = -1 ∧ β ^ k = -1)) (hβ : β ^ 2 = 1) :
    ∃ ξ : rootsOfUnity k ℂ, rotActionDeckSMap hk α β h = rootsDeckHom hk (ξ, 1) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rcases sq_eq_one_iff.mp hβ with rfl | rfl
  · have hαk : α ^ k = 1 := h.elim And.left fun h' ↦ by norm_num at h'
    exact ⟨rootsOfUnity.mkOfPowEq α hαk, by
      rw [rootsDeckHom_left_eq, rotActionDeckSMap_eq_iff hk]
      exact Or.inl ⟨(rootsOfUnity.coe_mkOfPowEq hαk).symm, rfl⟩⟩
  · have hαk : (-α) ^ k = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow]; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    exact ⟨rootsOfUnity.mkOfPowEq (-α) hαk, by
      rw [rootsDeckHom_left_eq, rotActionDeckSMap_eq_iff hk]; exact Or.inr ⟨by simp, by ring⟩⟩

private lemma exists_rootsDeckHom_right_of_sq_one (hk : 1 ≤ k) {α β : ℂ}
    (h : (α ^ k = 1 ∧ β ^ k = 1) ∨ (α ^ k = -1 ∧ β ^ k = -1)) (hα : α ^ 2 = 1) :
    ∃ η : rootsOfUnity k ℂ, rotActionDeckSMap hk α β h = rootsDeckHom hk (1, η) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rcases sq_eq_one_iff.mp hα with rfl | rfl
  · have hβk : β ^ k = 1 := h.elim And.right fun h' ↦ by norm_num at h'
    exact ⟨rootsOfUnity.mkOfPowEq β hβk, by
      rw [rootsDeckHom_right_eq, rotActionDeckSMap_eq_iff hk]
      exact Or.inl ⟨rfl, (rootsOfUnity.coe_mkOfPowEq hβk).symm⟩⟩
  · have hβk : (-β) ^ k = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow]; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    exact ⟨rootsOfUnity.mkOfPowEq (-β) hβk, by
      rw [rootsDeckHom_right_eq, rotActionDeckSMap_eq_iff hk]; exact Or.inr ⟨by ring, by simp⟩⟩

/-! ### 1. Lift set $\mathcal{G}$, cardinality $k^2$, and $\mathrm{Aut}_{\sigma_k}$-action -/

/-- The set $\mathcal{G} = \{G : \mathcal{U} \to \widetilde{\Omega}_k \mid
\sigma_k \circ G = \phi \circ F\}$ of continuous lifts of $F$ through $\sigma_k$. -/
def liftSetG (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) : Set C(↥U₀, ↥(omegaTildeK k)) :=
  {G | ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1)}

/-- Definitional unfolding of `liftSetG`. -/
theorem liftSetG_def (k : ℕ) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    liftSetG k U₀ F = {G : C(↥U₀, ↥(omegaTildeK k)) |
      ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1)} := by rfl

@[simp, grind =]
theorem mem_liftSetG_iff {G : C(↥U₀, ↥(omegaTildeK k))} :
    G ∈ liftSetG k U₀ F ↔ ∀ z : ↥U₀, sigmaMap k (G z).1 = phiLinearEquiv (F z.1) := by rfl

/-- Continuous map `↥U₀ → ↥omegaTilde` induced by `F : ℂ → ℍ[ℂ]`. -/
def targetMapOmegaTilde (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) : C(↥U₀, ↥omegaTilde) where
  toFun z := ⟨phiLinearEquiv (F z.1), hF_mem z.1 z.2⟩
  continuous_toFun := (hF_cont.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk _

/-- Definitional unfolding of `targetMapOmegaTilde`. -/
theorem targetMapOmegaTilde_def (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) (z : ↥U₀) :
    targetMapOmegaTilde hF_cont hF_mem z = ⟨phiLinearEquiv (F z.1), hF_mem z.1 z.2⟩ := by rfl

@[simp, grind =]
theorem val_targetMapOmegaTilde (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) (z : ↥U₀) :
    (targetMapOmegaTilde hF_cont hF_mem z).1 = phiLinearEquiv (F z.1) := by rfl

private lemma mem_liftSetG_iff_comp_eq (hk : 1 ≤ k)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) {G : C(↥U₀, ↥(omegaTildeK k))} :
    G ∈ liftSetG k U₀ F ↔ sigmaMapOmegaTildeK k hk ∘ G = targetMapOmegaTilde hF_cont hF_mem :=
  ⟨fun hG ↦ funext fun z ↦ Subtype.ext <| by
      simpa only [Function.comp_apply, val_sigmaMapOmegaTildeK, val_targetMapOmegaTilde] using hG z,
    fun hcomp z ↦ by
      simpa only [Function.comp_apply, val_sigmaMapOmegaTildeK, val_targetMapOmegaTilde] using
        congrArg Subtype.val (congrFun hcomp z)⟩

/-- Evaluation at `z₀ : ↥U₀` identifies `liftSetG k U₀ F` with the $\sigma_k$-fiber over
`targetMapOmegaTilde hF_cont hF_mem z₀`. -/
noncomputable def liftSetGEquivFiber (hk : 1 ≤ k) (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) (z₀ : ↥U₀) :
    liftSetG k U₀ F ≃
      (sigmaMapOmegaTildeK k hk ⁻¹' {targetMapOmegaTilde hF_cont hF_mem z₀}) := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  have hcov := isCoveringMap_sigmaMapOmegaTildeK hk
  let toF : liftSetG k U₀ F →
      (sigmaMapOmegaTildeK k hk ⁻¹' {targetMapOmegaTilde hF_cont hF_mem z₀}) := fun G ↦
    ⟨G.1 z₀, Subtype.ext <| by
      simpa only [val_sigmaMapOmegaTildeK, val_targetMapOmegaTilde] using G.2 z₀⟩
  refine Equiv.ofBijective toF ⟨fun G₁ G₂ h ↦ Subtype.ext <| DFunLike.ext' ?_, fun e ↦ ?_⟩
  · have h1 : sigmaMapOmegaTildeK k hk ∘ G₁.1 = sigmaMapOmegaTildeK k hk ∘ G₂.1 := by
      rw [(mem_liftSetG_iff_comp_eq hk hF_cont hF_mem).mp G₁.2,
        (mem_liftSetG_iff_comp_eq hk hF_cont hF_mem).mp G₂.2]
    exact hcov.eq_of_comp_eq G₁.1.continuous G₂.1.continuous h1 z₀ (congrArg Subtype.val h)
  · obtain ⟨G, ⟨hGz₀, hcomp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      (targetMapOmegaTilde hF_cont hF_mem) z₀ e.1 e.2
    exact ⟨⟨G, (mem_liftSetG_iff_comp_eq hk hF_cont hF_mem).mpr hcomp⟩, Subtype.ext hGz₀⟩

@[simp]
theorem liftSetGEquivFiber_apply (hk : 1 ≤ k) (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) (z₀ : ↥U₀) (G : liftSetG k U₀ F) :
    (liftSetGEquivFiber hk hopen hsc hF_cont hF_mem z₀ G).1 = G.1 z₀ := by rfl

/-- `liftSetG k U₀ F` has cardinality `k ^ 2` for `1 ≤ k` on a simply connected open domain. -/
theorem natCard_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Nat.card (liftSetG k U₀ F) = k ^ 2 := by
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  rw [Nat.card_congr (liftSetGEquivFiber hk hopen hsc hF_cont hF_mem ⟨z₀, hz₀⟩)]
  exact natCard_fiber_sigmaMapOmegaTildeK hk (targetMapOmegaTilde hF_cont hF_mem ⟨z₀, hz₀⟩)

/-- `liftSetG k U₀ F` is finite for `1 ≤ k` on a simply connected open domain. -/
theorem finite_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) : Finite (liftSetG k U₀ F) :=
  (Nat.card_pos_iff.mp (by rw [natCard_liftSetG hk hopen hsc hF_cont hF_mem]; exact pow_pos hk 2)).2

/-- `liftSetG k U₀ F` is nonempty for `1 ≤ k` on a simply connected open domain. -/
theorem nonempty_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) : (liftSetG k U₀ F).Nonempty :=
  let h : Nonempty (liftSetG k U₀ F) := (Nat.card_pos_iff.mp
    (by rw [natCard_liftSetG hk hopen hsc hF_cont hF_mem]; exact pow_pos hk 2)).1
  ⟨h.some.1, h.some.2⟩

/-- Post-composition by a deck transformation of $\sigma_k$ preserves `liftSetG k U₀ F`. -/
theorem deckSigma_comp_mem_liftSetG (hk : 1 ≤ k) (φ : deck (sigmaMapOmegaTildeK k hk))
    {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F) :
    (ContinuousMap.ofClass φ.1).comp G ∈ liftSetG k U₀ F := fun z ↦ by
  have hcomp := congrArg Subtype.val (congrFun (deck.comp_eq φ) (G z))
  simp only [Function.comp_apply, val_sigmaMapOmegaTildeK] at hcomp
  exact hcomp.trans (hG z)

/-- Post-composition action of `deck (sigmaMapOmegaTildeK k hk)` on `liftSetG k U₀ F`. -/
noncomputable def deckSigmaActLiftG (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    deck (sigmaMapOmegaTildeK k hk) →* Equiv.Perm (liftSetG k U₀ F) where
  toFun φ :=
    { toFun := fun G ↦ ⟨(ContinuousMap.ofClass φ.1).comp G.1, deckSigma_comp_mem_liftSetG hk φ G.2⟩
      invFun := fun G ↦
        ⟨(ContinuousMap.ofClass φ⁻¹.1).comp G.1, deckSigma_comp_mem_liftSetG hk φ⁻¹ G.2⟩
      left_inv := fun G ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ φ.1.symm_apply_apply (G.1 z)
      right_inv := fun G ↦ Subtype.ext <| ContinuousMap.ext fun z ↦ φ.1.apply_symm_apply (G.1 z) }
  map_one' := Equiv.ext fun _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl

/-- Definitional unfolding of `deckSigmaActLiftG`. -/
theorem deckSigmaActLiftG_def (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ])
    (φ : deck (sigmaMapOmegaTildeK k hk)) (G : liftSetG k U₀ F) :
    (deckSigmaActLiftG hk U₀ F φ G).1 = (ContinuousMap.ofClass φ.1).comp G.1 := by rfl

@[simp, grind =]
theorem deckSigmaActLiftG_apply (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ])
    (φ : deck (sigmaMapOmegaTildeK k hk)) (G : liftSetG k U₀ F) (z : ↥U₀) :
    ((deckSigmaActLiftG hk U₀ F φ G).1 z).1 = (φ.1 (G.1 z)).1 := by rfl

/-- Explicit scalar action of `rootsOfUnity k ℂ` on `liftSetG k U₀ F` via `scalarDeckSigmaMap`. -/
noncomputable def scalarActLiftG (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    rootsOfUnity k ℂ →* Equiv.Perm (liftSetG k U₀ F) :=
  (deckSigmaActLiftG hk U₀ F).comp (scalarDeckSigmaMap hk)

/-- Definitional unfolding of `scalarActLiftG`. -/
theorem scalarActLiftG_def (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    scalarActLiftG hk U₀ F = (deckSigmaActLiftG hk U₀ F).comp (scalarDeckSigmaMap hk) := by rfl

@[simp, grind =]
theorem scalarActLiftG_apply (hk : 1 ≤ k) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ])
    (ξ : rootsOfUnity k ℂ) (G : liftSetG k U₀ F) (z : ↥U₀) :
    ((scalarActLiftG hk U₀ F ξ G).1 z).1 = ((ξ : ℂˣ) : ℂ) • (G.1 z).1 := by
  rw [scalarActLiftG_def, MonoidHom.comp_apply, deckSigmaActLiftG_apply, val_scalarDeckSigmaMap]

/-- Fixed-point freeness of `scalarActLiftG`: on nonempty `U₀`, `ξ • G = G` iff `ξ = 1`. -/
theorem scalarActLiftG_eq_self_iff (hk : 1 ≤ k) (hne : U₀.Nonempty)
    (ξ : rootsOfUnity k ℂ) (G : liftSetG k U₀ F) : scalarActLiftG hk U₀ F ξ G = G ↔ ξ = 1 := by
  refine ⟨fun hfix ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨z₀raw, hz₀raw⟩ := hne
  let z₀ : ↥U₀ := ⟨z₀raw, hz₀raw⟩
  have hval : ((ξ : ℂˣ) : ℂ) • (G.1 z₀).1 = (G.1 z₀).1 := by
    simpa only [scalarActLiftG_apply] using congrArg (fun H : liftSetG k U₀ F ↦ (H.1 z₀).1) hfix
  have hsub : (((ξ : ℂˣ) : ℂ) - 1) • (G.1 z₀).1 = 0 := by rw [sub_smul, one_smul, hval, sub_self]
  have hne0 : (G.1 z₀).1 ≠ 0 := fun h0 ↦ by
    have hv := (mem_omegaTildeK_iff.mp (G.1 z₀).2).1; rw [h0] at hv; simp [vecSq_def] at hv
  exact rootsOfUnity.coe_injective <| sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne0)

/-- `scalarActLiftG hk U₀ F` is injective when `U₀` is open and simply connected. -/
theorem scalarActLiftG_injective (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Injective (scalarActLiftG hk U₀ F) := by
  rw [injective_iff_map_eq_one]; intro ξ hξ
  obtain ⟨G, hG⟩ := nonempty_liftSetG hk hopen hsc hF_cont hF_mem
  exact (scalarActLiftG_eq_self_iff hk hsc.nonempty ξ ⟨G, hG⟩).mp (by rw [hξ]; rfl)

/-- `deckSigmaActLiftG hk U₀ F` is injective when `U₀` is open and simply connected. -/
theorem deckSigmaActLiftG_injective (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Injective (deckSigmaActLiftG hk U₀ F) := fun φ₁ φ₂ h ↦ by
  obtain ⟨ξ₁, rfl⟩ := (scalarDeckSigmaMap_bijective hk).2 φ₁
  obtain ⟨ξ₂, rfl⟩ := (scalarDeckSigmaMap_bijective hk).2 φ₂
  rw [scalarActLiftG_injective hk hopen hsc hF_cont hF_mem h]

/-- Every orbit of `scalarActLiftG` on `liftSetG k U₀ F` has cardinality `k`. -/
theorem natCard_orbit_scalarActLiftG (hk : 1 ≤ k) (hne : U₀.Nonempty) (G : liftSetG k U₀ F) :
    Nat.card (Set.range fun ξ : rootsOfUnity k ℂ ↦ scalarActLiftG hk U₀ F ξ G) = k := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hinj : Injective (fun ξ : rootsOfUnity k ℂ ↦ scalarActLiftG hk U₀ F ξ G) := fun ξ₁ ξ₂ h ↦ by
    have hinv : scalarActLiftG hk U₀ F (ξ₁⁻¹ * ξ₂) G = G := by
      change scalarActLiftG hk U₀ F ξ₁ G = scalarActLiftG hk U₀ F ξ₂ G at h
      rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Equiv.Perm.one_apply]
    exact inv_mul_eq_one.mp ((scalarActLiftG_eq_self_iff hk hne (ξ₁⁻¹ * ξ₂) G).mp hinv)
  rw [← Nat.card_congr (Equiv.ofInjective _ hinj), Complex.card_rootsOfUnity k]

/-! ### 2. Proposition 6.6 (`\label{prp_noaction}`): lifting to $\widetilde{W}_k$ -/

/-- Lifting `G : C(↥U₀, ↥(omegaTildeK k))` through `rhoWTildeK k` on a simply connected open
domain `U₀`. -/
theorem exists_lift_rhoWTildeK (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (G : C(↥U₀, ↥(omegaTildeK k))) :
    ∃ H : C(↥U₀, ↥(wTildeK k)), ∀ z : ↥U₀, rhoWTildeK k (H z) = G z := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  obtain ⟨p₀, hp₀⟩ := (isDoubleCover_rhoWTildeK k).surjective (G ⟨z₀, hz₀⟩)
  obtain ⟨H, ⟨-, hcomp⟩, -⟩ :=
    (isDoubleCover_rhoWTildeK k).isCoveringMap.existsUnique_continuousMap_lifts G ⟨z₀, hz₀⟩ p₀ hp₀
  exact ⟨H, congrFun hcomp⟩

/-- The map $G_\tau = \rho \circ \tau \circ H$ associated to a lift $H$ and
$\tau \in \mathrm{Aut}_{\mathfrak{s}_k}$. -/
noncomputable def deckSMapLiftG (hk : 1 ≤ k) (H : C(↥U₀, ↥(wTildeK k)))
    (τ : deck (sMapWTildeK k hk)) : C(↥U₀, ↥(omegaTildeK k)) :=
  (ContinuousMap.mk (rhoWTildeK k) (continuous_rhoWTildeK k)).comp
    ((ContinuousMap.ofClass τ.1).comp H)

/-- Definitional unfolding of `deckSMapLiftG`. -/
theorem deckSMapLiftG_def (hk : 1 ≤ k) (H : C(↥U₀, ↥(wTildeK k))) (τ : deck (sMapWTildeK k hk)) :
    deckSMapLiftG hk H τ = (ContinuousMap.mk (rhoWTildeK k) (continuous_rhoWTildeK k)).comp
      ((ContinuousMap.ofClass τ.1).comp H) := by rfl

@[simp, grind =]
theorem deckSMapLiftG_apply (hk : 1 ≤ k) (H : C(↥U₀, ↥(wTildeK k)))
    (τ : deck (sMapWTildeK k hk)) (z : ↥U₀) :
    deckSMapLiftG hk H τ z = rhoWTildeK k (τ.1 (H z)) := by rfl

/-- If $G \in \mathcal{G}$ and $\rho \circ H = G$, then $G_\tau = \rho \circ \tau \circ H \in
\mathcal{G}$ for every $\tau \in \mathrm{Aut}_{\mathfrak{s}_k}$. -/
theorem deckSMapLiftG_mem (hk : 1 ≤ k) {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F)
    {H : C(↥U₀, ↥(wTildeK k))} (hH : ∀ z : ↥U₀, rhoWTildeK k (H z) = G z)
    (τ : deck (sMapWTildeK k hk)) : deckSMapLiftG hk H τ ∈ liftSetG k U₀ F := fun z ↦ by
  have h2 : sMap k (τ.1 (H z)).1 = sMap k (H z).1 := by
    rw [← val_sMapWTildeK k hk, ← val_sMapWTildeK k hk]
    exact congrArg Subtype.val (congrFun (deck.comp_eq τ) (H z))
  rw [deckSMapLiftG_apply, val_rhoWTildeK, ← rhoMap_sMap, h2, rhoMap_sMap, ← val_rhoWTildeK,
    hH z, hG z]

/-- The map $\tau \mapsto G_\tau$ is injective on $\mathrm{Aut}_{\mathfrak{s}_k}$ on nonempty `U₀`.
-/
theorem injective_deckSMapLiftG (hk : 1 ≤ k) (hne : U₀.Nonempty) (H : C(↥U₀, ↥(wTildeK k))) :
    Injective (deckSMapLiftG hk H) := fun τ₁ τ₂ h ↦ by
  obtain ⟨z₀raw, hz₀raw⟩ := hne
  let z₀ : ↥U₀ := ⟨z₀raw, hz₀raw⟩
  have hrho : rhoWTildeK k (τ₁.1 (H z₀)) = rhoWTildeK k (τ₂.1 (H z₀)) := by
    simpa only [deckSMapLiftG_apply] using congrArg (fun f : C(↥U₀, ↥(omegaTildeK k)) ↦ f z₀) h
  have hs_eq : (τ₁.1 (H z₀)).1.2.1 = (τ₂.1 (H z₀)).1.2.1 := by
    have hp := (congrFun (deck.comp_eq τ₁) (H z₀)).trans (congrFun (deck.comp_eq τ₂) (H z₀)).symm
    simpa only [Function.comp_apply, val_sMapWTildeK, sMap_snd] using
      congrArg (fun q : ↥wTilde ↦ q.1.2.1) hp
  have hp_eq : τ₁.1 (H z₀) = τ₂.1 (H z₀) :=
    ((isDoubleCover_rhoWTildeK k).eq_or_eq_sheetSwap_of_proj_eq hrho).elim id fun hswap ↦ by
      rw [← gammaDeckWTildeK_eq_sheetSwap k] at hswap
      have hs_neg : (τ₁.1 (H z₀)).1.2.1 = -(τ₂.1 (H z₀)).1.2.1 := by
        simpa only [coe_gammaDeckWTildeK, val_gammaWTildeK, gammaMap_snd_val] using
          congrArg (fun q : ↥(wTildeK k) ↦ q.1.2.1) hswap
      have hzero : (τ₂.1 (H z₀)).1.2.1 = 0 := funext fun i ↦ by
        have hc := congrFun (hs_eq.symm.trans hs_neg) i; simp only [Pi.neg_apply] at hc
        exact (mul_eq_zero.mp (by linear_combination hc : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
      have hvec := (mem_complexUnitSphere_iff.mp (τ₂.1 (H z₀)).1.2.2).2
      rw [hzero] at hvec; simp [vecSq_def] at hvec
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  exact TauCeti.Deck.eq_of_apply_eq (isCoveringMap_sMapWTildeK hk) τ₁ τ₂ hp_eq

/-- Every one of the $k^2$ elements of $\mathcal{G}$ is recovered uniquely as $G_\tau$ for
$\tau \in \mathrm{Aut}_{\mathfrak{s}_k}$. -/
theorem bijective_deckSMapLiftG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F)
    {H : C(↥U₀, ↥(wTildeK k))} (hH : ∀ z : ↥U₀, rhoWTildeK k (H z) = G z) :
    Bijective (fun τ : deck (sMapWTildeK k hk) ↦
      (⟨deckSMapLiftG hk H τ, deckSMapLiftG_mem hk hG hH τ⟩ : liftSetG k U₀ F)) := by
  have _ : Fintype (deck (sMapWTildeK k hk)) := @Fintype.ofFinite _ (finite_deck_sMap hk)
  have _ : Fintype (liftSetG k U₀ F) :=
    @Fintype.ofFinite _ (finite_liftSetG hk hopen hsc hF_cont hF_mem)
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ injective_deckSMapLiftG hk hsc.nonempty H (congrArg Subtype.val h), ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_deck_sMap hk,
    natCard_liftSetG hk hopen hsc hF_cont hF_mem]

/-- Bijection $\mathrm{Aut}_{\mathfrak{s}_k} \simeq \mathcal{G}$ induced by a lift `H`. -/
noncomputable def equiv_deckSMap_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F)
    {H : C(↥U₀, ↥(wTildeK k))} (hH : ∀ z : ↥U₀, rhoWTildeK k (H z) = G z) :
    deck (sMapWTildeK k hk) ≃ liftSetG k U₀ F :=
  Equiv.ofBijective _ (bijective_deckSMapLiftG hk hopen hsc hF_cont hF_mem hG hH)

@[simp]
theorem equiv_deckSMap_liftSetG_apply (hk : 1 ≤ k) (hopen : IsOpen U₀)
    (hsc : IsSimplyConnected U₀) (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F)
    {H : C(↥U₀, ↥(wTildeK k))} (hH : ∀ z : ↥U₀, rhoWTildeK k (H z) = G z)
    (τ : deck (sMapWTildeK k hk)) :
    (equiv_deckSMap_liftSetG hk hopen hsc hF_cont hF_mem hG hH τ).1 = deckSMapLiftG hk H τ := by
  rfl

private lemma rotActionW_gammaMap (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rotActionW ξ η (gammaMap p) = gammaMap (rotActionW ξ (star η) p) := by
  refine Prod.ext (funext fun i ↦ ?_)
    (Subtype.ext <| by simp only [rotActionW_snd, gammaMap_snd_val])
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, rotActionW_fst, rotActionC2_zero_coord,
      rotActionC2_one_coord, gammaMap_fst_zero, gammaMap_fst_one, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_neg] <;> ring

/-- Switching the lift $H$ to $\Gamma \circ H$ replaces $\xi A_\eta$ by $\xi A_{\bar{\eta}}$. -/
theorem deckSMapLiftG_gamma_rotAction (hk : 1 ≤ k) (H : C(↥U₀, ↥(wTildeK k))) {ξ η : ℂ}
    (h : (ξ ^ k = 1 ∧ η ^ k = 1) ∨ (ξ ^ k = -1 ∧ η ^ k = -1)) :
    deckSMapLiftG hk ((ContinuousMap.ofClass (gammaWTildeK k)).comp H)
        (rotActionDeckSMap hk ξ η h) =
      deckSMapLiftG hk H (rotActionDeckSMap hk ξ (star η)
        (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← map_pow, h1, h2])) := by
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  rw [deckSMapLiftG_apply, deckSMapLiftG_apply, val_rhoWTildeK, val_rhoWTildeK,
    val_rotActionDeckSMap, val_rotActionDeckSMap]
  change rhoMap (rotActionW ξ η (gammaWTildeK k (H z)).1) = rhoMap (rotActionW ξ (star η) (H z).1)
  rw [val_gammaWTildeK, rotActionW_gammaMap, rhoMap_gammaMap]

/-- Lift dependence: for $k \ge 2$ and any lift $H$ on a nonempty domain $U_0$, $G_\tau$ changes
when $H$ is replaced by $\Gamma \circ H$. -/
theorem deckSMapLiftG_depends_on_lift (hk : 2 ≤ k) (hne : U₀.Nonempty) (H : C(↥U₀, ↥(wTildeK k))) :
    ∃ τ : deck (sMapWTildeK k (by omega)),
      deckSMapLiftG (by omega) ((ContinuousMap.ofClass (gammaWTildeK k)).comp H) τ ≠
        deckSMapLiftG (by omega) H τ := by
  have hk1 : 1 ≤ k := by omega
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨rotActionDeckSMap hk1 Complex.I Complex.I (Or.inr ⟨Complex.I_sq, Complex.I_sq⟩), ?_⟩
    rw [deckSMapLiftG_gamma_rotAction hk1 H]; intro heq
    have hdeck := injective_deckSMapLiftG hk1 hne H heq
    rw [rotActionDeckSMap_eq_iff hk1] at hdeck
    rcases hdeck with ⟨-, h⟩ | ⟨h, -⟩ <;> norm_num [Complex.ext_iff] at h
  · let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
    have hη_prim : IsPrimitiveRoot η k := Complex.isPrimitiveRoot_exp k (by omega)
    have hη_ne_star : star η ≠ η := fun hstar ↦ by
      have hsq : η ^ 2 = 1 := by
        simpa only [sq, hstar] using mul_star_eq_one_of_pow_pm_one hk1 (Or.inl hη_prim.pow_eq_one)
      have := Nat.le_of_dvd (by decide) ((hη_prim.pow_eq_one_iff_dvd 2).mp hsq); omega
    refine ⟨rotActionDeckSMap hk1 1 η (Or.inl ⟨one_pow k, hη_prim.pow_eq_one⟩), ?_⟩
    rw [deckSMapLiftG_gamma_rotAction hk1 H]; intro heq
    have hdeck := injective_deckSMapLiftG hk1 hne H heq
    rw [rotActionDeckSMap_eq_iff hk1] at hdeck
    exact hdeck.elim (fun ⟨_, hsame⟩ ↦ hη_ne_star hsame) fun ⟨h1, _⟩ ↦ by norm_num at h1

/-! ### 3. Definition 6.7 and Lemma 6.8 (`\label{lmm_TG}`): operator $T$ and dihedral group -/

/-- Componentwise conjugation preserves `omegaTilde`. -/
theorem star_mem_omegaTilde_iff {z : Fin 4 → ℂ} : star z ∈ omegaTilde ↔ z ∈ omegaTilde := by
  simp only [mem_omegaTilde_iff, vecSq_star, quadNormSq_star, star_ne_zero]

/-- Componentwise conjugation preserves `omegaTildeK k`. -/
theorem star_mem_omegaTildeK_iff {z : Fin 4 → ℂ} : star z ∈ omegaTildeK k ↔ z ∈ omegaTildeK k := by
  simp only [mem_omegaTildeK_iff, vecSq_star, quadNormSq_star, star_ne_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show p1Poly k (star z 0) (star (vecSq z)) = star (p1Poly k (z 0) (vecSq z)) from
    (map_p1Poly (starRingEnd ℂ) k (z 0) (vecSq z)).symm, star_ne_zero]

/-- The conjugate-reflection operator $(TG)(z) = \overline{G(\bar{z})}$ on $\mathbb{C} \to
\mathbb{C}^4$. -/
def conjOpC4 (G : ℂ → Fin 4 → ℂ) (z : ℂ) : Fin 4 → ℂ := star (G (star z))

/-- Definitional unfolding of `conjOpC4`. -/
theorem conjOpC4_def (G : ℂ → Fin 4 → ℂ) : conjOpC4 G = fun z ↦ star (G (star z)) := by rfl

@[simp, grind =]
theorem conjOpC4_apply (G : ℂ → Fin 4 → ℂ) (z : ℂ) : conjOpC4 G z = star (G (star z)) := by rfl

/-- `conjOpC4` is an involution. -/
@[simp]
theorem conjOpC4_conjOpC4 (G : ℂ → Fin 4 → ℂ) : conjOpC4 (conjOpC4 G) = G :=
  funext fun _ ↦ by simp [conjOpC4_apply]

/-- `conjOpC4` is anti-equivariant under complex scalar multiplication. -/
theorem conjOpC4_smul (ξ : ℂ) (G : ℂ → Fin 4 → ℂ) :
    conjOpC4 (fun z ↦ ξ • G z) = fun z ↦ star ξ • conjOpC4 G z :=
  funext fun _ ↦ by simp [conjOpC4_apply, star_smul]

/-- $F$ is a stem function on $U_0$ iff $T(\phi \circ F) = \phi \circ F$ on $U_0$. -/
theorem isStemFunction_iff_conjOpC4_eqOn :
    IsStemFunction U₀ F ↔
      Set.EqOn (conjOpC4 (fun z ↦ phiLinearEquiv (F z))) (fun z ↦ phiLinearEquiv (F z)) U₀ :=
  ⟨fun hF _ hz ↦ by rw [conjOpC4_apply, hF hz, phiLinearEquiv_complexConj, star_star],
    fun hEq _ hz ↦ phiLinearEquiv.injective <| by
      rw [phiLinearEquiv_complexConj]
      simpa only [conjOpC4_apply, star_star] using congrArg star (hEq hz)⟩

/-- Induced operator $T$ on `C(↥U₀, ↥(omegaTildeK k))` for conjugate-symmetric `U₀`. -/
def conjOpLiftG (hsym : IsConjSymmetric U₀) (G : C(↥U₀, ↥(omegaTildeK k))) :
    C(↥U₀, ↥(omegaTildeK k)) where
  toFun z := ⟨star (G ⟨star z.1, hsym z.2⟩).1, star_mem_omegaTildeK_iff.mpr (G _).2⟩
  continuous_toFun := (continuous_star.comp (continuous_subtype_val.comp (G.continuous.comp
    ((continuous_star.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _

/-- Definitional unfolding of `conjOpLiftG`. -/
theorem conjOpLiftG_def (hsym : IsConjSymmetric U₀) (G : C(↥U₀, ↥(omegaTildeK k))) (z : ↥U₀) :
    conjOpLiftG hsym G z =
      ⟨star (G ⟨star z.1, hsym z.2⟩).1, star_mem_omegaTildeK_iff.mpr (G _).2⟩ := by rfl

@[simp, grind =]
theorem val_conjOpLiftG (hsym : IsConjSymmetric U₀) (G : C(↥U₀, ↥(omegaTildeK k))) (z : ↥U₀) :
    (conjOpLiftG hsym G z).1 = star (G ⟨star z.1, hsym z.2⟩).1 := by rfl

/-- `conjOpLiftG` is an involution: $T(TG) = G$. -/
@[simp]
theorem conjOpLiftG_involutive (hsym : IsConjSymmetric U₀) (G : C(↥U₀, ↥(omegaTildeK k))) :
    conjOpLiftG hsym (conjOpLiftG hsym G) = G := by
  ext z i; simp only [val_conjOpLiftG, Pi.star_apply]
  rw [show (⟨star (star z.1), hsym (hsym z.2)⟩ : ↥U₀) = z from Subtype.ext (star_star z.1),
    star_star]

/-- If $F$ is a stem function and $G \in \mathcal{G}$, then $TG \in \mathcal{G}$. -/
theorem conjOpLiftG_mem (hsym : IsConjSymmetric U₀) (hF_stem : IsStemFunction U₀ F)
    {G : C(↥U₀, ↥(omegaTildeK k))} (hG : G ∈ liftSetG k U₀ F) :
    conjOpLiftG hsym G ∈ liftSetG k U₀ F := fun z ↦ by
  rw [val_conjOpLiftG, sigmaMap_star, hG ⟨star z.1, hsym z.2⟩, hF_stem z.2,
    phiLinearEquiv_complexConj, star_star]

/-- The permutation $T \in \mathrm{Perm}(\mathcal{G})$ induced by `conjOpLiftG`. -/
def conjOpLiftGPerm (k : ℕ) (hsym : IsConjSymmetric U₀) (hF_stem : IsStemFunction U₀ F) :
    Equiv.Perm (liftSetG k U₀ F) where
  toFun G := ⟨conjOpLiftG hsym G.1, conjOpLiftG_mem hsym hF_stem G.2⟩
  invFun G := ⟨conjOpLiftG hsym G.1, conjOpLiftG_mem hsym hF_stem G.2⟩
  left_inv G := Subtype.ext (conjOpLiftG_involutive hsym G.1)
  right_inv G := Subtype.ext (conjOpLiftG_involutive hsym G.1)

/-- Definitional unfolding of `conjOpLiftGPerm`. -/
theorem conjOpLiftGPerm_def (k : ℕ) (hsym : IsConjSymmetric U₀) (hF_stem : IsStemFunction U₀ F)
    (G : liftSetG k U₀ F) : (conjOpLiftGPerm k hsym hF_stem G).1 = conjOpLiftG hsym G.1 := by rfl

@[simp, grind =]
theorem val_conjOpLiftGPerm (k : ℕ) (hsym : IsConjSymmetric U₀) (hF_stem : IsStemFunction U₀ F)
    (G : liftSetG k U₀ F) (z : ↥U₀) :
    ((conjOpLiftGPerm k hsym hF_stem G).1 z).1 = star (G.1 ⟨star z.1, hsym z.2⟩).1 := by rfl

/-- `conjOpLiftGPerm` is an involution in `Equiv.Perm (liftSetG k U₀ F)`. -/
@[simp]
theorem conjOpLiftGPerm_mul_self (k : ℕ) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) :
    conjOpLiftGPerm k hsym hF_stem * conjOpLiftGPerm k hsym hF_stem = 1 :=
  Equiv.ext fun G ↦ Subtype.ext (conjOpLiftG_involutive hsym G.1)

private lemma star_coe_rootsOfUnity (hk : 1 ≤ k) (ξ : rootsOfUnity k ℂ) :
    star (((ξ : ℂˣ) : ℂ)) = (((ξ⁻¹ : rootsOfUnity k ℂ) : ℂˣ) : ℂ) := by
  have hmul := mul_star_eq_one_of_pow_pm_one hk (Or.inl ((mem_rootsOfUnity' k ξ.1).mp ξ.2))
  have hne : ((ξ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero (ξ : ℂˣ)
  rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
  exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

/-- Anti-equivariance: for $\xi \in U_k$, $T(\xi G) = \bar{\xi}\,TG = \xi^{-1}\,TG$. -/
theorem conjOpLiftGPerm_scalarActLiftG (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) (ξ : rootsOfUnity k ℂ) (G : liftSetG k U₀ F) :
    conjOpLiftGPerm k hsym hF_stem (scalarActLiftG hk U₀ F ξ G) =
      scalarActLiftG hk U₀ F ξ⁻¹ (conjOpLiftGPerm k hsym hF_stem G) := by
  apply Subtype.ext; ext z i
  simp only [val_conjOpLiftGPerm, scalarActLiftG_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul', star_coe_rootsOfUnity hk ξ]

/-- Dihedral commutation relation: `T * (ξ • -) * T = ξ⁻¹ • -`. -/
theorem conjOpLiftGPerm_conj_scalarActLiftG (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) (ξ : rootsOfUnity k ℂ) :
    conjOpLiftGPerm k hsym hF_stem * scalarActLiftG hk U₀ F ξ * conjOpLiftGPerm k hsym hF_stem =
      scalarActLiftG hk U₀ F ξ⁻¹ := Equiv.ext fun G ↦ by
  simp only [Equiv.Perm.mul_apply, conjOpLiftGPerm_scalarActLiftG hk hsym hF_stem ξ]
  rw [show conjOpLiftGPerm k hsym hF_stem (conjOpLiftGPerm k hsym hF_stem G) = G from
    Subtype.ext (conjOpLiftG_involutive hsym G.1)]

/-- Subgroup of `Equiv.Perm (liftSetG k U₀ F)` generated by $\mathrm{Aut}_{\sigma_k}$ and $T$. -/
noncomputable def dihedralSubgroupLiftG (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) : Subgroup (Equiv.Perm (liftSetG k U₀ F)) :=
  Subgroup.closure (Set.range (deckSigmaActLiftG hk U₀ F) ∪ {conjOpLiftGPerm k hsym hF_stem})

/-- Definitional unfolding of `dihedralSubgroupLiftG`. -/
theorem dihedralSubgroupLiftG_def (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) :
    dihedralSubgroupLiftG hk hsym hF_stem =
      Subgroup.closure
        (Set.range (deckSigmaActLiftG hk U₀ F) ∪ {conjOpLiftGPerm k hsym hF_stem}) := by rfl

/-! ### 4. Conjugate-symmetric real intersection and lifted operator $T$ on $\widetilde{W}_k$ -/

/-- Every connected, nonempty, conjugate-symmetric subset of $\mathbb{C}$ intersects $\mathbb{R}$.
-/
theorem exists_real_mem_of_isConnected_isConjSymmetric (hconn : IsConnected U₀)
    (hsym : IsConjSymmetric U₀) : ∃ x : ℝ, (x : ℂ) ∈ U₀ := by
  by_contra hno; push Not at hno
  have hsub : U₀ ⊆ {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im < 0} := fun z hz ↦
    (lt_trichotomy 0 z.im).elim Or.inl fun h ↦ h.elim
      (fun h0 ↦ absurd ((Complex.ext rfl (by simp [← h0]) : z = (z.re : ℂ)) ▸ hz) (hno z.re))
      Or.inr
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  have him (z : ℂ) : (star z).im = -z.im := by rw [Complex.star_def, Complex.conj_im]
  have hne1 : (U₀ ∩ {z : ℂ | 0 < z.im}).Nonempty := (hsub hz₀).elim (fun h ↦ ⟨z₀, hz₀, h⟩)
    fun h ↦ ⟨star z₀, hsym hz₀, show 0 < (star z₀).im by rw [him]; linarith [show z₀.im < 0 from h]⟩
  have hne2 : (U₀ ∩ {z : ℂ | z.im < 0}).Nonempty := (hsub hz₀).elim
    (fun h ↦ ⟨star z₀, hsym hz₀, show (star z₀).im < 0 by
      rw [him]; linarith [show 0 < z₀.im from h]⟩)
    fun h ↦ ⟨z₀, hz₀, h⟩
  obtain ⟨w, -, hp, hn⟩ := hconn.isPreconnected _ _
    (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const) hsub hne1 hne2
  linarith [show 0 < w.im from hp, show w.im < 0 from hn]

/-- No $s \in \mathcal{S}$ satisfies $\bar{s} = -s$ (purely imaginary vectors have
$\mathrm{Re}(\underline{s}^2) \le 0$). -/
theorem star_ne_neg_of_mem_complexUnitSphere {s : Fin 4 → ℂ} (hs : s ∈ complexUnitSphere) :
    star s ≠ -s := fun h ↦ by
  have hre (m : Fin 4) : (s m).re = 0 := by
    have hm := congrArg Complex.re (congrFun h m)
    simp only [Pi.star_apply, Pi.neg_apply, Complex.star_def, Complex.conj_re, Complex.neg_re] at hm
    linarith
  have hsq (m : Fin 4) : (s m ^ 2).re = -((s m).im ^ 2) := by
    simp only [sq, Complex.mul_re, hre m, zero_mul, zero_sub]
  have hvec := congrArg Complex.re (mem_complexUnitSphere_iff.mp hs).2
  rw [vecSq_def, Complex.add_re, Complex.add_re, hsq 1, hsq 2, hsq 3, Complex.one_re] at hvec
  nlinarith [sq_nonneg (s 1).im, sq_nonneg (s 2).im, sq_nonneg (s 3).im]

/-- Componentwise conjugation on $\mathbb{C}^2 \times \mathcal{S}$. -/
def conjW (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (Fin 2 → ℂ) × ↥complexUnitSphere :=
  (star p.1, ⟨star p.2.1, star_mem_complexUnitSphere_iff.mpr p.2.2⟩)

/-- Definitional unfolding of `conjW`. -/
theorem conjW_def (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    conjW p = (star p.1, ⟨star p.2.1, star_mem_complexUnitSphere_iff.mpr p.2.2⟩) := by rfl

@[simp, grind =]
theorem conjW_fst (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (conjW p).1 = star p.1 := by rfl

@[simp, grind =]
theorem conjW_snd_val (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : (conjW p).2.1 = star p.2.1 := by rfl

/-- `conjW` is an involution. -/
@[simp]
theorem conjW_conjW (p : (Fin 2 → ℂ) × ↥complexUnitSphere) : conjW (conjW p) = p :=
  Prod.ext (star_star p.1) (Subtype.ext (star_star p.2.1))

/-- `conjW` is continuous. -/
@[fun_prop]
theorem continuous_conjW : Continuous conjW :=
  (continuous_star.comp continuous_fst).prodMk
    ((continuous_star.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

/-- `rhoMap` commutes with conjugation: `rhoMap (conjW p) = star (rhoMap p)`. -/
@[simp]
theorem rhoMap_conjW (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    rhoMap (conjW p) = star (rhoMap p) := by
  ext i; fin_cases i <;> simp [conjW_def, rhoMap_def, star_mul']

/-- `sMapC2 k` commutes with componentwise conjugation. -/
@[simp]
theorem sMapC2_star (k : ℕ) (u : Fin 2 → ℂ) : sMapC2 k (star u) = star (sMapC2 k u) := by
  ext i; fin_cases i <;>
    simp [sMapC2_def, map_p0Poly (starRingEnd ℂ), map_p1Poly (starRingEnd ℂ), star_mul']

/-- `sMap k` commutes with `conjW`. -/
@[simp]
theorem sMap_conjW (k : ℕ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    sMap k (conjW p) = conjW (sMap k p) :=
  Prod.ext (by simp only [sMap_fst, conjW_fst, sMapC2_star])
    (Subtype.ext <| by simp only [sMap_snd, conjW_snd_val])

/-- `conjW` preserves `wTilde`. -/
theorem conjW_mem_wTilde_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    conjW p ∈ wTilde ↔ p ∈ wTilde := by
  rw [← rhoMap_preimage_omegaTilde, mem_preimage, mem_preimage, rhoMap_conjW,
    star_mem_omegaTilde_iff]

/-- `conjW` preserves `wTildeK k`. -/
theorem conjW_mem_wTildeK_iff {p : (Fin 2 → ℂ) × ↥complexUnitSphere} :
    conjW p ∈ wTildeK k ↔ p ∈ wTildeK k := by
  rw [← rhoMap_preimage_omegaTildeK k, mem_preimage, mem_preimage, rhoMap_conjW,
    star_mem_omegaTildeK_iff]

/-- `conjW` conjugates `ξ` and fixes the real matrix `A_η` in `rotActionW ξ η`. -/
theorem conjW_rotActionW (ξ η : ℂ) (p : (Fin 2 → ℂ) × ↥complexUnitSphere) :
    conjW (rotActionW ξ η p) = rotActionW (star ξ) η (conjW p) := by
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext <| by simp only [conjW_snd_val, rotActionW_snd])
  simp only [conjW_fst, rotActionW_fst, Pi.star_apply]
  fin_cases i <;>
    simp [rotActionC2_zero_coord, rotActionC2_one_coord, star_mul', star_sub, star_add]

/-- The lift set $\mathcal{G}' = \{G' : \mathcal{U} \to \widetilde{W}_k \mid
\mathfrak{s}_k \circ G' = F'\}$. -/
def liftSetGPrime (k : ℕ) (U₀ : Set ℂ) (F' : C(↥U₀, ↥wTilde)) : Set C(↥U₀, ↥(wTildeK k)) :=
  {G' | ∀ z : ↥U₀, sMap k (G' z).1 = (F' z).1}

/-- Definitional unfolding of `liftSetGPrime`. -/
theorem liftSetGPrime_def (k : ℕ) (U₀ : Set ℂ) (F' : C(↥U₀, ↥wTilde)) :
    liftSetGPrime k U₀ F' =
      {G' : C(↥U₀, ↥(wTildeK k)) | ∀ z : ↥U₀, sMap k (G' z).1 = (F' z).1} := by rfl

@[simp, grind =]
theorem mem_liftSetGPrime_iff {F' : C(↥U₀, ↥wTilde)} {G' : C(↥U₀, ↥(wTildeK k))} :
    G' ∈ liftSetGPrime k U₀ F' ↔ ∀ z : ↥U₀, sMap k (G' z).1 = (F' z).1 := by rfl

/-- Conjugate-reflection operator $T$ on `C(↥U₀, ↥wTilde)`. -/
def conjOpWTilde (hsym : IsConjSymmetric U₀) (F' : C(↥U₀, ↥wTilde)) : C(↥U₀, ↥wTilde) where
  toFun z := ⟨conjW (F' ⟨star z.1, hsym z.2⟩).1, conjW_mem_wTilde_iff.mpr (F' _).2⟩
  continuous_toFun := (continuous_conjW.comp (continuous_subtype_val.comp (F'.continuous.comp
    ((continuous_star.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _

/-- Definitional unfolding of `conjOpWTilde`. -/
theorem conjOpWTilde_def (hsym : IsConjSymmetric U₀) (F' : C(↥U₀, ↥wTilde)) (z : ↥U₀) :
    conjOpWTilde hsym F' z =
      ⟨conjW (F' ⟨star z.1, hsym z.2⟩).1, conjW_mem_wTilde_iff.mpr (F' _).2⟩ := by rfl

@[simp, grind =]
theorem val_conjOpWTilde (hsym : IsConjSymmetric U₀) (F' : C(↥U₀, ↥wTilde)) (z : ↥U₀) :
    (conjOpWTilde hsym F' z).1 = conjW (F' ⟨star z.1, hsym z.2⟩).1 := by rfl

/-- Conjugate-reflection operator $T$ on `C(↥U₀, ↥(wTildeK k))`. -/
def conjOpLiftGPrime (hsym : IsConjSymmetric U₀) (G' : C(↥U₀, ↥(wTildeK k))) :
    C(↥U₀, ↥(wTildeK k)) where
  toFun z := ⟨conjW (G' ⟨star z.1, hsym z.2⟩).1, conjW_mem_wTildeK_iff.mpr (G' _).2⟩
  continuous_toFun := (continuous_conjW.comp (continuous_subtype_val.comp (G'.continuous.comp
    ((continuous_star.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _

/-- Definitional unfolding of `conjOpLiftGPrime`. -/
theorem conjOpLiftGPrime_def (hsym : IsConjSymmetric U₀) (G' : C(↥U₀, ↥(wTildeK k))) (z : ↥U₀) :
    conjOpLiftGPrime hsym G' z =
      ⟨conjW (G' ⟨star z.1, hsym z.2⟩).1, conjW_mem_wTildeK_iff.mpr (G' _).2⟩ := by rfl

@[simp, grind =]
theorem val_conjOpLiftGPrime (hsym : IsConjSymmetric U₀) (G' : C(↥U₀, ↥(wTildeK k))) (z : ↥U₀) :
    (conjOpLiftGPrime hsym G' z).1 = conjW (G' ⟨star z.1, hsym z.2⟩).1 := by rfl

/-- `rhoWTildeK k` intertwines `conjOpLiftGPrime` and `conjOpLiftG`. -/
theorem rhoWTildeK_conjOpLiftGPrime (hsym : IsConjSymmetric U₀) (G' : C(↥U₀, ↥(wTildeK k)))
    (z : ↥U₀) :
    rhoWTildeK k (conjOpLiftGPrime hsym G' z) =
      conjOpLiftG hsym ((ContinuousMap.mk (rhoWTildeK k) (continuous_rhoWTildeK k)).comp G') z :=
  Subtype.ext <| by
    simp only [val_rhoWTildeK, val_conjOpLiftGPrime, val_conjOpLiftG, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, rhoMap_conjW]

/-- Every $\rho$-lift $H$ of a $T$-fixed map $G$ on a connected conjugate-symmetric domain
satisfies $TH = H$. -/
theorem conjOpLiftGPrime_eq_self_of_rho_conjFixed (hconn : IsConnected U₀)
    (hsym : IsConjSymmetric U₀) {G : C(↥U₀, ↥(omegaTildeK k))} (hG_fix : conjOpLiftG hsym G = G)
    {H : C(↥U₀, ↥(wTildeK k))} (hH : ∀ z : ↥U₀, rhoWTildeK k (H z) = G z) :
    conjOpLiftGPrime hsym H = H := by
  have _ : PreconnectedSpace ↥U₀ := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  obtain ⟨x₀, hx₀⟩ := exists_real_mem_of_isConnected_isConjSymmetric hconn hsym
  let z₀ : ↥U₀ := ⟨(x₀ : ℂ), hx₀⟩
  have hcomp : rhoWTildeK k ∘ conjOpLiftGPrime hsym H = rhoWTildeK k ∘ H := funext fun z ↦
    Subtype.ext <| by
      simp only [Function.comp_apply, val_rhoWTildeK, val_conjOpLiftGPrime, rhoMap_conjW]
      rw [← val_rhoWTildeK, hH, ← val_conjOpLiftG hsym, hG_fix, ← hH, val_rhoWTildeK]
  refine DFunLike.ext' <| (isDoubleCover_rhoWTildeK k).isCoveringMap.eq_of_comp_eq
    (conjOpLiftGPrime hsym H).continuous H.continuous hcomp z₀ ?_
  refine ((isDoubleCover_rhoWTildeK k).eq_or_eq_sheetSwap_of_proj_eq (congrFun hcomp z₀)).elim id
    fun hswap ↦ absurd ?_ (star_ne_neg_of_mem_complexUnitSphere (H z₀).1.2.2)
  rw [← gammaDeckWTildeK_eq_sheetSwap k] at hswap
  have hreal : (⟨star z₀.1, hsym z₀.2⟩ : ↥U₀) = z₀ := Subtype.ext (by simp [z₀])
  simpa only [val_conjOpLiftGPrime, hreal, conjW_snd_val, coe_gammaDeckWTildeK, val_gammaWTildeK,
    gammaMap_snd_val] using congrArg (fun q : ↥(wTildeK k) ↦ q.1.2.1) hswap

/-- Every $\rho$-lift $F' : \mathcal{U} \to \widetilde{W}$ of a stem function $F$ on a connected
conjugate-symmetric domain satisfies $TF' = F'$. -/
theorem conjOpWTilde_eq_self_of_isStem (hconn : IsConnected U₀) (hsym : IsConjSymmetric U₀)
    (hF_stem : IsStemFunction U₀ F) {F' : C(↥U₀, ↥wTilde)}
    (hF' : ∀ z : ↥U₀, (rhoWTilde (F' z)).1 = phiLinearEquiv (F z.1)) :
    conjOpWTilde hsym F' = F' := by
  have _ : PreconnectedSpace ↥U₀ := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  obtain ⟨x₀, hx₀⟩ := exists_real_mem_of_isConnected_isConjSymmetric hconn hsym
  let z₀ : ↥U₀ := ⟨(x₀ : ℂ), hx₀⟩
  have hcomp : rhoWTilde ∘ conjOpWTilde hsym F' = rhoWTilde ∘ F' := funext fun z ↦ Subtype.ext <| by
    simp only [Function.comp_apply, val_rhoWTilde, val_conjOpWTilde, rhoMap_conjW]
    rw [← val_rhoWTilde, hF' ⟨star z.1, hsym z.2⟩, hF_stem z.2, phiLinearEquiv_complexConj,
      star_star, ← hF' z, val_rhoWTilde]
  refine DFunLike.ext' <| isDoubleCover_rhoWTilde.isCoveringMap.eq_of_comp_eq
    (conjOpWTilde hsym F').continuous F'.continuous hcomp z₀ ?_
  refine (isDoubleCover_rhoWTilde.eq_or_eq_sheetSwap_of_proj_eq (congrFun hcomp z₀)).elim id
    fun hswap ↦ absurd ?_ (star_ne_neg_of_mem_complexUnitSphere (F' z₀).1.2.2)
  rw [← gammaDeckWTilde_eq_sheetSwap] at hswap
  have hreal : (⟨star z₀.1, hsym z₀.2⟩ : ↥U₀) = z₀ := Subtype.ext (by simp [z₀])
  simpa only [val_conjOpWTilde, hreal, conjW_snd_val, coe_gammaDeckWTilde, val_gammaWTilde,
    gammaMap_snd_val] using congrArg (fun q : ↥wTilde ↦ q.1.2.1) hswap

/-- Existence of a $T$-invariant $\rho$-lift $F' : \mathcal{U} \to \widetilde{W}$ of a continuous
stem function $F$ on a simply connected conjugate-symmetric open domain. -/
theorem exists_conjFixed_lift_rhoWTilde (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ F' : C(↥U₀, ↥wTilde),
      (∀ z : ↥U₀, rhoWTilde (F' z) = targetMapOmegaTilde hF_cont hF_mem z) ∧
        conjOpWTilde hsym F' = F' := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  obtain ⟨p₀, hp₀⟩ := isDoubleCover_rhoWTilde.surjective
    (targetMapOmegaTilde hF_cont hF_mem ⟨z₀, hz₀⟩)
  obtain ⟨F', ⟨-, hcomp⟩, -⟩ :=
    isDoubleCover_rhoWTilde.isCoveringMap.existsUnique_continuousMap_lifts
      (targetMapOmegaTilde hF_cont hF_mem) ⟨z₀, hz₀⟩ p₀ hp₀
  have hF'_eq : ∀ z : ↥U₀, rhoWTilde (F' z) = targetMapOmegaTilde hF_cont hF_mem z := congrFun hcomp
  exact ⟨F', hF'_eq, conjOpWTilde_eq_self_of_isStem hsc.isPathConnected.isConnected hsym hF_stem
    fun z ↦ by rw [hF'_eq z, val_targetMapOmegaTilde]⟩

/-- `conjOpLiftGPrime` is an involution: $T(TG') = G'$. -/
@[simp]
theorem conjOpLiftGPrime_involutive (hsym : IsConjSymmetric U₀) (G' : C(↥U₀, ↥(wTildeK k))) :
    conjOpLiftGPrime hsym (conjOpLiftGPrime hsym G') = G' :=
  ContinuousMap.ext fun z ↦ Subtype.ext <| by
    rw [val_conjOpLiftGPrime, val_conjOpLiftGPrime,
      show (⟨star (star z.1), hsym (hsym z.2)⟩ : ↥U₀) = z from Subtype.ext (star_star z.1),
      conjW_conjW]

/-- If $TF' = F'$ and $G' \in \mathcal{G}'$, then $TG' \in \mathcal{G}'$. -/
theorem conjOpLiftGPrime_mem (hsym : IsConjSymmetric U₀) {F' : C(↥U₀, ↥wTilde)}
    (hF'_fix : conjOpWTilde hsym F' = F') {G' : C(↥U₀, ↥(wTildeK k))}
    (hG' : G' ∈ liftSetGPrime k U₀ F') : conjOpLiftGPrime hsym G' ∈ liftSetGPrime k U₀ F' :=
  fun z ↦ by
    rw [val_conjOpLiftGPrime, sMap_conjW, hG' ⟨star z.1, hsym z.2⟩]
    simpa only [val_conjOpWTilde] using congrArg (fun f : C(↥U₀, ↥wTilde) ↦ (f z).1) hF'_fix

/-- For each $G' \in \mathcal{G}'$, there exists a unique
$\tau_{G'} \in \mathrm{Aut}_{\mathfrak{s}_k}$ with $TG' = \tau_{G'} \circ G'$. -/
theorem existsUnique_deck_conjOpLiftGPrime (hk : 1 ≤ k) (hconn : IsConnected U₀)
    (hsym : IsConjSymmetric U₀) {F' : C(↥U₀, ↥wTilde)} (hF'_fix : conjOpWTilde hsym F' = F')
    {G' : C(↥U₀, ↥(wTildeK k))} (hG' : G' ∈ liftSetGPrime k U₀ F') :
    ∃! τ : deck (sMapWTildeK k hk),
      conjOpLiftGPrime hsym G' = (ContinuousMap.ofClass τ.1).comp G' := by
  have _ : PreconnectedSpace ↥U₀ := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  obtain ⟨z₀raw, hz₀raw⟩ := hconn.nonempty
  let z₀ : ↥U₀ := ⟨z₀raw, hz₀raw⟩
  have hTG'_mem := conjOpLiftGPrime_mem hsym hF'_fix hG'
  have hs_eq : sMapWTildeK k hk (conjOpLiftGPrime hsym G' z₀) = sMapWTildeK k hk (G' z₀) :=
    Subtype.ext <| by simpa only [val_sMapWTildeK] using (hTG'_mem z₀).trans (hG' z₀).symm
  obtain ⟨τ, hτ_at⟩ := (isRegular_sMapWTildeK hk).exists_apply_eq hs_eq.symm
  have hcomp : sMapWTildeK k hk ∘ conjOpLiftGPrime hsym G' =
      sMapWTildeK k hk ∘ ((ContinuousMap.ofClass τ.1).comp G') := funext fun z ↦ Subtype.ext <| by
    have hτz := congrArg Subtype.val (congrFun (deck.comp_eq τ) (G' z))
    simp only [Function.comp_apply, val_sMapWTildeK] at hτz ⊢
    change sMap k (conjOpLiftGPrime hsym G' z).1 = sMap k (τ.1 (G' z)).1
    rw [hTG'_mem z, hτz, hG' z]
  have hEq : conjOpLiftGPrime hsym G' = (ContinuousMap.ofClass τ.1).comp G' :=
    DFunLike.ext' <| (isCoveringMap_sMapWTildeK hk).eq_of_comp_eq
      (conjOpLiftGPrime hsym G').continuous ((ContinuousMap.ofClass τ.1).comp G').continuous hcomp
      z₀ hτ_at.symm
  exact ⟨τ, hEq, fun τ' hτ' ↦ TauCeti.Deck.eq_of_apply_eq (isCoveringMap_sMapWTildeK hk) τ' τ
    (congrArg (fun f : C(↥U₀, ↥(wTildeK k)) ↦ f z₀) (hτ'.symm.trans hEq))⟩

/-- Conjugation formula: $T((\lambda A_\mu) \circ G') = (\bar{\lambda} A_\mu) \circ (TG')$. -/
theorem conjOpLiftGPrime_rotActionDeck (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (G' : C(↥U₀, ↥(wTildeK k))) {lam mu : ℂ}
    (h : (lam ^ k = 1 ∧ mu ^ k = 1) ∨ (lam ^ k = -1 ∧ mu ^ k = -1)) :
    conjOpLiftGPrime hsym ((ContinuousMap.ofClass (rotActionDeckSMap hk lam mu h).1).comp G') =
      (ContinuousMap.ofClass (rotActionDeckSMap hk (star lam) mu
          (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← map_pow, h1, h2])).1).comp
        (conjOpLiftGPrime hsym G') := by
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  change conjW ((rotActionDeckSMap hk lam mu h).1 (G' ⟨star z.1, hsym z.2⟩)).1 =
    ((rotActionDeckSMap hk (star lam) mu _).1 (conjOpLiftGPrime hsym G' z)).1
  rw [val_rotActionDeckSMap, val_rotActionDeckSMap, val_conjOpLiftGPrime, conjW_rotActionW]

/-- The deck transformation $\tau_{G'}$ with $TG' = \tau_{G'} \circ G'$ is a pure scalar
$(u, s) \mapsto (\xi u, s)$ with $\xi \in U_k$. -/
theorem exists_rootOfUnity_deck_conjOpLiftGPrime (hk : 1 ≤ k) (hconn : IsConnected U₀)
    (hsym : IsConjSymmetric U₀) {F' : C(↥U₀, ↥wTilde)} (hF'_fix : conjOpWTilde hsym F' = F')
    {G' : C(↥U₀, ↥(wTildeK k))} (hG' : G' ∈ liftSetGPrime k U₀ F') :
    ∃! ξ : rootsOfUnity k ℂ,
      conjOpLiftGPrime hsym G' = (ContinuousMap.ofClass (rootsDeckHom hk (ξ, 1)).1).comp G' := by
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  obtain ⟨z₀raw, hz₀raw⟩ := hconn.nonempty
  let z₀ : ↥U₀ := ⟨z₀raw, hz₀raw⟩
  obtain ⟨τ, hτ, -⟩ := existsUnique_deck_conjOpLiftGPrime hk hconn hsym hF'_fix hG'
  obtain ⟨α, β, hsame, rfl⟩ := exists_rotActionDeckSMap_eq hk τ
  have hTT : G' = (ContinuousMap.ofClass (rotActionDeckSMap hk (star α) β
      (by rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← map_pow, h1, h2]) *
      rotActionDeckSMap hk α β hsame).1).comp G' := by
    have h1 := congrArg (conjOpLiftGPrime hsym) hτ
    rwa [conjOpLiftGPrime_involutive, conjOpLiftGPrime_rotActionDeck hk hsym G' hsame, hτ] at h1
  have hprod := TauCeti.Deck.eq_of_apply_eq (isCoveringMap_sMapWTildeK hk) _ 1
    (congrArg (fun f : C(↥U₀, ↥(wTildeK k)) ↦ f z₀) hTT).symm
  rw [rotActionDeckSMap_mul, rotActionDeckSMap_eq_one_iff hk] at hprod
  have hβ_sq : β ^ 2 = 1 :=
    hprod.elim (fun ⟨_, hβ2⟩ ↦ by simpa only [sq] using hβ2) fun ⟨hn, _⟩ ↦ by
      have hm :=
        mul_comm α (star α) ▸ mul_star_eq_one_of_pow_pm_one hk (hsame.imp And.left And.left)
      rw [hm] at hn; norm_num at hn
  obtain ⟨ξ, hξ_eq⟩ := exists_rootsDeckHom_left_of_sq_one hk hsame hβ_sq
  rw [hξ_eq] at hτ
  refine ⟨ξ, hτ, fun ξ' hξ' ↦ ?_⟩
  have hdeck := TauCeti.Deck.eq_of_apply_eq (isCoveringMap_sMapWTildeK hk) _ _
    (congrArg (fun f : C(↥U₀, ↥(wTildeK k)) ↦ f z₀) (hξ'.symm.trans hτ))
  rw [rootsDeckHom_left_eq, rootsDeckHom_left_eq, rotActionDeckSMap_eq_iff hk] at hdeck
  exact hdeck.elim (fun ⟨hv, _⟩ ↦ rootsOfUnity.coe_injective hv) fun ⟨_, h1⟩ ↦ by norm_num at h1

/-- General transformation rule: if $TG' = \tau_\xi \circ G'$ and $G'' = (\lambda A_\mu) \circ G'$
with $\lambda^k = \mu^k = \pm 1$, then $TG'' = \tau_{\bar{\lambda}^2 \xi} \circ G''$. -/
theorem conjOpLiftGPrime_comp_rotAction (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (G' : C(↥U₀, ↥(wTildeK k))) {ξ : ℂ} (hξ : ξ ^ k = 1)
    (hTG' : conjOpLiftGPrime hsym G' =
      (ContinuousMap.ofClass (rotActionDeckSMap hk ξ 1 (Or.inl ⟨hξ, one_pow k⟩)).1).comp G')
    {lam mu : ℂ} (h : (lam ^ k = 1 ∧ mu ^ k = 1) ∨ (lam ^ k = -1 ∧ mu ^ k = -1)) :
    conjOpLiftGPrime hsym ((ContinuousMap.ofClass (rotActionDeckSMap hk lam mu h).1).comp G') =
      (ContinuousMap.ofClass (rotActionDeckSMap hk ((star lam) ^ 2 * ξ) 1 (Or.inl ⟨by
          rw [mul_pow, hξ, mul_one, ← pow_mul, mul_comm 2 k, pow_mul, ← star_pow]
          rcases h with ⟨hl, -⟩ | ⟨hl, -⟩ <;> simp [hl], one_pow k⟩)).1).comp
        ((ContinuousMap.ofClass (rotActionDeckSMap hk lam mu h).1).comp G') := by
  have hm := mul_comm lam (star lam) ▸ mul_star_eq_one_of_pow_pm_one hk (h.imp And.left And.left)
  rw [conjOpLiftGPrime_rotActionDeck hk hsym G' h, hTG']
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  change ((rotActionDeckSMap hk (star lam) mu _).1 ((rotActionDeckSMap hk ξ 1 _).1 (G' z))).1 =
    ((rotActionDeckSMap hk ((star lam) ^ 2 * ξ) 1 _).1 ((rotActionDeckSMap hk lam mu h).1 (G' z))).1
  simp only [val_rotActionDeckSMap, rotActionW_comp, mul_one, one_mul]
  congr 1; linear_combination star lam * ξ * hm.symm

/-- Scalar specialization: for $\eta \in U_k$,
$T(\tau_\eta \circ G') = \tau_{\bar{\eta}^2 \xi} \circ (\tau_\eta \circ G')$. -/
theorem conjOpLiftGPrime_comp_scalar (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (G' : C(↥U₀, ↥(wTildeK k))) {ξ : rootsOfUnity k ℂ}
    (hTG' : conjOpLiftGPrime hsym G' =
      (ContinuousMap.ofClass (rootsDeckHom hk (ξ, 1)).1).comp G')
    (η : rootsOfUnity k ℂ) :
    conjOpLiftGPrime hsym ((ContinuousMap.ofClass (rootsDeckHom hk (η, 1)).1).comp G') =
      (ContinuousMap.ofClass (rootsDeckHom hk (η⁻¹ ^ 2 * ξ, 1)).1).comp
        ((ContinuousMap.ofClass (rootsDeckHom hk (η, 1)).1).comp G') := by
  simp only [rootsDeckHom_left_eq] at hTG' ⊢
  rw [conjOpLiftGPrime_comp_rotAction hk hsym G' ((mem_rootsOfUnity' k ξ.1).mp ξ.2) hTG'
    (Or.inl ⟨(mem_rootsOfUnity' k η.1).mp η.2, one_pow k⟩)]
  congr 3; rw [rotActionDeckSMap_eq_iff hk]
  exact Or.inl ⟨by simp [star_coe_rootsOfUnity hk η], rfl⟩

/-- Rotation specialization: for $\eta \in U_k$, $A_\eta$ commutes with $T$, leaving $\tau_{G'}$
unchanged. -/
theorem conjOpLiftGPrime_comp_rotMat (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (G' : C(↥U₀, ↥(wTildeK k))) {ξ : rootsOfUnity k ℂ}
    (hTG' : conjOpLiftGPrime hsym G' =
      (ContinuousMap.ofClass (rootsDeckHom hk (ξ, 1)).1).comp G')
    (η : rootsOfUnity k ℂ) :
    conjOpLiftGPrime hsym ((ContinuousMap.ofClass (rootsDeckHom hk (1, η)).1).comp G') =
      (ContinuousMap.ofClass (rootsDeckHom hk (ξ, 1)).1).comp
        ((ContinuousMap.ofClass (rootsDeckHom hk (1, η)).1).comp G') := by
  simp only [rootsDeckHom_left_eq, rootsDeckHom_right_eq] at hTG' ⊢
  simpa only [star_one, one_pow, one_mul] using conjOpLiftGPrime_comp_rotAction hk hsym G'
    ((mem_rootsOfUnity' k ξ.1).mp ξ.2) hTG' (Or.inl ⟨one_pow k, (mem_rootsOfUnity' k η.1).mp η.2⟩)

/-! ### 5. Theorems 6.9 & 6.11 and Lemma 6.8(4): $T$-fixed lifts, stem $k$-th roots, and $D_k$ -/

/-- Existence of a $T$-fixed lift in $\mathcal{G}'$ for every $k \ge 1$. -/
theorem exists_conjFixed_liftSetGPrime (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) {F' : C(↥U₀, ↥wTilde)} (hF'_fix : conjOpWTilde hsym F' = F') :
    ∃ G' : C(↥U₀, ↥(wTildeK k)), G' ∈ liftSetGPrime k U₀ F' ∧ conjOpLiftGPrime hsym G' = G' := by
  have _ : SimplyConnectedSpace ↥U₀ := hsc.simplyConnectedSpace
  have _ : LocallyPathConnectedSpace ↥U₀ := hopen.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  obtain ⟨p₀, hp₀⟩ := (isFiniteCover_sMapWTildeK hk).surjective (F' ⟨z₀, hz₀⟩)
  obtain ⟨G'₀, ⟨-, hcomp⟩, -⟩ :=
    (isCoveringMap_sMapWTildeK hk).existsUnique_continuousMap_lifts F' ⟨z₀, hz₀⟩ p₀ hp₀
  have hG'₀ : G'₀ ∈ liftSetGPrime k U₀ F' := fun z ↦ by
    simpa only [Function.comp_apply, val_sMapWTildeK] using congrArg Subtype.val (congrFun hcomp z)
  obtain ⟨ξ, hTG'₀, -⟩ := exists_rootOfUnity_deck_conjOpLiftGPrime hk
    hsc.isPathConnected.isConnected hsym hF'_fix hG'₀
  rw [rootsDeckHom_left_eq] at hTG'₀
  have hξ_pow : (((ξ : ℂˣ) : ℂ)) ^ k = 1 := (mem_rootsOfUnity' k ξ.1).mp ξ.2
  let lam : ℂ := Complex.exp (Complex.log ((ξ : ℂˣ) : ℂ) / 2)
  have hlam_sq : lam ^ 2 = ((ξ : ℂˣ) : ℂ) := by
    dsimp only [lam]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Units.ne_zero _)]
  have hlam_k : lam ^ k = 1 ∨ lam ^ k = -1 := sq_eq_one_iff.mp <| by
    rw [← pow_mul, mul_comm k 2, pow_mul, hlam_sq, hξ_pow]
  have hstar_lam_sq : (star lam) ^ 2 * ((ξ : ℂˣ) : ℂ) = 1 := by
    have hm := mul_comm lam (star lam) ▸ mul_star_eq_one_of_pow_pm_one hk hlam_k
    rw [← hlam_sq, show (star lam) ^ 2 * lam ^ 2 = (star lam * lam) ^ 2 by ring, hm, one_pow]
  obtain ⟨mu, hsame⟩ : ∃ mu : ℂ, (lam ^ k = 1 ∧ mu ^ k = 1) ∨ (lam ^ k = -1 ∧ mu ^ k = -1) :=
    hlam_k.elim (fun h1 ↦ ⟨1, Or.inl ⟨h1, one_pow k⟩⟩) fun hm1 ↦
      ⟨Complex.exp (2 * Real.pi * Complex.I / (2 * k : ℕ)), Or.inr ⟨hm1,
        pow_eq_neg_one_of_isPrimitiveRoot_two_mul hk
          (Complex.isPrimitiveRoot_exp (2 * k) (by omega))⟩⟩
  let τ := rotActionDeckSMap hk lam mu hsame
  refine ⟨(ContinuousMap.ofClass τ.1).comp G'₀, fun z ↦ ?_, ?_⟩
  · have hτz := congrArg Subtype.val (congrFun (deck.comp_eq τ) (G'₀ z))
    simp only [Function.comp_apply, val_sMapWTildeK] at hτz; exact hτz.trans (hG'₀ z)
  · rw [conjOpLiftGPrime_comp_rotAction hk hsym G'₀ hξ_pow hTG'₀ hsame]
    refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
    change ((rotActionDeckSMap hk ((star lam) ^ 2 * ((ξ : ℂˣ) : ℂ)) 1 _).1 (τ.1 (G'₀ z))).1 =
      (τ.1 (G'₀ z)).1
    rw [val_rotActionDeckSMap, hstar_lam_sq, rotActionW_one_one]

/-- Parity fixed-point existence: for odd $k$, the involution $T$ on the finite set $\mathcal{G}$
of odd cardinality $k^2$ has a fixed point. -/
theorem exists_conjFixed_liftSetG_of_odd (hodd : Odd k) (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ G ∈ liftSetG k U₀ F, conjOpLiftG hsym G = G := by
  have _ : Fintype (liftSetG k U₀ F) :=
    @Fintype.ofFinite _ (finite_liftSetG hodd.pos hopen hsc hF_cont hF_mem)
  have hndvd : ¬2 ∣ Fintype.card (liftSetG k U₀ F) := by
    rw [← Nat.card_eq_fintype_card, natCard_liftSetG hodd.pos hopen hsc hF_cont hF_mem,
      ← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd.pow
  obtain ⟨G, hG⟩ := Equiv.Perm.exists_fixed_point_of_prime hndvd
    (by rw [pow_one, sq]; exact conjOpLiftGPerm_mul_self k hsym hF_stem :
      conjOpLiftGPerm k hsym hF_stem ^ 2 ^ 1 = 1)
  exact ⟨G.1, G.2, congrArg Subtype.val hG⟩

/-- For any $T$-fixed lift $H$ and every $\eta \in U_k$, $G_{A_\eta} = \rho \circ A_\eta \circ H$
is $T$-fixed. -/
theorem conjOpLiftG_deckSMapLiftG_rotMat (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    {H : C(↥U₀, ↥(wTildeK k))} (hH_fix : conjOpLiftGPrime hsym H = H) (η : rootsOfUnity k ℂ) :
    conjOpLiftG hsym (deckSMapLiftG hk H (rootsDeckHom hk (1, η))) =
      deckSMapLiftG hk H (rootsDeckHom hk (1, η)) := by
  have hH_star (z : ↥U₀) : conjW (H ⟨star z.1, hsym z.2⟩).1 = (H z).1 :=
    congrArg (fun f : C(↥U₀, ↥(wTildeK k)) ↦ (f z).1) hH_fix
  refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
  rw [val_conjOpLiftG, deckSMapLiftG_apply, deckSMapLiftG_apply, val_rhoWTildeK, val_rhoWTildeK,
    rootsDeckHom_right_eq, val_rotActionDeckSMap, val_rotActionDeckSMap, ← rhoMap_conjW,
    conjW_rotActionW, star_one, hH_star z]

/-- Given a $T$-fixed lift $H_0$ of $G_0 \in \mathcal{G}$, the map
$\eta \mapsto \rho \circ A_\eta \circ H_0$ bijects `rootsOfUnity k ℂ` onto the $T$-fixed elements
of `liftSetG k U₀ F`. -/
theorem bijective_rotMat_to_conjFixed_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde)
    {G₀ : C(↥U₀, ↥(omegaTildeK k))} (hG₀ : G₀ ∈ liftSetG k U₀ F)
    {H₀ : C(↥U₀, ↥(wTildeK k))} (hH₀ : ∀ z : ↥U₀, rhoWTildeK k (H₀ z) = G₀ z)
    (hH₀_fix : conjOpLiftGPrime hsym H₀ = H₀) :
    Bijective (fun η : rootsOfUnity k ℂ ↦
      (⟨⟨deckSMapLiftG hk H₀ (rootsDeckHom hk (1, η)),
          deckSMapLiftG_mem hk hG₀ hH₀ (rootsDeckHom hk (1, η))⟩,
        conjOpLiftG_deckSMapLiftG_rotMat hk hsym hH₀_fix η⟩ :
        {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1})) := by
  have _ : PreconnectedSpace ↥(wTildeK k) := preconnectedSpace_wTildeK hk
  constructor
  · intro η₁ η₂ h
    have hdeck := injective_deckSMapLiftG hk hsc.nonempty H₀
      (congrArg (fun x : {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} ↦ x.1.1) h)
    rw [rootsDeckHom_right_eq, rootsDeckHom_right_eq, rotActionDeckSMap_eq_iff hk] at hdeck
    exact hdeck.elim (fun ⟨_, hη⟩ ↦ rootsOfUnity.coe_injective hη) fun ⟨h1, _⟩ ↦ by norm_num at h1
  · rintro ⟨⟨G, hG⟩, hG_fix⟩
    obtain ⟨τ, hτ⟩ := (bijective_deckSMapLiftG hk hopen hsc hF_cont hF_mem hG₀ hH₀).2 ⟨G, hG⟩
    have hG_eq : deckSMapLiftG hk H₀ τ = G := congrArg Subtype.val hτ
    have hτH_fix : conjOpLiftGPrime hsym ((ContinuousMap.ofClass τ.1).comp H₀) =
        (ContinuousMap.ofClass τ.1).comp H₀ :=
      conjOpLiftGPrime_eq_self_of_rho_conjFixed hsc.isPathConnected.isConnected hsym hG_fix
        fun z ↦ by change rhoWTildeK k (τ.1 (H₀ z)) = G z; rw [← hG_eq, deckSMapLiftG_apply]
    obtain ⟨α, β, hsame, rfl⟩ := exists_rotActionDeckSMap_eq hk τ
    rw [conjOpLiftGPrime_rotActionDeck hk hsym H₀ hsame, hH₀_fix] at hτH_fix
    obtain ⟨z₀, hz₀⟩ := hsc.nonempty
    have hdeck := TauCeti.Deck.eq_of_apply_eq (isCoveringMap_sMapWTildeK hk) _ _
      (congrArg (fun f : C(↥U₀, ↥(wTildeK k)) ↦ f ⟨z₀, hz₀⟩) hτH_fix)
    rw [rotActionDeckSMap_eq_iff hk] at hdeck
    have hα_real : star α = α := hdeck.elim And.left fun ⟨_, hneg⟩ ↦ by
      have hβ0 : β = 0 :=
        (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * β = 0)).resolve_left two_ne_zero
      rcases hsame with ⟨-, hβ⟩ | ⟨-, hβ⟩ <;>
        rw [hβ0, zero_pow (Nat.ne_of_gt hk)] at hβ <;> norm_num at hβ
    have hα_sq : α ^ 2 = 1 := by
      simpa only [sq, hα_real] using mul_star_eq_one_of_pow_pm_one hk (hsame.imp And.left And.left)
    obtain ⟨η, hη_eq⟩ := exists_rootsDeckHom_right_of_sq_one hk hsame hα_sq
    rw [hη_eq] at hG_eq; exact ⟨η, Subtype.ext (Subtype.ext hG_eq)⟩

/-- For odd $k$, there are exactly $k$ $T$-fixed lifts in $\mathcal{G}$ (via the odd-parity
existence argument). -/
theorem natCard_conjFixed_liftSetG_of_odd (hodd : Odd k) (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Nat.card {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} = k := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hodd.pos⟩
  obtain ⟨G₀, hG₀, hG₀_fix⟩ :=
    exists_conjFixed_liftSetG_of_odd hodd hopen hsym hsc hF_stem hF_cont hF_mem
  obtain ⟨H₀, hH₀⟩ := exists_lift_rhoWTildeK hopen hsc G₀
  have hbij := bijective_rotMat_to_conjFixed_liftSetG hodd.pos hopen hsym hsc hF_cont hF_mem
    hG₀ hH₀ (conjOpLiftGPrime_eq_self_of_rho_conjFixed
      hsc.isPathConnected.isConnected hsym hG₀_fix hH₀)
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Complex.card_rootsOfUnity k]

/-- For every $k \ge 1$ (odd or even), there are exactly $k$ $T$-fixed lifts in $\mathcal{G}$. -/
theorem natCard_conjFixed_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    Nat.card {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} = k := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  obtain ⟨F', hF'_rho, hF'_fix⟩ :=
    exists_conjFixed_lift_rhoWTilde hopen hsym hsc hF_stem hF_cont hF_mem
  obtain ⟨H₀, hH₀_mem, hH₀_fix⟩ := exists_conjFixed_liftSetGPrime hk hopen hsym hsc hF'_fix
  have hG₀_mem : (ContinuousMap.mk (rhoWTildeK k) (continuous_rhoWTildeK k)).comp H₀ ∈
      liftSetG k U₀ F := fun z ↦ by
    change sigmaMap k (rhoWTildeK k (H₀ z)).1 = phiLinearEquiv (F z.1)
    rw [val_rhoWTildeK, ← rhoMap_sMap, hH₀_mem z, ← val_rhoWTilde, hF'_rho z,
      val_targetMapOmegaTilde]
  have hbij := bijective_rotMat_to_conjFixed_liftSetG hk hopen hsym hsc hF_cont hF_mem
    hG₀_mem (fun _ ↦ rfl) hH₀_fix
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Complex.card_rootsOfUnity k]

/-- Existence of a $T$-fixed lift in $\mathcal{G}$ for every $k \ge 1$. -/
theorem exists_conjFixed_liftSetG (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ G ∈ liftSetG k U₀ F, conjOpLiftG hsym G = G := by
  obtain ⟨⟨⟨G, hG⟩, hfix⟩, -⟩ := Nat.card_pos_iff.mp
    (by rw [natCard_conjFixed_liftSetG hk hopen hsym hsc hF_stem hF_cont hF_mem]; exact hk)
  exact ⟨G, hG, hfix⟩

private lemma exists_stem_kth_roots_of_natCard (hk : 1 ≤ k) (hsym : IsConjSymmetric U₀)
    (hcard : Nat.card {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} = k) :
    ∃ G : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (G m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (G m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (G m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G m z)) = phiLinearEquiv (F z)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∃ z ∈ U₀, G m₁ z ≠ G m₂ z) := by
  classical
  have _ : Fintype {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} :=
    @Fintype.ofFinite _ (Nat.card_pos_iff.mp (by rw [hcard]; exact hk)).2
  let e : Fin k ≃ {G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} :=
    (Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fin])).symm
  let Gfun : Fin k → ℂ → ℍ[ℂ] := fun m z ↦
    if hz : z ∈ U₀ then phiLinearEquiv.symm ((e m).1.1 ⟨z, hz⟩).1 else 0
  refine ⟨Gfun, fun m z hz ↦ ?_, fun m ↦ ?_, fun m z hz ↦ ?_, fun m z hz ↦ ?_, fun m₁ m₂ hne ↦ ?_⟩
  · simp only [Gfun, hz, hsym hz, ↓reduceDIte]
    apply phiLinearEquiv.injective
    rw [phiLinearEquiv_complexConj, phiLinearEquiv.apply_symm_apply,
      phiLinearEquiv.apply_symm_apply]
    have hfix := congrArg (fun f : C(↥U₀, ↥(omegaTildeK k)) ↦ (f ⟨z, hz⟩).1) (e m).2
    rw [val_conjOpLiftG] at hfix; simpa only [star_star] using congrArg star hfix
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e m).1.1.continuous).congr fun z ↦ by
      change ((e m).1.1 z).1 = phiLinearEquiv (Gfun m z.1)
      simp only [Gfun, z.2, ↓reduceDIte, phiLinearEquiv.apply_symm_apply]
  · simp only [Gfun, hz, ↓reduceDIte, phiLinearEquiv.apply_symm_apply]; exact ((e m).1.1 ⟨z, hz⟩).2
  · simp only [Gfun, hz, ↓reduceDIte, phiLinearEquiv.apply_symm_apply]; exact (e m).1.2 ⟨z, hz⟩
  · by_contra hsame; push Not at hsame
    refine hne <| e.injective <| Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦
      Subtype.ext <| phiLinearEquiv.symm.injective ?_
    simpa only [Gfun, z.2, ↓reduceDIte] using hsame z.1 z.2

/-- Existence of $k$ pairwise distinct continuous stem $k$-th roots for odd $k$ (via the parity
argument). -/
theorem exists_stem_kth_roots_odd (hodd : Odd k) (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ G : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (G m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (G m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (G m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G m z)) = phiLinearEquiv (F z)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∃ z ∈ U₀, G m₁ z ≠ G m₂ z) :=
  exists_stem_kth_roots_of_natCard hodd.pos hsym
    (natCard_conjFixed_liftSetG_of_odd hodd hopen hsym hsc hF_stem hF_cont hF_mem)

/-- Existence of $k$ pairwise distinct continuous stem $k$-th roots for every $k \ge 1$. -/
theorem exists_stem_kth_roots (hk : 1 ≤ k) (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    ∃ G : Fin k → ℂ → ℍ[ℂ],
      (∀ m, IsStemFunction U₀ (G m)) ∧
      (∀ m, ContinuousOn (fun z ↦ phiLinearEquiv (G m z)) U₀) ∧
      (∀ m, ∀ z ∈ U₀, phiLinearEquiv (G m z) ∈ omegaTildeK k) ∧
      (∀ m, ∀ z ∈ U₀, sigmaMap k (phiLinearEquiv (G m z)) = phiLinearEquiv (F z)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∃ z ∈ U₀, G m₁ z ≠ G m₂ z) :=
  exists_stem_kth_roots_of_natCard hk hsym
    (natCard_conjFixed_liftSetG hk hopen hsym hsc hF_stem hF_cont hF_mem)

/-- For `2 ≤ k`, the involution `conjOpLiftGPerm` never lies in the range of `scalarActLiftG`. -/
theorem conjOpLiftGPerm_notMem_range_scalarActLiftG (hk : 2 ≤ k) (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    conjOpLiftGPerm k hsym hF_stem ∉ MonoidHom.range (scalarActLiftG (by omega : 1 ≤ k) U₀ F) := by
  have hk1 : 1 ≤ k := by omega
  rintro ⟨ξ, hξ⟩
  obtain ⟨G₀, hG₀_mem, hG₀_fix⟩ :=
    exists_conjFixed_liftSetG hk1 hopen hsym hsc hF_stem hF_cont hF_mem
  have hT_one : conjOpLiftGPerm k hsym hF_stem = 1 := by
    have hξ1 := (scalarActLiftG_eq_self_iff hk1 hsc.nonempty ξ ⟨G₀, hG₀_mem⟩).mp
      (by rw [hξ]; exact Subtype.ext hG₀_fix)
    rw [← hξ, hξ1, map_one]
  have hcard_fix := natCard_conjFixed_liftSetG hk1 hopen hsym hsc hF_stem hF_cont hF_mem
  rw [show ({G : liftSetG k U₀ F | conjOpLiftG hsym G.1 = G.1} : Set (liftSetG k U₀ F)) = Set.univ
      from Set.eq_univ_of_forall fun G ↦ congrArg (fun p : Equiv.Perm _ ↦ (p G).1) hT_one,
    Nat.card_coe_set_eq, Set.ncard_univ, natCard_liftSetG hk1 hopen hsc hF_cont hF_mem] at hcard_fix
  nlinarith

/-- For every `2 ≤ k`, the subgroup of $\mathrm{Perm}(\mathcal{G})$ generated by
$\mathrm{Aut}_{\sigma_k}$ and $T$ is isomorphic to `DihedralGroup k`. -/
noncomputable def dihedralSubgroupLiftG_mulEquiv (hk : 2 ≤ k) (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hsc : IsSimplyConnected U₀) (hF_stem : IsStemFunction U₀ F)
    (hF_cont : ContinuousOn (fun z ↦ phiLinearEquiv (F z)) U₀)
    (hF_mem : ∀ z ∈ U₀, phiLinearEquiv (F z) ∈ omegaTilde) :
    DihedralGroup k ≃* dihedralSubgroupLiftG (by omega : 1 ≤ k) hsym hF_stem := by
  have hk1 : 1 ≤ k := by omega
  have _ : NeZero k := ⟨Nat.ne_of_gt hk1⟩
  let H := dihedralSubgroupLiftG hk1 hsym hF_stem
  let ζ_raw : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ_prim : IsPrimitiveRoot ζ_raw k := Complex.isPrimitiveRoot_exp k (by omega)
  let ζ : rootsOfUnity k ℂ := rootsOfUnity.mkOfPowEq ζ_raw hζ_prim.pow_eq_one
  have hζ_ord : orderOf ζ = k := by
    rw [← orderOf_injective ((Units.coeHom ℂ).comp (rootsOfUnity k ℂ).subtype)
      (Units.val_injective.comp Subtype.val_injective) ζ]
    change orderOf (((ζ : ℂˣ) : ℂ)) = k
    rw [rootsOfUnity.coe_mkOfPowEq]; exact hζ_prim.eq_orderOf.symm
  let r_p : Equiv.Perm (liftSetG k U₀ F) := scalarActLiftG hk1 U₀ F ζ
  let s_p : Equiv.Perm (liftSetG k U₀ F) := conjOpLiftGPerm k hsym hF_stem
  have hr_mem : r_p ∈ H := Subgroup.subset_closure (Or.inl ⟨scalarDeckSigmaMap hk1 ζ, rfl⟩)
  have hs_mem : s_p ∈ H := Subgroup.subset_closure (Or.inr rfl)
  let s : H := ⟨s_p, hs_mem⟩
  let t : H := ⟨s_p * r_p, H.mul_mem hs_mem hr_mem⟩
  have hs_sq : s * s = 1 := Subtype.ext (conjOpLiftGPerm_mul_self k hsym hF_stem)
  have ht_sq : t * t = 1 := Subtype.ext <| by
    change s_p * r_p * (s_p * r_p) = 1
    rw [show s_p * r_p * (s_p * r_p) = (s_p * r_p * s_p) * r_p by group,
      show s_p * r_p * s_p = scalarActLiftG hk1 U₀ F ζ⁻¹ from
        conjOpLiftGPerm_conj_scalarActLiftG hk1 hsym hF_stem ζ,
      show r_p = scalarActLiftG hk1 U₀ F ζ from rfl, ← map_mul, inv_mul_cancel, map_one]
  have hnot := conjOpLiftGPerm_notMem_range_scalarActLiftG hk hopen hsym hsc hF_stem hF_cont hF_mem
  have hs_ne : s ≠ 1 := fun h ↦ hnot ⟨1, (map_one _).trans (congrArg Subtype.val h).symm⟩
  have ht_ne : t ≠ 1 := fun h ↦
    hnot ⟨ζ⁻¹, by rw [map_inv, ← eq_inv_of_mul_eq_one_left (congrArg Subtype.val h)]⟩
  have hst_eq : (s * t : H).1 = r_p := by
    change s_p * (s_p * r_p) = r_p; rw [← mul_assoc, conjOpLiftGPerm_mul_self, one_mul]
  have hst_ord : orderOf (s * t) = k := by
    rw [← orderOf_injective H.subtype Subtype.val_injective (s * t), Subgroup.coe_subtype, hst_eq,
      orderOf_injective (scalarActLiftG hk1 U₀ F)
        (scalarActLiftG_injective hk1 hopen hsc hF_cont hF_mem) ζ, hζ_ord]
  have hgen : Subgroup.closure ({s, t} : Set H) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨g, hg⟩ -
    have hr_in : (⟨r_p, hr_mem⟩ : H) ∈ Subgroup.closure ({s, t} : Set H) := by
      convert Subgroup.mul_mem _ (Subgroup.subset_closure (by simp : s ∈ ({s, t} : Set H)))
        (Subgroup.subset_closure (by simp : t ∈ ({s, t} : Set H))) using 1
      exact Subtype.ext hst_eq.symm
    have hmap : H ≤ (Subgroup.closure ({s, t} : Set H)).map H.subtype := (Subgroup.closure_le _).mpr
      fun x hx ↦ hx.elim (fun ⟨φ, hφ⟩ ↦ by
        obtain ⟨η, rfl⟩ := (scalarDeckSigmaMap_bijective hk1).2 φ
        obtain ⟨n, -, hn⟩ := hζ_prim.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' k η.1).mp η.2)
        have hζn : ζ ^ n = η := rootsOfUnity.coe_injective <| by
          simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, ζ, rootsOfUnity.coe_mkOfPowEq, hn]
        refine ⟨⟨r_p, hr_mem⟩ ^ n, Subgroup.pow_mem _ hr_in n, ?_⟩
        rw [Subgroup.coe_subtype, Subgroup.coe_pow]; change r_p ^ n = x
        rw [show r_p = scalarActLiftG hk1 U₀ F ζ from rfl, ← map_pow, hζn, ← hφ]; rfl)
      fun hx ↦ ⟨s, Subgroup.subset_closure (by simp), hx.symm⟩
    obtain ⟨y, hy, hy_eq⟩ := hmap hg
    exact (Subtype.ext hy_eq : y = ⟨g, hg⟩) ▸ hy
  exact TauCeti.dihedralGroupMulEquiv hs_sq ht_sq hs_ne ht_ne hst_ord hgen

end Papers.arxiv_2109_06920
