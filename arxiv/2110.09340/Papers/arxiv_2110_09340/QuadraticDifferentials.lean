module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09340.DualDerivative
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Inverse Transpose and Quadratic Differentials Outside the Post-Critical Set

This module formalizes Lemmas 4.10 and 4.11 of Section 4.2.3 in Van Tu Le,
*Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms:

1. **Inverse transpose operator $L_* \colon \mathcal{M}_{k,m}^* \to \mathcal{M}_{k,m}^*$**
   (Lemma 4.10): at any fixed point $\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$,
   every $\delta_i = d z_i^{d-1}$ ($1 \le i \le k + m - 1$) is nonzero, so the linear map
   $L_*(\omega_i) = \delta_i^{-1}(\omega_{i+1} - \omega_1)$ (`moduliDualInvLinear`) is the
   two-sided inverse of $(D_{\mathbf{z}} F_{k,m})^*$.
2. **Quadratic differentials with simple poles and pushforward $P_*$** (Lemma 4.11):
   when $\mathbf{z} \notin PC(F_{k,m})$, the points $z_1, \dots, z_{k+m} \in \mathbb{C}$ are
   pairwise distinct; the pushforward $P_*$ (`quadDiffPushforwardLinear`) on
   $\mathrm{Span}_{\mathbb{C}}\{Q_1, \dots, Q_{k+m}\}$ satisfies the root-of-unity sum identity
   $\sum_{j=0}^{d-1} q_c(\xi^j w) / (d(\xi^j w)^{d-1})^2 = q_{P_* c}(t)$ and intertwines with
   $L_*$ under the natural projection $Q_i \mapsto \omega_i$.
-/

public section

namespace Papers.arxiv_2110_09340

open Set Function

/-! ### Inverse transpose operator $L_*$ -/

section InverseTranspose

theorem deltaCoeff_pnat_ne_zero_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    {i : ℕ+} (hi : (i : ℕ) ≤ k + (m : ℕ) - 1) :
    deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ) ≠ 0 :=
  (deltaCoeff_pnat_ne_zero_iff hd _ i).mpr
    (fixedPt_apply_ne_zero_of_notMem_postCriticalSet hz hnpc hi)

/-- Inverse transpose operator $L_* \colon \mathcal{M}_{k,m}^* \to \mathcal{M}_{k,m}^*$ defined on
the basis $\{\omega_1, \dots, \omega_{k+m-1}\}$ by
$L_*(\omega_i) = \delta_i^{-1}(\omega_{i+1} - \omega_1)$. -/
noncomputable def moduliDualInvLinear (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m)) :=
  (omegaBasis β (rootOfUnity_ne_zero (by omega) hβd) k m).constr ℂ fun r ↦
    (deltaCoeff d (z : ℕ+ → ℂ) (r.1 + 1))⁻¹ •
      (omegaForm β k m (r.1.succPNat + 1) - omegaForm β k m 1)

lemma moduliDualInvLinear_def (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    moduliDualInvLinear d β hd hβd k m z =
      (omegaBasis β (rootOfUnity_ne_zero (by omega) hβd) k m).constr ℂ fun r ↦
        (deltaCoeff d (z : ℕ+ → ℂ) (r.1 + 1))⁻¹ •
          (omegaForm β k m (r.1.succPNat + 1) - omegaForm β k m 1) := by rfl

theorem moduliDualInvLinear_omegaBasis (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m))
    (r : Fin (k + (m : ℕ) - 1)) :
    moduliDualInvLinear d β hd hβd k m z
        (omegaBasis β (rootOfUnity_ne_zero (by omega) hβd) k m r) =
      (deltaCoeff d (z : ℕ+ → ℂ) (r.1 + 1))⁻¹ •
        (omegaForm β k m (r.1.succPNat + 1) - omegaForm β k m 1) := by
  rw [moduliDualInvLinear_def, Module.Basis.constr_basis]

theorem moduliDualInvLinear_omegaForm (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m))
    {i : ℕ+} (hi : (i : ℕ) ≤ k + (m : ℕ) - 1) :
    moduliDualInvLinear d β hd hβd k m z (omegaForm β k m i) =
      (deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ))⁻¹ •
        (omegaForm β k m (i + 1) - omegaForm β k m 1) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let r : Fin (k + (m : ℕ) - 1) := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
  have hri : r.1.succPNat = i :=
    PNat.eq (show r.1 + 1 = (i : ℕ) by dsimp only [r]; have := i.pos; omega)
  have hri_val : r.1 + 1 = (i : ℕ) := congrArg PNat.val hri
  have hbas : omegaBasis β hβ0 k m r = omegaForm β k m i := by
    rw [omegaBasis_apply]
    exact congrArg (omegaForm β k m) hri
  rw [← hbas, moduliDualInvLinear_omegaBasis, hri, hri_val]

theorem apply_ne_zero_of_notMem_criticalSet
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m))
    {i : ℕ+} (hi : (i : ℕ) ≤ k + (m : ℕ) - 1) :
    (z : ℕ+ → ℂ) i ≠ 0 := by
  intro hzi
  apply hncrit
  rw [criticalSet_moduliMap]
  exact ⟨i, hi, hzi⟩

theorem deltaCoeff_pnat_ne_zero_of_notMem_criticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m))
    {i : ℕ+} (hi : (i : ℕ) ≤ k + (m : ℕ) - 1) :
    deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ) ≠ 0 :=
  (deltaCoeff_pnat_ne_zero_iff hd _ i).mpr
    (apply_ne_zero_of_notMem_criticalSet hncrit hi)

/-- Right inverse identity $L^* \circ L_* = \mathrm{id}$ on $\mathcal{M}_{k,m}^*$ at any
non-critical point $\mathbf{z} \notin C(F_{k,m})$. -/
theorem moduliDerivLinear_dualMap_comp_moduliDualInvLinear_of_notMem_criticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap ∘ₗ
        moduliDualInvLinear d β hd hβd k m z =
      LinearMap.id := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  apply (omegaBasis β hβ0 k m).ext
  intro r
  let i : ℕ+ := r.1.succPNat
  have hδ : deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ) ≠ 0 :=
    deltaCoeff_pnat_ne_zero_of_notMem_criticalSet d β hd hβd hβ1 k m hncrit
      (by rw [Nat.succPNat_coe]; have := r.2; omega)
  have hbas : omegaBasis β hβ0 k m r = omegaForm β k m i := by
    rw [omegaBasis_apply]
    exact congrArg (omegaForm β k m) (PNat.eq rfl)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, moduliDualInvLinear_omegaBasis,
    map_smul, map_sub]
  rw [hbas]
  change (deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ))⁻¹ •
      ((moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m (i + 1)) -
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1)) =
    omegaForm β k m i
  rw [dualMap_moduliDerivLinear_omegaForm_succ, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hδ, one_smul]

/-- Right inverse identity $L^* \circ L_* = \mathrm{id}$ on $\mathcal{M}_{k,m}^*$. -/
theorem moduliDerivLinear_dualMap_comp_moduliDualInvLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap ∘ₗ
        moduliDualInvLinear d β hd hβd k m z =
      LinearMap.id :=
  moduliDerivLinear_dualMap_comp_moduliDualInvLinear_of_notMem_criticalSet d β hd hβd hβ1 k m
    fun hcrit ↦ hnpc (criticalValueSet_subset_postCriticalSet _
      (mem_criticalValueSet_iff.mpr ⟨z, hcrit, hz.eq⟩))

/-- Left inverse identity $L_* \circ L^* = \mathrm{id}$ on $\mathcal{M}_{k,m}^*$ at any
non-critical point $\mathbf{z} \notin C(F_{k,m})$. -/
theorem moduliDualInvLinear_comp_moduliDerivLinear_dualMap_of_notMem_criticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m)) :
    moduliDualInvLinear d β hd hβd k m z ∘ₗ
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap =
      LinearMap.id := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  apply (omegaBasis β hβ0 k m).ext
  intro r
  have hNpos : 0 < k + (m : ℕ) - 1 := Nat.zero_lt_of_lt r.2
  have hone : moduliDualInvLinear d β hd hβd k m z
      ((moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1)) =
      omegaForm β k m 1 := by
    rw [dualMap_moduliDerivLinear_omegaForm_one]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, map_smul]
      let im1 : ℕ+ := ⟨(m : ℕ) - 1, by omega⟩
      have him1_le : (im1 : ℕ) ≤ 0 + (m : ℕ) - 1 := by change (m : ℕ) - 1 ≤ _; omega
      have hδ : deltaCoeff d (z : ℕ+ → ℂ) (im1 : ℕ) ≠ 0 :=
        deltaCoeff_pnat_ne_zero_of_notMem_criticalSet d β hd hβd hβ1 0 m hncrit him1_le
      have hnat : omegaFormNat β 0 m ((m : ℕ) - 1) = omegaForm β 0 m im1 :=
        omegaFormNat_of_pos β 0 m (by omega)
      have hsucc : im1 + 1 = m := PNat.eq (show (m : ℕ) - 1 + 1 = (m : ℕ) by omega)
      rw [hnat, moduliDualInvLinear_omegaForm d β hd hβd 0 m z him1_le, hsucc,
        omegaForm_zero_period hβ0 m, zero_sub]
      simp only [smul_neg, smul_smul]
      rw [neg_mul, neg_smul, neg_neg, show (m : ℕ) - 1 = (im1 : ℕ) from rfl,
        mul_inv_cancel₀ hδ, one_smul]
    · simp only [hk0, ↓reduceIte]
      rw [map_smul, map_sub]
      let ikm1 : ℕ+ := ⟨k + (m : ℕ) - 1, by have := m.pos; omega⟩
      have hδkm1 : deltaCoeff d (z : ℕ+ → ℂ) (ikm1 : ℕ) ≠ 0 :=
        deltaCoeff_pnat_ne_zero_of_notMem_criticalSet d β hd hβd hβ1 k m hncrit le_rfl
      have hnat_km1 : omegaFormNat β k m (k + (m : ℕ) - 1) = omegaForm β k m ikm1 :=
        omegaFormNat_of_pos β k m (by have := m.pos; omega)
      have hsucc_km1 : omegaForm β k m (ikm1 + 1) = omegaFormNat β k m (k + (m : ℕ)) := by
        rw [← omegaFormNat_pnat]
        congr 1; change k + (m : ℕ) - 1 + 1 = k + (m : ℕ); have := m.pos; omega
      have hterm1 :
          moduliDualInvLinear d β hd hβd k m z
            ((β * deltaCoeff d (z : ℕ+ → ℂ) (k + (m : ℕ) - 1)) •
              omegaFormNat β k m (k + (m : ℕ) - 1)) =
          omegaFormNat β k m k - β • omegaForm β k m 1 := by
        rw [map_smul, hnat_km1, moduliDualInvLinear_omegaForm d β hd hβd k m z le_rfl,
          hsucc_km1, omegaFormNat_add_period_eq hβ0 k m]
        simp only [hk0, ↓reduceIte, smul_smul, mul_assoc]
        rw [show (k + (m : ℕ) - 1) = (ikm1 : ℕ) from rfl, mul_inv_cancel₀ hδkm1, mul_one,
          smul_sub, smul_smul, mul_inv_cancel₀ hβ0, one_smul]
      have hterm2 :
          moduliDualInvLinear d β hd hβd k m z
            (deltaCoeff d (z : ℕ+ → ℂ) (k - 1) • omegaFormNat β k m (k - 1)) =
          omegaFormNat β k m k - omegaForm β k m 1 := by
        by_cases hk1 : k = 1
        · subst hk1
          rw [Nat.sub_self, deltaCoeff_zero, zero_smul, map_zero,
            show omegaFormNat β 1 m 1 = omegaForm β 1 m 1 from omegaFormNat_pnat β 1 m 1, sub_self]
        · let ik1 : ℕ+ := ⟨k - 1, by omega⟩
          have hδk1 : deltaCoeff d (z : ℕ+ → ℂ) (ik1 : ℕ) ≠ 0 :=
            deltaCoeff_pnat_ne_zero_of_notMem_criticalSet d β hd hβd hβ1 k m hncrit
              (by change k - 1 ≤ _; have := m.pos; omega)
          have hnat_k1 : omegaFormNat β k m (k - 1) = omegaForm β k m ik1 :=
            omegaFormNat_of_pos β k m (by omega)
          have hsucc_k1 : omegaForm β k m (ik1 + 1) = omegaFormNat β k m k := by
            rw [← omegaFormNat_pnat]
            congr 1; change k - 1 + 1 = k; omega
          rw [map_smul, hnat_k1,
            moduliDualInvLinear_omegaForm d β hd hβd k m z
              (by change k - 1 ≤ _; have := m.pos; omega),
            hsucc_k1, smul_smul, show k - 1 = (ik1 : ℕ) from rfl, mul_inv_cancel₀ hδk1, one_smul]
      rw [hterm1, hterm2]
      ext v
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      field_simp
      ring
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  by_cases hr0 : r.1 = 0
  · have hbas1 : omegaBasis β hβ0 k m r = omegaForm β k m 1 := by
      rw [omegaBasis_apply]
      exact congrArg (omegaForm β k m) (PNat.eq (show r.1 + 1 = 1 by omega))
    rw [hbas1, hone]
  · let i : ℕ+ := r.1.succPNat
    let im1 : ℕ+ := ⟨(i : ℕ) - 1, by rw [Nat.succPNat_coe]; omega⟩
    have him1_le : (im1 : ℕ) ≤ k + (m : ℕ) - 1 := by
      change (i : ℕ) - 1 ≤ _; rw [Nat.succPNat_coe]; have := r.2; omega
    have hδ : deltaCoeff d (z : ℕ+ → ℂ) (im1 : ℕ) ≠ 0 :=
      deltaCoeff_pnat_ne_zero_of_notMem_criticalSet d β hd hβd hβ1 k m hncrit him1_le
    have hsucc_im1 : im1 + 1 = i :=
      PNat.eq (show (i : ℕ) - 1 + 1 = (i : ℕ) by have := i.pos; omega)
    have hbas : omegaBasis β hβ0 k m r = omegaForm β k m i := by
      rw [omegaBasis_apply]
      exact congrArg (omegaForm β k m) (PNat.eq rfl)
    rw [hbas, ← hsucc_im1, dualMap_moduliDerivLinear_omegaForm_succ, map_add, hone, map_smul,
      moduliDualInvLinear_omegaForm d β hd hβd k m z him1_le,
      smul_smul, mul_inv_cancel₀ hδ, one_smul, sub_add_cancel]

/-- Left inverse identity $L_* \circ L^* = \mathrm{id}$ on $\mathcal{M}_{k,m}^*$. -/
theorem moduliDualInvLinear_comp_moduliDerivLinear_dualMap
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    moduliDualInvLinear d β hd hβd k m z ∘ₗ
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap =
      LinearMap.id :=
  moduliDualInvLinear_comp_moduliDerivLinear_dualMap_of_notMem_criticalSet d β hd hβd hβ1 k m
    fun hcrit ↦ hnpc (criticalValueSet_subset_postCriticalSet _
      (mem_criticalValueSet_iff.mpr ⟨z, hcrit, hz.eq⟩))

/-- Linear automorphism $L^* \colon \mathcal{M}_{k,m}^* \simeqₗ[\mathbb{C}] \mathcal{M}_{k,m}^*$
with inverse $L_*$ when $\mathbf{z} \in \mathcal{M}_{k,m} \setminus C(F_{k,m})$. -/
noncomputable def moduliDualLinearEquivOfNotCrit
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m)) :
    Module.Dual ℂ ↥(moduliSubspace β k m) ≃ₗ[ℂ] Module.Dual ℂ ↥(moduliSubspace β k m) :=
  LinearEquiv.ofLinearMap
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap
    (moduliDualInvLinear d β hd hβd k m z)
    (moduliDerivLinear_dualMap_comp_moduliDualInvLinear_of_notMem_criticalSet
      d β hd hβd hβ1 k m hncrit)
    (moduliDualInvLinear_comp_moduliDerivLinear_dualMap_of_notMem_criticalSet
      d β hd hβd hβ1 k m hncrit)

@[simp] lemma coe_moduliDualLinearEquivOfNotCrit
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m)) :
    (moduliDualLinearEquivOfNotCrit d β hd hβd hβ1 k m hncrit :
        Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m))) =
      (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap := by rfl

@[simp] lemma coe_moduliDualLinearEquivOfNotCrit_symm
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : z ∉ criticalSet (moduliMap d β hd hβd hβ1 k m)) :
    ((moduliDualLinearEquivOfNotCrit d β hd hβd hβ1 k m hncrit).symm :
        Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m))) =
      moduliDualInvLinear d β hd hβd k m z := by rfl

/-- Linear automorphism $L^* \colon \mathcal{M}_{k,m}^* \simeqₗ[\mathbb{C}] \mathcal{M}_{k,m}^*$
with inverse $L_*$ when $\mathbf{z} \in \mathcal{M}_{k,m} \setminus PC(F_{k,m})$ is a fixed point
of $F_{k,m}$. -/
noncomputable def moduliDualLinearEquiv
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    Module.Dual ℂ ↥(moduliSubspace β k m) ≃ₗ[ℂ] Module.Dual ℂ ↥(moduliSubspace β k m) :=
  moduliDualLinearEquivOfNotCrit d β hd hβd hβ1 k m
    fun hcrit ↦ hnpc (criticalValueSet_subset_postCriticalSet _
      (mem_criticalValueSet_iff.mpr ⟨z, hcrit, hz.eq⟩))

@[simp] lemma coe_moduliDualLinearEquiv
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    (moduliDualLinearEquiv d β hd hβd hβ1 k m hz hnpc :
        Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m))) =
      (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap := by rfl

@[simp] lemma coe_moduliDualLinearEquiv_symm
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    ((moduliDualLinearEquiv d β hd hβd hβ1 k m hz hnpc).symm :
        Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m))) =
      moduliDualInvLinear d β hd hβd k m z := by rfl

private lemma hasEigenvalue_linearEquiv_iff_symm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) (μ : ℂ) :
    Module.End.HasEigenvalue (e : V →ₗ[ℂ] V) μ ↔
      μ ≠ 0 ∧ Module.End.HasEigenvalue (e.symm : V →ₗ[ℂ] V) μ⁻¹ := by
  have hfwd : ∀ (f : V ≃ₗ[ℂ] V) (c : ℂ),
      Module.End.HasEigenvalue (f : V →ₗ[ℂ] V) c →
        c ≠ 0 ∧ Module.End.HasEigenvalue (f.symm : V →ₗ[ℂ] V) c⁻¹ := by
    intro f c hc
    rcases hc.exists_hasEigenvector with ⟨v, hv_mem, hv0⟩
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hfv0 : f v ≠ 0 := by rwa [ne_eq, map_eq_zero_iff f f.injective]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_mem
      exact hfv0 hv_mem
    refine ⟨hc0, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩⟩
    rw [Module.End.mem_eigenspace_iff]
    apply f.injective
    rw [LinearEquiv.coe_coe, f.apply_symm_apply, map_smul]
    change v = c⁻¹ • (f : V →ₗ[ℂ] V) v
    rw [hv_mem, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨hfwd e μ, fun ⟨_, hsymm⟩ ↦ ?_⟩
  simpa [inv_inv] using (hfwd e.symm μ⁻¹ hsymm).2

/-- Eigenvalue inversion between $D_{\mathbf{z}} F_{k,m}$ and $L_*$: $\mu \in \mathbb{C}$ is an
eigenvalue of $D_{\mathbf{z}} F_{k,m}$ if and only if $\mu \ne 0$ and $\mu^{-1}$ is an eigenvalue
of $L_*$. -/
theorem hasEigenvalue_moduliDerivLinear_iff_hasEigenvalue_moduliDualInvLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) (μ : ℂ) :
    Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k m z) μ ↔
      μ ≠ 0 ∧ Module.End.HasEigenvalue (moduliDualInvLinear d β hd hβd k m z) μ⁻¹ := by
  rw [← hasEigenvalue_dualMap_moduliDerivLinear_iff]
  simpa only [coe_moduliDualLinearEquiv, coe_moduliDualLinearEquiv_symm] using
    hasEigenvalue_linearEquiv_iff_symm (moduliDualLinearEquiv d β hd hβd hβ1 k m hz hnpc) μ

end InverseTranspose

/-! ### Quadratic differentials with simple poles and pushforward $P_*$ -/

section QuadraticDifferentials

/-- The $r$-th pole $z_{r+1} \in \mathbb{C}$ ($0 \le r < k + m$) associated with
$\mathbf{z} \in \mathbb{C}^{\mathbb{N}^*}$. -/
def quadPole {k : ℕ} {m : ℕ+} (z : ℕ+ → ℂ) (r : Fin (k + (m : ℕ))) : ℂ :=
  z r.1.succPNat

lemma quadPole_def {k : ℕ} {m : ℕ+} (z : ℕ+ → ℂ) (r : Fin (k + (m : ℕ))) :
    quadPole z r = z r.1.succPNat := by rfl

@[simp] lemma quadPole_apply {k : ℕ} {m : ℕ+} (z : ℕ+ → ℂ) (r : Fin (k + (m : ℕ))) :
    quadPole z r = z r.1.succPNat := by rfl

/-- When $\mathbf{z} \notin PC(F_{k,m})$, the $k + m$ points $z_1, \dots, z_{k+m} \in \mathbb{C}$
are pairwise distinct. -/
theorem quadPole_pairwise_ne_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) :
    Pairwise fun r s : Fin (k + (m : ℕ)) ↦
      quadPole (z : ℕ+ → ℂ) r ≠ quadPole (z : ℕ+ → ℂ) s := by
  rw [postCriticalSet_moduliMap_eq_deltaSet, mem_deltaSet_iff] at hnpc
  intro r s hrs heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrs) with hlt | hgt
  · exact hnpc ⟨r.1.succPNat, s.1.succPNat,
      by rw [Nat.succPNat_coe, Nat.succPNat_coe]; omega,
      by rw [Nat.succPNat_coe]; omega, heq⟩
  · exact hnpc ⟨s.1.succPNat, r.1.succPNat,
      by rw [Nat.succPNat_coe, Nat.succPNat_coe]; omega,
      by rw [Nat.succPNat_coe]; omega, heq.symm⟩

/-- Coefficient function $q_c(t) = \sum_{r=0}^{k+m-1} \frac{c_r}{t - z_{r+1}}$ of the
meromorphic quadratic differential $\sum_{i=1}^{k+m} c_{i-1} \frac{dt^2}{t - z_i}$. -/
noncomputable def quadDiffDensity (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) (t : ℂ) : ℂ :=
  ∑ r : Fin (k + (m : ℕ)), c r / (t - quadPole z r)

lemma quadDiffDensity_def (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c : Fin (k + (m : ℕ)) → ℂ) (t : ℂ) :
    quadDiffDensity k m z c t =
      ∑ r : Fin (k + (m : ℕ)), c r / (t - quadPole z r) := by rfl

lemma quadDiffDensity_add (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c₁ c₂ : Fin (k + (m : ℕ)) → ℂ) (t : ℂ) :
    quadDiffDensity k m z (c₁ + c₂) t =
      quadDiffDensity k m z c₁ t + quadDiffDensity k m z c₂ t := by
  simp [quadDiffDensity_def, add_div, Finset.sum_add_distrib]

lemma quadDiffDensity_smul (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (a : ℂ) (c : Fin (k + (m : ℕ)) → ℂ) (t : ℂ) :
    quadDiffDensity k m z (a • c) t = a * quadDiffDensity k m z c t := by
  simp [quadDiffDensity_def, mul_div_assoc, Finset.mul_sum]

lemma quadDiffDensity_sub (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (c₁ c₂ : Fin (k + (m : ℕ)) → ℂ) (t : ℂ) :
    quadDiffDensity k m z (c₁ - c₂) t =
      quadDiffDensity k m z c₁ t - quadDiffDensity k m z c₂ t := by
  simp [quadDiffDensity_def, sub_div, Finset.sum_sub_distrib]

@[simp] lemma quadDiffDensity_zero (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ) (t : ℂ) :
    quadDiffDensity k m z 0 t = 0 := by
  simp [quadDiffDensity_def]

lemma quadDiffDensity_sum {ι : Type*} (s : Finset ι) (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (f : ι → Fin (k + (m : ℕ)) → ℂ) (t : ℂ) :
    quadDiffDensity k m z (∑ i ∈ s, f i) t =
      ∑ i ∈ s, quadDiffDensity k m z (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, quadDiffDensity_add, ih]

@[simp] lemma quadDiffDensity_single (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ)
    (r : Fin (k + (m : ℕ))) (t : ℂ) :
    quadDiffDensity k m z (Pi.single r 1) t = (t - quadPole z r)⁻¹ := by
  rw [quadDiffDensity_def, Finset.sum_eq_single r]
  · simp [one_div]
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Pushforward linear operator $P_*$ on $\mathrm{Span}_{\mathbb{C}}\{Q_1, \dots, Q_{k+m}\}$
sending $Q_i \mapsto \delta_i^{-1}(Q_{i+1} - Q_1)$ for $1 \le i \le k + m - 1$, $Q_m \mapsto 0$
when $k = 0$, and $Q_{k+m} \mapsto \beta^{-1}\delta_k^{-1}(Q_{k+1} - Q_1)$ when $k \ge 1$. -/
noncomputable def quadDiffPushforwardLinear (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : ℕ+ → ℂ) : Module.End ℂ (Fin (k + (m : ℕ)) → ℂ) :=
  (Pi.basisFun ℂ (Fin (k + (m : ℕ)))).constr ℂ fun r ↦
    let e0 : Fin (k + (m : ℕ)) → ℂ := Pi.single ⟨0, Nat.add_pos_right k m.pos⟩ 1
    if hr : r.1 + 1 < k + (m : ℕ) then
      (deltaCoeff d z (r.1 + 1))⁻¹ • (Pi.single ⟨r.1 + 1, hr⟩ 1 - e0)
    else if k = 0 then 0
    else
      (β⁻¹ * (deltaCoeff d z k)⁻¹) •
        (Pi.single ⟨k, Nat.lt_add_of_pos_right m.pos⟩ 1 - e0)

lemma quadDiffPushforwardLinear_def (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (z : ℕ+ → ℂ) :
    quadDiffPushforwardLinear d β k m z =
      (Pi.basisFun ℂ (Fin (k + (m : ℕ)))).constr ℂ fun r ↦
        let e0 : Fin (k + (m : ℕ)) → ℂ := Pi.single ⟨0, Nat.add_pos_right k m.pos⟩ 1
        if hr : r.1 + 1 < k + (m : ℕ) then
          (deltaCoeff d z (r.1 + 1))⁻¹ • (Pi.single ⟨r.1 + 1, hr⟩ 1 - e0)
        else if k = 0 then 0
        else
          (β⁻¹ * (deltaCoeff d z k)⁻¹) •
            (Pi.single ⟨k, Nat.lt_add_of_pos_right m.pos⟩ 1 - e0) := by rfl

theorem quadDiffPushforwardLinear_single_lt (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : ℕ+ → ℂ) {r : Fin (k + (m : ℕ))} (hr : r.1 + 1 < k + (m : ℕ)) :
    quadDiffPushforwardLinear d β k m z (Pi.single r 1) =
      (deltaCoeff d z (r.1 + 1))⁻¹ •
        (Pi.single ⟨r.1 + 1, hr⟩ 1 - Pi.single ⟨0, Nat.add_pos_right k m.pos⟩ 1) := by
  have hbas : Pi.basisFun ℂ (Fin (k + (m : ℕ))) r = Pi.single r 1 :=
    Pi.basisFun_apply ℂ (Fin (k + (m : ℕ))) r
  rw [← hbas, quadDiffPushforwardLinear_def, Module.Basis.constr_basis, dite_eq_left hr]

theorem quadDiffPushforwardLinear_single_last (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : ℕ+ → ℂ) {r : Fin (k + (m : ℕ))} (hr : ¬ r.1 + 1 < k + (m : ℕ)) :
    quadDiffPushforwardLinear d β k m z (Pi.single r 1) =
      if k = 0 then 0
      else
        (β⁻¹ * (deltaCoeff d z k)⁻¹) •
          (Pi.single ⟨k, Nat.lt_add_of_pos_right m.pos⟩ 1 -
            Pi.single ⟨0, Nat.add_pos_right k m.pos⟩ 1) := by
  have hbas : Pi.basisFun ℂ (Fin (k + (m : ℕ))) r = Pi.single r 1 :=
    Pi.basisFun_apply ℂ (Fin (k + (m : ℕ))) r
  rw [← hbas, quadDiffPushforwardLinear_def, Module.Basis.constr_basis, dite_eq_right hr]

private lemma rootOfUnity_geom_sum_zero {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ d) :
    ∑ j : Fin d, ξ ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact hξ.geom_sum_eq_zero (by omega)

private lemma rootOfUnity_shifted_sum_eq {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ d) {χ : ℂ} (hχ : χ ^ d ≠ 1) :
    ∑ j : Fin d, ξ ^ (2 * (j : ℕ)) / (ξ ^ (j : ℕ) * χ - 1) =
      (d : ℂ) * χ ^ (d - 2) / (χ ^ d - 1) := by
  have hχd0 : χ ^ d - 1 ≠ 0 := sub_ne_zero.mpr hχ
  have hterm : ∀ j : Fin d,
      ξ ^ (2 * (j : ℕ)) / (ξ ^ (j : ℕ) * χ - 1) =
        (χ ^ d - 1)⁻¹ * ∑ s ∈ Finset.range d, (ξ ^ (s + 2)) ^ (j : ℕ) * χ ^ s := by
    intro j
    have hpowj : (ξ ^ (j : ℕ) * χ) ^ d = χ ^ d := by
      rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) d, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
    have hgeom := geom_sum_mul_neg (ξ ^ (j : ℕ) * χ) d
    rw [hpowj] at hgeom
    have hne1 : ξ ^ (j : ℕ) * χ - 1 ≠ 0 := by
      intro h0
      have heq1 : ξ ^ (j : ℕ) * χ = 1 := sub_eq_zero.mp h0
      apply hχ
      rw [← hpowj, heq1, one_pow]
    have hinv : (ξ ^ (j : ℕ) * χ - 1)⁻¹ =
        (χ ^ d - 1)⁻¹ * ∑ s ∈ Finset.range d, (ξ ^ (j : ℕ) * χ) ^ s := by
      apply mul_left_cancel₀ hne1
      rw [mul_inv_cancel₀ hne1]
      have hneg : (ξ ^ (j : ℕ) * χ - 1) * ((χ ^ d - 1)⁻¹ *
          ∑ s ∈ Finset.range d, (ξ ^ (j : ℕ) * χ) ^ s) =
          (χ ^ d - 1)⁻¹ *
            -((∑ s ∈ Finset.range d, (ξ ^ (j : ℕ) * χ) ^ s) * (1 - ξ ^ (j : ℕ) * χ)) := by
        ring
      rw [hneg, hgeom]
      field_simp
      ring
    rw [div_eq_mul_inv, hinv, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_pow, pow_add, pow_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range d,
      (∑ j : Fin d, (ξ ^ (s + 2)) ^ (j : ℕ) * χ ^ s) =
        if s = d - 2 then (d : ℂ) * χ ^ (d - 2) else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [← Finset.sum_mul]
    split_ifs with hsd
    · subst hsd
      have hexp : d - 2 + 2 = d := by omega
      rw [hexp, hξ.pow_eq_one]
      simp
    · have hne1 : ξ ^ (s + 2) ≠ 1 := by
        intro h1
        have hdvd : d ∣ s + 2 := (hξ.pow_eq_one_iff_dvd (s + 2)).mp h1
        rcases hdvd with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        subst hq1
        omega
      have hpow1 : (ξ ^ (s + 2)) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
      have hsum0 : ∑ j : Fin d, (ξ ^ (s + 2)) ^ (j : ℕ) = 0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hne1.symm)
        rw [zero_mul, Fin.sum_univ_eq_sum_range, geom_sum_mul_neg, hpow1, sub_self]
      rw [hsum0, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range d) (d - 2)]
  simp only [Finset.mem_range, show d - 2 < d by omega, ↓reduceIte]
  rw [div_eq_inv_mul]

private lemma pushforward_single_pole_sum {d : ℕ} (hd : 2 ≤ d)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ d) {w a : ℂ}
    (hw0 : w ≠ 0) (ha0 : a ≠ 0) (hwa : w ^ d ≠ a ^ d) :
    ∑ j : Fin d,
      1 / ((ξ ^ (j : ℕ) * w - a) * ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2) =
      ((d : ℂ) * a ^ (d - 1))⁻¹ * (a ^ d / (w ^ d * (w ^ d - a ^ d))) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hχ : (w / a) ^ d ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero d ha0)]
    exact hwa
  have hterm : ∀ j : Fin d,
      1 / ((ξ ^ (j : ℕ) * w - a) * ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2) =
        ((d : ℂ) ^ 2 * w ^ (2 * d - 2) * a)⁻¹ *
          (ξ ^ (2 * (j : ℕ)) / (ξ ^ (j : ℕ) * (w / a) - 1)) := by
    intro j
    have hξpow : (ξ ^ (j : ℕ)) ^ (2 * (d - 1)) * ξ ^ (2 * (j : ℕ)) = 1 := by
      have hexp : (j : ℕ) * (2 * (d - 1)) + 2 * (j : ℕ) = d * (2 * (j : ℕ)) := by
        have : d - 1 + 1 = d := by omega
        nlinarith
      calc (ξ ^ (j : ℕ)) ^ (2 * (d - 1)) * ξ ^ (2 * (j : ℕ))
          = ξ ^ ((j : ℕ) * (2 * (d - 1)) + 2 * (j : ℕ)) := by rw [← pow_mul, ← pow_add]
        _ = (ξ ^ d) ^ (2 * (j : ℕ)) := by rw [hexp, pow_mul]
        _ = 1 := by rw [hξ.pow_eq_one, one_pow]
    have hden : ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2 =
        (d : ℂ) ^ 2 * w ^ (2 * d - 2) * (ξ ^ (j : ℕ)) ^ (2 * (d - 1)) := by
      calc ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2
          = (d : ℂ) ^ 2 * ((ξ ^ (j : ℕ)) ^ (d - 1) * w ^ (d - 1)) ^ 2 := by
            rw [mul_pow, mul_pow]
        _ = (d : ℂ) ^ 2 * (ξ ^ (j : ℕ)) ^ ((d - 1) * 2) * w ^ ((d - 1) * 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        _ = (d : ℂ) ^ 2 * w ^ (2 * d - 2) * (ξ ^ (j : ℕ)) ^ (2 * (d - 1)) := by
            rw [show (d - 1) * 2 = 2 * d - 2 by omega, show 2 * (d - 1) = 2 * d - 2 by omega]
            ring
    have hsub : ξ ^ (j : ℕ) * w - a = a * (ξ ^ (j : ℕ) * (w / a) - 1) := by
      field_simp
    have hinv_ξ : ((ξ ^ (j : ℕ)) ^ (2 * (d - 1)))⁻¹ = ξ ^ (2 * (j : ℕ)) :=
      inv_eq_of_mul_eq_one_right hξpow
    rw [hden, hsub, one_div, mul_inv, mul_inv, mul_inv, hinv_ξ, mul_inv, mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, rootOfUnity_shifted_sum_eq hd hξ hχ]
  have had0 : a ^ d ≠ 0 := pow_ne_zero d ha0
  have had2 : a ^ (d - 2) ≠ 0 := pow_ne_zero (d - 2) ha0
  have had1 : a ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) ha0
  have hwd0 : w ^ d ≠ 0 := pow_ne_zero d hw0
  have hwd2 : w ^ (d - 2) ≠ 0 := pow_ne_zero (d - 2) hw0
  have hsub0 : w ^ d - a ^ d ≠ 0 := sub_ne_zero.mpr hwa
  have hw_split : w ^ (2 * d - 2) = w ^ (d - 2) * w ^ d := by
    rw [← pow_add, show d - 2 + d = 2 * d - 2 by omega]
  have ha_split2 : a ^ d = a ^ (d - 2) * a ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  have ha_split12 : a ^ (d - 1) = a ^ (d - 2) * a := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have hfrac : (w / a) ^ d - 1 = (w ^ d - a ^ d) / a ^ d := by
    rw [div_pow]
    field_simp
  rw [div_pow, hfrac, hw_split]
  field_simp
  rw [ha_split12]
  ring

/-- Pushforward density identity (Lemma 4.11) along a step $\mathbf{y} = F_{k,m}(\mathbf{x})$
with $\mathbf{x} \notin C(F_{k,m})$: for any $c \in \mathbb{C}^{k+m}$,
$t \notin \{y_1, \dots, y_{k+m}\}$, and $w \in \mathbb{C}$ with $w^d = t - y_1$,
$$\sum_{j=0}^{d-1} \frac{q_c(\mathbf{x}; \xi^j w)}{(d (\xi^j w)^{d-1})^2} =
q_{P_{*, \mathbf{x}} c}(\mathbf{y}; t).$$ -/
theorem quadDiffDensity_pushforward_step
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {x y : ↥(moduliSubspace β k m)}
    (hy : moduliMap d β hd hβd hβ1 k m x = y)
    (hx_ncrit : x ∉ criticalSet (moduliMap d β hd hβd hβ1 k m))
    (c : Fin (k + (m : ℕ)) → ℂ) {t w : ℂ}
    (ht : ∀ r : Fin (k + (m : ℕ)), t ≠ quadPole (y : ℕ+ → ℂ) r)
    (hw : w ^ d = t - (y : ℕ+ → ℂ) 1) :
    ∑ j : Fin d,
      quadDiffDensity k m (x : ℕ+ → ℂ) c
          (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (j : ℕ) * w) /
        ((d : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (j : ℕ) * w) ^
          (d - 1)) ^ 2 =
      quadDiffDensity k m (y : ℕ+ → ℂ) (quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) c) t := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hξ : IsPrimitiveRoot ξ d := Complex.isPrimitiveRoot_exp d (by omega)
  have ht1 : t ≠ (y : ℕ+ → ℂ) 1 := ht ⟨0, Nat.add_pos_right k m.pos⟩
  have hw0 : w ≠ 0 := by
    intro hwz
    rw [hwz, zero_pow (by omega : d ≠ 0), eq_comm, sub_eq_zero] at hw
    exact ht1 hw
  have hc_decomp : c = ∑ r : Fin (k + (m : ℕ)), c r • Pi.single r 1 := pi_eq_sum_univ' c
  suffices hbasis : ∀ r : Fin (k + (m : ℕ)),
      ∑ j : Fin d,
        quadDiffDensity k m (x : ℕ+ → ℂ) (Pi.single r 1) (ξ ^ (j : ℕ) * w) /
          ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2 =
      quadDiffDensity k m (y : ℕ+ → ℂ)
        (quadDiffPushforwardLinear d β k m (x : ℕ+ → ℂ) (Pi.single r 1)) t by
    conv_lhs =>
      arg 2; ext j
      rw [hc_decomp, quadDiffDensity_sum]
    simp_rw [quadDiffDensity_smul, Finset.sum_div, mul_div_assoc (c _)]
    rw [Finset.sum_comm]
    conv_rhs =>
      rw [hc_decomp, map_sum, quadDiffDensity_sum]
    simp_rw [map_smul, quadDiffDensity_smul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, hbasis r]
  intro r
  have hinv_div : ∀ u v : ℂ, u⁻¹ / v = 1 / (u * v) := fun u v ↦ by
    rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]
  simp_rw [quadDiffDensity_single, hinv_div, quadPole_apply]
  let i : ℕ+ := r.1.succPNat
  change (∑ j : Fin d, 1 / ((ξ ^ (j : ℕ) * w - (x : ℕ+ → ℂ) i) *
      ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2)) = _
  have hy1 : kochSeqMap d β k m (x : ℕ+ → ℂ) 1 = (y : ℕ+ → ℂ) 1 := by
    rw [← coe_moduliMap_apply d β hd hβd hβ1 k m x, hy]
  by_cases hr : r.1 + 1 < k + (m : ℕ)
  · have ha0 : (x : ℕ+ → ℂ) i ≠ 0 :=
      apply_ne_zero_of_notMem_criticalSet hx_ncrit (by rw [Nat.succPNat_coe]; omega)
    have hδ : deltaCoeff d (x : ℕ+ → ℂ) (r.1 + 1) = (d : ℂ) * (x : ℕ+ → ℂ) i ^ (d - 1) :=
      deltaCoeff_pnat d (x : ℕ+ → ℂ) i
    let ip1 : ℕ+ := (r.1 + 1).succPNat
    have hapow : (x : ℕ+ → ℂ) i ^ d = (y : ℕ+ → ℂ) ip1 - (y : ℕ+ → ℂ) 1 := by
      have hstep := congrFun (congrArg (Subtype.val : ↥(moduliSubspace β k m) → ℕ+ → ℂ) hy) ip1
      rw [coe_moduliMap_apply,
        kochSeqMap_apply_of_two_le d β k m x (by rw [Nat.succPNat_coe]; omega)] at hstep
      have hprev : seqAtZero (x : ℕ+ → ℂ) ((ip1 : ℕ) - 1) = (x : ℕ+ → ℂ) i := by
        rw [show (ip1 : ℕ) - 1 = (i : ℕ) by rw [Nat.succPNat_coe, Nat.succPNat_coe]; omega,
          seqAtZero_pnat]
      rw [hprev, hy1] at hstep
      exact eq_sub_of_add_eq hstep
    have hti1 : t ≠ (y : ℕ+ → ℂ) ip1 := by
      have hqp := ht ⟨r.1 + 1, hr⟩
      rwa [quadPole_apply] at hqp
    have hwa : w ^ d ≠ (x : ℕ+ → ℂ) i ^ d := by
      rw [hw, hapow]
      intro heq
      exact hti1 (sub_left_injective heq)
    rw [pushforward_single_pole_sum hd hξ hw0 ha0 hwa,
      quadDiffPushforwardLinear_single_lt d β k m _ hr,
      quadDiffDensity_smul, quadDiffDensity_sub, quadDiffDensity_single, quadDiffDensity_single,
      quadPole_apply, quadPole_apply, hδ, hw, hapow]
    have hip1 : (⟨r.1 + 1, hr⟩ : Fin (k + (m : ℕ))).1.succPNat = ip1 := PNat.eq rfl
    have hzero : (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1 :=
      PNat.eq rfl
    rw [hip1, hzero,
      show (t - (y : ℕ+ → ℂ) 1) - ((y : ℕ+ → ℂ) ip1 - (y : ℕ+ → ℂ) 1) =
        t - (y : ℕ+ → ℂ) ip1 by ring]
    change ((d : ℂ) * (x : ℕ+ → ℂ) i ^ (d - 1))⁻¹ *
        (((y : ℕ+ → ℂ) ip1 - (y : ℕ+ → ℂ) 1) /
          ((t - (y : ℕ+ → ℂ) 1) * (t - (y : ℕ+ → ℂ) ip1))) =
      ((d : ℂ) * (x : ℕ+ → ℂ) i ^ (d - 1))⁻¹ *
        ((t - (y : ℕ+ → ℂ) ip1)⁻¹ - (t - (y : ℕ+ → ℂ) 1)⁻¹)
    congr 1
    have h1 : t - (y : ℕ+ → ℂ) 1 ≠ 0 := sub_ne_zero.mpr ht1
    have h2 : t - (y : ℕ+ → ℂ) ip1 ≠ 0 := sub_ne_zero.mpr hti1
    field_simp
    ring
  · have hreq : r.1 + 1 = k + (m : ℕ) := by have := r.2; omega
    have hrel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp x.2).2)
    rw [quadDiffPushforwardLinear_single_last d β k m _ hr]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, quadDiffDensity_zero]
      simp only [zero_add, seqAtZero_zero, mul_eq_zero] at hrel
      have hxi0 : (x : ℕ+ → ℂ) i = 0 := by
        have h1 := hrel.resolve_left hβ0
        rw [seqAtZero_of_pos _ m.pos] at h1
        exact (congrArg (x : ℕ+ → ℂ) (PNat.eq (show (i : ℕ) = (m : ℕ) by
          rw [Nat.succPNat_coe]; omega))).trans h1
      have hterm0 : ∀ j : Fin d,
          1 / ((ξ ^ (j : ℕ) * w - (x : ℕ+ → ℂ) i) *
            ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2) =
            ((d : ℂ) ^ 2 * w ^ (2 * d - 1))⁻¹ * ξ ^ (j : ℕ) := by
        intro j
        rw [hxi0, sub_zero]
        have hξpow : (ξ ^ (j : ℕ)) ^ (2 * d - 1) * ξ ^ (j : ℕ) = 1 := by
          have hexp : (j : ℕ) * (2 * d - 1) + (j : ℕ) = d * (2 * (j : ℕ)) := by
            have : 1 ≤ 2 * d := by omega
            zify [this]
            ring
          calc (ξ ^ (j : ℕ)) ^ (2 * d - 1) * ξ ^ (j : ℕ)
              = ξ ^ ((j : ℕ) * (2 * d - 1) + (j : ℕ)) := by rw [← pow_mul, ← pow_add]
            _ = (ξ ^ d) ^ (2 * (j : ℕ)) := by rw [hexp, pow_mul]
            _ = 1 := by rw [hξ.pow_eq_one, one_pow]
        have hden : (ξ ^ (j : ℕ) * w) * ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2 =
            (d : ℂ) ^ 2 * w ^ (2 * d - 1) * (ξ ^ (j : ℕ)) ^ (2 * d - 1) := by
          have h2 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
          have h1 : ((ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2 =
              (ξ ^ (j : ℕ)) ^ (2 * (d - 1)) * w ^ (2 * (d - 1)) := by
            rw [mul_pow, mul_pow, ← pow_mul (ξ ^ (j : ℕ)), ← pow_mul w, mul_comm (d - 1) 2]
          calc (ξ ^ (j : ℕ) * w) * ((d : ℂ) * (ξ ^ (j : ℕ) * w) ^ (d - 1)) ^ 2
              = (d : ℂ) ^ 2 * (w * w ^ (2 * (d - 1))) *
                  (ξ ^ (j : ℕ) * (ξ ^ (j : ℕ)) ^ (2 * (d - 1))) := by
                rw [mul_pow, h1]; ring
            _ = (d : ℂ) ^ 2 * w ^ (2 * d - 1) * (ξ ^ (j : ℕ)) ^ (2 * d - 1) := by
                rw [← pow_succ', ← pow_succ', h2]
        have hinv_ξ : ((ξ ^ (j : ℕ)) ^ (2 * d - 1))⁻¹ = ξ ^ (j : ℕ) :=
          inv_eq_of_mul_eq_one_right hξpow
        rw [hden, one_div, mul_inv, mul_inv, hinv_ξ]
      simp_rw [hterm0]
      rw [← Finset.mul_sum, rootOfUnity_geom_sum_zero hd hξ, mul_zero]
    · simp only [hk0, ↓reduceIte]
      let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk0⟩
      let ik1 : ℕ+ := k.succPNat
      have hxk0 : (x : ℕ+ → ℂ) ik ≠ 0 :=
        apply_ne_zero_of_notMem_criticalSet hx_ncrit (by change k ≤ _; have := m.pos; omega)
      have hxi_eq : (x : ℕ+ → ℂ) i = β⁻¹ * (x : ℕ+ → ℂ) ik := by
        have h1 : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) = (x : ℕ+ → ℂ) i := by
          rw [seqAtZero_of_pos _ (Nat.add_pos_right _ m.pos)]
          exact congrArg (x : ℕ+ → ℂ) (PNat.eq (by rw [Nat.succPNat_coe]; exact hreq.symm))
        have h2 : seqAtZero (x : ℕ+ → ℂ) k = (x : ℕ+ → ℂ) ik :=
          seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk0)
        rw [h1, h2] at hrel
        apply mul_left_cancel₀ hβ0
        rw [hrel, ← mul_assoc, mul_inv_cancel₀ hβ0, one_mul]
      have ha0 : (x : ℕ+ → ℂ) i ≠ 0 := by
        rw [hxi_eq]
        exact mul_ne_zero (inv_ne_zero hβ0) hxk0
      have hβinv_pow : (β⁻¹) ^ (d - 1) = β := by
        apply mul_left_cancel₀ (pow_ne_zero (d - 1) hβ0)
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero (d - 1) hβ0), ← pow_succ,
          show d - 1 + 1 = d by omega, hβd]
      have hδ_rel : ((d : ℂ) * (x : ℕ+ → ℂ) i ^ (d - 1))⁻¹ =
          β⁻¹ * (deltaCoeff d (x : ℕ+ → ℂ) k)⁻¹ := by
        rw [hxi_eq, mul_pow, hβinv_pow, deltaCoeff_of_pos d _ (Nat.pos_of_ne_zero hk0)]
        have h1 : (d : ℂ) * (β * (x : ℕ+ → ℂ) ik ^ (d - 1)) =
            β * ((d : ℂ) * (x : ℕ+ → ℂ) ik ^ (d - 1)) := by ring
        rw [h1, mul_inv]
      have hapow : (x : ℕ+ → ℂ) i ^ d = (y : ℕ+ → ℂ) ik1 - (y : ℕ+ → ℂ) 1 := by
        rw [hxi_eq, mul_pow, inv_pow, hβd, inv_one, one_mul]
        have hstep := congrFun (congrArg (Subtype.val : ↥(moduliSubspace β k m) → ℕ+ → ℂ) hy) ik1
        rw [coe_moduliMap_apply,
          kochSeqMap_apply_of_two_le d β k m x (by rw [Nat.succPNat_coe]; omega)] at hstep
        have hprev : seqAtZero (x : ℕ+ → ℂ) ((ik1 : ℕ) - 1) = (x : ℕ+ → ℂ) ik := by
          rw [Nat.succPNat_coe, Nat.succ_sub_one]
          exact seqAtZero_of_pos (x : ℕ+ → ℂ) (Nat.pos_of_ne_zero hk0)
        rw [hprev, hy1] at hstep
        exact eq_sub_of_add_eq hstep
      have htk1 : t ≠ (y : ℕ+ → ℂ) ik1 := by
        have hqp := ht ⟨k, Nat.lt_add_of_pos_right m.pos⟩
        rwa [quadPole_apply] at hqp
      have hwa : w ^ d ≠ (x : ℕ+ → ℂ) i ^ d := by
        rw [hw, hapow]
        intro heq
        exact htk1 (sub_left_injective heq)
      rw [pushforward_single_pole_sum hd hξ hw0 ha0 hwa,
        quadDiffDensity_smul, quadDiffDensity_sub, quadDiffDensity_single, quadDiffDensity_single,
        quadPole_apply, quadPole_apply, hδ_rel, hw, hapow]
      have hik1 : (⟨k, Nat.lt_add_of_pos_right m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = ik1 :=
        PNat.eq rfl
      have hzero : (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1 :=
        PNat.eq rfl
      rw [hik1, hzero,
        show (t - (y : ℕ+ → ℂ) 1) - ((y : ℕ+ → ℂ) ik1 - (y : ℕ+ → ℂ) 1) =
          t - (y : ℕ+ → ℂ) ik1 by ring]
      change (β⁻¹ * (deltaCoeff d (x : ℕ+ → ℂ) k)⁻¹) *
          (((y : ℕ+ → ℂ) ik1 - (y : ℕ+ → ℂ) 1) /
            ((t - (y : ℕ+ → ℂ) 1) * (t - (y : ℕ+ → ℂ) ik1))) =
        (β⁻¹ * (deltaCoeff d (x : ℕ+ → ℂ) k)⁻¹) *
          ((t - (y : ℕ+ → ℂ) ik1)⁻¹ - (t - (y : ℕ+ → ℂ) 1)⁻¹)
      congr 1
      have h1 : t - (y : ℕ+ → ℂ) 1 ≠ 0 := sub_ne_zero.mpr ht1
      have h2 : t - (y : ℕ+ → ℂ) ik1 ≠ 0 := sub_ne_zero.mpr htk1
      field_simp
      ring

/-- Lemma 4.11: for any $c \in \mathbb{C}^{k+m}$, $t \notin \{z_1, \dots, z_{k+m}\}$,
and $w \in \mathbb{C}$ with $w^d = t - z_1$,
$$\sum_{j=0}^{d-1} \frac{q_c(\xi^j w)}{(d (\xi^j w)^{d-1})^2} = q_{P_* c}(t).$$ -/
theorem quadDiffDensity_pushforward
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    (c : Fin (k + (m : ℕ)) → ℂ) {t w : ℂ}
    (ht : ∀ r : Fin (k + (m : ℕ)), t ≠ quadPole (z : ℕ+ → ℂ) r)
    (hw : w ^ d = t - (z : ℕ+ → ℂ) 1) :
    ∑ j : Fin d,
      quadDiffDensity k m (z : ℕ+ → ℂ) c
          (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (j : ℕ) * w) /
        ((d : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (j : ℕ) * w) ^
          (d - 1)) ^ 2 =
      quadDiffDensity k m (z : ℕ+ → ℂ) (quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ) c) t :=
  quadDiffDensity_pushforward_step d β hd hβd hβ1 k m hz.eq
    (fun hcrit ↦ hnpc (criticalValueSet_subset_postCriticalSet _
      (mem_criticalValueSet_iff.mpr ⟨z, hcrit, hz.eq⟩)))
    c ht hw

/-- Natural linear projection $\pi \colon \mathbb{C}^{k+m} \to \mathcal{M}_{k,m}^*$ sending the
$r$-th standard basis vector $e_r$ to $\omega_{r+1}$. -/
noncomputable def quadDiffToDualLinear (β : ℂ) (k : ℕ) (m : ℕ+) :
    (Fin (k + (m : ℕ)) → ℂ) →ₗ[ℂ] Module.Dual ℂ ↥(moduliSubspace β k m) :=
  (Pi.basisFun ℂ (Fin (k + (m : ℕ)))).constr ℂ fun r ↦
    omegaForm β k m r.1.succPNat

lemma quadDiffToDualLinear_def (β : ℂ) (k : ℕ) (m : ℕ+) :
    quadDiffToDualLinear β k m =
      (Pi.basisFun ℂ (Fin (k + (m : ℕ)))).constr ℂ fun r ↦
        omegaForm β k m r.1.succPNat := by rfl

@[simp] theorem quadDiffToDualLinear_single (β : ℂ) (k : ℕ) (m : ℕ+)
    (r : Fin (k + (m : ℕ))) :
    quadDiffToDualLinear β k m (Pi.single r 1) =
      omegaForm β k m r.1.succPNat := by
  have hbas : Pi.basisFun ℂ (Fin (k + (m : ℕ))) r = Pi.single r 1 :=
    Pi.basisFun_apply ℂ (Fin (k + (m : ℕ))) r
  rw [← hbas, quadDiffToDualLinear_def, Module.Basis.constr_basis]

/-- Surjectivity of $\pi \colon \mathbb{C}^{k+m} \twoheadrightarrow \mathcal{M}_{k,m}^*$. -/
theorem quadDiffToDualLinear_surjective {β : ℂ} (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    Function.Surjective (quadDiffToDualLinear β k m) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (omegaBasis β hβ0 k m).span_eq, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  rw [omegaBasis_apply]
  refine ⟨Pi.single ⟨r.1, by have := r.2; omega⟩ 1, ?_⟩
  rw [quadDiffToDualLinear_single]
  exact congrArg (omegaForm β k m) (PNat.eq rfl)

/-- Intertwining relation $\pi \circ P_* = L_* \circ \pi$ between the pushforward $P_*$ and the
inverse transpose $L_*$. -/
theorem quadDiffToDualLinear_comp_quadDiffPushforwardLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    quadDiffToDualLinear β k m ∘ₗ quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ) =
      moduliDualInvLinear d β hd hβd k m z ∘ₗ quadDiffToDualLinear β k m := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  apply (Pi.basisFun ℂ (Fin (k + (m : ℕ)))).ext
  intro r
  rw [Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, quadDiffToDualLinear_single]
  by_cases hr : r.1 + 1 < k + (m : ℕ)
  · rw [quadDiffPushforwardLinear_single_lt d β k m _ hr, map_smul, map_sub,
      quadDiffToDualLinear_single, quadDiffToDualLinear_single,
      moduliDualInvLinear_omegaForm d β hd hβd k m z
        (by rw [Nat.succPNat_coe]; omega)]
    have hsucc : (⟨r.1 + 1, hr⟩ : Fin (k + (m : ℕ))).1.succPNat = r.1.succPNat + 1 :=
      PNat.eq (by simp)
    have hzero : (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1 :=
      PNat.eq rfl
    rw [hsucc, hzero, Nat.succPNat_coe]
  · have hreq : r.1 + 1 = k + (m : ℕ) := by have := r.2; omega
    have hnat : omegaForm β k m r.1.succPNat = omegaFormNat β k m (k + (m : ℕ)) := by
      rw [← omegaFormNat_pnat, Nat.succPNat_coe, Nat.succ_eq_add_one, hreq]
    rw [quadDiffPushforwardLinear_single_last d β k m _ hr, hnat,
      omegaFormNat_add_period_eq hβ0 k m]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, map_smul, map_sub, quadDiffToDualLinear_single]
      let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk0⟩
      have hnatk : omegaFormNat β k m k = omegaForm β k m ik :=
        omegaFormNat_of_pos β k m (Nat.pos_of_ne_zero hk0)
      rw [hnatk, moduliDualInvLinear_omegaForm d β hd hβd k m z
        (by change k ≤ _; have := m.pos; omega)]
      have hksucc : (⟨k, Nat.lt_add_of_pos_right m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat =
          ik + 1 := PNat.eq (by rw [PNat.add_coe]; simp [ik])
      have hzero : (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1 :=
        PNat.eq rfl
      rw [hksucc, hzero, smul_smul]
      rfl

/-- Every eigenvalue of $L_*$ is also an eigenvalue of $P_*$. -/
theorem hasEigenvalue_quadDiffPushforwardLinear_of_hasEigenvalue_moduliDualInvLinear
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) {ν : ℂ}
    (hν : Module.End.HasEigenvalue (moduliDualInvLinear d β hd hβd k m z) ν) :
    Module.End.HasEigenvalue (quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ)) ν := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let π := quadDiffToDualLinear β k m
  have hπ_inj : Function.Injective π.dualMap := by
    intro φ₁ φ₂ heq
    ext y
    obtain ⟨x, rfl⟩ := quadDiffToDualLinear_surjective hβ0 k m y
    exact DFunLike.congr_fun heq x
  rw [← Module.End.hasEigenvalue_dualMap_iff] at hν ⊢
  rcases hν.exists_hasEigenvector with ⟨φ, hφ_mem, hφ0⟩
  rw [Module.End.mem_eigenspace_iff] at hφ_mem
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := π.dualMap φ) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    change (π ∘ₗ quadDiffPushforwardLinear d β k m (z : ℕ+ → ℂ)).dualMap φ = ν • π.dualMap φ
    rw [quadDiffToDualLinear_comp_quadDiffPushforwardLinear d β hd hβd k m z,
      ← LinearMap.dualMap_comp_dualMap, LinearMap.comp_apply, hφ_mem, map_smul]
  · intro h0
    exact hφ0 (hπ_inj (h0.trans (map_zero π.dualMap).symm))

end QuadraticDifferentials

end Papers.arxiv_2110_09340

end
