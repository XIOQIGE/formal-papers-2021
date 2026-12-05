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

public import Papers.arxiv_2110_09340.InsidePostcritical
public import Papers.arxiv_2110_09340.PeriodicOutside

import PaperLib.Dynamics.Complex.Multiplier.Invariance
import PaperLib.Dynamics.Polynomial.PostcriticalMultiplier

/-!
# Main Fixed-Point Theorems (Theorem B', Theorem A', Theorem A) and Source Discrepancies

This module formalizes the headline fixed-point classification and eigenvalue lower bounds of
Van Tu Le, *Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms:

1. **Theorem B'** (`\label{thm: Koch prime}`, `theoremB_prime`): complete characterization of fixed
   points $\mathbf{z} \in \mathcal{M}_{k,m} \setminus \{\mathbf{0}\}$ of $F_{k,m}$, their
   associated post-critically finite unicritical polynomials $P(t) = t^d + z_1$, partial-order
   restriction, holomorphic conjugacy with $G_{k,m}$, repelling spectrum outside $PC$, and
   annihilator spectrum inside $PC$.
2. **Counterexamples to Literal Theorem A'** (`\label{thm:theoremA'}`):
   - `not_literalTheoremAPrimeClaim`: refutes the literal `z_1` formulation when $k \ge 1$ using
     $(d, \beta, k, m, z, \mu) = (2, -1, 1, 2, (4, 4), 2)$, where $z_1 = 4$ has exact type
     $(0, 1)$ under $P_z(t) = (t - 2)^2$ and all three cases fail.
   - `not_repairedExclusiveTheoremAPrimeClaim`: refutes mutual exclusivity ("Only one") even after
     repairing `z_1` to the critical value of $P_z$, using
     $(d, \beta, k, m, z, \mu) = (6, \zeta, 1, 6, (1,\dots,1), 6)$ with $\zeta^2 - \zeta + 1 = 0$,
     where Cases (2) and (3) hold simultaneously.
3. **Repaired Theorem A'** (`theoremA_prime`): non-exclusive trichotomy stated with the exact
   preperiod and period $(k', m')$ of the critical value of $P_z$ ($z_1$ if $k = 0$, $0$ if
   $k \ge 1$).
4. **Theorem A** (`\label{thm:theoremA}`, `theoremA`): every eigenvalue $\mu$ of $D_z G_{k,m}$ at
   any fixed point $z \in \mathbb{C}^{k+m-1}$ satisfies $\mu = 0$ or $1 < \|\mu\|$.
-/

public section

namespace Papers.arxiv_2110_09340

open Polynomial Set Function

/-! ### Associated polynomials $P_z$, critical values, and affine conjugacy -/

section CriticalValueConjugacy

/-- Critical value of the polynomial $P_z$ associated to $z \in \mathbb{C}^{k+m-1}$:
$P_z(0) = -z_{m-1}^d$ when $k = 0$, and $0 = P_z((\beta z_{k+m-1} - z_{k-1})/(\beta - 1))$ when
$k \ge 1$. -/
noncomputable def associatedPolyGCritValue (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) : ℂ :=
  if k = 0 then (associatedPolyG d β k m z).eval 0 else 0

lemma associatedPolyGCritValue_def (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    associatedPolyGCritValue d β k m z =
      if k = 0 then (associatedPolyG d β k m z).eval 0 else 0 := by rfl

@[simp] lemma associatedPolyGCritValue_zero {d : ℕ} (hd : 1 ≤ d) (β : ℂ) (m : ℕ+)
    (z : Fin (0 + (m : ℕ) - 1) → ℂ) :
    associatedPolyGCritValue d β 0 m z = -tupleAtZero z ((m : ℕ) - 1) ^ d := by
  simp [associatedPolyGCritValue_def, zero_pow (by omega : d ≠ 0)]

lemma associatedPolyGCritValue_of_ne_zero (d : ℕ) (β : ℂ) {k : ℕ} (hk : k ≠ 0) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    associatedPolyGCritValue d β k m z = 0 := by
  simp [associatedPolyGCritValue_def, hk]

theorem criticalPoints_associatedPolyG {d : ℕ} (hd : 2 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    (associatedPolyG d β k m z).criticalPoints =
      {if k = 0 then 0 else -kochShiftTerm β k m z} := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : d - 1 ≠ 0 := by omega
  ext c
  rw [Polynomial.mem_criticalPoints, Set.mem_singleton_iff]
  by_cases hk : k = 0
  · subst hk
    rw [associatedPolyG_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp [hd0, pow_eq_zero_iff hd1]
  · rw [associatedPolyG_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, mul_one]
    simp [hk, hd0, pow_eq_zero_iff hd1, add_eq_zero_iff_eq_neg]

theorem eval_criticalPoint_associatedPolyG {d : ℕ} (hd : 2 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    ∀ c ∈ (associatedPolyG d β k m z).criticalPoints,
      (associatedPolyG d β k m z).eval c = associatedPolyGCritValue d β k m z := by
  intro c hc
  rw [criticalPoints_associatedPolyG hd, Set.mem_singleton_iff] at hc
  subst hc
  by_cases hk : k = 0
  · subst hk; simp [associatedPolyGCritValue_def]
  · simp [associatedPolyGCritValue_def, hk, zero_pow (by omega : d ≠ 0)]

private noncomputable def shiftOffset (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) : ℂ :=
  if k = 0 then 0 else kochShiftTerm β k m z

private lemma kochConjEquiv_apply_one {d : ℕ} (hd : 1 ≤ d) {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {k : ℕ} {m : ℕ+} {z : Fin (k + (m : ℕ) - 1) → ℂ}
    (hz : IsFixedPt (kochMapG d β k m) z) :
    (kochConjEquiv β hβ0 hβ1 k m z : ℕ+ → ℂ) 1 =
      associatedPolyGCritValue d β k m z + shiftOffset β k m z := by
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  have h1 : seqAtZero (Φ z : ℕ+ → ℂ) 1 = (Φ z : ℕ+ → ℂ) 1 := seqAtZero_pnat _ 1
  have hm_pos : 0 < (m : ℕ) := m.pos
  by_cases hk : k = 0
  · subst hk
    rw [associatedPolyGCritValue_zero hd, shiftOffset, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      add_zero]
    by_cases hm1 : (m : ℕ) = 1
    · have hz0 : z = 0 := funext fun r ↦ absurd r.2 (by omega)
      have hΦ0 : Φ z = 0 := by rw [hz0, map_zero]
      have htu0 : tupleAtZero z ((m : ℕ) - 1) = 0 := by
        simp [tupleAtZero_def, hm1]
      rw [hΦ0, htu0, zero_pow (by omega : d ≠ 0), neg_zero]
      rfl
    · have hpos : 0 < 0 + (m : ℕ) - 1 := by omega
      have hcoord := tupleAtZero_moduliCoordEquiv β hβ0 0 m (Φ z) (idx := 1) hpos
      have hcoord_eq : moduliCoordEquiv β hβ0 0 m (Φ z) = moduliCoordCLE β hβ0 0 m (Φ z) :=
        funext fun r ↦ by rw [moduliCoordEquiv_apply, moduliCoordCLE_apply]
      rw [h1, hcoord_eq, moduliCoordCLE_kochConjEquiv] at hcoord
      have hτ : tupleAtZero (tauEquiv β hβ0 hβ1 0 m z) 1 = z ⟨0, hpos⟩ := by
        rw [tupleAtZero_of_bounds _ le_rfl hpos, tauEquiv_apply]
        simp
      rw [← hcoord, hτ]
      have hfix0 := congrFun hz.eq ⟨0, hpos⟩
      rw [kochMapG_zero_apply] at hfix0
      simp only [↓reduceIte, zero_sub] at hfix0
      exact hfix0.symm
  · have hpos : 1 ≤ k + (m : ℕ) - 1 := by omega
    have hcoord := tupleAtZero_moduliCoordEquiv β hβ0 k m (Φ z) (idx := 1) hpos
    have hcoord_eq : moduliCoordEquiv β hβ0 k m (Φ z) = moduliCoordCLE β hβ0 k m (Φ z) :=
      funext fun r ↦ by rw [moduliCoordEquiv_apply, moduliCoordCLE_apply]
    rw [h1, hcoord_eq, moduliCoordCLE_kochConjEquiv] at hcoord
    have hτ : tupleAtZero (tauEquiv β hβ0 hβ1 k m z) 1 = kochShiftTerm β k m z := by
      rw [tupleAtZero_of_bounds _ le_rfl hpos, tauEquiv_apply]
      simp [hk]
    rw [associatedPolyGCritValue_of_ne_zero d β hk, zero_add, shiftOffset,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk, ← hcoord, hτ]

private lemma semiconj_associatedPolyG_unicriticalPoly {d : ℕ} (hd : 1 ≤ d) {β : ℂ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) {k : ℕ} {m : ℕ+} {z : Fin (k + (m : ℕ) - 1) → ℂ}
    (hz : IsFixedPt (kochMapG d β k m) z) :
    Function.Semiconj (fun t : ℂ ↦ t + shiftOffset β k m z)
      (associatedPolyG d β k m z).eval
      (unicriticalPoly d ((kochConjEquiv β hβ0 hβ1 k m z : ℕ+ → ℂ) 1)).eval := by
  intro t
  dsimp only
  rw [eval_unicriticalPoly, eval_associatedPolyG, kochConjEquiv_apply_one hd hβ0 hβ1 hz]
  by_cases hk : k = 0
  · subst hk
    simp [shiftOffset, associatedPolyGCritValue_zero hd, sub_eq_add_neg]
  · simp only [hk, ↓reduceIte, shiftOffset, associatedPolyGCritValue_of_ne_zero d β hk, zero_add]

theorem isSeqExactType_iff_isExactPreperiodic_eval_one {d : ℕ} (hd : 2 ≤ d)
    {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+}
    {z : ↥(moduliSubspace β k m)} (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z) :
    IsExactPreperiodic (unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval ((z : ℕ+ → ℂ) 1) k' m' ↔
      IsSeqExactType (z : ℕ+ → ℂ) k' m' := by
  let P := unicriticalPoly d ((z : ℕ+ → ℂ) 1)
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  have hpre_iff : ∀ (a : ℕ) (b : ℕ+),
      IsPreperiodicOf P.eval ((z : ℕ+ → ℂ) 1) a b ↔ IsSeqPreperiodicType (z : ℕ+ → ℂ) a b := by
    intro a b
    have hz1 : (z : ℕ+ → ℂ) 1 = P.eval 0 := by
      have := congrFun horb 1
      rwa [criticalOrbitSeq_apply, PNat.one_coe, iterate_one] at this
    have hR : (z : ℕ+ → ℂ) ∈ preperSubspace a b ↔
        (P.eval^[a + 1 + (b : ℕ)]) 0 = (P.eval^[a + 1]) 0 := by
      rw [horb, criticalOrbitSeq_mem_preperSubspace_iff]
    rw [isPreperiodicOf_iff, isSeqPreperiodicType_iff, hR, hz1,
      ← iterate_succ_apply P.eval (a + (b : ℕ)) 0, ← iterate_succ_apply P.eval a 0,
      show a + 1 + (b : ℕ) = a + (b : ℕ) + 1 by omega]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨b.pos, h⟩⟩
  rw [isExactPreperiodic_iff, isSeqExactType_iff]
  constructor
  · rintro ⟨hkm, hmink, hminm⟩
    refine ⟨(hpre_iff k' m').mp hkm, fun a b hab ↦ hmink a b ((hpre_iff a b).mpr hab),
      fun b hb ↦ hminm b ((hpre_iff k' b).mpr hb)⟩
  · rintro ⟨hkm, hmink, hminm⟩
    refine ⟨(hpre_iff k' m').mpr hkm, fun a b hab ↦ ?_, fun b hb ↦ ?_⟩
    · have hb_pos : 0 < b := (isPreperiodicOf_iff.mp hab).1
      exact hmink a ⟨b, hb_pos⟩ ((hpre_iff a ⟨b, hb_pos⟩).mp hab)
    · have hb_pos : 0 < b := (isPreperiodicOf_iff.mp hb).1
      exact hminm ⟨b, hb_pos⟩ ((hpre_iff k' ⟨b, hb_pos⟩).mp hb)

theorem isExactPreperiodic_critValue_associatedPolyG_iff {d : ℕ} (hd : 2 ≤ d)
    {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+}
    {z : Fin (k + (m : ℕ) - 1) → ℂ} (hz : IsFixedPt (kochMapG d β k m) z) :
    IsExactPreperiodic (associatedPolyG d β k m z).eval (associatedPolyGCritValue d β k m z)
        k' m' ↔
      IsSeqExactType (kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m z : ℕ+ → ℂ)
        k' m' := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  let P := associatedPolyG d β k m z
  let Q := unicriticalPoly d ((Φ z : ℕ+ → ℂ) 1)
  let φ : ℂ → ℂ := fun t ↦ t + shiftOffset β k m z
  have hsemi : Function.Semiconj φ P.eval Q.eval :=
    semiconj_associatedPolyG_unicriticalPoly (by omega) hβ0 hβ1 hz
  have hφ_inj : Function.Injective φ := add_left_injective (shiftOffset β k m z)
  have hφ_val : φ (associatedPolyGCritValue d β k m z) = (Φ z : ℕ+ → ℂ) 1 :=
    (kochConjEquiv_apply_one (by omega) hβ0 hβ1 hz).symm
  have hpre_iff : ∀ a b : ℕ,
      IsPreperiodicOf P.eval (associatedPolyGCritValue d β k m z) a b ↔
        IsPreperiodicOf Q.eval ((Φ z : ℕ+ → ℂ) 1) a b := by
    intro a b
    rw [isPreperiodicOf_iff, isPreperiodicOf_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [← hφ_inj.eq_iff, hsemi.iterate_right (a + b), hsemi.iterate_right a, hφ_val]
  have hex_iff :
      IsExactPreperiodic P.eval (associatedPolyGCritValue d β k m z) k' m' ↔
        IsExactPreperiodic Q.eval ((Φ z : ℕ+ → ℂ) 1) k' m' := by
    simp only [isExactPreperiodic_iff, hpre_iff]
  have hΦ_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k m) (Φ z) :=
    (isFixedPt_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m z).mpr hz
  exact hex_iff.trans (isSeqExactType_iff_isExactPreperiodic_eval_one hd hβd hβ1 hΦ_fix)

theorem periodicMultiplier_associatedPolyG_eq {d : ℕ} (hd : 2 ≤ d)
    {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k : ℕ} {m : ℕ+}
    {z : Fin (k + (m : ℕ) - 1) → ℂ} (hz : IsFixedPt (kochMapG d β k m) z)
    (k' m' : ℕ) :
    Dynamics.periodicMultiplier (associatedPolyG d β k m z).eval m'
        (((associatedPolyG d β k m z).eval^[k']) (associatedPolyGCritValue d β k m z)) =
      Dynamics.periodicMultiplier
        (unicriticalPoly d
          ((kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m z : ℕ+ → ℂ) 1)).eval
        m'
        (((unicriticalPoly d
          ((kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m z : ℕ+ → ℂ) 1)).eval^[k'])
          ((kochConjEquiv β (rootOfUnity_ne_zero (by omega) hβd) hβ1 k m z : ℕ+ → ℂ) 1)) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  let P := associatedPolyG d β k m z
  let Q := unicriticalPoly d ((Φ z : ℕ+ → ℂ) 1)
  let φ : ℂ → ℂ := fun t ↦ t + shiftOffset β k m z
  have hsemi : Function.Semiconj φ P.eval Q.eval :=
    semiconj_associatedPolyG_unicriticalPoly (by omega) hβ0 hβ1 hz
  have hφ_val : φ (associatedPolyGCritValue d β k m z) = (Φ z : ℕ+ → ℂ) 1 :=
    (kochConjEquiv_apply_one (by omega) hβ0 hβ1 hz).symm
  let x₀ := (P.eval^[k']) (associatedPolyGCritValue d β k m z)
  have hφ_x₀ : (Q.eval^[k']) ((Φ z : ℕ+ → ℂ) 1) = φ x₀ := by
    rw [← hφ_val, hsemi.iterate_right k' (associatedPolyGCritValue d β k m z)]
  change Dynamics.periodicMultiplier P.eval m' x₀ =
    Dynamics.periodicMultiplier Q.eval m' ((Q.eval^[k']) ((Φ z : ℕ+ → ℂ) 1))
  rw [hφ_x₀]
  have hP_diff : DifferentiableAt ℂ (P.eval^[m']) x₀ :=
    (Polynomial.differentiable P).iterate m' x₀
  have hQ_diff : DifferentiableAt ℂ (Q.eval^[m']) (φ x₀) :=
    (Polynomial.differentiable Q).iterate m' (φ x₀)
  have hφ_deriv : ∀ w : ℂ, HasDerivAt φ 1 w := fun w ↦
    (hasDerivAt_id w).add_const (shiftOffset β k m z)
  have hlhs : HasDerivAt (φ ∘ P.eval^[m']) (1 * deriv (P.eval^[m']) x₀) x₀ :=
    (hφ_deriv (P.eval^[m'] x₀)).comp x₀ hP_diff.hasDerivAt
  have hrhs : HasDerivAt (Q.eval^[m'] ∘ φ) (deriv (Q.eval^[m']) (φ x₀) * 1) x₀ :=
    hQ_diff.hasDerivAt.comp x₀ (hφ_deriv x₀)
  have hcomp : φ ∘ P.eval^[m'] = Q.eval^[m'] ∘ φ := (hsemi.iterate_right m').comp_eq
  have heq := hlhs.unique (hcomp ▸ hrhs)
  rw [Dynamics.periodicMultiplier_def, Dynamics.periodicMultiplier_def]
  linear_combination heq

end CriticalValueConjugacy

/-! ### Theorem B' (`\label{thm: Koch prime}`) -/

section TheoremBPrime

/-- **Theorem B'** (`\label{thm: Koch prime}`): structural characterization of every fixed
point $\mathbf{z} \in \mathcal{M}_{k,m}$ of $F_{k,m}$ of exact type $(k', m')$ (in particular
every nonzero fixed point), bundling (1) its post-critically finite unicritical polynomial
$P(t) = t^d + z_1$, (2) the partial-order restriction $\mathcal{M}_{k',m'} \le \mathcal{M}_{k,m}$,
(3) holomorphic conjugacy $F_{k,m} \sim G_{k,m}$ when $k + m - 1 \ge 2$,
(4) strict repelling spectrum of $D_{\mathbf{z}} F_{k',m'}$, and
(5) the annihilator spectrum $\mathrm{Spec}(D_{\mathbf{z}} F_{k,m})^*|_{\mathcal{M}_{k',m'}^0}$
when $(k', m') \ne (k, m)$. -/
theorem theoremB_prime (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    {k' : ℕ} {m' : ℕ+} (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') :
    let P := unicriticalPoly d ((z : ℕ+ → ℂ) 1)
    let lam := Dynamics.periodicMultiplier P.eval (m' : ℕ) ((P.eval^[k']) ((z : ℕ+ → ℂ) 1))
    (P.IsPostcriticallyFinite ∧ (z : ℕ+ → ℂ) = criticalOrbitSeq P ∧
        IsExactPreperiodic P.eval ((z : ℕ+ → ℂ) 1) k' m') ∧
      (KochPairLE (k', m') (k, m) ∧
        ∀ a : ℕ, ∀ b : ℕ+,
          KochPairLE (a, b) (k, m) ↔
            ∃ hle : moduliSubspace β a b ≤ moduliSubspace β k m,
              ∀ w : ↥(moduliSubspace β a b),
                moduliMap d β hd hβd hβ1 k m (Submodule.inclusion hle w) =
                  Submodule.inclusion hle (moduliMap d β hd hβd hβ1 a b w)) ∧
      (2 ≤ k + (m : ℕ) - 1 →
        ∃ Φ : (Fin (k + (m : ℕ) - 1) → ℂ) ≃L[ℂ] ↥(moduliSubspace β k m),
          ContDiff ℂ ⊤ Φ ∧ ContDiff ℂ ⊤ Φ.symm ∧
            Function.Semiconj Φ (kochMapG d β k m) (moduliMap d β hd hβd hβ1 k m)) ∧
      (∀ z' : ↥(moduliSubspace β k' m'),
        (z' : ℕ+ → ℂ) = (z : ℕ+ → ℂ) →
          z' ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k' m') ∧
            ∀ μ : ℂ, Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k' m' z') μ →
              1 < ‖μ‖) ∧
      ((k', m') ≠ (k, m) →
        ∀ (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
          (z' : ↥(moduliSubspace β k' m')),
        (z' : ℕ+ → ℂ) = (z : ℕ+ → ℂ) →
          ∀ μ : ℂ, Module.End.HasEigenvalue (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') μ ↔
            if k' = 0 then μ = 0
            else μ ^ (m : ℕ) = lam ^ ((m : ℕ) / (m' : ℕ)) ∧ μ ^ (m' : ℕ) ≠ lam) := by
  intro P lam
  obtain ⟨hP, hle_km⟩ := fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE hz hex
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  refine ⟨⟨hP.isPostcriticallyFinite, horb,
      (isSeqExactType_iff_isExactPreperiodic_eval_one hd hβd hβ1 hz).mpr hex⟩,
    ⟨hle_km, fun a b ↦ ⟨fun hab ↦ ?_, fun ⟨hle, _⟩ ↦ ?_⟩⟩,
    fun _ ↦ exists_holomorphicConj_kochMapG_moduliMap d β hd hβd hβ1 k m,
    fun z' hz'_coe ↦ ?_, fun hne hle z' hz'_coe μ ↦ ?_⟩
  · have hle := (kochPairLE_iff_moduliSubspace_le hd hβd hβ1 a b k m).mp hab
    exact ⟨hle, fun w ↦ moduliMap_inclusion_eq d β hd hβd hβ1 hle w⟩
  · exact (kochPairLE_iff_moduliSubspace_le hd hβd hβ1 a b k m).mpr hle
  · have hle := (kochPairLE_iff_moduliSubspace_le hd hβd hβ1 k' m' k m).mp hle_km
    have hz'_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k' m') z' := by
      apply Submodule.inclusion_injective hle
      rw [← moduliMap_inclusion_eq d β hd hβd hβ1 hle z',
        show Submodule.inclusion hle z' = z from Subtype.ext hz'_coe, hz.eq]
    have hex' : IsSeqExactType (z' : ℕ+ → ℂ) k' m' := hz'_coe ▸ hex
    have hnpc' : z' ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k' m') :=
      (fixedPt_notMem_postCriticalSet_moduliMap_iff_isSeqExactType hz'_fix).mpr hex'
    exact ⟨hnpc', fun μ hμ ↦
      one_lt_norm_of_hasEigenvalue_moduliDerivLinear_of_notMem_postCriticalSet
        d β hd hβd hβ1 k' m' hz'_fix hnpc' hμ⟩
  · have hlt : KochPairLT (k', m') (k, m) := kochPairLT_iff.mpr ⟨hle_km, hne⟩
    have hz'_inc : Submodule.inclusion hle z' = z := Subtype.ext hz'_coe
    have hz'_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k m) (Submodule.inclusion hle z') :=
      hz'_inc.symm ▸ hz
    have hex' : IsSeqExactType (z' : ℕ+ → ℂ) k' m' := hz'_coe ▸ hex
    have hspec :=
      hasEigenvalue_annihilatorDualDerivLinear_iff d β hd hβd hβ1 hle z' hz'_fix hex' hlt μ
    simpa [P, lam, hz'_coe] using hspec

end TheoremBPrime

/-! ### Source discrepancy disproofs for literal Theorem A' (`\label{thm:theoremA'}`) -/

section TheoremAPrimeErrata

/-- Exclusivity predicate "only one of $P_1, P_2, P_3$ happens". -/
def OnlyOneOfThree (P₁ P₂ P₃ : Prop) : Prop :=
  (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃)

/-- Literal compiled statement of Theorem A' (`\label{thm:theoremA'}`, `koch_map.tex:315–327`)
using `tupleAtZero z 1` (`z_1`) for $(k', m')$ and `OnlyOneOfThree` exclusivity. -/
def LiteralTheoremAPrimeClaim : Prop :=
  ∀ (d : ℕ) (β : ℂ), 2 ≤ d → β ^ d = 1 → β ≠ 1 →
    ∀ (k : ℕ) (m : ℕ+), 2 ≤ k + (m : ℕ) - 1 →
      ∀ (z : Fin (k + (m : ℕ) - 1) → ℂ) (μ : ℂ),
        HasFixedPtEigenvalue (kochMapG d β k m) z μ →
          ∀ (k' : ℕ) (m' : ℕ+),
            IsExactPreperiodic (associatedPolyG d β k m z).eval (tupleAtZero z 1) k' m' →
              let lam := Dynamics.periodicMultiplier (associatedPolyG d β k m z).eval (m' : ℕ)
                (((associatedPolyG d β k m z).eval^[k']) (tupleAtZero z 1))
              OnlyOneOfThree (μ = 0)
                (∃ w : Fin (k' + (m' : ℕ) - 1) → ℂ,
                  w ∉ postCriticalSet (kochMapG d β k' m') ∧
                    HasFixedPtEigenvalue (kochMapG d β k' m') w μ)
                (μ ^ (m : ℕ) = lam ^ ((m : ℕ) / (m' : ℕ)) ∧ μ ^ (m' : ℕ) ≠ lam)

/-- Exclusive critical-value version of Theorem A' (keeping `OnlyOneOfThree` after repairing
`z_1` to the critical value of $P_z$). -/
def RepairedExclusiveTheoremAPrimeClaim : Prop :=
  ∀ (d : ℕ) (β : ℂ), 2 ≤ d → β ^ d = 1 → β ≠ 1 →
    ∀ (k : ℕ) (m : ℕ+), 2 ≤ k + (m : ℕ) - 1 →
      ∀ (z : Fin (k + (m : ℕ) - 1) → ℂ) (μ : ℂ),
        HasFixedPtEigenvalue (kochMapG d β k m) z μ →
          ∀ (k' : ℕ) (m' : ℕ+),
            IsExactPreperiodic (associatedPolyG d β k m z).eval
                (associatedPolyGCritValue d β k m z) k' m' →
              let lam := Dynamics.periodicMultiplier (associatedPolyG d β k m z).eval (m' : ℕ)
                (((associatedPolyG d β k m z).eval^[k']) (associatedPolyGCritValue d β k m z))
              OnlyOneOfThree (μ = 0)
                (∃ w : Fin (k' + (m' : ℕ) - 1) → ℂ,
                  w ∉ postCriticalSet (kochMapG d β k' m') ∧
                    HasFixedPtEigenvalue (kochMapG d β k' m') w μ)
                (μ ^ (m : ℕ) = lam ^ ((m : ℕ) / (m' : ℕ)) ∧ μ ^ (m' : ℕ) ≠ lam)

private lemma kochMapG_smul (d : ℕ) (β : ℂ) {hd : 2 ≤ d} (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (c : ℂ) (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    kochMapG d β k m (c • z) = (c ^ d) • kochMapG d β k m z := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  have hsemi := semiconj_kochConjEquiv d β hd hβd hβ1 k m
  apply Φ.injective
  rw [hsemi (c • z), map_smul, moduliMap_smul, map_smul, hsemi z]

/-- For every nonzero fixed point $z$ of $G_{k,m}$, the degree $(d : \mathbb{C})$ is an
eigenvalue of $D_z G_{k,m}$ with eigenvector $z$. -/
private lemma hasFixedPtEigenvalue_degree_of_isFixedPt {d : ℕ} (hd : 2 ≤ d)
    {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k : ℕ} {m : ℕ+}
    {z : Fin (k + (m : ℕ) - 1) → ℂ} (hz : IsFixedPt (kochMapG d β k m) z) (hz0 : z ≠ 0) :
    HasFixedPtEigenvalue (kochMapG d β k m) z (d : ℂ) := by
  refine hasFixedPtEigenvalue_iff.mpr ⟨hz, Module.End.hasEigenvalue_of_hasEigenvector (x := z)
    ⟨?_, hz0⟩⟩
  rw [Module.End.mem_eigenspace_iff]
  have hG1 : HasFDerivAt (kochMapG d β k m) (fderiv ℂ (kochMapG d β k m) z) ((1 : ℂ) • z) := by
    simpa only [one_smul] using (differentiable_kochMapG d β k m z).hasFDerivAt
  have hlhs : HasFDerivAt (fun t : ℂ ↦ kochMapG d β k m (t • z))
      ((fderiv ℂ (kochMapG d β k m) z).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight z)) 1 :=
    hG1.comp 1 ((hasFDerivAt_id (1 : ℂ)).smul_const z)
  rw [show (fun t : ℂ ↦ kochMapG d β k m (t • z)) =
      fun t : ℂ ↦ (t ^ d) • kochMapG d β k m z from
    funext fun t ↦ kochMapG_smul d β (hd := hd) hβd hβ1 k m t z] at hlhs
  have hrhs := (hasDerivAt_pow d (1 : ℂ)).hasFDerivAt.smul_const (kochMapG d β k m z)
  have hclm := ContinuousLinearMap.ext_iff.mp (hlhs.unique hrhs) 1
  simpa [hz.eq] using hclm

/-- Non-vacuity witness: the standing hypotheses of Theorem A' and Theorem A ($2 \le d$,
$\beta^d = 1$, $\beta \ne 1$, $2 \le k + m - 1$, fixed point $z$ of $G_{k,m}$, eigenvalue $\mu$ of
$D_z G_{k,m}$) are jointly inhabited. -/
theorem nonvacuity_kochFixedPtEigenvalue :
    ∃ (d : ℕ) (β : ℂ) (_ : 2 ≤ d) (_ : β ^ d = 1) (_ : β ≠ 1)
      (k : ℕ) (m : ℕ+) (_ : 2 ≤ k + (m : ℕ) - 1)
      (z : Fin (k + (m : ℕ) - 1) → ℂ) (μ : ℂ),
      HasFixedPtEigenvalue (kochMapG d β k m) z μ := by
  let z : Fin (1 + ((2 : ℕ+) : ℕ) - 1) → ℂ := fun _ ↦ 4
  have hfix : IsFixedPt (kochMapG 2 (-1) 1 2) z := by
    ext r
    have hshift : kochShiftTerm (-1) 1 2 z = -2 := by
      rw [kochShiftTerm_of_ne_zero (-1) (by omega), tupleAtZero_zero,
        tupleAtZero_of_bounds z (by decide) (by decide)]
      norm_num
    rw [kochMapG_of_ne_zero_apply 2 (-1) (by omega), hshift]
    fin_cases r <;> simp [z] <;> norm_num
  have hz0 : z ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by decide⟩; norm_num [z] at this
  exact ⟨2, -1, le_rfl, by norm_num, by norm_num, 1, 2, le_rfl, z, 2,
    hasFixedPtEigenvalue_degree_of_isFixedPt le_rfl (by norm_num) (by norm_num) hfix hz0⟩

/-- **Erratum 1 Disproof** (`koch_map.tex:315–327`): literal Theorem A' is false for
$d = 2, \beta = -1, (k, m) = (1, 2), z = (4, 4), \mu = 2$: $z_1 = 4$ has exact type $(0, 1)$
under $P_z(t) = (t - 2)^2$, and none of Cases (1), (2), or (3) holds. -/
theorem not_literalTheoremAPrimeClaim : ¬ LiteralTheoremAPrimeClaim := by
  intro hclaim
  let z : Fin (1 + ((2 : ℕ+) : ℕ) - 1) → ℂ := fun _ ↦ 4
  have hβd : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hβ1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hshift : kochShiftTerm (-1) 1 2 z = -2 := by
    rw [kochShiftTerm_of_ne_zero (-1) (by omega), tupleAtZero_zero,
      tupleAtZero_of_bounds z (by decide) (by decide)]
    norm_num [z]
  have hfix : IsFixedPt (kochMapG 2 (-1) 1 2) z := by
    ext r
    rw [kochMapG_of_ne_zero_apply 2 (-1) (by omega), hshift]
    fin_cases r <;> simp [z] <;> norm_num
  have hz0 : z ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by decide⟩; norm_num [z] at this
  have hμ : HasFixedPtEigenvalue (kochMapG 2 (-1) 1 2) z 2 :=
    hasFixedPtEigenvalue_degree_of_isFixedPt le_rfl hβd hβ1 hfix hz0
  have hz1 : tupleAtZero z 1 = 4 := by
    rw [tupleAtZero_of_bounds z (by decide) (by decide)]
  have hex : IsExactPreperiodic (associatedPolyG 2 (-1) 1 2 z).eval (tupleAtZero z 1) 0 1 := by
    rw [isExactPreperiodic_iff, hz1]
    refine ⟨isPreperiodicOf_iff.mpr ⟨le_rfl, ?_⟩, fun _ _ _ ↦ Nat.zero_le _,
      fun m' hm' ↦ (isPreperiodicOf_iff.mp hm').1⟩
    simp only [zero_add, iterate_one, iterate_zero_apply, eval_associatedPolyG,
      show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hshift]
    norm_num
  have hlam : Dynamics.periodicMultiplier (associatedPolyG 2 (-1) 1 2 z).eval 1
      (((associatedPolyG 2 (-1) 1 2 z).eval^[0]) (tupleAtZero z 1)) = 4 := by
    rw [iterate_zero_apply, hz1, Dynamics.periodicMultiplier_one,
      ((associatedPolyG 2 (-1) 1 2 z).hasDerivAt 4).deriv, associatedPolyG_def,
      ite_eq_right_iff.mpr (fun h ↦ by omega), Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C]
    simp [hshift]
    norm_num
  have honly := hclaim 2 (-1) le_rfl hβd hβ1 1 2 le_rfl z 2 hμ 0 1 hex
  dsimp only [OnlyOneOfThree] at honly
  rcases honly with ⟨h1, _, _⟩ | ⟨_, ⟨w, _, hw⟩, _⟩ | ⟨_, _, ⟨h3, _⟩⟩
  · norm_num at h1
  · rcases (hasFixedPtEigenvalue_iff.mp hw).2.exists_hasEigenvector with ⟨v, _, hv0⟩
    exact hv0 (funext fun r ↦ absurd r.2 (by simp))
  · rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, hlam] at h3
    norm_num at h3

/-- **Erratum 2 Disproof** (`koch_map.tex:318`): even after replacing $z_1$ with the critical
value of $P_z$, the "Only one" mutual exclusivity of Cases (2) and (3) is false for
$d = 6, \beta = \frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}, (k, m) = (1, 6), z = (1,\dots,1),
\mu = 6$, where $(k', m') = (1, 1)$, $\lambda = 6\beta^{-1}$, and Cases (2) and (3) both hold. -/
theorem not_repairedExclusiveTheoremAPrimeClaim : ¬ RepairedExclusiveTheoremAPrimeClaim := by
  intro hclaim
  let ζ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hζ_sq : ζ ^ 2 - ζ + 1 = 0 := by
    have hsq3 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    apply Complex.ext
    · simp only [ζ, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
        Complex.zero_re]
      rw [hsq3]
      norm_num
    · simp only [ζ, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
        Complex.zero_im]
      ring
  have hζ3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ_sq
  have hζ6 : ζ ^ 6 = 1 := by
    calc ζ ^ 6 = (ζ ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ3]
      _ = 1 := by norm_num
  have hneg_inv6 : (-ζ⁻¹) ^ 6 = 1 := by
    calc (-ζ⁻¹) ^ 6 = ((-1 : ℂ) * ζ⁻¹) ^ 6 := by ring
      _ = (-1 : ℂ) ^ 6 * (ζ ^ 6)⁻¹ := by rw [mul_pow, inv_pow]
      _ = 1 := by rw [hζ6]; norm_num
  have hζ1 : ζ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp [ζ] at this
  have hζ0 : ζ ≠ 0 := rootOfUnity_ne_zero (by omega) hζ6
  have hζ_sub : ζ - 1 = ζ ^ 2 := by linear_combination -hζ_sq
  have hζ_add : 1 + -ζ⁻¹ = ζ := by
    have h1 : 1 - ζ⁻¹ = ζ := by
      apply mul_right_cancel₀ hζ0
      calc (1 - ζ⁻¹) * ζ = ζ - 1 := by rw [sub_mul, inv_mul_cancel₀ hζ0, one_mul]
        _ = ζ ^ 2 := hζ_sub
        _ = ζ * ζ := by ring
    linear_combination h1
  let z : Fin (1 + ((6 : ℕ+) : ℕ) - 1) → ℂ := fun _ ↦ 1
  have hshift : kochShiftTerm ζ 1 6 z = -ζ⁻¹ := by
    rw [kochShiftTerm_of_ne_zero ζ (by omega), tupleAtZero_zero,
      tupleAtZero_of_bounds z (by decide) (by decide)]
    simp only [z, mul_one, sub_zero, hζ_sub]
    apply mul_right_cancel₀ (pow_ne_zero 2 hζ0)
    field_simp
  have hfix : IsFixedPt (kochMapG 6 ζ 1 6) z := by
    ext r
    rw [kochMapG_of_ne_zero_apply 6 ζ (by omega), hshift]
    by_cases hr0 : r.1 = 0
    · simp [hr0, z, hneg_inv6]
    · simp [hr0, z, hζ_add, hζ6]
  have hz0 : z ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by decide⟩; norm_num [z] at this
  have hμ : HasFixedPtEigenvalue (kochMapG 6 ζ 1 6) z 6 :=
    hasFixedPtEigenvalue_degree_of_isFixedPt (by decide) hζ6 hζ1 hfix hz0
  have hex : IsExactPreperiodic (associatedPolyG 6 ζ 1 6 z).eval
      (associatedPolyGCritValue 6 ζ 1 6 z) 1 1 := by
    rw [isExactPreperiodic_iff, associatedPolyGCritValue_of_ne_zero 6 ζ (by omega)]
    have hp0 : (associatedPolyG 6 ζ 1 6 z).eval 0 = 1 := by
      simp [eval_associatedPolyG, hshift, hneg_inv6]
    have hp1 : (associatedPolyG 6 ζ 1 6 z).eval 1 = 1 := by
      simp [eval_associatedPolyG, hshift, hζ_add, hζ6]
    refine ⟨isPreperiodicOf_iff.mpr ⟨le_rfl, ?_⟩, fun k' m' hk' ↦ ?_,
      fun m' hm' ↦ (isPreperiodicOf_iff.mp hm').1⟩
    · simp only [iterate_add_apply, iterate_one, hp0, hp1]
    · by_contra hlt
      have hk'0 : k' = 0 := by omega
      subst hk'0
      rcases isPreperiodicOf_iff.mp hk' with ⟨hm'_pos, hper⟩
      have hev1 : ∀ n : ℕ, 1 ≤ n →
          ((associatedPolyG 6 ζ 1 6 z).eval^[n]) 0 = 1 := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          rcases eq_or_ne n 0 with rfl | hn0
          · simpa [iterate_one] using hp0
          · rw [iterate_succ_apply', ih (by omega), hp1]
      rw [zero_add, iterate_zero_apply, hev1 m' hm'_pos] at hper
      exact one_ne_zero hper
  have hlam : Dynamics.periodicMultiplier (associatedPolyG 6 ζ 1 6 z).eval 1
      (((associatedPolyG 6 ζ 1 6 z).eval^[1]) (associatedPolyGCritValue 6 ζ 1 6 z)) =
      6 * ζ⁻¹ := by
    rw [associatedPolyGCritValue_of_ne_zero 6 ζ (by omega), iterate_one,
      show (associatedPolyG 6 ζ 1 6 z).eval 0 = 1 by
        simp [eval_associatedPolyG, hshift, hneg_inv6],
      Dynamics.periodicMultiplier_one,
      ((associatedPolyG 6 ζ 1 6 z).hasDerivAt 1).deriv, associatedPolyG_def,
      ite_eq_right_iff.mpr (fun h ↦ by omega), Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C]
    simp only [add_zero, mul_one, eval_mul, eval_pow, eval_add, eval_X, eval_C,
      hshift, hζ_add]
    have hζ5 : ζ ^ 5 = ζ⁻¹ := by
      apply mul_right_cancel₀ hζ0
      rw [inv_mul_cancel₀ hζ0, ← pow_succ, hζ6]
    rw [show (6 - 1 : ℕ) = 5 by decide, hζ5]
    ring
  have hcase2 : ∃ w : Fin (1 + ((1 : ℕ+) : ℕ) - 1) → ℂ,
      w ∉ postCriticalSet (kochMapG 6 ζ 1 1) ∧
        HasFixedPtEigenvalue (kochMapG 6 ζ 1 1) w 6 := by
    let w : Fin (1 + ((1 : ℕ+) : ℕ) - 1) → ℂ := fun _ ↦ 1
    have hw_shift : kochShiftTerm ζ 1 1 w = -ζ⁻¹ := by
      rw [kochShiftTerm_of_ne_zero ζ (by omega), tupleAtZero_zero,
        tupleAtZero_of_bounds w (by decide) (by decide)]
      simp only [w, mul_one, sub_zero, hζ_sub]
      apply mul_right_cancel₀ (pow_ne_zero 2 hζ0)
      field_simp
    have hw_fix : IsFixedPt (kochMapG 6 ζ 1 1) w := by
      ext r
      rw [kochMapG_of_ne_zero_apply 6 ζ (by omega), hw_shift]
      have hr0 : r.1 = 0 := by have := r.2; simp only [PNat.val_ofNat] at this; omega
      simp [hr0, w, hneg_inv6]
    have hw0 : w ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by decide⟩; norm_num [w] at this
    refine ⟨w, ?_, hasFixedPtEigenvalue_degree_of_isFixedPt (by decide) hζ6 hζ1 hw_fix hw0⟩
    let Φ := kochConjEquiv ζ hζ0 hζ1 1 1
    intro hw_pc
    have hΦ_pc : Φ w ∈ postCriticalSet (moduliMap 6 ζ (by decide) hζ6 hζ1 1 1) := by
      rw [← image_kochConjEquiv_postCriticalSet 6 ζ (by decide) hζ6 hζ1 1 1]
      exact ⟨w, hw_pc, rfl⟩
    rw [postCriticalSet_moduliMap_eq_deltaSet, mem_deltaSet_iff] at hΦ_pc
    rcases hΦ_pc with ⟨i, j, hij, hj_le, hyij⟩
    have hm1 : ((1 : ℕ+) : ℕ) = 1 := rfl
    rw [hm1] at hj_le
    have := i.pos; have := j.pos
    have hi1 : i = 1 := PNat.eq (by change (i : ℕ) = 1; omega)
    have hj2 : j = 2 := PNat.eq (by change (j : ℕ) = 2; omega)
    subst hi1 hj2
    have hH := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp (Φ w).2).2)
    have hH1 : seqAtZero (Φ w : ℕ+ → ℂ) (1 + ((1 : ℕ+) : ℕ)) = (Φ w : ℕ+ → ℂ) 2 := by
      rw [seqAtZero_of_pos _ (by norm_num)]
      exact congrArg (Φ w : ℕ+ → ℂ) (PNat.eq rfl)
    have hH2 : seqAtZero (Φ w : ℕ+ → ℂ) 1 = (Φ w : ℕ+ → ℂ) 1 := seqAtZero_pnat _ 1
    rw [hH1, hH2, ← hyij] at hH
    have hmul0 : (ζ - 1) * (Φ w : ℕ+ → ℂ) 1 = 0 := by linear_combination hH
    have hΦ1 : (Φ w : ℕ+ → ℂ) 1 = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ1)
    have hval1 : (Φ w : ℕ+ → ℂ) 1 = -ζ⁻¹ := by
      have hcoord := tupleAtZero_moduliCoordEquiv ζ hζ0 1 1 (Φ w) (idx := 1) le_rfl
      have hcoord_eq : moduliCoordEquiv ζ hζ0 1 1 (Φ w) = moduliCoordCLE ζ hζ0 1 1 (Φ w) :=
        funext fun r ↦ by rw [moduliCoordEquiv_apply, moduliCoordCLE_apply]
      rw [hcoord_eq, moduliCoordCLE_kochConjEquiv, tupleAtZero_of_bounds _ le_rfl (by decide),
        tauEquiv_apply] at hcoord
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self, tupleAtZero_zero,
        zero_add, hw_shift] at hcoord
      rw [← seqAtZero_pnat (Φ w : ℕ+ → ℂ) 1]
      exact hcoord.symm
    exact inv_ne_zero hζ0 (neg_eq_zero.mp (hval1.symm.trans hΦ1))
  have hcase3 : (6 : ℂ) ^ 6 = (6 * ζ⁻¹) ^ (6 / 1) ∧ (6 : ℂ) ^ 1 ≠ 6 * ζ⁻¹ := by
    refine ⟨?_, ?_⟩
    · simp only [Nat.div_one, mul_pow, inv_pow, hζ6, inv_one, mul_one]
    · simp only [pow_one]
      intro heq
      have h1 : ζ⁻¹ = 1 :=
        mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by linear_combination -heq)
      exact hζ1 (inv_eq_one.mp h1)
  have honly := hclaim 6 ζ (by decide) hζ6 hζ1 1 6 (by decide) z 6 hμ 1 1 hex
  dsimp only [OnlyOneOfThree] at honly
  rcases honly with ⟨h1, _, _⟩ | ⟨_, _, nh3⟩ | ⟨_, nh2, _⟩
  · norm_num at h1
  · simp only [PNat.val_ofNat] at nh3
    rw [hlam] at nh3
    exact nh3 hcase3
  · exact nh2 hcase2

end TheoremAPrimeErrata

/-! ### Repaired Theorem A' and Theorem A (`\label{thm:theoremA}`) -/

section RepairedTheoremA

private lemma mem_moduliSubspace_of_isFixedPt_of_isSeqExactType {d : ℕ} {β : ℂ} (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+} {ζ : ↥(moduliSubspace β k m)}
    (hζ_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k m) ζ)
    (hex : IsSeqExactType (ζ : ℕ+ → ℂ) k' m')
    (hP : IsUnicriticalOfExactType d ((ζ : ℕ+ → ℂ) 1) k' m')
    (hle : KochPairLE (k', m') (k, m)) :
    (ζ : ℕ+ → ℂ) ∈ moduliSubspace β k' m' := by
  by_cases hk0 : k' = 0
  · subst hk0
    rw [fixedPt_moduliMap_eq_criticalOrbitSeq hζ_fix]
    exact (criticalOrbitSeq_mem_moduliSubspace_zero_and_isFixedPt hP.isUnicriticalOfType
      hβd hβ1).1
  · have hle' := kochPairLE_iff.mp hle
    have hkeq : k' = k := by rcases hle'.2 with h | ⟨h0, _⟩ <;> [exact h; exact absurd h0 hk0]
    subst hkeq
    refine mem_moduliSubspace_iff.mpr ⟨hex.mem_preperSubspace, ?_⟩
    rcases hle'.1 with ⟨t, ht⟩
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      exact m.ne_zero ht
    have hmul_eq : seqAtZero (ζ : ℕ+ → ℂ) (k' + (m : ℕ)) =
        seqAtZero (ζ : ℕ+ → ℂ) (k' + (m' : ℕ)) := by
      have hdecomp : k' + (m : ℕ) = (k' + (m' : ℕ)) + (t - 1) * (m' : ℕ) := by
        rw [ht, mul_comm]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
        simp; ring
      rw [hdecomp]
      have := m'.pos
      exact seqAtZero_add_mul_of_mem_preperSubspace hex.mem_preperSubspace (by omega) (t - 1)
    have hH := mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp ζ.2).2
    rw [hmul_eq] at hH
    exact mem_hyperSubspace_iff.mpr hH

/-- **Repaired Theorem A'** (`\label{thm:theoremA'}`): if $\mu \in \mathbb{C}$ is an eigenvalue
of $G_{k,m}$ at a fixed point $z \in \mathbb{C}^{k+m-1}$, then for the unique exact preperiod
$k'$ and exact period $m'$ of the critical value of $P_z$ ($z_1$ if $k = 0$, $0$ if $k \ge 1$)
with cycle multiplier $\lambda$, we have $(k', m') \preceq (k, m)$ and at least one of:
1. $\mu = 0$,
2. $\mu$ is an eigenvalue of $G_{k',m'}$ at a fixed point outside $PC(G_{k',m'})$, or
3. $\mu^m = \lambda^{m/m'}$ and $\mu^{m'} \ne \lambda$. -/
theorem theoremA_prime (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : Fin (k + (m : ℕ) - 1) → ℂ} {μ : ℂ}
    (hμ : HasFixedPtEigenvalue (kochMapG d β k m) z μ) :
    ∃! p : ℕ × ℕ+,
      IsExactPreperiodic (associatedPolyG d β k m z).eval (associatedPolyGCritValue d β k m z)
          p.1 (p.2 : ℕ) ∧
        let lam := Dynamics.periodicMultiplier (associatedPolyG d β k m z).eval (p.2 : ℕ)
          (((associatedPolyG d β k m z).eval^[p.1]) (associatedPolyGCritValue d β k m z))
        KochPairLE p (k, m) ∧
          (μ = 0 ∨
            (∃ w : Fin (p.1 + (p.2 : ℕ) - 1) → ℂ,
              w ∉ postCriticalSet (kochMapG d β p.1 p.2) ∧
                HasFixedPtEigenvalue (kochMapG d β p.1 p.2) w μ) ∨
            (μ ^ (m : ℕ) = lam ^ ((m : ℕ) / (p.2 : ℕ)) ∧ μ ^ (p.2 : ℕ) ≠ lam)) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  have hμ_fix : IsFixedPt (kochMapG d β k m) z := (hasFixedPtEigenvalue_iff.mp hμ).1
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  let ζ := Φ z
  have hζ_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k m) ζ :=
    (isFixedPt_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m z).mpr hμ_fix
  have hζ_eig : HasFixedPtEigenvalue (moduliMap d β hd hβd hβ1 k m) ζ μ :=
    (hasFixedPtEigenvalue_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m z μ).mpr hμ
  obtain ⟨⟨k', m'⟩, ⟨hex_seq, hP, hle_pair⟩, huniq⟩ :=
    existsUnique_fixedPt_moduliMap_exactType hζ_fix
  have hle_sub : moduliSubspace β k' m' ≤ moduliSubspace β k m :=
    (kochPairLE_iff_moduliSubspace_le hd hβd hβ1 k' m' k m).mp hle_pair
  have hz'_mem : (ζ : ℕ+ → ℂ) ∈ moduliSubspace β k' m' :=
    mem_moduliSubspace_of_isFixedPt_of_isSeqExactType hd hβd hβ1 hζ_fix hex_seq hP hle_pair
  let z' : ↥(moduliSubspace β k' m') := ⟨(ζ : ℕ+ → ℂ), hz'_mem⟩
  have hz'_inc : Submodule.inclusion hle_sub z' = ζ := rfl
  have hz'_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k' m') z' := by
    apply Submodule.inclusion_injective hle_sub
    rw [← moduliMap_inclusion_eq d β hd hβd hβ1 hle_sub z', hz'_inc, hζ_fix.eq]
  have hnpc' : z' ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k' m') :=
    (fixedPt_notMem_postCriticalSet_moduliMap_iff_isSeqExactType hz'_fix).mpr hex_seq
  have hex_crit :
      IsExactPreperiodic (associatedPolyG d β k m z).eval (associatedPolyGCritValue d β k m z)
        k' (m' : ℕ) :=
    (isExactPreperiodic_critValue_associatedPolyG_iff hd hβd hβ1 hμ_fix).mpr hex_seq
  refine ⟨(k', m'), ⟨hex_crit, hle_pair, ?_⟩, ?_⟩
  · have hμ_lin : Module.End.HasEigenvalue
        (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle_sub z')) μ := by
      rw [hz'_inc, moduliDerivLinear_def]
      exact (hasFixedPtEigenvalue_iff.mp hζ_eig).2
    rw [hasEigenvalue_moduliDerivLinear_iff_or_annihilator] at hμ_lin
    rcases hμ_lin with h_sub | h_ann
    · right; left
      let Φ' := kochConjEquiv β hβ0 hβ1 k' m'
      refine ⟨Φ'.symm z', ?_, ?_⟩
      · rw [← image_kochConjEquiv_postCriticalSet d β hd hβd hβ1 k' m'] at hnpc'
        intro hmem; apply hnpc'
        exact ⟨Φ'.symm z', hmem, Φ'.apply_symm_apply z'⟩
      · rw [← hasFixedPtEigenvalue_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k' m',
          Φ'.apply_symm_apply z']
        rw [moduliDerivLinear_def] at h_sub
        exact hasFixedPtEigenvalue_iff.mpr ⟨hz'_fix, h_sub⟩
    · by_cases heq : (k', m') = (k, m)
      · have hdim0 : Module.finrank ℂ (moduliAnnihilator β hle_sub) = 0 := by
          cases heq
          rw [finrank_moduliAnnihilator hβ0 hle_sub, Nat.sub_self]
        have hbot : Subsingleton ↥(moduliAnnihilator β hle_sub) :=
          Module.finrank_zero_iff.mp hdim0
        rcases h_ann.exists_hasEigenvector with ⟨φ, _, hφ0⟩
        exact absurd (Subsingleton.elim φ 0) hφ0
      · have hlt : KochPairLT (k', m') (k, m) := kochPairLT_iff.mpr ⟨hle_pair, heq⟩
        have hspec := (hasEigenvalue_annihilatorDualDerivLinear_iff d β hd hβd hβ1 hle_sub z'
          (hz'_inc.symm ▸ hζ_fix) hex_seq hlt μ).mp h_ann
        by_cases hk0 : k' = 0
        · left; simpa [hk0] using hspec
        · right; right
          simp only [hk0, ↓reduceIte] at hspec
          have hlam_eq := periodicMultiplier_associatedPolyG_eq hd hβd hβ1 hμ_fix k' (m' : ℕ)
          have hz'1 : (z' : ℕ+ → ℂ) 1 =
              (kochConjEquiv β hβ0 hβ1 k m z : ℕ+ → ℂ) 1 := rfl
          rw [hz'1, ← hlam_eq] at hspec
          exact hspec
  · rintro ⟨a, b⟩ ⟨hex_ab, _⟩
    have hex_seq_ab :=
      (isExactPreperiodic_critValue_associatedPolyG_iff hd hβd hβ1 hμ_fix
        (k' := a) (m' := b)).mp hex_ab
    obtain ⟨rfl, rfl⟩ := hex_seq_ab.unique hex_seq
    rfl

/-- **Theorem A** (`\label{thm:theoremA}`): every eigenvalue $\mu \in \mathbb{C}$ of the
derivative $D_z G_{k,m}$ at any fixed point $z \in \mathbb{C}^{k+m-1}$ of Sarah Koch's map
$G_{k,m}$ satisfies $\mu = 0$ or $1 < \|\mu\|$. -/
theorem theoremA (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : Fin (k + (m : ℕ) - 1) → ℂ} {μ : ℂ}
    (hμ : HasFixedPtEigenvalue (kochMapG d β k m) z μ) :
    μ = 0 ∨ 1 < ‖μ‖ := by
  obtain ⟨⟨k', m'⟩, ⟨hex_crit, hle_pair, hcases⟩, _⟩ :=
    theoremA_prime d β hd hβd hβ1 k m hμ
  rcases hcases with rfl | ⟨w, hw_npc, hw_eig⟩ | ⟨hmul, hneq⟩
  · exact Or.inl rfl
  · exact Or.inr
      (one_lt_norm_of_hasFixedPtEigenvalue_kochMapG_of_notMem_postCriticalSet
        d β hd hβd hβ1 k' m' hw_npc hw_eig)
  · right
    have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
    have hμ_fix : IsFixedPt (kochMapG d β k m) z := (hasFixedPtEigenvalue_iff.mp hμ).1
    let Φ := kochConjEquiv β hβ0 hβ1 k m
    let ζ := Φ z
    have hζ_fix : IsFixedPt (moduliMap d β hd hβd hβ1 k m) ζ :=
      (isFixedPt_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m z).mpr hμ_fix
    have hex_seq : IsSeqExactType (ζ : ℕ+ → ℂ) k' m' :=
      (isExactPreperiodic_critValue_associatedPolyG_iff hd hβd hβ1 hμ_fix).mp hex_crit
    let Q := unicriticalPoly d ((ζ : ℕ+ → ℂ) 1)
    have hQ_pcf : Q.IsPostcriticallyFinite :=
      (fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE
        hζ_fix hex_seq).1.isPostcriticallyFinite
    have hQ_deg : 2 ≤ Q.natDegree := by simpa [Q] using hd
    have hper_Q : IsPeriodicPt Q.eval (m' : ℕ) ((Q.eval^[k']) ((ζ : ℕ+ → ℂ) 1)) :=
      ((isExactPreperiodic_iff.mp
        ((isSeqExactType_iff_isExactPreperiodic_eval_one hd hβd hβ1 hζ_fix).mpr
          hex_seq)).1).isPeriodicPt_iterate
    have hlam_eq := periodicMultiplier_associatedPolyG_eq hd hβd hβ1 hμ_fix k' (m' : ℕ)
    have hdiv_pos : 1 ≤ (m : ℕ) / (m' : ℕ) :=
      Nat.div_pos (Nat.le_of_dvd m.pos (kochPairLE_iff.mp hle_pair).1) m'.pos
    have hQ_ne0 :
        Dynamics.periodicMultiplier Q.eval (m' : ℕ) ((Q.eval^[k']) ((ζ : ℕ+ → ℂ) 1)) ≠ 0 := by
      rw [← hlam_eq]
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hdiv_pos)] at hmul
      have hμ0 : μ = 0 := eq_zero_of_pow_eq_zero hmul
      rw [hμ0, zero_pow m'.ne_zero, h0] at hneq
      exact hneq rfl
    have hlam_gt1 :
        1 < ‖Dynamics.periodicMultiplier Q.eval (m' : ℕ) ((Q.eval^[k']) ((ζ : ℕ+ → ℂ) 1))‖ :=
      hQ_pcf.one_lt_norm_periodicMultiplier_of_ne_zero hQ_deg m'.pos hper_Q hQ_ne0
    rw [← hlam_eq] at hlam_gt1
    have hnorm_pow :
        ‖μ‖ ^ (m : ℕ) =
          ‖Dynamics.periodicMultiplier (associatedPolyG d β k m z).eval (m' : ℕ)
            (((associatedPolyG d β k m z).eval^[k'])
              (associatedPolyGCritValue d β k m z))‖ ^ ((m : ℕ) / (m' : ℕ)) := by
      simpa only [norm_pow] using congrArg norm hmul
    have hpow_gt1 : 1 < ‖μ‖ ^ (m : ℕ) := by
      rw [hnorm_pow]
      exact one_lt_pow₀ hlam_gt1 (Nat.ne_of_gt hdiv_pos)
    by_contra hle1
    push Not at hle1
    exact absurd hpow_gt1 (not_lt_of_ge (pow_le_one₀ (norm_nonneg μ) hle1))

end RepairedTheoremA

end Papers.arxiv_2110_09340

end
