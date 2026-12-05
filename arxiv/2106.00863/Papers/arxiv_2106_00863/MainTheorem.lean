module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "Bose-Einstein Condensation for
   Lattice Bosons", arXiv:2106.00863 (v1), https://arxiv.org/abs/2106.00863. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00863.Model
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dispersion Identity, Interaction Factorization, and Uniqueness of the Complete BEC Ground State

Formalizes the momentum-space dispersion representation of the kinetic Hamiltonian, positive
factorization of the nearest-neighbor interaction summand, zero-mode cancellation and annihilation
of $\Phi_{\mathrm{BEC}}^{(N)}$, bosonic zero-mode uniqueness, and uniqueness of the complete BEC
ground state of $H_g^{(N)}$ for $g \ge 0$ from Tohru Koma, *Bose-Einstein Condensation for Lattice
Bosons* (`arXiv:2106.00863v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_00863.kineticDispersionFactor`,
  `Papers.arxiv_2106_00863.kineticHamiltonianSector_eq_sum_dispersion`,
  `Papers.arxiv_2106_00863.kineticHamiltonianFock_eq_sum_dispersion`,
  `Papers.arxiv_2106_00863.kineticHamiltonianSector_ne_unscaled_dispersion_sum`:
  momentum-space diagonalization of $H_0^{(N)}$ and genuine-carrier counterexample for $L \ge 3$ to
  the unscaled prefactor.
* `Papers.arxiv_2106_00863.interactionSummandFock_eq_factored`,
  `Papers.arxiv_2106_00863.sectorToCore_hamiltonianSector`,
  `Papers.arxiv_2106_00863.interactionHamiltonianFock_nonneg`,
  `Papers.arxiv_2106_00863.interactionHamiltonianSector_nonneg`,
  `Papers.arxiv_2106_00863.hamiltonianSector_nonneg`:
  normal-ordered factorization `(a_x† - a_y†) a_x† a_x (a_x - a_y)`, sector intertwining, and
  Loewner positivity.
* `Papers.arxiv_2106_00863.aSite_sub_aSite_eq_sum_ne_zero`,
  `Papers.arxiv_2106_00863.aSite_sub_aSite_phiBECFock`,
  `Papers.arxiv_2106_00863.interactionSummandFock_phiBECFock`,
  `Papers.arxiv_2106_00863.inner_phiBECFock_hamiltonian`:
  zero-momentum cancellation in $a_x - a_y$ and exact annihilation of $\Phi_{\mathrm{BEC}}^{(N)}$.
* `Papers.arxiv_2106_00863.eq_smul_phiBECSector_of_forall_ne_zero_modeNumber_eq_zero`,
  `Papers.arxiv_2106_00863.isSimpleGroundState_kinetic_add_of_nonneg`,
  `Papers.arxiv_2106_00863.mainTheorem_groundEnergy`,
  `Papers.arxiv_2106_00863.mainTheorem_isSimpleGroundState`,
  `Papers.arxiv_2106_00863.mainTheorem_fock_constrained`,
  `Papers.arxiv_2106_00863.hamiltonianSector_nonvacuous`:
  bosonic zero-mode uniqueness, reusable BEC ground-state criterion, uniqueness of the ground state
  $\Phi_{\mathrm{BEC}}^{(N)}$ of $H_g^{(N)}$, and joint intended-domain non-vacuity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.00863v1`),
`` (`main.tex:113–190`), including `(2.3)`–`(2.4)` (`main.tex:114–120`),
Theorem `` (`main.tex:131–135`), ``,
``, and the proof and remark (`main.tex:138–190`).

## Formalization Notes

For periodic linear size $L \ge 3$ ($1 \ne -1$ in $\mathbb{Z}/L\mathbb{Z}$), the ordered
nearest-neighbor kinetic sum $\frac{1}{2}\sum_{|x-y|=1}(a_x^\dagger - a_y^\dagger)(a_x - a_y)$ of
`(2.1)` equals $2 \sum_k \mathcal{E}_k \hat{a}_k^\dagger \hat{a}_k$
(`kineticDispersionFactor L = 2`, `kineticHamiltonianSector_ne_unscaled_dispersion_sum`); see
`README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_00863

open Complex SymmetricFock
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Kinetic Hamiltonian Dispersion Representation and $L \ge 3$ Prefactor -/
/-- Orientation multiplicity factor (`2` for `3 ≤ L`, `1` otherwise) in the dispersion sum. -/
def kineticDispersionFactor (L : ℕ) : ℝ := if 3 ≤ L then 2 else 1
theorem kineticDispersionFactor_def (L : ℕ) :
    kineticDispersionFactor L = if 3 ≤ L then 2 else 1 := by rfl
theorem one_le_kineticDispersionFactor (L : ℕ) : 1 ≤ kineticDispersionFactor L := by
  rw [kineticDispersionFactor_def]; split_ifs <;> norm_num
theorem kineticDispersionFactor_pos (L : ℕ) : 0 < kineticDispersionFactor L :=
  lt_of_lt_of_le zero_lt_one (one_le_kineticDispersionFactor L)
private lemma one_ne_zero_zmod {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := fun h0 ↦ by
  have hv := congr_arg ZMod.val h0; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
private lemma fockCore_eq_sum_sectorToCore {d L : ℕ} [NeZero L] (Ψ : FockCore d L) :
    Ψ = ∑ n ∈ Ψ.2.toFinset, sectorToCore d L n ((Ψ : SymFock (SingleBosonSpace d L)) n) := by
  classical
  apply Subtype.ext; refine lp.ext (funext fun k ↦ ?_)
  rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases hk : k ∈ Ψ.2.toFinset
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ sectorToCore_apply_of_ne d L hmk.symm (Ψ.1 m))
      (fun hnot ↦ absurd hk hnot), sectorToCore_apply_same]
  · have hk0 : Ψ.1 k = 0 := by by_contra hne; exact hk (Ψ.2.mem_toFinset.mpr hne)
    rw [hk0]; symm; exact Finset.sum_eq_zero fun m hm ↦
      sectorToCore_apply_of_ne d L (fun h : k = m ↦ hk (h ▸ hm)) (Ψ.1 m)
private lemma dirDerivSymPow_eq_smul_createSector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℕ) (g v : H) : SymmetricFock.dirDerivSymPow (m + 1) g v =
      ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) •
        SymmetricFock.createSector m v (SymmetricFock.symPow m g) := by
  have hs : Real.sqrt (m + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [SymmetricFock.createSector_symPow, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs,
    Complex.ofReal_one, one_smul]
private lemma dGammaSector_smul_clm (d L : ℕ) [NeZero L] (m : ℕ) (c : ℂ)
    (A : SingleBosonSpace d L →L[ℂ] SingleBosonSpace d L) :
    SymmetricFock.dGammaSector (m + 1) (c • A) = c • SymmetricFock.dGammaSector (m + 1) A :=
  SymmetricFock.ext_symSector_clm fun g ↦ by
    simp only [smul_apply, SymmetricFock.dGammaSector_symPow, dirDerivSymPow_eq_smul_createSector,
      SymmetricFock.createSector_smul_vec, smul_comm _ c]
private lemma dGammaSector_sum_clm {ι : Type*} (d L : ℕ) [NeZero L] (m : ℕ) (s : Finset ι)
    (A : ι → (SingleBosonSpace d L →L[ℂ] SingleBosonSpace d L)) :
    SymmetricFock.dGammaSector (m + 1) (∑ i ∈ s, A i) =
      ∑ i ∈ s, SymmetricFock.dGammaSector (m + 1) (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact SymmetricFock.ext_symSector_clm fun g ↦ by
      simp [SymmetricFock.dGammaSector_symPow, dirDerivSymPow_eq_smul_createSector]
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ← ih]
    exact SymmetricFock.ext_symSector_clm fun g ↦ by simp only [add_apply,
      SymmetricFock.dGammaSector_symPow, dirDerivSymPow_eq_smul_createSector,
      SymmetricFock.createSector_add_vec, smul_add]
private lemma axisDiffOp_momBasisVec (d L : ℕ) [NeZero L] (i : Fin d) (q : LatticeSite d L) :
    (∑ x : LatticeSite d L, ketBraCLM (siteBasisVec d L x - siteBasisVec d L (x + Pi.single i 1))
        (siteBasisVec d L x - siteBasisVec d L (x + Pi.single i 1))) (momBasisVec d L q) =
      ((2 * (1 - Real.cos (momentumAngle L q i)) : ℝ) : ℂ) • momBasisVec d L q := by
  let b := ZMod.piFourierBasis (Fin d) L
  refine b.repr.injective (PiLp.ext fun k ↦ ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply,
    show b k = momBasisVec d L k from (momBasisVec_def d L k).symm,
    sum_apply, inner_sum, inner_smul_right, inner_momBasisVec]
  have hd : ∀ p x : LatticeSite d L,
      ⟪siteBasisVec d L x - siteBasisVec d L (x + Pi.single i 1), momBasisVec d L p⟫_ℂ =
        (1 - ZMod.piAddChar L p (Pi.single i 1)) * momBasisVec d L p x := fun p x ↦ by
    have hs : ∀ y, ⟪siteBasisVec d L y, momBasisVec d L p⟫_ℂ = momBasisVec d L p y := fun y ↦ by
      rw [siteBasisVec_def, EuclideanSpace.basisFun_inner]
    rw [inner_sub_left, hs x, hs (x + Pi.single i 1), momBasisVec_apply, momBasisVec_apply,
      ZMod.piAddChar_symm L (x + Pi.single i 1) p, AddChar.map_add_eq_mul,
      ZMod.piAddChar_symm L p x]; ring
  have hterm : ∀ x : LatticeSite d L,
      ⟪momBasisVec d L k, ketBraCLM (siteBasisVec d L x - siteBasisVec d L (x + Pi.single i 1))
        (siteBasisVec d L x - siteBasisVec d L (x + Pi.single i 1)) (momBasisVec d L q)⟫_ℂ =
        ((1 - ZMod.piAddChar L q (Pi.single i 1)) *
          conj (1 - ZMod.piAddChar L k (Pi.single i 1))) *
          (conj (momBasisVec d L k x) * momBasisVec d L q x) := fun x ↦ by
    rw [ketBraCLM_apply, inner_smul_right, ← inner_conj_symm (momBasisVec d L k) _,
      hd q x, hd k x, map_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have horth : ∑ x : LatticeSite d L, conj (momBasisVec d L k x) * momBasisVec d L q x =
      ⟪momBasisVec d L k, momBasisVec d L q⟫_ℂ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  rw [horth, inner_momBasisVec]; by_cases hkq : k = q
  · subst hkq; simp only [↓reduceIte, mul_one]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← exp_momentumAngle_eq_piAddChar, norm_one_sub_exp_I_sq]
  · simp [hkq]
private lemma singleBoson_kinetic_eq_sum_dispersion (d L : ℕ) [NeZero L] :
    ((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L,
        ketBraCLM (siteBasisVec d L p.1 - siteBasisVec d L p.2)
          (siteBasisVec d L p.1 - siteBasisVec d L p.2) =
      (kineticDispersionFactor L : ℂ) • ∑ k : LatticeSite d L,
        (dispersion d L k : ℂ) • ketBraCLM (momBasisVec d L k) (momBasisVec d L k) := by
  classical
  let b := ZMod.piFourierBasis (Fin d) L
  let F : LatticeSite d L → LatticeSite d L → (SingleBosonSpace d L →L[ℂ] SingleBosonSpace d L) :=
    fun x y ↦ ketBraCLM (siteBasisVec d L x - siteBasisVec d L y)
      (siteBasisVec d L x - siteBasisVec d L y)
  have hF_symm : ∀ x y : LatticeSite d L, F y x = F x y := fun x y ↦ by
    ext g : 1; dsimp [F]; rw [ketBraCLM_apply, ketBraCLM_apply,
      ← neg_sub (siteBasisVec d L x) (siteBasisVec d L y), inner_neg_left, neg_smul, smul_neg,
      neg_neg]
  suffices hbasis : ∀ q : LatticeSite d L,
      (((1 / 2 : ℝ) : ℂ) • ∑ p ∈ nearestNeighborPairs d L, F p.1 p.2) (momBasisVec d L q) =
        ((kineticDispersionFactor L * dispersion d L q : ℝ) : ℂ) • momBasisVec d L q by
    ext v : 1; rw [← b.sum_repr v, map_sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, show b q = momBasisVec d L q from (momBasisVec_def d L q).symm,
      hbasis q, smul_apply, sum_apply, Finset.sum_eq_single q]
    · rw [smul_apply, ketBraCLM_apply, inner_momBasisVec,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]; push_cast; simp only [smul_smul]
    · intro k _ hkq; rw [smul_apply, ketBraCLM_apply, inner_momBasisVec,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkq), zero_smul, smul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  intro q; by_cases h2L : 2 ≤ L
  · let φ (s : ZMod L) : LatticeSite d L × Fin d → LatticeSite d L × LatticeSite d L :=
      fun r ↦ (r.1, r.1 + Pi.single r.2 s)
    let SPos := Finset.univ.image (φ 1); let SNeg := Finset.univ.image (φ (-1))
    have hneg_single : ∀ i : Fin d, (Pi.single i (-1 : ZMod L) : LatticeSite d L) =
        -Pi.single i 1 := fun i ↦ funext fun j ↦ by by_cases h : j = i <;> simp [h]
    have hunion : nearestNeighborPairs d L = SPos ∪ SNeg := by
      ext p; simp only [mem_nearestNeighborPairs_iff, torusDist_eq_one_iff, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, SPos, SNeg, φ, hneg_single, ← sub_eq_add_neg]
      exact ⟨fun ⟨_, i, h⟩ ↦ h.elim (fun hy ↦ Or.inl ⟨(p.1, i), Prod.ext rfl hy.symm⟩)
        (fun hy ↦ Or.inr ⟨(p.1, i), Prod.ext rfl hy.symm⟩),
        fun h ↦ h.elim (fun ⟨⟨x, i⟩, hp⟩ ↦ hp ▸ ⟨h2L, i, Or.inl rfl⟩)
          (fun ⟨⟨x, i⟩, hp⟩ ↦ hp ▸ ⟨h2L, i, Or.inr rfl⟩)⟩
    have hinj : ∀ s : ZMod L, s ≠ 0 →
        Set.InjOn (φ s) ↑(Finset.univ : Finset (LatticeSite d L × Fin d)) := by
      rintro s hs ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq; rcases Prod.mk.inj heq with ⟨rfl, hy⟩
      dsimp [φ] at hy; refine Prod.ext rfl (by_contra fun hij ↦ hs ?_)
      have h0 := congr_fun (add_left_cancel hy) i₁
      rwa [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h0
    have hsumPos : ∑ p ∈ SPos, F p.1 p.2 = ∑ i : Fin d, ∑ x : LatticeSite d L,
        F x (x + Pi.single i 1) := by
      rw [Finset.sum_image (hinj 1 (one_ne_zero_zmod h2L))]; exact Fintype.sum_prod_type_right _
    have hsumNeg : ∑ p ∈ SNeg, F p.1 p.2 = ∑ i : Fin d, ∑ x : LatticeSite d L,
        F x (x + Pi.single i 1) := by
      rw [Finset.sum_image (hinj (-1) (neg_ne_zero.mpr (one_ne_zero_zmod h2L)))]
      dsimp only [φ]; simp_rw [hneg_single, ← sub_eq_add_neg]; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ (Equiv.sum_comp
        (Equiv.addRight (Pi.single i (1 : ZMod L))) (fun x ↦ F x (x - Pi.single i 1))).symm.trans
        (Finset.sum_congr rfl fun x _ ↦ ?_)
      change F (x + Pi.single i 1) ((x + Pi.single i 1) - Pi.single i 1) = F x _
      rw [add_sub_cancel_right, hF_symm]
    have haxis_eval : (∑ i : Fin d, ∑ x : LatticeSite d L, F x (x + Pi.single i 1))
        (momBasisVec d L q) = ((2 * dispersion d L q : ℝ) : ℂ) • momBasisVec d L q := by
      dsimp [F]; rw [sum_apply]; simp_rw [axisDiffOp_momBasisVec d L _ q, ← Finset.sum_smul]
      rw [dispersion_def, Finset.mul_sum]
      exact congr_arg (· • momBasisVec d L q) (Complex.ofReal_sum _ _).symm
    by_cases h3L : 3 ≤ L
    · have h1_ne_neg1 : (1 : ZMod L) ≠ -1 := fun h1 ↦ by
        have h2 : ((2 : ℕ) : ZMod L) = 0 := by
          rw [show ((2 : ℕ) : ZMod L) = 1 + 1 by norm_num]; nth_rw 1 [h1]; exact neg_add_cancel 1
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 L).mp h2); omega
      have hdisj : Disjoint SPos SNeg := Finset.disjoint_left.mpr fun p hpPos hpNeg ↦ by
        obtain ⟨⟨x, i₁⟩, _, rfl⟩ := Finset.mem_image.mp hpPos
        obtain ⟨⟨x₂, i₂⟩, _, heq⟩ := Finset.mem_image.mp hpNeg
        rcases Prod.mk.inj heq with ⟨rfl, hy⟩; dsimp [φ] at hy
        have hd_eq : (Pi.single i₂ (-1) : LatticeSite d L) = Pi.single i₁ 1 := add_left_cancel hy
        by_cases hij : i₂ = i₁
        · subst hij; have h0 := congr_fun hd_eq i₂
          simp only [Pi.single_eq_same] at h0; exact h1_ne_neg1 h0.symm
        · have h0 := congr_fun hd_eq i₁
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at h0
          exact one_ne_zero_zmod h2L h0.symm
      rw [hunion, Finset.sum_union hdisj, hsumPos, hsumNeg, ← two_smul ℂ, smul_apply, smul_apply,
        haxis_eval, kineticDispersionFactor_def, ite_eq_left_iff.mpr (fun h ↦ absurd h3L h),
        smul_smul, smul_smul]; congr 1; push_cast; ring
    · have hL2 : L = 2 := by omega
      subst hL2; have hS_eq : SNeg = SPos := by
        dsimp [SNeg, SPos]; rw [show (-1 : ZMod 2) = 1 by decide]
      rw [hunion, hS_eq, Finset.union_idempotent, hsumPos, smul_apply, haxis_eval,
        kineticDispersionFactor_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
        one_mul, smul_smul]; congr 1; push_cast; ring
  · have hL1 : L = 1 := by have hp := Nat.pos_of_ne_zero (NeZero.ne L); omega
    subst hL1; have hemp : nearestNeighborPairs d 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun p hp ↦ h2L (torusDist_eq_one_iff.mp (mem_nearestNeighborPairs_iff.mp hp)).1
    have hdisp0 : dispersion d 1 q = 0 := by
      rw [dispersion_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [momentumAngle_def, Nat.lt_one_iff.mp (q i).val_lt]
    simp [hemp, hdisp0]
/-- Momentum-space dispersion representation of the $N$-boson kinetic Hamiltonian $H_0^{(N)}$. -/
theorem kineticHamiltonianSector_eq_sum_dispersion (d L : ℕ) [NeZero L] (N : ℕ) :
    kineticHamiltonianSector d L N = (kineticDispersionFactor L : ℂ) •
      ∑ k : LatticeSite d L, (dispersion d L k : ℂ) • modeNumberSector d L N k := by
  cases N with
  | zero => rw [kineticHamiltonianSector_def]; simp [modeNumberSector_def]
  | succ m =>
    have hw : ∀ f : SingleBosonSpace d L,
        waveNumberSector (m + 1) f = SymmetricFock.dGammaSector (m + 1) (ketBraCLM f f) :=
      fun f ↦ by rw [waveNumberSector_succ, createSector_comp_annihilSector_eq_dGammaSector]
    rw [kineticHamiltonianSector_def]; simp_rw [modeNumberSector_def, hw, ← dGammaSector_smul_clm,
      ← dGammaSector_sum_clm, ← dGammaSector_smul_clm, singleBoson_kinetic_eq_sum_dispersion]
/-- Momentum-space dispersion representation of the kinetic Hamiltonian $H_0$ on `FockCore`. -/
theorem kineticHamiltonianFock_eq_sum_dispersion (d L : ℕ) [NeZero L] :
    kineticHamiltonianFock d L = (kineticDispersionFactor L : ℂ) •
      ∑ k : LatticeSite d L, (dispersion d L k : ℂ) • (aMomDag d L k * aMom d L k) := by
  classical
  ext Ψ : 1; conv_lhs => rw [fockCore_eq_sum_sectorToCore Ψ]
  conv_rhs => rw [fockCore_eq_sum_sectorToCore Ψ]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← sectorToCore_kineticHamiltonianSector, kineticHamiltonianSector_eq_sum_dispersion,
    smul_apply, map_smul, LinearMap.smul_apply, sum_apply, map_sum, LinearMap.sum_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, map_smul, LinearMap.smul_apply, sectorToCore_modeNumberSector]
/-- For every dimension $d \ge 1$, periodic linear size $L \ge 3$, and boson number $N \ge 1$, the
ordered nearest-neighbor kinetic Hamiltonian $H_0^{(N)}$ strictly differs from the unscaled
dispersion sum $\sum_k \mathcal{E}_k \hat{a}_k^\dagger \hat{a}_k$. -/
theorem kineticHamiltonianSector_ne_unscaled_dispersion_sum_of_three_le {d L N : ℕ} [NeZero L]
    (hd : 1 ≤ d) (hL : 3 ≤ L) (hN : 1 ≤ N) : kineticHamiltonianSector d L N ≠
      ∑ k : LatticeSite d L, (dispersion d L k : ℂ) • modeNumberSector d L N k := by
  intro heq; let S := ∑ k : LatticeSite d L, (dispersion d L k : ℂ) • modeNumberSector d L N k
  have hkdf : kineticDispersionFactor L = 2 := by
    rw [kineticDispersionFactor_def, ite_eq_left_iff.mpr (fun h ↦ absurd hL h)]
  have h2S : (2 : ℂ) • S = S := by
    have h1 := kineticHamiltonianSector_eq_sum_dispersion d L N
    rw [hkdf, Complex.ofReal_ofNat] at h1; exact h1.symm.trans heq
  have hS0 : S = 0 := by
    have hsub : (2 : ℂ) • S - (1 : ℂ) • S = 0 := by rw [one_smul, h2S, sub_self]
    rwa [← sub_smul, show (2 : ℂ) - 1 = 1 by norm_num, one_smul] at hsub
  let i₀ : Fin d := ⟨0, hd⟩; let k₁ : LatticeSite d L := Pi.single i₀ 1
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦
    one_ne_zero_zmod (L := L) (by omega) (by simpa [k₁] using congr_fun h0 i₀)
  let ψ₁ : BosonSector d L N := SymmetricFock.symPow N (momBasisVec d L k₁)
  have happly : S ψ₁ = 0 := by rw [hS0, zero_apply]
  have hSψ₁ : S ψ₁ = ((dispersion d L k₁ : ℂ) * (N : ℂ)) • ψ₁ := by
    dsimp only [S]; rw [sum_apply, Finset.sum_eq_single k₁]
    · rw [smul_apply, modeNumberSector_symPow_self, smul_smul]
    · intro k _ hkk₁; obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [smul_apply, modeNumberSector_def, waveNumberSector_succ, ContinuousLinearMap.comp_apply,
        SymmetricFock.annihilSector_symPow, inner_momBasisVec,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkk₁)]; simp
    · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
  rw [hSψ₁] at happly; have hψ₁_ne : ψ₁ ≠ 0 := fun h0 ↦ by
    have hn : ‖ψ₁‖ = 1 := by simp [ψ₁]
    rw [h0, norm_zero] at hn; norm_num at hn
  have hdisp_ne : (dispersion d L k₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((dispersion_pos_iff_ne_zero k₁).mpr hk₁_ne).ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hdisp_ne hN_ne ((smul_eq_zero.mp happly).resolve_right hψ₁_ne)
/-- Concrete multi-boson counterexample ($d = 1, L = 3, N = 2$) to the unscaled dispersion sum. -/
theorem kineticHamiltonianSector_ne_unscaled_dispersion_sum : kineticHamiltonianSector 1 3 2 ≠
      ∑ k : LatticeSite 1 3, (dispersion 1 3 k : ℂ) • modeNumberSector 1 3 2 k :=
  kineticHamiltonianSector_ne_unscaled_dispersion_sum_of_three_le (by omega) (by omega) (by omega)

/-! ### 2. Interaction Factorization, Intertwining, and Positivity -/
/-- Normal-ordered positive factorization of the nearest-neighbor interaction summand. -/
theorem interactionSummandFock_eq_factored (d L : ℕ) [NeZero L] {x y : LatticeSite d L}
    (hxy : x ≠ y) : interactionSummandFock d L x y =
      (aSiteDag d L x - aSiteDag d L y) * aSiteDag d L x *
        aSite d L x * (aSite d L x - aSite d L y) := by
  have hcomm_xx : aSite d L x * aSiteDag d L x = aSiteDag d L x * aSite d L x + 1 := by
    have h := commutator_aSite_aSiteDag d L x x
    rw [Ring.lie_def, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)] at h; rw [← h]; abel
  have hcomm_xy : aSite d L x * aSiteDag d L y = aSiteDag d L y * aSite d L x := by
    have h := commutator_aSite_aSiteDag d L x y
    rw [Ring.lie_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hxy)] at h; exact sub_eq_zero.mp h
  have hcomm_dag : aSiteDag d L x * aSiteDag d L y = aSiteDag d L y * aSiteDag d L x := by
    have h := commutator_aSiteDag_aSiteDag d L x y; rw [Ring.lie_def] at h; exact sub_eq_zero.mp h
  have h1 : numberSite d L x * (numberSite d L x - 1) =
      aSiteDag d L x * aSiteDag d L x * aSite d L x * aSite d L x := by
    rw [numberSite_def, mul_sub, mul_one, mul_assoc (aSiteDag d L x) (aSite d L x),
      ← mul_assoc (aSite d L x) (aSiteDag d L x), hcomm_xx]
    simp only [mul_add, add_mul, one_mul, mul_assoc, add_sub_cancel_right]
  have h2 : numberSite d L x * numberSite d L y =
      aSiteDag d L y * aSiteDag d L x * aSite d L x * aSite d L y := by
    rw [numberSite_def, numberSite_def, mul_assoc (aSiteDag d L x) (aSite d L x),
      ← mul_assoc (aSite d L x) (aSiteDag d L y), hcomm_xy]
    calc aSiteDag d L x * (aSiteDag d L y * aSite d L x * aSite d L y)
      _ = (aSiteDag d L x * aSiteDag d L y) * aSite d L x * aSite d L y := by
            simp only [mul_assoc]
      _ = aSiteDag d L y * aSiteDag d L x * aSite d L x * aSite d L y := by rw [hcomm_dag]
  rw [interactionSummandFock_def, h1, h2, numberSite_def]
  simp only [sub_mul, mul_sub, mul_assoc]; abel
theorem sectorToCore_interactionPairSector (d L : ℕ) [NeZero L] (N : ℕ)
    {x y : LatticeSite d L} (hxy : x ≠ y) (ψ : BosonSector d L N) :
    sectorToCore d L N (interactionPairSector d L N x y ψ) =
      interactionSummandFock d L x y (sectorToCore d L N ψ) := by
  let δx := siteBasisVec d L x; let δy := siteBasisVec d L y
  have hann : annihilCore δx - annihilCore δy = annihilCore (δx - δy) := by
    rw [sub_eq_add_neg δx δy, ← neg_one_smul ℂ δy, annihilCore_add, annihilCore_smul]
    simp [sub_eq_add_neg]
  have hcre : createCore δx - createCore δy = createCore (δx - δy) := by
    rw [sub_eq_add_neg δx δy, ← neg_one_smul ℂ δy, createCore_add, createCore_smul]
    simp [sub_eq_add_neg]
  have hrhs : ∀ Φ : FockCore d L, interactionSummandFock d L x y Φ =
      createCore (δx - δy) (createCore δx (annihilCore δx (annihilCore (δx - δy) Φ))) :=
    fun Φ ↦ by
      rw [interactionSummandFock_eq_factored d L hxy]
      simp only [mul_apply_eq_comp, aSite_def, aSiteDag_def]; dsimp only [δx, δy] at hann hcre ⊢
      rw [hann, hcre]
  rw [hrhs]; match N with
  | 0 => rw [interactionPairSector_zero, zero_apply, map_zero, annihilCore_sectorToCore_zero,
      map_zero, map_zero, map_zero]
  | 1 => rw [interactionPairSector_one, zero_apply, map_zero, annihilCore_sectorToCore_succ _ 0 ψ,
      annihilCore_sectorToCore_zero, map_zero, map_zero]
  | m + 2 => rw [annihilCore_sectorToCore_succ _ (m + 1) ψ, annihilCore_sectorToCore_succ _ m _,
      createCore_sectorToCore _ m _, createCore_sectorToCore _ (m + 1) _,
      interactionPairSector_succ_succ, ContinuousLinearMap.adjoint_comp,
      SymmetricFock.annihilSector_adjoint, SymmetricFock.annihilSector_adjoint]; rfl
theorem sectorToCore_interactionHamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ)
    (ψ : BosonSector d L N) : sectorToCore d L N (interactionHamiltonianSector d L N g ψ) =
      interactionHamiltonianFock d L g (sectorToCore d L N ψ) := by
  rw [interactionHamiltonianSector_def, interactionHamiltonianFock_def, smul_apply,
    LinearMap.smul_apply, map_smul, sum_apply, LinearMap.sum_apply, map_sum]; congr 1
  exact Finset.sum_congr rfl fun p hp ↦ sectorToCore_interactionPairSector d L N
    (ne_of_torusDist_eq_one (mem_nearestNeighborPairs_iff.mp hp)) ψ
/-- Intertwining between `hamiltonianSector` and `hamiltonianFock`. -/
theorem sectorToCore_hamiltonianSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ)
    (ψ : BosonSector d L N) : sectorToCore d L N (hamiltonianSector d L N g ψ) =
      hamiltonianFock d L g (sectorToCore d L N ψ) := by
  rw [hamiltonianSector_def, hamiltonianFock_def, add_apply, LinearMap.add_apply, map_add,
    sectorToCore_kineticHamiltonianSector, sectorToCore_interactionHamiltonianSector]
private lemma isPositive_ofReal_smul_lm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • T).IsPositive := by
  rw [LinearMap.isPositive_iff_complex] at hT ⊢; intro x; obtain ⟨hsym, hnn⟩ := hT x
  rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal]
  have hre : RCLike.re ((c : ℂ) * ⟪T x, x⟫_ℂ) = c * RCLike.re ⟪T x, x⟫_ℂ :=
    Complex.re_ofReal_mul c _
  exact ⟨by rw [hre, Complex.ofReal_mul, hsym], by rw [hre]; exact mul_nonneg hc hnn⟩
private lemma isPositive_ofReal_smul_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →L[ℂ] E} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex] at hT ⊢; intro x; obtain ⟨hsym, hnn⟩ := hT x
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal]
  have hre : RCLike.re ((c : ℂ) * ⟪T x, x⟫_ℂ) = c * RCLike.re ⟪T x, x⟫_ℂ :=
    Complex.re_ofReal_mul c _
  exact ⟨by rw [hre, Complex.ofReal_mul, hsym], by rw [hre]; exact mul_nonneg hc hnn⟩
theorem interactionSummandFock_nonneg (d L : ℕ) [NeZero L] {x y : LatticeSite d L} (hxy : x ≠ y) :
    0 ≤ interactionSummandFock d L x y := by
  rw [LinearMap.nonneg_iff_isPositive, LinearMap.isPositive_iff_complex]; intro Ψ
  let Φ : FockCore d L := aSite d L x ((aSite d L x - aSite d L y) Ψ)
  have hinner : ⟪interactionSummandFock d L x y Ψ, Ψ⟫_ℂ = ((‖Φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [interactionSummandFock_eq_factored d L hxy]; simp only [mul_apply_eq_comp]
    have hdag : ∀ Ξ, ⟪(aSiteDag d L x - aSiteDag d L y) Ξ, Ψ⟫_ℂ =
        ⟪Ξ, (aSite d L x - aSite d L y) Ψ⟫_ℂ := fun Ξ ↦ by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
        inner_aSiteDag_left, inner_aSiteDag_left]
    rw [hdag, inner_aSiteDag_left, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre : RCLike.re ((‖Φ‖ ^ 2 : ℝ) : ℂ) = ‖Φ‖ ^ 2 := Complex.ofReal_re (‖Φ‖ ^ 2)
  rw [hinner]; exact ⟨by rw [hre], by rw [hre]; positivity⟩
theorem interactionHamiltonianFock_nonneg (d L : ℕ) [NeZero L] {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ interactionHamiltonianFock d L g := by
  rw [interactionHamiltonianFock_def, LinearMap.nonneg_iff_isPositive]
  exact isPositive_ofReal_smul_lm (LinearMap.isPositive_sum _ fun p hp ↦
    LinearMap.nonneg_iff_isPositive.mp (interactionSummandFock_nonneg d L
      (ne_of_torusDist_eq_one (mem_nearestNeighborPairs_iff.mp hp)))) hg
theorem interactionPairSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) (x y : LatticeSite d L) :
    0 ≤ interactionPairSector d L N x y := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]; match N with
  | 0 => rw [interactionPairSector_zero]; exact ContinuousLinearMap.isPositive_zero
  | 1 => rw [interactionPairSector_one]; exact ContinuousLinearMap.isPositive_zero
  | m + 2 =>
    rw [interactionPairSector_succ_succ]; exact ContinuousLinearMap.isPositive_adjoint_comp_self _
theorem interactionHamiltonianSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ interactionHamiltonianSector d L N g := by
  rw [interactionHamiltonianSector_def, ContinuousLinearMap.nonneg_iff_isPositive]
  exact isPositive_ofReal_smul_clm (ContinuousLinearMap.isPositive_sum _ fun p _ ↦
    ContinuousLinearMap.nonneg_iff_isPositive.mp (interactionPairSector_nonneg d L N p.1 p.2)) hg
theorem waveNumberSector_nonneg {d L : ℕ} [NeZero L] (N : ℕ) (f : SingleBosonSpace d L) :
    0 ≤ waveNumberSector N f := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]; cases N with
  | zero => rw [waveNumberSector_zero]; exact ContinuousLinearMap.isPositive_zero
  | succ m => rw [waveNumberSector_succ, ← SymmetricFock.annihilSector_adjoint]
              exact ContinuousLinearMap.isPositive_adjoint_comp_self _
theorem modeNumberSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) (k : LatticeSite d L) :
    0 ≤ modeNumberSector d L N k :=
  modeNumberSector_def d L N k ▸ waveNumberSector_nonneg N (momBasisVec d L k)
theorem siteNumberSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) (x : LatticeSite d L) :
    0 ≤ siteNumberSector d L N x :=
  siteNumberSector_def d L N x ▸ waveNumberSector_nonneg N (siteBasisVec d L x)
theorem kineticHamiltonianSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) :
    0 ≤ kineticHamiltonianSector d L N := by
  rw [kineticHamiltonianSector_eq_sum_dispersion, ContinuousLinearMap.nonneg_iff_isPositive]
  exact isPositive_ofReal_smul_clm (ContinuousLinearMap.isPositive_sum _ fun k _ ↦
    isPositive_ofReal_smul_clm (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (modeNumberSector_nonneg d L N k)) (dispersion_nonneg d L k))
    (kineticDispersionFactor_pos L).le
/-- Loewner positivity of the full $N$-boson Hamiltonian $H_g^{(N)}$ for $g \ge 0$. -/
theorem hamiltonianSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ hamiltonianSector d L N g :=
  hamiltonianSector_def d L N g ▸ add_nonneg (kineticHamiltonianSector_nonneg d L N)
    (interactionHamiltonianSector_nonneg d L N hg)

/-! ### 3. Zero-Mode Cancellation and Annihilation of $\Phi_{\mathrm{BEC}}^{(N)}$ -/
/-- Cancellation of the zero-momentum mode $\hat{a}_0$ in the site difference $a_x - a_y$. -/
theorem aSite_sub_aSite_eq_sum_ne_zero (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    aSite d L x - aSite d L y = (((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹) •
      ∑ k ∈ Finset.univ.erase 0, (ZMod.piAddChar L k x - ZMod.piAddChar L k y) • aMom d L k := by
  classical
  rw [aSite_eq_sum_aMom, aSite_eq_sum_aMom, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
  simp_rw [← sub_smul]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LatticeSite d L)),
    ZMod.piAddChar_zero_left, AddChar.zero_apply, AddChar.zero_apply, sub_self, zero_smul,
    zero_add]
theorem aMom_phiBECFock_of_ne_zero (d L : ℕ) [NeZero L] (N : ℕ) {k : LatticeSite d L}
    (hk : k ≠ 0) : aMom d L k (phiBECFock d L N) = 0 := by
  rw [← sectorToCore_phiBECSector, aMom_eq_annihilCore]; cases N with
  | zero => exact annihilCore_sectorToCore_zero _ _
  | succ m =>
    rw [annihilCore_sectorToCore_succ, phiBECSector_def, SymmetricFock.annihilSector_symPow,
      inner_momBasisVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero, zero_smul,
      map_zero]
/-- Annihilation of $\Phi_{\mathrm{BEC}}^{(N)}$ by every site-difference operator $a_x - a_y$. -/
theorem aSite_sub_aSite_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) (x y : LatticeSite d L) :
    (aSite d L x - aSite d L y) (phiBECFock d L N) = 0 := by
  classical
  rw [aSite_sub_aSite_eq_sum_ne_zero, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero, smul_zero]; intro k hk
  rw [LinearMap.smul_apply, aMom_phiBECFock_of_ne_zero d L N (Finset.mem_erase.mp hk).1,
    smul_zero]
theorem interactionSummandFock_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ)
    {x y : LatticeSite d L} (hxy : x ≠ y) :
    interactionSummandFock d L x y (phiBECFock d L N) = 0 := by
  rw [interactionSummandFock_eq_factored d L hxy]; simp only [mul_apply_eq_comp]
  rw [aSite_sub_aSite_phiBECFock, map_zero, map_zero, map_zero]
@[simp] theorem interactionHamiltonianFock_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    interactionHamiltonianFock d L g (phiBECFock d L N) = 0 := by
  rw [interactionHamiltonianFock_def, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero, smul_zero]; exact fun p hp ↦ interactionSummandFock_phiBECFock d L N
    (ne_of_torusDist_eq_one (mem_nearestNeighborPairs_iff.mp hp))
@[simp] theorem kineticHamiltonianFock_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) :
    kineticHamiltonianFock d L (phiBECFock d L N) = 0 := by
  rw [kineticHamiltonianFock_def, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero, smul_zero]
  intro p _; rw [mul_apply_eq_comp, aSite_sub_aSite_phiBECFock, map_zero]
@[simp] theorem hamiltonianFock_phiBECFock (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    hamiltonianFock d L g (phiBECFock d L N) = 0 := by
  rw [hamiltonianFock_def, LinearMap.add_apply, kineticHamiltonianFock_phiBECFock,
    interactionHamiltonianFock_phiBECFock, add_zero]
@[simp] theorem kineticHamiltonianSector_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) :
    kineticHamiltonianSector d L N (phiBECSector d L N) = 0 :=
  (sectorToCore d L N).injective <| by rw [sectorToCore_kineticHamiltonianSector,
    sectorToCore_phiBECSector, kineticHamiltonianFock_phiBECFock, map_zero]
@[simp] theorem interactionHamiltonianSector_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    interactionHamiltonianSector d L N g (phiBECSector d L N) = 0 :=
  (sectorToCore d L N).injective <| by rw [sectorToCore_interactionHamiltonianSector,
    sectorToCore_phiBECSector, interactionHamiltonianFock_phiBECFock, map_zero]
@[simp] theorem hamiltonianSector_phiBECSector (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    hamiltonianSector d L N g (phiBECSector d L N) = 0 := by
  rw [hamiltonianSector_def, add_apply, kineticHamiltonianSector_phiBECSector,
    interactionHamiltonianSector_phiBECSector, add_zero]
theorem inner_phiBECFock_interactionHamiltonian (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    ⟪phiBECFock d L N, interactionHamiltonianFock d L g (phiBECFock d L N)⟫_ℂ = 0 := by simp
theorem inner_phiBECFock_hamiltonian (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    ⟪phiBECFock d L N, hamiltonianFock d L g (phiBECFock d L N)⟫_ℂ = 0 := by simp
theorem inner_phiBECSector_interactionHamiltonian (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    ⟪phiBECSector d L N, interactionHamiltonianSector d L N g (phiBECSector d L N)⟫_ℂ = 0 := by
  simp
theorem inner_phiBECSector_hamiltonian (d L : ℕ) [NeZero L] (N : ℕ) (g : ℝ) :
    ⟪phiBECSector d L N, hamiltonianSector d L N g (phiBECSector d L N)⟫_ℂ = 0 := by simp

/-! ### 4. Zero-Mode Uniqueness, General BEC Criterion, and Uniqueness of the Ground State -/
private lemma annihilSector_sum_vec {d L : ℕ} [NeZero L] {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → SingleBosonSpace d L) : SymmetricFock.annihilSector m (∑ i ∈ s, f i) =
      ∑ i ∈ s, SymmetricFock.annihilSector m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀, SymmetricFock.annihilSector_add_vec, ih, Finset.sum_insert hi₀]
/-- Bosonic zero-mode uniqueness: any $N$-boson state with vanishing occupation in every nonzero
momentum mode $k \ne 0$ is proportional to $\Phi_{\mathrm{BEC}}^{(N)}$. -/
theorem eq_smul_phiBECSector_of_forall_ne_zero_modeNumber_eq_zero (d L : ℕ) [NeZero L] (N : ℕ)
    (ψ : BosonSector d L N)
    (hψ : ∀ k : LatticeSite d L, k ≠ 0 → ⟪ψ, modeNumberSector d L N k ψ⟫_ℂ = 0) :
    ψ = ⟪phiBECSector d L N, ψ⟫_ℂ • phiBECSector d L N := by
  classical
  cases N with
  | zero =>
    apply SymmetricFock.symSectorZeroEquiv.injective
    have h0 : SymmetricFock.symSectorZeroEquiv (phiBECSector d L 0) = 1 := by
      rw [phiBECSector_def, SymmetricFock.symSectorZeroEquiv_symPow]
    rw [map_smul, h0, ← SymmetricFock.symSectorZeroEquiv.inner_map_map, h0]; simp
  | succ m =>
    have hann_zero : ∀ k : LatticeSite d L, k ≠ 0 →
        SymmetricFock.annihilSector m (momBasisVec d L k) ψ = 0 := fun k hk ↦ by
      have h0 := hψ k hk; rwa [modeNumberSector_def, waveNumberSector_succ,
        ContinuousLinearMap.comp_apply, SymmetricFock.inner_createSector_right,
        inner_self_eq_zero] at h0
    refine SymmetricFock.eq_of_inner_symPow_right fun g ↦ ?_
    let φ₀ : SingleBosonSpace d L := momBasisVec d L 0
    let c₀ : ℂ := ⟪φ₀, g⟫_ℂ; let u : SingleBosonSpace d L := g - c₀ • φ₀
    have hu_orth : ⟪φ₀, u⟫_ℂ = 0 := by
      dsimp [u, c₀, φ₀]; rw [inner_sub_right, inner_smul_right, inner_momBasisVec,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, sub_self]
    have hann_u : SymmetricFock.annihilSector m u ψ = 0 := by
      let b := ZMod.piFourierBasis (Fin d) L
      have hu_exp : u = ∑ k ∈ Finset.univ.erase 0, (b.repr u k) • momBasisVec d L k := by
        conv_lhs => rw [← b.sum_repr u]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LatticeSite d L))]
        have h0 : b.repr u 0 = 0 := by
          rw [b.repr_apply_apply, show b 0 = φ₀ from (momBasisVec_def d L 0).symm, hu_orth]
        rw [h0, zero_smul, zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by rw [momBasisVec_def]
      rw [hu_exp, annihilSector_sum_vec, sum_apply]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [SymmetricFock.annihilSector_smul_vec, smul_apply,
        hann_zero k (Finset.mem_erase.mp hk).1, smul_zero]
    let γ : ℝ → ℂ := fun t ↦ ⟪ψ, SymmetricFock.symPow (m + 1) (c₀ • φ₀ + (t : ℂ) • u)⟫_ℂ
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ 0 t := fun t ↦ by
      have hd := (hasDerivAt_const t ψ).inner ℂ
        (SymmetricFock.hasDerivAt_symPow_line (m + 1) (c₀ • φ₀) u t)
      have hzero_in :
          ⟪ψ, SymmetricFock.dirDerivSymPow (m + 1) (c₀ • φ₀ + (t : ℂ) • u) u⟫_ℂ = 0 := by
        rw [dirDerivSymPow_eq_smul_createSector, inner_smul_right,
          SymmetricFock.inner_createSector_right, hann_u, inner_zero_left, mul_zero]
      rwa [inner_zero_left, hzero_in, add_zero] at hd
    have hconst : γ 1 = γ 0 := is_const_of_deriv_eq_zero
      (fun t ↦ (hγ_deriv t).differentiableAt) (fun t ↦ (hγ_deriv t).deriv) 1 0
    have hγ1 : γ 1 = ⟪ψ, SymmetricFock.symPow (m + 1) g⟫_ℂ := by
      change ⟪ψ, SymmetricFock.symPow (m + 1) (c₀ • φ₀ + ((1 : ℝ) : ℂ) • (g - c₀ • φ₀))⟫_ℂ = _
      rw [Complex.ofReal_one, one_smul, add_sub_cancel]
    have hγ0 : γ 0 = ⟪⟪phiBECSector d L (m + 1), ψ⟫_ℂ • phiBECSector d L (m + 1),
        SymmetricFock.symPow (m + 1) g⟫_ℂ := by
      change ⟪ψ, SymmetricFock.symPow (m + 1) (⟪φ₀, g⟫_ℂ • φ₀ + ((0 : ℝ) : ℂ) • u)⟫_ℂ = _
      rw [Complex.ofReal_zero, zero_smul, add_zero, SymmetricFock.symPow_smul, inner_smul_right,
        inner_smul_left, inner_conj_symm ψ (phiBECSector d L (m + 1)), phiBECSector_def,
        SymmetricFock.inner_symPow, mul_comm]
    exact hγ1.symm.trans (hconst.trans hγ0)
private lemma re_inner_nonneg_of_clm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) : 0 ≤ (⟪x, T x⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right x
private lemma inner_eq_re_of_clm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    ⟪x, T x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) := by
  obtain ⟨hsym, _⟩ := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT) x
  rw [← inner_conj_symm x (T x), ← hsym, Complex.conj_ofReal]; simp
theorem sum_dispersion_modeNumberSector_nonneg (d L : ℕ) [NeZero L] (N : ℕ)
    (ψ : BosonSector d L N) :
    0 ≤ ∑ k : LatticeSite d L, dispersion d L k * (⟪ψ, modeNumberSector d L N k ψ⟫_ℂ).re :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (dispersion_nonneg d L k)
    (re_inner_nonneg_of_clm_nonneg (modeNumberSector_nonneg d L N k) ψ)
theorem sum_dispersion_modeNumberSector_le_kinetic (d L : ℕ) [NeZero L] (N : ℕ)
    (ψ : BosonSector d L N) :
    ∑ k : LatticeSite d L, dispersion d L k * (⟪ψ, modeNumberSector d L N k ψ⟫_ℂ).re ≤
      (⟪ψ, kineticHamiltonianSector d L N ψ⟫_ℂ).re := by
  rw [kineticHamiltonianSector_eq_sum_dispersion, smul_apply, inner_smul_right,
    Complex.re_ofReal_mul, sum_apply, inner_sum, Complex.re_sum]
  have hsum_eq : (∑ k : LatticeSite d L,
      (⟪ψ, ((dispersion d L k : ℂ) • modeNumberSector d L N k) ψ⟫_ℂ).re) =
      ∑ k : LatticeSite d L, dispersion d L k * (⟪ψ, modeNumberSector d L N k ψ⟫_ℂ).re :=
    Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  rw [hsum_eq]; exact le_mul_of_one_le_left (sum_dispersion_modeNumberSector_nonneg d L N ψ)
    (one_le_kineticDispersionFactor L)
theorem kinetic_le_kinetic_add_of_nonneg (d L : ℕ) [NeZero L] (N : ℕ)
    {V : BosonSector d L N →L[ℂ] BosonSector d L N} (hV_pos : 0 ≤ V) (ψ : BosonSector d L N) :
    (⟪ψ, kineticHamiltonianSector d L N ψ⟫_ℂ).re ≤
      (⟪ψ, (kineticHamiltonianSector d L N + V) ψ⟫_ℂ).re := by
  rw [add_apply, inner_add_right, Complex.add_re]
  linarith [re_inner_nonneg_of_clm_nonneg hV_pos ψ]
theorem re_inner_kinetic_add_eq_zero_iff_mem_span (d L : ℕ) [NeZero L] (N : ℕ)
    {V : BosonSector d L N →L[ℂ] BosonSector d L N}
    (hV_pos : 0 ≤ V) (hV_bec : V (phiBECSector d L N) = 0) (ψ : BosonSector d L N) :
    (⟪ψ, (kineticHamiltonianSector d L N + V) ψ⟫_ℂ).re = 0 ↔
      ψ ∈ Submodule.span ℂ {phiBECSector d L N} := by
  constructor
  · intro hzero
    have hsum0 : ∑ k : LatticeSite d L,
        dispersion d L k * (⟪ψ, modeNumberSector d L N k ψ⟫_ℂ).re = 0 :=
      le_antisymm ((sum_dispersion_modeNumberSector_le_kinetic d L N ψ).trans
        ((kinetic_le_kinetic_add_of_nonneg d L N hV_pos ψ).trans hzero.le))
        (sum_dispersion_modeNumberSector_nonneg d L N ψ)
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (dispersion_nonneg d L k)
        (re_inner_nonneg_of_clm_nonneg (modeNumberSector_nonneg d L N k) ψ)).mp hsum0
    have hmode0 : ∀ k : LatticeSite d L, k ≠ 0 → ⟪ψ, modeNumberSector d L N k ψ⟫_ℂ = 0 :=
      fun k hk ↦ by
        have hre0 := (mul_eq_zero.mp (hterms k (Finset.mem_univ k))).resolve_left
          ((dispersion_pos_iff_ne_zero k).mpr hk).ne'
        rw [inner_eq_re_of_clm_nonneg (modeNumberSector_nonneg d L N k) ψ, hre0,
          Complex.ofReal_zero]
    exact Submodule.mem_span_singleton.mpr ⟨⟪phiBECSector d L N, ψ⟫_ℂ,
      (eq_smul_phiBECSector_of_forall_ne_zero_modeNumber_eq_zero d L N ψ hmode0).symm⟩
  · intro hmem; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, add_apply, kineticHamiltonianSector_phiBECSector, hV_bec, add_zero, smul_zero,
      inner_zero_right, Complex.zero_re]
theorem kinetic_add_eq_zero_iff_mem_span (d L : ℕ) [NeZero L] (N : ℕ)
    {V : BosonSector d L N →L[ℂ] BosonSector d L N}
    (hV_pos : 0 ≤ V) (hV_bec : V (phiBECSector d L N) = 0) (ψ : BosonSector d L N) :
    (kineticHamiltonianSector d L N + V) ψ = 0 ↔ ψ ∈ Submodule.span ℂ {phiBECSector d L N} := by
  refine ⟨fun h0 ↦ (re_inner_kinetic_add_eq_zero_iff_mem_span d L N hV_pos hV_bec ψ).mp ?_,
    fun hmem ↦ ?_⟩
  · rw [h0, inner_zero_right, Complex.zero_re]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [map_smul, add_apply, kineticHamiltonianSector_phiBECSector, hV_bec, add_zero, smul_zero]
theorem groundEnergy_kinetic_add_of_nonneg (d L : ℕ) [NeZero L] (N : ℕ)
    {V : BosonSector d L N →L[ℂ] BosonSector d L N}
    (hV_pos : 0 ≤ V) (hV_bec : V (phiBECSector d L N) = 0) :
    (((kineticHamiltonianSector d L N + V : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).groundEnergy = 0 := by
  let T := (kineticHamiltonianSector d L N + V).toLinearMap.toPMap ⊤
  change T.groundEnergy = 0; rw [LinearPMap.groundEnergy_def]
  have hu₀ : (0 : ℝ) ∈ {r : ℝ | ∃ u : T.domain,
      ‖(u : BosonSector d L N)‖ = 1 ∧ (⟪(u : BosonSector d L N), T u⟫_ℂ).re = r} := by
    refine ⟨⟨phiBECSector d L N, trivial⟩, norm_phiBECSector d L N, ?_⟩
    change (⟪phiBECSector d L N,
      (kineticHamiltonianSector d L N + V) (phiBECSector d L N)⟫_ℂ).re = 0
    rw [add_apply, kineticHamiltonianSector_phiBECSector, hV_bec, add_zero, inner_zero_right,
      Complex.zero_re]
  have hlb : ∀ r ∈ {r : ℝ | ∃ u : T.domain,
      ‖(u : BosonSector d L N)‖ = 1 ∧ (⟪(u : BosonSector d L N), T u⟫_ℂ).re = r}, 0 ≤ r := by
    rintro r ⟨u, _, rfl⟩; exact re_inner_nonneg_of_clm_nonneg
      (add_nonneg (kineticHamiltonianSector_nonneg d L N) hV_pos) (u : BosonSector d L N)
  exact le_antisymm (csInf_le ⟨0, hlb⟩ hu₀) (le_csInf ⟨0, hu₀⟩ hlb)
/-- Reusable BEC ground-state uniqueness theorem for $H_0^{(N)} + V$ ($V \ge 0$,
$V \Phi_{\mathrm{BEC}}^{(N)} = 0$). -/
theorem isSimpleGroundState_kinetic_add_of_nonneg (d L : ℕ) [NeZero L] (N : ℕ)
    {V : BosonSector d L N →L[ℂ] BosonSector d L N}
    (hV_pos : 0 ≤ V) (hV_bec : V (phiBECSector d L N) = 0) :
    (((kineticHamiltonianSector d L N + V : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).IsSimpleGroundState
      ⟨phiBECSector d L N, trivial⟩ := by
  let T := (kineticHamiltonianSector d L N + V).toLinearMap.toPMap ⊤
  change T.IsSimpleGroundState ⟨phiBECSector d L N, trivial⟩
  rw [LinearPMap.isSimpleGroundState_def, groundEnergy_kinetic_add_of_nonneg d L N hV_pos hV_bec]
  refine ⟨norm_phiBECSector d L N, ?_, fun v hv ↦ ?_⟩
  · change (kineticHamiltonianSector d L N + V) (phiBECSector d L N) =
      ((0 : ℝ) : ℂ) • phiBECSector d L N
    rw [add_apply, kineticHamiltonianSector_phiBECSector, hV_bec, add_zero, Complex.ofReal_zero,
      zero_smul]
  · change (kineticHamiltonianSector d L N + V) (v : BosonSector d L N) =
      ((0 : ℝ) : ℂ) • (v : BosonSector d L N) at hv
    rw [Complex.ofReal_zero, zero_smul] at hv; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((kinetic_add_eq_zero_iff_mem_span d L N hV_pos hV_bec (v : BosonSector d L N)).mp hv)
    exact ⟨c, hc.symm⟩
/-- The ground-state energy of $H_g^{(N)}$ is zero for every coupling constant $g \ge 0$. -/
theorem mainTheorem_groundEnergy (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (((hamiltonianSector d L N g : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).groundEnergy = 0 :=
  hamiltonianSector_def d L N g ▸ groundEnergy_kinetic_add_of_nonneg d L N
    (interactionHamiltonianSector_nonneg d L N hg)
    (interactionHamiltonianSector_phiBECSector d L N g)
/-- The complete Bose–Einstein condensation state $\Phi_{\mathrm{BEC}}^{(N)}$ is the unique
(simple) ground state of $H_g^{(N)}$ for every $g \ge 0$. -/
theorem mainTheorem_isSimpleGroundState (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (((hamiltonianSector d L N g : BosonSector d L N →L[ℂ] BosonSector d L N) :
        BosonSector d L N →ₗ[ℂ] BosonSector d L N).toPMap ⊤).IsSimpleGroundState
      ⟨phiBECSector d L N, trivial⟩ :=
  hamiltonianSector_def d L N g ▸ isSimpleGroundState_kinetic_add_of_nonneg d L N
    (interactionHamiltonianSector_nonneg d L N hg)
    (interactionHamiltonianSector_phiBECSector d L N g)
theorem mainTheorem_ker_eq_span (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    LinearMap.ker (hamiltonianSector d L N g : BosonSector d L N →ₗ[ℂ] BosonSector d L N) =
      Submodule.span ℂ {phiBECSector d L N} := by
  ext ψ; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hamiltonianSector_def]
  exact kinetic_add_eq_zero_iff_mem_span d L N (interactionHamiltonianSector_nonneg d L N hg)
    (interactionHamiltonianSector_phiBECSector d L N g) ψ
private lemma re_inner_nonneg_of_lm_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →ₗ[ℂ] E} (hT : 0 ≤ T) (x : E) : 0 ≤ (⟪x, T x⟫_ℂ).re :=
  (LinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right x
/-- Reusable Fock-core BEC uniqueness theorem for `kineticHamiltonianFock d L + V` under the
$N$-boson constraint $\sum_x n_x \Psi = N \Psi$. -/
theorem fock_constrained_kinetic_add_of_nonneg (d L : ℕ) [NeZero L] (N : ℕ)
    {V : Module.End ℂ (FockCore d L)} (hV_pos : 0 ≤ V) (hV_bec : V (phiBECFock d L N) = 0)
    (Ψ : FockCore d L) (hN : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    0 ≤ (⟪Ψ, (kineticHamiltonianFock d L + V) Ψ⟫_ℂ).re ∧
      ((⟪Ψ, (kineticHamiltonianFock d L + V) Ψ⟫_ℂ).re = 0 ↔ ∃ c : ℂ, Ψ = c • phiBECFock d L N) ∧
      (‖Ψ‖ = 1 → ((⟪Ψ, (kineticHamiltonianFock d L + V) Ψ⟫_ℂ).re = 0 ↔
        ∃ u : Circle, Ψ = (u : ℂ) • phiBECFock d L N)) := by
  obtain ⟨ψ, rfl⟩ := (totalNumberOp_eq_smul_iff_mem_range_sectorToCore d L N Ψ).mp hN
  let Ξ := sectorToCore d L N ψ
  have hkin : ⟪Ξ, kineticHamiltonianFock d L Ξ⟫_ℂ = ⟪ψ, kineticHamiltonianSector d L N ψ⟫_ℂ := by
    dsimp only [Ξ]; rw [← sectorToCore_kineticHamiltonianSector, (sectorToCore d L N).inner_map_map]
  have hre_split : (⟪Ξ, (kineticHamiltonianFock d L + V) Ξ⟫_ℂ).re =
      (⟪ψ, kineticHamiltonianSector d L N ψ⟫_ℂ).re + (⟪Ξ, V Ξ⟫_ℂ).re := by
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re, hkin]
  have hkin_nn := re_inner_nonneg_of_clm_nonneg (kineticHamiltonianSector_nonneg d L N) ψ
  have hV_nn := re_inner_nonneg_of_lm_nonneg hV_pos Ξ
  have hiff : (⟪Ξ, (kineticHamiltonianFock d L + V) Ξ⟫_ℂ).re = 0 ↔
      ∃ c : ℂ, Ξ = c • phiBECFock d L N := by
    constructor
    · intro h0; have hk0 : (⟪ψ, (kineticHamiltonianSector d L N + 0) ψ⟫_ℂ).re = 0 := by
        rw [add_zero]; linarith [hre_split]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        ((re_inner_kinetic_add_eq_zero_iff_mem_span d L N le_rfl (zero_apply _) ψ).mp hk0)
      exact ⟨c, by dsimp only [Ξ]; rw [← hc, map_smul, sectorToCore_phiBECSector]⟩
    · rintro ⟨c, hc⟩
      rw [hc, map_smul, LinearMap.add_apply, kineticHamiltonianFock_phiBECFock, hV_bec, add_zero,
        smul_zero, inner_zero_right, Complex.zero_re]
  refine ⟨by linarith [hre_split], hiff,
    fun hnorm ↦ hiff.trans ⟨?_, fun ⟨u, hu⟩ ↦ ⟨(u : ℂ), hu⟩⟩⟩
  rintro ⟨c, hc⟩; have hn : ‖c • phiBECFock d L N‖ = 1 := hc ▸ hnorm
  rw [norm_smul, norm_phiBECFock, mul_one] at hn
  exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hn⟩, hc⟩
/-- Fock-core formulation of ground-state uniqueness under the $N$-boson constraint. -/
theorem mainTheorem_fock_constrained (d L : ℕ) [NeZero L] (N : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (Ψ : FockCore d L) (hN : totalNumberOp d L Ψ = (N : ℂ) • Ψ) :
    0 ≤ (⟪Ψ, hamiltonianFock d L g Ψ⟫_ℂ).re ∧
      ((⟪Ψ, hamiltonianFock d L g Ψ⟫_ℂ).re = 0 ↔ ∃ c : ℂ, Ψ = c • phiBECFock d L N) ∧
      (‖Ψ‖ = 1 → ((⟪Ψ, hamiltonianFock d L g Ψ⟫_ℂ).re = 0 ↔
        ∃ u : Circle, Ψ = (u : ℂ) • phiBECFock d L N)) :=
  hamiltonianFock_def d L g ▸ fock_constrained_kinetic_add_of_nonneg d L N
    (interactionHamiltonianFock_nonneg d L hg) (interactionHamiltonianFock_phiBECFock d L N g)
    Ψ hN
/-- Joint non-vacuity across $d \ge 1, L \ge 2, N \ge 2, g > 0$: nonzero kinetic and interaction
Hamiltonians and an orthogonal unit excited state with strictly positive energy. -/
theorem hamiltonianSector_nonvacuous {d L N : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 2 ≤ L)
    (hN : 2 ≤ N) {g : ℝ} (hg : 0 < g) :
    kineticHamiltonianSector d L N ≠ 0 ∧ interactionHamiltonianSector d L N g ≠ 0 ∧
      ∃ ψ : BosonSector d L N, ‖ψ‖ = 1 ∧ ⟪phiBECSector d L N, ψ⟫_ℂ = 0 ∧
        0 < (⟪ψ, hamiltonianSector d L N g ψ⟫_ℂ).re := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩; let k₁ : LatticeSite d L := Pi.single i₀ 1
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦
    one_ne_zero_zmod hL (by simpa [k₁] using congr_fun h0 i₀)
  let ψ_exc : BosonSector d L N := SymmetricFock.symPow N (momBasisVec d L k₁)
  have hψ_norm : ‖ψ_exc‖ = 1 := by simp [ψ_exc]
  have hψ_orth : ⟪phiBECSector d L N, ψ_exc⟫_ℂ = 0 := by
    rw [phiBECSector_def, SymmetricFock.inner_symPow, inner_momBasisVec,
      ite_eq_right_iff.mpr (fun (h : (0 : LatticeSite d L) = k₁) ↦ absurd h.symm hk₁_ne),
      zero_pow (by omega)]
  have hψ_not_span : ψ_exc ∉ Submodule.span ℂ {phiBECSector d L N} := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := hψ_orth; rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_phiBECSector] at h0; simp only [one_pow, RCLike.ofReal_one, mul_one] at h0
    rw [h0, zero_smul] at hc; rw [← hc, norm_zero] at hψ_norm; norm_num at hψ_norm
  have hkin_pos : 0 < (⟪ψ_exc, kineticHamiltonianSector d L N ψ_exc⟫_ℂ).re := by
    refine lt_of_le_of_ne (re_inner_nonneg_of_clm_nonneg (kineticHamiltonianSector_nonneg d L N)
      ψ_exc) (Ne.symm fun h0 ↦ hψ_not_span ?_)
    exact (re_inner_kinetic_add_eq_zero_iff_mem_span d L N le_rfl (zero_apply _) ψ_exc).mp
      (by simpa using h0)
  have hkin_ne : kineticHamiltonianSector d L N ≠ 0 := fun h0 ↦ by
    rw [h0, zero_apply, inner_zero_right, Complex.zero_re] at hkin_pos; exact lt_irrefl 0 hkin_pos
  have hham_pos : 0 < (⟪ψ_exc, hamiltonianSector d L N g ψ_exc⟫_ℂ).re :=
    hamiltonianSector_def d L N g ▸ lt_of_lt_of_le hkin_pos
      (kinetic_le_kinetic_add_of_nonneg d L N (interactionHamiltonianSector_nonneg d L N hg.le) _)
  have hint_ne : interactionHamiltonianSector d L N g ≠ 0 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩; intro h0
    have hp₀_mem : ((0 : LatticeSite d L), k₁) ∈ nearestNeighborPairs d L :=
      mem_nearestNeighborPairs_iff.mpr (torusDist_eq_one_iff.mpr ⟨hL, i₀, Or.inl (by simp [k₁])⟩)
    let ψ_loc : BosonSector d L (m + 2) :=
      SymmetricFock.symPow ((m + 1) + 1) (siteBasisVec d L 0)
    have hpair_pos : 0 < (⟪ψ_loc, interactionPairSector d L (m + 2) 0 k₁ ψ_loc⟫_ℂ).re := by
      rw [interactionPairSector_succ_succ]
      let B := SymmetricFock.annihilSector m (siteBasisVec d L 0) ∘L
        SymmetricFock.annihilSector (m + 1) (siteBasisVec d L 0 - siteBasisVec d L k₁)
      have hB_apply : B ψ_loc =
          (((Real.sqrt (m + 1 + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) •
            SymmetricFock.symPow m (siteBasisVec d L 0) := by
        dsimp [B, ψ_loc]; rw [SymmetricFock.annihilSector_symPow, inner_sub_left,
          inner_siteBasisVec, inner_siteBasisVec, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁_ne), sub_zero, mul_one, map_smul,
          SymmetricFock.annihilSector_symPow, inner_siteBasisVec,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, smul_smul]; push_cast; rfl
      have hB_ne : B ψ_loc ≠ 0 := by
        rw [hB_apply]; refine smul_ne_zero (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')) fun hs0 ↦ ?_
        have hn : ‖SymmetricFock.symPow m (siteBasisVec d L 0)‖ = 1 := by simp
        rw [hs0, norm_zero] at hn; norm_num at hn
      change 0 < (⟪ψ_loc, (B.adjoint ∘L B) ψ_loc⟫_ℂ).re
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
    have hsum_ge : (⟪ψ_loc, interactionPairSector d L (m + 2) 0 k₁ ψ_loc⟫_ℂ).re ≤
        (⟪ψ_loc, (∑ p ∈ nearestNeighborPairs d L,
          interactionPairSector d L (m + 2) p.1 p.2) ψ_loc⟫_ℂ).re := by
      rw [sum_apply, inner_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ hp₀_mem]
      linarith [Finset.sum_nonneg fun p (_ : p ∈ (nearestNeighborPairs d L).erase (0, k₁)) ↦
        re_inner_nonneg_of_clm_nonneg (interactionPairSector_nonneg d L (m + 2) p.1 p.2) ψ_loc]
    have hint_pos : 0 < (⟪ψ_loc, interactionHamiltonianSector d L (m + 2) g ψ_loc⟫_ℂ).re := by
      rw [interactionHamiltonianSector_def, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
      exact mul_pos hg (lt_of_lt_of_le hpair_pos hsum_ge)
    rw [h0, zero_apply, inner_zero_right, Complex.zero_re] at hint_pos; exact lt_irrefl 0 hint_pos
  exact ⟨hkin_ne, hint_ne, ψ_exc, hψ_norm, hψ_orth, hham_pos⟩
end Papers.arxiv_2106_00863
end
