module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.SelfTestingDefs
public import PaperLib.Analysis.CStarAlgebra.PureState

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Synchronous Correlations, Gowers–Hatami, Local Dilation Reductions, and GNS

Formalizes synchronous-strategy structural lemmas, approximate traciality, finite-group
Gowers–Hatami, local `ε`-dilation transitivity, full-Schmidt-rank reduction, and abstract GNS from
Sections 1, 3, 4, and Appendix A of Mančinska, Prakash, and Schafhauser (`arXiv:2103.01729v1`).

## Main declarations & source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`:
- `§1` Thm 1.1 (L113–115): `IsApproxGroupRep`, `gowers_hatami_finite_group`.
- `§3` Lem 3.5 (L215–223): `approx_vectors_of_correlationL1Dist`.
- `§3` Cor 3.6 (L256–269): `synchronous_proj_strat`,
  `synchronous_proj_strat_mul_eq`.
- `§3` Lem 3.7 (L271–279): `stateTrace_comm_sub_le`,
  `stateTrace_comm_sub_le_right`, `stateTrace_comm_sub_le_adjoin`,
  `stateTrace_comm_sub_le_right_adjoin`.
- `§3` Remark 3.8 (L293–295): `remark38_counterexample` (counterexample at
  `(n, k, δ) = (1, 2, 1/4)`), plus sharp repaired `2 (k - 1) δ` bounds
  `approx_vectors_of_offDiag_le`, `stateTrace_comm_sub_le_of_offDiag_le`,
  `stateTrace_comm_sub_le_of_offDiag_le_right` (see `README.md#formalization-notes`).
- `§4` Lem 4.7 (L338–340): `isLocalEpsDilation_trans`,
  `isLocalDilation_trans`.
- `§4` Lem 4.8 (L364–366): `supportLeft_invariant`,
  `supportRight_invariant`, `supportLeft_invariant_clm`, `supportRight_invariant_clm`.
- `§4` Lem 4.9 (L375–377): `exists_fullSchmidtRank_localDilation`.
- App. A Thm A.1 (L909–911): `gns_abstract_cstar_embedding`.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped TensorProduct

namespace Papers.arxiv_2103_01729
open InnerProductSpace

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "swapMid[" dA ", " kA ", " dB ", " kB "]" =>
  tensorSwapMid ℂ^[dA] ℂ^[kA] ℂ^[dB] ℂ^[kB]
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section GowersHatami

/-- **Vidick `(ε, σ)`-approximate group representation** (`§1`, Theorem 1.1):
`|G|⁻² ∑_{a, b ∈ G} ‖f(a b) - f(a) f(b)‖_σ² ≤ ε`. -/
def IsApproxGroupRep {G : Type*} [Group G] [Fintype G] {d : ℕ} (ε : ℝ) (σ : Mat[d, d])
    (f : G → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ((Fintype.card G : ℝ) ^ 2)⁻¹ *
      ∑ a : G, ∑ b : G,
        stateSeminorm σ
          ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ^ 2 ≤ ε

theorem isApproxGroupRep_def {G : Type*} [Group G] [Fintype G] {d : ℕ} (ε : ℝ) (σ : Mat[d, d])
    (f : G → Matrix.unitaryGroup (Fin d) ℂ) :
    IsApproxGroupRep ε σ f =
      (((Fintype.card G : ℝ) ^ 2)⁻¹ *
        ∑ a : G, ∑ b : G,
          stateSeminorm σ
            ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ^ 2 ≤ ε) :=
  by rfl

@[simp, grind =] theorem isApproxGroupRep_iff {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ε : ℝ} {σ : Mat[d, d]} {f : G → Matrix.unitaryGroup (Fin d) ℂ} :
    IsApproxGroupRep ε σ f ↔
      ((Fintype.card G : ℝ) ^ 2)⁻¹ *
        ∑ a : G, ∑ b : G,
          stateSeminorm σ
            ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ^ 2 ≤ ε :=
  by exact Iff.rfl

theorem isApproxGroupRep_of_forall_sq_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ε : ℝ} {σ : Mat[d, d]} {f : G → Matrix.unitaryGroup (Fin d) ℂ}
    (h : ∀ a b : G, stateSeminorm σ
      ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ^ 2 ≤ ε) :
    IsApproxGroupRep ε σ f := by
  rw [isApproxGroupRep_iff]
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ a : G, ∑ b : G, stateSeminorm σ
      ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ^ 2) ≤
      ((Fintype.card G : ℝ) ^ 2) * ε :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h a b).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc])
  exact ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne'), one_mul]))

theorem isApproxGroupRep_of_forall_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {δ : ℝ} {σ : Mat[d, d]} {f : G → Matrix.unitaryGroup (Fin d) ℂ}
    (h : ∀ a b : G, stateSeminorm σ
      ((f (a * b) : Mat[d, d]) - (f a : Mat[d, d]) * (f b : Mat[d, d])) ≤ δ) :
    IsApproxGroupRep (δ ^ 2) σ f :=
  isApproxGroupRep_of_forall_sq_le fun a b ↦ pow_le_pow_left₀ (stateSeminorm_nonneg _ _) (h a b) 2

private def permUnitary {D : ℕ} : Equiv.Perm (Fin D) →* Matrix.unitaryGroup (Fin D) ℂ where
  toFun π := ⟨Matrix.of fun r s ↦ if r = π s then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]; ext r t
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π⁻¹ r)]
    · simp [apply_ite star, eq_comm]
    · intro s _ hs; simp [show r ≠ π s from fun h ↦ hs (by simp [h])]
    · simp⟩
  map_one' := by ext r s; by_cases h : r = s <;> simp [h]
  map_mul' π₁ π₂ := by
    ext r t; simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul,
      Function.comp_apply]
    rw [Finset.sum_eq_single (π₂ t)]
    · by_cases h : r = π₁ (π₂ t) <;> simp [h]
    · intro s _ hs; simp [hs]
    · simp

/-- **Theorem 1.1 (Gowers–Hatami for finite groups)**: every `(ε, σ)`-approx.
unitary representation `f : G → 𝒰_d` dilates via an isometry `V : Mat[D, d]` (`D ≥ d`) to an exact
unitary representation `g : G →* 𝒰_D` within `|G| √ε` in `‖·‖_σ`. -/
theorem gowers_hatami_finite_group {G : Type*} [Group G] [Fintype G] {d : ℕ}
    {ε : ℝ} {σ : Mat[d, d]} {f : G → Matrix.unitaryGroup (Fin d) ℂ}
    (hε : 0 < ε) (hσ : IsDensityMatrix σ) (hf : IsApproxGroupRep ε σ f) :
    ∃ (D : ℕ) (_ : d ≤ D) (V : Mat[D, d]) (g : G →* Matrix.unitaryGroup (Fin D) ℂ),
      Vᴴ * V = 1 ∧
        ∀ a : G, stateSeminorm σ ((f a : Mat[d, d]) - Vᴴ * (g a : Mat[D, D]) * V) ≤
          (Fintype.card G : ℝ) * Real.sqrt ε := by
  classical
  let nCard := Fintype.card G; let D := nCard * d
  let e : G × Fin d ≃ Fin D :=
    ((Fintype.equivFin G).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
  let nR : ℝ := (nCard : ℝ); have hnR_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  let cR : ℝ := (Real.sqrt nR)⁻¹; let cC : ℂ := (cR : ℂ)
  have hcC_star : star cC = cC := Complex.conj_ofReal cR
  have hcC_sq : cC * cC = ((nR⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal
      (by dsimp only [cR]; rw [← mul_inv, Real.mul_self_sqrt hnR_pos.le])
  let fa : G → Mat[d, d] := fun b ↦ (f b : Mat[d, d])
  let V : Mat[D, d] := Matrix.of fun r i ↦ cC * fa (e.symm r).1 (e.symm r).2 i
  let σPerm : G →* Equiv.Perm (Fin D) :=
    { toFun := fun a ↦ e.symm.trans (((Equiv.mulRight a⁻¹).prodCongr (Equiv.refl _)).trans e)
      map_one' := Equiv.Perm.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ Equiv.Perm.ext fun _ ↦ by simp [Prod.map, mul_inv_rev] }
  let g : G →* Matrix.unitaryGroup (Fin D) ℂ := permUnitary.comp σPerm
  have hVM : ∀ (b : G) (M : Mat[d, d]) (j i : Fin d),
      (∑ k : Fin d, (Vᴴ) j (e (b, k)) * (cC * M k i)) =
        ((nR⁻¹ : ℝ) : ℂ) * ((fa b)ᴴ * M) j i := fun b M j i ↦ by
    calc (∑ k : Fin d, (Vᴴ) j (e (b, k)) * (cC * M k i))
        = ∑ k : Fin d, cC * cC * (star (fa b k j) * M k i) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, e.symm_apply_apply,
              star_mul, hcC_star]; ring
      _ = ((nR⁻¹ : ℝ) : ℂ) * ((fa b)ᴴ * M) j i := by
          rw [← Finset.mul_sum, hcC_sq, Matrix.mul_apply]; rfl
  have hunitL : ∀ b : G, (fa b)ᴴ * fa b = 1 := fun b ↦ by
    simpa [fa, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (f b).2
  have hV_isom : Vᴴ * V = 1 := by
    ext i j; rw [Matrix.mul_apply, (Equiv.sum_comp e (fun r ↦ (Vᴴ) i r * V r j)).symm,
      Fintype.sum_prod_type]
    have hterm : ∀ b : G, (∑ k : Fin d, (Vᴴ) i (e (b, k)) * V (e (b, k)) j) =
        ((nR⁻¹ : ℝ) : ℂ) * (1 : Mat[d, d]) i j := fun b ↦ by
      simp_rw [show ∀ k : Fin d, V (e (b, k)) j = cC * fa b k j from fun k ↦ by
        simp [V, e.symm_apply_apply], hVM b (fa b) i j, hunitL b]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hmul : (nCard : ℂ) * ((nR⁻¹ : ℝ) : ℂ) = 1 := by
      rw [show (nCard : ℂ) = ((nR : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hnR_pos.ne', Complex.ofReal_one]
    change ((nCard : ℂ) * ((nR⁻¹ : ℝ) : ℂ)) * (1 : Mat[d, d]) i j = (1 : Mat[d, d]) i j
    rw [hmul, one_mul]
  have hV_conj : ∀ a : G, Vᴴ * (g a : Mat[D, D]) * V =
      ((nR⁻¹ : ℝ) : ℂ) • ∑ b : G, (fa b)ᴴ * fa (b * a) := fun a ↦ by
    have hgV : ∀ b : G, ∀ k i : Fin d,
        ((g a : Mat[D, D]) * V) (e (b, k)) i = cC * fa (b * a) k i := fun b k i ↦ by
      rw [Matrix.mul_apply]
      have hg_apply : ∀ s : Fin D, (g a : Mat[D, D]) (e (b, k)) s =
          if e (b * a, k) = s then 1 else 0 := fun s ↦ by
        change (if e (b, k) = σPerm a s then 1 else 0) = _
        have h1 : σPerm a (e (b * a, k)) = e (b, k) := by
          simp [σPerm, Equiv.coe_mulRight, mul_assoc]
        simp only [show e (b, k) = σPerm a s ↔ e (b * a, k) = s from
          ⟨fun h ↦ (σPerm a).injective (h.symm.trans h1.symm).symm, fun h ↦ by rw [← h, h1]⟩]
      simp_rw [hg_apply]
      rw [Finset.sum_eq_single (e (b * a, k)) (fun s _ hs ↦ by simp [Ne.symm hs]) (by simp)]
      simp [V, e.symm_apply_apply]
    ext j i; rw [Matrix.mul_assoc, Matrix.mul_apply,
      (Equiv.sum_comp e (fun r ↦ (Vᴴ) j r * ((g a : Mat[D, D]) * V) r i)).symm,
      Fintype.sum_prod_type]
    simp_rw [hgV, hVM _ _ j i, ← Finset.mul_sum]; simp [Matrix.sum_apply]
  refine ⟨D, Nat.le_mul_of_pos_left d Fintype.card_pos, V, g, hV_isom, fun a ↦ ?_⟩
  rw [hV_conj a]
  have hid_sum : fa a = ((nR⁻¹ : ℝ) : ℂ) • ∑ _b : G, fa a := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      ← Complex.ofReal_natCast, show (Fintype.card G : ℝ) = nR from rfl, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hnR_pos.ne', Complex.ofReal_one, one_smul]
  have hdiff : fa a - ((nR⁻¹ : ℝ) : ℂ) • ∑ b : G, (fa b)ᴴ * fa (b * a) =
      ((nR⁻¹ : ℝ) : ℂ) • ∑ b : G, (fa b)ᴴ * (fa b * fa a - fa (b * a)) := by
    conv_lhs => rw [hid_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (((nR⁻¹ : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun b _ ↦ by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hunitL b, Matrix.one_mul])
  have hσ_psd : σ.PosSemidef := (isDensityMatrix_iff.mp hσ).1
  let err : G → ℝ := fun b ↦ stateSeminorm σ (fa (b * a) - fa b * fa a)
  have htri : stateSeminorm σ (fa a - ((nR⁻¹ : ℝ) : ℂ) • ∑ b : G, (fa b)ᴴ * fa (b * a)) ≤
      nR⁻¹ * ∑ b : G, err b := by
    rw [hdiff, stateSeminorm_smul hσ_psd, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnR_pos.le)]
    refine mul_le_mul_of_nonneg_left ((stateSeminorm_finset_sum_le hσ_psd Finset.univ _).trans
      (Finset.sum_le_sum fun b _ ↦ ?_)) (inv_nonneg.mpr hnR_pos.le)
    have hunitH : ((fa b)ᴴ)ᴴ * (fa b)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      simpa [fa, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (f b).2
    rw [stateSeminorm_unitary_mul σ (fa b)ᴴ _ hunitH, ← stateSeminorm_neg σ, neg_sub]
  have hcs : (∑ b : G, err b) ^ 2 ≤ nR * ∑ b : G, err b ^ 2 := by
    simpa [nR] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G ↦ (1 : ℝ)) err
  have hsq_sum : ∑ b : G, err b ^ 2 ≤ nR ^ 2 * ε := by
    have h1 : (∑ b : G, err b ^ 2) ≤
        ∑ b : G, ∑ c : G, stateSeminorm σ (fa (b * c) - fa b * fa c) ^ 2 :=
      Finset.sum_le_sum fun b _ ↦ Finset.single_le_sum
        (f := fun c ↦ stateSeminorm σ (fa (b * c) - fa b * fa c) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have h3 := mul_le_mul_of_nonneg_left (hf : ((nR ^ 2)⁻¹ : ℝ) * _ ≤ ε) (sq_nonneg nR)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnR_pos.ne'), one_mul] at h3
    exact h1.trans h3
  have hsq_le : (nR⁻¹ * ∑ b : G, err b) ^ 2 ≤ (nR * Real.sqrt ε) ^ 2 := calc
    (nR⁻¹ * ∑ b : G, err b) ^ 2 = (nR⁻¹) ^ 2 * (∑ b : G, err b) ^ 2 := mul_pow _ _ _
    _ ≤ (nR⁻¹) ^ 2 * (nR * ∑ b : G, err b ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (nR⁻¹) ^ 2 * (nR * (nR ^ 2 * ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_sum hnR_pos.le) (sq_nonneg _)
    _ = nR * ε := by have hn0 : nR ≠ 0 := hnR_pos.ne'; field_simp [hn0]
    _ ≤ nR ^ 2 * ε :=
        mul_le_mul_of_nonneg_right
          (by nlinarith [(Nat.one_le_cast.mpr Fintype.card_pos : 1 ≤ nR)]) hε.le
    _ = (nR * Real.sqrt ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
  have hlhs_nn : 0 ≤ nR⁻¹ * ∑ b : G, err b :=
    mul_nonneg (inv_nonneg.mpr hnR_pos.le) (Finset.sum_nonneg fun _ _ ↦ stateSeminorm_nonneg _ _)
  exact htri.trans ((sq_le_sq₀ hlhs_nn (mul_nonneg hnR_pos.le (Real.sqrt_nonneg _))).mp hsq_le)

end GowersHatami

section ApproximateSynchronization

private theorem tpL_sub_left {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A₁ A₂ : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.sub_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private theorem tpL_sub_right {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A : HA →L[ℂ] HA) (B₁ B₂ : HB →L[ℂ] HB) :
    tpL A (B₁ - B₂) = tpL A B₁ - tpL A B₂ := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.tmul_sub]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private theorem inner_tensorL_left {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [CompleteSpace HA] [NormedAddCommGroup HB]
    [InnerProductSpace ℂ HB] {A : HA →L[ℂ] HA} (hA : IsSelfAdjoint A) (ψ φ : HA ⊗[ℂ] HB) :
    ⟪tpL A (1 : HB →L[ℂ] HB) ψ, φ⟫_ℂ = ⟪ψ, tpL A (1 : HB →L[ℂ] HB) φ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul _ _ => induction φ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul _ _ =>
      simp only [TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul]
      rw [← hA.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]

private theorem inner_tensorL_right {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [CompleteSpace HB]
    {B : HB →L[ℂ] HB} (hB : IsSelfAdjoint B) (ψ φ : HA ⊗[ℂ] HB) :
    ⟪tpL (1 : HA →L[ℂ] HA) B ψ, φ⟫_ℂ = ⟪ψ, tpL (1 : HA →L[ℂ] HA) B φ⟫_ℂ := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul _ _ => induction φ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul _ _ =>
      simp only [TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul]
      rw [← hB.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hB.adjoint_eq]

private theorem tensorL_left_comp_right {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (A : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) (ψ : HA ⊗[ℂ] HB) :
    tpL A (1 : HB →L[ℂ] HB) (tpL (1 : HA →L[ℂ] HA) B ψ) = tpL A B ψ := by
  rw [← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_one, one_mul]

private theorem tensorL_right_comp_left {HA HB : Type*} [NormedAddCommGroup HA]
    [InnerProductSpace ℂ HA] [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    (A : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) (ψ : HA ⊗[ℂ] HB) :
    tpL (1 : HA →L[ℂ] HA) B (tpL A (1 : HB →L[ℂ] HB) ψ) = tpL A B ψ := by
  rw [← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, one_mul, mul_one]

private theorem tpL_comp_left {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A₁ A₂ : HA →L[ℂ] HA) (ψ : HA ⊗[ℂ] HB) :
    tpL (A₁.comp A₂) (1 : HB →L[ℂ] HB) ψ =
      tpL A₁ (1 : HB →L[ℂ] HB) (tpL A₂ (1 : HB →L[ℂ] HB) ψ) := by
  nth_rw 1 [← one_mul (1 : HB →L[ℂ] HB), ContinuousLinearMap.mul_def]
  rw [TensorProduct.mapL_comp, ContinuousLinearMap.comp_apply]

private theorem tpL_comp_right {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (B₁ B₂ : HB →L[ℂ] HB) (ψ : HA ⊗[ℂ] HB) :
    tpL (1 : HA →L[ℂ] HA) (B₁.comp B₂) ψ =
      tpL (1 : HA →L[ℂ] HA) B₁ (tpL (1 : HA →L[ℂ] HA) B₂ ψ) := by
  nth_rw 1 [← one_mul (1 : HA →L[ℂ] HA), ContinuousLinearMap.mul_def]
  rw [TensorProduct.mapL_comp, ContinuousLinearMap.comp_apply]

private theorem approx_vectors_core {n k : ℕ} (S : QuantumStrategy n n k k)
    (v : Fin n) (i : Fin k) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, S.correlation v v i j) +
        (∑ j ∈ Finset.univ.erase i, S.correlation v v j i) ∧
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, S.correlation v v i j) ∧
    ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, S.correlation v v j i) := by
  have hmA : S.marginalA v i =
      S.correlation v v i i + ∑ j ∈ Finset.univ.erase i, S.correlation v v i j := by
    rw [S.marginalA_eq_sum v v i,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ S.correlation v v i j) (Finset.mem_univ i)]
  have hmB : S.marginalB v i =
      S.correlation v v i i + ∑ j ∈ Finset.univ.erase i, S.correlation v v j i := by
    rw [S.marginalB_eq_sum v v i,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ S.correlation v v j i) (Finset.mem_univ i)]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
      inner_tensorL_left (S.isPositive_measA v i).isSelfAdjoint, tensorL_left_comp_right,
      ← S.correlation_apply v v i i]
    linarith [S.norm_sq_tensor_measA_le v i, S.norm_sq_tensor_measB_le v i, hmA, hmB]
  · rw [← sub_apply, ← tpL_sub_right]
    have hpos := (tensorL_isPositive_estimates (S.isPositive_measA v i)
      (S.isPositive_one_sub_measA v i) (S.isPositive_one_sub_measB v i)
      (by simpa using S.isPositive_measB v i) S.state).2
    have hre : (⟪S.state, tpL (S.measA v i) (1 - S.measB v i) S.state⟫_ℂ).re =
        S.marginalA v i - S.correlation v v i i := by
      rw [tpL_sub_right, sub_apply, inner_sub_right, Complex.sub_re,
        S.marginalA_def, S.correlation_apply]
    linarith [hpos, hre, hmA]
  · rw [← sub_apply, ← tpL_sub_left]
    have hpos := (tensorL_isPositive_estimates (S.isPositive_one_sub_measA v i)
      (by simpa using S.isPositive_measA v i) (S.isPositive_measB v i)
      (S.isPositive_one_sub_measB v i) S.state).2
    have hre : (⟪S.state, tpL (1 - S.measA v i) (S.measB v i) S.state⟫_ℂ).re =
        S.marginalB v i - S.correlation v v i i := by
      rw [tpL_sub_left, sub_apply, inner_sub_right, Complex.sub_re,
        S.marginalB_def, S.correlation_apply]
    linarith [hpos, hre, hmB]

theorem stateSeminorm_measA_sub_sq_eq {nA nB kA kB : ℕ} (S : QuantumStrategy nA nB kA kB)
    (v : Fin nA) (i : Fin kA) :
    stateSeminorm (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) =
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ := by
  rw [← clmToMatrix_pow, ← clmToMatrix_sub, stateSeminorm_reducedDensityLeft_clm,
    tpL_sub_left, sub_apply]

theorem stateSeminorm_measB_sub_sq_eq {nA nB kA kB : ℕ} (S : QuantumStrategy nA nB kA kB)
    (w : Fin nB) (j : Fin kB) :
    stateSeminorm (reducedDensityRight S.state)
        (clmToMatrix (S.measB w j) - clmToMatrix (S.measB w j) ^ 2) =
      ‖tpL idCLM[S.dimA] (S.measB w j) S.state -
        tpL idCLM[S.dimA] (S.measB w j ^ 2) S.state‖ := by
  rw [← clmToMatrix_pow, ← clmToMatrix_sub, stateSeminorm_reducedDensityRight_clm,
    tpL_sub_right, sub_apply]

private theorem norm_sub_apply_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) (a c : E) : ‖a - T a‖ ≤ ‖a - T c‖ + ‖a - c‖ := by
  rw [show a - T a = (a - T c) + T (c - a) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_); rw [norm_sub_rev a c]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _))

private theorem approx_vectors_of_offDiag_sums {n k : ℕ} {S : QuantumStrategy n n k k}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (v : Fin n) (i : Fin k)
    (h1 : (∑ j ∈ Finset.univ.erase i, S.correlation v v i j) +
      (∑ j ∈ Finset.univ.erase i, S.correlation v v j i) ≤ ε₁)
    (hA : ∑ j ∈ Finset.univ.erase i, S.correlation v v i j ≤ ε₂)
    (hB : ∑ j ∈ Finset.univ.erase i, S.correlation v v j i ≤ ε₂) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ Real.sqrt ε₁ ∧
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt ε₂ ∧
    ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt ε₂ ∧
    (stateSeminorm (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) =
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ∧
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ≤ Real.sqrt ε₂ + Real.sqrt ε₁) ∧
    (stateSeminorm (reducedDensityRight S.state)
        (clmToMatrix (S.measB v i) - clmToMatrix (S.measB v i) ^ 2) =
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ∧
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ≤ Real.sqrt ε₂ + Real.sqrt ε₁) := by
  obtain ⟨ha_sq, hb_sq, hc_sq⟩ := approx_vectors_core S v i
  have hsq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y → x ≤ Real.sqrt y := fun hx hy h ↦
    (sq_le_sq₀ hx (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hy]; exact h)
  have ha := hsq (norm_nonneg _) hε₁ (ha_sq.trans h1)
  have hb := hsq (norm_nonneg _) hε₂ (hb_sq.trans hA)
  have hc := hsq (norm_nonneg _) hε₂ (hc_sq.trans hB)
  have hA_le := norm_sub_apply_le_add
    ((norm_tensorL_one_right_le _).trans (S.norm_measA_le_one v i))
    (tpL (S.measA v i) idCLM[S.dimB] S.state) (tpL idCLM[S.dimA] (S.measB v i) S.state)
  rw [← tpL_comp_left, ← ContinuousLinearMap.mul_def, ← sq, tensorL_left_comp_right] at hA_le
  have hB_le := norm_sub_apply_le_add
    ((norm_tensorL_one_left_le _).trans (S.norm_measB_le_one v i))
    (tpL idCLM[S.dimA] (S.measB v i) S.state) (tpL (S.measA v i) idCLM[S.dimB] S.state)
  rw [← tpL_comp_right, ← ContinuousLinearMap.mul_def, ← sq, tensorL_right_comp_left] at hB_le
  exact ⟨ha, hb, hc,
    ⟨stateSeminorm_measA_sub_sq_eq S v i, hA_le.trans (add_le_add hb ha)⟩,
    ⟨stateSeminorm_measB_sub_sq_eq S v i,
      hB_le.trans (add_le_add hc (by rw [norm_sub_rev]; exact ha))⟩⟩

/-- **Lemma 3.5**: any quantum strategy `S` within `δ` in `ℓ¹`
distance from a synchronous quantum correlation satisfies the five approximate-synchronization and
approximate-projection estimates (a)–(e). -/
theorem approx_vectors_of_correlationL1Dist {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ)
    (v : Fin n) (i : Fin k) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ Real.sqrt δ ∧
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt δ ∧
    ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt δ ∧
    (stateSeminorm (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) =
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ∧
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ≤ 2 * Real.sqrt δ) ∧
    (stateSeminorm (reducedDensityRight S.state)
        (clmToMatrix (S.measB v i) - clmToMatrix (S.measB v i) ^ 2) =
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ∧
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ≤ 2 * Real.sqrt δ) := by
  have hsyn : IsSynchronousCorrelation q_tilde := (mem_synchronousQuantumCorrelations_iff.mp hq).2
  let sumA := ∑ j ∈ Finset.univ.erase i, S.correlation v v i j
  let sumB := ∑ j ∈ Finset.univ.erase i, S.correlation v v j i
  let g : Fin k → Fin k → ℝ := fun a b ↦ |S.correlation v v a b - q_tilde v v a b|
  have hsum_le : sumA + sumB ≤ δ := by
    have hA_eq : sumA = ∑ j ∈ Finset.univ.erase i, g i j := Finset.sum_congr rfl fun j hj ↦ by
      change S.correlation v v i j = |S.correlation v v i j - q_tilde v v i j|
      rw [isSynchronousCorrelation_iff.mp hsyn v i j (Finset.ne_of_mem_erase hj).symm,
        sub_zero, abs_of_nonneg (S.correlation_nonneg v v i j)]
    have hB_eq : sumB = ∑ j ∈ Finset.univ.erase i, g j i := Finset.sum_congr rfl fun j hj ↦ by
      change S.correlation v v j i = |S.correlation v v j i - q_tilde v v j i|
      rw [isSynchronousCorrelation_iff.mp hsyn v j i (Finset.ne_of_mem_erase hj),
        sub_zero, abs_of_nonneg (S.correlation_nonneg v v j i)]
    calc sumA + sumB
        ≤ (∑ b : Fin k, g i b) + ∑ a ∈ Finset.univ.erase i, ∑ b : Fin k, g a b :=
          add_le_add (hA_eq ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
            (hB_eq ▸ Finset.sum_le_sum fun a _ ↦
              Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      _ = ∑ a : Fin k, ∑ b : Fin k, g a b :=
          Finset.add_sum_erase _ (fun a ↦ ∑ b : Fin k, g a b) (Finset.mem_univ i)
      _ ≤ δ := (sum_double_le_correlationL1Dist S.correlation q_tilde v v).trans hdist
  have hA_nn : 0 ≤ sumA := Finset.sum_nonneg fun _ _ ↦ S.correlation_nonneg v v _ _
  have hB_nn : 0 ≤ sumB := Finset.sum_nonneg fun _ _ ↦ S.correlation_nonneg v v _ _
  have h := approx_vectors_of_offDiag_sums (ε₁ := δ) (ε₂ := δ) hδ hδ v i hsum_le
    (by linarith [hsum_le, hB_nn]) (by linarith [hsum_le, hA_nn])
  exact ⟨h.1, h.2.1, h.2.2.1,
    ⟨h.2.2.2.1.1, (two_mul (Real.sqrt δ)).symm ▸ h.2.2.2.1.2⟩,
    ⟨h.2.2.2.2.1, (two_mul (Real.sqrt δ)).symm ▸ h.2.2.2.2.2⟩⟩

theorem approx_vectors_sync_le {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ) (v : Fin n) (i : Fin k) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
      tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ Real.sqrt δ :=
  (approx_vectors_of_correlationL1Dist hq hδ hdist v i).1

theorem stateSeminorm_measA_sub_sq_le {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ) (v : Fin n) (i : Fin k) :
    stateSeminorm (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) ≤ 2 * Real.sqrt δ :=
  let ⟨heq, hle⟩ := (approx_vectors_of_correlationL1Dist hq hδ hdist v i).2.2.2.1
  heq ▸ hle

theorem stateSeminorm_measB_sub_sq_le {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ) (v : Fin n) (i : Fin k) :
    stateSeminorm (reducedDensityRight S.state)
        (clmToMatrix (S.measB v i) - clmToMatrix (S.measB v i) ^ 2) ≤ 2 * Real.sqrt δ :=
  let ⟨heq, hle⟩ := (approx_vectors_of_correlationL1Dist hq hδ hdist v i).2.2.2.2
  heq ▸ hle

end ApproximateSynchronization

section SynchronousProjections

private theorem isStarProjection_of_stateSeminorm_sq_zero {d : ℕ} {ρ : Mat[d, d]}
    (hdef : ∀ A : Mat[d, d], stateSeminorm ρ A = 0 → A = 0)
    {M : ℂ^[d] →L[ℂ] ℂ^[d]} (hM : M.IsPositive)
    (h0 : stateSeminorm ρ (clmToMatrix M - clmToMatrix M ^ 2) = 0) : IsStarProjection M := by
  rw [isStarProjection_iff, IsIdempotentElem, ← sq]
  refine ⟨(sub_eq_zero.mp ?_).symm, hM.isSelfAdjoint⟩
  rw [← matrixToCLM_clmToMatrix (M - M ^ 2), clmToMatrix_sub, clmToMatrix_pow, hdef _ h0,
    matrixToCLM_zero]

/-- **Corollary 3.6**: a strategy inducing a synchronous correlation
interchanges Alice's and Bob's measurements on `ψ` and acts as a PVM on the state; when `ψ` has
full Schmidt rank `r = dimA = dimB`, every `E_{v,i}` and `F_{w,j}` is a projection and
`F_{v,i} = Dᵀ E_{v,i}ᵀ (D⁻¹)ᵀ`. -/
theorem synchronous_proj_strat {n k : ℕ} {S : QuantumStrategy n n k k}
    (hsyn : IsSynchronousCorrelation S.correlation) :
    (∀ v i, tpL (S.measA v i) idCLM[S.dimB] S.state =
        tpL idCLM[S.dimA] (S.measB v i) S.state) ∧
    (∀ v i, tpL (S.measA v i) idCLM[S.dimB] S.state =
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state) ∧
    (∀ v i, tpL idCLM[S.dimA] (S.measB v i) S.state =
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state) ∧
    (IsFullSchmidtRank S.state →
      ∃ (hdim : S.dimA = S.dimB),
        (∀ v i, IsStarProjection (S.measA v i)) ∧
        (∀ w j, IsStarProjection (S.measB w j)) ∧
        let D : Mat[S.dimA, S.dimA] :=
          (opVec S.dimA S.dimA).symm
            (cast (congrArg (fun d ↦ ℂ^[S.dimA] ⊗[ℂ] ℂ^[d]) hdim.symm) S.state)
        IsUnit D ∧
          ∀ v i,
            clmToMatrix (S.measB v i) =
              cast (congrArg (fun d ↦ Mat[d, d]) hdim)
                (Dᵀ * (clmToMatrix (S.measA v i))ᵀ * (D⁻¹)ᵀ)) := by
  have hq : S.correlation ∈ SynchronousQuantumCorrelations n k :=
    mem_synchronousQuantumCorrelations_iff.mpr ⟨mem_quantumCorrelations_iff.mpr ⟨S, rfl⟩, hsyn⟩
  have hmem := fun v i ↦
    approx_vectors_of_correlationL1Dist hq le_rfl (correlationL1Dist_self S.correlation).le v i
  have ha := fun v i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (Real.sqrt_zero ▸ (hmem v i).1))
  have hb := fun v i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa only [Real.sqrt_zero, mul_zero] using (hmem v i).2.2.2.1.2))
  have hc := fun v i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa only [Real.sqrt_zero, mul_zero] using (hmem v i).2.2.2.2.2))
  refine ⟨ha, hb, hc, fun hfull ↦ ?_⟩
  have hdim : S.dimA = S.dimB := (isFullSchmidtRank_def S.state ▸ hfull).1
  have hdef := (stateSeminorm_reducedDensity_definiteness_iff_isFullSchmidtRank S.state).mpr hfull
  refine ⟨hdim,
    fun v i ↦ isStarProjection_of_stateSeminorm_sq_zero hdef.1 (S.isPositive_measA v i)
      (by rw [stateSeminorm_measA_sub_sq_eq S v i, hb v i, sub_self, norm_zero]),
    fun w j ↦ isStarProjection_of_stateSeminorm_sq_zero hdef.2 (S.isPositive_measB w j)
      (by rw [stateSeminorm_measB_sub_sq_eq S w j, hc w j, sub_self, norm_zero]), ?_⟩
  rcases S with ⟨dA, dB, ψ, hψn, measA, measB, hmA, hmB, hsA, hsB⟩
  dsimp only at hdim ha hfull; subst hdim; dsimp only [cast_eq]
  set D : Mat[dA, dA] := (opVec dA dA).symm ψ
  have hD_unit : IsUnit D := (isFullSchmidtRank_iff_isUnit ψ).mp hfull
  refine ⟨hD_unit, fun v i ↦ ?_⟩
  have hvec : tpL (measA v i) idCLM[dA] ψ = tpL idCLM[dA] (measB v i) ψ := ha v i
  rw [← (opVec dA dA).apply_symm_apply ψ, ← matrixToCLM_clmToMatrix (measA v i),
    ← matrixToCLM_clmToMatrix (measB v i), ← matrixToCLM_one dA, vec_tensor_eq, vec_tensor_eq,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at hvec
  have htr : Dᵀ * (clmToMatrix (measA v i))ᵀ = clmToMatrix (measB v i) * Dᵀ := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose ((opVec dA dA).injective hvec)
  calc clmToMatrix (measB v i)
      = clmToMatrix (measB v i) * (Dᵀ * (D⁻¹)ᵀ) := by
        rw [← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit),
          Matrix.transpose_one, Matrix.mul_one]
    _ = (Dᵀ * (clmToMatrix (measA v i))ᵀ) * (D⁻¹)ᵀ := by rw [← Matrix.mul_assoc, htr]

theorem synchronous_proj_strat_mul_eq {n k : ℕ} {S : QuantumStrategy n n k k}
    (hsyn : IsSynchronousCorrelation S.correlation) (v : Fin n) (i : Fin k) :
    clmToMatrix (S.measA v i) * (opVec S.dimA S.dimB).symm S.state =
      (opVec S.dimA S.dimB).symm S.state * (clmToMatrix (S.measB v i))ᵀ := by
  have hvec := (synchronous_proj_strat hsyn).1 v i
  rw [← (opVec S.dimA S.dimB).apply_symm_apply S.state,
    ← matrixToCLM_clmToMatrix (S.measA v i), ← matrixToCLM_clmToMatrix (S.measB v i),
    ← matrixToCLM_one S.dimA, ← matrixToCLM_one S.dimB, vec_tensor_eq, vec_tensor_eq,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at hvec
  exact (opVec S.dimA S.dimB).injective hvec

end SynchronousProjections

section ApproximatelyTracial

private theorem norm_matrixToCLM_mul_le_one {d : ℕ} {A B : Mat[d, d]}
    (hA : ‖matrixToCLM A‖ ≤ 1) (hB : ‖matrixToCLM B‖ ≤ 1) : ‖matrixToCLM (A * B)‖ ≤ 1 := by
  rw [matrixToCLM_mul]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem norm_matrixToCLM_prod_le_one {n k d : ℕ} (m : Fin n × Fin k → ℂ^[d] →L[ℂ] ℂ^[d])
    (hm : ∀ p, ‖m p‖ ≤ 1) (W : List (Fin n × Fin k)) :
    ‖matrixToCLM (W.map fun p ↦ clmToMatrix (m p)).prod‖ ≤ 1 := by
  induction W with
  | nil =>
    rw [List.map_nil, List.prod_nil, matrixToCLM_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | cons p W' ih =>
    rw [List.map_cons, List.prod_cons]
    exact norm_matrixToCLM_mul_le_one (by rw [matrixToCLM_clmToMatrix]; exact hm p) ih

private theorem inner_comm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε : ℝ} {ψ a b : H} {Zop : H →L[ℂ] H} {t₁ t₂ : ℂ} (hψ : ‖ψ‖ = 1) (hZ : ‖Zop‖ ≤ 1)
    (hab : ‖a - b‖ ≤ ε) (h1 : t₁ = ⟪a, Zop ψ⟫_ℂ) (h2 : t₂ = ⟪ψ, Zop a⟫_ℂ)
    (hmid : ⟪b, Zop ψ⟫_ℂ = ⟪ψ, Zop b⟫_ℂ) : ‖t₁ - t₂‖ ≤ 2 * ε := by
  have hz : ‖Zop ψ‖ ≤ 1 := (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hZ (norm_nonneg _)).trans (by simp [hψ]))
  have hd1 : ‖⟪a, Zop ψ⟫_ℂ - ⟪b, Zop ψ⟫_ℂ‖ ≤ ε := by
    rw [← inner_sub_left]; exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul hab hz (norm_nonneg _) ((norm_nonneg _).trans hab)).trans_eq (mul_one ε))
  have hd2 : ‖⟪ψ, Zop b⟫_ℂ - ⟪ψ, Zop a⟫_ℂ‖ ≤ ε := by
    rw [← inner_sub_right, ← map_sub]
    refine (norm_inner_le_norm _ _).trans ?_; rw [hψ, one_mul]; rw [norm_sub_rev] at hab
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hZ hab (norm_nonneg _) zero_le_one)).trans_eq (one_mul ε)
  rw [h1, h2, ← sub_add_sub_cancel _ ⟪b, Zop ψ⟫_ℂ _]; nth_rw 2 [hmid]
  exact (norm_add_le _ _).trans ((add_le_add hd1 hd2).trans_eq (two_mul ε).symm)

private theorem stateTrace_comm_single_left {n k : ℕ} (S : QuantumStrategy n n k k)
    {ε : ℝ} (hε : ∀ v i, ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ ε)
    (v : Fin n) (i : Fin k) {Z : Mat[S.dimA, S.dimA]} (hZ : ‖matrixToCLM Z‖ ≤ 1) :
    ‖stateTrace (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) * Z - Z * clmToMatrix (S.measA v i))‖ ≤ 2 * ε := by
  rw [stateTrace_sub]
  refine inner_comm_sub_le S.norm_state ((norm_tensorL_one_right_le _).trans hZ) (hε v i) ?_ ?_ ?_
  · rw [stateTrace_reducedDensityLeft, matrixToCLM_mul, matrixToCLM_clmToMatrix, tpL_comp_left]
    exact (inner_tensorL_left (S.isPositive_measA v i).isSelfAdjoint _ _).symm
  · rw [stateTrace_reducedDensityLeft, matrixToCLM_mul, matrixToCLM_clmToMatrix, tpL_comp_left]
  · rw [inner_tensorL_right (S.isPositive_measB v i).isSelfAdjoint,
      tensorL_right_comp_left, tensorL_left_comp_right]

private theorem stateTrace_comm_single_right {n k : ℕ} (S : QuantumStrategy n n k k)
    {ε : ℝ} (hε : ∀ v i, ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ ε)
    (v : Fin n) (i : Fin k) {Z : Mat[S.dimB, S.dimB]} (hZ : ‖matrixToCLM Z‖ ≤ 1) :
    ‖stateTrace (reducedDensityRight S.state)
        (clmToMatrix (S.measB v i) * Z - Z * clmToMatrix (S.measB v i))‖ ≤ 2 * ε := by
  rw [stateTrace_sub]
  refine inner_comm_sub_le S.norm_state ((norm_tensorL_one_left_le _).trans hZ)
    (by rw [norm_sub_rev]; exact hε v i) ?_ ?_ ?_
  · rw [stateTrace_reducedDensityRight, matrixToCLM_mul, matrixToCLM_clmToMatrix, tpL_comp_right]
    exact (inner_tensorL_right (S.isPositive_measB v i).isSelfAdjoint _ _).symm
  · rw [stateTrace_reducedDensityRight, matrixToCLM_mul, matrixToCLM_clmToMatrix, tpL_comp_right]
  · rw [inner_tensorL_left (S.isPositive_measA v i).isSelfAdjoint,
      tensorL_left_comp_right, tensorL_right_comp_left]

private theorem stateTrace_word_comm_le {n k d : ℕ} (ρ : Mat[d, d])
    (m : Fin n × Fin k → ℂ^[d] →L[ℂ] ℂ^[d]) (hm : ∀ p, ‖m p‖ ≤ 1)
    {ε : ℝ} (hsingle : ∀ p (Z : Mat[d, d]), ‖matrixToCLM Z‖ ≤ 1 →
      ‖stateTrace ρ (clmToMatrix (m p) * Z - Z * clmToMatrix (m p))‖ ≤ 2 * ε)
    (W : List (Fin n × Fin k)) {X : Mat[d, d]} (hX : ‖matrixToCLM X‖ ≤ 1) :
    let word := (W.map fun p ↦ clmToMatrix (m p)).prod
    ‖stateTrace ρ (word * X - X * word)‖ ≤ 2 * (W.length : ℝ) * ε := by
  induction W generalizing X with
  | nil => simp
  | cons p W' ih =>
    intro word; let Emat := clmToMatrix (m p)
    let word' := (W'.map fun q ↦ clmToMatrix (m q)).prod
    have hsplit : word * X - X * word =
        (Emat * (word' * X) - (word' * X) * Emat) + (word' * (X * Emat) - (X * Emat) * word') :=
      by change (Emat * word') * X - X * (Emat * word') = _; simp only [Matrix.mul_assoc]; abel
    have hW'X := norm_matrixToCLM_mul_le_one (norm_matrixToCLM_prod_le_one m hm W') hX
    have hXE := norm_matrixToCLM_mul_le_one hX (by rw [matrixToCLM_clmToMatrix]; exact hm p)
    have hsum : stateTrace ρ (word * X - X * word) =
        stateTrace ρ (Emat * (word' * X) - (word' * X) * Emat) +
        stateTrace ρ (word' * (X * Emat) - (X * Emat) * word') := by
      rw [hsplit]; simp [stateTrace_def, Matrix.add_mul, Matrix.trace_add]
    rw [hsum, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans
      ((add_le_add (hsingle p (word' * X) hW'X) (ih hXE)).trans_eq (by ring))

private theorem stateTrace_comm_sub_le_of_sync {n k : ℕ} (S : QuantumStrategy n n k k)
    {ε : ℝ} (hε : ∀ v i, ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ ε)
    (W : List (Fin n × Fin k)) {X : Mat[S.dimA, S.dimA]} (hX : ‖matrixToCLM X‖ ≤ 1) :
    let word := (W.map fun p ↦ clmToMatrix (S.measA p.1 p.2)).prod
    ‖stateTrace (reducedDensityLeft S.state) (word * X - X * word)‖ ≤
      2 * (W.length : ℝ) * ε :=
  stateTrace_word_comm_le (reducedDensityLeft S.state) (fun p ↦ S.measA p.1 p.2)
    (fun p ↦ S.norm_measA_le_one p.1 p.2)
    (fun p _ hZ ↦ stateTrace_comm_single_left S hε p.1 p.2 hZ) W hX

private theorem stateTrace_comm_sub_le_right_of_sync {n k : ℕ} (S : QuantumStrategy n n k k)
    {ε : ℝ} (hε : ∀ v i, ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ ε)
    (U : List (Fin n × Fin k)) {Y : Mat[S.dimB, S.dimB]} (hY : ‖matrixToCLM Y‖ ≤ 1) :
    let word := (U.map fun p ↦ clmToMatrix (S.measB p.1 p.2)).prod
    ‖stateTrace (reducedDensityRight S.state) (word * Y - Y * word)‖ ≤
      2 * (U.length : ℝ) * ε :=
  stateTrace_word_comm_le (reducedDensityRight S.state) (fun p ↦ S.measB p.1 p.2)
    (fun p ↦ S.norm_measB_le_one p.1 p.2)
    (fun p _ hZ ↦ stateTrace_comm_single_right S hε p.1 p.2 hZ) U hY

/-- **Lemma 3.7 (Alice side)**: if `S` is within `δ` in `ℓ¹` distance
from a synchronous correlation, then `tr_{ρ_A}(W X - X W)` has norm at most `2 ‖W‖_len √δ` for
any word `W` in `{E_{v,i}}` and operator `X` with `‖matrixToCLM X‖ ≤ 1`. -/
theorem stateTrace_comm_sub_le {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ)
    (W : List (Fin n × Fin k)) {X : Mat[S.dimA, S.dimA]} (hX : ‖matrixToCLM X‖ ≤ 1) :
    let word := (W.map fun p ↦ clmToMatrix (S.measA p.1 p.2)).prod
    ‖stateTrace (reducedDensityLeft S.state) (word * X - X * word)‖ ≤
      2 * (W.length : ℝ) * Real.sqrt δ :=
  stateTrace_comm_sub_le_of_sync S (fun v i ↦ approx_vectors_sync_le hq hδ hdist v i) W hX

/-- **Lemma 3.7 (Bob side)**: symmetric approximate traciality bound
for `tr_{ρ_B}(U Y - Y U)` on Bob's measurement words `U` and `‖matrixToCLM Y‖ ≤ 1`. -/
theorem stateTrace_comm_sub_le_right {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ)
    (U : List (Fin n × Fin k)) {Y : Mat[S.dimB, S.dimB]} (hY : ‖matrixToCLM Y‖ ≤ 1) :
    let word := (U.map fun p ↦ clmToMatrix (S.measB p.1 p.2)).prod
    ‖stateTrace (reducedDensityRight S.state) (word * Y - Y * word)‖ ≤
      2 * (U.length : ℝ) * Real.sqrt δ :=
  stateTrace_comm_sub_le_right_of_sync S (fun v i ↦ approx_vectors_sync_le hq hδ hdist v i) U hY

/-- Specialization of `stateTrace_comm_sub_le` to elements `X` of the `⋆`-subalgebra generated
by Alice's measurement operators `{E_{v,i}}`. -/
theorem stateTrace_comm_sub_le_adjoin {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ) (W : List (Fin n × Fin k))
    (X : StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin k ↦ clmToMatrix (S.measA p.1 p.2)))
    (hX : ‖matrixToCLM (X : Mat[S.dimA, S.dimA])‖ ≤ 1) :
    let word := (W.map fun p ↦ clmToMatrix (S.measA p.1 p.2)).prod
    ‖stateTrace (reducedDensityLeft S.state)
        (word * (X : Mat[S.dimA, S.dimA]) - (X : Mat[S.dimA, S.dimA]) * word)‖ ≤
      2 * (W.length : ℝ) * Real.sqrt δ :=
  stateTrace_comm_sub_le hq hδ hdist W hX

/-- Specialization of `stateTrace_comm_sub_le_right` to elements `Y` of the `⋆`-subalgebra
generated by Bob's measurement operators `{F_{w,j}}`. -/
theorem stateTrace_comm_sub_le_right_adjoin {n k : ℕ} {S : QuantumStrategy n n k k}
    {q_tilde : Corr[n, n, k, k]} {δ : ℝ} (hq : q_tilde ∈ SynchronousQuantumCorrelations n k)
    (hδ : 0 ≤ δ) (hdist : correlationL1Dist S.correlation q_tilde ≤ δ) (U : List (Fin n × Fin k))
    (Y : StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin k ↦ clmToMatrix (S.measB p.1 p.2)))
    (hY : ‖matrixToCLM (Y : Mat[S.dimB, S.dimB])‖ ≤ 1) :
    let word := (U.map fun p ↦ clmToMatrix (S.measB p.1 p.2)).prod
    ‖stateTrace (reducedDensityRight S.state)
        (word * (Y : Mat[S.dimB, S.dimB]) - (Y : Mat[S.dimB, S.dimB]) * word)‖ ≤
      2 * (U.length : ℝ) * Real.sqrt δ :=
  stateTrace_comm_sub_le_right hq hδ hdist U hY

end ApproximatelyTracial

section Remark38

private theorem clmToMatrix_rankOne {d : ℕ} (u v : ℂ^[d]) :
    clmToMatrix (InnerProductSpace.rankOne ℂ u v) = Matrix.of fun i j ↦ u i * star (v j) := by
  rw [← clmToMatrix_matrixToCLM (Matrix.of fun i j ↦ u i * star (v j))]; congr 1; ext x i
  simp only [InnerProductSpace.rankOne_apply, matrixToCLM_def,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  rw [← mul_inv, show (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)]

private theorem hadamard_rankOne_sum (e₀ e₁ x : ℂ^[2])
    (hx : x = ⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁) :
    let w₀ : ℂ^[2] := ((Real.sqrt 2 : ℂ)⁻¹) • (e₀ + e₁)
    let w₁ : ℂ^[2] := ((Real.sqrt 2 : ℂ)⁻¹) • (e₀ - e₁)
    (InnerProductSpace.rankOne ℂ w₀ w₀ + InnerProductSpace.rankOne ℂ w₁ w₁) x = x := by
  intro w₀ w₁
  have hw₀ : ⟪w₀, x⟫_ℂ = ((Real.sqrt 2 : ℂ)⁻¹) * (⟪e₀, x⟫_ℂ + ⟪e₁, x⟫_ℂ) := by
    simp only [w₀, inner_smul_left, inner_add_left, map_inv₀, Complex.conj_ofReal, mul_add]
  have hw₁ : ⟪w₁, x⟫_ℂ = ((Real.sqrt 2 : ℂ)⁻¹) * (⟪e₀, x⟫_ℂ - ⟪e₁, x⟫_ℂ) := by
    simp only [w₁, inner_smul_left, inner_sub_left, map_inv₀, Complex.conj_ofReal, mul_sub]
  simp only [add_apply, InnerProductSpace.rankOne_apply, hw₀, hw₁, w₀, w₁, smul_smul,
    mul_right_comm ((Real.sqrt 2 : ℂ)⁻¹), inv_sqrt_two_mul_self]
  conv_rhs => rw [hx]
  simp only [smul_add, smul_sub]; module

/-- **Remark 3.8 counterexample (`§3`, L293–295)**: with `(n, k, δ) = (1, 2, 1/4)`, the maximally
entangled strategy `ψ = φ_2`, `E_0 = |e_0⟩⟨e_0|`, `F_0 = |w_+⟩⟨w_+|` satisfies
`|p(i, j | v, v)| ≤ δ` for all `i ≠ j`, yet `‖(E_0 ⊗ I) ψ - (I ⊗ F_0) ψ‖ = 1 / √2 > 1 / 2 = √δ`.
-/
theorem remark38_counterexample :
    ∃ (n k : ℕ) (_ : 0 < n) (_ : 0 < k) (δ : ℝ) (_ : 0 ≤ δ) (S : QuantumStrategy n n k k),
      (∀ v i j, i ≠ j → |S.correlation v v i j| ≤ δ) ∧
        ∃ v i,
          ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
            tpL idCLM[S.dimA] (S.measB v i) S.state‖ > Real.sqrt δ := by
  let e₀ : ℂ^[2] := eFun[2] 0; let e₁ : ℂ^[2] := eFun[2] 1
  let w₀ : ℂ^[2] := ((Real.sqrt 2 : ℂ)⁻¹) • (e₀ + e₁)
  let w₁ : ℂ^[2] := ((Real.sqrt 2 : ℂ)⁻¹) • (e₀ - e₁)
  let E : Fin 2 → ℂ^[2] →L[ℂ] ℂ^[2] :=
    ![InnerProductSpace.rankOne ℂ e₀ e₀, InnerProductSpace.rankOne ℂ e₁ e₁]
  let F : Fin 2 → ℂ^[2] →L[ℂ] ℂ^[2] :=
    ![InnerProductSpace.rankOne ℂ w₀ w₀, InnerProductSpace.rankOne ℂ w₁ w₁]
  have hsumE : ∑ i : Fin 2, E i = 1 := ContinuousLinearMap.ext fun x ↦ by
    rw [Fin.sum_univ_two, add_apply, one_apply_eq_self]
    have hx := (eFun[2]).sum_repr' x; rw [Fin.sum_univ_two] at hx
    simpa [E, e₀, e₁, InnerProductSpace.rankOne_apply] using hx
  have hsumF : ∑ j : Fin 2, F j = 1 := ContinuousLinearMap.ext fun x ↦ by
    rw [Fin.sum_univ_two, add_apply, one_apply_eq_self]
    have hx := ((eFun[2]).sum_repr' x).symm; rw [Fin.sum_univ_two] at hx
    exact hadamard_rankOne_sum e₀ e₁ x (by simpa [e₀, e₁] using hx)
  let S : QuantumStrategy 1 1 2 2 :=
    { dimA := 2, dimB := 2, state := maxEntangledState 2
      norm_state := norm_maxEntangledState (by norm_num)
      measA := fun _ i ↦ E i, measB := fun _ j ↦ F j
      isPositive_measA := fun _ i ↦ by fin_cases i <;> exact isPositive_rankOne_self _
      isPositive_measB := fun _ j ↦ by fin_cases j <;> exact isPositive_rankOne_self _
      sum_measA := fun _ ↦ hsumE, sum_measB := fun _ ↦ hsumF }
  have hc := inv_sqrt_two_mul_self
  have hE0 : clmToMatrix (E 0) = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [show E 0 = rankOne ℂ e₀ e₀ from rfl, clmToMatrix_rankOne]; ext a b
    fin_cases a <;> fin_cases b <;> simp [e₀, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hE1 : clmToMatrix (E 1) = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [show E 1 = rankOne ℂ e₁ e₁ from rfl, clmToMatrix_rankOne]; ext a b
    fin_cases a <;> fin_cases b <;> simp [e₁, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hF0 : clmToMatrix (F 0) = Matrix.of ![![2⁻¹, 2⁻¹], ![2⁻¹, 2⁻¹]] := by
    rw [show F 0 = rankOne ℂ w₀ w₀ from rfl, clmToMatrix_rankOne]; ext a b
    fin_cases a <;> fin_cases b <;> simp [w₀, e₀, e₁, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hc]
  have hF1 : clmToMatrix (F 1) = Matrix.of ![![2⁻¹, -2⁻¹], ![-2⁻¹, 2⁻¹]] := by
    rw [show F 1 = rankOne ℂ w₁ w₁ from rfl, clmToMatrix_rankOne]; ext a b
    fin_cases a <;> fin_cases b <;> simp [w₁, e₀, e₁, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hc]
  refine ⟨1, 2, by norm_num, by norm_num, 1 / 4, by norm_num, S, ?_, 0, 0, ?_⟩
  · intro v i j hij
    have hcorr : ∀ a b : Fin 2, S.correlation v v a b =
        (1 / 2 : ℝ) * ((clmToMatrix (E a) * (clmToMatrix (F b))ᵀ).trace).re := fun a b ↦ by
      rw [QuantumStrategy.correlation_apply]
      change (⟪maxEntangledState 2, tpL (E a) (F b) (maxEntangledState 2)⟫_ℂ).re = _
      rw [← matrixToCLM_clmToMatrix (E a), ← matrixToCLM_clmToMatrix (F b),
        inner_maxEntangledState_tensor_eq (by norm_num)]; simp
    have h01' : |S.correlation v v 0 1| ≤ 1 / 4 := by
      rw [hcorr 0 1, hE0, hF1]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      simp; norm_num
    have h10' : |S.correlation v v 1 0| ≤ 1 / 4 := by
      rw [hcorr 1 0, hE1, hF0]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      simp; norm_num
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h01' | exact h10'
  · change ‖tpL (E 0) idCLM[2] (maxEntangledState 2) -
        tpL idCLM[2] (F 0) (maxEntangledState 2)‖ > Real.sqrt (1 / 4)
    rw [← matrixToCLM_clmToMatrix (E 0), ← matrixToCLM_clmToMatrix (F 0), ← matrixToCLM_one 2,
      tensor_maxEntangledState_eq, tensor_maxEntangledState_eq, Matrix.transpose_one,
      Matrix.mul_one, Matrix.one_mul, ← smul_sub, ← map_sub, norm_smul, (opVec 2 2).norm_map]
    have hM : clmToMatrix (E 0) - (clmToMatrix (F 0))ᵀ =
        Matrix.of ![![2⁻¹, -2⁻¹], ![-2⁻¹, -2⁻¹]] := by
      rw [hE0, hF0]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
    have hfro : ‖clmToMatrix (E 0) - (clmToMatrix (F 0))ᵀ‖ = 1 := by
      have hsq : ‖clmToMatrix (E 0) - (clmToMatrix (F 0))ᵀ‖ ^ 2 = 1 := by
        rw [← Complex.ofReal_inj, Complex.ofReal_one, Complex.ofReal_pow,
          ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
          Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM]
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, map_ofNat]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (clmToMatrix (E 0) - (clmToMatrix (F 0))ᵀ)])
    rw [hfro, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], gt_iff_lt]
    simp only [Nat.cast_ofNat, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
    rw [one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- **Repaired Lemma 3.5 under off-diagonal bound (`Remark 3.8`)**: assuming
`|p(i, j | v, v)| ≤ δ` for all `i ≠ j` and `v` (`0 ≤ δ`), the sharp bounds hold with
`√(2 (k - 1) δ)` for (a), `√((k - 1) δ)` for (b)/(c), and `(1 + √2) √((k - 1) δ)` for (d)/(e). -/
theorem approx_vectors_of_offDiag_le {n k : ℕ} {S : QuantumStrategy n n k k} {δ : ℝ}
    (hδ : 0 ≤ δ) (hoff : ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → |S.correlation v v i j| ≤ δ)
    (v : Fin n) (i : Fin k) :
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL idCLM[S.dimA] (S.measB v i) S.state‖ ≤ Real.sqrt (2 * ((k : ℝ) - 1) * δ) ∧
    ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt (((k : ℝ) - 1) * δ) ∧
    ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL (S.measA v i) (S.measB v i) S.state‖ ≤ Real.sqrt (((k : ℝ) - 1) * δ) ∧
    (stateSeminorm (reducedDensityLeft S.state)
        (clmToMatrix (S.measA v i) - clmToMatrix (S.measA v i) ^ 2) =
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ∧
      ‖tpL (S.measA v i) idCLM[S.dimB] S.state -
        tpL (S.measA v i ^ 2) idCLM[S.dimB] S.state‖ ≤
        (1 + Real.sqrt 2) * Real.sqrt (((k : ℝ) - 1) * δ)) ∧
    (stateSeminorm (reducedDensityRight S.state)
        (clmToMatrix (S.measB v i) - clmToMatrix (S.measB v i) ^ 2) =
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ∧
      ‖tpL idCLM[S.dimA] (S.measB v i) S.state -
        tpL idCLM[S.dimA] (S.measB v i ^ 2) S.state‖ ≤
        (1 + Real.sqrt 2) * Real.sqrt (((k : ℝ) - 1) * δ)) := by
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt i.pos
  have hk_nn : 0 ≤ ((k : ℝ) - 1) * δ :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1)) hδ
  have hcard : ((Finset.univ.erase i : Finset (Fin k)).card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hk1,
      Nat.cast_one]
  have hsumA : ∑ j ∈ Finset.univ.erase i, S.correlation v v i j ≤ ((k : ℝ) - 1) * δ :=
    (Finset.sum_le_sum fun j hj ↦
      (le_abs_self _).trans (hoff v i j (Finset.ne_of_mem_erase hj).symm)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  have hsumB : ∑ j ∈ Finset.univ.erase i, S.correlation v v j i ≤ ((k : ℝ) - 1) * δ :=
    (Finset.sum_le_sum fun j hj ↦
      (le_abs_self _).trans (hoff v j i (Finset.ne_of_mem_erase hj))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  have hprod : Real.sqrt (((k : ℝ) - 1) * δ) + Real.sqrt (2 * ((k : ℝ) - 1) * δ) =
      (1 + Real.sqrt 2) * Real.sqrt (((k : ℝ) - 1) * δ) := by
    rw [show 2 * ((k : ℝ) - 1) * δ = 2 * (((k : ℝ) - 1) * δ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (((k : ℝ) - 1) * δ)]
    ring
  have h := approx_vectors_of_offDiag_sums
    (ε₁ := 2 * ((k : ℝ) - 1) * δ) (ε₂ := ((k : ℝ) - 1) * δ) (by linarith [hk_nn]) hk_nn v i
    (by linarith [hsumA, hsumB]) hsumA hsumB
  exact ⟨h.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1.1, hprod ▸ h.2.2.2.1.2⟩,
    ⟨h.2.2.2.2.1, hprod ▸ h.2.2.2.2.2⟩⟩

/-- **Repaired Lemma 3.7 under off-diagonal bound (`Remark 3.8`, Alice side)**:
`‖tr_{ρ_A}(W X - X W)‖ ≤ 2 ‖W‖_len √(2 (k - 1) δ)`. -/
theorem stateTrace_comm_sub_le_of_offDiag_le {n k : ℕ} {S : QuantumStrategy n n k k} {δ : ℝ}
    (hδ : 0 ≤ δ) (hoff : ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → |S.correlation v v i j| ≤ δ)
    (W : List (Fin n × Fin k)) {X : Mat[S.dimA, S.dimA]} (hX : ‖matrixToCLM X‖ ≤ 1) :
    let word := (W.map fun p ↦ clmToMatrix (S.measA p.1 p.2)).prod
    ‖stateTrace (reducedDensityLeft S.state) (word * X - X * word)‖ ≤
      2 * (W.length : ℝ) * Real.sqrt (2 * ((k : ℝ) - 1) * δ) :=
  stateTrace_comm_sub_le_of_sync S (fun v i ↦ (approx_vectors_of_offDiag_le hδ hoff v i).1) W hX

/-- **Repaired Lemma 3.7 under off-diagonal bound (`Remark 3.8`, Bob side)**:
`‖tr_{ρ_B}(U Y - Y U)‖ ≤ 2 ‖U‖_len √(2 (k - 1) δ)`. -/
theorem stateTrace_comm_sub_le_of_offDiag_le_right {n k : ℕ} {S : QuantumStrategy n n k k}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hoff : ∀ v : Fin n, ∀ i j : Fin k, i ≠ j → |S.correlation v v i j| ≤ δ)
    (U : List (Fin n × Fin k)) {Y : Mat[S.dimB, S.dimB]} (hY : ‖matrixToCLM Y‖ ≤ 1) :
    let word := (U.map fun p ↦ clmToMatrix (S.measB p.1 p.2)).prod
    ‖stateTrace (reducedDensityRight S.state) (word * Y - Y * word)‖ ≤
      2 * (U.length : ℝ) * Real.sqrt (2 * ((k : ℝ) - 1) * δ) :=
  stateTrace_comm_sub_le_right_of_sync S
    (fun v i ↦ (approx_vectors_of_offDiag_le hδ hoff v i).1) U hY

end Remark38

section DilationsAndSupport

private theorem tpIso_comp {H₁ H₂ H₃ K₁ K₂ K₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]
    (f₁ : H₂ →ₗᵢ[ℂ] H₃) (f₂ : H₁ →ₗᵢ[ℂ] H₂) (g₁ : K₂ →ₗᵢ[ℂ] K₃) (g₂ : K₁ →ₗᵢ[ℂ] K₂)
    (z : H₁ ⊗[ℂ] K₁) : tpIso (f₁.comp f₂) (g₁.comp g₂) z = tpIso f₁ g₁ (tpIso f₂ g₂ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.mapIsometry_apply]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem tpIso_id_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (z : H₁ ⊗[ℂ] H₂) :
    tpIso (LinearIsometry.id : H₁ →ₗᵢ[ℂ] H₁) (LinearIsometry.id : H₂ →ₗᵢ[ℂ] H₂) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem swapMid_assoc_eq {H₁ K₁ K₂ H₂ L₁ L₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup L₁]
    [InnerProductSpace ℂ L₁] [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (w : ((H₁ ⊗[ℂ] K₁) ⊗[ℂ] K₂) ⊗[ℂ] ((H₂ ⊗[ℂ] L₁) ⊗[ℂ] L₂)) :
    tensorSwapMid H₁ (K₁ ⊗[ℂ] K₂) H₂ (L₁ ⊗[ℂ] L₂)
        (tpIso (TensorProduct.assocIsometry ℂ H₁ K₁ K₂).toLinearIsometry
          (TensorProduct.assocIsometry ℂ H₂ L₁ L₂).toLinearIsometry w) =
      ((TensorProduct.assocIsometry ℂ (H₁ ⊗[ℂ] H₂) (K₁ ⊗[ℂ] L₁) (K₂ ⊗[ℂ] L₂)).trans
        ((tensorSwapMid K₁ L₁ K₂ L₂).lTensor _))
        (tpIso (tensorSwapMid H₁ K₁ H₂ L₁).toLinearIsometry
          (LinearIsometry.id : K₂ ⊗[ℂ] L₂ →ₗᵢ[ℂ] K₂ ⊗[ℂ] L₂)
          (tensorSwapMid (H₁ ⊗[ℂ] K₁) K₂ (H₂ ⊗[ℂ] L₁) L₂ w)) := by
  induction w using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a b => induction a using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul a₁ k₂ => induction b using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul b₁ l₂ => induction a₁ using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        | tmul h₁ k₁ => induction b₁ using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
          | tmul h₂ l₁ =>
            simp only [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
              LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
              LinearIsometry.id_apply, TensorProduct.assocIsometry_apply,
              TensorProduct.assoc_tmul, tensorSwapMid_tmul, LinearIsometryEquiv.coe_trans,
              Function.comp_apply, LinearIsometryEquiv.lTensor_apply,
              LinearEquiv.lTensor_tmul, LinearIsometryEquiv.coe_toLinearEquiv]

private theorem trans_dilation_data {HA₁ HB₁ HA₂ HB₂ HA₃ HB₃ KA₁ KB₁ KA₂ KB₂ : Type*}
    [NormedAddCommGroup HA₁] [InnerProductSpace ℂ HA₁] [NormedAddCommGroup HB₁]
    [InnerProductSpace ℂ HB₁] [NormedAddCommGroup HA₂] [InnerProductSpace ℂ HA₂]
    [NormedAddCommGroup HB₂] [InnerProductSpace ℂ HB₂] [NormedAddCommGroup HA₃]
    [InnerProductSpace ℂ HA₃] [NormedAddCommGroup HB₃] [InnerProductSpace ℂ HB₃]
    [NormedAddCommGroup KA₁] [InnerProductSpace ℂ KA₁] [NormedAddCommGroup KB₁]
    [InnerProductSpace ℂ KB₁] [NormedAddCommGroup KA₂] [InnerProductSpace ℂ KA₂]
    [NormedAddCommGroup KB₂] [InnerProductSpace ℂ KB₂]
    (VA : HA₂ →ₗᵢ[ℂ] HA₁ ⊗[ℂ] KA₁) (VB : HB₂ →ₗᵢ[ℂ] HB₁ ⊗[ℂ] KB₁)
    (WA : HA₃ →ₗᵢ[ℂ] HA₂ ⊗[ℂ] KA₂) (WB : HB₃ →ₗᵢ[ℂ] HB₂ ⊗[ℂ] KB₂)
    (ψj1 : KA₁ ⊗[ℂ] KB₁) (ψj2 : KA₂ ⊗[ℂ] KB₂) (hj1 : ‖ψj1‖ = 1) (hj2 : ‖ψj2‖ = 1) :
    ∃ (UA : HA₃ →ₗᵢ[ℂ] HA₁ ⊗[ℂ] (KA₁ ⊗[ℂ] KA₂)) (UB : HB₃ →ₗᵢ[ℂ] HB₁ ⊗[ℂ] (KB₁ ⊗[ℂ] KB₂))
      (ψjunk : (KA₁ ⊗[ℂ] KA₂) ⊗[ℂ] (KB₁ ⊗[ℂ] KB₂)), ‖ψjunk‖ = 1 ∧
      ∀ {ε₁ ε₂ : ℝ} (z : HA₃ ⊗[ℂ] HB₃) (u₂ : HA₂ ⊗[ℂ] HB₂) (u₁ : HA₁ ⊗[ℂ] HB₁),
        ‖tensorSwapMid HA₂ KA₂ HB₂ KB₂ (tpIso WA WB z) - u₂ ⊗ₜ[ℂ] ψj2‖ ≤ ε₂ →
        ‖tensorSwapMid HA₁ KA₁ HB₁ KB₁ (tpIso VA VB u₂) - u₁ ⊗ₜ[ℂ] ψj1‖ ≤ ε₁ →
        ‖tensorSwapMid HA₁ (KA₁ ⊗[ℂ] KA₂) HB₁ (KB₁ ⊗[ℂ] KB₂) (tpIso UA UB z) -
          u₁ ⊗ₜ[ℂ] ψjunk‖ ≤ ε₁ + ε₂ := by
  let UA := ((TensorProduct.assocIsometry ℂ HA₁ KA₁ KA₂).toLinearIsometry.comp
    (tpIso VA (LinearIsometry.id : KA₂ →ₗᵢ[ℂ] KA₂))).comp WA
  let UB := ((TensorProduct.assocIsometry ℂ HB₁ KB₁ KB₂).toLinearIsometry.comp
    (tpIso VB (LinearIsometry.id : KB₂ →ₗᵢ[ℂ] KB₂))).comp WB
  let ψjunk := tensorSwapMid KA₁ KB₁ KA₂ KB₂ (ψj1 ⊗ₜ[ℂ] ψj2)
  refine ⟨UA, UB, ψjunk, by rw [LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul, hj1, hj2,
    mul_one], fun {ε₁ ε₂} z u₂ u₁ h2 h1 ↦ ?_⟩
  let idK2 : KA₂ ⊗[ℂ] KB₂ →ₗᵢ[ℂ] KA₂ ⊗[ℂ] KB₂ := LinearIsometry.id
  let Φ := (TensorProduct.assocIsometry ℂ (HA₁ ⊗[ℂ] HB₁) (KA₁ ⊗[ℂ] KB₁) (KA₂ ⊗[ℂ] KB₂)).trans
    ((tensorSwapMid KA₁ KB₁ KA₂ KB₂).lTensor _)
  let Ψ₁ := tpIso (tensorSwapMid HA₁ KA₁ HB₁ KB₁).toLinearIsometry idK2
  let Ψ₂ := tpIso (tpIso VA VB) idK2
  have hid : tpIso (LinearIsometry.id : KA₂ →ₗᵢ[ℂ] KA₂)
      (LinearIsometry.id : KB₂ →ₗᵢ[ℂ] KB₂) = idK2 := LinearIsometry.ext tpIso_id_apply
  have hswap : tensorSwapMid HA₁ (KA₁ ⊗[ℂ] KA₂) HB₁ (KB₁ ⊗[ℂ] KB₂) (tpIso UA UB z) =
      Φ (Ψ₁ (Ψ₂ (tensorSwapMid HA₂ KA₂ HB₂ KB₂ (tpIso WA WB z)))) := by
    dsimp only [UA, UB]
    rw [tpIso_comp, tpIso_comp, swapMid_assoc_eq, tensorSwapMid_mapIsometry, hid]
  let mid := Φ ((tensorSwapMid HA₁ KA₁ HB₁ KB₁ (tpIso VA VB u₂)) ⊗ₜ[ℂ] ψj2)
  have hmid_eq : mid = Φ (Ψ₁ (Ψ₂ (u₂ ⊗ₜ[ℂ] ψj2))) := by
    simp only [mid, Ψ₁, Ψ₂, idK2, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
      LinearIsometry.coe_toLinearMap, LinearIsometry.id_apply]; rfl
  have htarget : u₁ ⊗ₜ[ℂ] ψjunk = Φ ((u₁ ⊗ₜ[ℂ] ψj1) ⊗ₜ[ℂ] ψj2) := by
    simp only [ψjunk, Φ, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      TensorProduct.assocIsometry_apply, TensorProduct.assoc_tmul,
      LinearIsometryEquiv.lTensor_apply, LinearEquiv.lTensor_tmul,
      LinearIsometryEquiv.coe_toLinearEquiv]
  have d1 : ‖tensorSwapMid HA₁ (KA₁ ⊗[ℂ] KA₂) HB₁ (KB₁ ⊗[ℂ] KB₂) (tpIso UA UB z) - mid‖ ≤ ε₂ := by
    rw [hswap, hmid_eq, ← Φ.map_sub, Φ.norm_map, ← Ψ₁.map_sub, Ψ₁.norm_map, ← Ψ₂.map_sub,
      Ψ₂.norm_map]; exact h2
  have d2 : ‖mid - u₁ ⊗ₜ[ℂ] ψjunk‖ ≤ ε₁ := by
    rw [htarget, show mid = Φ ((tensorSwapMid HA₁ KA₁ HB₁ KB₁ (tpIso VA VB u₂)) ⊗ₜ[ℂ] ψj2)
      from rfl, ← Φ.map_sub, Φ.norm_map, ← TensorProduct.sub_tmul, TensorProduct.norm_tmul, hj2,
      mul_one]; exact h1
  exact ((norm_sub_le_norm_sub_add_norm_sub _ mid _).trans (add_le_add d1 d2)).trans_eq
    (add_comm ε₂ ε₁)

/-- **Lemma 4.7**: transitivity of local `ε`-dilations. -/
theorem isLocalEpsDilation_trans {nA nB kA kB : ℕ} {ε₁ ε₂ : ℝ}
    {S₁ S₂ S₃ : QuantumStrategy nA nB kA kB}
    (h₁ : IsLocalEpsDilation ε₁ S₁ S₂) (h₂ : IsLocalEpsDilation ε₂ S₂ S₃) :
    IsLocalEpsDilation (ε₁ + ε₂) S₁ S₃ := by
  rw [isLocalEpsDilation_def] at h₁ h₂
  obtain ⟨_, _, VA, VB, ψj1, hj1_norm, hj1_st, hj1_meas⟩ := h₁
  obtain ⟨_, _, WA, WB, ψj2, hj2_norm, hj2_st, hj2_meas⟩ := h₂
  obtain ⟨UA, UB, ψjunk, hjunk_norm, hstep⟩ :=
    trans_dilation_data VA VB WA WB ψj1 ψj2 hj1_norm hj2_norm
  exact isLocalEpsDilation_of_hilbertSpaces UA UB ψjunk hjunk_norm
    (hstep S₃.state S₂.state S₁.state hj2_st hj1_st)
    (fun v w i j ↦ hstep _ _ _ (hj2_meas v w i j) (hj1_meas v w i j))

/-- Transitivity of exact local dilations (`ε₁ = ε₂ = 0` case of Lemma 4.7). -/
theorem isLocalDilation_trans {nA nB kA kB : ℕ} {S₁ S₂ S₃ : QuantumStrategy nA nB kA kB}
    (h₁ : IsLocalDilation S₁ S₂) (h₂ : IsLocalDilation S₂ S₃) : IsLocalDilation S₁ S₃ := by
  rw [isLocalDilation_def] at h₁ h₂ ⊢; simpa using isLocalEpsDilation_trans h₁ h₂

/-- **Lemma 4.8 (Alice support)**: if
`(X ⊗ I_{dB}) ψ = (I_{dA} ⊗ Y) ψ`, then `supportLeft ψ` is invariant under `X`. -/
theorem supportLeft_invariant {dA dB : ℕ} {X : Mat[dA, dA]} {Y : Mat[dB, dB]}
    {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    (h : tpL (matrixToCLM X) idCLM[dB] ψ = tpL idCLM[dA] (matrixToCLM Y) ψ) :
    ∀ ξ ∈ supportLeft ψ, matrixToCLM X ξ ∈ supportLeft ψ := by
  set D := (opVec dA dB).symm ψ
  rw [← (opVec dA dB).apply_symm_apply ψ, ← matrixToCLM_one dA, ← matrixToCLM_one dB,
    vec_tensor_eq, vec_tensor_eq, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at h
  have hXD : X * D = D * Yᵀ := (opVec dA dB).injective h
  rintro ξ hξ; obtain ⟨w, rfl⟩ := (mem_supportLeft_iff ψ ξ).mp hξ; rw [mem_supportLeft_iff]
  refine ⟨Yᵀ.toEuclideanLin w, ?_⟩
  rw [matrixToCLM_def, LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hXD]

/-- **Lemma 4.8 (Bob support)**: if
`(X ⊗ I_{dB}) ψ = (I_{dA} ⊗ Y) ψ`, then `supportRight ψ` is invariant under `Y`. -/
theorem supportRight_invariant {dA dB : ℕ} {X : Mat[dA, dA]} {Y : Mat[dB, dB]}
    {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    (h : tpL (matrixToCLM X) idCLM[dB] ψ = tpL idCLM[dA] (matrixToCLM Y) ψ) :
    ∀ η ∈ supportRight ψ, matrixToCLM Y η ∈ supportRight ψ := by
  set D := (opVec dA dB).symm ψ
  rw [← (opVec dA dB).apply_symm_apply ψ, ← matrixToCLM_one dA, ← matrixToCLM_one dB,
    vec_tensor_eq, vec_tensor_eq, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at h
  have hYD : Y * Dᵀ = Dᵀ * Xᵀ := by
    simpa [Matrix.transpose_mul] using
      (congrArg Matrix.transpose ((opVec dA dB).injective h)).symm
  rintro η hη; obtain ⟨v, rfl⟩ := (mem_supportRight_iff ψ η).mp hη; rw [mem_supportRight_iff]
  refine ⟨Xᵀ.toEuclideanLin v, ?_⟩
  rw [matrixToCLM_def, LinearMap.coe_toContinuousLinearMap', ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hYD]

theorem supportLeft_invariant_clm {dA dB : ℕ} {X : ℂ^[dA] →L[ℂ] ℂ^[dA]}
    {Y : ℂ^[dB] →L[ℂ] ℂ^[dB]} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    (h : tpL X idCLM[dB] ψ = tpL idCLM[dA] Y ψ) :
    ∀ ξ ∈ supportLeft ψ, X ξ ∈ supportLeft ψ := by
  rw [← matrixToCLM_clmToMatrix X] at h ⊢; rw [← matrixToCLM_clmToMatrix Y] at h
  exact supportLeft_invariant h

theorem supportRight_invariant_clm {dA dB : ℕ} {X : ℂ^[dA] →L[ℂ] ℂ^[dA]}
    {Y : ℂ^[dB] →L[ℂ] ℂ^[dB]} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    (h : tpL X idCLM[dB] ψ = tpL idCLM[dA] Y ψ) :
    ∀ η ∈ supportRight ψ, Y η ∈ supportRight ψ := by
  rw [← matrixToCLM_clmToMatrix Y] at h ⊢; rw [← matrixToCLM_clmToMatrix X] at h
  exact supportRight_invariant h

private def conjVec' {d : ℕ} (v : ℂ^[d]) : ℂ^[d] := WithLp.toLp 2 (star v.ofLp)

private theorem orthonormal_conjVec' {r d : ℕ} {v : Fin r → ℂ^[d]} (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun l ↦ conjVec' (v l)) := by
  rw [orthonormal_iff_ite] at hv ⊢; intro l₁ l₂
  have hin : ⟪conjVec' (v l₁), conjVec' (v l₂)⟫_ℂ = star ⟪v l₁, v l₂⟫_ℂ := by
    simp only [conjVec', PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_sum,
      star_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hin, hv l₁ l₂]; split_ifs <;> simp

private theorem opVec_symm_tmul_toEuclideanLin {dA dB : ℕ} (ξ : ℂ^[dA]) (η w : ℂ^[dB]) :
    ((opVec dA dB).symm (ξ ⊗ₜ[ℂ] η)).toEuclideanLin w = ⟪conjVec' η, w⟫_ℂ • ξ := by
  ext i
  simp only [conjVec', opVec_symm_tmul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.star_apply, star_star]; ring

private theorem opVec_symm_tmul_transpose_toEuclideanLin {dA dB : ℕ} (ξ v : ℂ^[dA]) (η : ℂ^[dB]) :
    ((opVec dA dB).symm (ξ ⊗ₜ[ℂ] η))ᵀ.toEuclideanLin v = ⟪conjVec' ξ, v⟫_ℂ • η := by
  rw [show ((opVec dA dB).symm (ξ ⊗ₜ[ℂ] η))ᵀ = (opVec dB dA).symm (η ⊗ₜ[ℂ] ξ) by
    rw [opVec_symm_tmul, opVec_symm_tmul]; ext j i; simp [mul_comm],
    opVec_symm_tmul_toEuclideanLin]

private theorem mem_supportLeft_schmidt {dA dB r : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {ξ : Fin r → ℂ^[dA]} {η : Fin r → ℂ^[dB]} {α : Fin r → ℝ}
    (hη : Orthonormal ℂ η) (hα : ∀ l, 0 < α l)
    (hψ : ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)) (l : Fin r) :
    ξ l ∈ supportLeft ψ := by
  rw [mem_supportLeft_iff]; refine ⟨((α l : ℂ)⁻¹) • conjVec' (η l), ?_⟩
  have hterm (l' : Fin r) :
      ((opVec dA dB).symm ((α l' : ℂ) • (ξ l' ⊗ₜ[ℂ] η l'))).toEuclideanLin
        (((α l : ℂ)⁻¹) • conjVec' (η l)) =
        ((α l' : ℂ) * (α l : ℂ)⁻¹ * if l' = l then (1 : ℂ) else 0) • ξ l' := by
    rw [map_smul ((opVec dA dB).symm), map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
      map_smul, opVec_symm_tmul_toEuclideanLin,
      orthonormal_iff_ite.mp (orthonormal_conjVec' hη) l' l, smul_smul, smul_smul]
  rw [hψ, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [hterm l]; simp [Complex.ofReal_ne_zero.mpr (hα l).ne']
  · intro l' _ hl'; rw [hterm l']; simp [hl']
  · simp

private theorem mem_supportRight_schmidt {dA dB r : ℕ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {ξ : Fin r → ℂ^[dA]} {η : Fin r → ℂ^[dB]} {α : Fin r → ℝ}
    (hξ : Orthonormal ℂ ξ) (hα : ∀ l, 0 < α l)
    (hψ : ψ = ∑ l : Fin r, (α l : ℂ) • (ξ l ⊗ₜ[ℂ] η l)) (l : Fin r) :
    η l ∈ supportRight ψ := by
  rw [mem_supportRight_iff]; refine ⟨((α l : ℂ)⁻¹) • conjVec' (ξ l), ?_⟩
  have hterm (l' : Fin r) :
      ((opVec dA dB).symm ((α l' : ℂ) • (ξ l' ⊗ₜ[ℂ] η l')))ᵀ.toEuclideanLin
        (((α l : ℂ)⁻¹) • conjVec' (ξ l)) =
        ((α l' : ℂ) * (α l : ℂ)⁻¹ * if l' = l then (1 : ℂ) else 0) • η l' := by
    rw [map_smul ((opVec dA dB).symm), Matrix.transpose_smul, map_smul Matrix.toEuclideanLin,
      LinearMap.smul_apply, map_smul, opVec_symm_tmul_transpose_toEuclideanLin,
      orthonormal_iff_ite.mp (orthonormal_conjVec' hξ) l' l, smul_smul, smul_smul]
  rw [hψ, map_sum, Matrix.transpose_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single l]
  · rw [hterm l]; simp [Complex.ofReal_ne_zero.mpr (hα l).ne']
  · intro l' _ hl'; rw [hterm l']; simp [hl']
  · simp

private def schmidtIso {d r : ℕ} (ξ : Fin r → ℂ^[d]) (hξ : Orthonormal ℂ ξ) :
    ℂ^[r] →ₗᵢ[ℂ] ℂ^[d] where
  toLinearMap :=
    { toFun := fun u ↦ ∑ l : Fin r, u l • ξ l
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsq : ((‖∑ l : Fin r, u l • ξ l‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
        ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hξ]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    exact Complex.ofReal_injective hsq

private theorem schmidtIso_basisFun {d r : ℕ} (ξ : Fin r → ℂ^[d]) (hξ : Orthonormal ℂ ξ)
    (l : Fin r) : (schmidtIso ξ hξ).toContinuousLinearMap (eFun[r] l) = ξ l := by
  change ∑ l' : Fin r, (eFun[r] l) l' • ξ l' = ξ l
  rw [Finset.sum_eq_single l (fun _ _ h ↦ by simp [EuclideanSpace.basisFun_apply, h]) (by simp)]
  simp [EuclideanSpace.basisFun_apply]

private theorem linearIsometry_adjoint_apply {d r : ℕ} (ι : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d]) (u : ℂ^[r]) :
    ι.toContinuousLinearMap.adjoint (ι.toContinuousLinearMap u) = u :=
  ext_inner_left ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact ι.inner_map_map v u

private def schmidtSupportDilIso {d r : ℕ} (l₀ : Fin r) (ι : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d]) :
    ℂ^[d] →ₗᵢ[ℂ] ℂ^[r] ⊗[ℂ] ℂ^[d] where
  toLinearMap :=
    { toFun := fun x ↦ (ι.toContinuousLinearMap.adjoint x) ⊗ₜ[ℂ] (ι (eFun[r] l₀)) +
        (eFun[r] l₀) ⊗ₜ[ℂ] (x - ι.toContinuousLinearMap (ι.toContinuousLinearMap.adjoint x))
      map_add' := fun _ _ ↦ by
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, sub_eq_add_neg,
          neg_add]
        abel
      map_smul' := fun _ _ ↦ by
        simp [← smul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add] }
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let ιc := ι.toContinuousLinearMap
    have hidem : ιc.adjoint (ιc (ιc.adjoint x)) = ιc.adjoint x :=
      linearIsometry_adjoint_apply ι (ιc.adjoint x)
    have horth_rem : ⟪ι (eFun[r] l₀), x - ιc (ιc.adjoint x)⟫_ℂ = 0 := by
      rw [← LinearIsometry.coe_toContinuousLinearMap ι,
        ← ContinuousLinearMap.adjoint_inner_right, map_sub, hidem, sub_self, inner_zero_right]
    have horth_x : ⟪ιc (ιc.adjoint x), x - ιc (ιc.adjoint x)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, hidem, sub_self, inner_zero_right]
    have hx_split : ‖x‖ ^ 2 = ‖ιc.adjoint x‖ ^ 2 + ‖x - ιc (ιc.adjoint x)‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_x
      rw [add_sub_cancel, show ‖ιc (ιc.adjoint x)‖ = ‖ιc.adjoint x‖ from ι.norm_map _] at h
      simpa only [sq] using h
    have hV_split := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (by rw [TensorProduct.inner_tmul, horth_rem, mul_zero] :
        ⟪(ιc.adjoint x) ⊗ₜ[ℂ] (ι (eFun[r] l₀)),
          (eFun[r] l₀) ⊗ₜ[ℂ] (x - ιc (ιc.adjoint x))⟫_ℂ = 0)
    rw [← sq, ← sq, ← sq, TensorProduct.norm_tmul, TensorProduct.norm_tmul,
      ι.norm_map, (eFun[r]).orthonormal.1 l₀, mul_one, one_mul] at hV_split
    change ‖(ιc.adjoint x) ⊗ₜ[ℂ] (ι (eFun[r] l₀)) +
      (eFun[r] l₀) ⊗ₜ[ℂ] (x - ιc (ιc.adjoint x))‖ ^ 2 = ‖x‖ ^ 2
    linarith [hV_split, hx_split]

private theorem schmidtSupportDilIso_apply_of_mem {d r : ℕ} (l₀ : Fin r)
    (ι : ℂ^[r] →ₗᵢ[ℂ] ℂ^[d]) {x : ℂ^[d]} (hx : x ∈ LinearMap.range ι.toLinearMap) :
    schmidtSupportDilIso l₀ ι x = (ι.toContinuousLinearMap.adjoint x) ⊗ₜ[ℂ] (ι (eFun[r] l₀)) := by
  obtain ⟨u, rfl⟩ := hx
  have hu := congrArg ι.toContinuousLinearMap (linearIsometry_adjoint_apply ι u)
  change (ι.toContinuousLinearMap.adjoint (ι.toLinearMap u)) ⊗ₜ[ℂ] (ι (eFun[r] l₀)) +
    (eFun[r] l₀) ⊗ₜ[ℂ] (ι.toLinearMap u -
      ι.toContinuousLinearMap (ι.toContinuousLinearMap.adjoint (ι.toLinearMap u))) = _
  rw [show ι.toContinuousLinearMap (ι.toContinuousLinearMap.adjoint (ι.toLinearMap u)) =
    ι.toLinearMap u from hu, sub_self, TensorProduct.tmul_zero, add_zero]

/-- **Lemma 4.9**: every strategy `S` inducing a synchronous
correlation admits a local dilation `S'` whose shared state has full Schmidt rank
`r = dimA = dimB`. -/
theorem exists_fullSchmidtRank_localDilation {n k : ℕ} {S : QuantumStrategy n n k k}
    (hsyn : IsSynchronousCorrelation S.correlation) :
    ∃ S' : QuantumStrategy n n k k,
      S'.dimA = S'.dimB ∧ IsFullSchmidtRank S'.state ∧ IsLocalDilation S' S ∧
        S'.correlation = S.correlation := by
  obtain ⟨r, _, ξ, η, α, hξ, hη, hα, hψ⟩ := exists_schmidt_decomposition S.state
  have hr0 : 0 < r := by
    by_contra hr; rw [not_lt, Nat.le_zero] at hr; subst hr
    exact zero_ne_one (norm_zero.symm.trans ((by simpa using hψ : S.state = 0) ▸ S.norm_state))
  let l₀ : Fin r := ⟨0, hr0⟩
  let ιA := schmidtIso ξ hξ; let ιB := schmidtIso η hη
  let ιAc := ιA.toContinuousLinearMap; let ιBc := ιB.toContinuousLinearMap
  let ψ' : ℂ^[r] ⊗[ℂ] ℂ^[r] := tpL ιAc.adjoint ιBc.adjoint S.state
  have hψ'_sum : ψ' = ∑ l : Fin r, (α l : ℂ) • (eFun[r] l ⊗ₜ[ℂ] eFun[r] l) := by
    dsimp only [ψ']; rw [hψ, map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, TensorProduct.mapL_tmul, ← schmidtIso_basisFun ξ hξ l,
      ← schmidtIso_basisFun η hη l]
    exact congrArg ((α l : ℂ) • ·) (congrArg₂ (· ⊗ₜ[ℂ] ·)
      (linearIsometry_adjoint_apply ιA _) (linearIsometry_adjoint_apply ιB _))
  have hψ'_norm : ‖ψ'‖ = 1 := by
    have hback : tpIso ιA ιB ψ' = S.state := by
      rw [hψ'_sum, map_sum, hψ]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
      exact congrArg ((α l : ℂ) • ·)
        (congrArg₂ (· ⊗ₜ[ℂ] ·) (schmidtIso_basisFun ξ hξ l) (schmidtIso_basisFun η hη l))
    rw [← (tpIso ιA ιB).norm_map ψ', hback, S.norm_state]
  have hψ'_full : IsFullSchmidtRank ψ' := by
    rw [isFullSchmidtRank_iff_isUnit]
    have hD : (opVec r r).symm ψ' = Matrix.diagonal (fun l ↦ (α l : ℂ)) := by
      rw [hψ'_sum, map_sum]; ext a b
      simp only [map_smul, opVec_symm_tmul, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.single_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
      · simp only [hab, ↓reduceIte]; exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hla : l = a <;> [subst hla; skip] <;> simp [*, Ne.symm]
    rw [hD]
    refine ⟨⟨Matrix.diagonal (fun l ↦ (α l : ℂ)),
        Matrix.diagonal (fun l ↦ (α l : ℂ)⁻¹), ?_, ?_⟩, rfl⟩ <;>
      · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext l
        simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hα l).ne'),
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hα l).ne')]
  let S' : QuantumStrategy n n k k :=
    { dimA := r, dimB := r, state := ψ', norm_state := hψ'_norm
      measA := fun v i ↦ ιAc.adjoint ∘L S.measA v i ∘L ιAc
      measB := fun w j ↦ ιBc.adjoint ∘L S.measB w j ∘L ιBc
      isPositive_measA := fun v i ↦ (S.isPositive_measA v i).adjoint_conj ιAc
      isPositive_measB := fun w j ↦ (S.isPositive_measB w j).adjoint_conj ιBc
      sum_measA := fun v ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [← map_sum, ← sum_apply, S.sum_measA v, one_apply_eq_self,
          linearIsometry_adjoint_apply ιA u]
      sum_measB := fun w ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [sum_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
        rw [← map_sum, ← sum_apply, S.sum_measB w, one_apply_eq_self,
          linearIsometry_adjoint_apply ιB u] }
  have hrangeA : supportLeft S.state ≤ LinearMap.range ιA.toLinearMap := fun x hx ↦ by
    obtain ⟨w, rfl⟩ := (mem_supportLeft_iff S.state x).mp hx
    refine ⟨WithLp.toLp 2 fun l ↦ (α l : ℂ) * ⟪conjVec' (η l), w⟫_ℂ, ?_⟩
    change ∑ l : Fin r, ((α l : ℂ) * ⟪conjVec' (η l), w⟫_ℂ) • ξ l = _
    rw [hψ, map_sum, map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, opVec_symm_tmul_toEuclideanLin, smul_smul]
  have hrangeB : supportRight S.state ≤ LinearMap.range ιB.toLinearMap := fun y hy ↦ by
    obtain ⟨v, rfl⟩ := (mem_supportRight_iff S.state y).mp hy
    refine ⟨WithLp.toLp 2 fun l ↦ (α l : ℂ) * ⟪conjVec' (ξ l), v⟫_ℂ, ?_⟩
    change ∑ l : Fin r, ((α l : ℂ) * ⟪conjVec' (ξ l), v⟫_ℂ) • η l = _
    rw [hψ, map_sum, Matrix.transpose_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, Matrix.transpose_smul, map_smul, LinearMap.smul_apply,
      opVec_symm_tmul_transpose_toEuclideanLin, smul_smul]
  let VA := schmidtSupportDilIso l₀ ιA; let VB := schmidtSupportDilIso l₀ ιB
  let ψjunk : ℂ^[S.dimA] ⊗[ℂ] ℂ^[S.dimB] := ιAc (eFun[r] l₀) ⊗ₜ[ℂ] ιBc (eFun[r] l₀)
  have hjunk_norm : ‖ψjunk‖ = 1 := by
    dsimp only [ψjunk, ιAc, ιBc]; simp only [LinearIsometry.coe_toContinuousLinearMap]
    rw [TensorProduct.norm_tmul, ιA.norm_map, ιB.norm_map, (eFun[r]).orthonormal.1 l₀, mul_one]
  have hst : swapMid[r, S.dimA, r, S.dimB] (tpIso VA VB S.state) = S'.state ⊗ₜ[ℂ] ψjunk := by
    change _ = ψ' ⊗ₜ[ℂ] ψjunk; rw [hψ, map_sum, map_sum, hψ'_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
      LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap,
      schmidtSupportDilIso_apply_of_mem l₀ ιA ⟨eFun[r] l, schmidtIso_basisFun ξ hξ l⟩,
      schmidtSupportDilIso_apply_of_mem l₀ ιB ⟨eFun[r] l, schmidtIso_basisFun η hη l⟩,
      tensorSwapMid_tmul, ← schmidtIso_basisFun ξ hξ l, ← schmidtIso_basisFun η hη l,
      ← LinearIsometry.coe_toContinuousLinearMap ιA,
      ← LinearIsometry.coe_toContinuousLinearMap ιB,
      linearIsometry_adjoint_apply ιA, linearIsometry_adjoint_apply ιB, TensorProduct.smul_tmul']
  have hsync := (synchronous_proj_strat hsyn).1
  have hmeas : ∀ v w i j,
      swapMid[r, S.dimA, r, S.dimB] (tpIso VA VB (tpL (S.measA v i) (S.measB w j) S.state)) =
        (tpL (S'.measA v i) (S'.measB w j) S'.state) ⊗ₜ[ℂ] ψjunk := fun v w i j ↦ by
    have hrhs : (tpL (S'.measA v i) (S'.measB w j) S'.state) ⊗ₜ[ℂ] ψjunk =
        ∑ l : Fin r, (α l : ℂ) •
          ((S'.measA v i (eFun[r] l) ⊗ₜ[ℂ] S'.measB w j (eFun[r] l)) ⊗ₜ[ℂ] ψjunk) := by
      rw [show S'.state = ψ' from rfl, hψ'_sum, map_sum, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_smul, TensorProduct.mapL_tmul, ← TensorProduct.smul_tmul']
    rw [hrhs, hψ, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hξl := hrangeA
      (supportLeft_invariant_clm (hsync v i) _ (mem_supportLeft_schmidt hη hα hψ l))
    have hηl := hrangeB
      (supportRight_invariant_clm (hsync w j) _ (mem_supportRight_schmidt hξ hα hψ l))
    rw [map_smul, map_smul, map_smul, TensorProduct.mapL_tmul,
      TensorProduct.mapIsometry_apply, TensorProduct.map_tmul, LinearIsometry.coe_toLinearMap,
      LinearIsometry.coe_toLinearMap, schmidtSupportDilIso_apply_of_mem l₀ ιA hξl,
      schmidtSupportDilIso_apply_of_mem l₀ ιB hηl, tensorSwapMid_tmul]
    congr 1; congr 1
    exact congrArg₂ (· ⊗ₜ[ℂ] ·)
      (by change ιAc.adjoint (S.measA v i (ξ l)) = ιAc.adjoint (S.measA v i (ιAc (eFun[r] l)))
          rw [schmidtIso_basisFun ξ hξ l])
      (by change ιBc.adjoint (S.measB w j (η l)) = ιBc.adjoint (S.measB w j (ιBc (eFun[r] l)))
          rw [schmidtIso_basisFun η hη l])
  have hdil : IsLocalDilation S' S :=
    isLocalDilation_iff.mpr ⟨S.dimA, S.dimB, VA, VB, ψjunk, hjunk_norm, hst, hmeas⟩
  exact ⟨S', rfl, hψ'_full, hdil, (correlation_eq_of_isLocalDilation hdil).symm⟩

end DilationsAndSupport

section AppendixAGNS

universe u

/-- **Appendix A, Theorem A.1 (`Gelfand–Naimark–Segal`)**: every unital complex `C*`-algebra `A`
admits a Hilbert space `H` (in the same universe `u`) and a unital isometric `⋆`-algebra
homomorphism `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
theorem gns_abstract_cstar_embedding {A : Type u} [CStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Isometry π :=
  CStarAlgebra.exists_unital_isometric_starAlgHom A

end AppendixAGNS

end Papers.arxiv_2103_01729
