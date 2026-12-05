module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo S. Leite, Carlos Tomei, "The
   geometry of spectral interlacing", arXiv:2108.06285, https://arxiv.org/abs/2108.06285.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2108_06285.Defs

import PaperLib.Analysis.Matrix.HermitianSpectralCount

/-!
# Forward Spectral Interlacing for Rank-One Perturbations and Borderings

Proves the forward direction of the standard rank-one perturbation interlacing theorem
(``), the forward direction of Cauchy's interlacing theorem (``),
and the polytope slice inclusions for `F^r`, `G^c`, and `G^{r, c}` (``).

## Main declarations

- `Papers.arxiv_2108_06285.eigenvaluesInc_of_eigenbasis`: ascending eigenvalues equal `lam` along
  an eigenbasis matrix with monotone spectrum.
- `Papers.arxiv_2108_06285.tildeF_mem_polytopeF_of_mono`: diagonal real model forward interlacing.
- `Papers.arxiv_2108_06285.standard_interlacing_forward`: forward direction of ``.
- `Papers.arxiv_2108_06285.cauchy_interlacing_forward`: forward direction of ``.
- `Papers.arxiv_2108_06285.mapF_mem_polytopeFr`, `Papers.arxiv_2108_06285.mapG_mem_polytopeGc`,
  `Papers.arxiv_2108_06285.mapG_mem_polytopeGrc`: trace and norm-square slice inclusions.

## Source correspondence

- `` (forward direction): `standard_interlacing_forward`.
- `` (forward direction): `cauchy_interlacing_forward`.
- `` (image inclusions): `mapF_mem_polytopeFr`, `mapG_mem_polytopeGc`,
  `mapG_mem_polytopeGrc`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2108_06285

section ForwardInterlacing

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma mulVec_vecMulVec_eq {α 𝕜₀ : Type*} [Fintype α] [CommSemiring 𝕜₀]
    (v w x : α → 𝕜₀) :
    Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_submodule_le_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : Submodule ℝ V) {k : ℕ} (hk : k ≤ Module.finrank ℝ K) :
    ∃ F : Submodule ℝ V, F ≤ K ∧ Module.finrank ℝ F = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  have hv' := hv.map' K.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (Set.range (K.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2),
    by rw [finrank_span_eq_card hv', Fintype.card_fin]⟩

/-- Diagonal real model `tildeF lam p` lies in `polytopeF lam` whenever `lam` is monotone. -/
theorem tildeF_mem_polytopeF_of_mono {lam : Fin n → ℝ} (hlam : Monotone lam)
    (p : EuclideanSpace ℝ (Fin n)) : tildeF lam p ∈ polytopeF lam := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  let T : Matrix (Fin n) (Fin n) ℝ := rankOnePerturb D p
  have hT : T.IsHermitian := isHermitian_rankOnePerturb hD p
  have hD_eig : ∀ i : Fin n,
      hD.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) = lam i := fun i ↦ by
    rw [hD.eigenvaluesInc_diagonal hlam]
    rfl
  intro i
  refine ⟨?_, ?_⟩
  · rw [← hD_eig i, hD.eigenvaluesInc_eq_minMaxFunctional, tildeF_def, mapF_apply,
      hT.eigenvaluesInc_eq_minMaxFunctional]
    simp only [Fin.val_cast]
    rw [← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
    refine Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
      (by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]; exact Nat.succ_le_of_lt i.2)
      (fun x _ hx0 ↦ ?_)
      (hD.bddBelow_rayleighQuotient ⊤) (hT.bddAbove_rayleighQuotient ⊤)
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
    refine div_le_div_of_nonneg_right ?_ hnonneg
    have hmul : T *ᵥ x = D *ᵥ x + (p.ofLp ⬝ᵥ x) • p.ofLp := by
      rw [show T = D + Matrix.vecMulVec p.ofLp (star p.ofLp) from rankOnePerturb_def D p]
      rw [Matrix.add_mulVec, mulVec_vecMulVec_eq]
      rfl
    rw [hmul, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm p.ofLp x, ← sq]
    linarith [sq_nonneg (x ⬝ᵥ p.ofLp)]
  · intro hi
    let i1 : Fin n := ⟨i.1 + 1, hi⟩
    rw [← hD_eig i1, tildeF_def, mapF_apply, hT.eigenvaluesInc_eq_minMaxFunctional]
    simp only [Fin.val_cast]
    let eW : Fin (i.1 + 2) → (Fin n → ℝ) := fun k ↦ Pi.single ⟨k.1, by omega⟩ (1 : ℝ)
    let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range eW)
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun x := p.ofLp ⬝ᵥ x
        map_add' x y := dotProduct_add _ _ _
        map_smul' r x := by simp [dotProduct_smul] }
    let K : Submodule ℝ (Fin n → ℝ) := W ⊓ LinearMap.ker L
    have hW_indep : LinearIndependent ℝ eW := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hk := congrFun hg ⟨k.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eW, Pi.single_apply,
        Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa using hk
      · intro b _ hb
        have hne : (⟨b.1, by omega⟩ : Fin n) ≠ ⟨k.1, by omega⟩ := fun h ↦
          hb (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne.symm]
      · intro hk'; simp at hk'
    have hW_dim : Module.finrank ℝ W = i.1 + 2 :=
      (finrank_span_eq_card hW_indep).trans (Fintype.card_fin (i.1 + 2))
    have hker_dim : n ≤ Module.finrank ℝ (LinearMap.ker L) + 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_pi, Fintype.card_fin] at hrk
      have hrg : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range L)
      omega
    have hK_ge : i.1 + 1 ≤ Module.finrank ℝ K := by
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker L)
      have hsup : Module.finrank ℝ (W ⊔ LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) ≤ n := by
        simpa [Module.finrank_pi, Fintype.card_fin] using
          Submodule.finrank_le (W ⊔ LinearMap.ker L)
      change Module.finrank ℝ (W ⊔ LinearMap.ker L : Submodule ℝ (Fin n → ℝ)) +
        Module.finrank ℝ K = Module.finrank ℝ W + Module.finrank ℝ (LinearMap.ker L) at hsub
      omega
    obtain ⟨F, hFK, hFdim⟩ := exists_submodule_le_finrank_eq K hK_ge
    obtain ⟨m, hm⟩ := hT.bddBelow_rayleighQuotient ⊤
    have hbdd_min : BddBelow {r : ℝ | ∃ G : Submodule ℝ (Fin n → ℝ),
        Module.finrank ℝ G = i.1 + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient T) G = r} := by
      refine ⟨m, fun _ ⟨(G : Submodule ℝ (Fin n → ℝ)), hGdim, hr⟩ ↦ hr ▸ ?_⟩
      obtain ⟨x, hxG, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (hbot : G = ⊥) ↦ by
        rw [hbot, finrank_bot] at hGdim; omega
      exact (hm ⟨x, trivial, hx0, rfl⟩).trans
        (le_csSup (hT.bddAbove_rayleighQuotient G) ⟨x, hxG, hx0, rfl⟩)
    have hmin_le : Matrix.minMaxFunctional (Matrix.rayleighQuotient T) (i.1 + 1) ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient T) F := by
      rw [Matrix.minMaxFunctional_def]
      exact csInf_le hbdd_min ⟨F, hFdim, rfl⟩
    refine hmin_le.trans ?_
    obtain ⟨x₀, hx₀F, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun (hbot : F = ⊥) ↦ by
      rw [hbot, finrank_bot] at hFdim; omega
    refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hrx⟩ ↦ ?_
    rw [← hrx]
    have hxK := hFK hxF
    have hxW : x ∈ W := hxK.1
    have hxL : p.ofLp ⬝ᵥ x = 0 := hxK.2
    have hTx : T *ᵥ x = D *ᵥ x := by
      rw [show T = D + Matrix.vecMulVec p.ofLp (star p.ofLp) from rankOnePerturb_def D p]
      rw [Matrix.add_mulVec, mulVec_vecMulVec_eq, star_trivial, hxL, zero_smul, add_zero]
    rw [Matrix.rayleighQuotient_def, hTx]
    have hsupp : ∀ k : Fin n, i1.1 < k.1 → x k = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ ∀ k : Fin n, i1.1 < k.1 → y k = 0)
        ?_ ?_ ?_ ?_ hxW
      · rintro _ ⟨j, rfl⟩ k hk
        have hj : j.1 < i.1 + 2 := j.2
        have hne : (⟨j.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
          have hval : j.1 = k.1 := by simpa using congrArg Fin.val h
          have hk' : i.1 + 1 < k.1 := hk
          omega
        simp [eW, hne.symm]
      · intro k _; simp
      · intro y z _ _ hy hz k hk; simp [hy k hk, hz k hk]
      · intro a y _ hy k hk; simp [hy k hk]
    have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx0
      exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
        ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
    rw [div_le_iff₀ hpos]
    calc x ⬝ᵥ (D *ᵥ x)
        = ∑ k : Fin n, lam k * (x k) ^ 2 := by
          simp only [D, dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ ≤ ∑ k : Fin n, lam i1 * (x k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : k.1 ≤ i1.1
          · exact mul_le_mul_of_nonneg_right (hlam (Fin.le_def.mpr hk)) (sq_nonneg _)
          · have hxk : x k = 0 := hsupp k (by omega)
            simp [hxk]
      _ = hD.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i1) * (x ⬝ᵥ x) := by
          rw [hD_eig i1, ← Finset.mul_sum]
          congr 1
          simp [dotProduct, sq]

/-- **Standard interlacing theorem (forward direction)**: for any Hermitian matrix `S` with
ascending eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}` and any vector `v`, the eigenvalues
`μ_0 ≤ ... ≤ μ_{n-1}` of `S + v ⊗ v` interlace `λ` (`λ_i ≤ μ_i ≤ λ_{i+1}`). -/
theorem standard_interlacing_forward {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    mapF S hS v ∈
      polytopeF (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
  obtain ⟨Q, hSQ⟩ := exists_eigenbasisMatrix hS
  let lam : Fin n → ℝ := fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
  have hlam : Monotone lam := fun _ _ hij ↦ hS.eigenvaluesInc_mono (Fin.le_def.mpr hij)
  have hmem : absOrthant Q v ∈ positiveOrthant Q := absOrthant_mem_positiveOrthant Q v
  rw [mem_positiveOrthant_iff hSQ.unitary] at hmem
  obtain ⟨p, _, hp⟩ := hmem
  rw [mapF_absOrthant hSQ v, ← hp, mapF_orthantCoordMap hSQ p]
  exact tildeF_mem_polytopeF_of_mono hlam p

/-- **Cauchy interlacing theorem (forward direction)**: for any Hermitian matrix `S` with ascending
eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}`, any `v`, and any `c : ℝ`, the eigenvalues `μ_0 ≤ ... ≤ μ_n` of
the bordered matrix `T(v, c)` interlace `λ` (`μ_i ≤ λ_i ≤ μ_{i+1}`). -/
theorem cauchy_interlacing_forward {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    mapG S hS (v, c) ∈
      polytopeG (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
  let T := borderedMatrix S v c
  have hT : T.IsHermitian := isHermitian_borderedMatrix hS v c
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hinter : Matrix.Interlaces (hT.submatrix emb) hT :=
    Matrix.Interlaces.submatrix hT emb
  have hsub_eq : T.submatrix Fin.castSucc Fin.castSucc = S :=
    borderedMatrix_submatrix_castSucc S v c
  intro i
  have hlow := hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
  have hup := hinter.eigenvaluesInc_le (Fin.cast (Fintype.card_fin n).symm i)
  have heig : (hT.submatrix emb).eigenvaluesInc
      (Fin.cast (Fintype.card_fin n).symm i) =
      hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) :=
    congrFun (IsHermitian.eigenvaluesInc_congr hsub_eq _ _) _
  rw [heig] at hlow hup
  refine ⟨?_, ?_⟩
  · refine (le_of_eq (congrArg hT.eigenvaluesInc (Fin.ext (by simp)))).trans hlow
  · refine hup.trans (le_of_eq (congrArg hT.eigenvaluesInc (Fin.ext (by simp))))

/-- Along an eigenbasis matrix `Q` with monotone eigenvalue tuple `lam`, the ascending eigenvalues
of `S` agree with `lam`. -/
theorem eigenvaluesInc_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hSQ : IsEigenbasisMatrix S Q lam) (i : Fin n) :
    hSQ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) = lam i := by
  have hS := hSQ.isHermitian
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hSQ.unitary)
  have hconj := hS.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQQ
    (Fin.cast (Fintype.card_fin n).symm i)
  rw [← hconj]
  have hdiag_eq : Matrix.diagonal (fun j ↦ (lam j : 𝕜)) =
      (Matrix.diagonal lam).map (algebraMap ℝ 𝕜) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
    split_ifs <;> simp
  have hcongr := congrFun (IsHermitian.eigenvaluesInc_congr
    (hSQ.conjTranspose_mul_mul.trans hdiag_eq)
    (Matrix.isHermitian_conjTranspose_mul_mul Q hS)
    ((Matrix.isHermitian_diagonal lam).map_algebraMap_real (𝕜 := 𝕜)))
    (Fin.cast (Fintype.card_fin n).symm i)
  have hcast :
      ((Matrix.isHermitian_diagonal lam).map_algebraMap_real (𝕜 := 𝕜)).eigenvaluesInc =
        (Matrix.isHermitian_diagonal lam).eigenvaluesInc := by
    ext j
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
      (Matrix.isHermitian_diagonal lam).eigenvalues₀_map_algebraMap_real]
  rw [hcongr, hcast, (Matrix.isHermitian_diagonal lam).eigenvaluesInc_diagonal hlam]
  rfl

/-- Slice inclusion for `F^r`: if `‖v‖ = r`, then `mapF S hS v ∈ polytopeFr lam r`. -/
theorem mapF_mem_polytopeFr {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : EuclideanSpace 𝕜 (Fin n)} {r : ℝ} (hv : ‖v‖ = r) :
    mapF S hSQ.isHermitian v ∈ polytopeFr lam r := by
  have hS := hSQ.isHermitian
  have heig_diag := eigenvaluesInc_of_eigenbasis hlam hSQ
  have hF : mapF S hS v ∈ polytopeF lam := by
    have hfwd := standard_interlacing_forward hS v
    simpa only [heig_diag] using hfwd
  refine ⟨hF, ?_⟩
  rw [sum_mapF hS v, hv]
  have htr : RCLike.re S.trace = ∑ j : Fin n, lam j := by
    have h1 := sum_eigenvaluesInc_eq_trace hS
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦ heig_diag j
  rw [htr, add_comm]

/-- Slice inclusion for `G^c`: `mapG S hS (v, c) ∈ polytopeGc lam c`. -/
theorem mapG_mem_polytopeGc {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    mapG S hSQ.isHermitian (v, c) ∈ polytopeGc lam c := by
  have hS := hSQ.isHermitian
  have heig_diag := eigenvaluesInc_of_eigenbasis hlam hSQ
  have hG : mapG S hS (v, c) ∈ polytopeG lam := by
    have hfwd := cauchy_interlacing_forward hS v c
    simpa only [heig_diag] using hfwd
  refine ⟨hG, ?_⟩
  rw [sum_mapG hS v c]
  have htr : RCLike.re S.trace = ∑ j : Fin n, lam j := by
    have h1 := sum_eigenvaluesInc_eq_trace hS
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦ heig_diag j
  rw [htr]

/-- Slice inclusion for `G^{r, c}`: if `‖v‖ = r`, then `mapG S hS (v, c) ∈ polytopeGrc lam r c`. -/
theorem mapG_mem_polytopeGrc {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : EuclideanSpace 𝕜 (Fin n)} {r : ℝ} (hv : ‖v‖ = r) (c : ℝ) :
    mapG S hSQ.isHermitian (v, c) ∈ polytopeGrc lam r c := by
  refine ⟨mapG_mem_polytopeGc hlam hSQ v c, ?_⟩
  have hS := hSQ.isHermitian
  have heig_diag := eigenvaluesInc_of_eigenbasis hlam hSQ
  have hsq : ∑ j : Fin (n + 1), (mapG S hS (v, c) j) ^ 2 = ‖mapG S hS (v, c)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  rw [hsq, norm_sq_mapG hS v c, hv]
  have htr2 : RCLike.re (S * S).trace = ∑ k : Fin n, lam k ^ 2 := by
    have h1 := sum_sq_eigenvaluesInc_eq_trace_sq hS
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [heig_diag k]
  rw [htr2]

end ForwardInterlacing

end Papers.arxiv_2108_06285
