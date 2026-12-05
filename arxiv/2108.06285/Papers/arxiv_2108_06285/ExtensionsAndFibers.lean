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

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2108_06285.Defs
public import Papers.arxiv_2108_06285.ForwardInterlacing
public import Papers.arxiv_2108_06285.RankOneHomeomorphism

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2108_06285.BorderedRegularity
import Papers.arxiv_2108_06285.BoundaryReduction
import Papers.arxiv_2108_06285.RankOneRegularity
import Papers.arxiv_2108_06285.RealAnalysisLemma

/-!
# Extensions, Fiber Equivalence, and Real/Complex Fiber Structure

Proves Theorem `` (1) and (2) of Leite–Tomei for the global extensions
`mapF : 𝕜ⁿ → polytopeF lam` and `mapG : 𝕜ⁿ × ℝ → polytopeG lam` over `𝕜 = ℝ` and `𝕜 = ℂ`:

- **Extensions, fiber equivalence, and sphere invariance (`` (1))**:
  `mapF_mem_polytopeF_of_eigenbasis`, `mapG_mem_polytopeG_of_eigenbasis`,
  `mapF_eq_iff_absOrthant_eq`, `mapG_eq_iff_absOrthant_eq`, `norm_eq_of_mapF_eq`, and
  `norm_eq_of_mapG_eq`.
- **Zero eigenbasis coordinates and shared eigenvalues**:
  `zeroCoordCount`, `card_nonzeroCoord_eq`, `zeroCoordCount_eq_card_orthantFace`,
  `zeroCoordCount_eq_card_shared_eigenvalues_mapF`, and
  `zeroCoordCount_eq_card_shared_eigenvalues_mapG`.
- **Real fibers (`` (2), `𝕜 = ℝ`)**:
  `fiberEquivSignReal`, `card_preimage_mapF_real`, and `card_preimage_mapG_real`, proving that
  every fiber over a point whose unique positive-orthant representative has `k` zero eigenbasis
  coordinates has cardinality `2 ^ (n - k)`.
- **Complex fibers (`` (2), `𝕜 = ℂ`)**:
  `fiberHomeomorphTorusComplex`, `homeomorph_preimage_mapF_complex`, and
  `homeomorph_preimage_mapG_complex`, proving that every complex fiber is homeomorphic to an
  `(n - k)`-torus `({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`.
- **Off-crease specialization and complex fiber dimension counterexample**:
  `polytopeFFaceCount`, `zeroCoordCount_eq_polytopeFFaceCount_of_strictMono`, and
  `teoremadois_complex_fiber_dim_counterexample`.

## Main declarations

- `Papers.arxiv_2108_06285.mapF_mem_polytopeF_of_eigenbasis`,
  `Papers.arxiv_2108_06285.mapG_mem_polytopeG_of_eigenbasis`,
  `Papers.arxiv_2108_06285.mapF_eq_iff_absOrthant_eq`,
  `Papers.arxiv_2108_06285.mapG_eq_iff_absOrthant_eq`,
  `Papers.arxiv_2108_06285.norm_eq_of_mapF_eq`,
  `Papers.arxiv_2108_06285.norm_eq_of_mapG_eq`: Theorem `` (1).
- `Papers.arxiv_2108_06285.zeroCoordCount`, `Papers.arxiv_2108_06285.fiberEquivSignReal`,
  `Papers.arxiv_2108_06285.card_preimage_mapF_real`,
  `Papers.arxiv_2108_06285.card_preimage_mapG_real`,
  `Papers.arxiv_2108_06285.fiberHomeomorphTorusComplex`,
  `Papers.arxiv_2108_06285.homeomorph_preimage_mapF_complex`,
  `Papers.arxiv_2108_06285.homeomorph_preimage_mapG_complex`: Theorem `` (2).
- `Papers.arxiv_2108_06285.teoremadois_complex_fiber_dim_counterexample`: counterexample to the
  `(n - k - 1)`-torus formula in Theorem `` (2).

## Source correspondence

- Section 5, Theorem `` (1) & (2): `mapF_mem_polytopeF_of_eigenbasis`,
  `mapG_mem_polytopeG_of_eigenbasis`, `mapF_eq_iff_absOrthant_eq`, `mapG_eq_iff_absOrthant_eq`,
  `norm_eq_of_mapF_eq`, `norm_eq_of_mapG_eq`, `fiberEquivSignReal`, `card_preimage_mapF_real`,
  `card_preimage_mapG_real`, `fiberHomeomorphTorusComplex`, `homeomorph_preimage_mapF_complex`,
  `homeomorph_preimage_mapG_complex`.

## Formalization Notes

- In Theorem `` (2) (Section 5), the torus dimension for `𝕜 = ℂ` is stated as
  `n - k - 1` rather than `n - k` (`teoremadois_complex_fiber_dim_counterexample` exhibits `n = 2`,
  `k = 0`, where the complex fiber is a `2`-torus rather than a `1`-torus).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace Papers.arxiv_2108_06285

section BorderedHomeomorphismHelpers

private def homeomorphOfClosedMapLocal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_bij : Function.Bijective f)
    (hf_closed : IsClosedMap f) : X ≃ₜ Y :=
  let eqv : X ≃ Y := Equiv.ofBijective f hf_bij
  { toEquiv := eqv
    continuous_toFun := hf_cont
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro s hs
      have himg : eqv.symm ⁻¹' s = f '' s := by
        ext y
        simp only [mem_preimage, mem_image]
        refine ⟨fun hy ↦ ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩
        change eqv.symm (eqv x) ∈ s
        simpa using hx
      change IsClosed (eqv.symm ⁻¹' s)
      rw [himg]
      exact hf_closed s hs }

private lemma insertNth_removeIdx_of_apply_eq_local {m : ℕ} (k : Fin (m + 1))
    {μ : EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ} (hk : μ k = c) :
    WithLp.toLp 2 (k.insertNth (α := fun _ ↦ ℝ) c (removeIdx k μ).ofLp) = μ :=
  WithLp.ofLp_injective 2
    ((Fin.insertNth_eq_iff (α := fun _ ↦ ℝ)).mpr ⟨hk.symm, rfl⟩)

private lemma eq_of_insertNth_castSucc_eq_succ_local {m : ℕ} (i : Fin (m + 1)) (c : ℝ)
    {x y : Fin (m + 1) → ℝ}
    (h : (Fin.castSucc i).insertNth (α := fun _ ↦ ℝ) c x =
      i.succ.insertNth (α := fun _ ↦ ℝ) c y) : x = y := by
  ext j
  by_cases hji : j = i
  · subst hji
    have h1 := congrFun h (Fin.castSucc j)
    have h2 := congrFun h j.succ
    have hs1 : (Fin.castSucc j).succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    have hs2 : j.succ.succAbove j = Fin.castSucc j :=
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    rw [Fin.insertNth_apply_same, ← hs2, Fin.insertNth_apply_succAbove] at h1
    rw [← hs1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h2
    exact h2.trans h1
  · rcases lt_or_gt_of_ne hji with hlt | hgt
    · have h1 := congrFun h (Fin.castSucc j)
      have hlt_nat : j.1 < i.1 := Fin.lt_def.mp hlt
      have hs1 : (Fin.castSucc i).succAbove j = Fin.castSucc j :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
      have hs2 : i.succ.succAbove j = Fin.castSucc j :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
      rw [← hs1, Fin.insertNth_apply_succAbove] at h1
      conv_rhs at h1 => rw [hs1, ← hs2, Fin.insertNth_apply_succAbove]
      exact h1
    · have h1 := congrFun h j.succ
      have hgt_nat : i.1 < j.1 := Fin.lt_def.mp hgt
      have hs1 : (Fin.castSucc i).succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
      have hs2 : i.succ.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
      rw [← hs1, Fin.insertNth_apply_succAbove] at h1
      conv_rhs at h1 => rw [hs1, ← hs2, Fin.insertNth_apply_succAbove]
      exact h1

private lemma eq_of_insertNth_pair_eq_local {m : ℕ} (i : Fin (m + 1)) (c : ℝ)
    {k k' : Fin (m + 2)}
    (hk : k = Fin.castSucc i ∨ k = i.succ) (hk' : k' = Fin.castSucc i ∨ k' = i.succ)
    {x y : Fin (m + 1) → ℝ}
    (h : k.insertNth (α := fun _ ↦ ℝ) c x = k'.insertNth (α := fun _ ↦ ℝ) c y) :
    x = y := by
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · ext j
    simpa using congrFun h ((Fin.castSucc i).succAbove j)
  · exact eq_of_insertNth_castSucc_eq_succ_local i c h
  · exact (eq_of_insertNth_castSucc_eq_succ_local i c h.symm).symm
  · ext j
    simpa using congrFun h (i.succ.succAbove j)

private lemma removeIdx_castSucc_mem_polytopeG_local {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (i : Fin (n + 1))
    {μ : EuclideanSpace ℝ (Fin (n + 2))} (hμ : μ ∈ polytopeG lam) :
    removeIdx (Fin.castSucc i) μ ∈ polytopeG (lam ∘ i.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hri : r.1 < i.1
  · have hsucc_r : i.succAbove r = Fin.castSucc r :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr hri)
    have hlow : (Fin.castSucc i).succAbove (Fin.castSucc r) =
        Fin.castSucc (Fin.castSucc r) :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hri))
    rw [hsucc_r, hlow]
    refine ⟨(hμ (Fin.castSucc r)).1, ?_⟩
    by_cases hr1 : r.1 + 1 < i.1
    · have hup : (Fin.castSucc i).succAbove r.succ = Fin.castSucc r.succ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hr1))
      rw [hup]
      exact (hμ (Fin.castSucc r)).2
    · have hle_i : Fin.castSucc i ≤ Fin.castSucc r.succ :=
        Fin.le_def.mpr (by simp; omega)
      have hup : (Fin.castSucc i).succAbove r.succ = r.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ hle_i
      have hup_eq : r.succ.succ = i.succ := Fin.ext (by simp; omega)
      rw [hup, hup_eq]
      exact (hlam (Fin.lt_def.mpr (by simpa using hri))).le.trans (hμ i).2
  · have hir : i.1 ≤ r.1 := Nat.le_of_not_lt hri
    have hsucc_r : i.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr hir)
    have hlow : (Fin.castSucc i).succAbove (Fin.castSucc r) = (Fin.castSucc r).succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hir))
    have hup : (Fin.castSucc i).succAbove r.succ = r.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
    rw [hsucc_r, hlow, hup]
    exact ⟨(hμ r.succ).1, (hμ r.succ).2⟩

private lemma removeIdx_succ_mem_polytopeG_local {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (i : Fin (n + 1))
    {μ : EuclideanSpace ℝ (Fin (n + 2))} (hμ : μ ∈ polytopeG lam) :
    removeIdx i.succ μ ∈ polytopeG (lam ∘ i.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hri : r.1 < i.1
  · have hsucc_r : i.succAbove r = Fin.castSucc r :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr hri)
    have hlow : i.succ.succAbove (Fin.castSucc r) = Fin.castSucc (Fin.castSucc r) :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
    have hup : i.succ.succAbove r.succ = Fin.castSucc r.succ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
    rw [hsucc_r, hlow, hup]
    exact ⟨(hμ (Fin.castSucc r)).1, (hμ (Fin.castSucc r)).2⟩
  · have hir : i.1 ≤ r.1 := Nat.le_of_not_lt hri
    have hsucc_r : i.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr hir)
    have hup : i.succ.succAbove r.succ = r.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
    rw [hsucc_r, hup]
    refine ⟨?_, (hμ r.succ).2⟩
    by_cases heq : r.1 = i.1
    · have hlow : i.succ.succAbove (Fin.castSucc r) = Fin.castSucc (Fin.castSucc r) :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
      have hlow_eq : Fin.castSucc (Fin.castSucc r) = Fin.castSucc i :=
        Fin.ext (by simp; omega)
      rw [hlow, hlow_eq]
      exact (hμ i).1.trans (hlam.monotone (Fin.le_def.mpr (by simp; omega)))
    · have hlow : i.succ.succAbove (Fin.castSucc r) = (Fin.castSucc r).succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
      rw [hlow]
      exact (hμ r.succ).1

private lemma tildeGHomeomorph_zero_local {lam : Fin 0 → ℝ} (_hlam : StrictMono lam) :
    ∃ (e : domainG 0 ≃ₜ polytopeG lam)
      (eInt : interior (domainG 0) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) × ℝ),
      (∀ pc : domainG 0, (e pc : EuclideanSpace ℝ (Fin 1)) = tildeG lam pc) ∧
      (∀ pc : interior (domainG 0),
        (eInt pc : EuclideanSpace ℝ (Fin 1)) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 0) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) := by
  have hdom_univ : domainG 0 = Set.univ := by
    ext pc
    simp only [mem_domainG_iff, mem_stdOrthant_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  have hpoly_univ : polytopeG lam = Set.univ := by
    ext μ
    exact iff_of_true (fun i ↦ Fin.elim0 i) trivial
  have htilde_eq : ∀ pc : EuclideanSpace ℝ (Fin 0) × ℝ,
      tildeG lam pc = WithLp.toLp 2 (fun _ : Fin 1 ↦ pc.2) := by
    intro pc
    have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1 pc.2
    have h0 : tildeG lam pc 0 = pc.2 := by
      simpa [tildeG_def, Matrix.trace_diagonal] using hsum
    ext j
    fin_cases j
    exact h0
  let gCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 0) × ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).smulRight ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) × ℝ := gCLM
  have hg_apply : ∀ μ : EuclideanSpace ℝ (Fin 1), g μ = (0, μ 0) := fun μ ↦
    Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i)) (mul_one _)
  have hg_diff : ContDiff ℝ ⊤ g := gCLM.contDiff
  let e : domainG 0 ≃ₜ polytopeG lam :=
    { toFun := fun pc ↦ ⟨tildeG lam pc.1, hpoly_univ ▸ Set.mem_univ _⟩
      invFun := fun μ ↦ ⟨g μ.1, hdom_univ ▸ Set.mem_univ _⟩
      left_inv := fun pc ↦ Subtype.ext <| by
        dsimp only
        rw [hg_apply]
        exact Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))
          (by simp [htilde_eq])
      right_inv := fun μ ↦ Subtype.ext <| by
        ext j
        fin_cases j
        simp [hg_apply, htilde_eq]
      continuous_toFun := ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_diff.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eInt : interior (domainG 0) ≃ₜ interior (polytopeG lam) :=
    { toFun := fun pc ↦ ⟨tildeG lam pc.1, by simp [hpoly_univ]⟩
      invFun := fun μ ↦ ⟨g μ.1, by simp [hdom_univ]⟩
      left_inv := fun pc ↦ Subtype.ext <| by
        dsimp only
        rw [hg_apply]
        exact Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))
          (by simp [htilde_eq])
      right_inv := fun μ ↦ Subtype.ext <| by
        ext j
        fin_cases j
        simp [hg_apply, htilde_eq]
      continuous_toFun := ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk
        fun _ ↦ by simp [hpoly_univ]
      continuous_invFun := (hg_diff.continuous.comp continuous_subtype_val).subtype_mk
        fun _ ↦ by simp [hdom_univ] }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hg_diff.contDiffOn⟩

private lemma tildeG_frontier_homeomorph_local {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam)
    (hbij_sub : ∀ i : Fin (n + 1),
      Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n) (polytopeG (lam ∘ i.succAbove))) :
    ∃ eB : frontier (domainG (n + 1)) ≃ₜ frontier (polytopeG lam),
      ∀ pc : frontier (domainG (n + 1)),
        (eB pc : EuclideanSpace ℝ (Fin (n + 1 + 1))) = tildeG lam pc.1 := by
  have hmaps : MapsTo (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) := by
    intro pc hpc
    rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion, Set.mem_iUnion] at hpc
    obtain ⟨i, hi⟩ := hpc.1
    let q : EuclideanSpace ℝ (Fin n) := removeIdx i pc.1
    have hpc_eq : pc = (insertZero i q, pc.2) :=
      Prod.ext (insertZero_removeIdx_of_apply_eq_zero i hi.2).symm rfl
    rw [hpc_eq]
    rcases le_total (tildeG (lam ∘ i.succAbove) (q, pc.2) i) (lam i) with hle | hge
    · obtain ⟨hpoly, hcoord⟩ := tildeG_insertZero_of_le_mem hlam i q pc.2 hle
      rw [frontier_polytopeG hlam]
      exact ⟨hpoly, i, Or.inr hcoord⟩
    · obtain ⟨hpoly, hcoord⟩ := tildeG_insertZero_of_ge_mem hlam i q pc.2 hge
      rw [frontier_polytopeG hlam]
      exact ⟨hpoly, i, Or.inl hcoord⟩
  have hsurj : SurjOn (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) := by
    intro μ hμ
    rw [frontier_polytopeG hlam] at hμ
    obtain ⟨hμ_poly, i, hcast | hsucc⟩ := hμ
    · let μHat : EuclideanSpace ℝ (Fin (n + 1)) := removeIdx (Fin.castSucc i) μ
      have hμHat : μHat ∈ polytopeG (lam ∘ i.succAbove) :=
        removeIdx_castSucc_mem_polytopeG_local hlam i hμ_poly
      obtain ⟨qc, hqcD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
      let pc : EuclideanSpace ℝ (Fin (n + 1)) × ℝ := (insertZero i qc.1, qc.2)
      have hpc_fr : pc ∈ frontier (domainG (n + 1)) := by
        rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion]
        refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, trivial⟩
        exact (insertZero_mem_orthantFace_iff i qc.1).mpr ((mem_domainG_iff n qc).mp hqcD)
      have hge : lam i ≤ tildeG (lam ∘ i.succAbove) (qc.1, qc.2) i := by
        have hidx : (Fin.castSucc i).succAbove i = i.succ :=
          Fin.succAbove_of_le_castSucc _ _ le_rfl
        change lam i ≤ tildeG (lam ∘ i.succAbove) qc i
        rw [htilde_hat]
        simp only [μHat, removeIdx_apply, hidx]
        exact (hμ_poly i).2
      refine ⟨pc, hpc_fr, ?_⟩
      change tildeG lam (insertZero i qc.1, qc.2) = μ
      rw [tildeG_insertZero_of_ge hlam i qc.1 qc.2 hge]
      change WithLp.toLp 2 ((Fin.castSucc i).insertNth (lam i)
        (tildeG (lam ∘ i.succAbove) qc).ofLp) = μ
      rw [htilde_hat]
      exact insertNth_removeIdx_of_apply_eq_local (Fin.castSucc i) hcast
    · let μHat : EuclideanSpace ℝ (Fin (n + 1)) := removeIdx i.succ μ
      have hμHat : μHat ∈ polytopeG (lam ∘ i.succAbove) :=
        removeIdx_succ_mem_polytopeG_local hlam i hμ_poly
      obtain ⟨qc, hqcD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
      let pc : EuclideanSpace ℝ (Fin (n + 1)) × ℝ := (insertZero i qc.1, qc.2)
      have hpc_fr : pc ∈ frontier (domainG (n + 1)) := by
        rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion]
        refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, trivial⟩
        exact (insertZero_mem_orthantFace_iff i qc.1).mpr ((mem_domainG_iff n qc).mp hqcD)
      have hle : tildeG (lam ∘ i.succAbove) (qc.1, qc.2) i ≤ lam i := by
        have hidx : i.succ.succAbove i = Fin.castSucc i :=
          Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
        change tildeG (lam ∘ i.succAbove) qc i ≤ lam i
        rw [htilde_hat]
        simp only [μHat, removeIdx_apply, hidx]
        exact (hμ_poly i).1
      refine ⟨pc, hpc_fr, ?_⟩
      change tildeG lam (insertZero i qc.1, qc.2) = μ
      rw [tildeG_insertZero_of_le hlam i qc.1 qc.2 hle]
      change WithLp.toLp 2 (i.succ.insertNth (lam i)
        (tildeG (lam ∘ i.succAbove) qc).ofLp) = μ
      rw [htilde_hat]
      exact insertNth_removeIdx_of_apply_eq_local i.succ hsucc
  have hinj : InjOn (tildeG lam) (frontier (domainG (n + 1))) := by
    intro pc hpc pc' hpc' heq
    rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant] at hpc hpc'
    obtain ⟨⟨hp_orth, i, hpi0⟩, _⟩ := hpc
    obtain ⟨⟨hp'_orth, _⟩, _⟩ := hpc'
    obtain ⟨j, hj⟩ := (tildeG_eq_lambda_iff hlam pc.1 pc.2 i).mpr hpi0
    have hpi'0 : pc'.1 i = 0 :=
      (tildeG_eq_lambda_iff hlam pc'.1 pc'.2 i).mp
        ⟨j, (congrFun (congrArg WithLp.ofLp heq) j).symm.trans hj⟩
    let q : EuclideanSpace ℝ (Fin n) := removeIdx i pc.1
    let q' : EuclideanSpace ℝ (Fin n) := removeIdx i pc'.1
    have hq_eq : insertZero i q = pc.1 := insertZero_removeIdx_of_apply_eq_zero i hpi0
    have hq'_eq : insertZero i q' = pc'.1 := insertZero_removeIdx_of_apply_eq_zero i hpi'0
    have hqD : (q, pc.2) ∈ domainG n := (mem_domainG_iff n (q, pc.2)).mpr fun r ↦
      hp_orth (i.succAbove r)
    have hq'D : (q', pc'.2) ∈ domainG n := (mem_domainG_iff n (q', pc'.2)).mpr fun r ↦
      hp'_orth (i.succAbove r)
    have hbranch : ∀ (r : EuclideanSpace ℝ (Fin n)) (d : ℝ),
        ∃ k : Fin (n + 2), (k = Fin.castSucc i ∨ k = i.succ) ∧
          (tildeG lam (insertZero i r, d)).ofLp =
            k.insertNth (α := fun _ ↦ ℝ) (lam i)
              (tildeG (lam ∘ i.succAbove) (r, d)).ofLp := by
      intro r d
      rcases le_total (tildeG (lam ∘ i.succAbove) (r, d) i) (lam i) with hle | hge
      · refine ⟨i.succ, Or.inr rfl, ?_⟩
        rw [tildeG_insertZero_of_le hlam i r d hle]
      · refine ⟨Fin.castSucc i, Or.inl rfl, ?_⟩
        rw [tildeG_insertZero_of_ge hlam i r d hge]
    obtain ⟨k, hk, hrepr⟩ := hbranch q pc.2
    obtain ⟨k', hk', hrepr'⟩ := hbranch q' pc'.2
    have hins_eq : k.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeG (lam ∘ i.succAbove) (q, pc.2)).ofLp =
        k'.insertNth (α := fun _ ↦ ℝ) (lam i)
          (tildeG (lam ∘ i.succAbove) (q', pc'.2)).ofLp := by
      rw [← hrepr, ← hrepr', hq_eq, hq'_eq]
      exact congrArg WithLp.ofLp heq
    have htilde_hat_eq : tildeG (lam ∘ i.succAbove) (q, pc.2) =
        tildeG (lam ∘ i.succAbove) (q', pc'.2) :=
      WithLp.ofLp_injective 2 (eq_of_insertNth_pair_eq_local i (lam i) hk hk' hins_eq)
    have hpair_eq : (q, pc.2) = (q', pc'.2) :=
      (hbij_sub i).2.1 hqD hq'D htilde_hat_eq
    rcases Prod.mk.inj hpair_eq with ⟨hq_same, hc_same⟩
    exact Prod.ext (by rw [← hq_eq, ← hq'_eq, hq_same]) hc_same
  let fB : frontier (domainG (n + 1)) → frontier (polytopeG lam) :=
    fun pc ↦ ⟨tildeG lam pc.1, hmaps pc.2⟩
  have hfB_cont : Continuous fB :=
    ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk _
  have hfB_bij : Function.Bijective fB := by
    refine ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨μ, hμ⟩
    obtain ⟨pc, hpc, rfl⟩ := hsurj hμ
    exact ⟨⟨pc, hpc⟩, rfl⟩
  have hfr_sub : frontier (domainG (n + 1)) ⊆ domainG (n + 1) :=
    (isClosed_domainG (n + 1)).frontier_eq ▸ Set.sdiff_subset
  have hfB_closed : IsClosedMap fB := by
    intro s hs
    have hs_closed : IsClosed (Subtype.val '' s) :=
      (isClosed_frontier.isClosedEmbedding_subtypeVal).isClosedMap s hs
    let sD : Set (domainG (n + 1)) := Subtype.val ⁻¹' (Subtype.val '' s)
    have hsD_closed : IsClosed sD := hs_closed.preimage continuous_subtype_val
    have himg_closed : IsClosed (((domainG (n + 1)).domRestrict (tildeG lam)) '' sD) :=
      (isProperMap_tildeG lam).isClosedMap sD hsD_closed
    rw [IsEmbedding.subtypeVal.isClosed_iff]
    refine ⟨((domainG (n + 1)).domRestrict (tildeG lam)) '' sD, himg_closed, ?_⟩
    ext μ
    simp only [mem_preimage, mem_image, Set.domRestrict_apply, fB, sD]
    constructor
    · rintro ⟨⟨pc, hpcD⟩, ⟨⟨pc', hpc'_fr⟩, hpc'_s, hpc'_eq⟩, hμ_eq⟩
      subst hpc'_eq
      exact ⟨⟨pc', hpc'_fr⟩, hpc'_s, Subtype.ext hμ_eq⟩
    · rintro ⟨⟨pc, hpc_fr⟩, hp_s, rfl⟩
      exact ⟨⟨pc, hfr_sub hpc_fr⟩, ⟨⟨pc, hpc_fr⟩, hp_s, rfl⟩, rfl⟩
  exact ⟨homeomorphOfClosedMapLocal hfB_cont hfB_bij hfB_closed, fun _ ↦ rfl⟩

private lemma tildeGHomeomorph_local {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ∃ (e : domainG n ≃ₜ polytopeG lam)
      (eInt : interior (domainG n) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ pc : domainG n, (e pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ pc : interior (domainG n),
        (eInt pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) := by
  induction n with
  | zero => exact tildeGHomeomorph_zero_local hlam
  | succ n ih =>
    have hbij_sub : ∀ i : Fin (n + 1),
        Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n)
          (polytopeG (lam ∘ i.succAbove)) := by
      intro i
      obtain ⟨eHat, _, _, heHat, _, _, _⟩ := ih (hlam.comp (Fin.strictMono_succAbove i))
      refine ⟨fun pc hpc ↦ ?_, fun pc₁ hpc₁ pc₂ hpc₂ hpeq ↦ ?_, fun μ hμ ↦ ?_⟩
      · rw [← heHat ⟨pc, hpc⟩]
        exact (eHat ⟨pc, hpc⟩).2
      · have hsub : eHat ⟨pc₁, hpc₁⟩ = eHat ⟨pc₂, hpc₂⟩ :=
          Subtype.ext ((heHat ⟨pc₁, hpc₁⟩).trans (hpeq.trans (heHat ⟨pc₂, hpc₂⟩).symm))
        exact congrArg Subtype.val (eHat.injective hsub)
      · refine ⟨(eHat.symm ⟨μ, hμ⟩).1, (eHat.symm ⟨μ, hμ⟩).2, ?_⟩
        rw [← heHat (eHat.symm ⟨μ, hμ⟩)]
        exact congrArg Subtype.val (eHat.apply_symm_apply ⟨μ, hμ⟩)
    exact homeomorph_of_proper_localDiffeo
      (isClosed_domainG (n + 1)) (convex_domainG (n + 1))
      (isClosed_polytopeG lam) (convex_polytopeG lam)
      le_top
      (continuous_tildeG lam).continuousOn (isProperMap_tildeG lam)
      (contDiffOn_tildeG_interior hlam)
      (fun _ hpc ↦ isInvertible_fderiv_tildeG hlam hpc)
      (exists_mem_interior_tildeG_mem_interior hlam)
      (tildeG_frontier_homeomorph_local hlam hbij_sub)
      (fun _ hpc ↦ tildeG_notMem_frontier_of_mem_interior hlam hpc)

private lemma mapGHomeomorph_local {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ e : (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ polytopeG lam,
      ∀ vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ),
        (e vc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1 := by
  obtain ⟨eDiag, _, _, heDiag, _, _, _⟩ := tildeGHomeomorph_local hlam
  let domEq : domainG n ≃ₜ (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) :=
    (Homeomorph.Set.prod (stdOrthant n) (Set.univ : Set ℝ)).trans
      (((orthantCoordHomeomorph hSQ.unitary).prodCongr (Homeomorph.refl (Set.univ : Set ℝ))).trans
        (Homeomorph.Set.prod (positiveOrthant Q) (Set.univ : Set ℝ)).symm)
  let e : (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ polytopeG lam :=
    domEq.symm.trans eDiag
  refine ⟨e, fun vc ↦ ?_⟩
  let pc : domainG n := domEq.symm vc
  have hvc : vc.1 = (orthantCoordMap Q hSQ.unitary pc.1.1, pc.1.2) := by
    have happ := congrArg Subtype.val (domEq.apply_symm_apply vc)
    rw [← happ]
    rfl
  change (eDiag pc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1
  rw [heDiag pc, hvc, mapG_orthantCoordMap hSQ pc.1.1 pc.1.2]

end BorderedHomeomorphismHelpers

section ExtensionsAndEquivalence

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Theorem `` (1) (image of `mapF`)**: for any Hermitian matrix `S` with
simple ascending spectrum `lam` and eigenbasis matrix `Q`, `mapF S hS` maps all of `𝕜ⁿ` into
`polytopeF lam`. -/
theorem mapF_mem_polytopeF_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    mapF S hSQ.isHermitian v ∈ polytopeF lam := by
  have hfwd := standard_interlacing_forward hSQ.isHermitian v
  have heig : (fun i : Fin n ↦
      hSQ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = lam :=
    funext (eigenvaluesInc_of_eigenbasis hlam.monotone hSQ)
  simpa only [heig] using hfwd

/-- **Theorem `` (1) (image of `mapG`)**: for any Hermitian matrix `S` with
simple ascending spectrum `lam` and eigenbasis matrix `Q`, `mapG S hS` maps all of `𝕜ⁿ × ℝ` into
`polytopeG lam`. -/
theorem mapG_mem_polytopeG_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    mapG S hSQ.isHermitian (v, c) ∈ polytopeG lam := by
  have hfwd := cauchy_interlacing_forward hSQ.isHermitian v c
  have heig : (fun i : Fin n ↦
      hSQ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = lam :=
    funext (eigenvaluesInc_of_eigenbasis hlam.monotone hSQ)
  simpa only [heig] using hfwd

/-- **Theorem `` (1) (fiber equivalence for `mapF`)**: two vectors `v, w ∈ 𝕜ⁿ`
have the same `mapF` image if and only if `absOrthant Q v = absOrthant Q w`. -/
theorem mapF_eq_iff_absOrthant_eq {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v w : EuclideanSpace 𝕜 (Fin n)) :
    mapF S hSQ.isHermitian v = mapF S hSQ.isHermitian w ↔ absOrthant Q v = absOrthant Q w := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := mapFHomeomorph hlam hSQ
    let va : positiveOrthant Q := ⟨absOrthant Q v, absOrthant_mem_positiveOrthant Q v⟩
    let wa : positiveOrthant Q := ⟨absOrthant Q w, absOrthant_mem_positiveOrthant Q w⟩
    have he_eq : (e va : EuclideanSpace ℝ (Fin n)) = (e wa : EuclideanSpace ℝ (Fin n)) := by
      rw [he va, he wa, ← mapF_absOrthant hSQ v, ← mapF_absOrthant hSQ w, h]
    exact congrArg Subtype.val (e.injective (Subtype.ext he_eq))
  · intro h
    rw [mapF_absOrthant hSQ v, h, ← mapF_absOrthant hSQ w]

/-- **Theorem `` (1) (fiber equivalence for `mapG`)**: two pairs
`(v, c), (w, d) ∈ 𝕜ⁿ × ℝ` have the same `mapG` image if and only if
`absOrthant Q v = absOrthant Q w` and `c = d`. -/
theorem mapG_eq_iff_absOrthant_eq {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v w : EuclideanSpace 𝕜 (Fin n)) (c d : ℝ) :
    mapG S hSQ.isHermitian (v, c) = mapG S hSQ.isHermitian (w, d) ↔
      absOrthant Q v = absOrthant Q w ∧ c = d := by
  constructor
  · intro h
    have hsum : ∑ i : Fin (n + 1), mapG S hSQ.isHermitian (v, c) i =
        ∑ i : Fin (n + 1), mapG S hSQ.isHermitian (w, d) i :=
      Finset.sum_congr rfl fun i _ ↦ congrFun (congrArg WithLp.ofLp h) i
    rw [sum_mapG hSQ.isHermitian v c, sum_mapG hSQ.isHermitian w d] at hsum
    have hcd : c = d := add_left_cancel hsum
    subst hcd
    refine ⟨?_, rfl⟩
    obtain ⟨e, he⟩ := mapGHomeomorph_local hlam hSQ
    let va : positiveOrthant Q ×ˢ (Set.univ : Set ℝ) :=
      ⟨(absOrthant Q v, c), ⟨absOrthant_mem_positiveOrthant Q v, trivial⟩⟩
    let wa : positiveOrthant Q ×ˢ (Set.univ : Set ℝ) :=
      ⟨(absOrthant Q w, c), ⟨absOrthant_mem_positiveOrthant Q w, trivial⟩⟩
    have he_eq : (e va : EuclideanSpace ℝ (Fin (n + 1))) =
        (e wa : EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [he va, he wa, ← mapG_absOrthant hSQ v c, ← mapG_absOrthant hSQ w c, h]
    exact congrArg (fun x : positiveOrthant Q ×ˢ (Set.univ : Set ℝ) ↦ x.1.1)
      (e.injective (Subtype.ext he_eq))
  · rintro ⟨habs, rfl⟩
    rw [mapG_absOrthant hSQ v c, habs, ← mapG_absOrthant hSQ w c]

/-- **Theorem `` (1) (sphere invariance for `mapF`)**: all points in a
`mapF`-fiber have the same Euclidean norm. -/
theorem norm_eq_of_mapF_eq {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v w : EuclideanSpace 𝕜 (Fin n)}
    (h : mapF S hSQ.isHermitian v = mapF S hSQ.isHermitian w) :
    ‖v‖ = ‖w‖ := by
  rw [← norm_absOrthant hSQ.unitary v, ← norm_absOrthant hSQ.unitary w,
    (mapF_eq_iff_absOrthant_eq hlam hSQ v w).mp h]

/-- **Theorem `` (1) (sphere invariance for `mapG`)**: all points in a
`mapG`-fiber have the same Euclidean norm in the vector component. -/
theorem norm_eq_of_mapG_eq {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v w : EuclideanSpace 𝕜 (Fin n)} {c d : ℝ}
    (h : mapG S hSQ.isHermitian (v, c) = mapG S hSQ.isHermitian (w, d)) :
    ‖v‖ = ‖w‖ := by
  rw [← norm_absOrthant hSQ.unitary v, ← norm_absOrthant hSQ.unitary w,
    ((mapG_eq_iff_absOrthant_eq hlam hSQ v w c d).mp h).1]

end ExtensionsAndEquivalence

section ZeroCoordinatesAndEigenvalueCoincidences

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma mem_orthantFace_iff_local (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ orthantFace n i ↔ p ∈ stdOrthant n ∧ p i = 0 := Iff.rfl

/-- Number of zero eigenbasis coordinates `(Qᴴ *ᵥ v.ofLp) i = 0`. -/
def zeroCoordCount (Q : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) : ℕ :=
  Finset.card (@Finset.filter (Fin n) (fun i ↦ (Qᴴ *ᵥ v.ofLp) i = 0)
    (Classical.decPred _) Finset.univ)

theorem zeroCoordCount_def (Q : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    zeroCoordCount Q v =
      Finset.card (@Finset.filter (Fin n) (fun i ↦ (Qᴴ *ᵥ v.ofLp) i = 0)
        (Classical.decPred _) Finset.univ) := rfl

/-- The number of nonzero eigenbasis coordinates equals `n - zeroCoordCount Q v`. -/
theorem card_nonzeroCoord_eq (Q : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    Fintype.card {i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} = n - zeroCoordCount Q v := by
  let P : Fin n → Prop := fun i ↦ (Qᴴ *ᵥ v.ofLp) i = 0
  let dec : DecidablePred P := Classical.decPred P
  let decNot : DecidablePred (fun i ↦ ¬ P i) := fun i ↦ @instDecidableNot _ (dec i)
  have hsum := @Fintype.card_congr _ _
    (@instFintypeSum _ _ (@Subtype.fintype _ _ dec _) (@Subtype.fintype _ _ decNot _)) _
    (Equiv.sumCompl P)
  rw [Fintype.card_sum, Fintype.card_fin] at hsum
  have hcompl :
      @Fintype.card {i : Fin n // ¬ P i} (@Subtype.fintype _ _ decNot _) =
      Fintype.card {i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} :=
    @Fintype.card_congr _ _ (@Subtype.fintype _ _ decNot _) _ (Equiv.refl _)
  have hz :
      @Fintype.card {i : Fin n // P i} (@Subtype.fintype _ _ dec _) =
      zeroCoordCount Q v := by
    rw [zeroCoordCount_def, ← @Fintype.card_subtype (Fin n) _ P (@Subtype.fintype _ _ dec _) dec]
  have hsum' :
      @Fintype.card {i : Fin n // P i} (@Subtype.fintype _ _ dec _) +
        @Fintype.card {i : Fin n // ¬ P i} (@Subtype.fintype _ _ decNot _) = n := by
    convert hsum using 2
  convert hcompl.symm.trans (Nat.eq_sub_of_add_eq' (hz ▸ hsum')) using 2

/-- Along `orthantCoordMap Q hQ p`, `zeroCoordCount` counts the zero coordinates of `p`. -/
theorem zeroCoordCount_orthantCoordMap {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) (p : EuclideanSpace ℝ (Fin n)) :
    zeroCoordCount Q (orthantCoordMap Q hQ p) =
      Finset.card (@Finset.filter (Fin n) (fun i ↦ p i = 0)
        (Classical.decPred _) Finset.univ) := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
  rw [zeroCoordCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmul : (Qᴴ *ᵥ (orthantCoordMap Q hQ p).ofLp) i = (p i : 𝕜) := by
    change (Qᴴ *ᵥ (Q *ᵥ fun j ↦ (p j : 𝕜))) i = (p i : 𝕜)
    rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  rw [hmul]
  exact RCLike.ofReal_eq_zero

/-- For `p ∈ stdOrthant n`, `zeroCoordCount Q (orthantCoordMap Q hQ p)` equals the number of
coordinate faces `orthantFace n i` containing `p`. -/
theorem zeroCoordCount_eq_card_orthantFace {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ stdOrthant n) :
    zeroCoordCount Q (orthantCoordMap Q hQ p) =
      Finset.card (@Finset.filter (Fin n) (fun i ↦ p ∈ orthantFace n i)
        (Classical.decPred _) Finset.univ) := by
  rw [zeroCoordCount_orthantCoordMap hQ p]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_orthantFace_iff_local]
  exact ⟨fun hi ↦ ⟨hp, hi⟩, fun h ↦ h.2⟩

/-- For `v ∈ positiveOrthant Q`, `zeroCoordCount Q v.1` equals the number of eigenvalues of `S`
shared by `mapF S hS v.1`. -/
theorem zeroCoordCount_eq_card_shared_eigenvalues_mapF {S Q : Matrix (Fin n) (Fin n) 𝕜}
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v : positiveOrthant Q) :
    zeroCoordCount Q v.1 =
      Finset.card (@Finset.filter (Fin n)
        (fun i ↦ ∃ j : Fin n, mapF S hSQ.isHermitian v.1 j = lam i)
        (Classical.decPred _) Finset.univ) := by
  obtain ⟨p, _, hv⟩ := (mem_positiveOrthant_iff hSQ.unitary v.1).mp v.2
  rw [← hv, zeroCoordCount_orthantCoordMap hSQ.unitary p]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapF_orthantCoordMap hSQ p]
  exact (tildeF_eq_lambda_iff hlam p i).symm

/-- For `v ∈ positiveOrthant Q`, `zeroCoordCount Q v.1` equals the number of eigenvalues of `S`
shared by `mapG S hS (v.1, c)`. -/
theorem zeroCoordCount_eq_card_shared_eigenvalues_mapG {S Q : Matrix (Fin n) (Fin n) 𝕜}
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    (v : positiveOrthant Q) (c : ℝ) :
    zeroCoordCount Q v.1 =
      Finset.card (@Finset.filter (Fin n)
        (fun i ↦ ∃ j : Fin (n + 1), mapG S hSQ.isHermitian (v.1, c) j = lam i)
        (Classical.decPred _) Finset.univ) := by
  obtain ⟨p, _, hv⟩ := (mem_positiveOrthant_iff hSQ.unitary v.1).mp v.2
  rw [← hv, zeroCoordCount_orthantCoordMap hSQ.unitary p]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapG_orthantCoordMap hSQ p c]
  exact (tildeG_eq_lambda_iff hlam p c i).symm

end ZeroCoordinatesAndEigenvalueCoincidences

section RealFibers

variable {n : ℕ}

private lemma coord_nonneg_of_mem_positiveOrthant_real {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ positiveOrthant Q) (k : Fin n) :
    0 ≤ (Qᴴ *ᵥ v.ofLp) k := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
  obtain ⟨p, hp, rfl⟩ := hv
  change 0 ≤ (Qᴴ *ᵥ (Q *ᵥ fun i ↦ (p i : ℝ))) k
  rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  exact hp k

/-- **Theorem `` (2) (real fiber sign parametrization)**: for an orthogonal
matrix `Q` and `v ∈ positiveOrthant Q`, `{w : EuclideanSpace ℝ (Fin n) | absOrthant Q w = v}` is
in explicit bijection with sign choices on the nonzero `Q`-eigenbasis coordinates of `v`. -/
def fiberEquivSignReal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ positiveOrthant Q) :
    {w : EuclideanSpace ℝ (Fin n) | absOrthant Q w = v} ≃
      ({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Bool) where
  toFun w i := decide (0 ≤ (Qᴴ *ᵥ w.1.ofLp) i.1)
  invFun s :=
    ⟨WithLp.toLp 2 (Q *ᵥ fun i ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0
        else if s ⟨i, hi⟩ then (Qᴴ *ᵥ v.ofLp) i else -(Qᴴ *ᵥ v.ofLp) i), by
      have hQQ : Qᴴ * Q = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
      have hQ1 : Q * Qᴴ = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hQ)
      let c : Fin n → ℝ := fun i ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0
        else if s ⟨i, hi⟩ then (Qᴴ *ᵥ v.ofLp) i else -(Qᴴ *ᵥ v.ofLp) i
      have hmul : Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp = c := by
        change Qᴴ *ᵥ (Q *ᵥ c) = c
        rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      have habs : (fun j ↦ ‖(Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp) j‖) = Qᴴ *ᵥ v.ofLp := by
        ext j
        rw [hmul]
        dsimp only [c]
        split_ifs with hj hs
        · rw [norm_zero, hj]
        · rw [Real.norm_eq_abs, abs_of_nonneg (coord_nonneg_of_mem_positiveOrthant_real hQ hv j)]
        · rw [Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (coord_nonneg_of_mem_positiveOrthant_real hQ hv j)]
      change WithLp.toLp 2 (Q *ᵥ fun j ↦ ‖(Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp) j‖) = v
      rw [habs]
      ext j
      change (Q *ᵥ (Qᴴ *ᵥ v.ofLp)) j = v.ofLp j
      rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]⟩
  left_inv w := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
    have hQ1 : Q * Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hQ)
    have hv_coord : ∀ i : Fin n, (Qᴴ *ᵥ v.ofLp) i = |(Qᴴ *ᵥ w.1.ofLp) i| := fun i ↦ by
      have hw := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ (Qᴴ *ᵥ u.ofLp) i) w.2.symm
      dsimp only at hw
      rw [hw]
      change (Qᴴ *ᵥ (Q *ᵥ fun j ↦ ‖(Qᴴ *ᵥ w.1.ofLp) j‖)) i = |(Qᴴ *ᵥ w.1.ofLp) i|
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, Real.norm_eq_abs]
    have hcoef : (fun i : Fin n ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0
        else if decide (0 ≤ (Qᴴ *ᵥ w.1.ofLp) i) then (Qᴴ *ᵥ v.ofLp) i
        else -(Qᴴ *ᵥ v.ofLp) i) = Qᴴ *ᵥ w.1.ofLp := by
      ext i
      split_ifs with hi hnonneg
      · rw [hv_coord i, abs_eq_zero] at hi
        exact hi.symm
      · rw [hv_coord i, abs_of_nonneg (of_decide_eq_true hnonneg)]
      · have hlt : (Qᴴ *ᵥ w.1.ofLp) i < 0 :=
          lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hnonneg))
        rw [hv_coord i, abs_of_neg hlt, neg_neg]
    apply Subtype.ext
    dsimp only
    rw [hcoef]
    ext i
    change (Q *ᵥ (Qᴴ *ᵥ w.1.ofLp)) i = w.1.ofLp i
    rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  right_inv s := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
    ext i
    have hmul : (Qᴴ *ᵥ (Q *ᵥ fun j ↦
        if hj : (Qᴴ *ᵥ v.ofLp) j = 0 then 0
        else if s ⟨j, hj⟩ then (Qᴴ *ᵥ v.ofLp) j else -(Qᴴ *ᵥ v.ofLp) j)) i.1 =
        if s i then (Qᴴ *ᵥ v.ofLp) i.1 else -(Qᴴ *ᵥ v.ofLp) i.1 := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      by_cases h0 : (Qᴴ *ᵥ v.ofLp) i.1 = 0
      · exact absurd h0 i.2
      · exact dite_eq_right fun h ↦ absurd h h0
    change decide (0 ≤ (Qᴴ *ᵥ (Q *ᵥ fun j ↦
        if hj : (Qᴴ *ᵥ v.ofLp) j = 0 then 0
        else if s ⟨j, hj⟩ then (Qᴴ *ᵥ v.ofLp) j else -(Qᴴ *ᵥ v.ofLp) j)) i.1) = s i
    rw [hmul]
    have hpos : 0 < (Qᴴ *ᵥ v.ofLp) i.1 :=
      lt_of_le_of_ne (coord_nonneg_of_mem_positiveOrthant_real hQ hv i.1) (Ne.symm i.2)
    cases hsi : s i
    · rw [ite_eq_right (fun h ↦ absurd h Bool.false_ne_true),
        decide_eq_false (not_le.mpr (neg_lt_zero.mpr hpos))]
    · simp only [↓reduceIte, decide_eq_true hpos.le]

/-- **Theorem `` (2) (real `mapF`-fiber cardinality along an orthant
representative)**: if `v ∈ positiveOrthant Q` satisfies `mapF S hS v = μ`, then the real fiber
`{w : EuclideanSpace ℝ (Fin n) | mapF S hS w = μ}` is finite of cardinality
`2 ^ (n - zeroCoordCount Q v)`. -/
theorem card_preimage_mapF_real_of_orthant {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : positiveOrthant Q} {μ : EuclideanSpace ℝ (Fin n)}
    (hvμ : mapF S hSQ.isHermitian v.1 = μ) :
    Finite {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} ∧
      Nat.card {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} =
        2 ^ (n - zeroCoordCount Q v.1) := by
  have hv_abs : absOrthant Q v.1 = v.1 := (absOrthant_eq_self_iff hSQ.unitary).mpr v.2
  have hfib_iff : ∀ w : EuclideanSpace ℝ (Fin n),
      mapF S hSQ.isHermitian w = μ ↔ absOrthant Q w = v.1 := fun w ↦ by
    rw [← hvμ, mapF_eq_iff_absOrthant_eq hlam hSQ w v.1, hv_abs]
  let setEqv : {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} ≃
      {w : EuclideanSpace ℝ (Fin n) | absOrthant Q w = v.1} :=
    { toFun := fun w ↦ ⟨w.1, (hfib_iff w.1).mp w.2⟩
      invFun := fun w ↦ ⟨w.1, (hfib_iff w.1).mpr w.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eqv : {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} ≃
      ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Bool) :=
    setEqv.trans (fiberEquivSignReal hSQ.unitary v.2)
  refine ⟨Finite.of_equiv _ eqv.symm, ?_⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    card_nonzeroCoord_eq Q v.1]

/-- **Theorem `` (2) (real `mapF`-fiber cardinality)**: for every
`μ ∈ polytopeF lam`, there exists a unique `v ∈ positiveOrthant Q` with `mapF S hS v = μ`, and the
real fiber `{w : EuclideanSpace ℝ (Fin n) | mapF S hS w = μ}` is finite of cardinality
`2 ^ (n - zeroCoordCount Q v)`. -/
theorem card_preimage_mapF_real {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ polytopeF lam) :
    ∃ v : positiveOrthant Q, mapF S hSQ.isHermitian v.1 = μ ∧
      Finite {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} ∧
      Nat.card {w : EuclideanSpace ℝ (Fin n) | mapF S hSQ.isHermitian w = μ} =
        2 ^ (n - zeroCoordCount Q v.1) := by
  obtain ⟨e, he⟩ := mapFHomeomorph hlam hSQ
  let v : positiveOrthant Q := e.symm ⟨μ, hμ⟩
  have hvμ : mapF S hSQ.isHermitian v.1 = μ := by
    rw [← he v]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨μ, hμ⟩)
  exact ⟨v, hvμ, card_preimage_mapF_real_of_orthant hlam hSQ hvμ⟩

/-- **Theorem `` (2) (real `mapG`-fiber cardinality along an orthant
representative)**: if `v ∈ positiveOrthant Q` and `c : ℝ` satisfy `mapG S hS (v, c) = μ`, then the
real fiber `{wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hS wc = μ}` is finite of cardinality
`2 ^ (n - zeroCoordCount Q v)`. -/
theorem card_preimage_mapG_real_of_orthant {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : positiveOrthant Q} {c : ℝ} {μ : EuclideanSpace ℝ (Fin (n + 1))}
    (hvμ : mapG S hSQ.isHermitian (v.1, c) = μ) :
    Finite {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ∧
      Nat.card {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} =
        2 ^ (n - zeroCoordCount Q v.1) := by
  have hv_abs : absOrthant Q v.1 = v.1 := (absOrthant_eq_self_iff hSQ.unitary).mpr v.2
  let projEquiv : {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ≃
      {w : EuclideanSpace ℝ (Fin n) | absOrthant Q w = v.1} :=
    { toFun := fun wc ↦
        ⟨wc.1.1, hv_abs ▸ ((mapG_eq_iff_absOrthant_eq hlam hSQ wc.1.1 v.1 wc.1.2 c).mp
          (wc.2.trans hvμ.symm)).1⟩
      invFun := fun w ↦
        ⟨(w.1, c),
          ((mapG_eq_iff_absOrthant_eq hlam hSQ w.1 v.1 c c).mpr
            ⟨w.2.trans hv_abs.symm, rfl⟩).trans hvμ⟩
      left_inv := fun wc ↦ by
        have hc : wc.1.2 = c :=
          ((mapG_eq_iff_absOrthant_eq hlam hSQ wc.1.1 v.1 wc.1.2 c).mp (wc.2.trans hvμ.symm)).2
        exact Subtype.ext (Prod.ext rfl hc.symm)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eqv : {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ≃
      ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Bool) :=
    projEquiv.trans (fiberEquivSignReal hSQ.unitary v.2)
  refine ⟨Finite.of_equiv _ eqv.symm, ?_⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    card_nonzeroCoord_eq Q v.1]

/-- **Theorem `` (2) (real `mapG`-fiber cardinality)**: for every
`μ ∈ polytopeG lam`, there exist unique `v ∈ positiveOrthant Q` and `c : ℝ` with
`mapG S hS (v, c) = μ`, and the real fiber
`{wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hS wc = μ}` is finite of cardinality
`2 ^ (n - zeroCoordCount Q v)`. -/
theorem card_preimage_mapG_real {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeG lam) :
    ∃ (v : positiveOrthant Q) (c : ℝ), mapG S hSQ.isHermitian (v.1, c) = μ ∧
      Finite {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ∧
      Nat.card {wc : EuclideanSpace ℝ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} =
        2 ^ (n - zeroCoordCount Q v.1) := by
  obtain ⟨e, he⟩ := mapGHomeomorph_local hlam hSQ
  let vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ) := e.symm ⟨μ, hμ⟩
  let v : positiveOrthant Q := ⟨vc.1.1, vc.2.1⟩
  let c : ℝ := vc.1.2
  have hvμ : mapG S hSQ.isHermitian (v.1, c) = μ := by
    change mapG S hSQ.isHermitian vc.1 = μ
    rw [← he vc]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨μ, hμ⟩)
  exact ⟨v, c, hvμ, card_preimage_mapG_real_of_orthant hlam hSQ hvμ⟩

end RealFibers

section ComplexFibers

variable {n : ℕ}

private lemma coord_ofReal_norm_of_mem_positiveOrthant_complex {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ positiveOrthant Q) (k : Fin n) :
    ((‖(Qᴴ *ᵥ v.ofLp) k‖ : ℝ) : ℂ) = (Qᴴ *ᵥ v.ofLp) k := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
  obtain ⟨p, hp, rfl⟩ := hv
  change ((‖(Qᴴ *ᵥ (Q *ᵥ fun j ↦ (p j : ℂ))) k‖ : ℝ) : ℂ) =
    (Qᴴ *ᵥ (Q *ᵥ fun j ↦ (p j : ℂ))) k
  rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hp k)]

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] (m : ℕ)
    (f : Fin m → α → ℂ) (hf : ∀ k : Fin m, Continuous (f k)) :
    Continuous (fun a : α ↦ ∑ k : Fin m, f k a) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih (fun k ↦ f k.castSucc) (fun k ↦ hf k.castSucc)).add (hf (Fin.last m))

/-- **Theorem `` (2) (complex fiber torus homeomorphism)**: for a unitary
matrix `Q` and `v ∈ positiveOrthant Q`, `{w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v}` is
homeomorphic to the torus `({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`. -/
def fiberHomeomorphTorusComplex {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ positiveOrthant Q) :
    {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v} ≃ₜ
      ({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle) where
  toFun w i :=
    ⟨(Qᴴ *ᵥ w.1.ofLp) i.1 / (Qᴴ *ᵥ v.ofLp) i.1, by
      have hQQ : Qᴴ * Q = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
      have hnorm_eq : ‖(Qᴴ *ᵥ v.ofLp) i.1‖ = ‖(Qᴴ *ᵥ w.1.ofLp) i.1‖ := by
        have hw := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ (Qᴴ *ᵥ u.ofLp) i.1) w.2.symm
        dsimp only at hw
        rw [hw]
        change ‖(Qᴴ *ᵥ (Q *ᵥ fun j ↦ (‖(Qᴴ *ᵥ w.1.ofLp) j‖ : ℂ))) i.1‖ = _
        rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, Complex.norm_real, Real.norm_of_nonneg
          (norm_nonneg _)]
      have hne : ‖(Qᴴ *ᵥ w.1.ofLp) i.1‖ ≠ 0 := hnorm_eq ▸ norm_ne_zero_iff.mpr i.2
      change (Qᴴ *ᵥ w.1.ofLp) i.1 / (Qᴴ *ᵥ v.ofLp) i.1 ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, hnorm_eq, div_self hne]⟩
  invFun z :=
    ⟨WithLp.toLp 2 (Q *ᵥ fun i ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0 else (z ⟨i, hi⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) i), by
      have hQQ : Qᴴ * Q = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
      have hQ1 : Q * Qᴴ = 1 := by
        simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hQ)
      let c : Fin n → ℂ := fun i ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0 else (z ⟨i, hi⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) i
      have hmul : Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp = c := by
        change Qᴴ *ᵥ (Q *ᵥ c) = c
        rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      have habs : (fun j ↦ ((‖(Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp) j‖ : ℝ) : ℂ)) =
          Qᴴ *ᵥ v.ofLp := by
        ext j
        rw [hmul]
        dsimp only [c]
        split_ifs with hj
        · rw [norm_zero, Complex.ofReal_zero, hj]
        · rw [norm_mul, Circle.norm_coe, one_mul,
            coord_ofReal_norm_of_mem_positiveOrthant_complex hQ hv j]
      change WithLp.toLp 2 (Q *ᵥ fun j ↦
          ((‖(Qᴴ *ᵥ (WithLp.toLp 2 (Q *ᵥ c)).ofLp) j‖ : ℝ) : ℂ)) = v
      rw [habs]
      ext j
      change (Q *ᵥ (Qᴴ *ᵥ v.ofLp)) j = v.ofLp j
      rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]⟩
  left_inv w := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
    have hQ1 : Q * Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hQ)
    have hnorm_eq : ∀ i : Fin n, ‖(Qᴴ *ᵥ v.ofLp) i‖ = ‖(Qᴴ *ᵥ w.1.ofLp) i‖ := fun i ↦ by
      have hw := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ (Qᴴ *ᵥ u.ofLp) i) w.2.symm
      dsimp only at hw
      rw [hw]
      change ‖(Qᴴ *ᵥ (Q *ᵥ fun j ↦ (‖(Qᴴ *ᵥ w.1.ofLp) j‖ : ℂ))) i‖ = _
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec, Complex.norm_real, Real.norm_of_nonneg
        (norm_nonneg _)]
    have hcoef : (fun i : Fin n ↦
        if hi : (Qᴴ *ᵥ v.ofLp) i = 0 then 0
        else ((Qᴴ *ᵥ w.1.ofLp) i / (Qᴴ *ᵥ v.ofLp) i) * (Qᴴ *ᵥ v.ofLp) i) =
        Qᴴ *ᵥ w.1.ofLp := by
      ext i
      split_ifs with hi
      · have hwi0 : ‖(Qᴴ *ᵥ w.1.ofLp) i‖ = 0 := by
          rw [← hnorm_eq i, hi, norm_zero]
        exact (norm_eq_zero.mp hwi0).symm
      · exact div_mul_cancel₀ _ hi
    apply Subtype.ext
    dsimp only
    rw [hcoef]
    ext i
    change (Q *ᵥ (Qᴴ *ᵥ w.1.ofLp)) i = w.1.ofLp i
    rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  right_inv z := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
    ext i
    have hmul : (Qᴴ *ᵥ (Q *ᵥ fun j ↦
        if hj : (Qᴴ *ᵥ v.ofLp) j = 0 then 0 else (z ⟨j, hj⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) j)) i.1 =
        (z i : ℂ) * (Qᴴ *ᵥ v.ofLp) i.1 := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
      by_cases h0 : (Qᴴ *ᵥ v.ofLp) i.1 = 0
      · exact absurd h0 i.2
      · exact dite_eq_right fun h ↦ absurd h h0
    change (Qᴴ *ᵥ (Q *ᵥ fun j ↦
        if hj : (Qᴴ *ᵥ v.ofLp) j = 0 then 0 else (z ⟨j, hj⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) j)) i.1 /
      (Qᴴ *ᵥ v.ofLp) i.1 = (z i : ℂ)
    rw [hmul, mul_div_cancel_right₀ _ i.2]
  continuous_toFun := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    have hcoord : Continuous (fun w : {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v} ↦
        (Qᴴ *ᵥ w.1.ofLp) i.1) := by
      change Continuous (fun w : {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v} ↦
        ∑ j : Fin n, Qᴴ i.1 j * w.1 j)
      refine continuous_sum_fin n
        (fun j (w : {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v}) ↦ Qᴴ i.1 j * w.1 j)
        fun j ↦ continuous_const.mul ?_
      exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) j).comp continuous_subtype_val
    exact hcoord.div_const _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    let toLpCLE := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toContinuousLinearEquiv.symm
    refine toLpCLE.continuous.comp (continuous_pi fun i ↦ ?_)
    change Continuous (fun z : ({j : Fin n // (Qᴴ *ᵥ v.ofLp) j ≠ 0} → Circle) ↦
      ∑ k : Fin n, Q i k *
        if hk : (Qᴴ *ᵥ v.ofLp) k = 0 then 0 else (z ⟨k, hk⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) k)
    refine continuous_sum_fin n
      (fun k (z : {j : Fin n // (Qᴴ *ᵥ v.ofLp) j ≠ 0} → Circle) ↦ Q i k *
        if hk : (Qᴴ *ᵥ v.ofLp) k = 0 then 0 else (z ⟨k, hk⟩ : ℂ) * (Qᴴ *ᵥ v.ofLp) k)
      fun k ↦ continuous_const.mul ?_
    by_cases hk : (Qᴴ *ᵥ v.ofLp) k = 0
    · exact Continuous.congr continuous_const fun _ ↦ (dite_eq_left hk).symm
    · exact Continuous.congr
        ((continuous_subtype_val.comp (continuous_apply ⟨k, hk⟩)).mul
          (continuous_const :
            Continuous fun _ : ({j : Fin n // (Qᴴ *ᵥ v.ofLp) j ≠ 0} → Circle) ↦
              (Qᴴ *ᵥ v.ofLp) k))
        fun _ ↦ by simp only [Pi.mul_apply, dite_eq_right hk]; rfl

/-- **Theorem `` (2) (complex `mapF`-fiber torus homeomorphism along an
orthant representative)**: if `v ∈ positiveOrthant Q` satisfies `mapF S hS v = μ`, then the complex
fiber `{w : EuclideanSpace ℂ (Fin n) | mapF S hS w = μ}` is homeomorphic to the torus
`({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`. -/
theorem homeomorph_preimage_mapF_complex_of_orthant {S Q : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : positiveOrthant Q} {μ : EuclideanSpace ℝ (Fin n)}
    (hvμ : mapF S hSQ.isHermitian v.1 = μ) :
    Nonempty ({w : EuclideanSpace ℂ (Fin n) | mapF S hSQ.isHermitian w = μ} ≃ₜ
      ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Circle)) := by
  have hv_abs : absOrthant Q v.1 = v.1 := (absOrthant_eq_self_iff hSQ.unitary).mpr v.2
  have hfib_iff : ∀ w : EuclideanSpace ℂ (Fin n),
      mapF S hSQ.isHermitian w = μ ↔ absOrthant Q w = v.1 := fun w ↦ by
    rw [← hvμ, mapF_eq_iff_absOrthant_eq hlam hSQ w v.1, hv_abs]
  let setHomeo : {w : EuclideanSpace ℂ (Fin n) | mapF S hSQ.isHermitian w = μ} ≃ₜ
      {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v.1} :=
    { toFun := fun w ↦ ⟨w.1, (hfib_iff w.1).mp w.2⟩
      invFun := fun w ↦ ⟨w.1, (hfib_iff w.1).mpr w.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact ⟨setHomeo.trans (fiberHomeomorphTorusComplex hSQ.unitary v.2)⟩

/-- **Theorem `` (2) (complex `mapF`-fiber torus homeomorphism)**: for every
`μ ∈ polytopeF lam`, there exists a unique `v ∈ positiveOrthant Q` with `mapF S hS v = μ`, and the
complex fiber `{w : EuclideanSpace ℂ (Fin n) | mapF S hS w = μ}` is homeomorphic to the
`(n - zeroCoordCount Q v)`-torus `({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`. -/
theorem homeomorph_preimage_mapF_complex {S Q : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ polytopeF lam) :
    ∃ v : positiveOrthant Q, mapF S hSQ.isHermitian v.1 = μ ∧
      Nonempty ({w : EuclideanSpace ℂ (Fin n) | mapF S hSQ.isHermitian w = μ} ≃ₜ
        ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Circle)) ∧
      Fintype.card {i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} = n - zeroCoordCount Q v.1 := by
  obtain ⟨e, he⟩ := mapFHomeomorph hlam hSQ
  let v : positiveOrthant Q := e.symm ⟨μ, hμ⟩
  have hvμ : mapF S hSQ.isHermitian v.1 = μ := by
    rw [← he v]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨μ, hμ⟩)
  exact ⟨v, hvμ, homeomorph_preimage_mapF_complex_of_orthant hlam hSQ hvμ,
    card_nonzeroCoord_eq Q v.1⟩

/-- **Theorem `` (2) (complex `mapG`-fiber torus homeomorphism along an
orthant representative)**: if `v ∈ positiveOrthant Q` and `c : ℝ` satisfy `mapG S hS (v, c) = μ`,
then the complex fiber `{wc : EuclideanSpace ℂ (Fin n) × ℝ | mapG S hS wc = μ}` is homeomorphic to
the torus `({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`. -/
theorem homeomorph_preimage_mapG_complex_of_orthant {S Q : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : positiveOrthant Q} {c : ℝ} {μ : EuclideanSpace ℝ (Fin (n + 1))}
    (hvμ : mapG S hSQ.isHermitian (v.1, c) = μ) :
    Nonempty ({wc : EuclideanSpace ℂ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ≃ₜ
      ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Circle)) := by
  have hv_abs : absOrthant Q v.1 = v.1 := (absOrthant_eq_self_iff hSQ.unitary).mpr v.2
  let projHomeo : {wc : EuclideanSpace ℂ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ≃ₜ
      {w : EuclideanSpace ℂ (Fin n) | absOrthant Q w = v.1} :=
    { toFun := fun wc ↦
        ⟨wc.1.1, hv_abs ▸ ((mapG_eq_iff_absOrthant_eq hlam hSQ wc.1.1 v.1 wc.1.2 c).mp
          (wc.2.trans hvμ.symm)).1⟩
      invFun := fun w ↦
        ⟨(w.1, c),
          ((mapG_eq_iff_absOrthant_eq hlam hSQ w.1 v.1 c c).mpr
            ⟨w.2.trans hv_abs.symm, rfl⟩).trans hvμ⟩
      left_inv := fun wc ↦ by
        have hc : wc.1.2 = c :=
          ((mapG_eq_iff_absOrthant_eq hlam hSQ wc.1.1 v.1 wc.1.2 c).mp (wc.2.trans hvμ.symm)).2
        exact Subtype.ext (Prod.ext rfl hc.symm)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  exact ⟨projHomeo.trans (fiberHomeomorphTorusComplex hSQ.unitary v.2)⟩

/-- **Theorem `` (2) (complex `mapG`-fiber torus homeomorphism)**: for every
`μ ∈ polytopeG lam`, there exist unique `v ∈ positiveOrthant Q` and `c : ℝ` with
`mapG S hS (v, c) = μ`, and the complex fiber
`{wc : EuclideanSpace ℂ (Fin n) × ℝ | mapG S hS wc = μ}` is homeomorphic to the
`(n - zeroCoordCount Q v)`-torus `({i : Fin n // (Qᴴ *ᵥ v.ofLp) i ≠ 0} → Circle)`. -/
theorem homeomorph_preimage_mapG_complex {S Q : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeG lam) :
    ∃ (v : positiveOrthant Q) (c : ℝ), mapG S hSQ.isHermitian (v.1, c) = μ ∧
      Nonempty ({wc : EuclideanSpace ℂ (Fin n) × ℝ | mapG S hSQ.isHermitian wc = μ} ≃ₜ
        ({i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Circle)) ∧
      Fintype.card {i : Fin n // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} = n - zeroCoordCount Q v.1 := by
  obtain ⟨e, he⟩ := mapGHomeomorph_local hlam hSQ
  let vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ) := e.symm ⟨μ, hμ⟩
  let v : positiveOrthant Q := ⟨vc.1.1, vc.2.1⟩
  let c : ℝ := vc.1.2
  have hvμ : mapG S hSQ.isHermitian (v.1, c) = μ := by
    change mapG S hSQ.isHermitian vc.1 = μ
    rw [← he vc]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨μ, hμ⟩)
  exact ⟨v, c, hvμ, homeomorph_preimage_mapG_complex_of_orthant hlam hSQ hvμ,
    card_nonzeroCoord_eq Q v.1⟩

end ComplexFibers

section OffCreaseFacesAndComplexFiberErratum

/-- Sum of lower and upper facet contacts of `μ` in `polytopeF lam`, counting indices with
`μ i = lam i` and indices with `μ i = lam ⟨i + 1, _⟩`. -/
def polytopeFFaceCount {n : ℕ} (lam : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin n)) : ℕ :=
  Finset.card (@Finset.filter (Fin n) (fun i ↦ μ i = lam i) (Classical.decPred _) Finset.univ) +
    Finset.card (@Finset.filter (Fin n) (fun i ↦ ∃ h : i.1 + 1 < n, μ i = lam ⟨i.1 + 1, h⟩)
      (Classical.decPred _) Finset.univ)

theorem polytopeFFaceCount_def {n : ℕ} (lam : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    polytopeFFaceCount lam μ =
      Finset.card (@Finset.filter (Fin n) (fun i ↦ μ i = lam i) (Classical.decPred _) Finset.univ) +
        Finset.card (@Finset.filter (Fin n) (fun i ↦ ∃ h : i.1 + 1 < n, μ i = lam ⟨i.1 + 1, h⟩)
          (Classical.decPred _) Finset.univ) := rfl

/-- Off the diagonal creases of `polytopeF lam` (i.e., when `μ := mapF S hS v` is strictly
increasing), the number of zero eigenbasis coordinates of `v ∈ positiveOrthant Q` equals
`polytopeFFaceCount lam μ`. -/
theorem zeroCoordCount_eq_polytopeFFaceCount_of_strictMono {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {v : positiveOrthant Q} (hμ_mono : StrictMono (mapF S hSQ.isHermitian v.1)) :
    zeroCoordCount Q v.1 = polytopeFFaceCount lam (mapF S hSQ.isHermitian v.1) := by
  let μ : EuclideanSpace ℝ (Fin n) := mapF S hSQ.isHermitian v.1
  have hμ_poly : μ ∈ polytopeF lam := mapF_mem_polytopeF_of_eigenbasis hlam hSQ v.1
  rw [zeroCoordCount_eq_card_shared_eigenvalues_mapF hlam hSQ v, polytopeFFaceCount_def]
  let decC : DecidablePred (fun k : Fin n ↦ ∃ j : Fin n, μ j = lam k) := Classical.decPred _
  let decA : DecidablePred (fun i : Fin n ↦ μ i = lam i) := Classical.decPred _
  let decB : DecidablePred (fun i : Fin n ↦ ∃ h : i.1 + 1 < n, μ i = lam ⟨i.1 + 1, h⟩) :=
    Classical.decPred _
  let decB' : DecidablePred (fun k : Fin n ↦ ∃ i : Fin n, ∃ h : i.1 + 1 < n,
      k = ⟨i.1 + 1, h⟩ ∧ μ i = lam k) := Classical.decPred _
  let C : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun k ↦ ∃ j : Fin n, μ j = lam k) decC Finset.univ
  let A : Finset (Fin n) := @Finset.filter (Fin n) (fun i ↦ μ i = lam i) decA Finset.univ
  let B : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i ↦ ∃ h : i.1 + 1 < n, μ i = lam ⟨i.1 + 1, h⟩) decB Finset.univ
  let B' : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun k ↦ ∃ i : Fin n, ∃ h : i.1 + 1 < n,
      k = ⟨i.1 + 1, h⟩ ∧ μ i = lam k) decB' Finset.univ
  have hBB' : B.card = B'.card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1 + 1, ((Finset.mem_filter.mp hi).2).1⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, h, hμi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h, rfl, hμi⟩
    · intro i₁ _ i₂ _ heq
      have hval : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨_, i, h, rfl, hμi⟩ := Finset.mem_filter.mp hk
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hμi⟩, rfl⟩
  have hdisj : Disjoint A B' := by
    rw [Finset.disjoint_left]
    intro k hkA hkB'
    have hμk : μ k = lam k := (Finset.mem_filter.mp hkA).2
    obtain ⟨_, i, h, hk_eq, hμi⟩ := Finset.mem_filter.mp hkB'
    have hik : i = k := hμ_mono.injective (hμi.trans hμk.symm)
    have hval : i.1 = k.1 := congrArg Fin.val hik
    have hval' : k.1 = i.1 + 1 := congrArg Fin.val hk_eq
    omega
  have hunion : A ∪ B' = C := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B', C]
    constructor
    · rintro (hk | ⟨i, _, _, hμi⟩)
      · exact ⟨k, hk⟩
      · exact ⟨i, hμi⟩
    · rintro ⟨j, hj⟩
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hj1 : j.1 + 1 < n := by
          have hlt := Fin.lt_def.mp hjk
          have hk2 := k.2
          omega
        by_cases heq : j.1 + 1 = k.1
        · exact Or.inr ⟨j, hj1, Fin.ext heq.symm, hj⟩
        · have hlt_k : (⟨j.1 + 1, hj1⟩ : Fin n) < k := by
            have hlt := Fin.lt_def.mp hjk
            exact Fin.lt_def.mpr (by dsimp; omega)
          have hcontra : μ j < lam k := ((hμ_poly j).2 hj1).trans_lt (hlam hlt_k)
          exact absurd hj hcontra.ne
      · exact Or.inl hj
      · have hcontra : lam k < μ j := (hlam hkj).trans_le (hμ_poly j).1
        exact absurd hj hcontra.ne'
  have hcardC : C.card = A.card + B'.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change C.card = A.card + B.card
  rw [hcardC, hBB']

/-- **Source erratum witness for Theorem `` (2) (`𝕜 = ℂ`)**: for `n = 2`,
`S = diag(0, 1)`, `Q = I₂`, `lam = ![0, 1]`, and `μ = (1/2, 2)`, we have `μ ∈ polytopeF lam` and
`polytopeFFaceCount lam μ = 0`, yet `{w : EuclideanSpace ℂ (Fin 2) | mapF S hS w = μ}` is
homeomorphic to the `2`-torus `Fin 2 → Circle` (rather than the `(2 - 0 - 1) = 1`-torus stated in
Theorem `` (2)). -/
theorem teoremadois_complex_fiber_dim_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(0 : ℂ), 1])
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 / 2 : ℝ), 2])
    have : StrictMono lam := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [lam]
    have hSQ : IsEigenbasisMatrix S Q lam := by
      refine ⟨one_mem _, ?_⟩
      simp only [Q, S, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lam]
    μ ∈ polytopeF lam ∧
      polytopeFFaceCount lam μ = 0 ∧
      ∃ v : positiveOrthant Q,
        mapF S hSQ.isHermitian v.1 = μ ∧
        zeroCoordCount Q v.1 = 0 ∧
        Nonempty ({w : EuclideanSpace ℂ (Fin 2) | mapF S hSQ.isHermitian w = μ} ≃ₜ
          (Fin 2 → Circle)) := by
  intro S Q lam μ hlam hSQ
  have hμ : μ ∈ polytopeF lam := by
    intro i
    fin_cases i
    · refine ⟨by simp [μ, lam], fun _ ↦ ?_⟩
      simp [μ, lam]
      norm_num
    · refine ⟨by simp [μ, lam], fun h ↦ ?_⟩
      simp at h
  have hμ_mono : StrictMono μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
    norm_num
  have hface : polytopeFFaceCount lam μ = 0 := by
    rw [polytopeFFaceCount_def, Nat.add_eq_zero_iff]
    refine ⟨Finset.card_eq_zero.mpr ?_, Finset.card_eq_zero.mpr ?_⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases i <;> simp [μ, lam]
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases i
      · rintro ⟨_, h⟩
        simp [μ, lam] at h
      · rintro ⟨h, _⟩
        simp at h
  obtain ⟨v, hvμ, ⟨hfib⟩, _⟩ := homeomorph_preimage_mapF_complex hlam hSQ hμ
  have hzero : zeroCoordCount Q v.1 = 0 := by
    have hmono_v : StrictMono (mapF S hSQ.isHermitian v.1) := by
      simpa only [hvμ] using hμ_mono
    rw [zeroCoordCount_eq_polytopeFFaceCount_of_strictMono hlam hSQ hmono_v, hvμ, hface]
  have hall_ne : ∀ i : Fin 2, (Qᴴ *ᵥ v.1.ofLp) i ≠ 0 := by
    intro i hi
    have hmem : i ∈ @Finset.filter (Fin 2) (fun j ↦ (Qᴴ *ᵥ v.1.ofLp) j = 0)
        (Classical.decPred _) Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hpos : 0 < zeroCoordCount Q v.1 := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  let idxEquiv : {i : Fin 2 // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} ≃ Fin 2 :=
    Equiv.subtypeUnivEquiv hall_ne
  let torusEquiv : ({i : Fin 2 // (Qᴴ *ᵥ v.1.ofLp) i ≠ 0} → Circle) ≃ₜ (Fin 2 → Circle) :=
    Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) idxEquiv
  exact ⟨hμ, hface, v, hvμ, hzero, ⟨hfib.trans torusEquiv⟩⟩

end OffCreaseFacesAndComplexFiberErratum

end Papers.arxiv_2108_06285
