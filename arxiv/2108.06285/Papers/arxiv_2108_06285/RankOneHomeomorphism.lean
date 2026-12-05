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

public import Papers.arxiv_2108_06285.BoundaryReduction
public import Papers.arxiv_2108_06285.Defs
public import Papers.arxiv_2108_06285.ForwardInterlacing
public import Papers.arxiv_2108_06285.RankOneRegularity
public import Papers.arxiv_2108_06285.RealAnalysisLemma

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global Homeomorphisms and Interior Diffeomorphisms for Rank-One Spectral Maps

Proves Theorem `` of Leite–Tomei for the rank-one Hermitian perturbation map `F`
and its sphere-to-trace-hyperplane restriction `F^r` (Section 3):

- Inductive homeomorphism `tildeFHomeomorph`: for strictly increasing `lam : Fin n → ℝ`,
  `tildeF lam : stdOrthant n → polytopeF lam` is a global homeomorphism restricting to a `C^⊤`
  diffeomorphism between `interior (stdOrthant n)` and `interior (polytopeF lam)`.
- General Hermitian homeomorphism `mapFHomeomorph`, interior homeomorphism
  `mapFInteriorHomeomorph`, smooth interior inverse `contDiffOn_mapF_inv_interior`, and real
  symmetric interior diffeomorphism `mapFRealInteriorHomeomorph`: for any `n × n` Hermitian matrix
  `S` with simple ascending spectrum `lam` and eigenbasis matrix `Q`, `mapF S hS` is a
  homeomorphism `positiveOrthant Q ≃ₜ polytopeF lam` and a `C^⊤` diffeomorphism on interiors.
- Slice restrictions `mapFrHomeomorph`, `tildeFr_smooth_slice_inverse`, and
  `contDiffOn_tildeFr_inv`: for every `0 ≤ r`, `mapF S hS` restricts to a homeomorphism
  `(positiveOrthant Q ∩ Metric.sphere 0 r) ≃ₜ polytopeFr lam r`, and for `0 < r` the `C^⊤` interior
  inverse restricts to a bijection between the interior trace slice and the interior sphere slice.

## Main declarations

- `Papers.arxiv_2108_06285.tildeFHomeomorph`: inductive homeomorphism and `C^⊤` interior
  diffeomorphism for the real diagonal rank-one spectral map.
- `Papers.arxiv_2108_06285.orthantCoordHomeomorph`: coordinate homeomorphism identifying
  `stdOrthant n` with `positiveOrthant Q`.
- `Papers.arxiv_2108_06285.mapFHomeomorph`,
  `Papers.arxiv_2108_06285.mapFInteriorHomeomorph`,
  `Papers.arxiv_2108_06285.contDiffOn_mapF_inv_interior`,
  `Papers.arxiv_2108_06285.mapFRealInteriorHomeomorph`: global homeomorphism and interior `C^⊤`
  diffeomorphism for `mapF`.
- `Papers.arxiv_2108_06285.mapFrHomeomorph`,
  `Papers.arxiv_2108_06285.tildeFr_smooth_slice_inverse`,
  `Papers.arxiv_2108_06285.contDiffOn_tildeFr_inv`: sphere/trace-slice homeomorphism and smooth
  inverse bijection for `F^r`.

## Source correspondence

- Section 3, Theorem `` for `F`: `tildeFHomeomorph`, `mapFHomeomorph`,
  `mapFInteriorHomeomorph`, `contDiffOn_mapF_inv_interior`, `mapFRealInteriorHomeomorph`.
- Section 3, Theorem `` for `F^r`: `mapFrHomeomorph`,
  `tildeFr_smooth_slice_inverse`, `contDiffOn_tildeFr_inv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2108_06285

section TopologyAndCombinatorialHelpers

private def homeomorphOfClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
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

private def homeomorphSubtypeOfIff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (s : Set α) (t : Set β) (hst : ∀ a : α, e a ∈ t ↔ a ∈ s) : s ≃ₜ t where
  toFun a := ⟨e a.1, (hst a.1).mpr a.2⟩
  invFun b := ⟨e.symm b.1, (hst (e.symm b.1)).mp (by simp)⟩
  left_inv a := Subtype.ext (e.left_inv a.1)
  right_inv b := Subtype.ext (e.right_inv b.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def homeomorphSetImage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {s : Set α} {t : Set β} (hst : e '' s = t) : s ≃ₜ t where
  toFun x := ⟨e x.1, hst ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨e.symm y.1, by
      have hy : y.1 ∈ e '' s := hst.symm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := hy
      rwa [← hxy, e.symm_apply_apply]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun :=
    (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ hst ▸ ⟨x.1, x.2, rfl⟩
  continuous_invFun :=
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
      have hy : y.1 ∈ e '' s := hst.symm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := hy
      change e.symm y.1 ∈ s
      rwa [← hxy, e.symm_apply_apply]

private lemma insertNth_removeIdx_of_apply_eq {m : ℕ} (k : Fin (m + 1))
    {μ : EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ} (hk : μ k = c) :
    WithLp.toLp 2 (k.insertNth (α := fun _ ↦ ℝ) c (removeIdx k μ).ofLp) = μ :=
  WithLp.ofLp_injective 2
    ((Fin.insertNth_eq_iff (α := fun _ ↦ ℝ)).mpr ⟨hk.symm, rfl⟩)

private lemma eq_of_insertNth_castSucc_eq_succ {m : ℕ} (k₀ : Fin m) (c : ℝ)
    {x y : Fin m → ℝ}
    (h : k₀.castSucc.insertNth (α := fun _ ↦ ℝ) c x =
      k₀.succ.insertNth (α := fun _ ↦ ℝ) c y) : x = y := by
  ext j
  by_cases hjk : j = k₀
  · subst hjk
    have h1 := congrFun h j.castSucc
    have h2 := congrFun h j.succ
    have hs1 : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
    have hs2 : j.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    rw [Fin.insertNth_apply_same, ← hs2, Fin.insertNth_apply_succAbove] at h1
    rw [← hs1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h2
    exact h2.trans h1
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 := congrFun h j.castSucc
      have hlt_nat : j.1 < k₀.1 := Fin.lt_def.mp hlt
      have hs1 : k₀.castSucc.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt k₀.castSucc j (Fin.lt_def.mpr (by simp; omega))
      have hs2 : k₀.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt k₀.succ j (Fin.lt_def.mpr (by simp; omega))
      conv_lhs at h1 => rw [← hs1, Fin.insertNth_apply_succAbove]
      conv_rhs at h1 => rw [← hs2, Fin.insertNth_apply_succAbove]
      exact h1
    · have h1 := congrFun h j.succ
      have hgt_nat : k₀.1 < j.1 := Fin.lt_def.mp hgt
      have hs1 : k₀.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc k₀.castSucc j (Fin.le_def.mpr (by simp; omega))
      have hs2 : k₀.succ.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc k₀.succ j (Fin.le_def.mpr (by simp; omega))
      conv_lhs at h1 => rw [← hs1, Fin.insertNth_apply_succAbove]
      conv_rhs at h1 => rw [← hs2, Fin.insertNth_apply_succAbove]
      exact h1

private lemma eq_of_insertNth_pair_eq {m : ℕ} (k₀ : Fin m) (c : ℝ)
    {k k' : Fin (m + 1)}
    (hk : k = k₀.castSucc ∨ k = k₀.succ) (hk' : k' = k₀.castSucc ∨ k' = k₀.succ)
    {x y : Fin m → ℝ}
    (h : k.insertNth (α := fun _ ↦ ℝ) c x = k'.insertNth (α := fun _ ↦ ℝ) c y) :
    x = y := by
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · ext j
    simpa using congrFun h (k₀.castSucc.succAbove j)
  · exact eq_of_insertNth_castSucc_eq_succ k₀ c h
  · exact (eq_of_insertNth_castSucc_eq_succ k₀ c h.symm).symm
  · ext j
    simpa using congrFun h (k₀.succ.succAbove j)

private lemma removeIdx_mem_polytopeF {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (k : Fin (n + 1)) {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeF lam) :
    removeIdx k μ ∈ polytopeF (lam ∘ k.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  refine ⟨(hμ (k.succAbove r)).1, fun hr ↦ ?_⟩
  let a : Fin (n + 1) := k.succAbove r
  let b : Fin (n + 1) := k.succAbove ⟨r.1 + 1, hr⟩
  have hab : a < b := Fin.strictMono_succAbove k (Fin.lt_def.mpr (by simp))
  have ha1 : a.1 + 1 < n + 1 := by
    have hlt := Fin.lt_def.mp hab
    have hb := b.2
    omega
  have hle_b : (⟨a.1 + 1, ha1⟩ : Fin (n + 1)) ≤ b :=
    Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
  exact ((hμ a).2 ha1).trans (hlam.monotone hle_b)

private lemma removeIdx_pred_mem_polytopeF {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (k : Fin (n + 1)) (hk : k.1 + 1 < n + 1)
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeF lam) :
    removeIdx k μ ∈ polytopeF (lam ∘ (⟨k.1 + 1, hk⟩ : Fin (n + 1)).succAbove) := by
  let i : Fin (n + 1) := ⟨k.1 + 1, hk⟩
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hrk : r.1 < k.1
  · have hkr : k.succAbove r = ⟨r.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt k r (Fin.lt_def.mpr hrk)
    have hir : i.succAbove r = ⟨r.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr (by dsimp [i]; omega))
    rw [hkr, hir]
    refine ⟨(hμ ⟨r.1, by omega⟩).1, fun hr ↦ ?_⟩
    have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨r.1 + 1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt i ⟨r.1 + 1, hr⟩ (Fin.lt_def.mpr (by simp [i]; omega))
    rw [hir1]
    exact (hμ ⟨r.1, by omega⟩).2 (by dsimp; omega)
  · have hkr : k.succAbove r = ⟨r.1 + 1, by omega⟩ :=
      Fin.succAbove_of_le_castSucc k r (Fin.le_def.mpr (by simp; omega))
    rw [hkr]
    by_cases heq : r.1 = k.1
    · have hir : i.succAbove r = k := by
        rw [Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr (by simp [i]; omega))]
        exact Fin.ext (by dsimp [i]; omega)
      have hkr_eq : (⟨r.1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp [i]; omega)
      rw [hir, hkr_eq]
      refine ⟨(hlam (Fin.lt_def.mpr (by simp [i]))).le.trans (hμ i).1, fun hr ↦ ?_⟩
      have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨i.1 + 1, by dsimp [i]; omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc i ⟨r.1 + 1, hr⟩ (Fin.le_def.mpr (by simp [i, heq]))]
        exact Fin.ext (by dsimp [i]; omega)
      rw [hir1]
      exact (hμ i).2 (by dsimp [i]; omega)
    · have hir : i.succAbove r = ⟨r.1 + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr (by simp [i]; omega))
      rw [hir]
      refine ⟨(hμ ⟨r.1 + 1, by omega⟩).1, fun hr ↦ ?_⟩
      have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨(r.1 + 1) + 1, by omega⟩ :=
        Fin.succAbove_of_le_castSucc i ⟨r.1 + 1, hr⟩ (Fin.le_def.mpr (by simp [i]; omega))
      rw [hir1]
      exact (hμ ⟨r.1 + 1, by omega⟩).2 (by dsimp; omega)

end TopologyAndCombinatorialHelpers

section DiagonalInductiveHomeomorphism

private lemma tildeFHomeomorph_zero {lam : Fin 0 → ℝ} (_hlam : StrictMono lam) :
    ∃ (e : stdOrthant 0 ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant 0) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)),
      (∀ p : stdOrthant 0, (e p : EuclideanSpace ℝ (Fin 0)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant 0),
        (eInt p : EuclideanSpace ℝ (Fin 0)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 0))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  have hstd_univ : stdOrthant 0 = Set.univ := by
    ext p
    simp only [mem_stdOrthant_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  have hpoly_univ : polytopeF lam = Set.univ := by
    ext μ
    exact iff_of_true (fun i ↦ Fin.elim0 i) trivial
  have hint_std_univ : interior (stdOrthant 0) = Set.univ := by
    rw [hstd_univ, interior_univ]
  have hint_poly_univ : interior (polytopeF lam) = Set.univ := by
    rw [hpoly_univ, interior_univ]
  let g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let e : stdOrthant 0 ≃ₜ polytopeF lam :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, hpoly_univ ▸ Set.mem_univ _⟩
      invFun := fun _ ↦ ⟨0, hstd_univ ▸ Set.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := continuous_const.subtype_mk _ }
  let eInt : interior (stdOrthant 0) ≃ₜ interior (polytopeF lam) :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, hint_poly_univ ▸ Set.mem_univ _⟩
      invFun := fun _ ↦ ⟨0, hint_std_univ ▸ Set.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := continuous_const.subtype_mk _ }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Subsingleton.elim _ _,
    contDiffOn_const⟩

private lemma tildeFHomeomorph_one {lam : Fin 1 → ℝ} (hlam : StrictMono lam) :
    ∃ (e : stdOrthant 1 ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant 1) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ p : stdOrthant 1, (e p : EuclideanSpace ℝ (Fin 1)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant 1),
        (eInt p : EuclideanSpace ℝ (Fin 1)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 1))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  have htilde1 : ∀ p : EuclideanSpace ℝ (Fin 1),
      tildeF lam p = WithLp.toLp 2 (fun _ : Fin 1 ↦ lam 0 + (p 0) ^ 2) := by
    intro p
    have hsum := sum_mapF (Matrix.isHermitian_diagonal lam) p
    have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sq_abs]
    have h0 : tildeF lam p 0 = lam 0 + (p 0) ^ 2 := by
      simpa [tildeF_def, Matrix.trace_diagonal, hnorm] using hsum
    ext j
    fin_cases j
    exact h0
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun μ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt (μ 0 - lam 0))
  let toLpCLE := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm
  let fromLpCLM :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hg_cont : Continuous g :=
    toLpCLE.continuous.comp
      (continuous_pi fun _ ↦ Real.continuous_sqrt.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const))
  have hg_diff : ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
    have hcoord0 : ContDiff ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ μ 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).contDiff.comp fromLpCLM.contDiff
    have hcoord : ContDiffOn ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ μ 0 - lam 0)
        (interior (polytopeF lam)) :=
      (hcoord0.sub contDiff_const).contDiffOn
    have hsqrt : ContDiffOn ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (μ 0 - lam 0))
        (interior (polytopeF lam)) := by
      refine hcoord.sqrt fun μ hμ ↦ ?_
      rw [interior_polytopeF hlam] at hμ
      have hlt : lam 0 < μ 0 := (hμ 0).1
      linarith
    exact toLpCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun _ ↦ hsqrt)
  let e : stdOrthant 1 ≃ₜ polytopeF lam :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, tildeF_mem_polytopeF_of_mono hlam.monotone p.1⟩
      invFun := fun μ ↦ ⟨g μ.1, fun i ↦ by fin_cases i; exact Real.sqrt_nonneg _⟩
      left_inv := fun p ↦ Subtype.ext <| by
        ext i
        fin_cases i
        change Real.sqrt (tildeF lam p.1 0 - lam 0) = p.1 0
        rw [htilde1]
        simp [Real.sqrt_sq (p.2 0)]
      right_inv := fun μ ↦ Subtype.ext <| by
        have hsub : 0 ≤ μ.1 0 - lam 0 := sub_nonneg.mpr (μ.2 0).1
        have hsq : lam 0 + (Real.sqrt (μ.1 0 - lam 0)) ^ 2 = μ.1 0 := by
          rw [Real.sq_sqrt hsub]
          ring
        change tildeF lam (g μ.1) = μ.1
        rw [htilde1]
        ext i
        fin_cases i
        exact hsq
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_cont.comp continuous_subtype_val).subtype_mk _ }
  have hg_int : ∀ μ : interior (polytopeF lam), g μ.1 ∈ interior (stdOrthant 1) := by
    intro μ
    have hμ : lam 0 < μ.1 0 := ((interior_polytopeF hlam).subset μ.2 0).1
    rw [interior_stdOrthant]
    intro i
    fin_cases i
    exact Real.sqrt_pos.mpr (sub_pos.mpr hμ)
  let eInt : interior (stdOrthant 1) ≃ₜ interior (polytopeF lam) :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, tildeF_mem_interior_polytopeF_of_mem_interior hlam p.2⟩
      invFun := fun μ ↦ ⟨g μ.1, hg_int μ⟩
      left_inv := fun p ↦ Subtype.ext <| by
        ext i
        fin_cases i
        change Real.sqrt (tildeF lam p.1 0 - lam 0) = p.1 0
        rw [htilde1]
        simp [Real.sqrt_sq (interior_subset p.2 0)]
      right_inv := fun μ ↦ Subtype.ext <| by
        have hμ : lam 0 < μ.1 0 := ((interior_polytopeF hlam).subset μ.2 0).1
        have hsub : 0 ≤ μ.1 0 - lam 0 := sub_nonneg.mpr hμ.le
        have hsq : lam 0 + (Real.sqrt (μ.1 0 - lam 0)) ^ 2 = μ.1 0 := by
          rw [Real.sq_sqrt hsub]
          ring
        change tildeF lam (g μ.1) = μ.1
        rw [htilde1]
        ext i
        fin_cases i
        exact hsq
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_cont.comp continuous_subtype_val).subtype_mk hg_int }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hg_diff⟩

private lemma tildeF_frontier_homeomorph {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ i : Fin (n + 1),
      Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant n) (polytopeF (lam ∘ i.succAbove))) :
    ∃ eB : frontier (stdOrthant (n + 1)) ≃ₜ frontier (polytopeF lam),
      ∀ p : frontier (stdOrthant (n + 1)),
        (eB p : EuclideanSpace ℝ (Fin (n + 1))) = tildeF lam p.1 := by
  have hmaps : MapsTo (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) := by
    intro p hp
    rw [frontier_stdOrthant_eq_iUnion, Set.mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    let q : EuclideanSpace ℝ (Fin n) := removeIdx i p
    have hp_eq : p = insertZero i q := (insertZero_removeIdx_of_apply_eq_zero i hi.2).symm
    rw [hp_eq, frontier_polytopeF hlam]
    by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_zero_mem hlam q
      exact ⟨hpoly, 0, Or.inl hcoord⟩
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      rcases le_total (tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by omega⟩) (lam i) with hle | hge
      · obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_succ_of_le_mem hlam i hipos q hle
        exact ⟨hpoly, i, Or.inl hcoord⟩
      · obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_succ_of_ge_mem hlam i hipos q hge
        have hlt : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1 < n + 1 := by simp; omega
        have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1, hlt⟩ : Fin (n + 1)) = i :=
          Fin.ext (by simp; omega)
        exact ⟨hpoly, ⟨i.1 - 1, by omega⟩, Or.inr ⟨hlt, by rw [hi_eq]; exact hcoord⟩⟩
  have hsurj : SurjOn (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) := by
    intro μ hμ
    rw [frontier_polytopeF hlam] at hμ
    obtain ⟨hμ_poly, k, hkeq | ⟨hk, hkeq⟩⟩ := hμ
    · let μHat : EuclideanSpace ℝ (Fin n) := removeIdx k μ
      have hμHat : μHat ∈ polytopeF (lam ∘ k.succAbove) := removeIdx_mem_polytopeF hlam k hμ_poly
      obtain ⟨q, hqD, htilde_hat⟩ := (hbij_sub k).2.2 hμHat
      let p : EuclideanSpace ℝ (Fin (n + 1)) := insertZero k q
      have hp_fr : p ∈ frontier (stdOrthant (n + 1)) := by
        rw [frontier_stdOrthant_eq_iUnion]
        exact Set.mem_iUnion.mpr ⟨k, (insertZero_mem_orthantFace_iff k q).mpr hqD⟩
      refine ⟨p, hp_fr, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        change tildeF lam (insertZero 0 q) = μ
        rw [tildeF_insertZero_zero hlam q]
        have hsucc_eq : (0 : Fin (n + 1)).succAbove = Fin.succ := Fin.succAbove_zero
        have htilde_hat' : tildeF (lam ∘ Fin.succ) q = μHat := by
          simpa only [hsucc_eq] using htilde_hat
        rw [htilde_hat']
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [hkeq]
        · intro r
          simp [μHat, removeIdx_apply]
      · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
        have hle : tildeF (lam ∘ k.succAbove) q ⟨k.1 - 1, by omega⟩ ≤ lam k := by
          rw [htilde_hat]
          have hidx : k.succAbove ⟨k.1 - 1, by omega⟩ = ⟨k.1 - 1, by omega⟩ :=
            Fin.succAbove_of_castSucc_lt k ⟨k.1 - 1, by omega⟩
              (Fin.lt_def.mpr (by have := hkpos; change k.1 - 1 < k.1; omega))
          simp only [μHat, removeIdx_apply, hidx]
          have hk_eq : (⟨(k.1 - 1) + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by simp; omega)
          simpa only [hk_eq] using (hμ_poly ⟨k.1 - 1, by omega⟩).2 (by dsimp; omega)
        change tildeF lam (insertZero k q) = μ
        rw [tildeF_insertZero_succ_of_le hlam k hkpos q hle, htilde_hat]
        exact insertNth_removeIdx_of_apply_eq k hkeq
    · let i : Fin (n + 1) := ⟨k.1 + 1, hk⟩
      have hipos : 0 < i.1 := Nat.succ_pos k.1
      have hk_pred : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp [i])
      let μHat : EuclideanSpace ℝ (Fin n) := removeIdx k μ
      have hμHat : μHat ∈ polytopeF (lam ∘ i.succAbove) :=
        removeIdx_pred_mem_polytopeF hlam k hk hμ_poly
      obtain ⟨q, hqD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
      let p : EuclideanSpace ℝ (Fin (n + 1)) := insertZero i q
      have hp_fr : p ∈ frontier (stdOrthant (n + 1)) := by
        rw [frontier_stdOrthant_eq_iUnion]
        exact Set.mem_iUnion.mpr ⟨i, (insertZero_mem_orthantFace_iff i q).mpr hqD⟩
      have hge : lam i ≤ tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by omega⟩ := by
        rw [htilde_hat]
        have hidx : k.succAbove ⟨i.1 - 1, by omega⟩ = i :=
          Fin.succAbove_of_le_castSucc k ⟨i.1 - 1, by omega⟩ (Fin.le_def.mpr (by simp [i]))
        simp only [μHat, removeIdx_apply, hidx]
        exact (hμ_poly i).1
      refine ⟨p, hp_fr, ?_⟩
      change tildeF lam (insertZero i q) = μ
      rw [tildeF_insertZero_succ_of_ge hlam i hipos q hge, htilde_hat]
      have hrec := insertNth_removeIdx_of_apply_eq k hkeq
      simpa only [hk_pred] using hrec
  have hinj : InjOn (tildeF lam) (frontier (stdOrthant (n + 1))) := by
    intro p hp p' hp' heq
    rw [frontier_stdOrthant] at hp hp'
    obtain ⟨hp_orth, i, hpi0⟩ := hp
    obtain ⟨hp'_orth, _⟩ := hp'
    obtain ⟨j, hj⟩ := (tildeF_eq_lambda_iff hlam p i).mpr hpi0
    have hpi'0 : p' i = 0 :=
      (tildeF_eq_lambda_iff hlam p' i).mp
        ⟨j, (congrFun (congrArg WithLp.ofLp heq) j).symm.trans hj⟩
    let q : EuclideanSpace ℝ (Fin n) := removeIdx i p
    let q' : EuclideanSpace ℝ (Fin n) := removeIdx i p'
    have hq_eq : insertZero i q = p := insertZero_removeIdx_of_apply_eq_zero i hpi0
    have hq'_eq : insertZero i q' = p' := insertZero_removeIdx_of_apply_eq_zero i hpi'0
    have hqD : q ∈ stdOrthant n := fun r ↦ hp_orth (i.succAbove r)
    have hq'D : q' ∈ stdOrthant n := fun r ↦ hp'_orth (i.succAbove r)
    by_cases hi0 : i = 0
    · subst hi0
      have h0 := heq
      rw [← hq_eq, ← hq'_eq, tildeF_insertZero_zero hlam q, tildeF_insertZero_zero hlam q'] at h0
      have htail : tildeF (lam ∘ Fin.succ) q = tildeF (lam ∘ Fin.succ) q' := by
        ext r
        have hr := congrFun (congrArg WithLp.ofLp h0) r.succ
        simpa using hr
      have hsucc_eq : (0 : Fin (n + 1)).succAbove = Fin.succ := Fin.succAbove_zero
      have htilde_hat_eq : tildeF (lam ∘ (0 : Fin (n + 1)).succAbove) q =
          tildeF (lam ∘ (0 : Fin (n + 1)).succAbove) q' := by
        simpa only [hsucc_eq] using htail
      rw [← hq_eq, ← hq'_eq, (hbij_sub 0).2.1 hqD hq'D htilde_hat_eq]
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      let k₀ : Fin n := ⟨i.1 - 1, by omega⟩
      have hk₀_cast : k₀.castSucc = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
      have hk₀_succ : k₀.succ = i := Fin.ext (by dsimp [k₀]; omega)
      have hbranch : ∀ r : EuclideanSpace ℝ (Fin n),
          ∃ k : Fin (n + 1), (k = k₀.castSucc ∨ k = k₀.succ) ∧
            (tildeF lam (insertZero i r)).ofLp =
              k.insertNth (α := fun _ ↦ ℝ) (lam i) (tildeF (lam ∘ i.succAbove) r).ofLp := by
        intro r
        rcases le_total (tildeF (lam ∘ i.succAbove) r ⟨i.1 - 1, by omega⟩) (lam i) with
          hle | hge
        · refine ⟨k₀.succ, Or.inr rfl, ?_⟩
          rw [tildeF_insertZero_succ_of_le hlam i hipos r hle, hk₀_succ]
        · refine ⟨k₀.castSucc, Or.inl rfl, ?_⟩
          rw [tildeF_insertZero_succ_of_ge hlam i hipos r hge, hk₀_cast]
      obtain ⟨k, hk, hrepr⟩ := hbranch q
      obtain ⟨k', hk', hrepr'⟩ := hbranch q'
      have hins_eq : k.insertNth (α := fun _ ↦ ℝ) (lam i)
          (tildeF (lam ∘ i.succAbove) q).ofLp =
          k'.insertNth (α := fun _ ↦ ℝ) (lam i)
            (tildeF (lam ∘ i.succAbove) q').ofLp := by
        rw [← hrepr, ← hrepr', hq_eq, hq'_eq]
        exact congrArg WithLp.ofLp heq
      have htilde_hat_eq : tildeF (lam ∘ i.succAbove) q = tildeF (lam ∘ i.succAbove) q' :=
        WithLp.ofLp_injective 2 (eq_of_insertNth_pair_eq k₀ (lam i) hk hk' hins_eq)
      rw [← hq_eq, ← hq'_eq, (hbij_sub i).2.1 hqD hq'D htilde_hat_eq]
  let fB : frontier (stdOrthant (n + 1)) → frontier (polytopeF lam) :=
    fun p ↦ ⟨tildeF lam p.1, hmaps p.2⟩
  have hfB_cont : Continuous fB :=
    ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
  have hfB_bij : Function.Bijective fB := by
    refine ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨μ, hμ⟩
    obtain ⟨p, hp, rfl⟩ := hsurj hμ
    exact ⟨⟨p, hp⟩, rfl⟩
  have hfr_sub : frontier (stdOrthant (n + 1)) ⊆ stdOrthant (n + 1) :=
    (isClosed_stdOrthant (n + 1)).frontier_eq ▸ Set.sdiff_subset
  have hfB_closed : IsClosedMap fB := by
    intro s hs
    have hs_closed : IsClosed (Subtype.val '' s) :=
      (isClosed_frontier.isClosedEmbedding_subtypeVal).isClosedMap s hs
    let sD : Set (stdOrthant (n + 1)) := Subtype.val ⁻¹' (Subtype.val '' s)
    have hsD_closed : IsClosed sD := hs_closed.preimage continuous_subtype_val
    have himg_closed : IsClosed (((stdOrthant (n + 1)).domRestrict (tildeF lam)) '' sD) :=
      (isProperMap_tildeF lam).isClosedMap sD hsD_closed
    rw [IsEmbedding.subtypeVal.isClosed_iff]
    refine ⟨((stdOrthant (n + 1)).domRestrict (tildeF lam)) '' sD, himg_closed, ?_⟩
    ext μ
    simp only [mem_preimage, mem_image, Set.domRestrict_apply, fB, sD]
    constructor
    · rintro ⟨⟨p, hpD⟩, ⟨⟨p', hp'_fr⟩, hp'_s, hp'_eq⟩, hμ_eq⟩
      obtain rfl : p' = p := hp'_eq
      exact ⟨⟨p', hp'_fr⟩, hp'_s, Subtype.ext hμ_eq⟩
    · rintro ⟨⟨p, hp_fr⟩, hp_s, rfl⟩
      exact ⟨⟨p, hfr_sub hp_fr⟩, ⟨⟨p, hp_fr⟩, hp_s, rfl⟩, rfl⟩
  exact ⟨homeomorphOfClosedMap hfB_cont hfB_bij hfB_closed, fun _ ↦ rfl⟩

/-- **Global homeomorphism and `C^⊤` interior diffeomorphism for `tildeF` (``)**:
for every `n : ℕ` and strictly increasing `lam : Fin n → ℝ`, `tildeF lam` restricts to a global
homeomorphism `stdOrthant n ≃ₜ polytopeF lam` and a `C^⊤` diffeomorphism between
`interior (stdOrthant n)` and `interior (polytopeF lam)`. -/
theorem tildeFHomeomorph {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ∃ (e : stdOrthant n ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant n) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ p : stdOrthant n, (e p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant n),
        (eInt p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  induction n with
  | zero => exact tildeFHomeomorph_zero hlam
  | succ n ih =>
    cases n with
    | zero => exact tildeFHomeomorph_one hlam
    | succ m =>
      have hbij_sub : ∀ i : Fin (m + 1 + 1),
          Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant (m + 1))
            (polytopeF (lam ∘ i.succAbove)) := by
        intro i
        obtain ⟨eHat, _, _, heHat, _, _, _⟩ := ih (hlam.comp (Fin.strictMono_succAbove i))
        refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hpeq ↦ ?_, fun μ hμ ↦ ?_⟩
        · rw [← heHat ⟨p, hp⟩]
          exact (eHat ⟨p, hp⟩).2
        · have hsub : eHat ⟨p₁, hp₁⟩ = eHat ⟨p₂, hp₂⟩ :=
            Subtype.ext ((heHat ⟨p₁, hp₁⟩).trans (hpeq.trans (heHat ⟨p₂, hp₂⟩).symm))
          exact congrArg Subtype.val (eHat.injective hsub)
        · refine ⟨(eHat.symm ⟨μ, hμ⟩).1, (eHat.symm ⟨μ, hμ⟩).2, ?_⟩
          rw [← heHat (eHat.symm ⟨μ, hμ⟩)]
          exact congrArg Subtype.val (eHat.apply_symm_apply ⟨μ, hμ⟩)
      exact homeomorph_of_proper_localDiffeo
        (isClosed_stdOrthant (m + 1 + 1)) (convex_stdOrthant (m + 1 + 1))
        (isClosed_polytopeF lam) (convex_polytopeF lam)
        le_top
        (continuous_tildeF lam).continuousOn (isProperMap_tildeF lam)
        (contDiffOn_tildeF_interior hlam)
        (fun _ hp ↦ isInvertible_fderiv_tildeF hlam hp)
        (exists_mem_interior_tildeF_mem_interior hlam)
        (tildeF_frontier_homeomorph hlam hbij_sub)
        (fun _ hp ↦ tildeF_notMem_frontier_of_mem_interior hlam hp)

end DiagonalInductiveHomeomorphism

section GeneralHermitianHomeomorphism

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Homeomorphism identifying `stdOrthant n` with `positiveOrthant Q` via `orthantCoordMap Q hQ`. -/
def orthantCoordHomeomorph {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    stdOrthant n ≃ₜ positiveOrthant Q where
  toFun p := ⟨orthantCoordMap Q hQ p.1, (mem_positiveOrthant_iff hQ _).mpr ⟨p.1, p.2, rfl⟩⟩
  invFun v :=
    ⟨(orthantSpanEquiv Q hQ).symm ⟨v.1, by
        obtain ⟨p, _, hp⟩ := (mem_positiveOrthant_iff hQ v.1).mp v.2
        exact LinearMap.mem_range.mpr ⟨p, hp⟩⟩,
      by
        obtain ⟨p, hp, hpv⟩ := (mem_positiveOrthant_iff hQ v.1).mp v.2
        have hsub : (⟨v.1, LinearMap.mem_range.mpr ⟨p, hpv⟩⟩ : orthantSubspace Q hQ) =
            orthantSpanEquiv Q hQ p := Subtype.ext hpv.symm
        rw [hsub, LinearIsometryEquiv.symm_apply_apply]
        exact hp⟩
  left_inv p := by
    ext i
    have hsub : (⟨orthantCoordMap Q hQ p.1, LinearMap.mem_range.mpr ⟨p.1, rfl⟩⟩ :
        orthantSubspace Q hQ) = orthantSpanEquiv Q hQ p.1 := rfl
    simp only [hsub, LinearIsometryEquiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change (orthantSpanEquiv Q hQ ((orthantSpanEquiv Q hQ).symm ⟨v.1, _⟩) :
      EuclideanSpace 𝕜 (Fin n)) = v.1
    rw [LinearIsometryEquiv.apply_symm_apply]
  continuous_toFun :=
    ((orthantCoordMap Q hQ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hsub_cont : Continuous (fun v : positiveOrthant Q ↦
        (⟨v.1, by
          obtain ⟨p, _, hp⟩ := (mem_positiveOrthant_iff hQ v.1).mp v.2
          exact LinearMap.mem_range.mpr ⟨p, hp⟩⟩ : orthantSubspace Q hQ)) :=
      continuous_subtype_val.subtype_mk _
    exact ((orthantSpanEquiv Q hQ).symm.continuous.comp hsub_cont).subtype_mk _

@[simp, grind =]
theorem coe_orthantCoordHomeomorph_apply {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) (p : stdOrthant n) :
    (orthantCoordHomeomorph hQ p : EuclideanSpace 𝕜 (Fin n)) = orthantCoordMap Q hQ p.1 := rfl

/-- **Theorem `` for `F` (global homeomorphism)**: for any Hermitian matrix `S`
with simple ascending spectrum `lam` and eigenbasis matrix `Q`, `mapF S hS` restricts to a
homeomorphism `positiveOrthant Q ≃ₜ polytopeF lam`. -/
theorem mapFHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ e : positiveOrthant Q ≃ₜ polytopeF lam,
      ∀ v : positiveOrthant Q,
        (e v : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1 := by
  obtain ⟨eDiag, _, _, heDiag, _, _, _⟩ := tildeFHomeomorph hlam
  let e : positiveOrthant Q ≃ₜ polytopeF lam :=
    (orthantCoordHomeomorph hSQ.unitary).symm.trans eDiag
  refine ⟨e, fun v ↦ ?_⟩
  let p : stdOrthant n := (orthantCoordHomeomorph hSQ.unitary).symm v
  have hv : v.1 = orthantCoordMap Q hSQ.unitary p.1 := by
    have happ := congrArg Subtype.val ((orthantCoordHomeomorph hSQ.unitary).apply_symm_apply v)
    rw [← happ]
    rfl
  change (eDiag p : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1
  rw [heDiag p, hv, mapF_orthantCoordMap hSQ p.1]

private def orthantInteriorImageHomeomorph {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    interior (stdOrthant n) ≃ₜ
      (orthantCoordMap Q hQ '' interior (stdOrthant n) : Set (EuclideanSpace 𝕜 (Fin n))) where
  toFun p := ⟨orthantCoordMap Q hQ p.1, ⟨p.1, p.2, rfl⟩⟩
  invFun v := ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
  left_inv p := by
    have hmem : orthantCoordMap Q hQ p.1 ∈ orthantCoordMap Q hQ '' interior (stdOrthant n) :=
      ⟨p.1, p.2, rfl⟩
    exact Subtype.ext ((orthantCoordMap Q hQ).injective (Classical.choose_spec hmem).2)
  right_inv v := Subtype.ext (Classical.choose_spec v.2).2
  continuous_toFun := ((orthantCoordMap Q hQ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hisom : Isometry (orthantCoordMap Q hQ) := (orthantCoordMap Q hQ).isometry
    rw [hisom.isUniformInducing.isInducing.continuous_iff]
    refine continuous_subtype_val.congr fun v ↦ ?_
    exact (Classical.choose_spec v.2).2.symm

/-- **Theorem `` for `F` (interior homeomorphism)**: on the relative interior
`orthantCoordMap Q hQ '' interior (stdOrthant n)` of `positiveOrthant Q`, `mapF S hS` restricts to
a homeomorphism onto `interior (polytopeF lam)`. -/
theorem mapFInteriorHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ eInt :
        (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
          Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ interior (polytopeF lam),
      ∀ v : (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
        Set (EuclideanSpace 𝕜 (Fin n))),
        (eInt v : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1 := by
  obtain ⟨_, eDiagInt, _, _, heDiagInt, _, _⟩ := tildeFHomeomorph hlam
  let domIntEquiv := orthantInteriorImageHomeomorph hSQ.unitary
  let eInt :
      (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
        Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ interior (polytopeF lam) :=
    domIntEquiv.symm.trans eDiagInt
  refine ⟨eInt, fun v ↦ ?_⟩
  let p : interior (stdOrthant n) := domIntEquiv.symm v
  have hv : v.1 = orthantCoordMap Q hSQ.unitary p.1 := by
    have happ := congrArg Subtype.val (domIntEquiv.apply_symm_apply v)
    rw [← happ]
    rfl
  change (eDiagInt p : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1
  rw [heDiagInt p, hv, mapF_orthantCoordMap hSQ p.1]

/-- **Theorem `` for `F` (smooth interior inverse)**: the inverse of `mapF S hS` on
`interior (polytopeF lam)` is given by `orthantCoordMap Q hQ ∘ g` and is `C^⊤` on
`interior (polytopeF lam)`. -/
theorem contDiffOn_mapF_inv_interior {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ (eInt :
        (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
          Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ interior (polytopeF lam))
      (gQ : EuclideanSpace ℝ (Fin n) → EuclideanSpace 𝕜 (Fin n)),
      (∀ v : (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
        Set (EuclideanSpace 𝕜 (Fin n))),
        (eInt v : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        gQ μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace 𝕜 (Fin n))) ∧
      ContDiffOn ℝ ⊤ gQ (interior (polytopeF lam)) := by
  obtain ⟨_, eDiagInt, gDiag, _, heDiagInt, hgDiag_eq, hgDiag_diff⟩ := tildeFHomeomorph hlam
  let domIntEquiv := orthantInteriorImageHomeomorph hSQ.unitary
  let eInt :
      (orthantCoordMap Q hSQ.unitary '' interior (stdOrthant n) :
        Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ interior (polytopeF lam) :=
    domIntEquiv.symm.trans eDiagInt
  let gQ : EuclideanSpace ℝ (Fin n) → EuclideanSpace 𝕜 (Fin n) :=
    fun μ ↦ orthantCoordMap Q hSQ.unitary (gDiag μ)
  refine ⟨eInt, gQ, fun v ↦ ?_, fun μ hμ ↦ ?_,
    (orthantCoordMap Q hSQ.unitary).toContinuousLinearMap.contDiff.comp_contDiffOn hgDiag_diff⟩
  · let p : interior (stdOrthant n) := domIntEquiv.symm v
    have hv : v.1 = orthantCoordMap Q hSQ.unitary p.1 := by
      have happ := congrArg Subtype.val (domIntEquiv.apply_symm_apply v)
      rw [← happ]
      rfl
    change (eDiagInt p : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1
    rw [heDiagInt p, hv, mapF_orthantCoordMap hSQ p.1]
  · simp only [gQ, hgDiag_eq μ hμ]
    rfl

/-- **Theorem `` for `F` (real symmetric interior diffeomorphism)**: for a real
symmetric `n × n` matrix `S` with simple ascending spectrum `lam` and orthogonal eigenbasis `Q`,
`mapF S hS` restricts to a homeomorphism `interior (positiveOrthant Q) ≃ₜ interior (polytopeF lam)`
with `C^⊤` inverse on `interior (polytopeF lam)`. -/
theorem mapFRealInteriorHomeomorph {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ (eInt : interior (positiveOrthant Q) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ v : interior (positiveOrthant Q),
        (eInt v : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  obtain ⟨_, eDiagInt, gDiag, _, heDiagInt, hgDiag_eq, hgDiag_diff⟩ := tildeFHomeomorph hlam
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hSQ.unitary)
  have hQ1 : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hSQ.unitary)
  let eQ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv :=
        { toFun := fun p ↦ orthantCoordMap Q hSQ.unitary p
          invFun := fun v ↦ Qᴴ.toEuclideanLin v
          left_inv := fun p ↦ by
            ext i
            change (Qᴴ *ᵥ (Q *ᵥ p.ofLp)) i = p.ofLp i
            rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
          right_inv := fun v ↦ by
            ext i
            change (Q *ᵥ (Qᴴ *ᵥ v.ofLp)) i = v.ofLp i
            rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
          map_add' := (orthantCoordMap Q hSQ.unitary).map_add
          map_smul' := (orthantCoordMap Q hSQ.unitary).map_smul }
      continuous_toFun := (orthantCoordMap Q hSQ.unitary).continuous
      continuous_invFun := Qᴴ.toEuclideanLin.continuous_of_finiteDimensional }
  have hdom_eq : eQ '' stdOrthant n = positiveOrthant Q := by
    ext v
    simp only [mem_image, eQ, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
    exact (mem_positiveOrthant_iff hSQ.unitary v).symm
  have hint_eq : eQ '' interior (stdOrthant n) = interior (positiveOrthant Q) := by
    rw [← hdom_eq]
    exact eQ.toHomeomorph.image_interior (stdOrthant n)
  let domIntEquiv : interior (stdOrthant n) ≃ₜ interior (positiveOrthant Q) :=
    homeomorphSetImage eQ.toHomeomorph hint_eq
  let eInt : interior (positiveOrthant Q) ≃ₜ interior (polytopeF lam) :=
    domIntEquiv.symm.trans eDiagInt
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun μ ↦ eQ (gDiag μ)
  refine ⟨eInt, g, fun v ↦ ?_, fun μ hμ ↦ ?_,
    eQ.toContinuousLinearMap.contDiff.comp_contDiffOn hgDiag_diff⟩
  · let p : interior (stdOrthant n) := domIntEquiv.symm v
    have hv : v.1 = orthantCoordMap Q hSQ.unitary p.1 := by
      have happ := congrArg Subtype.val (domIntEquiv.apply_symm_apply v)
      rw [← happ]
      rfl
    change (eDiagInt p : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1
    rw [heDiagInt p, hv, mapF_orthantCoordMap hSQ p.1]
  · simp only [g, hgDiag_eq μ hμ]
    rfl

end GeneralHermitianHomeomorphism

section SphereAndTraceSlices

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma trace_re_eq_sum_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    RCLike.re S.trace = ∑ k : Fin n, lam k := by
  have h1 := sum_eigenvaluesInc_eq_trace hSQ.isHermitian
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ eigenvaluesInc_of_eigenbasis hlam.monotone hSQ k

/-- **Theorem `` for `F^r`**: for every `0 ≤ r`, `mapF S hS` restricts to a
homeomorphism `(positiveOrthant Q ∩ Metric.sphere 0 r) ≃ₜ polytopeFr lam r`. -/
theorem mapFrHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ eFr :
        (positiveOrthant Q ∩ Metric.sphere 0 r : Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ
          polytopeFr lam r,
      ∀ v : (positiveOrthant Q ∩ Metric.sphere 0 r : Set (EuclideanSpace 𝕜 (Fin n))),
        (eFr v : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1 := by
  obtain ⟨e, he⟩ := mapFHomeomorph hlam hSQ
  have htr := trace_re_eq_sum_of_eigenbasis hlam hSQ
  let s : Set (positiveOrthant Q) :=
    {v | v.1 ∈ positiveOrthant Q ∩ Metric.sphere 0 r}
  let t : Set (polytopeF lam) := {μ | μ.1 ∈ polytopeFr lam r}
  have hst : ∀ v : positiveOrthant Q, e v ∈ t ↔ v ∈ s := by
    intro v
    have hpoly : mapF S hSQ.isHermitian v.1 ∈ polytopeF lam := he v ▸ (e v).2
    have hsum := sum_mapF hSQ.isHermitian v.1
    rw [htr] at hsum
    simp only [t, s, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    change ((e v : EuclideanSpace ℝ (Fin n)) ∈ polytopeF lam ∧
        ∑ j : Fin n, (e v : EuclideanSpace ℝ (Fin n)) j = r ^ 2 + ∑ j : Fin n, lam j) ↔
      v.1 ∈ positiveOrthant Q ∧ ‖v.1‖ = r
    rw [he v, hsum]
    constructor
    · rintro ⟨_, hseq⟩
      have hnsq : ‖v.1‖ ^ 2 = r ^ 2 := by linarith
      have hnr : ‖v.1‖ = r := by nlinarith [norm_nonneg v.1]
      exact ⟨v.2, hnr⟩
    · rintro ⟨_, hnr⟩
      refine ⟨hpoly, ?_⟩
      rw [hnr, add_comm]
  let es : s ≃ₜ t := homeomorphSubtypeOfIff e s t hst
  let domEq : (positiveOrthant Q ∩ Metric.sphere 0 r : Set (EuclideanSpace 𝕜 (Fin n))) ≃ₜ s :=
    { toFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
      invFun := fun v ↦ ⟨v.1.1, v.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let codEq : t ≃ₜ polytopeFr lam r :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1⟩, μ.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨(domEq.trans es).trans codEq, fun v ↦ ?_⟩
  change (e (domEq v).1 : EuclideanSpace ℝ (Fin n)) = mapF S hSQ.isHermitian v.1
  exact he (domEq v).1

/-- Smooth inverse slice correspondence for `F^r`: for `0 < r`, the `C^⊤` interior inverse `g` of
`tildeF lam` restricts to a bijection between the interior trace slice
`{μ ∈ interior (polytopeF lam) | ∑ j, μ j = r ^ 2 + ∑ j, lam j}` and
`{p ∈ interior (stdOrthant n) | ‖p‖ = r}`. -/
theorem tildeFr_smooth_slice_inverse {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {r : ℝ} (hr : 0 < r) :
    ∃ (eInt : interior (stdOrthant n) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ p : interior (stdOrthant n),
        (eInt p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) ∧
      Set.BijOn g
        {μ ∈ interior (polytopeF lam) | ∑ j : Fin n, μ j = r ^ 2 + ∑ j : Fin n, lam j}
        {p ∈ interior (stdOrthant n) | ‖p‖ = r} := by
  obtain ⟨_, eInt, g, _, heInt, hg_eq, hg_diff⟩ := tildeFHomeomorph hlam
  refine ⟨eInt, g, heInt, hg_eq, hg_diff, ?_, ?_, ?_⟩
  · rintro μ ⟨hμ_int, hμ_sum⟩
    rw [hg_eq μ hμ_int]
    let p := eInt.symm ⟨μ, hμ_int⟩
    have htilde : tildeF lam p.1 = μ := by
      rw [← heInt p]
      exact congrArg Subtype.val (eInt.apply_symm_apply ⟨μ, hμ_int⟩)
    have hsum := sum_mapF (Matrix.isHermitian_diagonal lam) p.1
    rw [← tildeF_def, htilde, Matrix.trace_diagonal, RCLike.re_to_real, hμ_sum] at hsum
    have hnsq : ‖p.1‖ ^ 2 = r ^ 2 := by linarith
    have hnr : ‖p.1‖ = r := by nlinarith [norm_nonneg p.1]
    exact ⟨p.2, hnr⟩
  · rintro μ₁ ⟨hμ₁, _⟩ μ₂ ⟨hμ₂, _⟩ hgeq
    rw [hg_eq μ₁ hμ₁, hg_eq μ₂ hμ₂] at hgeq
    have hsub : eInt.symm ⟨μ₁, hμ₁⟩ = eInt.symm ⟨μ₂, hμ₂⟩ := Subtype.ext hgeq
    exact congrArg Subtype.val (eInt.symm.injective hsub)
  · rintro p ⟨hp_int, hp_r⟩
    let μ := tildeF lam p
    have hμ_int : μ ∈ interior (polytopeF lam) :=
      tildeF_mem_interior_polytopeF_of_mem_interior hlam hp_int
    have hμ_sum : ∑ j : Fin n, μ j = r ^ 2 + ∑ j : Fin n, lam j := by
      have hsum := sum_mapF (Matrix.isHermitian_diagonal lam) p
      rw [← tildeF_def] at hsum
      rw [hsum, Matrix.trace_diagonal, RCLike.re_to_real, hp_r, add_comm]
    refine ⟨μ, ⟨hμ_int, hμ_sum⟩, ?_⟩
    rw [hg_eq μ hμ_int]
    have he : eInt ⟨p, hp_int⟩ = ⟨μ, hμ_int⟩ := Subtype.ext (heInt ⟨p, hp_int⟩)
    rw [← he, eInt.symm_apply_apply]

/-- Smoothness (`C^⊤`) of the inverse of `tildeF lam` along the interior trace slice
`{μ ∈ interior (polytopeF lam) | ∑ j, μ j = r ^ 2 + ∑ j, lam j}` (`0 < r`). -/
theorem contDiffOn_tildeFr_inv {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {r : ℝ} (hr : 0 < r) :
    ∃ (eInt : interior (stdOrthant n) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ p : interior (stdOrthant n),
        (eInt p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ ⊤ g
        {μ ∈ interior (polytopeF lam) | ∑ j : Fin n, μ j = r ^ 2 + ∑ j : Fin n, lam j} ∧
      Set.BijOn g
        {μ ∈ interior (polytopeF lam) | ∑ j : Fin n, μ j = r ^ 2 + ∑ j : Fin n, lam j}
        {p ∈ interior (stdOrthant n) | ‖p‖ = r} := by
  obtain ⟨eInt, g, heInt, hg_eq, hg_diff, hbij⟩ := tildeFr_smooth_slice_inverse hlam hr
  exact ⟨eInt, g, heInt, hg_eq, hg_diff.mono fun _ h ↦ h.1, hbij⟩

end SphereAndTraceSlices

end Papers.arxiv_2108_06285

end
