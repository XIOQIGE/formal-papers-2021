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

public import Papers.arxiv_2108_06285.BorderedRegularity
public import Papers.arxiv_2108_06285.BoundaryReduction
public import Papers.arxiv_2108_06285.Defs
public import Papers.arxiv_2108_06285.ForwardInterlacing
public import Papers.arxiv_2108_06285.RealAnalysisLemma

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Global Homeomorphisms and Interior Diffeomorphisms for Bordered Spectral Maps

Proves Theorem `` of Leite–Tomei for the bordered spectral map `G`, its trace slice
`G^c`, and its trace-and-norm-square slice `G^{r, c}`:

- Inductive homeomorphism `tildeGHomeomorph`: for strictly increasing `lam : Fin n → ℝ`,
  `tildeG lam : domainG n → polytopeG lam` is a global homeomorphism restricting to a `C^⊤`
  diffeomorphism between `interior (domainG n)` and `interior (polytopeG lam)`.
- General Hermitian homeomorphism `mapGHomeomorph` and interior diffeomorphism
  `mapGSubspaceInteriorHomeomorph` / `mapGRealInteriorHomeomorph`: for any `n × n` Hermitian
  matrix `S` with simple ascending spectrum `lam` and eigenbasis matrix `Q`, `mapG S hS` is a
  homeomorphism `(positiveOrthant Q ×ˢ Set.univ) ≃ₜ polytopeG lam` and a `C^⊤` diffeomorphism on
  interiors.
- Slice restrictions `mapGcHomeomorph` and `mapGrcHomeomorph` (plus `tildeGc_smooth_slice_inverse`
  and `tildeGrc_smooth_slice_inverse`): for every `c : ℝ` and `0 ≤ r`, `mapG S hS` restricts to
  homeomorphisms `(positiveOrthant Q ×ˢ {c}) ≃ₜ polytopeGc lam c` and
  `((positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ {c}) ≃ₜ polytopeGrc lam r c`.

## Main declarations

- `Papers.arxiv_2108_06285.tildeGHomeomorph`: inductive homeomorphism and `C^⊤` interior
  diffeomorphism for the real diagonal bordered spectral map.
- `Papers.arxiv_2108_06285.domainGOrthantHomeomorph`: coordinate homeomorphism identifying
  `domainG n` with `positiveOrthant Q ×ˢ Set.univ`.
- `Papers.arxiv_2108_06285.mapGHomeomorph`,
  `Papers.arxiv_2108_06285.mapGSubspaceInteriorHomeomorph`,
  `Papers.arxiv_2108_06285.mapGRealInteriorHomeomorph`: global homeomorphism and interior `C^⊤`
  diffeomorphism for `mapG`.
- `Papers.arxiv_2108_06285.mapGcHomeomorph`,
  `Papers.arxiv_2108_06285.tildeGc_smooth_slice_inverse`,
  `Papers.arxiv_2108_06285.mapGrcHomeomorph`,
  `Papers.arxiv_2108_06285.tildeGrc_smooth_slice_inverse`: slice homeomorphisms and smooth
  inverse bijections for `G^c` and `G^{r, c}`.

## Source correspondence

- Section 4, Theorem `` for `G`: `tildeGHomeomorph`, `mapGHomeomorph`,
  `mapGSubspaceInteriorHomeomorph`, `mapGRealInteriorHomeomorph`.
- Section 4, Theorem `` for `G^c` and `G^{r, c}`: `mapGcHomeomorph`,
  `tildeGc_smooth_slice_inverse`, `mapGrcHomeomorph`, `tildeGrc_smooth_slice_inverse`.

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

private lemma eq_of_insertNth_castSucc_eq_succ {m : ℕ} (i : Fin (m + 1)) (c : ℝ)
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

private lemma eq_of_insertNth_pair_eq {m : ℕ} (i : Fin (m + 1)) (c : ℝ)
    {k k' : Fin (m + 2)}
    (hk : k = Fin.castSucc i ∨ k = i.succ) (hk' : k' = Fin.castSucc i ∨ k' = i.succ)
    {x y : Fin (m + 1) → ℝ}
    (h : k.insertNth (α := fun _ ↦ ℝ) c x = k'.insertNth (α := fun _ ↦ ℝ) c y) :
    x = y := by
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · ext j
    have hj := congrFun h ((Fin.castSucc i).succAbove j)
    simpa using hj
  · exact eq_of_insertNth_castSucc_eq_succ i c h
  · exact (eq_of_insertNth_castSucc_eq_succ i c h.symm).symm
  · ext j
    have hj := congrFun h (i.succ.succAbove j)
    simpa using hj

private lemma removeIdx_castSucc_mem_polytopeG {n : ℕ} {lam : Fin (n + 1) → ℝ}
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

private lemma removeIdx_succ_mem_polytopeG {n : ℕ} {lam : Fin (n + 1) → ℝ}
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

end TopologyAndCombinatorialHelpers

section DiagonalInductiveHomeomorphism

private lemma mem_polytopeG_iff {n : ℕ} (lam : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin (n + 1))) :
    μ ∈ polytopeG lam ↔ ∀ i : Fin n, μ i.castSucc ≤ lam i ∧ lam i ≤ μ i.succ := Iff.rfl

private lemma mem_polytopeGc_iff {n : ℕ} (lam : Fin n → ℝ) (c : ℝ)
    (μ : EuclideanSpace ℝ (Fin (n + 1))) :
    μ ∈ polytopeGc lam c ↔
      μ ∈ polytopeG lam ∧ ∑ j : Fin (n + 1), μ j = ∑ k : Fin n, lam k + c := Iff.rfl

private lemma mem_polytopeGrc_iff {n : ℕ} (lam : Fin n → ℝ) (r c : ℝ)
    (μ : EuclideanSpace ℝ (Fin (n + 1))) :
    μ ∈ polytopeGrc lam r c ↔
      μ ∈ polytopeGc lam c ∧
        ∑ j : Fin (n + 1), μ j ^ 2 = ∑ k : Fin n, lam k ^ 2 + 2 * r ^ 2 + c ^ 2 := Iff.rfl

private lemma tildeGHomeomorph_zero {lam : Fin 0 → ℝ} (_hlam : StrictMono lam) :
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
    simp only [mem_polytopeG_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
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

private lemma tildeG_frontier_homeomorph {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ (i : Fin (n + 1)),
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
        removeIdx_castSucc_mem_polytopeG hlam i hμ_poly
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
      exact insertNth_removeIdx_of_apply_eq (Fin.castSucc i) hcast
    · let μHat : EuclideanSpace ℝ (Fin (n + 1)) := removeIdx i.succ μ
      have hμHat : μHat ∈ polytopeG (lam ∘ i.succAbove) :=
        removeIdx_succ_mem_polytopeG hlam i hμ_poly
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
      exact insertNth_removeIdx_of_apply_eq i.succ hsucc
  have hinj : InjOn (tildeG lam) (frontier (domainG (n + 1))) := by
    intro pc hpc pc' hpc' heq
    rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant] at hpc hpc'
    obtain ⟨⟨hp_orth, i, hpi0⟩, _⟩ := hpc
    obtain ⟨⟨hp'_orth, _⟩, _⟩ := hpc'
    have hex_j : ∃ j : Fin (n + 2), tildeG lam (pc.1, pc.2) j = lam i :=
      (tildeG_eq_lambda_iff hlam pc.1 pc.2 i).mpr hpi0
    obtain ⟨j, hj⟩ := hex_j
    have hpi'0 : pc'.1 i = 0 :=
      (tildeG_eq_lambda_iff hlam pc'.1 pc'.2 i).mp
        ⟨j, (congrFun (congrArg WithLp.ofLp heq) j).symm.trans hj⟩
    let q : EuclideanSpace ℝ (Fin n) := removeIdx i pc.1
    let q' : EuclideanSpace ℝ (Fin n) := removeIdx i pc'.1
    have hq_eq : insertZero i q = pc.1 := insertZero_removeIdx_of_apply_eq_zero i hpi0
    have hq'_eq : insertZero i q' = pc'.1 := insertZero_removeIdx_of_apply_eq_zero i hpi'0
    have hqD : (q, pc.2) ∈ domainG n := by
      rw [mem_domainG_iff]
      intro r
      exact hp_orth (i.succAbove r)
    have hq'D : (q', pc'.2) ∈ domainG n := by
      rw [mem_domainG_iff]
      intro r
      exact hp'_orth (i.succAbove r)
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
      WithLp.ofLp_injective 2 (eq_of_insertNth_pair_eq i (lam i) hk hk' hins_eq)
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
    · rintro ⟨⟨pc, hpc_fr⟩, hpc_s, rfl⟩
      exact ⟨⟨pc, hfr_sub hpc_fr⟩, ⟨⟨pc, hpc_fr⟩, hpc_s, rfl⟩, rfl⟩
  exact ⟨homeomorphOfClosedMap hfB_cont hfB_bij hfB_closed, fun _ ↦ rfl⟩

/-- **Global homeomorphism and `C^⊤` interior diffeomorphism for `tildeG`**:
for every `n : ℕ` and strictly increasing `lam : Fin n → ℝ`, `tildeG lam` restricts to a global
homeomorphism `domainG n ≃ₜ polytopeG lam` and a `C^⊤` diffeomorphism between `interior (domainG n)`
and `interior (polytopeG lam)`. -/
theorem tildeGHomeomorph {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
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
  | zero => exact tildeGHomeomorph_zero hlam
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
      (tildeG_frontier_homeomorph hlam hbij_sub)
      (fun _ hpc ↦ tildeG_notMem_frontier_of_mem_interior hlam hpc)

end DiagonalInductiveHomeomorphism

section GeneralHermitianHomeomorphism

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Homeomorphism identifying `stdOrthant n` with `positiveOrthant Q` via `orthantCoordMap Q hQ`. -/
def borderedOrthantCoordHomeomorph {Q : Matrix (Fin n) (Fin n) 𝕜}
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
theorem coe_borderedOrthantCoordHomeomorph_apply {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) (p : stdOrthant n) :
    (borderedOrthantCoordHomeomorph hQ p : EuclideanSpace 𝕜 (Fin n)) =
      orthantCoordMap Q hQ p.1 := rfl

/-- Homeomorphism identifying `domainG n = stdOrthant n ×ˢ Set.univ` with
`positiveOrthant Q ×ˢ Set.univ`. -/
def domainGOrthantHomeomorph {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    domainG n ≃ₜ (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) :=
  (Homeomorph.Set.prod (stdOrthant n) (Set.univ : Set ℝ)).trans
    (((borderedOrthantCoordHomeomorph hQ).prodCongr (Homeomorph.refl (Set.univ : Set ℝ))).trans
      (Homeomorph.Set.prod (positiveOrthant Q) (Set.univ : Set ℝ)).symm)

@[simp, grind =]
theorem coe_domainGOrthantHomeomorph_apply {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) (pc : domainG n) :
    (domainGOrthantHomeomorph hQ pc : EuclideanSpace 𝕜 (Fin n) × ℝ) =
      (orthantCoordMap Q hQ pc.1.1, pc.1.2) := rfl

/-- **Global homeomorphism for `G`**: for any Hermitian matrix `S` with simple ascending spectrum
`lam` and eigenbasis matrix `Q`, `mapG S hS` restricts to a homeomorphism
`(positiveOrthant Q ×ˢ Set.univ) ≃ₜ polytopeG lam`. -/
theorem mapGHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ e : (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ polytopeG lam,
      ∀ vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ),
        (e vc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1 := by
  obtain ⟨eDiag, _, _, heDiag, _, _, _⟩ := tildeGHomeomorph hlam
  let e : (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ polytopeG lam :=
    (domainGOrthantHomeomorph hSQ.unitary).symm.trans eDiag
  refine ⟨e, fun vc ↦ ?_⟩
  let pc : domainG n := (domainGOrthantHomeomorph hSQ.unitary).symm vc
  have hvc : vc.1 = (orthantCoordMap Q hSQ.unitary pc.1.1, pc.1.2) := by
    have happ := congrArg Subtype.val
      ((domainGOrthantHomeomorph hSQ.unitary).apply_symm_apply vc)
    rw [← happ]
    rfl
  change (eDiag pc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1
  rw [heDiag pc, hvc, mapG_orthantCoordMap hSQ pc.1.1 pc.1.2]

/-- **Interior diffeomorphism for `G` on the `Q`-eigenbasis subspace**: on the relative interior
`((orthantSpanEquiv Q hQ) '' interior (stdOrthant n)) ×ˢ Set.univ` inside
`orthantSubspace Q hQ × ℝ`, `mapG S hS` restricts to a homeomorphism onto `interior (polytopeG lam)`
whose inverse is `C^⊤` on `interior (polytopeG lam)`. -/
theorem mapGSubspaceInteriorHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    let relInt : Set (orthantSubspace Q hSQ.unitary × ℝ) :=
      ((orthantSpanEquiv Q hSQ.unitary) '' interior (stdOrthant n)) ×ˢ (Set.univ : Set ℝ)
    ∃ (eInt : relInt ≃ₜ interior (polytopeG lam))
      (gQ : EuclideanSpace ℝ (Fin (n + 1)) → orthantSubspace Q hSQ.unitary × ℝ),
      (∀ vc : relInt,
        (eInt vc : EuclideanSpace ℝ (Fin (n + 1))) =
          mapG S hSQ.isHermitian (vc.1.1.1, vc.1.2)) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        gQ μ = (eInt.symm ⟨μ, hμ⟩ : orthantSubspace Q hSQ.unitary × ℝ)) ∧
      ContDiffOn ℝ ⊤ gQ (interior (polytopeG lam)) := by
  intro relInt
  obtain ⟨_, eDiagInt, gDiag, _, heDiagInt, hgDiag_eq, hgDiag_diff⟩ := tildeGHomeomorph hlam
  let spanProd : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (orthantSubspace Q hSQ.unitary × ℝ) :=
    (orthantSpanEquiv Q hSQ.unitary).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)
  have hrelInt_eq : spanProd '' interior (domainG n) = relInt := by
    ext ⟨u, c⟩
    simp only [relInt, interior_domainG, mem_image, mem_prod, mem_univ, and_true, Prod.exists,
      spanProd, ContinuousLinearEquiv.prodCongr_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.refl_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨p, c', hp, rfl, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, c, hp, rfl, rfl⟩
  let domIntEquiv : interior (domainG n) ≃ₜ relInt :=
    homeomorphSetImage spanProd.toHomeomorph hrelInt_eq
  let eInt : relInt ≃ₜ interior (polytopeG lam) := domIntEquiv.symm.trans eDiagInt
  let gQ : EuclideanSpace ℝ (Fin (n + 1)) → orthantSubspace Q hSQ.unitary × ℝ :=
    fun μ ↦ spanProd (gDiag μ)
  refine ⟨eInt, gQ, fun vc ↦ ?_, fun μ hμ ↦ ?_,
    spanProd.toContinuousLinearMap.contDiff.comp_contDiffOn hgDiag_diff⟩
  · let pc : interior (domainG n) := domIntEquiv.symm vc
    have hvc : (vc.1.1.1, vc.1.2) = (orthantCoordMap Q hSQ.unitary pc.1.1, pc.1.2) := by
      have happ := congrArg Subtype.val (domIntEquiv.apply_symm_apply vc)
      have h1 := congrArg (fun x : orthantSubspace Q hSQ.unitary × ℝ ↦ x.1.1) happ
      have h2 := congrArg Prod.snd happ
      exact Prod.ext h1.symm h2.symm
    change (eDiagInt pc : EuclideanSpace ℝ (Fin (n + 1))) =
      mapG S hSQ.isHermitian (vc.1.1.1, vc.1.2)
    rw [heDiagInt pc, hvc, mapG_orthantCoordMap hSQ pc.1.1 pc.1.2]
  · simp only [gQ, hgDiag_eq μ hμ]
    rfl

/-- **Real symmetric interior diffeomorphism for `G`**: for a real symmetric `n × n` matrix `S`
with simple ascending spectrum `lam` and orthogonal eigenbasis `Q`, `mapG S hS` restricts to a
homeomorphism `interior (positiveOrthant Q ×ˢ Set.univ) ≃ₜ interior (polytopeG lam)` with `C^⊤`
inverse on `interior (polytopeG lam)`. -/
theorem mapGRealInteriorHomeomorph {S Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    ∃ (eInt : interior (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ vc : interior (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)),
        (eInt vc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) := by
  obtain ⟨_, eDiagInt, gDiag, _, heDiagInt, hgDiag_eq, hgDiag_diff⟩ := tildeGHomeomorph hlam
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
  let eProd : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    eQ.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hdom_eq : eProd '' domainG n = positiveOrthant Q ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨v, c⟩
    simp only [mem_image, mem_domainG_iff, mem_prod, mem_univ, and_true, Prod.exists, eProd,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨p, c', hp, rfl, rfl⟩
      exact (mem_positiveOrthant_iff hSQ.unitary _).mpr ⟨p, hp, rfl⟩
    · intro hv
      obtain ⟨p, hp, rfl⟩ := (mem_positiveOrthant_iff hSQ.unitary v).mp hv
      exact ⟨p, c, hp, rfl, rfl⟩
  have hint_eq : eProd '' interior (domainG n) =
      interior (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) := by
    rw [← hdom_eq]
    exact eProd.toHomeomorph.image_interior (domainG n)
  let domIntEquiv :
      interior (domainG n) ≃ₜ interior (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) :=
    homeomorphSetImage eProd.toHomeomorph hint_eq
  let eInt : interior (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) ≃ₜ interior (polytopeG lam) :=
    domIntEquiv.symm.trans eDiagInt
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun μ ↦ eProd (gDiag μ)
  refine ⟨eInt, g, fun vc ↦ ?_, fun μ hμ ↦ ?_,
    eProd.toContinuousLinearMap.contDiff.comp_contDiffOn hgDiag_diff⟩
  · let pc : interior (domainG n) := domIntEquiv.symm vc
    have hvc : vc.1 = (orthantCoordMap Q hSQ.unitary pc.1.1, pc.1.2) := by
      have happ := congrArg Subtype.val (domIntEquiv.apply_symm_apply vc)
      rw [← happ]
      rfl
    change (eDiagInt pc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1
    rw [heDiagInt pc, hvc, mapG_orthantCoordMap hSQ pc.1.1 pc.1.2]
  · simp only [g, hgDiag_eq μ hμ]
    rfl

end GeneralHermitianHomeomorphism

section TraceAndNormSquareSlices

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma trace_re_eq_sum_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    RCLike.re S.trace = ∑ k : Fin n, lam k := by
  have h1 := sum_eigenvaluesInc_eq_trace hSQ.isHermitian
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ eigenvaluesInc_of_eigenbasis hlam.monotone hSQ k

private lemma trace_sq_re_eq_sum_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) :
    RCLike.re (S * S).trace = ∑ k : Fin n, lam k ^ 2 := by
  have h1 := sum_sq_eigenvaluesInc_eq_trace_sq hSQ.isHermitian
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eigenvaluesInc_of_eigenbasis hlam.monotone hSQ k]

/-- **Trace slice homeomorphism for `G^c`**: for every `c : ℝ`, `mapG S hS` restricts to a
homeomorphism `(positiveOrthant Q ×ˢ {c}) ≃ₜ polytopeGc lam c`. -/
theorem mapGcHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam) (c : ℝ) :
    ∃ eGc : (positiveOrthant Q ×ˢ ({c} : Set ℝ)) ≃ₜ polytopeGc lam c,
      ∀ vc : positiveOrthant Q ×ˢ ({c} : Set ℝ),
        (eGc vc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1 := by
  obtain ⟨e, he⟩ := mapGHomeomorph hlam hSQ
  have htr := trace_re_eq_sum_of_eigenbasis hlam hSQ
  let s : Set (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) :=
    {vc | vc.1 ∈ positiveOrthant Q ×ˢ ({c} : Set ℝ)}
  let t : Set (polytopeG lam) := {μ | μ.1 ∈ polytopeGc lam c}
  have hst : ∀ vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ), e vc ∈ t ↔ vc ∈ s := by
    intro vc
    have hpoly : mapG S hSQ.isHermitian vc.1 ∈ polytopeG lam := he vc ▸ (e vc).2
    simp only [t, s, mem_polytopeGc_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
      he vc, sum_mapG hSQ.isHermitian vc.1.1 vc.1.2, htr]
    exact ⟨fun ⟨_, hsum⟩ ↦ ⟨vc.2.1, add_left_cancel hsum⟩,
      fun ⟨_, hc⟩ ↦ ⟨hpoly, by rw [hc]⟩⟩
  let es : s ≃ₜ t := homeomorphSubtypeOfIff e s t hst
  let domEq : (positiveOrthant Q ×ˢ ({c} : Set ℝ)) ≃ₜ s :=
    { toFun := fun vc ↦ ⟨⟨vc.1, ⟨vc.2.1, trivial⟩⟩, vc.2⟩
      invFun := fun vc ↦ ⟨vc.1.1, vc.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let codEq : t ≃ₜ polytopeGc lam c :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1⟩, μ.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨(domEq.trans es).trans codEq, fun vc ↦ ?_⟩
  change (e (domEq vc).1 : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1
  exact he (domEq vc).1

/-- Smooth inverse slice correspondence for `G^c`: the `C^⊤` interior inverse `g` of `tildeG lam`
restricts to a bijection between the interior trace slice
`{μ ∈ interior (polytopeG lam) | ∑ j, μ j = ∑ k, lam k + c}` and
`{pc ∈ interior (domainG n) | pc.2 = c}`. -/
theorem tildeGc_smooth_slice_inverse {lam : Fin n → ℝ} (hlam : StrictMono lam) (c : ℝ) :
    ∃ (eInt : interior (domainG n) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ pc : interior (domainG n),
        (eInt pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) ∧
      Set.BijOn g
        {μ ∈ interior (polytopeG lam) | ∑ j : Fin (n + 1), μ j = ∑ k : Fin n, lam k + c}
        {pc ∈ interior (domainG n) | pc.2 = c} := by
  obtain ⟨_, eInt, g, _, heInt, hg_eq, hg_diff⟩ := tildeGHomeomorph hlam
  refine ⟨eInt, g, heInt, hg_eq, hg_diff, ?_, ?_, ?_⟩
  · rintro μ ⟨hμ_int, hμ_sum⟩
    rw [hg_eq μ hμ_int]
    let pc := eInt.symm ⟨μ, hμ_int⟩
    have htilde : tildeG lam pc.1 = μ := by
      rw [← heInt pc]
      exact congrArg Subtype.val (eInt.apply_symm_apply ⟨μ, hμ_int⟩)
    have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1.1 pc.1.2
    simp only [tildeG_def, Matrix.trace_diagonal, RCLike.re_to_real] at htilde hsum
    rw [htilde, hμ_sum] at hsum
    exact ⟨pc.2, add_left_cancel hsum.symm⟩
  · rintro μ₁ ⟨hμ₁, _⟩ μ₂ ⟨hμ₂, _⟩ hgeq
    rw [hg_eq μ₁ hμ₁, hg_eq μ₂ hμ₂] at hgeq
    have hsub : eInt.symm ⟨μ₁, hμ₁⟩ = eInt.symm ⟨μ₂, hμ₂⟩ := Subtype.ext hgeq
    exact congrArg Subtype.val (eInt.symm.injective hsub)
  · rintro pc ⟨hpc_int, hpc_c⟩
    let μ := tildeG lam pc
    have hμ_int : μ ∈ interior (polytopeG lam) :=
      tildeG_mem_interior_polytopeG_of_mem_interior hlam hpc_int
    have hμ_sum : ∑ j : Fin (n + 1), μ j = ∑ k : Fin n, lam k + c := by
      have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1 pc.2
      simpa [μ, tildeG_def, Matrix.trace_diagonal, hpc_c] using hsum
    refine ⟨μ, ⟨hμ_int, hμ_sum⟩, ?_⟩
    rw [hg_eq μ hμ_int]
    have he : eInt ⟨pc, hpc_int⟩ = ⟨μ, hμ_int⟩ := Subtype.ext (heInt ⟨pc, hpc_int⟩)
    rw [← he, eInt.symm_apply_apply]

/-- **Trace and norm-square slice homeomorphism for `G^{r, c}`**: for every `0 ≤ r` and `c : ℝ`,
`mapG S hS` restricts to a homeomorphism
`((positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ {c}) ≃ₜ polytopeGrc lam r c`. -/
theorem mapGrcHomeomorph {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (hSQ : IsEigenbasisMatrix S Q lam)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    ∃ eGrc : ((positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ ({c} : Set ℝ)) ≃ₜ polytopeGrc lam r c,
      ∀ vc : (positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ ({c} : Set ℝ),
        (eGrc vc : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1 := by
  obtain ⟨e, he⟩ := mapGHomeomorph hlam hSQ
  have htr := trace_re_eq_sum_of_eigenbasis hlam hSQ
  have htr2 := trace_sq_re_eq_sum_of_eigenbasis hlam hSQ
  let s : Set (positiveOrthant Q ×ˢ (Set.univ : Set ℝ)) :=
    {vc | vc.1 ∈ (positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ ({c} : Set ℝ)}
  let t : Set (polytopeG lam) := {μ | μ.1 ∈ polytopeGrc lam r c}
  have hst : ∀ vc : positiveOrthant Q ×ˢ (Set.univ : Set ℝ), e vc ∈ t ↔ vc ∈ s := by
    intro vc
    have hpoly : mapG S hSQ.isHermitian vc.1 ∈ polytopeG lam := he vc ▸ (e vc).2
    have hsum := sum_mapG hSQ.isHermitian vc.1.1 vc.1.2
    have hnorm := norm_sq_mapG hSQ.isHermitian vc.1.1 vc.1.2
    have hsq_eq : ∑ j : Fin (n + 1), (mapG S hSQ.isHermitian vc.1 j) ^ 2 =
        ‖mapG S hSQ.isHermitian vc.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sq_abs]
    simp only [t, s, mem_polytopeGrc_iff, mem_polytopeGc_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_singleton_iff,
      he vc, hsum, htr, hsq_eq, hnorm, htr2]
    constructor
    · rintro ⟨⟨_, hsum_eq⟩, hnorm_eq⟩
      have hc : vc.1.2 = c := add_left_cancel hsum_eq
      rw [hc] at hnorm_eq
      have hnsq : ‖vc.1.1‖ ^ 2 = r ^ 2 := by linarith
      have hnr : ‖vc.1.1‖ = r := by nlinarith [norm_nonneg vc.1.1]
      exact ⟨⟨vc.2.1, hnr⟩, hc⟩
    · rintro ⟨⟨_, hnr⟩, hc⟩
      refine ⟨⟨hpoly, by rw [hc]⟩, ?_⟩
      rw [hnr, hc]
  let es : s ≃ₜ t := homeomorphSubtypeOfIff e s t hst
  let domEq : ((positiveOrthant Q ∩ Metric.sphere 0 r) ×ˢ ({c} : Set ℝ)) ≃ₜ s :=
    { toFun := fun vc ↦ ⟨⟨vc.1, ⟨vc.2.1.1, trivial⟩⟩, vc.2⟩
      invFun := fun vc ↦ ⟨vc.1.1, vc.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let codEq : t ≃ₜ polytopeGrc lam r c :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1.1⟩, μ.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨(domEq.trans es).trans codEq, fun vc ↦ ?_⟩
  change (e (domEq vc).1 : EuclideanSpace ℝ (Fin (n + 1))) = mapG S hSQ.isHermitian vc.1
  exact he (domEq vc).1

/-- Smooth inverse slice correspondence for `G^{r, c}`: the `C^⊤` interior inverse `g` of
`tildeG lam` restricts to a bijection between the interior trace-and-norm-square slice and
`{pc ∈ interior (domainG n) | ‖pc.1‖ = r ∧ pc.2 = c}`. -/
theorem tildeGrc_smooth_slice_inverse {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    ∃ (eInt : interior (domainG n) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ pc : interior (domainG n),
        (eInt pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) ∧
      Set.BijOn g
        {μ ∈ interior (polytopeG lam) |
          ∑ j : Fin (n + 1), μ j = ∑ k : Fin n, lam k + c ∧
          ∑ j : Fin (n + 1), μ j ^ 2 = ∑ k : Fin n, lam k ^ 2 + 2 * r ^ 2 + c ^ 2}
        {pc ∈ interior (domainG n) | ‖pc.1‖ = r ∧ pc.2 = c} := by
  obtain ⟨_, eInt, g, _, heInt, hg_eq, hg_diff⟩ := tildeGHomeomorph hlam
  refine ⟨eInt, g, heInt, hg_eq, hg_diff, ?_, ?_, ?_⟩
  · rintro μ ⟨hμ_int, hμ_sum, hμ_sq⟩
    rw [hg_eq μ hμ_int]
    let pc := eInt.symm ⟨μ, hμ_int⟩
    have htilde : tildeG lam pc.1 = μ := by
      rw [← heInt pc]
      exact congrArg Subtype.val (eInt.apply_symm_apply ⟨μ, hμ_int⟩)
    have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1.1 pc.1.2
    have hnorm := norm_sq_mapG (Matrix.isHermitian_diagonal lam) pc.1.1 pc.1.2
    have htr2 : (Matrix.diagonal lam * Matrix.diagonal lam).trace = ∑ k : Fin n, lam k ^ 2 := by
      simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
    have hμ_norm_sq : ‖μ‖ ^ 2 = ∑ j : Fin (n + 1), μ j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sq_abs]
    rw [tildeG_def] at htilde
    rw [htilde, Matrix.trace_diagonal, RCLike.re_to_real, hμ_sum] at hsum
    have hc : pc.1.2 = c := add_left_cancel hsum.symm
    rw [htilde, htr2, RCLike.re_to_real, hμ_norm_sq, hμ_sq, hc] at hnorm
    have hnsq : ‖pc.1.1‖ ^ 2 = r ^ 2 := by linarith
    have hnr : ‖pc.1.1‖ = r := by nlinarith [norm_nonneg pc.1.1]
    exact ⟨pc.2, hnr, hc⟩
  · rintro μ₁ ⟨hμ₁, _⟩ μ₂ ⟨hμ₂, _⟩ hgeq
    rw [hg_eq μ₁ hμ₁, hg_eq μ₂ hμ₂] at hgeq
    have hsub : eInt.symm ⟨μ₁, hμ₁⟩ = eInt.symm ⟨μ₂, hμ₂⟩ := Subtype.ext hgeq
    exact congrArg Subtype.val (eInt.symm.injective hsub)
  · rintro pc ⟨hpc_int, hpc_r, hpc_c⟩
    let μ := tildeG lam pc
    have hμ_int : μ ∈ interior (polytopeG lam) :=
      tildeG_mem_interior_polytopeG_of_mem_interior hlam hpc_int
    have hμ_sum : ∑ j : Fin (n + 1), μ j = ∑ k : Fin n, lam k + c := by
      have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1 pc.2
      simpa [μ, tildeG_def, Matrix.trace_diagonal, hpc_c] using hsum
    have hμ_sq : ∑ j : Fin (n + 1), μ j ^ 2 = ∑ k : Fin n, lam k ^ 2 + 2 * r ^ 2 + c ^ 2 := by
      have hnorm := norm_sq_mapG (Matrix.isHermitian_diagonal lam) pc.1 pc.2
      have htr2 : (Matrix.diagonal lam * Matrix.diagonal lam).trace = ∑ k : Fin n, lam k ^ 2 := by
        simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
      have hμ_norm_sq : ‖μ‖ ^ 2 = ∑ j : Fin (n + 1), μ j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [sq_abs]
      rw [← hμ_norm_sq, show μ = tildeG lam pc from rfl, tildeG_def, hnorm, htr2,
        RCLike.re_to_real, hpc_r, hpc_c]
    refine ⟨μ, ⟨hμ_int, hμ_sum, hμ_sq⟩, ?_⟩
    rw [hg_eq μ hμ_int]
    have he : eInt ⟨pc, hpc_int⟩ = ⟨μ, hμ_int⟩ := Subtype.ext (heInt ⟨pc, hpc_int⟩)
    rw [← he, eInt.symm_apply_apply]

end TraceAndNormSquareSlices

end Papers.arxiv_2108_06285

end
