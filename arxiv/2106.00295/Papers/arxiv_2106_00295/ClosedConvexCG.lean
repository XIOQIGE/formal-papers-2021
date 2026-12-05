module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.CuttingPlaneClosure

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Chvátal–Gomory Closure of General Closed Convex Sets

Conical convergence of Chvátal–Gomory cut sequences, finite-cone containment of infinitely many
Chvátal–Gomory cuts separating a sandwiched rational half-space polyhedron, polyhedrality of the
closed conical hull of Chvátal–Gomory cuts, and the finite-generation characterization of the
Chvátal–Gomory closure in Lean with standard axioms for `arXiv:2106.00295v1`.

## Main declarations

- `exists_conicallyConverges_validInequality_of_cgCutSet`: every sequence of Chvátal–Gomory cuts of
  `K` with pairwise distinct integer normal vectors admits a subsequence conically converging to a
  valid inequality of `K`.
- `exists_subseq_conicallyConverges_validInequality_of_mem_cgCutSet`: every injective sequence in
  `cgCutSet K` admits a subsequence conically converging to a lifted valid inequality of `K`.
- `exists_finset_cgCutSet_hull_of_supportFun_gt`: given a finite Chvátal–Gomory relaxation
  `P = ⋂ f ∈ F, cgHalfspace K f ⊆ K`, any infinite sequence of Chvátal–Gomory cuts of `K` invalid
  for `P` admits an infinite index set contained in the conical hull of a single finite subset of
  `cgCutSet K`.
- `exists_finset_cgCutSet_hull_of_mem_closedConeHull`: when a nonempty finite Chvátal–Gomory
  relaxation `⋂ f ∈ F, cgHalfspace K f` lies inside `K`, every vector in
  `closedConeHull (cgCutSet K)` belongs to the conical hull of a finite subset of `cgCutSet K`.
- `isCGFinitelyGenerated_iff_exists_finset_subset`: `cgClosure K` is finitely generated if and only
  if there exists a finite subset `F ⊆ ℤ^n` with `(⋂ f ∈ F, cgHalfspace K f) ⊆ K`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 1.1 (``) and Section 3 (``:
``, ``,
``, and proof of ``).

## Formalization Notes

1. In `arXiv:2106.00295v1` (``, lines 396–404), a constant
   sequence of Chvátal–Gomory cuts `(c, ⌊σ_K(c)⌋)` with non-integral `σ_K(c)` conically converges
   only to positive multiples of `(c, ⌊σ_K(c)⌋)`, which is invalid for `K`; the proof uses
   `‖r^i‖ → ∞`, which holds whenever the integer normals `r^i` are pairwise distinct (in particular
   for any injective sequence in `cgCutSet K`).
2. In `arXiv:2106.00295v1` (``, lines 495–509), applying
   affine Farkas duality on `P = ⋂ f ∈ F, cgHalfspace K f` requires `P` to be nonempty (see
   `IceCreamCounterexample.lean` and `README.md#formalization-notes`). The main equivalence
   `isCGFinitelyGenerated_iff_exists_finset_subset` remains unconditional because `P = ∅` forces
   `cgClosure K = ∅ = P` directly. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Bounded lattice finiteness and conical convergence of Chvátal–Gomory cuts -/

private lemma abs_intCast_le_norm_intVec {n : ℕ} (z : Fin n → ℤ) (j : Fin n) :
    |(z j : ℝ)| ≤ ‖intVec z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (z j : ℝ) ^ 2 = ‖(intVec z).ofLp j‖ ^ 2 := by
    rw [intVec_ofLp, Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖(intVec z).ofLp i‖ ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

private lemma finite_intVec_norm_le {n : ℕ} (R : ℝ) :
    {z : Fin n → ℤ | ‖intVec z‖ ≤ R}.Finite := by
  by_cases hR : R < 0
  · have hempty : {z : Fin n → ℤ | ‖intVec z‖ ≤ R} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hR.trans_le (norm_nonneg _)
    rw [hempty]
    exact Set.finite_empty
  · push Not at hR
    let M : ℤ := ⌊R⌋ + 1
    have hbox : {z : Fin n → ℤ | ∀ i : Fin n, z i ∈ Set.Icc (-M) M}.Finite :=
      Set.Finite.pi' fun _ ↦ Set.finite_Icc (-M) M
    refine hbox.subset fun z hz j ↦ ?_
    have hj : |(z j : ℝ)| ≤ R := (abs_intCast_le_norm_intVec z j).trans hz
    have hlt : R < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Int.lt_floor_add_one R
    have h1 : ((-M : ℤ) : ℝ) ≤ (z j : ℝ) := by
      rw [Int.cast_neg]; linarith [(abs_le.mp hj).1]
    have h2 : (z j : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hj).2]
    exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩

private lemma tendsto_norm_intVec_atTop_of_injective {n : ℕ} {r : ℕ → Fin n → ℤ}
    (hinj : Function.Injective r) :
    Tendsto (fun i ↦ ‖intVec (r i)‖) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro R
  have hfin : (r ⁻¹' {z : Fin n → ℤ | ‖intVec z‖ ≤ R}).Finite :=
    (finite_intVec_norm_le R).preimage hinj.injOn
  let N : ℕ := hfin.toFinset.sup id + 1
  refine ⟨N, fun i hi ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt.le
  have hle : i ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- **Conical convergence of Chvátal–Gomory cuts**: for any set `K` in `EuclideanSpace ℝ (Fin n)`
and any sequence of Chvátal–Gomory cuts `(intVec (r i), ⌊b i⌋)` with
`supportFun K (intVec (r i)) = b i` and `r` injective, some subsequence conically converges to a
lifted cut `liftCut r_star r0_star` defining a valid inequality `⟪r_star, x⟫_ℝ ≤ r0_star` of `K`. -/
theorem exists_conicallyConverges_validInequality_of_cgCutSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (r : ℕ → Fin n → ℤ) (b : ℕ → ℝ)
    (hmem : ∀ i, supportFun K (intVec (r i)) = (b i : EReal))
    (hinj : Function.Injective r) :
    ∃ (φ : ℕ → ℕ) (r_star : EuclideanSpace ℝ (Fin n)) (r0_star : ℝ),
      StrictMono φ ∧
      ConicallyConverges (fun k ↦ liftCut (intVec (r (φ k))) (⌊b (φ k)⌋ : ℝ))
        (liftCut r_star r0_star) ∧
      IsValidInequality K r_star r0_star := by
  let w : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun i ↦ liftCut (intVec (r i)) (⌊b i⌋ : ℝ)
  have hw_norm_atTop : Tendsto (fun i ↦ ‖w i‖) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) (tendsto_norm_intVec_atTop_of_injective hinj)
    simpa [w] using norm_cutNormal_le (w i)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hw_norm_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let w_shift : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun m ↦ w (m + N₀)
  have hw_shift_pos (m : ℕ) : 0 < ‖w_shift m‖ :=
    zero_lt_one.trans_le (hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  let γ : ℕ → ℝ := fun m ↦ (‖w_shift m‖)⁻¹
  have hγ_pos (m : ℕ) : 0 < γ m := inv_pos.mpr (hw_shift_pos m)
  have hu_sphere (m : ℕ) : γ m • w_shift m ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (hγ_pos m).le]
    exact inv_mul_cancel₀ (hw_shift_pos m).ne'
  obtain ⟨w_star, hw_star_mem, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).isSeqCompact hu_sphere
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ_mono : StrictMono φ := fun a₁ a₂ ha ↦ Nat.add_lt_add_right (hψ_mono ha) N₀
  let r_star : EuclideanSpace ℝ (Fin n) := cutNormal w_star
  let r0_star : ℝ := cutBound w_star
  have hw_star_eq : liftCut r_star r0_star = w_star := liftCut_cutNormal_cutBound w_star
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    have hn : ‖w_star‖ = 1 := by simpa using hw_star_mem
    rw [h0, norm_zero] at hn; norm_num at hn
  let l : ℕ → ℝ := fun k ↦ γ (ψ k)
  have hl_pos (k : ℕ) : 0 < l k := hγ_pos (ψ k)
  have hl_tend : Tendsto (fun k ↦ l k • w (φ k)) atTop (𝓝 (liftCut r_star r0_star)) := by
    rw [hw_star_eq]; exact hψ_tend
  have hl_zero : Tendsto l atTop (𝓝 0) := by
    have hnorm_φ : Tendsto (fun k ↦ ‖w (φ k)‖) atTop atTop :=
      hw_norm_atTop.comp hφ_mono.tendsto_atTop
    exact tendsto_inv_atTop_zero.comp hnorm_φ
  have hr_tend : Tendsto (fun k ↦ l k • intVec (r (φ k))) atTop (𝓝 r_star) := by
    have ht := ((cutNormalCLM n).continuous.tendsto (liftCut r_star r0_star)).comp hl_tend
    have h1 : (cutNormalCLM n) (liftCut r_star r0_star) = r_star := cutNormal_liftCut _ _
    rw [h1] at ht
    exact ht.congr fun k ↦ by
      change cutNormal (l k • w (φ k)) = l k • intVec (r (φ k))
      simp [w]
  have hb_tend : Tendsto (fun k ↦ l k * (⌊b (φ k)⌋ : ℝ)) atTop (𝓝 r0_star) := by
    have ht := ((cutBoundCLM n).continuous.tendsto (liftCut r_star r0_star)).comp hl_tend
    have h1 : (cutBoundCLM n) (liftCut r_star r0_star) = r0_star := cutBound_liftCut _ _
    rw [h1] at ht
    exact ht.congr fun k ↦ by
      change cutBound (l k • w (φ k)) = l k * (⌊b (φ k)⌋ : ℝ)
      simp [w]
  refine ⟨φ, r_star, r0_star, hφ_mono, ⟨hw_star_eq ▸ hw_star_ne, l, hl_pos, hl_tend⟩, ?_⟩
  intro x hxK
  have hle_k (k : ℕ) : ⟪l k • intVec (r (φ k)), x⟫_ℝ ≤ l k * (⌊b (φ k)⌋ : ℝ) + l k := by
    have hx_le_b : ⟪intVec (r (φ k)), x⟫_ℝ ≤ b (φ k) := by
      have he := (le_supportFun (c := intVec (r (φ k))) hxK).trans_eq (hmem (φ k))
      exact EReal.coe_le_coe_iff.mp he
    have hb_le : b (φ k) ≤ (⌊b (φ k)⌋ : ℝ) + 1 := (Int.lt_floor_add_one (b (φ k))).le
    rw [real_inner_smul_left]
    have hm := mul_le_mul_of_nonneg_left (hx_le_b.trans hb_le) (hl_pos k).le
    linarith
  have hlhs : Tendsto (fun k ↦ ⟪l k • intVec (r (φ k)), x⟫_ℝ) atTop (𝓝 ⟪r_star, x⟫_ℝ) :=
    hr_tend.inner tendsto_const_nhds
  have hrhs : Tendsto (fun k ↦ l k * (⌊b (φ k)⌋ : ℝ) + l k) atTop (𝓝 r0_star) := by
    simpa using hb_tend.add hl_zero
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_k)

/-- **Conical convergence for injective sequences in `cgCutSet K`**: every injective sequence in
`cgCutSet K` admits a subsequence conically converging to `liftCut r_star r0_star` for a valid
inequality `⟪r_star, x⟫_ℝ ≤ r0_star` of `K`. -/
theorem exists_subseq_conicallyConverges_validInequality_of_mem_cgCutSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (w : ℕ → EuclideanSpace ℝ (Fin (n + 1)))
    (hw : ∀ i, w i ∈ cgCutSet K) (hinj : Function.Injective w) :
    ∃ (φ : ℕ → ℕ) (r_star : EuclideanSpace ℝ (Fin n)) (r0_star : ℝ),
      StrictMono φ ∧
      ConicallyConverges (fun k ↦ w (φ k)) (liftCut r_star r0_star) ∧
      IsValidInequality K r_star r0_star := by
  classical
  have hshift : ∃ N₁ : ℕ, ∀ m : ℕ, w (m + N₁) ≠ trivialCut n := by
    by_cases hex : ∃ i₀ : ℕ, w i₀ = trivialCut n
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨i₀ + 1, fun m hm ↦ ?_⟩
      have heq : m + (i₀ + 1) = i₀ := hinj (hm.trans hi₀.symm)
      omega
    · push Not at hex
      exact ⟨0, fun m ↦ by simpa using hex m⟩
  obtain ⟨N₁, hN₁⟩ := hshift
  have hcut (m : ℕ) : ∃ (c : Fin n → ℤ) (b : ℝ),
      supportFun K (intVec c) = (b : EReal) ∧ w (m + N₁) = liftCut (intVec c) (⌊b⌋ : ℝ) := by
    rcases hw (m + N₁) with htriv | hcr
    · exact False.elim (hN₁ m htriv)
    · exact hcr
  choose c b hc_sup hw_eq using hcut
  have hc_inj : Function.Injective c := by
    intro m₁ m₂ hm
    have hb_eq : b m₁ = b m₂ := by
      have he : (b m₁ : EReal) = (b m₂ : EReal) := by
        rw [← hc_sup m₁, ← hc_sup m₂, hm]
      exact EReal.coe_eq_coe_iff.mp he
    have hw_same : w (m₁ + N₁) = w (m₂ + N₁) := by
      rw [hw_eq m₁, hw_eq m₂, hm, hb_eq]
    have hidx := hinj hw_same
    omega
  obtain ⟨φ₀, r_star, r0_star, hφ₀_mono, hconv₀, hval⟩ :=
    exists_conicallyConverges_validInequality_of_cgCutSet c b hc_sup hc_inj
  refine ⟨fun k ↦ φ₀ k + N₁, r_star, r0_star,
    fun a₁ a₂ ha ↦ Nat.add_lt_add_right (hφ₀_mono ha) N₁, ?_, hval⟩
  rcases hconv₀ with ⟨hne, l, hl_pos, hl_tend⟩
  refine ⟨hne, l, hl_pos, hl_tend.congr fun k ↦ ?_⟩
  dsimp only
  rw [← hw_eq (φ₀ k)]

/-! ### 2. Finite Chvátal–Gomory relaxations, affine Farkas bridge, and invalid cut containment -/

private def cgFinCutFinset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : Finset (Fin n → ℤ)) : Finset (EuclideanSpace ℝ (Fin (n + 1))) := by
  classical
  exact insert (trivialCut n)
    ((F.filter fun f ↦ supportFun K (intVec f) ≠ ⊤).image fun f ↦
      liftCut (intVec f) (⌊(supportFun K (intVec f)).toReal⌋ : ℝ))

private lemma trivialCut_mem_cgFinCutFinset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (F : Finset (Fin n → ℤ)) : trivialCut n ∈ cgFinCutFinset K F := by
  classical
  unfold cgFinCutFinset
  exact Finset.mem_insert_self _ _

private lemma cgFinCutFinset_subset_cgCutSet {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (F : Finset (Fin n → ℤ)) :
    (cgFinCutFinset K F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K := by
  classical
  intro w hw
  unfold cgFinCutFinset at hw
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact trivialCut_mem_cgCutSet K
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw'
    have hftop : supportFun K (intVec f) ≠ ⊤ := (Finset.mem_filter.mp hf).2
    cases hs : supportFun K (intVec f) with
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hKne
      have hle := le_supportFun (c := intVec f) hx₀
      rw [hs] at hle
      exact False.elim ((EReal.bot_lt_coe _).not_ge hle)
    | coe r =>
      exact Or.inr ⟨f, r, hs, by simp⟩
    | top => exact False.elim (hftop hs)

private lemma cutClosure_cgFinCutFinset_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (F : Finset (Fin n → ℤ)) :
    cutClosure (cgFinCutFinset K F : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ⋂ f ∈ F, cgHalfspace K f := by
  classical
  ext x
  rw [mem_cutClosure_iff, Set.mem_iInter₂]
  constructor
  · intro hx f hf
    rw [cgHalfspace_def, Set.mem_ofPred_eq]
    cases hs : supportFun K (intVec f) with
    | bot =>
      obtain ⟨x₀, hx₀⟩ := hKne
      have hle := le_supportFun (c := intVec f) hx₀
      rw [hs] at hle
      exact False.elim ((EReal.bot_lt_coe _).not_ge hle)
    | coe r =>
      have hff : f ∈ F.filter (fun g ↦ supportFun K (intVec g) ≠ ⊤) :=
        Finset.mem_filter.mpr ⟨hf, by rw [hs]; exact EReal.coe_ne_top r⟩
      have hw : liftCut (intVec f) (⌊(supportFun K (intVec f)).toReal⌋ : ℝ) ∈
          cgFinCutFinset K F := by
        unfold cgFinCutFinset
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hff)
      have hle := hx _ hw
      rw [erealFloor_coe, EReal.coe_le_coe_iff]
      simpa [hs] using hle
    | top => simp
  · intro hx w hw
    unfold cgFinCutFinset at hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [trivialCut_def]
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw'
      have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
      have hftop : supportFun K (intVec f) ≠ ⊤ := (Finset.mem_filter.mp hf).2
      cases hs : supportFun K (intVec f) with
      | bot =>
        obtain ⟨x₀, hx₀⟩ := hKne
        have hle := le_supportFun (c := intVec f) hx₀
        rw [hs] at hle
        exact False.elim ((EReal.bot_lt_coe _).not_ge hle)
      | coe r =>
        have hxf := hx f hfF
        rw [cgHalfspace_def, Set.mem_ofPred_eq, hs, erealFloor_coe, EReal.coe_le_coe_iff] at hxf
        simpa [hs] using hxf
      | top => exact False.elim (hftop hs)

private lemma isValidInequality_iff_liftCut_mem_hull_cgFinCutFinset {n : ℕ}
    {K P : Set (EuclideanSpace ℝ (Fin n))} (hKne : K.Nonempty)
    (F : Finset (Fin n → ℤ)) (hP_eq : P = ⋂ f ∈ F, cgHalfspace K f) (hPne : P.Nonempty)
    (d : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsValidInequality P d δ ↔
      liftCut d δ ∈ PointedCone.hull ℝ
        (cgFinCutFinset K F : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (cgFinCutFinset K F : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hcut : cutClosure Ω_F = P := (cutClosure_cgFinCutFinset_eq hKne F).trans hP_eq.symm
  have hne_cut : (cutClosure Ω_F).Nonempty := hcut.symm ▸ hPne
  have hclosed : IsClosed (PointedCone.hull ℝ Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    IsPolyhedralCone.isClosed (Submodule.fg_span (cgFinCutFinset K F).finite_toSet)
  have hclosed_eq :
      (closedConeHull Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (PointedCone.hull ℝ Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hclosed.closure_eq
  rw [← hcut, isValidInequality_cutClosure_iff (trivialCut_mem_cgFinCutFinset K F) hne_cut]
  change liftCut d δ ∈ (closedConeHull Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔
    liftCut d δ ∈ (PointedCone.hull ℝ Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1))))
  rw [hclosed_eq]

private lemma exists_StrictMono_mem_of_infinite {I : Set ℕ} (hI : I.Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ψ k ∈ I := by
  let ψ : ℕ → ℕ := Nat.rec hI.nonempty.choose (fun _ prev ↦ (hI.exists_gt prev).choose)
  have hmem : ∀ k : ℕ, ψ k ∈ I := fun k ↦ by
    cases k with
    | zero => exact hI.nonempty.choose_spec
    | succ m => exact (hI.exists_gt (ψ m)).choose_spec.1
  have hmono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k : ℕ ↦ (hI.exists_gt (ψ k)).choose_spec.2
  exact ⟨ψ, hmono, hmem⟩

private lemma conv_add_cone_valid_iff {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} {p_star : EuclideanSpace ℝ (Fin n)}
    (hp_mem : p_star ∈ V) {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP_mw : P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((∀ v ∈ V, ⟪v - p_star, x⟫_ℝ ≤ 0) ∧ (∀ r ∈ R, ⟪r, x⟫_ℝ ≤ 0)) ↔
      IsValidInequality P x ⟪x, p_star⟫_ℝ := by
  let C_R : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n)))
  constructor
  · rintro ⟨hV_le, hR_le⟩ y hy
    rw [hP_mw] at hy
    obtain ⟨z, hz, d, hd, rfl⟩ := Set.mem_add.mp hy
    have hz_le : ⟪x, z⟫_ℝ ≤ ⟪x, p_star⟫_ℝ := by
      have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin n) | ⟪x, w⟫_ℝ ≤ ⟪x, p_star⟫_ℝ} :=
        convex_halfSpace_le (innerSL ℝ x).toLinearMap.isLinear _
      refine convexHull_min (fun v hv ↦ ?_) hconv hz
      have hv' := hV_le v (Finset.mem_coe.mp hv)
      rw [inner_sub_left] at hv'
      have h1 : ⟪v, x⟫_ℝ = ⟪x, v⟫_ℝ := real_inner_comm x v
      have h2 : ⟪p_star, x⟫_ℝ = ⟪x, p_star⟫_ℝ := real_inner_comm x p_star
      change ⟪x, v⟫_ℝ ≤ ⟪x, p_star⟫_ℝ
      linarith
    let D_nonpos : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {w | ⟪x, w⟫_ℝ ≤ 0}
        zero_mem' := by simp
        add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          rw [Set.mem_ofPred_eq] at hw₁ hw₂
          change ⟪x, w₁ + w₂⟫_ℝ ≤ 0
          rw [inner_add_right]; linarith
        smul_mem' := fun c {w} hw ↦ by
          rw [Set.mem_ofPred_eq] at hw
          change ⟪x, c.1 • w⟫_ℝ ≤ 0
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos c.2 hw }
    have hd_le : ⟪x, d⟫_ℝ ≤ 0 := by
      have hspan : C_R ≤ D_nonpos := Submodule.span_le.mpr fun r hr ↦ by
        change ⟪x, r⟫_ℝ ≤ 0
        rw [real_inner_comm]; exact hR_le r (Finset.mem_coe.mp hr)
      exact hspan hd
    rw [inner_add_right]; linarith
  · intro hval
    refine ⟨fun v hv ↦ ?_, fun r hr ↦ ?_⟩
    · have hvP : v ∈ P := by
        rw [hP_mw]
        exact Set.mem_add.mpr ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
          0, C_R.zero_mem, add_zero v⟩
      have hle := hval v hvP
      rw [inner_sub_left]
      have h1 : ⟪v, x⟫_ℝ = ⟪x, v⟫_ℝ := real_inner_comm x v
      have h2 : ⟪p_star, x⟫_ℝ = ⟪x, p_star⟫_ℝ := real_inner_comm x p_star
      linarith
    · have hp_add : p_star + r ∈ P := by
        rw [hP_mw]
        exact Set.mem_add.mpr ⟨p_star, subset_convexHull ℝ _ (Finset.mem_coe.mpr hp_mem),
          r, PointedCone.subset_hull (Finset.mem_coe.mpr hr), rfl⟩
      have hle := hval (p_star + r) hp_add
      rw [inner_add_right] at hle
      have hrx : ⟪r, x⟫_ℝ = ⟪x, r⟫_ℝ := real_inner_comm x r
      linarith

private lemma exists_vertex_attaining_supportFun {n : ℕ}
    {V R : Finset (EuclideanSpace ℝ (Fin n))} (hVne : V.Nonempty)
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP_mw : P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) +
      (PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    {α : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hsup_le : supportFun P α ≤ (M : EReal)) :
    ∃ p ∈ V, supportFun P α = (⟪α, p⟫_ℝ : EReal) := by
  let C_R : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin n)))
  have ⟨v₀, hv₀⟩ := hVne
  have hR_nonpos (r : EuclideanSpace ℝ (Fin n)) (hr : r ∈ R) : ⟪r, α⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    by_contra hpos'
    have hpos : 0 < ⟪α, r⟫_ℝ := lt_of_not_ge hpos'
    let t : ℝ := max 0 ((M - ⟪α, v₀⟫_ℝ + 1) / ⟪α, r⟫_ℝ)
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_ge : (M - ⟪α, v₀⟫_ℝ + 1) / ⟪α, r⟫_ℝ ≤ t := le_max_right _ _
    have hmemP : v₀ + t • r ∈ P := by
      rw [hP_mw]
      exact Set.mem_add.mpr ⟨v₀, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀),
        t • r, PointedCone.smul_mem C_R ht_nn (PointedCone.subset_hull (Finset.mem_coe.mpr hr)),
        rfl⟩
    have hle_M : ⟪α, v₀ + t • r⟫_ℝ ≤ M :=
      EReal.coe_le_coe_iff.mp ((le_supportFun hmemP).trans hsup_le)
    rw [inner_add_right, real_inner_smul_right] at hle_M
    have hmul : M - ⟪α, v₀⟫_ℝ + 1 ≤ t * ⟪α, r⟫_ℝ := (div_le_iff₀ hpos).mp ht_ge
    linarith
  obtain ⟨p, hpV, hp_max⟩ := V.exists_max_image (fun v ↦ ⟪α, v⟫_ℝ) hVne
  refine ⟨p, hpV, le_antisymm ?_ ?_⟩
  · rw [← isValidInequality_iff_supportFun_le, ← conv_add_cone_valid_iff hpV hP_mw α]
    refine ⟨fun v hv ↦ ?_, hR_nonpos⟩
    rw [inner_sub_left]
    have h1 : ⟪v, α⟫_ℝ = ⟪α, v⟫_ℝ := real_inner_comm α v
    have h2 : ⟪p, α⟫_ℝ = ⟪α, p⟫_ℝ := real_inner_comm α p
    linarith [hp_max v hv]
  · have hpP : p ∈ P := by
      rw [hP_mw]
      exact Set.mem_add.mpr ⟨p, subset_convexHull ℝ _ (Finset.mem_coe.mpr hpV),
        0, C_R.zero_mem, add_zero p⟩
    exact le_supportFun hpP

/-- **Finite-cone containment for infinitely many invalid Chvátal–Gomory cuts**: given any set `K`
and a finite Chvátal–Gomory relaxation `P = ⋂ f ∈ F, cgHalfspace K f ⊆ K`, if `(c i, ⌊b i⌋)` is a
sequence of Chvátal–Gomory cuts of `K` (`supportFun K (intVec (c i)) = b i`) strictly violated by
`P` (`⌊b i⌋ < supportFun P (intVec (c i))`), there exist a finite subset `Λ ⊆ cgCutSet K` and an
infinite index set `I ⊆ ℕ` such that `liftCut (intVec (c i)) ⌊b i⌋ ∈ PointedCone.hull ℝ Λ` for all
`i ∈ I`. -/
theorem exists_finset_cgCutSet_hull_of_supportFun_gt {n : ℕ}
    {K P : Set (EuclideanSpace ℝ (Fin n))} (hPK : P ⊆ K)
    (F : Finset (Fin n → ℤ)) (hP_eq : P = ⋂ f ∈ F, cgHalfspace K f)
    (c : ℕ → Fin n → ℤ) (b : ℕ → ℝ)
    (hcK : ∀ i, supportFun K (intVec (c i)) = (b i : EReal))
    (hcP : ∀ i, ((⌊b i⌋ : ℝ) : EReal) < supportFun P (intVec (c i))) :
    ∃ (Λ : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (I : Set ℕ),
      (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      I.Infinite ∧
      ∀ i ∈ I, liftCut (intVec (c i)) (⌊b i⌋ : ℝ) ∈
        PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  have hPne : P.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 := hcP 0
    rw [hempty, supportFun_empty] at h0
    exact (EReal.bot_lt_coe _).not_gt h0
  have hKne : K.Nonempty := hPne.mono hPK
  have hP_rat : IsRationalPolyhedron P :=
    hP_eq ▸ IsRationalPolyhedron.biInter F fun f _ ↦ isRationalPolyhedron_cgHalfspace K f
  obtain ⟨V, R, hVne, hV_rat, hR_int, hP_mw, _⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron_euc hP_rat hPne
  have hsup_P_le (i : ℕ) : supportFun P (intVec (c i)) ≤ (b i : EReal) :=
    (supportFun_mono hPK (intVec (c i))).trans_eq (hcK i)
  have hatt (i : ℕ) : ∃ p : V, supportFun P (intVec (c i)) = (⟪intVec (c i), p.1⟫_ℝ : EReal) := by
    obtain ⟨p, hpV, hp_eq⟩ := exists_vertex_attaining_supportFun hVne hP_mw (hsup_P_le i)
    exact ⟨⟨p, hpV⟩, hp_eq⟩
  choose p_idx hp_idx using hatt
  obtain ⟨p_sub, hp_fiber⟩ := Finite.exists_infinite_fiber p_idx
  let p_star : EuclideanSpace ℝ (Fin n) := p_sub.1
  have hp_star_V : p_star ∈ V := p_sub.2
  let I₁ : Set ℕ := p_idx ⁻¹' {p_sub}
  have hI₁_inf : I₁.Infinite := Set.infinite_coe_iff.mp hp_fiber
  obtain ⟨q_star, hq_star⟩ := hV_rat (Finset.mem_coe.mpr hp_star_V)
  have hp_star_rat : p_star = ratVec q_star := hq_star.symm
  have hfloor_eq {i : ℕ} (hi : i ∈ I₁) : ⌊⟪intVec (c i), p_star⟫_ℝ⌋ = ⌊b i⌋ := by
    have hsup_eq : supportFun P (intVec (c i)) = (⟪intVec (c i), p_star⟫_ℝ : EReal) := by
      have hidx : p_idx i = p_sub := hi
      simpa [p_star, hidx] using hp_idx i
    have hgt : (⌊b i⌋ : ℝ) < ⟪intVec (c i), p_star⟫_ℝ :=
      EReal.coe_lt_coe_iff.mp (hsup_eq ▸ hcP i)
    have hle : ⟪intVec (c i), p_star⟫_ℝ ≤ b i :=
      EReal.coe_le_coe_iff.mp (hsup_eq ▸ hsup_P_le i)
    exact Int.floor_eq_iff.mpr ⟨hgt.le, hle.trans_lt (Int.lt_floor_add_one (b i))⟩
  let C : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | (∀ v ∈ V, ⟪v - p_star, x⟫_ℝ ≤ 0) ∧ (∀ r ∈ R, ⟪r, x⟫_ℝ ≤ 0)}
      zero_mem' := by simp
      add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ ⟨fun v hv ↦ by
        rw [inner_add_right]; linarith [hx₁.1 v hv, hx₂.1 v hv],
        fun r hr ↦ by rw [inner_add_right]; linarith [hx₁.2 r hr, hx₂.2 r hr]⟩
      smul_mem' := fun t {x} hx ↦ ⟨fun v hv ↦ by
        change ⟪v - p_star, t.1 • x⟫_ℝ ≤ 0
        rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos t.2 (hx.1 v hv),
        fun r hr ↦ by
          change ⟪r, t.1 • x⟫_ℝ ≤ 0
          rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos t.2 (hx.2 r hr)⟩ }
  have hC_rat : IsRationalPolyhedralCone C := by
    choose qV hqV using fun v : V ↦ hV_rat (Finset.mem_coe.mpr v.2)
    have hR_rat : (R : Set (EuclideanSpace ℝ (Fin n))) ⊆ ratPointsEuc n :=
      hR_int.trans (intPointsEuc_subset_ratPointsEuc n)
    choose qR hqR using fun r : R ↦ hR_rat (Finset.mem_coe.mpr r.2)
    let e : Fin (Fintype.card (V ⊕ R)) ≃ V ⊕ R := (Fintype.equivFin (V ⊕ R)).symm
    let A : Fin (Fintype.card (V ⊕ R)) → Fin n → ℚ := fun j ↦
      match e j with
      | Sum.inl v => qV v - q_star
      | Sum.inr r => qR r
    refine isRationalPolyhedralCone_iff_exists_rat_halfspaces.mpr ⟨_, A, ?_⟩
    ext x
    change ((∀ v ∈ V, ⟪v - p_star, x⟫_ℝ ≤ 0) ∧ (∀ r ∈ R, ⟪r, x⟫_ℝ ≤ 0)) ↔
      ∀ j, ⟪ratVec (A j), x⟫_ℝ ≤ 0
    constructor
    · rintro ⟨hV_x, hR_x⟩ j
      dsimp only [A]
      cases hj : e j with
      | inl v =>
        rw [ratVec_sub, hqV v, ← hp_star_rat]
        exact hV_x v.1 v.2
      | inr r =>
        rw [hqR r]
        exact hR_x r.1 r.2
    · intro hall
      refine ⟨fun v hv ↦ ?_, fun r hr ↦ ?_⟩
      · have hj := hall (e.symm (Sum.inl ⟨v, hv⟩))
        dsimp only [A] at hj
        rw [Equiv.apply_symm_apply, ratVec_sub, hqV ⟨v, hv⟩, ← hp_star_rat] at hj
        exact hj
      · have hj := hall (e.symm (Sum.inr ⟨r, hr⟩))
        dsimp only [A] at hj
        rw [Equiv.apply_symm_apply, hqR ⟨r, hr⟩] at hj
        exact hj
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_StrictMono_mem_of_infinite hI₁_inf
  have hc_mem_C (k : ℕ) : intVec (c (ψ k)) ∈ C := by
    have hidx : p_idx (ψ k) = p_sub := hψ_mem k
    have hsup_eq : supportFun P (intVec (c (ψ k))) = (⟪intVec (c (ψ k)), p_star⟫_ℝ : EReal) := by
      simpa [p_star, hidx] using hp_idx (ψ k)
    have hval : IsValidInequality P (intVec (c (ψ k))) ⟪intVec (c (ψ k)), p_star⟫_ℝ :=
      isValidInequality_iff_supportFun_le.mpr hsup_eq.le
    exact (conv_add_cone_valid_iff hp_star_V hP_mw (intVec (c (ψ k)))).mpr hval
  obtain ⟨J, k_star, hJ_inf, _, hchain⟩ :=
    exists_infinite_chain_sub_mem_cone_fract_eq hC_rat (fun k ↦ c (ψ k)) hc_mem_C q_star
  let i_star : ℕ := ψ k_star
  have hi_star_I₁ : i_star ∈ I₁ := hψ_mem k_star
  let Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
    insert (liftCut (intVec (c i_star)) (⌊b i_star⌋ : ℝ)) (cgFinCutFinset K F)
  have hΛ_sub : (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (Or.inr ⟨c i_star, b i_star, hcK i_star, rfl⟩)
      (cgFinCutFinset_subset_cgCutSet hKne F)
  refine ⟨Λ, ψ '' J, hΛ_sub, hJ_inf.image hψ_mono.injective.injOn, ?_⟩
  rintro _ ⟨k, hkJ, rfl⟩
  obtain ⟨hdiff_C, hfract_eq⟩ := hchain k hkJ
  rw [← hp_star_rat] at hfract_eq
  let d : EuclideanSpace ℝ (Fin n) := intVec (c (ψ k)) - intVec (c i_star)
  let δ : ℝ := ⟪d, p_star⟫_ℝ
  have hd_val : IsValidInequality P d δ :=
    (conv_add_cone_valid_iff hp_star_V hP_mw d).mp hdiff_C
  have hd_hull : liftCut d δ ∈
      PointedCone.hull ℝ (cgFinCutFinset K F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (isValidInequality_iff_liftCut_mem_hull_cgFinCutFinset hKne F hP_eq hPne d δ).mp hd_val
  let C_Λ : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hd_Λ : liftCut d δ ∈ C_Λ :=
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hd_hull
  have hstar_Λ : liftCut (intVec (c i_star)) (⌊b i_star⌋ : ℝ) ∈ C_Λ :=
    PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hbound_eq : (⌊b (ψ k)⌋ : ℝ) = (⌊b i_star⌋ : ℝ) + δ := by
    have hf₁ := hfloor_eq (hψ_mem k)
    have hf₂ := hfloor_eq hi_star_I₁
    rw [Int.fract, Int.fract, hf₁, hf₂] at hfract_eq
    dsimp only [δ, d]
    rw [inner_sub_left]
    linarith
  have hvec_eq : liftCut (intVec (c (ψ k))) (⌊b (ψ k)⌋ : ℝ) =
      liftCut (intVec (c i_star)) (⌊b i_star⌋ : ℝ) + liftCut d δ := by
    rw [← liftCut_add, hbound_eq]
    dsimp only [d]; rw [add_sub_cancel]
  rw [hvec_eq]
  exact C_Λ.add_mem hstar_Λ hd_Λ

/-! ### 3. Conic Carathéodory and finite generation of elements in `closedConeHull (cgCutSet K)` -/

private lemma conic_caratheodory_fin_succ {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {s₀ : EuclideanSpace ℝ (Fin m)} (hs₀ : s₀ ∈ S)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ PointedCone.hull ℝ S) :
    ∃ (lam : Fin (m + 1) → ℝ) (pt : Fin (m + 1) → EuclideanSpace ℝ (Fin m)),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, pt j ∈ S) ∧ y = ∑ j, lam j • pt j := by
  classical
  obtain ⟨c, hc_supp, hc_nn, rfl⟩ := PointedCone.mem_hull_set.mp hy
  let M : ℝ := ∑ w ∈ c.support, c w
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun w _ ↦ hc_nn w
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hc0 : ∀ w ∈ c.support, c w = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hc_nn w).mp hM0.symm
    have hsum0 : c.sum (fun w t ↦ t • w) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun w hw ↦ by rw [hc0 w hw, zero_smul]
    rw [hsum0]
    exact ⟨0, fun _ ↦ s₀, fun _ ↦ le_rfl, fun _ ↦ hs₀, by simp⟩
  · have hscaled_mem : M⁻¹ • c.sum (fun w t ↦ t • w) ∈ convexHull ℝ S := by
      rw [Finsupp.sum, Finset.smul_sum]
      have hrew : ∑ w ∈ c.support, M⁻¹ • (c w • w) = ∑ w ∈ c.support, (c w / M) • w :=
        Finset.sum_congr rfl fun w _ ↦ by rw [smul_smul, inv_mul_eq_div]
      rw [hrew]
      exact (convex_convexHull ℝ S).sum_mem (fun w _ ↦ div_nonneg (hc_nn w) hM_pos.le)
        (by rw [← Finset.sum_div, div_self hM_pos.ne'])
        fun w hw ↦ subset_convexHull ℝ S (hc_supp hw)
    obtain ⟨ι, _, z, w, hzS, hz_ind, hw_pos, _, hconv_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hscaled_mem
    have hcard : Fintype.card ι ≤ Fintype.card (Fin (m + 1)) := by
      rw [Fintype.card_fin]
      have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
        simp [finrank_euclideanSpace]
      exact hz_ind.card_le_finrank_succ.trans
        (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hfr) 1)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    let μ : Fin (m + 1) → ℝ := Function.extend g w 0
    let pt : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := Function.extend g z (fun _ ↦ s₀)
    have hμ_nn (j : Fin (m + 1)) : 0 ≤ μ j := by
      dsimp only [μ]
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact (hw_pos i).le
      · rw [Function.extend_apply' _ _ _ hj]; simp
    have hpt_S (j : Fin (m + 1)) : pt j ∈ S := by
      dsimp only [pt]
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hzS (Set.mem_range_self i)
      · rw [Function.extend_apply' _ _ _ hj]; exact hs₀
    have hsum_eq : M⁻¹ • c.sum (fun w t ↦ t • w) = ∑ j : Fin (m + 1), μ j • pt j := by
      rw [← hconv_eq]
      exact Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
        (fun j ↦ μ j • pt j)
        (fun j hj ↦ by dsimp only [μ]; simp [Function.extend_apply' w (0 : Fin (m + 1) → ℝ) j hj])
        fun i ↦ by dsimp only [μ, pt]; simp [g.injective.extend_apply]
    refine ⟨fun j ↦ M * μ j, pt, fun j ↦ mul_nonneg hM_pos.le (hμ_nn j), hpt_S, ?_⟩
    have hm := congrArg (M • ·) hsum_eq
    rw [smul_inv_smul₀ hM_pos.ne', Finset.smul_sum] at hm
    exact hm.trans (Finset.sum_congr rfl fun j _ ↦ (mul_smul M (μ j) (pt j)).symm)

private lemma exists_finset_cgCutSet_hull_on_infinite_subset {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (F : Finset (Fin n → ℤ))
    (hF : (⋂ f ∈ F, cgHalfspace K f) ⊆ K)
    (hPne : (⋂ f ∈ F, cgHalfspace K f).Nonempty)
    (u : ℕ → EuclideanSpace ℝ (Fin (n + 1))) (hu : ∀ i, u i ∈ cgCutSet K)
    {I₀ : Set ℕ} (hI₀ : I₀.Infinite) :
    ∃ (Λ : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (I₁ : Set ℕ),
      (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      I₁ ⊆ I₀ ∧ I₁.Infinite ∧
      ∀ i ∈ I₁, u i ∈ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  let P : Set (EuclideanSpace ℝ (Fin n)) := ⋂ f ∈ F, cgHalfspace K f
  have hKne : K.Nonempty := hPne.mono hF
  let Ω_F : Finset (EuclideanSpace ℝ (Fin (n + 1))) := cgFinCutFinset K F
  let C_F : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    PointedCone.hull ℝ (Ω_F : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let V_set : Set ℕ := {i ∈ I₀ | u i ∈ C_F}
  let W_set : Set ℕ := {i ∈ I₀ | u i ∉ C_F}
  have hI₀_eq : I₀ = V_set ∪ W_set := by
    ext i
    simp only [V_set, W_set, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rcases Set.infinite_union.mp (hI₀_eq ▸ hI₀) with hV_inf | hW_inf
  · exact ⟨Ω_F, V_set, cgFinCutFinset_subset_cgCutSet hKne F,
      fun _ hi ↦ hi.1, hV_inf, fun _ hi ↦ hi.2⟩
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_StrictMono_mem_of_infinite hW_inf
    have hcut (k : ℕ) : ∃ (c : Fin n → ℤ) (b : ℝ),
        supportFun K (intVec c) = (b : EReal) ∧ u (ψ k) = liftCut (intVec c) (⌊b⌋ : ℝ) := by
      rcases hu (ψ k) with htriv | hcr
      · exfalso
        refine (hψ_mem k).2 ?_
        rw [htriv]
        exact PointedCone.subset_hull (Finset.mem_coe.mpr (trivialCut_mem_cgFinCutFinset K F))
      · exact hcr
    choose c b hcK hu_eq using hcut
    have hcP (k : ℕ) : ((⌊b k⌋ : ℝ) : EReal) < supportFun P (intVec (c k)) := by
      by_contra hnot_lt
      push Not at hnot_lt
      have hval : IsValidInequality P (intVec (c k)) (⌊b k⌋ : ℝ) :=
        isValidInequality_iff_supportFun_le.mpr hnot_lt
      have hhull : liftCut (intVec (c k)) (⌊b k⌋ : ℝ) ∈ C_F :=
        (isValidInequality_iff_liftCut_mem_hull_cgFinCutFinset hKne F rfl hPne _ _).mp hval
      exact (hψ_mem k).2 (hu_eq k ▸ hhull)
    obtain ⟨Λ, J, hΛ_sub, hJ_inf, hJ_hull⟩ :=
      exists_finset_cgCutSet_hull_of_supportFun_gt hF F rfl c b hcK hcP
    refine ⟨Λ, ψ '' J, hΛ_sub, ?_, hJ_inf.image hψ_mono.injective.injOn, ?_⟩
    · rintro _ ⟨k, _, rfl⟩; exact (hψ_mem k).1
    · rintro _ ⟨k, hkJ, rfl⟩; rw [hu_eq k]; exact hJ_hull k hkJ

/-- **Finite-cone membership for elements of `closedConeHull (cgCutSet K)`**: if a finite subset
`F ⊆ ℤ^n` satisfies `(⋂ f ∈ F, cgHalfspace K f) ⊆ K` and `(⋂ f ∈ F, cgHalfspace K f).Nonempty`,
then every `v ∈ closedConeHull (cgCutSet K)` lies in `PointedCone.hull ℝ Λ` for some finite subset
`Λ ⊆ cgCutSet K`. -/
theorem exists_finset_cgCutSet_hull_of_mem_closedConeHull {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (F : Finset (Fin n → ℤ))
    (hF : (⋂ f ∈ F, cgHalfspace K f) ⊆ K)
    (hPne : (⋂ f ∈ F, cgHalfspace K f).Nonempty)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ closedConeHull (cgCutSet K)) :
    ∃ Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      v ∈ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  obtain ⟨y, hy_hull, hy_tend⟩ := mem_closure_iff_seq_limit.mp hv
  let d : ℕ := (n + 1) + 1
  choose lam pt hlam_nn hpt_mem hy_eq using fun i ↦
    conic_caratheodory_fin_succ (trivialCut_mem_cgCutSet K) (hy_hull i)
  have hind : ∀ k : ℕ, k ≤ d →
      ∃ (Λ : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (I : Set ℕ),
        (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
        I.Infinite ∧
        ∀ i ∈ I, ∀ j : Fin d, j.1 < k →
          pt i j ∈ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅, Set.univ, ?_, Set.infinite_univ,
        fun _ _ j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)⟩
      rw [Finset.coe_empty]
      exact Set.empty_subset _
    | succ k ih =>
      obtain ⟨Λ₀, I₀, hΛ₀_sub, hI₀_inf, hΛ₀_hull⟩ := ih (Nat.le_of_succ_le hk)
      let j_cur : Fin d := ⟨k, hk⟩
      obtain ⟨Λ₁, I₁, hΛ₁_sub, hI₁_sub, hI₁_inf, hΛ₁_hull⟩ :=
        exists_finset_cgCutSet_hull_on_infinite_subset F hF hPne
          (fun i ↦ pt i j_cur) (fun i ↦ hpt_mem i j_cur) hI₀_inf
      refine ⟨Λ₀ ∪ Λ₁, I₁, ?_, hI₁_inf, fun i hi j hj ↦ ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hΛ₀_sub hΛ₁_sub
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
            (hΛ₀_hull i (hI₁_sub hi) j hj_lt)
        · have hj_cur : j = j_cur := Fin.ext hj_eq
          rw [hj_cur]
          exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
            (hΛ₁_hull i hi)
  obtain ⟨Λ, I, hΛ_sub, hI_inf, hI_hull⟩ := hind d le_rfl
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_StrictMono_mem_of_infinite hI_inf
  let C_Λ : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hy_sub_mem (m : ℕ) : y (ψ m) ∈ C_Λ := by
    rw [hy_eq (ψ m)]
    exact C_Λ.sum_mem fun j _ ↦
      PointedCone.smul_mem C_Λ (hlam_nn (ψ m) j) (hI_hull (ψ m) (hψ_mem m) j j.2)
  have hclosed : IsClosed (C_Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    IsPolyhedralCone.isClosed (Submodule.fg_span Λ.finite_toSet)
  exact ⟨Λ, hΛ_sub, hclosed.mem_of_tendsto (hy_tend.comp hψ_mono.tendsto_atTop)
    (Eventually.of_forall hy_sub_mem)⟩

/-! ### 4. Extreme-ray containment and the main Chvátal–Gomory finite-generation theorem -/

private lemma extremeRay_mem_finset_hull_imp_sameRayPos {m : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    {S : Finset (EuclideanSpace ℝ (Fin m))}
    (hSC : (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ (C : Set (EuclideanSpace ℝ (Fin m))))
    {r : EuclideanSpace ℝ (Fin m)}
    (hr_hull : r ∈ PointedCone.hull ℝ (S : Set (EuclideanSpace ℝ (Fin m))))
    (hr_ext : IsExtremeRay C r) :
    ∃ s ∈ S, s ≠ 0 ∧ SameRayPos r s := by
  classical
  obtain ⟨c, hc_supp, hc_nn, hsum⟩ := PointedCone.mem_hull_set.mp hr_hull
  have hsupp_S : c.support ⊆ S := Finset.coe_subset.mp hc_supp
  have hr_sum : ∑ s : S, c s.1 • s.1 = r := by
    rw [← hsum, Finsupp.sum]
    have hsub : ∑ x ∈ c.support, c x • x = ∑ x ∈ S, c x • x :=
      Finset.sum_subset hsupp_S fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]
    rw [hsub, ← Finset.sum_attach (s := S) (f := fun x ↦ c x • x)]
    rfl
  obtain ⟨s₀, hs₀_nz⟩ : ∃ s₀ : S, c s₀.1 • s₀.1 ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ s : S, c s.1 • s.1 = 0 := Finset.sum_eq_zero fun s _ ↦ hall0 s
    exact hr_ext.1 (hr_sum ▸ h0)
  have hc_pos : 0 < c s₀.1 :=
    (hc_nn s₀.1).lt_of_ne' fun h0 ↦ hs₀_nz (by rw [h0, zero_smul])
  have hs₀_ne : s₀.1 ≠ 0 := fun h0 ↦ hs₀_nz (by rw [h0, smul_zero])
  have hs₀_ray : s₀.1 ∈ (ℝ ∙₊ r) :=
    hr_ext.2.mem_of_sum_smul_mem (fun s : S ↦ hSC (Finset.mem_coe.mpr s.2))
      (fun s : S ↦ hc_nn s.1) (hr_sum ▸ PointedCone.subset_hull rfl) s₀ hc_pos
  obtain ⟨t, ht_nn, htr⟩ := PointedCone.mem_hull_singleton.mp hs₀_ray
  have ht_pos : 0 < t := ht_nn.lt_of_ne' fun h0 ↦ hs₀_ne (by rw [← htr, h0, zero_smul])
  exact ⟨s₀.1, s₀.2, hs₀_ne, t⁻¹, inv_pos.mpr ht_pos, by rw [← htr, inv_smul_smul₀ ht_pos.ne']⟩

private lemma image_starProjection_hull_finset {m : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (Λ : Finset (EuclideanSpace ℝ (Fin m))) :
    U.starProjection '' (PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) :
      Set (EuclideanSpace ℝ (Fin m))) =
      (PointedCone.hull ℝ
        ((Λ.image U.starProjection : Finset (EuclideanSpace ℝ (Fin m))) :
          Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) := by
  classical
  have hm := Submodule.map_span (U.starProjection.toLinearMap.restrictScalars (Nonneg ℝ))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
  have hc := congrArg (fun C : Submodule (Nonneg ℝ) (EuclideanSpace ℝ (Fin m)) ↦
    (C : Set (EuclideanSpace ℝ (Fin m)))) hm
  simpa [PointedCone.hull, Finset.coe_image] using hc

private lemma exists_finset_cgCutSet_lineality_subset {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (F : Finset (Fin n → ℤ))
    (hF : (⋂ f ∈ F, cgHalfspace K f) ⊆ K)
    (hPne : (⋂ f ∈ F, cgHalfspace K f).Nonempty) :
    let L := coneLinealitySubspace (closedConeHull (cgCutSet K))
    ∃ Ω_L : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (Ω_L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        (PointedCone.hull ℝ (Ω_L : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  intro L
  obtain ⟨B, hB⟩ := IsNoetherian.noetherian L
  have hb_mem_L (b : B) : b.1 ∈ L :=
    hB ▸ Submodule.subset_span (Finset.mem_coe.mpr b.2)
  have hpos (b : B) : ∃ Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      b.1 ∈ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    exists_finset_cgCutSet_hull_of_mem_closedConeHull F hF hPne
      (mem_coneLinealitySubspace_iff.mp (hb_mem_L b)).1
  have hneg (b : B) : ∃ Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K ∧
      -b.1 ∈ PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    exists_finset_cgCutSet_hull_of_mem_closedConeHull F hF hPne
      (mem_coneLinealitySubspace_iff.mp (hb_mem_L b)).2
  choose Λ_pos hΛ_pos_sub hΛ_pos_mem using hpos
  choose Λ_neg hΛ_neg_sub hΛ_neg_mem using hneg
  let pairFn : B → Finset (EuclideanSpace ℝ (Fin (n + 1))) := fun b ↦ Λ_pos b ∪ Λ_neg b
  let Ω_L : Finset (EuclideanSpace ℝ (Fin (n + 1))) := Finset.univ.biUnion pairFn
  have hΩ_L_sub : (Ω_L : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ cgCutSet K := by
    intro w hw
    obtain ⟨b, -, hwb⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hw)
    rcases Finset.mem_union.mp hwb with hw_pos | hw_neg
    · exact hΛ_pos_sub b (Finset.mem_coe.mpr hw_pos)
    · exact hΛ_neg_sub b (Finset.mem_coe.mpr hw_neg)
  let C_L : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    PointedCone.hull ℝ (Ω_L : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hL_le : L ≤ coneLinealitySubspace C_L := by
    rw [← hB, Submodule.span_le]
    intro u huB
    let b : B := ⟨u, Finset.mem_coe.mp huB⟩
    have hsub_pos : Λ_pos b ⊆ Ω_L :=
      Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem pairFn (Finset.mem_univ b))
    have hsub_neg : Λ_neg b ⊆ Ω_L :=
      Finset.subset_union_right.trans (Finset.subset_biUnion_of_mem pairFn (Finset.mem_univ b))
    exact mem_coneLinealitySubspace_iff.mpr
      ⟨Submodule.span_mono (Finset.coe_subset.mpr hsub_pos) (hΛ_pos_mem b),
        Submodule.span_mono (Finset.coe_subset.mpr hsub_neg) (hΛ_neg_mem b)⟩
  exact ⟨Ω_L, hΩ_L_sub, fun z hz ↦ (mem_coneLinealitySubspace_iff.mp (hL_le hz)).1⟩

private lemma extremeRay_proj_perp_sameRayPos_cgCutSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (F : Finset (Fin n → ℤ))
    (hF : (⋂ f ∈ F, cgHalfspace K f) ⊆ K)
    (hPne : (⋂ f ∈ F, cgHalfspace K f).Nonempty)
    {r : EuclideanSpace ℝ (Fin (n + 1))}
    (hr : IsExtremeRay
      (closedConeHull ((coneLinealitySubspace (closedConeHull (cgCutSet K)))ᗮ.starProjection ''
        cgCutSet K)) r) :
    let L := coneLinealitySubspace (closedConeHull (cgCutSet K))
    ∃ w ∈ cgCutSet K, Lᗮ.starProjection w ≠ 0 ∧ SameRayPos r (Lᗮ.starProjection w) := by
  classical
  intro L
  let C_perp := closedConeHull (Lᗮ.starProjection '' cgCutSet K)
  have horth_eq := closedConeHull_image_starProjection_orthogonal (cgCutSet K)
  dsimp only at horth_eq
  have hr_mem : r ∈ C_perp := hr.2.le (PointedCone.subset_hull rfl)
  have hr_both : r ∈ closedConeHull (cgCutSet K) ∧ r ∈ Lᗮ := by
    change r ∈ closedConeHull (cgCutSet K) ⊓ Lᗮ.restrictScalars (Nonneg ℝ)
    rwa [← horth_eq]
  obtain ⟨Λ, hΛ_sub, hr_hull⟩ :=
    exists_finset_cgCutSet_hull_of_mem_closedConeHull F hF hPne hr_both.1
  have hr_proj : Lᗮ.starProjection r = r :=
    Submodule.eq_starProjection_of_mem_orthogonal hr_both.2 (by simp)
  let S : Finset (EuclideanSpace ℝ (Fin (n + 1))) := Λ.image Lᗮ.starProjection
  have hr_S : r ∈ PointedCone.hull ℝ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hm : Lᗮ.starProjection r ∈
        Lᗮ.starProjection '' (PointedCone.hull ℝ
          (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      ⟨r, hr_hull, rfl⟩
    rw [hr_proj, image_starProjection_hull_finset Lᗮ Λ] at hm
    exact hm
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (C_perp : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro u hu
    obtain ⟨w, hwΛ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact subset_closedConeHull _ ⟨w, hΛ_sub (Finset.mem_coe.mpr hwΛ), rfl⟩
  obtain ⟨s, hsS, hs_ne, hray⟩ := extremeRay_mem_finset_hull_imp_sameRayPos hS_sub hr_S hr
  obtain ⟨w, hwΛ, rfl⟩ := Finset.mem_image.mp hsS
  exact ⟨w, hΛ_sub (Finset.mem_coe.mpr hwΛ), hs_ne, hray⟩

/-- **Characterization of finitely generated Chvátal–Gomory closures**: for any subset `K` of
`EuclideanSpace ℝ (Fin n)`, `cgClosure K` is finitely generated if and only if there exists a finite
subset `F ⊆ ℤ^n` such that `(⋂ f ∈ F, cgHalfspace K f) ⊆ K`. -/
theorem isCGFinitelyGenerated_iff_exists_finset_subset {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsCGFinitelyGenerated K ↔
      ∃ F : Finset (Fin n → ℤ), (⋂ f ∈ F, cgHalfspace K f) ⊆ K := by
  classical
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F, hF ▸ cgClosure_subset K⟩, ?_⟩
  rintro ⟨F, hF⟩
  let P : Set (EuclideanSpace ℝ (Fin n)) := ⋂ f ∈ F, cgHalfspace K f
  have hraw_P : rawCGClosure K ⊆ P := fun x hx ↦
    Set.mem_iInter₂.mpr fun f _ ↦ Set.mem_iInter.mp hx f
  have hraw_K : rawCGClosure K ⊆ K := hraw_P.trans hF
  by_cases hPne : P.Nonempty
  · have hKne : K.Nonempty := hPne.mono hF
    rw [← isCutFinitelyGenerated_cgCutSet_iff hKne hraw_K]
    let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := cgCutSet K
    let L := coneLinealitySubspace (closedConeHull Ω)
    let C_perp := closedConeHull (Lᗮ.starProjection '' Ω)
    obtain ⟨hC_perp_pt, hdir_sum, _⟩ := closedConeHull_eq_proj_perp_direct_sum Ω
    let Ω_up : Finset (EuclideanSpace ℝ (Fin (n + 1))) := cgFinCutFinset K F
    have hΩ_up_sub : (Ω_up : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω :=
      cgFinCutFinset_subset_cgCutSet hKne F
    let C_up_proj : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      PointedCone.hull ℝ
        ((Ω_up.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))
    have hex_star : ∃ Ω_star : Finset (EuclideanSpace ℝ (Fin (n + 1))),
        (Ω_star : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω ∧
        ∀ r : EuclideanSpace ℝ (Fin (n + 1)), IsExtremeRay C_perp r →
          r ∉ C_up_proj →
          r ∈ PointedCone.hull ℝ
            ((Ω_star.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
              Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      by_contra hno_fin
      push Not at hno_fin
      let Unacc : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        {w ∈ Ω | IsExtremeRay C_perp (Lᗮ.starProjection w) ∧ Lᗮ.starProjection w ∉ C_up_proj}
      have hstep : ∀ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
          (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω →
          ∃ w ∈ Unacc, Lᗮ.starProjection w ∉ PointedCone.hull ℝ
            ((S.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
              Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        intro S hS
        obtain ⟨r, hr_ext, hr_not_up, hr_not_S⟩ := hno_fin S hS
        obtain ⟨w, hwΩ, _, t, ht_pos, htr⟩ :=
          extremeRay_proj_perp_sameRayPos_cgCutSet F hF hPne hr_ext
        have hw_ext : IsExtremeRay C_perp (Lᗮ.starProjection w) := by
          have heq : Lᗮ.starProjection w = t⁻¹ • r := by
            rw [htr, inv_smul_smul₀ ht_pos.ne']
          rw [heq]; exact hr_ext.smul_pos (inv_pos.mpr ht_pos)
        have hw_not_up : Lᗮ.starProjection w ∉ C_up_proj := fun hm ↦
          hr_not_up (htr ▸ PointedCone.smul_mem C_up_proj ht_pos.le hm)
        let C_S : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
          PointedCone.hull ℝ
            ((S.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
              Set (EuclideanSpace ℝ (Fin (n + 1))))
        have hw_not_S : Lᗮ.starProjection w ∉ C_S := fun hm ↦
          hr_not_S (htr ▸ PointedCone.smul_mem C_S ht_pos.le hm)
        exact ⟨w, ⟨hwΩ, hw_ext, hw_not_up⟩, hw_not_S⟩
      have hempty_sub : ((∅ : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω := by
        rw [Finset.coe_empty]; exact Set.empty_subset _
      let build : ∀ _ : ℕ,
          {S : Finset (EuclideanSpace ℝ (Fin (n + 1))) //
            (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω} ×
          {w : EuclideanSpace ℝ (Fin (n + 1)) // w ∈ Unacc} :=
        Nat.rec
          (let h0 := hstep ∅ hempty_sub
           (⟨∅, hempty_sub⟩, ⟨h0.choose, h0.choose_spec.1⟩))
          (fun _ prev ↦
            let S' : Finset (EuclideanSpace ℝ (Fin (n + 1))) := insert prev.2.1 prev.1.1
            have hS' : (S' : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω := by
              rw [Finset.coe_insert]; exact Set.insert_subset prev.2.2.1 prev.1.2
            let hk := hstep S' hS'
            (⟨S', hS'⟩, ⟨hk.choose, hk.choose_spec.1⟩))
      let w_seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ (build k).2.1
      have hw_unacc (k : ℕ) : w_seq k ∈ Unacc := (build k).2.2
      have hS_mem : ∀ {i j : ℕ}, i < j → w_seq i ∈ (build j).1.1 := by
        intro i j hij
        induction j with
        | zero => omega
        | succ m ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
          · exact Finset.mem_insert_of_mem (ih hlt)
          · exact Finset.mem_insert_self _ _
      have hw_not_prev (k : ℕ) : Lᗮ.starProjection (w_seq k) ∉ PointedCone.hull ℝ
          (((build k).1.1.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        cases k with
        | zero => exact (hstep ∅ hempty_sub).choose_spec.2
        | succ m =>
          let S' : Finset (EuclideanSpace ℝ (Fin (n + 1))) := insert (build m).2.1 (build m).1.1
          have hS' : (S' : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω := by
            rw [Finset.coe_insert]; exact Set.insert_subset (build m).2.2.1 (build m).1.2
          exact (hstep S' hS').choose_spec.2
      have hnot_same {i j : ℕ} (hij : i ≠ j) :
          ¬ SameRayPos (Lᗮ.starProjection (w_seq i)) (Lᗮ.starProjection (w_seq j)) := by
        have hlt_case : ∀ {a b : ℕ}, a < b →
            ¬ SameRayPos (Lᗮ.starProjection (w_seq b)) (Lᗮ.starProjection (w_seq a)) := by
          rintro a b hab ⟨t, ht_pos, htr⟩
          let C_b : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
            PointedCone.hull ℝ
              (((build b).1.1.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :
                Set (EuclideanSpace ℝ (Fin (n + 1))))
          have ha_mem : Lᗮ.starProjection (w_seq a) ∈
              ((build b).1.1.image Lᗮ.starProjection : Finset (EuclideanSpace ℝ (Fin (n + 1)))) :=
            Finset.mem_image_of_mem _ (hS_mem hab)
          exact hw_not_prev b (htr ▸ PointedCone.smul_mem C_b ht_pos.le
            (PointedCone.subset_hull (Finset.mem_coe.mpr ha_mem)))
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact fun hr ↦ hlt_case hlt hr.symm
        · exact hlt_case hgt
      have hcut (k : ℕ) : ∃ (c : Fin n → ℤ) (b : ℝ),
          supportFun K (intVec c) = (b : EReal) ∧ w_seq k = liftCut (intVec c) (⌊b⌋ : ℝ) := by
        rcases (hw_unacc k).1 with htriv | hcr
        · exfalso
          refine (hw_unacc k).2.2 ?_
          rw [htriv]
          exact PointedCone.subset_hull (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (trivialCut_mem_cgFinCutFinset K F)))
        · exact hcr
      choose c b hcK hw_eq using hcut
      have hcP (k : ℕ) : ((⌊b k⌋ : ℝ) : EReal) < supportFun P (intVec (c k)) := by
        by_contra hnot_lt
        push Not at hnot_lt
        have hval : IsValidInequality P (intVec (c k)) (⌊b k⌋ : ℝ) :=
          isValidInequality_iff_supportFun_le.mpr hnot_lt
        have hhull : w_seq k ∈
            PointedCone.hull ℝ (Ω_up : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [hw_eq k]
          exact (isValidInequality_iff_liftCut_mem_hull_cgFinCutFinset hKne F rfl hPne _ _).mp hval
        have hproj_hull : Lᗮ.starProjection (w_seq k) ∈ C_up_proj := by
          change Lᗮ.starProjection (w_seq k) ∈ (C_up_proj : Set (EuclideanSpace ℝ (Fin (n + 1))))
          rw [← image_starProjection_hull_finset Lᗮ Ω_up]
          exact ⟨w_seq k, hhull, rfl⟩
        exact (hw_unacc k).2.2 hproj_hull
      obtain ⟨Λ, I', hΛ_sub, hI'_inf, hI'_hull⟩ :=
        exists_finset_cgCutSet_hull_of_supportFun_gt hF F rfl c b hcK hcP
      obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_StrictMono_mem_of_infinite hI'_inf
      let S_Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))) := Λ.image Lᗮ.starProjection
      have hS_Λ_sub : (S_Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
          (C_perp : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        intro u hu
        obtain ⟨w, hwΛ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        exact subset_closedConeHull _ ⟨w, hΛ_sub (Finset.mem_coe.mpr hwΛ), rfl⟩
      have hray_pick (m : ℕ) : ∃ s : S_Λ,
          SameRayPos (Lᗮ.starProjection (w_seq (ψ m))) s.1 := by
        have hw_hull : w_seq (ψ m) ∈
            PointedCone.hull ℝ (Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [hw_eq (ψ m)]; exact hI'_hull (ψ m) (hψ_mem m)
        have hproj_hull : Lᗮ.starProjection (w_seq (ψ m)) ∈
            PointedCone.hull ℝ (S_Λ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [← SetLike.mem_coe, ← image_starProjection_hull_finset Lᗮ Λ]
          exact ⟨w_seq (ψ m), hw_hull, rfl⟩
        obtain ⟨s, hsS, _, hray⟩ := extremeRay_mem_finset_hull_imp_sameRayPos hS_Λ_sub
          hproj_hull (hw_unacc (ψ m)).2.1
        exact ⟨⟨s, hsS⟩, hray⟩
      choose pick hpick using hray_pick
      obtain ⟨s_sub, hs_inf⟩ := Finite.exists_infinite_fiber pick
      have hfib_inf : (pick ⁻¹' {s_sub}).Infinite := Set.infinite_coe_iff.mp hs_inf
      obtain ⟨m₁, hm₁⟩ := hfib_inf.nonempty
      obtain ⟨m₂, hm₂, hm_lt⟩ := hfib_inf.exists_gt m₁
      have hm_ne : m₁ ≠ m₂ := hm_lt.ne
      have hm_eq : pick m₁ = pick m₂ := hm₁.trans hm₂.symm
      have hψ_ne : ψ m₁ ≠ ψ m₂ := hψ_mono.injective.ne hm_ne
      have hsame : SameRayPos (Lᗮ.starProjection (w_seq (ψ m₁)))
          (Lᗮ.starProjection (w_seq (ψ m₂))) := by
        have h1 := hpick m₁
        have h2 := hpick m₂
        rw [hm_eq] at h1
        exact h1.trans h2.symm
      exact hnot_same hψ_ne hsame
    obtain ⟨Ω_star, hΩ_star_sub, hΩ_star_ext⟩ := hex_star
    obtain ⟨Ω_L, hΩ_L_sub, hΩ_L_hull⟩ := exists_finset_cgCutSet_lineality_subset F hF hPne
    let S_both : Finset (EuclideanSpace ℝ (Fin (n + 1))) :=
      (Ω_up ∪ Ω_star).image Lᗮ.starProjection
    let D_perp : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      PointedCone.hull ℝ (S_both : Set (EuclideanSpace ℝ (Fin (n + 1))))
    have hD_perp_closed : IsClosed (D_perp : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      IsPolyhedralCone.isClosed (Submodule.fg_span S_both.finite_toSet)
    have hC_perp_le : C_perp ≤ D_perp := by
      refine closedConeHull_le_of_extremeRays_subset (isClosed_closedConeHull _)
        hC_perp_pt hD_perp_closed fun r hr ↦ ?_
      by_cases hup : r ∈ C_up_proj
      · refine Submodule.span_mono ?_ hup
        exact Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_left)
      · refine Submodule.span_mono ?_ (hΩ_star_ext r hr hup)
        exact Finset.coe_subset.mpr (Finset.image_subset_image Finset.subset_union_right)
    let Ω_bar : Finset (EuclideanSpace ℝ (Fin (n + 1))) := Ω_up ∪ Ω_star ∪ Ω_L
    let C_bar : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      PointedCone.hull ℝ (Ω_bar : Set (EuclideanSpace ℝ (Fin (n + 1))))
    have hΩ_bar_sub : (Ω_bar : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω := by
      dsimp only [Ω_bar]
      rw [Finset.coe_union, Finset.coe_union]
      exact Set.union_subset (Set.union_subset hΩ_up_sub hΩ_star_sub) hΩ_L_sub
    have hD_perp_le_bar : D_perp ≤ C_bar := by
      refine Submodule.span_le.mpr ?_
      intro u hu
      obtain ⟨w, hw_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      have hw_bar : w ∈ C_bar :=
        PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.subset_union_left hw_mem))
      have hneg_L_mem : -L.starProjection w ∈ L :=
        L.neg_mem (Submodule.starProjection_apply_mem L w)
      have hneg_bar : -L.starProjection w ∈ C_bar :=
        Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hΩ_L_hull hneg_L_mem)
      change Lᗮ.starProjection w ∈ C_bar
      rw [Submodule.starProjection_orthogonal_val, sub_eq_add_neg]
      exact C_bar.add_mem hw_bar hneg_bar
    have hhull_eq :
        (C_bar : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
          (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      apply Set.Subset.antisymm
      · exact (Submodule.span_mono hΩ_bar_sub).trans (hull_le_closedConeHull Ω)
      · intro z hz
        have hz' : z ∈ (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hz
        rw [hdir_sum] at hz'
        obtain ⟨p, hp, ℓ, hℓ, rfl⟩ := Set.mem_add.mp hz'
        have hp_bar : p ∈ C_bar := hD_perp_le_bar (hC_perp_le hp)
        have hℓ_bar : ℓ ∈ C_bar :=
          Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) (hΩ_L_hull hℓ)
        exact C_bar.add_mem hp_bar hℓ_bar
    exact isCutFinitelyGenerated_of_finset_hull_eq hΩ_bar_sub hhull_eq
  · rw [Set.not_nonempty_iff_eq_empty] at hPne
    refine ⟨F, ?_⟩
    change cgClosure K = P
    rw [hPne]
    exact Set.Subset.antisymm
      (Set.inter_subset_right.trans (hraw_P.trans (by rw [hPne])))
      (Set.empty_subset _)

end Papers.arxiv_2106_00295
