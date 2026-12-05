module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.Perturbation
public import Papers.arxiv_2104_07136.Reductions

/-!
# Low-Dimensional Cases and Theorem B for $\ell_\infty^d$ Balls

Formalization of the boundary dimensions $\mathrm{VC}(\mathcal{C}_0) = 0$ and
$\mathrm{VC}(\mathcal{C}_1) = 2$, together with Theorem B ($\mathrm{VC}(\mathcal{C}_d) =
\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$ for every $d \ge 2$), for Alirio Gómez Gómez and Pedro L.
Kaufmann, *On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$*
(`arxiv.tex`, arXiv:2104.07136).

## Main declarations

- `Papers.arxiv_2104_07136.vcDim_linftyBallClass_zero`: $\mathrm{VC}(\mathcal{C}_0) = 0$.
- `Papers.arxiv_2104_07136.vcDim_linftyBallClass_one`: $\mathrm{VC}(\mathcal{C}_1) = 2$.
- `Papers.arxiv_2104_07136.vcDim_linftyBallClass_le_vcDim_degenerateBallZeroClass_add_two`:
  the upper bound $\mathrm{VC}(\mathcal{C}_d) \le \mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$ for all
  $d \ge 2$.
- `Papers.arxiv_2104_07136.vcDim_degenerateBallZeroClass_add_two_le_vcDim_linftyBallClass`:
  the lower bound $\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2 \le \mathrm{VC}(\mathcal{C}_d)$ for all
  $d \ge 2$.
- `Papers.arxiv_2104_07136.vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two`:
  Theorem B, $\mathrm{VC}(\mathcal{C}_d) = \mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$ for all $d \ge 2$.

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 1 (Introduction, remark after Theorem B): `vcDim_linftyBallClass_one` (with the
  $d = 0$ base case in `vcDim_linftyBallClass_zero`).
- Section 1 and Section 2 (Theorem B and Proof of Theorem B):
  `vcDim_linftyBallClass_le_vcDim_degenerateBallZeroClass_add_two`,
  `vcDim_degenerateBallZeroClass_add_two_le_vcDim_linftyBallClass`, and
  `vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two`.

## Formalization Notes

Minor typographical slips in the proof of Theorem B in `arxiv.tex`:
- In the upper-bound argument, the projected degenerate class on $\mathbb{R}^{d-1}$ is written as
  $\mathcal{D}_{d-1}^{\{\mathbf{x},\mathbf{y}\}}$ (with $\mathbf{x},\mathbf{y} \in \mathbb{R}^d$)
  rather than $\mathcal{D}_{d-1}^{\{\pi(\mathbf{x}),\pi(\mathbf{y})\}}$, and the cube side length is
  stated to be strictly greater than the $\ell_\infty^{d-1}$-diameter of $\pi(A)$ whereas it is
  greater than or equal to it.
- In the lower-bound argument, $A \subset \mathbb{R}^{d-1}$ is described as contained in a closed
  $\ell_\infty^d$ ball of radius $L/2$ where $\ell_\infty^{d-1}$ is intended.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Low-Dimensional Cases ($\mathrm{VC}(\mathcal{C}_0) = 0$ and
$\mathrm{VC}(\mathcal{C}_1) = 2$) -/

section LowDimensions

private lemma linftySpace_one_eq_of_apply_zero {x y : LinftySpace 1} (h : x 0 = y 0) : x = y :=
  PiLp.ext fun i ↦ (Fin.eq_zero i).symm ▸ h

private lemma mem_closedBall_linfty_one_iff {c x : LinftySpace 1} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ |x 0 - c 0| ≤ r := by
  rw [mem_closedBall_linfty_iff hr]
  exact ⟨fun h ↦ h 0, fun h i ↦ (Fin.eq_zero i).symm ▸ h⟩

private lemma pair_inter_eq_of_iff {α : Type*} {x₀ x₁ : α} {C T : Set α}
    (hT : T ⊆ ({x₀, x₁} : Set α)) (hx₀ : x₀ ∈ C ↔ x₀ ∈ T) (hx₁ : x₁ ∈ C ↔ x₁ ∈ T) :
    ({x₀, x₁} : Set α) ∩ C = T := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hzC⟩
    · exact hx₀.mp hzC
    · exact hx₁.mp hzC
  · intro hzT
    rcases hT hzT with rfl | rfl
    · exact ⟨Or.inl rfl, hx₀.mpr hzT⟩
    · exact ⟨Or.inr rfl, hx₁.mpr hzT⟩

/-- The VC dimension of closed balls in $\ell_\infty^0$ is $0$. -/
theorem vcDim_linftyBallClass_zero : vcDim (linftyBallClass 0) = 0 := by
  refine vcDim_eq_zero_iff.mpr fun a ha ↦ ?_
  obtain ⟨C, hC, hAC⟩ := shattersSet_iff.mp ha (Set.empty_subset {a})
  obtain ⟨b, hb⟩ := nonempty_of_mem_linftyBallClass hC
  have hba : b = a := PiLp.ext fun i ↦ Fin.elim0 i
  have ha_empty : a ∈ (∅ : Set (LinftySpace 0)) := hAC ▸ ⟨Set.mem_singleton a, hba ▸ hb⟩
  exact Set.notMem_empty a ha_empty

/-- The VC dimension of closed balls (closed intervals) in $\ell_\infty^1$ is $2$. -/
theorem vcDim_linftyBallClass_one : vcDim (linftyBallClass 1) = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · refine vcDim_le_nat_iff.mpr fun S hS ↦ ?_
    by_contra! hgt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let coords : Finset ℝ := S.image fun x : LinftySpace 1 ↦ x 0
    have hc_ne : coords.Nonempty := hSne.image _
    obtain ⟨a, haS, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem coords hc_ne)
    obtain ⟨c, hcS, hc_eq⟩ := Finset.mem_image.mp (Finset.max'_mem coords hc_ne)
    have hac : a ≠ c := by
      intro heq
      have hmin_max : coords.min' hc_ne = coords.max' hc_ne := by
        rw [← ha_eq, ← hc_eq, heq]
      have hcard1 : S.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
        apply linftySpace_one_eq_of_apply_zero
        have hu1 : coords.min' hc_ne ≤ u 0 := Finset.min'_le coords _ (Finset.mem_image_of_mem _ hu)
        have hu2 : u 0 ≤ coords.max' hc_ne := Finset.le_max' coords _ (Finset.mem_image_of_mem _ hu)
        have hv1 : coords.min' hc_ne ≤ v 0 := Finset.min'_le coords _ (Finset.mem_image_of_mem _ hv)
        have hv2 : v 0 ≤ coords.max' hc_ne := Finset.le_max' coords _ (Finset.mem_image_of_mem _ hv)
        linarith
      omega
    have hrem : ((S.erase a).erase c).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hac.symm, hcS⟩),
        Finset.card_erase_of_mem haS]
      omega
    obtain ⟨b, hb_rem⟩ := hrem
    have hbc : b ≠ c := (Finset.mem_erase.mp hb_rem).1
    have hb_erase : b ∈ S.erase a := (Finset.mem_erase.mp hb_rem).2
    have hba : b ≠ a := (Finset.mem_erase.mp hb_erase).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hb_erase).2
    have hab_lt : a 0 < b 0 := by
      have hle : a 0 ≤ b 0 := ha_eq ▸ Finset.min'_le coords _ (Finset.mem_image_of_mem _ hbS)
      exact lt_of_le_of_ne hle fun heq ↦ hba (linftySpace_one_eq_of_apply_zero heq.symm)
    have hbc_lt : b 0 < c 0 := by
      have hle : b 0 ≤ c 0 := hc_eq ▸ Finset.le_max' coords _ (Finset.mem_image_of_mem _ hbS)
      exact lt_of_le_of_ne hle fun heq ↦ hbc (linftySpace_one_eq_of_apply_zero heq)
    let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
    have hca_pos : 0 < c 0 - a 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hca_pos.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, div_le_one hca_pos]
      linarith
    have hcomb : (1 - t) • a + t • c = b := by
      apply linftySpace_one_eq_of_apply_zero
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [hca_pos.ne']
      ring
    have hsub : ({a, c} : Set (LinftySpace 1)) ⊆ (S : Set (LinftySpace 1)) := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact Finset.mem_coe.mpr haS
      · rw [Set.mem_singleton_iff.mp hz']
        exact Finset.mem_coe.mpr hcS
    obtain ⟨C, hC, hSC⟩ := shattersSet_iff.mp hS hsub
    have haC : a ∈ C := (hSC.symm ▸ Set.mem_insert a {c}).2
    have hcC : c ∈ C := (hSC.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton c)).2
    have hbC : b ∈ C := hcomb ▸ convex_of_mem_linftyBallClass hC haC hcC ht1 ht0 (by ring)
    have hb_in : b ∈ ({a, c} : Set (LinftySpace 1)) := hSC ▸ ⟨Finset.mem_coe.mpr hbS, hbC⟩
    rcases Set.mem_insert_iff.mp hb_in with h1 | h2
    · exact hba h1
    · exact hbc (Set.mem_singleton_iff.mp h2)
  · let x₀ : LinftySpace 1 := WithLp.toLp ⊤ ![0]
    let x₁ : LinftySpace 1 := WithLp.toLp ⊤ ![1]
    have hx₀₁ : x₀ ≠ x₁ := by
      intro h
      have h0 : x₀ 0 = x₁ 0 := congrArg (fun v : LinftySpace 1 ↦ v 0) h
      simp [x₀, x₁] at h0
    let S : Finset (LinftySpace 1) := {x₀, x₁}
    have hScard : S.card = 2 := Finset.card_pair hx₀₁
    have hSshat : ShattersSet (linftyBallClass 1) (S : Set (LinftySpace 1)) := by
      rw [shattersSet_iff]
      intro T hT
      have hT' : T ⊆ ({x₀, x₁} : Set (LinftySpace 1)) := by simpa [S] using hT
      have hcoe : (S : Set (LinftySpace 1)) = {x₀, x₁} := by simp [S]
      rw [hcoe]
      by_cases hx₀ : x₀ ∈ T <;> by_cases hx₁ : x₁ ∈ T
      · let c : LinftySpace 1 := WithLp.toLp ⊤ ![1 / 2]
        refine ⟨Metric.closedBall c (1 / 2), closedBall_mem_linftyBallClass c (by norm_num),
          pair_inter_eq_of_iff hT' ?_ ?_⟩
        · rw [mem_closedBall_linfty_one_iff (by norm_num)]
          simp [x₀, c, hx₀]
        · rw [mem_closedBall_linfty_one_iff (by norm_num)]
          simp [x₁, c, hx₁]
          norm_num
      · refine ⟨Metric.closedBall x₀ 0, closedBall_mem_linftyBallClass x₀ le_rfl,
          pair_inter_eq_of_iff hT' ?_ ?_⟩
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₀, hx₀]
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₀, x₁, hx₁]
      · refine ⟨Metric.closedBall x₁ 0, closedBall_mem_linftyBallClass x₁ le_rfl,
          pair_inter_eq_of_iff hT' ?_ ?_⟩
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₀, x₁, hx₀]
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₁, hx₁]
      · let c : LinftySpace 1 := WithLp.toLp ⊤ ![2]
        refine ⟨Metric.closedBall c 0, closedBall_mem_linftyBallClass c le_rfl,
          pair_inter_eq_of_iff hT' ?_ ?_⟩
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₀, c, hx₀]
        · rw [mem_closedBall_linfty_one_iff le_rfl]
          simp [x₁, c, hx₁]
          norm_num
    simpa [hScard] using card_le_vcDim_of_shattersSet hSshat

end LowDimensions

/-! ### 2. Upper Bound of Theorem B ($\mathrm{VC}(\mathcal{C}_d) \le
\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$) -/

section UpperBound

private lemma exists_max_diam_last_coord {n : ℕ} {A' : Finset (LinftySpace (n + 1))}
    (hcard : 3 ≤ A'.card)
    (hA' : ShattersSet (linftyBallClass (n + 1)) (A' : Set (LinftySpace (n + 1))))
    (hinj : ∀ j : Fin (n + 1), Set.InjOn (fun z : LinftySpace (n + 1) ↦ z j)
      (A' : Set (LinftySpace (n + 1)))) :
    ∃ A'' : Finset (LinftySpace (n + 1)),
      A''.card = A'.card ∧
      ShattersSet (linftyBallClass (n + 1)) (A'' : Set (LinftySpace (n + 1))) ∧
      (∀ j : Fin (n + 1), Set.InjOn (fun z : LinftySpace (n + 1) ↦ z j)
        (A'' : Set (LinftySpace (n + 1)))) ∧
      ∃ x y : LinftySpace (n + 1),
        x ∈ A'' ∧ y ∈ A'' ∧ x ≠ y ∧
        (∀ z ∈ A'', x (Fin.last n) ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ y (Fin.last n)) ∧
        (∀ i : Fin n, ∀ z₁ ∈ A'', ∀ z₂ ∈ A'',
          z₁ i.castSucc - z₂ i.castSucc ≤ y (Fin.last n) - x (Fin.last n)) := by
  classical
  have hAne : A'.Nonempty := Finset.card_pos.mp (by omega)
  let cmin (i : Fin (n + 1)) : ℝ := (A'.image fun z : LinftySpace (n + 1) ↦ z i).min' (hAne.image _)
  let cmax (i : Fin (n + 1)) : ℝ := (A'.image fun z : LinftySpace (n + 1) ↦ z i).max' (hAne.image _)
  let diam (i : Fin (n + 1)) : ℝ := cmax i - cmin i
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    diam Finset.univ_nonempty
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ (Fin.last n)
  let T := LinearIsometryEquiv.piLpCongrLeft ⊤ ℝ ℝ e
  let A'' : Finset (LinftySpace (n + 1)) := A'.image T
  have hcard'' : A''.card = A'.card := Finset.card_image_of_injective A' T.injective
  have hcoe'' : (A'' : Set (LinftySpace (n + 1))) = T '' (A' : Set (LinftySpace (n + 1))) :=
    Finset.coe_image
  have hshat'' : ShattersSet (linftyBallClass (n + 1)) (A'' : Set (LinftySpace (n + 1))) := by
    rw [hcoe'']
    exact (shattersSet_linftyBallClass_congrLeft e (A' : Set (LinftySpace (n + 1)))).mpr hA'
  have hinj'' : ∀ j : Fin (n + 1),
      Set.InjOn (fun z : LinftySpace (n + 1) ↦ z j) (A'' : Set (LinftySpace (n + 1))) := by
    intro j z₁ hz₁ z₂ hz₂ heq
    rw [hcoe''] at hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁
    obtain ⟨w₂, hw₂, rfl⟩ := hz₂
    have hweq : w₁ (e.symm j) = w₂ (e.symm j) := by
      simpa [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] using heq
    exact congrArg T (hinj (e.symm j) hw₁ hw₂ hweq)
  have hA''ne : A''.Nonempty := Finset.card_pos.mp (by omega)
  let coordsLast : Finset ℝ := A''.image fun z : LinftySpace (n + 1) ↦ z (Fin.last n)
  have hcl_ne : coordsLast.Nonempty := hA''ne.image _
  obtain ⟨x, hxA'', hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem coordsLast hcl_ne)
  obtain ⟨y, hyA'', hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem coordsLast hcl_ne)
  have hxy : x ≠ y := by
    intro heq
    have hrem : (A''.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxA'']
      omega
    obtain ⟨u, hu_erase⟩ := hrem
    have hux : u ≠ x := (Finset.mem_erase.mp hu_erase).1
    have huA'' : u ∈ A'' := (Finset.mem_erase.mp hu_erase).2
    have h1 : x (Fin.last n) ≤ u (Fin.last n) :=
      hx_eq ▸ Finset.min'_le coordsLast _ (Finset.mem_image_of_mem _ huA'')
    have h2 : u (Fin.last n) ≤ y (Fin.last n) :=
      hy_eq ▸ Finset.le_max' coordsLast _ (Finset.mem_image_of_mem _ huA'')
    have hxy_last : x (Fin.last n) = y (Fin.last n) :=
      congrArg (fun v : LinftySpace (n + 1) ↦ v (Fin.last n)) heq
    have h2' : u (Fin.last n) ≤ x (Fin.last n) := hxy_last ▸ h2
    exact hux (hinj'' (Fin.last n) huA'' hxA'' (le_antisymm h2' h1))
  refine ⟨A'', hcard'', hshat'', hinj'', x, y, hxA'', hyA'', hxy, fun z hzA'' ↦ ?_,
    fun i z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · exact ⟨hx_eq ▸ Finset.min'_le coordsLast _ (Finset.mem_image_of_mem _ hzA''),
      hy_eq ▸ Finset.le_max' coordsLast _ (Finset.mem_image_of_mem _ hzA'')⟩
  · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hz₂
    have h1 : (T w₁) i.castSucc = w₁ (e.symm i.castSucc) := by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    have h2 : (T w₂) i.castSucc = w₂ (e.symm i.castSucc) := by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    rw [h1, h2]
    have hle1 : w₁ (e.symm i.castSucc) ≤ cmax (e.symm i.castSucc) := by
      dsimp [cmax]
      exact Finset.le_max' (A'.image fun z : LinftySpace (n + 1) ↦ z (e.symm i.castSucc))
        (w₁ (e.symm i.castSucc)) (Finset.mem_image_of_mem _ hw₁)
    have hle2 : cmin (e.symm i.castSucc) ≤ w₂ (e.symm i.castSucc) := by
      dsimp [cmin]
      exact Finset.min'_le (A'.image fun z : LinftySpace (n + 1) ↦ z (e.symm i.castSucc))
        (w₂ (e.symm i.castSucc)) (Finset.mem_image_of_mem _ hw₂)
    have hdiam : diam (e.symm i.castSucc) ≤ diam i₀ :=
      hi₀_max (e.symm i.castSucc) (Finset.mem_univ _)
    obtain ⟨w_min, hw_min, hw_min_eq⟩ :=
      Finset.mem_image.mp
        (Finset.min'_mem (A'.image fun z : LinftySpace (n + 1) ↦ z i₀) (hAne.image _))
    obtain ⟨w_max, hw_max, hw_max_eq⟩ :=
      Finset.mem_image.mp
        (Finset.max'_mem (A'.image fun z : LinftySpace (n + 1) ↦ z i₀) (hAne.image _))
    have hlast_min : x (Fin.last n) ≤ (T w_min) (Fin.last n) :=
      hx_eq ▸ Finset.min'_le coordsLast _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem T hw_min))
    have hlast_max : (T w_max) (Fin.last n) ≤ y (Fin.last n) :=
      hy_eq ▸ Finset.le_max' coordsLast _
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem T hw_max))
    have hT_min : (T w_min) (Fin.last n) = w_min i₀ := by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e]
    have hT_max : (T w_max) (Fin.last n) = w_max i₀ := by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e]
    dsimp [diam] at hdiam
    linarith

private lemma card_le_vcDim_degenerateBallZeroClass_add_two_of_shattersSet
    {n : ℕ} (hn : 1 ≤ n) {A : Finset (LinftySpace (n + 1))}
    (hA : ShattersSet (linftyBallClass (n + 1)) (A : Set (LinftySpace (n + 1)))) :
    (A.card : ℕ∞) ≤ vcDim (degenerateBallZeroClass n) + 2 := by
  classical
  by_cases hcard2 : A.card ≤ 2
  · have h2 : (A.card : ℕ∞) ≤ 2 := by exact_mod_cast hcard2
    exact h2.trans le_add_self
  · have hcard3 : 3 ≤ A.card := by omega
    obtain ⟨A', hcard', hA', hinj'⟩ := exists_shattersSet_card_eq_injOn_linftyBallClass hA
    obtain ⟨A'', hcard'', hA'', hinj'', x, y, hxA'', hyA'', hxy, hlast, hdiff⟩ :=
      exists_max_diam_last_coord (hcard'.symm ▸ hcard3) hA' hinj'
    let π : LinftySpace (n + 1) → LinftySpace n := fun z ↦ WithLp.toLp ⊤ (Fin.init z)
    have hπ_apply : ∀ (z : LinftySpace (n + 1)) (i : Fin n), (π z) i = z i.castSucc :=
      fun z i ↦ by simp [π, Fin.init]
    have hπ_inj : Set.InjOn π (A'' : Set (LinftySpace (n + 1))) := by
      intro z₁ hz₁ z₂ hz₂ heq
      let i₀ : Fin n := ⟨0, hn⟩
      have heq0 : z₁ i₀.castSucc = z₂ i₀.castSucc := by
        rw [← hπ_apply z₁ i₀, ← hπ_apply z₂ i₀, heq]
      exact hinj'' i₀.castSucc hz₁ hz₂ heq0
    let B : Finset (LinftySpace (n + 1)) := (A''.erase x).erase y
    have hBA'' : B ⊆ A'' := (Finset.erase_subset y _).trans (Finset.erase_subset x _)
    have hy_erase : y ∈ A''.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyA''⟩
    have hBcard : B.card = A.card - 2 := by
      rw [Finset.card_erase_of_mem hy_erase, Finset.card_erase_of_mem hxA'', hcard'', hcard']
      omega
    let πB : Finset (LinftySpace n) := B.image π
    have hπB_card : πB.card = A.card - 2 := by
      rw [Finset.card_image_of_injOn (hπ_inj.mono (Finset.coe_subset.mpr hBA'')), hBcard]
    have hshat_deg :
        ShattersSet (degenerateBallClassContaining n {π x, π y}) (πB : Set (LinftySpace n)) := by
      rw [shattersSet_iff]
      intro U hU
      let A''' : Finset (LinftySpace (n + 1)) := B.filter (fun z ↦ π z ∈ U)
      let T : Set (LinftySpace (n + 1)) := (A''' : Set (LinftySpace (n + 1))) ∪ {x, y}
      have hTA'' : T ⊆ (A'' : Set (LinftySpace (n + 1))) := by
        intro z hz
        rcases hz with hzA''' | hzxy
        · exact hBA'' (Finset.filter_subset _ _ (Finset.mem_coe.mp hzA'''))
        · rcases Set.mem_insert_iff.mp hzxy with rfl | hzy
          · exact hxA''
          · rw [Set.mem_singleton_iff.mp hzy]
            exact hyA''
      obtain ⟨C, hC, hA''C⟩ := shattersSet_iff.mp hA'' hTA''
      obtain ⟨c, r, hr, rfl⟩ := mem_linftyBallClass_iff_cube.mp hC
      let I : Fin n → Set ℝ := fun i ↦
        if ∀ z ∈ A'', c i.castSucc - r ≤ z i.castSucc
        then Set.Iic (c i.castSucc + r)
        else Set.Ici (c i.castSucc - r)
      have hI : ∀ i : Fin n, IsClosedUnboundedInterval (I i) := fun i ↦ by
        dsimp [I]
        split_ifs
        · exact isClosedUnboundedInterval_Iic _
        · exact isClosedUnboundedInterval_Ici _
      let D : Set (LinftySpace n) := { w | ∀ i : Fin n, w i ∈ I i }
      have hxT : x ∈ T := Or.inr (Set.mem_insert x {y})
      have hyT : y ∈ T := Or.inr (Set.mem_insert_of_mem x (Set.mem_singleton y))
      have hxC : x ∈ { z : LinftySpace (n + 1) | ∀ j, z j ∈ Set.Icc (c j - r) (c j + r) } :=
        (hA''C.symm ▸ hxT).2
      have hyC : y ∈ { z : LinftySpace (n + 1) | ∀ j, z j ∈ Set.Icc (c j - r) (c j + r) } :=
        (hA''C.symm ▸ hyT).2
      have h_mem_iff : ∀ z ∈ A'',
          π z ∈ D ↔ z ∈ { w : LinftySpace (n + 1) | ∀ j, w j ∈ Set.Icc (c j - r) (c j + r) } := by
        intro z hzA''
        constructor
        · intro hzD
          refine Fin.lastCases ?_ (fun i ↦ ?_)
          · have hxz := (hlast z hzA'').1
            have hzy := (hlast z hzA'').2
            have hxc := hxC (Fin.last n)
            have hyc := hyC (Fin.last n)
            exact ⟨hxc.1.trans hxz, hzy.trans hyc.2⟩
          · have hzi : z i.castSucc ∈ I i := by simpa [D, hπ_apply] using hzD i
            dsimp [I] at hzi
            split_ifs at hzi with hlow
            · exact ⟨hlow z hzA'', Set.mem_Iic.mp hzi⟩
            · push Not at hlow
              obtain ⟨z₀, hz₀, hz₀_lt⟩ := hlow
              have hbound := hdiff i z hzA'' z₀ hz₀
              have hxc := hxC (Fin.last n)
              have hyc := hyC (Fin.last n)
              refine ⟨Set.mem_Ici.mp hzi, ?_⟩
              linarith [hxc.1, hyc.2]
        · intro hzC i
          have hzi := hzC i.castSucc
          rw [hπ_apply]
          dsimp [I]
          split_ifs
          · exact Set.mem_Iic.mpr hzi.2
          · exact Set.mem_Ici.mpr hzi.1
      have hD_deg : D ∈ degenerateBallClassContaining n {π x, π y} := by
        refine mem_degenerateBallClassContaining_iff.mpr ⟨isDegenerateBall_pi hI, ?_⟩
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hwy
        · exact (h_mem_iff x hxA'').mpr hxC
        · rw [Set.mem_singleton_iff.mp hwy]
          exact (h_mem_iff y hyA'').mpr hyC
      refine ⟨D, hD_deg, Set.Subset.antisymm ?_ ?_⟩
      · rintro w ⟨hw_im, hwD⟩
        obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw_im)
        have hzC := (h_mem_iff z (hBA'' hzB)).mp hwD
        have hzT : z ∈ T := hA''C ▸ ⟨Finset.mem_coe.mpr (hBA'' hzB), hzC⟩
        rcases hzT with hzA''' | hzxy
        · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hzA''')).2
        · exfalso
          have hzx : z ≠ x := by
            intro hzx
            subst hzx
            exact Finset.notMem_erase z A'' (Finset.erase_subset y _ hzB)
          have hzy : z ≠ y := by
            intro hzy
            subst hzy
            exact Finset.notMem_erase z _ hzB
          rcases Set.mem_insert_iff.mp hzxy with h1 | h2
          · exact hzx h1
          · exact hzy (Set.mem_singleton_iff.mp h2)
      · intro w hwU
        have hw_im : w ∈ (πB : Set (LinftySpace n)) := hU hwU
        obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw_im)
        have hzA''' : z ∈ A''' := Finset.mem_filter.mpr ⟨hzB, hwU⟩
        have hzT : z ∈ T := Or.inl (Finset.mem_coe.mpr hzA''')
        rw [← hA''C] at hzT
        exact ⟨hw_im, (h_mem_iff z (hBA'' hzB)).mpr hzT.2⟩
    have hFne : ({π x, π y} : Set (LinftySpace n)).Nonempty := ⟨π x, Set.mem_insert _ _⟩
    have hFbdd : Bornology.IsBounded ({π x, π y} : Set (LinftySpace n)) :=
      (Set.Finite.insert _ (Set.finite_singleton _)).isBounded
    have hvc_eq : vcDim (degenerateBallClassContaining n {π x, π y}) =
        vcDim (degenerateBallZeroClass n) :=
      vcDim_degenerateBallClassContaining_eq_zero_of_isBounded hFne hFbdd
    have hle : ((A.card - 2 : ℕ) : ℕ∞) ≤ vcDim (degenerateBallZeroClass n) := by
      rw [← hπB_card, ← hvc_eq]
      exact card_le_vcDim_of_shattersSet hshat_deg
    have hcard_eq : (A.card : ℕ∞) = ((A.card - 2 : ℕ) : ℕ∞) + 2 := by
      have hsub : A.card = (A.card - 2) + 2 := by omega
      nth_rw 1 [hsub]
      push_cast
      rfl
    rw [hcard_eq]
    gcongr

/-- For every dimension $d \ge 2$, the VC dimension of closed $\ell_\infty^d$ balls is at most
$\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$. -/
theorem vcDim_linftyBallClass_le_vcDim_degenerateBallZeroClass_add_two
    {d : ℕ} (hd : 2 ≤ d) :
    vcDim (linftyBallClass d) ≤ vcDim (degenerateBallZeroClass (d - 1)) + 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hn : 1 ≤ n := by omega
  rw [Nat.succ_sub_one, vcDim_def]
  refine sSup_le ?_
  rintro _ ⟨m, ⟨A, rfl, hA⟩, rfl⟩
  exact card_le_vcDim_degenerateBallZeroClass_add_two_of_shattersSet hn hA

end UpperBound

/-! ### 3. Lower Bound of Theorem B ($\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2 \le
\mathrm{VC}(\mathcal{C}_d)$) -/

section LowerBound

private lemma exists_center_mem_Icc_iff_of_isClosedUnboundedInterval {I : Set ℝ}
    (hI : IsClosedUnboundedInterval I) (h0 : (0 : ℝ) ∈ I) {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    ∃ c : ℝ, (0 : ℝ) ∈ Set.Icc (c - r) (c + r) ∧
      ∀ t : ℝ, |t| ≤ R → (t ∈ Set.Icc (c - r) (c + r) ↔ t ∈ I) := by
  rcases isClosedUnboundedInterval_iff.mp hI with ⟨u, rfl⟩ | ⟨l, rfl⟩ | rfl
  · have hu : 0 ≤ u := Set.mem_Iic.mp h0
    let u' : ℝ := min u R
    refine ⟨u' - r, ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
    · have hu' : u' ≤ R := min_le_right u R
      linarith
    · have hu' : 0 ≤ u' := le_min hu hR.le
      linarith
    · obtain ⟨ht1, ht2⟩ := abs_le.mp ht
      have hlow : (u' - r) - r ≤ t := by
        have hu' : u' ≤ R := min_le_right u R
        linarith
      simp only [Set.mem_Icc, Set.mem_Iic]
      have h1 : (u' - r) + r = min u R := by ring
      refine ⟨fun h ↦ (h.2.trans_eq h1).trans (min_le_left u R), fun htu ↦ ⟨hlow, ?_⟩⟩
      rw [h1]
      exact le_min htu ht2
  · have hl : l ≤ 0 := Set.mem_Ici.mp h0
    let l' : ℝ := max l (-R)
    refine ⟨l' + r, ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
    · have hl' : l' ≤ 0 := max_le hl (by linarith)
      linarith
    · have hl' : -R ≤ l' := le_max_right l (-R)
      linarith
    · obtain ⟨ht1, ht2⟩ := abs_le.mp ht
      have hhigh : t ≤ (l' + r) + r := by
        have hl' : -R ≤ l' := le_max_right l (-R)
        linarith
      simp only [Set.mem_Icc, Set.mem_Ici]
      refine ⟨fun h ↦ (le_max_left l (-R)).trans (by linarith [h.1]), fun hlt ↦ ⟨?_, hhigh⟩⟩
      have h1 : (l' + r) - r = max l (-R) := by ring
      rw [h1]
      exact max_le hlt ht1
  · refine ⟨0, ⟨by linarith, by linarith⟩, fun t ht ↦ ?_⟩
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    simp only [Set.mem_Icc, zero_sub, zero_add, Set.mem_univ, iff_true]
    exact ⟨by linarith, by linarith⟩

private lemma exists_shattersSet_succ_of_shattersSet_degenerateBallZeroClass {n : ℕ}
    {A : Finset (LinftySpace n)}
    (hA : ShattersSet (degenerateBallZeroClass n) (A : Set (LinftySpace n))) :
    ∃ A' : Finset (LinftySpace (n + 1)),
      A'.card = A.card + 2 ∧
      ShattersSet (linftyBallClass (n + 1)) (A' : Set (LinftySpace (n + 1))) := by
  classical
  let R : ℝ := 1 + ∑ a ∈ A, ‖a‖
  have hsum_nn : 0 ≤ ∑ a ∈ A, ‖a‖ := Finset.sum_nonneg fun a _ ↦ norm_nonneg a
  have hR_pos : 0 < R := by linarith
  let L : ℝ := 2 * R
  have hL_pos : 0 < L := by linarith
  let lift : LinftySpace n → LinftySpace (n + 1) := fun a ↦ WithLp.toLp ⊤ (Fin.snoc a 0)
  have hlift_apply : ∀ (a : LinftySpace n) (i : Fin n), (lift a) i.castSucc = a i :=
    fun a i ↦ by simp [lift]
  have hlift_last : ∀ a : LinftySpace n, (lift a) (Fin.last n) = 0 :=
    fun a ↦ by simp [lift]
  have hlift_inj : Function.Injective lift := by
    intro a₁ a₂ heq
    ext i
    simpa [hlift_apply] using congrArg (fun v : LinftySpace (n + 1) ↦ v i.castSucc) heq
  let x : LinftySpace (n + 1) := WithLp.toLp ⊤ (Fin.snoc 0 L)
  let y : LinftySpace (n + 1) := WithLp.toLp ⊤ (Fin.snoc 0 (-L))
  have hx_cast : ∀ i : Fin n, x i.castSucc = 0 := fun i ↦ by simp [x]
  have hy_cast : ∀ i : Fin n, y i.castSucc = 0 := fun i ↦ by simp [y]
  have hx_last : x (Fin.last n) = L := by simp [x]
  have hy_last : y (Fin.last n) = -L := by simp [y]
  have hxy : x ≠ y := by
    intro h
    have hlast : x (Fin.last n) = y (Fin.last n) :=
      congrArg (fun v : LinftySpace (n + 1) ↦ v (Fin.last n)) h
    rw [hx_last, hy_last] at hlast
    linarith
  have hy_not : y ∉ A.image lift := by
    intro hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy
    have hlast : (lift a) (Fin.last n) = y (Fin.last n) :=
      congrArg (fun v : LinftySpace (n + 1) ↦ v (Fin.last n)) ha
    rw [hlift_last, hy_last] at hlast
    linarith
  have hx_not : x ∉ insert y (A.image lift) := by
    intro hx
    rcases Finset.mem_insert.mp hx with hxy' | hx_im
    · exact hxy hxy'
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_im
      have hlast : (lift a) (Fin.last n) = x (Fin.last n) :=
        congrArg (fun v : LinftySpace (n + 1) ↦ v (Fin.last n)) ha
      rw [hlift_last, hx_last] at hlast
      linarith
  let A' : Finset (LinftySpace (n + 1)) := insert x (insert y (A.image lift))
  have hA'_card : A'.card = A.card + 2 := by
    dsimp [A']
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
      Finset.card_image_of_injective A hlift_inj]
  refine ⟨A', hA'_card, shattersSet_iff.mpr fun B hB ↦ ?_⟩
  let B₀ : Set (LinftySpace n) := { a | a ∈ (A : Set (LinftySpace n)) ∧ lift a ∈ B }
  have hB₀_sub : B₀ ⊆ (A : Set (LinftySpace n)) := fun _ ha ↦ ha.1
  obtain ⟨D, hD, hAD⟩ := shattersSet_iff.mp hA hB₀_sub
  obtain ⟨hDdeg, h0D⟩ := mem_degenerateBallZeroClass_iff.mp hD
  obtain ⟨I, hI, rfl⟩ := isDegenerateBall_iff.mp hDdeg
  have h0I : ∀ i : Fin n, (0 : ℝ) ∈ I i := fun i ↦ by simpa using h0D i
  have h_extend : ∀ (r t_last : ℝ), R ≤ r →
      (0 : ℝ) ∈ Set.Icc (t_last - r) (t_last + r) →
      (L ∈ Set.Icc (t_last - r) (t_last + r) ↔ x ∈ B) →
      (-L ∈ Set.Icc (t_last - r) (t_last + r) ↔ y ∈ B) →
      ∃ C ∈ linftyBallClass (n + 1), (A' : Set (LinftySpace (n + 1))) ∩ C = B := by
    intro r t_last hr h0_last hx_iff hy_iff
    have hr_nn : 0 ≤ r := hR_pos.le.trans hr
    choose c_init hc_init using fun i : Fin n ↦
      exists_center_mem_Icc_iff_of_isClosedUnboundedInterval (hI i) (h0I i) hR_pos hr
    let c : LinftySpace (n + 1) := WithLp.toLp ⊤ (Fin.snoc c_init t_last)
    have hc_cast : ∀ i : Fin n, c i.castSucc = c_init i := fun i ↦ by simp [c]
    have hc_last : c (Fin.last n) = t_last := by simp [c]
    refine ⟨Metric.closedBall c r, closedBall_mem_linftyBallClass c hr_nn, ?_⟩
    have hxC : x ∈ Metric.closedBall c r ↔ x ∈ B := by
      rw [mem_closedBall_linfty_iff_Icc hr_nn, Fin.forall_fin_succ', hx_last, hc_last]
      exact (and_iff_right fun i ↦ by rw [hx_cast, hc_cast]; exact (hc_init i).1).trans hx_iff
    have hyC : y ∈ Metric.closedBall c r ↔ y ∈ B := by
      rw [mem_closedBall_linfty_iff_Icc hr_nn, Fin.forall_fin_succ', hy_last, hc_last]
      exact (and_iff_right fun i ↦ by rw [hy_cast, hc_cast]; exact (hc_init i).1).trans hy_iff
    have hliftC : ∀ a ∈ A, lift a ∈ Metric.closedBall c r ↔ lift a ∈ B := by
      intro a haA
      rw [mem_closedBall_linfty_iff_Icc hr_nn, Fin.forall_fin_succ']
      have h_last : (lift a) (Fin.last n) ∈ Set.Icc (c (Fin.last n) - r) (c (Fin.last n) + r) := by
        simpa [hlift_last, hc_last] using h0_last
      have h_init : (∀ i : Fin n,
          (lift a) i.castSucc ∈ Set.Icc (c i.castSucc - r) (c i.castSucc + r)) ↔
          (∀ i : Fin n, a i ∈ I i) := by
        refine forall_congr' fun i ↦ ?_
        rw [hlift_apply, hc_cast]
        have ha_norm : |a i| ≤ R := by
          have h1 : |a i| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a i
          have h2 : ‖a‖ ≤ ∑ b ∈ A, ‖b‖ := Finset.single_le_sum (fun b _ ↦ norm_nonneg b) haA
          linarith
        exact (hc_init i).2 (a i) ha_norm
      rw [and_iff_left h_last, h_init]
      constructor
      · intro haI
        have haB₀ : a ∈ B₀ := hAD ▸ ⟨Finset.mem_coe.mpr haA, haI⟩
        exact haB₀.2
      · intro hliftB
        have haB₀ : a ∈ B₀ := ⟨Finset.mem_coe.mpr haA, hliftB⟩
        exact (hAD.symm ▸ haB₀).2
    ext z
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hzA', hzC⟩
      rcases Finset.mem_insert.mp hzA' with rfl | hz'
      · exact hxC.mp hzC
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact hyC.mp hzC
        · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hz''
          exact (hliftC a haA).mp hzC
    · intro hzB
      have hzA' : z ∈ A' := Finset.mem_coe.mp (hB hzB)
      refine ⟨hzA', ?_⟩
      rcases Finset.mem_insert.mp hzA' with rfl | hz'
      · exact hxC.mpr hzB
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact hyC.mpr hzB
        · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hz''
          exact (hliftC a haA).mpr hzB
  by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
  · exact h_extend L 0 (by linarith) ⟨by linarith, by linarith⟩
      ⟨fun _ ↦ hxB, fun _ ↦ ⟨by linarith, by linarith⟩⟩
      ⟨fun _ ↦ hyB, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · exact h_extend R R le_rfl ⟨by linarith, by linarith⟩
      ⟨fun _ ↦ hxB, fun _ ↦ ⟨by linarith, by linarith⟩⟩
      ⟨fun h ↦ by exfalso; linarith [h.1], fun hy ↦ absurd hy hyB⟩
  · exact h_extend R (-R) le_rfl ⟨by linarith, by linarith⟩
      ⟨fun h ↦ by exfalso; linarith [h.2], fun hx ↦ absurd hx hxB⟩
      ⟨fun _ ↦ hyB, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · exact h_extend R 0 le_rfl ⟨by linarith, by linarith⟩
      ⟨fun h ↦ by exfalso; linarith [h.2], fun hx ↦ absurd hx hxB⟩
      ⟨fun h ↦ by exfalso; linarith [h.1], fun hy ↦ absurd hy hyB⟩

private lemma vcDim_degenerateBallZeroClass_add_two_le_succ (n : ℕ) :
    vcDim (degenerateBallZeroClass n) + 2 ≤ vcDim (linftyBallClass (n + 1)) := by
  by_cases htop : vcDim (degenerateBallZeroClass n) = ⊤
  · rw [htop, top_add, top_le_iff]
    refine vcDim_eq_top_iff.mpr fun k ↦ ?_
    obtain ⟨A, hAcard, hAshat⟩ := vcDim_eq_top_iff.mp htop k
    obtain ⟨A', hA'card, hA'shat⟩ :=
      exists_shattersSet_succ_of_shattersSet_degenerateBallZeroClass hAshat
    obtain ⟨S, hSA', hScard⟩ := Finset.exists_subset_card_eq (by omega : k ≤ A'.card)
    exact ⟨S, hScard, hA'shat.mono_right (Finset.coe_subset.mpr hSA')⟩
  · obtain ⟨A, hAcard, hAshat⟩ :=
      exists_shattersSet_card_eq_vcDim (degenerateBallZeroClass_nonempty n) htop
    obtain ⟨A', hA'card, hA'shat⟩ :=
      exists_shattersSet_succ_of_shattersSet_degenerateBallZeroClass hAshat
    rw [← hAcard]
    calc
      (A.card : ℕ∞) + 2 = ((A.card + 2 : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (A'.card : ℕ∞) := by rw [hA'card]
      _ ≤ vcDim (linftyBallClass (n + 1)) := card_le_vcDim_of_shattersSet hA'shat

/-- For every dimension $d \ge 2$,
$\mathrm{VC}(\mathcal{D}_{d-1}^0) + 2 \le \mathrm{VC}(\mathcal{C}_d)$. -/
theorem vcDim_degenerateBallZeroClass_add_two_le_vcDim_linftyBallClass
    {d : ℕ} (hd : 2 ≤ d) :
    vcDim (degenerateBallZeroClass (d - 1)) + 2 ≤ vcDim (linftyBallClass d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one]
  exact vcDim_degenerateBallZeroClass_add_two_le_succ n

end LowerBound

/-! ### 4. Theorem B ($\mathrm{VC}(\mathcal{C}_d) = \mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$) -/

/-- For every dimension $d \ge 2$, the VC dimension of closed balls in $\ell_\infty^d$ equals the
VC dimension of closed degenerate balls in $\ell_\infty^{d-1}$ containing the origin plus $2$:
$\mathrm{VC}(\mathcal{C}_d) = \mathrm{VC}(\mathcal{D}_{d-1}^0) + 2$. -/
theorem vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two
    {d : ℕ} (hd : 2 ≤ d) :
    vcDim (linftyBallClass d) = vcDim (degenerateBallZeroClass (d - 1)) + 2 :=
  le_antisymm (vcDim_linftyBallClass_le_vcDim_degenerateBallZeroClass_add_two hd)
    (vcDim_degenerateBallZeroClass_add_two_le_vcDim_linftyBallClass hd)

end Papers.arxiv_2104_07136
