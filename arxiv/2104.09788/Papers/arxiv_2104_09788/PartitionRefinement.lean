module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Amal Nathan, "$\pi$ and Arc-Length",
   arXiv:2104.09788 (v1), https://arxiv.org/abs/2104.09788. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09788.CavexMeasures

/-!
# Partition Refinements and Monotonicity of Secant and Tangent Measures

Formalizes the single-point refinement decomposition and the monotonicity assertions of Lemma 2
(`\label{L2}`, `pi-rnl-rev_3.tex:122-126`, `Fig-3.pdf`) of Joseph Amal Nathan,
*"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`).

## Main declarations

- `insertPoint`: single-point refinement $\Omega_k + p$ of a partition $\Omega_k$ by
  $p \in [c, d] \setminus \Omega_k$.
- `insertPoint_measures`, `insertPoint_measures_strict`: single-point refinement monotonicity of
  `secantMeasure` and `tangentMeasure`.
- `measures_mono_of_refines`, `measures_strictMono_of_strictRefines`: Lemma 2 (`\label{L2}`,
  second assertion), showing $\{S(\Omega_n)\}$ increases and $\{T(\Omega_n)\}$ decreases along
  refinement chains (strictly when the segment is strictly cavex).

## Source correspondence

- Single-point refinement $\Omega_k + p$ (`pi-rnl-rev_3.tex:117`).
- Lemma 2 (`\label{L2}`, `pi-rnl-rev_3.tex:122-126`, `Fig-3.pdf`).

## Formalization Notes

- In Lemma 2, strict monotonicity along refinements requires strict convexity or
  strict concavity (`IsStrictCavexOn`); on a general cavex segment (`IsCavexOn`) that contains an
  affine subinterval, single-point refinement preserves equality. Both non-strict and strict
  statements are established below.
-/

public section

namespace Papers.arxiv_2104_09788

open Real Filter Topology Set

/-! ### Single-Point Partition Refinement -/

/-- Single-point refinement $\Omega + p$ inserting $p \in [c, d] \setminus \Omega$ into $\Omega$. -/
@[expose] noncomputable def insertPoint {c d : ℝ} (Ω : IntervalPartition c d) (p : ℝ)
    (hp : p ∈ Set.Icc c d) (hp_not : p ∉ Set.range Ω.pts) : IntervalPartition c d := by
  classical
  let S : Finset ℝ := insert p (Finset.image Ω.pts Finset.univ)
  have hp_img : p ∉ Finset.image Ω.pts Finset.univ := by
    simpa [Finset.mem_image] using hp_not
  have hcard : S.card = Ω.steps + 2 := by
    rw [Finset.card_insert_of_notMem hp_img,
      Finset.card_image_of_injective _ Ω.strictMono.injective, Finset.card_fin]
  let emb := S.orderEmbOfFin hcard
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc c d := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hp
    · exact Ω.pts_mem_Icc i
  have hemb0 : emb 0 = c := by
    apply le_antisymm
    · have hcS : c ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        right; exact ⟨0, Ω.left_eq⟩
      let qc := (S.orderIsoOfFin hcard).symm ⟨c, hcS⟩
      have h0 : emb 0 ≤ emb ⟨qc.1, qc.2⟩ := emb.monotone (Fin.zero_le _)
      exact h0.trans_eq (congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨c, hcS⟩))
    · exact (hS_sub (Finset.orderEmbOfFin_mem S hcard 0)).1
  have hemb_last : emb (Fin.last (Ω.steps + 1)) = d := by
    apply le_antisymm
    · exact (hS_sub (Finset.orderEmbOfFin_mem S hcard (Fin.last (Ω.steps + 1)))).2
    · have hdS : d ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        right; exact ⟨Fin.last Ω.steps, Ω.right_eq⟩
      let qd := (S.orderIsoOfFin hcard).symm ⟨d, hdS⟩
      have h1 : emb ⟨qd.1, qd.2⟩ ≤ emb (Fin.last (Ω.steps + 1)) := emb.monotone (Fin.le_last _)
      exact (congrArg Subtype.val
        ((S.orderIsoOfFin hcard).apply_symm_apply ⟨d, hdS⟩)).symm.trans_le h1
  exact {
    steps := Ω.steps + 1
    steps_pos := Nat.succ_pos _
    pts := emb
    strictMono := emb.strictMono
    left_eq := hemb0
    right_eq := hemb_last
  }

/-- The grid points of `insertPoint Ω p hp hp_not` equal `insert p (Set.range Ω.pts)`. -/
lemma range_insertPoint {c d : ℝ} (Ω : IntervalPartition c d) (p : ℝ)
    (hp : p ∈ Set.Icc c d) (hp_not : p ∉ Set.range Ω.pts) :
    Set.range (insertPoint Ω p hp hp_not).pts = insert p (Set.range Ω.pts) := by
  classical
  let S : Finset ℝ := insert p (Finset.image Ω.pts Finset.univ)
  have hcard : S.card = Ω.steps + 2 := by
    rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_image] using hp_not),
      Finset.card_image_of_injective _ Ω.strictMono.injective, Finset.card_fin]
  have hpts_eq : (insertPoint Ω p hp hp_not).pts = S.orderEmbOfFin hcard := rfl
  rw [hpts_eq]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    have hm := Finset.orderEmbOfFin_mem S hcard k
    simpa [S, Finset.mem_insert, Finset.mem_image, Set.mem_range] using hm
  · intro hx
    have hxS : x ∈ S := by
      simpa [S, Finset.mem_insert, Finset.mem_image, Set.mem_range] using hx
    let q := (S.orderIsoOfFin hcard).symm ⟨x, hxS⟩
    refine ⟨⟨q.1, q.2⟩, ?_⟩
    exact congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x, hxS⟩)

/-- Sum-splitting identity for a single-point refinement $\Omega' = \Omega + p$: there exists a
unique subinterval $j_0$ of $\Omega$ containing $p$ such that summing any edge functional $\phi$
over $\Omega'$ equals
$\phi(x_{j_0}, p) + \phi(p, x_{j_0 + 1}) + \sum_{j \ne j_0} \phi(x_j, x_{j+1})$. -/
private lemma insertPoint_sum_split {c d : ℝ} (Ω : IntervalPartition c d) (p : ℝ)
    (hp : p ∈ Set.Icc c d) (hp_not : p ∉ Set.range Ω.pts) (φ : ℝ → ℝ → ℝ) :
    ∃ j₀ : Fin Ω.steps,
      Ω.pts j₀.castSucc < p ∧ p < Ω.pts j₀.succ ∧
      (∑ k : Fin (insertPoint Ω p hp hp_not).steps,
        φ ((insertPoint Ω p hp hp_not).pts k.castSucc)
          ((insertPoint Ω p hp hp_not).pts k.succ)) =
        φ (Ω.pts j₀.castSucc) p + φ p (Ω.pts j₀.succ) +
          ∑ j ∈ Finset.univ.erase j₀, φ (Ω.pts j.castSucc) (Ω.pts j.succ) := by
  let Ω' := insertPoint Ω p hp hp_not
  have hsteps : Ω'.steps = Ω.steps + 1 := rfl
  have hrng : Set.range Ω'.pts = insert p (Set.range Ω.pts) := range_insertPoint Ω p hp hp_not
  have hp_mem : p ∈ Set.range Ω'.pts := by rw [hrng]; exact Set.mem_insert p _
  obtain ⟨kp, hkp⟩ := hp_mem
  have hkp_lt_steps2 : kp.1 < Ω.steps + 2 := by have := kp.2; omega
  have hsub : Set.range Ω.pts ⊆ Set.range Ω'.pts := by rw [hrng]; exact Set.subset_insert p _
  choose idx hidx using fun i : Fin (Ω.steps + 1) ↦ hsub (Set.mem_range_self i)
  have hidx_lt_steps2 : ∀ i : Fin (Ω.steps + 1), (idx i).1 < Ω.steps + 2 := fun i ↦ by
    have := (idx i).2; omega
  have hidx_mono : StrictMono idx := fun a b hab ↦
    Ω'.strictMono.lt_iff_lt.mp (by rw [hidx a, hidx b]; exact Ω.strictMono hab)
  have hkp_ne : ∀ i, idx i ≠ kp := fun i h ↦ hp_not ⟨i, by rw [← hidx i, h, hkp]⟩
  have hkp_pos : 0 < kp.1 := by
    by_contra h0
    have h0' : kp = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have : idx 0 = 0 := Ω'.strictMono.injective (by rw [hidx 0, Ω.left_eq, Ω'.left_eq])
    exact hkp_ne 0 (this.trans h0'.symm)
  have hkp_lt : kp.1 < Ω.steps + 1 := by
    by_contra hge
    have hlast : kp = Fin.last Ω'.steps := Fin.ext (by simp only [Fin.val_last]; omega)
    have : idx (Fin.last Ω.steps) = Fin.last Ω'.steps :=
      Ω'.strictMono.injective (by rw [hidx _, Ω.right_eq, Ω'.right_eq])
    exact hkp_ne (Fin.last Ω.steps) (this.trans hlast.symm)
  have hcard_lt : ∀ i : Fin (Ω.steps + 1),
      (idx i).1 = if (idx i).1 < kp.1 then i.1 else i.1 + 1 := by
    intro i
    have hi_lt : i.1 < Ω.steps + 1 := i.2
    have hidx_i_lt := hidx_lt_steps2 i
    have hle : i.1 ≤ (idx i).1 := by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (idx j.castSucc).1 < (idx j.succ).1 :=
          hidx_mono (@Fin.castSucc_lt_succ _ j)
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt ih ⊢
        omega
    have hge : (idx i).1 ≤ i.1 + 1 := by
      have hsub_ici : Finset.image idx (Finset.Ici i) ⊆ Finset.Ici (idx i) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_Ici.mpr (hidx_mono.monotone (Finset.mem_Ici.mp hj))
      have hcard_ici := Finset.card_le_card hsub_ici
      rw [Finset.card_image_of_injective _ hidx_mono.injective, Fin.card_Ici, Fin.card_Ici]
        at hcard_ici
      omega
    by_cases hlt : (idx i).1 < kp.1
    · rw [ite_eq_left hlt]
      have hsub_ici : Finset.image idx (Finset.Ici i) ⊆ (Finset.Ici (idx i)).erase kp := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_erase, Finset.mem_Ici]
        exact ⟨hkp_ne j, hidx_mono.monotone (Finset.mem_Ici.mp hj)⟩
      have hcard_ici := Finset.card_le_card hsub_ici
      rw [Finset.card_image_of_injective _ hidx_mono.injective,
        Finset.card_erase_of_mem (Finset.mem_Ici.mpr (Fin.le_def.mpr hlt.le)),
        Fin.card_Ici, Fin.card_Ici] at hcard_ici
      have hpos_sub : 1 ≤ Ω'.steps + 1 - (idx i).1 := by omega
      have h1 : Ω.steps + 1 - i.1 + 1 ≤ Ω'.steps + 1 - (idx i).1 := by
        have := Nat.add_le_add_right hcard_ici 1
        rwa [Nat.sub_add_cancel hpos_sub] at this
      omega
    · rw [ite_eq_right hlt]
      have hne_kp : (idx i).1 ≠ kp.1 := fun h ↦ hkp_ne i (Fin.ext h)
      have hkp_lt_idx : kp < idx i := Fin.lt_def.mpr (by omega)
      have hsub_iic : Finset.image idx (Finset.Iic i) ⊆ (Finset.Iic (idx i)).erase kp := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_erase, Finset.mem_Iic]
        exact ⟨hkp_ne j, hidx_mono.monotone (Finset.mem_Iic.mp hj)⟩
      have hcard_iic := Finset.card_le_card hsub_iic
      rw [Finset.card_image_of_injective _ hidx_mono.injective,
        Finset.card_erase_of_mem (Finset.mem_Iic.mpr hkp_lt_idx.le),
        Fin.card_Iic, Fin.card_Iic] at hcard_iic
      have h1 : i.1 + 2 ≤ (idx i).1 + 1 := by
        have := Nat.add_le_add_right hcard_iic 1
        rwa [Nat.sub_add_cancel (Nat.succ_pos _)] at this
      omega
  let j₀ : Fin Ω.steps := ⟨kp.1 - 1, by omega⟩
  have hj₀_left : idx j₀.castSucc = ⟨kp.1 - 1, by omega⟩ := by
    apply Fin.ext
    have h1 := hcard_lt j₀.castSucc
    have hne : (idx j₀.castSucc).1 ≠ kp.1 := fun h ↦ hkp_ne j₀.castSucc (Fin.ext h)
    simp only [Fin.val_castSucc] at h1 hne ⊢
    dsimp only [j₀] at h1 hne ⊢
    split_ifs at h1 with hlt <;> omega
  have hj₀_right : idx j₀.succ = ⟨kp.1 + 1, by omega⟩ := by
    apply Fin.ext
    have h1 := hcard_lt j₀.succ
    have hne : (idx j₀.succ).1 ≠ kp.1 := fun h ↦ hkp_ne j₀.succ (Fin.ext h)
    have hval : (j₀.succ).1 = kp.1 := by simp only [Fin.val_succ, j₀]; omega
    rw [hval] at h1
    by_cases hlt : (idx j₀.succ).1 < kp.1
    · rw [ite_eq_left hlt] at h1; omega
    · rw [ite_eq_right hlt] at h1; exact h1
  have hother : ∀ j : Fin Ω.steps, j ≠ j₀ → (idx j.castSucc).1 + 1 = (idx j.succ).1 := by
    intro j hj
    have hj_lt : j.1 < Ω.steps := j.2
    have hne_val : j.1 ≠ kp.1 - 1 := fun h ↦ hj (Fin.ext (by dsimp [j₀]; exact h))
    have h1 := hcard_lt j.castSucc; have h2 := hcard_lt j.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    by_cases hlt : (idx j.succ).1 < kp.1
    · have hlt' : (idx j.castSucc).1 < kp.1 :=
        lt_trans (hidx_mono (@Fin.castSucc_lt_succ _ j)) hlt
      rw [ite_eq_left hlt'] at h1; rw [ite_eq_left hlt] at h2; omega
    · by_cases hlt' : (idx j.castSucc).1 < kp.1
      · have hne_succ : (idx j.succ).1 ≠ kp.1 := fun h ↦ hkp_ne j.succ (Fin.ext h)
        rw [ite_eq_left hlt'] at h1; rw [ite_eq_right hlt] at h2; omega
      · rw [ite_eq_right hlt'] at h1; rw [ite_eq_right hlt] at h2; omega
  let kL : Fin Ω'.steps := ⟨kp.1 - 1, by omega⟩
  let kR : Fin Ω'.steps := ⟨kp.1, by omega⟩
  have hkL_cast : kL.castSucc = idx j₀.castSucc := by ext; simp [kL, hj₀_left]
  have hkL_succ : kL.succ = kp := by ext; simp [kL]; omega
  have hkR_cast : kR.castSucc = kp := by ext; simp [kR]
  have hkR_succ : kR.succ = idx j₀.succ := by ext; simp [kR, hj₀_right]
  let g_other : Fin Ω.steps → Fin Ω'.steps := fun j ↦ ⟨(idx j.castSucc).1, by
    have hsucc_lt : (idx j.succ).1 < Ω.steps + 2 := hidx_lt_steps2 j.succ
    have hlt : (idx j.castSucc).1 < (idx j.succ).1 := hidx_mono (@Fin.castSucc_lt_succ _ j)
    omega⟩
  have hg_cast : ∀ j : Fin Ω.steps, (g_other j).castSucc = idx j.castSucc := fun _ ↦ by ext; rfl
  have hg_succ : ∀ j : Fin Ω.steps, j ≠ j₀ → (g_other j).succ = idx j.succ := fun j hj ↦ by
    ext; simp [g_other, hother j hj]
  have huniv_eq : (Finset.univ : Finset (Fin Ω'.steps)) =
      insert kL (insert kR (Finset.image g_other (Finset.univ.erase j₀))) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      true_iff]
    by_cases h1 : k = kL
    · exact Or.inl h1
    · by_cases h2 : k = kR
      · exact Or.inr (Or.inl h2)
      · right; right
        have hk_ne1 : k.1 ≠ kp.1 - 1 := fun h ↦ h1 (Fin.ext h)
        have hk_ne2 : k.1 ≠ kp.1 := fun h ↦ h2 (Fin.ext h)
        have hk_lt : k.1 < Ω.steps + 1 := by have := k.2; omega
        by_cases hlt : k.1 < kp.1
        · let j : Fin Ω.steps := ⟨k.1, by omega⟩
          refine ⟨j, ⟨fun h ↦ hk_ne1 (by have := congrArg Fin.val h; dsimp [j, j₀] at this; omega),
            trivial⟩, ?_⟩
          have h1' := hcard_lt j.castSucc
          have hne : (idx j.castSucc).1 ≠ kp.1 := fun h ↦ hkp_ne j.castSucc (Fin.ext h)
          simp only [Fin.val_castSucc] at h1' hne
          dsimp only [j] at h1' hne
          split_ifs at h1' with hlt_idx
          · ext; exact h1'
          · omega
        · let j : Fin Ω.steps := ⟨k.1 - 1, by omega⟩
          refine ⟨j, ⟨fun h ↦ hk_ne2 (by have := congrArg Fin.val h; dsimp [j, j₀] at this; omega),
            trivial⟩, ?_⟩
          have h1' := hcard_lt j.castSucc
          have hne : (idx j.castSucc).1 ≠ kp.1 := fun h ↦ hkp_ne j.castSucc (Fin.ext h)
          have hval : (j.castSucc).1 = k.1 - 1 := rfl
          rw [hval] at h1'
          by_cases hlt_idx : (idx j.castSucc).1 < kp.1
          · rw [ite_eq_left hlt_idx] at h1'; omega
          · rw [ite_eq_right hlt_idx] at h1'; ext; dsimp [g_other]; omega
  have hdisj1 : kL ∉ insert kR (Finset.image g_other (Finset.univ.erase j₀)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or, not_exists, not_and]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; simp [kL, kR] at this; omega,
      fun j hj h ↦ ?_⟩
    have hj_lt : j.1 < Ω.steps := j.2
    have hv := congrArg Fin.val h; simp only [kL, g_other] at hv
    have h1 := hcard_lt j.castSucc; simp only [Fin.val_castSucc] at h1
    split_ifs at h1 with hlt
    · exact hj.1 (Fin.ext (by dsimp [j₀]; omega))
    · omega
  have hdisj2 : kR ∉ Finset.image g_other (Finset.univ.erase j₀) := by
    simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
    intro j hj h
    have hj_lt : j.1 < Ω.steps := j.2
    have hv := congrArg Fin.val h; simp only [kR, g_other] at hv
    have h1 := hcard_lt j.castSucc; simp only [Fin.val_castSucc] at h1
    split_ifs at h1 with hlt
    · omega
    · exact hj.1 (Fin.ext (by dsimp [j₀]; omega))
  have hinj_g : Set.InjOn g_other (Finset.univ.erase j₀) := by
    intro a _ b _ hab
    have hv := congrArg Fin.val hab; simp only [g_other] at hv
    exact Fin.castSucc_inj.mp (hidx_mono.injective (Fin.ext hv))
  refine ⟨j₀, ?_, ?_, ?_⟩
  · rw [← hidx j₀.castSucc, ← hkp]
    exact Ω'.strictMono (by rw [← hkL_cast, ← hkL_succ]; exact @Fin.castSucc_lt_succ _ kL)
  · rw [← hidx j₀.succ, ← hkp]
    exact Ω'.strictMono (by rw [← hkR_succ, ← hkR_cast]; exact @Fin.castSucc_lt_succ _ kR)
  · change (∑ k : Fin Ω'.steps, φ (Ω'.pts k.castSucc) (Ω'.pts k.succ)) = _
    rw [huniv_eq, Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_image hinj_g]
    have hother_eq : ∑ j ∈ Finset.univ.erase j₀,
        φ (Ω'.pts (g_other j).castSucc) (Ω'.pts (g_other j).succ) =
        ∑ j ∈ Finset.univ.erase j₀, φ (Ω.pts j.castSucc) (Ω.pts j.succ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hg_cast, hg_succ j (Finset.mem_erase.mp hj).1, hidx, hidx]
    rw [hother_eq, hkL_cast, hkL_succ, hkR_cast, hkR_succ, hidx, hidx, hkp]
    ring

/-- Single-point refinement increases `secantMeasure` and decreases `tangentMeasure` on any
cavex segment. -/
theorem insertPoint_measures {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    (Ω : IntervalPartition c d) (p : ℝ) (hp : p ∈ Set.Icc c d) (hp_not : p ∉ Set.range Ω.pts) :
    secantMeasure f Ω ≤ secantMeasure f (insertPoint Ω p hp hp_not) ∧
      tangentMeasure f (insertPoint Ω p hp hp_not) ≤ tangentMeasure f Ω := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, _, _, hsplit⟩ :=
      insertPoint_sum_split Ω p hp hp_not (fun u v ↦ dist (graphCurve f u) (graphCurve f v))
    rw [secantMeasure_def, polygonalLength_def, secantMeasure_def, polygonalLength_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hsplit]
    have htri := secantChordLen_le_add (f := f) (Ω.pts j₀.castSucc) p (Ω.pts j₀.succ)
    rw [secantChordLen_def, secantChordLen_def, secantChordLen_def] at htri
    linarith
  · obtain ⟨j₀, hup, hpv, hsplit⟩ :=
      insertPoint_sum_split Ω p hp hp_not (tangentChordLen f c d)
    rw [tangentMeasure_def, tangentMeasure_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hsplit]
    have htri := tangentChordLen_add_le_of_cavex hf
      (Ω.pts_mem_Icc j₀.castSucc) (Ω.pts_mem_Icc j₀.succ) hup hpv
    linarith

/-- Strict single-point refinement inequality for a strictly cavex segment. -/
theorem insertPoint_measures_strict {f : ℝ → ℝ} {c d : ℝ} (hf : IsStrictCavexOn f c d)
    (Ω : IntervalPartition c d) (p : ℝ) (hp : p ∈ Set.Icc c d) (hp_not : p ∉ Set.range Ω.pts) :
    secantMeasure f Ω < secantMeasure f (insertPoint Ω p hp hp_not) ∧
      tangentMeasure f (insertPoint Ω p hp hp_not) < tangentMeasure f Ω := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, hup, hpv, hsplit⟩ :=
      insertPoint_sum_split Ω p hp hp_not (fun u v ↦ dist (graphCurve f u) (graphCurve f v))
    rw [secantMeasure_def, polygonalLength_def, secantMeasure_def, polygonalLength_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hsplit]
    have htri := secantChordLen_lt_add_of_strictCavex hf
      (Ω.pts_mem_Icc j₀.castSucc) (Ω.pts_mem_Icc j₀.succ) hup hpv
    rw [secantChordLen_def, secantChordLen_def, secantChordLen_def] at htri
    linarith
  · obtain ⟨j₀, hup, hpv, hsplit⟩ :=
      insertPoint_sum_split Ω p hp hp_not (tangentChordLen f c d)
    rw [tangentMeasure_def, tangentMeasure_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hsplit]
    have htri := tangentChordLen_add_lt_of_strictCavex hf
      (Ω.pts_mem_Icc j₀.castSucc) (Ω.pts_mem_Icc j₀.succ) hup hpv
    linarith

/-! ### Lemma 2: Monotonicity Along Partition Refinements -/

/-- Two partitions with identical point ranges have identical `secantMeasure` and
`tangentMeasure`. -/
lemma measures_eq_of_range_eq (f : ℝ → ℝ) {c d : ℝ} {Ω₁ Ω₂ : IntervalPartition c d}
    (hrng : Set.range Ω₁.pts = Set.range Ω₂.pts) :
    secantMeasure f Ω₁ = secantMeasure f Ω₂ ∧ tangentMeasure f Ω₁ = tangentMeasure f Ω₂ := by
  have hsteps : Ω₁.steps = Ω₂.steps := by
    have hc1 : (Finset.image Ω₁.pts Finset.univ).card = Ω₁.steps + 1 := by
      rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective, Finset.card_fin]
    have hc2 : (Finset.image Ω₂.pts Finset.univ).card = Ω₂.steps + 1 := by
      rw [Finset.card_image_of_injective _ Ω₂.strictMono.injective, Finset.card_fin]
    have hfin : Finset.image Ω₁.pts Finset.univ = Finset.image Ω₂.pts Finset.univ := by
      ext x; simp [← Set.mem_range, hrng]
    rw [hfin] at hc1
    omega
  have hpts : ∀ i : Fin (Ω₁.steps + 1), Ω₁.pts i = Ω₂.pts (Fin.cast (by omega) i) := by
    have hfin : Finset.image Ω₁.pts Finset.univ = Finset.image Ω₂.pts Finset.univ := by
      ext x; simp [← Set.mem_range, hrng]
    have hcard : (Finset.image Ω₁.pts Finset.univ).card = Ω₁.steps + 1 := by
      rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective, Finset.card_fin]
    have hemb1 : Ω₁.pts = (Finset.image Ω₁.pts Finset.univ).orderEmbOfFin hcard :=
      congrArg DFunLike.coe (Finset.orderEmbOfFin_unique'
        (f := OrderEmbedding.ofStrictMono Ω₁.pts Ω₁.strictMono) hcard
        (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hemb2 : (fun i : Fin (Ω₁.steps + 1) ↦ Ω₂.pts (Fin.cast (by omega) i)) =
        (Finset.image Ω₁.pts Finset.univ).orderEmbOfFin hcard := by
      refine congrArg DFunLike.coe (Finset.orderEmbOfFin_unique'
        (f := OrderEmbedding.ofStrictMono
          (fun i : Fin (Ω₁.steps + 1) ↦ Ω₂.pts (Fin.cast (by omega) i))
          (fun a b hab ↦ Ω₂.strictMono hab)) hcard fun j ↦ ?_)
      rw [hfin]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    intro i
    exact congrFun (hemb1.trans hemb2.symm) i
  rcases Ω₁ with ⟨s₁, hp₁, p₁, sm₁, l₁, r₁⟩
  rcases Ω₂ with ⟨s₂, hp₂, p₂, sm₂, l₂, r₂⟩
  dsimp at hsteps hpts
  subst hsteps
  have hp_eq : p₁ = p₂ := funext fun i ↦ by simpa using hpts i
  subst hp_eq
  exact ⟨rfl, rfl⟩

/-- Lemma 2 (second assertion, non-strict): along any partition refinement
$\Omega_1 \subseteq \Omega_2$ of a cavex segment,
$S(\Omega_1) \le S(\Omega_2)$ and $T(\Omega_2) \le T(\Omega_1)$. -/
theorem measures_mono_of_refines {f : ℝ → ℝ} {c d : ℝ} (hf : IsCavexOn f c d)
    {Ω₁ Ω₂ : IntervalPartition c d} (href : refines Ω₁ Ω₂) :
    secantMeasure f Ω₁ ≤ secantMeasure f Ω₂ ∧ tangentMeasure f Ω₂ ≤ tangentMeasure f Ω₁ := by
  have hcard_le : Ω₁.steps ≤ Ω₂.steps := by
    have hfin : Finset.image Ω₁.pts Finset.univ ⊆ Finset.image Ω₂.pts Finset.univ := by
      intro x hx; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range] at hx ⊢
      exact href hx
    have hc := Finset.card_le_card hfin
    rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective,
      Finset.card_image_of_injective _ Ω₂.strictMono.injective, Finset.card_fin,
      Finset.card_fin] at hc
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard_le
  induction k generalizing Ω₁ with
  | zero =>
    have hfin : Finset.image Ω₁.pts Finset.univ = Finset.image Ω₂.pts Finset.univ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range] at hx ⊢
        exact href hx
      · rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective,
          Finset.card_image_of_injective _ Ω₂.strictMono.injective, Finset.card_fin,
          Finset.card_fin]
        omega
    have hrng : Set.range Ω₁.pts = Set.range Ω₂.pts := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : Ω₁.pts i ∈ Finset.image Ω₂.pts Finset.univ := by
          rw [← hfin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        simpa [Finset.mem_image] using hx
      · rintro ⟨j, rfl⟩
        have hx : Ω₂.pts j ∈ Finset.image Ω₁.pts Finset.univ := by
          rw [hfin]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        simpa [Finset.mem_image] using hx
    obtain ⟨hS, hT⟩ := measures_eq_of_range_eq f hrng
    exact ⟨hS.le, hT.symm.le⟩
  | succ k ih =>
    have hdiff_ne :
        (Finset.image Ω₂.pts Finset.univ \ Finset.image Ω₁.pts Finset.univ).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective,
        Finset.card_image_of_injective _ Ω₂.strictMono.injective, Finset.card_fin,
        Finset.card_fin] at hc
      omega
    obtain ⟨p, hp_sdiff⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image] at hp_sdiff
    rcases hp_sdiff with ⟨⟨j, _, rfl⟩, hp_not_img⟩
    have hp_not : Ω₂.pts j ∉ Set.range Ω₁.pts := fun ⟨i, hi⟩ ↦
      hp_not_img ⟨i, Finset.mem_univ _, hi⟩
    let Ω₁' := insertPoint Ω₁ (Ω₂.pts j) (Ω₂.pts_mem_Icc j) hp_not
    have hsteps' : Ω₁'.steps = Ω₁.steps + 1 := rfl
    have href' : refines Ω₁' Ω₂ := by
      rw [refines_def, range_insertPoint]
      exact Set.insert_subset (Set.mem_range_self j) href
    obtain ⟨hS1, hT1⟩ := insertPoint_measures hf Ω₁ (Ω₂.pts j) (Ω₂.pts_mem_Icc j) hp_not
    obtain ⟨hS2, hT2⟩ := ih (Ω₁ := Ω₁') href' (by omega) (by omega)
    exact ⟨hS1.trans hS2, hT2.trans hT1⟩

/-- Lemma 2 (second assertion, strict): along any proper partition refinement
$\Omega_1 \subsetneq \Omega_2$ of a strictly cavex segment,
$S(\Omega_1) < S(\Omega_2)$ and $T(\Omega_2) < T(\Omega_1)$. -/
theorem measures_strictMono_of_strictRefines {f : ℝ → ℝ} {c d : ℝ}
    (hf : IsStrictCavexOn f c d) {Ω₁ Ω₂ : IntervalPartition c d} (href : strictRefines Ω₁ Ω₂) :
    secantMeasure f Ω₁ < secantMeasure f Ω₂ ∧ tangentMeasure f Ω₂ < tangentMeasure f Ω₁ := by
  have hdiff_ne :
      (Finset.image Ω₂.pts Finset.univ \ Finset.image Ω₁.pts Finset.univ).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Ω₁.strictMono.injective,
      Finset.card_image_of_injective _ Ω₂.strictMono.injective, Finset.card_fin,
      Finset.card_fin] at hc
    have hlt := href.2
    omega
  obtain ⟨p, hp_sdiff⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image] at hp_sdiff
  rcases hp_sdiff with ⟨⟨j, _, rfl⟩, hp_not_img⟩
  have hp_not : Ω₂.pts j ∉ Set.range Ω₁.pts := fun ⟨i, hi⟩ ↦
    hp_not_img ⟨i, Finset.mem_univ _, hi⟩
  let Ω₁' := insertPoint Ω₁ (Ω₂.pts j) (Ω₂.pts_mem_Icc j) hp_not
  have href' : refines Ω₁' Ω₂ := by
    rw [refines_def, range_insertPoint]
    exact Set.insert_subset (Set.mem_range_self j) href.1
  obtain ⟨hS1, hT1⟩ := insertPoint_measures_strict hf Ω₁ (Ω₂.pts j) (Ω₂.pts_mem_Icc j) hp_not
  obtain ⟨hS2, hT2⟩ := measures_mono_of_refines hf.isCavexOn href'
  exact ⟨lt_of_lt_of_le hS1 hS2, lt_of_le_of_lt hT2 hT1⟩

end Papers.arxiv_2104_09788
