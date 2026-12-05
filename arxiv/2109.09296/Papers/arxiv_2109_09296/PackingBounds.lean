module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Lemmas
public import Papers.arxiv_2109_09296.DiscreteAndProjectiveWelch

/-!
# Gerzon's Bound, Rankin/Orthoplex Bound, and Levenstein Bound (`arXiv:2109.09296v1`)

Formalization of Definition 2.18 (`gerzonBound`) and parts (ii) (Orthoplex/Rankin bound) and (iii)
(Levenstein bound) of Theorem 2.19.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* Definition 2.18 (`CONTINUOUS.tex:523-532`): `gerzonBound`, `gerzonBound_complex`,
  `gerzonBound_real`.
* Theorem 2.19(ii) (`\label{LEVENSTEINBOUND}`, `CONTINUOUS.tex:540-543`):
  `orthoplex_rankin_bound`.
* Theorem 2.19(iii) (`\label{LEVENSTEINBOUND}`, `CONTINUOUS.tex:544-547`):
  `levenstein_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Finset InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_09296

section GerzonBound

/-- **Gerzon's bound** (Definition 2.18, `CONTINUOUS.tex:523-532`):
`𝒵(d, ℂ) = d ^ 2` and `𝒵(d, ℝ) = d * (d + 1) / 2`. -/
def gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2

/-- Definitional equation for `gerzonBound`. -/
theorem gerzonBound_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    gerzonBound 𝕜 d = if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2 := rfl

/-- Over `ℂ`, Gerzon's bound equals `d ^ 2`. -/
@[simp]
theorem gerzonBound_complex (d : ℕ) : gerzonBound ℂ d = d ^ 2 := by
  have hfr2 : Module.finrank ℝ ℂ = 2 := by
    have hle : Module.finrank ℝ ℂ ≤ 2 := RCLike.finrank_le_two ℂ
    have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.real_smul, mul_one] at hg
      have hre := congrArg Complex.re hg
      have him := congrArg Complex.im hg
      simp at hre him
      intro i
      fin_cases i <;> simp [hre, him]
    have hge : 2 ≤ Module.finrank ℝ ℂ := by
      simpa using hli.fintype_card_le_finrank
    omega
  simp [gerzonBound, hfr2]

/-- Over `ℝ`, Gerzon's bound equals `d * (d + 1) / 2`. -/
@[simp]
theorem gerzonBound_real (d : ℕ) : gerzonBound ℝ d = d * (d + 1) / 2 := by
  simp [gerzonBound]

lemma finrank_real_rclike_cases (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 1 ∨ Module.finrank ℝ 𝕜 = 2 := by
  have hle : Module.finrank ℝ 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  have hpos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  omega

lemma gerzonBound_ge_self (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    d ≤ gerzonBound 𝕜 d := by
  unfold gerzonBound
  split_ifs
  · nlinarith
  · have h1 : 2 * d ≤ d * (d + 1) := by nlinarith
    omega

lemma gerzonBound_pos (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    0 < gerzonBound 𝕜 d :=
  lt_of_lt_of_le hd (gerzonBound_ge_self 𝕜 hd)

lemma gerzonBound_sub_one_eq_card (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    gerzonBound 𝕜 d - 1 =
      if Module.finrank ℝ 𝕜 = 2 then
        (d - 1) + (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)).card +
          (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)).card
      else
        (d - 1) + (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)).card := by
  have hcard :
      (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)).card = d * (d - 1) / 2 := by
    have hbij :
        Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2) =
          (Finset.univ : Finset (Fin d)).biUnion fun c ↦
            (Finset.range c.1).attach.image fun r ↦
              (⟨r.1, lt_trans (Finset.mem_range.mp r.2) c.2⟩, c) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_attach, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · intro hrc
        refine ⟨c, ⟨r.1, Finset.mem_range.mpr hrc⟩, rfl, rfl⟩
      · rintro ⟨c', ⟨k, hk⟩, h1, h2⟩
        have hc : c = c' := Fin.ext h2.symm
        subst hc
        have hr : (⟨k, lt_trans (Finset.mem_range.mp hk) c.2⟩ : Fin d) = r := Fin.ext h1
        rw [← hr]
        exact Finset.mem_range.mp hk
    rw [hbij, Finset.card_biUnion]
    · calc ∑ c ∈ (Finset.univ : Finset (Fin d)),
              ((Finset.range c.1).attach.image fun r ↦
                ((⟨r.1, lt_trans (Finset.mem_range.mp r.2) c.2⟩ : Fin d), c)).card
          = ∑ c : Fin d, c.1 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hinj_row : Function.Injective
                (fun r : {x // x ∈ Finset.range c.1} ↦
                  ((⟨r.1, lt_trans (Finset.mem_range.mp r.2) c.2⟩ : Fin d), c)) := by
              intro a b h
              exact Subtype.ext (congrArg Fin.val (Prod.mk.inj h).1)
            simp only [Finset.card_image_of_injective _ hinj_row, Finset.card_attach,
              Finset.card_range]
        _ = d * (d - 1) / 2 := by
            clear hd hbij
            induction d with
            | zero => simp
            | succ k ih =>
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
              rw [ih]
              have hquad : (k + 1) * k = k * (k - 1) + 2 * k := by
                cases k with
                | zero => simp
                | succ m => simp only [Nat.add_sub_cancel]; ring
              omega
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h2⟩ := hp₂
      exact hne (Prod.mk.inj h2).2.symm
  rw [hcard]
  unfold gerzonBound
  split_ifs
  · have h2 : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
      have heven : Even (d * (d - 1)) := Nat.even_mul_pred_self d
      obtain ⟨k, hk⟩ := heven
      omega
    have hsq : d ^ 2 = d + d * (d - 1) := by
      cases d with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  · have h1 : d * (d + 1) = 2 * d + d * (d - 1) := by
      cases d with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have heven : Even (d * (d - 1)) := Nat.even_mul_pred_self d
    obtain ⟨k, hk⟩ := heven
    omega

lemma cast_gerzonBound_sub_one (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    ((gerzonBound 𝕜 d - 1 : ℕ) : ℝ) = ((d : ℝ) - 1) * (m * (d : ℝ) + 1) := by
  intro m
  have h1 : 1 ≤ gerzonBound 𝕜 d := gerzonBound_pos 𝕜 hd
  rw [Nat.cast_sub h1, Nat.cast_one]
  unfold gerzonBound
  rcases finrank_real_rclike_cases 𝕜 with hfr | hfr
  · simp only [hfr, m, Nat.cast_one]
    norm_num
    have heven : Even (d * (d + 1)) := Nat.even_mul_succ_self d
    obtain ⟨k, hk⟩ := heven
    have hcast : ((d * (d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
      have : d * (d + 1) / 2 = k := by omega
      rw [this]
      have hk' : ((d * (d + 1) : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at hk'
      linarith
    rw [hcast]
    ring
  · simp only [hfr, ite_true, m, Nat.cast_ofNat, Nat.cast_pow]
    ring

end GerzonBound

section TracelessHermitian

/-- Real subspace of traceless Hermitian `d × d` matrices in `EuclideanSpace 𝕜 (Fin d × Fin d)`. -/
def tracelessHermitianSubmodule (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Submodule ℝ (EuclideanSpace 𝕜 (Fin d × Fin d)) where
  carrier := { A | (∀ r c, star (A (r, c)) = A (c, r)) ∧ ∑ r : Fin d, A (r, r) = 0 }
  add_mem' {A B} hA hB := ⟨fun r c ↦ by simp [hA.1 r c, hB.1 r c], by
    simp [Finset.sum_add_distrib, hA.2, hB.2]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  smul_mem' c {A} hA := ⟨fun r c' ↦ by
    simp [RCLike.real_smul_eq_coe_mul, hA.1 r c'], by
    simp [RCLike.real_smul_eq_coe_mul, ← Finset.mul_sum, hA.2]⟩

lemma finrank_tracelessHermitianSubmodule_le (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (tracelessHermitianSubmodule 𝕜 d) ≤ gerzonBound 𝕜 d - 1 := by
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2
  have hcard_eq := gerzonBound_sub_one_eq_card 𝕜 hd
  by_cases hfr : Module.finrank ℝ 𝕜 = 2
  · let φ : tracelessHermitianSubmodule 𝕜 d →ₗ[ℝ]
        (Fin (d - 1) → ℝ) × (U → ℝ) × (U → ℝ) :=
      { toFun A :=
          (fun i ↦ RCLike.re (A.1 (⟨i.1, by omega⟩, ⟨i.1, by omega⟩)),
           fun u ↦ RCLike.re (A.1 (u.1.1, u.1.2)),
           fun u ↦ RCLike.im (A.1 (u.1.1, u.1.2)))
        map_add' A B := by ext <;> simp
        map_smul' c A := by
          ext <;> simp [RCLike.real_smul_eq_coe_mul] }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro A hA
      rw [LinearMap.mem_ker] at hA
      have hdiag_lt : ∀ i : Fin (d - 1),
          RCLike.re (A.1 (⟨i.1, by omega⟩, ⟨i.1, by omega⟩)) = 0 :=
        fun i ↦ congrFun (Prod.mk.inj hA).1 i
      have hre_up : ∀ u : U, RCLike.re (A.1 (u.1.1, u.1.2)) = 0 :=
        fun u ↦ congrFun (Prod.mk.inj (Prod.mk.inj hA).2).1 u
      have him_up : ∀ u : U, RCLike.im (A.1 (u.1.1, u.1.2)) = 0 :=
        fun u ↦ congrFun (Prod.mk.inj (Prod.mk.inj hA).2).2 u
      have hup_zero : ∀ r c : Fin d, r < c → A.1 (r, c) = 0 := by
        intro r c hrc
        let u : U := ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩⟩
        rw [← RCLike.re_add_im (A.1 (r, c)), hre_up u, him_up u]
        simp
      have hdiag_zero_lt : ∀ r : Fin d, r.1 < d - 1 → A.1 (r, r) = 0 := by
        intro r hr
        have hherm := congrArg RCLike.im (A.2.1 r r)
        simp only [RCLike.star_def, RCLike.conj_im] at hherm
        have him0 : RCLike.im (A.1 (r, r)) = 0 := by linarith
        have hre0 : RCLike.re (A.1 (r, r)) = 0 := hdiag_lt ⟨r.1, hr⟩
        rw [← RCLike.re_add_im (A.1 (r, r)), hre0, him0]
        simp
      have hdiag_all : ∀ r : Fin d, A.1 (r, r) = 0 := by
        intro r
        by_cases hr : r.1 < d - 1
        · exact hdiag_zero_lt r hr
        · have hr2 : r.1 < d := r.2
          have hr_eq : r = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hr_eq]
          have hsum0 := A.2.2
          have hsplit : ∑ i : Fin d, A.1 (i, i) =
              A.1 (⟨d - 1, by omega⟩, ⟨d - 1, by omega⟩) +
                ∑ i ∈ Finset.univ.erase ⟨d - 1, by omega⟩, A.1 (i, i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
          rw [hsplit] at hsum0
          have hrest : ∑ i ∈ Finset.univ.erase ⟨d - 1, by omega⟩, A.1 (i, i) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ hdiag_zero_lt i ?_
            have hne : i ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hi2 : i.1 < d := i.2
            have hne_val : i.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h)
            omega
          rw [hrest, add_zero] at hsum0
          exact hsum0
      ext ⟨r, c⟩
      rcases lt_trichotomy r c with hlt | rfl | hgt
      · exact hup_zero r c hlt
      · exact hdiag_all r
      · rw [← A.2.1 c r, hup_zero c r hgt, star_zero]; rfl
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
    rw [hcard_eq]
    split_ifs
    linarith
  · have hfr1 : Module.finrank ℝ 𝕜 = 1 := by
      rcases finrank_real_rclike_cases 𝕜 with h1 | h2
      · exact h1
      · exact absurd h2 hfr
    have hI : (RCLike.I : 𝕜) = 0 := by
      by_contra hI0
      have himI : RCLike.im (RCLike.I : 𝕜) ≠ 0 := by
        intro him0
        apply hI0
        rw [← RCLike.re_add_im (RCLike.I : 𝕜), RCLike.I_re, him0]
        simp
      have hli : LinearIndependent ℝ ![(1 : 𝕜), RCLike.I] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.real_smul_eq_coe_mul, mul_one] at hg
        have hre := congrArg RCLike.re hg
        have him := congrArg RCLike.im hg
        simp only [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re, mul_zero,
          RCLike.ofReal_im, zero_mul, sub_self, add_zero, map_zero, RCLike.mul_im,
          zero_add] at hre him
        have hg1 : g 1 = 0 := (mul_eq_zero.mp him).resolve_right himI
        intro i
        fin_cases i <;> simp [hre, hg1]
      have hspan : Submodule.span ℝ (Set.range ![(1 : 𝕜), RCLike.I]) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![RCLike.re z, RCLike.im z], ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.real_smul_eq_coe_mul, mul_one]
        exact RCLike.re_add_im z
      have h2 : Module.finrank ℝ 𝕜 = 2 := by
        rw [← finrank_top ℝ 𝕜, ← hspan, finrank_span_eq_card hli]
        simp
      omega
    let φ : tracelessHermitianSubmodule 𝕜 d →ₗ[ℝ] (Fin (d - 1) → ℝ) × (U → ℝ) :=
      { toFun A :=
          (fun i ↦ RCLike.re (A.1 (⟨i.1, by omega⟩, ⟨i.1, by omega⟩)),
           fun u ↦ RCLike.re (A.1 (u.1.1, u.1.2)))
        map_add' A B := by ext <;> simp
        map_smul' c A := by
          ext <;> simp [RCLike.real_smul_eq_coe_mul] }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro A hA
      rw [LinearMap.mem_ker] at hA
      have hdiag_lt : ∀ i : Fin (d - 1),
          RCLike.re (A.1 (⟨i.1, by omega⟩, ⟨i.1, by omega⟩)) = 0 :=
        fun i ↦ congrFun (Prod.mk.inj hA).1 i
      have hre_up : ∀ u : U, RCLike.re (A.1 (u.1.1, u.1.2)) = 0 :=
        fun u ↦ congrFun (Prod.mk.inj hA).2 u
      have hup_zero : ∀ r c : Fin d, r < c → A.1 (r, c) = 0 := by
        intro r c hrc
        let u : U := ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩⟩
        rw [← RCLike.re_add_im (A.1 (r, c)), hre_up u, hI]
        simp
      have hdiag_zero_lt : ∀ r : Fin d, r.1 < d - 1 → A.1 (r, r) = 0 := by
        intro r hr
        rw [← RCLike.re_add_im (A.1 (r, r)), hdiag_lt ⟨r.1, hr⟩, hI]
        simp
      have hdiag_all : ∀ r : Fin d, A.1 (r, r) = 0 := by
        intro r
        by_cases hr : r.1 < d - 1
        · exact hdiag_zero_lt r hr
        · have hr2 : r.1 < d := r.2
          have hr_eq : r = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hr_eq]
          have hsum0 := A.2.2
          have hsplit : ∑ i : Fin d, A.1 (i, i) =
              A.1 (⟨d - 1, by omega⟩, ⟨d - 1, by omega⟩) +
                ∑ i ∈ Finset.univ.erase ⟨d - 1, by omega⟩, A.1 (i, i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
          rw [hsplit] at hsum0
          have hrest : ∑ i ∈ Finset.univ.erase ⟨d - 1, by omega⟩, A.1 (i, i) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ hdiag_zero_lt i ?_
            have hne : i ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hi2 : i.1 < d := i.2
            have hne_val : i.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h)
            omega
          rw [hrest, add_zero] at hsum0
          exact hsum0
      ext ⟨r, c⟩
      rcases lt_trichotomy r c with hlt | rfl | hgt
      · exact hup_zero r c hlt
      · exact hdiag_all r
      · rw [← A.2.1 c r, hup_zero c r hgt, star_zero]; rfl
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
    rw [hcard_eq]
    split_ifs
    linarith

/-- Traceless rank-1 projection `v v^* - (1 / d) I_d` in `tracelessHermitianSubmodule 𝕜 d`
associated to a unit vector `v : EuclideanSpace 𝕜 (Fin d)`. -/
def tracelessRankOne {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace 𝕜 (Fin d)) (hv : ‖v‖ = 1) :
    tracelessHermitianSubmodule 𝕜 d where
  val := WithLp.toLp 2 fun p : Fin d × Fin d ↦
    v p.1 * star (v p.2) - if p.1 = p.2 then ((1 / (d : ℝ) : ℝ) : 𝕜) else 0
  property := by
    refine ⟨fun r c ↦ ?_, ?_⟩
    · simp only [star_sub, star_mul, star_star, mul_comm]
      split_ifs with h1 h2 h2
      · simp [RCLike.star_def]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnorm_sum : ∑ r : Fin d, v r * star (v r) = 1 := by
        have h1 : ‖v‖ ^ 2 = ∑ r : Fin d, ‖v r‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [hv, one_pow] at h1
        have hcast : ((∑ r : Fin d, ‖v r‖ ^ 2 : ℝ) : 𝕜) = 1 := by exact_mod_cast h1.symm
        simpa [RCLike.mul_conj] using hcast
      have hd_ne : d ≠ 0 := by omega
      have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
      rw [hnorm_sum, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast,
        one_div, mul_inv_cancel₀ hd0, sub_self]

lemma inner_tracelessRankOne {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d)
    {u v : EuclideanSpace 𝕜 (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪tracelessRankOne hd u hu, tracelessRankOne hd v hv⟫_ℝ =
      ‖⟪u, v⟫_𝕜‖ ^ 2 - 1 / (d : ℝ) := by
  have hd_ne : d ≠ 0 := by omega
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd_ne
  have hu_sum : ∑ r : Fin d, ‖u r‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_eq u
    rw [hu, eq_comm,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one] at h1
    linarith
  have hv_sum : ∑ r : Fin d, ‖v r‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_eq v
    rw [hv, eq_comm,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one] at h1
    linarith
  have hinner : ⟪u, v⟫_𝕜 = ∑ r : Fin d, star (u r) * v r := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  change ⟪(tracelessRankOne hd u hu).1, (tracelessRankOne hd v hv).1⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  dsimp only [tracelessRankOne]
  have hterm : ∀ r c : Fin d,
      ⟪u r * star (u c) - if r = c then ((1 / (d : ℝ) : ℝ) : 𝕜) else 0,
        v r * star (v c) - if r = c then ((1 / (d : ℝ) : ℝ) : 𝕜) else 0⟫_ℝ =
      RCLike.re ((star (u r) * v r) * star (star (u c) * v c)) -
        (if r = c then (1 / (d : ℝ)) * (‖u r‖ ^ 2 + ‖v r‖ ^ 2 - 1 / (d : ℝ)) else 0) := by
    intro r c
    change RCLike.re ((v r * star (v c) - if r = c then ((1 / (d : ℝ) : ℝ) : 𝕜) else 0) *
      star (u r * star (u c) - if r = c then ((1 / (d : ℝ) : ℝ) : 𝕜) else 0)) = _
    rw [star_sub, star_mul, star_star]
    by_cases hrc : r = c
    · subst hrc
      have hstar_ofReal : star (((1 / (d : ℝ) : ℝ) : 𝕜)) = ((1 / (d : ℝ) : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_ofReal]
      simp only [↓reduceIte, hstar_ofReal]
      have hmul :
          (v r * star (v r) - ((1 / (d : ℝ) : ℝ) : 𝕜)) *
            (u r * star (u r) - ((1 / (d : ℝ) : ℝ) : 𝕜)) =
          (star (u r) * v r) * star (star (u r) * v r) -
            ((1 / (d : ℝ) : ℝ) : 𝕜) * (u r * star (u r) + v r * star (v r) -
              ((1 / (d : ℝ) : ℝ) : 𝕜)) := by
        simp only [star_mul, star_star]
        ring
      rw [hmul, map_sub, RCLike.re_ofReal_mul, map_sub, map_add, RCLike.ofReal_re]
      simp only [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    · simp only [hrc, ↓reduceIte, star_zero, sub_zero]
      have hmul :
          (v r * star (v c)) * (u c * star (u r)) =
            (star (u r) * v r) * star (star (u c) * v c) := by
        simp only [star_mul, star_star]
        ring
      rw [hmul]
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ hterm r c]
  simp only [Finset.sum_sub_distrib]
  have hmain :
      ∑ r : Fin d, ∑ c : Fin d, RCLike.re ((star (u r) * v r) * star (star (u c) * v c)) =
        ‖⟪u, v⟫_𝕜‖ ^ 2 := by
    have hfac :
        (∑ r : Fin d, ∑ c : Fin d, (star (u r) * v r) * star (star (u c) * v c)) =
          ⟪u, v⟫_𝕜 * star ⟪u, v⟫_𝕜 := by
      rw [hinner, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
    have hre := congrArg RCLike.re hfac
    rw [map_sum] at hre
    simp_rw [map_sum] at hre
    rw [hre, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hdiag :
      ∑ r : Fin d, ∑ c : Fin d,
          (if r = c then (1 / (d : ℝ)) * (‖u r‖ ^ 2 + ‖v r‖ ^ 2 - 1 / (d : ℝ)) else 0) =
        1 / (d : ℝ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hu_sum, hv_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd0]
    ring
  rw [hmain, hdiag]

end TracelessHermitian

section RankinAndOrthoplex

/-- **Rankin's obtuse-angle simplex lemma**: in a real inner product space `V` of dimension
`≤ k`, any family `x : Fin n → V` with pairwise strictly negative inner products
`⟪x j, x l⟫_ℝ < 0` (`j ≠ l`) satisfies `n ≤ k + 1`. -/
lemma rankin_obtuse_simplex_card_le :
    ∀ (k : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (_ : Module.finrank ℝ V ≤ k) {n : ℕ} {x : Fin n → V}
      (_ : ∀ j l : Fin n, j ≠ l → ⟪x j, x l⟫_ℝ < 0), n ≤ k + 1
  | 0, V, _, _, _, hdim, n, x, hneg => by
    by_contra hgt
    have hn2 : 2 ≤ n := by omega
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hdim)
    have h0 : x ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
    have hlt := hneg ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    rw [h0, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  | k + 1, V, _, _, _, hdim, n, x, hneg => by
    by_cases hn1 : n ≤ 1
    · omega
    · have hn2 : 2 ≤ n := by omega
      let x₀ : V := x ⟨0, by omega⟩
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        have hlt := hneg ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        dsimp only [x₀] at h0
        rw [h0, inner_zero_left] at hlt
        exact lt_irrefl 0 hlt
      let L : Submodule ℝ V := Submodule.span ℝ ({x₀} : Set V)
      have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hx₀_ne
      have horth_dim : Module.finrank ℝ Lᗮ ≤ k := by
        have hadd := Submodule.finrank_add_finrank_orthogonal L
        omega
      let y : Fin (n - 1) → Lᗮ := fun i ↦
        ⟨x ⟨i.1 + 1, by omega⟩ - (⟪x ⟨i.1 + 1, by omega⟩, x₀⟫_ℝ / ‖x₀‖ ^ 2) • x₀, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          have hnorm0 : ‖x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀_ne)
          field_simp [hnorm0]
          ring⟩
      have hy_neg : ∀ j l : Fin (n - 1), j ≠ l → ⟪y j, y l⟫_ℝ < 0 := by
        intro j l hjl
        have hjl' : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ ⟨l.1 + 1, by omega⟩ := by
          intro heq
          apply hjl
          ext
          have hv : j.1 + 1 = l.1 + 1 := congrArg Fin.val heq
          omega
        have hj0 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        have hl0 : (⟨l.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        have h_orig : ⟪x ⟨j.1 + 1, by omega⟩, x ⟨l.1 + 1, by omega⟩⟫_ℝ < 0 := hneg _ _ hjl'
        have hj_x₀ : ⟪x ⟨j.1 + 1, by omega⟩, x₀⟫_ℝ < 0 := hneg _ _ hj0
        have hl_x₀ : ⟪x ⟨l.1 + 1, by omega⟩, x₀⟫_ℝ < 0 := hneg _ _ hl0
        have hinner_eq :
            ⟪y j, y l⟫_ℝ =
              ⟪x ⟨j.1 + 1, by omega⟩, x ⟨l.1 + 1, by omega⟩⟫_ℝ -
                (⟪x ⟨j.1 + 1, by omega⟩, x₀⟫_ℝ * ⟪x ⟨l.1 + 1, by omega⟩, x₀⟫_ℝ) / ‖x₀‖ ^ 2 := by
          change ⟪(y j : V), (y l : V)⟫_ℝ = _
          dsimp only [y]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            real_inner_comm x₀ (x ⟨l.1 + 1, by omega⟩)]
          have hnorm0 : ‖x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀_ne)
          field_simp [hnorm0]
          ring
        rw [hinner_eq]
        have hprod_pos :
            0 < (⟪x ⟨j.1 + 1, by omega⟩, x₀⟫_ℝ * ⟪x ⟨l.1 + 1, by omega⟩, x₀⟫_ℝ) / ‖x₀‖ ^ 2 :=
          div_pos (mul_pos_of_neg_of_neg hj_x₀ hl_x₀)
            (sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne))
        linarith
      have hrec := rankin_obtuse_simplex_card_le k horth_dim hy_neg
      omega

/-- **Orthoplex / Rankin bound** (Theorem 2.19(ii),
`CONTINUOUS.tex:540-543`): for any `n > 𝒵(d, 𝕜)` unit vectors `τ₁, ..., τₙ` in `𝕜^d` (`d ≥ 1`),
`1 / √d ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`. -/
theorem orthoplex_rankin_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : 1 ≤ d)
    (hn : gerzonBound 𝕜 d < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hnorm : ∀ j, ‖τ j‖ = 1) :
    (1 : ℝ) / Real.sqrt (d : ℝ) ≤
      (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty (by
        have := gerzonBound_ge_self 𝕜 hd; omega))
        (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) := by
  have hn2 : 2 ≤ n := by
    have := gerzonBound_ge_self 𝕜 hd
    omega
  set M : ℝ := (offDiagFinPairs n).sup' (offDiagFinPairs_nonempty hn2)
    (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
  by_contra hlt
  push Not at hlt
  have hM_nn : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := offDiagFinPairs_nonempty hn2
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) hp₀)
  let X : Fin n → tracelessHermitianSubmodule 𝕜 d := fun j ↦ tracelessRankOne hd (τ j) (hnorm j)
  have hX_neg : ∀ j l : Fin n, j ≠ l → ⟪X j, X l⟫_ℝ < 0 := by
    intro j l hjl
    rw [inner_tracelessRankOne hd (hnorm j) (hnorm l)]
    have hleM : ‖⟪τ j, τ l⟫_𝕜‖ ≤ M :=
      Finset.le_sup' (f := fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, l), hjl⟩)
    have hsq_lt : ‖⟪τ j, τ l⟫_𝕜‖ ^ 2 < 1 / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      calc ‖⟪τ j, τ l⟫_𝕜‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hleM 2
        _ < ((1 : ℝ) / Real.sqrt (d : ℝ)) ^ 2 :=
            pow_lt_pow_left₀ hlt hM_nn (by decide)
        _ = 1 / (d : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
    linarith
  have hdim := finrank_tracelessHermitianSubmodule_le 𝕜 hd
  have hcard := rankin_obtuse_simplex_card_le (gerzonBound 𝕜 d - 1) hdim hX_neg
  have hgerz_pos := gerzonBound_pos 𝕜 hd
  omega

end RankinAndOrthoplex

section Levenstein

/-- Real first-order Welch sum bound on any finite-dimensional real inner product space `V`:
`(∑ j, ‖x j‖ ^ 2) ^ 2 ≤ finrank ℝ V * ∑ j, ∑ k, ⟪x j, x k⟫_ℝ ^ 2`. -/
lemma real_welch_gram_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (x : Fin n → V) :
    (∑ j : Fin n, ‖x j‖ ^ 2) ^ 2 ≤
      (Module.finrank ℝ V : ℝ) * ∑ j : Fin n, ∑ k : Fin n, ⟪x j, x k⟫_ℝ ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  have hnorm_sum : ∑ j : Fin n, ‖x j‖ ^ 2 = ∑ r, ∑ j : Fin n, ⟪b r, x j⟫_ℝ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := b.sum_sq_norm_inner_right (x j)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  have hgram_sum :
      ∑ j : Fin n, ∑ k : Fin n, ⟪x j, x k⟫_ℝ ^ 2 =
        ∑ r, ∑ s, (∑ j : Fin n, ⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) ^ 2 := by
    have hinner_jk : ∀ j k : Fin n,
        ⟪x j, x k⟫_ℝ = ∑ r, ⟪b r, x j⟫_ℝ * ⟪b r, x k⟫_ℝ := by
      intro j k
      conv_lhs => rw [← b.sum_repr (x j)]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, b.repr_apply_apply]
    simp_rw [hinner_jk, sq]
    calc ∑ j : Fin n, ∑ k : Fin n,
            (∑ r, ⟪b r, x j⟫_ℝ * ⟪b r, x k⟫_ℝ) * (∑ s, ⟪b s, x j⟫_ℝ * ⟪b s, x k⟫_ℝ)
        = ∑ j : Fin n, ∑ k : Fin n, ∑ r, ∑ s,
            (⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) * (⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ j : Fin n, ∑ r, ∑ k : Fin n, ∑ s,
            (⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) * (⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ j : Fin n, ∑ k : Fin n, ∑ s,
            (⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) * (⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) :=
          Finset.sum_comm
      _ = ∑ r, ∑ j : Fin n, ∑ s, ∑ k : Fin n,
            (⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) * (⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ j : Fin n, ∑ k : Fin n,
            (⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) * (⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ s, (∑ j : Fin n, ⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) *
            (∑ k : Fin n, ⟪b r, x k⟫_ℝ * ⟪b s, x k⟫_ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hdiag_le :
      ∑ r, (∑ j : Fin n, ⟪b r, x j⟫_ℝ ^ 2) ^ 2 ≤
        ∑ r, ∑ s, (∑ j : Fin n, ⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 := Finset.single_le_sum
      (f := fun s ↦ (∑ j : Fin n, ⟪b r, x j⟫_ℝ * ⟪b s, x j⟫_ℝ) ^ 2)
      (fun s _ ↦ sq_nonneg _) (Finset.mem_univ r)
    simpa only [sq] using h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (Module.finrank ℝ V) ↦ (1 : ℝ))
    (fun r ↦ ∑ j : Fin n, ⟪b r, x j⟫_ℝ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [hnorm_sum, hgram_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _))

end Levenstein

end Papers.arxiv_2109_09296
