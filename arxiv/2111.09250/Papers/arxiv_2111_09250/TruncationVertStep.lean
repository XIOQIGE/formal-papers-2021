module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TruncationSlices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Truncation Step Assembly (`psdness.tex` §6.7, `augTVert`)

Assembles the depth-`j` (`0 ≤ j ≤ 2 d`) vertex-truncation error bound on top of `TruncationSlices`:

- `chainSlice`, `sparseChainSlice`, `chainSlice_eq_sparseChainSlice`,
  `sparseChainSlice_frob_bound`: conditioned chain slices indexed by `(r_C, r'_C)` with
  exponential Frobenius decay `B_v^{-max(r_C, r'_C)}`.
- `sparseAugTVertSum`, `augTVert_sum_eq_sparse`, `sparseAugTVertSum_bound`: exact slice
  factorization of `∑_{j=0}^{2 d} (-1)^{j+1} • augTVert j` on locally `7`-sparse graphs and
  simultaneous Markov operator-norm bound with failure probability `< ε`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Chain Slices, Conditioning, and Frobenius Bound -/

/-- Unconditioned depth-`j` chain slice indexed by `(properVertsList L, properVertsList R)`. -/
@[expose] noncomputable def chainSlice (n d D_V C j r_C r'_C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ c₀ ∈ (validMidIntChainsSk n d D_V C j).filter (fun c₀ ↦
      properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C),
    augChainMat n d k p ω c₀.1 c₀.2

/-- Sum formula for `chainSlice`. -/
theorem chainSlice_eq (n d D_V C j r_C r'_C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    chainSlice n d D_V C j r_C r'_C k p ω =
      ∑ c₀ ∈ (validMidIntChainsSk n d D_V C j).filter (fun c₀ ↦
          properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C),
        augChainMat n d k p ω c₀.1 c₀.2 := by
  classical
  unfold chainSlice
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sparse conditioned depth-`j` chain slice indexed by `(properVertsList L, properVertsList R)`. -/
@[expose] noncomputable def sparseChainSlice (n d D_V C j r_C r'_C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C j).filter (fun c₀ ↦
      properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C),
    sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2

/-- Helper: `properVertsList` depends only on the list of `Ribbon.vab`. -/
private lemma properVertsList_eq_of_vab_eq {n : ℕ} :
    ∀ (L₁ L₂ : List (Ribbon n)), L₁.map Ribbon.vab = L₂.map Ribbon.vab →
      properVertsList L₁ = properVertsList L₂ := by
  have hwith : ∀ (xs : List (Ribbon n)) (x y : Ribbon n) (ys : List (Ribbon n)),
      x.vab = y.vab → xs.map Ribbon.vab = ys.map Ribbon.vab →
      properVertsWith x xs = properVertsWith y ys := by
    intro xs; induction xs with
    | nil =>
      intro x y ys hxy h
      cases ys with
      | nil =>
        have hV : x.V = y.V := congrArg Prod.fst hxy
        simp only [properVertsWith_nil, hV]
      | cons _ _ => simp at h
    | cons x' xs' ih =>
      intro x y ys hxy h
      cases ys with
      | nil => simp at h
      | cons y' ys' =>
        simp only [List.map_cons, List.cons.injEq] at h
        have hV : x.V = y.V := congrArg Prod.fst hxy
        have hB : x.B = y.B := congrArg (fun z ↦ z.2.2) hxy
        simp only [properVertsWith_cons, hV, hB, ih x' y' ys' h.1 h.2]
  intro L₁ L₂ h
  cases L₁ with
  | nil => cases L₂ <;> simp_all
  | cons x xs =>
    cases L₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact hwith xs x y ys h.1 h.2

/-- On any locally `7`-sparse graph `ω`, `chainSlice = sparseChainSlice`. -/
theorem chainSlice_eq_sparseChainSlice {n d D_V C j r_C r'_C : ℕ} {k p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    chainSlice n d D_V C j r_C r'_C k p ω = sparseChainSlice n d D_V C j r_C r'_C k p ω := by
  classical
  unfold chainSlice sparseChainSlice
  let P : List (Ribbon n × Ribbon n) × Ribbon n → Prop := fun c₀ ↦
    properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C
  have hP_vab : ∀ c₁ c₂ : List (Ribbon n × Ribbon n) × Ribbon n,
      chainVAB c₁.1 c₁.2 = chainVAB c₂.1 c₂.2 → (P c₁ ↔ P c₂) := by
    intro c₁ c₂ hvab
    have h1 := congrArg (fun x ↦ x.1.map Prod.fst) hvab
    have h2 := congrArg (fun x ↦ x.1.map Prod.snd) hvab
    simp only [chainVAB_eq, List.map_map, Function.comp_def] at h1 h2
    have hp1 := properVertsList_eq_of_vab_eq (c₁.1.map Prod.fst) (c₂.1.map Prod.fst)
      (by simpa [List.map_map, Function.comp_def] using h1)
    have hp2 := properVertsList_eq_of_vab_eq (c₁.1.map Prod.snd) (c₂.1.map Prod.snd)
      (by simpa [List.map_map, Function.comp_def] using h2)
    simp only [P, hp1, hp2]
  let vSks := ((validMidIntChainsSk n d D_V C j).filter P).image fun c₀ ↦ chainVAB c₀.1 c₀.2
  rw [← Finset.sum_fiberwise_of_maps_to (s := (validMidIntChainsSk n d D_V C j).filter P)
      (t := vSks) (g := fun c₀ ↦ chainVAB c₀.1 c₀.2) (fun c₀ hc₀ ↦ Finset.mem_image_of_mem _ hc₀),
    ← Finset.sum_fiberwise_of_maps_to (s := (sparseValidMidIntChainsSk n d D_V C j).filter P)
      (t := vSks) (g := fun c₀ ↦ chainVAB c₀.1 c₀.2) (fun c₀ hc₀ ↦ Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hc₀).1).1,
          (Finset.mem_filter.mp hc₀).2⟩))]
  refine Finset.sum_congr rfl fun vSk hvSk ↦ ?_
  obtain ⟨c_ref, hc_ref, hvEq⟩ := Finset.mem_image.mp hvSk
  have hPref : P c_ref := (Finset.mem_filter.mp hc_ref).2
  have h1 : ((validMidIntChainsSk n d D_V C j).filter P).filter
        (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) =
      (validMidIntChainsSk n d D_V C j).filter (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) := by
    ext c₀; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hv⟩ ↦ ⟨h, hv⟩,
      fun ⟨h, hv⟩ ↦ ⟨⟨h, (hP_vab c₀ c_ref (hv.trans hvEq.symm)).mpr hPref⟩, hv⟩⟩
  have h2 : ((sparseValidMidIntChainsSk n d D_V C j).filter P).filter
        (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) =
      (sparseValidMidIntChainsSk n d D_V C j).filter (fun c₀ ↦ chainVAB c₀.1 c₀.2 = vSk) := by
    ext c₀; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hv⟩ ↦ ⟨h, hv⟩,
      fun ⟨h, hv⟩ ↦ ⟨⟨h, (hP_vab c₀ c_ref (hv.trans hvEq.symm)).mpr hPref⟩, hv⟩⟩
  rw [h1, h2]
  exact (Finset.sum_congr (by ext c₀; simp) fun _ _ ↦ rfl).trans
    ((sum_chain_vab_eq_sparse (d := d) (C := C) (k := k) hp0 hp1 hsparse j vSk).trans
      (Finset.sum_congr (by ext c₀; simp) fun _ _ ↦ rfl))

/-- **Frobenius bound for `sparseChainSlice j r_C r'_C` (`1 ≤ j`)**:
`√(E[tr(C * Cᵀ)]) ≤ B_v^{-max(r_C, r'_C)} * (B_v * √(2 n))^d`. -/
theorem sparseChainSlice_frob_bound {n d D_V C j r_C r'_C : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hj : 1 ≤ j)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (sparseChainSlice n d D_V C j r_C r'_C k p ω *
        (sparseChainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) ≤
      B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by
  classical
  have hp1 : p < 1 := by linarith
  let P : List (Ribbon n × Ribbon n) × Ribbon n → Prop := fun c₀ ↦
    properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C
  have hP_inv : ∀ x₁ ∈ validChainItems n d D_V C j, ∀ x₂ ∈ validChainItems n d D_V C j,
      chainOrbitTuple j x₁ = chainOrbitTuple j x₂ → (P x₁.1 ↔ P x₂.1) := fun x₁ hx₁ x₂ hx₂ hO ↦ by
    have heq := properVertsList_eq_of_chainOrbitTuple_eq hx₁ hx₂ hO
    simp only [P, heq.1, heq.2]
  let O_sub := (chainFactorOrbits n d D_V C j).attach.filter fun O ↦
    ∃ x ∈ validChainItems n d D_V C j, chainOrbitTuple j x = O.1 ∧ P x.1
  let pairs := O_sub.sigma fun O ↦ (chainPermOrbits O).attach
  let wtTerm : (O : {O // O ∈ chainFactorOrbits n d D_V C j}) →
      {orb // orb ∈ chainPermOrbits O} → ℝ := fun O orb ↦
    let x₀ := chainPermOrbitRep orb
    let Pat := chainPermOrbitPattern orb
    ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
      (Fintype.card Pat.toAugShape.autGroup : ℝ)
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      sparseChainSlice n d D_V C j r_C r'_C k p ω =
        ∑ z ∈ pairs, wtTerm z.1 z.2 • (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω
      := fun ω ↦ by
    unfold sparseChainSlice
    rw [Finset.sum_sigma]
    have hEq := sum_sparseValidMidIntChainsSk_filter_eq_sum_patterns (n := n) (d := d)
      (D_V := D_V) (C := C) (j := j) k p ω P hP_inv
    rw [show (sparseValidMidIntChainsSk n d D_V C j).filter
        (fun c₀ ↦ properVertsList (c₀.1.map Prod.fst) = r_C ∧
          properVertsList (c₀.1.map Prod.snd) = r'_C) =
        @Finset.filter _ P (fun a ↦ Classical.propDecidable (P a))
          (sparseValidMidIntChainsSk n d D_V C j) from by
        ext c₀; simp only [Finset.mem_filter, P]]
    rw [hEq]
    refine Finset.sum_congr (by ext O; simp only [O_sub, Finset.mem_filter]) fun _ _ ↦ rfl
  have hsum_inv : ∑ z ∈ pairs, (patDenom z.1 z.2)⁻¹ ≤ 1 := by
    rw [Finset.sum_sigma]
    calc ∑ O ∈ O_sub, ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹
        ≤ ∑ O ∈ (chainFactorOrbits n d D_V C j).attach,
            ∑ orb ∈ (chainPermOrbits O).attach, (patDenom O orb)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun O _ ↦ Finset.mem_attach _ O)
            fun O _ _ ↦ Finset.sum_nonneg fun orb _ ↦
              inv_nonneg.mpr (patDenom_pos hd hDV (by omega) O orb).le
      _ ≤ 1 := sum_inv_patDenom_le_one hd hDV hC
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    pairs (fun z ω ↦ wtTerm z.1 z.2 •
      (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)
  have htr_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (sparseChainSlice n d D_V C j r_C r'_C k p ω *
          (sparseChainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) =
      ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
        Matrix.trace ((∑ z ∈ pairs, wtTerm z.1 z.2 •
            (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
          (∑ z ∈ pairs, wtTerm z.1 z.2 •
            (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ) := by
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun ω _ ↦ by dsimp only; rw [hcollapse ω]
  rw [htr_eq]
  set B := B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d
  have hsum_le : ∑ z ∈ pairs, Real.sqrt (∑ ω : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight p ω *
          Matrix.trace ((wtTerm z.1 z.2 •
              (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
            (wtTerm z.1 z.2 •
              (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ)) ≤ B := by
    have hterm : ∀ z ∈ pairs, Real.sqrt (∑ ω : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace ((wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
              (wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ)) ≤
        B * (patDenom z.1 z.2)⁻¹ := fun z hz ↦ by
      have havg : ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace ((wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω) *
              (wtTerm z.1 z.2 •
                (chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ) =
          (wtTerm z.1 z.2) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω *
              ((chainPermOrbitPattern z.2).toAugShape.subGraphMatrix n d p ω)ᵀ)) := by
        unfold Cslib.BitString.bernoulliAverage
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, sq]; ring
      rw [havg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have hsingle := intersection_any_pattern_frob_single hn hd hDV hC hj hp0 hp12 hnp_ge1 hk
        hBv_ge1 h8 hMm_ge1 hMm h8_sqrt hdecay z.1 z.2
      obtain ⟨x_ref, hx_ref, hO_ref, hr1_ref, hr2_ref⟩ :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).2
      have hx₀p := chainPermOrbitRep_props z.2
      have heq_pv := properVertsList_eq_of_chainOrbitTuple_eq hx₀p.2.1 hx_ref
        (hx₀p.2.2.1.trans hO_ref.symm)
      have htele := properVertsList_le_chainVertexExcessSum (mem_validChainItems.mp hx₀p.2.1).1
      have hmax_le : ((max r_C r'_C : ℕ) : ℝ) ≤
          chainVertexExcessSum (chainPermOrbitRep z.2).1.1 (chainPermOrbitRep z.2).1.2 +
            (d : ℝ) := by
        rw [Nat.cast_max]; exact max_le (by rw [← hr1_ref, ← heq_pv.1]; exact htele.1)
          (by rw [← hr2_ref, ← heq_pv.2]; exact htele.2)
      have hBv_le : B_v ^ (-chainVertexExcessSum (chainPermOrbitRep z.2).1.1
              (chainPermOrbitRep z.2).1.2) ≤
          B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * B_v ^ d := by
        rw [← Real.rpow_natCast B_v d, ← Real.rpow_add (by linarith : 0 < B_v)]
        exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith)
      refine hsingle.trans ?_
      dsimp only [B]
      rw [mul_pow]
      calc B_v ^ (-chainVertexExcessSum (chainPermOrbitRep z.2).1.1
              (chainPermOrbitRep z.2).1.2) * (Real.sqrt (2 * (n : ℝ))) ^ d *
            (patDenom z.1 z.2)⁻¹
          ≤ (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * B_v ^ d) * (Real.sqrt (2 * (n : ℝ))) ^ d *
            (patDenom z.1 z.2)⁻¹ := by
            have hden_nn : 0 ≤ (patDenom z.1 z.2)⁻¹ :=
              inv_nonneg.mpr (patDenom_pos hd hDV (by omega) z.1 z.2).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBv_le (by positivity)) hden_nn
        _ = _ := by ring
    calc _ ≤ ∑ z ∈ pairs, B * (patDenom z.1 z.2)⁻¹ := Finset.sum_le_sum hterm
      _ = B * ∑ z ∈ pairs, (patDenom z.1 z.2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = B := mul_one B
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hfrob2.trans ?_⟩
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2

/-! ### Factorization of `∑ augTVert j` and Simultaneous Markov Bound -/

/-- Helper: `augChainMat c₀.1 c₀.2` is supported on `I = (chainRibbon c₀.1 c₀.2).A`,
`J = (chainRibbon c₀.1 c₀.2).B`. -/
private lemma augChainMat_apply_eq_zero_of_ne {n d D_V C : ℕ} {k p : ℝ} (ω : NonDiagEdge n → Bool) :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      ∀ (I J : SubsetsLe n d),
        I.1 ≠ (chainRibbon ps T₀).A ∨ J.1 ≠ (chainRibbon ps T₀).B →
        augChainMat n d k p ω ps T₀ I J = 0
  | 0, _, T₀, ⟨rfl, hT₀, _⟩, I, J, hne => by
      classical
      have hT₀sk := (Finset.mem_filter.mp hT₀).2.2
      simp only [augChainMat_nil, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hR).2.1
      have hA : R.A = T₀.A := congrArg Ribbon.A hsk
      have hB : R.B = T₀.B := congrArg Ribbon.B hsk
      have h0 : R.subMatrix d p ω I J = 0 := by
        simp only [AugRibbon.subMatrix_apply, hA, hB]
        exact ite_eq_right fun h ↦ hne.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2)
      rw [h0, mul_zero]
  | j + 1, _, T₀, ⟨G₀, G'₀, rest₀, rfl, _, _, _, _, _, _, _, _⟩, I, J, hne => by
      simp only [augChainMat_cons,
        chainRibbon_cons_A, chainRibbon_cons_B] at hne ⊢
      rcases hne with hI | hJ
      · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun K _ ↦ ?_
        have h1 : (∑ K' : SubsetsLe n d,
              ((AugRibbon.mFactor p G₀ * ribbonCoeff k p G₀) *
                (augLeftOfMid G₀).subMatrix d p ω I K') *
              augChainMat n d k p ω rest₀ T₀ K' K) = 0 := by
          refine Finset.sum_eq_zero fun K' _ ↦ ?_
          have h0 : (augLeftOfMid G₀).subMatrix d p ω I K' = 0 := by
            simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
              augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
            exact ite_eq_right fun h ↦ hI h.1
          rw [h0, mul_zero, zero_mul]
        rw [h1, zero_mul]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun K _ ↦ ?_
        have h0 : (augLeftOfMid G'₀).subMatrix d p ω J K = 0 := by
          simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
            augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
          exact ite_eq_right fun h ↦ hJ h.1
        rw [h0, mul_zero, mul_zero]

/-- Sparse conditioned version of `∑_{j=0}^{2d} (-1)^{j+1} • augTVert j`, factored by slice
indices `(r₁, r₂, r_C, r'_C)`. -/
@[expose] noncomputable def sparseAugTVertSum (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  let badIdx := (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
    (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
      D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2)
  exact ∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) •
    ∑ t ∈ badIdx,
      sparseLeftSlice n d D_V t.1.1 k p ω *
        sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω *
        (sparseLeftSlice n d D_V t.1.2 k p ω)ᵀ

/-- Helper: triple-sum matrix multiplication factorization. -/
private lemma mat_sum_triple_mul {n d : ℕ} {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (f : α → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (g : β → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (h : γ → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) :
    ∑ x ∈ (s₁ ×ˢ s₂) ×ˢ s₃, f x.1.1 * g x.1.2 * (h x.2)ᵀ =
      (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ c ∈ s₃, h c)ᵀ := by
  rw [Matrix.transpose_sum, Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ b ∈ s₂, ∑ c ∈ s₃, f a * g b * (h c)ᵀ
      = ∑ c ∈ s₃, ∑ b ∈ s₂, f a * g b * (h c)ᵀ := Finset.sum_comm
    _ = ∑ c ∈ s₃, f a * (∑ b ∈ s₂, g b) * (h c)ᵀ :=
        Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]

/-- On any locally `7`-sparse graph `ω`, `∑_{j=0}^{2d} (-1)^{j+1} • augTVert j` equals
`sparseAugTVertSum`. -/
theorem augTVert_sum_eq_sparse {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω =
      sparseAugTVertSum n d D_V C k p ω := by
  classical
  have hsplit_range : ∑ j ∈ Finset.range (2 * d + 1),
        ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω =
      ∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω := by
    have h0_mem : (0 : ℕ) ∈ Finset.range (2 * d + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0_mem, augTVert_zero_eq_zero, smul_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsplit_range]
  unfold sparseAugTVertSum
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  congr 1
  simp only [augTVert_eq]
  let lefts := validLeftMidSkeletons n d D_V
  let chains := validMidIntChainsSk n d D_V C j
  let term : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun x₀ ↦
    ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
        (augLeftOfMid x₀.1.1).subMatrix d p ω) *
      augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 *
      ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
        (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ
  let badFull := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x₀ ↦
    D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
    D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd)
  have hdrop : ∑ x₀ ∈ ((lefts ×ˢ chains) ×ˢ lefts).filter (fun x₀ ↦
        x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
        (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
        (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
          D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd))), term x₀ =
      ∑ x₀ ∈ badFull, term x₀ := by
    refine Finset.sum_subset (fun x₀ hx₀ ↦ by
      obtain ⟨h1, _, _, h3⟩ := Finset.mem_filter.mp hx₀
      exact Finset.mem_filter.mpr ⟨h1, h3⟩) fun x₀ hx₀ hnot ↦ ?_
    obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hx₀
    have hc₀ := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).2
    have hval := mem_validMidIntChainsSk.mp hc₀
    have hne : x₀.1.1.B ≠ (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∨
        (chainRibbon x₀.1.2.1 x₀.1.2.2).B ≠ x₀.2.B := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_filter.mpr ⟨hprod, h.1, h.2, hgt⟩)
    ext I J
    simp only [term, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun K₂ _ ↦ ?_
    by_cases hK₂ : K₂.1 = x₀.2.B
    · have h1 : (∑ K₁ : SubsetsLe n d,
          (AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) *
            (augLeftOfMid x₀.1.1).subMatrix d p ω I K₁ *
            augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 K₁ K₂) = 0 := by
        refine Finset.sum_eq_zero fun K₁ _ ↦ ?_
        by_cases hK₁ : K₁.1 = x₀.1.1.B
        · have hch0 : augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 K₁ K₂ = 0 :=
            augChainMat_apply_eq_zero_of_ne ω hval K₁ K₂ (by
              rcases hne with h1 | h2
              · exact Or.inl (hK₁.symm ▸ h1)
              · exact Or.inr (fun h ↦ h2 (h.symm.trans hK₂)))
          rw [hch0, mul_zero]
        · have hL0 : (augLeftOfMid x₀.1.1).subMatrix d p ω I K₁ = 0 := by
            simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
              augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
            exact ite_eq_right fun h ↦ hK₁ h.2
          rw [hL0, mul_zero, zero_mul]
      rw [h1, zero_mul]
    · have hR0 : (augLeftOfMid x₀.2).subMatrix d p ω J K₂ = 0 := by
        simp only [AugRibbon.subMatrix_apply, augLeftOfMid_A,
          augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss, augLeftOfMid_Q_quasi]
        exact ite_eq_right fun h ↦ hK₂ h.2
      rw [hR0, mul_zero, mul_zero]
  refine (Finset.sum_congr (s₂ := ((lefts ×ˢ chains) ×ˢ lefts).filter fun x₀ ↦
      x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
      (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
      (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
        D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd)))
    (by ext x₀; simp [lefts, chains]) fun _ _ ↦ rfl).trans ?_
  rw [hdrop]
  let idxOf : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n →
      (ℕ × ℕ) × (ℕ × ℕ) := fun x₀ ↦
    ((x₀.1.1.V.card - x₀.1.1.B.card, x₀.2.V.card - x₀.2.B.card),
     (properVertsList (x₀.1.2.1.map Prod.fst), properVertsList (x₀.1.2.1.map Prod.snd)))
  let badIdx := (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
    (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
      D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2)
  have hne_list : ∀ c₀ ∈ chains, c₀.1 ≠ [] := fun c₀ hc₀ ↦ by
    have hlen := isValidMidIntChainSk_length (mem_validMidIntChainsSk.mp hc₀)
    intro h; rw [h] at hlen; simp at hlen; omega
  have hpv_split : ∀ (L : Ribbon n) (Gs : List (Ribbon n)), Gs ≠ [] →
      properVertsWith L Gs = (L.V.card - L.B.card) + properVertsList Gs := by
    intro L Gs hne; cases Gs with
    | nil => exact (hne rfl).elim
    | cons G rest => rfl
  have hmaps : ∀ x₀ ∈ badFull, idxOf x₀ ∈ badIdx := fun ⟨⟨L₀, ⟨ps, T₀⟩⟩, L'₀⟩ hx₀ ↦ by
    obtain ⟨hprod, hgt⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨hLc, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hLc
    have hLV : L₀.V.card ≤ D_V :=
      (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hLm).1).1).2.2.2
    have hL'V : L'₀.V.card ≤ D_V :=
      (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'm).1).1).2.2.2
    have hval := mem_validMidIntChainsSk.mp hcm
    have ⟨hV1, hV2⟩ : properVertsList (ps.map Prod.fst) ≤ D_V ∧
        properVertsList (ps.map Prod.snd) ≤ D_V := by
      cases hjEq : j with
      | zero => omega
      | succ m =>
        rw [hjEq] at hval
        obtain ⟨_, _, _, rfl, _, _, _, _, h1, h2, _, _⟩ := hval
        exact ⟨h1, h2⟩
    have hne1 : ps.map Prod.fst ≠ [] := by simp [hne_list (ps, T₀) hcm]
    have hne2 : ps.map Prod.snd ≠ [] := by simp [hne_list (ps, T₀) hcm]
    rw [hpv_split _ _ hne1, hpv_split _ _ hne2] at hgt
    simp only [idxOf, badIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hgt⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨⟨r₁, r₂⟩, ⟨r_C, r'_C⟩⟩ ht ↦ ?_
  rw [← leftSlice_eq_sparseLeftSlice hp0 hp1 hsparse,
    ← leftSlice_eq_sparseLeftSlice hp0 hp1 hsparse,
    ← chainSlice_eq_sparseChainSlice hp0 hp1 hsparse]
  unfold chainSlice; simp only [leftSlice_eq]
  let L₁ := lefts.filter fun L₀ ↦ L₀.V.card - L₀.B.card = r₁
  let L₂ := lefts.filter fun L₀ ↦ L₀.V.card - L₀.B.card = r₂
  let C_t := chains.filter fun c₀ ↦
    properVertsList (c₀.1.map Prod.fst) = r_C ∧ properVertsList (c₀.1.map Prod.snd) = r'_C
  have hfib_eq : badFull.filter (fun x₀ ↦ idxOf x₀ = ((r₁, r₂), (r_C, r'_C))) =
      (L₁ ×ˢ C_t) ×ˢ L₂ := by
    ext ⟨⟨L, c⟩, L'⟩
    simp only [badFull, L₁, L₂, C_t, idxOf, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
      exact ⟨⟨⟨h1, h4⟩, ⟨h2, h6, h7⟩⟩, ⟨h3, h5⟩⟩
    · rintro ⟨⟨⟨h1, h4⟩, ⟨h2, h6, h7⟩⟩, ⟨h3, h5⟩⟩
      have hne1 : c.1.map Prod.fst ≠ [] := by simp [hne_list c h2]
      have hne2 : c.1.map Prod.snd ≠ [] := by simp [hne_list c h2]
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, ⟨h4, h5⟩, ⟨h6, h7⟩⟩
      rw [hpv_split _ _ hne1, hpv_split _ _ hne2, h4, h5, h6, h7]
      exact (Finset.mem_filter.mp ht).2
  rw [hfib_eq]
  exact mat_sum_triple_mul L₁ C_t L₂
    (fun L₀ ↦ (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω)
    (fun c₀ ↦ augChainMat n d k p ω c₀.1 c₀.2)
    (fun L'₀ ↦ (AugRibbon.mFactor p L'₀ * ribbonCoeff k p L'₀) • (augLeftOfMid L'₀).subMatrix d p ω)

/-- Pure scalar sum factorization for `sparseAugTVertSum_bound` (avoids `whnf` on matrix norms). -/
private lemma vert_sum_factor {d D_V : ℕ} (c : ℝ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (2 * d),
      ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
        (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
        c * (f t.1.1 * g j t.2.1 t.2.2 * f t.1.2) =
    c * (∑ r ∈ Finset.range (D_V + 1), f r) ^ 2 *
      ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1),
        ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C := by
  have hinner : ∀ j : ℕ,
      ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
        (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
        c * (f t.1.1 * g j t.2.1 t.2.2 * f t.1.2) =
      c * (∑ r ∈ Finset.range (D_V + 1), f r) ^ 2 *
        ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C := by
    intro j
    rw [← Finset.mul_sum, sq, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_product]
    rw [mul_assoc]; congr 1
    calc ∑ r₁ ∈ Finset.range (D_V + 1), ∑ r₂ ∈ Finset.range (D_V + 1),
          ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1),
            f r₁ * g j r_C r'_C * f r₂
        = ∑ r₁ ∈ Finset.range (D_V + 1), f r₁ *
            (∑ r₂ ∈ Finset.range (D_V + 1), f r₂ *
              (∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C)) := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r_C _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r'_C _ ↦ by ring
      _ = (∑ r₁ ∈ Finset.range (D_V + 1), f r₁) *
            ((∑ r₂ ∈ Finset.range (D_V + 1), f r₂) *
              ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1), g j r_C r'_C) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = _ := by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum]

/-- Pure scalar deterministic closure for `sparseAugTVertSum_bound`. -/
private lemma vert_det_close {d D_V : ℕ} {ε B_v n_r X_L X_C : ℝ}
    (hDV : 1 ≤ D_V) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v) (hn_ge1 : 1 ≤ n_r)
    (hXL_nn : 0 ≤ X_L) (hXC_nn : 0 ≤ X_C)
    (hXL : X_L ≤ (2 / ε) * ((D_V : ℝ) * (2 * B_v * n_r) ^ d))
    (hXC : X_C ≤ (2 / ε) * ((2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * (2 * B_v * n_r) ^ d)) :
    B_v ^ (-(D_V : ℝ)) * (1 + X_L) ^ 2 * X_C ≤
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 * B_v * n_r) ^ (3 * d) := by
  set T_L := (2 / ε) * ((D_V : ℝ) * (2 * B_v * n_r) ^ d)
  set T_C := (2 / ε) * ((2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * (2 * B_v * n_r) ^ d)
  have h1 : (1 : ℝ) ≤ 2 / ε := by rw [one_le_div hε]; linarith
  have h2 : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
  have h3 : (1 : ℝ) ≤ (2 * B_v * n_r) ^ d := one_le_pow₀ (by nlinarith)
  have hTL_ge1 : (1 : ℝ) ≤ T_L :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)
  have h1XL : 1 + X_L ≤ 2 * T_L := by linarith
  have hDV_le : (D_V : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h4 : (D_V : ℝ) ^ 2 * (((D_V + 1 : ℕ) : ℝ)) ^ 2 ≤ (((D_V + 1 : ℕ) : ℝ)) ^ 4 := by
    have : (D_V : ℝ) ^ 2 ≤ (((D_V + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hDV_le 2
    nlinarith [sq_nonneg (((D_V + 1 : ℕ) : ℝ))]
  calc B_v ^ (-(D_V : ℝ)) * (1 + X_L) ^ 2 * X_C
      ≤ B_v ^ (-(D_V : ℝ)) * (2 * T_L) ^ 2 * T_C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1XL 2)
          (by positivity)) hXC hXC_nn (by positivity)
    _ = B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * ((D_V : ℝ) ^ 2 * (((D_V + 1 : ℕ) : ℝ)) ^ 2) / ε ^ 3) *
          ((2 * B_v * n_r) ^ d) ^ 3 := by
        dsimp only [T_L, T_C]; field_simp [hε.ne']; ring
    _ ≤ B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          (2 * B_v * n_r) ^ (3 * d) := by
        rw [← pow_mul, mul_comm d 3]; gcongr

/-- **Simultaneous Markov bound for `sparseAugTVertSum`**:
with failure probability strictly less than `ε`,
`matOpNorm (sparseAugTVertSum n d D_V C k p ω) ≤
  B_v^{-D_V} * (64 * d * (D_V + 1)^4 / ε^3) * (2 * B_v * n)^{3 d}`. -/
theorem sparseAugTVertSum_bound {n d D_V C : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hdDV : d ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay_L : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1)
    (hdecay_C : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          (2 * B_v * (n : ℝ)) ^ (3 * d) <
        matOpNorm (sparseAugTVertSum n d D_V C k p ω)
      then (1 : ℝ) else 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hBv_pos : 0 < B_v := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let X_L : (NonDiagEdge n → Bool) → ℝ := fun ω ↦
    ∑ r ∈ Finset.Icc 1 D_V, B_v ^ (r : ℝ) * matOpNorm (sparseLeftSlice n d D_V r k p ω)
  let X_C : (NonDiagEdge n → Bool) → ℝ := fun ω ↦
    ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1), ∑ r'_C ∈ Finset.range (D_V + 1),
      B_v ^ ((max r_C r'_C : ℕ) : ℝ) * matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω)
  let μ_L : ℝ := (D_V : ℝ) * (2 * B_v * (n : ℝ)) ^ d
  let μ_C : ℝ := (2 * (d : ℝ)) * (((D_V + 1 : ℕ) : ℝ)) ^ 2 * (2 * B_v * (n : ℝ)) ^ d
  let T_L : ℝ := (2 / ε) * μ_L
  let T_C : ℝ := (2 / ε) * μ_C
  -- Step 1: Bound `E[X_L] ≤ μ_L` and `E[X_C] ≤ μ_C`:
  have hEXL : Cslib.BitString.bernoulliAverage p X_L ≤ μ_L := by
    have hsum : Cslib.BitString.bernoulliAverage p X_L =
        ∑ r ∈ Finset.Icc 1 D_V, B_v ^ (r : ℝ) *
          Cslib.BitString.bernoulliAverage p (fun ω ↦ matOpNorm (sparseLeftSlice n d D_V r k p ω))
        := by
      dsimp only [X_L]; unfold Cslib.BitString.bernoulliAverage
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsum]
    have hterm : ∀ r ∈ Finset.Icc 1 D_V,
        B_v ^ (r : ℝ) * Cslib.BitString.bernoulliAverage p
            (fun ω ↦ matOpNorm (sparseLeftSlice n d D_V r k p ω)) ≤
          (2 * B_v * (n : ℝ)) ^ d := fun r hr ↦ by
      have h1 := bernoulliAverage_le_sqrt_sq hp0.le hp1.le
        (f := fun ω ↦ matOpNorm (sparseLeftSlice n d D_V r k p ω)) (fun _ ↦ matOpNorm_nonneg _)
      have h2 : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            (matOpNorm (sparseLeftSlice n d D_V r k p ω)) ^ 2) ≤
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (sparseLeftSlice n d D_V r k p ω * (sparseLeftSlice n d D_V r k p ω)ᵀ))
          := Real.sqrt_le_sqrt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
            simpa using matOpNorm_pow_two_mul_le_trace_pow (sparseLeftSlice n d D_V r k p ω)
              (q := 1) le_rfl)
      have h3 := sparseLeftSlice_frob_bound hn hd hDV hC (Finset.mem_Icc.mp hr).1 hp0 hp12 hnp_ge1
        hk hBv_ge1 h8 hMm_ge1 hMm h8_sqrt hdecay_L
      have hB_cancel : B_v ^ (r : ℝ) * B_v ^ (-(r : ℝ)) = 1 := by
        rw [← Real.rpow_add hBv_pos, add_neg_cancel, Real.rpow_zero]
      have hB_half : B_v ^ ((d : ℝ) / 2) ≤ B_v ^ d := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have h2_le : Real.sqrt 2 * (n : ℝ) ≤ 2 * (n : ℝ) := by
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        gcongr
      calc B_v ^ (r : ℝ) * Cslib.BitString.bernoulliAverage p
              (fun ω ↦ matOpNorm (sparseLeftSlice n d D_V r k p ω))
          ≤ B_v ^ (r : ℝ) * ((1 / 10 : ℝ) *
              (B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d))) :=
            mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (by positivity)
        _ = (1 / 10 : ℝ) * ((B_v ^ (r : ℝ) * B_v ^ (-(r : ℝ))) *
              (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d)) := by ring
        _ = (1 / 10 : ℝ) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d) := by
            rw [hB_cancel, one_mul]
        _ ≤ 1 * (B_v ^ d * (2 * (n : ℝ)) ^ d) := by gcongr; norm_num
        _ = (2 * B_v * (n : ℝ)) ^ d := by rw [one_mul, ← mul_pow]; congr 1; ring
    calc _ ≤ ∑ _r ∈ Finset.Icc 1 D_V, (2 * B_v * (n : ℝ)) ^ d := Finset.sum_le_sum hterm
      _ = μ_L := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hEXC : Cslib.BitString.bernoulliAverage p X_C ≤ μ_C := by
    have hsum : Cslib.BitString.bernoulliAverage p X_C =
        ∑ j ∈ Finset.Icc 1 (2 * d), ∑ r_C ∈ Finset.range (D_V + 1),
          ∑ r'_C ∈ Finset.range (D_V + 1),
            B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
              (fun ω ↦ matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω)) := by
      dsimp only [X_C]; unfold Cslib.BitString.bernoulliAverage
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r_C _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r'_C _ ↦
        Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hsum]
    have hterm : ∀ j ∈ Finset.Icc 1 (2 * d), ∀ r_C ∈ Finset.range (D_V + 1),
        ∀ r'_C ∈ Finset.range (D_V + 1),
        B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
            (fun ω ↦ matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω)) ≤
          (2 * B_v * (n : ℝ)) ^ d := fun j hj r_C _ r'_C _ ↦ by
      have h1 := bernoulliAverage_le_sqrt_sq hp0.le hp1.le
        (f := fun ω ↦ matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω))
        (fun _ ↦ matOpNorm_nonneg _)
      have h2 : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            (matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω)) ^ 2) ≤
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (sparseChainSlice n d D_V C j r_C r'_C k p ω *
              (sparseChainSlice n d D_V C j r_C r'_C k p ω)ᵀ)) :=
        Real.sqrt_le_sqrt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
          simpa using matOpNorm_pow_two_mul_le_trace_pow
            (sparseChainSlice n d D_V C j r_C r'_C k p ω) (q := 1) le_rfl)
      have h3 := sparseChainSlice_frob_bound (r_C := r_C) (r'_C := r'_C) hn hd hDV hC
        (Finset.mem_Icc.mp hj).1 hp0 hp12 hnp_ge1 hk hBv_ge1 h8 hMm_ge1 hMm h8_sqrt hdecay_C
      have hB_cancel : B_v ^ ((max r_C r'_C : ℕ) : ℝ) * B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add hBv_pos, add_neg_cancel, Real.rpow_zero]
      have hsq : Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      calc B_v ^ ((max r_C r'_C : ℕ) : ℝ) * Cslib.BitString.bernoulliAverage p
              (fun ω ↦ matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω))
          ≤ B_v ^ ((max r_C r'_C : ℕ) : ℝ) *
              (B_v ^ (-((max r_C r'_C : ℕ) : ℝ)) * (B_v * Real.sqrt (2 * (n : ℝ))) ^ d) :=
            mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (by positivity)
        _ = (B_v ^ ((max r_C r'_C : ℕ) : ℝ) * B_v ^ (-((max r_C r'_C : ℕ) : ℝ))) *
              (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by ring
        _ = (B_v * Real.sqrt (2 * (n : ℝ))) ^ d := by rw [hB_cancel, one_mul]
        _ ≤ (B_v * (2 * (n : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) (by gcongr) d
        _ = (2 * B_v * (n : ℝ)) ^ d := by congr 1; ring
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * d), ∑ _r ∈ Finset.range (D_V + 1),
            ∑ _r' ∈ Finset.range (D_V + 1), (2 * B_v * (n : ℝ)) ^ d :=
          Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun r hr ↦
            Finset.sum_le_sum fun r' hr' ↦ hterm j hj r hr r' hr'
      _ = μ_C := by
          simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, μ_C]
          push_cast; ring
  -- Step 2: Markov bounds for `X_L > T_L` and `X_C > T_C`:
  have hprob_L : Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_L < X_L ω then (1 : ℝ) else 0) <
      ε / 2 :=
    bernoulliAverage_markov_lt hp0.le hp1.le (fun ω ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (by positivity) (matOpNorm_nonneg _)) (t := T_L) (by
      have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
      dsimp only [T_L, μ_L]; positivity) (by positivity)
      (hEXL.trans_eq (by dsimp only [T_L]; field_simp [hε.ne']))
  have hprob_C : Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_C < X_C ω then (1 : ℝ) else 0) <
      ε / 2 :=
    bernoulliAverage_markov_lt hp0.le hp1.le (fun ω ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (matOpNorm_nonneg _)) (t := T_C) (by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      dsimp only [T_C, μ_C]; positivity) (by positivity)
      (hEXC.trans_eq (by dsimp only [T_C]; field_simp [hε.ne']))
  -- Step 3: Deterministic norm bound when `X_L ω ≤ T_L` and `X_C ω ≤ T_C`:
  have hdet : ∀ ω : NonDiagEdge n → Bool, X_L ω ≤ T_L → X_C ω ≤ T_C →
      matOpNorm (sparseAugTVertSum n d D_V C k p ω) ≤
        B_v ^ (-(D_V : ℝ)) *
          (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
          (2 * B_v * (n : ℝ)) ^ (3 * d) := by
    intro ω hXL hXC
    have hL0_le1 : matOpNorm (sparseLeftSlice n d D_V 0 k p ω) ≤ 1 := by
      rw [sparseLeftSlice_zero_eq_indepProj hdDV k p ω]
      exact matOpNorm_indepProjMatrix_le_one n d ω
    have hsumL_le : ∑ r ∈ Finset.range (D_V + 1),
          B_v ^ (r : ℝ) * matOpNorm (sparseLeftSlice n d D_V r k p ω) ≤ 1 + X_L ω := by
      have h0mem : (0 : ℕ) ∈ Finset.range (D_V + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem, Nat.cast_zero, Real.rpow_zero, one_mul]
      have herase : (Finset.range (D_V + 1)).erase 0 = Finset.Icc 1 D_V := by
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [herase]; linarith
    let badIdx := (((Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
      (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1))).filter fun t ↦
        D_V < t.1.1 + t.2.1 ∨ D_V < t.1.2 + t.2.2)
    have hnorm_le : matOpNorm (sparseAugTVertSum n d D_V C k p ω) ≤
        B_v ^ (-(D_V : ℝ)) * (1 + X_L ω) ^ 2 * X_C ω := by
      unfold sparseAugTVertSum
      calc matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d), ((-1 : ℝ) ^ (j + 1)) • ∑ t ∈ badIdx,
              sparseLeftSlice n d D_V t.1.1 k p ω *
                sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (sparseLeftSlice n d D_V t.1.2 k p ω)ᵀ)
          ≤ ∑ j ∈ Finset.Icc 1 (2 * d), matOpNorm (((-1 : ℝ) ^ (j + 1)) • ∑ t ∈ badIdx,
              sparseLeftSlice n d D_V t.1.1 k p ω *
                sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                (sparseLeftSlice n d D_V t.1.2 k p ω)ᵀ) := matOpNorm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d), ∑ t ∈ badIdx,
              matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω) *
                matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [matOpNorm_smul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            refine (matOpNorm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
            calc matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω *
                    sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω *
                    (sparseLeftSlice n d D_V t.1.2 k p ω)ᵀ)
                ≤ matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω *
                    sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                  matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω)ᵀ := matOpNorm_mul_le _ _
              _ ≤ (matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω)) *
                  matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω) := by
                  rw [matOpNorm_transpose]
                  exact mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d), ∑ t ∈ badIdx,
              B_v ^ (-(D_V : ℝ)) *
                ((B_v ^ (t.1.1 : ℝ) * matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω)) *
                 (B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) *
                    matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω)) *
                 (B_v ^ (t.1.2 : ℝ) * matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω))) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
            have hsum_gt : D_V < t.1.1 + t.1.2 + max t.2.1 t.2.2 := by
              rcases (Finset.mem_filter.mp ht).2 with h1 | h2 <;> omega
            have hB_le : (1 : ℝ) ≤ B_v ^ (-(D_V : ℝ)) *
                (B_v ^ (t.1.1 : ℝ) * B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) * B_v ^ (t.1.2 : ℝ)) := by
              rw [← Real.rpow_add hBv_pos, ← Real.rpow_add hBv_pos, ← Real.rpow_add hBv_pos]
              refine Real.one_le_rpow hBv_ge1 ?_
              have hcast : (D_V : ℝ) ≤
                  (t.1.1 : ℝ) + (t.1.2 : ℝ) + ((max t.2.1 t.2.2 : ℕ) : ℝ) := by
                exact_mod_cast hsum_gt.le
              linarith
            calc matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                    matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω)
                = 1 * (matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                    matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω)) := (one_mul _).symm
              _ ≤ (B_v ^ (-(D_V : ℝ)) *
                    (B_v ^ (t.1.1 : ℝ) * B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) * B_v ^ (t.1.2 : ℝ))) *
                    (matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω) *
                    matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω) *
                    matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω)) :=
                  mul_le_mul_of_nonneg_right hB_le (mul_nonneg (mul_nonneg (matOpNorm_nonneg _)
                    (matOpNorm_nonneg _)) (matOpNorm_nonneg _))
              _ = _ := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d),
              ∑ t ∈ (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)) ×ˢ
                (Finset.range (D_V + 1) ×ˢ Finset.range (D_V + 1)),
                B_v ^ (-(D_V : ℝ)) *
                  ((B_v ^ (t.1.1 : ℝ) * matOpNorm (sparseLeftSlice n d D_V t.1.1 k p ω)) *
                   (B_v ^ ((max t.2.1 t.2.2 : ℕ) : ℝ) *
                      matOpNorm (sparseChainSlice n d D_V C j t.2.1 t.2.2 k p ω)) *
                   (B_v ^ (t.1.2 : ℝ) * matOpNorm (sparseLeftSlice n d D_V t.1.2 k p ω))) := by
            refine Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _))
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _)))
                  (mul_nonneg (by positivity) (matOpNorm_nonneg _)))
        _ = B_v ^ (-(D_V : ℝ)) *
              (∑ r₁ ∈ Finset.range (D_V + 1),
                B_v ^ (r₁ : ℝ) * matOpNorm (sparseLeftSlice n d D_V r₁ k p ω)) ^ 2 * X_C ω :=
            vert_sum_factor (B_v ^ (-(D_V : ℝ)))
              (fun r ↦ B_v ^ (r : ℝ) * matOpNorm (sparseLeftSlice n d D_V r k p ω))
              (fun j r_C r'_C ↦ B_v ^ ((max r_C r'_C : ℕ) : ℝ) *
                matOpNorm (sparseChainSlice n d D_V C j r_C r'_C k p ω))
        _ ≤ B_v ^ (-(D_V : ℝ)) * (1 + X_L ω) ^ 2 * X_C ω := by
            have hX_nn : 0 ≤ X_C ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _)
            have hL_nn : 0 ≤ ∑ r₁ ∈ Finset.range (D_V + 1),
                B_v ^ (r₁ : ℝ) * matOpNorm (sparseLeftSlice n d D_V r₁ k p ω) :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nn hsumL_le 2) (by positivity)) hX_nn
    have hXL_nn : 0 ≤ X_L ω := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (matOpNorm_nonneg _)
    have hXC_nn : 0 ≤ X_C ω := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (matOpNorm_nonneg _)
    exact hnorm_le.trans (vert_det_close hDV hε hε1 hBv_ge1 hn_ge1 hXL_nn hXC_nn hXL hXC)
  -- Step 4: Union bound on `{T_L < X_L} ∪ {T_C < X_C}`:
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if B_v ^ (-(D_V : ℝ)) *
            (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
            (2 * B_v * (n : ℝ)) ^ (3 * d) <
          matOpNorm (sparseAugTVertSum n d D_V C k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_L < X_L ω then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦ if T_C < X_C ω then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases hL : T_L < X_L ω
    · split_ifs <;> norm_num
    · by_cases hC' : T_C < X_C ω
      · split_ifs <;> norm_num
      · rw [ite_eq_right (not_lt.mpr (hdet ω (not_lt.mp hL) (not_lt.mp hC'))),
          ite_eq_right hL, ite_eq_right hC', add_zero]
  linarith

end Papers.arxiv_2111_09250
